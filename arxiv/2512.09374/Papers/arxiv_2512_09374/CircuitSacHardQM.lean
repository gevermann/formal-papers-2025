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

public import Papers.arxiv_2512_09374.CircuitWeightCheckBackend
public import Papers.arxiv_2512_09374.CircuitAuxPDATransitions
public import Papers.arxiv_2512_09374.CircuitAuxPDABackend
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Logspace `QueryMachine` and Trace Calculus for `SAC^1` Hardness

Formalizes `Proposition \ref{sachard}` (`prelims.tex:43-45`): for every language `L ∈ LogCFL enc`,
there is a deterministic logarithmic-space reduction `f : α → WeightedCircuitInst`
(`ComputableInLogSpace f enc encWeightedCircuitInst`) producing a polynomial-size,
logarithmic-depth normal-form layered semi-unbounded circuit such that
`a ∈ L ↔ f a ∈ SAC1ProofTreeExist` (existence of a `ProofTree` rooted at `targetGate`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.AuxPDA
open Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Circuits.Boolean.AuxPDACompiler

/-! ### 1. Language Definition and Canonical Compiled Circuit Instance -/

section SacHardDefs

/-- Existence of a proof tree rooted at `targetGate` in a layered normal-form `SAC^1` circuit
(`prelims.tex:43-45`). -/
@[expose] def SAC1ProofTreeExist : Set WeightedCircuitInst :=
  { I | ∃ hg : I.targetGate < I.numGates, Nonempty (ProofTree I.toCircuit ⟨I.targetGate, hg⟩) }

theorem SAC1ProofTreeExist_eq :
    SAC1ProofTreeExist =
      { I | ∃ hg : I.targetGate < I.numGates,
        Nonempty (ProofTree I.toCircuit ⟨I.targetGate, hg⟩) } := rfl

/-- Explicit `WeightedCircuitInst` compiled from `auxPDACircuit` with zero weights (`wBits = 1`)
and `evalMode = 2` targeting the balanced output gate. -/
@[expose] noncomputable def sacCircuitInst {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt : ℕ) (x : List Bool) : WeightedCircuitInst :=
  let s := cSpace * (Nat.log2 x.length + 1)
  let tVal := At * (x.length + 1) ^ Dt
  let S := surfCard mStack mState k x.length s
  let R := compiledRounds tVal
  WeightedCircuitInst.ofCircuit
    (auxPDACircuit M eStack eState x s tVal)
    (auxPDACircuit_inNormalForm M eStack eState x s tVal)
    (by unfold balancedGateCount; omega)
    (2 * R + 4)
    (auxPDACircuit_layer_le M eStack eState x s tVal)
    1 (fun _ => 0) (fun _ => by decide)
    (2 * R + 4) 2 (auxPDAOutputGate mStack mState k x.length s tVal).val 0

/-- Pure-`ℕ` `surfCard` formula given already-computed `P3 = 3 ^ (2 * s + 1)`. -/
@[expose] def surfCardOfP3 (mStack mState k n s P3 : ℕ) : ℕ :=
  3 * ((mStack + 1) * ((mState + 2) * ((n + 2) * ((2 * s + 1) ^ k * P3 ^ k))))

theorem surfCardOfP3_eq (mStack mState k n s : ℕ) :
    surfCardOfP3 mStack mState k n s (3 ^ (2 * s + 1)) = surfCard mStack mState k n s := rfl

theorem surfCardOfP3_formula (mStack mState k n s P3 : ℕ) :
    surfCardOfP3 mStack mState k n s P3 =
      3 * ((mStack + 1) * ((mState + 2) * ((n + 2) * ((2 * s + 1) ^ k * P3 ^ k)))) := rfl

theorem balancedOutputGate_val_eq_pred (S R : ℕ) :
    (balancedOutputGate S R).val = balancedGateCount S R - 1 := by
  rw [balancedOutputGate_val]
  unfold balancedGateCount
  omega

/-- The 10 header field values of `sacCircuitInst` indexed by `idx ∈ 0 .. 9`. -/
@[expose] def sacHdrVal (N bitsN R bitsLay : ℕ) (idx : ℕ) : ℕ :=
  if idx = 0 then N
  else if idx = 1 then bitsN
  else if idx = 2 then 2 * R + 4
  else if idx = 3 then bitsLay
  else if idx = 4 then 2 * R + 4
  else if idx = 5 then 2
  else if idx = 6 then N - 1
  else if idx = 7 then 0
  else if idx = 8 then 1
  else 0

theorem sacHdrVal_eq (N bitsN R bitsLay idx : ℕ) :
    sacHdrVal N bitsN R bitsLay idx =
      (if idx = 0 then N
      else if idx = 1 then bitsN
      else if idx = 2 then 2 * R + 4
      else if idx = 3 then bitsLay
      else if idx = 4 then 2 * R + 4
      else if idx = 5 then 2
      else if idx = 6 then N - 1
      else if idx = 7 then 0
      else if idx = 8 then 1
      else 0) := rfl

/-- Parameters computed in Stages 0–1 of `sacRedQM`:
`((n, s, P3, R, S, N), (startID, bitsN, bitsLay))`. -/
abbrev SacRedParams := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- Working registers of `sacRedQM`:
`((stage, sub, i, j, cur, bitRem), (pCodeU, pCodeY, inSymU), pSt)`. -/
abbrev SacRedWork :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × Option Bool) × Pow3VecState

/-- Full state of the logspace `QueryMachine` emitting `encWeightedCircuitInst`. -/
abbrev SacRedState := SacRedParams × SacRedWork

/-- Binary encoding of the `SAC^1`-hardness reduction parameter tuple. -/
@[expose] def encSacRedParams : SacRedParams ↪ List Bool :=
  encPair
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))))
    (encPair encNat (encPair encNat encNat))

/-- Binary encoding of the `SAC^1`-hardness reduction work tuple. -/
@[expose] def encSacRedWork : SacRedWork ↪ List Bool :=
  encPair
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))))
    (encPair (encPair encNat (encPair encNat (encOption encBool))) encPow3VecState)

/-- Binary encoding of the `SAC^1`-hardness query-machine state. -/
@[expose] def encSacRedState : SacRedState ↪ List Bool :=
  encPair encSacRedParams encSacRedWork

/-- Advance `(stage, sub, i, j)` through the `N × N` OR-adjacency matrix into Stage 5. -/
@[expose] def sacAdvOr (N i j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if j + 1 < N then (4, 0, i, j + 1)
  else if i + 1 < N then (4, 0, i + 1, 0)
  else (5, 0, 0, 0)

theorem sacAdvOr_eq (N i j : ℕ) :
    sacAdvOr N i j =
      (if j + 1 < N then (4, 0, i, j + 1)
      else if i + 1 < N then (4, 0, i + 1, 0)
      else (5, 0, 0, 0)) := rfl

/-- Input-bit query position of `sacRedQM`. -/
@[expose] def sacRedQuery (mStack mState : ℕ) (st : SacRedState) : ℕ :=
  let (((n, _, _, R, S, _), _), ((stage, sub, i, _, _, _), _, _)) := st
  if stage = 0 then n
  else if stage = 4 then
    if sub = 2 then
      let u := (i - 2) / S
      let ipU := surfIP mStack mState n u
      if 0 < ipU ∧ ipU ≤ n then ipU - 1 else n
    else if sub = 5 then
      let u := ((i - (2 + (R + 1) * (S * S))) / (S * S)) / S
      let ipU := surfIP mStack mState n u
      if 0 < ipU ∧ ipU ≤ n then ipU - 1 else n
    else if sub = 6 then
      let y := ((i - (2 + (R + 1) * (S * S))) % (S * S)) % S
      let ipY := surfIP mStack mState n y
      if 0 < ipY ∧ ipY ≤ n then ipY - 1 else n
    else 0
  else 0

theorem sacRedQuery_eq (mStack mState : ℕ) (st : SacRedState) :
    sacRedQuery mStack mState st =
      (let (((n, _, _, R, S, _), _), ((stage, sub, i, _, _, _), _, _)) := st
      if stage = 0 then n
      else if stage = 4 then
        if sub = 2 then
          let u := (i - 2) / S
          let ipU := surfIP mStack mState n u
          if 0 < ipU ∧ ipU ≤ n then ipU - 1 else n
        else if sub = 5 then
          let u := ((i - (2 + (R + 1) * (S * S))) / (S * S)) / S
          let ipU := surfIP mStack mState n u
          if 0 < ipU ∧ ipU ≤ n then ipU - 1 else n
        else if sub = 6 then
          let y := ((i - (2 + (R + 1) * (S * S))) % (S * S)) % S
          let ipY := surfIP mStack mState n y
          if 0 < ipY ∧ ipY ≤ n then ipY - 1 else n
        else 0
      else 0) := rfl

/-- Step emission of `sacRedQM` (at most 2 bits per step). -/
@[expose] noncomputable def sacRedEmit {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (p : SacRedState × Option Bool) : List Bool :=
  let (st, rep) := p
  let (((n, s, P3, R, S, N), _), ((stage, sub, i, j, cur, _), (pCodeU, pCodeY, inSymU), _)) := st
  if stage = 2 then
    if 0 < cur then [true, decide (cur % 2 = 1)] else [false]
  else if stage = 3 then
    [decide (cur % 2 = 1)]
  else if stage = 4 then
    if sub = 0 then
      let cl := balancedOrClassify S R i j
      if cl = 0 then [false]
      else if cl = 1 then [true]
      else if cl = 4 then [acceptSurfaceBool mStack mState (j - (N - 1 - S))]
      else []
    else if sub = 2 then
      let u := (i - 2) / S
      let v := (i - 2) % S
      [stayStepBool M eStack eState n s P3 u v pCodeU rep]
    else if sub = 6 then
      let d := i - (2 + (R + 1) * (S * S))
      let uv := d / (S * S)
      let xy := d % (S * S)
      [pushPopStepBool M eStack eState n s P3 (uv / S) (uv % S) (xy / S) (xy % S)
        pCodeU pCodeY inSymU rep]
    else []
  else if stage = 5 then [false]
  else []

theorem sacRedEmit_eq {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (p : SacRedState × Option Bool) :
    sacRedEmit M eStack eState p =
      (let (st, rep) := p
      let (((n, s, P3, R, S, N), _),
        ((stage, sub, i, j, cur, _), (pCodeU, pCodeY, inSymU), _)) := st
      if stage = 2 then
        if 0 < cur then [true, decide (cur % 2 = 1)] else [false]
      else if stage = 3 then
        [decide (cur % 2 = 1)]
      else if stage = 4 then
        if sub = 0 then
          let cl := balancedOrClassify S R i j
          if cl = 0 then [false]
          else if cl = 1 then [true]
          else if cl = 4 then [acceptSurfaceBool mStack mState (j - (N - 1 - S))]
          else []
        else if sub = 2 then
          let u := (i - 2) / S
          let v := (i - 2) % S
          [stayStepBool M eStack eState n s P3 u v pCodeU rep]
        else if sub = 6 then
          let d := i - (2 + (R + 1) * (S * S))
          let uv := d / (S * S)
          let xy := d % (S * S)
          [pushPopStepBool M eStack eState n s P3 (uv / S) (uv % S) (xy / S) (xy % S)
            pCodeU pCodeY inSymU rep]
        else []
      else if stage = 5 then [false]
      else []) := rfl

/-- Next-state transition of `sacRedQM`. -/
@[expose] def sacRedNext (k mStack mState q0Code cSpace At Dt : ℕ)
    (p : SacRedState × Option Bool) : SacRedState :=
  let (st, rep) := p
  let (params, ((stage, sub, i, j, cur, bitRem), (pCodeU, pCodeY, inSymU), pSt)) := st
  let ((n, s, P3, R, S, N), (startID, bitsN, bitsLay)) := params
  let aux := (pCodeU, pCodeY, inSymU)
  if stage = 0 then
    match rep with
    | some _ =>
        (((n + 1, s, P3, R, S, N), (startID, bitsN, bitsLay)),
          ((0, 0, 0, 0, 0, 0), aux, pSt))
    | none =>
        (params, ((1, 0, n, 1, 0, 0), aux, pSt))
  else if stage = 1 then
    if sub = 0 then
      if 1 < i then (params, ((1, 0, i / 2, j + 1, 0, 0), aux, pSt))
      else
        let sVal := cSpace * j
        (((n, sVal, 1, R, S, N), (startID, bitsN, bitsLay)),
          ((1, 1, 2 * sVal + 1, 0, 0, 0), aux, pSt))
    else if sub = 1 then
      if 0 < i then
        (((n, s, 3 * P3, R, S, N), (startID, bitsN, bitsLay)),
          ((1, 1, i - 1, 0, 0, 0), aux, pSt))
      else
        let tVal := At * (n + 1) ^ Dt
        (params, ((1, 2, 4 * tVal + 3, 1, 0, 0), aux, pSt))
    else if sub = 2 then
      if 1 < i then (params, ((1, 2, i / 2, j + 1, 0, 0), aux, pSt))
      else
        let rVal := 6 * j
        let sCard := surfCardOfP3 mStack mState k n s P3
        let nVal := balancedGateCount sCard rVal
        let stID := initSurfaceCode mStack mState k n s q0Code
        (((n, s, P3, rVal, sCard, nVal), (stID, bitsN, bitsLay)),
          ((1, 3, nVal, 1, 0, 0), aux, pSt))
    else if sub = 3 then
      if 1 < i then (params, ((1, 3, i / 2, j + 1, 0, 0), aux, pSt))
      else
        (((n, s, P3, R, S, N), (startID, j, bitsLay)),
          ((1, 4, 2 * R + 4, 1, 0, 0), aux, pSt))
    else
      if 1 < i then (params, ((1, 4, i / 2, j + 1, 0, 0), aux, pSt))
      else
        (((n, s, P3, R, S, N), (startID, bitsN, j)),
          ((2, 0, 0, 0, N, 0), aux, pSt))
  else if stage = 2 then
    if 0 < cur then (params, ((2, 0, i, 0, cur / 2, 0), aux, pSt))
    else if i < 9 then
      (params, ((2, 0, i + 1, 0, sacHdrVal N bitsN R bitsLay (i + 1), 0), aux, pSt))
    else
      let gl := (balancedGateInfo S R startID 0).1
      (params, ((3, 0, 0, 0, gl, bitsLay), aux, pSt))
  else if stage = 3 then
    if 1 < bitRem then
      (params, ((3, sub, i, 0, cur / 2, bitRem - 1), aux, pSt))
    else
      let (_, gt, gc1, gc2) := balancedGateInfo S R startID i
      if sub = 0 then (params, ((3, 1, i, 0, gt, 3), aux, pSt))
      else if sub = 1 then (params, ((3, 2, i, 0, gc1, bitsN), aux, pSt))
      else if sub = 2 then (params, ((3, 3, i, 0, gc2, bitsN), aux, pSt))
      else if i + 1 < N then
        let gl' := (balancedGateInfo S R startID (i + 1)).1
        (params, ((3, 0, i + 1, 0, gl', bitsLay), aux, pSt))
      else
        (params, ((4, 0, 0, 0, 0, 0), aux, pSt))
  else if stage = 4 then
    let (stA, subA, iA, jA) := sacAdvOr N i j
    if sub = 0 then
      let cl := balancedOrClassify S R i j
      if cl = 2 then
        let u := (i - 2) / S
        let wpU := surfWp mStack mState k n s u
        (params, ((4, 1, i, j, 0, 0), aux, pow3VecStart (2 * s + 1) P3 wpU))
      else if cl = 3 then
        let u := ((i - (2 + (R + 1) * (S * S))) / (S * S)) / S
        let wpU := surfWp mStack mState k n s u
        (params, ((4, 3, i, j, 0, 0), aux, pow3VecStart (2 * s + 1) P3 wpU))
      else
        (params, ((stA, subA, iA, jA, 0, 0), aux, pSt))
    else if sub = 1 then
      if pow3VecDone k pSt then
        (params, ((4, 2, i, j, 0, 0), (pow3VecAns pSt, pCodeY, inSymU), pSt))
      else
        (params, ((4, 1, i, j, 0, 0), aux, pow3VecNext k pSt))
    else if sub = 2 then
      (params, ((stA, subA, iA, jA, 0, 0), aux, pSt))
    else if sub = 3 then
      if pow3VecDone k pSt then
        let y := ((i - (2 + (R + 1) * (S * S))) % (S * S)) % S
        let wpY := surfWp mStack mState k n s y
        (params, ((4, 4, i, j, 0, 0), (pow3VecAns pSt, pCodeY, inSymU),
          pow3VecStart (2 * s + 1) P3 wpY))
      else
        (params, ((4, 3, i, j, 0, 0), aux, pow3VecNext k pSt))
    else if sub = 4 then
      if pow3VecDone k pSt then
        (params, ((4, 5, i, j, 0, 0), (pCodeU, pow3VecAns pSt, inSymU), pSt))
      else
        (params, ((4, 4, i, j, 0, 0), aux, pow3VecNext k pSt))
    else if sub = 5 then
      (params, ((4, 6, i, j, 0, 0), (pCodeU, pCodeY, rep), pSt))
    else
      (params, ((stA, subA, iA, jA, 0, 0), aux, pSt))
  else if stage = 5 then
    if i + 1 < N then (params, ((5, 0, i + 1, 0, 0, 0), aux, pSt))
    else (params, ((6, 0, 0, 0, 0, 0), aux, pSt))
  else st

theorem sacRedNext_eq (k mStack mState q0Code cSpace At Dt : ℕ)
    (p : SacRedState × Option Bool) :
    sacRedNext k mStack mState q0Code cSpace At Dt p =
      (let (st, rep) := p
      let (params, ((stage, sub, i, j, cur, bitRem), (pCodeU, pCodeY, inSymU), pSt)) := st
      let ((n, s, P3, R, S, N), (startID, bitsN, bitsLay)) := params
      let aux := (pCodeU, pCodeY, inSymU)
      if stage = 0 then
        match rep with
        | some _ =>
            (((n + 1, s, P3, R, S, N), (startID, bitsN, bitsLay)),
              ((0, 0, 0, 0, 0, 0), aux, pSt))
        | none =>
            (params, ((1, 0, n, 1, 0, 0), aux, pSt))
      else if stage = 1 then
        if sub = 0 then
          if 1 < i then (params, ((1, 0, i / 2, j + 1, 0, 0), aux, pSt))
          else
            let sVal := cSpace * j
            (((n, sVal, 1, R, S, N), (startID, bitsN, bitsLay)),
              ((1, 1, 2 * sVal + 1, 0, 0, 0), aux, pSt))
        else if sub = 1 then
          if 0 < i then
            (((n, s, 3 * P3, R, S, N), (startID, bitsN, bitsLay)),
              ((1, 1, i - 1, 0, 0, 0), aux, pSt))
          else
            let tVal := At * (n + 1) ^ Dt
            (params, ((1, 2, 4 * tVal + 3, 1, 0, 0), aux, pSt))
        else if sub = 2 then
          if 1 < i then (params, ((1, 2, i / 2, j + 1, 0, 0), aux, pSt))
          else
            let rVal := 6 * j
            let sCard := surfCardOfP3 mStack mState k n s P3
            let nVal := balancedGateCount sCard rVal
            let stID := initSurfaceCode mStack mState k n s q0Code
            (((n, s, P3, rVal, sCard, nVal), (stID, bitsN, bitsLay)),
              ((1, 3, nVal, 1, 0, 0), aux, pSt))
        else if sub = 3 then
          if 1 < i then (params, ((1, 3, i / 2, j + 1, 0, 0), aux, pSt))
          else
            (((n, s, P3, R, S, N), (startID, j, bitsLay)),
              ((1, 4, 2 * R + 4, 1, 0, 0), aux, pSt))
        else
          if 1 < i then (params, ((1, 4, i / 2, j + 1, 0, 0), aux, pSt))
          else
            (((n, s, P3, R, S, N), (startID, bitsN, j)),
              ((2, 0, 0, 0, N, 0), aux, pSt))
      else if stage = 2 then
        if 0 < cur then (params, ((2, 0, i, 0, cur / 2, 0), aux, pSt))
        else if i < 9 then
          (params, ((2, 0, i + 1, 0, sacHdrVal N bitsN R bitsLay (i + 1), 0), aux, pSt))
        else
          let gl := (balancedGateInfo S R startID 0).1
          (params, ((3, 0, 0, 0, gl, bitsLay), aux, pSt))
      else if stage = 3 then
        if 1 < bitRem then
          (params, ((3, sub, i, 0, cur / 2, bitRem - 1), aux, pSt))
        else
          let (_, gt, gc1, gc2) := balancedGateInfo S R startID i
          if sub = 0 then (params, ((3, 1, i, 0, gt, 3), aux, pSt))
          else if sub = 1 then (params, ((3, 2, i, 0, gc1, bitsN), aux, pSt))
          else if sub = 2 then (params, ((3, 3, i, 0, gc2, bitsN), aux, pSt))
          else if i + 1 < N then
            let gl' := (balancedGateInfo S R startID (i + 1)).1
            (params, ((3, 0, i + 1, 0, gl', bitsLay), aux, pSt))
          else
            (params, ((4, 0, 0, 0, 0, 0), aux, pSt))
      else if stage = 4 then
        let (stA, subA, iA, jA) := sacAdvOr N i j
        if sub = 0 then
          let cl := balancedOrClassify S R i j
          if cl = 2 then
            let u := (i - 2) / S
            let wpU := surfWp mStack mState k n s u
            (params, ((4, 1, i, j, 0, 0), aux, pow3VecStart (2 * s + 1) P3 wpU))
          else if cl = 3 then
            let u := ((i - (2 + (R + 1) * (S * S))) / (S * S)) / S
            let wpU := surfWp mStack mState k n s u
            (params, ((4, 3, i, j, 0, 0), aux, pow3VecStart (2 * s + 1) P3 wpU))
          else
            (params, ((stA, subA, iA, jA, 0, 0), aux, pSt))
        else if sub = 1 then
          if pow3VecDone k pSt then
            (params, ((4, 2, i, j, 0, 0), (pow3VecAns pSt, pCodeY, inSymU), pSt))
          else
            (params, ((4, 1, i, j, 0, 0), aux, pow3VecNext k pSt))
        else if sub = 2 then
          (params, ((stA, subA, iA, jA, 0, 0), aux, pSt))
        else if sub = 3 then
          if pow3VecDone k pSt then
            let y := ((i - (2 + (R + 1) * (S * S))) % (S * S)) % S
            let wpY := surfWp mStack mState k n s y
            (params, ((4, 4, i, j, 0, 0), (pow3VecAns pSt, pCodeY, inSymU),
              pow3VecStart (2 * s + 1) P3 wpY))
          else
            (params, ((4, 3, i, j, 0, 0), aux, pow3VecNext k pSt))
        else if sub = 4 then
          if pow3VecDone k pSt then
            (params, ((4, 5, i, j, 0, 0), (pCodeU, pow3VecAns pSt, inSymU), pSt))
          else
            (params, ((4, 4, i, j, 0, 0), aux, pow3VecNext k pSt))
        else if sub = 5 then
          (params, ((4, 6, i, j, 0, 0), (pCodeU, pCodeY, rep), pSt))
        else
          (params, ((stA, subA, iA, jA, 0, 0), aux, pSt))
      else if stage = 5 then
        if i + 1 < N then (params, ((5, 0, i + 1, 0, 0, 0), aux, pSt))
        else (params, ((6, 0, 0, 0, 0, 0), aux, pSt))
      else st) := rfl

/-- Halting predicate of `sacRedQM`. -/
@[expose] def sacRedHalted (st : SacRedState) : Bool := decide (st.2.1.1 = 6)

theorem sacRedHalted_eq (st : SacRedState) :
    sacRedHalted st = decide (st.2.1.1 = 6) := rfl

/-- Complete `Turing.QueryMachine` streaming `encWeightedCircuitInst (sacCircuitInst …)`. -/
@[simps -isSimp, expose] noncomputable def sacRedQM {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt : ℕ) : QueryMachine SacRedState where
  init := (((0, 0, 1, 0, 0, 0), (0, 0, 0)),
    ((0, 0, 0, 0, 0, 0), (0, 0, none), pow3VecStart 1 1 0))
  query := sacRedQuery mStack mState
  next := sacRedNext k mStack mState (eState M.q₀).val cSpace At Dt
  emit := sacRedEmit M eStack eState
  halted := sacRedHalted
  finish _ := []

end SacHardDefs

/-! ### 2. `PolyTimeLinSpace` and `ComputableInSpace` of `sacRedQM` Parts -/

section SacHardPTLS

theorem to_computableInSpace_len {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : PolyTimeLinSpace f encA encB) :
    ComputableInSpace f encA encB (fun a => (encA a).length) :=
  (ComputableInSpace.of_inO hf.choose_spec).weaken ComputableInSpace.linear_succ

theorem sacRedQuery_ptls (mStack mState : ℕ) :
    PolyTimeLinSpace (sacRedQuery mStack mState) encSacRedState encNat := by
  let encIn := encSacRedState
  let c (v : ℕ) : PolyTimeLinSpace (fun _ : SacRedState => v) encIn encNat := .const v
  have hP := PolyTimeLinSpace.fst (encA := encSacRedParams) (encB := encSacRedWork)
  have hW := PolyTimeLinSpace.snd (encA := encSacRedParams) (encB := encSacRedWork)
  have hP1 := PolyTimeLinSpace.fst.comp hP
  have hn := PolyTimeLinSpace.fst.comp hP1
  have hR := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hP1
  have hS := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hP1
  have hW1 := PolyTimeLinSpace.fst.comp hW
  have hStg := PolyTimeLinSpace.fst.comp hW1
  have hSub := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hW1
  have hi := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hW1
  let sIP {f : SacRedState → ℕ} (u : PolyTimeLinSpace f encIn encNat) :=
    (((u.natDiv (c 3)).natDiv (c (mStack + 1))).natDiv (c (mState + 2))).natMod (hn.natAdd (c 2))
  let qIP {f : SacRedState → ℕ} (ip : PolyTimeLinSpace f encIn encNat) :
      PolyTimeLinSpace (fun st => if 0 < f st ∧ f st ≤ st.1.1.1 then f st - 1 else st.1.1.1)
        encIn encNat :=
    PolyTimeLinSpace.iteDecide
      ((((c 0).natLt ip).boolAnd (ip.natLe hn)).of_fun_eq
        (g := fun st => decide (0 < f st ∧ f st ≤ st.1.1.1))
        fun _ => Bool.eq_iff_iff.mpr (by simp))
      ip.natPred hn
  have hS2 := hS.natMul hS
  have ho3 := (c 2).natAdd (hR.natSucc.natMul hS2)
  have hu2 := (hi.natSub (c 2)).natDiv hS
  have hu3 := ((hi.natSub ho3).natDiv hS2).natDiv hS
  have hy3 := ((hi.natSub ho3).natMod hS2).natMod hS
  have hBr4 := PolyTimeLinSpace.iteDecide (hSub.eq (c 2)) (qIP (sIP hu2))
    (PolyTimeLinSpace.iteDecide (hSub.eq (c 5)) (qIP (sIP hu3))
      (PolyTimeLinSpace.iteDecide (hSub.eq (c 6)) (qIP (sIP hy3)) (c 0)))
  exact (PolyTimeLinSpace.iteDecide (hStg.eq (c 0)) hn
    (PolyTimeLinSpace.iteDecide (hStg.eq (c 4)) hBr4 (c 0))).of_fun_eq fun _ => rfl

theorem sacRedEmit_ptls {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) :
    PolyTimeLinSpace (sacRedEmit M eStack eState)
      (encPair encSacRedState (encOption encBool)) encBits := by
  let encIn := encPair encSacRedState (encOption encBool)
  let c (v : ℕ) : PolyTimeLinSpace (fun _ : SacRedState × Option Bool => v) encIn encNat := .const v
  let b1 {f : SacRedState × Option Bool → Bool} (hb : PolyTimeLinSpace f encIn encBool) :
      PolyTimeLinSpace (fun p => [f p]) encIn encBits :=
    (hb.ite (.const [true]) (.const [false])).of_fun_eq fun p => by cases f p <;> rfl
  let b2 {f : SacRedState × Option Bool → Bool} (hb : PolyTimeLinSpace f encIn encBool) :
      PolyTimeLinSpace (fun p => [true, f p]) encIn encBits :=
    (hb.ite (.const [true, true]) (.const [true, false])).of_fun_eq fun p => by cases f p <;> rfl
  have hSt := PolyTimeLinSpace.fst (encA := encSacRedState) (encB := encOption encBool)
  have hRep := PolyTimeLinSpace.snd (encA := encSacRedState) (encB := encOption encBool)
  have hP1 := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst.comp hSt)
  have hn := PolyTimeLinSpace.fst.comp hP1
  have hs := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hP1
  have hP3 := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hP1
  have hR := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hP1
  have hS := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hP1
  have hN := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hP1
  have hW := PolyTimeLinSpace.snd.comp hSt
  have hW1 := PolyTimeLinSpace.fst.comp hW
  have hStg := PolyTimeLinSpace.fst.comp hW1
  have hSub := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hW1
  have hi := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hW1
  have hj := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hW1
  have hCur := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hW1
  have hAux := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp hW)
  have hpU := PolyTimeLinSpace.fst.comp hAux
  have hpY := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hAux
  have hInU := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hAux
  have hBit := (hCur.natMod (c 2)).eq (c 1)
  have hBr2 := PolyTimeLinSpace.iteDecide ((c 0).natLt hCur) (b2 hBit) (.const [false])
  have hBr3 := b1 hBit
  have hCl := balancedOrClassify_ptls.comp ((hS.prod hR).prod (hi.prod hj))
  have hAcc := (acceptSurfaceBool_ptls mStack mState).comp (hj.natSub (hN.natPred.natSub hS))
  have hBr40 := PolyTimeLinSpace.iteDecide (hCl.eq (c 0)) (.const [false])
    (PolyTimeLinSpace.iteDecide (hCl.eq (c 1)) (.const [true])
      (PolyTimeLinSpace.iteDecide (hCl.eq (c 4)) (b1 hAcc) (.const [])))
  have hNsP3 := hn.prod (hs.prod hP3)
  have hStay := (stayStepBool_ptls M eStack eState).comp
    (hNsP3.prod (((hi.natSub (c 2)).natDiv hS).prod
      (((hi.natSub (c 2)).natMod hS).prod (hpU.prod hRep))))
  have hS2 := hS.natMul hS
  have hd3 := hi.natSub ((c 2).natAdd (hR.natSucc.natMul hS2))
  have huv3 := hd3.natDiv hS2; have hxy3 := hd3.natMod hS2
  have hPP := (pushPopStepBool_ptls M eStack eState).comp
    (hNsP3.prod (((huv3.natDiv hS).prod ((huv3.natMod hS).prod
      ((hxy3.natDiv hS).prod (hxy3.natMod hS)))).prod
      (hpU.prod (hpY.prod (hInU.prod hRep)))))
  have hBr4 := PolyTimeLinSpace.iteDecide (hSub.eq (c 0)) hBr40
    (PolyTimeLinSpace.iteDecide (hSub.eq (c 2)) (b1 hStay)
      (PolyTimeLinSpace.iteDecide (hSub.eq (c 6)) (b1 hPP) (.const [])))
  exact (PolyTimeLinSpace.iteDecide (hStg.eq (c 2)) hBr2
    (PolyTimeLinSpace.iteDecide (hStg.eq (c 3)) hBr3
      (PolyTimeLinSpace.iteDecide (hStg.eq (c 4)) hBr4
        (PolyTimeLinSpace.iteDecide (hStg.eq (c 5)) (.const [false]) (.const []))))).of_fun_eq
    fun _ => rfl

theorem sacRedNext_ptls (k mStack mState q0Code cSpace At Dt : ℕ) :
    PolyTimeLinSpace (sacRedNext k mStack mState q0Code cSpace At Dt)
      (encPair encSacRedState (encOption encBool)) encSacRedState := by
  let encIn := encPair encSacRedState (encOption encBool)
  let c (v : ℕ) : PolyTimeLinSpace (fun _ : SacRedState × Option Bool => v) encIn encNat := .const v
  have hSt := PolyTimeLinSpace.fst (encA := encSacRedState) (encB := encOption encBool)
  have hRep := PolyTimeLinSpace.snd (encA := encSacRedState) (encB := encOption encBool)
  have hP := PolyTimeLinSpace.fst.comp hSt
  have hP1 := PolyTimeLinSpace.fst.comp hP
  have hP2 := PolyTimeLinSpace.snd.comp hP
  have hn := PolyTimeLinSpace.fst.comp hP1
  have hs := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hP1
  have hP3 := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hP1
  have hR := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hP1
  have hS := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hP1
  have hN := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hP1
  have hStID := PolyTimeLinSpace.fst.comp hP2
  have hBN := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hP2
  have hBL := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hP2
  have hW := PolyTimeLinSpace.snd.comp hSt
  have hW1 := PolyTimeLinSpace.fst.comp hW
  have hStg := PolyTimeLinSpace.fst.comp hW1
  have hSub := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hW1
  have hi := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hW1
  have hj := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hW1
  have hCur := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hW1
  have hBR := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hW1
  have hAux := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp hW)
  have hpU := PolyTimeLinSpace.fst.comp hAux
  have hpY := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hAux
  have hInU := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hAux
  have hpSt := PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp hW)
  let mk6 {f1 f2 f3 f4 f5 f6 : SacRedState × Option Bool → ℕ}
      (a1 : PolyTimeLinSpace f1 encIn encNat) (a2 : PolyTimeLinSpace f2 encIn encNat)
      (a3 : PolyTimeLinSpace f3 encIn encNat) (a4 : PolyTimeLinSpace f4 encIn encNat)
      (a5 : PolyTimeLinSpace f5 encIn encNat) (a6 : PolyTimeLinSpace f6 encIn encNat) :=
    a1.prod (a2.prod (a3.prod (a4.prod (a5.prod a6))))
  have hIsSome : PolyTimeLinSpace (fun a : SacRedState × Option Bool => a.2.isSome) encIn encBool :=
    (PolyTimeLinSpace.optionBoolCases hRep (.const false) (.const true) (.const true)).of_fun_eq
      fun ⟨_, o⟩ => by rcases o with _ | b <;> [rfl; cases b <;> rfl]
  have hBr0 := hIsSome.ite
    ((mk6 hn.natSucc hs hP3 hR hS hN |>.prod hP2).prod
      ((mk6 (c 0) (c 0) (c 0) (c 0) (c 0) (c 0)).prod (hAux.prod hpSt)))
    (hP.prod ((mk6 (c 1) (c 0) hn (c 1) (c 0) (c 0)).prod (hAux.prod hpSt)))
  have hsVal := (c cSpace).natMul hj
  have hBr10 := PolyTimeLinSpace.iteDecide ((c 1).natLt hi)
    (hP.prod ((mk6 (c 1) (c 0) (hi.natDiv (c 2)) hj.natSucc (c 0) (c 0)).prod (hAux.prod hpSt)))
    (((mk6 hn hsVal (c 1) hR hS hN).prod hP2).prod
      ((mk6 (c 1) (c 1) (((c 2).natMul hsVal).natAdd (c 1)) (c 0) (c 0) (c 0)).prod
        (hAux.prod hpSt)))
  have htVal := (c At).natMul (hn.natSucc.natPow Dt)
  have hBr11 := PolyTimeLinSpace.iteDecide ((c 0).natLt hi)
    (((mk6 hn hs ((c 3).natMul hP3) hR hS hN).prod hP2).prod
      ((mk6 (c 1) (c 1) hi.natPred (c 0) (c 0) (c 0)).prod (hAux.prod hpSt)))
    (hP.prod ((mk6 (c 1) (c 2) (((c 4).natMul htVal).natAdd (c 3)) (c 1) (c 0) (c 0)).prod
      (hAux.prod hpSt)))
  have hrVal := (c 6).natMul hj
  have hWin := ((c 2).natMul hs).natAdd (c 1)
  have hsCard := (c 3).natMul ((c (mStack + 1)).natMul ((c (mState + 2)).natMul
    ((hn.natAdd (c 2)).natMul ((hWin.natPow k).natMul (hP3.natPow k)))))
  have hsC2 := hsCard.natMul hsCard; have hsC4 := hsC2.natMul hsC2
  have hsC5 := hsC4.natMul hsCard; have hsC6 := hsC4.natMul hsC2
  have hnVal := ((((((((c 2).natAdd (hrVal.natSucc.natMul hsC2)).natAdd
    (hrVal.natSucc.natMul hsC4)).natAdd (hrVal.natMul hsC4)).natAdd
    (hrVal.natMul hsC6)).natAdd (hrVal.natMul hsC5)).natAdd
    (hrVal.natMul hsC5)).natAdd hsCard).natAdd (c 1)
  have hWp0 := (constTupleCode_ptls k).comp (hWin.prod hs)
  have hStID0 := (c 3).natMul ((c (mStack + 1)).natMul
    ((c (q0Code + 2)).natAdd ((c (mState + 2)).natMul
      ((c 1).natAdd ((hn.natAdd (c 2)).natMul hWp0)))))
  have hBr12 := PolyTimeLinSpace.iteDecide ((c 1).natLt hi)
    (hP.prod ((mk6 (c 1) (c 2) (hi.natDiv (c 2)) hj.natSucc (c 0) (c 0)).prod (hAux.prod hpSt)))
    (((mk6 hn hs hP3 hrVal hsCard hnVal).prod (hStID0.prod (hBN.prod hBL))).prod
      ((mk6 (c 1) (c 3) hnVal (c 1) (c 0) (c 0)).prod (hAux.prod hpSt)))
  have hBr13 := PolyTimeLinSpace.iteDecide ((c 1).natLt hi)
    (hP.prod ((mk6 (c 1) (c 3) (hi.natDiv (c 2)) hj.natSucc (c 0) (c 0)).prod (hAux.prod hpSt)))
    ((hP1.prod (hStID.prod (hj.prod hBL))).prod
      ((mk6 (c 1) (c 4) (((c 2).natMul hR).natAdd (c 4)) (c 1) (c 0) (c 0)).prod (hAux.prod hpSt)))
  have hBr14 := PolyTimeLinSpace.iteDecide ((c 1).natLt hi)
    (hP.prod ((mk6 (c 1) (c 4) (hi.natDiv (c 2)) hj.natSucc (c 0) (c 0)).prod (hAux.prod hpSt)))
    ((hP1.prod (hStID.prod (hBN.prod hj))).prod
      ((mk6 (c 2) (c 0) (c 0) (c 0) hN (c 0)).prod (hAux.prod hpSt)))
  have hBr1 := PolyTimeLinSpace.iteDecide (hSub.eq (c 0)) hBr10
    (PolyTimeLinSpace.iteDecide (hSub.eq (c 1)) hBr11
      (PolyTimeLinSpace.iteDecide (hSub.eq (c 2)) hBr12
        (PolyTimeLinSpace.iteDecide (hSub.eq (c 3)) hBr13 hBr14)))
  have hi1 := hi.natSucc
  have hHdrNext := PolyTimeLinSpace.iteDecide (hi1.eq (c 0)) hN
    (PolyTimeLinSpace.iteDecide (hi1.eq (c 1)) hBN
      (PolyTimeLinSpace.iteDecide (hi1.eq (c 2)) (((c 2).natMul hR).natAdd (c 4))
        (PolyTimeLinSpace.iteDecide (hi1.eq (c 3)) hBL
          (PolyTimeLinSpace.iteDecide (hi1.eq (c 4)) (((c 2).natMul hR).natAdd (c 4))
            (PolyTimeLinSpace.iteDecide (hi1.eq (c 5)) (c 2)
              (PolyTimeLinSpace.iteDecide (hi1.eq (c 6)) hN.natPred
                (PolyTimeLinSpace.iteDecide (hi1.eq (c 7)) (c 0)
                  (PolyTimeLinSpace.iteDecide (hi1.eq (c 8)) (c 1) (c 0)))))))))
  have hGl0 := PolyTimeLinSpace.fst.comp
    (balancedGateInfo_ptls.comp ((hS.prod hR).prod (hStID.prod (c 0))))
  have hBr2 := PolyTimeLinSpace.iteDecide ((c 0).natLt hCur)
    (hP.prod ((mk6 (c 2) (c 0) hi (c 0) (hCur.natDiv (c 2)) (c 0)).prod (hAux.prod hpSt)))
    (PolyTimeLinSpace.iteDecide (hi.natLt (c 9))
      (hP.prod ((mk6 (c 2) (c 0) hi1 (c 0) hHdrNext (c 0)).prod (hAux.prod hpSt)))
      (hP.prod ((mk6 (c 3) (c 0) (c 0) (c 0) hGl0 hBL).prod (hAux.prod hpSt))))
  have hGi := balancedGateInfo_ptls.comp ((hS.prod hR).prod (hStID.prod hi))
  have hGt := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hGi
  have hGc1 := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hGi
  have hGc2 := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hGi
  have hGlNext := PolyTimeLinSpace.fst.comp
    (balancedGateInfo_ptls.comp ((hS.prod hR).prod (hStID.prod hi1)))
  have hBr3 := PolyTimeLinSpace.iteDecide ((c 1).natLt hBR)
    (hP.prod ((mk6 (c 3) hSub hi (c 0) (hCur.natDiv (c 2)) hBR.natPred).prod (hAux.prod hpSt)))
    (PolyTimeLinSpace.iteDecide (hSub.eq (c 0))
      (hP.prod ((mk6 (c 3) (c 1) hi (c 0) hGt (c 3)).prod (hAux.prod hpSt)))
      (PolyTimeLinSpace.iteDecide (hSub.eq (c 1))
        (hP.prod ((mk6 (c 3) (c 2) hi (c 0) hGc1 hBN).prod (hAux.prod hpSt)))
        (PolyTimeLinSpace.iteDecide (hSub.eq (c 2))
          (hP.prod ((mk6 (c 3) (c 3) hi (c 0) hGc2 hBN).prod (hAux.prod hpSt)))
          (PolyTimeLinSpace.iteDecide (hi1.natLt hN)
            (hP.prod ((mk6 (c 3) (c 0) hi1 (c 0) hGlNext hBL).prod (hAux.prod hpSt)))
            (hP.prod ((mk6 (c 4) (c 0) (c 0) (c 0) (c 0) (c 0)).prod (hAux.prod hpSt)))))))
  have hAdv := PolyTimeLinSpace.iteDecide (hj.natSucc.natLt hN)
    (hP.prod ((mk6 (c 4) (c 0) hi hj.natSucc (c 0) (c 0)).prod (hAux.prod hpSt)))
    (PolyTimeLinSpace.iteDecide (hi1.natLt hN)
      (hP.prod ((mk6 (c 4) (c 0) hi1 (c 0) (c 0) (c 0)).prod (hAux.prod hpSt)))
      (hP.prod ((mk6 (c 5) (c 0) (c 0) (c 0) (c 0) (c 0)).prod (hAux.prod hpSt))))
  let sWp {f : SacRedState × Option Bool → ℕ} (u : PolyTimeLinSpace f encIn encNat) :=
    ((((u.natDiv (c 3)).natDiv (c (mStack + 1))).natDiv (c (mState + 2))).natDiv
      (hn.natAdd (c 2))).natMod (hWin.natPow k)
  have hCl := balancedOrClassify_ptls.comp ((hS.prod hR).prod (hi.prod hj))
  have hS2 := hS.natMul hS
  have ho3 := (c 2).natAdd (hR.natSucc.natMul hS2)
  have hu2 := (hi.natSub (c 2)).natDiv hS
  have hu3 := ((hi.natSub ho3).natDiv hS2).natDiv hS
  have hy3 := ((hi.natSub ho3).natMod hS2).natMod hS
  have hP3StartU2 := pow3VecStart_ptls.comp ((hWin.prod hP3).prod (sWp hu2))
  have hP3StartU3 := pow3VecStart_ptls.comp ((hWin.prod hP3).prod (sWp hu3))
  have hP3StartY3 := pow3VecStart_ptls.comp ((hWin.prod hP3).prod (sWp hy3))
  have hP3Done : PolyTimeLinSpace (fun a => pow3VecDone k (a.1.2.2.2)) encIn encBool :=
    ((c k).natLe ((PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
      PolyTimeLinSpace.fst)).comp hpSt)).of_fun_eq fun _ => rfl
  have hP3Ans : PolyTimeLinSpace (fun a => pow3VecAns (a.1.2.2.2)) encIn encNat :=
    ((PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
      hpSt).of_fun_eq fun _ => rfl
  have hP3Next := (pow3VecNext_ptls k).comp hpSt
  have hBr40 := PolyTimeLinSpace.iteDecide (hCl.eq (c 2))
    (hP.prod ((mk6 (c 4) (c 1) hi hj (c 0) (c 0)).prod (hAux.prod hP3StartU2)))
    (PolyTimeLinSpace.iteDecide (hCl.eq (c 3))
      (hP.prod ((mk6 (c 4) (c 3) hi hj (c 0) (c 0)).prod (hAux.prod hP3StartU3)))
      hAdv)
  have hBr41 := hP3Done.ite
    (hP.prod ((mk6 (c 4) (c 2) hi hj (c 0) (c 0)).prod ((hP3Ans.prod (hpY.prod hInU)).prod hpSt)))
    (hP.prod ((mk6 (c 4) (c 1) hi hj (c 0) (c 0)).prod (hAux.prod hP3Next)))
  have hBr43 := hP3Done.ite
    (hP.prod ((mk6 (c 4) (c 4) hi hj (c 0) (c 0)).prod
      ((hP3Ans.prod (hpY.prod hInU)).prod hP3StartY3)))
    (hP.prod ((mk6 (c 4) (c 3) hi hj (c 0) (c 0)).prod (hAux.prod hP3Next)))
  have hBr44 := hP3Done.ite
    (hP.prod ((mk6 (c 4) (c 5) hi hj (c 0) (c 0)).prod ((hpU.prod (hP3Ans.prod hInU)).prod hpSt)))
    (hP.prod ((mk6 (c 4) (c 4) hi hj (c 0) (c 0)).prod (hAux.prod hP3Next)))
  have hBr45 := hP.prod ((mk6 (c 4) (c 6) hi hj (c 0) (c 0)).prod
    ((hpU.prod (hpY.prod hRep)).prod hpSt))
  have hBr4 := PolyTimeLinSpace.iteDecide (hSub.eq (c 0)) hBr40
    (PolyTimeLinSpace.iteDecide (hSub.eq (c 1)) hBr41
      (PolyTimeLinSpace.iteDecide (hSub.eq (c 2)) hAdv
        (PolyTimeLinSpace.iteDecide (hSub.eq (c 3)) hBr43
          (PolyTimeLinSpace.iteDecide (hSub.eq (c 4)) hBr44
            (PolyTimeLinSpace.iteDecide (hSub.eq (c 5)) hBr45 hAdv)))))
  have hBr5 := PolyTimeLinSpace.iteDecide (hi1.natLt hN)
    (hP.prod ((mk6 (c 5) (c 0) hi1 (c 0) (c 0) (c 0)).prod (hAux.prod hpSt)))
    (hP.prod ((mk6 (c 6) (c 0) (c 0) (c 0) (c 0) (c 0)).prod (hAux.prod hpSt)))
  refine (PolyTimeLinSpace.iteDecide (hStg.eq (c 0)) hBr0
    (PolyTimeLinSpace.iteDecide (hStg.eq (c 1)) hBr1
      (PolyTimeLinSpace.iteDecide (hStg.eq (c 2)) hBr2
        (PolyTimeLinSpace.iteDecide (hStg.eq (c 3)) hBr3
          (PolyTimeLinSpace.iteDecide (hStg.eq (c 4)) hBr4
            (PolyTimeLinSpace.iteDecide (hStg.eq (c 5)) hBr5 hSt)))))).of_fun_eq fun p => ?_
  rcases p with ⟨⟨⟨⟨n, s, P3, R, S, N⟩, ⟨stID, bN, bL⟩⟩,
    ⟨⟨stg, sub, i, j, cur, bR⟩, ⟨pU, pY, iU⟩, pSt⟩⟩, rep⟩
  unfold sacRedNext
  dsimp only
  by_cases h0 : stg = 0
  · subst h0; cases rep <;> rfl
  · simp only [h0, ↓reduceIte]
    by_cases h1 : stg = 1
    · subst h1; rfl
    · simp only [h1, ↓reduceIte]
      by_cases h2 : stg = 2
      · subst h2; rfl
      · simp only [h2, ↓reduceIte]
        by_cases h3 : stg = 3
        · subst h3; rfl
        · simp only [h3, ↓reduceIte]
          by_cases h4 : stg = 4
          · subst h4
            by_cases hs0 : sub = 0
            · subst hs0; simp only [↓reduceIte]; unfold sacAdvOr
              split_ifs <;> rfl
            · simp only [hs0, ↓reduceIte]
              by_cases hs1 : sub = 1
              · subst hs1; rfl
              · simp only [hs1, ↓reduceIte]
                by_cases hs2 : sub = 2
                · subst hs2; unfold sacAdvOr; split_ifs <;> rfl
                · simp only [hs2, ↓reduceIte]
                  by_cases hs3 : sub = 3
                  · subst hs3; rfl
                  · simp only [hs3, ↓reduceIte]
                    by_cases hs4 : sub = 4
                    · subst hs4; rfl
                    · simp only [hs4, ↓reduceIte]
                      by_cases hs5 : sub = 5
                      · subst hs5; rfl
                      · simp only [hs5, ↓reduceIte]; unfold sacAdvOr; split_ifs <;> rfl
          · simp only [h4, ↓reduceIte]

theorem sacRedHalted_ptls :
    PolyTimeLinSpace sacRedHalted encSacRedState encBool :=
  ((PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd)).eq
    (.const 6)).of_fun_eq fun _ => rfl

end SacHardPTLS

/-! ### 3. Generic `QueryMachine` Trace Calculus and Correctness of `sacRedQM` -/

section SacHardTrace

/-- Exact unhalted `t`-step trace of `M` on `w` from `s₁` to `s₂` emitting `out`, with every
visited state encoded in length `≤ Smax`. -/
@[expose] def QMTrace {σ : Type} (M : QueryMachine σ) (w : List Bool) (encS : σ ↪ List Bool)
    (Smax : ℕ) (s₁ s₂ : σ) (out : List Bool) (t : ℕ) : Prop :=
  M.runFrom w s₁ t = s₂ ∧
  (∀ i < t, M.halted (M.runFrom w s₁ i) = false) ∧
  (∀ i ≤ t, (encS (M.runFrom w s₁ i)).length ≤ Smax) ∧
  ((List.range t).map fun i => M.emit (M.runFrom w s₁ i, M.read w (M.runFrom w s₁ i))).flatten =
    out

theorem QMTrace.refl {σ : Type} {M : QueryMachine σ} {w : List Bool} {encS : σ ↪ List Bool}
    {Smax : ℕ} {s : σ} (hsz : (encS s).length ≤ Smax) :
    QMTrace M w encS Smax s s [] 0 :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun i hi => by
    have : i = 0 := Nat.eq_zero_of_le_zero hi; subst this; exact hsz, rfl⟩

theorem QMTrace.step {σ : Type} {M : QueryMachine σ} {w : List Bool} {encS : σ ↪ List Bool}
    {Smax t : ℕ} {s₁ s₂ s₃ : σ} {e out : List Bool}
    (hh : M.halted s₁ = false) (hsz : (encS s₁).length ≤ Smax)
    (hn : M.next (s₁, M.read w s₁) = s₂) (he : M.emit (s₁, M.read w s₁) = e)
    (hrest : QMTrace M w encS Smax s₂ s₃ out t) :
    QMTrace M w encS Smax s₁ s₃ (e ++ out) (t + 1) := by
  have hstep : M.runFrom w s₁ 1 = s₂ := by simp [QueryMachine.runFrom, QueryMachine.step, hh, hn]
  have hshift : ∀ i, M.runFrom w s₁ (i + 1) = M.runFrom w s₂ i := fun i => by
    rw [Nat.add_comm i 1, QueryMachine.runFrom_add, hstep]
  refine ⟨by rw [hshift]; exact hrest.1, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · cases i with
    | zero => exact hh
    | succ i => rw [hshift]; exact hrest.2.1 i (by omega)
  · cases i with
    | zero => exact hsz
    | succ i => rw [hshift]; exact hrest.2.2.1 i (by omega)
  · rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons]
    simp only [QueryMachine.runFrom_zero, he, List.map_map]
    congr 1
    rw [← hrest.2.2.2]
    congr 1
    exact List.map_congr_left fun i _ => by simp only [Function.comp_apply, hshift]

theorem QMTrace.trans {σ : Type} {M : QueryMachine σ} {w : List Bool} {encS : σ ↪ List Bool}
    {Smax t₁ t₂ : ℕ} {s₁ s₂ s₃ : σ} {out₁ out₂ : List Bool}
    (h1 : QMTrace M w encS Smax s₁ s₂ out₁ t₁) (h2 : QMTrace M w encS Smax s₂ s₃ out₂ t₂) :
    QMTrace M w encS Smax s₁ s₃ (out₁ ++ out₂) (t₁ + t₂) := by
  refine ⟨by rw [QueryMachine.runFrom_add, h1.1, h2.1], fun i hi => ?_, fun i hi => ?_, ?_⟩
  · by_cases hlt : i < t₁
    · exact h1.2.1 i hlt
    · rw [show i = t₁ + (i - t₁) by omega, QueryMachine.runFrom_add, h1.1]
      exact h2.2.1 (i - t₁) (by omega)
  · by_cases hle : i ≤ t₁
    · exact h1.2.2.1 i hle
    · rw [show i = t₁ + (i - t₁) by omega, QueryMachine.runFrom_add, h1.1]
      exact h2.2.2.1 (i - t₁) (by omega)
  · rw [List.range_add, List.map_append, List.flatten_append, h1.2.2.2]
    congr 1
    rw [List.map_map, ← h2.2.2.2]
    congr 1
    exact List.map_congr_left fun i _ => by
      simp only [Function.comp_apply, QueryMachine.runFrom_add, h1.1]

theorem sacRed_state_len_le {B : ℕ} (hB1 : 1 ≤ B) (st : SacRedState)
    (hAll : ∀ z ∈ ([st.1.1.1, st.1.1.2.1, st.1.1.2.2.1, st.1.1.2.2.2.1, st.1.1.2.2.2.2.1,
        st.1.1.2.2.2.2.2, st.1.2.1, st.1.2.2.1, st.1.2.2.2,
        st.2.1.1, st.2.1.2.1, st.2.1.2.2.1, st.2.1.2.2.2.1, st.2.1.2.2.2.2.1, st.2.1.2.2.2.2.2,
        st.2.2.1.1, st.2.2.1.2.1,
        st.2.2.2.1.1, st.2.2.2.1.2.1, st.2.2.2.1.2.2,
        st.2.2.2.2.1.1, st.2.2.2.2.1.2.1, st.2.2.2.2.1.2.2,
        st.2.2.2.2.2.1, st.2.2.2.2.2.2] : List ℕ), z ≤ B) :
    (encSacRedState st).length ≤ 256 * (Nat.log2 B + 1) + 256 := by
  have h1 : ∀ z ≤ B, (encNat z).length ≤ Nat.log2 B + 1 := fun z hz =>
    (length_encNat_le_of_le hz).trans (length_encNat_le_log2_succ B)
  have hm : ∀ z ∈ ([st.1.1.1, st.1.1.2.1, st.1.1.2.2.1, st.1.1.2.2.2.1, st.1.1.2.2.2.2.1,
      st.1.1.2.2.2.2.2, st.1.2.1, st.1.2.2.1, st.1.2.2.2,
      st.2.1.1, st.2.1.2.1, st.2.1.2.2.1, st.2.1.2.2.2.1, st.2.1.2.2.2.2.1, st.2.1.2.2.2.2.2,
      st.2.2.1.1, st.2.2.1.2.1,
      st.2.2.2.1.1, st.2.2.2.1.2.1, st.2.2.2.1.2.2,
      st.2.2.2.2.1.1, st.2.2.2.2.1.2.1, st.2.2.2.2.1.2.2,
      st.2.2.2.2.2.1, st.2.2.2.2.2.2] : List ℕ), (encNat z).length ≤ Nat.log2 B + 1 :=
    fun z hz => h1 z (hAll z hz)
  have hOpt : (encOption encBool st.2.2.1.2.2).length ≤ 3 := by
    rcases st.2.2.1.2.2 with _ | b
    · decide
    · cases b <;> decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    c18, c19, c20, c21, c22, c23, c24, c25⟩ := hm
  rcases st with ⟨⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨a7, a8, a9⟩⟩,
    ⟨⟨a10, a11, a12, a13, a14, a15⟩, ⟨a16, a17, aOpt⟩,
      ⟨⟨a18, a19, a20⟩, ⟨a21, a22, a23⟩, ⟨a24, a25⟩⟩⟩⟩
  simp only [encSacRedState, encSacRedParams, encSacRedWork, encPow3VecState_apply,
    length_encPair] at *
  have _ := hB1
  omega

theorem log2_halving_loop {σ : Type} {M : QueryMachine σ} {w : List Bool}
    {encS : σ ↪ List Bool} {Smax : ℕ}
    (mk : ℕ → ℕ → σ)
    (v0 : ℕ)
    (hstep : ∀ i j, 1 < i → M.halted (mk i j) = false ∧
      M.next (mk i j, M.read w (mk i j)) = mk (i / 2) (j + 1) ∧
      M.emit (mk i j, M.read w (mk i j)) = [])
    (hsz : ∀ i j, i ≤ v0 → j ≤ Nat.log2 v0 + 1 → (encS (mk i j)).length ≤ Smax) :
    ∃ t, QMTrace M w encS Smax (mk v0 1) (mk (if v0 = 0 then 0 else 1) (Nat.log2 v0 + 1)) [] t := by
  have hgen : ∀ (v j : ℕ), v ≤ v0 → j + Nat.log2 v = Nat.log2 v0 + 1 →
      ∃ t, QMTrace M w encS Smax (mk v j)
        (mk (if v = 0 then 0 else 1) (Nat.log2 v0 + 1)) [] t := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro j hv hj
      by_cases hgt : 1 < v
      · have hlt : v / 2 < v := Nat.div_lt_self (by omega) (by decide)
        have hlg : Nat.log2 v = Nat.log2 (v / 2) + 1 := by
          rw [Nat.log2_def]; simp only [show 2 ≤ v by omega, ↓reduceIte]
        have hpos2 : v / 2 ≠ 0 := by omega
        obtain ⟨t, ht⟩ := ih (v / 2) hlt (j + 1) (hlt.le.trans hv) (by omega)
        obtain ⟨hh, hn, he⟩ := hstep v j hgt
        have hsz0 := hsz v j hv (by omega)
        have htr := ht.step hh hsz0 hn he
        simp only [show v ≠ 0 by omega, hpos2, ↓reduceIte, List.nil_append] at htr ⊢
        exact ⟨t + 1, htr⟩
      · have hv01 : v = 0 ∨ v = 1 := by omega
        have hlg0 : Nat.log2 v = 0 := by rcases hv01 with rfl | rfl <;> simp
        have hjEq : j = Nat.log2 v0 + 1 := by omega
        subst hjEq
        have hvEq : (if v = 0 then 0 else 1) = v := by rcases hv01 with rfl | rfl <;> rfl
        rw [hvEq]
        exact ⟨0, QMTrace.refl (hsz v (Nat.log2 v0 + 1) hv le_rfl)⟩
  exact hgen v0 1 le_rfl (by omega)

theorem frame_encNat_bits (cur : ℕ) :
    frame (encNat cur) =
      if 0 < cur then [true, decide (cur % 2 = 1)] ++ frame (encNat (cur / 2)) else [false] := by
  by_cases h0 : cur = 0
  · subst h0; simp [encNat_apply, frame]
  · have hpos : 0 < cur := Nat.pos_of_ne_zero h0
    simp only [hpos, ↓reduceIte, encNat_apply]
    rcases Nat.even_or_odd' cur with ⟨m, rfl | rfl⟩
    · have hm0 : m ≠ 0 := by omega
      rw [Nat.bit0_bits m hm0]
      simp [frame, show (2 * m) % 2 = 0 by omega]
    · rw [Nat.bit1_bits m]
      simp [frame, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

theorem encodeHashWord_succ (w v : ℕ) :
    encodeHashWord (w + 1) v = [decide (v % 2 = 1)] ++ encodeHashWord w (v / 2) := by
  dsimp only [encodeHashWord_eq]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [List.singleton_append, List.cons.injEq]
  constructor
  · rcases Nat.even_or_odd' v with ⟨m, rfl | rfl⟩ <;> simp [Nat.testBit_zero]
  · refine List.map_congr_left fun i _ => ?_
    simp [Nat.testBit_succ]

theorem surface_inputSymbol_eq_read {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (input : List Bool) (s : ℕ) (u : Fin (surfCard mStack mState k input.length s)) :
    let ipU := surfIP mStack mState input.length u.val
    input[if 0 < ipU ∧ ipU ≤ input.length then ipU - 1 else input.length]? =
      ((surfaceEquivFin eStack eState input s).symm u).inputSymbol := by
  intro ipU
  have hfu := (surfaceEquivFin_symm_fields eStack eState input s u).2.2.2.1
  set b := (surfaceEquivFin eStack eState input s).symm u
  change input[if 0 < ipU ∧ ipU ≤ input.length then ipU - 1 else input.length]? =
    b.toSurface.inputSymbol
  unfold SurfaceCfg.inputSymbol
  dsimp only [BoundedSurfaceCfg.toSurface]
  have hipLt : b.inputPos.val < input.length + 2 := b.inputPos.isLt
  have hipEq : ipU = b.inputPos.val := hfu.symm
  by_cases h0 : b.inputPos = 0
  · have hv0 : ipU = 0 := by rw [hipEq, h0]; rfl
    simp [h0, hv0]
  · have hvPos : 0 < ipU := by
      rw [hipEq]; exact Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
    by_cases hEnd : b.inputPos.val = input.length + 1
    · have hvEnd : ipU = input.length + 1 := by omega
      simp [h0, hEnd, hvEnd]
    · have hvLe : ipU ≤ input.length := by omega
      simp only [h0, hEnd, hvPos, hvLe, and_self, ↓reduceIte, ↓reduceDIte]
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [hipEq]
      rfl

/-- Bound on all 8 scalar fields of a `Pow3VecState`. -/
@[expose] def Pow3Bound (B : ℕ) (pSt : Pow3VecState) : Prop :=
  pSt.1.1 ≤ B ∧ pSt.1.2.1 ≤ B ∧ pSt.1.2.2 ≤ B ∧ pSt.2.1.1 ≤ B ∧
  pSt.2.1.2.1 ≤ B ∧ pSt.2.1.2.2 ≤ B ∧ pSt.2.2.1 ≤ B ∧ pSt.2.2.2 ≤ B

theorem Pow3Bound_iff (B : ℕ) (pSt : Pow3VecState) :
    Pow3Bound B pSt ↔
      pSt.1.1 ≤ B ∧ pSt.1.2.1 ≤ B ∧ pSt.1.2.2 ≤ B ∧ pSt.2.1.1 ≤ B ∧
      pSt.2.1.2.1 ≤ B ∧ pSt.2.1.2.2 ≤ B ∧ pSt.2.2.1 ≤ B ∧ pSt.2.2.2 ≤ B := Iff.rfl

theorem pow3Vec_qmTrace {σ : Type} {M : QueryMachine σ} {w : List Bool}
    {encS : σ ↪ List Bool} {Smax k W P3 wpCode B : ℕ}
    (mk : Pow3VecState → σ)
    (hW : 0 < W) (hP3 : P3 = 3 ^ W) (h1B : 1 ≤ B) (hBW : W ≤ B) (hBP : P3 ≤ B)
    (hBk : k ≤ B) (hBwp : wpCode ≤ B) (hBPk : P3 ^ k ≤ B)
    (hsz : ∀ pSt, Pow3Bound B pSt → (encS (mk pSt)).length ≤ Smax)
    (hstep : ∀ pSt, pow3VecDone k pSt = false →
      M.halted (mk pSt) = false ∧
      M.next (mk pSt, M.read w (mk pSt)) = mk (pow3VecNext k pSt) ∧
      M.emit (mk pSt, M.read w (mk pSt)) = []) :
    ∃ t pEnd, QMTrace M w encS Smax (mk (pow3VecStart W P3 wpCode)) (mk pEnd) [] t ∧
      pow3VecDone k pEnd = true ∧ pow3VecAns pEnd = pow3VecCode k W P3 wpCode ∧
      Pow3Bound B pEnd := by
  have hP3_pos : 0 < P3 := by rw [hP3]; positivity
  have hInner : ∀ (rem j idx wpRem acc : ℕ), idx < k → wpRem ≤ wpCode →
      j + rem = wpRem % W → acc ≤ P3 ^ idx →
      ∃ t, QMTrace M w encS Smax
        (mk ((W, P3, idx), (wpRem, rem, 3 ^ j), (P3 ^ idx, acc)))
        (mk ((W, P3, idx), (wpRem, 0, 3 ^ (wpRem % W)), (P3 ^ idx, acc))) [] t := by
    intro rem
    induction rem with
    | zero =>
      intro j idx wpRem acc hidx hwp hj hacc
      have hjEq : j = wpRem % W := by omega
      subst hjEq
      have hPk_i : P3 ^ idx ≤ B := (Nat.pow_le_pow_right hP3_pos hidx.le).trans hBPk
      have h3Le : 3 ^ (wpRem % W) ≤ P3 := by
        rw [hP3]; exact Nat.pow_le_pow_right (by decide) (Nat.mod_lt wpRem hW).le
      exact ⟨0, QMTrace.refl (hsz _ ⟨hBW, hBP, hidx.le.trans hBk, hwp.trans hBwp,
        Nat.zero_le B, h3Le.trans hBP, hPk_i, hacc.trans hPk_i⟩)⟩
    | succ r ih =>
      intro j idx wpRem acc hidx hwp hj hacc
      obtain ⟨t, ht⟩ := ih (j + 1) idx wpRem acc hidx hwp (by omega) hacc
      have hPk_i : P3 ^ idx ≤ B := (Nat.pow_le_pow_right hP3_pos hidx.le).trans hBPk
      have h3Le : 3 ^ j ≤ P3 := by
        rw [hP3]; exact Nat.pow_le_pow_right (by decide) (by have := Nat.mod_lt wpRem hW; omega)
      have hdone : pow3VecDone k ((W, P3, idx), (wpRem, r + 1, 3 ^ j), (P3 ^ idx, acc)) =
          false := by
        simp [pow3VecDone_eq, show ¬ k ≤ idx by omega]
      obtain ⟨hh, hn, he⟩ := hstep _ hdone
      have hnxt : pow3VecNext k ((W, P3, idx), (wpRem, r + 1, 3 ^ j), (P3 ^ idx, acc)) =
          ((W, P3, idx), (wpRem, r, 3 ^ (j + 1)), (P3 ^ idx, acc)) := by
        simp [pow3VecNext_eq, show ¬ k ≤ idx by omega, pow_succ, mul_comm]
      rw [hnxt] at hn
      have hsz0 := hsz ((W, P3, idx), (wpRem, r + 1, 3 ^ j), (P3 ^ idx, acc))
        ⟨hBW, hBP, hidx.le.trans hBk, hwp.trans hBwp,
          (by have := Nat.mod_lt wpRem hW; omega : r + 1 ≤ B), h3Le.trans hBP, hPk_i,
          hacc.trans hPk_i⟩
      exact ⟨t + 1, by simpa only [List.nil_append] using ht.step hh hsz0 hn he⟩
  have hOuter : ∀ (remK idx wpRem acc : ℕ), idx + remK = k → wpRem ≤ wpCode →
      acc ≤ P3 ^ idx → acc + P3 ^ idx * pow3VecCode remK W P3 wpRem = pow3VecCode k W P3 wpCode →
      ∃ t pEnd, QMTrace M w encS Smax
        (mk ((W, P3, idx), (wpRem, wpRem % W, 1), (P3 ^ idx, acc))) (mk pEnd) [] t ∧
        pow3VecDone k pEnd = true ∧ pow3VecAns pEnd = pow3VecCode k W P3 wpCode ∧
        Pow3Bound B pEnd := by
    intro remK
    induction remK with
    | zero =>
      intro idx wpRem acc hidx hwp hacc hinv
      have hkEq : idx = k := by omega
      subst hkEq
      have haccEq : acc = pow3VecCode idx W P3 wpCode := by simpa [pow3VecCode_zero] using hinv
      have hbd : Pow3Bound B ((W, P3, idx), (wpRem, wpRem % W, 1), (P3 ^ idx, acc)) :=
        ⟨hBW, hBP, hBk, hwp.trans hBwp, (Nat.mod_lt wpRem hW).le.trans hBW, h1B, hBPk,
          hacc.trans hBPk⟩
      exact ⟨0, _, QMTrace.refl (hsz _ hbd), by simp [pow3VecDone_eq], haccEq, hbd⟩
    | succ r ih =>
      intro idx wpRem acc hidx hwp hacc hinv
      have hidxLt : idx < k := by omega
      have hmodLt : wpRem % W < W := Nat.mod_lt wpRem hW
      set wpNext := wpRem / W
      set accNext := acc + 3 ^ (wpRem % W) * P3 ^ idx
      have haccNextLe : accNext ≤ P3 ^ (idx + 1) := by
        rw [pow_succ]
        have h3lt : 3 ^ (wpRem % W) + 1 ≤ P3 := by
          rw [hP3]; exact Nat.pow_lt_pow_right (by decide) hmodLt
        calc acc + 3 ^ (wpRem % W) * P3 ^ idx
            ≤ P3 ^ idx + 3 ^ (wpRem % W) * P3 ^ idx := Nat.add_le_add_right hacc _
          _ = (3 ^ (wpRem % W) + 1) * P3 ^ idx := by ring
          _ ≤ P3 * P3 ^ idx := Nat.mul_le_mul_right _ h3lt
          _ = P3 ^ idx * P3 := by ring
      have hinvNext : accNext + P3 ^ (idx + 1) * pow3VecCode r W P3 wpNext =
          pow3VecCode k W P3 wpCode := by
        rw [← hinv]; simp only [accNext, pow3VecCode_succ, wpNext, pow_succ]; ring
      obtain ⟨t2, pEnd, hTr2, hD2, hA2, hB2⟩ :=
        ih (idx + 1) wpNext accNext (by omega) ((Nat.div_le_self wpRem W).trans hwp)
          haccNextLe hinvNext
      obtain ⟨t1, hTr1⟩ := hInner (wpRem % W) 0 idx wpRem acc hidxLt hwp (by omega) hacc
      have hPk_i : P3 ^ idx ≤ B := (Nat.pow_le_pow_right hP3_pos hidxLt.le).trans hBPk
      have h3Le : 3 ^ (wpRem % W) ≤ P3 := by
        rw [hP3]; exact Nat.pow_le_pow_right (by decide) hmodLt.le
      have hdone : pow3VecDone k ((W, P3, idx), (wpRem, 0, 3 ^ (wpRem % W)), (P3 ^ idx, acc)) =
          false := by simp [pow3VecDone_eq, show ¬ k ≤ idx by omega]
      obtain ⟨hh, hn, he⟩ := hstep _ hdone
      have hnxt : pow3VecNext k ((W, P3, idx), (wpRem, 0, 3 ^ (wpRem % W)), (P3 ^ idx, acc)) =
          ((W, P3, idx + 1), (wpNext, wpNext % W, 1), (P3 ^ (idx + 1), accNext)) := by
        simp [pow3VecNext_eq, show ¬ k ≤ idx by omega, wpNext, accNext, pow_succ]
      rw [hnxt] at hn
      have hsz0 := hsz ((W, P3, idx), (wpRem, 0, 3 ^ (wpRem % W)), (P3 ^ idx, acc))
        ⟨hBW, hBP, hidxLt.le.trans hBk, hwp.trans hBwp, Nat.zero_le B,
          h3Le.trans hBP, hPk_i, hacc.trans hPk_i⟩
      have hStep := hTr2.step hh hsz0 hn he
      simp only [List.nil_append] at hStep
      exact ⟨t1 + (t2 + 1), pEnd, by simpa only [List.nil_append, pow_zero] using hTr1.trans hStep,
        hD2, hA2, hB2⟩
  simpa only [pow3VecStart_eq, pow_zero] using hOuter k 0 wpCode 0 (by omega) le_rfl (by simp)
    (by simp)

theorem sacHdrVal_le {N bitsN R bitsLay B idx : ℕ}
    (hN : N ≤ B) (hBN : bitsN ≤ B) (h2R : 2 * R + 4 ≤ B) (hBL : bitsLay ≤ B) (h2 : 2 ≤ B) :
    sacHdrVal N bitsN R bitsLay idx ≤ B := by
  unfold sacHdrVal
  by_cases h0 : idx = 0 <;> simp only [h0, ↓reduceIte]
  · exact hN
  by_cases h1 : idx = 1 <;> simp only [h1, ↓reduceIte]
  · exact hBN
  by_cases h2' : idx = 2 <;> simp only [h2', ↓reduceIte]
  · exact h2R
  by_cases h3 : idx = 3 <;> simp only [h3, ↓reduceIte]
  · exact hBL
  by_cases h4 : idx = 4 <;> simp only [h4, ↓reduceIte]
  · exact h2R
  by_cases h5 : idx = 5 <;> simp only [h5, ↓reduceIte]
  · exact h2
  by_cases h6 : idx = 6 <;> simp only [h6, ↓reduceIte]
  · exact (Nat.sub_le N 1).trans hN
  by_cases h7 : idx = 7 <;> simp only [h7, ↓reduceIte]
  · exact Nat.zero_le B
  by_cases h8 : idx = 8 <;> simp only [h8, ↓reduceIte]
  · exact (by decide : 1 ≤ 2).trans h2
  exact Nat.zero_le B

theorem sacRed_hSzF {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt : ℕ) (x : List Bool) :
    let n := x.length
    let s := cSpace * (Nat.log2 n + 1)
    let P3 := 3 ^ (2 * s + 1)
    let tVal := At * (n + 1) ^ Dt
    let R := compiledRounds tVal
    let S := surfCard mStack mState k n s
    let N := balancedGateCount S R
    let B := N + P3 ^ k + P3 + 4 * tVal + k + 20
    let Smax := 256 * (Nat.log2 B + 1) + 256
    let paramsF : SacRedParams :=
      ((n, s, P3, R, S, N), (initSurfaceCode mStack mState k n s (eState M.q₀).val,
        Nat.log2 N + 1, Nat.log2 (2 * R + 4) + 1))
    ∀ (stg sub i j cur bR pU pY : ℕ) (iU : Option Bool) (pSt : Pow3VecState),
      stg ≤ B → sub ≤ B → i ≤ B → j ≤ B → cur ≤ B → bR ≤ B → pU ≤ B → pY ≤ B →
      Pow3Bound B pSt →
      (encSacRedState (paramsF, ((stg, sub, i, j, cur, bR), (pU, pY, iU), pSt))).length ≤ Smax := by
  intro n s P3 tVal R S N B Smax paramsF stg sub i j cur bR pU pY iU pSt h1 h2 h3 h4 h5 h6 h7 h8
    hp
  have hnS : n + 2 ≤ S := n_add_two_le_surfCard mStack mState k n s
  have hSN : S + 3 ≤ N := le_balancedGateCount S R
  have hP3pos : 0 < P3 := Nat.pow_pos (by decide)
  have hB1 : 1 ≤ B := by omega
  have hS_B : S ≤ B := by omega
  have hN_B : N ≤ B := by omega
  have hn_B : n ≤ B := by omega
  have hP3_B : P3 ≤ B := by omega
  have hW_P3 : 2 * s + 1 ≤ P3 :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) _)
  have hs_B : s ≤ B := by omega
  have hR_le_N : 2 * R + 4 ≤ N := by
    have hS2 : 4 ≤ S * S := by nlinarith
    have h1' : 2 + (R + 1) * (S * S) ≤ N := by dsimp only [N]; unfold balancedGateCount; omega
    have h2' : (R + 1) * 4 ≤ (R + 1) * (S * S) := Nat.mul_le_mul_left _ hS2
    omega
  have hR_B : R ≤ B := by omega
  have hStartLt : initSurfaceCode mStack mState k n s (eState M.q₀).val < S := by
    dsimp only [n]
    rw [← surfaceEquivFin_init M eStack eState x s]
    exact (surfaceEquivFin eStack eState x s (initBoundedSurface M.withEmptyStackHalt x s)).isLt
  have hStart_B : initSurfaceCode mStack mState k n s (eState M.q₀).val ≤ B :=
    hStartLt.le.trans hS_B
  have hBN_B : Nat.log2 N + 1 ≤ B := by have := Nat.log2_le_self N; omega
  have hBL_B : Nat.log2 (2 * R + 4) + 1 ≤ B := by have := Nat.log2_le_self (2 * R + 4); omega
  exact sacRed_state_len_le hB1 _ (by
    intro z hz
    simp only [paramsF, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn_B
    · exact hs_B
    · exact hP3_B
    · exact hR_B
    · exact hS_B
    · exact hN_B
    · exact hStart_B
    · exact hBN_B
    · exact hBL_B
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2.1
    · exact hp.2.2.2.2.1
    · exact hp.2.2.2.2.2.1
    · exact hp.2.2.2.2.2.2.1
    · exact hp.2.2.2.2.2.2.2)

end SacHardTrace

end Papers.arxiv_2512_09374
