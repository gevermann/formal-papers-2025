module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00680.BSSArithLayout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial System Construction and Step Evaluation for BSS-to-`QPS⁰` Arithmetization

This module builds the degree-`≤ 2` rational polynomial systems `arithmetizeBSSCore` and
`arithmetizeBSS` over the layout of `BSSArithLayout`, together with one-hot sum-collapse lemmas
and semantic evaluation characterizations (`eval_stepState_rhs`, `eval_stepHead_rhs`,
`eval_stepReg_rhs`, `eval_stepQlen_rhs`) used by `BSSArithSound` and `BSSArith`.

## Main definitions

* `Papers.arxiv_2502_00680.initPolys`, `stepAuxPolys`, `stepOraclePolys`, `stepStatePolys`,
  `stepHeadPolys`, `stepRegPolys`, `stepTapePolys`, `stepQueryTransPolys`, `stepPolys`
* `Papers.arxiv_2502_00680.arithmetizeBSSCore`, `Papers.arxiv_2502_00680.arithmetizeBSS`

## Main results

* `Papers.arxiv_2502_00680.eval_stepState_rhs`, `eval_stepHead_rhs`, `eval_stepReg_rhs`,
  `eval_stepQlen_rhs`
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Arithmetization construction (`arithmetizeBSSCore` and `arithmetizeBSS`) -/

/-- Indexed instruction list `(i, M.code[i])` for `i < M.code.length`. -/
@[expose] def indexedCode (M : RationalBSSMachine) : List (ℕ × BSSInstr ℚ) :=
  (List.range M.code.length).filterMap fun i =>
    match M.code[i]? with
    | some inst => some (i, inst)
    | none => none

/-- Initial (`t = 0`) constraints leaving `tape(0, 1) .. tape(0, n)` free. -/
@[expose] def initPolys (L : ArithLayout) : List QuadPoly :=
  ((List.range L.S).map fun s =>
      qpConst (L.vState 0 s) (if s = clampPC L.C 0 then 1 else 0)) ++
  ((List.range L.H).map fun h =>
      qpConst (L.vHead 0 h) (if h = 0 then 1 else 0)) ++
  ((List.range L.R).map fun r => qpConst (L.vReg 0 r) 0) ++
  [qpConst (L.vTape 0 0) (L.n : ℚ)] ++
  ((List.range L.W).filterMap fun j =>
      if L.n < j then some (qpConst (L.vTape 0 j) 0) else none) ++
  ((List.range L.Q).map fun q =>
      qpConst (L.vQlen 0 q) (if q = 0 then 1 else 0)) ++
  ((List.range L.Q).map fun q => qpConst (L.vQtape 0 q) 0)

/-- Per-step auxiliary scalar constraints at step `t < T`. -/
@[expose] def stepAuxPolys (M : RationalBSSMachine) (L : ArithLayout) (t : ℕ) : List QuadPoly :=
  let ic := indexedCode M
  let divDenQuad := ic.filterMap fun p => match p.2 with
    | .div _ _ b _ => some ((L.vState t p.1, L.vReg t b), (1 : ℚ))
    | _ => none
  let divNumQuad := ic.filterMap fun p => match p.2 with
    | .div _ a _ _ => some ((L.vState t p.1, L.vReg t a), (1 : ℚ))
    | _ => none
  let mulAQuad := ic.filterMap fun p => match p.2 with
    | .mul _ a _ _ => some ((L.vState t p.1, L.vReg t a), (1 : ℚ))
    | _ => none
  let mulBQuad := ic.filterMap fun p => match p.2 with
    | .mul _ _ b _ => some ((L.vState t p.1, L.vReg t b), (1 : ℚ))
    | _ => none
  let headValQuad := (List.range L.H).map fun h => ((L.vHead t h, L.vTape t h), (1 : ℚ))
  let witValQuad := (List.range L.H).map fun h => ((L.vHead t h, L.vWit h), (1 : ℚ))
  let storeValQuad := ic.filterMap fun p => match p.2 with
    | .store r _ => some ((L.vState t p.1, L.vReg t r), (1 : ℚ))
    | _ => none
  let brValQuad := ic.filterMap fun p => match p.2 with
    | .branchGe r _ _ => some ((L.vState t p.1, L.vReg t r), (1 : ℚ))
    | _ => none
  let pushValQuad := ic.filterMap fun p => match p.2 with
    | .queryPush r _ => some ((L.vState t p.1, L.vReg t r), (1 : ℚ))
    | _ => none
  let pBr1 : QuadPoly :=
    ⟨0, [(L.vAux t aBrVal, -1)],
      [((L.vAux t aBrGe, L.vAux t aBrVal), 2), ((L.vAux t aBrSq, L.vAux t aBrSq), -1)]⟩
  let pBr2 : QuadPoly :=
    ⟨-1, [(L.vAux t aBrGe, 1)], [((L.vAux t aBrSq, L.vAux t aBrInv), 1)]⟩
  let divWPolys := (List.range L.R).map fun r =>
    let qTerms := ic.filterMap fun p => match p.2 with
      | .div d _ _ _ => if d = r then some ((L.vState t p.1, L.vAux t aDivOk), (1 : ℚ)) else none
      | _ => none
    qpAssign (L.vDivW t r) 0 [] qTerms
  let doStPolys := (List.range L.H).map fun h =>
    let qTerms := ic.filterMap fun p => match p.2 with
      | .store _ _ => some ((L.vState t p.1, L.vHead t h), (1 : ℚ))
      | _ => none
    qpAssign (L.vDoSt t h) 0 [] qTerms
  let doPuPolys := (List.range L.Q).map fun q =>
    let qTerms := ic.filterMap fun p => match p.2 with
      | .queryPush _ _ => some ((L.vState t p.1, L.vQlen t q), (1 : ℚ))
      | _ => none
    qpAssign (L.vDoPu t q) 0 [] qTerms
  [ qpAssign (L.vAux t aDivDen) 0 [] divDenQuad,
    qpAssign (L.vAux t aDivNum) 0 [] divNumQuad,
    qpBool (L.vAux t aDivOk),
    qpMulEq (L.vAux t aDivDen) (L.vAux t aDivInv) (L.vAux t aDivOk),
    qpComplMulZero (L.vAux t aDivOk) (L.vAux t aDivDen),
    qpMulEq (L.vAux t aDivNum) (L.vAux t aDivInv) (L.vAux t aDivQuot),
    qpAssign (L.vAux t aMulA) 0 [] mulAQuad,
    qpAssign (L.vAux t aMulB) 0 [] mulBQuad,
    qpMulEq (L.vAux t aMulA) (L.vAux t aMulB) (L.vAux t aMulProd),
    qpAssign (L.vAux t aHeadVal) 0 [] headValQuad,
    qpAssign (L.vAux t aWitVal) 0 [] witValQuad,
    qpAssign (L.vAux t aStoreVal) 0 [] storeValQuad,
    qpAssign (L.vAux t aBrVal) 0 [] brValQuad,
    qpBool (L.vAux t aBrGe),
    pBr1,
    pBr2,
    qpAssign (L.vAux t aPushVal) 0 [] pushValQuad ] ++
  divWPolys ++ doStPolys ++ doPuPolys

/-- Oracle query schedule verification constraints at step `t < T`. -/
@[expose] def stepOraclePolys (M : RationalBSSMachine) (L : ArithLayout)
    (spec : StepQuerySpec) (t : ℕ) : List QuadPoly :=
  let oraclePCs := (indexedCode M).filterMap fun p => match p.2 with
    | .queryOracle _ _ => some p.1
    | _ => none
  match spec with
  | .bitQuery b _ =>
    if b.length < L.Q then
      let pLen : QuadPoly :=
        ⟨0, oraclePCs.map fun i => (L.vState t i, (1 : ℚ)),
          oraclePCs.map fun i => ((L.vState t i, L.vQlen t b.length), (-1 : ℚ))⟩
      let pBits := (List.range b.length).map fun j =>
        let bit : ℚ := if b.getD j false then 1 else 0
        ⟨0, oraclePCs.map fun i => (L.vState t i, -bit),
          oraclePCs.map fun i => ((L.vState t i, L.vQtape t j), (1 : ℚ))⟩
      pLen :: pBits
    else
      [⟨0, oraclePCs.map fun i => (L.vState t i, (1 : ℚ)), []⟩]
  | .nonBit k =>
    if k < L.Q then
      let gtQs := (List.range L.Q).filter fun q => k < q
      let pGt : QuadPoly :=
        ⟨0, oraclePCs.map fun i => (L.vState t i, (1 : ℚ)),
          oraclePCs.flatMap fun i => gtQs.map fun q => ((L.vState t i, L.vQlen t q), (-1 : ℚ))⟩
      let pDiff : QuadPoly :=
        qpAssign (L.vAux t aNbDiff) 0
          [(L.vQtape t k, -1)]
          [((L.vQtape t k, L.vQtape t k), 1)]
      let pInv : QuadPoly :=
        ⟨0, oraclePCs.map fun i => (L.vState t i, (-1 : ℚ)),
          [((L.vAux t aNbDiff, L.vAux t aNbInv), 1)]⟩
      [pGt, pDiff, pInv]
    else
      [⟨0, oraclePCs.map fun i => (L.vState t i, (1 : ℚ)), []⟩]

/-- Control-state transition equations `vState (t + 1) s = ...` at step `t < T`. -/
@[expose] def stepStatePolys (M : RationalBSSMachine) (L : ArithLayout)
    (spec : StepQuerySpec) (t : ℕ) : List QuadPoly :=
  let ic := indexedCode M
  (List.range L.S).map fun s =>
    let linFromCode := ic.filterMap fun p =>
      let i := p.1
      match p.2 with
      | .const _ _ next | .copy _ _ next | .add _ _ _ next | .sub _ _ _ next | .mul _ _ _ next
      | .load _ next | .loadWitness _ next | .store _ next | .moveLeft next | .moveRight next
      | .queryClear next | .queryPush _ next =>
          if clampPC L.C next = s then some (L.vState t i, (1 : ℚ)) else none
      | .div _ _ _ _ =>
          if L.C + 2 = s then some (L.vState t i, (1 : ℚ)) else none
      | .branchGe _ _ nextLt =>
          if clampPC L.C nextLt = s then some (L.vState t i, (1 : ℚ)) else none
      | .queryOracle nY nN =>
          let tgt := if spec.answer then nY else nN
          if clampPC L.C tgt = s then some (L.vState t i, (1 : ℚ)) else none
      | .accept =>
          if L.C + 1 = s then some (L.vState t i, (1 : ℚ)) else none
      | .reject =>
          if L.C + 2 = s then some (L.vState t i, (1 : ℚ)) else none
    let linFromSpec :=
      (if s = L.C + 2 then [(L.vState t L.C, (1 : ℚ)), (L.vState t (L.C + 2), (1 : ℚ))] else []) ++
      (if s = L.C + 1 then [(L.vState t (L.C + 1), (1 : ℚ))] else [])
    let quadFromCode := ic.flatMap fun p =>
      let i := p.1
      match p.2 with
      | .div _ _ _ next =>
          (if clampPC L.C next = s then [((L.vState t i, L.vAux t aDivOk), (1 : ℚ))] else []) ++
          (if L.C + 2 = s then [((L.vState t i, L.vAux t aDivOk), (-1 : ℚ))] else [])
      | .branchGe _ nextGe nextLt =>
          (if clampPC L.C nextGe = s then [((L.vState t i, L.vAux t aBrGe), (1 : ℚ))] else []) ++
          (if clampPC L.C nextLt = s then [((L.vState t i, L.vAux t aBrGe), (-1 : ℚ))] else [])
      | _ => []
    qpAssign (L.vState (t + 1) s) 0 (linFromCode ++ linFromSpec) quadFromCode

/-- Head transition equations `vHead (t + 1) h = ...` at step `t < T`. -/
@[expose] def stepHeadPolys (M : RationalBSSMachine) (L : ArithLayout) (t : ℕ) : List QuadPoly :=
  let ic := indexedCode M
  let leftPCs := ic.filterMap fun p => match p.2 with | .moveLeft _ => some p.1 | _ => none
  let rightPCs := ic.filterMap fun p => match p.2 with | .moveRight _ => some p.1 | _ => none
  (List.range L.H).map fun h =>
    let linKeep := [(L.vHead t h, (1 : ℚ))]
    let quadKeep :=
      (leftPCs.map fun i => ((L.vState t i, L.vHead t h), (-1 : ℚ))) ++
      (rightPCs.map fun i => ((L.vState t i, L.vHead t h), (-1 : ℚ)))
    let quadMove :=
      if h = 0 then
        (leftPCs.map fun i => ((L.vState t i, L.vHead t 0), (1 : ℚ))) ++
        (if 1 < L.H then leftPCs.map fun i => ((L.vState t i, L.vHead t 1), (1 : ℚ)) else [])
      else
        (rightPCs.map fun i => ((L.vState t i, L.vHead t (h - 1)), (1 : ℚ))) ++
        (if h + 1 < L.H then leftPCs.map fun i => ((L.vState t i, L.vHead t (h + 1)), (1 : ℚ))
         else [])
    qpAssign (L.vHead (t + 1) h) 0 linKeep (quadKeep ++ quadMove)

/-- Register transition equations `vReg (t + 1) r = ...` at step `t < T`. -/
@[expose] def stepRegPolys (M : RationalBSSMachine) (L : ArithLayout) (t : ℕ) : List QuadPoly :=
  let ic := indexedCode M
  (List.range L.R).map fun r =>
    let nonDivWritePCs := ic.filterMap fun p => match p.2 with
      | .const d _ _ | .copy d _ _ | .add d _ _ _ | .sub d _ _ _ | .mul d _ _ _
      | .load d _ | .loadWitness d _ => if d = r then some p.1 else none
      | _ => none
    let linKeep := [(L.vReg t r, (1 : ℚ))]
    let quadKeep :=
      (nonDivWritePCs.map fun i => ((L.vState t i, L.vReg t r), (-1 : ℚ))) ++
      [((L.vDivW t r, L.vReg t r), (-1 : ℚ))]
    let linWrite := ic.filterMap fun p => match p.2 with
      | .const d c _ => if d = r then some (L.vState t p.1, c) else none
      | _ => none
    let quadWrite :=
      (ic.flatMap fun p =>
        let i := p.1
        match p.2 with
        | .copy d s _ => if d = r then [((L.vState t i, L.vReg t s), (1 : ℚ))] else []
        | .add d a b _ =>
            if d = r then
              [((L.vState t i, L.vReg t a), (1 : ℚ)), ((L.vState t i, L.vReg t b), (1 : ℚ))]
            else []
        | .sub d a b _ =>
            if d = r then
              [((L.vState t i, L.vReg t a), (1 : ℚ)), ((L.vState t i, L.vReg t b), (-1 : ℚ))]
            else []
        | .mul d _ _ _ =>
            if d = r then [((L.vState t i, L.vAux t aMulProd), (1 : ℚ))] else []
        | .load d _ =>
            if d = r then [((L.vState t i, L.vAux t aHeadVal), (1 : ℚ))] else []
        | .loadWitness d _ =>
            if d = r then [((L.vState t i, L.vAux t aWitVal), (1 : ℚ))] else []
        | _ => []) ++
      [((L.vDivW t r, L.vAux t aDivQuot), (1 : ℚ))]
    qpAssign (L.vReg (t + 1) r) 0 (linKeep ++ linWrite) (quadKeep ++ quadWrite)

/-- Work tape transition equations `vTape (t + 1) j = ...` at step `t < T`. -/
@[expose] def stepTapePolys (L : ArithLayout) (t : ℕ) : List QuadPoly :=
  (List.range L.W).map fun j =>
    if j < L.H then
      qpAssign (L.vTape (t + 1) j) 0 [(L.vTape t j, 1)]
        [((L.vDoSt t j, L.vTape t j), -1), ((L.vDoSt t j, L.vAux t aStoreVal), 1)]
    else
      qpAssign (L.vTape (t + 1) j) 0 [(L.vTape t j, 1)] []

/-- Query length and query tape transition equations at step `t < T`. -/
@[expose] def stepQueryTransPolys (M : RationalBSSMachine) (L : ArithLayout) (t : ℕ) :
    List QuadPoly :=
  let ic := indexedCode M
  let pushPCs := ic.filterMap fun p => match p.2 with | .queryPush _ _ => some p.1 | _ => none
  let clearPCs := ic.filterMap fun p => match p.2 with
    | .queryClear _ | .queryOracle _ _ => some p.1
    | _ => none
  let qlenPolys := (List.range L.Q).map fun q =>
    let linKeep := [(L.vQlen t q, (1 : ℚ))]
    let quadKeep :=
      (pushPCs.map fun i => ((L.vState t i, L.vQlen t q), (-1 : ℚ))) ++
      (clearPCs.map fun i => ((L.vState t i, L.vQlen t q), (-1 : ℚ)))
    if q = 0 then
      let linClear := clearPCs.map fun i => (L.vState t i, (1 : ℚ))
      qpAssign (L.vQlen (t + 1) 0) 0 (linKeep ++ linClear) quadKeep
    else
      let quadPush := pushPCs.map fun i => ((L.vState t i, L.vQlen t (q - 1)), (1 : ℚ))
      qpAssign (L.vQlen (t + 1) q) 0 linKeep (quadKeep ++ quadPush)
  let qtapePolys := (List.range L.Q).map fun q =>
    qpAssign (L.vQtape (t + 1) q) 0 [(L.vQtape t q, 1)]
      [((L.vDoPu t q, L.vQtape t q), -1), ((L.vDoPu t q, L.vAux t aPushVal), 1)]
  qlenPolys ++ qtapePolys

/-- All constraints for a single step `t < T`. -/
@[expose] def stepPolys (M : RationalBSSMachine) (L : ArithLayout)
    (sched : List StepQuerySpec) (t : ℕ) : List QuadPoly :=
  let spec := sched.getD t (.nonBit 0)
  stepAuxPolys M L t ++ stepOraclePolys M L spec t ++ stepStatePolys M L spec t ++
    stepHeadPolys M L t ++ stepRegPolys M L t ++ stepTapePolys L t ++ stepQueryTransPolys M L t

/-- Core `QPS⁰` arithmetization of `M` on inputs of length `n` for `T` steps with schedule `sched`,
leaving the `n` input cells `vTape 0 1 .. vTape 0 n` unconstrained. -/
@[expose] def arithmetizeBSSCore (M : RationalBSSMachine) (n T : ℕ)
    (sched : List StepQuerySpec) : QPSInstance :=
  let L := ArithLayout.of M n T
  { numVars := L.numVars
    polys := initPolys L ++
      ((List.range T).flatMap fun t => stepPolys M L sched t) ++
      [qpConst (L.vState T (L.C + 1)) 1] }

/-- `QPS⁰` arithmetization of `M` on fixed Boolean input `w` for `T` steps with schedule `sched`. -/
@[expose] def arithmetizeBSS (M : RationalBSSMachine) (w : List Bool) (T : ℕ)
    (sched : List StepQuerySpec) : QPSInstance :=
  let L := ArithLayout.of M w.length T
  let core := arithmetizeBSSCore M w.length T sched
  { numVars := core.numVars
    polys := core.polys ++
      (List.range w.length).map fun i =>
        qpConst (L.vTape 0 (i + 1)) (if w.getD i false then 1 else 0) }

/-- Variable count of `arithmetizeBSSCore`. -/
theorem arithmetizeBSSCore_numVars (M : RationalBSSMachine) (n T : ℕ)
    (sched : List StepQuerySpec) :
    (arithmetizeBSSCore M n T sched).numVars = (ArithLayout.of M n T).numVars := rfl

/-- Variable count of `arithmetizeBSS`. -/
theorem arithmetizeBSS_numVars (M : RationalBSSMachine) (w : List Bool) (T : ℕ)
    (sched : List StepQuerySpec) :
    (arithmetizeBSS M w T sched).numVars = (ArithLayout.of M w.length T).numVars := rfl

/-! ### Membership, length, and indexing API lemmas -/

theorem mem_arithmetizeBSSCore_iff (M : RationalBSSMachine) (n T : ℕ)
    (sched : List StepQuerySpec) (p : QuadPoly) :
    let L := ArithLayout.of M n T
    p ∈ (arithmetizeBSSCore M n T sched).polys ↔
      p ∈ initPolys L ∨
      (∃ t < T, p ∈ stepPolys M L sched t) ∨
      p = qpConst (L.vState T (L.C + 1)) 1 := by
  simp [arithmetizeBSSCore]

theorem mem_arithmetizeBSS_iff (M : RationalBSSMachine) (w : List Bool) (T : ℕ)
    (sched : List StepQuerySpec) (p : QuadPoly) :
    let L := ArithLayout.of M w.length T
    p ∈ (arithmetizeBSS M w T sched).polys ↔
      p ∈ (arithmetizeBSSCore M w.length T sched).polys ∨
      ∃ i < w.length, p = qpConst (L.vTape 0 (i + 1)) (if w.getD i false then 1 else 0) := by
  simp only [arithmetizeBSS, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, rfl⟩

theorem mem_initPolys_iff (L : ArithLayout) (p : QuadPoly) :
    p ∈ initPolys L ↔
      (∃ s < L.S, p = qpConst (L.vState 0 s) (if s = clampPC L.C 0 then 1 else 0)) ∨
      (∃ h < L.H, p = qpConst (L.vHead 0 h) (if h = 0 then 1 else 0)) ∨
      (∃ r < L.R, p = qpConst (L.vReg 0 r) 0) ∨
      p = qpConst (L.vTape 0 0) (L.n : ℚ) ∨
      (∃ j < L.W, L.n < j ∧ p = qpConst (L.vTape 0 j) 0) ∨
      (∃ q < L.Q, p = qpConst (L.vQlen 0 q) (if q = 0 then 1 else 0)) ∨
      (∃ q < L.Q, p = qpConst (L.vQtape 0 q) 0) := by
  unfold initPolys
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ((((((⟨s, hs, rfl⟩ | ⟨h, hh, rfl⟩) | ⟨r, hr, rfl⟩) | rfl) | ⟨j, hj, hnj, rfl⟩) |
      ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr (Or.inl ⟨h, hh, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, hnj, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩)))))
  · rintro (⟨s, hs, rfl⟩ | ⟨h, hh, rfl⟩ | ⟨r, hr, rfl⟩ | rfl | ⟨j, hj, hnj, rfl⟩ |
      ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · left; left; left; left; left; left; exact ⟨s, hs, rfl⟩
    · left; left; left; left; left; right; exact ⟨h, hh, rfl⟩
    · left; left; left; left; right; exact ⟨r, hr, rfl⟩
    · left; left; left; right; rfl
    · left; left; right; exact ⟨j, hj, hnj, rfl⟩
    · left; right; exact ⟨q, hq, rfl⟩
    · right; exact ⟨q, hq, rfl⟩

theorem mem_stepPolys_iff (M : RationalBSSMachine) (L : ArithLayout)
    (sched : List StepQuerySpec) (t : ℕ) (p : QuadPoly) :
    let spec := sched.getD t (.nonBit 0)
    p ∈ stepPolys M L sched t ↔
      p ∈ stepAuxPolys M L t ∨ p ∈ stepOraclePolys M L spec t ∨
      p ∈ stepStatePolys M L spec t ∨ p ∈ stepHeadPolys M L t ∨
      p ∈ stepRegPolys M L t ∨ p ∈ stepTapePolys L t ∨ p ∈ stepQueryTransPolys M L t := by
  simp [stepPolys]

@[simp] theorem stepStatePolys_length (M : RationalBSSMachine) (L : ArithLayout)
    (spec : StepQuerySpec) (t : ℕ) : (stepStatePolys M L spec t).length = L.S := by
  simp [stepStatePolys]

theorem mem_stepStatePolys_iff (M : RationalBSSMachine) (L : ArithLayout)
    (spec : StepQuerySpec) (t : ℕ) (p : QuadPoly) :
    p ∈ stepStatePolys M L spec t ↔
      ∃ (s : ℕ) (hs : s < L.S),
        p = (stepStatePolys M L spec t)[s]'(by rw [stepStatePolys_length]; exact hs) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' : s < L.S := by simpa [stepStatePolys_length] using hs
    exact ⟨s, hs', rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, by rw [stepStatePolys_length]; exact hs, rfl⟩

@[simp] theorem stepHeadPolys_length (M : RationalBSSMachine) (L : ArithLayout) (t : ℕ) :
    (stepHeadPolys M L t).length = L.H := by
  simp [stepHeadPolys]

theorem mem_stepHeadPolys_iff (M : RationalBSSMachine) (L : ArithLayout) (t : ℕ) (p : QuadPoly) :
    p ∈ stepHeadPolys M L t ↔
      ∃ (h : ℕ) (hh : h < L.H),
        p = (stepHeadPolys M L t)[h]'(by rw [stepHeadPolys_length]; exact hh) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hh' : h < L.H := by simpa [stepHeadPolys_length] using hh
    exact ⟨h, hh', rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, by rw [stepHeadPolys_length]; exact hh, rfl⟩

@[simp] theorem stepRegPolys_length (M : RationalBSSMachine) (L : ArithLayout) (t : ℕ) :
    (stepRegPolys M L t).length = L.R := by
  simp [stepRegPolys]

theorem mem_stepRegPolys_iff (M : RationalBSSMachine) (L : ArithLayout) (t : ℕ) (p : QuadPoly) :
    p ∈ stepRegPolys M L t ↔
      ∃ (r : ℕ) (hr : r < L.R),
        p = (stepRegPolys M L t)[r]'(by rw [stepRegPolys_length]; exact hr) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : r < L.R := by simpa [stepRegPolys_length] using hr
    exact ⟨r, hr', rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, by rw [stepRegPolys_length]; exact hr, rfl⟩

@[simp] theorem stepTapePolys_length (L : ArithLayout) (t : ℕ) :
    (stepTapePolys L t).length = L.W := by
  simp [stepTapePolys]

theorem stepTapePolys_getElem (L : ArithLayout) (t j : ℕ) (hj : j < L.W) :
    (stepTapePolys L t)[j]'(by rw [stepTapePolys_length]; exact hj) =
      if j < L.H then
        qpAssign (L.vTape (t + 1) j) 0 [(L.vTape t j, 1)]
          [((L.vDoSt t j, L.vTape t j), -1), ((L.vDoSt t j, L.vAux t aStoreVal), 1)]
      else
        qpAssign (L.vTape (t + 1) j) 0 [(L.vTape t j, 1)] [] := by
  simp [stepTapePolys]

theorem mem_stepTapePolys_iff (L : ArithLayout) (t : ℕ) (p : QuadPoly) :
    p ∈ stepTapePolys L t ↔
      ∃ j < L.W, p =
        if j < L.H then
          qpAssign (L.vTape (t + 1) j) 0 [(L.vTape t j, 1)]
            [((L.vDoSt t j, L.vTape t j), -1), ((L.vDoSt t j, L.vAux t aStoreVal), 1)]
        else
          qpAssign (L.vTape (t + 1) j) 0 [(L.vTape t j, 1)] [] := by
  simp only [stepTapePolys, List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩

@[simp] theorem stepQueryTransPolys_length (M : RationalBSSMachine) (L : ArithLayout) (t : ℕ) :
    (stepQueryTransPolys M L t).length = L.Q + L.Q := by
  simp [stepQueryTransPolys]

theorem stepQueryTransPolys_getElem_qtape (M : RationalBSSMachine) (L : ArithLayout) (t q : ℕ)
    (hq : q < L.Q) :
    (stepQueryTransPolys M L t)[L.Q + q]'(by rw [stepQueryTransPolys_length]; omega) =
      qpAssign (L.vQtape (t + 1) q) 0 [(L.vQtape t q, 1)]
        [((L.vDoPu t q, L.vQtape t q), -1), ((L.vDoPu t q, L.vAux t aPushVal), 1)] := by
  have h : (stepQueryTransPolys M L t)[L.Q + q]? =
      some (qpAssign (L.vQtape (t + 1) q) 0 [(L.vQtape t q, 1)]
        [((L.vDoPu t q, L.vQtape t q), -1), ((L.vDoPu t q, L.vAux t aPushVal), 1)]) := by
    unfold stepQueryTransPolys
    dsimp only
    rw [List.getElem?_append_right (by simp), List.getElem?_map,
      List.getElem?_range (by simp; omega)]
    simp
  rw [List.getElem?_eq_getElem (by rw [stepQueryTransPolys_length]; omega)] at h
  exact Option.some.inj h

theorem stepOraclePolys_bitQuery_lt (M : RationalBSSMachine) (L : ArithLayout)
    (b : List Bool) (ans : Bool) (t : ℕ) (hblt : b.length < L.Q) :
    let oraclePCs := (indexedCode M).filterMap fun p => match p.2 with
      | .queryOracle _ _ => some p.1
      | _ => none
    stepOraclePolys M L (.bitQuery b ans) t =
      ⟨0, oraclePCs.map fun i => (L.vState t i, (1 : ℚ)),
        oraclePCs.map fun i => ((L.vState t i, L.vQlen t b.length), (-1 : ℚ))⟩ ::
      (List.range b.length).map fun j =>
        let bit : ℚ := if b.getD j false then 1 else 0
        ⟨0, oraclePCs.map fun i => (L.vState t i, -bit),
          oraclePCs.map fun i => ((L.vState t i, L.vQtape t j), (1 : ℚ))⟩ := by
  simp [stepOraclePolys, hblt]

theorem stepOraclePolys_bitQuery_ge (M : RationalBSSMachine) (L : ArithLayout)
    (b : List Bool) (ans : Bool) (t : ℕ) (hge : ¬ b.length < L.Q) :
    let oraclePCs := (indexedCode M).filterMap fun p => match p.2 with
      | .queryOracle _ _ => some p.1
      | _ => none
    stepOraclePolys M L (.bitQuery b ans) t =
      [⟨0, oraclePCs.map fun i => (L.vState t i, (1 : ℚ)), []⟩] := by
  simp [stepOraclePolys, hge]

theorem stepOraclePolys_nonBit_lt (M : RationalBSSMachine) (L : ArithLayout)
    (k t : ℕ) (hklt : k < L.Q) :
    let oraclePCs := (indexedCode M).filterMap fun p => match p.2 with
      | .queryOracle _ _ => some p.1
      | _ => none
    let gtQs := (List.range L.Q).filter fun q => k < q
    stepOraclePolys M L (.nonBit k) t =
      [⟨0, oraclePCs.map fun i => (L.vState t i, (1 : ℚ)),
        oraclePCs.flatMap fun i => gtQs.map fun q => ((L.vState t i, L.vQlen t q), (-1 : ℚ))⟩,
       qpAssign (L.vAux t aNbDiff) 0
        [(L.vQtape t k, -1)] [((L.vQtape t k, L.vQtape t k), 1)],
       ⟨0, oraclePCs.map fun i => (L.vState t i, (-1 : ℚ)),
        [((L.vAux t aNbDiff, L.vAux t aNbInv), 1)]⟩] := by
  simp [stepOraclePolys, hklt]

theorem stepOraclePolys_nonBit_ge (M : RationalBSSMachine) (L : ArithLayout)
    (k t : ℕ) (hge : ¬ k < L.Q) :
    let oraclePCs := (indexedCode M).filterMap fun p => match p.2 with
      | .queryOracle _ _ => some p.1
      | _ => none
    stepOraclePolys M L (.nonBit k) t =
      [⟨0, oraclePCs.map fun i => (L.vState t i, (1 : ℚ)), []⟩] := by
  simp [stepOraclePolys, hge]

theorem mem_stepAuxPolys_iff (M : RationalBSSMachine) (L : ArithLayout) (t : ℕ) (p : QuadPoly) :
    p ∈ stepAuxPolys M L t ↔
      p = qpAssign (L.vAux t aDivDen) 0 [] ((indexedCode M).filterMap fun p => match p.2 with
        | .div _ _ b _ => some ((L.vState t p.1, L.vReg t b), (1 : ℚ)) | _ => none) ∨
      p = qpAssign (L.vAux t aDivNum) 0 [] ((indexedCode M).filterMap fun p => match p.2 with
        | .div _ a _ _ => some ((L.vState t p.1, L.vReg t a), (1 : ℚ)) | _ => none) ∨
      p = qpBool (L.vAux t aDivOk) ∨
      p = qpMulEq (L.vAux t aDivDen) (L.vAux t aDivInv) (L.vAux t aDivOk) ∨
      p = qpComplMulZero (L.vAux t aDivOk) (L.vAux t aDivDen) ∨
      p = qpMulEq (L.vAux t aDivNum) (L.vAux t aDivInv) (L.vAux t aDivQuot) ∨
      p = qpAssign (L.vAux t aMulA) 0 [] ((indexedCode M).filterMap fun p => match p.2 with
        | .mul _ a _ _ => some ((L.vState t p.1, L.vReg t a), (1 : ℚ)) | _ => none) ∨
      p = qpAssign (L.vAux t aMulB) 0 [] ((indexedCode M).filterMap fun p => match p.2 with
        | .mul _ _ b _ => some ((L.vState t p.1, L.vReg t b), (1 : ℚ)) | _ => none) ∨
      p = qpMulEq (L.vAux t aMulA) (L.vAux t aMulB) (L.vAux t aMulProd) ∨
      p = qpAssign (L.vAux t aHeadVal) 0 []
        ((List.range L.H).map fun h => ((L.vHead t h, L.vTape t h), (1 : ℚ))) ∨
      p = qpAssign (L.vAux t aWitVal) 0 []
        ((List.range L.H).map fun h => ((L.vHead t h, L.vWit h), (1 : ℚ))) ∨
      p = qpAssign (L.vAux t aStoreVal) 0 [] ((indexedCode M).filterMap fun p => match p.2 with
        | .store r _ => some ((L.vState t p.1, L.vReg t r), (1 : ℚ)) | _ => none) ∨
      p = qpAssign (L.vAux t aBrVal) 0 [] ((indexedCode M).filterMap fun p => match p.2 with
        | .branchGe r _ _ => some ((L.vState t p.1, L.vReg t r), (1 : ℚ)) | _ => none) ∨
      p = qpBool (L.vAux t aBrGe) ∨
      p = ⟨0, [(L.vAux t aBrVal, -1)],
        [((L.vAux t aBrGe, L.vAux t aBrVal), 2), ((L.vAux t aBrSq, L.vAux t aBrSq), -1)]⟩ ∨
      p = ⟨-1, [(L.vAux t aBrGe, 1)], [((L.vAux t aBrSq, L.vAux t aBrInv), 1)]⟩ ∨
      p = qpAssign (L.vAux t aPushVal) 0 [] ((indexedCode M).filterMap fun p => match p.2 with
        | .queryPush r _ => some ((L.vState t p.1, L.vReg t r), (1 : ℚ)) | _ => none) ∨
      (∃ r < L.R, p = qpAssign (L.vDivW t r) 0 [] ((indexedCode M).filterMap fun p => match p.2 with
        | .div d _ _ _ =>
          if d = r then some ((L.vState t p.1, L.vAux t aDivOk), (1 : ℚ)) else none
        | _ => none)) ∨
      (∃ h < L.H, p = qpAssign (L.vDoSt t h) 0 [] ((indexedCode M).filterMap fun p => match p.2 with
        | .store _ _ => some ((L.vState t p.1, L.vHead t h), (1 : ℚ)) | _ => none)) ∨
      (∃ q < L.Q, p = qpAssign (L.vDoPu t q) 0 [] ((indexedCode M).filterMap fun p => match p.2 with
        | .queryPush _ _ => some ((L.vState t p.1, L.vQlen t q), (1 : ℚ)) | _ => none)) := by
  unfold stepAuxPolys
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range]
  constructor
  · rintro (((hp | ⟨r, hr, rfl⟩) | ⟨h', hh', rfl⟩) | ⟨q, hq, rfl⟩)
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inl ⟨h', hh', rfl⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr ⟨q, hq, rfl⟩
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩ | ⟨h', hh', rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl rfl
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr rfl
    · exact Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩))
    · exact Or.inl (Or.inr ⟨h', hh', rfl⟩)
    · exact Or.inr ⟨q, hq, rfl⟩

/-! ### Sum-collapse and `indexedCode` helper lemmas -/

theorem list_sum_map_eq_zero {α : Type*} {l : List α} {f : α → ℝ}
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), zero_add]
    exact ih fun b hb => h b (by simp [hb])

theorem list_sum_range_oneHot {N k : ℕ} (hk : k < N) (f : ℕ → ℝ) :
    ((List.range N).map fun i => (if i = k then (1 : ℝ) else 0) * f i).sum = f k := by
  have haux : ∀ m, ((List.range m).map fun i => (if i = k then (1 : ℝ) else 0) * f i).sum =
      if k < m then f k else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ih]
      by_cases hkm : k < m
      · have hne : m ≠ k := by omega
        have hlt : k < m + 1 := by omega
        simp [hkm, hne, hlt]
      · by_cases heq : m = k
        · subst heq; simp
        · have hnlt : ¬ k < m + 1 := by omega
          simp [hkm, heq, hnlt]
  rw [haux N, ite_eq_left hk]

theorem list_sum_filter_gt_oneHot {N k q0 : ℕ} (hq0 : q0 < N) :
    (((List.range N).filter fun q => k < q).map fun q =>
      if q = q0 then (1 : ℝ) else 0).sum =
    if k < q0 then 1 else 0 := by
  have hfilt : ∀ m,
      (((List.range m).filter fun q => k < q).map fun q =>
        if q = q0 then (1 : ℝ) else 0).sum =
      if k < q0 ∧ q0 < m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih]
      simp only [List.filter_cons, List.filter_nil]
      by_cases hkm : k < m
      · simp only [hkm, decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        by_cases hm : m = q0
        · subst hm; simp [hkm]
        · have heq : (k < q0 ∧ q0 < m + 1) ↔ (k < q0 ∧ q0 < m) := by omega
          rw [ite_eq_right hm, add_zero]
          by_cases h1 : k < q0 ∧ q0 < m
          · rw [ite_eq_left h1, ite_eq_left (heq.mpr h1)]
          · rw [ite_eq_right h1, ite_eq_right (mt heq.mp h1)]
      · simp only [hkm, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil,
          add_zero]
        have heq : (k < q0 ∧ q0 < m + 1) ↔ (k < q0 ∧ q0 < m) := by omega
        by_cases h1 : k < q0 ∧ q0 < m
        · rw [ite_eq_left h1, ite_eq_left (heq.mpr h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt heq.mp h1)]
  rw [hfilt N]
  by_cases hkq : k < q0 <;> simp [hkq, hq0]

theorem sum_filterMap_eq_sum_map {α β : Type*} (l : List α) (f : α → Option β) (g : β → ℝ) :
    ((l.filterMap f).map g).sum =
      (l.map fun a => match f a with | some b => g b | none => 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases f a with
    | none => simp [ih]
    | some b => simp [ih]

theorem sum_flatMap_eq_sum_map {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

theorem indexedCode_nodup_fst (M : RationalBSSMachine) :
    ((indexedCode M).map Prod.fst).Nodup := by
  have hsub : ((indexedCode M).map Prod.fst).Sublist (List.range M.code.length) := by
    unfold indexedCode
    have : ∀ l : List ℕ,
        ((l.filterMap fun i => match M.code[i]? with
          | some inst => some (i, inst) | none => none).map Prod.fst).Sublist l := by
      intro l
      induction l with
      | nil => simp
      | cons i ls ih =>
        simp only [List.filterMap_cons]
        cases M.code[i]? with
        | none => exact ih.trans (List.sublist_cons_self i ls)
        | some inst =>
          simp only [List.map_cons]
          exact List.Sublist.cons_cons i ih
    exact this (List.range M.code.length)
  exact List.Nodup.sublist hsub List.nodup_range

theorem mem_indexedCode_iff (M : RationalBSSMachine) (i : ℕ) (inst : BSSInstr ℚ) :
    (i, inst) ∈ indexedCode M ↔ M.code[i]? = some inst := by
  unfold indexedCode
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, _, hj⟩
    cases h : M.code[j]? with
    | none => simp [h] at hj
    | some inst' =>
      simp only [h, Option.some.injEq, Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩
      exact h
  · intro h
    have hi : i < M.code.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
      simp at h
    exact ⟨i, hi, by simp [h]⟩

theorem indexedCode_sum_oneHot (M : RationalBSSMachine) {s : ℕ}
    (w : ℕ → ℝ) (hw : ∀ i < M.code.length, w i = if i = s then 1 else 0)
    (g : ℕ × BSSInstr ℚ → ℝ) :
    ((indexedCode M).map fun p => w p.1 * g p).sum =
      match M.code[s]? with
      | some inst => g (s, inst)
      | none => 0 := by
  have hmem_zero : ∀ p ∈ indexedCode M, p.1 ≠ s → w p.1 * g p = 0 := by
    intro p hp hne
    have hlt : p.1 < M.code.length := by
      have hm := (mem_indexedCode_iff M p.1 p.2).mp hp
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hm
      simp at hm
    rw [hw p.1 hlt, ite_eq_right hne, zero_mul]
  cases hs : M.code[s]? with
  | none =>
    refine list_sum_map_eq_zero fun p hp => ?_
    refine hmem_zero p hp fun heq => ?_
    have hm := (mem_indexedCode_iff M p.1 p.2).mp hp
    rw [heq, hs] at hm
    simp at hm
  | some inst =>
    have hmem : (s, inst) ∈ indexedCode M := (mem_indexedCode_iff M s inst).mpr hs
    have hslt : s < M.code.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hs
      simp at hs
    have hnodup := indexedCode_nodup_fst M
    have hsplit : ∀ (l : List (ℕ × BSSInstr ℚ)),
        (l.map Prod.fst).Nodup →
        (s, inst) ∈ l →
        (∀ p ∈ l, p.1 ≠ s → w p.1 * g p = 0) →
        (l.map fun p => w p.1 * g p).sum = w s * g (s, inst) := by
      intro l
      induction l with
      | nil => intro _ hm; cases hm
      | cons a l ih =>
        intro hnd hm hzero
        rw [List.map_cons, List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hm with rfl | hml
        · have hrest : (l.map fun p => w p.1 * g p).sum = 0 := by
            refine list_sum_map_eq_zero fun p hp => hzero p (by simp [hp]) fun heq => ?_
            exact hnd.1 (List.mem_map.mpr ⟨p, hp, heq⟩)
          rw [hrest, add_zero]
        · have hne : a.1 ≠ s := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(s, inst), hml, rfl⟩)
          rw [hzero a (by simp) hne, zero_add]
          exact ih hnd.2 hml fun p hp => hzero p (by simp [hp])
    rw [hsplit (indexedCode M) hnodup hmem hmem_zero, hw s hslt, ite_eq_left rfl, one_mul]

/-- Evaluate a weighted sum over `indexedCode M` when `vState t` is one-hot at `cfg`. -/
theorem sum_ic_state_mul (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig}
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (g : ℕ × BSSInstr ℚ → ℝ) :
    ((indexedCode M).map fun p => padVal x (L.vState t p.1) * g p).sum =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with | some inst => g (cfg.pc, inst) | none => 0 := by
  have hw : ∀ i < M.code.length,
      padVal x (L.vState t i) = if i = configStateIdx L.C cfg then 1 else 0 := fun i hi =>
    hSt i ((L.lt_S_iff i).mpr (by omega))
  rw [indexedCode_sum_oneHot M (fun i => padVal x (L.vState t i)) hw g]
  cases hh : cfg.halted with
  | some b =>
    cases b
    · rw [configStateIdx_of_halted_false hh, List.getElem?_eq_none (by omega)]
    · rw [configStateIdx_of_halted_true hh, List.getElem?_eq_none (by omega)]
  | none =>
    rw [configStateIdx_of_halted_none hh]
    by_cases hpc : cfg.pc < M.code.length
    · rw [clampPC_of_le (by omega)]
    · rw [clampPC_of_ge (by omega), List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by omega)]

/-- Collapse a `filterMap` of quadratic terms `((vState t p.1, u), c)` over `indexedCode M`. -/
theorem sum_filterMap_ic_quad (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig}
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (sel : BSSInstr ℚ → Option (ℕ × ℚ)) :
    (((indexedCode M).filterMap fun p =>
        (sel p.2).map fun uc => ((L.vState t p.1, uc.1), uc.2)).map
      fun q => (q.2 : ℝ) * padVal x q.1.1 * padVal x q.1.2).sum =
    match cfg.halted with
    | some _ => 0
    | none => match M.code[cfg.pc]? with
      | some inst => match sel inst with
        | none => 0
        | some (u, c) => (c : ℝ) * padVal x u
      | none => 0 := by
  rw [sum_filterMap_eq_sum_map]
  refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
    (sum_ic_state_mul M hLC hSt fun p => match sel p.2 with
      | none => 0
      | some (u, c) => (c : ℝ) * padVal x u)
  cases sel p.2 with
  | none => simp
  | some uc => simp; ring

/-- Collapse a `filterMap` of PCs `p.1` satisfying a predicate on `p.2` over `indexedCode M`. -/
theorem sum_filterMap_ic_pc (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig}
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (pred : BSSInstr ℚ → Bool) (f : ℕ → ℝ) :
    (((indexedCode M).filterMap fun p => if pred p.2 then some p.1 else none).map
      fun i => padVal x (L.vState t i) * f i).sum =
    match cfg.halted with
    | some _ => 0
    | none => match M.code[cfg.pc]? with
      | some inst => if pred inst then f cfg.pc else 0
      | none => 0 := by
  rw [sum_filterMap_eq_sum_map]
  refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
    (sum_ic_state_mul M hLC hSt fun p => if pred p.2 then f p.1 else 0)
  cases pred p.2 <;> simp

/-! ### Shared single-step evaluation lemmas -/

/-- Helper: evaluate a `filterMap` of `((vState t p.1, u), 1)` matching a pattern on `p.2`. -/
theorem eval_ic_quad_sum (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig}
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (f : ℕ × BSSInstr ℚ → Option ((ℕ × ℕ) × ℚ))
    (g : BSSInstr ℚ → ℝ)
    (hfg : ∀ p, (match f p with
        | some q => (q.2 : ℝ) * padVal x q.1.1 * padVal x q.1.2
        | none => 0) = padVal x (L.vState t p.1) * g p.2) :
    (((indexedCode M).filterMap f).map
      fun q => (q.2 : ℝ) * padVal x q.1.1 * padVal x q.1.2).sum =
    match cfg.halted with
    | some _ => 0
    | none => match M.code[cfg.pc]? with | some inst => g inst | none => 0 := by
  rw [sum_filterMap_eq_sum_map]
  refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
    (sum_ic_state_mul M hLC hSt fun p => g p.2)
  have h := hfg p
  cases hf : f p <;> simp only [hf] at h ⊢ <;> exact h

/-- Helper: evaluate a `filterMap` of `(vState t p.1, c)` over `indexedCode M`. -/
theorem eval_ic_lin_sum (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig}
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (f : ℕ × BSSInstr ℚ → Option (ℕ × ℚ))
    (g : BSSInstr ℚ → ℝ)
    (hfg : ∀ p, (match f p with
        | some q => (q.2 : ℝ) * padVal x q.1
        | none => 0) = padVal x (L.vState t p.1) * g p.2) :
    (((indexedCode M).filterMap f).map
      fun q => (q.2 : ℝ) * padVal x q.1).sum =
    match cfg.halted with
    | some _ => 0
    | none => match M.code[cfg.pc]? with | some inst => g inst | none => 0 := by
  rw [sum_filterMap_eq_sum_map]
  refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
    (sum_ic_state_mul M hLC hSt fun p => g p.2)
  have h := hfg p
  cases hf : f p <;> simp only [hf] at h ⊢ <;> exact h

/-- Helper: evaluate a `flatMap` of quadratic terms over `indexedCode M`. -/
theorem eval_ic_flatMap_quad (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig}
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (f : ℕ × BSSInstr ℚ → List ((ℕ × ℕ) × ℚ))
    (g : BSSInstr ℚ → ℝ)
    (hfg : ∀ p, ((f p).map fun q => (q.2 : ℝ) * padVal x q.1.1 * padVal x q.1.2).sum =
        padVal x (L.vState t p.1) * g p.2) :
    (((indexedCode M).flatMap f).map
      fun q => (q.2 : ℝ) * padVal x q.1.1 * padVal x q.1.2).sum =
    match cfg.halted with
    | some _ => 0
    | none => match M.code[cfg.pc]? with | some inst => g inst | none => 0 := by
  rw [sum_flatMap_eq_sum_map]
  exact (congrArg List.sum (List.map_congr_left fun p _ => hfg p)).trans
    (sum_ic_state_mul M hLC hSt fun p => g p.2)

/-- Shared evaluation of the RHS of `stepStatePolys` for state `s` given `hSt`, `hDivOk`,
`hBrGe`. -/
theorem eval_stepState_rhs (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig}
    (spec : StepQuerySpec)
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (hDivOk : cfg.halted = none → ∀ d a b next, M.code[cfg.pc]? = some (.div d a b next) →
      padVal x (L.vAux t aDivOk) = if cfg.regs b = 0 then 0 else 1)
    (hBrGe : cfg.halted = none → ∀ r g l, M.code[cfg.pc]? = some (.branchGe r g l) →
      padVal x (L.vAux t aBrGe) = if 0 ≤ cfg.regs r then 1 else 0)
    {s : ℕ} (hs : s < L.S) :
    ((stepStatePolys M L spec t)[s]'(by rw [stepStatePolys_length]; exact hs)).eval x = 0 ↔
      padVal x (L.vState (t + 1) s) =
        if s = configStateIdx L.C (M.toReal.stepAns spec.answer cfg) then 1 else 0 := by
  simp only [stepStatePolys, List.getElem_map, List.getElem_range]
  rw [eval_qpAssign_eq_zero]
  simp only [Rat.cast_zero, zero_add, List.map_append, List.sum_append]
  rw [eval_ic_lin_sum M hLC hSt _
    (g := fun inst => match inst with
      | .const _ _ next | .copy _ _ next | .add _ _ _ next | .sub _ _ _ next | .mul _ _ _ next
      | .load _ next | .loadWitness _ next | .store _ next | .moveLeft next | .moveRight next
      | .queryClear next | .queryPush _ next => if clampPC L.C next = s then 1 else 0
      | .div _ _ _ _ => if L.C + 2 = s then 1 else 0
      | .branchGe _ _ nextLt => if clampPC L.C nextLt = s then 1 else 0
      | .queryOracle nY nN =>
          if clampPC L.C (if spec.answer then nY else nN) = s then 1 else 0
      | .accept => if L.C + 1 = s then 1 else 0
      | .reject => if L.C + 2 = s then 1 else 0)
    (fun p => by cases p.2 <;> dsimp only <;> split_ifs <;> simp)]
  rw [eval_ic_flatMap_quad M hLC hSt _
    (g := fun inst => match inst with
      | .div _ _ _ next =>
          (if clampPC L.C next = s then padVal x (L.vAux t aDivOk) else 0) +
          (if L.C + 2 = s then -(padVal x (L.vAux t aDivOk)) else 0)
      | .branchGe _ nextGe nextLt =>
          (if clampPC L.C nextGe = s then padVal x (L.vAux t aBrGe) else 0) +
          (if clampPC L.C nextLt = s then -(padVal x (L.vAux t aBrGe)) else 0)
      | _ => 0)
    (fun p => by
      cases p.2 with
      | div _ _ _ next =>
        simp only [List.map_append, List.sum_append]
        by_cases h1 : clampPC L.C next = s <;> by_cases h2 : L.C + 2 = s <;>
          simp [h1, h2]
      | branchGe _ g l =>
        simp only [List.map_append, List.sum_append]
        by_cases h1 : clampPC L.C g = s <;> by_cases h2 : clampPC L.C l = s <;>
          simp [h1, h2]
      | _ => simp)]
  have hStC := hSt L.C ((L.lt_S_iff _).mpr (by omega))
  have hStA := hSt (L.C + 1) ((L.lt_S_iff _).mpr (by omega))
  have hStR := hSt (L.C + 2) ((L.lt_S_iff _).mpr (by omega))
  cases hh : cfg.halted with
  | some b =>
    rw [BSSMachine.stepAns_of_halted hh]
    cases b
    · rw [configStateIdx_of_halted_false hh] at hStC hStA hStR ⊢
      by_cases hs2 : s = L.C + 2 <;> by_cases hs1 : s = L.C + 1 <;>
        simp [hs2, hs1, hStC, hStA, hStR]
    · rw [configStateIdx_of_halted_true hh] at hStC hStA hStR ⊢
      by_cases hs2 : s = L.C + 2 <;> by_cases hs1 : s = L.C + 1 <;>
        simp [hs2, hs1, hStC, hStA, hStR]
  | none =>
    cases hcode : M.code[cfg.pc]? with
    | none =>
      have hge : L.C ≤ cfg.pc := by
        rw [hLC]; by_contra hlt
        exact absurd (List.getElem?_eq_getElem (Nat.lt_of_not_ge hlt)) (by rw [hcode]; simp)
      have hcl : clampPC L.C cfg.pc = L.C := clampPC_of_ge hge
      rw [BSSMachine.stepAns_of_none hh (by rw [toReal_code_getElem?, hcode]; rfl),
        configStateIdx_of_halted_false rfl]
      rw [configStateIdx_of_halted_none hh, hcl] at hStC hStA hStR
      by_cases hs2 : s = L.C + 2 <;> by_cases hs1 : s = L.C + 1 <;>
        simp [hs2, hs1, hStC, hStA, hStR]
    | some inst =>
      have hlt : cfg.pc < L.C := by
        rw [hLC]; by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hcode; simp at hcode
      have hcl : clampPC L.C cfg.pc = cfg.pc := clampPC_of_le (Nat.le_of_lt hlt)
      rw [configStateIdx_of_halted_none hh, hcl] at hStC hStA hStR
      have hspec0 :
          ((if s = L.C + 2 then [(L.vState t L.C, (1 : ℚ)), (L.vState t (L.C + 2), 1)]
            else []).map fun q => (q.2 : ℝ) * padVal x q.1).sum +
          ((if s = L.C + 1 then [(L.vState t (L.C + 1), (1 : ℚ))] else []).map fun q =>
            (q.2 : ℝ) * padVal x q.1).sum = 0 := by
        by_cases hs2 : s = L.C + 2 <;> by_cases hs1 : s = L.C + 1 <;>
          simp [hs2, hs1, hStC, hStA, hStR, show L.C ≠ cfg.pc by omega,
            show L.C + 1 ≠ cfg.pc by omega, show L.C + 2 ≠ cfg.pc by omega]
      rw [hspec0, add_zero]
      rw [BSSMachine.stepAns_of_some hh (by rw [toReal_code_getElem?, hcode]; rfl)]
      cases inst with
      | div d a b next =>
        rw [hDivOk hh d a b next hcode]
        simp only [BSSInstr.map_div]
        by_cases hb : cfg.regs b = 0
        · simp only [hb, ↓reduceIte, configStateIdx_of_halted_false]
          split_ifs <;> first | omega | norm_num
        · simp only [hb, ↓reduceIte, configStateIdx_of_halted_none, hh]
          split_ifs <;> first | omega | norm_num
      | branchGe r g l =>
        rw [hBrGe hh r g l hcode]
        simp only [BSSInstr.map_branchGe, configStateIdx_of_halted_none, hh]
        by_cases hge : 0 ≤ cfg.regs r <;> simp only [hge, ↓reduceIte]
        · split_ifs <;> first | omega | norm_num
        · split_ifs <;> first | omega | norm_num
      | queryOracle nY nN =>
        simp only [BSSInstr.map_queryOracle, configStateIdx_of_halted_none, hh]
        cases hans : spec.answer <;> split_ifs <;> first | omega | norm_num
      | accept =>
        simp only [BSSInstr.map_accept, configStateIdx_of_halted_true]
        split_ifs <;> first | omega | norm_num
      | reject =>
        simp only [BSSInstr.map_reject, configStateIdx_of_halted_false]
        split_ifs <;> first | omega | norm_num
      | _ =>
        simp only [BSSInstr.map_const, BSSInstr.map_copy, BSSInstr.map_add, BSSInstr.map_sub,
          BSSInstr.map_mul, BSSInstr.map_load, BSSInstr.map_loadWitness, BSSInstr.map_store,
          BSSInstr.map_moveLeft, BSSInstr.map_moveRight, BSSInstr.map_queryClear,
          BSSInstr.map_queryPush, configStateIdx_of_halted_none, hh]
        split_ifs <;> first | omega | norm_num

/-- Shared evaluation of the RHS of `stepHeadPolys` for head position `h`. -/
theorem eval_stepHead_rhs (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig}
    (ans : Bool) (ht : t < L.T) (hhd_le : cfg.head ≤ t)
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (hHd : ∀ h < L.H, padVal x (L.vHead t h) = if h = cfg.head then 1 else 0)
    {h : ℕ} (hh : h < L.H) :
    ((stepHeadPolys M L t)[h]'(by rw [stepHeadPolys_length]; exact hh)).eval x = 0 ↔
      padVal x (L.vHead (t + 1) h) = if h = (M.toReal.stepAns ans cfg).head then 1 else 0 := by
  simp only [stepHeadPolys, List.getElem_map, List.getElem_range]
  rw [eval_qpAssign_eq_zero]
  simp only [Rat.cast_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Rat.cast_one, one_mul, List.map_append, List.sum_append]
  rw [hHd h hh]
  have hLsum : ∀ (filt : ℕ × BSSInstr ℚ → Option ℕ),
      (∀ p, filt p = match p.2 with | .moveLeft _ => some p.1 | _ => none) →
      ∀ (c : ℚ) (k : ℕ), k < L.H →
      ((((indexedCode M).filterMap filt).map fun i => ((L.vState t i, L.vHead t k), c)).map
        fun q => (q.2 : ℝ) * padVal x q.1.1 * padVal x q.1.2).sum =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with
        | some (.moveLeft _) => if k = cfg.head then (c : ℝ) else 0
        | _ => 0 := by
    intro filt hfilt c k hk
    rw [List.map_map, sum_filterMap_eq_sum_map]
    refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
      ((sum_ic_state_mul M hLC hSt fun p =>
        match p.2 with | .moveLeft _ => (c : ℝ) * padVal x (L.vHead t k) | _ => 0).trans ?_)
    · rw [hfilt p]; cases p.2 <;> simp; ring
    · rw [hHd k hk]
      cases cfg.halted with
      | some _ => rfl
      | none =>
        cases M.code[cfg.pc]? with
        | none => rfl
        | some inst => cases inst with | moveLeft _ => split_ifs <;> simp | _ => rfl
  have hRsum : ∀ (filt : ℕ × BSSInstr ℚ → Option ℕ),
      (∀ p, filt p = match p.2 with | .moveRight _ => some p.1 | _ => none) →
      ∀ (c : ℚ) (k : ℕ), k < L.H →
      ((((indexedCode M).filterMap filt).map fun i => ((L.vState t i, L.vHead t k), c)).map
        fun q => (q.2 : ℝ) * padVal x q.1.1 * padVal x q.1.2).sum =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with
        | some (.moveRight _) => if k = cfg.head then (c : ℝ) else 0
        | _ => 0 := by
    intro filt hfilt c k hk
    rw [List.map_map, sum_filterMap_eq_sum_map]
    refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
      ((sum_ic_state_mul M hLC hSt fun p =>
        match p.2 with | .moveRight _ => (c : ℝ) * padVal x (L.vHead t k) | _ => 0).trans ?_)
    · rw [hfilt p]; cases p.2 <;> simp; ring
    · rw [hHd k hk]
      cases cfg.halted with
      | some _ => rfl
      | none =>
        cases M.code[cfg.pc]? with
        | none => rfl
        | some inst => cases inst with | moveRight _ => split_ifs <;> simp | _ => rfl
  rw [hLsum _ (fun p => by cases p.2 <;> rfl) (-1) h hh,
    hRsum _ (fun p => by cases p.2 <;> rfl) (-1) h hh]
  by_cases hh0 : h = 0
  · subst hh0
    have h1H : 1 < L.H := (L.lt_H_iff 1).mpr (by omega)
    simp only [↓reduceIte, h1H, List.map_append, List.sum_append]
    rw [hLsum _ (fun p => by cases p.2 <;> rfl) 1 0 (by omega),
      hLsum _ (fun p => by cases p.2 <;> rfl) 1 1 h1H]
    cases hh' : cfg.halted with
    | some _ => simp [BSSMachine.stepAns_of_halted hh']
    | none =>
      cases hcode : M.code[cfg.pc]? with
      | none => simp [BSSMachine.stepAns_of_none hh' (by rw [toReal_code_getElem?, hcode]; rfl)]
      | some inst =>
        rw [BSSMachine.stepAns_of_some hh' (by rw [toReal_code_getElem?, hcode]; rfl)]
        cases inst with
        | moveLeft _ =>
          simp only [BSSInstr.map_moveLeft, Rat.cast_neg, Rat.cast_one]
          split_ifs <;> first | omega | (norm_num; grind)
        | moveRight _ =>
          simp only [BSSInstr.map_moveRight, Rat.cast_neg, Rat.cast_one]
          split_ifs <;> first | omega | (norm_num; done) | (norm_num; grind)
        | div _ _ _ _ => simp only [BSSInstr.map_div]; split_ifs <;> simp
        | _ => by_cases hheq : 0 = cfg.head <;> simp [hheq]
  · simp only [hh0, ↓reduceIte, List.map_append, List.sum_append]
    rw [hRsum _ (fun p => by cases p.2 <;> rfl) 1 (h - 1) (by omega)]
    by_cases hpH : h + 1 < L.H
    · simp only [hpH, ↓reduceIte]
      rw [hLsum _ (fun p => by cases p.2 <;> rfl) 1 (h + 1) hpH]
      cases hh' : cfg.halted with
      | some _ => simp [BSSMachine.stepAns_of_halted hh']
      | none =>
        cases hcode : M.code[cfg.pc]? with
        | none => simp [BSSMachine.stepAns_of_none hh' (by rw [toReal_code_getElem?, hcode]; rfl)]
        | some inst =>
          rw [BSSMachine.stepAns_of_some hh' (by rw [toReal_code_getElem?, hcode]; rfl)]
          cases inst with
          | moveLeft _ =>
            simp only [BSSInstr.map_moveLeft, Rat.cast_neg, Rat.cast_one]
            split_ifs <;> first | omega | (norm_num; grind)
          | moveRight _ =>
            simp only [BSSInstr.map_moveRight, Rat.cast_neg, Rat.cast_one]
            split_ifs <;> first | omega | (norm_num; grind)
          | div _ _ _ _ => simp only [BSSInstr.map_div]; split_ifs <;> simp
          | _ => by_cases hheq : h = cfg.head <;> simp [hheq]
    · simp only [hpH, ↓reduceIte, List.map_nil, List.sum_nil, add_zero]
      cases hh' : cfg.halted with
      | some _ => simp [BSSMachine.stepAns_of_halted hh']
      | none =>
        cases hcode : M.code[cfg.pc]? with
        | none => simp [BSSMachine.stepAns_of_none hh' (by rw [toReal_code_getElem?, hcode]; rfl)]
        | some inst =>
          rw [BSSMachine.stepAns_of_some hh' (by rw [toReal_code_getElem?, hcode]; rfl)]
          cases inst with
          | moveLeft _ =>
            simp only [BSSInstr.map_moveLeft, Rat.cast_neg, Rat.cast_one]
            have hltH : h ≤ L.T := (L.lt_H_iff h).mp hh
            have hgeH : ¬ h + 1 ≤ L.T := mt (L.lt_H_iff (h + 1)).mpr hpH
            have hne : h ≠ cfg.head - 1 := by omega
            split_ifs <;> first | omega | (norm_num; grind)
          | moveRight _ =>
            simp only [BSSInstr.map_moveRight, Rat.cast_neg, Rat.cast_one]
            split_ifs <;> first | omega | (norm_num; grind)
          | div _ _ _ _ => simp only [BSSInstr.map_div]; split_ifs <;> simp
          | _ => by_cases hheq : h = cfg.head <;> simp [hheq]

/-- Shared evaluation of the RHS of `stepRegPolys` for register `r`. -/
theorem eval_stepReg_rhs (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) (hLR : L.R = M.numRegs)
    {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig} (ans : Bool)
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (hRg : ∀ r < L.R, padVal x (L.vReg t r) = cfg.regs r)
    (hDivW : ∀ r < L.R, padVal x (L.vDivW t r) =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with
        | some (.div d _ b _) => if d = r ∧ cfg.regs b ≠ 0 then 1 else 0
        | _ => 0)
    (hDivQuot : cfg.halted = none → ∀ d a b next, M.code[cfg.pc]? = some (.div d a b next) →
      cfg.regs b ≠ 0 → padVal x (L.vAux t aDivQuot) = cfg.regs a / cfg.regs b)
    (hMulProd : cfg.halted = none → ∀ d a b next, M.code[cfg.pc]? = some (.mul d a b next) →
      padVal x (L.vAux t aMulProd) = cfg.regs a * cfg.regs b)
    (hHeadVal : padVal x (L.vAux t aHeadVal) = cfg.tape cfg.head)
    (hWitVal : padVal x (L.vAux t aWitVal) = cfg.wit cfg.head)
    {r : ℕ} (hr : r < L.R) :
    ((stepRegPolys M L t)[r]'(by rw [stepRegPolys_length]; exact hr)).eval x = 0 ↔
      padVal x (L.vReg (t + 1) r) = (M.toReal.stepAns ans cfg).regs r := by
  simp only [stepRegPolys, List.getElem_map, List.getElem_range]
  rw [eval_qpAssign_eq_zero]
  simp only [Rat.cast_zero, zero_add, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, Rat.cast_one, Rat.cast_neg,
    one_mul, neg_one_mul]
  rw [hRg r hr, hDivW r hr]
  have hKeepW : ∀ (filt : ℕ × BSSInstr ℚ → Option ℕ),
      (∀ p, filt p = match p.2 with
        | .const d _ _ | .copy d _ _ | .add d _ _ _ | .sub d _ _ _ | .mul d _ _ _
        | .load d _ | .loadWitness d _ => if d = r then some p.1 else none
        | _ => none) →
      ((((indexedCode M).filterMap filt).map fun i =>
        ((L.vState t i, L.vReg t r), (-1 : ℚ))).map fun q =>
          (q.2 : ℝ) * padVal x q.1.1 * padVal x q.1.2).sum =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with
        | some (.const d _ _) | some (.copy d _ _) | some (.add d _ _ _)
        | some (.sub d _ _ _) | some (.mul d _ _ _) | some (.load d _)
        | some (.loadWitness d _) => if d = r then -(cfg.regs r) else 0
        | _ => 0 := by
    intro filt hfilt
    rw [List.map_map, sum_filterMap_eq_sum_map]
    refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
      ((sum_ic_state_mul M hLC hSt fun p =>
        match p.2 with
        | .const d _ _ | .copy d _ _ | .add d _ _ _ | .sub d _ _ _ | .mul d _ _ _
        | .load d _ | .loadWitness d _ => if d = r then -(padVal x (L.vReg t r)) else 0
        | _ => 0).trans ?_)
    · rw [hfilt p]; cases p.2 <;> dsimp only <;> (try split_ifs) <;> simp
    · rw [hRg r hr]
      cases cfg.halted with
      | some _ => rfl
      | none =>
        cases M.code[cfg.pc]? with
        | none => rfl
        | some inst => cases inst <;> rfl
  rw [hKeepW _ (fun p => by cases p.2 <;> rfl)]
  rw [eval_ic_lin_sum M hLC hSt _
    (g := fun inst => match inst with | .const d c _ => if d = r then (c : ℝ) else 0 | _ => 0)
    (fun p => by cases p.2 <;> dsimp only <;> (try split_ifs) <;> simp [mul_comm])]
  rw [eval_ic_flatMap_quad M hLC hSt _
    (g := fun inst => match inst with
      | .copy d s _ => if d = r then padVal x (L.vReg t s) else 0
      | .add d a b _ => if d = r then padVal x (L.vReg t a) + padVal x (L.vReg t b) else 0
      | .sub d a b _ => if d = r then padVal x (L.vReg t a) - padVal x (L.vReg t b) else 0
      | .mul d _ _ _ => if d = r then padVal x (L.vAux t aMulProd) else 0
      | .load d _ => if d = r then padVal x (L.vAux t aHeadVal) else 0
      | .loadWitness d _ => if d = r then padVal x (L.vAux t aWitVal) else 0
      | _ => 0)
    (fun p => by cases p.2 <;> dsimp only <;> (try split_ifs) <;> simp <;> ring)]
  cases hh : cfg.halted with
  | some _ => simp [BSSMachine.stepAns_of_halted hh]
  | none =>
    cases hcode : M.code[cfg.pc]? with
    | none => simp [BSSMachine.stepAns_of_none hh (by rw [toReal_code_getElem?, hcode]; rfl)]
    | some inst =>
      rw [BSSMachine.stepAns_of_some hh (by rw [toReal_code_getElem?, hcode]; rfl)]
      have hreg := instr_regs_lt hcode
      cases inst with
      | div d a b next =>
        simp only [BSSInstr.map_div]
        by_cases hb : cfg.regs b = 0
        · simp [hb]
        · rw [hDivQuot hh d a b next hcode hb]
          by_cases hdr : d = r
          · subst hdr; simp [hb]
          · simp [hb, hdr, Ne.symm hdr]
      | const d c _ =>
        simp only [BSSInstr.map_const]
        by_cases hdr : d = r <;> simp [hdr, Ne.symm]
      | copy d s _ =>
        simp only [BSSInstr.maxReg_copy] at hreg
        simp only [BSSInstr.map_copy]
        rw [hRg s (by omega)]
        by_cases hdr : d = r <;> simp [hdr, Ne.symm]
      | add d a b _ =>
        simp only [BSSInstr.maxReg_add] at hreg
        simp only [BSSInstr.map_add]
        rw [hRg a (by omega), hRg b (by omega)]
        by_cases hdr : d = r <;> simp [hdr, Ne.symm]
      | sub d a b _ =>
        simp only [BSSInstr.maxReg_sub] at hreg
        simp only [BSSInstr.map_sub]
        rw [hRg a (by omega), hRg b (by omega)]
        by_cases hdr : d = r <;> simp [hdr, Ne.symm]
      | mul d a b next =>
        rw [hMulProd hh d a b next hcode]
        simp only [BSSInstr.map_mul]
        by_cases hdr : d = r <;> simp [hdr, Ne.symm]
      | load d _ =>
        rw [hHeadVal]
        simp only [BSSInstr.map_load]
        by_cases hdr : d = r <;> simp [hdr, Ne.symm]
      | loadWitness d _ =>
        rw [hWitVal]
        simp only [BSSInstr.map_loadWitness]
        by_cases hdr : d = r <;> simp [hdr, Ne.symm]
      | _ => simp

/-- Shared evaluation of the RHS of `stepQueryTransPolys` for `qlen` at `q < L.Q`. -/
theorem eval_stepQlen_rhs (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig} (ans : Bool)
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (hQl : ∀ q < L.Q, padVal x (L.vQlen t q) = if q = cfg.qlen then 1 else 0)
    {q : ℕ} (hq : q < L.Q) :
    ((stepQueryTransPolys M L t)[q]'(by rw [stepQueryTransPolys_length]; omega)).eval x = 0 ↔
      padVal x (L.vQlen (t + 1) q) = if q = (M.toReal.stepAns ans cfg).qlen then 1 else 0 := by
  have hget : (stepQueryTransPolys M L t)[q]'(by rw [stepQueryTransPolys_length]; omega) =
      (let ic := indexedCode M
       let pushPCs := ic.filterMap fun p => match p.2 with | .queryPush _ _ => some p.1 | _ => none
       let clearPCs := ic.filterMap fun p => match p.2 with
         | .queryClear _ | .queryOracle _ _ => some p.1 | _ => none
       let linKeep := [(L.vQlen t q, (1 : ℚ))]
       let quadKeep :=
         (pushPCs.map fun i => ((L.vState t i, L.vQlen t q), (-1 : ℚ))) ++
         (clearPCs.map fun i => ((L.vState t i, L.vQlen t q), (-1 : ℚ)))
       if q = 0 then
         qpAssign (L.vQlen (t + 1) 0) 0 (linKeep ++ clearPCs.map fun i => (L.vState t i, (1 : ℚ)))
           quadKeep
       else
         qpAssign (L.vQlen (t + 1) q) 0 linKeep
           (quadKeep ++ pushPCs.map fun i => ((L.vState t i, L.vQlen t (q - 1)), (1 : ℚ)))) := by
    unfold stepQueryTransPolys
    rw [List.getElem_append_left (by simp [hq])]
    simp only [List.getElem_map, List.getElem_range]
    rfl
  rw [hget]
  have hPsum : ∀ (c : ℚ) (k : ℕ), k < L.Q →
      ((((indexedCode M).filterMap fun p => match p.2 with
        | .queryPush _ _ => some p.1 | _ => none).map fun i => ((L.vState t i, L.vQlen t k), c)).map
        fun s => (s.2 : ℝ) * padVal x s.1.1 * padVal x s.1.2).sum =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with
        | some (.queryPush _ _) => if k = cfg.qlen then (c : ℝ) else 0
        | _ => 0 := by
    intro c k hk
    rw [List.map_map, sum_filterMap_eq_sum_map]
    refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
      ((sum_ic_state_mul M hLC hSt fun p =>
        match p.2 with | .queryPush _ _ => (c : ℝ) * padVal x (L.vQlen t k) | _ => 0).trans ?_)
    · cases p.2 <;> simp; ring
    · rw [hQl k hk]
      cases cfg.halted with
      | some _ => rfl
      | none =>
        cases M.code[cfg.pc]? with
        | none => rfl
        | some inst => cases inst with | queryPush _ _ => split_ifs <;> simp | _ => rfl
  have hCsum : ∀ (c : ℚ) (k : ℕ), k < L.Q →
      ((((indexedCode M).filterMap fun p => match p.2 with
        | .queryClear _ | .queryOracle _ _ => some p.1 | _ => none).map fun i =>
          ((L.vState t i, L.vQlen t k), c)).map
        fun s => (s.2 : ℝ) * padVal x s.1.1 * padVal x s.1.2).sum =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with
        | some (.queryClear _) | some (.queryOracle _ _) => if k = cfg.qlen then (c : ℝ) else 0
        | _ => 0 := by
    intro c k hk
    rw [List.map_map, sum_filterMap_eq_sum_map]
    refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
      ((sum_ic_state_mul M hLC hSt fun p =>
        match p.2 with
        | .queryClear _ | .queryOracle _ _ => (c : ℝ) * padVal x (L.vQlen t k)
        | _ => 0).trans ?_)
    · cases p.2 <;> simp <;> ring
    · rw [hQl k hk]
      cases cfg.halted with
      | some _ => rfl
      | none =>
        cases M.code[cfg.pc]? with
        | none => rfl
        | some inst =>
          cases inst with
          | queryClear _ => split_ifs <;> simp
          | queryOracle _ _ => split_ifs <;> simp
          | _ => rfl
  have hClr1 :
      ((((indexedCode M).filterMap fun p => match p.2 with
        | .queryClear _ | .queryOracle _ _ => some p.1 | _ => none).map fun i =>
          (L.vState t i, (1 : ℚ))).map fun s => (s.2 : ℝ) * padVal x s.1).sum =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with
        | some (.queryClear _) | some (.queryOracle _ _) => 1
        | _ => 0 := by
    rw [List.map_map, sum_filterMap_eq_sum_map]
    refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
      ((sum_ic_state_mul M hLC hSt fun p =>
        match p.2 with | .queryClear _ | .queryOracle _ _ => 1 | _ => 0).trans ?_)
    · cases p.2 <;> simp
    · cases cfg.halted with
      | some _ => rfl
      | none =>
        cases M.code[cfg.pc]? with
        | none => rfl
        | some inst => cases inst <;> rfl
  dsimp only
  by_cases hq0 : q = 0
  · subst hq0
    simp only [↓reduceIte]
    rw [eval_qpAssign_eq_zero]
    simp only [Rat.cast_zero, zero_add, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Rat.cast_one, one_mul]
    rw [hQl 0 hq, hPsum (-1) 0 hq, hCsum (-1) 0 hq, hClr1]
    cases hh' : cfg.halted with
    | some _ => by_cases h0 : 0 = cfg.qlen <;> simp [BSSMachine.stepAns_of_halted hh', h0]
    | none =>
      cases hcode : M.code[cfg.pc]? with
      | none =>
        by_cases h0 : 0 = cfg.qlen <;>
          simp [BSSMachine.stepAns_of_none hh' (by rw [toReal_code_getElem?, hcode]; rfl), h0]
      | some inst =>
        rw [BSSMachine.stepAns_of_some hh' (by rw [toReal_code_getElem?, hcode]; rfl)]
        cases inst with
        | queryPush _ _ =>
          by_cases h0 : 0 = cfg.qlen
          · simp [← h0]
          · simp [h0]
        | queryClear _ => by_cases h0 : 0 = cfg.qlen <;> simp [h0]
        | queryOracle _ _ => by_cases h0 : 0 = cfg.qlen <;> simp [h0]
        | div _ _ _ _ =>
          simp only [BSSInstr.map_div]
          split_ifs <;> (by_cases h0 : 0 = cfg.qlen <;> simp [h0])
        | _ => by_cases h0 : 0 = cfg.qlen <;> simp [h0]
  · simp only [hq0, ↓reduceIte]
    rw [eval_qpAssign_eq_zero]
    simp only [Rat.cast_zero, zero_add, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Rat.cast_one, one_mul]
    rw [hQl q hq, hPsum (-1) q hq, hCsum (-1) q hq, hPsum 1 (q - 1) (by omega)]
    cases hh' : cfg.halted with
    | some _ => by_cases h1 : q = cfg.qlen <;> simp [BSSMachine.stepAns_of_halted hh', h1]
    | none =>
      cases hcode : M.code[cfg.pc]? with
      | none =>
        by_cases h1 : q = cfg.qlen <;>
          simp [BSSMachine.stepAns_of_none hh' (by rw [toReal_code_getElem?, hcode]; rfl), h1]
      | some inst =>
        rw [BSSMachine.stepAns_of_some hh' (by rw [toReal_code_getElem?, hcode]; rfl)]
        cases inst with
        | queryPush _ _ =>
          simp only [BSSInstr.map_queryPush, Rat.cast_neg, Rat.cast_one]
          split_ifs <;> first | omega | (norm_num; grind)
        | queryClear _ =>
          by_cases h1 : q = cfg.qlen
          · simp [← h1, hq0]
          · simp [hq0, h1]
        | queryOracle _ _ =>
          by_cases h1 : q = cfg.qlen
          · simp [← h1, hq0]
          · simp [hq0, h1]
        | div _ _ _ _ =>
          simp only [BSSInstr.map_div]
          split_ifs <;> (by_cases h1 : q = cfg.qlen <;> simp [h1])
        | _ => by_cases h1 : q = cfg.qlen <;> simp [h1]

end Papers.arxiv_2502_00680
