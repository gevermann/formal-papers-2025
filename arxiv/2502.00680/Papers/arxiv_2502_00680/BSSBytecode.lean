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

public import Papers.arxiv_2502_00680.BSSBytecodeOps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Bytecode Evaluator for Rational BSS Machines

Top-level simulation of `emitBytecodeEvalCont` (`emitBytecodeEvalCont_sim`) and the combined
TM + bytecode membership theorems `polyTime_bytecode_mem_BP_NPR0` and
`polyTime_bytecode_mem_ExistsRWithOracle`.
-/

public section

namespace Papers.arxiv_2502_00680

open Turing.MultiTapeTM

private theorem encodeBytecode_getElem_chunk (l : List BytecodeOp) (p d : ℕ)
    (hp : p < l.length) (hd : d < 4) :
    (encodeBytecode l)[4 * p + d]'(by rw [encodeBytecode_length]; omega) =
      (encodeBytecodeOp l[p])[d] := by
  induction l generalizing p with
  | nil => simp at hp
  | cons a t ih =>
    cases p with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, encodeBytecode_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [encodeBytecodeOp_length]; exact hd)]
    | succ p' =>
      simp only [encodeBytecode_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [encodeBytecodeOp_length]; omega)]
      have hsub : 4 * (p' + 1) + d - (encodeBytecodeOp a).length = 4 * p' + d := by
        rw [encodeBytecodeOp_length]; omega
      have hp' : p' < t.length := by simp only [List.length_cons] at hp; omega
      have hlt : 4 * p' + d < (encodeBytecode t).length := by rw [encodeBytecode_length]; omega
      have hlt' : 4 * (p' + 1) + d - (encodeBytecodeOp a).length <
          (encodeBytecode t).length := by rw [hsub]; exact hlt
      have hih := ih p' hp'
      have hidx :
          (encodeBytecode t)[4 * (p' + 1) + d - (encodeBytecodeOp a).length]'hlt' =
          (encodeBytecode t)[4 * p' + d]'hlt := by
        congr 1
      exact hidx.trans hih

private theorem bcInv_update {k n outLen idx idx' vIdx vIdx' : ℕ} {out : List Bool}
    {wit : ℕ → ℝ} {stk stk' : List ℝ} {c : BSSConfig} {pc' hd' : ℕ}
    {rg' tp' : ℕ → ℝ} {ql' : ℕ} {qt' : ℕ → ℝ}
    (h : BCInv k n outLen out wit idx vIdx stk c)
    (hr0 : rg' simRZero = 0) (hr1 : rg' simROne = 1) (hrH : rg' simRHead = (hd' : ℝ))
    (hrL : rg' simRLen = (n : ℝ)) (hrOut : rg' simROutLen = (outLen : ℝ))
    (hrIdx : rg' (bcRIdx k) = (idx' : ℝ)) (hrSp : rg' (bcRSp k) = (stk'.length : ℝ))
    (hrVar : rg' (bcRVar k) = (vIdx' : ℝ))
    (htpOut : ∀ j < outLen, tp' (outCell n k j) = if out.getD j false then 1 else 0)
    (htpStk : ∀ j (hj : j < stk'.length),
      tp' (stackCell n k outLen j) = stk'[stk'.length - 1 - j]'(by omega)) :
    BCInv k n outLen out wit idx' vIdx' stk'
      { c with pc := pc', head := hd', regs := rg', tape := tp', qlen := ql', qtape := qt' } :=
  ⟨h.1, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrVar, h.2.2.2.2.2.2.2.2.2.1, htpOut, htpStk⟩

/-- Handler simulation for `.checkIntWit` at `base + 418` when `allowOracle = true`. -/
private theorem bcCheckIntWit_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n outLen idx vIdx H : ℕ} {out : List Bool} {wit : ℕ → ℝ} {stk : List ℝ}
    (hB13 : CodeBlockAt M (base + 418)
      ([.copy simRTgt (bcRVar k) (base + 419)] ++
       emitSeek (base + 419) simRHead simRTgt simROne simRTmp (base + 427) ++
       [.loadWitness (bcRA k) (base + 428),
        .queryClear (base + 429),
        .queryPush (bcRA k) (base + 430),
        .queryOracle (base + 3) (base + 158)]))
    (hRejectAt : M.toReal.code[base + 158]? = some .reject)
    {cD : BSSConfig} (hpcD : cD.pc = base + 418) (hHdD : cD.head ≤ H) (hWitBound : vIdx ≤ H)
    (hInvD : BCInv k n outLen out wit idx vIdx stk cD) :
    ([wit vIdx] ∈ A →
      ∃ (steps : ℕ) (cN : BSSConfig),
        steps ≤ 12 * H + 10 ∧ cN.pc = base + 3 ∧ cN.head ≤ H ∧
        BCInv k n outLen out wit idx vIdx stk cN ∧
        BSSSteps M.toReal A steps cD cN) ∧
    ([wit vIdx] ∉ A →
      ∃ (steps : ℕ) (cR : BSSConfig),
        steps ≤ 12 * H + 11 ∧ cR.halted = some false ∧ BSSSteps M.toReal A steps cD cR) := by
  have hh := hInvD.1
  have h0 := (hB13.append_left).append_left.at_offset (j := 0) (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero, BSSInstr.map_copy] at h0
  let c1 : BSSConfig :=
    { cD with pc := base + 419, regs := Function.update cD.regs simRTgt (vIdx : ℝ) }
  have hst1 : BSSSteps M.toReal A 1 cD c1 := by
    apply BSSSteps.one_of_step
    rw [BSSMachine.step_copy (by exact hh) (by rw [hpcD]; exact h0)]
    simp [hInvD.2.2.2.2.2.2.2.2.1, c1]
  have hSkW : CodeBlockAt M (base + 419)
      (emitSeek (base + 419) simRHead simRTgt simROne simRTmp (base + 427)) := by
    have := (hB13.append_left).append_right
    simpa [Nat.add_assoc] using this
  obtain ⟨sSkW, rgW, hsSkW, hrHW, hprW, hstSkW⟩ :=
    emitSeek_spec hSkW (by decide) (by decide) (by decide) (by decide) (by decide)
      c1 vIdx hh rfl (by simp [c1, hInvD.2.2.2.1]) (by simp [c1]) (by simp [c1, hInvD.2.2.1])
  have hTail := hB13.append_right
  have h9 := hTail.at_offset (j := 0) (by simp)
  have h10 := hTail.at_offset (j := 1) (by simp)
  have h11 := hTail.at_offset (j := 2) (by simp)
  have h12 := hTail.at_offset (j := 3) (by simp)
  simp only [List.length_append, List.length_cons, List.length_nil, emitSeek_length, Nat.add_zero,
    List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_loadWitness,
    BSSInstr.map_queryClear, BSSInstr.map_queryPush, BSSInstr.map_queryOracle] at h9 h10 h11 h12
  have p0 : base + 418 + (1 + 8) = base + 427 := by omega
  have p1 : base + 418 + (1 + 8) + 1 = base + 428 := by omega
  have p2 : base + 418 + (1 + 8) + 2 = base + 429 := by omega
  have p3 : base + 418 + (1 + 8) + 3 = base + 430 := by omega
  rw [p0] at h9; rw [p1] at h10; rw [p2] at h11; rw [p3] at h12
  let rgQ := Function.update rgW (bcRA k) (wit vIdx)
  let qtQ := Function.update cD.qtape 0 (wit vIdx)
  let cQ : BSSConfig :=
    { cD with pc := base + 430, head := vIdx, regs := rgQ, qlen := 1, qtape := qtQ }
  have hstQ3 : BSSSteps M.toReal A 3
      { cD with pc := base + 427, head := vIdx, regs := rgW } cQ := by
    have s0 : M.toReal.step A { cD with pc := base + 427, head := vIdx, regs := rgW } =
        { cD with pc := base + 428, head := vIdx, regs := rgQ } := by
      rw [BSSMachine.step_loadWitness (by exact hh) (by exact h9)]
      simp [hInvD.2.2.2.2.2.2.2.2.2.1, rgQ]
    have s1 : M.toReal.step A { cD with pc := base + 428, head := vIdx, regs := rgQ } =
        { cD with pc := base + 429, head := vIdx, regs := rgQ, qlen := 0 } :=
      BSSMachine.step_queryClear (by exact hh) (by exact h10)
    have s2 : M.toReal.step A { cD with pc := base + 429, head := vIdx, regs := rgQ, qlen := 0 } =
        cQ := by
      rw [BSSMachine.step_queryPush (by exact hh) (by exact h11)]; simp [rgQ, qtQ, cQ]
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  have hCurQ : cQ.currentQuery = [wit vIdx] := by
    rw [BSSConfig.currentQuery_eq_ofFn]; simp [cQ, qtQ]
  dsimp only [c1] at hsSkW
  constructor
  · intro hmem
    let cN : BSSConfig :=
      { cD with pc := base + 3, head := vIdx, regs := rgQ, qlen := 0, qtape := qtQ }
    have hstOra : BSSSteps M.toReal A 1 cQ cN := by
      apply BSSSteps.one_of_step
      rw [BSSMachine.step_queryOracle (by exact hh) (by exact h12), hCurQ]
      simp [hmem, cN, cQ]
    have hPresQ : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRA k →
        rgQ r = cD.regs r := by
      intro r h1' h2' h3' h4'
      simp only [rgQ, Function.update_of_ne h4']
      rw [hprW r h1' h3']; simp [c1, Function.update_of_ne h2']
    have hHeadNeA : simRHead ≠ bcRA k := by change 2 ≠ 15 + 2 * k; omega
    refine ⟨1 + sSkW + 3 + 1, cN, by omega, rfl, hWitBound, ?_,
      ((hst1.trans hstSkW).trans hstQ3).trans hstOra⟩
    exact bcInv_update hInvD
      ((hPresQ simRZero (by decide) (by decide) (by decide)
        (by change 0 ≠ 15 + 2 * k; omega)).trans hInvD.2.1)
      ((hPresQ simROne (by decide) (by decide) (by decide)
        (by change 1 ≠ 15 + 2 * k; omega)).trans hInvD.2.2.1)
      (by simp [rgQ, Function.update_of_ne hHeadNeA, hrHW])
      ((hPresQ simRLen (by decide) (by decide) (by decide)
        (by change 3 ≠ 15 + 2 * k; omega)).trans hInvD.2.2.2.2.1)
      ((hPresQ simROutLen (by decide) (by decide) (by decide)
        (by change 5 ≠ 15 + 2 * k; omega)).trans hInvD.2.2.2.2.2.1)
      (by
        rw [hPresQ (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega) (by change 11 + 2 * k ≠ 8; omega)
          (by change 11 + 2 * k ≠ 9; omega) (by change 11 + 2 * k ≠ 15 + 2 * k; omega)]
        exact hInvD.2.2.2.2.2.2.1)
      (by
        rw [hPresQ (bcRSp k) (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
          (by change 12 + 2 * k ≠ 9; omega) (by change 12 + 2 * k ≠ 15 + 2 * k; omega)]
        exact hInvD.2.2.2.2.2.2.2.1)
      (by
        rw [hPresQ (bcRVar k) (by change 13 + 2 * k ≠ 2; omega) (by change 13 + 2 * k ≠ 8; omega)
          (by change 13 + 2 * k ≠ 9; omega) (by change 13 + 2 * k ≠ 15 + 2 * k; omega)]
        exact hInvD.2.2.2.2.2.2.2.2.1)
      hInvD.2.2.2.2.2.2.2.2.2.2.1 hInvD.2.2.2.2.2.2.2.2.2.2.2
  · intro hmem
    let cR : BSSConfig :=
      { cD with pc := base + 158, head := vIdx, regs := rgQ, qlen := 0, qtape := qtQ }
    have hstOraRej : BSSSteps M.toReal A 2 cQ { cR with halted := some false } := by
      have s0 : M.toReal.step A cQ = cR := by
        rw [BSSMachine.step_queryOracle (by exact hh) (by exact h12), hCurQ]
        simp [hmem, cR, cQ]
      have s1 : M.toReal.step A cR = { cR with halted := some false } :=
        BSSMachine.step_reject (by exact hh) (by exact hRejectAt)
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    exact ⟨1 + sSkW + 3 + 2, { cR with halted := some false }, by omega, rfl,
      ((hst1.trans hstSkW).trans hstQ3).trans hstOraRej⟩

/-- **Exact correctness of `emitBytecodeEvalCont`**: starting at `base` with `encodeBytecode ops`
stored in `outCell n k 0 .. outCell n k (4 * ops.length - 1)`, `emitBytecodeEvalCont` halts in
`O((ops.length + 1) * (H + 1))` steps with exact verdict
`evalBytecodeOps allowOracle A c.wit 0 [] ops`. -/
theorem emitBytecodeEvalCont_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n : ℕ} {allowOracle : Bool}
    (hBlk : CodeBlockAt M base (emitBytecodeEvalCont base k allowOracle))
    (c : BSSConfig) (ops : List BytecodeOp) (H : ℕ)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrZero : c.regs simRZero = 0) (hrOne : c.regs simROne = 1)
    (hrHead : c.regs simRHead = (c.head : ℝ)) (hrLen : c.regs simRLen = (n : ℝ))
    (hrOut : c.regs simROutLen = ((encodeBytecode ops).length : ℝ))
    (hHd : c.head ≤ H)
    (hOutH : outCell n k (5 * ops.length + 4) ≤ H)
    (htpOut : ∀ j (hj : j < (encodeBytecode ops).length),
      c.tape (outCell n k j) = if (encodeBytecode ops)[j] then 1 else 0) :
    ∃ (steps : ℕ) (c' : BSSConfig),
      steps ≤ 10 + (ops.length + 1) * (100 * H + 260) ∧
      c'.halted = some (evalBytecodeOps allowOracle A c.wit 0 [] ops) ∧
      BSSSteps M.toReal A steps c c' := by
  let out := encodeBytecode ops
  let outLen := out.length
  have houtLen : outLen = 4 * ops.length := encodeBytecode_length ops
  -- Extract initial 3 steps (`base .. base + 2`) establishing `BCInv` at `base + 3`.
  have hInitBlk : CodeBlockAt M base
      [ .const (bcRIdx k) 0 (base + 1),
        .const (bcRSp k) 0 (base + 2),
        .const (bcRVar k) 0 (base + 3) ] := by
    exact (((((((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
      ).append_left).append_left).append_left).append_left).append_left).append_left
      ).append_left).append_left).append_left).append_left).append_left
  have h0 := hInitBlk.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
  have h1 := hInitBlk.at_offset (j := 1) (by simp)
  have h2 := hInitBlk.at_offset (j := 2) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const, Rat.cast_zero]
    at h0 h1 h2
  let rInit := Function.update (Function.update (Function.update c.regs (bcRIdx k) 0) (bcRSp k) 0)
    (bcRVar k) 0
  let cInit : BSSConfig := { c with pc := base + 3, regs := rInit }
  have hInitSt : BSSSteps M.toReal A 3 c cInit := by
    have s0 : M.toReal.step A c =
        { c with pc := base + 1, regs := Function.update c.regs (bcRIdx k) 0 } :=
      BSSMachine.step_const (by exact hhalted) (by rw [hpc]; exact h0)
    have s1 : M.toReal.step A
        { c with pc := base + 1, regs := Function.update c.regs (bcRIdx k) 0 } =
        { c with
          pc := base + 2
          regs := Function.update (Function.update c.regs (bcRIdx k) 0) (bcRSp k) 0 } :=
      BSSMachine.step_const (by exact hhalted) (by exact h1)
    have s2 : M.toReal.step A
        { c with
          pc := base + 2
          regs := Function.update (Function.update c.regs (bcRIdx k) 0) (bcRSp k) 0 } = cInit :=
      BSSMachine.step_const (by exact hhalted) (by exact h2)
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  have hInitInv : BCInv k n outLen out c.wit 0 0 [] cInit := by
    have hPresI : ∀ r, r ≠ bcRIdx k → r ≠ bcRSp k → r ≠ bcRVar k → rInit r = c.regs r := by
      intro r h1' h2' h3'
      simp [rInit, Function.update_of_ne h3', Function.update_of_ne h2', Function.update_of_ne h1']
    refine ⟨hhalted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, fun _ h => by simp at h⟩
    · dsimp only [cInit]
      rw [hPresI simRZero (by change 0 ≠ 11 + 2 * k; omega) (by change 0 ≠ 12 + 2 * k; omega)
        (by change 0 ≠ 13 + 2 * k; omega)]; exact hrZero
    · dsimp only [cInit]
      rw [hPresI simROne (by change 1 ≠ 11 + 2 * k; omega) (by change 1 ≠ 12 + 2 * k; omega)
        (by change 1 ≠ 13 + 2 * k; omega)]; exact hrOne
    · dsimp only [cInit]
      rw [hPresI simRHead (by change 2 ≠ 11 + 2 * k; omega) (by change 2 ≠ 12 + 2 * k; omega)
        (by change 2 ≠ 13 + 2 * k; omega)]; exact hrHead
    · dsimp only [cInit]
      rw [hPresI simRLen (by change 3 ≠ 11 + 2 * k; omega) (by change 3 ≠ 12 + 2 * k; omega)
        (by change 3 ≠ 13 + 2 * k; omega)]; exact hrLen
    · dsimp only [cInit]
      rw [hPresI simROutLen (by change 5 ≠ 11 + 2 * k; omega)
        (by change 5 ≠ 12 + 2 * k; omega) (by change 5 ≠ 13 + 2 * k; omega)]
      exact hrOut
    · have h1' : bcRIdx k ≠ bcRVar k := by change 11 + 2 * k ≠ 13 + 2 * k; omega
      have h2' : bcRIdx k ≠ bcRSp k := by change 11 + 2 * k ≠ 12 + 2 * k; omega
      simp only [cInit, rInit, Function.update_of_ne h1', Function.update_of_ne h2',
        Function.update_self, Nat.cast_zero]
    · have h1' : bcRSp k ≠ bcRVar k := by change 12 + 2 * k ≠ 13 + 2 * k; omega
      simp only [cInit, rInit, Function.update_of_ne h1', Function.update_self, List.length_nil,
        Nat.cast_zero]
    · simp only [cInit, rInit, Function.update_self, Nat.cast_zero]
    · intro j hj
      have hgd : out.getD j false = out[j]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      rw [hgd]; exact htpOut j hj
  -- Extract top-level sub-blocks of `emitBytecodeEvalCont`
  have hFetchBlk : CodeBlockAt M (base + 3) (emitFetchBlock base k) :=
    ((((((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
      ).append_left).append_left).append_left).append_left).append_left).append_left
      ).append_left).append_left).append_left).append_left.append_right
  have hDispBlk : CodeBlockAt M (base + 87) (emitDispBlock base k) := by
    have := ((((((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
      ).append_left).append_left).append_left).append_left).append_left).append_left
      ).append_left).append_left).append_left).append_right
    convert this using 1
    · simp [List.length_append, emitReadOutBit_length, Nat.add_assoc]
    · rfl
  have hAcceptAt : M.toReal.code[base + 157]? = some .accept := by
    have := (((((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
      ).append_left).append_left).append_left).append_left).append_left).append_left
      ).append_left).append_left).append_right.at_offset (j := 0) (by simp)
    simpa [List.length_append, emitReadOutBit_length, emitEqTest_length, BSSInstr.map_accept,
      Nat.add_assoc] using this
  have hRejectAt : M.toReal.code[base + 158]? = some .reject := by
    have := ((((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
      ).append_left).append_left).append_left).append_left).append_left).append_left
      ).append_left).append_right.at_offset (j := 0) (by simp)
    simpa [List.length_append, emitReadOutBit_length, emitEqTest_length, BSSInstr.map_reject,
      Nat.add_assoc] using this
  -- Main induction over remaining suffix `rem` of `ops`.
  have hEval : ∀ (rem : List BytecodeOp) (pos vIdx : ℕ) (stk : List ℝ) (cS : BSSConfig)
      (hpos : pos + rem.length = ops.length),
      (∀ i (hi : i < rem.length), ops[pos + i]'(by omega) = rem[i]) →
      vIdx ≤ pos → stk.length ≤ pos →
      cS.pc = base + 3 → cS.head ≤ H →
      BCInv k n outLen out c.wit (4 * pos) vIdx stk cS →
      ∃ (steps : ℕ) (cF : BSSConfig),
        steps ≤ (rem.length + 1) * (100 * H + 260) ∧
        cF.halted = some (evalBytecodeOps allowOracle A c.wit vIdx stk rem) ∧
        BSSSteps M.toReal A steps cS cF := by
    intro rem
    induction rem with
    | nil =>
      intro pos vIdx stk cS hpos _ _ _ hpcS _ hInvS
      obtain ⟨cR, hhR, hstR⟩ :=
        bcFetch_eof_sim hFetchBlk hRejectAt hpcS hInvS (by rw [houtLen]; simp at hpos; omega)
      exact ⟨5, cR, by simp only [List.length_nil]; omega, hhR, hstR⟩
    | cons op rest ih =>
      intro pos vIdx stk cS hpos hrem hvIdx hstk hpcS hHdS hInvS
      have hposLt : pos < ops.length := by simp at hpos; omega
      have hopEq : ops[pos]'hposLt = op := by
        have h0 := hrem 0 (by simp)
        simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
      have hBits : ∀ d (hd : d < 4),
          out.getD (4 * pos + d) false = (encodeBytecodeOp op)[d]'hd := by
        intro d hd
        have hlt : 4 * pos + d < out.length := by change 4 * pos + d < outLen; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          encodeBytecode_getElem_chunk ops pos d hposLt hd, hopEq]
      have hCell4 : ∀ d < 4, outCell n k (4 * pos + d) ≤ H := fun d hd =>
        (outCell_mono (by omega : 4 * pos + d ≤ 5 * ops.length + 4)).trans hOutH
      obtain ⟨sFetch, hdF, rgF, hsFetch, hHdF, hrOpF, hInvF, hstFetch⟩ :=
        bcFetch_sim (A := A) hFetchBlk hpcS hHdS hInvS (by omega) hCell4 hBits
      let cF : BSSConfig := { cS with pc := base + 87, head := hdF, regs := rgF }
      obtain ⟨sDisp, rgD, hsDisp, hpresD, hstDisp⟩ :=
        bcDisp_sim (A := A) hDispBlk hInvF.1 rfl hInvF.2.1 hrOpF
      let cD : BSSConfig := { cF with pc := bcTargetPC base op, regs := rgD }
      have hInvD : BCInv k n outLen out c.wit (4 * (pos + 1)) vIdx stk cD := by
        exact bcInv_update hInvF
          ((hpresD simRZero (by decide)).trans hInvF.2.1)
          ((hpresD simROne (by decide)).trans hInvF.2.2.1)
          (by rw [hpresD simRHead (by decide)]; exact hInvF.2.2.2.1)
          ((hpresD simRLen (by decide)).trans hInvF.2.2.2.2.1)
          ((hpresD simROutLen (by decide)).trans hInvF.2.2.2.2.2.1)
          (by rw [hpresD (bcRIdx k) (by change 11 + 2 * k ≠ 9; omega)]; exact hInvF.2.2.2.2.2.2.1)
          (by rw [hpresD (bcRSp k) (by change 12 + 2 * k ≠ 9; omega)]; exact hInvF.2.2.2.2.2.2.2.1)
          (by
            rw [hpresD (bcRVar k) (by change 13 + 2 * k ≠ 9; omega)]
            exact hInvF.2.2.2.2.2.2.2.2.1)
          hInvF.2.2.2.2.2.2.2.2.2.2.1 hInvF.2.2.2.2.2.2.2.2.2.2.2
      have hPreSt := hstFetch.trans hstDisp
      have hStkCellBound : ∀ j ≤ pos + 1, stackCell n k outLen j ≤ H := fun j hj =>
        (stackCell_le_outCell (by omega : outLen + j ≤ 5 * ops.length + 4)).trans hOutH
      have hWitBound : vIdx ≤ H :=
        ((by omega : vIdx ≤ 5 * ops.length + 4).trans (le_outCell n k _)).trans hOutH
      have hremRest : ∀ i (hi : i < rest.length), ops[pos + 1 + i]'(by simp at hpos; omega) =
          rest[i] := fun i hi => by
        have := hrem (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      have hChain : ∀ {sOp : ℕ} {vIdx' : ℕ} {stk' : List ℝ} {cN : BSSConfig},
          sOp ≤ 52 * H + 110 → vIdx' ≤ pos + 1 → stk'.length ≤ pos + 1 →
          cN.pc = base + 3 → cN.head ≤ H →
          BCInv k n outLen out c.wit (4 * (pos + 1)) vIdx' stk' cN →
          BSSSteps M.toReal A sOp cD cN →
          ∃ (steps : ℕ) (cEnd : BSSConfig),
            steps ≤ (rest.length + 1 + 1) * (100 * H + 260) ∧
            cEnd.halted = some (evalBytecodeOps allowOracle A c.wit vIdx' stk' rest) ∧
            BSSSteps M.toReal A steps cS cEnd := by
        intro sOp vIdx' stk' cN hsOp hv' hst' hpcN hHdN hInvN hstOp
        obtain ⟨sRest, cRest, hsRest, hhRest, hstRest⟩ :=
          ih (pos + 1) vIdx' stk' cN (by simp at hpos; omega) hremRest hv' hst' hpcN hHdN hInvN
        refine ⟨(sFetch + sDisp) + sOp + sRest, cRest, ?_, hhRest,
          (hPreSt.trans hstOp).trans hstRest⟩
        have hstep1 : (sFetch + sDisp) + sOp ≤ 100 * H + 260 := by omega
        calc (sFetch + sDisp) + sOp + sRest
            ≤ (100 * H + 260) + (rest.length + 1) * (100 * H + 260) := Nat.add_le_add hstep1 hsRest
          _ = (rest.length + 1 + 1) * (100 * H + 260) := by ring
      have hhD : cF.halted = none := hInvD.1
      cases op with
      | accept =>
        have h1' : BSSSteps M.toReal A 1 cD { cD with halted := some true } :=
          BSSSteps.one_of_step (BSSMachine.step_accept (by exact hhD) (by exact hAcceptAt))
        refine ⟨sFetch + sDisp + 1, { cD with halted := some true }, ?_, rfl, hPreSt.trans h1'⟩
        exact (show sFetch + sDisp + 1 ≤ 100 * H + 260 by omega).trans
          (Nat.le_mul_of_pos_left _ (by omega))
      | reject =>
        have h1' : BSSSteps M.toReal A 1 cD { cD with halted := some false } :=
          BSSSteps.one_of_step (BSSMachine.step_reject (by exact hhD) (by exact hRejectAt))
        refine ⟨sFetch + sDisp + 1, { cD with halted := some false }, ?_, rfl, hPreSt.trans h1'⟩
        exact (show sFetch + sDisp + 1 ≤ 100 * H + 260 by omega).trans
          (Nat.le_mul_of_pos_left _ (by omega))
      | pushZero =>
        have hB2 : CodeBlockAt M (base + 159)
            (emitSeekStack (base + 159) k 0 ++
              [ .store simRZero (base + 176), .add (bcRSp k) (bcRSp k) simROne (base + 3) ]) := by
          have := (((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
            ).append_left).append_left).append_left).append_left).append_left
            ).append_left).append_right
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length, Nat.add_assoc]
            using this
        obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ :=
          bcPushZero_sim hB2 rfl hHdF (hStkCellBound stk.length (by omega)) hInvD
        exact hChain (by omega) (by omega) (by simp; omega) hpcN hHdN hInvN hstOp
      | dblAdd0 =>
        have hB3 : CodeBlockAt M (base + 177)
            (emitUnaryOp (base + 177) k (base + 3) (base + 158)
              [ .add (bcRA k) (bcRA k) (bcRA k) (base + 197),
                .copy simRTmp simRZero (base + 198) ]) := by
          have := ((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
            ).append_left).append_left).append_left).append_left).append_left).append_right
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
            emitSeekStack_length, Nat.add_assoc] using this
        have hRes := bcUnary_sim (f := fun v => v + v) rfl hB3 hRejectAt rfl hHdF
          (fun _ s hs => hStkCellBound s.length (by rw [hs] at hstk; simp at hstk; omega)) hInvD
          (fun c1 v hh1 hpc1 hr01 _ hra1 hBody => by
            have hb0 := hBody.at_offset (j := 0) (by simp); rw [Nat.add_zero] at hb0
            have hb1 := hBody.at_offset (j := 1) (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_add,
              BSSInstr.map_copy] at hb0 hb1
            have hb1' : M.toReal.code[base + 197]? =
                some (.copy simRTmp simRZero (base + 198)) := by
              convert hb1 using 2
            have hp2 : base + 177 + 21 = base + 198 := by omega
            let rg2 := Function.update (Function.update c1.regs (bcRA k) (v + v)) simRTmp 0
            have hZeroNeA : simRZero ≠ bcRA k := by change 0 ≠ 15 + 2 * k; omega
            have hANeTmp : bcRA k ≠ simRTmp := by change 15 + 2 * k ≠ 9; omega
            refine ⟨rg2, by simp [rg2, Function.update_of_ne hANeTmp],
              fun r h1' h2' => by simp [rg2, Function.update_of_ne h1', Function.update_of_ne h2'],
              ?_⟩
            have s0 : M.toReal.step A c1 =
                { c1 with pc := base + 197, regs := Function.update c1.regs (bcRA k) (v + v) } := by
              rw [BSSMachine.step_add (by exact hh1) (by rw [hpc1]; exact hb0)]; simp [hra1]
            have s1 : M.toReal.step A
                { c1 with pc := base + 197, regs := Function.update c1.regs (bcRA k) (v + v) } =
                { c1 with pc := base + 177 + 21, regs := rg2 } := by
              rw [BSSMachine.step_copy (by exact hh1) (by exact hb1')]
              simp [Function.update_of_ne hZeroNeA, hr01, hp2, rg2]
            exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1))
        cases stk with
        | nil =>
          obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨sFetch + sDisp + 3, cR, ?_, hhR, hPreSt.trans hstR⟩
          exact (show sFetch + sDisp + 3 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        | cons v s =>
          obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes
          exact hChain (by omega) (by omega) (by simp at hstk ⊢; omega) hpcN hHdN hInvN hstOp
      | dblAdd1 =>
        have hB4 : CodeBlockAt M (base + 199)
            (emitUnaryOp (base + 199) k (base + 3) (base + 158)
              [ .add (bcRA k) (bcRA k) (bcRA k) (base + 219),
                .add (bcRA k) (bcRA k) simROne (base + 220) ]) := by
          have := (((((((((hBlk.append_left).append_left).append_left).append_left).append_left
            ).append_left).append_left).append_left).append_left).append_right
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
            emitSeekStack_length, emitUnaryOp_length, Nat.add_assoc] using this
        have hRes := bcUnary_sim (f := fun v => v + v + 1) rfl hB4 hRejectAt rfl hHdF
          (fun _ s hs => hStkCellBound s.length (by rw [hs] at hstk; simp at hstk; omega)) hInvD
          (fun c1 v hh1 hpc1 _ hr11 hra1 hBody => by
            have hb0 := hBody.at_offset (j := 0) (by simp); rw [Nat.add_zero] at hb0
            have hb1 := hBody.at_offset (j := 1) (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_add]
              at hb0 hb1
            have hb1' : M.toReal.code[base + 219]? =
                some (.add (bcRA k) (bcRA k) simROne (base + 220)) := by
              convert hb1 using 2
            have hp2 : base + 199 + 21 = base + 220 := by omega
            let rg2 := Function.update (Function.update c1.regs (bcRA k) (v + v)) (bcRA k)
              (v + v + 1)
            have hOneNeA : simROne ≠ bcRA k := by change 1 ≠ 15 + 2 * k; omega
            refine ⟨rg2, by simp [rg2], fun r _ h2' => by simp [rg2, Function.update_of_ne h2'], ?_⟩
            have s0 : M.toReal.step A c1 =
                { c1 with pc := base + 219, regs := Function.update c1.regs (bcRA k) (v + v) } := by
              rw [BSSMachine.step_add (by exact hh1) (by rw [hpc1]; exact hb0)]; simp [hra1]
            have s1 : M.toReal.step A
                { c1 with pc := base + 219, regs := Function.update c1.regs (bcRA k) (v + v) } =
                { c1 with pc := base + 199 + 21, regs := rg2 } := by
              rw [BSSMachine.step_add (by exact hh1) (by exact hb1')]
              simp [Function.update_of_ne hOneNeA, hr11, hp2, rg2]
            exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1))
        cases stk with
        | nil =>
          obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨sFetch + sDisp + 3, cR, ?_, hhR, hPreSt.trans hstR⟩
          exact (show sFetch + sDisp + 3 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        | cons v s =>
          obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes
          exact hChain (by omega) (by omega) (by simp at hstk ⊢; omega) hpcN hHdN hInvN hstOp
      | neg =>
        have hB5 : CodeBlockAt M (base + 221)
            (emitUnaryOp (base + 221) k (base + 3) (base + 158)
              [ .sub (bcRA k) simRZero (bcRA k) (base + 241),
                .copy simRTmp simRZero (base + 242) ]) := by
          have := ((((((((hBlk.append_left).append_left).append_left).append_left).append_left
            ).append_left).append_left).append_left).append_right
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
            emitSeekStack_length, emitUnaryOp_length, Nat.add_assoc] using this
        have hRes := bcUnary_sim (f := fun v => -v) rfl hB5 hRejectAt rfl hHdF
          (fun _ s hs => hStkCellBound s.length (by rw [hs] at hstk; simp at hstk; omega)) hInvD
          (fun c1 v hh1 hpc1 hr01 _ hra1 hBody => by
            have hb0 := hBody.at_offset (j := 0) (by simp); rw [Nat.add_zero] at hb0
            have hb1 := hBody.at_offset (j := 1) (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
              BSSInstr.map_copy] at hb0 hb1
            have hb1' : M.toReal.code[base + 241]? =
                some (.copy simRTmp simRZero (base + 242)) := by
              convert hb1 using 2
            have hp2 : base + 221 + 21 = base + 242 := by omega
            let rg2 := Function.update (Function.update c1.regs (bcRA k) (-v)) simRTmp 0
            have hZeroNeA : simRZero ≠ bcRA k := by change 0 ≠ 15 + 2 * k; omega
            have hANeTmp : bcRA k ≠ simRTmp := by change 15 + 2 * k ≠ 9; omega
            refine ⟨rg2, by simp [rg2, Function.update_of_ne hANeTmp],
              fun r h1' h2' => by simp [rg2, Function.update_of_ne h1', Function.update_of_ne h2'],
              ?_⟩
            have s0 : M.toReal.step A c1 =
                { c1 with pc := base + 241, regs := Function.update c1.regs (bcRA k) (-v) } := by
              rw [BSSMachine.step_sub (by exact hh1) (by rw [hpc1]; exact hb0)]
              simp [hr01, hra1]
            have s1 : M.toReal.step A
                { c1 with pc := base + 241, regs := Function.update c1.regs (bcRA k) (-v) } =
                { c1 with pc := base + 221 + 21, regs := rg2 } := by
              rw [BSSMachine.step_copy (by exact hh1) (by exact hb1')]
              simp [Function.update_of_ne hZeroNeA, hr01, hp2, rg2]
            exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1))
        cases stk with
        | nil =>
          obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨sFetch + sDisp + 3, cR, ?_, hhR, hPreSt.trans hstR⟩
          exact (show sFetch + sDisp + 3 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        | cons v s =>
          obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes
          exact hChain (by omega) (by omega) (by simp at hstk ⊢; omega) hpcN hHdN hInvN hstOp
      | add =>
        have hB6 : CodeBlockAt M (base + 243)
            (emitBinaryOp (base + 243) k (base + 3) (base + 158)
              (.add (bcRA k) (bcRA k) (bcRB k) (base + 281))) := by
          have := (((((((hBlk.append_left).append_left).append_left).append_left).append_left
            ).append_left).append_left).append_right
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
            emitSeekStack_length, emitUnaryOp_length, Nat.add_assoc] using this
        have hRes := bcBinary_sim (A := A) (f := fun a b => some (a + b)) hB6 hRejectAt rfl hHdF
          (fun _ _ s hs => ⟨hStkCellBound (s.length + 1) (by rw [hs] at hstk; simp at hstk; omega),
            hStkCellBound s.length (by rw [hs] at hstk; simp at hstk; omega)⟩) hInvD
          (fun c1 a b hh1 hpc1 ha hb hcode => by
            rw [BSSMachine.step_add (by exact hh1) (by rw [hpc1]; simpa using hcode)]
            simp [ha, hb])
        rcases stk with _ | ⟨b, _ | ⟨a, s⟩⟩
        · obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨sFetch + sDisp + 4, cR, ?_, hhR, hPreSt.trans hstR⟩
          exact (show sFetch + sDisp + 4 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        · obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨sFetch + sDisp + 4, cR, ?_, hhR, hPreSt.trans hstR⟩
          exact (show sFetch + sDisp + 4 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        · obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes
          exact hChain (by omega) (by omega) (by simp at hstk ⊢; omega) hpcN hHdN hInvN hstOp
      | mul =>
        have hB7 : CodeBlockAt M (base + 283)
            (emitBinaryOp (base + 283) k (base + 3) (base + 158)
              (.mul (bcRA k) (bcRA k) (bcRB k) (base + 321))) := by
          have := ((((((hBlk.append_left).append_left).append_left).append_left).append_left
            ).append_left).append_right
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
            emitSeekStack_length, emitUnaryOp_length, emitBinaryOp_length, Nat.add_assoc] using this
        have hRes := bcBinary_sim (A := A) (f := fun a b => some (a * b)) hB7 hRejectAt rfl hHdF
          (fun _ _ s hs => ⟨hStkCellBound (s.length + 1) (by rw [hs] at hstk; simp at hstk; omega),
            hStkCellBound s.length (by rw [hs] at hstk; simp at hstk; omega)⟩) hInvD
          (fun c1 a b hh1 hpc1 ha hb hcode => by
            rw [BSSMachine.step_mul (by exact hh1) (by rw [hpc1]; simpa using hcode)]
            simp [ha, hb])
        rcases stk with _ | ⟨b, _ | ⟨a, s⟩⟩
        · obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨sFetch + sDisp + 4, cR, ?_, hhR, hPreSt.trans hstR⟩
          exact (show sFetch + sDisp + 4 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        · obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨sFetch + sDisp + 4, cR, ?_, hhR, hPreSt.trans hstR⟩
          exact (show sFetch + sDisp + 4 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        · obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes
          exact hChain (by omega) (by omega) (by simp at hstk ⊢; omega) hpcN hHdN hInvN hstOp
      | div =>
        have hB8 : CodeBlockAt M (base + 323)
            (emitBinaryOp (base + 323) k (base + 3) (base + 158)
              (.div (bcRA k) (bcRA k) (bcRB k) (base + 361))) := by
          have := (((((hBlk.append_left).append_left).append_left).append_left).append_left
            ).append_right
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
            emitSeekStack_length, emitUnaryOp_length, emitBinaryOp_length, Nat.add_assoc] using this
        have hRes := bcBinary_sim (A := A) (f := fun a b => if b = 0 then none else some (a / b))
          hB8 hRejectAt rfl hHdF
          (fun _ _ s hs => ⟨hStkCellBound (s.length + 1) (by rw [hs] at hstk; simp at hstk; omega),
            hStkCellBound s.length (by rw [hs] at hstk; simp at hstk; omega)⟩) hInvD
          (fun c1 a b hh1 hpc1 ha hb hcode => by
            by_cases hb0 : b = 0 <;>
              (simp only [hb0, ↓reduceIte];
               rw [BSSMachine.step_div (by exact hh1) (by rw [hpc1]; simpa using hcode)];
               simp [ha, hb, hb0]))
        rcases stk with _ | ⟨b, _ | ⟨a, s⟩⟩
        · obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨sFetch + sDisp + 4, cR, ?_, hhR, hPreSt.trans hstR⟩
          exact (show sFetch + sDisp + 4 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        · obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨sFetch + sDisp + 4, cR, ?_, hhR, hPreSt.trans hstR⟩
          exact (show sFetch + sDisp + 4 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        · by_cases hb0 : b = 0
          · simp only [hb0, ↓reduceIte] at hRes
            obtain ⟨sOp, cR, hsOp, hhR, hstR⟩ := hRes
            refine ⟨(sFetch + sDisp) + sOp, cR, ?_, by simp [hb0, hhR],
              hPreSt.trans hstR⟩
            have h1' : (sFetch + sDisp) + sOp ≤ 100 * H + 260 := by omega
            exact h1'.trans (Nat.le_mul_of_pos_left _ (by omega))
          · simp only [hb0, ↓reduceIte] at hRes
            obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes
            simpa [hb0] using
              hChain (by omega) (by omega) (by simp at hstk ⊢; omega) hpcN hHdN hInvN hstOp
      | varReset =>
        have hB9 : M.toReal.code[base + 363]? = some (.const (bcRVar k) 0 (base + 3)) := by
          have := ((((hBlk.append_left).append_left).append_left).append_left
            ).append_right.at_offset (j := 0) (by simp)
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
            emitSeekStack_length, emitUnaryOp_length, emitBinaryOp_length, BSSInstr.map_const,
            Nat.add_assoc] using this
        let cN : BSSConfig := { cD with pc := base + 3, regs := Function.update rgD (bcRVar k) 0 }
        have h1' : BSSSteps M.toReal A 1 cD cN :=
          BSSSteps.one_of_step (BSSMachine.step_const (by exact hhD) (by exact hB9))
        have hInvN : BCInv k n outLen out c.wit (4 * (pos + 1)) 0 stk cN :=
          bcInv_update hInvD
            (by rw [Function.update_of_ne (by change 0 ≠ 13 + 2 * k; omega)]; exact hInvD.2.1)
            (by rw [Function.update_of_ne (by change 1 ≠ 13 + 2 * k; omega)]; exact hInvD.2.2.1)
            (by
              rw [Function.update_of_ne (by change 2 ≠ 13 + 2 * k; omega)]
              exact hInvD.2.2.2.1)
            (by
              rw [Function.update_of_ne (by change 3 ≠ 13 + 2 * k; omega)]
              exact hInvD.2.2.2.2.1)
            (by
              rw [Function.update_of_ne (by change 5 ≠ 13 + 2 * k; omega)]
              exact hInvD.2.2.2.2.2.1)
            (by
              rw [Function.update_of_ne (by change 11 + 2 * k ≠ 13 + 2 * k; omega)]
              exact hInvD.2.2.2.2.2.2.1)
            (by
              rw [Function.update_of_ne (by change 12 + 2 * k ≠ 13 + 2 * k; omega)]
              exact hInvD.2.2.2.2.2.2.2.1)
            (by simp)
            hInvD.2.2.2.2.2.2.2.2.2.2.1 hInvD.2.2.2.2.2.2.2.2.2.2.2
        exact hChain (by omega) (by omega) (by omega) rfl hHdF hInvN h1'
      | varInc =>
        have hB10 : M.toReal.code[base + 364]? =
            some (.add (bcRVar k) (bcRVar k) simROne (base + 3)) := by
          have := (((hBlk.append_left).append_left).append_left
            ).append_right.at_offset (j := 0) (by simp)
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
            emitSeekStack_length, emitUnaryOp_length, emitBinaryOp_length, BSSInstr.map_add,
            Nat.add_assoc] using this
        let cN : BSSConfig :=
          { cD with pc := base + 3, regs := Function.update rgD (bcRVar k) ((vIdx : ℝ) + 1) }
        have hrv : rgD (bcRVar k) = (vIdx : ℝ) := hInvD.2.2.2.2.2.2.2.2.1
        have hr1 : rgD simROne = 1 := hInvD.2.2.1
        have h1' : BSSSteps M.toReal A 1 cD cN := by
          apply BSSSteps.one_of_step
          rw [BSSMachine.step_add (by exact hhD) (by exact hB10)]; simp [cD, hrv, hr1, cN]
        have hInvN : BCInv k n outLen out c.wit (4 * (pos + 1)) (vIdx + 1) stk cN :=
          bcInv_update hInvD
            (by rw [Function.update_of_ne (by change 0 ≠ 13 + 2 * k; omega)]; exact hInvD.2.1)
            (by rw [Function.update_of_ne (by change 1 ≠ 13 + 2 * k; omega)]; exact hInvD.2.2.1)
            (by
              rw [Function.update_of_ne (by change 2 ≠ 13 + 2 * k; omega)]
              exact hInvD.2.2.2.1)
            (by
              rw [Function.update_of_ne (by change 3 ≠ 13 + 2 * k; omega)]
              exact hInvD.2.2.2.2.1)
            (by
              rw [Function.update_of_ne (by change 5 ≠ 13 + 2 * k; omega)]
              exact hInvD.2.2.2.2.2.1)
            (by
              rw [Function.update_of_ne (by change 11 + 2 * k ≠ 13 + 2 * k; omega)]
              exact hInvD.2.2.2.2.2.2.1)
            (by
              rw [Function.update_of_ne (by change 12 + 2 * k ≠ 13 + 2 * k; omega)]
              exact hInvD.2.2.2.2.2.2.2.1)
            (by simp)
            hInvD.2.2.2.2.2.2.2.2.2.2.1 hInvD.2.2.2.2.2.2.2.2.2.2.2
        exact hChain (by omega) (by omega) (by omega) rfl hHdF hInvN h1'
      | pushWit =>
        have hB11 : CodeBlockAt M (base + 365)
            ([ .copy simRTgt (bcRVar k) (base + 366) ] ++
             emitSeek (base + 366) simRHead simRTgt simROne simRTmp (base + 374) ++
             [ .loadWitness (bcRA k) (base + 375) ] ++
             emitSeekStack (base + 375) k 0 ++
             [ .store (bcRA k) (base + 392), .add (bcRSp k) (bcRSp k) simROne (base + 3) ]) := by
          have := ((hBlk.append_left).append_left).append_right
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
            emitSeekStack_length, emitUnaryOp_length, emitBinaryOp_length, Nat.add_assoc] using this
        obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ :=
          bcPushWit_sim (A := A) hB11 rfl hHdF hWitBound
            (hStkCellBound stk.length (by omega)) hInvD
        exact hChain (by omega) (by omega) (by simp; omega) hpcN hHdN hInvN hstOp
      | checkZero =>
        have hB12 : CodeBlockAt M (base + 393)
            ([ .sub simRTmp (bcRSp k) simROne (base + 394),
               .branchGe simRTmp (base + 395) (base + 158) ] ++
             emitSeekStack (base + 395) k 1 ++
             [ .load (bcRA k) (base + 412),
               .sub (bcRSp k) (bcRSp k) simROne (base + 413) ] ++
             emitEqTest (base + 413) (bcRA k) simRZero simRTmp 0 (base + 3) (base + 158)) := by
          have := (hBlk.append_left).append_right
          simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
            emitSeekStack_length, emitSeek_length, emitUnaryOp_length, emitBinaryOp_length,
            Nat.add_assoc] using this
        have hRes := bcCheckZero_sim (A := A) hB12 hRejectAt rfl hHdF
          (fun _ s hs => hStkCellBound s.length (by rw [hs] at hstk; simp at hstk; omega)) hInvD
        cases stk with
        | nil =>
          obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨sFetch + sDisp + 3, cR, ?_, hhR, hPreSt.trans hstR⟩
          exact (show sFetch + sDisp + 3 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        | cons v s =>
          by_cases hv0 : v = 0
          · simp only [hv0, ↓reduceIte] at hRes
            obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes
            simpa [hv0] using
              hChain (by omega) (by omega) (by simp at hstk; omega) hpcN hHdN hInvN hstOp
          · simp only [hv0, ↓reduceIte] at hRes
            obtain ⟨sOp, cR, hsOp, hhR, hstR⟩ := hRes
            refine ⟨(sFetch + sDisp) + sOp, cR, ?_, by simp [hv0, hhR],
              hPreSt.trans hstR⟩
            have h1' : (sFetch + sDisp) + sOp ≤ 100 * H + 260 := by omega
            exact h1'.trans (Nat.le_mul_of_pos_left _ (by omega))
      | checkIntWit =>
        have hB13 := hBlk.append_right
        cases allowOracle with
        | false =>
          have h0' := hB13.at_offset (j := 0) (by simp)
          simp only [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
            emitEqTest_length, emitSeekStack_length, emitSeek_length, emitUnaryOp_length,
            emitBinaryOp_length, Bool.false_eq_true, ↓reduceIte, List.getElem_replicate,
            BSSInstr.map_reject, Nat.add_zero] at h0'
          have hpc418 : base + (3 + 84 + 70 + 1 + 1 + 18 + 22 + 22 + 22 + 40 + 40 + 40 + 1 + 1 +
              28 + 25) = base + 418 := by omega
          rw [hpc418] at h0'
          have h1' : BSSSteps M.toReal A 1 cD { cD with halted := some false } :=
            BSSSteps.one_of_step (BSSMachine.step_reject (by exact hhD) (by exact h0'))
          refine ⟨(sFetch + sDisp) + 1, { cD with halted := some false }, ?_,
            by simp, hPreSt.trans h1'⟩
          exact (show (sFetch + sDisp) + 1 ≤ 100 * H + 260 by omega).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        | true =>
          have hB13' : CodeBlockAt M (base + 418)
              ([ .copy simRTgt (bcRVar k) (base + 419) ] ++
               emitSeek (base + 419) simRHead simRTgt simROne simRTmp (base + 427) ++
               [ .loadWitness (bcRA k) (base + 428),
                 .queryClear (base + 429),
                 .queryPush (bcRA k) (base + 430),
                 .queryOracle (base + 3) (base + 158) ]) := by
            simpa [List.length_append, emitReadOutBit_length, emitEqTest_length,
              emitSeekStack_length, emitSeek_length, emitUnaryOp_length, emitBinaryOp_length,
              Nat.add_assoc] using hB13
          have hRes := bcCheckIntWit_sim (A := A) hB13' hRejectAt rfl hHdF hWitBound hInvD
          classical
          by_cases hmem : [c.wit vIdx] ∈ A
          · obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes.1 hmem
            simpa [hmem] using
              hChain (by omega) (by omega) (by omega) hpcN hHdN hInvN hstOp
          · obtain ⟨sOp, cR, hsOp, hhR, hstR⟩ := hRes.2 hmem
            refine ⟨(sFetch + sDisp) + sOp, cR, ?_, by simp [hmem, hhR],
              hPreSt.trans hstR⟩
            have h1' : (sFetch + sDisp) + sOp ≤ 100 * H + 260 := by omega
            exact h1'.trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨sEval, cF, hsEval, hhF, hstEval⟩ :=
    hEval ops 0 0 [] cInit (by simp) (fun i _ => by simp) le_rfl le_rfl rfl hHd hInitInv
  exact ⟨3 + sEval, cF, by omega, hhF, hInitSt.trans hstEval⟩

/-! ### Top-level membership theorems for `BP(NP_R^0)` and `∃ℝ^A` -/

/-- Combined TM + bytecode BSS simulation: if `f : List Bool → List BytecodeOp` compiles in
polynomial time (`ComputableInPolyTime (encodeBytecode ∘ f) encBits encBits`), then there is a
rational BSS machine `M` (oracle-free when `allowOracle = false`) and polynomial `p` whose exact
acceptance on `(bitsToReals w, z)` in `p.eval w.length` steps equals
`evalBytecodeOps allowOracle A (fun j => z.getD j 0) 0 [] (f w) = true`. -/
theorem exists_bssMachine_for_bytecode {f : List Bool → List BytecodeOp}
    (hf : ComputableInPolyTime (fun w => encodeBytecode (f w)) encBits encBits)
    (allowOracle : Bool) :
    ∃ (M : RationalBSSMachine) (p : Polynomial ℕ),
      (allowOracle = false → M.IsOracleFree) ∧
      ∀ (A : Set (List ℝ)) (w : List Bool) (z : List ℝ),
        M.toReal.AcceptsIn A (bitsToReals w) z (p.eval w.length) ↔
          evalBytecodeOps allowOracle A (fun j => z.getD j 0) 0 [] (f w) = true := by
  classical
  obtain ⟨pTime, pSpace, hpT, _, k, State, hFin, tm, hComp⟩ := hf
  have : Fintype State := Fintype.ofFinite State
  let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let base := tmPhaseDonePC (k := k) e
  let M : RationalBSSMachine := ⟨emitTMPhase e tm ++ emitBytecodeEvalCont base k allowOracle⟩
  obtain ⟨cT, dT, hcT⟩ := Cslib.polynomiallyBounded_iff_le.mp hpT
  let qT : Polynomial ℕ := Polynomial.C cT * (Polynomial.X + 1) ^ dT
  let HPoly : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 2) +
    Polynomial.C (2 * k + 1) * (Polynomial.C 5 * qT + Polynomial.C 4) +
    Polynomial.C (2 * k + 2)
  let stepCostPoly : Polynomial ℕ :=
    Polynomial.C (2 * k + 2) * (Polynomial.C 12 * HPoly + Polynomial.C 14) +
    Polynomial.C (5 * (k + 2) * (allTMKeys (k := k) e).length + 30)
  let totalPoly : Polynomial ℕ :=
    Polynomial.C (7 + k + 10) + qT * stepCostPoly +
    (qT + 1) * (Polynomial.C 100 * HPoly + Polynomial.C 260)
  refine ⟨M, totalPoly, ?_, ?_⟩
  · intro hfalse
    subst hfalse
    exact blockOracleFree_append (emitTMPhase_oracleFree e tm)
      (emitBytecodeEvalCont_oracleFree base k)
  · intro A w z
    have hRun := hComp w
    obtain ⟨rp, hrpHead, hrpHalt, hrpOut, hrpLen, _⟩ :=
      (computesInTimeAndSpace_iff_exists_runPath (tm := tm) (input := w)
        (output := encodeBytecode (f w)) (t := pTime w.length) (s := pSpace w.length)).mp hRun
    have hTle : pTime w.length ≤ qT.eval w.length := by simpa [qT] using hcT w.length
    have hHaltT : (tm.runFrom (tm.initCfg w) (qT.eval w.length)).state = none := by
      have h1' : tm.runFrom (tm.initCfg w) rp.length = rp.last := by
        rw [← hrpHead]; exact (tm.runPath_last_eq_runFrom rp).symm
      have h2' : (tm.runFrom (tm.initCfg w) rp.length).state = none := by rw [h1']; exact hrpHalt
      rw [tm.runFrom_eq_of_halt (tm.initCfg w) (hrpLen.trans hTle) h2', h2']
    have hOutEq :
        (tm.runFrom (tm.initCfg w) (qT.eval w.length)).output = encodeBytecode (f w) := by
      have h1' : tm.runFrom (tm.initCfg w) rp.length = rp.last := by
        rw [← hrpHead]; exact (tm.runPath_last_eq_runFrom rp).symm
      have h2' : (tm.runFrom (tm.initCfg w) rp.length).state = none := by rw [h1']; exact hrpHalt
      rw [tm.runFrom_eq_of_halt (tm.initCfg w) (hrpLen.trans hTle) h2', h1', hrpOut]
    have hOpsLenLe : (f w).length ≤ qT.eval w.length := by
      have h1' := (runFrom_workTapePos_and_output_le tm w (qT.eval w.length)).2
      rw [hOutEq, encodeBytecode_length] at h1'
      omega
    have hTmBlk : CodeBlockAt M 0 (emitTMPhase e tm) := (codeBlockAt_self M.code).append_left
    have hBcBlk : CodeBlockAt M base (emitBytecodeEvalCont base k allowOracle) := by
      have := (codeBlockAt_self M.code).append_right
      simpa [emitTMPhase_length, base] using this
    obtain ⟨s1, c1, hs1, hpc1, hhalted1, hHd1, hr01, hr11, hrH1, hrL1, hrOut1, htpOut1, hwit1,
      hst1⟩ := emitTMPhase_sim e tm M A hTmBlk w z hHaltT
    rw [hOutEq] at hrOut1 htpOut1
    have hHEval : HPoly.eval w.length =
        (w.length + 2) + (2 * k + 1) * (5 * qT.eval w.length + 4) + (2 * k + 2) := by
      simp [HPoly]
    have hHdLeH : c1.head ≤ HPoly.eval w.length := by
      have h1' : (2 * k + 1) * (qT.eval w.length + 1) ≤ (2 * k + 1) * (5 * qT.eval w.length + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hOutH : outCell w.length k (5 * (f w).length + 4) ≤ HPoly.eval w.length := by
      rw [hHEval]
      have h1' := outCell_le_bound w.length k (5 * (f w).length + 4)
      have : (2 * k + 1) * (5 * (f w).length + 4) ≤ (2 * k + 1) * (5 * qT.eval w.length + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨s2, c2, hs2, hhalted2, hst2⟩ :=
      emitBytecodeEvalCont_sim (A := A) hBcBlk c1 (f w) (HPoly.eval w.length) hhalted1 hpc1 hr01
        hr11 hrH1 hrL1 hrOut1 hHdLeH hOutH htpOut1
    have hwitFn : c1.wit = fun j => z.getD j 0 := by
      rw [hwit1]; funext j
      rw [BSSConfig.init_wit_apply]
      by_cases hj : j < z.length <;> simp [List.getD_eq_getElem?_getD, hj]
    rw [hwitFn] at hhalted2
    have hStepLe : s1 + s2 ≤ totalPoly.eval w.length := by
      have hHle : (w.length + 2) + (2 * k + 1) * (qT.eval w.length + 1) + 2 * k + 2 ≤
          HPoly.eval w.length := by
        rw [hHEval]
        have : (2 * k + 1) * (qT.eval w.length + 1) ≤ (2 * k + 1) * (5 * qT.eval w.length + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hsc1 : (2 * k + 2) * (12 * ((w.length + 2) + (2 * k + 1) * (qT.eval w.length + 1) +
            2 * k + 2) + 14) + 5 * (k + 2) * (allTMKeys (k := k) e).length + 30 ≤
            stepCostPoly.eval w.length := by
        have hsp : stepCostPoly.eval w.length =
            (2 * k + 2) * (12 * HPoly.eval w.length + 14) +
            5 * (k + 2) * (allTMKeys (k := k) e).length + 30 := by simp [stepCostPoly]; ring
        rw [hsp]
        have := Nat.mul_le_mul_left (2 * k + 2)
          (show 12 * ((w.length + 2) + (2 * k + 1) * (qT.eval w.length + 1) + 2 * k + 2) + 14 ≤
            12 * HPoly.eval w.length + 14 by omega)
        omega
      have hs1' : s1 ≤ (7 + k) + qT.eval w.length * stepCostPoly.eval w.length :=
        hs1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsc1) _)
      have hs2' : s2 ≤ 10 + (qT.eval w.length + 1) * (100 * HPoly.eval w.length + 260) :=
        hs2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 10)
      have hTot : totalPoly.eval w.length =
          (7 + k + 10) + qT.eval w.length * stepCostPoly.eval w.length +
          (qT.eval w.length + 1) * (100 * HPoly.eval w.length + 260) := by
        simp [totalPoly]
      omega
    have hRunAt : M.toReal.run A (bitsToReals w) z (s1 + s2) = c2 := (hst1.trans hst2).eq_run
    have hHaltEq : (M.toReal.run A (bitsToReals w) z (totalPoly.eval w.length)).halted =
        some (evalBytecodeOps allowOracle A (fun j => z.getD j 0) 0 [] (f w)) := by
      have h1' : (M.toReal.run A (bitsToReals w) z (s1 + s2)).halted =
          some (evalBytecodeOps allowOracle A (fun j => z.getD j 0) 0 [] (f w)) := by
        rw [hRunAt, hhalted2]
      rw [BSSMachine.run_eq_of_halted hStepLe h1', h1']
    rw [BSSMachine.acceptsIn_iff, hHaltEq, Option.some.injEq]

/-- Any language decided by an oracle-free polynomial-time-compiled bytecode program belongs to
`BP_NPR0`. -/
theorem polyTime_bytecode_mem_BP_NPR0 {f : List Bool → List BytecodeOp}
    (hf : ComputableInPolyTime (fun w => encodeBytecode (f w)) encBits encBits) :
    {w : List Bool | ∃ z : List ℝ,
      evalBytecodeOps false ∅ (fun j => z.getD j 0) 0 [] (f w) = true} ∈ BP_NPR0 := by
  obtain ⟨M, p, hfree, hiff⟩ := exists_bssMachine_for_bytecode hf false
  exact ⟨M, hfree rfl, p, fun w => exists_congr fun z => (hiff ∅ w z).symm⟩

/-- Any language decided by an oracle-enabled polynomial-time-compiled bytecode program belongs to
`ExistsRWithOracle A`. -/
theorem polyTime_bytecode_mem_ExistsRWithOracle {f : List Bool → List BytecodeOp}
    (hf : ComputableInPolyTime (fun w => encodeBytecode (f w)) encBits encBits)
    (A : Set (List ℝ)) :
    {w : List Bool | ∃ z : List ℝ,
      evalBytecodeOps true A (fun j => z.getD j 0) 0 [] (f w) = true} ∈ ExistsRWithOracle A := by
  obtain ⟨M, p, _, hiff⟩ := exists_bssMachine_for_bytecode hf true
  exact ⟨M, p, fun w => exists_congr fun z => (hiff A w z).symm⟩

end Papers.arxiv_2502_00680
