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

public import Papers.arxiv_2502_00680.BSSBytecodeDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bytecode Evaluator Sub-Block Simulations

Individual simulation lemmas for the sub-blocks of `emitBytecodeEvalCont`:
opcode fetch (`bcFetch_eof_sim`, `bcFetch_sim`), dispatch (`bcDisp_sim`), stack push
(`bcPushZero_sim`, `bcPushWit_sim`), unified unary operations (`bcUnary_sim`), unified binary
operations (`bcBinary_sim`), zero-check (`bcCheckZero_sim`), and oracle integer-check
(`bcCheckIntWit_sim`).
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Helper lemma for updating `BCInv` -/

/-- Convenience lemma: if `c` satisfies `BCInv` and `rg'` preserves all core registers except
updating `simRHead`, `bcRIdx`, `bcRSp`, `bcRVar`, then `{ c with ... }` satisfies the updated
`BCInv`. -/
private theorem bcInv_update {k n outLen idx idx' vIdx vIdx' : ℕ} {out : List Bool}
    {wit : ℕ → ℝ} {stk stk' : List ℝ} {c : BSSConfig}
    (hInv : BCInv k n outLen out wit idx vIdx stk c)
    {pc' head' qlen' : ℕ} {rg' tp' qt' : ℕ → ℝ}
    (h0 : rg' simRZero = c.regs simRZero) (h1 : rg' simROne = c.regs simROne)
    (hH : rg' simRHead = (head' : ℝ)) (hL : rg' simRLen = c.regs simRLen)
    (hO : rg' simROutLen = c.regs simROutLen) (hI : rg' (bcRIdx k) = (idx' : ℝ))
    (hS : rg' (bcRSp k) = (stk'.length : ℝ)) (hV : rg' (bcRVar k) = (vIdx' : ℝ))
    (hOut : ∀ j < outLen, tp' (outCell n k j) = if out.getD j false then 1 else 0)
    (hStk : ∀ j (hj : j < stk'.length),
      tp' (stackCell n k outLen j) = stk'[stk'.length - 1 - j]'(by omega)) :
    BCInv k n outLen out wit idx' vIdx' stk'
      { c with pc := pc', head := head', regs := rg', tape := tp', qlen := qlen', qtape := qt' } :=
  ⟨hInv.1, h0.trans hInv.2.1, h1.trans hInv.2.2.1, hH, hL.trans hInv.2.2.2.2.1,
    hO.trans hInv.2.2.2.2.2.1, hI, hS, hV, hInv.2.2.2.2.2.2.2.2.2.1, hOut, hStk⟩

/-- Helper: tape update at `stackCell n k outLen j0` preserves all `outCell`s below `outLen`. -/
private theorem tpOut_update_stackCell {n k outLen j0 : ℕ} {out : List Bool} {tp : ℕ → ℝ} {val : ℝ}
    (htpOut : ∀ j < outLen, tp (outCell n k j) = if out.getD j false then 1 else 0) :
    ∀ j < outLen,
      Function.update tp (stackCell n k outLen j0) val (outCell n k j) =
        if out.getD j false then 1 else 0 := by
  intro j hj
  rw [Function.update_of_ne (stackCell_ne_outCell hj).symm]
  exact htpOut j hj

/-- Helper: pushing `val` onto `stk` at `stackCell n k outLen stk.length` updates the stack
invariant. -/
private theorem tpStk_push {n k outLen : ℕ} {stk : List ℝ} {tp : ℕ → ℝ} {val : ℝ}
    (htpStk : ∀ j (hj : j < stk.length),
      tp (stackCell n k outLen j) = stk[stk.length - 1 - j]'(by omega)) :
    ∀ j (hj : j < (val :: stk).length),
      Function.update tp (stackCell n k outLen stk.length) val (stackCell n k outLen j) =
        (val :: stk)[(val :: stk).length - 1 - j]'(by omega) := by
  intro j hj
  simp only [List.length_cons] at hj ⊢
  by_cases hjeq : j = stk.length
  · subst hjeq; simp
  · rw [Function.update_of_ne (fun h => hjeq (stackCell_injective n k outLen h))]
    simp only [show stk.length + 1 - 1 - j = (stk.length - 1 - j) + 1 by omega,
      List.getElem_cons_succ]
    exact htpStk j (by omega)

/-- Helper: overwriting top of `v :: s` with `val` at `stackCell n k outLen s.length` updates the
stack invariant. -/
private theorem tpStk_replace_top {n k outLen : ℕ} {v val : ℝ} {s : List ℝ} {tp : ℕ → ℝ}
    (htpStk : ∀ j (hj : j < (v :: s).length),
      tp (stackCell n k outLen j) = (v :: s)[(v :: s).length - 1 - j]'(by omega)) :
    ∀ j (hj : j < (val :: s).length),
      Function.update tp (stackCell n k outLen s.length) val (stackCell n k outLen j) =
        (val :: s)[(val :: s).length - 1 - j]'(by omega) := by
  intro j hj
  simp only [List.length_cons] at hj ⊢
  by_cases hjeq : j = s.length
  · subst hjeq; simp
  · rw [Function.update_of_ne (fun h => hjeq (stackCell_injective n k outLen h))]
    have hprev := htpStk j (by simp; omega)
    simp only [show (v :: s).length - 1 - j = (s.length - 1 - j) + 1 by simp; omega,
      List.getElem_cons_succ] at hprev
    simp only [show s.length + 1 - 1 - j = (s.length - 1 - j) + 1 by omega,
      List.getElem_cons_succ]
    exact hprev

/-- Helper: overwriting second-from-top of `b :: a :: s` with `val` and popping top updates the
stack invariant for `val :: s`. -/
private theorem tpStk_binop {n k outLen : ℕ} {a b val : ℝ} {s : List ℝ} {tp : ℕ → ℝ}
    (htpStk : ∀ j (hj : j < (b :: a :: s).length),
      tp (stackCell n k outLen j) = (b :: a :: s)[(b :: a :: s).length - 1 - j]'(by omega)) :
    ∀ j (hj : j < (val :: s).length),
      Function.update tp (stackCell n k outLen s.length) val (stackCell n k outLen j) =
        (val :: s)[(val :: s).length - 1 - j]'(by omega) := by
  intro j hj
  simp only [List.length_cons] at hj ⊢
  by_cases hjeq : j = s.length
  · subst hjeq; simp
  · rw [Function.update_of_ne (fun h => hjeq (stackCell_injective n k outLen h))]
    have hprev := htpStk j (by simp; omega)
    simp only [show (b :: a :: s).length - 1 - j = (s.length - 1 - j) + 2 by simp; omega,
      List.getElem_cons_succ] at hprev
    simp only [show s.length + 1 - 1 - j = (s.length - 1 - j) + 1 by omega,
      List.getElem_cons_succ]
    exact hprev

/-! ### Fetch and dispatch simulations -/

/-- Exact fetch block embedded at `base + 3` inside `emitBytecodeEvalCont base k allowOracle`. -/
@[expose] def emitFetchBlock (base k : ℕ) : List (BSSInstr ℚ) :=
  [ .const simRTmp 4 (base + 4),
    .add simRTmp (bcRIdx k) simRTmp (base + 5),
    .sub simRTmp simROutLen simRTmp (base + 6),
    .branchGe simRTmp (base + 7) (base + 158) ] ++
  emitReadOutBit (base + 7) k 0 ++
  [ .copy (bcROp k) simRTmp2 (base + 25) ] ++
  emitReadOutBit (base + 25) k 1 ++
  [ .const simRTmp 2 (base + 43),
    .mul simRTmp2 simRTmp simRTmp2 (base + 44),
    .add (bcROp k) (bcROp k) simRTmp2 (base + 45) ] ++
  emitReadOutBit (base + 45) k 2 ++
  [ .const simRTmp 4 (base + 63),
    .mul simRTmp2 simRTmp simRTmp2 (base + 64),
    .add (bcROp k) (bcROp k) simRTmp2 (base + 65) ] ++
  emitReadOutBit (base + 65) k 3 ++
  [ .const simRTmp 8 (base + 83),
    .mul simRTmp2 simRTmp simRTmp2 (base + 84),
    .add (bcROp k) (bcROp k) simRTmp2 (base + 85),
    .const simRTmp 4 (base + 86),
    .add (bcRIdx k) (bcRIdx k) simRTmp (base + 87) ]

/-- Length of `emitFetchBlock`. -/
@[simp] theorem emitFetchBlock_length (base k : ℕ) : (emitFetchBlock base k).length = 84 := by
  simp [emitFetchBlock, emitReadOutBit_length]

/-- Exact dispatch chain embedded at `base + 87` inside `emitBytecodeEvalCont`. -/
@[expose] def emitDispBlock (base k : ℕ) : List (BSSInstr ℚ) :=
  emitEqTest (base + 87 + 0) (bcROp k) simRZero simRTmp 0 (base + 157) (base + 87 + 5) ++
  emitEqTest (base + 87 + 5) (bcROp k) simRZero simRTmp 1 (base + 158) (base + 87 + 10) ++
  emitEqTest (base + 87 + 10) (bcROp k) simRZero simRTmp 2 (base + 159) (base + 87 + 15) ++
  emitEqTest (base + 87 + 15) (bcROp k) simRZero simRTmp 3 (base + 177) (base + 87 + 20) ++
  emitEqTest (base + 87 + 20) (bcROp k) simRZero simRTmp 4 (base + 199) (base + 87 + 25) ++
  emitEqTest (base + 87 + 25) (bcROp k) simRZero simRTmp 5 (base + 221) (base + 87 + 30) ++
  emitEqTest (base + 87 + 30) (bcROp k) simRZero simRTmp 6 (base + 243) (base + 87 + 35) ++
  emitEqTest (base + 87 + 35) (bcROp k) simRZero simRTmp 7 (base + 283) (base + 87 + 40) ++
  emitEqTest (base + 87 + 40) (bcROp k) simRZero simRTmp 8 (base + 323) (base + 87 + 45) ++
  emitEqTest (base + 87 + 45) (bcROp k) simRZero simRTmp 9 (base + 363) (base + 87 + 50) ++
  emitEqTest (base + 87 + 50) (bcROp k) simRZero simRTmp 10 (base + 364) (base + 87 + 55) ++
  emitEqTest (base + 87 + 55) (bcROp k) simRZero simRTmp 11 (base + 365) (base + 87 + 60) ++
  emitEqTest (base + 87 + 60) (bcROp k) simRZero simRTmp 12 (base + 393) (base + 87 + 65) ++
  emitEqTest (base + 87 + 65) (bcROp k) simRZero simRTmp 13 (base + 418) (base + 158)

/-- Length of `emitDispBlock`. -/
@[simp] theorem emitDispBlock_length (base k : ℕ) : (emitDispBlock base k).length = 70 := by
  simp [emitDispBlock, emitEqTest_length]

/-- EOF case of `emitFetchBlock`: when `outLen = 4 * pos`, execution rejects in 5 steps. -/
theorem bcFetch_eof_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n outLen pos vIdx : ℕ} {out : List Bool} {wit : ℕ → ℝ} {stk : List ℝ}
    (hFetchBlk : CodeBlockAt M (base + 3) (emitFetchBlock base k))
    (hRejectAt : M.toReal.code[base + 158]? = some .reject)
    {cS : BSSConfig} (hpcS : cS.pc = base + 3)
    (hInvS : BCInv k n outLen out wit (4 * pos) vIdx stk cS) (hge4 : outLen = 4 * pos) :
    ∃ c' : BSSConfig, c'.halted = some false ∧ BSSSteps M.toReal A 5 cS c' := by
  obtain ⟨hh, _, _, _, _, hrOutS, hrIdxS, _, _, _, _, _⟩ := hInvS
  have hnotge : ¬ ((0 : ℝ) ≤ (outLen : ℝ) - ((4 * pos : ℝ) + 4)) := by
    rw [hge4]; push_cast; linarith
  have hF0 := hFetchBlk.at_offset (j := 0) (by simp [emitFetchBlock]); rw [Nat.add_zero] at hF0
  have hF1 := hFetchBlk.at_offset (j := 1) (by simp [emitFetchBlock])
  have hF2 := hFetchBlk.at_offset (j := 2) (by simp [emitFetchBlock])
  have hF3 := hFetchBlk.at_offset (j := 3) (by simp [emitFetchBlock])
  simp only [emitFetchBlock, List.append_assoc, List.cons_append,
    List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const, BSSInstr.map_add,
    BSSInstr.map_sub, BSSInstr.map_branchGe, Rat.cast_ofNat]
    at hF0 hF1 hF2 hF3
  have hpc4 : base + 3 + 1 = base + 4 := by omega
  have hpc5 : base + 3 + 2 = base + 5 := by omega
  have hpc6 : base + 3 + 3 = base + 6 := by omega
  rw [hpc4] at hF1; rw [hpc5] at hF2; rw [hpc6] at hF3
  have hIdxNe : bcRIdx k ≠ simRTmp := by change 11 + 2 * k ≠ 9; omega
  let r1 := Function.update cS.regs simRTmp 4
  let r2 := Function.update r1 simRTmp ((4 * pos : ℝ) + 4)
  let r3 := Function.update r2 simRTmp ((outLen : ℝ) - ((4 * pos : ℝ) + 4))
  let cRej : BSSConfig := { cS with pc := base + 158, regs := r3 }
  refine ⟨{ cRej with halted := some false }, rfl, ?_⟩
  have s0 : M.toReal.step A cS = { cS with pc := base + 4, regs := r1 } := by
    rw [BSSMachine.step_const (by exact hh) (by rw [hpcS]; exact hF0)]
  have s1 : M.toReal.step A { cS with pc := base + 4, regs := r1 } =
      { cS with pc := base + 5, regs := r2 } := by
    rw [BSSMachine.step_add (by exact hh) (by exact hF1)]
    simp [r1, r2, Function.update_of_ne hIdxNe, hrIdxS]
  have s2 : M.toReal.step A { cS with pc := base + 5, regs := r2 } =
      { cS with pc := base + 6, regs := r3 } := by
    rw [BSSMachine.step_sub (by exact hh) (by exact hF2)]
    simp [r2, r3, r1, hrOutS]
  have s3 : M.toReal.step A { cS with pc := base + 6, regs := r3 } = cRej := by
    rw [BSSMachine.step_branchGe (by exact hh) (by exact hF3)]
    simp [hnotge, cRej, r3]
  have s4 : M.toReal.step A cRej = { cRej with halted := some false } :=
    BSSMachine.step_reject (by exact hh) (by exact hRejectAt)
  exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
    (BSSSteps.cons_step s3 (BSSSteps.one_of_step s4))))

/-- Opcode fetch simulation: reads the 4 bits of `op` at `4 * pos .. 4 * pos + 3`, advances
`bcRIdx k` to `4 * (pos + 1)`, sets `bcROp k = op.code`, and preserves `BCInv`. -/
theorem bcFetch_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n outLen pos vIdx H : ℕ} {out : List Bool} {wit : ℕ → ℝ} {stk : List ℝ}
    {op : BytecodeOp}
    (hFetchBlk : CodeBlockAt M (base + 3) (emitFetchBlock base k))
    {cS : BSSConfig} (hpcS : cS.pc = base + 3) (hHdS : cS.head ≤ H)
    (hInvS : BCInv k n outLen out wit (4 * pos) vIdx stk cS)
    (hLen4 : 4 * pos + 4 ≤ outLen)
    (hCell4 : ∀ d < 4, outCell n k (4 * pos + d) ≤ H)
    (hBits : ∀ d (hd : d < 4), out.getD (4 * pos + d) false = (encodeBytecodeOp op)[d]'hd) :
    ∃ (sF : ℕ) (hdF : ℕ) (rgF : ℕ → ℝ),
      sF ≤ 48 * H + 80 ∧ hdF ≤ H ∧
      rgF (bcROp k) = (op.code : ℝ) ∧
      BCInv k n outLen out wit (4 * (pos + 1)) vIdx stk
        { cS with pc := base + 87, head := hdF, regs := rgF } ∧
      BSSSteps M.toReal A sF cS { cS with pc := base + 87, head := hdF, regs := rgF } := by
  obtain ⟨hh, hr0, hr1, hrH, hrL, hrOutS, hrIdxS, hrSpS, hrVarS, hwitS, htpOutS, htpStkS⟩ := hInvS
  have hge4 : (0 : ℝ) ≤ (outLen : ℝ) - ((4 * pos : ℝ) + 4) := by
    have hR : ((4 * pos + 4 : ℕ) : ℝ) ≤ (outLen : ℝ) := Nat.cast_le.mpr hLen4
    push_cast at hR; linarith
  have hF0 := hFetchBlk.at_offset (j := 0) (by simp [emitFetchBlock]); rw [Nat.add_zero] at hF0
  have hF1 := hFetchBlk.at_offset (j := 1) (by simp [emitFetchBlock])
  have hF2 := hFetchBlk.at_offset (j := 2) (by simp [emitFetchBlock])
  have hF3 := hFetchBlk.at_offset (j := 3) (by simp [emitFetchBlock])
  simp only [emitFetchBlock, List.append_assoc, List.cons_append,
    List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const, BSSInstr.map_add,
    BSSInstr.map_sub, BSSInstr.map_branchGe, Rat.cast_ofNat]
    at hF0 hF1 hF2 hF3
  have hpc4 : base + 3 + 1 = base + 4 := by omega
  have hpc5 : base + 3 + 2 = base + 5 := by omega
  have hpc6 : base + 3 + 3 = base + 6 := by omega
  rw [hpc4] at hF1; rw [hpc5] at hF2; rw [hpc6] at hF3
  have hIdxNeTmp : bcRIdx k ≠ simRTmp := by change 11 + 2 * k ≠ 9; omega
  have hOpNeTmp2 : bcROp k ≠ simRTmp2 := by change 14 + 2 * k ≠ 10; omega
  have hOpNeTmp : bcROp k ≠ simRTmp := by change 14 + 2 * k ≠ 9; omega
  have hHeadNeOp : simRHead ≠ bcROp k := by change 2 ≠ 14 + 2 * k; omega
  have hIdxNeOp : bcRIdx k ≠ bcROp k := by change 11 + 2 * k ≠ 14 + 2 * k; omega
  have hIdxNeTmp2 : bcRIdx k ≠ simRTmp2 := by change 11 + 2 * k ≠ 10; omega
  have hHeadNeIdx : simRHead ≠ bcRIdx k := by change 2 ≠ 11 + 2 * k; omega
  let rA0 := Function.update
    (Function.update (Function.update cS.regs simRTmp 4) simRTmp ((4 * pos : ℝ) + 4))
    simRTmp ((outLen : ℝ) - ((4 * pos : ℝ) + 4))
  let cA0 : BSSConfig := { cS with pc := base + 7, regs := rA0 }
  have hstA0 : BSSSteps M.toReal A 4 cS cA0 := by
    have s0 : M.toReal.step A cS =
        { cS with pc := base + 4, regs := Function.update cS.regs simRTmp 4 } := by
      rw [BSSMachine.step_const (by exact hh) (by rw [hpcS]; exact hF0)]
    have s1 : M.toReal.step A
        { cS with pc := base + 4, regs := Function.update cS.regs simRTmp 4 } =
        { cS with
          pc := base + 5
          regs := Function.update (Function.update cS.regs simRTmp 4) simRTmp
            ((4 * pos : ℝ) + 4) } := by
      rw [BSSMachine.step_add (by exact hh) (by exact hF1)]
      simp [Function.update_of_ne hIdxNeTmp, hrIdxS]
    have s2 : M.toReal.step A
        { cS with
          pc := base + 5
          regs := Function.update (Function.update cS.regs simRTmp 4) simRTmp
            ((4 * pos : ℝ) + 4) } = { cA0 with pc := base + 6 } := by
      rw [BSSMachine.step_sub (by exact hh) (by exact hF2)]
      simp [hrOutS, cA0, rA0]
    have s3 : M.toReal.step A { cA0 with pc := base + 6 } = cA0 := by
      rw [BSSMachine.step_branchGe (by exact hh) (by exact hF3)]
      simp [cA0, rA0, hge4]
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1
      (BSSSteps.cons_step s2 (BSSSteps.one_of_step s3)))
  -- Extract sub-blocks from `hFetchBlk`
  have hRB0 : CodeBlockAt M (base + 7) (emitReadOutBit (base + 7) k 0) := by
    have := (((((((hFetchBlk.append_left).append_left).append_left).append_left).append_left
      ).append_left).append_left).append_right
    simpa [Nat.add_assoc] using this
  have hRB1 : CodeBlockAt M (base + 25) (emitReadOutBit (base + 25) k 1) := by
    have := (((((hFetchBlk.append_left).append_left).append_left).append_left
      ).append_left).append_right
    simpa [List.length_append, emitReadOutBit_length, Nat.add_assoc] using this
  have hRB2 : CodeBlockAt M (base + 45) (emitReadOutBit (base + 45) k 2) := by
    have := (((hFetchBlk.append_left).append_left).append_left).append_right
    simpa [List.length_append, emitReadOutBit_length, Nat.add_assoc] using this
  have hRB3 : CodeBlockAt M (base + 65) (emitReadOutBit (base + 65) k 3) := by
    have := (hFetchBlk.append_left).append_right
    simpa [List.length_append, emitReadOutBit_length, Nat.add_assoc] using this
  -- Bit 0
  obtain ⟨sB0, hd0, rB0, hsB0, hHd0, hrH0, hbit0, hprB0, hstB0⟩ :=
    emitReadOutBit_sim hRB0 cA0 H hh rfl
      (by simp [cA0, rA0, hr0]) (by simp [cA0, rA0, hr1]) (by simp [cA0, rA0, hrH])
      (by simp [cA0, rA0, hrL])
      (by simp [cA0, rA0, Function.update_of_ne hIdxNeTmp, hrIdxS])
      hHdS (hCell4 0 (by omega)) (htpOutS (4 * pos + 0) (by omega))
  have hCp0 := ((((((hFetchBlk.append_left).append_left).append_left).append_left).append_left
    ).append_left).append_right
  have hCp0At := hCp0.at_offset (j := 0) (by simp)
  simp only [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
    Nat.add_zero, List.getElem_cons_zero, BSSInstr.map_copy] at hCp0At
  have hpc24 : base + 3 + (4 + 17) = base + 24 := by omega
  rw [hpc24] at hCp0At
  let b0Val : ℝ := if (encodeBytecodeOp op)[0] then 1 else 0
  have hbit0' : rB0 simRTmp2 = b0Val := by rw [hbit0, hBits 0 (by omega)]
  let rA1 := Function.update rB0 (bcROp k) b0Val
  let cA1 : BSSConfig := { cS with pc := base + 25, head := hd0, regs := rA1 }
  have hstCp0 : BSSSteps M.toReal A 1
      { cS with pc := base + 24, head := hd0, regs := rB0 } cA1 := by
    apply BSSSteps.one_of_step
    rw [BSSMachine.step_copy (by exact hh) (by exact hCp0At)]
    simp [hbit0', cA1, rA1]
  have hPres0 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ simRTmp2 →
      r ≠ bcRTmpIdx k → r ≠ bcROp k → rA1 r = cS.regs r := by
    intro r h1 h2 h3 h4 h5 h6
    simp only [rA1, Function.update_of_ne h6]
    rw [hprB0 r h1 h2 h3 h4 h5]; simp [cA0, rA0, Function.update_of_ne h3]
  -- Bit 1
  obtain ⟨sB1, hd1, rB1, hsB1, hHd1, hrH1, hbit1, hprB1, hstB1⟩ :=
    emitReadOutBit_sim hRB1 cA1 H hh rfl
      (by
        dsimp only [cA1]
        rw [hPres0 simRZero (by decide) (by decide) (by decide) (by decide)
          (by change 0 ≠ 17 + 2 * k; omega) (by change 0 ≠ 14 + 2 * k; omega), hr0])
      (by
        dsimp only [cA1]
        rw [hPres0 simROne (by decide) (by decide) (by decide) (by decide)
          (by change 1 ≠ 17 + 2 * k; omega) (by change 1 ≠ 14 + 2 * k; omega), hr1])
      (by simp [cA1, rA1, Function.update_of_ne hHeadNeOp, hrH0])
      (by
        dsimp only [cA1]
        rw [hPres0 simRLen (by decide) (by decide) (by decide) (by decide)
          (by change 3 ≠ 17 + 2 * k; omega) (by change 3 ≠ 14 + 2 * k; omega), hrL])
      (by
        dsimp only [cA1]
        rw [hPres0 (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega)
          (by change 11 + 2 * k ≠ 8; omega) (by change 11 + 2 * k ≠ 9; omega)
          (by change 11 + 2 * k ≠ 10; omega)
          (by change 11 + 2 * k ≠ 17 + 2 * k; omega) hIdxNeOp, hrIdxS])
      hHd0 (hCell4 1 (by omega)) (htpOutS (4 * pos + 1) (by omega))
  have hAdd1Blk := ((((hFetchBlk.append_left).append_left).append_left
    ).append_left).append_right
  have h1_0 := hAdd1Blk.at_offset (j := 0) (by simp)
  have h1_1 := hAdd1Blk.at_offset (j := 1) (by simp)
  have h1_2 := hAdd1Blk.at_offset (j := 2) (by simp)
  simp only [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
    List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const, BSSInstr.map_mul,
    BSSInstr.map_add, Rat.cast_ofNat]
    at h1_0 h1_1 h1_2
  have hpc42 : base + 3 + (4 + 17 + 1 + 17) + 0 = base + 42 := by omega
  have hpc43 : base + 3 + (4 + 17 + 1 + 17) + 1 = base + 43 := by omega
  have hpc44 : base + 3 + (4 + 17 + 1 + 17) + 2 = base + 44 := by omega
  rw [hpc42] at h1_0; rw [hpc43] at h1_1; rw [hpc44] at h1_2
  let b1Val : ℝ := if (encodeBytecodeOp op)[1] then 1 else 0
  have hbit1' : rB1 simRTmp2 = b1Val := by rw [hbit1, hBits 1 (by omega)]
  have hop1 : rB1 (bcROp k) = b0Val := by
    rw [hprB1 (bcROp k) (by change 14 + 2 * k ≠ 2; omega) (by change 14 + 2 * k ≠ 8; omega)
      hOpNeTmp hOpNeTmp2 (by change 14 + 2 * k ≠ 17 + 2 * k; omega)]
    simp [cA1, rA1]
  let rA2 := Function.update
    (Function.update (Function.update rB1 simRTmp 2) simRTmp2 (2 * b1Val))
    (bcROp k) (b0Val + 2 * b1Val)
  let cA2 : BSSConfig := { cS with pc := base + 45, head := hd1, regs := rA2 }
  have hstAdd1 : BSSSteps M.toReal A 3
      { cS with pc := base + 42, head := hd1, regs := rB1 } cA2 := by
    have s0 : M.toReal.step A { cS with pc := base + 42, head := hd1, regs := rB1 } =
        { cS with pc := base + 43, head := hd1, regs := Function.update rB1 simRTmp 2 } :=
      BSSMachine.step_const (by exact hh) (by exact h1_0)
    have s1 : M.toReal.step A
        { cS with pc := base + 43, head := hd1, regs := Function.update rB1 simRTmp 2 } =
        { cS with
          pc := base + 44
          head := hd1
          regs := Function.update (Function.update rB1 simRTmp 2) simRTmp2 (2 * b1Val) } := by
      rw [BSSMachine.step_mul (by exact hh) (by exact h1_1)]; simp [hbit1']
    have s2 : M.toReal.step A
        { cS with
          pc := base + 44
          head := hd1
          regs := Function.update (Function.update rB1 simRTmp 2) simRTmp2 (2 * b1Val) } =
        cA2 := by
      rw [BSSMachine.step_add (by exact hh) (by exact h1_2)]
      simp [Function.update_of_ne hOpNeTmp2, Function.update_of_ne hOpNeTmp, hop1, cA2, rA2]
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  have hPres1 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ simRTmp2 →
      r ≠ bcRTmpIdx k → r ≠ bcROp k → rA2 r = cS.regs r := by
    intro r h1 h2 h3 h4 h5 h6
    simp only [rA2, Function.update_of_ne h6, Function.update_of_ne h4, Function.update_of_ne h3]
    rw [hprB1 r h1 h2 h3 h4 h5]; exact hPres0 r h1 h2 h3 h4 h5 h6
  -- Bit 2
  obtain ⟨sB2, hd2, rB2, hsB2, hHd2, hrH2, hbit2, hprB2, hstB2⟩ :=
    emitReadOutBit_sim hRB2 cA2 H hh rfl
      (by
        dsimp only [cA2]
        rw [hPres1 simRZero (by decide) (by decide) (by decide) (by decide)
          (by change 0 ≠ 17 + 2 * k; omega) (by change 0 ≠ 14 + 2 * k; omega), hr0])
      (by
        dsimp only [cA2]
        rw [hPres1 simROne (by decide) (by decide) (by decide) (by decide)
          (by change 1 ≠ 17 + 2 * k; omega) (by change 1 ≠ 14 + 2 * k; omega), hr1])
      (by simp [cA2, rA2, Function.update_of_ne hHeadNeOp, hrH1])
      (by
        dsimp only [cA2]
        rw [hPres1 simRLen (by decide) (by decide) (by decide) (by decide)
          (by change 3 ≠ 17 + 2 * k; omega) (by change 3 ≠ 14 + 2 * k; omega), hrL])
      (by
        dsimp only [cA2]
        rw [hPres1 (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega)
          (by change 11 + 2 * k ≠ 8; omega) (by change 11 + 2 * k ≠ 9; omega)
          (by change 11 + 2 * k ≠ 10; omega)
          (by change 11 + 2 * k ≠ 17 + 2 * k; omega) hIdxNeOp, hrIdxS])
      hHd1 (hCell4 2 (by omega)) (htpOutS (4 * pos + 2) (by omega))
  have hAdd2Blk := ((hFetchBlk.append_left).append_left).append_right
  have h2_0 := hAdd2Blk.at_offset (j := 0) (by simp)
  have h2_1 := hAdd2Blk.at_offset (j := 1) (by simp)
  have h2_2 := hAdd2Blk.at_offset (j := 2) (by simp)
  simp only [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
    List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const, BSSInstr.map_mul,
    BSSInstr.map_add, Rat.cast_ofNat]
    at h2_0 h2_1 h2_2
  have hpc62 : base + 3 + (4 + 17 + 1 + 17 + 3 + 17) + 0 = base + 62 := by omega
  have hpc63 : base + 3 + (4 + 17 + 1 + 17 + 3 + 17) + 1 = base + 63 := by omega
  have hpc64 : base + 3 + (4 + 17 + 1 + 17 + 3 + 17) + 2 = base + 64 := by omega
  rw [hpc62] at h2_0; rw [hpc63] at h2_1; rw [hpc64] at h2_2
  let b2Val : ℝ := if (encodeBytecodeOp op)[2] then 1 else 0
  have hbit2' : rB2 simRTmp2 = b2Val := by rw [hbit2, hBits 2 (by omega)]
  have hop2 : rB2 (bcROp k) = b0Val + 2 * b1Val := by
    rw [hprB2 (bcROp k) (by change 14 + 2 * k ≠ 2; omega) (by change 14 + 2 * k ≠ 8; omega)
      hOpNeTmp hOpNeTmp2 (by change 14 + 2 * k ≠ 17 + 2 * k; omega)]
    simp [cA2, rA2]
  let rA3 := Function.update
    (Function.update (Function.update rB2 simRTmp 4) simRTmp2 (4 * b2Val))
    (bcROp k) (b0Val + 2 * b1Val + 4 * b2Val)
  let cA3 : BSSConfig := { cS with pc := base + 65, head := hd2, regs := rA3 }
  have hstAdd2 : BSSSteps M.toReal A 3
      { cS with pc := base + 62, head := hd2, regs := rB2 } cA3 := by
    have s0 : M.toReal.step A { cS with pc := base + 62, head := hd2, regs := rB2 } =
        { cS with pc := base + 63, head := hd2, regs := Function.update rB2 simRTmp 4 } :=
      BSSMachine.step_const (by exact hh) (by exact h2_0)
    have s1 : M.toReal.step A
        { cS with pc := base + 63, head := hd2, regs := Function.update rB2 simRTmp 4 } =
        { cS with
          pc := base + 64
          head := hd2
          regs := Function.update (Function.update rB2 simRTmp 4) simRTmp2 (4 * b2Val) } := by
      rw [BSSMachine.step_mul (by exact hh) (by exact h2_1)]; simp [hbit2']
    have s2 : M.toReal.step A
        { cS with
          pc := base + 64
          head := hd2
          regs := Function.update (Function.update rB2 simRTmp 4) simRTmp2 (4 * b2Val) } =
        cA3 := by
      rw [BSSMachine.step_add (by exact hh) (by exact h2_2)]
      simp [Function.update_of_ne hOpNeTmp2, Function.update_of_ne hOpNeTmp, hop2, cA3, rA3]
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  have hPres2 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ simRTmp2 →
      r ≠ bcRTmpIdx k → r ≠ bcROp k → rA3 r = cS.regs r := by
    intro r h1 h2 h3 h4 h5 h6
    simp only [rA3, Function.update_of_ne h6, Function.update_of_ne h4, Function.update_of_ne h3]
    rw [hprB2 r h1 h2 h3 h4 h5]; exact hPres1 r h1 h2 h3 h4 h5 h6
  -- Bit 3 + advance `bcRIdx k` by 4
  obtain ⟨sB3, hd3, rB3, hsB3, hHd3, hrH3, hbit3, hprB3, hstB3⟩ :=
    emitReadOutBit_sim hRB3 cA3 H hh rfl
      (by
        dsimp only [cA3]
        rw [hPres2 simRZero (by decide) (by decide) (by decide) (by decide)
          (by change 0 ≠ 17 + 2 * k; omega) (by change 0 ≠ 14 + 2 * k; omega), hr0])
      (by
        dsimp only [cA3]
        rw [hPres2 simROne (by decide) (by decide) (by decide) (by decide)
          (by change 1 ≠ 17 + 2 * k; omega) (by change 1 ≠ 14 + 2 * k; omega), hr1])
      (by simp [cA3, rA3, Function.update_of_ne hHeadNeOp, hrH2])
      (by
        dsimp only [cA3]
        rw [hPres2 simRLen (by decide) (by decide) (by decide) (by decide)
          (by change 3 ≠ 17 + 2 * k; omega) (by change 3 ≠ 14 + 2 * k; omega), hrL])
      (by
        dsimp only [cA3]
        rw [hPres2 (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega)
          (by change 11 + 2 * k ≠ 8; omega) (by change 11 + 2 * k ≠ 9; omega)
          (by change 11 + 2 * k ≠ 10; omega)
          (by change 11 + 2 * k ≠ 17 + 2 * k; omega) hIdxNeOp, hrIdxS])
      hHd2 (hCell4 3 (by omega)) (htpOutS (4 * pos + 3) (by omega))
  have hAdd3Blk := hFetchBlk.append_right
  have h3_0 := hAdd3Blk.at_offset (j := 0) (by simp)
  have h3_1 := hAdd3Blk.at_offset (j := 1) (by simp)
  have h3_2 := hAdd3Blk.at_offset (j := 2) (by simp)
  have h3_3 := hAdd3Blk.at_offset (j := 3) (by simp)
  have h3_4 := hAdd3Blk.at_offset (j := 4) (by simp)
  simp only [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
    List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const, BSSInstr.map_mul,
    BSSInstr.map_add, Rat.cast_ofNat]
    at h3_0 h3_1 h3_2 h3_3 h3_4
  have hpc82 : base + 3 + (4 + 17 + 1 + 17 + 3 + 17 + 3 + 17) + 0 = base + 82 := by omega
  have hpc83 : base + 3 + (4 + 17 + 1 + 17 + 3 + 17 + 3 + 17) + 1 = base + 83 := by omega
  have hpc84 : base + 3 + (4 + 17 + 1 + 17 + 3 + 17 + 3 + 17) + 2 = base + 84 := by omega
  have hpc85 : base + 3 + (4 + 17 + 1 + 17 + 3 + 17 + 3 + 17) + 3 = base + 85 := by omega
  have hpc86 : base + 3 + (4 + 17 + 1 + 17 + 3 + 17 + 3 + 17) + 4 = base + 86 := by omega
  rw [hpc82] at h3_0; rw [hpc83] at h3_1; rw [hpc84] at h3_2; rw [hpc85] at h3_3; rw [hpc86] at h3_4
  let b3Val : ℝ := if (encodeBytecodeOp op)[3] then 1 else 0
  have hbit3' : rB3 simRTmp2 = b3Val := by rw [hbit3, hBits 3 (by omega)]
  have hop3 : rB3 (bcROp k) = b0Val + 2 * b1Val + 4 * b2Val := by
    rw [hprB3 (bcROp k) (by change 14 + 2 * k ≠ 2; omega) (by change 14 + 2 * k ≠ 8; omega)
      hOpNeTmp hOpNeTmp2 (by change 14 + 2 * k ≠ 17 + 2 * k; omega)]
    simp [cA3, rA3]
  have hidx3 : rB3 (bcRIdx k) = (4 * pos : ℝ) := by
    rw [hprB3 (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega) (by change 11 + 2 * k ≠ 8; omega)
      hIdxNeTmp hIdxNeTmp2 (by change 11 + 2 * k ≠ 17 + 2 * k; omega)]
    dsimp only [cA3]
    rw [hPres2 (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega) (by change 11 + 2 * k ≠ 8; omega)
      hIdxNeTmp hIdxNeTmp2 (by change 11 + 2 * k ≠ 17 + 2 * k; omega) hIdxNeOp, hrIdxS]
    push_cast; rfl
  have hopVal : b0Val + 2 * b1Val + 4 * b2Val + 8 * b3Val = (op.code : ℝ) :=
    encodeBytecodeOp_val op
  let r3a := Function.update rB3 simRTmp 8
  let r3b := Function.update r3a simRTmp2 (8 * b3Val)
  let r3c := Function.update r3b (bcROp k) (op.code : ℝ)
  let r3d := Function.update r3c simRTmp 4
  let rFinal := Function.update r3d (bcRIdx k) ((4 * (pos + 1) : ℕ) : ℝ)
  let cFinal : BSSConfig := { cS with pc := base + 87, head := hd3, regs := rFinal }
  have hstAdd3 : BSSSteps M.toReal A 5
      { cS with pc := base + 82, head := hd3, regs := rB3 } cFinal := by
    have s0 : M.toReal.step A { cS with pc := base + 82, head := hd3, regs := rB3 } =
        { cS with pc := base + 83, head := hd3, regs := r3a } :=
      BSSMachine.step_const (by exact hh) (by exact h3_0)
    have s1 : M.toReal.step A { cS with pc := base + 83, head := hd3, regs := r3a } =
        { cS with pc := base + 84, head := hd3, regs := r3b } := by
      rw [BSSMachine.step_mul (by exact hh) (by exact h3_1)]; simp [hbit3', r3a, r3b]
    have s2 : M.toReal.step A { cS with pc := base + 84, head := hd3, regs := r3b } =
        { cS with pc := base + 85, head := hd3, regs := r3c } := by
      rw [BSSMachine.step_add (by exact hh) (by exact h3_2)]
      simp [r3a, r3b, r3c, Function.update_of_ne hOpNeTmp2,
        Function.update_of_ne hOpNeTmp, hop3, hopVal]
    have s3 : M.toReal.step A { cS with pc := base + 85, head := hd3, regs := r3c } =
        { cS with pc := base + 86, head := hd3, regs := r3d } :=
      BSSMachine.step_const (by exact hh) (by exact h3_3)
    have s4 : M.toReal.step A { cS with pc := base + 86, head := hd3, regs := r3d } = cFinal := by
      rw [BSSMachine.step_add (by exact hh) (by exact h3_4)]
      have h4p : (4 * pos : ℝ) + 4 = ((4 * (pos + 1) : ℕ) : ℝ) := by push_cast; ring
      simp [r3a, r3b, r3c, r3d, rFinal, cFinal, Function.update_of_ne hIdxNeTmp,
        Function.update_of_ne hIdxNeTmp2, hidx3, h4p]
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
      (BSSSteps.cons_step s3 (BSSSteps.one_of_step s4))))
  have hPres3 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ simRTmp2 →
      r ≠ bcRTmpIdx k → r ≠ bcROp k → r ≠ bcRIdx k → rFinal r = cS.regs r := by
    intro r h1 h2 h3 h4 h5 h6 h7
    simp only [rFinal, r3d, r3c, r3b, r3a, Function.update_of_ne h7, Function.update_of_ne h3,
      Function.update_of_ne h6, Function.update_of_ne h4]
    rw [hprB3 r h1 h2 h3 h4 h5]; exact hPres2 r h1 h2 h3 h4 h5 h6
  refine ⟨4 + sB0 + 1 + sB1 + 3 + sB2 + 3 + sB3 + 5, hd3, rFinal, by omega, hHd3,
    by simp [rFinal, r3d, r3c, Function.update_of_ne hOpNeTmp],
    bcInv_update ⟨hh, hr0, hr1, hrH, hrL, hrOutS, hrIdxS, hrSpS, hrVarS, hwitS, htpOutS, htpStkS⟩
      (hPres3 simRZero (by decide) (by decide) (by decide) (by decide)
        (by change 0 ≠ 17 + 2 * k; omega) (by change 0 ≠ 14 + 2 * k; omega)
        (by change 0 ≠ 11 + 2 * k; omega))
      (hPres3 simROne (by decide) (by decide) (by decide) (by decide)
        (by change 1 ≠ 17 + 2 * k; omega) (by change 1 ≠ 14 + 2 * k; omega)
        (by change 1 ≠ 11 + 2 * k; omega))
      (by simp [rFinal, r3d, r3c, r3b, r3a, Function.update_of_ne hHeadNeIdx,
        Function.update_of_ne hHeadNeOp, hrH3])
      (hPres3 simRLen (by decide) (by decide) (by decide) (by decide)
        (by change 3 ≠ 17 + 2 * k; omega) (by change 3 ≠ 14 + 2 * k; omega)
        (by change 3 ≠ 11 + 2 * k; omega))
      (hPres3 simROutLen (by decide) (by decide) (by decide) (by decide)
        (by change 5 ≠ 17 + 2 * k; omega) (by change 5 ≠ 14 + 2 * k; omega)
        (by change 5 ≠ 11 + 2 * k; omega))
      (by simp [rFinal])
      ((hPres3 (bcRSp k) (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
        (by change 12 + 2 * k ≠ 9; omega) (by change 12 + 2 * k ≠ 10; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega) (by change 12 + 2 * k ≠ 14 + 2 * k; omega)
        (by change 12 + 2 * k ≠ 11 + 2 * k; omega)).trans hrSpS)
      ((hPres3 (bcRVar k) (by change 13 + 2 * k ≠ 2; omega) (by change 13 + 2 * k ≠ 8; omega)
        (by change 13 + 2 * k ≠ 9; omega) (by change 13 + 2 * k ≠ 10; omega)
        (by change 13 + 2 * k ≠ 17 + 2 * k; omega) (by change 13 + 2 * k ≠ 14 + 2 * k; omega)
        (by change 13 + 2 * k ≠ 11 + 2 * k; omega)).trans hrVarS)
      htpOutS htpStkS,
    (((((((hstA0.trans hstB0).trans hstCp0).trans hstB1).trans hstAdd1).trans hstB2).trans
      hstAdd2).trans hstB3).trans hstAdd3⟩

/-- Opcode dispatch simulation: starting at `base + 87` with `cF.regs (bcROp k) = op.code`,
jumps to `bcTargetPC base op` in `≤ 70` steps while preserving all non-`simRTmp` registers. -/
theorem bcDisp_sim {M : RationalBSSMachine} {A : Set (List ℝ)} {base k : ℕ} {op : BytecodeOp}
    (hDispBlk : CodeBlockAt M (base + 87) (emitDispBlock base k))
    {cF : BSSConfig} (hh : cF.halted = none) (hpcF : cF.pc = base + 87)
    (hr0 : cF.regs simRZero = 0) (hrOpF : cF.regs (bcROp k) = (op.code : ℝ)) :
    ∃ (sD : ℕ) (rgD : ℕ → ℝ),
      sD ≤ 70 ∧
      (∀ r, r ≠ simRTmp → rgD r = cF.regs r) ∧
      BSSSteps M.toReal A sD cF { cF with pc := bcTargetPC base op, regs := rgD } := by
  have hEqBlk : ∀ j (hj : j < 14),
      CodeBlockAt M (base + 87 + 5 * j)
        (emitEqTest (base + 87 + 5 * j) (bcROp k) simRZero simRTmp (j : ℚ)
          (match j with
           | 0 => base + 157 | 1 => base + 158 | 2 => base + 159 | 3 => base + 177
           | 4 => base + 199 | 5 => base + 221 | 6 => base + 243 | 7 => base + 283
           | 8 => base + 323 | 9 => base + 363 | 10 => base + 364 | 11 => base + 365
           | 12 => base + 393 | _ => base + 418)
          (if j < 13 then base + 87 + 5 * (j + 1) else base + 158)) := by
    intro j hj
    have hL : ∀ n, n < 14 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
        n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
    rcases hL j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
    · simpa using ((((((((((((hDispBlk.append_left).append_left).append_left).append_left
        ).append_left).append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_left
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        ((((((((((((hDispBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_left).append_left).append_left).append_left
        ).append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        (((((((((((hDispBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_left).append_left).append_left).append_left
        ).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        ((((((((((hDispBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_left).append_left).append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        (((((((((hDispBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_left).append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        ((((((((hDispBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        (((((((hDispBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        ((((((hDispBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        (((((hDispBlk.append_left).append_left).append_left).append_left).append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        ((((hDispBlk.append_left).append_left).append_left).append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        (((hDispBlk.append_left).append_left).append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        ((hDispBlk.append_left).append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using
        (hDispBlk.append_left).append_right
    · simpa [List.length_append, emitEqTest_length, Nat.add_assoc] using hDispBlk.append_right
  have hcodeLt : op.code < 14 := by cases op <;> decide
  have hWalk : ∀ j ≤ op.code,
      ∃ (sW : ℕ) (rgW : ℕ → ℝ),
        sW ≤ 5 * j ∧ (∀ r, r ≠ simRTmp → rgW r = cF.regs r) ∧
        BSSSteps M.toReal A sW cF { cF with pc := base + 87 + 5 * j, regs := rgW } := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, cF.regs, by omega, fun _ _ => rfl, ?_⟩
      have hEq : ({ cF with pc := base + 87 + 5 * 0, regs := cF.regs } : BSSConfig) = cF := by
        cases cF; simp_all
      rw [hEq]
      exact BSSSteps.refl M.toReal A cF
    | succ j ih =>
      intro hj
      obtain ⟨sW, rgW, hsW, hprW, hstW⟩ := ih (by omega)
      obtain ⟨sE, rgE, hsE, hprE, hstE⟩ :=
        emitEqTest_spec (hEqBlk j (by omega)) (by change 14 + 2 * k ≠ 9; omega) (by decide)
          { cF with pc := base + 87 + 5 * j, regs := rgW } hh rfl
          (by dsimp only; rw [hprW simRZero (by decide)]; exact hr0)
      have hne : rgW (bcROp k) ≠ ((j : ℚ) : ℝ) := by
        rw [hprW (bcROp k) (by change 14 + 2 * k ≠ 9; omega), hrOpF]
        intro heq
        have : op.code = j := by exact_mod_cast heq
        omega
      rw [ite_eq_right hne, ite_eq_left (by omega : j < 13)] at hstE
      exact ⟨sW + sE, rgE, by omega, fun r hr => (hprE r hr).trans (hprW r hr), hstW.trans hstE⟩
  obtain ⟨sW, rgW, hsW, hprW, hstW⟩ := hWalk op.code le_rfl
  obtain ⟨sE, rgE, hsE, hprE, hstE⟩ :=
    emitEqTest_spec (hEqBlk op.code hcodeLt) (by change 14 + 2 * k ≠ 9; omega) (by decide)
      { cF with pc := base + 87 + 5 * op.code, regs := rgW } hh rfl
      (by dsimp only; rw [hprW simRZero (by decide)]; exact hr0)
  have heq : rgW (bcROp k) = ((op.code : ℚ) : ℝ) := by
    rw [hprW (bcROp k) (by change 14 + 2 * k ≠ 9; omega), hrOpF]; simp
  rw [ite_eq_left heq] at hstE
  have hstE' : BSSSteps M.toReal A sE { cF with pc := base + 87 + 5 * op.code, regs := rgW }
      { cF with pc := bcTargetPC base op, regs := rgE } := by
    cases op <;> exact hstE
  exact ⟨sW + sE, rgE, by omega, fun r hr => (hprE r hr).trans (hprW r hr), hstW.trans hstE'⟩

/-! ### Individual operation handler simulations -/

/-- Handler simulation for `.pushZero` at `base + 159`. -/
theorem bcPushZero_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n outLen idx vIdx H : ℕ} {out : List Bool} {wit : ℕ → ℝ} {stk : List ℝ}
    (hB2 : CodeBlockAt M (base + 159)
      (emitSeekStack (base + 159) k 0 ++
        [.store simRZero (base + 176), .add (bcRSp k) (bcRSp k) simROne (base + 3)]))
    {cD : BSSConfig} (hpcD : cD.pc = base + 159) (hHdD : cD.head ≤ H)
    (hCell : stackCell n k outLen stk.length ≤ H)
    (hInvD : BCInv k n outLen out wit idx vIdx stk cD) :
    ∃ (steps : ℕ) (cN : BSSConfig),
      steps ≤ 12 * H + 14 ∧ cN.pc = base + 3 ∧ cN.head ≤ H ∧
      BCInv k n outLen out wit idx vIdx (0 :: stk) cN ∧
      BSSSteps M.toReal A steps cD cN := by
  have hh := hInvD.1
  obtain ⟨sSk, hdSk, rgSk, hsSk, hhdEq, hHdSk, hrHSk, hprSk, hstSk⟩ :=
    emitSeekStack_sim hB2.append_left cD H (Nat.zero_le _) hh hpcD
      hInvD.2.2.1 hInvD.2.2.2.1 hInvD.2.2.2.2.1 hInvD.2.2.2.2.2.1 hInvD.2.2.2.2.2.2.2.1
      hHdD hCell
  have h175 := hB2.append_right.at_offset (j := 0) (by simp)
  have h176 := hB2.append_right.at_offset (j := 1) (by simp)
  simp only [emitSeekStack_length, Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ,
    BSSInstr.map_store, BSSInstr.map_add] at h175 h176
  have hpc175 : base + 159 + 16 = base + 175 := by omega
  have hpc176 : base + 159 + 16 + 1 = base + 176 := by omega
  rw [hpc175] at h175; rw [hpc176] at h176
  have hr0Sk : rgSk simRZero = 0 := by
    rw [hprSk simRZero (by decide) (by decide) (by decide) (by change 0 ≠ 17 + 2 * k; omega)]
    exact hInvD.2.1
  have hr1Sk : rgSk simROne = 1 := by
    rw [hprSk simROne (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)]
    exact hInvD.2.2.1
  have hrSpSk : rgSk (bcRSp k) = (stk.length : ℝ) := by
    rw [hprSk (bcRSp k) (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
      (by change 12 + 2 * k ≠ 9; omega) (by change 12 + 2 * k ≠ 17 + 2 * k; omega)]
    exact hInvD.2.2.2.2.2.2.2.1
  let tpN := Function.update cD.tape (stackCell n k outLen stk.length) 0
  let rgN := Function.update rgSk (bcRSp k) ((stk.length : ℝ) + 1)
  let cN : BSSConfig := { cD with pc := base + 3, head := hdSk, regs := rgN, tape := tpN }
  have hstT : BSSSteps M.toReal A 2
      { cD with pc := base + 175, head := hdSk, regs := rgSk } cN := by
    have s0 : M.toReal.step A { cD with pc := base + 175, head := hdSk, regs := rgSk } =
        { cD with pc := base + 176, head := hdSk, regs := rgSk, tape := tpN } := by
      rw [BSSMachine.step_store (by exact hh) (by exact h175)]; simp [hr0Sk, hhdEq, tpN]
    have s1 : M.toReal.step A
        { cD with pc := base + 176, head := hdSk, regs := rgSk, tape := tpN } = cN := by
      rw [BSSMachine.step_add (by exact hh) (by exact h176)]; simp [hrSpSk, hr1Sk, cN, rgN]
    exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
  have hPresSp : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
      r ≠ bcRSp k → rgN r = cD.regs r := by
    intro r h1 h2 h3 h4 h5
    simp only [rgN, Function.update_of_ne h5]; exact hprSk r h1 h2 h3 h4
  have hHeadNeSp : simRHead ≠ bcRSp k := by change 2 ≠ 12 + 2 * k; omega
  refine ⟨sSk + 2, cN, by omega, rfl, hHdSk, ?_, hstSk.trans hstT⟩
  exact bcInv_update hInvD
    (hPresSp simRZero (by decide) (by decide) (by decide) (by change 0 ≠ 17 + 2 * k; omega)
      (by change 0 ≠ 12 + 2 * k; omega))
    (hPresSp simROne (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)
      (by change 1 ≠ 12 + 2 * k; omega))
    (by simp [rgN, Function.update_of_ne hHeadNeSp, hrHSk])
    (hPresSp simRLen (by decide) (by decide) (by decide) (by change 3 ≠ 17 + 2 * k; omega)
      (by change 3 ≠ 12 + 2 * k; omega))
    (hPresSp simROutLen (by decide) (by decide) (by decide) (by change 5 ≠ 17 + 2 * k; omega)
      (by change 5 ≠ 12 + 2 * k; omega))
    (by
      rw [hPresSp (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega) (by change 11 + 2 * k ≠ 8; omega)
        (by change 11 + 2 * k ≠ 9; omega) (by change 11 + 2 * k ≠ 17 + 2 * k; omega)
        (by change 11 + 2 * k ≠ 12 + 2 * k; omega)]
      exact hInvD.2.2.2.2.2.2.1)
    (by simp [rgN])
    (by
      rw [hPresSp (bcRVar k) (by change 13 + 2 * k ≠ 2; omega) (by change 13 + 2 * k ≠ 8; omega)
        (by change 13 + 2 * k ≠ 9; omega) (by change 13 + 2 * k ≠ 17 + 2 * k; omega)
        (by change 13 + 2 * k ≠ 12 + 2 * k; omega)]
      exact hInvD.2.2.2.2.2.2.2.2.1)
    (tpOut_update_stackCell hInvD.2.2.2.2.2.2.2.2.2.2.1)
    (tpStk_push hInvD.2.2.2.2.2.2.2.2.2.2.2)

/-- Unified handler simulation for the three unary stack operations (`dblAdd0`, `dblAdd1`, `neg`).
On an empty stack it rejects in 3 steps; on `v :: s` it replaces `v` with `f v` in `≤ 12 * H + 18`
steps and jumps back to `base + 3`. -/
theorem bcUnary_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base uBase k n outLen idx vIdx H : ℕ} {out : List Bool} {wit : ℕ → ℝ} {stk : List ℝ}
    {body : List (BSSInstr ℚ)} {f : ℝ → ℝ}
    (hBodyLen : body.length = 2)
    (hB : CodeBlockAt M uBase (emitUnaryOp uBase k (base + 3) (base + 158) body))
    (hRejectAt : M.toReal.code[base + 158]? = some .reject)
    {cD : BSSConfig} (hpcD : cD.pc = uBase) (hHdD : cD.head ≤ H)
    (hCell : ∀ v s, stk = v :: s → stackCell n k outLen s.length ≤ H)
    (hInvD : BCInv k n outLen out wit idx vIdx stk cD)
    (hBodySpec : ∀ (c1 : BSSConfig) (v : ℝ),
      c1.halted = none → c1.pc = uBase + 19 →
      c1.regs simRZero = 0 → c1.regs simROne = 1 → c1.regs (bcRA k) = v →
      CodeBlockAt M (uBase + 19) body →
      ∃ rg2 : ℕ → ℝ,
        rg2 (bcRA k) = f v ∧
        (∀ r, r ≠ simRTmp → r ≠ bcRA k → rg2 r = c1.regs r) ∧
        BSSSteps M.toReal A 2 c1 { c1 with pc := uBase + 21, regs := rg2 }) :
    match stk with
    | [] => ∃ cR : BSSConfig, cR.halted = some false ∧ BSSSteps M.toReal A 3 cD cR
    | v :: s =>
      ∃ (steps : ℕ) (cN : BSSConfig),
        steps ≤ 12 * H + 18 ∧ cN.pc = base + 3 ∧ cN.head ≤ H ∧
        BCInv k n outLen out wit idx vIdx (f v :: s) cN ∧
        BSSSteps M.toReal A steps cD cN := by
  have hh := hInvD.1
  obtain ⟨hU0, hU1, hSkBlk, h18, hBodyBlk, h21⟩ := hB.emitUnaryOp_parts
  rw [hBodyLen] at h21
  have hpc21 : uBase + 19 + 2 = uBase + 21 := by omega
  rw [hpc21] at h21
  cases hstk : stk with
  | nil =>
    rw [hstk] at hInvD
    let rR := Function.update cD.regs simRTmp ((0 : ℝ) - 1)
    let cR : BSSConfig := { cD with pc := base + 158, regs := rR }
    refine ⟨{ cR with halted := some false }, rfl, ?_⟩
    have s0 : M.toReal.step A cD = { cD with pc := uBase + 1, regs := rR } := by
      rw [BSSMachine.step_sub (by exact hh) (by rw [hpcD]; exact hU0)]
      simp [hInvD.2.2.2.2.2.2.2.1, hInvD.2.2.1, rR]
    have s1 : M.toReal.step A { cD with pc := uBase + 1, regs := rR } = cR := by
      rw [BSSMachine.step_branchGe (by exact hh) (by exact hU1)]; simp [cR, rR]
    have s2 : M.toReal.step A cR = { cR with halted := some false } :=
      BSSMachine.step_reject (by exact hh) (by exact hRejectAt)
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  | cons v s =>
    rw [hstk] at hInvD
    let rU := Function.update cD.regs simRTmp (((s.length + 1 : ℕ) : ℝ) - 1)
    let cU : BSSConfig := { cD with pc := uBase + 2, regs := rU }
    have hstU : BSSSteps M.toReal A 2 cD cU := by
      have s0 : M.toReal.step A cD = { cD with pc := uBase + 1, regs := rU } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpcD]; exact hU0)]
        simp [hInvD.2.2.2.2.2.2.2.1, hInvD.2.2.1, rU]
      have s1 : M.toReal.step A { cD with pc := uBase + 1, regs := rU } = cU := by
        rw [BSSMachine.step_branchGe (by exact hh) (by exact hU1)]; simp [cU, rU]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    have hSpNeTmp : bcRSp k ≠ simRTmp := by change 12 + 2 * k ≠ 9; omega
    obtain ⟨sSk, hdSk, rgSk, hsSk, hhdEq, hHdSk, hrHSk, hprSk, hstSk⟩ :=
      emitSeekStack_sim (sp := s.length + 1) hSkBlk cU H (by omega) hh rfl
        (by simp [cU, rU, hInvD.2.2.1]) (by simp [cU, rU, hInvD.2.2.2.1])
        (by
          simp only [cU, rU, Function.update_of_ne (by decide : simRLen ≠ simRTmp)]
          exact hInvD.2.2.2.2.1)
        (by
          simp only [cU, rU, Function.update_of_ne (by decide : simROutLen ≠ simRTmp)]
          exact hInvD.2.2.2.2.2.1)
        (by simp [cU, rU, Function.update_of_ne hSpNeTmp, hInvD.2.2.2.2.2.2.2.1])
        hHdD (by simpa using hCell v s hstk)
    have htop : cD.tape (stackCell n k outLen s.length) = v := by
      simpa using hInvD.2.2.2.2.2.2.2.2.2.2.2 s.length (by simp)
    let c1 : BSSConfig :=
      { cD with pc := uBase + 19, head := hdSk, regs := Function.update rgSk (bcRA k) v }
    have hstLd : BSSSteps M.toReal A 1
        { cD with pc := uBase + 18, head := hdSk, regs := rgSk } c1 := by
      apply BSSSteps.one_of_step
      rw [BSSMachine.step_load (by exact hh) (by exact h18)]; simp [hhdEq, htop, c1]
    have hZeroNeA : simRZero ≠ bcRA k := by change 0 ≠ 15 + 2 * k; omega
    have hOneNeA : simROne ≠ bcRA k := by change 1 ≠ 15 + 2 * k; omega
    have hHeadNeA : simRHead ≠ bcRA k := by change 2 ≠ 15 + 2 * k; omega
    have hr0c1 : c1.regs simRZero = 0 := by
      simp only [c1, Function.update_of_ne hZeroNeA]
      rw [hprSk simRZero (by decide) (by decide) (by decide) (by change 0 ≠ 17 + 2 * k; omega)]
      simp [cU, rU, hInvD.2.1]
    have hr1c1 : c1.regs simROne = 1 := by
      simp only [c1, Function.update_of_ne hOneNeA]
      rw [hprSk simROne (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)]
      simp [cU, rU, hInvD.2.2.1]
    obtain ⟨rg2, hrg2A, hpr2, hstBody⟩ :=
      hBodySpec c1 v hh rfl hr0c1 hr1c1 (by simp [c1]) hBodyBlk
    let tpN := Function.update cD.tape (stackCell n k outLen s.length) (f v)
    let cN : BSSConfig := { cD with pc := base + 3, head := hdSk, regs := rg2, tape := tpN }
    have hstSt : BSSSteps M.toReal A 1 { c1 with pc := uBase + 21, regs := rg2 } cN := by
      apply BSSSteps.one_of_step
      rw [BSSMachine.step_store (by exact hh) (by exact h21)]
      simp [c1, hrg2A, hhdEq, tpN, cN]
    have hPresU : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ bcRA k → rg2 r = cD.regs r := by
      intro r h1 h2 h3 h4 h5
      rw [hpr2 r h3 h5]; simp only [c1, Function.update_of_ne h5]
      rw [hprSk r h1 h2 h3 h4]; simp [cU, rU, Function.update_of_ne h3]
    refine ⟨2 + sSk + 1 + 2 + 1, cN, by omega, rfl, hHdSk, ?_,
      (((hstU.trans hstSk).trans hstLd).trans hstBody).trans hstSt⟩
    exact bcInv_update hInvD
      (hPresU simRZero (by decide) (by decide) (by decide) (by change 0 ≠ 17 + 2 * k; omega)
        hZeroNeA)
      (hPresU simROne (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)
        hOneNeA)
      (by
        rw [hpr2 simRHead (by decide) hHeadNeA]
        simp [c1, Function.update_of_ne hHeadNeA, hrHSk])
      (hPresU simRLen (by decide) (by decide) (by decide) (by change 3 ≠ 17 + 2 * k; omega)
        (by change 3 ≠ 15 + 2 * k; omega))
      (hPresU simROutLen (by decide) (by decide) (by decide) (by change 5 ≠ 17 + 2 * k; omega)
        (by change 5 ≠ 15 + 2 * k; omega))
      (by
        rw [hPresU (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega) (by change 11 + 2 * k ≠ 8; omega)
          (by change 11 + 2 * k ≠ 9; omega) (by change 11 + 2 * k ≠ 17 + 2 * k; omega)
          (by change 11 + 2 * k ≠ 15 + 2 * k; omega)]
        exact hInvD.2.2.2.2.2.2.1)
      (by
        rw [hPresU (bcRSp k) (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
          hSpNeTmp (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
          (by change 12 + 2 * k ≠ 15 + 2 * k; omega)]
        simpa using hInvD.2.2.2.2.2.2.2.1)
      (by
        rw [hPresU (bcRVar k) (by change 13 + 2 * k ≠ 2; omega) (by change 13 + 2 * k ≠ 8; omega)
          (by change 13 + 2 * k ≠ 9; omega) (by change 13 + 2 * k ≠ 17 + 2 * k; omega)
          (by change 13 + 2 * k ≠ 15 + 2 * k; omega)]
        exact hInvD.2.2.2.2.2.2.2.2.1)
      (tpOut_update_stackCell hInvD.2.2.2.2.2.2.2.2.2.2.1)
      (tpStk_replace_top hInvD.2.2.2.2.2.2.2.2.2.2.2)

/-- Unified handler simulation for the three binary stack operations (`add`, `mul`, `div`). -/
theorem bcBinary_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base bBase k n outLen idx vIdx H : ℕ} {out : List Bool} {wit : ℕ → ℝ} {stk : List ℝ}
    {opI : BSSInstr ℚ} {f : ℝ → ℝ → Option ℝ}
    (hB : CodeBlockAt M bBase (emitBinaryOp bBase k (base + 3) (base + 158) opI))
    (hRejectAt : M.toReal.code[base + 158]? = some .reject)
    {cD : BSSConfig} (hpcD : cD.pc = bBase) (hHdD : cD.head ≤ H)
    (hCell : ∀ b a s, stk = b :: a :: s →
      stackCell n k outLen (s.length + 1) ≤ H ∧ stackCell n k outLen s.length ≤ H)
    (hInvD : BCInv k n outLen out wit idx vIdx stk cD)
    (hOpStep : ∀ (c1 : BSSConfig) (a b : ℝ),
      c1.halted = none → c1.pc = bBase + 37 →
      c1.regs (bcRA k) = a → c1.regs (bcRB k) = b →
      M.toReal.code[bBase + 37]? = some (opI.map (↑)) →
      match f a b with
      | none => M.toReal.step A c1 = { c1 with halted := some false }
      | some val =>
        M.toReal.step A c1 =
          { c1 with pc := bBase + 38, regs := Function.update c1.regs (bcRA k) val }) :
    match stk with
    | [] | [_] => ∃ cR : BSSConfig, cR.halted = some false ∧ BSSSteps M.toReal A 4 cD cR
    | b :: a :: s =>
      match f a b with
      | none =>
        ∃ (steps : ℕ) (cR : BSSConfig),
          steps ≤ 24 * H + 30 ∧ cR.halted = some false ∧ BSSSteps M.toReal A steps cD cR
      | some val =>
        ∃ (steps : ℕ) (cN : BSSConfig),
          steps ≤ 24 * H + 32 ∧ cN.pc = base + 3 ∧ cN.head ≤ H ∧
          BCInv k n outLen out wit idx vIdx (val :: s) cN ∧
          BSSSteps M.toReal A steps cD cN := by
  have hh := hInvD.1
  obtain ⟨h0, h1, h2, hSk1Blk, h19, hSk2Blk, h36, h37', h38, h39⟩ := hB.emitBinaryOp_parts
  have hSpNeTmp : bcRSp k ≠ simRTmp := by change 12 + 2 * k ≠ 9; omega
  revert hCell hInvD
  cases stk with
  | nil =>
    intro _ hInvD
    let r1 := Function.update cD.regs simRTmp 2
    let rR := Function.update r1 simRTmp ((0 : ℝ) - 2)
    let cR : BSSConfig := { cD with pc := base + 158, regs := rR }
    refine ⟨{ cR with halted := some false }, rfl, ?_⟩
    have s0 : M.toReal.step A cD = { cD with pc := bBase + 1, regs := r1 } := by
      rw [BSSMachine.step_const (by exact hh) (by rw [hpcD]; exact h0)]
    have s1 : M.toReal.step A { cD with pc := bBase + 1, regs := r1 } =
        { cD with pc := bBase + 2, regs := rR } := by
      rw [BSSMachine.step_sub (by exact hh) (by exact h1)]
      simp [r1, rR, Function.update_of_ne hSpNeTmp, hInvD.2.2.2.2.2.2.2.1]
    have s2 : M.toReal.step A { cD with pc := bBase + 2, regs := rR } = cR := by
      rw [BSSMachine.step_branchGe (by exact hh) (by exact h2)]; simp [cR, rR]
    have s3 : M.toReal.step A cR = { cR with halted := some false } :=
      BSSMachine.step_reject (by exact hh) (by exact hRejectAt)
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
      (BSSSteps.one_of_step s3)))
  | cons b rest =>
    cases rest with
    | nil =>
      intro _ hInvD
      have hnotge : ¬ ((0 : ℝ) ≤ (1 : ℝ) - 2) := by norm_num
      let r1 := Function.update cD.regs simRTmp 2
      let rR := Function.update r1 simRTmp ((1 : ℝ) - 2)
      let cR : BSSConfig := { cD with pc := base + 158, regs := rR }
      refine ⟨{ cR with halted := some false }, rfl, ?_⟩
      have s0 : M.toReal.step A cD = { cD with pc := bBase + 1, regs := r1 } := by
        rw [BSSMachine.step_const (by exact hh) (by rw [hpcD]; exact h0)]
      have s1 : M.toReal.step A { cD with pc := bBase + 1, regs := r1 } =
          { cD with pc := bBase + 2, regs := rR } := by
        rw [BSSMachine.step_sub (by exact hh) (by exact h1)]
        simp [r1, rR, Function.update_of_ne hSpNeTmp, hInvD.2.2.2.2.2.2.2.1]
      have s2 : M.toReal.step A { cD with pc := bBase + 2, regs := rR } = cR := by
        rw [BSSMachine.step_branchGe (by exact hh) (by exact h2)]; simp [hnotge, cR, rR]
      have s3 : M.toReal.step A cR = { cR with halted := some false } :=
        BSSMachine.step_reject (by exact hh) (by exact hRejectAt)
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
        (BSSSteps.one_of_step s3)))
    | cons a s =>
      intro hCell hInvD
      have hstk : b :: a :: s = b :: a :: s := rfl
      let r1 := Function.update cD.regs simRTmp 2
      let rU := Function.update r1 simRTmp (((s.length + 2 : ℕ) : ℝ) - 2)
      let cU : BSSConfig := { cD with pc := bBase + 3, regs := rU }
      have hstU : BSSSteps M.toReal A 3 cD cU := by
        have s0 : M.toReal.step A cD = { cD with pc := bBase + 1, regs := r1 } := by
          rw [BSSMachine.step_const (by exact hh) (by rw [hpcD]; exact h0)]
        have s1 : M.toReal.step A { cD with pc := bBase + 1, regs := r1 } =
            { cD with pc := bBase + 2, regs := rU } := by
          rw [BSSMachine.step_sub (by exact hh) (by exact h1)]
          have hspC : cD.regs (bcRSp k) = ((s.length + 2 : ℕ) : ℝ) := hInvD.2.2.2.2.2.2.2.1
          simp [r1, rU, Function.update_of_ne hSpNeTmp, hspC]
        have s2 : M.toReal.step A { cD with pc := bBase + 2, regs := rU } = cU := by
          rw [BSSMachine.step_branchGe (by exact hh) (by exact h2)]; simp [cU, rU]
        exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
      obtain ⟨sSk1, hd1, rg1, hsSk1, hhd1Eq, hHd1, hrH1, hpr1, hstSk1⟩ :=
        emitSeekStack_sim (sp := s.length + 2) hSk1Blk cU H (by omega) hh rfl
          (by simp [cU, rU, r1, hInvD.2.2.1]) (by simp [cU, rU, r1, hInvD.2.2.2.1])
          (by
            simp only [cU, rU, r1, Function.update_of_ne (by decide : simRLen ≠ simRTmp)]
            exact hInvD.2.2.2.2.1)
          (by
            simp only [cU, rU, r1, Function.update_of_ne (by decide : simROutLen ≠ simRTmp)]
            exact hInvD.2.2.2.2.2.1)
          (by
            simp only [cU, rU, r1, Function.update_of_ne hSpNeTmp]
            exact hInvD.2.2.2.2.2.2.2.1)
          hHdD (by simpa using (hCell b a s hstk).1)
      have htopB : cD.tape (stackCell n k outLen (s.length + 1)) = b := by
        simpa using hInvD.2.2.2.2.2.2.2.2.2.2.2 (s.length + 1) (by simp)
      have htopA : cD.tape (stackCell n k outLen s.length) = a := by
        have hprev := hInvD.2.2.2.2.2.2.2.2.2.2.2 s.length (by simp)
        have hidx : (b :: a :: s).length - 1 - s.length = 1 := by simp
        simpa [hidx] using hprev
      let cB1 : BSSConfig :=
        { cD with pc := bBase + 20, head := hd1, regs := Function.update rg1 (bcRB k) b }
      have hstLdB : BSSSteps M.toReal A 1
          { cD with pc := bBase + 19, head := hd1, regs := rg1 } cB1 := by
        apply BSSSteps.one_of_step
        rw [BSSMachine.step_load (by exact hh) (by exact h19)]; simp [hhd1Eq, htopB, cB1]
      have hOneNeB : simROne ≠ bcRB k := by change 1 ≠ 16 + 2 * k; omega
      have hHeadNeB : simRHead ≠ bcRB k := by change 2 ≠ 16 + 2 * k; omega
      have hLenNeB : simRLen ≠ bcRB k := by change 3 ≠ 16 + 2 * k; omega
      have hOutNeB : simROutLen ≠ bcRB k := by change 5 ≠ 16 + 2 * k; omega
      have hSpNeB : bcRSp k ≠ bcRB k := by change 12 + 2 * k ≠ 16 + 2 * k; omega
      obtain ⟨sSk2, hd2, rg2, hsSk2, hhd2Eq, hHd2, hrH2, hpr2, hstSk2⟩ :=
        emitSeekStack_sim (sp := s.length + 2) hSk2Blk cB1 H (by omega) hh rfl
          (by
            simp only [cB1, Function.update_of_ne hOneNeB]
            rw [hpr1 simROne (by decide) (by decide) (by decide)
              (by change 1 ≠ 17 + 2 * k; omega)]
            simp [cU, rU, r1, hInvD.2.2.1])
          (by simp [cB1, Function.update_of_ne hHeadNeB, hrH1])
          (by
            simp only [cB1, Function.update_of_ne hLenNeB]
            rw [hpr1 simRLen (by decide) (by decide) (by decide)
              (by change 3 ≠ 17 + 2 * k; omega)]
            simp only [cU, rU, r1, Function.update_of_ne (by decide : simRLen ≠ simRTmp)]
            exact hInvD.2.2.2.2.1)
          (by
            simp only [cB1, Function.update_of_ne hOutNeB]
            rw [hpr1 simROutLen (by decide) (by decide) (by decide)
              (by change 5 ≠ 17 + 2 * k; omega)]
            simp only [cU, rU, r1, Function.update_of_ne (by decide : simROutLen ≠ simRTmp)]
            exact hInvD.2.2.2.2.2.1)
          (by
            simp only [cB1, Function.update_of_ne hSpNeB]
            rw [hpr1 (bcRSp k) (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
              hSpNeTmp (by change 12 + 2 * k ≠ 17 + 2 * k; omega)]
            simp only [cU, rU, r1, Function.update_of_ne hSpNeTmp]
            exact hInvD.2.2.2.2.2.2.2.1)
          hHd1 (by simpa using (hCell b a s hstk).2)
      let cA2 : BSSConfig :=
        { cD with pc := bBase + 37, head := hd2, regs := Function.update rg2 (bcRA k) a }
      have hstLdA : BSSSteps M.toReal A 1
          { cD with pc := bBase + 36, head := hd2, regs := rg2 } cA2 := by
        apply BSSSteps.one_of_step
        rw [BSSMachine.step_load (by exact hh) (by exact h36)]; simp [hhd2Eq, htopA, cA2]
      have hBNeA : bcRB k ≠ bcRA k := by change 16 + 2 * k ≠ 15 + 2 * k; omega
      have hrb2 : cA2.regs (bcRB k) = b := by
        simp only [cA2, Function.update_of_ne hBNeA]
        rw [hpr2 (bcRB k) (by change 16 + 2 * k ≠ 2; omega) (by change 16 + 2 * k ≠ 8; omega)
          (by change 16 + 2 * k ≠ 9; omega) (by change 16 + 2 * k ≠ 17 + 2 * k; omega)]
        simp [cB1]
      have hOp := hOpStep cA2 a b hh rfl (by simp [cA2]) hrb2 h37'
      have hPreBin := (((hstU.trans hstSk1).trans hstLdB).trans hstSk2).trans hstLdA
      cases hfab : f a b with
      | none =>
        simp only [hfab] at hOp ⊢
        have hOp1 : BSSSteps M.toReal A 1 cA2 { cA2 with halted := some false } :=
          BSSSteps.one_of_step hOp
        exact ⟨3 + sSk1 + 1 + sSk2 + 1 + 1, { cA2 with halted := some false }, by omega, rfl,
          hPreBin.trans hOp1⟩
      | some val =>
        simp only [hfab] at hOp ⊢
        have hOp1 : BSSSteps M.toReal A 1 cA2
            { cA2 with pc := bBase + 38, regs := Function.update cA2.regs (bcRA k) val } :=
          BSSSteps.one_of_step hOp
        have hPres2 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
            r ≠ bcRA k → r ≠ bcRB k → (Function.update cA2.regs (bcRA k) val) r = cD.regs r := by
          intro r h1' h2' h3' h4' h5' h6'
          simp only [cA2, Function.update_of_ne h5']
          rw [hpr2 r h1' h2' h3' h4']; simp only [cB1, Function.update_of_ne h6']
          rw [hpr1 r h1' h2' h3' h4']; simp [cU, rU, r1, Function.update_of_ne h3']
        have hrSp2 : (Function.update cA2.regs (bcRA k) val) (bcRSp k) =
            ((s.length + 2 : ℕ) : ℝ) := by
          rw [hPres2 (bcRSp k) (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
            hSpNeTmp (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
            (by change 12 + 2 * k ≠ 15 + 2 * k; omega) hSpNeB]
          exact hInvD.2.2.2.2.2.2.2.1
        have hrOne2 : (Function.update cA2.regs (bcRA k) val) simROne = 1 := by
          rw [hPres2 simROne (by decide) (by decide) (by decide)
            (by change 1 ≠ 17 + 2 * k; omega) (by change 1 ≠ 15 + 2 * k; omega) hOneNeB,
            hInvD.2.2.1]
        let tpN := Function.update cD.tape (stackCell n k outLen s.length) val
        let rgN := Function.update (Function.update cA2.regs (bcRA k) val) (bcRSp k)
          ((s.length + 1 : ℕ) : ℝ)
        let cN : BSSConfig := { cD with pc := base + 3, head := hd2, regs := rgN, tape := tpN }
        have hstFin : BSSSteps M.toReal A 2
            { cA2 with pc := bBase + 38, regs := Function.update cA2.regs (bcRA k) val } cN := by
          have s0 : M.toReal.step A
              { cA2 with pc := bBase + 38, regs := Function.update cA2.regs (bcRA k) val } =
              { cD with
                pc := bBase + 39
                head := hd2
                regs := Function.update cA2.regs (bcRA k) val
                tape := tpN } := by
            rw [BSSMachine.step_store (by exact hh) (by exact h38)]
            simp [cA2, hhd2Eq, tpN]
          have s1 : M.toReal.step A
              { cD with
                pc := bBase + 39
                head := hd2
                regs := Function.update cA2.regs (bcRA k) val
                tape := tpN } = cN := by
            rw [BSSMachine.step_sub (by exact hh) (by exact h39)]
            have hsp : ((s.length + 2 : ℕ) : ℝ) - 1 = ((s.length + 1 : ℕ) : ℝ) := by push_cast; ring
            dsimp only; rw [hrSp2, hrOne2, hsp]
          exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
        have hPresN : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
            r ≠ bcRA k → r ≠ bcRB k → r ≠ bcRSp k → rgN r = cD.regs r := by
          intro r h1' h2' h3' h4' h5' h6' h7'
          simp only [rgN, Function.update_of_ne h7']; exact hPres2 r h1' h2' h3' h4' h5' h6'
        have hHeadNeSp : simRHead ≠ bcRSp k := by change 2 ≠ 12 + 2 * k; omega
        have hHeadNeA : simRHead ≠ bcRA k := by change 2 ≠ 15 + 2 * k; omega
        refine ⟨3 + sSk1 + 1 + sSk2 + 1 + 1 + 2, cN, by omega, rfl, hHd2, ?_,
          hPreBin.trans (hOp1.trans hstFin)⟩
        exact bcInv_update hInvD
          (hPresN simRZero (by decide) (by decide) (by decide)
            (by change 0 ≠ 17 + 2 * k; omega) (by change 0 ≠ 15 + 2 * k; omega)
            (by change 0 ≠ 16 + 2 * k; omega) (by change 0 ≠ 12 + 2 * k; omega))
          (hPresN simROne (by decide) (by decide) (by decide)
            (by change 1 ≠ 17 + 2 * k; omega) (by change 1 ≠ 15 + 2 * k; omega) hOneNeB
            (by change 1 ≠ 12 + 2 * k; omega))
          (by
            simp [rgN, cA2, Function.update_of_ne hHeadNeSp, Function.update_of_ne hHeadNeA, hrH2])
          (hPresN simRLen (by decide) (by decide) (by decide)
            (by change 3 ≠ 17 + 2 * k; omega) (by change 3 ≠ 15 + 2 * k; omega) hLenNeB
            (by change 3 ≠ 12 + 2 * k; omega))
          (hPresN simROutLen (by decide) (by decide) (by decide)
            (by change 5 ≠ 17 + 2 * k; omega) (by change 5 ≠ 15 + 2 * k; omega) hOutNeB
            (by change 5 ≠ 12 + 2 * k; omega))
          (by
            rw [hPresN (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega)
              (by change 11 + 2 * k ≠ 8; omega) (by change 11 + 2 * k ≠ 9; omega)
              (by change 11 + 2 * k ≠ 17 + 2 * k; omega) (by change 11 + 2 * k ≠ 15 + 2 * k; omega)
              (by change 11 + 2 * k ≠ 16 + 2 * k; omega) (by change 11 + 2 * k ≠ 12 + 2 * k; omega)]
            exact hInvD.2.2.2.2.2.2.1)
          (by simp [rgN])
          (by
            rw [hPresN (bcRVar k) (by change 13 + 2 * k ≠ 2; omega)
              (by change 13 + 2 * k ≠ 8; omega) (by change 13 + 2 * k ≠ 9; omega)
              (by change 13 + 2 * k ≠ 17 + 2 * k; omega) (by change 13 + 2 * k ≠ 15 + 2 * k; omega)
              (by change 13 + 2 * k ≠ 16 + 2 * k; omega) (by change 13 + 2 * k ≠ 12 + 2 * k; omega)]
            exact hInvD.2.2.2.2.2.2.2.2.1)
          (tpOut_update_stackCell hInvD.2.2.2.2.2.2.2.2.2.2.1)
          (tpStk_binop hInvD.2.2.2.2.2.2.2.2.2.2.2)

/-- Handler simulation for `.pushWit` at `base + 365`. -/
theorem bcPushWit_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n outLen idx vIdx H : ℕ} {out : List Bool} {wit : ℕ → ℝ} {stk : List ℝ}
    (hB11 : CodeBlockAt M (base + 365)
      ([.copy simRTgt (bcRVar k) (base + 366)] ++
       emitSeek (base + 366) simRHead simRTgt simROne simRTmp (base + 374) ++
       [.loadWitness (bcRA k) (base + 375)] ++
       emitSeekStack (base + 375) k 0 ++
       [.store (bcRA k) (base + 392), .add (bcRSp k) (bcRSp k) simROne (base + 3)]))
    {cD : BSSConfig} (hpcD : cD.pc = base + 365) (hHdD : cD.head ≤ H)
    (hWitBound : vIdx ≤ H) (hCell : stackCell n k outLen stk.length ≤ H)
    (hInvD : BCInv k n outLen out wit idx vIdx stk cD) :
    ∃ (steps : ℕ) (cN : BSSConfig),
      steps ≤ 24 * H + 20 ∧ cN.pc = base + 3 ∧ cN.head ≤ H ∧
      BCInv k n outLen out wit idx vIdx (wit vIdx :: stk) cN ∧
      BSSSteps M.toReal A steps cD cN := by
  have hh := hInvD.1
  have h0 := ((((hB11.append_left).append_left).append_left).append_left).at_offset
    (j := 0) (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero, BSSInstr.map_copy] at h0
  let c1 : BSSConfig :=
    { cD with pc := base + 366, regs := Function.update cD.regs simRTgt (vIdx : ℝ) }
  have hst1 : BSSSteps M.toReal A 1 cD c1 := by
    apply BSSSteps.one_of_step
    rw [BSSMachine.step_copy (by exact hh) (by rw [hpcD]; exact h0)]
    simp [hInvD.2.2.2.2.2.2.2.2.1, c1]
  have hSkW : CodeBlockAt M (base + 366)
      (emitSeek (base + 366) simRHead simRTgt simROne simRTmp (base + 374)) := by
    have := (((hB11.append_left).append_left).append_left).append_right
    simpa [Nat.add_assoc] using this
  obtain ⟨sSkW, rgW, hsSkW, hrHW, hprW, hstSkW⟩ :=
    emitSeek_spec hSkW (by decide) (by decide) (by decide) (by decide) (by decide)
      c1 vIdx hh rfl (by simp [c1, hInvD.2.2.2.1]) (by simp [c1]) (by simp [c1, hInvD.2.2.1])
  have h9 := ((hB11.append_left).append_left).append_right.at_offset (j := 0) (by simp)
  simp only [List.length_append, List.length_cons, List.length_nil, emitSeek_length, Nat.add_zero,
    List.getElem_cons_zero, BSSInstr.map_loadWitness] at h9
  have hpc374 : base + 365 + (1 + 8) = base + 374 := by omega
  rw [hpc374] at h9
  let c2 : BSSConfig :=
    { cD with pc := base + 375, head := vIdx, regs := Function.update rgW (bcRA k) (wit vIdx) }
  have hstLdW : BSSSteps M.toReal A 1
      { cD with pc := base + 374, head := vIdx, regs := rgW } c2 := by
    apply BSSSteps.one_of_step
    rw [BSSMachine.step_loadWitness (by exact hh) (by exact h9)]
    simp [hInvD.2.2.2.2.2.2.2.2.2.1, c2]
  have hSkS : CodeBlockAt M (base + 375) (emitSeekStack (base + 375) k 0) := by
    have := (hB11.append_left).append_right
    simpa [List.length_append, emitSeek_length, Nat.add_assoc] using this
  have hOneNeA : simROne ≠ bcRA k := by change 1 ≠ 15 + 2 * k; omega
  have hHeadNeA : simRHead ≠ bcRA k := by change 2 ≠ 15 + 2 * k; omega
  have hLenNeA : simRLen ≠ bcRA k := by change 3 ≠ 15 + 2 * k; omega
  have hOutNeA : simROutLen ≠ bcRA k := by change 5 ≠ 15 + 2 * k; omega
  have hSpNeA : bcRSp k ≠ bcRA k := by change 12 + 2 * k ≠ 15 + 2 * k; omega
  have hSpNeTgt : bcRSp k ≠ simRTgt := by change 12 + 2 * k ≠ 8; omega
  have hHeadNeSp : simRHead ≠ bcRSp k := by change 2 ≠ 12 + 2 * k; omega
  obtain ⟨sSkS, hdS, rgS, hsSkS, hhdEq, hHdS', hrHS, hprS, hstSkS⟩ :=
    emitSeekStack_sim hSkS c2 H (Nat.zero_le _) hh rfl
      (by
        simp only [c2, Function.update_of_ne hOneNeA]
        rw [hprW simROne (by decide) (by decide)]; simp [c1, hInvD.2.2.1])
      (by simp [c2, Function.update_of_ne hHeadNeA, hrHW])
      (by
        simp only [c2, Function.update_of_ne hLenNeA]
        rw [hprW simRLen (by decide) (by decide)]; simp [c1, hInvD.2.2.2.2.1])
      (by
        simp only [c2, Function.update_of_ne hOutNeA]
        rw [hprW simROutLen (by decide) (by decide)]; simp [c1, hInvD.2.2.2.2.2.1])
      (by
        simp only [c2, Function.update_of_ne hSpNeA]
        rw [hprW (bcRSp k) (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 9; omega)]
        simp [c1, Function.update_of_ne hSpNeTgt, hInvD.2.2.2.2.2.2.2.1])
      hWitBound hCell
  have h26 := hB11.append_right.at_offset (j := 0) (by simp)
  have h27 := hB11.append_right.at_offset (j := 1) (by simp)
  simp only [List.length_append, List.length_cons, List.length_nil, emitSeek_length,
    emitSeekStack_length, Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ,
    BSSInstr.map_store, BSSInstr.map_add] at h26 h27
  have hpc391 : base + 365 + (1 + 8 + 1 + 16) = base + 391 := by omega
  have hpc392 : base + 365 + (1 + 8 + 1 + 16) + 1 = base + 392 := by omega
  rw [hpc391] at h26; rw [hpc392] at h27
  have hraS : rgS (bcRA k) = wit vIdx := by
    rw [hprS (bcRA k) (by change 15 + 2 * k ≠ 2; omega) (by change 15 + 2 * k ≠ 8; omega)
      (by change 15 + 2 * k ≠ 9; omega) (by change 15 + 2 * k ≠ 17 + 2 * k; omega)]
    simp [c2]
  have hrSpS' : rgS (bcRSp k) = (stk.length : ℝ) := by
    rw [hprS (bcRSp k) (by change 12 + 2 * k ≠ 2; omega) hSpNeTgt
      (by change 12 + 2 * k ≠ 9; omega) (by change 12 + 2 * k ≠ 17 + 2 * k; omega)]
    simp only [c2, Function.update_of_ne hSpNeA]
    rw [hprW (bcRSp k) (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 9; omega)]
    simp [c1, Function.update_of_ne hSpNeTgt, hInvD.2.2.2.2.2.2.2.1]
  have hr1S : rgS simROne = 1 := by
    rw [hprS simROne (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)]
    simp only [c2, Function.update_of_ne hOneNeA]
    rw [hprW simROne (by decide) (by decide)]; simp [c1, hInvD.2.2.1]
  let tpN := Function.update cD.tape (stackCell n k outLen stk.length) (wit vIdx)
  let rgN := Function.update rgS (bcRSp k) ((stk.length : ℝ) + 1)
  let cN : BSSConfig := { cD with pc := base + 3, head := hdS, regs := rgN, tape := tpN }
  have hstT : BSSSteps M.toReal A 2
      { cD with pc := base + 391, head := hdS, regs := rgS } cN := by
    have s0 : M.toReal.step A { cD with pc := base + 391, head := hdS, regs := rgS } =
        { cD with pc := base + 392, head := hdS, regs := rgS, tape := tpN } := by
      rw [BSSMachine.step_store (by exact hh) (by exact h26)]; simp [hraS, hhdEq, tpN]
    have s1 : M.toReal.step A
        { cD with pc := base + 392, head := hdS, regs := rgS, tape := tpN } = cN := by
      rw [BSSMachine.step_add (by exact hh) (by exact h27)]; simp [hrSpS', hr1S, cN, rgN]
    exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
  have hPresP : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
      r ≠ bcRA k → r ≠ bcRSp k → rgN r = cD.regs r := by
    intro r h1' h2' h3' h4' h5' h6'
    simp only [rgN, Function.update_of_ne h6']
    rw [hprS r h1' h2' h3' h4']; simp only [c2, Function.update_of_ne h5']
    rw [hprW r h1' h3']; simp [c1, Function.update_of_ne h2']
  dsimp only [c1] at hsSkW
  refine ⟨1 + sSkW + 1 + sSkS + 2, cN, by omega, rfl, hHdS', ?_,
    (((hst1.trans hstSkW).trans hstLdW).trans hstSkS).trans hstT⟩
  exact bcInv_update hInvD
    (hPresP simRZero (by decide) (by decide) (by decide) (by change 0 ≠ 17 + 2 * k; omega)
      (by change 0 ≠ 15 + 2 * k; omega) (by change 0 ≠ 12 + 2 * k; omega))
    (hPresP simROne (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)
      hOneNeA (by change 1 ≠ 12 + 2 * k; omega))
    (by simp [rgN, Function.update_of_ne hHeadNeSp, hrHS])
    (hPresP simRLen (by decide) (by decide) (by decide) (by change 3 ≠ 17 + 2 * k; omega)
      hLenNeA (by change 3 ≠ 12 + 2 * k; omega))
    (hPresP simROutLen (by decide) (by decide) (by decide) (by change 5 ≠ 17 + 2 * k; omega)
      hOutNeA (by change 5 ≠ 12 + 2 * k; omega))
    (by
      rw [hPresP (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega) (by change 11 + 2 * k ≠ 8; omega)
        (by change 11 + 2 * k ≠ 9; omega) (by change 11 + 2 * k ≠ 17 + 2 * k; omega)
        (by change 11 + 2 * k ≠ 15 + 2 * k; omega) (by change 11 + 2 * k ≠ 12 + 2 * k; omega)]
      exact hInvD.2.2.2.2.2.2.1)
    (by simp [rgN])
    (by
      rw [hPresP (bcRVar k) (by change 13 + 2 * k ≠ 2; omega) (by change 13 + 2 * k ≠ 8; omega)
        (by change 13 + 2 * k ≠ 9; omega) (by change 13 + 2 * k ≠ 17 + 2 * k; omega)
        (by change 13 + 2 * k ≠ 15 + 2 * k; omega) (by change 13 + 2 * k ≠ 12 + 2 * k; omega)]
      exact hInvD.2.2.2.2.2.2.2.2.1)
    (tpOut_update_stackCell hInvD.2.2.2.2.2.2.2.2.2.2.1)
    (tpStk_push hInvD.2.2.2.2.2.2.2.2.2.2.2)

/-- Handler simulation for `.checkZero` at `base + 393`. -/
theorem bcCheckZero_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n outLen idx vIdx H : ℕ} {out : List Bool} {wit : ℕ → ℝ} {stk : List ℝ}
    (hB12 : CodeBlockAt M (base + 393)
      ([.sub simRTmp (bcRSp k) simROne (base + 394),
        .branchGe simRTmp (base + 395) (base + 158)] ++
       emitSeekStack (base + 395) k 1 ++
       [.load (bcRA k) (base + 412),
        .sub (bcRSp k) (bcRSp k) simROne (base + 413)] ++
       emitEqTest (base + 413) (bcRA k) simRZero simRTmp 0 (base + 3) (base + 158)))
    (hRejectAt : M.toReal.code[base + 158]? = some .reject)
    {cD : BSSConfig} (hpcD : cD.pc = base + 393) (hHdD : cD.head ≤ H)
    (hCell : ∀ v s, stk = v :: s → stackCell n k outLen s.length ≤ H)
    (hInvD : BCInv k n outLen out wit idx vIdx stk cD) :
    match stk with
    | [] => ∃ cR : BSSConfig, cR.halted = some false ∧ BSSSteps M.toReal A 3 cD cR
    | v :: s =>
      if v = 0 then
        ∃ (steps : ℕ) (cN : BSSConfig),
          steps ≤ 12 * H + 22 ∧ cN.pc = base + 3 ∧ cN.head ≤ H ∧
          BCInv k n outLen out wit idx vIdx s cN ∧
          BSSSteps M.toReal A steps cD cN
      else
        ∃ (steps : ℕ) (cR : BSSConfig),
          steps ≤ 12 * H + 23 ∧ cR.halted = some false ∧ BSSSteps M.toReal A steps cD cR := by
  have hh := hInvD.1
  have hPre12 := ((hB12.append_left).append_left).append_left
  have h0 := hPre12.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
  have h1 := hPre12.at_offset (j := 1) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
    BSSInstr.map_branchGe] at h0 h1
  have hpc394 : base + 393 + 1 = base + 394 := by omega
  rw [hpc394] at h1
  revert hCell hInvD
  cases stk with
  | nil =>
    intro _ hInvD
    let rR := Function.update cD.regs simRTmp ((0 : ℝ) - 1)
    let cR : BSSConfig := { cD with pc := base + 158, regs := rR }
    refine ⟨{ cR with halted := some false }, rfl, ?_⟩
    have s0 : M.toReal.step A cD = { cD with pc := base + 394, regs := rR } := by
      rw [BSSMachine.step_sub (by exact hh) (by rw [hpcD]; exact h0)]
      simp [hInvD.2.2.2.2.2.2.2.1, hInvD.2.2.1, rR]
    have s1 : M.toReal.step A { cD with pc := base + 394, regs := rR } = cR := by
      rw [BSSMachine.step_branchGe (by exact hh) (by exact h1)]; simp [cR, rR]
    have s2 : M.toReal.step A cR = { cR with halted := some false } :=
      BSSMachine.step_reject (by exact hh) (by exact hRejectAt)
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  | cons v s =>
    intro hCell hInvD
    have hstk : v :: s = v :: s := rfl
    let rU := Function.update cD.regs simRTmp (((s.length + 1 : ℕ) : ℝ) - 1)
    let cU : BSSConfig := { cD with pc := base + 395, regs := rU }
    have hstU : BSSSteps M.toReal A 2 cD cU := by
      have s0 : M.toReal.step A cD = { cD with pc := base + 394, regs := rU } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpcD]; exact h0)]
        simp [hInvD.2.2.2.2.2.2.2.1, hInvD.2.2.1, rU]
      have s1 : M.toReal.step A { cD with pc := base + 394, regs := rU } = cU := by
        rw [BSSMachine.step_branchGe (by exact hh) (by exact h1)]; simp [cU, rU]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    have hSkBlk : CodeBlockAt M (base + 395) (emitSeekStack (base + 395) k 1) := by
      have := ((hB12.append_left).append_left).append_right
      simpa [Nat.add_assoc] using this
    have hSpNeTmp : bcRSp k ≠ simRTmp := by change 12 + 2 * k ≠ 9; omega
    obtain ⟨sSk, hdSk, rgSk, hsSk, hhdEq, hHdSk, hrHSk, hprSk, hstSk⟩ :=
      emitSeekStack_sim (sp := s.length + 1) hSkBlk cU H (by omega) hh rfl
        (by simp [cU, rU, hInvD.2.2.1]) (by simp [cU, rU, hInvD.2.2.2.1])
        (by
          simp only [cU, rU, Function.update_of_ne (by decide : simRLen ≠ simRTmp)]
          exact hInvD.2.2.2.2.1)
        (by
          simp only [cU, rU, Function.update_of_ne (by decide : simROutLen ≠ simRTmp)]
          exact hInvD.2.2.2.2.2.1)
        (by simp [cU, rU, Function.update_of_ne hSpNeTmp, hInvD.2.2.2.2.2.2.2.1])
        hHdD (by simpa using hCell v s hstk)
    have htop : cD.tape (stackCell n k outLen s.length) = v := by
      simpa using hInvD.2.2.2.2.2.2.2.2.2.2.2 s.length (by simp)
    have hMid12 := (hB12.append_left).append_right
    have h18 := hMid12.at_offset (j := 0) (by simp)
    have h19 := hMid12.at_offset (j := 1) (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, emitSeekStack_length,
      Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_load,
      BSSInstr.map_sub] at h18 h19
    have hpc411 : base + 393 + (2 + 16) = base + 411 := by omega
    have hpc412 : base + 393 + (2 + 16) + 1 = base + 412 := by omega
    rw [hpc411] at h18; rw [hpc412] at h19
    have hrSpSk : rgSk (bcRSp k) = ((s.length + 1 : ℕ) : ℝ) := by
      rw [hprSk (bcRSp k) (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
        hSpNeTmp (by change 12 + 2 * k ≠ 17 + 2 * k; omega)]
      simp [cU, rU, Function.update_of_ne hSpNeTmp, hInvD.2.2.2.2.2.2.2.1]
    have hr1Sk : rgSk simROne = 1 := by
      rw [hprSk simROne (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)]
      simp [cU, rU, hInvD.2.2.1]
    let rgMid := Function.update (Function.update rgSk (bcRA k) v) (bcRSp k) (s.length : ℝ)
    let cMid : BSSConfig := { cD with pc := base + 413, head := hdSk, regs := rgMid }
    have hSpNeA : bcRSp k ≠ bcRA k := by change 12 + 2 * k ≠ 15 + 2 * k; omega
    have hOneNeA : simROne ≠ bcRA k := by change 1 ≠ 15 + 2 * k; omega
    have hZeroNeSp : simRZero ≠ bcRSp k := by change 0 ≠ 12 + 2 * k; omega
    have hZeroNeA : simRZero ≠ bcRA k := by change 0 ≠ 15 + 2 * k; omega
    have hHeadNeSp : simRHead ≠ bcRSp k := by change 2 ≠ 12 + 2 * k; omega
    have hHeadNeA : simRHead ≠ bcRA k := by change 2 ≠ 15 + 2 * k; omega
    have hstMid : BSSSteps M.toReal A 2
        { cD with pc := base + 411, head := hdSk, regs := rgSk } cMid := by
      have s0 : M.toReal.step A { cD with pc := base + 411, head := hdSk, regs := rgSk } =
          { cD with pc := base + 412, head := hdSk, regs := Function.update rgSk (bcRA k) v } := by
        rw [BSSMachine.step_load (by exact hh) (by exact h18)]; simp [hhdEq, htop]
      have s1 : M.toReal.step A
          { cD with pc := base + 412, head := hdSk, regs := Function.update rgSk (bcRA k) v } =
          cMid := by
        rw [BSSMachine.step_sub (by exact hh) (by exact h19)]
        simp [Function.update_of_ne hOneNeA, hrSpSk, hr1Sk, cMid, rgMid]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    have hEq0Blk : CodeBlockAt M (base + 413)
        (emitEqTest (base + 413) (bcRA k) simRZero simRTmp 0 (base + 3) (base + 158)) := by
      have := hB12.append_right
      simpa [List.length_append, emitSeekStack_length, Nat.add_assoc] using this
    obtain ⟨sEq, rgN, hsEq, hprEq, hstEq⟩ :=
      emitEqTest_spec hEq0Blk (by change 15 + 2 * k ≠ 9; omega) (by decide) cMid hh rfl
        (by
          simp only [cMid, rgMid, Function.update_of_ne hZeroNeSp, Function.update_of_ne hZeroNeA]
          rw [hprSk simRZero (by decide) (by decide) (by decide)
            (by change 0 ≠ 17 + 2 * k; omega)]
          simp [cU, rU, hInvD.2.1])
    have hraMid : cMid.regs (bcRA k) = v := by
      simp [cMid, rgMid]
    rw [hraMid, Rat.cast_zero] at hstEq
    by_cases hv0 : v = 0
    · simp only [hv0, ↓reduceIte]
      rw [ite_eq_left hv0] at hstEq
      let cN : BSSConfig := { cD with pc := base + 3, head := hdSk, regs := rgN }
      have hPresC : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
          r ≠ bcRA k → r ≠ bcRSp k → rgN r = cD.regs r := by
        intro r h1' h2' h3' h4' h5' h6'
        rw [hprEq r h3']
        simp only [cMid, rgMid, Function.update_of_ne h6', Function.update_of_ne h5']
        rw [hprSk r h1' h2' h3' h4']; simp [cU, rU, Function.update_of_ne h3']
      refine ⟨2 + sSk + 2 + sEq, cN, by omega, rfl, hHdSk, ?_,
        ((hstU.trans hstSk).trans hstMid).trans hstEq⟩
      exact bcInv_update hInvD
        (hPresC simRZero (by decide) (by decide) (by decide) (by change 0 ≠ 17 + 2 * k; omega)
          hZeroNeA hZeroNeSp)
        (hPresC simROne (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)
          hOneNeA (by change 1 ≠ 12 + 2 * k; omega))
        (by
          rw [hprEq simRHead (by decide)]
          simp [cMid, rgMid, Function.update_of_ne hHeadNeSp, Function.update_of_ne hHeadNeA,
            hrHSk])
        (hPresC simRLen (by decide) (by decide) (by decide) (by change 3 ≠ 17 + 2 * k; omega)
          (by change 3 ≠ 15 + 2 * k; omega) (by change 3 ≠ 12 + 2 * k; omega))
        (hPresC simROutLen (by decide) (by decide) (by decide)
          (by change 5 ≠ 17 + 2 * k; omega) (by change 5 ≠ 15 + 2 * k; omega)
          (by change 5 ≠ 12 + 2 * k; omega))
        (by
          rw [hPresC (bcRIdx k) (by change 11 + 2 * k ≠ 2; omega) (by change 11 + 2 * k ≠ 8; omega)
            (by change 11 + 2 * k ≠ 9; omega) (by change 11 + 2 * k ≠ 17 + 2 * k; omega)
            (by change 11 + 2 * k ≠ 15 + 2 * k; omega) (by change 11 + 2 * k ≠ 12 + 2 * k; omega)]
          exact hInvD.2.2.2.2.2.2.1)
        (by rw [hprEq (bcRSp k) hSpNeTmp]; simp [cMid, rgMid])
        (by
          rw [hPresC (bcRVar k) (by change 13 + 2 * k ≠ 2; omega) (by change 13 + 2 * k ≠ 8; omega)
            (by change 13 + 2 * k ≠ 9; omega) (by change 13 + 2 * k ≠ 17 + 2 * k; omega)
            (by change 13 + 2 * k ≠ 15 + 2 * k; omega) (by change 13 + 2 * k ≠ 12 + 2 * k; omega)]
          exact hInvD.2.2.2.2.2.2.2.2.1)
        hInvD.2.2.2.2.2.2.2.2.2.2.1
        (fun j hj => by
          have hprev := hInvD.2.2.2.2.2.2.2.2.2.2.2 j (by simp; omega)
          simp only [show (v :: s).length - 1 - j = (s.length - 1 - j) + 1 by simp; omega,
            List.getElem_cons_succ] at hprev
          exact hprev)
    · simp only [hv0, ↓reduceIte]
      rw [ite_eq_right hv0] at hstEq
      let cR : BSSConfig := { cD with pc := base + 158, head := hdSk, regs := rgN }
      have hRej1 : BSSSteps M.toReal A 1 cR { cR with halted := some false } :=
        BSSSteps.one_of_step (BSSMachine.step_reject (by exact hh) (by exact hRejectAt))
      exact ⟨2 + sSk + 2 + sEq + 1, { cR with halted := some false }, by omega, rfl,
        (((hstU.trans hstSk).trans hstMid).trans hstEq).trans hRej1⟩

end Papers.arxiv_2502_00680
