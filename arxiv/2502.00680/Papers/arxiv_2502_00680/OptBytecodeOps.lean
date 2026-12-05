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

public import Papers.arxiv_2502_00680.OptBytecodeDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sub-Block Simulations for `Option ℝ` Stack+RAM Bytecode

This module proves the per-block simulation lemmas for `emitOptEvalCont`:
opcode fetch (`optFetch_eof_sim`, `optFetch_sim`), 16-way dispatch (`optDisp_sim`),
stack push (`optPush_sim`), generic unary and binary operations (`optUnary_sim`, `optBinary_sim`),
arithmetic/order bodies (`bodyOptMul_sim`, `bodyOptDiv_sim`, `bodyOptSg_sim`, `bodyOptMax_sim`,
`bodyOptCoalesce_sim`), halt (`optHalt_sim`), and RAM slot access (`optLoadSlot_sim`,
`optStoreSlot_sim`).
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Fetch and dispatch simulations -/

/-- EOF case of `emitOptFetchBlock`: when `outLen = 4 * pos`, execution rejects in 5 steps. -/
theorem optFetch_eof_sim {M : RationalBSSMachine} {base k n outLen pos addr : ℕ}
    {out : List Bool} {dom : ℕ → Prop} {slots : ℕ → Option ℝ} {stk : List (Option ℝ)}
    (hFetchBlk : CodeBlockAt M (base + 3) (emitOptFetchBlock base k))
    (hRejectAt : M.toReal.code[base + 167]? = some .reject)
    {cS : BSSConfig} (hpcS : cS.pc = base + 3)
    (hInvS : OptInv k n outLen out (4 * pos) addr dom slots stk cS) (hge4 : outLen = 4 * pos) :
    ∃ c' : BSSConfig, c'.halted = some false ∧ BSSSteps M.toReal ∅ 5 cS c' := by
  obtain ⟨hh, _, _, _, _, hrOutS, hrIdxS, _, _, _, _, _⟩ := hInvS
  have hnotge : ¬ ((0 : ℝ) ≤ (outLen : ℝ) - ((4 * pos : ℝ) + 4)) := by
    rw [hge4]; push_cast; linarith
  have hPre := (((((((hFetchBlk.append_left).append_left).append_left).append_left).append_left
    ).append_left).append_left).append_left
  have hF0 := hPre.at_offset (j := 0) (by simp); rw [Nat.add_zero] at hF0
  have hF1 := hPre.at_offset (j := 1) (by simp)
  have hF2 := hPre.at_offset (j := 2) (by simp)
  have hF3 := hPre.at_offset (j := 3) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
    BSSInstr.map_add, BSSInstr.map_sub, BSSInstr.map_branchGe, Rat.cast_ofNat]
    at hF0 hF1 hF2 hF3
  have hpc4 : base + 3 + 1 = base + 4 := by omega
  have hpc5 : base + 3 + 2 = base + 5 := by omega
  have hpc6 : base + 3 + 3 = base + 6 := by omega
  rw [hpc4] at hF1; rw [hpc5] at hF2; rw [hpc6] at hF3
  have hIdxNe : bcRIdx k ≠ simRTmp := by change 11 + 2 * k ≠ 9; omega
  let r1 := Function.update cS.regs simRTmp 4
  let r2 := Function.update r1 simRTmp ((4 * pos : ℝ) + 4)
  let r3 := Function.update r2 simRTmp ((outLen : ℝ) - ((4 * pos : ℝ) + 4))
  let cRej : BSSConfig := { cS with pc := base + 167, regs := r3 }
  refine ⟨{ cRej with halted := some false }, rfl, ?_⟩
  have s0 : M.toReal.step ∅ cS = { cS with pc := base + 4, regs := r1 } :=
    BSSMachine.step_const (by exact hh) (by rw [hpcS]; exact hF0)
  have s1 : M.toReal.step ∅ { cS with pc := base + 4, regs := r1 } =
      { cS with pc := base + 5, regs := r2 } := by
    rw [BSSMachine.step_add (by exact hh) hF1]; simp [r1, r2, Function.update_of_ne hIdxNe, hrIdxS]
  have s2 : M.toReal.step ∅ { cS with pc := base + 5, regs := r2 } =
      { cS with pc := base + 6, regs := r3 } := by
    rw [BSSMachine.step_sub (by exact hh) hF2]; simp [r2, r3, r1, hrOutS]
  have s3 : M.toReal.step ∅ { cS with pc := base + 6, regs := r3 } = cRej := by
    rw [BSSMachine.step_branchGe (by exact hh) hF3]; simp [hnotge, cRej, r3]
  have s4 : M.toReal.step ∅ cRej = { cRej with halted := some false } :=
    BSSMachine.step_reject (by exact hh) hRejectAt
  exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
    (BSSSteps.cons_step s3 (BSSSteps.one_of_step s4))))

/-- Opcode fetch simulation for `OptOp`. -/
theorem optFetch_sim {M : RationalBSSMachine} {base k n outLen pos addr H : ℕ}
    {out : List Bool} {dom : ℕ → Prop} {slots : ℕ → Option ℝ} {stk : List (Option ℝ)} {op : OptOp}
    (hFetchBlk : CodeBlockAt M (base + 3) (emitOptFetchBlock base k))
    {cS : BSSConfig} (hpcS : cS.pc = base + 3) (hHdS : cS.head ≤ H)
    (hInvS : OptInv k n outLen out (4 * pos) addr dom slots stk cS)
    (hLen4 : 4 * pos + 4 ≤ outLen)
    (hCell4 : ∀ d < 4, outCell n k (4 * pos + d) ≤ H)
    (hBits : ∀ d (hd : d < 4), out.getD (4 * pos + d) false = (encodeOptOp op)[d]'hd) :
    ∃ (sF : ℕ) (hdF : ℕ) (rgF : ℕ → ℝ),
      sF ≤ 48 * H + 80 ∧ hdF ≤ H ∧
      rgF (bcROp k) = (op.code : ℝ) ∧
      OptInv k n outLen out (4 * (pos + 1)) addr dom slots stk
        { cS with pc := base + 87, head := hdF, regs := rgF } ∧
      BSSSteps M.toReal ∅ sF cS { cS with pc := base + 87, head := hdF, regs := rgF } := by
  obtain ⟨hh, hr0, hr1, hrH, hrL, hrOutS, hrIdxS, hrSpS, hrAddrS, htpOutS, htpStkS, htpSlS⟩ := hInvS
  have hge4 : (0 : ℝ) ≤ (outLen : ℝ) - ((4 * pos : ℝ) + 4) := by
    have hR : ((4 * pos + 4 : ℕ) : ℝ) ≤ (outLen : ℝ) := Nat.cast_le.mpr hLen4
    push_cast at hR; linarith
  have hPre := (((((((hFetchBlk.append_left).append_left).append_left).append_left).append_left
    ).append_left).append_left).append_left
  have hR0 : CodeBlockAt M (base + 7) (emitReadOutBit (base + 7) k 0) := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
      Nat.add_assoc] using (((((((hFetchBlk.append_left).append_left).append_left).append_left
        ).append_left).append_left).append_left).append_right
  have hM0 : CodeBlockAt M (base + 24) [BSSInstr.copy (bcROp k) simRTmp2 (base + 25)] := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
      Nat.add_assoc] using ((((((hFetchBlk.append_left).append_left).append_left).append_left
        ).append_left).append_left).append_right
  have hR1 : CodeBlockAt M (base + 25) (emitReadOutBit (base + 25) k 1) := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
      Nat.add_assoc] using (((((hFetchBlk.append_left).append_left).append_left).append_left
        ).append_left).append_right
  have hM1 : CodeBlockAt M (base + 42)
      [ .const simRTmp 2 (base + 43), .mul simRTmp2 simRTmp simRTmp2 (base + 44),
        .add (bcROp k) (bcROp k) simRTmp2 (base + 45) ] := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
      Nat.add_assoc] using ((((hFetchBlk.append_left).append_left).append_left).append_left
        ).append_right
  have hR2 : CodeBlockAt M (base + 45) (emitReadOutBit (base + 45) k 2) := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
      Nat.add_assoc] using (((hFetchBlk.append_left).append_left).append_left).append_right
  have hM2 : CodeBlockAt M (base + 62)
      [ .const simRTmp 4 (base + 63), .mul simRTmp2 simRTmp simRTmp2 (base + 64),
        .add (bcROp k) (bcROp k) simRTmp2 (base + 65) ] := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
      Nat.add_assoc] using ((hFetchBlk.append_left).append_left).append_right
  have hR3 : CodeBlockAt M (base + 65) (emitReadOutBit (base + 65) k 3) := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
      Nat.add_assoc] using (hFetchBlk.append_left).append_right
  have hM3 : CodeBlockAt M (base + 82)
      [ .const simRTmp 8 (base + 83), .mul simRTmp2 simRTmp simRTmp2 (base + 84),
        .add (bcROp k) (bcROp k) simRTmp2 (base + 85), .const simRTmp 4 (base + 86),
        .add (bcRIdx k) (bcRIdx k) simRTmp (base + 87) ] := by
    simpa [List.length_append, List.length_cons, List.length_nil, emitReadOutBit_length,
      Nat.add_assoc] using hFetchBlk.append_right
  have hF0 := hPre.at_offset (j := 0) (by simp); rw [Nat.add_zero] at hF0
  have hF1 := hPre.at_offset (j := 1) (by simp)
  have hF2 := hPre.at_offset (j := 2) (by simp)
  have hF3 := hPre.at_offset (j := 3) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
    BSSInstr.map_add, BSSInstr.map_sub, BSSInstr.map_branchGe, Rat.cast_ofNat]
    at hF0 hF1 hF2 hF3
  have hpc4 : base + 3 + 1 = base + 4 := by omega
  have hpc5 : base + 3 + 2 = base + 5 := by omega
  have hpc6 : base + 3 + 3 = base + 6 := by omega
  rw [hpc4] at hF1; rw [hpc5] at hF2; rw [hpc6] at hF3
  have hIdxNeTmp : bcRIdx k ≠ simRTmp := by change 11 + 2 * k ≠ 9; omega
  let rA0 := Function.update (Function.update (Function.update cS.regs simRTmp 4)
    simRTmp ((4 * pos : ℝ) + 4)) simRTmp ((outLen : ℝ) - ((4 * pos : ℝ) + 4))
  let cA0 : BSSConfig := { cS with pc := base + 7, regs := rA0 }
  have hstA0 : BSSSteps M.toReal ∅ 4 cS cA0 := by
    let cS1 : BSSConfig := { cS with pc := base + 4, regs := Function.update cS.regs simRTmp 4 }
    let cS2 : BSSConfig :=
      { cS with
        pc := base + 5
        regs := Function.update (Function.update cS.regs simRTmp 4) simRTmp ((4 * pos : ℝ) + 4) }
    let cS3 : BSSConfig := { cS with pc := base + 6, regs := rA0 }
    have s0 : M.toReal.step ∅ cS = cS1 :=
      BSSMachine.step_const (by exact hh) (by rw [hpcS]; exact hF0)
    have s1 : M.toReal.step ∅ cS1 = cS2 := by
      rw [BSSMachine.step_add (by exact hh) hF1]
      simp [cS1, cS2, Function.update_of_ne hIdxNeTmp, hrIdxS]
    have s2 : M.toReal.step ∅ cS2 = cS3 := by
      rw [BSSMachine.step_sub (by exact hh) hF2]; simp [cS2, cS3, hrOutS, rA0]
    have s3 : M.toReal.step ∅ cS3 = cA0 := by
      rw [BSSMachine.step_branchGe (by exact hh) hF3]; simp [cS3, hge4, cA0, rA0]
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
      (BSSSteps.one_of_step s3)))
  have hA0Pres : ∀ r, r ≠ simRTmp → rA0 r = cS.regs r := fun r hr => by
    simp [rA0, Function.update_of_ne hr]
  -- Read bit 0
  obtain ⟨s0, hd0, rg0, hs0, hHd0, hrH0, hrT0, hPres0, hst0⟩ :=
    emitReadOutBit_sim (A := ∅) (out := out) (idx := 4 * pos) (off := 0) hR0 cA0 H hh rfl
      (by dsimp only [cA0]; rw [hA0Pres _ (by decide)]; exact hr0)
      (by dsimp only [cA0]; rw [hA0Pres _ (by decide)]; exact hr1)
      (by dsimp only [cA0]; rw [hA0Pres _ (by decide)]; exact hrH)
      (by dsimp only [cA0]; rw [hA0Pres _ (by decide)]; exact hrL)
      (by dsimp only [cA0]; rw [hA0Pres _ hIdxNeTmp]; exact hrIdxS) hHdS (hCell4 0 (by omega))
      (htpOutS (4 * pos + 0) (by omega))
  let b0 : ℝ := if (encodeOptOp op)[0] then 1 else 0
  let b1 : ℝ := if (encodeOptOp op)[1] then 1 else 0
  let b2 : ℝ := if (encodeOptOp op)[2] then 1 else 0
  let b3 : ℝ := if (encodeOptOp op)[3] then 1 else 0
  have hb0 : rg0 simRTmp2 = b0 := by rw [hrT0, hBits 0 (by omega)]
  let rg0' := Function.update rg0 (bcROp k) b0
  let cB1 : BSSConfig := { cS with pc := base + 25, head := hd0, regs := rg0' }
  have hstM0 : BSSSteps M.toReal ∅ 1 { cS with pc := base + 24, head := hd0, regs := rg0 } cB1 := by
    have h0 := hM0.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
    simp only [List.getElem_cons_zero, BSSInstr.map_copy] at h0
    refine BSSSteps.one_of_step ?_
    rw [BSSMachine.step_copy (by exact hh) h0]; simp [hb0, cB1, rg0']
  have hPres0' : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ simRTmp2 →
      r ≠ bcRTmpIdx k → r ≠ bcROp k → rg0' r = cS.regs r := by
    intro r h1 h2 h3 h4 h5 h6
    dsimp only [rg0']
    rw [Function.update_of_ne h6, hPres0 r h1 h2 h3 h4 h5]
    dsimp only [cA0]
    exact hA0Pres r h3
  -- Read bit 1
  obtain ⟨s1, hd1, rg1, hs1, hHd1, hrH1, hrT1, hPres1, hst1⟩ :=
    emitReadOutBit_sim (A := ∅) (out := out) (idx := 4 * pos) (off := 1) hR1 cB1 H hh rfl
      (by dsimp only [cB1]; rw [hPres0' _ (by decide) (by decide) (by decide) (by decide)
        (by change 0 ≠ 17 + 2 * k; omega) (by change 0 ≠ 14 + 2 * k; omega)]; exact hr0)
      (by dsimp only [cB1]; rw [hPres0' _ (by decide) (by decide) (by decide) (by decide)
        (by change 1 ≠ 17 + 2 * k; omega) (by change 1 ≠ 14 + 2 * k; omega)]; exact hr1)
      (by dsimp only [cB1, rg0']; rw [Function.update_of_ne (by change 2 ≠ 14 + 2 * k; omega)]
          exact hrH0)
      (by dsimp only [cB1]; rw [hPres0' _ (by decide) (by decide) (by decide) (by decide)
        (by change 3 ≠ 17 + 2 * k; omega) (by change 3 ≠ 14 + 2 * k; omega)]; exact hrL)
      (by dsimp only [cB1]; rw [hPres0' _ (by change 11 + 2 * k ≠ 2; omega)
        (by change 11 + 2 * k ≠ 8; omega) (by change 11 + 2 * k ≠ 9; omega)
        (by change 11 + 2 * k ≠ 10; omega) (by change 11 + 2 * k ≠ 17 + 2 * k; omega)
        (by change 11 + 2 * k ≠ 14 + 2 * k; omega)]; exact hrIdxS)
      hHd0 (hCell4 1 (by omega)) (htpOutS (4 * pos + 1) (by omega))
  have hb1 : rg1 simRTmp2 = b1 := by rw [hrT1, hBits 1 (by omega)]
  have hop1 : rg1 (bcROp k) = b0 := by
    rw [hPres1 _ (by change 14 + 2 * k ≠ 2; omega) (by change 14 + 2 * k ≠ 8; omega)
      (by change 14 + 2 * k ≠ 9; omega) (by change 14 + 2 * k ≠ 10; omega)
      (by change 14 + 2 * k ≠ 17 + 2 * k; omega)]
    simp [cB1, rg0']
  let rg1' := Function.update (Function.update (Function.update rg1 simRTmp 2) simRTmp2 (2 * b1))
    (bcROp k) (b0 + 2 * b1)
  let cB2 : BSSConfig := { cS with pc := base + 45, head := hd1, regs := rg1' }
  have hstM1 : BSSSteps M.toReal ∅ 3 { cS with pc := base + 42, head := hd1, regs := rg1 } cB2 := by
    have h0 := hM1.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
    have h1 := hM1.at_offset (j := 1) (by simp)
    have h2 := hM1.at_offset (j := 2) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
      BSSInstr.map_mul, BSSInstr.map_add, Rat.cast_ofNat] at h0 h1 h2
    let cM0 : BSSConfig :=
      { cS with pc := base + 43, head := hd1, regs := Function.update rg1 simRTmp 2 }
    let cM1 : BSSConfig :=
      { cS with
        pc := base + 44, head := hd1,
        regs := Function.update (Function.update rg1 simRTmp 2) simRTmp2 (2 * b1) }
    have st0 : M.toReal.step ∅ { cS with pc := base + 42, head := hd1, regs := rg1 } = cM0 :=
      BSSMachine.step_const (by exact hh) h0
    have st1 : M.toReal.step ∅ cM0 = cM1 := by
      rw [BSSMachine.step_mul (by exact hh) h1]; simp [cM0, cM1, hb1]
    have st2 : M.toReal.step ∅ cM1 = cB2 := by
      have hne1 : bcROp k ≠ simRTmp2 := by change 14 + 2 * k ≠ 10; omega
      have hne2 : bcROp k ≠ simRTmp := by change 14 + 2 * k ≠ 9; omega
      rw [BSSMachine.step_add (by exact hh) h2]
      simp [cM1, Function.update_of_ne hne1, Function.update_of_ne hne2, hop1, cB2, rg1']
    exact BSSSteps.cons_step st0 (BSSSteps.cons_step st1 (BSSSteps.one_of_step st2))
  have hPres1' : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ simRTmp2 →
      r ≠ bcRTmpIdx k → r ≠ bcROp k → rg1' r = cS.regs r := by
    intro r h1 h2 h3 h4 h5 h6
    simp only [rg1', Function.update_of_ne h6, Function.update_of_ne h4, Function.update_of_ne h3]
    rw [hPres1 r h1 h2 h3 h4 h5]; dsimp only [cB1]; exact hPres0' r h1 h2 h3 h4 h5 h6
  -- Read bit 2
  obtain ⟨s2, hd2, rg2, hs2, hHd2, hrH2, hrT2, hPres2, hst2⟩ :=
    emitReadOutBit_sim (A := ∅) (out := out) (idx := 4 * pos) (off := 2) hR2 cB2 H hh rfl
      (by dsimp only [cB2]; rw [hPres1' _ (by decide) (by decide) (by decide) (by decide)
        (by change 0 ≠ 17 + 2 * k; omega) (by change 0 ≠ 14 + 2 * k; omega)]; exact hr0)
      (by dsimp only [cB2]; rw [hPres1' _ (by decide) (by decide) (by decide) (by decide)
        (by change 1 ≠ 17 + 2 * k; omega) (by change 1 ≠ 14 + 2 * k; omega)]; exact hr1)
      (by dsimp only [cB2, rg1']
          rw [Function.update_of_ne (by change 2 ≠ 14 + 2 * k; omega),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
          exact hrH1)
      (by dsimp only [cB2]; rw [hPres1' _ (by decide) (by decide) (by decide) (by decide)
        (by change 3 ≠ 17 + 2 * k; omega) (by change 3 ≠ 14 + 2 * k; omega)]; exact hrL)
      (by dsimp only [cB2]; rw [hPres1' _ (by change 11 + 2 * k ≠ 2; omega)
        (by change 11 + 2 * k ≠ 8; omega) (by change 11 + 2 * k ≠ 9; omega)
        (by change 11 + 2 * k ≠ 10; omega) (by change 11 + 2 * k ≠ 17 + 2 * k; omega)
        (by change 11 + 2 * k ≠ 14 + 2 * k; omega)]; exact hrIdxS)
      hHd1 (hCell4 2 (by omega)) (htpOutS (4 * pos + 2) (by omega))
  have hb2 : rg2 simRTmp2 = b2 := by rw [hrT2, hBits 2 (by omega)]
  have hop2 : rg2 (bcROp k) = b0 + 2 * b1 := by
    rw [hPres2 _ (by change 14 + 2 * k ≠ 2; omega) (by change 14 + 2 * k ≠ 8; omega)
      (by change 14 + 2 * k ≠ 9; omega) (by change 14 + 2 * k ≠ 10; omega)
      (by change 14 + 2 * k ≠ 17 + 2 * k; omega)]
    simp [cB2, rg1']
  let rg2' := Function.update (Function.update (Function.update rg2 simRTmp 4) simRTmp2 (4 * b2))
    (bcROp k) (b0 + 2 * b1 + 4 * b2)
  let cB3 : BSSConfig := { cS with pc := base + 65, head := hd2, regs := rg2' }
  have hstM2 : BSSSteps M.toReal ∅ 3 { cS with pc := base + 62, head := hd2, regs := rg2 } cB3 := by
    have h0 := hM2.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
    have h1 := hM2.at_offset (j := 1) (by simp)
    have h2 := hM2.at_offset (j := 2) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
      BSSInstr.map_mul, BSSInstr.map_add, Rat.cast_ofNat] at h0 h1 h2
    let cM0 : BSSConfig :=
      { cS with pc := base + 63, head := hd2, regs := Function.update rg2 simRTmp 4 }
    let cM1 : BSSConfig :=
      { cS with
        pc := base + 64, head := hd2,
        regs := Function.update (Function.update rg2 simRTmp 4) simRTmp2 (4 * b2) }
    have st0 : M.toReal.step ∅ { cS with pc := base + 62, head := hd2, regs := rg2 } = cM0 :=
      BSSMachine.step_const (by exact hh) h0
    have st1 : M.toReal.step ∅ cM0 = cM1 := by
      rw [BSSMachine.step_mul (by exact hh) h1]; simp [cM0, cM1, hb2]
    have st2 : M.toReal.step ∅ cM1 = cB3 := by
      have hne1 : bcROp k ≠ simRTmp2 := by change 14 + 2 * k ≠ 10; omega
      have hne2 : bcROp k ≠ simRTmp := by change 14 + 2 * k ≠ 9; omega
      rw [BSSMachine.step_add (by exact hh) h2]
      simp [cM1, Function.update_of_ne hne1, Function.update_of_ne hne2, hop2, cB3, rg2']
    exact BSSSteps.cons_step st0 (BSSSteps.cons_step st1 (BSSSteps.one_of_step st2))
  have hPres2' : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ simRTmp2 →
      r ≠ bcRTmpIdx k → r ≠ bcROp k → rg2' r = cS.regs r := by
    intro r h1 h2 h3 h4 h5 h6
    simp only [rg2', Function.update_of_ne h6, Function.update_of_ne h4, Function.update_of_ne h3]
    rw [hPres2 r h1 h2 h3 h4 h5]; dsimp only [cB2]; exact hPres1' r h1 h2 h3 h4 h5 h6
  -- Read bit 3
  obtain ⟨s3, hd3, rg3, hs3, hHd3, hrH3, hrT3, hPres3, hst3⟩ :=
    emitReadOutBit_sim (A := ∅) (out := out) (idx := 4 * pos) (off := 3) hR3 cB3 H hh rfl
      (by dsimp only [cB3]; rw [hPres2' _ (by decide) (by decide) (by decide) (by decide)
        (by change 0 ≠ 17 + 2 * k; omega) (by change 0 ≠ 14 + 2 * k; omega)]; exact hr0)
      (by dsimp only [cB3]; rw [hPres2' _ (by decide) (by decide) (by decide) (by decide)
        (by change 1 ≠ 17 + 2 * k; omega) (by change 1 ≠ 14 + 2 * k; omega)]; exact hr1)
      (by dsimp only [cB3, rg2']
          rw [Function.update_of_ne (by change 2 ≠ 14 + 2 * k; omega),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
          exact hrH2)
      (by dsimp only [cB3]; rw [hPres2' _ (by decide) (by decide) (by decide) (by decide)
        (by change 3 ≠ 17 + 2 * k; omega) (by change 3 ≠ 14 + 2 * k; omega)]; exact hrL)
      (by dsimp only [cB3]; rw [hPres2' _ (by change 11 + 2 * k ≠ 2; omega)
        (by change 11 + 2 * k ≠ 8; omega) (by change 11 + 2 * k ≠ 9; omega)
        (by change 11 + 2 * k ≠ 10; omega) (by change 11 + 2 * k ≠ 17 + 2 * k; omega)
        (by change 11 + 2 * k ≠ 14 + 2 * k; omega)]; exact hrIdxS)
      hHd2 (hCell4 3 (by omega)) (htpOutS (4 * pos + 3) (by omega))
  have hb3 : rg3 simRTmp2 = b3 := by rw [hrT3, hBits 3 (by omega)]
  have hop3 : rg3 (bcROp k) = b0 + 2 * b1 + 4 * b2 := by
    rw [hPres3 _ (by change 14 + 2 * k ≠ 2; omega) (by change 14 + 2 * k ≠ 8; omega)
      (by change 14 + 2 * k ≠ 9; omega) (by change 14 + 2 * k ≠ 10; omega)
      (by change 14 + 2 * k ≠ 17 + 2 * k; omega)]
    simp [cB3, rg2']
  have hidx3 : rg3 (bcRIdx k) = (4 * pos : ℝ) := by
    rw [hPres3 _ (by change 11 + 2 * k ≠ 2; omega) (by change 11 + 2 * k ≠ 8; omega)
      (by change 11 + 2 * k ≠ 9; omega) (by change 11 + 2 * k ≠ 10; omega)
      (by change 11 + 2 * k ≠ 17 + 2 * k; omega)]
    dsimp only [cB3]
    rw [hPres2' _ (by change 11 + 2 * k ≠ 2; omega) (by change 11 + 2 * k ≠ 8; omega)
        (by change 11 + 2 * k ≠ 9; omega) (by change 11 + 2 * k ≠ 10; omega)
        (by change 11 + 2 * k ≠ 17 + 2 * k; omega) (by change 11 + 2 * k ≠ 14 + 2 * k; omega)]
    simpa using hrIdxS
  let rgF := Function.update
    (Function.update
      (Function.update (Function.update (Function.update rg3 simRTmp 8) simRTmp2 (8 * b3))
        (bcROp k) (b0 + 2 * b1 + 4 * b2 + 8 * b3))
      simRTmp 4)
    (bcRIdx k) ((4 * pos : ℝ) + 4)
  have hstM3 : BSSSteps M.toReal ∅ 5 { cS with pc := base + 82, head := hd3, regs := rg3 }
      { cS with pc := base + 87, head := hd3, regs := rgF } := by
    have h0 := hM3.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
    have h1 := hM3.at_offset (j := 1) (by simp)
    have h2 := hM3.at_offset (j := 2) (by simp)
    have h3 := hM3.at_offset (j := 3) (by simp)
    have h4 := hM3.at_offset (j := 4) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
      BSSInstr.map_mul, BSSInstr.map_add, Rat.cast_ofNat] at h0 h1 h2 h3 h4
    let rM0 := Function.update rg3 simRTmp 8
    let rM1 := Function.update rM0 simRTmp2 (8 * b3)
    let rM2 := Function.update rM1 (bcROp k) (b0 + 2 * b1 + 4 * b2 + 8 * b3)
    let rM3 := Function.update rM2 simRTmp 4
    let cM0 : BSSConfig := { cS with pc := base + 83, head := hd3, regs := rM0 }
    let cM1 : BSSConfig := { cS with pc := base + 84, head := hd3, regs := rM1 }
    let cM2 : BSSConfig := { cS with pc := base + 85, head := hd3, regs := rM2 }
    let cM3 : BSSConfig := { cS with pc := base + 86, head := hd3, regs := rM3 }
    have st0 : M.toReal.step ∅ { cS with pc := base + 82, head := hd3, regs := rg3 } = cM0 :=
      BSSMachine.step_const (by exact hh) h0
    have st1 : M.toReal.step ∅ cM0 = cM1 := by
      rw [BSSMachine.step_mul (by exact hh) h1]; simp [cM0, cM1, hb3, rM0, rM1]
    have st2 : M.toReal.step ∅ cM1 = cM2 := by
      have hne1 : bcROp k ≠ simRTmp2 := by change 14 + 2 * k ≠ 10; omega
      have hne2 : bcROp k ≠ simRTmp := by change 14 + 2 * k ≠ 9; omega
      rw [BSSMachine.step_add (by exact hh) h2]
      simp [cM1, cM2, rM1, rM0, rM2, Function.update_of_ne hne1, Function.update_of_ne hne2, hop3]
    have st3 : M.toReal.step ∅ cM2 = cM3 := BSSMachine.step_const (by exact hh) h3
    have st4 : M.toReal.step ∅ cM3 = { cS with pc := base + 87, head := hd3, regs := rgF } := by
      have hne1 : bcRIdx k ≠ simRTmp := by change 11 + 2 * k ≠ 9; omega
      have hne3 : bcRIdx k ≠ simRTmp2 := by change 11 + 2 * k ≠ 10; omega
      rw [BSSMachine.step_add (by exact hh) h4]
      simp [cM3, rM3, rM2, rM1, rM0, Function.update_of_ne hne1, Function.update_of_ne hne3,
        hidx3, rgF]
    exact BSSSteps.cons_step st0 (BSSSteps.cons_step st1 (BSSSteps.cons_step st2
      (BSSSteps.cons_step st3 (BSSSteps.one_of_step st4))))
  have hPresF : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ simRTmp2 →
      r ≠ bcRTmpIdx k → r ≠ bcROp k → r ≠ bcRIdx k → rgF r = cS.regs r := by
    intro r h1 h2 h3 h4 h5 h6 h7
    simp only [rgF, Function.update_of_ne h7, Function.update_of_ne h6, Function.update_of_ne h4,
      Function.update_of_ne h3]
    rw [hPres3 r h1 h2 h3 h4 h5]; dsimp only [cB3]; exact hPres2' r h1 h2 h3 h4 h5 h6
  have hOpVal : rgF (bcROp k) = (op.code : ℝ) := by
    have hne1 : bcROp k ≠ bcRIdx k := by change 14 + 2 * k ≠ 11 + 2 * k; omega
    have hne2 : bcROp k ≠ simRTmp := by change 14 + 2 * k ≠ 9; omega
    simp only [rgF, Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_self]
    exact encodeOptOp_val op
  have hInvF : OptInv k n outLen out (4 * (pos + 1)) addr dom slots stk
      { cS with pc := base + 87, head := hd3, regs := rgF } :=
    optInv_update ⟨hh, hr0, hr1, hrH, hrL, hrOutS, hrIdxS, hrSpS, hrAddrS, htpOutS, htpStkS, htpSlS⟩
      (hPresF _ (by decide) (by decide) (by decide) (by decide)
        (by change 0 ≠ 17 + 2 * k; omega) (by change 0 ≠ 14 + 2 * k; omega)
          (by change 0 ≠ 11 + 2 * k; omega))
      (hPresF _ (by decide) (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)
        (by change 1 ≠ 14 + 2 * k; omega) (by change 1 ≠ 11 + 2 * k; omega))
      (by
        have hne1 : simRHead ≠ bcRIdx k := by change 2 ≠ 11 + 2 * k; omega
        have hne2 : simRHead ≠ simRTmp := by decide
        have hne3 : simRHead ≠ bcROp k := by change 2 ≠ 14 + 2 * k; omega
        have hne4 : simRHead ≠ simRTmp2 := by decide
        simp only [rgF, Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne hne3, Function.update_of_ne hne4]
        exact hrH3)
      (hPresF _ (by decide) (by decide) (by decide) (by decide) (by change 3 ≠ 17 + 2 * k; omega)
        (by change 3 ≠ 14 + 2 * k; omega) (by change 3 ≠ 11 + 2 * k; omega))
      (hPresF _ (by decide) (by decide) (by decide) (by decide)
        (by change 5 ≠ 17 + 2 * k; omega) (by change 5 ≠ 14 + 2 * k; omega)
          (by change 5 ≠ 11 + 2 * k; omega))
      (by simp [rgF]; ring)
      (by
        rw [hPresF _ (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
          (by change 12 + 2 * k ≠ 9; omega) (by change 12 + 2 * k ≠ 10; omega)
          (by change 12 + 2 * k ≠ 17 + 2 * k; omega) (by change 12 + 2 * k ≠ 14 + 2 * k; omega)
          (by change 12 + 2 * k ≠ 11 + 2 * k; omega)]
        exact hrSpS)
      (by
        rw [hPresF _ (by change 20 + 2 * k ≠ 2; omega) (by change 20 + 2 * k ≠ 8; omega)
          (by change 20 + 2 * k ≠ 9; omega) (by change 20 + 2 * k ≠ 10; omega)
          (by change 20 + 2 * k ≠ 17 + 2 * k; omega) (by change 20 + 2 * k ≠ 14 + 2 * k; omega)
          (by change 20 + 2 * k ≠ 11 + 2 * k; omega)]
        exact hrAddrS)
      htpOutS htpStkS htpSlS
  exact ⟨4 + s0 + 1 + s1 + 3 + s2 + 3 + s3 + 5, hd3, rgF, by omega, hHd3, hOpVal, hInvF,
    (((((((hstA0.trans hst0).trans hstM0).trans hst1).trans hstM1).trans hst2).trans hstM2).trans
      hst3).trans hstM3⟩

/-- 16-way dispatch simulation: jumps from `base + 87` to `optTargetPC base op` in `≤ 80` steps. -/
theorem optDisp_sim {M : RationalBSSMachine} {base k n outLen idx addr : ℕ}
    {out : List Bool} {dom : ℕ → Prop} {slots : ℕ → Option ℝ} {stk : List (Option ℝ)} {op : OptOp}
    (hDispBlk : CodeBlockAt M (base + 87) (emitOptDispBlock base k))
    {cF : BSSConfig} (hpcF : cF.pc = base + 87)
    (hOp : cF.regs (bcROp k) = (op.code : ℝ))
    (hInvF : OptInv k n outLen out idx addr dom slots stk cF) :
    ∃ (sD : ℕ) (rgD : ℕ → ℝ),
      sD ≤ 80 ∧
      OptInv k n outLen out idx addr dom slots stk
        { cF with pc := optTargetPC base op, regs := rgD } ∧
      BSSSteps M.toReal ∅ sD cF { cF with pc := optTargetPC base op, regs := rgD } := by
  have hOpNe : bcROp k ≠ simRTmp := by change 14 + 2 * k ≠ 9; omega
  have hZeroNe : simRZero ≠ simRTmp := by decide
  have hPresInv : ∀ (pc' : ℕ) (rg : ℕ → ℝ), (∀ r, r ≠ simRTmp → rg r = cF.regs r) →
      OptInv k n outLen out idx addr dom slots stk { cF with pc := pc', regs := rg } := by
    intro pc' rg hpres
    exact optInv_update hInvF
      (hpres _ (by decide)) (hpres _ (by decide))
      (by rw [hpres _ (by decide)]; exact hInvF.2.2.2.1)
      (hpres _ (by decide)) (hpres _ (by decide))
      (by rw [hpres _ (by change 11 + 2 * k ≠ 9; omega)]; exact hInvF.2.2.2.2.2.2.1)
      (by rw [hpres _ (by change 12 + 2 * k ≠ 9; omega)]; exact hInvF.2.2.2.2.2.2.2.1)
      (by rw [hpres _ (by change 20 + 2 * k ≠ 9; omega)]; exact hInvF.2.2.2.2.2.2.2.2.1)
      hInvF.2.2.2.2.2.2.2.2.2.1 hInvF.2.2.2.2.2.2.2.2.2.2.1 hInvF.2.2.2.2.2.2.2.2.2.2.2
  have hStep : ∀ (m tgt : ℕ) (hm : m < 16) (rg : ℕ → ℝ) (hpres : ∀ r, r ≠ simRTmp →
    rg r = cF.regs r)
      (hBlk : CodeBlockAt M (base + 87 + 5 * m)
        (emitEqTest (base + 87 + 5 * m) (bcROp k) simRZero simRTmp (m : ℚ) tgt
          (if m = 15 then base + 167 else base + 87 + 5 * (m + 1)))),
      (op.code = m → ∃ s rg', s ≤ 5 ∧ (∀ r, r ≠ simRTmp → rg' r = cF.regs r) ∧
        BSSSteps M.toReal ∅ s { cF with pc := base + 87 + 5 * m, regs := rg }
          { cF with pc := tgt, regs := rg' }) ∧
      (op.code ≠ m → ∃ s rg', s ≤ 5 ∧ (∀ r, r ≠ simRTmp → rg' r = cF.regs r) ∧
        BSSSteps M.toReal ∅ s { cF with pc := base + 87 + 5 * m, regs := rg }
          { cF with pc := if m = 15 then base + 167 else base + 87 + 5 * (m + 1), regs :=
            rg' }) := by
    intro m tgt _ rg hpres hBlk
    obtain ⟨s, rg', hs, hpr, hst⟩ := emitEqTest_spec (A := ∅) hBlk hOpNe hZeroNe
      { cF with pc := base + 87 + 5 * m, regs := rg } hInvF.1 rfl
      (by dsimp only; rw [hpres _ (by decide)]; exact hInvF.2.1)
    have hVal : rg (bcROp k) = (op.code : ℝ) := (hpres _ hOpNe).trans hOp
    refine ⟨fun heq => ?_, fun hne => ?_⟩
    · have hEqR : rg (bcROp k) = ((m : ℚ) : ℝ) := by rw [hVal, heq]; simp
      simp only [hEqR, ↓reduceIte] at hst
      exact ⟨s, rg', hs, fun r hr => (hpr r hr).trans (hpres r hr), hst⟩
    · have hNeR : rg (bcROp k) ≠ ((m : ℚ) : ℝ) := by
        rw [hVal]; intro h; exact hne (Nat.cast_injective (R := ℝ) (by simpa using h))
      simp only [hNeR, ↓reduceIte] at hst
      exact ⟨s, rg', hs, fun r hr => (hpr r hr).trans (hpres r hr), hst⟩
  obtain ⟨hE0, hE1, hE2, hE3, hE4, hE5, hE6, hE7, hE8, hE9, hE10, hE11, hE12, hE13, hE14, hE15⟩ :=
    hDispBlk.emitOptDispBlock_parts
  have hReach0 : ∃ s rg, s ≤ 5 * 0 ∧ (∀ r, r ≠ simRTmp → rg r = cF.regs r) ∧
      BSSSteps M.toReal ∅ s cF { cF with pc := base + 87 + 5 * 0, regs := rg } :=
    ⟨0, cF.regs, le_rfl, fun _ _ => rfl, by
      have hpc0 : base + 87 + 5 * 0 = cF.pc := by omega
      rw [hpc0]; exact BSSSteps.refl _ _ _⟩
  have hAdv (m tgt : ℕ) (hm : m < 16)
      (hBlk : CodeBlockAt M (base + 87 + 5 * m)
        (emitEqTest (base + 87 + 5 * m) (bcROp k) simRZero simRTmp (m : ℚ) tgt
          (if m = 15 then base + 167 else base + 87 + 5 * (m + 1))))
      (hReach : ∃ s rg, s ≤ 5 * m ∧ (∀ r, r ≠ simRTmp → rg r = cF.regs r) ∧
        BSSSteps M.toReal ∅ s cF { cF with pc := base + 87 + 5 * m, regs := rg }) :
      (op.code = m → ∃ sD rgD, sD ≤ 80 ∧
        OptInv k n outLen out idx addr dom slots stk { cF with pc := tgt, regs := rgD } ∧
        BSSSteps M.toReal ∅ sD cF { cF with pc := tgt, regs := rgD }) ∧
      (op.code ≠ m → ∃ s rg, s ≤ 5 * (m + 1) ∧ (∀ r, r ≠ simRTmp → rg r = cF.regs r) ∧
        BSSSteps M.toReal ∅ s cF
          { cF with pc := if m = 15 then base + 167 else base + 87 + 5 * (m + 1), regs :=
            rg }) := by
    obtain ⟨s, rg, hs, hpr, hst⟩ := hReach
    have hRes := hStep m tgt hm rg hpr hBlk
    exact ⟨fun heq => by
        obtain ⟨s', rg', hs', hpr', hst'⟩ := hRes.1 heq
        exact ⟨s + s', rg', by omega, hPresInv tgt rg' hpr', hst.trans hst'⟩,
      fun hne => by
        obtain ⟨s', rg', hs', hpr', hst'⟩ := hRes.2 hne
        exact ⟨s + s', rg', by omega, hpr', hst.trans hst'⟩⟩
  by_cases h0 : op.code = 0
  · rw [show optTargetPC base op = base + 168 by cases op <;> simp at h0; rfl]
    exact (hAdv 0 _ (by omega) hE0 hReach0).1 h0
  have hReach1 := (hAdv 0 _ (by omega) hE0 hReach0).2 h0
  by_cases h1 : op.code = 1
  · rw [show optTargetPC base op = base + 224 by cases op <;> simp at h1; rfl]
    exact (hAdv 1 _ (by omega) hE1 hReach1).1 h1
  have hReach2 := (hAdv 1 _ (by omega) hE1 hReach1).2 h1
  by_cases h2 : op.code = 2
  · rw [show optTargetPC base op = base + 267 by cases op <;> simp at h2; rfl]
    exact (hAdv 2 _ (by omega) hE2 hReach2).1 h2
  have hReach3 := (hAdv 2 _ (by omega) hE2 hReach2).2 h2
  by_cases h3 : op.code = 3
  · rw [show optTargetPC base op = base + 354 by cases op <;> simp at h3; rfl]
    exact (hAdv 3 _ (by omega) hE3 hReach3).1 h3
  have hReach4 := (hAdv 3 _ (by omega) hE3 hReach3).2 h3
  by_cases h4 : op.code = 4
  · rw [show optTargetPC base op = base + 442 by cases op <;> simp at h4; rfl]
    exact (hAdv 4 _ (by omega) hE4 hReach4).1 h4
  have hReach5 := (hAdv 4 _ (by omega) hE4 hReach4).2 h4
  by_cases h5 : op.code = 5
  · rw [show optTargetPC base op = base + 529 by cases op <;> simp at h5; rfl]
    exact (hAdv 5 _ (by omega) hE5 hReach5).1 h5
  have hReach6 := (hAdv 5 _ (by omega) hE5 hReach5).2 h5
  by_cases h6 : op.code = 6
  · rw [show optTargetPC base op = base + 661 by cases op <;> simp at h6; rfl]
    exact (hAdv 6 _ (by omega) hE6 hReach6).1 h6
  have hReach7 := (hAdv 6 _ (by omega) hE6 hReach6).2 h6
  by_cases h7 : op.code = 7
  · rw [show optTargetPC base op = base + 813 by cases op <;> simp at h7; rfl]
    exact (hAdv 7 _ (by omega) hE7 hReach7).1 h7
  have hReach8 := (hAdv 7 _ (by omega) hE7 hReach7).2 h7
  by_cases h8 : op.code = 8
  · rw [show optTargetPC base op = base + 971 by cases op <;> simp at h8; rfl]
    exact (hAdv 8 _ (by omega) hE8 hReach8).1 h8
  have hReach9 := (hAdv 8 _ (by omega) hE8 hReach8).2 h8
  by_cases h9 : op.code = 9
  · rw [show optTargetPC base op = base + 1061 by cases op <;> simp at h9; rfl]
    exact (hAdv 9 _ (by omega) hE9 hReach9).1 h9
  have hReach10 := (hAdv 9 _ (by omega) hE9 hReach9).2 h9
  by_cases h10 : op.code = 10
  · rw [show optTargetPC base op = base + 1196 by cases op <;> simp at h10; rfl]
    exact (hAdv 10 _ (by omega) hE10 hReach10).1 h10
  have hReach11 := (hAdv 10 _ (by omega) hE10 hReach10).2 h10
  by_cases h11 : op.code = 11
  · rw [show optTargetPC base op = base + 1331 by cases op <;> simp at h11; rfl]
    exact (hAdv 11 _ (by omega) hE11 hReach11).1 h11
  have hReach12 := (hAdv 11 _ (by omega) hE11 hReach11).2 h11
  by_cases h12 : op.code = 12
  · rw [show optTargetPC base op = base + 1332 by cases op <;> simp at h12; rfl]
    exact (hAdv 12 _ (by omega) hE12 hReach12).1 h12
  have hReach13 := (hAdv 12 _ (by omega) hE12 hReach12).2 h12
  by_cases h13 : op.code = 13
  · rw [show optTargetPC base op = base + 1333 by cases op <;> simp at h13; rfl]
    exact (hAdv 13 _ (by omega) hE13 hReach13).1 h13
  have hReach14 := (hAdv 13 _ (by omega) hE13 hReach13).2 h13
  by_cases h14 : op.code = 14
  · rw [show optTargetPC base op = base + 1335 by cases op <;> simp at h14; rfl]
    exact (hAdv 14 _ (by omega) hE14 hReach14).1 h14
  have hReach15 := (hAdv 14 _ (by omega) hE14 hReach14).2 h14
  have h15 : op.code = 15 := by
    cases op <;> simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
  rw [show optTargetPC base op = base + 1420 by cases op <;> simp at h15; rfl]
  exact (hAdv 15 _ (by omega) hE15 hReach15).1 h15

/-! ### Stack push, unary, and binary block simulations -/

/-- Simulation of `emitOptPush`: pushes `x` represented by `(c.regs fReg, c.regs vReg)` onto
`stk` in `≤ 24 * H + 33` steps and jumps to `fetchPC`. -/
theorem optPush_sim {M : RationalBSSMachine}
    {base k n outLen idx addr H fReg vReg fetchPC : ℕ}
    {out : List Bool} {dom : ℕ → Prop} {slots : ℕ → Option ℝ} {stk : List (Option ℝ)}
    {x : Option ℝ}
    (hBlk : CodeBlockAt M base (emitOptPush base k fReg vReg fetchPC))
    (hfDisj : fReg ≠ simRHead ∧ fReg ≠ simRTgt ∧ fReg ≠ simRTmp ∧ fReg ≠ bcRTmpIdx k)
    (hvDisj : vReg ≠ simRHead ∧ vReg ≠ simRTgt ∧ vReg ≠ simRTmp ∧ vReg ≠ bcRTmpIdx k)
    {c : BSSConfig} (hpc : c.pc = base) (hHd : c.head ≤ H)
    (hCell0 : quadCell n k outLen stk.length 0 ≤ H)
    (hCell1 : quadCell n k outLen stk.length 1 ≤ H)
    (hRepr : optRepr x (c.regs fReg) (c.regs vReg))
    (hInv : OptInv k n outLen out idx addr dom slots stk c) :
    ∃ (steps : ℕ) (c' : BSSConfig),
      steps ≤ 24 * H + 36 ∧ c'.pc = fetchPC ∧ c'.head ≤ H ∧
      OptInv k n outLen out idx addr dom slots (x :: stk) c' ∧
      BSSSteps M.toReal ∅ steps c c' := by
  obtain ⟨hh, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrAddr, htpOut, htpStk, htpSl⟩ := hInv
  have hS0 := ((hBlk.append_left).append_left).append_left
  have hSt0 : M.toReal.code[base + 20]? = some (.store fReg (base + 21)) := by
    have := ((hBlk.append_left).append_left).append_right.at_offset (j := 0) (by simp)
    simpa [emitSeekQuad_length] using this
  have hS1 : CodeBlockAt M (base + 21) (emitSeekQuad (base + 21) k (bcRSp k) 0 1) := by
    simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
      (hBlk.append_left).append_right
  have hSt1 : M.toReal.code[base + 41]? = some (.store vReg (base + 42)) := by
    have := hBlk.append_right.at_offset (j := 0) (by simp)
    simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
  have hInc : M.toReal.code[base + 42]? = some (.add (bcRSp k) (bcRSp k) simROne fetchPC) := by
    have := hBlk.append_right.at_offset (j := 1) (by simp)
    simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
  obtain ⟨s0, rg0, hs0, hrH0, hPres0, hst0⟩ :=
    emitSeekQuad_sim hS0 (by change 12 + 2 * k ≠ 9; omega)
      (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
      (Nat.zero_le _) c hh hpc hr1 hrH hrL hrOut hrSp hHd (by simpa using hCell0)
  let tp1 := Function.update c.tape (quadCell n k outLen stk.length 0) (c.regs fReg)
  let c1 : BSSConfig :=
    { c with pc := base + 21, head := quadCell n k outLen stk.length 0, regs := rg0, tape := tp1 }
  have hst1 : BSSSteps M.toReal ∅ 1
      { c with pc := base + 20, head := quadCell n k outLen stk.length 0, regs := rg0 } c1 := by
    refine BSSSteps.one_of_step ?_
    rw [BSSMachine.step_store (by exact hh) hSt0]
    simp [hPres0 fReg hfDisj.1 hfDisj.2.1 hfDisj.2.2.1 hfDisj.2.2.2, c1, tp1]
  obtain ⟨s2, rg2, hs2, hrH2, hPres2, hst2⟩ :=
    emitSeekQuad_sim hS1 (by change 12 + 2 * k ≠ 9; omega)
      (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
      (Nat.zero_le _) c1 hh rfl
      (by dsimp only [c1]; rw [hPres0 _ (by decide) (by decide) (by decide)
        (by change 1 ≠ 17 + 2 * k; omega)]; exact hr1)
      (by simpa [c1] using hrH0)
      (by dsimp only [c1]; rw [hPres0 _ (by decide) (by decide) (by decide)
        (by change 3 ≠ 17 + 2 * k; omega)]; exact hrL)
      (by dsimp only [c1]; rw [hPres0 _ (by decide) (by decide) (by decide)
        (by change 5 ≠ 17 + 2 * k; omega)]; exact hrOut)
      (by dsimp only [c1]; rw [hPres0 _ (by change 12 + 2 * k ≠ 2; omega)
        (by change 12 + 2 * k ≠ 8; omega) (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)]; exact hrSp)
      hCell0 (by simpa using hCell1)
  have hPres02 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
      rg2 r = c.regs r := fun r h1 h2 h3 h4 => (hPres2 r h1 h2 h3 h4).trans (hPres0 r h1 h2 h3 h4)
  let tp2 := Function.update tp1 (quadCell n k outLen stk.length 1) (c.regs vReg)
  let rg3 := Function.update rg2 (bcRSp k) ((stk.length : ℝ) + 1)
  let c3 : BSSConfig :=
    { c with pc := fetchPC, head := quadCell n k outLen stk.length 1, regs := rg3, tape := tp2 }
  have hst3 : BSSSteps M.toReal ∅ 2
      { c1 with pc := base + 41, head := quadCell n k outLen stk.length 1, regs := rg2 } c3 := by
    let cMid : BSSConfig :=
      { c with pc := base + 42, head := quadCell n k outLen stk.length 1, regs := rg2, tape := tp2 }
    have st0 : M.toReal.step ∅
        { c1 with pc := base + 41, head := quadCell n k outLen stk.length 1, regs := rg2 } =
        cMid := by
      rw [BSSMachine.step_store (by exact hh) hSt1]
      simp [c1, cMid, hPres02 vReg hvDisj.1 hvDisj.2.1 hvDisj.2.2.1 hvDisj.2.2.2, tp2]
    have st1 : M.toReal.step ∅ cMid = c3 := by
      have hsp2 : rg2 (bcRSp k) = (stk.length : ℝ) :=
        (hPres02 _ (by change 12 + 2 * k ≠ 2; omega) (by change 12 + 2 * k ≠ 8; omega)
          (by change 12 + 2 * k ≠ 9; omega) (by change 12 + 2 * k ≠ 17 + 2 * k; omega)).trans hrSp
      have h12 : rg2 simROne = 1 :=
        (hPres02 _ (by decide) (by decide) (by decide)
          (by change 1 ≠ 17 + 2 * k; omega)).trans hr1
      rw [BSSMachine.step_add (by exact hh) hInc]; simp [cMid, hsp2, h12, c3, rg3]
    exact BSSSteps.cons_step st0 (BSSSteps.one_of_step st1)
  have hInv3 : OptInv k n outLen out idx addr dom slots (x :: stk) c3 :=
    optInv_update ⟨hh, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrAddr, htpOut, htpStk, htpSl⟩
      (by dsimp only [c3, rg3]; rw [Function.update_of_ne (by change 0 ≠ 12 + 2 * k; omega)]
          exact hPres02 _ (by decide) (by decide) (by decide) (by change 0 ≠ 17 + 2 * k; omega))
      (by dsimp only [c3, rg3]; rw [Function.update_of_ne (by change 1 ≠ 12 + 2 * k; omega)]
          exact hPres02 _ (by decide) (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega))
      (by dsimp only [c3, rg3]; rw [Function.update_of_ne (by change 2 ≠ 12 + 2 * k; omega)]
          simpa using hrH2)
      (by dsimp only [c3, rg3]; rw [Function.update_of_ne (by change 3 ≠ 12 + 2 * k; omega)]
          exact hPres02 _ (by decide) (by decide) (by decide) (by change 3 ≠ 17 + 2 * k; omega))
      (by dsimp only [c3, rg3]; rw [Function.update_of_ne (by change 5 ≠ 12 + 2 * k; omega)]
          exact hPres02 _ (by decide) (by decide) (by decide)
            (by change 5 ≠ 17 + 2 * k; omega))
      (by dsimp only [c3, rg3]
          rw [Function.update_of_ne (by change 11 + 2 * k ≠ 12 + 2 * k; omega),
            hPres02 _ (by change 11 + 2 * k ≠ 2; omega) (by change 11 + 2 * k ≠ 8; omega)
              (by change 11 + 2 * k ≠ 9; omega) (by change 11 + 2 * k ≠ 17 + 2 * k; omega)]
          exact hrIdx)
      (by simp [rg3])
      (by dsimp only [c3, rg3]
          rw [Function.update_of_ne (by change 20 + 2 * k ≠ 12 + 2 * k; omega),
            hPres02 _ (by change 20 + 2 * k ≠ 2; omega) (by change 20 + 2 * k ≠ 8; omega)
              (by change 20 + 2 * k ≠ 9; omega) (by change 20 + 2 * k ≠ 17 + 2 * k; omega)]
          exact hrAddr)
      (tpOut_update_quadCell (tpOut_update_quadCell htpOut))
      (tpStk_optWrite hRepr htpStk)
      (tpSlots_update_stk (by omega) (tpSlots_update_stk (by omega) htpSl))
  refine ⟨s0 + 1 + s2 + 2, c3, by omega, rfl, hCell1, hInv3, ?_⟩
  have h0' : BSSSteps M.toReal ∅ (s0 + 1 + s2) c
      { c1 with pc := base + 41, head := quadCell n k outLen stk.length 1, regs := rg2 } := by
    simpa [c1] using (hst0.trans hst1).trans hst2
  exact h0'.trans hst3

private theorem optReg_pres {k : ℕ} {f g : ℕ → ℝ}
    (h : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
      r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → f r = g r) :
    f simRZero = g simRZero ∧ f simROne = g simROne ∧ f simRLen = g simRLen ∧
    f simROutLen = g simROutLen ∧ f (bcRIdx k) = g (bcRIdx k) ∧
    f (bcRSp k) = g (bcRSp k) ∧ f (optRAddr k) = g (optRAddr k) := by
  have h1 (a : ℕ) (ha : a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 11 + 2 * k ∨ a = 12 + 2 * k ∨
      a = 20 + 2 * k) : f a = g a := by
    have hd : a ≠ simRHead ∧ a ≠ simRTgt ∧ a ≠ simRTmp ∧ a ≠ bcRTmpIdx k ∧
        a ≠ optRFB k ∧ a ≠ bcRB k ∧ a ≠ optRFA k ∧ a ≠ bcRA k := by
      change a ≠ 2 ∧ a ≠ 8 ∧ a ≠ 9 ∧ a ≠ 17 + 2 * k ∧
        a ≠ 19 + 2 * k ∧ a ≠ 16 + 2 * k ∧ a ≠ 18 + 2 * k ∧ a ≠ 15 + 2 * k
      omega
    exact h a hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1
      hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2
  exact ⟨h1 simRZero (Or.inl rfl), h1 simROne (Or.inr (Or.inl rfl)),
    h1 simRLen (Or.inr (Or.inr (Or.inl rfl))),
    h1 simROutLen (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    h1 (bcRIdx k) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    h1 (bcRSp k) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    h1 (optRAddr k) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩

/-- Generic simulation of `emitOptUnary`. -/
theorem optUnary_sim {M : RationalBSSMachine}
    {base k n outLen idx addr H fetchPC rejectPC B : ℕ}
    {out : List Bool} {dom : ℕ → Prop} {slots : ℕ → Option ℝ} {stk : List (Option ℝ)}
    {body : List (BSSInstr ℚ)} {g : Option ℝ → Option ℝ}
    (hBlk : CodeBlockAt M base (emitOptUnary base k fetchPC rejectPC body))
    (hRejectAt : M.toReal.code[rejectPC]? = some .reject)
    {c : BSSConfig} (hpc : c.pc = base) (hHd : c.head ≤ H)
    (hInv : OptInv k n outLen out idx addr dom slots stk c)
    (hCell : ∀ x s, stk = x :: s →
      quadCell n k outLen s.length 0 ≤ H ∧ quadCell n k outLen s.length 1 ≤ H)
    (hBody : ∀ (cB : BSSConfig) (x : Option ℝ),
      cB.halted = none → cB.pc = base + 44 →
      cB.regs simRZero = 0 → cB.regs simROne = 1 →
      optRepr x (cB.regs (optRFA k)) (cB.regs (bcRA k)) →
      ∃ sB rgB, sB ≤ B ∧
        optRepr (g x) (rgB (optRFA k)) (rgB (bcRA k)) ∧
        (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rgB r = cB.regs r) ∧
        BSSSteps M.toReal ∅ sB cB { cB with pc := base + 44 + body.length, regs := rgB }) :
    match stk with
    | [] => ∃ c', c'.halted = some false ∧ BSSSteps M.toReal ∅ 3 c c'
    | x :: s =>
      ∃ (steps : ℕ) (c' : BSSConfig),
        steps ≤ 48 * H + 72 + B ∧ c'.pc = fetchPC ∧ c'.head ≤ H ∧
        OptInv k n outLen out idx addr dom slots (g x :: s) c' ∧
        BSSSteps M.toReal ∅ steps c c' := by
  obtain ⟨hh, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrAddr, htpOut, htpStk, htpSl⟩ := hInv
  set L := body.length
  have hPre := ((((((((hBlk.append_left).append_left).append_left).append_left).append_left
    ).append_left).append_left).append_left).append_left
  have h0 := hPre.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
  have h1 := hPre.at_offset (j := 1) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_sub,
    BSSInstr.map_branchGe] at h0 h1
  cases stk with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero] at hrSp
    let r1 := Function.update c.regs simRTmp (-1 : ℝ)
    let cR : BSSConfig := { c with pc := rejectPC, regs := r1 }
    refine ⟨{ cR with halted := some false }, rfl, ?_⟩
    have s0 : M.toReal.step ∅ c = { c with pc := base + 1, regs := r1 } := by
      rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact h0)]; simp [hrSp, hr1, r1]
    have s1 : M.toReal.step ∅ { c with pc := base + 1, regs := r1 } = cR := by
      rw [BSSMachine.step_branchGe (by exact hh) h1]; simp [r1, cR]
    have s2 : M.toReal.step ∅ cR = { cR with halted := some false } :=
      BSSMachine.step_reject (by exact hh) hRejectAt
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  | cons x s =>
    obtain ⟨hC0, hC1⟩ := hCell x s rfl
    let r1 := Function.update c.regs simRTmp (((s.length + 1 : ℕ) : ℝ) - 1)
    let c2 : BSSConfig := { c with pc := base + 2, regs := r1 }
    have hstPre : BSSSteps M.toReal ∅ 2 c c2 := by
      have s0 : M.toReal.step ∅ c = { c with pc := base + 1, regs := r1 } := by
        rw [BSSMachine.step_sub (by exact hh) (by rw [hpc]; exact h0)]; simp [hrSp, hr1, r1]
      have s1 : M.toReal.step ∅ { c with pc := base + 1, regs := r1 } = c2 := by
        rw [BSSMachine.step_branchGe (by exact hh) h1]; simp [r1, c2]
      exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
    have hSk0 : CodeBlockAt M (base + 2) (emitSeekQuad (base + 2) k (bcRSp k) 1 0) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        ((((((((hBlk.append_left).append_left).append_left).append_left).append_left
          ).append_left).append_left).append_left).append_right
    have hLd0 : M.toReal.code[base + 22]? = some (.load (optRFA k) (base + 23)) := by
      have := (((((((hBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_right.at_offset (j := 0) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hSk1 : CodeBlockAt M (base + 23) (emitSeekQuad (base + 23) k (bcRSp k) 1 1) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        ((((((hBlk.append_left).append_left).append_left).append_left).append_left
          ).append_left).append_right
    have hLd1 : M.toReal.code[base + 43]? = some (.load (bcRA k) (base + 44)) := by
      have := (((((hBlk.append_left).append_left).append_left).append_left).append_left
        ).append_right.at_offset (j := 0) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hSk2 : CodeBlockAt M (base + 44 + L) (emitSeekQuad (base + 44 + L) k (bcRSp k) 1 0) := by
      have h := (((hBlk.append_left).append_left).append_left).append_right
      simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length] at h
      convert h using 1; dsimp only [L]; omega
    have hSt0 : M.toReal.code[base + 64 + L]? = some (.store (optRFA k) (base + 65 + L)) := by
      have h := ((hBlk.append_left).append_left).append_right.at_offset (j := 0) (by simp)
      simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length,
        List.getElem_cons_zero, BSSInstr.map_store] at h
      convert h using 2; dsimp only [L]; omega
    have hSk3 : CodeBlockAt M (base + 65 + L) (emitSeekQuad (base + 65 + L) k (bcRSp k) 1 1) := by
      have h := (hBlk.append_left).append_right
      simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length] at h
      convert h using 1; dsimp only [L]; omega
    have hSt1 : M.toReal.code[base + 85 + L]? = some (.store (bcRA k) fetchPC) := by
      have h := hBlk.append_right.at_offset (j := 0) (by simp)
      simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length,
        List.getElem_cons_zero, BSSInstr.map_store] at h
      convert h using 2; dsimp only [L]; omega
    obtain ⟨sSk0, rg0, hsSk0, hrH0, hPres0, hstSk0⟩ :=
      emitSeekQuad_sim hSk0 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 1 ≤ (x :: s).length) c2 hh rfl
        (by dsimp only [c2, r1]; rw [Function.update_of_ne (by decide)]; exact hr1)
        (by dsimp only [c2, r1]; rw [Function.update_of_ne (by decide)]; exact hrH)
        (by dsimp only [c2, r1]; rw [Function.update_of_ne (by decide)]; exact hrL)
        (by dsimp only [c2, r1]; rw [Function.update_of_ne (by decide)]; exact hrOut)
        (by dsimp only [c2, r1]; rw [Function.update_of_ne (by change 12 + 2 * k ≠ 9; omega)]
            exact hrSp)
        hHd (by simpa using hC0)
    let f0 := c.tape (quadCell n k outLen s.length 0)
    let v0 := c.tape (quadCell n k outLen s.length 1)
    have hRepr0 : optRepr x f0 v0 := by
      have h := htpStk s.length (by simp); simpa [f0, v0] using h
    let rg0L := Function.update rg0 (optRFA k) f0
    let c3 : BSSConfig :=
      { c with pc := base + 23, head := quadCell n k outLen s.length 0, regs := rg0L }
    have hstLd0 : BSSSteps M.toReal ∅ 1
        { c with pc := base + 22, head := quadCell n k outLen s.length 0, regs := rg0 } c3 :=
      BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLd0)
    have hPres0L : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rg0L r = c.regs r := by
      intro r h1 h2 h3 h4 _ _ h5 _
      dsimp only [rg0L]
      rw [Function.update_of_ne h5, hPres0 r h1 h2 h3 h4]; simp [c2, r1, Function.update_of_ne h3]
    obtain ⟨_, h01, h0L, h0O, _, h0S, _⟩ := optReg_pres hPres0L
    obtain ⟨sSk1, rg1, hsSk1, hrH1, hPres1, hstSk1⟩ :=
      emitSeekQuad_sim hSk1 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 1 ≤ (x :: s).length) c3 hh rfl
        (by dsimp only [c3]; rw [h01]; exact hr1)
        (by dsimp only [c3, rg0L]; rw [Function.update_of_ne (by change 2 ≠ 18 + 2 * k; omega)]
            simpa using hrH0)
        (by dsimp only [c3]; rw [h0L]; exact hrL)
        (by dsimp only [c3]; rw [h0O]; exact hrOut)
        (by dsimp only [c3]; rw [h0S]; exact hrSp)
        hC0 (by simpa using hC1)
    let rg1L := Function.update rg1 (bcRA k) v0
    let cB : BSSConfig :=
      { c with pc := base + 44, head := quadCell n k outLen s.length 1, regs := rg1L }
    have hstLd1 : BSSSteps M.toReal ∅ 1
        { c with pc := base + 43, head := quadCell n k outLen s.length 1, regs := rg1 } cB :=
      BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLd1)
    have hPres1L : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rg1L r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8
      dsimp only [rg1L]
      rw [Function.update_of_ne h8, hPres1 r h1 h2 h3 h4]
      exact hPres0L r h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨h10, h11, _, _, _, _, _⟩ := optReg_pres hPres1L
    have hReprB : optRepr x (cB.regs (optRFA k)) (cB.regs (bcRA k)) := by
      have hfa : rg1L (optRFA k) = f0 := by
        dsimp only [rg1L]
        rw [Function.update_of_ne (by change 18 + 2 * k ≠ 15 + 2 * k; omega),
          hPres1 _ (by change 18 + 2 * k ≠ 2; omega) (by change 18 + 2 * k ≠ 8; omega)
            (by change 18 + 2 * k ≠ 9; omega) (by change 18 + 2 * k ≠ 17 + 2 * k; omega)]
        simp [c3, rg0L]
      have hva : rg1L (bcRA k) = v0 := by simp [rg1L]
      simpa [cB, hfa, hva] using hRepr0
    obtain ⟨sB, rgB, hsB, hReprOut, hPresB, hstB⟩ :=
      hBody cB x hh rfl (by dsimp only [cB]; rw [h10]; exact hr0)
        (by dsimp only [cB]; rw [h11]; exact hr1) hReprB
    let cAfterB : BSSConfig := { cB with pc := base + 44 + L, regs := rgB }
    have hPresAfterB : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rgB r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8
      rw [hPresB r h3 h7 h8]; exact hPres1L r h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨_, hB1, hBL, hBO, _, hBS, _⟩ := optReg_pres hPresAfterB
    obtain ⟨sSk2, rg2, hsSk2, hrH2, hPres2, hstSk2⟩ :=
      emitSeekQuad_sim hSk2 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 1 ≤ (x :: s).length) cAfterB hh rfl
        (by dsimp only [cAfterB]; rw [hB1]; exact hr1)
        (by dsimp only [cAfterB]; rw [hPresB _ (by decide) (by change 2 ≠ 18 + 2 * k; omega)
          (by change 2 ≠ 15 + 2 * k; omega)]
            dsimp only [cB, rg1L]; rw [Function.update_of_ne (by change 2 ≠ 15 + 2 * k; omega)]
            simpa using hrH1)
        (by dsimp only [cAfterB]; rw [hBL]; exact hrL)
        (by dsimp only [cAfterB]; rw [hBO]; exact hrOut)
        (by dsimp only [cAfterB]; rw [hBS]; exact hrSp)
        hC1 (by simpa using hC0)
    have hPres2C : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rg2 r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8
      rw [hPres2 r h1 h2 h3 h4]; exact hPresAfterB r h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨_, h21, h2L, h2O, _, h2S, _⟩ := optReg_pres hPres2C
    let tp1 := Function.update c.tape (quadCell n k outLen s.length 0) (rgB (optRFA k))
    let c4 : BSSConfig :=
      { c with
        pc := base + 65 + L, head := quadCell n k outLen s.length 0, regs := rg2, tape := tp1 }
    have hstSt0 : BSSSteps M.toReal ∅ 1
        { c with pc := base + 64 + L, head := quadCell n k outLen s.length 0, regs := rg2 } c4 := by
      have hfa : rg2 (optRFA k) = rgB (optRFA k) :=
        hPres2 _ (by change 18 + 2 * k ≠ 2; omega) (by change 18 + 2 * k ≠ 8; omega)
          (by change 18 + 2 * k ≠ 9; omega) (by change 18 + 2 * k ≠ 17 + 2 * k; omega)
      refine BSSSteps.one_of_step ?_
      rw [BSSMachine.step_store (by exact hh) hSt0]; simp [hfa, c4, tp1]
    obtain ⟨sSk3, rg3, hsSk3, hrH3, hPres3, hstSk3⟩ :=
      emitSeekQuad_sim hSk3 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 1 ≤ (x :: s).length) c4 hh rfl
        (by dsimp only [c4]; rw [h21]; exact hr1)
        (by simpa [c4] using hrH2)
        (by dsimp only [c4]; rw [h2L]; exact hrL)
        (by dsimp only [c4]; rw [h2O]; exact hrOut)
        (by dsimp only [c4]; rw [h2S]; exact hrSp)
        hC0 (by simpa using hC1)
    let tp2 := Function.update tp1 (quadCell n k outLen s.length 1) (rgB (bcRA k))
    let cF : BSSConfig :=
      { c with pc := fetchPC, head := quadCell n k outLen s.length 1, regs := rg3, tape := tp2 }
    have hstSt1 : BSSSteps M.toReal ∅ 1
        { c4 with
          pc := base + 85 + L, head := quadCell n k outLen s.length 1, regs := rg3 } cF := by
      have hva : rg3 (bcRA k) = rgB (bcRA k) :=
        (hPres3 _ (by change 15 + 2 * k ≠ 2; omega) (by change 15 + 2 * k ≠ 8; omega)
          (by change 15 + 2 * k ≠ 9; omega) (by change 15 + 2 * k ≠ 17 + 2 * k; omega)).trans
          (hPres2 _ (by change 15 + 2 * k ≠ 2; omega) (by change 15 + 2 * k ≠ 8; omega)
            (by change 15 + 2 * k ≠ 9; omega) (by change 15 + 2 * k ≠ 17 + 2 * k; omega))
      refine BSSSteps.one_of_step ?_
      rw [BSSMachine.step_store (by exact hh) hSt1]; simp [c4, hva, cF, tp2]
    have hPresF : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rg3 r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8
      rw [hPres3 r h1 h2 h3 h4]; exact hPres2C r h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨hF0, hF1, hFL, hFO, hFI, hFS, hFA⟩ := optReg_pres hPresF
    have htpS : ∀ j (hj : j < s.length),
        optRepr (s[s.length - 1 - j]'(by omega))
          (c.tape (quadCell n k outLen j 0)) (c.tape (quadCell n k outLen j 1)) := by
      intro j hj
      have h := htpStk j (by simp; omega)
      have hidx : (x :: s).length - 1 - j = (s.length - 1 - j) + 1 := by simp; omega
      simpa only [hidx, List.getElem_cons_succ] using h
    have hInvF : OptInv k n outLen out idx addr dom slots (g x :: s) cF :=
      optInv_update ⟨hh, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrAddr, htpOut, htpStk, htpSl⟩
        hF0 hF1 (by simpa using hrH3) hFL hFO (hFI.trans hrIdx)
        (hFS.trans (by simpa using hrSp)) (hFA.trans hrAddr)
        (tpOut_update_quadCell (tpOut_update_quadCell htpOut))
        (tpStk_optWrite hReprOut htpS)
        (tpSlots_update_stk (by omega) (tpSlots_update_stk (by omega) htpSl))
    refine ⟨2 + sSk0 + 1 + sSk1 + 1 + sB + sSk2 + 1 + sSk3 + 1, cF, by omega, rfl, hC1, hInvF, ?_⟩
    have hChain1 : BSSSteps M.toReal ∅ (2 + sSk0 + 1 + sSk1 + 1) c cB := by
      have ha : BSSSteps M.toReal ∅ (2 + sSk0) c
          { c with pc := base + 22, head := quadCell n k outLen s.length 0, regs := rg0 } := by
        simpa [c2] using hstPre.trans hstSk0
      have hb : BSSSteps M.toReal ∅ (2 + sSk0 + 1 + sSk1) c
          { c with pc := base + 43, head := quadCell n k outLen s.length 1, regs := rg1 } := by
        simpa [c3] using (ha.trans hstLd0).trans hstSk1
      exact hb.trans hstLd1
    have hChain2 : BSSSteps M.toReal ∅ (sB + sSk2 + 1 + sSk3 + 1) cB cF := by
      have ha : BSSSteps M.toReal ∅ (sB + sSk2) cB
          { c with pc := base + 64 + L, head := quadCell n k outLen s.length 0, regs := rg2 } := by
        have h := hstB.trans hstSk2
        dsimp only [cAfterB, cB] at h
        have hpc1 : base + 44 + L + 20 = base + 64 + L := by omega
        have hlen1 : (x :: s).length - 1 = s.length := by simp
        rwa [hpc1, hlen1] at h
      have hb : BSSSteps M.toReal ∅ (sB + sSk2 + 1 + sSk3) cB
          { c4 with pc := base + 85 + L, head := quadCell n k outLen s.length 1, regs := rg3 } := by
        have h := (ha.trans hstSt0).trans hstSk3
        have hpc2 : base + 65 + L + 20 = base + 85 + L := by omega
        have hlen2 : (x :: s).length - 1 = s.length := by simp
        rwa [hpc2, hlen2] at h
      exact hb.trans hstSt1
    simpa [Nat.add_assoc] using hChain1.trans hChain2

/-- Generic simulation of `emitOptBinary`. -/
theorem optBinary_sim {M : RationalBSSMachine}
    {base k n outLen idx addr H fetchPC rejectPC B : ℕ}
    {out : List Bool} {dom : ℕ → Prop} {slots : ℕ → Option ℝ} {stk : List (Option ℝ)}
    {body : List (BSSInstr ℚ)} {g : Option ℝ → Option ℝ → Option ℝ}
    (hBlk : CodeBlockAt M base (emitOptBinary base k fetchPC rejectPC body))
    (hRejectAt : M.toReal.code[rejectPC]? = some .reject)
    {c : BSSConfig} (hpc : c.pc = base) (hHd : c.head ≤ H)
    (hInv : OptInv k n outLen out idx addr dom slots stk c)
    (hCell : ∀ b a s, stk = b :: a :: s →
      quadCell n k outLen (s.length + 1) 0 ≤ H ∧ quadCell n k outLen (s.length + 1) 1 ≤ H ∧
      quadCell n k outLen s.length 0 ≤ H ∧ quadCell n k outLen s.length 1 ≤ H)
    (hBody : ∀ (cB : BSSConfig) (a b : Option ℝ),
      cB.halted = none → cB.pc = base + 87 →
      cB.regs simRZero = 0 → cB.regs simROne = 1 →
      optRepr a (cB.regs (optRFA k)) (cB.regs (bcRA k)) →
      optRepr b (cB.regs (optRFB k)) (cB.regs (bcRB k)) →
      ∃ sB rgB, sB ≤ B ∧
        optRepr (g a b) (rgB (optRFA k)) (rgB (bcRA k)) ∧
        (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rgB r = cB.regs r) ∧
        BSSSteps M.toReal ∅ sB cB { cB with pc := base + 87 + body.length, regs := rgB }) :
    match stk with
    | b :: a :: s =>
      ∃ (steps : ℕ) (c' : BSSConfig),
        steps ≤ 72 * H + 108 + B ∧ c'.pc = fetchPC ∧ c'.head ≤ H ∧
        OptInv k n outLen out idx addr dom slots (g a b :: s) c' ∧
        BSSSteps M.toReal ∅ steps c c'
    | _ => ∃ c', c'.halted = some false ∧ BSSSteps M.toReal ∅ 4 c c' := by
  obtain ⟨hh, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrAddr, htpOut, htpStk, htpSl⟩ := hInv
  set L := body.length
  have hPre := (((((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
    ).append_left).append_left).append_left).append_left).append_left).append_left).append_left
    ).append_left)
  have h0 := hPre.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
  have h1 := hPre.at_offset (j := 1) (by simp)
  have h2 := hPre.at_offset (j := 2) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const,
    BSSInstr.map_sub, BSSInstr.map_branchGe, Rat.cast_ofNat] at h0 h1 h2
  have hUnder : stk.length < 2 → ∃ c', c'.halted = some false ∧ BSSSteps M.toReal ∅ 4 c c' := by
    intro hlt
    have hnot : ¬ ((0 : ℝ) ≤ (stk.length : ℝ) - 2) := by
      have : (stk.length : ℝ) < 2 := by exact_mod_cast hlt
      linarith
    let r1 := Function.update c.regs simRTmp 2
    let r2 := Function.update r1 simRTmp ((stk.length : ℝ) - 2)
    let cR : BSSConfig := { c with pc := rejectPC, regs := r2 }
    refine ⟨{ cR with halted := some false }, rfl, ?_⟩
    have s0 : M.toReal.step ∅ c = { c with pc := base + 1, regs := r1 } :=
      BSSMachine.step_const (by exact hh) (by rw [hpc]; exact h0)
    have s1 : M.toReal.step ∅ { c with pc := base + 1, regs := r1 } =
        { c with pc := base + 2, regs := r2 } := by
      have hne : bcRSp k ≠ simRTmp := by change 12 + 2 * k ≠ 9; omega
      rw [BSSMachine.step_sub (by exact hh) h1]; simp [r1, r2, Function.update_of_ne hne, hrSp]
    have s2 : M.toReal.step ∅ { c with pc := base + 2, regs := r2 } = cR := by
      rw [BSSMachine.step_branchGe (by exact hh) h2]; simp [r2, hnot, cR]
    have s3 : M.toReal.step ∅ cR = { cR with halted := some false } :=
      BSSMachine.step_reject (by exact hh) hRejectAt
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.cons_step s2
      (BSSSteps.one_of_step s3)))
  rcases stk with _ | ⟨b, _ | ⟨a, s⟩⟩
  · exact hUnder (by simp)
  · exact hUnder (by simp)
  · obtain ⟨hCB0, hCB1, hCA0, hCA1⟩ := hCell b a s rfl
    let r1 := Function.update c.regs simRTmp 2
    let r2 := Function.update r1 simRTmp (s.length : ℝ)
    let c3 : BSSConfig := { c with pc := base + 3, regs := r2 }
    have hstPre : BSSSteps M.toReal ∅ 3 c c3 := by
      have s0 : M.toReal.step ∅ c = { c with pc := base + 1, regs := r1 } :=
        BSSMachine.step_const (by exact hh) (by rw [hpc]; exact h0)
      have s1 : M.toReal.step ∅ { c with pc := base + 1, regs := r1 } =
          { c with pc := base + 2, regs := r2 } := by
        have hne : bcRSp k ≠ simRTmp := by change 12 + 2 * k ≠ 9; omega
        have hsp : c.regs (bcRSp k) = (s.length : ℝ) + 2 := by
          simpa [add_assoc, one_add_one_eq_two] using hrSp
        rw [BSSMachine.step_sub (by exact hh) h1]; simp [r1, r2, Function.update_of_ne hne, hsp]
      have s2 : M.toReal.step ∅ { c with pc := base + 2, regs := r2 } = c3 := by
        rw [BSSMachine.step_branchGe (by exact hh) h2]; simp [r2, c3]
      exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
    -- Slice blocks
    have hSkB0 : CodeBlockAt M (base + 3) (emitSeekQuad (base + 3) k (bcRSp k) 1 0) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        ((((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
          ).append_left).append_left).append_left).append_left).append_left).append_left
          ).append_left).append_right
    have hLdB0 : M.toReal.code[base + 23]? = some (.load (optRFB k) (base + 24)) := by
      have := (((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_left).append_left).append_left).append_left
        ).append_right.at_offset (j := 0) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hSkB1 : CodeBlockAt M (base + 24) (emitSeekQuad (base + 24) k (bcRSp k) 1 1) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        ((((((((((hBlk.append_left).append_left).append_left).append_left).append_left
          ).append_left).append_left).append_left).append_left).append_left).append_right
    have hLdB1 : M.toReal.code[base + 44]? = some (.load (bcRB k) (base + 45)) := by
      have := (((((((((hBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_left).append_left).append_right.at_offset (j := 0)
        (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hSkA0 : CodeBlockAt M (base + 45) (emitSeekQuad (base + 45) k (bcRSp k) 2 0) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        ((((((((hBlk.append_left).append_left).append_left).append_left).append_left
          ).append_left).append_left).append_left).append_right
    have hLdA0 : M.toReal.code[base + 65]? = some (.load (optRFA k) (base + 66)) := by
      have := (((((((hBlk.append_left).append_left).append_left).append_left).append_left
        ).append_left).append_left).append_right.at_offset (j := 0) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hSkA1 : CodeBlockAt M (base + 66) (emitSeekQuad (base + 66) k (bcRSp k) 2 1) := by
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using
        ((((((hBlk.append_left).append_left).append_left).append_left).append_left
          ).append_left).append_right
    have hLdA1 : M.toReal.code[base + 86]? = some (.load (bcRA k) (base + 87)) := by
      have := (((((hBlk.append_left).append_left).append_left).append_left).append_left
        ).append_right.at_offset (j := 0) (by simp)
      simpa [List.length_append, emitSeekQuad_length, Nat.add_assoc] using this
    have hSkW0 : CodeBlockAt M (base + 87 + L) (emitSeekQuad (base + 87 + L) k (bcRSp k) 2 0) := by
      have h := (((hBlk.append_left).append_left).append_left).append_right
      simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length] at h
      convert h using 1; dsimp only [L]; omega
    have hStW0 : M.toReal.code[base + 107 + L]? = some (.store (optRFA k) (base + 108 + L)) := by
      have h := ((hBlk.append_left).append_left).append_right.at_offset (j := 0) (by simp)
      simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length,
        List.getElem_cons_zero, BSSInstr.map_store] at h
      convert h using 2; dsimp only [L]; omega
    have hSkW1 : CodeBlockAt M (base + 108 + L) (emitSeekQuad (base + 108 + L)
        k (bcRSp k) 2 1) := by
      have h := (hBlk.append_left).append_right
      simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length] at h
      convert h using 1; dsimp only [L]; omega
    have hStW1 : M.toReal.code[base + 128 + L]? = some (.store (bcRA k) (base + 129 + L)) := by
      have h := hBlk.append_right.at_offset (j := 0) (by simp)
      simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length,
        List.getElem_cons_zero, BSSInstr.map_store] at h
      convert h using 2; dsimp only [L]; omega
    have hDec : M.toReal.code[base + 129 + L]? =
        some (.sub (bcRSp k) (bcRSp k) simROne fetchPC) := by
      have h := hBlk.append_right.at_offset (j := 1) (by simp)
      simp only [List.length_append, List.length_cons, List.length_nil, emitSeekQuad_length,
        List.getElem_cons_succ, List.getElem_cons_zero, BSSInstr.map_sub] at h
      convert h using 2; dsimp only [L]; omega
    -- Load b = (fB, vB) and a = (fA, vA)
    let fB := c.tape (quadCell n k outLen (s.length + 1) 0)
    let vB := c.tape (quadCell n k outLen (s.length + 1) 1)
    let fA := c.tape (quadCell n k outLen s.length 0)
    let vA := c.tape (quadCell n k outLen s.length 1)
    have hReprB0 : optRepr b fB vB := by
      have h := htpStk (s.length + 1) (by simp); simpa [fB, vB] using h
    have hReprA0 : optRepr a fA vA := by
      have h := htpStk s.length (by simp)
      have hidx : (b :: a :: s).length - 1 - s.length = 1 := by simp
      simpa only [hidx, List.getElem_cons_succ, List.getElem_cons_zero, fA, vA] using h
    obtain ⟨sB0, rg0, hsB0, hrH0, hPres0, hstB0⟩ :=
      emitSeekQuad_sim hSkB0 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 1 ≤ (b :: a :: s).length) c3 hh rfl
        (by dsimp only [c3, r2, r1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hr1)
        (by dsimp only [c3, r2, r1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hrH)
        (by dsimp only [c3, r2, r1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hrL)
        (by dsimp only [c3, r2, r1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hrOut)
        (by dsimp only [c3, r2, r1]; rw [Function.update_of_ne (by change 12 + 2 * k ≠ 9; omega),
          Function.update_of_ne (by change 12 + 2 * k ≠ 9; omega)]; exact hrSp)
        hHd (by simpa using hCB0)
    let rg0L := Function.update rg0 (optRFB k) fB
    let c4 : BSSConfig :=
      { c with pc := base + 24, head := quadCell n k outLen (s.length + 1) 0, regs := rg0L }
    have hstLdB0 : BSSSteps M.toReal ∅ 1
        { c with
          pc := base + 23, head := quadCell n k outLen (s.length + 1) 0, regs := rg0 } c4 :=
      BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLdB0)
    have hPr0 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rg0L r = c.regs r := by
      intro r h1 h2 h3 h4 h5 _ _ _
      dsimp only [rg0L]
      rw [Function.update_of_ne h5, hPres0 r h1 h2 h3 h4]
      simp [c3, r2, r1, Function.update_of_ne h3]
    obtain ⟨_, h01, h0L, h0O, _, h0S, _⟩ := optReg_pres hPr0
    obtain ⟨sB1, rg1, hsB1, hrH1, hPres1, hstB1⟩ :=
      emitSeekQuad_sim hSkB1 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 1 ≤ (b :: a :: s).length) c4 hh rfl
        (by dsimp only [c4]; rw [h01]; exact hr1)
        (by dsimp only [c4, rg0L]; rw [Function.update_of_ne (by change 2 ≠ 19 + 2 * k; omega)]
            simpa using hrH0)
        (by dsimp only [c4]; rw [h0L]; exact hrL)
        (by dsimp only [c4]; rw [h0O]; exact hrOut)
        (by dsimp only [c4]; rw [h0S]; exact hrSp)
        hCB0 (by simpa using hCB1)
    let rg1L := Function.update rg1 (bcRB k) vB
    let c5 : BSSConfig :=
      { c with pc := base + 45, head := quadCell n k outLen (s.length + 1) 1, regs := rg1L }
    have hstLdB1 : BSSSteps M.toReal ∅ 1
        { c with
          pc := base + 44, head := quadCell n k outLen (s.length + 1) 1, regs := rg1 } c5 :=
      BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLdB1)
    have hPr1 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rg1L r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8
      dsimp only [rg1L]
      rw [Function.update_of_ne h6, hPres1 r h1 h2 h3 h4]
      exact hPr0 r h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨_, h11, h1L, h1O, _, h1S, _⟩ := optReg_pres hPr1
    obtain ⟨sA0, rg2, hsA0, hrH2, hPres2, hstA0⟩ :=
      emitSeekQuad_sim hSkA0 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 2 ≤ (b :: a :: s).length) c5 hh rfl
        (by dsimp only [c5]; rw [h11]; exact hr1)
        (by dsimp only [c5, rg1L]; rw [Function.update_of_ne (by change 2 ≠ 16 + 2 * k; omega)]
            simpa using hrH1)
        (by dsimp only [c5]; rw [h1L]; exact hrL)
        (by dsimp only [c5]; rw [h1O]; exact hrOut)
        (by dsimp only [c5]; rw [h1S]; exact hrSp)
        hCB1 (by simpa using hCA0)
    let rg2L := Function.update rg2 (optRFA k) fA
    let c6 : BSSConfig :=
      { c with pc := base + 66, head := quadCell n k outLen s.length 0, regs := rg2L }
    have hstLdA0 : BSSSteps M.toReal ∅ 1
        { c with pc := base + 65, head := quadCell n k outLen s.length 0, regs := rg2 } c6 :=
      BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLdA0)
    have hPr2 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rg2L r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8
      dsimp only [rg2L]
      rw [Function.update_of_ne h7, hPres2 r h1 h2 h3 h4]
      exact hPr1 r h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨_, h21, h2L, h2O, _, h2S, _⟩ := optReg_pres hPr2
    obtain ⟨sA1, rg3, hsA1, hrH3, hPres3, hstA1⟩ :=
      emitSeekQuad_sim hSkA1 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 2 ≤ (b :: a :: s).length) c6 hh rfl
        (by dsimp only [c6]; rw [h21]; exact hr1)
        (by dsimp only [c6, rg2L]; rw [Function.update_of_ne (by change 2 ≠ 18 + 2 * k; omega)]
            simpa using hrH2)
        (by dsimp only [c6]; rw [h2L]; exact hrL)
        (by dsimp only [c6]; rw [h2O]; exact hrOut)
        (by dsimp only [c6]; rw [h2S]; exact hrSp)
        hCA0 (by simpa using hCA1)
    let rg3L := Function.update rg3 (bcRA k) vA
    let cB : BSSConfig :=
      { c with pc := base + 87, head := quadCell n k outLen s.length 1, regs := rg3L }
    have hstLdA1 : BSSSteps M.toReal ∅ 1
        { c with pc := base + 86, head := quadCell n k outLen s.length 1, regs := rg3 } cB :=
      BSSSteps.one_of_step (BSSMachine.step_load (by exact hh) hLdA1)
    have hPr3 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rg3L r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8
      dsimp only [rg3L]
      rw [Function.update_of_ne h8, hPres3 r h1 h2 h3 h4]
      exact hPr2 r h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨h30, h31, _, _, _, _, _⟩ := optReg_pres hPr3
    have hReprA : optRepr a (cB.regs (optRFA k)) (cB.regs (bcRA k)) := by
      have hfa : rg3L (optRFA k) = fA := by
        dsimp only [rg3L]
        rw [Function.update_of_ne (by change 18 + 2 * k ≠ 15 + 2 * k; omega),
          hPres3 _ (by change 18 + 2 * k ≠ 2; omega) (by change 18 + 2 * k ≠ 8; omega)
            (by change 18 + 2 * k ≠ 9; omega) (by change 18 + 2 * k ≠ 17 + 2 * k; omega)]
        simp [c6, rg2L]
      have hva : rg3L (bcRA k) = vA := by simp [rg3L]
      simpa [cB, hfa, hva] using hReprA0
    have hReprB : optRepr b (cB.regs (optRFB k)) (cB.regs (bcRB k)) := by
      have hfb : rg3L (optRFB k) = fB := by
        dsimp only [rg3L]
        rw [Function.update_of_ne (by change 19 + 2 * k ≠ 15 + 2 * k; omega),
          hPres3 _ (by change 19 + 2 * k ≠ 2; omega) (by change 19 + 2 * k ≠ 8; omega)
            (by change 19 + 2 * k ≠ 9; omega) (by change 19 + 2 * k ≠ 17 + 2 * k; omega)]
        dsimp only [c6, rg2L]
        rw [Function.update_of_ne (by change 19 + 2 * k ≠ 18 + 2 * k; omega),
          hPres2 _ (by change 19 + 2 * k ≠ 2; omega) (by change 19 + 2 * k ≠ 8; omega)
            (by change 19 + 2 * k ≠ 9; omega) (by change 19 + 2 * k ≠ 17 + 2 * k; omega)]
        dsimp only [c5, rg1L]
        rw [Function.update_of_ne (by change 19 + 2 * k ≠ 16 + 2 * k; omega),
          hPres1 _ (by change 19 + 2 * k ≠ 2; omega) (by change 19 + 2 * k ≠ 8; omega)
            (by change 19 + 2 * k ≠ 9; omega) (by change 19 + 2 * k ≠ 17 + 2 * k; omega)]
        simp [c4, rg0L]
      have hvb : rg3L (bcRB k) = vB := by
        dsimp only [rg3L]
        rw [Function.update_of_ne (by change 16 + 2 * k ≠ 15 + 2 * k; omega),
          hPres3 _ (by change 16 + 2 * k ≠ 2; omega) (by change 16 + 2 * k ≠ 8; omega)
            (by change 16 + 2 * k ≠ 9; omega) (by change 16 + 2 * k ≠ 17 + 2 * k; omega)]
        dsimp only [c6, rg2L]
        rw [Function.update_of_ne (by change 16 + 2 * k ≠ 18 + 2 * k; omega),
          hPres2 _ (by change 16 + 2 * k ≠ 2; omega) (by change 16 + 2 * k ≠ 8; omega)
            (by change 16 + 2 * k ≠ 9; omega) (by change 16 + 2 * k ≠ 17 + 2 * k; omega)]
        simp [c5, rg1L]
      simpa [cB, hfb, hvb] using hReprB0
    obtain ⟨sB, rgB, hsB, hReprOut, hPresB, hstB⟩ :=
      hBody cB a b hh rfl (by dsimp only [cB]; rw [h30]; exact hr0)
        (by dsimp only [cB]; rw [h31]; exact hr1) hReprA hReprB
    let cAfterB : BSSConfig := { cB with pc := base + 87 + L, regs := rgB }
    have hPrAfterB : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rgB r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8
      rw [hPresB r h3 h7 h8]; exact hPr3 r h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨_, hB1, hBL, hBO, _, hBS, _⟩ := optReg_pres hPrAfterB
    obtain ⟨sW0, rg4, hsW0, hrH4, hPres4, hstW0⟩ :=
      emitSeekQuad_sim hSkW0 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 2 ≤ (b :: a :: s).length) cAfterB hh rfl
        (by dsimp only [cAfterB]; rw [hB1]; exact hr1)
        (by dsimp only [cAfterB]; rw [hPresB _ (by decide) (by change 2 ≠ 18 + 2 * k; omega)
          (by change 2 ≠ 15 + 2 * k; omega)]
            dsimp only [cB, rg3L]; rw [Function.update_of_ne (by change 2 ≠ 15 + 2 * k; omega)]
            simpa using hrH3)
        (by dsimp only [cAfterB]; rw [hBL]; exact hrL)
        (by dsimp only [cAfterB]; rw [hBO]; exact hrOut)
        (by dsimp only [cAfterB]; rw [hBS]; exact hrSp)
        hCA1 (by simpa using hCA0)
    have hPr4 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rg4 r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8
      rw [hPres4 r h1 h2 h3 h4]; exact hPrAfterB r h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨_, h41, h4L, h4O, _, h4S, _⟩ := optReg_pres hPr4
    let tp1 := Function.update c.tape (quadCell n k outLen s.length 0) (rgB (optRFA k))
    let c7 : BSSConfig :=
      { c with
        pc := base + 108 + L, head := quadCell n k outLen s.length 0, regs := rg4, tape := tp1 }
    have hstStW0 : BSSSteps M.toReal ∅ 1
        { c with
          pc := base + 107 + L, head := quadCell n k outLen s.length 0, regs := rg4 } c7 := by
      have hfa : rg4 (optRFA k) = rgB (optRFA k) :=
        hPres4 _ (by change 18 + 2 * k ≠ 2; omega) (by change 18 + 2 * k ≠ 8; omega)
          (by change 18 + 2 * k ≠ 9; omega) (by change 18 + 2 * k ≠ 17 + 2 * k; omega)
      refine BSSSteps.one_of_step ?_
      rw [BSSMachine.step_store (by exact hh) hStW0]; simp [hfa, c7, tp1]
    obtain ⟨sW1, rg5, hsW1, hrH5, hPres5, hstW1⟩ :=
      emitSeekQuad_sim hSkW1 (by change 12 + 2 * k ≠ 9; omega)
        (by change 12 + 2 * k ≠ 17 + 2 * k; omega)
        (by simp : 2 ≤ (b :: a :: s).length) c7 hh rfl
        (by dsimp only [c7]; rw [h41]; exact hr1)
        (by simpa [c7] using hrH4)
        (by dsimp only [c7]; rw [h4L]; exact hrL)
        (by dsimp only [c7]; rw [h4O]; exact hrOut)
        (by dsimp only [c7]; rw [h4S]; exact hrSp)
        hCA0 (by simpa using hCA1)
    let tp2 := Function.update tp1 (quadCell n k outLen s.length 1) (rgB (bcRA k))
    let rgF := Function.update rg5 (bcRSp k) (((s.length + 1 : ℕ) : ℝ))
    let cF : BSSConfig :=
      { c with pc := fetchPC, head := quadCell n k outLen s.length 1, regs := rgF, tape := tp2 }
    have hPr5 : ∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k →
        r ≠ optRFB k → r ≠ bcRB k → r ≠ optRFA k → r ≠ bcRA k → rg5 r = c.regs r := by
      intro r h1 h2 h3 h4 h5 h6 h7 h8
      rw [hPres5 r h1 h2 h3 h4]; exact hPr4 r h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨h50, h51, h5L, h5O, h5I, h5S, h5A⟩ := optReg_pres hPr5
    have hstPost : BSSSteps M.toReal ∅ 2
        { c7 with
          pc := base + 128 + L, head := quadCell n k outLen s.length 1, regs := rg5 } cF := by
      have hva : rg5 (bcRA k) = rgB (bcRA k) :=
        (hPres5 _ (by change 15 + 2 * k ≠ 2; omega) (by change 15 + 2 * k ≠ 8; omega)
          (by change 15 + 2 * k ≠ 9; omega) (by change 15 + 2 * k ≠ 17 + 2 * k; omega)).trans
          (hPres4 _ (by change 15 + 2 * k ≠ 2; omega) (by change 15 + 2 * k ≠ 8; omega)
            (by change 15 + 2 * k ≠ 9; omega) (by change 15 + 2 * k ≠ 17 + 2 * k; omega))
      let cMid : BSSConfig :=
        { c with
          pc := base + 129 + L, head := quadCell n k outLen s.length 1, regs := rg5, tape := tp2 }
      have st0 : M.toReal.step ∅
          { c7 with pc := base + 128 + L, head := quadCell n k outLen s.length 1, regs := rg5 } =
          cMid := by
        rw [BSSMachine.step_store (by exact hh) hStW1]; simp [c7, cMid, hva, tp2]
      have st1 : M.toReal.step ∅ cMid = cF := by
        have hsp5 : rg5 (bcRSp k) = (s.length : ℝ) + 2 :=
          h5S.trans (by simpa [add_assoc, one_add_one_eq_two] using hrSp)
        have h15 : rg5 simROne = 1 := h51.trans hr1
        rw [BSSMachine.step_sub (by exact hh) hDec]
        simp only [cMid, hsp5, h15, cF, rgF, Nat.cast_add, Nat.cast_one]
        congr 1; congr 1; ring
      exact BSSSteps.cons_step st0 (BSSSteps.one_of_step st1)
    have htpS : ∀ j (hj : j < s.length),
        optRepr (s[s.length - 1 - j]'(by omega))
          (c.tape (quadCell n k outLen j 0)) (c.tape (quadCell n k outLen j 1)) := by
      intro j hj
      have h := htpStk j (by simp; omega)
      have hidx : (b :: a :: s).length - 1 - j = (s.length - 1 - j) + 2 := by simp; omega
      simpa only [hidx, List.getElem_cons_succ] using h
    have hInvF : OptInv k n outLen out idx addr dom slots (g a b :: s) cF :=
      optInv_update ⟨hh, hr0, hr1, hrH, hrL, hrOut, hrIdx, hrSp, hrAddr, htpOut, htpStk, htpSl⟩
        (by dsimp only [cF, rgF]; rw [Function.update_of_ne (by change 0 ≠ 12 + 2 * k; omega)]
            exact h50)
        (by dsimp only [cF, rgF]; rw [Function.update_of_ne (by change 1 ≠ 12 + 2 * k; omega)]
            exact h51)
        (by dsimp only [cF, rgF]; rw [Function.update_of_ne (by change 2 ≠ 12 + 2 * k; omega)]
            simpa using hrH5)
        (by dsimp only [cF, rgF]; rw [Function.update_of_ne (by change 3 ≠ 12 + 2 * k; omega)]
            exact h5L)
        (by dsimp only [cF, rgF]; rw [Function.update_of_ne (by change 5 ≠ 12 + 2 * k; omega)]
            exact h5O)
        (by dsimp only [cF, rgF]
            rw [Function.update_of_ne (by change 11 + 2 * k ≠ 12 + 2 * k; omega), h5I]
            exact hrIdx)
        (by simp [rgF])
        (by dsimp only [cF, rgF]
            rw [Function.update_of_ne (by change 20 + 2 * k ≠ 12 + 2 * k; omega), h5A]
            exact hrAddr)
        (tpOut_update_quadCell (tpOut_update_quadCell htpOut))
        (tpStk_optWrite hReprOut htpS)
        (tpSlots_update_stk (by omega) (tpSlots_update_stk (by omega) htpSl))
    refine ⟨3 + sB0 + 1 + sB1 + 1 + sA0 + 1 + sA1 + 1 + sB + sW0 + 1 + sW1 + 2, cF, by omega,
      rfl, hCA1, hInvF, ?_⟩
    have hCh1 : BSSSteps M.toReal ∅ (3 + sB0 + 1 + sB1 + 1) c c5 := by
      have ha : BSSSteps M.toReal ∅ (3 + sB0) c
          { c with pc := base + 23, head := quadCell n k outLen (s.length + 1) 0, regs :=
            rg0 } := by
        simpa [c3] using hstPre.trans hstB0
      have hb : BSSSteps M.toReal ∅ (3 + sB0 + 1 + sB1) c
          { c with pc := base + 44, head := quadCell n k outLen (s.length + 1) 1, regs :=
            rg1 } := by
        simpa [c4] using (ha.trans hstLdB0).trans hstB1
      exact hb.trans hstLdB1
    have hCh2 : BSSSteps M.toReal ∅ (sA0 + 1 + sA1 + 1) c5 cB := by
      have ha : BSSSteps M.toReal ∅ sA0 c5
          { c with pc := base + 65, head := quadCell n k outLen s.length 0, regs := rg2 } := by
        simpa [c5] using hstA0
      have hb : BSSSteps M.toReal ∅ (sA0 + 1 + sA1) c5
          { c with pc := base + 86, head := quadCell n k outLen s.length 1, regs := rg3 } := by
        simpa [c6] using (ha.trans hstLdA0).trans hstA1
      exact hb.trans hstLdA1
    have hCh3 : BSSSteps M.toReal ∅ (sB + sW0 + 1 + sW1 + 2) cB cF := by
      have ha : BSSSteps M.toReal ∅ (sB + sW0) cB
          { c with pc := base + 107 + L, head := quadCell n k outLen s.length 0, regs := rg4 } := by
        have h := hstB.trans hstW0
        dsimp only [cAfterB, cB] at h
        have hpc1 : base + 87 + L + 20 = base + 107 + L := by omega
        have hlen1 : (b :: a :: s).length - 2 = s.length := by simp
        rwa [hpc1, hlen1] at h
      have hb : BSSSteps M.toReal ∅ (sB + sW0 + 1 + sW1) cB
          { c7 with pc := base + 128 + L, head := quadCell n k outLen s.length 1, regs :=
            rg5 } := by
        have h := (ha.trans hstStW0).trans hstW1
        have hpc2 : base + 108 + L + 20 = base + 128 + L := by omega
        have hlen2 : (b :: a :: s).length - 2 = s.length := by simp
        rwa [hpc2, hlen2] at h
      exact hb.trans hstPost
    simpa [Nat.add_assoc] using (hCh1.trans hCh2).trans hCh3

end Papers.arxiv_2502_00680
