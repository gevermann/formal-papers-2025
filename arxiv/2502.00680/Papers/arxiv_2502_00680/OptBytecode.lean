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

public import Papers.arxiv_2502_00680.OptBytecodeBodies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Simulation of Partial-Real (`Option ℝ`) Stack+RAM Bytecode on Constant-Free BSS Machines

This module completes the BSS bytecode evaluator simulation started in `OptBytecodeDefs`,
`OptBytecodeOps`, and `OptBytecodeBodies`, proving the full continuation loop
(`emitOptEvalCont_sim`) and the top-level polynomial-time compiler-to-BSS theorem
(`exists_bssMachine_for_optOps`) used in Theorem 4 (`satz:dkt-fuer-prn`) of Meer and Wurm
(`arXiv:2502.00680`).

## Main results

* `Papers.arxiv_2502_00680.emitOptEvalCont_sim`: exact simulation of `evalOptOps` on
  `emitOptEvalCont` in polynomial steps.
* `Papers.arxiv_2502_00680.exists_bssMachine_for_optOps`: any polynomial-time-compiled
  slot-well-formed `OptOp` program with polynomial maximum RAM address is evaluated in polynomial
  time by a fixed oracle-free deterministic `RationalBSSMachine` (in both partial-real output mode
  and Boolean decision mode).
-/

public section

namespace Papers.arxiv_2502_00680

open Turing Turing.MultiTapeTM

private theorem ne_simRZero_optRAddr (k : ℕ) : simRZero ≠ optRAddr k := by
  change 0 ≠ 20 + 2 * k; omega
private theorem ne_simRZero_bcRSp (k : ℕ) : simRZero ≠ bcRSp k := by change 0 ≠ 12 + 2 * k; omega
private theorem ne_simRZero_bcRIdx (k : ℕ) : simRZero ≠ bcRIdx k := by change 0 ≠ 11 + 2 * k; omega
private theorem ne_simROne_optRAddr (k : ℕ) : simROne ≠ optRAddr k := by
  change 1 ≠ 20 + 2 * k; omega
private theorem ne_simROne_bcRSp (k : ℕ) : simROne ≠ bcRSp k := by change 1 ≠ 12 + 2 * k; omega
private theorem ne_simROne_bcRIdx (k : ℕ) : simROne ≠ bcRIdx k := by change 1 ≠ 11 + 2 * k; omega
private theorem ne_simROne_bcRA (k : ℕ) : simROne ≠ bcRA k := by change 1 ≠ 15 + 2 * k; omega
private theorem ne_simRHead_optRAddr (k : ℕ) : simRHead ≠ optRAddr k := by
  change 2 ≠ 20 + 2 * k; omega
private theorem ne_simRHead_bcRSp (k : ℕ) : simRHead ≠ bcRSp k := by change 2 ≠ 12 + 2 * k; omega
private theorem ne_simRHead_bcRIdx (k : ℕ) : simRHead ≠ bcRIdx k := by change 2 ≠ 11 + 2 * k; omega
private theorem ne_simRLen_optRAddr (k : ℕ) : simRLen ≠ optRAddr k := by
  change 3 ≠ 20 + 2 * k; omega
private theorem ne_simRLen_bcRSp (k : ℕ) : simRLen ≠ bcRSp k := by change 3 ≠ 12 + 2 * k; omega
private theorem ne_simRLen_bcRIdx (k : ℕ) : simRLen ≠ bcRIdx k := by change 3 ≠ 11 + 2 * k; omega
private theorem ne_simROutLen_optRAddr (k : ℕ) : simROutLen ≠ optRAddr k := by
  change 5 ≠ 20 + 2 * k; omega
private theorem ne_simROutLen_bcRSp (k : ℕ) : simROutLen ≠ bcRSp k := by
  change 5 ≠ 12 + 2 * k; omega
private theorem ne_simROutLen_bcRIdx (k : ℕ) : simROutLen ≠ bcRIdx k := by
  change 5 ≠ 11 + 2 * k; omega
private theorem ne_bcRIdx_optRAddr (k : ℕ) : bcRIdx k ≠ optRAddr k := by
  change 11 + 2 * k ≠ 20 + 2 * k; omega
private theorem ne_bcRIdx_bcRSp (k : ℕ) : bcRIdx k ≠ bcRSp k := by
  change 11 + 2 * k ≠ 12 + 2 * k; omega
private theorem ne_bcRSp_optRAddr (k : ℕ) : bcRSp k ≠ optRAddr k := by
  change 12 + 2 * k ≠ 20 + 2 * k; omega
private theorem ne_optRFA_bcRA (k : ℕ) : optRFA k ≠ bcRA k := by
  change 18 + 2 * k ≠ 15 + 2 * k; omega
private theorem ne_bcRA_optRFA (k : ℕ) : bcRA k ≠ optRFA k := by
  change 15 + 2 * k ≠ 18 + 2 * k; omega
private theorem ne_bcRB_optRFA (k : ℕ) : bcRB k ≠ optRFA k := by
  change 16 + 2 * k ≠ 18 + 2 * k; omega

/-! ### Full continuation simulation `emitOptEvalCont_sim` -/

/-- Exact simulation of `emitOptEvalCont`: any slot-well-formed `ops : List OptOp` encoded on the
TM output cells halts within `10 + (ops.length + 1) * (120 * H + 320)` steps with result matching
`OptHaltMatches boolMode (evalOptOps 0 (fun _ => none) [] ops)`. -/
theorem emitOptEvalCont_sim {M : RationalBSSMachine} {base k n : ℕ} {boolMode : Bool}
    (hBlk : CodeBlockAt M base (emitOptEvalCont base k boolMode))
    (c : BSSConfig) (ops : List OptOp) (H : ℕ)
    (hWF : optWellFormed (fun _ => False) 0 ops)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrZero : c.regs simRZero = 0) (hrOne : c.regs simROne = 1)
    (hrHead : c.regs simRHead = (c.head : ℝ)) (hrLen : c.regs simRLen = (n : ℝ))
    (hrOutLen : c.regs simROutLen = ((encodeOptOps ops).length : ℝ))
    (hHd : c.head ≤ H)
    (hCellBound : outCell n k (4 * ops.length + 4 * max ops.length (optMaxAddr 0 ops) + 4) ≤ H)
    (htpOut : ∀ i < (encodeOptOps ops).length,
      c.tape (outCell n k i) = if (encodeOptOps ops).getD i false then 1 else 0) :
    ∃ (steps : ℕ) (c' : BSSConfig),
      steps ≤ 10 + (ops.length + 1) * (120 * H + 320) ∧
      OptHaltMatches boolMode (evalOptOps 0 (fun _ => none) [] ops) c' ∧
      BSSSteps M.toReal ∅ steps c c' := by
  let out := encodeOptOps ops
  let outLen := out.length
  let Amax := max ops.length (optMaxAddr 0 ops)
  have houtLenEq : outLen = 4 * ops.length := encodeOptOps_length ops
  have hOutMono : ∀ a b, a ≤ b → outCell n k a ≤ outCell n k b := fun _ _ h => outCell_mono h
  have hQuadBound : ∀ j m, j ≤ Amax → m < 4 → quadCell n k outLen j m ≤ H := fun j m hj hm =>
    (quadCell_le_outCell (by omega)).trans hCellBound
  obtain ⟨hInitBlk, hFetchBlk, hDispBlk, hRejectAt, hHaltBlk, hPushBlk, hDbl0Blk, hDbl1Blk,
      hNegBlk, hAddBlk, hMulBlk, hDivBlk, hSgBlk, hMaxBlk, hCoalBlk, hAddrZAt, hAddrD0At,
      hAddrD1At0, hAddrD1At1, hLoadBlk, hStoreBlk⟩ := hBlk.emitOptEvalCont_parts
  -- Execute 3-step init
  let rgI1 := Function.update c.regs (bcRIdx k) 0
  let rgI2 := Function.update rgI1 (bcRSp k) 0
  let rgInit := Function.update rgI2 (optRAddr k) 0
  let cInit : BSSConfig := { c with pc := base + 3, regs := rgInit }
  have hInitSt : BSSSteps M.toReal ∅ 3 c cInit := by
    have i0 := hInitBlk.at_offset (j := 0) (by simp); rw [Nat.add_zero] at i0
    have i1 := hInitBlk.at_offset (j := 1) (by simp)
    have i2 := hInitBlk.at_offset (j := 2) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const, Rat.cast_zero]
      at i0 i1 i2
    refine BSSSteps.cons_step (BSSMachine.step_const (by exact hhalted) (by rw [hpc]; exact i0)) ?_
    refine BSSSteps.cons_step (BSSMachine.step_const (by exact hhalted) i1) ?_
    exact BSSSteps.one_of_step (BSSMachine.step_const (by exact hhalted) i2)
  have hInitInv : OptInv k n outLen out 0 0 (fun _ => False) (fun _ => none) [] cInit := by
    refine ⟨hhalted, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htpOut, fun _ hj => by simp at hj,
      fun _ h => False.elim h⟩
    · simp [cInit, rgInit, rgI2, rgI1, Function.update_of_ne (ne_simRZero_optRAddr k),
        Function.update_of_ne (ne_simRZero_bcRSp k),
        Function.update_of_ne (ne_simRZero_bcRIdx k), hrZero]
    · simp [cInit, rgInit, rgI2, rgI1, Function.update_of_ne (ne_simROne_optRAddr k),
        Function.update_of_ne (ne_simROne_bcRSp k),
        Function.update_of_ne (ne_simROne_bcRIdx k), hrOne]
    · simp [cInit, rgInit, rgI2, rgI1, Function.update_of_ne (ne_simRHead_optRAddr k),
        Function.update_of_ne (ne_simRHead_bcRSp k),
        Function.update_of_ne (ne_simRHead_bcRIdx k), hrHead]
    · simp [cInit, rgInit, rgI2, rgI1, Function.update_of_ne (ne_simRLen_optRAddr k),
        Function.update_of_ne (ne_simRLen_bcRSp k),
        Function.update_of_ne (ne_simRLen_bcRIdx k), hrLen]
    · simp [cInit, rgInit, rgI2, rgI1, Function.update_of_ne (ne_simROutLen_optRAddr k),
        Function.update_of_ne (ne_simROutLen_bcRSp k),
        Function.update_of_ne (ne_simROutLen_bcRIdx k), hrOutLen, outLen, out]
    · simp [cInit, rgInit, rgI2, rgI1]
    · simp [cInit, rgInit, rgI2]
    · simp [cInit, rgInit]
  -- Helper to extract 4 bits of `encodeOptOp op` from `out` at position `pos`
  have hGetBit : ∀ (rest : List OptOp) (pos : ℕ) (op : OptOp) (rest' : List OptOp)
      (hlen : pos + rest.length = ops.length),
      (∀ i (hi : i < rest.length), ops[pos + i]'(by omega) = rest[i]'hi) →
      rest = op :: rest' →
      ∀ d (hd : d < 4), out.getD (4 * pos + d) false = (encodeOptOp op)[d]'hd := by
    intro rest pos op rest' hlen hmatch hreq d hd
    have hposLt : pos < ops.length := by rw [hreq] at hlen; simp at hlen; omega
    have hopEq : ops[pos]'hposLt = op := by
      have h0 := hmatch 0 (by rw [hreq]; simp)
      simpa [hreq] using h0
    have hidxLt : 4 * pos + d < out.length := by change 4 * pos + d < outLen; rw [houtLenEq]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt, Option.getD_some]
    have hsplit : ops = ops.take pos ++ op :: ops.drop (pos + 1) := by
      rw [← hopEq, List.cons_getElem_drop_succ, List.take_append_drop]
    have htakeLen : (encodeOptOps (ops.take pos)).length = 4 * pos := by
      rw [encodeOptOps_length, List.length_take, Nat.min_eq_left (by omega)]
    have hflat : out = encodeOptOps (ops.take pos) ++ encodeOptOp op ++
        encodeOptOps (ops.drop (pos + 1)) := by
      change encodeOptOps ops = _
      conv_lhs => rw [hsplit]
      simp [List.append_assoc]
    have hdLt : d < (encodeOptOp op).length := by simpa using hd
    have hidx2 : 4 * pos + d < (encodeOptOps (ops.take pos) ++ encodeOptOp op ++
        encodeOptOps (ops.drop (pos + 1))).length := by rw [← hflat]; exact hidxLt
    have hget : (encodeOptOps (ops.take pos) ++ encodeOptOp op ++
        encodeOptOps (ops.drop (pos + 1)))[4 * pos + d]'hidx2 =
        (encodeOptOp op)[d]'hdLt := by
      have hlt1 : 4 * pos + d < (encodeOptOps (ops.take pos) ++ encodeOptOp op).length := by
        rw [List.length_append, htakeLen, encodeOptOp_length]; omega
      rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
      simp only [htakeLen, Nat.add_sub_cancel_left]
    have hcongr : ∀ {l₁ l₂ : List Bool} (hl : l₁ = l₂) {i : ℕ}
        (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
      intro _ _ hl _ _ _; subst hl; rfl
    exact (hcongr hflat hidxLt hidx2).trans hget
  -- Main induction over remaining operations `rest`
  have hEval : ∀ (rest : List OptOp) (pos addr : ℕ) (dom : ℕ → Prop) (slots : ℕ → Option ℝ)
      (stk : List (Option ℝ)) (cS : BSSConfig) (hlen : pos + rest.length = ops.length),
      (∀ i (hi : i < rest.length), ops[pos + i]'(by omega) = rest[i]'hi) →
      stk.length ≤ pos →
      optMaxAddr addr rest ≤ Amax →
      optWellFormed dom addr rest →
      cS.pc = base + 3 → cS.head ≤ H →
      OptInv k n outLen out (4 * pos) addr dom slots stk cS →
      ∃ (s : ℕ) (c' : BSSConfig),
        s ≤ (rest.length + 1) * (120 * H + 320) ∧
        OptHaltMatches boolMode (evalOptOps addr slots stk rest) c' ∧
        BSSSteps M.toReal ∅ s cS c' := by
    intro rest
    induction rest with
    | nil =>
      intro pos addr dom slots stk cS hlen _ _ _ _ hpcS _ hInvS
      have hge4 : outLen = 4 * pos := by simp only [List.length_nil] at hlen; omega
      obtain ⟨cR, hhR, hstR⟩ := optFetch_eof_sim hFetchBlk hRejectAt hpcS hInvS hge4
      refine ⟨5, cR, by simp only [List.length_nil]; omega, ?_, hstR⟩
      cases boolMode
      · rw [evalOptOps_nil, OptHaltMatches_false_none_iff]; exact hhR
      · rw [evalOptOps_nil, OptHaltMatches_true_iff]; simpa using hhR
    | cons op rest ih =>
      intro pos addr dom slots stk cS hlen hmatch hstk hMaxA hWF' hpcS hHdS hInvS
      have hLen4 : 4 * pos + 4 ≤ outLen := by simp only [List.length_cons] at hlen; omega
      have hCell4 : ∀ d < 4, outCell n k (4 * pos + d) ≤ H := fun d hd =>
        (hOutMono _ _ (by omega)).trans hCellBound
      have hBits := hGetBit (op :: rest) pos op rest hlen hmatch rfl
      obtain ⟨sF, hdF, rgF, hsF, hHdF, hOpF, hInvF, hstF⟩ :=
        optFetch_sim hFetchBlk hpcS hHdS hInvS hLen4 hCell4 hBits
      obtain ⟨sD, rgD, hsD, hInvD, hstD⟩ := optDisp_sim hDispBlk rfl hOpF hInvF
      let cD : BSSConfig := { cS with pc := optTargetPC base op, head := hdF, regs := rgD }
      have hPreSt : BSSSteps M.toReal ∅ (sF + sD) cS cD := hstF.trans hstD
      have hMatchNext : ∀ i (hi : i < rest.length),
          ops[pos + 1 + i]'(by simp only [List.length_cons] at hlen; omega) = rest[i]'hi := by
        intro i hi
        have h := hmatch (i + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 i] using h
      have hLenNext : (pos + 1) + rest.length = ops.length := by
        simp only [List.length_cons] at hlen; omega
      have hChain : ∀ {sOp : ℕ} {addr' : ℕ} {dom' : ℕ → Prop} {slots' : ℕ → Option ℝ}
          {stk' : List (Option ℝ)} {cN : BSSConfig},
          sOp ≤ 72 * H + 160 → stk'.length ≤ pos + 1 → optMaxAddr addr' rest ≤ Amax →
          optWellFormed dom' addr' rest → cN.pc = base + 3 → cN.head ≤ H →
          OptInv k n outLen out (4 * (pos + 1)) addr' dom' slots' stk' cN →
          BSSSteps M.toReal ∅ sOp cD cN →
          ∃ s c', s ≤ ((op :: rest).length + 1) * (120 * H + 320) ∧
            OptHaltMatches boolMode (evalOptOps addr' slots' stk' rest) c' ∧
            BSSSteps M.toReal ∅ s cS c' := by
        intro sOp addr' dom' slots' stk' cN hsOp hstk' hMA' hWF'' hpcN hHdN hInvN hstOp
        obtain ⟨sRest, cF, hsRest, hResF, hstRest⟩ :=
          ih (pos + 1) addr' dom' slots' stk' cN hLenNext hMatchNext hstk' hMA' hWF''
            hpcN hHdN hInvN
        refine ⟨(sF + sD) + sOp + sRest, cF, ?_, hResF, (hPreSt.trans hstOp).trans hstRest⟩
        have hmul : ((op :: rest).length + 1) * (120 * H + 320) =
            (rest.length + 1) * (120 * H + 320) + (120 * H + 320) := by
          simp only [List.length_cons]; ring
        omega
      have hAddrLeA : addr ≤ Amax := (le_optMaxAddr addr (op :: rest)).trans hMaxA
      have hStkBound : ∀ j ≤ pos, ∀ m < 4, quadCell n k outLen j m ≤ H := fun j hj m hm =>
        hQuadBound j m (hj.trans (by
          have : pos < ops.length := by simp only [List.length_cons] at hlen; omega
          exact (Nat.le_of_lt this).trans (le_max_left _ _))) hm
      have hRunUnary : ∀ {body : List (BSSInstr ℚ)} {g : Option ℝ → Option ℝ} {B : ℕ},
          B ≤ 10 →
          CodeBlockAt M (optTargetPC base op)
            (emitOptUnary (optTargetPC base op) k (base + 3) (base + 167) body) →
          (∀ (cB : BSSConfig) (x : Option ℝ),
            cB.halted = none → cB.pc = optTargetPC base op + 44 →
            cB.regs simRZero = 0 → cB.regs simROne = 1 →
            optRepr x (cB.regs (optRFA k)) (cB.regs (bcRA k)) →
            ∃ sB rgB, sB ≤ B ∧
              optRepr (g x) (rgB (optRFA k)) (rgB (bcRA k)) ∧
              (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rgB r = cB.regs r) ∧
              BSSSteps M.toReal ∅ sB cB
                { cB with pc := optTargetPC base op + 44 + body.length, regs := rgB }) →
          optMaxAddr addr rest ≤ Amax → optWellFormed dom addr rest →
          ∃ s c', s ≤ ((op :: rest).length + 1) * (120 * H + 320) ∧
            OptHaltMatches boolMode
              (match stk with | x :: s => evalOptOps addr slots (g x :: s) rest | [] => none) c' ∧
            BSSSteps M.toReal ∅ s cS c' := by
        intro body g B hB hUBlk hBody hMA' hWF''
        have hRes := optUnary_sim hUBlk hRejectAt rfl hHdF hInvD
          (fun _ s hs => ⟨hStkBound s.length (by rw [hs] at hstk; simp at hstk; omega) 0 (by omega),
            hStkBound s.length (by rw [hs] at hstk; simp at hstk; omega) 1 (by omega)⟩) hBody
        cases stk with
        | nil =>
          obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨(sF + sD) + 3, cR, ?_, ?_, hPreSt.trans hstR⟩
          · have : (sF + sD) + 3 ≤ 120 * H + 320 := by omega
            exact this.trans (Nat.le_mul_of_pos_left _ (by simp))
          · cases boolMode
            · rw [OptHaltMatches_false_none_iff]; exact hhR
            · rw [OptHaltMatches_true_iff]; simpa using hhR
        | cons x s =>
          obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes
          exact hChain (by omega) (by simp only [List.length_cons] at hstk ⊢; omega) hMA' hWF''
            hpcN hHdN hInvN hstOp
      have hRunBinary : ∀ {body : List (BSSInstr ℚ)}
          {g : Option ℝ → Option ℝ → Option ℝ} {B : ℕ},
          B ≤ 35 →
          CodeBlockAt M (optTargetPC base op)
            (emitOptBinary (optTargetPC base op) k (base + 3) (base + 167) body) →
          (∀ (cB : BSSConfig) (a b : Option ℝ),
            cB.halted = none → cB.pc = optTargetPC base op + 87 →
            cB.regs simRZero = 0 → cB.regs simROne = 1 →
            optRepr a (cB.regs (optRFA k)) (cB.regs (bcRA k)) →
            optRepr b (cB.regs (optRFB k)) (cB.regs (bcRB k)) →
            ∃ sB rgB, sB ≤ B ∧
              optRepr (g a b) (rgB (optRFA k)) (rgB (bcRA k)) ∧
              (∀ r, r ≠ simRTmp → r ≠ optRFA k → r ≠ bcRA k → rgB r = cB.regs r) ∧
              BSSSteps M.toReal ∅ sB cB
                { cB with pc := optTargetPC base op + 87 + body.length, regs := rgB }) →
          optMaxAddr addr rest ≤ Amax → optWellFormed dom addr rest →
          ∃ s c', s ≤ ((op :: rest).length + 1) * (120 * H + 320) ∧
            OptHaltMatches boolMode
              (match stk with
               | b :: a :: s => evalOptOps addr slots (g a b :: s) rest
               | _ => none) c' ∧
            BSSSteps M.toReal ∅ s cS c' := by
        intro body g B hB hBBlk hBody hMA' hWF''
        have hRes := optBinary_sim hBBlk hRejectAt rfl hHdF hInvD
          (fun _ _ s hs =>
            ⟨hStkBound (s.length + 1) (by rw [hs] at hstk; simp at hstk; omega) 0 (by omega),
             hStkBound (s.length + 1) (by rw [hs] at hstk; simp at hstk; omega) 1 (by omega),
             hStkBound s.length (by rw [hs] at hstk; simp at hstk; omega) 0 (by omega),
             hStkBound s.length (by rw [hs] at hstk; simp at hstk; omega) 1 (by omega)⟩) hBody
        rcases stk with _ | ⟨b, _ | ⟨a, s⟩⟩
        · obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨(sF + sD) + 4, cR, ?_, ?_, hPreSt.trans hstR⟩
          · exact (show (sF + sD) + 4 ≤ 120 * H + 320 by omega).trans
              (Nat.le_mul_of_pos_left _ (by simp))
          · cases boolMode
            · rw [OptHaltMatches_false_none_iff]; exact hhR
            · rw [OptHaltMatches_true_iff]; simpa using hhR
        · obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨(sF + sD) + 4, cR, ?_, ?_, hPreSt.trans hstR⟩
          · exact (show (sF + sD) + 4 ≤ 120 * H + 320 by omega).trans
              (Nat.le_mul_of_pos_left _ (by simp))
          · cases boolMode
            · rw [OptHaltMatches_false_none_iff]; exact hhR
            · rw [OptHaltMatches_true_iff]; simpa using hhR
        · obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes
          exact hChain (by omega) (by simp only [List.length_cons] at hstk ⊢; omega) hMA' hWF''
            hpcN hHdN hInvN hstOp
      cases op with
      | halt =>
        obtain ⟨sOp, cF, hsOp, hResF, hstOp⟩ := optHalt_sim hHaltBlk hRejectAt rfl hHdF hInvD
          (fun _ s hs => ⟨hStkBound s.length (by rw [hs] at hstk; simp at hstk; omega) 0 (by omega),
            hStkBound s.length (by rw [hs] at hstk; simp at hstk; omega) 1 (by omega)⟩)
        refine ⟨(sF + sD) + sOp, cF, ?_, by cases stk <;> simpa using hResF,
          hPreSt.trans hstOp⟩
        exact (show (sF + sD) + sOp ≤ 120 * H + 320 by omega).trans
          (Nat.le_mul_of_pos_left _ (by simp))
      | pushZero =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hRepr0 : optRepr (some 0) (cD.regs simROne) (cD.regs simRZero) :=
          ⟨hInvD.2.2.1, hInvD.2.1⟩
        obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ :=
          optPush_sim hPushBlk
            ⟨by decide, by decide, by decide, by change 1 ≠ 17 + 2 * k; omega⟩
            ⟨by decide, by decide, by decide, by change 0 ≠ 17 + 2 * k; omega⟩
            rfl hHdF (hStkBound stk.length hstk 0 (by omega))
            (hStkBound stk.length hstk 1 (by omega)) hRepr0 hInvD
        exact hChain (by omega) (by simp; omega) hMA' hWF' hpcN hHdN hInvN hstOp
      | dblAdd0 =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hB := hDbl0Blk.emitOptUnary_body
        refine hRunUnary (B := 1) (by omega) hDbl0Blk (fun cB x hhB hpcB _ _ hX => ?_) hMA' hWF'
        have i0 := hB.at_offset (j := 0) (by simp); rw [Nat.add_zero] at i0
        simp only [List.getElem_cons_zero, BSSInstr.map_add] at i0
        let rgB := Function.update cB.regs (bcRA k) (cB.regs (bcRA k) + cB.regs (bcRA k))
        refine ⟨1, rgB, le_rfl, ?_, fun r _ _ h3 => Function.update_of_ne h3 _ _, ?_⟩
        · cases x with
          | none =>
            simp only [Option.map_none, optRepr_none, rgB, Function.update_of_ne (ne_optRFA_bcRA k)]
            exact hX
          | some v =>
            obtain ⟨hf, hv⟩ := hX
            simp [rgB, hf, hv]
        · exact BSSSteps.one_of_step (BSSMachine.step_add (by exact hhB) (by simpa [hpcB] using i0))
      | dblAdd1 =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hB := hDbl1Blk.emitOptUnary_body
        refine hRunUnary (B := 2) (by omega) hDbl1Blk (fun cB x hhB hpcB _ hr1B hX => ?_) hMA' hWF'
        have i0 := hB.at_offset (j := 0) (by simp); rw [Nat.add_zero] at i0
        have i1 := hB.at_offset (j := 1) (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_add, Nat.add_assoc]
          at i0 i1
        let r1 := Function.update cB.regs (bcRA k) (cB.regs (bcRA k) + cB.regs (bcRA k))
        let rgB := Function.update r1 (bcRA k) (cB.regs (bcRA k) + cB.regs (bcRA k) + 1)
        refine ⟨2, rgB, le_rfl, ?_, fun r _ _ h3 => by simp [rgB, r1, Function.update_of_ne h3], ?_⟩
        · cases x with
          | none =>
            simp only [Option.map_none, optRepr_none, rgB, r1,
              Function.update_of_ne (ne_optRFA_bcRA k)]
            exact hX
          | some v =>
            obtain ⟨hf, hv⟩ := hX
            simp [rgB, r1, hf, hv]
        · refine BSSSteps.cons_step
            (BSSMachine.step_add (by exact hhB) (by simpa [hpcB] using i0)) ?_
          have h1' : r1 simROne = 1 :=
            (Function.update_of_ne (ne_simROne_bcRA k) _ _).trans hr1B
          refine BSSSteps.one_of_step ?_
          rw [BSSMachine.step_add (by exact hhB) i1]
          simp [r1, rgB, h1']
      | neg =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hB := hNegBlk.emitOptUnary_body
        refine hRunUnary (B := 1) (by omega) hNegBlk (fun cB x hhB hpcB hr0B _ hX => ?_) hMA' hWF'
        have i0 := hB.at_offset (j := 0) (by simp); rw [Nat.add_zero] at i0
        simp only [List.getElem_cons_zero, BSSInstr.map_sub] at i0
        let rgB := Function.update cB.regs (bcRA k) (-cB.regs (bcRA k))
        refine ⟨1, rgB, le_rfl, ?_, fun r _ _ h3 => Function.update_of_ne h3 _ _, ?_⟩
        · cases x with
          | none =>
            simp only [Option.map_none, optRepr_none, rgB, Function.update_of_ne (ne_optRFA_bcRA k)]
            exact hX
          | some v =>
            obtain ⟨hf, hv⟩ := hX
            simp [rgB, hf, hv]
        · refine BSSSteps.one_of_step ?_
          rw [BSSMachine.step_sub (by exact hhB) (by simpa [hpcB] using i0)]
          simp [hr0B, rgB]
      | optAdd =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hB := hAddBlk.emitOptBinary_body
        refine hRunBinary (B := 2) (by omega) hAddBlk (fun cB a b hhB hpcB _ _ hA hB' => ?_)
          hMA' hWF'
        have i0 := hB.at_offset (j := 0) (by simp); rw [Nat.add_zero] at i0
        have i1 := hB.at_offset (j := 1) (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_mul,
          BSSInstr.map_add, Nat.add_assoc] at i0 i1
        let r1 := Function.update cB.regs (optRFA k) (cB.regs (optRFA k) * cB.regs (optRFB k))
        let rgB := Function.update r1 (bcRA k) (cB.regs (bcRA k) + cB.regs (bcRB k))
        refine ⟨2, rgB, le_rfl, ?_, fun r _ h2 h3 => by
            simp [rgB, r1, Function.update_of_ne h3, Function.update_of_ne h2], ?_⟩
        · cases a with
          | none =>
            have hfa0 : cB.regs (optRFA k) = 0 := hA
            simp [rgB, r1, hfa0]
          | some va =>
            cases b with
            | none =>
              have hfb0 : cB.regs (optRFB k) = 0 := hB'
              simp [rgB, r1, hfb0]
            | some vb =>
              obtain ⟨hfa1, hva1⟩ := hA; obtain ⟨hfb1, hvb1⟩ := hB'
              simp [rgB, r1, hfa1, hfb1, hva1, hvb1]
        · refine BSSSteps.cons_step
            (BSSMachine.step_mul (by exact hhB) (by simpa [hpcB] using i0)) ?_
          refine BSSSteps.one_of_step ?_
          rw [BSSMachine.step_add (by exact hhB) i1]
          simp [r1, rgB]
      | optMul =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hB := hMulBlk.emitOptBinary_body
        exact hRunBinary (B := 25) (by omega) hMulBlk (fun cB a b hhB hpcB hr0B hr1B hA hB' => by
          simpa using bodyOptMul_sim hB cB a b hhB hpcB hr0B hr1B hA hB') hMA' hWF'
      | optDiv =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hB := hDivBlk.emitOptBinary_body
        exact hRunBinary (B := 30) (by omega) hDivBlk (fun cB a b hhB hpcB hr0B hr1B hA hB' => by
          simpa using bodyOptDiv_sim hB cB a b hhB hpcB hr0B hr1B hA hB') hMA' hWF'
      | optSg =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hB := hSgBlk.emitOptUnary_body
        exact hRunUnary (B := 5) (by omega) hSgBlk (fun cB x hhB hpcB hr0B _ hX => by
          simpa using bodyOptSg_sim hB cB x hhB hpcB hr0B hX) hMA' hWF'
      | optMax =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hB := hMaxBlk.emitOptBinary_body
        exact hRunBinary (B := 5) (by omega) hMaxBlk (fun cB a b hhB hpcB hr0B _ hA hB' => by
          simpa using bodyOptMax_sim hB cB a b hhB hpcB hr0B hA hB') hMA' hWF'
      | optCoalesce =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hB := hCoalBlk.emitOptBinary_body
        exact hRunBinary (B := 5) (by omega) hCoalBlk (fun cB a b hhB hpcB hr0B hr1B hA hB' => by
          simpa using bodyOptCoalesce_sim hB cB a b hhB hpcB hr0B hr1B hA hB') hMA' hWF'
      | addrZero =>
        have hMA' : optMaxAddr 0 rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hhS : cS.halted = none := hInvD.1
        have hHeadD : rgD simRHead = (hdF : ℝ) := hInvD.2.2.2.1
        have hIdxD : rgD (bcRIdx k) = ((4 * (pos + 1) : ℕ) : ℝ) := hInvD.2.2.2.2.2.2.1
        have hSpD : rgD (bcRSp k) = (stk.length : ℝ) := hInvD.2.2.2.2.2.2.2.1
        let rgN := Function.update rgD (optRAddr k) 0
        let cN : BSSConfig := { cD with pc := base + 3, regs := rgN }
        have hst1 : BSSSteps M.toReal ∅ 1 cD cN :=
          BSSSteps.one_of_step (BSSMachine.step_const (by exact hhS) (by simpa [cD] using hAddrZAt))
        have hInvN : OptInv k n outLen out (4 * (pos + 1)) 0 dom slots stk cN :=
          optInv_update hInvD
            (Function.update_of_ne (ne_simRZero_optRAddr k) _ _)
            (Function.update_of_ne (ne_simROne_optRAddr k) _ _)
            (by dsimp only [rgN, cD]
                rw [Function.update_of_ne (ne_simRHead_optRAddr k)]; exact hHeadD)
            (Function.update_of_ne (ne_simRLen_optRAddr k) _ _)
            (Function.update_of_ne (ne_simROutLen_optRAddr k) _ _)
            (by dsimp only [rgN]; rw [Function.update_of_ne (ne_bcRIdx_optRAddr k)]; exact hIdxD)
            (by dsimp only [rgN]; rw [Function.update_of_ne (ne_bcRSp_optRAddr k)]; exact hSpD)
            (by simp [rgN])
            hInvD.2.2.2.2.2.2.2.2.2.1 hInvD.2.2.2.2.2.2.2.2.2.2.1 hInvD.2.2.2.2.2.2.2.2.2.2.2
        exact hChain (by omega) (by omega) hMA' hWF' rfl hHdF hInvN hst1
      | addrDbl0 =>
        have hMA' : optMaxAddr (2 * addr) rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hhS : cS.halted = none := hInvD.1
        have hHeadD : rgD simRHead = (hdF : ℝ) := hInvD.2.2.2.1
        have hIdxD : rgD (bcRIdx k) = ((4 * (pos + 1) : ℕ) : ℝ) := hInvD.2.2.2.2.2.2.1
        have hSpD : rgD (bcRSp k) = (stk.length : ℝ) := hInvD.2.2.2.2.2.2.2.1
        let rgN := Function.update rgD (optRAddr k) ((2 * addr : ℕ) : ℝ)
        let cN : BSSConfig := { cD with pc := base + 3, regs := rgN }
        have hst1 : BSSSteps M.toReal ∅ 1 cD cN := by
          have hA' : rgD (optRAddr k) = (addr : ℝ) := hInvD.2.2.2.2.2.2.2.2.1
          have h2 : (addr : ℝ) + (addr : ℝ) = ((2 * addr : ℕ) : ℝ) := by push_cast; ring
          refine BSSSteps.one_of_step ?_
          rw [BSSMachine.step_add (by exact hhS) (by simpa [cD] using hAddrD0At)]
          simp [cD, hA', h2, cN, rgN]
        have hInvN : OptInv k n outLen out (4 * (pos + 1)) (2 * addr) dom slots stk cN :=
          optInv_update hInvD
            (Function.update_of_ne (ne_simRZero_optRAddr k) _ _)
            (Function.update_of_ne (ne_simROne_optRAddr k) _ _)
            (by dsimp only [rgN, cD]
                rw [Function.update_of_ne (ne_simRHead_optRAddr k)]; exact hHeadD)
            (Function.update_of_ne (ne_simRLen_optRAddr k) _ _)
            (Function.update_of_ne (ne_simROutLen_optRAddr k) _ _)
            (by dsimp only [rgN]; rw [Function.update_of_ne (ne_bcRIdx_optRAddr k)]; exact hIdxD)
            (by dsimp only [rgN]; rw [Function.update_of_ne (ne_bcRSp_optRAddr k)]; exact hSpD)
            (by simp [rgN])
            hInvD.2.2.2.2.2.2.2.2.2.1 hInvD.2.2.2.2.2.2.2.2.2.2.1 hInvD.2.2.2.2.2.2.2.2.2.2.2
        exact hChain (by omega) (by omega) hMA' hWF' rfl hHdF hInvN hst1
      | addrDbl1 =>
        have hMA' : optMaxAddr (2 * addr + 1) rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hhS : cS.halted = none := hInvD.1
        have hHeadD : rgD simRHead = (hdF : ℝ) := hInvD.2.2.2.1
        have hIdxD : rgD (bcRIdx k) = ((4 * (pos + 1) : ℕ) : ℝ) := hInvD.2.2.2.2.2.2.1
        have hSpD : rgD (bcRSp k) = (stk.length : ℝ) := hInvD.2.2.2.2.2.2.2.1
        let rgM := Function.update rgD (optRAddr k) ((2 * addr : ℕ) : ℝ)
        let rgN := Function.update rgM (optRAddr k) ((2 * addr + 1 : ℕ) : ℝ)
        let cN : BSSConfig := { cD with pc := base + 3, regs := rgN }
        have hst2 : BSSSteps M.toReal ∅ 2 cD cN := by
          have hA' : rgD (optRAddr k) = (addr : ℝ) := hInvD.2.2.2.2.2.2.2.2.1
          have h2 : (addr : ℝ) + (addr : ℝ) = ((2 * addr : ℕ) : ℝ) := by push_cast; ring
          have s0 : M.toReal.step ∅ cD = { cD with pc := base + 1334, regs := rgM } := by
            rw [BSSMachine.step_add (by exact hhS) (by simpa [cD] using hAddrD1At0)]
            simp [cD, hA', h2, rgM]
          refine BSSSteps.cons_step s0 (BSSSteps.one_of_step ?_)
          have hAM : rgM (optRAddr k) = ((2 * addr : ℕ) : ℝ) := Function.update_self _ _ _
          have h1M : rgM simROne = 1 :=
            (Function.update_of_ne (ne_simROne_optRAddr k) _ _).trans hInvD.2.2.1
          rw [BSSMachine.step_add (by exact hhS) hAddrD1At1]
          simp [cD, hAM, h1M, cN, rgN]
        have hInvN : OptInv k n outLen out (4 * (pos + 1)) (2 * addr + 1) dom slots stk cN :=
          optInv_update hInvD
            (by simp [rgN, rgM, Function.update_of_ne (ne_simRZero_optRAddr k)])
            (by simp [rgN, rgM, Function.update_of_ne (ne_simROne_optRAddr k)])
            (by dsimp only [rgN, rgM, cD]
                rw [Function.update_of_ne (ne_simRHead_optRAddr k),
                  Function.update_of_ne (ne_simRHead_optRAddr k)]
                exact hHeadD)
            (by simp [rgN, rgM, Function.update_of_ne (ne_simRLen_optRAddr k)])
            (by simp [rgN, rgM, Function.update_of_ne (ne_simROutLen_optRAddr k)])
            (by dsimp only [rgN, rgM]
                rw [Function.update_of_ne (ne_bcRIdx_optRAddr k),
                  Function.update_of_ne (ne_bcRIdx_optRAddr k)]
                exact hIdxD)
            (by dsimp only [rgN, rgM]
                rw [Function.update_of_ne (ne_bcRSp_optRAddr k),
                  Function.update_of_ne (ne_bcRSp_optRAddr k)]
                exact hSpD)
            (by simp [rgN])
            hInvD.2.2.2.2.2.2.2.2.2.1 hInvD.2.2.2.2.2.2.2.2.2.2.1 hInvD.2.2.2.2.2.2.2.2.2.2.2
        exact hChain (by omega) (by omega) hMA' hWF' rfl hHdF hInvN hst2
      | loadSlot =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        obtain ⟨hDomA, hWF''⟩ := hWF'
        obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ :=
          optLoadSlot_sim hLoadBlk rfl hHdF hInvD hDomA
            (hQuadBound addr 2 hAddrLeA (by omega)) (hQuadBound addr 3 hAddrLeA (by omega))
            (hStkBound stk.length hstk 0 (by omega)) (hStkBound stk.length hstk 1 (by omega))
        exact hChain (by omega) (by simp; omega) hMA' hWF'' hpcN hHdN hInvN hstOp
      | storeSlot =>
        have hMA' : optMaxAddr addr rest ≤ Amax := (le_max_right _ _).trans hMaxA
        have hRes := optStoreSlot_sim hStoreBlk hRejectAt rfl hHdF hInvD
          (hQuadBound addr 2 hAddrLeA (by omega)) (hQuadBound addr 3 hAddrLeA (by omega))
          (fun _ s hs => ⟨hStkBound s.length (by rw [hs] at hstk; simp at hstk; omega) 0 (by omega),
            hStkBound s.length (by rw [hs] at hstk; simp at hstk; omega) 1 (by omega)⟩)
        cases stk with
        | nil =>
          obtain ⟨cR, hhR, hstR⟩ := hRes
          refine ⟨(sF + sD) + 3, cR, ?_, ?_, hPreSt.trans hstR⟩
          · exact (show (sF + sD) + 3 ≤ 120 * H + 320 by omega).trans
              (Nat.le_mul_of_pos_left _ (by simp))
          · cases boolMode
            · rw [evalOptOps_storeSlot_nil, OptHaltMatches_false_none_iff]; exact hhR
            · rw [evalOptOps_storeSlot_nil, OptHaltMatches_true_iff]; simpa using hhR
        | cons x s =>
          obtain ⟨sOp, cN, hsOp, hpcN, hHdN, hInvN, hstOp⟩ := hRes
          exact hChain (by omega) (by simp only [List.length_cons] at hstk; omega) hMA' hWF'
            hpcN hHdN hInvN hstOp
  obtain ⟨sEval, cF, hsEval, hResF, hstEval⟩ :=
    hEval ops 0 0 (fun _ => False) (fun _ => none) [] cInit (by simp) (fun i _ => by simp)
      le_rfl (le_max_right _ _) hWF rfl hHd hInitInv
  exact ⟨3 + sEval, cF, by omega, hResF, hInitSt.trans hstEval⟩

/-! ### Top-level compiler-to-BSS theorem `exists_bssMachine_for_optOps` -/

/-- Any polynomial-time-compiled, slot-well-formed `OptOp` bytecode generator `f : List Bool →
List OptOp` whose maximum RAM address is bounded by a polynomial `pAddr` is evaluated in polynomial
time by a fixed oracle-free deterministic `RationalBSSMachine`:
* in partial-real mode (`boolMode = false`), halting on every input with `outputAt = evalOptOps`;
* in Boolean mode (`boolMode = true`), deciding `{w | evalOptOps (f w) = some 1}` in `BP_PR0`. -/
theorem exists_bssMachine_for_optOps {f : List Bool → List OptOp}
    (hf : ComputableInPolyTime (fun w => encodeOptOps (f w)) encBits encBits)
    (hWF : ∀ w, optWellFormed (fun _ => False) 0 (f w))
    (pAddr : Polynomial ℕ) (hAddr : ∀ w, optMaxAddr 0 (f w) ≤ pAddr.eval w.length)
    (boolMode : Bool) :
    ∃ (M : RationalBSSMachine) (_ : M.IsOracleFree) (p : Polynomial ℕ),
      ∀ w : List Bool,
        OptHaltMatches boolMode (evalOptOps 0 (fun _ => none) [] (f w))
          (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)) := by
  classical
  obtain ⟨pTime, pSpace, hpT, _, k, State, hFin, tm, hComp⟩ := hf
  have : Fintype State := Fintype.ofFinite State
  let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let base := tmPhaseDonePC (k := k) e
  let M : RationalBSSMachine := ⟨emitTMPhase e tm ++ emitOptEvalCont base k boolMode⟩
  obtain ⟨cT, dT, hcT⟩ := Cslib.polynomiallyBounded_iff_le.mp hpT
  let qT : Polynomial ℕ := Polynomial.C cT * (Polynomial.X + 1) ^ dT
  let HPoly : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 2) +
    Polynomial.C (2 * k + 1) * (Polynomial.C 8 * qT + Polynomial.C 4 * pAddr + Polynomial.C 4) +
    Polynomial.C (2 * k + 2)
  let stepCostPoly : Polynomial ℕ :=
    Polynomial.C (2 * k + 2) * (Polynomial.C 12 * HPoly + Polynomial.C 14) +
    Polynomial.C (5 * (k + 2) * (allTMKeys (k := k) e).length + 30)
  let totalPoly : Polynomial ℕ :=
    Polynomial.C (7 + k + 10) + qT * stepCostPoly +
    (qT + 1) * (Polynomial.C 120 * HPoly + Polynomial.C 320)
  refine ⟨M, blockOracleFree_append (emitTMPhase_oracleFree e tm)
    (emitOptEvalCont_oracleFree base k boolMode), totalPoly, fun w => ?_⟩
  have hRun := hComp w
  obtain ⟨rp, hrpHead, hrpHalt, hrpOut, hrpLen, _⟩ :=
    (computesInTimeAndSpace_iff_exists_runPath (tm := tm) (input := w)
      (output := encodeOptOps (f w)) (t := pTime w.length) (s := pSpace w.length)).mp hRun
  have hTle : pTime w.length ≤ qT.eval w.length := by simpa [qT] using hcT w.length
  have hHaltT : (tm.runFrom (tm.initCfg w) (qT.eval w.length)).state = none := by
    have h1' : tm.runFrom (tm.initCfg w) rp.length = rp.last := by
      rw [← hrpHead]; exact (tm.runPath_last_eq_runFrom rp).symm
    have h2' : (tm.runFrom (tm.initCfg w) rp.length).state = none := by rw [h1']; exact hrpHalt
    rw [tm.runFrom_eq_of_halt (tm.initCfg w) (hrpLen.trans hTle) h2', h2']
  have hOutEq : (tm.runFrom (tm.initCfg w) (qT.eval w.length)).output = encodeOptOps (f w) := by
    have h1' : tm.runFrom (tm.initCfg w) rp.length = rp.last := by
      rw [← hrpHead]; exact (tm.runPath_last_eq_runFrom rp).symm
    have h2' : (tm.runFrom (tm.initCfg w) rp.length).state = none := by rw [h1']; exact hrpHalt
    rw [tm.runFrom_eq_of_halt (tm.initCfg w) (hrpLen.trans hTle) h2', h1', hrpOut]
  have hOpsLenLe : (f w).length ≤ qT.eval w.length := by
    have h1' := (runFrom_workTapePos_and_output_le tm w (qT.eval w.length)).2
    rw [hOutEq, encodeOptOps_length] at h1'
    omega
  have hTmBlk : CodeBlockAt M 0 (emitTMPhase e tm) := (codeBlockAt_self M.code).append_left
  have hOptBlk : CodeBlockAt M base (emitOptEvalCont base k boolMode) := by
    have := (codeBlockAt_self M.code).append_right
    simpa [emitTMPhase_length, base] using this
  obtain ⟨s1, c1, hs1, hpc1, hhalted1, hHd1, hr01, hr11, hrH1, hrL1, hrOut1, htpOut1, _, hst1⟩ :=
    emitTMPhase_sim e tm M ∅ hTmBlk w [] hHaltT
  rw [hOutEq] at hrOut1 htpOut1
  have hHEval : HPoly.eval w.length =
      (w.length + 2) + (2 * k + 1) * (8 * qT.eval w.length + 4 * pAddr.eval w.length + 4) +
      (2 * k + 2) := by
    simp [HPoly]
  have hHdLeH : c1.head ≤ HPoly.eval w.length := by
    have h1' : (2 * k + 1) * (qT.eval w.length + 1) ≤
        (2 * k + 1) * (8 * qT.eval w.length + 4 * pAddr.eval w.length + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hCellBound :
      outCell w.length k (4 * (f w).length + 4 * max (f w).length (optMaxAddr 0 (f w)) + 4) ≤
        HPoly.eval w.length := by
    rw [hHEval]
    have hA := hAddr w
    have hmax : max (f w).length (optMaxAddr 0 (f w)) ≤ qT.eval w.length + pAddr.eval w.length := by
      omega
    have hmul : (2 * k + 1) * (4 * (f w).length + 4 * max (f w).length (optMaxAddr 0 (f w)) + 4) ≤
        (2 * k + 1) * (8 * qT.eval w.length + 4 * pAddr.eval w.length + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    exact (outCell_le_bound _ _ _).trans (by omega)
  obtain ⟨s2, c2, hs2, hMatch2, hst2⟩ :=
    emitOptEvalCont_sim hOptBlk c1 (f w) (HPoly.eval w.length) (hWF w) hhalted1 hpc1 hr01 hr11
      hrH1 hrL1 hrOut1 hHdLeH hCellBound (fun j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact htpOut1 j hj)
  have hStepLe : s1 + s2 ≤ totalPoly.eval w.length := by
    have hHle : (w.length + 2) + (2 * k + 1) * (qT.eval w.length + 1) + 2 * k + 2 ≤
        HPoly.eval w.length := by
      rw [hHEval]
      have : (2 * k + 1) * (qT.eval w.length + 1) ≤
          (2 * k + 1) * (8 * qT.eval w.length + 4 * pAddr.eval w.length + 4) :=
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
    have hs2' : s2 ≤ 10 + (qT.eval w.length + 1) * (120 * HPoly.eval w.length + 320) :=
      hs2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 10)
    have hTot : totalPoly.eval w.length =
        (7 + k + 10) + qT.eval w.length * stepCostPoly.eval w.length +
        (qT.eval w.length + 1) * (120 * HPoly.eval w.length + 320) := by
      simp [totalPoly]
    omega
  have hRunAt : M.toReal.run ∅ (bitsToReals w) [] (s1 + s2) = c2 := (hst1.trans hst2).eq_run
  have hHaltSome : ∃ b, c2.halted = some b := by
    cases boolMode
    · cases hres : evalOptOps 0 (fun _ => none) [] (f w) with
      | none =>
        rw [hres, OptHaltMatches_false_none_iff] at hMatch2
        exact ⟨false, hMatch2⟩
      | some v =>
        rw [hres, OptHaltMatches_false_some_iff] at hMatch2
        exact ⟨true, hMatch2.1⟩
    · rw [OptHaltMatches_true_iff] at hMatch2
      exact ⟨_, hMatch2⟩
  obtain ⟨b, hb⟩ := hHaltSome
  have hEqFinal : M.toReal.run ∅ (bitsToReals w) [] (totalPoly.eval w.length) = c2 := by
    rw [BSSMachine.run_eq_of_halted hStepLe (hRunAt.symm ▸ hb), hRunAt]
  rwa [hEqFinal]

end Papers.arxiv_2502_00680
