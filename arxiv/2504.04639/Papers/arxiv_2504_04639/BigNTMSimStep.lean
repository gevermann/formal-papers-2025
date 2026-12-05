module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.BigNTMSim
public import Papers.arxiv_2504_04639.BigNTMSimP2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Folded Simulation Step and Round Reset Proofs for `simBigNTM`

This module proves the Phase 3 folded `MultiTapeTM` step and full-run simulation
(`sim_full_run`) and the Phase 4 `TFNP₁` round reset (`phase4_next_round`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing Turing.MultiTapeTM

section SimStep

private def midTape {k d : ℕ} {State : Type} (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (act : Action k Bool State) (R : ℕ) (i : ℕ) :
    SimCell k d :=
  let cfg' := act.apply cfg
  let base := simTape x w odo cfg' (R + 1) i
  let inHeadMid :=
    if act.inputTape = .neg ∧ 0 < cfg.inputPos.val then decide (i = cfg.inputPos.val)
    else base.simInHead
  let wHeadMid : Fin k → Option Bool := fun t =>
    if needsBwd (cfg.workTapePos t) (act.workTapes t).2 then
      if cfg.workTapePos t = (i : ℤ) then some true
      else if cfg.workTapePos t = -(i : ℤ) - 1 then some false
      else none
    else base.workHead t
  { base with simInHead := inHeadMid, workHead := wHeadMid }

private theorem sim_one_step {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x w : List Bool) (odo : Fin d → ℕ)
    (cfg : Cfg k Bool State (frame x ++ w)) (q : State) (R : ℕ)
    (hq : cfg.state = some q)
    (hR : (frame x ++ w).length + 1 ≤ R)
    (hH : ∀ t, cellOfInt (cfg.workTapePos t) ≤ R) :
    let B := simBigNTM hd tm loopMode
    let cfg' := tm.step cfg
    let out' := OutBuf.ofList cfg'.output
    let endCfg : BigCfg B :=
      match cfg'.state with
      | some q' => ⟨simTape x w odo cfg' (R + 1), 0, .simRead q' none (fun _ => none) out'⟩
      | none =>
        if out' = .one true then
          if loopMode then ⟨simTape x w odo cfg' (R + 1), 0, .roundDone⟩
          else ⟨simTape x w odo cfg' (R + 1), 0, .loopForever⟩
        else ⟨simTape x w odo cfg' (R + 1), 0, .halt⟩
    BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨simTape x w odo cfg R, 0, .simRead q none (fun _ => none) (OutBuf.ofList cfg.output)⟩
      endCfg (4 * R + 8) [] 0 := by
  intro B cfg' out' endCfg
  let inp := frame x ++ w
  let act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
  have hstepEq : cfg' = act.apply cfg := MultiTapeTM.step_of_state hq
  have hout' : out' = (OutBuf.ofList cfg.output).push act.output := by
    simp only [out', hstepEq, Action.apply_output]
    exact outBuf_ofList_append_opt cfg.output act.output
  -- Pass 1: simRead sweep 0 -> R + 1
  let inAcc (m : ℕ) : Option Bool := if cfg.inputPos.val < m then cfg.inputSymbol else none
  let wAcc (m : ℕ) (t : Fin k) : Option Bool :=
    if cellOfInt (cfg.workTapePos t) < m then cfg.workTapeSymbols t else none
  have hread : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨simTape x w odo cfg R, 0, .simRead q (inAcc 0) (wAcc 0) (OutBuf.ofList cfg.output)⟩
      ⟨simTape x w odo cfg R, R + 1, .simRead q (inAcc (R + 1)) (wAcc (R + 1))
        (OutBuf.ofList cfg.output)⟩ (R + 1) [] 0 := by
    simpa using bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun m => ⟨simTape x w odo cfg R, m,
        .simRead q (inAcc m) (wAcc m) (OutBuf.ofList cfg.output)⟩)
      (R + 1) 1 fun m hm => by
        apply bigDetSeg_step_plain B _ _
          (q' := .simRead q (inAcc (m + 1)) (wAcc (m + 1)) (OutBuf.ofList cfg.output))
          (a' := simTape x w odo cfg R m) (mv := .right)
        · apply simBigNTM_trans_singleton
          simp only [simTrans_simRead, simTape_inited, simTape_simInHead,
            simTape_simIn, simTape_workHead, simTape_workPos, simTape_workNeg,
            show m ≤ R by omega, decide_true, ↓reduceIte]
          congr 1; refine Prod.mk.injEq .. |>.mpr ⟨?_, rfl⟩
          congr 1
          · by_cases hpos : m = cfg.inputPos.val
            · subst hpos
              simp only [↓reduceIte, inAcc, Nat.lt_succ_self]
              by_cases h0 : cfg.inputPos.val = 0
              · rw [inputSymbol_eq_none_of_boundary (.inl h0)]; simp [h0]
              · by_cases hR' : cfg.inputPos.val = (frame x ++ w).length + 1
                · rw [inputSymbol_eq_none_of_boundary (.inr hR')]; simp [hR']
                · have hlt : cfg.inputPos.val - 1 < (frame x ++ w).length := by
                    have := cfg.inputPos.isLt; omega
                  have hsym : cfg.inputSymbol = some (frame x ++ w)[cfg.inputPos.val - 1] :=
                    inputSymbolInner (cfg.inputPos.val - 1) (by omega) hlt
                  have hlenL : (frame x ++ w).length = 2 * x.length + 1 + w.length := by simp
                  rw [hsym, List.getElem?_eq_getElem hlt]
                  simp [show 1 ≤ cfg.inputPos.val by omega,
                    show cfg.inputPos.val ≤ 2 * x.length + 1 + w.length by omega]
            · simp [hpos, inAcc, show (cfg.inputPos.val < m + 1) ↔ (cfg.inputPos.val < m) by omega]
          · funext t
            set c := cellOfInt (cfg.workTapePos t) with hc
            rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨hnn, heq⟩ | ⟨hneg, heq⟩
            · rw [← hc] at heq
              by_cases hm' : c = m
              · subst hm'
                simp only [heq, ↓reduceIte, wAcc, cellOfInt_ofNat, Nat.lt_succ_self,
                  Cfg.workTapeSymbols]
              · simp only [wAcc, ← hc, show (c < m + 1) ↔ (c < m) by omega,
                  show cfg.workTapePos t ≠ (m : ℤ) by omega,
                  show cfg.workTapePos t ≠ -(m : ℤ) - 1 by omega, ↓reduceIte]
            · rw [← hc] at heq
              by_cases hm' : c = m
              · subst hm'
                simp only [heq, show -(c : ℤ) - 1 ≠ (c : ℤ) by omega, ↓reduceIte, wAcc,
                  cellOfInt_neg_sub_one, Nat.lt_succ_self, Cfg.workTapeSymbols]
              · simp only [wAcc, ← hc, show (c < m + 1) ↔ (c < m) by omega,
                  show cfg.workTapePos t ≠ (m : ℤ) by omega,
                  show cfg.workTapePos t ≠ -(m : ℤ) - 1 by omega, ↓reduceIte]
        · exact bigCfg_eq fun_update_self_sym rfl rfl
        · rfl
        · rfl
  have hacc0_in : inAcc 0 = none := by simp [inAcc]
  have hacc0_w : wAcc 0 = fun _ => none := by funext t; simp [wAcc]
  have haccR_in : inAcc (R + 1) = cfg.inputSymbol := by
    simp [inAcc, show cfg.inputPos.val < R + 1 by have := cfg.inputPos.isLt; omega]
  have haccR_w : wAcc (R + 1) = cfg.workTapeSymbols := by
    funext t; simp [wAcc, show cellOfInt (cfg.workTapePos t) < R + 1 by have := hH t; omega]
  rw [hacc0_in, hacc0_w, haccR_in, haccR_w] at hread
  have htrig : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨simTape x w odo cfg R, R + 1, .simRead q cfg.inputSymbol cfg.workTapeSymbols
        (OutBuf.ofList cfg.output)⟩
      ⟨simTape x w odo cfg R, R, .simRewToUpd act out'⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .simRewToUpd act out')
      (a' := simTape x w odo cfg R (R + 1)) (mv := .left)
    · apply simBigNTM_trans_singleton; simp [act, hout']
    · exact bigCfg_eq fun_update_self_sym (by simp) rfl
    · rfl
    · rfl
  have hrewUpd : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨simTape x w odo cfg R, R, .simRewToUpd act out'⟩
      ⟨simTape x w odo cfg R, 0, .simRewToUpd act out'⟩ R [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨simTape x w odo cfg R, R - t, .simRewToUpd act out'⟩) R 1 fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .simRewToUpd act out')
          (a' := simTape x w odo cfg R (R - t)) (mv := .left)
        · apply simBigNTM_trans_singleton; simp [show R - t ≠ 0 by omega]; split_ifs <;> simp
        · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
        · rfl
        · rfl
    simpa using h
  have hstartFwd : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨simTape x w odo cfg R, 0, .simRewToUpd act out'⟩
      ⟨simTape x w odo cfg R, 0, .simFwd act out' false false (fun _ => none) (fun _ => false)⟩
      1 [] 0 := by
    apply bigDetSeg_step_plain B _ _
      (q' := .simFwd act out' false false (fun _ => none) (fun _ => false))
      (a' := simTape x w odo cfg R 0) (mv := .stay)
    · apply simBigNTM_trans_singleton; simp
    · exact bigCfg_eq fun_update_self_sym rfl rfl
    · rfl
    · rfl
  -- Pass 2a: simFwd sweep 0 -> R + 1
  let fwdInC (m : ℕ) : Bool :=
    decide (act.inputTape = .pos ∧ cfg.inputPos.val + 1 = m ∧ cfg.inputPos.val ≠ inp.length + 1)
  let fwdInL (m : ℕ) : Bool :=
    decide (act.inputTape = .neg ∧ 0 < cfg.inputPos.val ∧ cfg.inputPos.val < m)
  let fwdWC (m : ℕ) (t : Fin k) : Option Bool :=
    if 0 ≤ cfg.workTapePos t ∧ (act.workTapes t).2 = .pos ∧ cellOfInt (cfg.workTapePos t) + 1 = m
    then some true
    else if cfg.workTapePos t < 0 ∧ (act.workTapes t).2 = .neg ∧
      cellOfInt (cfg.workTapePos t) + 1 = m
    then some false else none
  let fwdWL (m : ℕ) (t : Fin k) : Bool :=
    decide (needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true ∧
      cellOfInt (cfg.workTapePos t) < m)
  let fwdTape (m i : ℕ) : SimCell k d :=
    if i < m then midTape x w odo cfg act R i else simTape x w odo cfg R i
  have hfwdCell : ∀ m ≤ R + 1,
      updFwdCell act (simTape x w odo cfg R m) (fwdInC m) (fwdInL m) (fwdWC m) (fwdWL m) =
        (midTape x w odo cfg act R m, fwdInC (m + 1), fwdInL (m + 1),
          fwdWC (m + 1), fwdWL (m + 1)) := by
    intro m hm
    have hMark1 : (simTape x w odo cfg R m).simInMark = 1 ↔ m = 0 := by
      simp only [simTape_simInMark]; split_ifs <;> omega
    have hMark2 : (simTape x w odo cfg R m).simInMark = 2 ↔ m = inp.length + 1 := by
      simp only [simTape_simInMark, inp, List.length_append, length_frame]; split_ifs <;> omega
    have hinHead : (if (simTape x w odo cfg R m).simInHead then
          match act.inputTape with
          | .pos => if (simTape x w odo cfg R m).simInMark = 2 then true else fwdInC m
          | _ => true
        else fwdInC m) = (midTape x w odo cfg act R m).simInHead := by
      have hlt : cfg.inputPos.val < 2 * x.length + 1 + w.length + 2 := by
        simpa using cfg.inputPos.isLt
      simp only [hMark2]
      simp only [midTape, simTape_simInHead, Action.apply_inputPos, fwdInC, inp]
      cases hdir : act.inputTape with
      | zero =>
        simp only [reduceCtorEq, false_and, ↓reduceIte, decide_false]
        by_cases h1 : m = cfg.inputPos.val <;> simp [h1]
      | neg =>
        simp only [reduceCtorEq, false_and, decide_false]
        by_cases h0 : 0 < cfg.inputPos.val
        · simp only [h0, and_self, ↓reduceIte]
          by_cases h1 : m = cfg.inputPos.val <;> simp [h1]
        · have hz : cfg.inputPos = 0 := Fin.ext (by change cfg.inputPos.val = 0; omega)
          simp only [hz, show SignType.neg = (-1 : SignType) from rfl, moveInputPos_leftBoundary]
          by_cases h1 : m = 0 <;> simp [h1]
      | pos =>
        simp only [reduceCtorEq, false_and, ↓reduceIte, true_and, List.length_append, length_frame]
        have hmv : (moveInputPos cfg.inputPos .pos).val =
            min (cfg.inputPos.val + 1) (2 * x.length + 1 + w.length + 1) := by
          rw [show SignType.pos = (1 : SignType) from rfl,
            val_moveInputPos_eq_moveInputPosNat, moveInputPosNat]
          simp only [SignType.coe_one, List.length_append, length_frame]
          omega
        by_cases hmEq : m = cfg.inputPos.val
        · subst hmEq
          by_cases hmax : cfg.inputPos.val = 2 * x.length + 1 + w.length + 1
          · simp [hmax]
          · simp [hmax, show min (cfg.inputPos.val + 1) (2 * x.length + 1 + w.length + 1) =
              cfg.inputPos.val + 1 by omega]
        · simp only [hmEq, decide_false, Bool.false_eq_true, ↓reduceIte, hmv]
          by_cases hmax : cfg.inputPos.val = 2 * x.length + 1 + w.length + 1
          · have hmin : min (cfg.inputPos.val + 1) (2 * x.length + 1 + w.length + 1) =
                cfg.inputPos.val := by omega
            rw [hmin]
            by_cases h3 : m = cfg.inputPos.val + 1
            · simp [hmax, h3]
            · simp [hmEq]; omega
          · have hmin : min (cfg.inputPos.val + 1) (2 * x.length + 1 + w.length + 1) =
                cfg.inputPos.val + 1 := by omega
            rw [hmin]
            by_cases h3 : m = cfg.inputPos.val + 1
            · simp [hmax, h3]
            · simp [h3]; omega
    have hinC : ((simTape x w odo cfg R m).simInHead && decide (act.inputTape = .pos) &&
        decide ((simTape x w odo cfg R m).simInMark ≠ 2)) = fwdInC (m + 1) := by
      simp only [ne_eq, hMark2]
      simp only [simTape_simInHead, fwdInC, inp, List.length_append, length_frame]
      cases act.inputTape <;> by_cases h1 : m = cfg.inputPos.val <;>
        by_cases h2 : m = 2 * x.length + 1 + w.length + 1 <;> simp [h1, h2]; omega
    have hinL : (fwdInL m || ((simTape x w odo cfg R m).simInHead &&
        decide (act.inputTape = .neg) && decide ((simTape x w odo cfg R m).simInMark ≠ 1))) =
        fwdInL (m + 1) := by
      simp only [ne_eq, hMark1]
      simp only [simTape_simInHead, fwdInL]
      cases act.inputTape with
      | zero | pos => simp
      | neg =>
        simp only [decide_true, Bool.and_true, true_and]
        by_cases h1 : m = cfg.inputPos.val <;> by_cases h2 : cfg.inputPos.val < m <;>
          by_cases h0 : m = 0 <;>
          simp [h1, h2, h0, show (0 < cfg.inputPos.val) ↔ cfg.inputPos.val ≠ 0 by omega] <;> omega
    have hwPos : (fun t => if (simTape x w odo cfg R m).workHead t = some true then
        (act.workTapes t).1.getD ((simTape x w odo cfg R m).workPos t)
        else (simTape x w odo cfg R m).workPos t) = (midTape x w odo cfg act R m).workPos := by
      funext t; simp only [midTape, simTape_workHead, simTape_workPos, Action.apply_workTapes]
      cases hw : (act.workTapes t).1 with
      | none =>
        by_cases h1 : cfg.workTapePos t = (m : ℤ) <;>
          by_cases h2 : cfg.workTapePos t = -(m : ℤ) - 1 <;> simp [h1, h2]
      | some s =>
        by_cases h1 : cfg.workTapePos t = (m : ℤ)
        · simp [h1, Function.update]
        · simp only [h1, ↓reduceIte, Function.update_of_ne (Ne.symm h1)]
          by_cases h2 : cfg.workTapePos t = -(m : ℤ) - 1 <;> simp [h2]
    have hwNeg : (fun t => if (simTape x w odo cfg R m).workHead t = some false then
        (act.workTapes t).1.getD ((simTape x w odo cfg R m).workNeg t)
        else (simTape x w odo cfg R m).workNeg t) = (midTape x w odo cfg act R m).workNeg := by
      funext t; simp only [midTape, simTape_workHead, simTape_workNeg, Action.apply_workTapes]
      cases hw : (act.workTapes t).1 with
      | none =>
        by_cases h1 : cfg.workTapePos t = (m : ℤ) <;>
          by_cases h2 : cfg.workTapePos t = -(m : ℤ) - 1 <;> simp [h1, h2]
      | some s =>
        by_cases h1 : cfg.workTapePos t = -(m : ℤ) - 1
        · simp [h1, show -(m : ℤ) - 1 ≠ (m : ℤ) by omega, Function.update]
        · simp only [h1, ↓reduceIte, Function.update_of_ne (Ne.symm h1)]
          by_cases h2 : cfg.workTapePos t = (m : ℤ) <;> simp [h2]
    have hwHead : (fun t => match (simTape x w odo cfg R m).workHead t with
        | some true =>
          match (act.workTapes t).2 with
          | .zero => some true
          | .pos => fwdWC m t
          | .neg => if (simTape x w odo cfg R m).simInMark = 1 then some false else some true
        | some false =>
          match (act.workTapes t).2 with
          | .zero => some false
          | .neg => fwdWC m t
          | .pos => if (simTape x w odo cfg R m).simInMark = 1 then some true else some false
        | none => fwdWC m t) = (midTape x w odo cfg act R m).workHead := by
      funext t
      simp only [hMark1]
      rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨hnn, heq⟩ | ⟨hneg, heq⟩
      · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
        rw [hc] at heq
        cases hmv : (act.workTapes t).2 with
        | zero =>
          simp only [midTape, simTape_workHead, Action.apply_workTapePos, hmv, SignType.cast,
            add_zero, SignType.zero_eq_zero, needsBwd_zero, Bool.false_eq_true, ↓reduceIte, fwdWC]
          by_cases hcm : c = m <;> simp [heq, hcm, show (c : ℤ) ≠ -(m : ℤ) - 1 by omega]
        | pos =>
          simp only [midTape, simTape_workHead, Action.apply_workTapePos, hmv, SignType.cast,
            SignType.pos_eq_one, needsBwd_pos, show ¬ (cfg.workTapePos t < -1) by omega,
            decide_false, Bool.false_eq_true, ↓reduceIte, fwdWC, hc, hnn, true_and]
          by_cases hcm : c = m
          · subst hcm
            simp [heq, show (c : ℤ) + 1 ≠ (c : ℤ) by omega,
              show (c : ℤ) + 1 ≠ -(c : ℤ) - 1 by omega]
          · by_cases hcm1 : c + 1 = m
            · subst hcm1
              simp [heq, show (c : ℤ) ≠ (c : ℤ) + 1 by omega,
                show (c : ℤ) ≠ -1 + -(c : ℤ) - 1 by omega]
            · simp [heq, show (c : ℤ) ≠ (m : ℤ) by omega, show (c : ℤ) ≠ -(m : ℤ) - 1 by omega,
                hcm1, show (c : ℤ) + 1 ≠ (m : ℤ) by omega, show (c : ℤ) + 1 ≠ -(m : ℤ) - 1 by omega]
        | neg =>
          simp only [midTape, simTape_workHead, Action.apply_workTapePos, hmv, SignType.cast,
            SignType.neg_eq_neg_one, needsBwd_neg, fwdWC, hc, false_and,
            show ¬ (cfg.workTapePos t < 0) by omega, ↓reduceIte]
          by_cases hc0 : c = 0
          · subst hc0
            have hz0 : cfg.workTapePos t = 0 := by simpa using heq
            by_cases hm0 : m = 0
            · subst hm0; simp [hz0]
            · simp [hz0, show (0 : ℤ) ≠ (m : ℤ) by omega, show (0 : ℤ) ≠ -(m : ℤ) - 1 by omega,
                show (-1 : ℤ) ≠ (m : ℤ) by omega, show (-1 : ℤ) ≠ -(m : ℤ) - 1 by omega]
          · by_cases hcm : c = m
            · subst hcm; simp [heq, hc0]
            · simp [heq, hc0, show (c : ℤ) ≠ (m : ℤ) by omega, show (c : ℤ) ≠ -(m : ℤ) - 1 by omega]
      · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
        rw [hc] at heq
        cases hmv : (act.workTapes t).2 with
        | zero =>
          simp only [midTape, simTape_workHead, Action.apply_workTapePos, hmv, SignType.cast,
            add_zero, SignType.zero_eq_zero, needsBwd_zero, Bool.false_eq_true, ↓reduceIte, fwdWC]
          by_cases hcm : c = m
          · subst hcm; simp [heq, show -(c : ℤ) - 1 ≠ (c : ℤ) by omega]
          · simp [heq, show -(c : ℤ) - 1 ≠ (m : ℤ) by omega,
              show -(c : ℤ) - 1 ≠ -(m : ℤ) - 1 by omega]
        | neg =>
          simp only [midTape, simTape_workHead, Action.apply_workTapePos, hmv, SignType.cast,
            SignType.neg_eq_neg_one, needsBwd_neg, show ¬ (0 < cfg.workTapePos t) by omega,
            decide_false, Bool.false_eq_true, ↓reduceIte, fwdWC, hc,
            show ¬ (0 ≤ cfg.workTapePos t) by omega, false_and, hneg, true_and]
          by_cases hcm : c = m
          · subst hcm
            simp [heq, show -(c : ℤ) - 1 ≠ (c : ℤ) by omega,
              show -(c : ℤ) - 1 + -1 ≠ (c : ℤ) by omega,
              show -(c : ℤ) - 1 + -1 ≠ -(c : ℤ) - 1 by omega]
          · by_cases hcm1 : c + 1 = m
            · subst hcm1
              simp [heq, show -(c : ℤ) - 1 ≠ (c : ℤ) + 1 by omega,
                show -(c : ℤ) - 1 ≠ -1 + -(c : ℤ) - 1 by omega,
                show -1 + -(c : ℤ) - 1 ≠ (c : ℤ) + 1 by omega,
                show -(c : ℤ) - 1 + -1 = -1 + -(c : ℤ) - 1 by omega]
            · simp [heq, show -(c : ℤ) - 1 ≠ (m : ℤ) by omega,
                show -(c : ℤ) - 1 ≠ -(m : ℤ) - 1 by omega, hcm1,
                show -(c : ℤ) - 1 + -1 ≠ (m : ℤ) by omega,
                show -(c : ℤ) - 1 + -1 ≠ -(m : ℤ) - 1 by omega]
        | pos =>
          simp only [midTape, simTape_workHead, Action.apply_workTapePos, hmv, SignType.cast,
            SignType.pos_eq_one, needsBwd_pos, fwdWC, hc, false_and,
            show ¬ (0 ≤ cfg.workTapePos t) by omega, ↓reduceIte]
          by_cases hc0 : c = 0
          · subst hc0
            have hzm1 : cfg.workTapePos t = -1 := by simpa using heq
            by_cases hm0 : m = 0
            · subst hm0; simp [hzm1]
            · simp [hzm1, show (-1 : ℤ) ≠ -(m : ℤ) - 1 by omega, show (0 : ℤ) ≠ (m : ℤ) by omega,
                show (0 : ℤ) ≠ -(m : ℤ) - 1 by omega]
          · have hltm1 : -(c : ℤ) - 1 < -1 := by omega
            by_cases hcm : c = m
            · subst hcm; simp [heq, hltm1, hc0, show -(c : ℤ) - 1 ≠ (c : ℤ) by omega]
            · simp [heq, hltm1, show -(c : ℤ) - 1 ≠ (m : ℤ) by omega,
                show -(c : ℤ) - 1 ≠ -(m : ℤ) - 1 by omega]
    have hwC : (fun t => match (simTape x w odo cfg R m).workHead t, (act.workTapes t).2 with
        | some true, .pos => some true
        | some false, .neg => some false
        | _, _ => none) = fwdWC (m + 1) := by
      funext t
      rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨hnn, heq⟩ | ⟨hneg, heq⟩
      · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
        rw [hc] at heq
        cases hmv : (act.workTapes t).2 <;> by_cases hcm : c = m <;>
          simp [fwdWC, heq, cellOfInt_ofNat, hmv, hcm, show ¬ ((c : ℤ) < 0) by omega,
            show (c : ℤ) ≠ -(m : ℤ) - 1 by omega, show (c : ℤ) = (m : ℤ) ↔ c = m by omega]
      · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
        rw [hc] at heq
        cases hmv : (act.workTapes t).2 <;>
          (by_cases hcm : c = m
           · subst hcm
             simp [fwdWC, heq, cellOfInt_neg_sub_one, hmv,
               show -(c : ℤ) - 1 < 0 by omega, show -(c : ℤ) - 1 ≠ (c : ℤ) by omega,
               show -(c : ℤ) < 1 by omega]
           · simp [fwdWC, heq, cellOfInt_neg_sub_one, hmv, hcm,
               show -(c : ℤ) - 1 < 0 by omega, show -(c : ℤ) - 1 ≠ (m : ℤ) by omega,
               show (-(c : ℤ) - 1 = -(m : ℤ) - 1) ↔ c = m by omega])
    have hwL : (fun t => fwdWL m t || match (simTape x w odo cfg R m).workHead t,
        (act.workTapes t).2 with
        | some true, .neg => decide ((simTape x w odo cfg R m).simInMark ≠ 1)
        | some false, .pos => decide ((simTape x w odo cfg R m).simInMark ≠ 1)
        | _, _ => false) = fwdWL (m + 1) := by
      funext t
      simp only [ne_eq, hMark1]
      rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨hnn, heq⟩ | ⟨hneg, heq⟩
      · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
        rw [hc] at heq
        cases hmv : (act.workTapes t).2 with
        | zero => simp [fwdWL, heq, hmv]
        | pos =>
          simp [fwdWL, heq, hmv, show ¬ ((c : ℤ) < -1) by omega,
            show (c : ℤ) ≠ -(m : ℤ) - 1 by omega]
        | neg =>
          simp only [simTape_workHead, fwdWL, SignType.neg_eq_neg_one, needsBwd_neg, heq,
            cellOfInt_ofNat, hmv, show (c : ℤ) ≠ -(m : ℤ) - 1 by omega, ↓reduceIte]
          by_cases hc0 : c = 0
          · subst hc0; by_cases h0m : 0 = m <;> simp [h0m, show (0 : ℤ) = (m : ℤ) ↔ 0 = m by omega]
          · by_cases hcm : c = m
            · subst hcm; simp [hc0, show 0 < c by omega]
            · by_cases hlt : c < m <;> simp [hlt, show (c : ℤ) ≠ (m : ℤ) by omega,
                show 0 < c by omega, show (c < m + 1) ↔ c < m by omega]
      · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
        rw [hc] at heq
        cases hmv : (act.workTapes t).2 with
        | zero => simp [fwdWL, heq, hmv]
        | neg =>
          simp [fwdWL, heq, hmv, show ¬ (1 < -(c : ℤ)) by omega,
            show -(c : ℤ) - 1 ≠ (m : ℤ) by omega]
        | pos =>
          simp only [simTape_workHead, fwdWL, SignType.pos_eq_one, needsBwd_pos, heq,
            cellOfInt_neg_sub_one, hmv, show -(c : ℤ) - 1 ≠ (m : ℤ) by omega, ↓reduceIte]
          by_cases hc0 : c = 0
          · subst hc0
            by_cases h0m : 0 = m <;>
              simp [h0m, show (-1 : ℤ) = -(m : ℤ) - 1 ↔ 0 = m by omega]
          · by_cases hcm : c = m
            · subst hcm; simp [hc0, show -(c : ℤ) - 1 < -1 by omega]
            · by_cases hlt : c < m <;> simp [hlt,
                show -(c : ℤ) - 1 ≠ -(m : ℤ) - 1 by omega, show -(c : ℤ) - 1 < -1 by omega,
                show (c < m + 1) ↔ c < m by omega]
    refine Prod.ext (SimCell.ext ?_ rfl rfl rfl rfl rfl rfl hinHead hwPos hwNeg hwHead)
      (Prod.ext hinC (Prod.ext hinL (Prod.ext hwC hwL)))
    simp [midTape, updFwdCell_fst_inited, hm]
  have hfwdLoop : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨fwdTape 0, 0, .simFwd act out' (fwdInC 0) (fwdInL 0) (fwdWC 0) (fwdWL 0)⟩
      ⟨fwdTape (R + 1), R + 1, .simFwd act out' (fwdInC (R + 1)) (fwdInL (R + 1))
        (fwdWC (R + 1)) (fwdWL (R + 1))⟩ (R + 1) [] 0 := by
    simpa using bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun m => ⟨fwdTape m, m, .simFwd act out' (fwdInC m) (fwdInL m) (fwdWC m) (fwdWL m)⟩)
      (R + 1) 1 fun m hm => by
        have hstep := hfwdCell m (by omega)
        have hreadm : fwdTape m m = simTape x w odo cfg R m := by simp [fwdTape]
        apply bigDetSeg_step_plain B _ _
          (q' := .simFwd act out' (fwdInC (m + 1)) (fwdInL (m + 1)) (fwdWC (m + 1)) (fwdWL (m + 1)))
          (a' := midTape x w odo cfg act R m) (mv := .right)
        · apply simBigNTM_trans_singleton
          dsimp only
          rw [simTrans_simFwd, hreadm, hstep]
          simp [show m ≤ R by omega]
        · refine bigCfg_eq ?_ rfl rfl
          funext i; by_cases hi : i = m
          · subst hi; simp [fwdTape]; rfl
          · simp [hi, fwdTape, show (i < m) ↔ (i < m + 1) by omega]; rfl
        · rfl
        · rfl
  have hfwd0_tp : fwdTape 0 = simTape x w odo cfg R := by funext i; simp [fwdTape]
  have hfwd0_ic : fwdInC 0 = false := by simp [fwdInC]
  have hfwd0_il : fwdInL 0 = false := by simp [fwdInL]
  have hfwd0_wc : fwdWC 0 = fun _ => none := by funext t; simp [fwdWC]
  have hfwd0_wl : fwdWL 0 = fun _ => false := by funext t; simp [fwdWL]
  rw [hfwd0_tp, hfwd0_ic, hfwd0_il, hfwd0_wc, hfwd0_wl] at hfwdLoop
  -- Turn at R + 1 into simBwd at R
  let bwdInL (p : ℕ) : Bool :=
    decide (act.inputTape = .neg ∧ 0 < cfg.inputPos.val ∧ cfg.inputPos.val ≤ p)
  let bwdInC (p : ℕ) : Bool :=
    decide (act.inputTape = .neg ∧ 0 < cfg.inputPos.val ∧ cfg.inputPos.val = p + 1)
  let bwdWL (p : ℕ) (t : Fin k) : Bool :=
    decide (needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true ∧
      cellOfInt (cfg.workTapePos t) ≤ p)
  let bwdWC (p : ℕ) (t : Fin k) : Option Bool :=
    if needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true ∧
      cellOfInt (cfg.workTapePos t) = p + 1
    then some (decide (0 ≤ cfg.workTapePos t)) else none
  let bwdTape (p i : ℕ) : SimCell k d :=
    if i ≤ p then midTape x w odo cfg act R i else simTape x w odo cfg' (R + 1) i
  have hturn : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨fwdTape (R + 1), R + 1, .simFwd act out' (fwdInC (R + 1)) (fwdInL (R + 1))
        (fwdWC (R + 1)) (fwdWL (R + 1))⟩
      ⟨bwdTape R, R, .simBwd act.state out' (bwdInL R) (bwdInC R) (bwdWL R) (bwdWC R)⟩
      1 [] 0 := by
    have hstep := hfwdCell (R + 1) le_rfl
    have hreadR : fwdTape (R + 1) (R + 1) = simTape x w odo cfg R (R + 1) := by simp [fwdTape]
    have hInL_eq : fwdInL (R + 2) = bwdInL R := by
      have := cfg.inputPos.isLt
      simp [fwdInL, bwdInL, show (cfg.inputPos.val < R + 2) ↔ (cfg.inputPos.val ≤ R) by omega]
    have hInC_eq : bwdInC R = false := by
      have := cfg.inputPos.isLt; simp [bwdInC]; omega
    have hWL_eq : fwdWL (R + 2) = bwdWL R := by
      funext t; have := hH t
      simp [fwdWL, bwdWL, show (cellOfInt (cfg.workTapePos t) < R + 2) ↔
        (cellOfInt (cfg.workTapePos t) ≤ R) by omega]
    have hWC_eq : bwdWC R = fun _ => none := by
      funext t; have := hH t; simp [bwdWC]; omega
    apply bigDetSeg_step_plain B _ _
      (q' := .simBwd act.state out' (bwdInL R) (bwdInC R) (bwdWL R) (bwdWC R))
      (a' := midTape x w odo cfg act R (R + 1)) (mv := .left)
    · apply simBigNTM_trans_singleton
      dsimp only
      rw [simTrans_simFwd, hreadR, hstep]
      simp [show ¬ R + 1 ≤ R by omega, hInL_eq, hInC_eq, hWL_eq, hWC_eq]
    · refine bigCfg_eq ?_ (by simp) rfl
      funext i
      by_cases hi : i = R + 1
      · subst hi
        simp only [↓reduceIte, bwdTape, show ¬ R + 1 ≤ R by omega, midTape, hstepEq]
        have hlt := cfg.inputPos.isLt
        congr 1
        · by_cases hn : act.inputTape = .neg ∧ 0 < cfg.inputPos.val
          · simp [hn, Action.apply_inputPos]; omega
          · simp only [hn, ↓reduceIte]; rfl
        · funext t; have ht := hH t
          by_cases hb : needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true
          · simp only [hb, ↓reduceIte]
            rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨hnn, heq⟩ | ⟨hneg, heq⟩
            · have hmv : (act.workTapes t).2 = .neg ∧ 0 < cfg.workTapePos t := by
                rw [needsBwd_eq_true_iff] at hb
                rcases hb with ⟨h1, h2⟩ | ⟨h1, _⟩
                · exact ⟨h2, h1⟩
                · omega
              simp [Action.apply_workTapePos, hmv.1, SignType.cast,
                show cfg.workTapePos t ≠ (R : ℤ) + 1 by omega,
                show cfg.workTapePos t ≠ -1 + -(R : ℤ) - 1 by omega,
                show cfg.workTapePos t + -1 ≠ (R : ℤ) + 1 by omega,
                show cfg.workTapePos t + -1 ≠ -1 + -(R : ℤ) - 1 by omega]
            · have hmv : (act.workTapes t).2 = .pos ∧ cfg.workTapePos t < -1 := by
                rw [needsBwd_eq_true_iff] at hb
                rcases hb with ⟨h1, _⟩ | ⟨h1, h2⟩
                · omega
                · exact ⟨h2, h1⟩
              simp [Action.apply_workTapePos, hmv.1, SignType.cast,
                show cfg.workTapePos t ≠ (R : ℤ) + 1 by omega,
                show cfg.workTapePos t ≠ -1 + -(R : ℤ) - 1 by omega,
                show cfg.workTapePos t + 1 ≠ (R : ℤ) + 1 by omega,
                show cfg.workTapePos t + 1 ≠ -1 + -(R : ℤ) - 1 by omega]
          · simp only [hb]; rfl
      · by_cases hle : i ≤ R
        · simp [hi, hle, fwdTape, bwdTape, show i < R + 1 by omega]; rfl
        · have hgt : R + 1 < i := by omega
          have hlt := cfg.inputPos.isLt
          have hlt' := (act.apply cfg).inputPos.isLt
          apply SimCell.ext
          all_goals try (simp [hi, hle, fwdTape, bwdTape, show ¬ i < R + 1 by omega, hstepEq,
            show ¬ i ≤ R + 1 by omega]; done)
          · simp [hi, hle, fwdTape, bwdTape, show ¬ i < R + 1 by omega, hstepEq,
              Action.apply_inputPos, show i ≠ cfg.inputPos.val by omega,
              show i ≠ (moveInputPos cfg.inputPos act.inputTape).val by
                change i ≠ (act.apply cfg).inputPos.val; omega]
          · funext t; have ht := hH t
            rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨_, heq⟩ | ⟨_, heq⟩ <;>
              cases ha : (act.workTapes t).1 <;>
              simp [hi, hle, fwdTape, bwdTape, show ¬ i < R + 1 by omega, hstepEq,
                Action.apply_workTapes, ha, Function.update,
                show (i : ℤ) ≠ cfg.workTapePos t by omega]
          · funext t; have ht := hH t
            rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨_, heq⟩ | ⟨_, heq⟩ <;>
              cases ha : (act.workTapes t).1 <;>
              simp [hi, hle, fwdTape, bwdTape, show ¬ i < R + 1 by omega, hstepEq,
                Action.apply_workTapes, ha, Function.update,
                show -(i : ℤ) - 1 ≠ cfg.workTapePos t by omega]
          · funext t; have ht := hH t
            rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨_, heq⟩ | ⟨_, heq⟩ <;>
              cases ha : (act.workTapes t).2 <;>
              simp [hi, hle, fwdTape, bwdTape, show ¬ i < R + 1 by omega, hstepEq,
                Action.apply_workTapePos, ha, SignType.cast,
                show cfg.workTapePos t ≠ (i : ℤ) by omega,
                show cfg.workTapePos t ≠ -(i : ℤ) - 1 by omega,
                show cfg.workTapePos t + -1 ≠ (i : ℤ) by omega,
                show cfg.workTapePos t + -1 ≠ -(i : ℤ) - 1 by omega,
                show cfg.workTapePos t + 1 ≠ (i : ℤ) by omega,
                show cfg.workTapePos t + 1 ≠ -(i : ℤ) - 1 by omega]
    · rfl
    · rfl
  -- Pass 2b: simBwd sweep R -> 0
  have hbwdCell : ∀ p ≤ R,
      let res := updBwdCell (midTape x w odo cfg act R p) (bwdInL p) (bwdInC p) (bwdWL p) (bwdWC p)
      res.1 = simTape x w odo cfg' (R + 1) p ∧
      (0 < p → res.2.1 = bwdInL (p - 1) ∧ res.2.2.1 = bwdInC (p - 1) ∧
        res.2.2.2.1 = bwdWL (p - 1) ∧ res.2.2.2.2 = bwdWC (p - 1)) := by
    intro p hp
    have hInStep : (if (bwdInL p && (midTape x w odo cfg act R p).simInHead) = true then false
        else if bwdInC p = true then true else (midTape x w odo cfg act R p).simInHead) =
        (simTape x w odo cfg' (R + 1) p).simInHead := by
      simp only [midTape, bwdInL, bwdInC, hstepEq]
      by_cases hn : act.inputTape = .neg ∧ 0 < cfg.inputPos.val
      · simp only [hn, ↓reduceIte, true_and]
        have hmv : (moveInputPos cfg.inputPos act.inputTape).val = cfg.inputPos.val - 1 := by
          rw [hn.1]
          exact congrArg Fin.val
            (moveInputPos_neg_of_ne_left cfg.inputPos (fun hz => by rw [hz] at hn; simp at hn))
        by_cases h1 : cfg.inputPos.val = p
        · simp [h1, Action.apply_inputPos, hmv, show p ≠ p - 1 by omega]
        · by_cases h2 : cfg.inputPos.val = p + 1
          · simp [h2, Action.apply_inputPos, hmv]
          · simp [Ne.symm h1, h2, Action.apply_inputPos, hmv,
              show p ≠ cfg.inputPos.val - 1 by omega]
      · have hn1 : ¬ (act.inputTape = .neg ∧ 0 < cfg.inputPos.val ∧ cfg.inputPos.val ≤ p) :=
          fun h => hn ⟨h.1, h.2.1⟩
        have hn2 : ¬ (act.inputTape = .neg ∧ 0 < cfg.inputPos.val ∧ cfg.inputPos.val = p + 1) :=
          fun h => hn ⟨h.1, h.2.1⟩
        simp only [hn, hn1, hn2, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
    have hwStep : (fun t =>
        if (bwdWL p t && ((midTape x w odo cfg act R p).workHead t).isSome) = true
        then none
        else match bwdWC p t with
          | some s => some s
          | none => (midTape x w odo cfg act R p).workHead t) =
        (simTape x w odo cfg' (R + 1) p).workHead := by
      funext t
      simp only [midTape, bwdWL, bwdWC, hstepEq]
      by_cases hb : needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true
      · simp only [hb, ↓reduceIte, true_and]
        rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨hnn, heq⟩ | ⟨hneg, heq⟩
        · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
          rw [hc] at heq ⊢
          have hmv : (act.workTapes t).2 = .neg ∧ 0 < c := by
            rw [needsBwd_eq_true_iff] at hb
            rcases hb with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact ⟨h2, by omega⟩
            · omega
          by_cases h1 : c = p
          · subst h1
            simp [heq, Action.apply_workTapePos, hmv.1, SignType.cast,
              show (c : ℤ) + -1 ≠ (c : ℤ) by omega, show (c : ℤ) + -1 ≠ -(c : ℤ) - 1 by omega]
          · by_cases h2 : c = p + 1
            · subst h2
              simp [heq, Action.apply_workTapePos, hmv.1, SignType.cast,
                show (p : ℤ) + 1 ≠ (p : ℤ) by omega, show (p : ℤ) + 1 ≠ -(p : ℤ) - 1 by omega,
                show (0 : ℤ) ≤ (p : ℤ) + 1 by omega]
            · simp [heq, Action.apply_workTapePos, hmv.1, SignType.cast, h2,
                show (c : ℤ) ≠ (p : ℤ) by omega, show (c : ℤ) ≠ -(p : ℤ) - 1 by omega,
                show (c : ℤ) + -1 ≠ (p : ℤ) by omega, show (c : ℤ) + -1 ≠ -(p : ℤ) - 1 by omega]
        · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
          rw [hc] at heq ⊢
          have hmv : (act.workTapes t).2 = .pos ∧ 0 < c := by
            rw [needsBwd_eq_true_iff] at hb
            rcases hb with ⟨h1, _⟩ | ⟨h1, h2⟩
            · omega
            · exact ⟨h2, by omega⟩
          by_cases h1 : c = p
          · subst h1
            simp [heq, Action.apply_workTapePos, hmv.1, SignType.cast,
              show c ≠ 0 by omega, show -(c : ℤ) - 1 ≠ (c : ℤ) by omega,
              show -(c : ℤ) ≠ -(c : ℤ) - 1 by omega]
          · by_cases h2 : c = p + 1
            · subst h2
              simp [heq, Action.apply_workTapePos, hmv.1, SignType.cast]
              simp [show ¬ ((1 : ℤ) + (p : ℤ) ≤ -1) by omega,
                show (-1 : ℤ) + -(p : ℤ) = -(p : ℤ) - 1 by omega,
                show -(p : ℤ) - 1 ≠ (p : ℤ) by omega]
            · simp [heq, Action.apply_workTapePos, hmv.1, SignType.cast, h2,
                show -(c : ℤ) - 1 ≠ (p : ℤ) by omega, show -(c : ℤ) - 1 ≠ -(p : ℤ) - 1 by omega,
                show -(c : ℤ) ≠ (p : ℤ) by omega, show -(c : ℤ) ≠ -(p : ℤ) - 1 by omega]
      · have hbf : needsBwd (cfg.workTapePos t) (act.workTapes t).2 = false :=
          Bool.eq_false_iff.mpr hb
        simp [hbf]
    refine ⟨?_, fun hp0 => ?_⟩
    · exact SimCell.ext rfl rfl rfl rfl rfl rfl rfl hInStep
        (by simp [updBwdCell_fst_workPos, midTape, hstepEq])
        (by simp [updBwdCell_fst_workNeg, midTape, hstepEq]) hwStep
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [updBwdCell_snd_inL, midTape, bwdInL]
        by_cases hn : act.inputTape = .neg ∧ 0 < cfg.inputPos.val
        · simp only [hn, ↓reduceIte, true_and]
          by_cases h1 : cfg.inputPos.val = p
          · subst h1; simp [show ¬ (cfg.inputPos.val ≤ cfg.inputPos.val - 1) by omega]
          · by_cases hle : cfg.inputPos.val ≤ p <;>
              simp [h1, Ne.symm h1, hle, show (cfg.inputPos.val ≤ p - 1) ↔
                (cfg.inputPos.val ≤ p ∧ cfg.inputPos.val ≠ p) by omega]
        · by_cases hneg : act.inputTape = .neg
          · have h0 : cfg.inputPos.val = 0 := by
              have : ¬ 0 < cfg.inputPos.val := fun h => hn ⟨hneg, h⟩; omega
            simp [hneg, h0]
          · have hneg' : act.inputTape ≠ -1 := hneg
            simp [hneg']
      · simp only [updBwdCell_snd_inC, midTape, bwdInL, bwdInC]
        by_cases hn : act.inputTape = .neg ∧ 0 < cfg.inputPos.val
        · simp only [hn, ↓reduceIte, true_and]
          by_cases h1 : cfg.inputPos.val = p
          · subst h1; simp [show cfg.inputPos.val - 1 + 1 = cfg.inputPos.val by omega]
          · simp [h1, Ne.symm h1, show p - 1 + 1 = p by omega]
        · by_cases hneg : act.inputTape = .neg
          · have h0 : cfg.inputPos.val = 0 := by
              have : ¬ 0 < cfg.inputPos.val := fun h => hn ⟨hneg, h⟩; omega
            simp [hneg, h0]
          · have hneg' : act.inputTape ≠ -1 := hneg
            simp [hneg']
      · funext t; simp only [updBwdCell_snd_wL, midTape, bwdWL]
        by_cases hb : needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true
        · simp only [hb, ↓reduceIte, true_and]
          rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨hnn, heq⟩ | ⟨hneg, heq⟩
          · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
            rw [hc] at heq ⊢
            by_cases h1 : c = p
            · subst h1; simp [heq, show ¬ (c ≤ c - 1) by omega]
            · by_cases hle : c ≤ p <;>
                simp [heq, h1, hle, show (c : ℤ) ≠ (p : ℤ) by omega,
                  show (c : ℤ) ≠ -(p : ℤ) - 1 by omega,
                  show (c ≤ p - 1) ↔ (c ≤ p ∧ c ≠ p) by omega]
          · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
            rw [hc] at heq ⊢
            by_cases h1 : c = p
            · subst h1
              simp [heq, show -(c : ℤ) - 1 ≠ (c : ℤ) by omega, show ¬ (c ≤ c - 1) by omega]
            · by_cases hle : c ≤ p <;>
                simp [heq, h1, hle, show -(c : ℤ) - 1 ≠ (p : ℤ) by omega,
                  show -(c : ℤ) - 1 ≠ -(p : ℤ) - 1 by omega,
                  show (c ≤ p - 1) ↔ (c ≤ p ∧ c ≠ p) by omega]
        · have hb1 : ¬ (needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true ∧
              cellOfInt (cfg.workTapePos t) ≤ p) := fun h => hb h.1
          have hb2 : ¬ (needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true ∧
              cellOfInt (cfg.workTapePos t) ≤ p - 1) := fun h => hb h.1
          simp [hb1, hb2]
      · funext t; simp only [updBwdCell_snd_wC, midTape, bwdWL, bwdWC]
        by_cases hb : needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true
        · simp only [hb, ↓reduceIte, true_and]
          rcases int_eq_cellOfInt (cfg.workTapePos t) with ⟨hnn, heq⟩ | ⟨hneg, heq⟩
          · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
            rw [hc] at heq ⊢
            by_cases h1 : c = p
            · subst h1; simp [heq, show c - 1 + 1 = c by omega]
            · simp [heq, show (c : ℤ) ≠ (p : ℤ) by omega,
                show (c : ℤ) ≠ -(p : ℤ) - 1 by omega, show p - 1 + 1 = p by omega, h1]
          · obtain ⟨c, hc⟩ : ∃ c, cellOfInt (cfg.workTapePos t) = c := ⟨_, rfl⟩
            rw [hc] at heq ⊢
            by_cases h1 : c = p
            · subst h1
              simp [heq, show -(c : ℤ) - 1 ≠ (c : ℤ) by omega, show c - 1 + 1 = c by omega]; omega
            · simp [heq, show -(c : ℤ) - 1 ≠ (p : ℤ) by omega,
                show -(c : ℤ) - 1 ≠ -(p : ℤ) - 1 by omega, show p - 1 + 1 = p by omega, h1]
        · have hb1 : ¬ (needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true ∧
              cellOfInt (cfg.workTapePos t) ≤ p) := fun h => hb h.1
          have hb2 : ¬ (needsBwd (cfg.workTapePos t) (act.workTapes t).2 = true ∧
              cellOfInt (cfg.workTapePos t) = p - 1 + 1) := fun h => hb h.1
          simp only [hb1, hb2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hbwdLoop : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨bwdTape R, R, .simBwd act.state out' (bwdInL R) (bwdInC R) (bwdWL R) (bwdWC R)⟩
      ⟨bwdTape 0, 0, .simBwd act.state out' (bwdInL 0) (bwdInC 0) (bwdWL 0) (bwdWC 0)⟩
      R [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun j => ⟨bwdTape (R - j), R - j,
        .simBwd act.state out' (bwdInL (R - j)) (bwdInC (R - j)) (bwdWL (R - j)) (bwdWC (R - j))⟩)
      R 1 fun j hj => by
        have hp : R - j ≤ R := by omega
        have hp0 : 0 < R - j := by omega
        obtain ⟨hcell, hrest⟩ := hbwdCell (R - j) hp
        obtain ⟨hinL', hinC', hwL', hwC'⟩ := hrest hp0
        have hsub : R - j - 1 = R - (j + 1) := by omega
        have hreadp : bwdTape (R - j) (R - j) = midTape x w odo cfg act R (R - j) := by
          simp [bwdTape]
        apply bigDetSeg_step_plain B _ _
          (q' := .simBwd act.state out' (bwdInL (R - (j + 1))) (bwdInC (R - (j + 1)))
            (bwdWL (R - (j + 1))) (bwdWC (R - (j + 1))))
          (a' := simTape x w odo cfg' (R + 1) (R - j)) (mv := .left)
        · apply simBigNTM_trans_singleton
          dsimp only
          have hm1 : (midTape x w odo cfg act R (R - j)).simInMark ≠ 1 := by
            simp only [midTape, simTape_simInMark, show R - j ≠ 0 by omega, ↓reduceIte]
            split_ifs <;> omega
          simp [simTrans_simBwd, hreadp, hcell, hinL', hinC', hwL', hwC', hsub, hm1]
        · refine bigCfg_eq ?_ (by simp; omega) rfl
          funext i; by_cases hi : i = R - j
          · subst hi; simp [bwdTape, show ¬ R - j ≤ R - (j + 1) by omega]; rfl
          · simp [hi, bwdTape, show (i ≤ R - j) ↔ (i ≤ R - (j + 1)) by omega]; rfl
        · rfl
        · rfl
    simpa using h
  have hbwdEnd : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨bwdTape 0, 0, .simBwd act.state out' (bwdInL 0) (bwdInC 0) (bwdWL 0) (bwdWC 0)⟩
      endCfg 1 [] 0 := by
    obtain ⟨hcell, _⟩ := hbwdCell 0 (Nat.zero_le R)
    have hread0 : bwdTape 0 0 = midTape x w odo cfg act R 0 := by simp [bwdTape]
    have hmark0 : (midTape x w odo cfg act R 0).simInMark = 1 := by simp [midTape]
    have htpFin : (fun i => if i = 0 then simTape x w odo cfg' (R + 1) 0 else bwdTape 0 i) =
        simTape x w odo cfg' (R + 1) := by
      funext i; by_cases hi : i = 0
      · subst hi; simp
      · simp [hi, bwdTape]
    have hst : cfg'.state = act.state := by rw [hstepEq]; rfl
    cases hq' : act.state with
    | some q' =>
      apply bigDetSeg_step_plain B _ _ (q' := .simRead q' none (fun _ => none) out')
        (a' := simTape x w odo cfg' (R + 1) 0) (mv := .stay)
      · apply simBigNTM_trans_singleton; dsimp only
        simp [simTrans_simBwd, hread0, hcell, hmark0]
      · simp only [endCfg, hst, hq']; exact bigCfg_eq htpFin rfl rfl
      · rfl
      · rfl
    | none =>
      by_cases houtEq : out' = .one true
      · by_cases hlm : loopMode = true
        · apply bigDetSeg_step_plain B _ _ (q' := .roundDone)
            (a' := simTape x w odo cfg' (R + 1) 0) (mv := .stay)
          · apply simBigNTM_trans_singleton; dsimp only
            simp [simTrans_simBwd, hread0, hcell, hmark0, houtEq, hlm]
          · simp only [endCfg, hst, hq', houtEq, hlm, ↓reduceIte]; exact bigCfg_eq htpFin rfl rfl
          · rfl
          · rfl
        · apply bigDetSeg_step_plain B _ _ (q' := .loopForever)
            (a' := simTape x w odo cfg' (R + 1) 0) (mv := .stay)
          · apply simBigNTM_trans_singleton; dsimp only
            simp [simTrans_simBwd, hread0, hcell, hmark0, houtEq, hlm]
          · simp only [endCfg, hst, hq', houtEq, hlm, ↓reduceIte]; exact bigCfg_eq htpFin rfl rfl
          · rfl
          · rfl
      · apply bigDetSeg_step_plain B _ _ (q' := .halt)
          (a' := simTape x w odo cfg' (R + 1) 0) (mv := .stay)
        · apply simBigNTM_trans_singleton; dsimp only
          simp [simTrans_simBwd, hread0, hcell, hmark0, houtEq]
        · simp only [endCfg, hst, hq', houtEq, ↓reduceIte]; exact bigCfg_eq htpFin rfl rfl
        · rfl
        · rfl
  exact bigDetSeg_mono (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans
    (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans hread htrig) hrewUpd) hstartFwd)
      hfwdLoop) hturn) hbwdLoop) hbwdEnd) (by omega)

/-- Simulating a tidy `MultiTapeTM` run on `frame x ++ w` of time `≤ T` reaches `roundDone`,
`loopForever`, or `halt` deterministically in `≤ T * (4 * (L + 1 + T) + 8)` steps. -/
theorem sim_full_run {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x w : List Bool) (odo : Fin d → ℕ) (res : Bool) (T S : ℕ)
    (hcomp : tm.ComputesTidilyInTimeAndSpace (frame x ++ w) (encBool res) T S) :
    let B := simBigNTM hd tm loopMode
    let L := (frame x ++ w).length
    ∃ τ ≤ T, ∃ cfgEnd : Cfg k Bool State (frame x ++ w),
      cfgEnd = wordsCfg (frame x ++ w) none (fun _ => []) [res] ∧
      BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
        ⟨simTape x w odo (Cfg.init tm.q₀ (frame x ++ w)) (L + 1), 0,
          .simRead tm.q₀ none (fun _ => none) .empty⟩
        ⟨simTape x w odo cfgEnd (L + 1 + τ), 0,
          if res = true then (if loopMode then .roundDone else .loopForever) else .halt⟩
        (T * (4 * (L + 1 + T) + 8)) [] 0 := by
  intro B L
  obtain ⟨p, hpHead, hpLast, hpTime, _⟩ := MultiTapeTM.computesTidily_iff.mp hcomp
  let c0 : Cfg k Bool State (frame x ++ w) := Cfg.init tm.q₀ (frame x ++ w)
  have hhead : p.head = c0 := hpHead.trans (Cfg.init_eq_wordsCfg tm.q₀ _).symm
  have hlast : tm.runFrom c0 p.length = wordsCfg (frame x ++ w) none (fun _ => []) [res] := by
    rw [← hhead, ← MultiTapeTM.runPath_last_eq_runFrom, hpLast]; rfl
  have hex : ∃ s, (tm.runFrom c0 s).state = none :=
    ⟨p.length, by rw [hlast]; rfl⟩
  let τ := Nat.find hex
  have hτ_halt : (tm.runFrom c0 τ).state = none := Nat.find_spec hex
  have hτ_le : τ ≤ p.length := Nat.find_min' hex (by rw [hlast]; rfl)
  have hτ_pos : 0 < τ := by
    by_contra h0; have : τ = 0 := by omega
    have hrf0 : tm.runFrom c0 0 = c0 := rfl
    rw [this, hrf0] at hτ_halt; simp [c0] at hτ_halt
  have hτ_out : (tm.runFrom c0 τ).output = [res] := by
    have hEq := MultiTapeTM.runFrom_eq_of_halt tm c0 hτ_le hτ_halt
    rw [hlast] at hEq; exact congrArg Cfg.output hEq.symm
  have hHbound : ∀ s, ∀ t : Fin k, cellOfInt ((tm.runFrom c0 s).workTapePos t) ≤ L + 1 + s := by
    intro s; induction s with
    | zero => intro t; change cellOfInt (c0.workTapePos t) ≤ _; simp [c0]
    | succ s ih =>
      intro t
      rw [MultiTapeTM.runFrom_succ]
      by_cases hst : (tm.runFrom c0 s).state = none
      · rw [MultiTapeTM.step_of_halt hst]; exact (ih t).trans (by omega)
      · obtain ⟨qs, hqs⟩ := Option.ne_none_iff_exists'.mp hst
        rw [MultiTapeTM.step_workTapePos_of_state hqs t]
        exact (cellOfInt_add_sign_le _ _).trans (by have := ih t; omega)
  have hlive : ∀ s < τ, ∃ qs, (tm.runFrom c0 s).state = some qs := fun s hs =>
    Option.ne_none_iff_exists'.mp (Nat.find_min hex hs)
  let cfgAt (s : ℕ) : BigCfg B :=
    match (tm.runFrom c0 s).state with
    | some qs => ⟨simTape x w odo (tm.runFrom c0 s) (L + 1 + s), 0,
        .simRead qs none (fun _ => none) (OutBuf.ofList (tm.runFrom c0 s).output)⟩
    | none =>
      if OutBuf.ofList (tm.runFrom c0 s).output = .one true then
        if loopMode then ⟨simTape x w odo (tm.runFrom c0 s) (L + 1 + s), 0, .roundDone⟩
        else ⟨simTape x w odo (tm.runFrom c0 s) (L + 1 + s), 0, .loopForever⟩
      else ⟨simTape x w odo (tm.runFrom c0 s) (L + 1 + s), 0, .halt⟩
  have hloop : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (cfgAt 0) (cfgAt τ) (τ * (4 * (L + 1 + T) + 8)) [] 0 :=
    bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      cfgAt τ (4 * (L + 1 + T) + 8) fun s hs => by
      obtain ⟨qs, hqs⟩ := hlive s hs
      have hst := sim_one_step hd tm loopMode x w odo (tm.runFrom c0 s) qs (L + 1 + s)
        hqs (by omega) (hHbound s)
      have hsucc : tm.step (tm.runFrom c0 s) = tm.runFrom c0 (s + 1) :=
        (MultiTapeTM.runFrom_succ c0 s).symm
      have hsT : s ≤ T := le_trans (le_of_lt hs) (hτ_le.trans hpTime)
      exact bigDetSeg_mono (by simpa only [cfgAt, hqs, hsucc, Nat.add_assoc] using hst) (by omega)
  have h0eq : cfgAt 0 = ⟨simTape x w odo c0 (L + 1), 0,
      .simRead tm.q₀ none (fun _ => none) .empty⟩ := by
    have hrf0 : tm.runFrom c0 0 = c0 := rfl
    simp only [cfgAt, hrf0, Nat.add_zero]
    simp [c0]
  have hτeq : cfgAt τ = ⟨simTape x w odo (tm.runFrom c0 τ) (L + 1 + τ), 0,
      if res = true then (if loopMode then .roundDone else .loopForever) else .halt⟩ := by
    simp only [cfgAt, hτ_halt, hτ_out]
    cases res <;> cases loopMode <;> simp
  refine ⟨τ, hτ_le.trans hpTime, tm.runFrom c0 τ, ?_, ?_⟩
  · have hEq := MultiTapeTM.runFrom_eq_of_halt tm c0 hτ_le hτ_halt
    exact hEq.symm.trans hlast
  · rw [h0eq, hτeq] at hloop
    exact bigDetSeg_mono hloop (Nat.mul_le_mul_right _ (hτ_le.trans hpTime))



/-! ### Phase-4 Clear and Increment Segment (for `TFNP₁`) -/

/-- After an accepted tidy `TFNP₁` round `n`, `.roundDone` emits one round-done marker, clears all
simulation tracks while preserving `orig`, appends one `true` to `orig`, and reaches
`B.initCfg (List.replicate (n + 1) true)`. -/
theorem phase4_next_round {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (n : ℕ) (w : List Bool)
    (odo : Fin d → ℕ) (hodo : ∀ j, odo j ≤ n + 1)
    (cfgEnd : Cfg k Bool State (frame (List.replicate n true) ++ w))
    (hcfgEnd : cfgEnd = wordsCfg (frame (List.replicate n true) ++ w) none (fun _ => []) [true])
    (R : ℕ) (hR : (frame (List.replicate n true) ++ w).length + 1 ≤ R) :
    let B := simBigNTM hd tm true
    BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
      ⟨simTape (List.replicate n true) w odo cfgEnd R, 0, .roundDone⟩
      (B.initCfg (List.replicate (n + 1) true)) (2 * R + 2 * n + 10) [] 1 := by
  intro B
  let x := List.replicate n true
  change (frame x ++ w).length + 1 ≤ R at hR
  have hRn : n + 2 ≤ R := by
    have : (frame x ++ w).length = 2 * n + 1 + w.length := by simp [x]
    omega
  let tpC (m i : ℕ) : SimCell k d :=
    if i = 0 then { blankSimCell k d with orig := x[0]?, simInMark := 1 }
    else if i < m then { blankSimCell k d with orig := x[i]? }
    else simTape x w odo cfgEnd R i
  have hrd : BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
      ⟨simTape x w odo cfgEnd R, 0, .roundDone⟩ ⟨tpC 1, 1, .clearScan⟩ 1 [] 1 := by
    have h := bigDetSeg_step B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
      (c₁ := ⟨simTape x w odo cfgEnd R, 0, .roundDone⟩) (c₂ := ⟨tpC 1, 1, .clearScan⟩)
      (q' := .clearScan)
      (a' := { blankSimCell k d with orig := (simTape x w odo cfgEnd R 0).orig, simInMark := 1 })
      (mv := .right) rfl (by
        refine bigCfg_eq ?_ rfl rfl
        funext i; by_cases hi : i = 0
        · subst hi; simp [tpC]; rfl
        · simp [hi, tpC, show ¬ i < 1 by omega]; rfl)
    exact h
  have hblankF : (blankSimCell k d).odo = (fun _ => false) ∧
      (blankSimCell k d).workPos = (fun _ => none) ∧
      (blankSimCell k d).workNeg = (fun _ => none) ∧
      (blankSimCell k d).workHead = (fun _ => none) := ⟨rfl, rfl, rfl, rfl⟩
  have hclr : BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
      ⟨tpC 1, 1, .clearScan⟩ ⟨tpC (R + 1), R + 1, .clearScan⟩ R [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
      (fun t => ⟨tpC (1 + t), 1 + t, .clearScan⟩) R 1 fun t ht => by
      apply bigDetSeg_step_plain B _ _ (q' := .clearScan)
        (a' := { blankSimCell k d with orig := x[1 + t]? }) (mv := .right)
      · apply simBigNTM_trans_singleton; simp [tpC, show 1 + t ≤ R by omega, hblankF]
      · refine bigCfg_eq ?_ (by simp; omega) rfl
        funext i; by_cases hi : i = 1 + t
        · subst hi; simp [tpC]; rfl
        · simp [hi, tpC, show (i < 1 + t) ↔ (i < 1 + (t + 1)) by omega]; rfl
      · rfl
      · rfl
    simpa [show 1 + R = R + 1 by omega] using h
  have hclrEnd : BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
      ⟨tpC (R + 1), R + 1, .clearScan⟩ ⟨tpC (R + 1), R, .clearRew⟩
      1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .clearRew) (a' := tpC (R + 1) (R + 1)) (mv := .left)
    · apply simBigNTM_trans_singleton; simp [tpC]
    · exact bigCfg_eq fun_update_self_sym (by simp) rfl
    · rfl
    · rfl
  let tpClean : ℕ → SimCell k d := fun i =>
    if i = 0 then { blankSimCell k d with orig := x[0]?, simInMark := 1 }
    else { blankSimCell k d with orig := x[i]? }
  have htpEq : tpC (R + 1) = tpClean := by
    funext i
    by_cases h0 : i = 0
    · subst h0; simp [tpC, tpClean]
    · by_cases hlt : i < R + 1
      · simp [h0, hlt, tpC, tpClean]
      · have hgt : R < i := by omega
        have hL : (frame x ++ w).length + 1 < i := by omega
        have hL2 : 2 * x.length + 1 + w.length + 1 < i := by simp at hL; omega
        have h1val : (cfgEnd.inputPos : ℕ) = 1 := by
          rw [hcfgEnd]; simp only [wordsCfg]
          change 1 % ((frame x ++ w).length + 2) = 1
          exact Nat.mod_eq_of_lt (by omega)
        apply SimCell.ext
        all_goals try (simp [h0, hlt, tpC, tpClean, show ¬ i ≤ R by omega,
          show ¬ i < x.length by simp [x]; omega,
          show i ≠ x.length + 1 by simp [x]; omega,
          show ¬ (1 ≤ i ∧ i ≤ 2 * x.length + 1 + w.length) by omega,
          show i ≠ 2 * x.length + 1 + w.length + 1 by omega,
          show i ≠ cfgEnd.inputPos.val by omega]; done)
        · funext j; have := hodo j
          simp [h0, hlt, tpC, tpClean, show i ≠ odo j by omega]
        · funext t; simp [h0, hlt, tpC, tpClean, hcfgEnd, wordsCfg]
        · funext t; simp [h0, hlt, tpC, tpClean, hcfgEnd, wordsCfg]
        · funext t; simp [h0, hlt, tpC, tpClean, hcfgEnd, wordsCfg,
            show (0 : ℤ) ≠ (i : ℤ) by omega, show (0 : ℤ) ≠ -(i : ℤ) - 1 by omega]
  rw [htpEq] at hclr hclrEnd
  have hrew : BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
      ⟨tpClean, R, .clearRew⟩ ⟨tpClean, 0, .clearRew⟩ R [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
      (fun t => ⟨tpClean, R - t, .clearRew⟩) R 1 fun t ht => by
      apply bigDetSeg_step_plain B _ _ (q' := .clearRew) (a' := tpClean (R - t)) (mv := .left)
      · apply simBigNTM_trans_singleton; simp [tpClean, show R - t ≠ 0 by omega]
      · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
      · rfl
      · rfl
    simpa using h
  have hrewEnd : BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
      ⟨tpClean, 0, .clearRew⟩ ⟨tpClean, 0, .incOrigScan⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .incOrigScan) (a' := tpClean 0) (mv := .stay)
    · apply simBigNTM_trans_singleton; simp [tpClean]
    · exact bigCfg_eq fun_update_self_sym rfl rfl
    · rfl
    · rfl
  have hinc : BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
      ⟨tpClean, 0, .incOrigScan⟩
      (B.initCfg (List.replicate (n + 1) true)) (2 * n + 3) [] 0 := by
    cases n with
    | zero =>
      refine bigDetSeg_mono (b₁ := 1) ?_ (by omega)
      apply bigDetSeg_step_plain B _ _ (q' := .p1Start)
        (a' := { blankSimCell k d with orig := some true }) (mv := .stay)
      · apply simBigNTM_trans_singleton; simp [tpClean, x, hblankF]
      · refine bigCfg_eq ?_ rfl rfl
        funext i; by_cases h0 : i = 0
        · subst h0; apply SimCell.ext <;> simp [B, hblankF]
        · dsimp only; rw [BigNTM.initTape_of_ge _ _ (by simp; omega)]
          apply SimCell.ext <;> simp [h0, tpClean, x, B]
      · rfl
      · rfl
    | succ m =>
      have hscan : BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
          ⟨tpClean, 0, .incOrigScan⟩
          ⟨tpClean, m + 1, .incOrigScan⟩ (m + 1) [] 0 := by
        simpa using bigDetSeg_loop B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
          (fun t => ⟨tpClean, t, .incOrigScan⟩) (m + 1) 1
          fun t ht => by
            apply bigDetSeg_step_plain B _ _ (q' := .incOrigScan) (a' := tpClean t) (mv := .right)
            · have hx : x[t]? = some true := by
                simp [x, ht]
              apply simBigNTM_trans_singleton
              by_cases h0 : t = 0
              · subst h0; simp [tpClean, hx]
              · simp [tpClean, h0, hx]
            · exact bigCfg_eq fun_update_self_sym rfl rfl
            · rfl
            · rfl
      let tpInc : ℕ → SimCell k d := fun i =>
        if i = m + 1 then { blankSimCell k d with orig := some true } else tpClean i
      have hwrite : BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
          ⟨tpClean, m + 1, .incOrigScan⟩
          ⟨tpInc, m, .incOrigRew⟩ 1 [] 0 := by
        apply bigDetSeg_step_plain B _ _ (q' := .incOrigRew)
          (a' := { blankSimCell k d with orig := some true }) (mv := .left)
        · apply simBigNTM_trans_singleton; simp [tpClean, x, hblankF]
        · exact bigCfg_eq rfl (by simp) rfl
        · rfl
        · rfl
      have hrew2 : BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
          ⟨tpInc, m, .incOrigRew⟩ ⟨tpInc, 0, .incOrigRew⟩ m [] 0 := by
        have h := bigDetSeg_loop B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
          (fun t => ⟨tpInc, m - t, .incOrigRew⟩) m 1 fun t ht => by
          apply bigDetSeg_step_plain B _ _ (q' := .incOrigRew) (a' := tpInc (m - t)) (mv := .left)
          · apply simBigNTM_trans_singleton
            simp [tpInc, tpClean, show m - t ≠ m + 1 by omega, show m - t ≠ 0 by omega]
          · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
          · rfl
          · rfl
        simpa using h
      have hfin : BigDetSeg B (extGuessBit hd tm true) (isRoundDoneTrans hd tm true)
          ⟨tpInc, 0, .incOrigRew⟩
          (B.initCfg (List.replicate (m + 2) true)) 1 [] 0 := by
        apply bigDetSeg_step_plain B _ _ (q' := .p1Start)
          (a' := { blankSimCell k d with orig := (tpInc 0).orig }) (mv := .stay)
        · apply simBigNTM_trans_singleton; simp [tpInc, tpClean, hblankF]
        · refine bigCfg_eq ?_ rfl rfl
          funext i
          by_cases h0 : i = 0
          · subst h0; apply SimCell.ext <;>
              simp [tpInc, tpClean, x, B, List.replicate_succ, hblankF]
          · by_cases hm : i = m + 1
            · subst hm
              dsimp only; rw [BigNTM.initTape_of_lt _ _ (by simp)]
              apply SimCell.ext <;> simp [tpInc, B, hblankF]
            · by_cases hlt : i < m + 1
              · dsimp only; rw [BigNTM.initTape_of_lt _ _ (by simp; omega)]
                apply SimCell.ext <;>
                  simp [h0, hm, tpInc, tpClean, x, B, show i ≤ m by omega, hblankF]
              · dsimp only; rw [BigNTM.initTape_of_ge _ _ (by simp; omega)]
                apply SimCell.ext <;> simp [h0, hm, tpInc, tpClean, x, B, show ¬ i ≤ m by omega]
        · rfl
        · rfl
      exact bigDetSeg_mono (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans hscan hwrite) hrew2)
        hfin) (by omega)
  simpa using bigDetSeg_mono
    (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans
      hrd hclr) hclrEnd) hrew) hrewEnd) hinc) (by omega)


end SimStep

end Papers.arxiv_2504_04639
