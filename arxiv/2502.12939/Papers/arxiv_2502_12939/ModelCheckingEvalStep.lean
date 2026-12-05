module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ModelCheckingEvalDescend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Step Verification of Algorithm 1: Compound Descent & Ascent (`ModelCheckingEvalStep`)

This module proves exact single-step execution theorems for the compound descent and ascent
branches of `evalStep` (`ModelCheckingEvalDefs`), building on the atomic descent theorems in
`ModelCheckingEvalDescend`:

* `runs_evalStep_descendBin`: binary connectives and comparisons (`∧`, `∨`, `=`, `≠`, `≤`, `≰`).
* `runs_evalStep_descendQuant`: quantifiers (`∃ x`, `∀ x`).
* `runs_evalStep_ascendFormStart`, `runs_evalStep_ascendBinFalse`, `runs_evalStep_ascendBinTrue`,
  and `runs_evalStep_ascendQuant`: all four ascent transitions.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section EvalStepProofs

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}
variable {τ : RelVocab} {m : ℕ} {O : Set RelOp}
variable {φ₀ : FOFormula τ O} {s₀ : List (ℕ × Fin m)} {π : KInterp τ (Fin m) K}

/-- Shared wrapper for all `ascendStep` branches: verifies `isCur` at `pEnd`, steps left `-1`,
scans left to the rightmost active ancestor (or `formStartPos`) `pAnc`, and dispatches via
`FlowProg.switchΓ` to the branch proof `hBranch`. -/
private theorem runs_ascendStep_of (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {stk : List K}
    {qs : List (ℕ × Fin m)} {T TFin : ℤ → MCAlpha ⊕ K} {regs regsFin : MCReg → K}
    {pAnc pEnd hFin lo hi : ℤ} {tB : ℕ}
    (hT : EvalTapeAt ctx A stk qs T) (hV : ValidHdrOverlay ctx A)
    (hpAnc1 : ctx.formStartPos ≤ pAnc) (hpAnc2 : pAnc < pEnd) (hpEnd : pEnd ≤ ctx.hdrEndPos)
    (hlo : lo ≤ pAnc) (hhi : pEnd ≤ hi)
    (hCurP : isCur (A pEnd) = true)
    (hAncHit : isActiveAnc (A pAnc) = true ∨ pAnc = ctx.formStartPos)
    (hNoAnc : ∀ i : ℤ, pAnc < i → i < pEnd → isActiveAnc (A i) = false)
    (hBranch : (match A pAnc with
      | .tok .formStart false =>
        (mcScanR (K := K) (bo := bo) isCurCell).seq <| (clearCur.toMCProg).seq <|
          mcScanL (isSym (.tok .formStart false))
      | .mBin false op =>
        (mcWriteSym (.mBin true op) .left).seq <| (mcScanR isCurCell).seq <| clearCur.toMCProg
      | .mBin true op =>
        (mcWriteSym (.tok op.toHdrTok false) .right).seq <|
        (mcScanL (isSym (.sym .kSep))).seq <|
        (combineBinK allowLe hLe op).seq <| mcScanR isCurCell
      | .sym .mQuantEx => ascendQuant false
      | .sym .mQuantAll => ascendQuant true
      | _ => FlowProg.nop).Runs regs T pAnc regsFin TFin hFin lo hi tB) :
    (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pEnd regsFin TFin hFin lo hi
      (1 + (((pEnd - 1 - pAnc).toNat + 1) + (tB + 1)) + 1) := by
  have hm : (mcMove (K := K) (bo := bo) .right).Runs regs T pEnd regs T (pEnd - 1) lo hi 1 := by
    have hm' := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .right regs T pEnd
    simp only [KTMShift.delta_right, show pEnd + -1 = pEnd - 1 by omega] at hm'
    exact hm'.mono_band (by omega) (by omega)
  set d := (pEnd - 1 - pAnc).toNat
  have hd : pEnd - 1 - (d : ℤ) = pAnc := by omega
  have hsc : (mcScanL (K := K) (bo := bo) isActiveAncOrForm).Runs regs T (pEnd - 1) regs T pAnc
      lo hi (d + 1) := by
    have hr := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero isActiveAncOrForm regs T (pEnd - 1) d
      (fun k hk => by
        set i := pEnd - 1 - (k : ℤ)
        rw [hT.hdr_eq (i :=
          i) (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) (by omega)]
        simp only [isActiveAncOrForm_inl, Bool.or_eq_false_iff,
          hNoAnc i (by omega) (by omega), true_and]
        exact symEq_of_ne (hV.no_formStart_gt (by omega) (by omega)))
      (by
        rw [hd, hT.hdr_eq (i := pAnc)
          (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) (by omega)]
        simp only [isActiveAncOrForm_inl, Bool.or_eq_true]
        rcases hAncHit with h | h
        · exact Or.inl h
        · right; rw [h, hV.hle _ (le_refl _), ctx.hdrBase_formStart]; simp)
    rw [hd] at hr; exact hr.mono_band (by omega) (by omega)
  have hSw := (FlowProg.runs_switchΓ (K := K) (bo := bo) .rZero id
    (fun g : MCAlpha => match g with
      | .tok .formStart false =>
        (mcScanR isCurCell).seq <| (clearCur.toMCProg).seq <|
          mcScanL (isSym (.tok .formStart false))
      | .mBin false op =>
        (mcWriteSym (.mBin true op) .left).seq <| (mcScanR isCurCell).seq <| clearCur.toMCProg
      | .mBin true op =>
        (mcWriteSym (.tok op.toHdrTok false) .right).seq <|
        (mcScanL (isSym (.sym .kSep))).seq <|
        (combineBinK allowLe hLe op).seq <| mcScanR isCurCell
      | .sym .mQuantEx => ascendQuant false
      | .sym .mQuantAll => ascendQuant true
      | _ => FlowProg.nop)
    (hT.hdr_eq (i := pAnc) (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) (by omega))
    hBranch).mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)
  exact (FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero isCurCell
    (ascendStep allowLe hLe) descendStep
    (by
      rw [hT.hdr_eq (i := pEnd) (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) hpEnd]
      exact hCurP)
    (hm.seq (hsc.seq hSw))).mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)

/-! ### Step 3: Descent on Binary Connectives / Comparisons -/

theorem runs_evalStep_descendBin (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {stk : List K}
    {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K} (regs : MCReg → K)
    {pStart : ℤ} (op : BinOp)
    (hT : EvalTapeAt ctx A stk qs T)
    (hp1 : ctx.formStartPos < pStart) (hp2 : pStart < ctx.hdrEndPos)
    (hAStart : A pStart = .tok op.toHdrTok false) :
    let lo := evalStepLo stk.length
    let hi := evalStepHi ctx (rtEnvBody s₀ qs).length
    ∃ TFin,
      EvalTapeAt ctx (Function.update A pStart (.mBin false op)) stk qs TFin ∧
      (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pStart regs TFin (pStart + 1)
        lo hi 3 := by
  dsimp only
  set lo := evalStepLo stk.length
  set hi := evalStepHi ctx (rtEnvBody s₀ qs).length
  set TFin := Function.update T pStart (.inl (.mBin false op))
  have hTFin : EvalTapeAt ctx (Function.update A pStart (.mBin false op)) stk qs TFin :=
    hT.update_hdr (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)
      (.mBin false op)
  have hw : (mcWriteSym (K := K) (bo := bo) (.mBin false op) .left).Runs regs T pStart regs TFin
      (pStart + 1) lo hi 1 := by
    have hw' := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.mBin false op) .left regs T pStart
    simp only [KTMShift.delta_left] at hw'
    exact hw'.mono_band
      (by
        dsimp only [lo, evalStepLo_eq]; have := ctx.piStartPos_ge_one
        dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
  have hSw : (descendStep (K := K) (bo := bo)).Runs regs T pStart regs TFin (pStart + 1)
      lo hi 2 :=
    (FlowProg.runs_switchΓ (K := K) (bo := bo) .rZero id
      (fun g : MCAlpha => match g with
        | .tok .tEqVar false => descendEqVar false
        | .tok .tNeqVar false => descendEqVar true
        | .tok .tRelPos false => descendRelAtom false
        | .tok .tRelNeg false => descendRelAtom true
        | .tok .tAnd false => mcWriteSym (.mBin false .and) .left
        | .tok .tOr false => mcWriteSym (.mBin false .or) .left
        | .tok .tCmpEq false => mcWriteSym (.mBin false .cmpEq) .left
        | .tok .tCmpNeq false => mcWriteSym (.mBin false .cmpNeq) .left
        | .tok .tCmpLe false => mcWriteSym (.mBin false .cmpLe) .left
        | .tok .tCmpNle false => mcWriteSym (.mBin false .cmpNle) .left
        | .tok .tExists false => descendQuant false
        | .tok .tForall false => descendQuant true
        | _ => FlowProg.nop)
      (hT.hdr_eq (i := pStart) (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega))
      (by cases op <;> simpa [hAStart] using hw)).mono_band
      (by
        dsimp only [lo, evalStepLo_eq]; have := ctx.piStartPos_ge_one
        dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
  have hStep := (FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero isCurCell
    (ascendStep allowLe hLe) descendStep
    (by rw [hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega), hAStart]
        cases op <;> rfl) hSw).mono_band
    (lo' := lo) (hi' := hi)
    (by
      dsimp only [lo, evalStepLo_eq]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
    (by dsimp only [hi, evalStepHi_eq]; omega)
  exact ⟨TFin, hTFin, hStep⟩

/-! ### Step 4: Descent on Quantifiers (`∃ x` / `∀ x`) -/

theorem runs_evalStep_descendQuant (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {stk : List K}
    {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K} (regs : MCReg → K)
    {pStart : ℤ} {x : ℕ} (isForall : Bool)
    (hT : EvalTapeAt ctx A stk qs T) (hV : ValidHdrOverlay ctx A)
    (hdB : stk.length ≤ ctx.hdrEndPos.toNat + 2)
    (hp1 : ctx.formStartPos < pStart)
    (hp2 : pStart + 1 + (x : ℤ) + 1 < ctx.hdrEndPos)
    (hUnm : ∀ i : ℤ, pStart ≤ i → i ≤ ctx.hdrEndPos → A i = ctx.hdrBase i)
    (hAStart : A pStart = .tok (if isForall then .tForall else .tExists) false)
    (hxU : ∀ k : ℕ, k < x → A (pStart + 1 + (k : ℤ)) = .tok .uOne false)
    (hBodyTok : A (pStart + 1 + (x : ℤ)) = .tok .tBody false) :
    let qMark : MCAlpha := .sym (if isForall then .mQuantAll else .mQuantEx)
    let initAcc : K := if isForall then 1 else 0
    let qs' := qs ++ [(x, ⟨0, ctx.hm⟩)]
    let B := ctx.hdrEndPos.toNat
    let W := B + (rtEnvBody s₀ qs').length + 1
    ∃ (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
      t ≤ 200 * (B + 1) * W ∧
      EvalTapeAt ctx (Function.update A pStart qMark) (initAcc :: stk) qs' TFin ∧
      (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pStart regs TFin
        (pStart + 1 + (x : ℤ) + 1) (evalStepLo stk.length)
        (evalStepHi ctx (rtEnvBody s₀ qs').length) t := by
  dsimp only
  set qMark : MCAlpha := .sym (if isForall then .mQuantAll else .mQuantEx)
  set initAcc : K := if isForall then 1 else 0
  set qs' := qs ++ [(x, ⟨0, ctx.hm⟩)]
  set B := ctx.hdrEndPos.toNat
  set L := (rtEnvBody s₀ qs).length
  set L' := (rtEnvBody s₀ qs').length
  set W := B + L' + 1
  set lo := evalStepLo stk.length
  set hi := evalStepHi ctx L'
  have hBge3 := hdrEndPos_ge_three ctx
  have hmB := m_le_hdrEndPos ctx
  have hL' : L' = L + (x + m + 2) := by
    dsimp only [L', L, qs']; rw [rtEnvBody_snoc, List.length_append, rtQuantFrame_length]
  have hxB : x ≤ B := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1
    dsimp only [B]; omega
  have hpPos : 0 < pStart := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq,
      EvalCtx.wSepPos_eq] at hp1; omega
  -- Step 1: write `.varMark` at `pStart`, shift `-1`.
  set AV := Function.update A pStart (.sym .varMark)
  set T1 := Function.update T pStart (.inl (.sym .varMark))
  have hT1 : EvalTapeAt ctx AV stk qs T1 :=
    hT.update_hdr (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega) (.sym .varMark)
  have hs1 : (mcWriteSym (K := K) (bo := bo) (.sym .varMark) .right).Runs regs T pStart regs T1
      (pStart - 1) lo hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .varMark) .right regs T pStart
    simp only [KTMShift.delta_right, show pStart + -1 = pStart - 1 by omega] at hw
    exact hw.mono_band (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
  -- Step 2: scan left to `.kSep` (`0`).
  have hs2 : (mcScanL (K := K) (bo := bo) (isSym (.sym .kSep))).Runs regs T1 (pStart - 1) regs T1 0
      lo hi ((pStart - 1).toNat + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .kSep)) regs T1 (pStart - 1) (pStart - 1).toNat
      (fun k hk => by
        dsimp only [T1]; rw [Function.update_of_ne (by omega)]
        have hne := hT.no_kSep_pos hV (i := pStart - 1 - (k : ℤ)) (by omega) (by omega)
        rcases hc : T (pStart - 1 - (k : ℤ)) with g | v
        · simp only [isSym_inl_eq_false]; intro he; exact hne (by rw [hc, he])
        · rfl)
      (by rw [show pStart - 1 - ((pStart - 1).toNat : ℤ) = 0 by omega, hT1.hstk.sep]; simp)
    rw [show pStart - 1 - ((pStart - 1).toNat : ℤ) = 0 by omega] at hsc
    exact hsc.mono_band (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
  -- Step 3: `pushKConst initAcc`.
  have hs3 := (runs_pushKConst (K := K) (bo := bo) initAcc regs T1 stk hT1.hstk).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
    (by dsimp only [hi, evalStepHi_eq]; omega)
  set T2 := Function.update T1 (-(stk.length + 1 : ℤ)) (.inr initAcc)
  have hT2 : EvalTapeAt ctx AV (initAcc :: stk) qs T2 := hT1.push_k initAcc
  -- Step 4: scan right from `0` to `.varMark` (`pStart`).
  have hs4 : (mcScanR (K := K) (bo := bo) (isSym (.sym .varMark))).Runs regs T2 0 regs T2 pStart
      lo hi (pStart.toNat + 1) := by
    have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .varMark)) regs T2 0 pStart.toNat
      (fun k hk => by
        rw [zero_add]
        by_cases hlt : (k : ℤ) < ctx.wSepPos
        · have hne := hT2.cell_ne_sym_of_lt_wSep (g := .sym .varMark) (by simp) (by simp) (by simp)
            (by omega) hlt
          rcases hc : T2 (k : ℤ) with g | v
          · simp only [isSym_inl_eq_false]; intro he; exact hne (by rw [hc, he])
          · rfl
        · rw [hT2.hdr_eq (by omega) (by omega)]; dsimp only [AV]
          rw [Function.update_of_ne (by omega)]
          by_cases hW : (k : ℤ) = ctx.wSepPos
          · rw [hW, hV.hle _ (by dsimp only [EvalCtx.formStartPos_eq]; omega), ctx.hdrBase_wSep]
            simp
          · simp only [isSym_inl_decide, decide_eq_false_iff_not]
            exact (hV.no_scratch (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [zero_add, show (pStart.toNat : ℤ) = pStart by omega,
            hT2.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)]
          simp [AV])
    rw [zero_add, show (pStart.toNat : ℤ) = pStart by omega] at hsc
    exact hsc.mono_band (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
  -- Step 5: write `qMark` at `pStart` (`.stay`).
  set AQ := Function.update A pStart qMark
  set T3 := Function.update T2 pStart (.inl qMark)
  have hT3 : EvalTapeAt ctx AQ (initAcc :: stk) qs T3 := by
    have h := hT2.update_hdr (p := pStart)
      (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega) qMark
    have hEq : Function.update AV pStart qMark = AQ := by simp [AV, AQ]
    rwa [hEq] at h
  have hs5 : (mcWriteSym (K := K) (bo := bo) qMark .stay).Runs regs T2 pStart regs T3 pStart
      lo hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero qMark .stay regs T2 pStart
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    exact hw.mono_band (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
  -- Step 6: `pushQuantFrame.toMCProg`.
  have hdomOrd : ctx.wSepPos + 1 + (m : ℤ) + 1 < pStart := by
    dsimp only [EvalCtx.formStartPos_eq, EvalCtx.posF_eq, EvalCtx.posE_eq] at hp1; omega
  have hcleanAQ : ∀ i : ℤ, ctx.wSepPos < i → i ≤ ctx.hdrEndPos →
      AQ i ≠ .sym .envEnd ∧ AQ i ≠ .sym .copyMark ∧
      (ctx.wSepPos + 1 < i → AQ i ≠ .tok .domStart false) ∧
      (pStart < i → isQuantMark (AQ i) = false) := by
    intro i hi1 hi2
    dsimp only [AQ]
    by_cases h1 : i = pStart
    · subst h1; rw [Function.update_self]
      cases isForall <;> exact ⟨by simp [qMark], by simp [qMark], fun _ => by simp [qMark],
        fun h => absurd rfl (ne_of_lt h)⟩
    · rw [Function.update_of_ne h1]
      have hc := hV.no_scratch hi1 hi2
      refine ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun hgt => hV.no_domStart_gt hgt hi2, fun hgt => ?_⟩
      rw [hUnm i (by omega) hi2]
      by_cases hE : i = ctx.hdrEndPos
      · rw [hE, ctx.hdrBase_hdrEnd]; simp
      · set k := (i - (ctx.wSepPos + 1)).toNat
        have hk : k < ctx.toks.length := by dsimp only [EvalCtx.hdrEndPos_eq] at hE hi2; omega
        rw [show i = ctx.wSepPos + 1 + (k : ℤ) by omega, ctx.hdrBase_tok hk]
        simp
  obtain ⟨tPush, htPush, hPush⟩ := runs_pushQuantFrame (A := AQ) (wSepPos := ctx.wSepPos)
    (hdrEndPos := ctx.hdrEndPos) (pQ := pStart) (m := m) (x := x) (s₀ := s₀) (qs := qs) ctx.hm
    hdomOrd hp2
    (by dsimp only [AQ]; rw [Function.update_of_ne (by omega),
          hV.hle _ (by
            dsimp only [EvalCtx.formStartPos_eq, EvalCtx.posF_eq, EvalCtx.posE_eq]; omega),
          ctx.hdrBase_domStart])
    (fun k hk => by dsimp only [AQ]; rw [Function.update_of_ne (by omega),
          hV.hle _ (by
            dsimp only [EvalCtx.formStartPos_eq, EvalCtx.posF_eq, EvalCtx.posE_eq]; omega),
          ctx.hdrBase_domOne hk])
    (by dsimp only [AQ]; rw [Function.update_of_ne (by omega),
          hV.hle _ (by
            dsimp only [EvalCtx.formStartPos_eq, EvalCtx.posF_eq, EvalCtx.posE_eq]; omega),
          show ctx.wSepPos + 2 + (m : ℤ) = ctx.wSepPos + 1 + (ctx.posV : ℤ) by
            dsimp only [EvalCtx.posV_eq]; omega, ctx.hdrBase_vocabStart]; simp)
    (by
      dsimp only [AQ]; rw [Function.update_self]
      cases isForall <;> simp [qMark])
    (fun k hk => by dsimp only [AQ]; rw [Function.update_of_ne (by omega)]; exact hxU k hk)
    (by dsimp only [AQ]; rw [Function.update_of_ne (by omega)]; exact hBodyTok)
    hcleanAQ
  set envEnd' := ctx.hdrEndPos + 2 + (L : ℤ) + (x : ℤ) + (m : ℤ) + 2
  have henvEnd'Eq : envEnd' = ctx.hdrEndPos + 2 + (L' : ℤ) := by dsimp only [envEnd']; omega
  have hPushM := (SymProg.runs_toMCProg (K := K) (bo := bo) pushQuantFrame hPush regs T3
    (fun i hi1 _ => hT3.hright i (by omega))).mono_band
    (lo' := lo) (hi' := hi)
    (by
      dsimp only [lo, evalStepLo_eq]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.wSepPos_eq]; omega)
    (by dsimp only [hi, evalStepHi_eq, envEnd']; omega)
  set TFin := fun i => if ctx.wSepPos + 1 ≤ i ∧ i ≤ envEnd' then
      .inl (rtEnvTape AQ ctx.hdrEndPos s₀ qs' i) else T3 i
  have hTFin : EvalTapeAt ctx AQ (initAcc :: stk) qs' TFin :=
    hT3.of_sym_patch (by omega)
      (fun i hi1 hi2 => by
        have hW : i = ctx.wSepPos := by omega
        subst hW; rw [rtEnvTape_lt _ _ _ _ (by dsimp only [EvalCtx.hdrEndPos_eq]; omega),
          rtEnvTape_lt _ _ _ _ (by dsimp only [EvalCtx.hdrEndPos_eq]; omega)])
      (fun i hi' => by
        rw [rtEnvTape_gt _ _ _ _ (by omega),
          rtEnvTape_gt _ _ _ _ (by dsimp only [envEnd'] at hi'; omega)])
  have hDescBody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hPushM))))
  have hSw : (descendStep (K := K) (bo := bo)).Runs regs T pStart regs TFin
      (pStart + 1 + (x : ℤ) + 1) lo hi
      ((1 + (((pStart - 1).toNat + 1) +
        ((2 * stk.length + 4) + ((pStart.toNat + 1) + (1 + tPush))))) + 1) :=
    (FlowProg.runs_switchΓ (K := K) (bo := bo) .rZero id
      (fun g : MCAlpha => match g with
        | .tok .tEqVar false => descendEqVar false
        | .tok .tNeqVar false => descendEqVar true
        | .tok .tRelPos false => descendRelAtom false
        | .tok .tRelNeg false => descendRelAtom true
        | .tok .tAnd false => mcWriteSym (.mBin false .and) .left
        | .tok .tOr false => mcWriteSym (.mBin false .or) .left
        | .tok .tCmpEq false => mcWriteSym (.mBin false .cmpEq) .left
        | .tok .tCmpNeq false => mcWriteSym (.mBin false .cmpNeq) .left
        | .tok .tCmpLe false => mcWriteSym (.mBin false .cmpLe) .left
        | .tok .tCmpNle false => mcWriteSym (.mBin false .cmpNle) .left
        | .tok .tExists false => descendQuant false
        | .tok .tForall false => descendQuant true
        | _ => FlowProg.nop)
      (hT.hdr_eq (i := pStart) (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega))
      (by
        cases isForall <;>
          simpa [hAStart, qMark, initAcc, descendQuant_eq] using hDescBody)).mono_band
      (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
  have hStep := (FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero isCurCell
    (ascendStep allowLe hLe) descendStep
    (by rw [hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega), hAStart]
        cases isForall <;> rfl) hSw).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
    (by dsimp only [hi, evalStepHi_eq]; omega)
  refine ⟨TFin, _, ?_, hTFin, hStep⟩
  have hD' : (envEnd' - ctx.wSepPos).toNat ≤ W + 2 := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.wSepPos_eq, W, B]; omega
  have htPushB : tPush ≤ 100 * (B + 1) * W := by
    have h1 : x + m + 6 ≤ 6 * (B + 1) := by omega
    have h2 : 2 * (envEnd' - ctx.wSepPos).toNat + 10 ≤ 16 * W := by dsimp only [W]; omega
    calc tPush ≤ (x + m + 6) * (2 * (envEnd' - ctx.wSepPos).toNat + 10) := htPush
      _ ≤ 6 * (B + 1) * (16 * W) := Nat.mul_le_mul h1 h2
      _ = 96 * ((B + 1) * W) := by ring
      _ ≤ 100 * ((B + 1) * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 100 * (B + 1) * W := by ring
  have hpS : pStart.toNat ≤ B := by dsimp only [B]; omega
  have hWle : 100 * W ≤ 100 * (B + 1) * W := by
    have : 100 * W = 100 * 1 * W := by ring
    rw [this]; exact Nat.mul_le_mul_right W (Nat.mul_le_mul_left 100 (by omega))
  have hSum : 100 * (B + 1) * W + 100 * (B + 1) * W = 200 * (B + 1) * W := by ring
  dsimp only [W, B] at *; omega

/-! ### Steps 5–7: Ascent to `.formStart`, `.mBin false op`, and `.mBin true op` -/

theorem runs_evalStep_ascendFormStart (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {stk : List K}
    {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K} (regs : MCReg → K)
    {pEnd : ℤ}
    (hT : EvalTapeAt ctx (setCurAt A pEnd) stk qs T) (hV : ValidHdrOverlay ctx A)
    (hp1 : ctx.formStartPos < pEnd) (hp2 : pEnd ≤ ctx.hdrEndPos)
    (hApEnd : A pEnd = ctx.hdrBase pEnd)
    (hNoAnc : ∀ i : ℤ, ctx.formStartPos < i → i < pEnd → isActiveAnc (A i) = false)
    (hNoCur : ∀ i : ℤ, ctx.formStartPos < i → i < pEnd → isCur (A i) = false) :
    let B := ctx.hdrEndPos.toNat
    let W := B + (rtEnvBody s₀ qs).length + 1
    ∃ (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
      t ≤ 20 * W ∧
      EvalTapeAt ctx A stk qs TFin ∧
      (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pEnd regs TFin ctx.formStartPos
        (evalStepLo stk.length) (evalStepHi ctx (rtEnvBody s₀ qs).length) t := by
  dsimp only
  set B := ctx.hdrEndPos.toNat; set W := B + (rtEnvBody s₀ qs).length + 1
  set lo := evalStepLo stk.length; set hi := evalStepHi ctx (rtEnvBody s₀ qs).length
  have hBge3 := hdrEndPos_ge_three ctx
  have hVC := validHdrOverlay_setCurAt hV hp1 hp2 hApEnd
  have hCurP : isCur (setCurAt A pEnd pEnd) = true := setCurAt_self_isCur hp1 hp2 hApEnd
  have hFPos : 0 < ctx.formStartPos := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq]; omega
  have hs2 := (hT.runs_scanR_cur_from_hdr (bo := bo) regs
    (pStart := ctx.formStartPos) (pCur := pEnd)
    (by dsimp only [EvalCtx.formStartPos_eq]; omega) (by omega) hp2 hCurP
    (fun i hi1 hi2 => by
      dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega)]
      by_cases hF : i = ctx.formStartPos
      · rw [hF]
        exact hV.no_cur_le_formStart (by dsimp only [EvalCtx.formStartPos_eq]; omega) (le_refl _)
      · exact hNoCur i (by omega) hi2)).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
    (by dsimp only [hi, evalStepHi_eq]; omega)
  have hCl := setCurAt_clear (ctx := ctx) hp1 hp2 hApEnd
  have hs3 := (SymProg.runs_toMCProg (K := K) (bo := bo) clearCur hCl regs T
    (fun i hi1 hi2 => by
      have hiEq : i = pEnd := by omega
      subst hiEq
      exact hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) hp2)).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
    (by dsimp only [hi, evalStepHi_eq]; omega)
  set TFin := fun i => if pEnd ≤ i ∧ i ≤ pEnd then .inl (A i) else T i
  have hTFinEq : TFin = Function.update T pEnd (.inl (A pEnd)) := by
    funext i; dsimp only [TFin]
    by_cases h1 : i = pEnd
    · subst h1; simp
    · simp [h1, show ¬ (pEnd ≤ i ∧ i ≤ pEnd) by omega]
  have hTFin : EvalTapeAt ctx A stk qs TFin := by
    rw [hTFinEq]
    have h := hT.update_hdr (p := pEnd) (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) hp2
      (A pEnd)
    have hEq : Function.update (setCurAt A pEnd) pEnd (A pEnd) = A := by
      funext i; dsimp only [setCurAt_eq]
      by_cases h1 : i = pEnd <;> simp [h1]
    rwa [hEq] at h
  set dF := (pEnd - ctx.formStartPos).toNat
  have hdF : pEnd - (dF : ℤ) = ctx.formStartPos := by omega
  have hs4 : (mcScanL (K := K) (bo := bo) (isSym (.tok .formStart false))).Runs regs TFin pEnd
      regs TFin ctx.formStartPos lo hi (dF + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.tok .formStart false)) regs TFin pEnd dF
      (fun k hk => by
        rw [hTFin.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at *; omega) (by omega)]
        simp only [isSym_inl_decide, decide_eq_false_iff_not]
        exact hV.no_formStart_gt (by omega) (by omega))
      (by rw [hdF, hTFin.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq]; omega)
            (le_of_lt ctx.formStartPos_lt_hdrEndPos), hV.hle _ (le_refl _), ctx.hdrBase_formStart]
          simp)
    rw [hdF] at hsc
    exact hsc.mono_band (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
  have hStep := runs_ascendStep_of (K := K) (bo := bo) (lo := lo) (hi := hi) allowLe hLe hT hVC
    (le_refl _) hp1 hp2
    (by dsimp only [lo, evalStepLo_eq]; omega) (by dsimp only [hi, evalStepHi_eq]; omega) hCurP
    (Or.inr rfl)
    (fun i hi1 hi2 => by
      dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega)]; exact hNoAnc i hi1 hi2)
    (by
      have hFcell : setCurAt A pEnd ctx.formStartPos = .tok .formStart false := by
        dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega), hV.hle _ (le_refl _),
          ctx.hdrBase_formStart]
      simpa [hFcell] using hs2.seq (hs3.seq hs4))
  exact ⟨TFin, _, by dsimp only [W, B, dF]; omega, hTFin, hStep⟩

private theorem evalStep_ascend_setup {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha}
    (hV : ValidHdrOverlay ctx A) {pAnc pEnd : ℤ}
    (hpAnc1 : ctx.formStartPos < pAnc) (hpAnc2 : pAnc < pEnd) (hpEnd : pEnd ≤ ctx.hdrEndPos)
    (hApEnd : A pEnd = ctx.hdrBase pEnd) :
    ValidHdrOverlay ctx (setCurAt A pEnd) ∧ isCur (setCurAt A pEnd pEnd) = true ∧ 0 < pAnc :=
  ⟨validHdrOverlay_setCurAt hV (by omega) hpEnd hApEnd,
   setCurAt_self_isCur (by omega) hpEnd hApEnd,
   by have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hpAnc1; omega⟩

theorem runs_evalStep_ascendBinFalse (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {stk : List K}
    {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K} (regs : MCReg → K)
    {pAnc pEnd : ℤ} (op : BinOp)
    (hT : EvalTapeAt ctx (setCurAt A pEnd) stk qs T) (hV : ValidHdrOverlay ctx A)
    (hpAnc1 : ctx.formStartPos < pAnc) (hpAnc2 : pAnc < pEnd) (hpEnd : pEnd ≤ ctx.hdrEndPos)
    (hAnc : A pAnc = .mBin false op)
    (hApEnd : A pEnd = ctx.hdrBase pEnd)
    (hNoAnc : ∀ i : ℤ, pAnc < i → i < pEnd → isActiveAnc (A i) = false)
    (hNoCur : ∀ i : ℤ, pAnc < i → i < pEnd → isCur (A i) = false) :
    let B := ctx.hdrEndPos.toNat
    let W := B + (rtEnvBody s₀ qs).length + 1
    ∃ (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
      t ≤ 20 * W ∧
      EvalTapeAt ctx (Function.update A pAnc (.mBin true op)) stk qs TFin ∧
      (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pEnd regs TFin pEnd
        (evalStepLo stk.length) (evalStepHi ctx (rtEnvBody s₀ qs).length) t := by
  dsimp only
  set B := ctx.hdrEndPos.toNat; set W := B + (rtEnvBody s₀ qs).length + 1
  set lo := evalStepLo stk.length; set hi := evalStepHi ctx (rtEnvBody s₀ qs).length
  have hBge3 := hdrEndPos_ge_three ctx
  obtain ⟨hVC, hCurP, hpPos⟩ := evalStep_ascend_setup hV hpAnc1 hpAnc2 hpEnd hApEnd
  set A1 := Function.update A pAnc (.mBin true op)
  set T1 := Function.update T pAnc (.inl (.mBin true op))
  have hA1Cur : Function.update (setCurAt A pEnd) pAnc (.mBin true op) = setCurAt A1 pEnd := by
    funext i; dsimp only [setCurAt_eq, A1]
    by_cases h1 : i = pAnc
    · subst h1; rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = pEnd
      · subst h2; rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega)]
      · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
  have hT1 : EvalTapeAt ctx (setCurAt A1 pEnd) stk qs T1 := by
    have h := hT.update_hdr (p := pAnc) (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega)
      (by omega) (.mBin true op)
    rwa [hA1Cur] at h
  have hs2 : (mcWriteSym (K := K) (bo := bo) (.mBin true op) .left).Runs regs T pAnc regs T1
      (pAnc + 1) lo hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.mBin true op) .left regs T pAnc
    simp only [KTMShift.delta_left] at hw
    exact hw.mono_band (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
  have hA1pEnd : A1 pEnd = ctx.hdrBase pEnd := by
    dsimp only [A1]; rw [Function.update_of_ne (by omega)]; exact hApEnd
  have hs3 := (hT1.runs_scanR_cur_from_hdr (bo := bo) regs (pStart := pAnc + 1) (pCur := pEnd)
    (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) (by omega) hpEnd
    (setCurAt_self_isCur (by omega) hpEnd hA1pEnd)
    (fun i hi1 hi2 => by
      dsimp only [setCurAt_eq, A1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hNoCur i (by omega) hi2)).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
    (by dsimp only [hi, evalStepHi_eq]; omega)
  have hCl := setCurAt_clear (ctx := ctx) (A := A1) (by omega) hpEnd hA1pEnd
  have hs4 := (SymProg.runs_toMCProg (K := K) (bo := bo) clearCur hCl regs T1
    (fun i hi1 hi2 => by
      have hiEq : i = pEnd := by omega
      subst hiEq
      exact hT1.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) hpEnd)).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
    (by dsimp only [hi, evalStepHi_eq]; omega)
  set TFin := fun i => if pEnd ≤ i ∧ i ≤ pEnd then .inl (A1 i) else T1 i
  have hTFinEq : TFin = Function.update T1 pEnd (.inl (A1 pEnd)) := by
    funext i; dsimp only [TFin]
    by_cases h1 : i = pEnd
    · subst h1; simp
    · simp [h1, show ¬ (pEnd ≤ i ∧ i ≤ pEnd) by omega]
  have hTFin : EvalTapeAt ctx A1 stk qs TFin := by
    rw [hTFinEq]
    have h := hT1.update_hdr (p := pEnd) (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega)
      hpEnd (A1 pEnd)
    have hEq : Function.update (setCurAt A1 pEnd) pEnd (A1 pEnd) = A1 := by
      funext i; dsimp only [setCurAt_eq]
      by_cases h1 : i = pEnd <;> simp [h1]
    rwa [hEq] at h
  have hStep := runs_ascendStep_of (K := K) (bo := bo) (pAnc := pAnc) (lo := lo) (hi := hi)
    allowLe hLe hT hVC (by omega) hpAnc2 hpEnd
    (by dsimp only [lo, evalStepLo_eq]; omega) (by dsimp only [hi, evalStepHi_eq]; omega) hCurP
    (Or.inl (by dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega), hAnc]; rfl))
    (fun i hi1 hi2 => by
      dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega)]; exact hNoAnc i hi1 hi2)
    (by
      have hAcell : setCurAt A pEnd pAnc = .mBin false op := by
        dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega), hAnc]
      simpa [hAcell] using hs2.seq (hs3.seq hs4))
  exact ⟨TFin, _, by dsimp only [W, B]; omega, hTFin, hStep⟩

/-- Semiring value produced by `BinOp` on `(v₁, v₂)`. -/
@[expose] noncomputable def evalBinOp (bo : BranchOrder K) (op : BinOp) (v₁ v₂ : K) : K :=
  match op with
  | .and => v₁ * v₂
  | .or => v₁ + v₂
  | .cmpEq => bo.relChar .eq v₁ v₂
  | .cmpNeq => bo.relChar .neq v₁ v₂
  | .cmpLe => bo.relChar .le v₁ v₂
  | .cmpNle => bo.relChar .nle v₁ v₂

@[simp] theorem evalBinOp_and (bo : BranchOrder K) (v₁ v₂ : K) :
    evalBinOp bo .and v₁ v₂ = v₁ * v₂ := rfl
@[simp] theorem evalBinOp_or (bo : BranchOrder K) (v₁ v₂ : K) :
    evalBinOp bo .or v₁ v₂ = v₁ + v₂ := rfl
@[simp] theorem evalBinOp_cmpEq (bo : BranchOrder K) (v₁ v₂ : K) :
    evalBinOp bo .cmpEq v₁ v₂ = bo.relChar .eq v₁ v₂ := rfl
@[simp] theorem evalBinOp_cmpNeq (bo : BranchOrder K) (v₁ v₂ : K) :
    evalBinOp bo .cmpNeq v₁ v₂ = bo.relChar .neq v₁ v₂ := rfl
@[simp] theorem evalBinOp_cmpLe (bo : BranchOrder K) (v₁ v₂ : K) :
    evalBinOp bo .cmpLe v₁ v₂ = bo.relChar .le v₁ v₂ := rfl
@[simp] theorem evalBinOp_cmpNle (bo : BranchOrder K) (v₁ v₂ : K) :
    evalBinOp bo .cmpNle v₁ v₂ = bo.relChar .nle v₁ v₂ := rfl

theorem runs_evalStep_ascendBinTrue (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {v₂ v₁ : K} {stk : List K}
    {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K} (regs : MCReg → K)
    {pAnc pEnd : ℤ} (op : BinOp)
    (hOpAllowed : op = .cmpLe ∨ op = .cmpNle → allowLe = true)
    (hT : EvalTapeAt ctx (setCurAt A pEnd) (v₂ :: v₁ :: stk) qs T) (hV : ValidHdrOverlay ctx A)
    (hdB : (v₂ :: v₁ :: stk).length ≤ ctx.hdrEndPos.toNat + 2)
    (hpAnc1 : ctx.formStartPos < pAnc) (hpAnc2 : pAnc < pEnd) (hpEnd : pEnd ≤ ctx.hdrEndPos)
    (hAnc : A pAnc = .mBin true op)
    (hOrig : ctx.hdrBase pAnc = .tok op.toHdrTok false)
    (hApEnd : A pEnd = ctx.hdrBase pEnd)
    (hNoAnc : ∀ i : ℤ, pAnc < i → i < pEnd → isActiveAnc (A i) = false)
    (hNoCur : ∀ i : ℤ, ctx.formStartPos < i → i < pEnd → isCur (A i) = false) :
    let B := ctx.hdrEndPos.toNat
    let W := B + (rtEnvBody s₀ qs).length + 1
    let A' := Function.update A pAnc (.tok op.toHdrTok false)
    ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
      regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
      t ≤ 20 * W ∧
      EvalTapeAt ctx (setCurAt A' pEnd) (evalBinOp bo op v₁ v₂ :: stk) qs TFin ∧
      (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pEnd regsFin TFin pEnd
        (evalStepLo (v₂ :: v₁ :: stk).length) (evalStepHi ctx (rtEnvBody s₀ qs).length) t := by
  dsimp only
  set B := ctx.hdrEndPos.toNat; set W := B + (rtEnvBody s₀ qs).length + 1
  set lo := evalStepLo (v₂ :: v₁ :: stk).length; set hi := evalStepHi ctx (rtEnvBody s₀ qs).length
  have hBge3 := hdrEndPos_ge_three ctx
  obtain ⟨hVC, hCurP, hpPos⟩ := evalStep_ascend_setup hV hpAnc1 hpAnc2 hpEnd hApEnd
  set A' := Function.update A pAnc (.tok op.toHdrTok false)
  set T1 := Function.update T pAnc (.inl (.tok op.toHdrTok false))
  have hA'Cur : Function.update (setCurAt A pEnd) pAnc (.tok op.toHdrTok false) =
      setCurAt A' pEnd :=
    by
      funext i; dsimp only [setCurAt_eq, A']
      by_cases h1 : i = pAnc
      · subst h1; rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = pEnd
        · subst h2
          rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega)]
        · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
  have hVA' : ValidHdrOverlay ctx A' := by
    have h := hV.update_restore hpAnc1 (by omega)
    rwa [hOrig] at h
  have hA'pEnd : A' pEnd = ctx.hdrBase pEnd := by
    dsimp only [A']; rw [Function.update_of_ne (by omega)]; exact hApEnd
  have hVA'C := validHdrOverlay_setCurAt hVA' (by omega) hpEnd hA'pEnd
  have hT1 : EvalTapeAt ctx (setCurAt A' pEnd) (v₂ :: v₁ :: stk) qs T1 := by
    have h := hT.update_hdr (p := pAnc) (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega)
      (by omega) (.tok op.toHdrTok false)
    rwa [hA'Cur] at h
  have hs2 : (mcWriteSym (K := K) (bo := bo) (.tok op.toHdrTok false) .right).Runs regs T pAnc
      regs T1 (pAnc - 1) lo hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.tok op.toHdrTok false) .right regs T pAnc
    simp only [KTMShift.delta_right, show pAnc + -1 = pAnc - 1 by omega] at hw
    exact hw.mono_band (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
  have hs3 := (hT1.runs_scanL_kSep (bo := bo) hVA'C regs (h := pAnc - 1) (by omega)
    (by omega)).mono_band (lo' := lo) (hi' := hi)
    (by dsimp only [lo, evalStepLo_eq]; omega) (by dsimp only [hi, evalStepHi_eq]; omega)
  -- Step 4: `combineBinK allowLe hLe op`.
  set TFin := Function.update (Function.update T1 (-(stk.length + 2 : ℤ)) (.inl MCAlpha.blank))
    (-(stk.length + 1 : ℤ)) (.inr (evalBinOp bo op v₁ v₂))
  have hTFin : EvalTapeAt ctx (setCurAt A' pEnd) (evalBinOp bo op v₁ v₂ :: stk) qs TFin :=
    hT1.replace_pop2_k (evalBinOp bo op v₁ v₂)
  have hs4 : ∃ tC ≤ 2 * stk.length + 10,
      (combineBinK (K := K) (bo := bo) allowLe hLe op).Runs regs T1 0
        (Function.update regs .rOp v₂) TFin 0 lo hi tC := by
    cases op with
    | and =>
      have h := runs_popKBinArith (K := K) (bo := bo) .mul regs T1 v₂ v₁ stk hT1.hstk
      exact ⟨2 * stk.length + 9, by omega,
        h.mono_band (by dsimp only [lo, evalStepLo_eq]; simp; omega)
          (by dsimp only [hi, evalStepHi_eq]; omega)⟩
    | or =>
      have h := runs_popKBinArith (K := K) (bo := bo) .add regs T1 v₂ v₁ stk hT1.hstk
      exact ⟨2 * stk.length + 9, by omega,
        h.mono_band (by dsimp only [lo, evalStepLo_eq]; simp; omega)
          (by dsimp only [hi, evalStepHi_eq]; omega)⟩
    | cmpEq =>
      have h := runs_popKBinCmp (K := K) (bo := bo) .eq bo.allowsOp_eq
        1 0 regs T1 v₂ v₁ stk hT1.hstk
      have hres : (by classical exact if bo.evalRel KTMRelOp.eq.toRelOp v₁ v₂ then (1 : K) else 0) =
          evalBinOp bo .cmpEq v₁ v₂ := by
        classical
        by_cases he : v₁ = v₂ <;> simp [evalBinOp, he]
      rw [hres] at h
      exact ⟨2 * stk.length + 10, le_refl _,
        h.mono_band (by dsimp only [lo, evalStepLo_eq]; simp; omega)
          (by dsimp only [hi, evalStepHi_eq]; omega)⟩
    | cmpNeq =>
      have h := runs_popKBinCmp (K := K) (bo := bo) .eq bo.allowsOp_eq
        0 1 regs T1 v₂ v₁ stk hT1.hstk
      have hres : (by classical exact if bo.evalRel KTMRelOp.eq.toRelOp v₁ v₂ then (0 : K) else 1) =
          evalBinOp bo .cmpNeq v₁ v₂ := by
        classical
        by_cases he : v₁ = v₂ <;> simp [evalBinOp, he]
      rw [hres] at h
      exact ⟨2 * stk.length + 10, le_refl _,
        h.mono_band (by dsimp only [lo, evalStepLo_eq]; simp; omega)
          (by dsimp only [hi, evalStepHi_eq]; omega)⟩
    | cmpLe =>
      have hA : allowLe = true := hOpAllowed (Or.inl rfl)
      have h := runs_popKBinCmp (K := K) (bo := bo) .le (hLe hA) 1 0 regs T1 v₂ v₁ stk hT1.hstk
      have hres : (by classical exact if bo.evalRel KTMRelOp.le.toRelOp v₁ v₂ then (1 : K) else 0) =
          evalBinOp bo .cmpLe v₁ v₂ := by
        classical
        cases bo with
        | unordered => exact False.elim (BranchOrder.not_allowsOp_unordered_le (hLe hA))
        | @ordered inst =>
          let _ := inst
          by_cases hl : v₁ ≤ v₂ <;> simp [hl]
      rw [hres] at h
      refine ⟨2 * stk.length + 10, le_refl _, ?_⟩
      simpa only [combineBinK_cmpLe allowLe hLe hA] using
        h.mono_band (by dsimp only [lo, evalStepLo_eq]; simp; omega)
          (by dsimp only [hi, evalStepHi_eq]; omega)
    | cmpNle =>
      have hA : allowLe = true := hOpAllowed (Or.inr rfl)
      have h := runs_popKBinCmp (K := K) (bo := bo) .le (hLe hA) 0 1 regs T1 v₂ v₁ stk hT1.hstk
      have hres : (by classical exact if bo.evalRel KTMRelOp.le.toRelOp v₁ v₂ then (0 : K) else 1) =
          evalBinOp bo .cmpNle v₁ v₂ := by
        classical
        cases bo with
        | unordered => exact False.elim (BranchOrder.not_allowsOp_unordered_le (hLe hA))
        | @ordered inst =>
          let _ := inst
          by_cases hl : v₁ ≤ v₂ <;> simp [hl]
      rw [hres] at h
      refine ⟨2 * stk.length + 10, le_refl _, ?_⟩
      simpa only [combineBinK_cmpNle allowLe hLe hA] using
        h.mono_band (by dsimp only [lo, evalStepLo_eq]; simp; omega)
          (by dsimp only [hi, evalStepHi_eq]; omega)
  obtain ⟨tC, htC, hComb⟩ := hs4
  have hs5 := (hTFin.runs_scanR_cur_from_zero (bo := bo) hVA'C (Function.update regs .rOp v₂)
    (by omega) hpEnd (setCurAt_self_isCur (by omega) hpEnd hA'pEnd)
    (fun i hi1 hi2 => by
      dsimp only [setCurAt_eq, A']; rw [Function.update_of_ne (by omega)]
      by_cases h1 : i = pAnc
      · subst h1; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne h1]; exact hNoCur i hi1 hi2)).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
    (by dsimp only [hi, evalStepHi_eq]; omega)
  have hStep := runs_ascendStep_of (K := K) (bo := bo) (pAnc := pAnc) (lo := lo) (hi := hi)
    allowLe hLe hT hVC (by omega) hpAnc2 hpEnd
    (by dsimp only [lo, evalStepLo_eq]; omega) (by dsimp only [hi, evalStepHi_eq]; omega) hCurP
    (Or.inl (by dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega), hAnc]; rfl))
    (fun i hi1 hi2 => by
      dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega)]; exact hNoAnc i hi1 hi2)
    (by
      have hAcell : setCurAt A pEnd pAnc = .mBin true op := by
        dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega), hAnc]
      simpa [hAcell] using hs2.seq (hs3.seq (hComb.seq hs5)))
  refine ⟨Function.update regs .rOp v₂, TFin, _, by simp, by simp, ?_, hTFin, hStep⟩
  have hstkLe : stk.length ≤ B := by simp [B] at hdB ⊢; omega
  dsimp only [W, B] at *; omega

/-! ### Step 8: Ascent to Active Quantifier (`.mQuantEx` / `.mQuantAll`) -/

theorem runs_evalStep_ascendQuant (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {vA acc : K} {stk : List K}
    {qs : List (ℕ × Fin m)} {x : ℕ} {a : Fin m} {T : ℤ → MCAlpha ⊕ K} (regs : MCReg → K)
    {pAnc pEnd : ℤ} (isForall : Bool)
    (hT : EvalTapeAt ctx (setCurAt A pEnd) (vA :: acc :: stk) (qs ++ [(x, a)]) T)
    (hV : ValidHdrOverlay ctx A)
    (hdB : (vA :: acc :: stk).length ≤ ctx.hdrEndPos.toNat + 2)
    (hpAnc1 : ctx.formStartPos < pAnc) (hpAnc2 : pAnc + 1 + (x : ℤ) + 1 < pEnd)
    (hpEnd : pEnd ≤ ctx.hdrEndPos)
    (hAnc : A pAnc = .sym (if isForall then .mQuantAll else .mQuantEx))
    (hOrig : ctx.hdrBase pAnc = .tok (if isForall then .tForall else .tExists) false)
    (hxU : ∀ k : ℕ, k < x → A (pAnc + 1 + (k : ℤ)) = .tok .uOne false)
    (hBodyTok : A (pAnc + 1 + (x : ℤ)) = .tok .tBody false)
    (hApEnd : A pEnd = ctx.hdrBase pEnd)
    (hNoAnc : ∀ i : ℤ, pAnc < i → i ≤ ctx.hdrEndPos → isActiveAnc (A i) = false)
    (hNoCur : ∀ i : ℤ, ctx.formStartPos < i → i ≤ ctx.hdrEndPos → isCur (A i) = false) :
    let qsCur := qs ++ [(x, a)]
    let B := ctx.hdrEndPos.toNat
    let W := B + (rtEnvBody s₀ qsCur).length + 1
    let acc' : K := if isForall then acc * vA else acc + vA
    let lo := evalStepLo (vA :: acc :: stk).length
    let hi := evalStepHi ctx (rtEnvBody s₀ qsCur).length
    if hlt : a.val + 1 < m then
      ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
        regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
        t ≤ 20 * W ∧
        EvalTapeAt ctx A (acc' :: stk) (qs ++ [(x, ⟨a.val + 1, hlt⟩)]) TFin ∧
        (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pEnd regsFin TFin
          (pAnc + 1 + (x : ℤ) + 1) lo hi t
    else
      let A' := Function.update A pAnc (.tok (if isForall then .tForall else .tExists) false)
      ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
        regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
        t ≤ 20 * W ∧
        EvalTapeAt ctx (setCurAt A' pEnd) (acc' :: stk) qs TFin ∧
        (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pEnd regsFin TFin pEnd lo hi t := by
  dsimp only
  set qsCur := qs ++ [(x, a)]
  set B := ctx.hdrEndPos.toNat; set L := (rtEnvBody s₀ qsCur).length; set W := B + L + 1
  set acc' : K := if isForall then acc * vA else acc + vA
  set lo := evalStepLo (vA :: acc :: stk).length; set hi := evalStepHi ctx L
  set envEnd := ctx.hdrEndPos + 2 + (L : ℤ)
  have hBge3 := hdrEndPos_ge_three ctx
  have hmB := m_le_hdrEndPos ctx
  have hxB : x ≤ B := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq,
      EvalCtx.wSepPos_eq] at hpAnc1
    dsimp only [B]; omega
  have hstkLe : stk.length ≤ B := by simp [B] at hdB ⊢; omega
  obtain ⟨hVC, hCurP, hpPos⟩ := evalStep_ascend_setup hV hpAnc1 (by omega) hpEnd hApEnd
  -- Step 2: scanL kSep, popKBinArith, scanR isCur, scanR envEnd.
  have ha1 := (hT.runs_scanL_kSep (bo := bo) hVC regs (h := pAnc) (by omega)
    (by omega)).mono_band (lo' := lo) (hi' := hi)
    (by dsimp only [lo, evalStepLo_eq]; omega) (by dsimp only [hi, evalStepHi_eq]; omega)
  have ha2 := (runs_popKBinArith (K := K) (bo := bo) (if isForall then .mul else .add) regs T
    vA acc stk hT.hstk).mono_band (lo' := lo) (hi' := hi)
    (by dsimp only [lo, evalStepLo_eq]; simp; omega) (by dsimp only [hi, evalStepHi_eq]; omega)
  set regs1 := Function.update regs .rOp vA
  set T1 := Function.update (Function.update T (-(stk.length + 2 : ℤ)) (.inl MCAlpha.blank))
    (-(stk.length + 1 : ℤ)) (.inr acc')
  have hAppEq : (if isForall then KTMArithOp.mul else .add).apply acc vA = acc' := by
    cases isForall <;> rfl
  rw [hAppEq] at ha2
  have hT1 : EvalTapeAt ctx (setCurAt A pEnd) (acc' :: stk) qsCur T1 := hT.replace_pop2_k acc'
  have ha3 := (hT1.runs_scanR_cur_from_zero (bo := bo) hVC regs1 (by omega) hpEnd hCurP
    (fun i hi1 hi2 => by
      dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega)]
      exact hNoCur i hi1 (by omega))).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
    (by dsimp only [hi, evalStepHi_eq]; omega)
  have ha4 := (hT1.runs_scanR_envEnd_from_hdr (bo := bo) hVC regs1
    (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) hpEnd).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
    (by dsimp only [hi, evalStepHi_eq, envEnd]; omega)
  -- Step 3: `stepQuantFrame.toMCProg`, split on `a.val + 1 < m`.
  have hStepQ := runs_stepQuantFrame (A := setCurAt A pEnd) (hdrEndPos := ctx.hdrEndPos)
    (m := m) (x := x) (a := a) (s₀ := s₀) (qs := qs)
  have hNoQ : ∀ i : ℤ, pAnc < i → i ≤ ctx.hdrEndPos → isQuantMark (A i) = false := by
    intro i hi1 hi2
    have hna := hNoAnc i hi1 hi2
    cases hAi : A i with
    | sym s =>
      rw [hAi] at hna
      cases s <;> simp [isActiveAnc_eq] at hna ⊢
    | tok _ _ => simp
    | mBin _ _ => simp
  have hwrap : ∀ {TFin : ℤ → MCAlpha ⊕ K} {hFin : ℤ} {tB : ℕ},
      (ascendQuant (K := K) (bo := bo) isForall).Runs regs T pAnc regs1 TFin hFin lo hi tB →
      (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pEnd regs1 TFin hFin lo hi
        (1 + (((pEnd - 1 - pAnc).toNat + 1) + (tB + 1)) + 1) := fun hQ =>
    runs_ascendStep_of (K := K) (bo := bo) (pAnc := pAnc) (lo := lo) (hi := hi)
      allowLe hLe hT hVC (by omega) (by omega) hpEnd
      (by dsimp only [lo, evalStepLo_eq]; omega) (by dsimp only [hi, evalStepHi_eq]; omega) hCurP
      (Or.inl (by dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega), hAnc]
                  cases isForall <;> rfl))
      (fun i hi1 hi2 => by
        dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega)]
        exact hNoAnc i hi1 (by omega))
      (by
        have hAcell : setCurAt A pEnd pAnc = .sym (if isForall then .mQuantAll else .mQuantEx) := by
          dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega), hAnc]
        cases isForall <;> simpa [hAcell] using hQ)
  by_cases hlt : a.val + 1 < m
  · simp only [hlt, ↓reduceDIte] at hStepQ ⊢
    obtain ⟨tSt, htSt, hSt⟩ := hStepQ
    set qsNext := qs ++ [(x, ⟨a.val + 1, hlt⟩)]
    set loQ := ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    set pQRem := loQ + 1 + (x : ℤ) + 1 + ((a.val + 1 : ℕ) : ℤ)
    have hlenNext : (rtEnvBody s₀ qsNext).length = L := by
      simp [L, qsNext, qsCur, rtEnvBody_snoc, rtQuantFrame_length]
    have hpQRem_le : pQRem ≤ envEnd := by
      have : L = (rtEnvBody s₀ qs).length + (x + m + 2) := by
        simp [L, qsCur, rtEnvBody_snoc, rtQuantFrame_length]
      dsimp only [pQRem, loQ, envEnd]; omega
    have ha5 := (SymProg.runs_toMCProg (K := K) (bo := bo) stepQuantFrame hSt regs1 T1
      (fun i hi1 _ =>
        hT1.hright i (by dsimp only [loQ, EvalCtx.hdrEndPos_eq] at hi1; omega))).mono_band
      (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq, L, qsCur]; omega)
    set T2 := fun i => if loQ ≤ i ∧ i ≤ envEnd then
        .inl (rtEnvTape (setCurAt A pEnd) ctx.hdrEndPos s₀ qsNext i) else T1 i
    have hT2 : EvalTapeAt ctx (setCurAt A pEnd) (acc' :: stk) qsNext T2 :=
      hT1.of_sym_patch (by dsimp only [loQ, EvalCtx.hdrEndPos_eq]; omega)
        (fun i hi1 hi2 => by
          by_cases hH : i ≤ ctx.hdrEndPos
          · rw [rtEnvTape_lt _ _ _ _ hH, rtEnvTape_lt _ _ _ _ hH]
          · by_cases hS : i = ctx.hdrEndPos + 1
            · rw [hS, rtEnvTape_start, rtEnvTape_start]
            · set u := (i - (ctx.hdrEndPos + 2)).toNat
              have hu : u < (rtEnvBody s₀ qs).length := by dsimp only [loQ] at hi2; omega
              rw [show i = ctx.hdrEndPos + 2 + (u : ℤ) by omega,
                rtEnvTape_body _ _ _ _ (by rw [rtEnvBody_snoc, List.length_append]; omega),
                rtEnvTape_body _ _ _ _ (by rw [rtEnvBody_snoc, List.length_append]; omega)]
              simp only [qsCur, qsNext, rtEnvBody_snoc, List.getElem_append_left hu])
        (fun i hi' => by
          rw [rtEnvTape_gt _ _ _ _ (by dsimp only [envEnd] at hi'; omega),
            rtEnvTape_gt _ _ _ _ (by dsimp only [envEnd] at hi'; omega)])
    have hT2_qRem : T2 pQRem = .inl (.sym .qRem) := by
      rw [hT2.hright pQRem (by dsimp only [pQRem, loQ, EvalCtx.hdrEndPos_eq]; omega)]
      have hltQ : (rtEnvBody s₀ qs).length + (1 + x + 1 + (a.val + 1)) <
          (rtEnvBody s₀ qsNext).length := by
        rw [hlenNext, show L = (rtEnvBody s₀ qs).length + (x + m + 2) by
          simp [L, qsCur, rtEnvBody_snoc, rtQuantFrame_length]]; omega
      rw [show pQRem = ctx.hdrEndPos + 2 +
            (((rtEnvBody s₀ qs).length + (1 + x + 1 + (a.val + 1)) : ℕ) : ℤ) by
          dsimp only [pQRem, loQ]; omega,
        rtEnvTape_body _ _ _ _ hltQ]
      simp only [qsNext, rtEnvBody_snoc]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [rtQuantFrame_getElem x ⟨a.val + 1, hlt⟩ (1 + x + 1 + (a.val + 1)) (by omega)]
      have h1 : 1 + x + 1 + (a.val + 1) ≠ 0 := by omega
      have h2 : ¬(1 + x + 1 + (a.val + 1) ≤ x) := by omega
      have h3 : 1 + x + 1 + (a.val + 1) ≠ x + 1 := by omega
      have h4 : ¬(1 + x + 1 + (a.val + 1) ≤ x + 1 + (a.val + 1)) := by omega
      have h5 : 1 + x + 1 + (a.val + 1) = x + 2 + (a.val + 1) := by omega
      dsimp only
      simp only [h1, h2, h3, h4, ↓reduceIte]
      simp [h5]
    have hb1 := (hT2.runs_scanL_cur_from_env (bo := bo) regs1 (pCur := pEnd) (hStart := pQRem)
      (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) hpEnd
      (by dsimp only [pQRem, loQ]; omega) (by rw [hlenNext]; exact hpQRem_le) hCurP
      (fun i hi1 hi2 => by
        dsimp only [setCurAt_eq]; rw [Function.update_of_ne (by omega)]
        exact hNoCur i (by omega) hi2)).mono_band
      (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq, envEnd]; omega)
    have hCl := setCurAt_clear (ctx := ctx) (A := A) (by omega) hpEnd hApEnd
    have hb2 := (SymProg.runs_toMCProg (K := K) (bo := bo) clearCur hCl regs1 T2
      (fun i hi1 hi2 => by
        have hiEq : i = pEnd := by omega
        subst hiEq
        exact hT2.hdr_eq
          (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) hpEnd)).mono_band
      (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
    set TFin := fun i => if pEnd ≤ i ∧ i ≤ pEnd then .inl (A i) else T2 i
    have hTFinEq : TFin = Function.update T2 pEnd (.inl (A pEnd)) := by
      funext i; dsimp only [TFin]
      by_cases h1 : i = pEnd
      · subst h1; simp
      · simp [h1, show ¬ (pEnd ≤ i ∧ i ≤ pEnd) by omega]
    have hTFin : EvalTapeAt ctx A (acc' :: stk) qsNext TFin := by
      rw [hTFinEq]
      have h := hT2.update_hdr (p :=
        pEnd) (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega)
        hpEnd (A pEnd)
      have hEq : Function.update (setCurAt A pEnd) pEnd (A pEnd) = A := by
        funext i; dsimp only [setCurAt_eq]
        by_cases h1 : i = pEnd <;> simp [h1]
      rwa [hEq] at h
    have hb3 := (hTFin.runs_scanL_quant_from_env (bo := bo) regs1 (pQ := pAnc) (hStart := pEnd)
      (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) (by omega) (by omega) (by omega)
      (by rw [hAnc]; cases isForall <;> simp) hNoQ).mono_band
      (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
    have hb4 : (mcScanR (K := K) (bo := bo) (isSym (.tok .tBody false))).Runs regs1 TFin pAnc
        regs1 TFin (pAnc + 1 + (x : ℤ)) lo hi (x + 2) := by
      have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .tBody false)) regs1 TFin pAnc (x + 1)
        (fun k hk => by
          rw [hTFin.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) (by omega)]
          cases k with
          | zero => simp only [Nat.cast_zero, add_zero, hAnc]; cases isForall <;> simp
          | succ k' =>
            rw [show pAnc + ((k' + 1 : ℕ) : ℤ) = pAnc + 1 + (k' : ℤ) by omega, hxU k' (by omega)]
            simp)
        (by rw [show pAnc + ((x + 1 : ℕ) : ℤ) = pAnc + 1 + (x : ℤ) by omega,
              hTFin.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) (by omega),
              hBodyTok]; simp)
      rw [show pAnc + ((x + 1 : ℕ) : ℤ) = pAnc + 1 + (x : ℤ) by omega] at hsc
      exact hsc.mono_band (by dsimp only [lo, evalStepLo_eq]; omega)
        (by dsimp only [hi, evalStepHi_eq]; omega)
    have hb5 : (mcMove (K := K) (bo := bo) .left).Runs regs1 TFin (pAnc + 1 + (x : ℤ)) regs1 TFin
        (pAnc + 1 + (x : ℤ) + 1) lo hi 1 := by
      have hm' := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
        .rZero .left regs1 TFin (pAnc + 1 + (x : ℤ))
      simp only [KTMShift.delta_left] at hm'
      exact hm'.mono_band (by dsimp only [lo, evalStepLo_eq]; omega)
        (by dsimp only [hi, evalStepHi_eq]; omega)
    have hI := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero (isSym (.sym .qRem)) _
      ((popQuantFrame.toMCProg).seq <|
       (mcScanL isQuantMarkCell).seq <|
       (mcWriteSym (.tok (if isForall then .tForall else .tExists) false) .left).seq <|
       mcScanR isCurCell)
      (by rw [hT2_qRem]; simp) (hb1.seq (hb2.seq (hb3.seq (hb4.seq hb5))))
    have hQ := ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (hI.mono_band
      (by dsimp only [lo, evalStepLo_eq, pQRem, loQ]; omega)
      (by dsimp only [hi, evalStepHi_eq, envEnd]; omega))))))
    refine ⟨regs1, TFin, _, by simp [regs1], by simp [regs1], ?_, hTFin, hwrap hQ⟩
    dsimp only [W, B, envEnd] at *; omega
  · simp only [hlt, ↓reduceDIte] at hStepQ ⊢
    obtain ⟨tSt, htSt, hSt⟩ := hStepQ
    have ha5 := (SymProg.runs_toMCProg_unchanged (K := K) (bo := bo) stepQuantFrame hSt regs1 T1
      (fun i hi1 _ => hT1.hright i (by dsimp only [EvalCtx.hdrEndPos_eq] at hi1; omega))).mono_band
      (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq, L, qsCur]; omega)
    obtain ⟨tPop, htPop, hPop⟩ := runs_popQuantFrame (A := setCurAt A pEnd)
      (hdrEndPos := ctx.hdrEndPos) (m := m) (x := x) (a := a) (s₀ := s₀) (qs := qs)
      (fun i hi' => hVC.hgt i hi')
    set envEnd' := ctx.hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    have henvEnd'_le : envEnd' ≤ envEnd := by
      have : L = (rtEnvBody s₀ qs).length + (x + m + 2) := by
        simp [L, qsCur, rtEnvBody_snoc, rtQuantFrame_length]
      dsimp only [envEnd', envEnd]; omega
    have hb1 := (SymProg.runs_toMCProg (K := K) (bo := bo) popQuantFrame hPop regs1 T1
      (fun i hi1 _ => hT1.hright i (by
        dsimp only [envEnd', EvalCtx.hdrEndPos_eq] at hi1; omega))).mono_band
      (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq, L, qsCur]; omega)
    set T2 := fun i => if envEnd' ≤ i ∧ i ≤ envEnd then
        .inl (rtEnvTape (setCurAt A pEnd) ctx.hdrEndPos s₀ qs i) else T1 i
    have hT2 : EvalTapeAt ctx (setCurAt A pEnd) (acc' :: stk) qs T2 :=
      hT1.of_sym_patch (by dsimp only [envEnd', EvalCtx.hdrEndPos_eq]; omega)
        (fun i hi1 hi2 => by
          by_cases hH : i ≤ ctx.hdrEndPos
          · rw [rtEnvTape_lt _ _ _ _ hH, rtEnvTape_lt _ _ _ _ hH]
          · by_cases hS : i = ctx.hdrEndPos + 1
            · rw [hS, rtEnvTape_start, rtEnvTape_start]
            · set u := (i - (ctx.hdrEndPos + 2)).toNat
              have hu : u < (rtEnvBody s₀ qs).length := by dsimp only [envEnd'] at hi2; omega
              rw [show i = ctx.hdrEndPos + 2 + (u : ℤ) by omega,
                rtEnvTape_body _ _ _ _ hu,
                rtEnvTape_body _ _ _ _ (by rw [rtEnvBody_snoc, List.length_append]; omega)]
              simp only [qsCur, rtEnvBody_snoc, List.getElem_append_left hu])
        (fun i hi' => by
          rw [rtEnvTape_gt _ _ _ _ (by dsimp only [envEnd] at hi'; omega),
            rtEnvTape_gt _ _ _ _ (by dsimp only [envEnd] at hi'; omega)])
    have hb2 := (hT2.runs_scanL_quant_from_env (bo := bo) regs1 (pQ := pAnc) (hStart := envEnd')
      (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) (by omega)
      (by dsimp only [envEnd']; omega) (le_refl _)
      (by dsimp only [setCurAt_eq]
          rw [Function.update_of_ne (by omega), hAnc]; cases isForall <;> simp)
      (fun i hi1 hi2 => by
        dsimp only [setCurAt_eq]
        by_cases hE : i = pEnd
        · rw [hE, Function.update_self, hApEnd]
          by_cases hH : pEnd = ctx.hdrEndPos
          · rw [hH, ctx.hdrBase_hdrEnd]; simp
          · set k := (pEnd - (ctx.wSepPos + 1)).toNat
            have hk : k < ctx.toks.length := by
              dsimp only [EvalCtx.hdrEndPos_eq] at hH hpEnd
              dsimp only [EvalCtx.formStartPos_eq] at hpAnc1
              omega
            rw [show pEnd = ctx.wSepPos + 1 + (k : ℤ) by
              dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega, ctx.hdrBase_tok hk]
            simp
        · rw [Function.update_of_ne hE]; exact hNoQ i hi1 hi2)).mono_band
      (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq, envEnd']; omega)
    set qOrig : HdrTok := if isForall then .tForall else .tExists
    set A' := Function.update A pAnc (.tok qOrig false)
    set TFin := Function.update T2 pAnc (.inl (.tok qOrig false))
    have hA'Cur : Function.update (setCurAt A pEnd) pAnc (.tok qOrig false) = setCurAt A' pEnd := by
      funext i; dsimp only [setCurAt_eq, A']
      by_cases h1 : i = pAnc
      · subst h1; rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = pEnd
        · subst h2
          rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega)]
        · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
    have hTFin : EvalTapeAt ctx (setCurAt A' pEnd) (acc' :: stk) qs TFin := by
      have h := hT2.update_hdr (p :=
        pAnc) (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega)
        (by omega) (.tok qOrig false)
      rwa [hA'Cur] at h
    have hb3 : (mcWriteSym (K := K) (bo := bo) (.tok qOrig false) .left).Runs regs1 T2 pAnc
        regs1 TFin (pAnc + 1) lo hi 1 := by
      have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (.tok qOrig false) .left regs1 T2 pAnc
      simp only [KTMShift.delta_left] at hw
      exact hw.mono_band (by dsimp only [lo, evalStepLo_eq]; omega)
        (by dsimp only [hi, evalStepHi_eq]; omega)
    have hA'pEnd : A' pEnd = ctx.hdrBase pEnd := by
      dsimp only [A']; rw [Function.update_of_ne (by omega)]; exact hApEnd
    have hb4 := (hTFin.runs_scanR_cur_from_hdr (bo := bo) regs1 (pStart := pAnc + 1) (pCur := pEnd)
      (by dsimp only [EvalCtx.formStartPos_eq] at hpAnc1; omega) (by omega) hpEnd
      (setCurAt_self_isCur (by omega) hpEnd hA'pEnd)
      (fun i hi1 hi2 => by
        dsimp only [setCurAt_eq, A']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hNoCur i (by omega) (by omega))).mono_band
      (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo_eq]; omega)
      (by dsimp only [hi, evalStepHi_eq]; omega)
    have hI := FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero (isSym (.sym .qRem))
      ((mcScanL isCurCell).seq <|
       (clearCur.toMCProg).seq <|
       (mcScanL isQuantMarkCell).seq <|
       (mcScanR (isSym (.tok .tBody false))).seq <|
       mcMove .left)
      _ (by rw [hT1.envEnd_eq]; simp) (hb1.seq (hb2.seq (hb3.seq hb4)))
    have hQ := ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (hI.mono_band
      (by dsimp only [lo, evalStepLo_eq, envEnd, L, qsCur]; omega)
      (by dsimp only [hi, evalStepHi_eq, envEnd, L, qsCur]; omega))))))
    refine ⟨regs1, TFin, _, by simp [regs1], by simp [regs1], ?_, hTFin, hwrap hQ⟩
    dsimp only [W, B, envEnd, envEnd', L, qsCur] at *; omega

end EvalStepProofs

end Papers.arxiv_2502_12939
