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

public import Papers.arxiv_2502_12939.ModelCheckingEvalDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Step Verification of Algorithm 1 (`ModelCheckingEvalDescend`)

This module proves exact single-step execution theorems for every branch of `evalStep`
(`ModelCheckingEvalDefs`):

* `runs_evalStep_descendEqVar`: equality/disequality atoms `x = y`, `x ≠ y`.
* `runs_evalStep_descendRelAtom`: relational atoms `R(x̄)`, `¬R(x̄)`.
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

/-- Uniform right tape boundary sufficient for any single `evalStep` over runtime environment body
length `L`. -/
@[expose] def evalStepHi (ctx : EvalCtx τ m O φ₀ s₀ π) (L : ℕ) : ℤ :=
  ctx.hdrEndPos + 2 + (L : ℤ) + 3 * (ctx.P : ℤ) + (ctx.toks.length : ℤ) + (m : ℤ) + 12

theorem evalStepHi_eq (ctx : EvalCtx τ m O φ₀ s₀ π) (L : ℕ) :
    evalStepHi ctx L =
      ctx.hdrEndPos + 2 + (L : ℤ) + 3 * (ctx.P : ℤ) + (ctx.toks.length : ℤ) + (m : ℤ) + 12 := rfl

/-- Uniform left tape boundary sufficient for any single `evalStep` over `K`-stack depth `d`. -/
@[expose] def evalStepLo (d : ℕ) : ℤ := -((d : ℤ) + 3)

theorem evalStepLo_eq (d : ℕ) : evalStepLo d = -((d : ℤ) + 3) := rfl

theorem hdrEndPos_ge_three (ctx : EvalCtx τ m O φ₀ s₀ π) : 3 ≤ ctx.hdrEndPos := by
  have h1 := ctx.piStartPos_ge_one
  dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.wSepPos_eq]; omega

theorem m_le_hdrEndPos (ctx : EvalCtx τ m O φ₀ s₀ π) : m ≤ ctx.hdrEndPos.toNat := by
  have h1 := ctx.piStartPos_ge_one; have h2 := ctx.toks_length_eq
  dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.wSepPos_eq, EvalCtx.posF_eq,
    EvalCtx.posE_eq] at *; omega

theorem P_le_hdrEndPos (ctx : EvalCtx τ m O φ₀ s₀ π) : ctx.P ≤ ctx.hdrEndPos.toNat := by
  have h1 := ctx.piStartPos_ge_one
  dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.wSepPos_eq] at *; omega

theorem toks_le_hdrEndPos (ctx : EvalCtx τ m O φ₀ s₀ π) :
    ctx.toks.length ≤ ctx.hdrEndPos.toNat := by
  have h1 := ctx.piStartPos_ge_one
  dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.wSepPos_eq] at *; omega

/-- Shared tail for atomic descent (`eqVar`/`neqVar`/`relAtom`/`negRelAtom`): restore `orig` at
`pStart`, scan right to `.tEnd` at `pEnd - 1`, step to `pEnd`, and apply `setCur`. -/
private theorem runs_atomFinish {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {stk : List K}
    {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K} (regs : MCReg → K)
    {pStart pEnd lo hi : ℤ} {orig : HdrTok} {mark : MCSym}
    (hT : EvalTapeAt ctx (Function.update A pStart (.sym mark)) stk qs T)
    (hp1 : ctx.formStartPos < pStart) (hp2 : pStart + 1 < pEnd) (hp3 : pEnd ≤ ctx.hdrEndPos)
    (hlo : lo ≤ pStart) (hhi : pEnd ≤ hi)
    (hAStart : A pStart = .tok orig false)
    (hNoEnd : ∀ i : ℤ, pStart < i → i < pEnd - 1 → A i ≠ .tok .tEnd false)
    (hEnd : A (pEnd - 1) = .tok .tEnd false)
    (hApEnd : A pEnd = ctx.hdrBase pEnd) :
    ∃ TFin,
      EvalTapeAt ctx (setCurAt A pEnd) stk qs TFin ∧
      ((mcWriteSym (K := K) (bo := bo) (.tok orig false) .left).seq <|
       (mcScanR (isSym (.tok .tEnd false))).seq <|
       (mcMove .left).seq <|
       setCur.toMCProg).Runs regs T pStart regs TFin pEnd lo hi
         ((pEnd - 1 - (pStart + 1)).toNat + 5) := by
  set T1 := Function.update T pStart (.inl (.tok orig false))
  have hUpdA : Function.update (Function.update A pStart (.sym mark)) pStart
      (.tok orig false) = A :=
    by
      funext i
      by_cases h1 : i = pStart
      · subst h1; rw [Function.update_self, hAStart]
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
  have hT1 : EvalTapeAt ctx A stk qs T1 := by
    have h := hT.update_hdr (p := pStart) (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega)
      (by omega) (.tok orig false)
    rwa [hUpdA] at h
  have hw1 : (mcWriteSym (K := K) (bo := bo) (.tok orig false) .left).Runs regs T pStart regs T1
      (pStart + 1) lo hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.tok orig false) .left regs T pStart
    simp only [KTMShift.delta_left] at hw
    exact hw.mono_band (by omega) (by omega)
  set dE := (pEnd - 1 - (pStart + 1)).toNat
  have hdE : pStart + 1 + (dE : ℤ) = pEnd - 1 := by omega
  have hsc : (mcScanR (K := K) (bo := bo) (isSym (.tok .tEnd false))).Runs regs T1 (pStart + 1)
      regs T1 (pEnd - 1) lo hi (dE + 1) := by
    have hr := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.tok .tEnd false)) regs T1 (pStart + 1) dE
      (fun k hk => by
        rw [hT1.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)]
        simp only [isSym_inl_decide, decide_eq_false_iff_not]; exact hNoEnd _ (by omega) (by omega))
      (by rw [hdE, hT1.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega),
        hEnd]
          simp)
    rw [hdE] at hr; exact hr.mono_band (by omega) (by omega)
  have hm : (mcMove (K := K) (bo := bo) .left).Runs regs T1 (pEnd - 1) regs T1 pEnd lo hi 1 := by
    have hm' := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T1 (pEnd - 1)
    simp only [KTMShift.delta_left, show pEnd - 1 + 1 = pEnd by omega] at hm'
    exact hm'.mono_band (by omega) (by omega)
  have hcurRun := setCur_runs (ctx := ctx) (A := A) (by omega) hp3 hApEnd
  have hcurM := (SymProg.runs_toMCProg (K := K) (bo := bo) setCur hcurRun regs T1
    (fun i hi1 hi2 => by
      have hiEq : i = pEnd := by omega
      subst hiEq
      exact hT1.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) hp3)).mono_band
    (lo' := lo) (hi' := hi) (by omega) (by omega)
  set TFin := fun i => if pEnd ≤ i ∧ i ≤ pEnd then .inl (setCurAt A pEnd i) else T1 i
  have hTFinEq : TFin = Function.update T1 pEnd (.inl (setCurAt A pEnd pEnd)) := by
    funext i; dsimp only [TFin]
    by_cases h1 : i = pEnd
    · subst h1; simp
    · simp [h1, show ¬ (pEnd ≤ i ∧ i ≤ pEnd) by omega]
  have hTFin : EvalTapeAt ctx (setCurAt A pEnd) stk qs TFin := by
    rw [hTFinEq]
    have h := hT1.update_hdr (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) hp3
      (setCurAt A pEnd pEnd)
    have hAeq : Function.update A pEnd (setCurAt A pEnd pEnd) = setCurAt A pEnd := by
      funext i; dsimp only [setCurAt_eq]
      by_cases h1 : i = pEnd <;> simp [h1]
    rwa [hAeq] at h
  have htot := hw1.seq (hsc.seq (hm.seq hcurM))
  have htEq : 1 + (dE + 1 + (1 + 2)) = dE + 5 := by omega
  rw [htEq] at htot
  exact ⟨TFin, hTFin, htot⟩

/-! ### Step 1: Descent on Equality / Disequality Atoms -/

theorem runs_evalStep_descendEqVar (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {stk : List K}
    {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K} (regs : MCReg → K)
    {pStart : ℤ} {x y : ℕ} (isNeq : Bool)
    (hT : EvalTapeAt ctx A stk qs T) (hV : ValidHdrOverlay ctx A)
    (hdB : stk.length ≤ ctx.hdrEndPos.toNat + 2)
    (hp1 : ctx.formStartPos < pStart)
    (hp2 : pStart + 1 + (x : ℤ) + 1 + (y : ℤ) + 1 ≤ ctx.hdrEndPos)
    (hUnm : ∀ i : ℤ, pStart ≤ i → i ≤ ctx.hdrEndPos → A i = ctx.hdrBase i)
    (hSeg : ∀ k : ℕ, (hk : k < (encodeFormula
        (if isNeq then FOFormula.neqVar (τ := τ) (O := O) x y else .eqVar x y)).length) →
      ctx.hdrBase (pStart + (k : ℤ)) =
        .tok ((encodeFormula
          (if isNeq then FOFormula.neqVar (τ := τ) (O := O) x y else .eqVar x y))[k]'hk) false) :
    let pEnd := pStart + 1 + (x : ℤ) + 1 + (y : ℤ) + 1
    let val : K := evalFOPartial bo π (s₀ ++ qs)
      (if isNeq then FOFormula.neqVar (τ := τ) (O := O) x y else .eqVar x y)
    let B := ctx.hdrEndPos.toNat
    let W := B + (rtEnvBody s₀ qs).length + 1
    ∃ (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
      t ≤ 2500 * (B + 1) * W ∧
      EvalTapeAt ctx (setCurAt A pEnd) (val :: stk) qs TFin ∧
      (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pStart regs TFin pEnd
        (evalStepLo stk.length) (evalStepHi ctx (rtEnvBody s₀ qs).length) t := by
  dsimp only
  set pEnd := pStart + 1 + (x : ℤ) + 1 + (y : ℤ) + 1
  set B := ctx.hdrEndPos.toNat
  set L := (rtEnvBody s₀ qs).length
  set W := B + L + 1
  set lo := evalStepLo stk.length
  set hi := evalStepHi ctx L
  set orig : HdrTok := if isNeq then .tNeqVar else .tEqVar
  set envEnd := ctx.hdrEndPos + 2 + (L : ℤ)
  have hBge3 := hdrEndPos_ge_three ctx
  have hmB := m_le_hdrEndPos ctx
  have htokB := toks_le_hdrEndPos ctx
  have hlenF : (encodeFormula
      (if isNeq then FOFormula.neqVar (τ := τ) (O := O) x y else .eqVar x y)).length =
      x + y + 3 := by cases isNeq <;> (simp; omega)
  have hAStart : A pStart = .tok orig false := by
    rw [hUnm pStart (le_refl _) (by omega)]
    have h0 := hSeg 0 (by rw [hlenF]; omega)
    simp only [Nat.cast_zero, add_zero] at h0
    rw [h0]; cases isNeq <;> simp [orig]
  have hxU : ∀ j : ℕ, j < x → A (pStart + 1 + (j : ℤ)) = .tok .uOne false := by
    intro j hj
    rw [hUnm _ (by omega) (by omega),
      show pStart + 1 + (j : ℤ) = pStart + ((j + 1 : ℕ) : ℤ) by omega,
      hSeg (j + 1) (by rw [hlenF]; omega)]
    cases isNeq <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, encodeFormula_eqVar, encodeFormula_neqVar,
          List.append_assoc, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [encodeUnary_eq_replicate, hj])]
        simp [encodeUnary_eq_replicate]
  have hSep : A (pStart + 1 + (x : ℤ)) = .tok .tSep false := by
    rw [hUnm _ (by omega) (by omega),
      show pStart + 1 + (x : ℤ) = pStart + ((x + 1 : ℕ) : ℤ) by omega,
      hSeg (x + 1) (by rw [hlenF]; omega)]
    cases isNeq <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, encodeFormula_eqVar, encodeFormula_neqVar,
          List.append_assoc, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate])]
        simp [encodeUnary_eq_replicate]
  have hyU : ∀ j : ℕ, j < y → A (pStart + 1 + (x : ℤ) + 1 + (j : ℤ)) = .tok .uOne false := by
    intro j hj
    rw [hUnm _ (by omega) (by omega),
      show pStart + 1 + (x : ℤ) + 1 + (j : ℤ) = pStart + ((x + 2 + j : ℕ) : ℤ) by omega,
      hSeg (x + 2 + j) (by rw [hlenF]; omega)]
    cases isNeq <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, encodeFormula_eqVar, encodeFormula_neqVar,
          List.append_assoc, List.cons_append, show x + 2 + j = (x + 1 + j) + 1 by omega,
          List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate]; omega)]
        simp only [encodeUnary_length, show x + 1 + j - x = j + 1 by omega, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [encodeUnary_eq_replicate, hj])]
        simp [encodeUnary_eq_replicate]
  have hEnd : A (pStart + 1 + (x : ℤ) + 1 + (y : ℤ)) = .tok .tEnd false := by
    rw [hUnm _ (by omega) (by omega),
      show pStart + 1 + (x : ℤ) + 1 + (y : ℤ) = pStart + ((x + y + 2 : ℕ) : ℤ) by omega,
      hSeg (x + y + 2) (by rw [hlenF]; omega)]
    cases isNeq <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, encodeFormula_eqVar, encodeFormula_neqVar,
          List.append_assoc, List.cons_append, show x + y + 2 = (x + y + 1) + 1 by omega,
          List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate]; omega)]
        simp only [encodeUnary_length, show x + y + 1 - x = y + 1 by omega, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate])]
        simp [encodeUnary_eq_replicate]
  have hNoEnd : ∀ i : ℤ, pStart < i → i < pEnd - 1 → A i ≠ .tok .tEnd false := by
    intro i hi1 hi2
    by_cases h1 : i < pStart + 1 + (x : ℤ)
    · set j := (i - (pStart + 1)).toNat
      rw [show i = pStart + 1 + (j : ℤ) by omega, hxU j (by omega)]; simp
    · by_cases h2 : i = pStart + 1 + (x : ℤ)
      · rw [h2, hSep]; simp
      · set j := (i - (pStart + 1 + (x : ℤ) + 1)).toNat
        rw [show i = pStart + 1 + (x : ℤ) + 1 + (j : ℤ) by omega, hyU j (by omega)]; simp
  -- Step 1: write `.mAtomPos` at `pStart`, shift `+1`.
  set AM := Function.update A pStart (.sym .mAtomPos)
  set T1 := Function.update T pStart (.inl (.sym .mAtomPos))
  have hT1 : EvalTapeAt ctx AM stk qs T1 :=
    hT.update_hdr (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)
      (.sym .mAtomPos)
  have hs1 : (mcWriteSym (K := K) (bo := bo) (.sym .mAtomPos) .left).Runs regs T pStart regs T1
      (pStart + 1) lo hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .mAtomPos) .left regs T pStart
    simp only [KTMShift.delta_left] at hw
    exact hw.mono_band (by
      dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
      (by dsimp only [hi, evalStepHi]; omega)
  -- Step 2: run `evalEqVarSym isNeq` on `[pStart, hiEq]`.
  have hcleanAM : ∀ i : ℤ, pStart < i → i ≤ ctx.hdrEndPos →
      AM i ≠ .sym .mAtomPos ∧ AM i ≠ .sym .envEnd ∧ AM i ≠ .sym .idxEnd ∧
      AM i ≠ .sym .varMark ∧ AM i ≠ .sym .copyMark ∧ AM i ≠ .sym .qStart ∧ AM i ≠ .sym .qEnd := by
    intro i hi1 hi2
    dsimp only [AM]; rw [Function.update_of_ne (by omega)]
    have hc := hV.no_scratch (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) hi2
    exact ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨tEq, htEq, hEq⟩ := runs_evalEqVarSym (A := AM) (lo := pStart) (hdrEndPos := ctx.hdrEndPos)
    (pF := pStart) (m := m) (x := x) (y := y) (s₀ := s₀) (qs := qs) isNeq
    (le_refl _) (by omega) (Function.update_self _ _ _)
    (fun j hj => by dsimp only [AM]; rw [Function.update_of_ne (by omega)]; exact hxU j hj)
    (by dsimp only [AM]; rw [Function.update_of_ne (by omega)]; exact hSep)
    (fun j hj => by dsimp only [AM]; rw [Function.update_of_ne (by omega)]; exact hyU j hj)
    (by dsimp only [AM]; rw [Function.update_of_ne (by omega)]; exact hEnd)
    (fun i hi' => by dsimp only [AM]; rw [Function.update_of_ne (by omega)]; exact hV.hgt i hi')
    hcleanAM
  set resSym : MCSym :=
    match envLookup (s₀ ++ qs) x, envLookup (s₀ ++ qs) y with
    | some a, some b => if (if isNeq then a ≠ b else a = b) then .flagOk else .flagErr
    | _, _ => .flagErr
  have hEqM := (SymProg.runs_toMCProg (K := K) (bo := bo) (evalEqVarSym isNeq) hEq regs T1
    (fun i hi1 _ => hT1.hright i (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega))).mono_band
    (lo' := lo) (hi' := hi)
    (by
      dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
    (by dsimp only [hi, evalStepHi, envEnd, EvalCtx.hdrEndPos_eq,
      EvalCtx.formStartPos_eq] at *; omega)
  set T2 := Function.update T1 (envEnd + 1) (.inl (.sym resSym))
  have hT2Eq : (fun i => if pStart ≤ i ∧ i ≤ envEnd + (m : ℤ) + (x : ℤ) + (y : ℤ) + 6 then
      .inl (Function.update (rtEnvTape AM ctx.hdrEndPos s₀ qs) (envEnd + 1) (.sym resSym) i)
      else T1 i) = T2 := by
    funext i; dsimp only [T2]
    by_cases h1 : i = envEnd + 1
    · subst h1
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, by omega⟩ h), Function.update_self,
        Function.update_self]
    · by_cases hb : pStart ≤ i ∧ i ≤ envEnd + (m : ℤ) + (x : ℤ) + (y : ℤ) + 6
      · rw [ite_eq_left_iff.mpr (fun h => absurd hb h), Function.update_of_ne h1,
          Function.update_of_ne h1,
          hT1.hright i (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hb), Function.update_of_ne h1]
  change FlowProg.Runs (evalEqVarSym isNeq).toMCProg regs T1 (pStart + 1) regs
    (fun i => if pStart ≤ i ∧ i ≤ envEnd + (m : ℤ) + (x : ℤ) + (y : ℤ) + 6 then
      .inl (Function.update (rtEnvTape AM ctx.hdrEndPos s₀ qs) (envEnd + 1) (.sym resSym) i)
      else T1 i) (envEnd + 1) lo hi tEq at hEqM
  rw [hT2Eq] at hEqM
  -- Step 3: branch on `.flagOk`, erase `envEnd + 1`, push `val` onto `K`-stack, scan to `pStart`.
  set val : K := evalFOPartial bo π (s₀ ++ qs)
    (if isNeq then FOFormula.neqVar (τ := τ) (O := O) x y else .eqVar x y)
  have hValEq : val = if resSym = .flagOk then (1 : K) else 0 := by
    dsimp only [val, resSym]
    cases isNeq <;> simp only [Bool.false_eq_true, ↓reduceIte, evalFOPartial_eqVar,
      evalFOPartial_neqVar] <;>
    · cases envLookup (s₀ ++ qs) x <;> cases envLookup (s₀ ++ qs) y <;> simp
  have hRestBlank : Function.update T2 (envEnd + 1) (.inl MCAlpha.blank) = T1 := by
    funext i; dsimp only [T2]
    by_cases h1 : i = envEnd + 1
    · subst h1; rw [Function.update_self,
        hT1.hright _ (by dsimp only [envEnd, EvalCtx.hdrEndPos_eq]; omega),
        rtEnvTape_gt _ _ _ _ (by dsimp only [envEnd]; omega)]
      dsimp only [AM]; rw [Function.update_of_ne (by dsimp only [envEnd]; omega),
        hV.hgt _ (by dsimp only [envEnd]; omega)]
    · rw [Function.update_of_ne h1, Function.update_of_ne h1]
  have hPushBranch : ∀ (c : K),
      ((mcWriteSym (K := K) (bo := bo) MCAlpha.blank .right).seq <|
       (mcScanL (isSym (.sym .kSep))).seq <|
       (pushKConst c).seq <|
       mcScanR (isSym (.sym .mAtomPos))).Runs regs T2 (envEnd + 1) regs
        (Function.update T1 (-(stk.length + 1 : ℤ)) (.inr c)) pStart lo hi
        (1 + (envEnd.toNat + 1 + (2 * stk.length + 4 + (pStart.toNat + 1)))) := by
    intro c
    have ha1 : (mcWriteSym (K := K) (bo := bo) MCAlpha.blank .right).Runs regs T2 (envEnd + 1)
        regs T1 envEnd lo hi 1 := by
      have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero MCAlpha.blank .right regs T2 (envEnd + 1)
      simp only [KTMShift.delta_right, hRestBlank, show envEnd + 1 + -1 = envEnd by omega] at hw
      exact hw.mono_band (by dsimp only [lo, evalStepLo, envEnd]; omega)
        (by dsimp only [hi, evalStepHi, envEnd]; omega)
    have hVAM_kSep : ∀ i : ℤ, 1 ≤ i → i ≤ envEnd → T1 i ≠ .inl (.sym .kSep) := by
      intro i hi1 hi2; dsimp only [T1]
      by_cases h1 : i = pStart
      · subst h1; rw [Function.update_self]; simp
      · rw [Function.update_of_ne h1]; exact hT.no_kSep_pos hV hi1 hi2
    have ha2 : (mcScanL (K := K) (bo := bo) (isSym (.sym .kSep))).Runs regs T1 envEnd regs T1 0
        lo hi (envEnd.toNat + 1) := by
      have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.sym .kSep)) regs T1 envEnd envEnd.toNat
        (fun k hk => by
          have hne := hVAM_kSep (envEnd - (k : ℤ)) (by dsimp only [envEnd]; omega) (by omega)
          rcases hc : T1 (envEnd - (k : ℤ)) with g | v
          · simp only [isSym_inl_eq_false]; intro he; exact hne (by rw [hc, he])
          · rfl)
        (by rw [show envEnd - (envEnd.toNat : ℤ) = 0 by dsimp only [envEnd]; omega, hT1.hstk.sep]
            simp)
      rw [show envEnd - (envEnd.toNat : ℤ) = 0 by dsimp only [envEnd]; omega] at hsc
      exact hsc.mono_band (by dsimp only [lo, evalStepLo]; omega)
        (by dsimp only [hi, evalStepHi, envEnd]; omega)
    have ha3 := (runs_pushKConst (K := K) (bo := bo) c regs T1 stk hT1.hstk).mono_band
      (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo]; omega)
      (by dsimp only [hi, evalStepHi]; omega)
    set T3 := Function.update T1 (-(stk.length + 1 : ℤ)) (.inr c)
    have hT3 : EvalTapeAt ctx AM (c :: stk) qs T3 := hT1.push_k c
    have hpStartPos : 0 ≤ pStart := by
      have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1
      omega
    have ha4 : (mcScanR (K := K) (bo := bo) (isSym (.sym .mAtomPos))).Runs regs T3 0 regs T3 pStart
        lo hi (pStart.toNat + 1) := by
      have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.sym .mAtomPos)) regs T3 0 pStart.toNat
        (fun k hk => by
          rw [zero_add]
          by_cases hlt : (k : ℤ) < ctx.wSepPos
          · have hne := hT3.cell_ne_sym_of_lt_wSep (g := .sym .mAtomPos) (by simp) (by simp)
              (by simp) (by omega) hlt
            rcases hc : T3 (k : ℤ) with g | v
            · simp only [isSym_inl_eq_false]; intro he; exact hne (by rw [hc, he])
            · rfl
          · rw [hT3.hdr_eq (by omega) (by omega)]; dsimp only [AM]
            rw [Function.update_of_ne (by omega)]
            by_cases hW : (k : ℤ) = ctx.wSepPos
            · rw [hW, hV.hle _ (by dsimp only [EvalCtx.formStartPos_eq]; omega), ctx.hdrBase_wSep]
              simp
            · simp only [isSym_inl_decide, decide_eq_false_iff_not]
              exact (hV.no_scratch (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (by rw [zero_add, show (pStart.toNat : ℤ) = pStart by omega,
              hT3.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)]
            simp [AM])
      rw [zero_add, show (pStart.toNat : ℤ) = pStart by omega] at hsc
      exact hsc.mono_band (by dsimp only [lo, evalStepLo]; omega)
        (by dsimp only [hi, evalStepHi]; omega)
    exact ha1.seq (ha2.seq (ha3.seq ha4))
  set T3 := Function.update T1 (-(stk.length + 1 : ℤ)) (.inr val)
  have hs3 : (mcIteCell (K := K) (bo := bo) (isSym (.sym .flagOk))
      ((mcWriteSym MCAlpha.blank .right).seq <| (mcScanL (isSym (.sym .kSep))).seq <|
       (pushKConst 1).seq <| mcScanR (isSym (.sym .mAtomPos)))
      ((mcWriteSym MCAlpha.blank .right).seq <| (mcScanL (isSym (.sym .kSep))).seq <|
       (pushKConst 0).seq <| mcScanR (isSym (.sym .mAtomPos)))).Runs
      regs T2 (envEnd + 1) regs T3 pStart lo hi
      (1 + (envEnd.toNat + 1 + (2 * stk.length + 4 + (pStart.toNat + 1))) + 1) := by
    by_cases hok : resSym = .flagOk
    · have hval1 : val = 1 := by simp only [hValEq, hok, ↓reduceIte]
      have hT3eq : T3 = Function.update T1 (-(stk.length + 1 : ℤ)) (.inr 1) := by simp [T3, hval1]
      rw [hT3eq]
      exact (FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero (isSym (.sym .flagOk)) _ _
        (by dsimp only [T2]; rw [Function.update_self, hok]; simp)
        (hPushBranch 1)).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [lo, evalStepLo, envEnd]; omega)
        (by dsimp only [hi, evalStepHi, envEnd]; omega)
    · have hval0 : val = 0 := by simp only [hValEq, hok, ↓reduceIte]
      have hT3eq : T3 = Function.update T1 (-(stk.length + 1 : ℤ)) (.inr 0) := by simp [T3, hval0]
      rw [hT3eq]
      exact (FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero (isSym (.sym .flagOk)) _ _
        (by dsimp only [T2]; rw [Function.update_self]; simp [hok])
        (hPushBranch 0)).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [lo, evalStepLo, envEnd]; omega)
        (by dsimp only [hi, evalStepHi, envEnd]; omega)
  have hT3 : EvalTapeAt ctx AM (val :: stk) qs T3 := hT1.push_k val
  obtain ⟨TFin, hTFin, hs4⟩ := runs_atomFinish (K := K) (bo := bo) (ctx := ctx) (A := A) regs
    (pStart := pStart) (pEnd := pEnd) (lo := lo) (hi := hi) (orig := orig) (mark := .mAtomPos)
    hT3 hp1 (by dsimp only [pEnd]; omega) (by dsimp only [pEnd]; omega)
    (by
      dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
    (by dsimp only [hi, evalStepHi, pEnd]; omega) hAStart hNoEnd
    (by simpa [pEnd] using hEnd) (hUnm pEnd (by omega) hp2)
  have hDescBody := hs1.seq (hEqM.seq (hs3.seq hs4))
  have hSw : (descendStep (K := K) (bo := bo)).Runs regs T pStart regs TFin pEnd lo hi
      ((1 + (tEq + (1 + (envEnd.toNat + 1 + (2 * stk.length + 4 + (pStart.toNat + 1))) + 1 +
        ((pEnd - 1 - (pStart + 1)).toNat + 5)))) + 1) := by
    have hsw := FlowProg.runs_switchΓ (K := K) (bo := bo) .rZero id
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
      (by cases isNeq <;> simpa [hAStart, orig, descendEqVar_eq] using hDescBody)
    exact hsw.mono_band (lo' := lo) (hi' := hi) (by
      dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
      (by dsimp only [hi, evalStepHi]; omega)
  have hStep := (FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero isCurCell
    (ascendStep allowLe hLe) descendStep
    (by rw [hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega), hAStart]
        cases isNeq <;> rfl) hSw).mono_band
    (lo' := lo) (hi' := hi) (by
      dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
    (by dsimp only [hi, evalStepHi]; omega)
  refine ⟨TFin, _, ?_, hTFin, hStep⟩
  have hxy : x + y ≤ B := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1
    dsimp only [B]; omega
  have hD : (envEnd - pStart).toNat ≤ B + L + 2 := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1
    dsimp only [envEnd, B]; omega
  have hEqB : tEq ≤ 2400 * (B + 1) * W := by
    have h1 : x + y + m + 5 ≤ 5 * (B + 1) := by omega
    have h2 : 8 * (envEnd - pStart).toNat + 4 * x + 4 * y + 100 * (L + 2 + m) + 200 ≤ 480 * W := by
      dsimp only [W]; omega
    have hmul := Nat.mul_le_mul h1 h2
    have hring : 5 * (B + 1) * (480 * W) = 2400 * (B + 1) * W := by ring
    change tEq ≤ (x + y + m + 5) *
      (8 * (envEnd - pStart).toNat + 4 * x + 4 * y + 100 * (L + 2 + m) + 200) at htEq
    omega
  have hRestB : 1 + (1 + (envEnd.toNat + 1 + (2 * stk.length + 4 + (pStart.toNat + 1))) + 1 +
      ((pEnd - 1 - (pStart + 1)).toNat + 5)) + 1 + 1 ≤ 100 * (B + 1) * W := by
    have he1 : envEnd.toNat ≤ B + L + 2 := by dsimp only [envEnd, B]; omega
    have hpS : pStart.toNat ≤ B := by dsimp only [B]; omega
    have hdp : (pEnd - 1 - (pStart + 1)).toNat ≤ B := by
      have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1
      dsimp only [pEnd, B]; omega
    have hW1 : 100 * W ≤ 100 * (B + 1) * W := by
      have : 100 * W = 100 * 1 * W := by ring
      rw [this]; exact Nat.mul_le_mul_right W (Nat.mul_le_mul_left 100 (by omega))
    dsimp only [W, B] at *; omega
  have hSum : 2400 * (B + 1) * W + 100 * (B + 1) * W = 2500 * (B + 1) * W := by ring
  omega

/-! ### Step 2: Descent on Relational Atoms (`R(x̄)` / `¬R(x̄)`) -/

theorem runs_evalStep_descendRelAtom (allowLe : Bool) (hLe : allowLe = true → bo.AllowsOp .le)
    {ctx : EvalCtx τ m O φ₀ s₀ π} {A : ℤ → MCAlpha} {stk : List K}
    {qs : List (ℕ × Fin m)} {T : ℤ → MCAlpha ⊕ K} (regs : MCReg → K)
    {pStart : ℤ} {R : Fin τ.numRels} {vs : Fin (τ.arity R) → ℕ} (neg : Bool)
    (hT : EvalTapeAt ctx A stk qs T) (hV : ValidHdrOverlay ctx A)
    (hdB : stk.length ≤ ctx.hdrEndPos.toNat + 2)
    (hp1 : ctx.formStartPos < pStart)
    (hp2 : pStart + 1 + (R.val : ℤ) + ((encodeVarTuple vs).length : ℤ) ≤ ctx.hdrEndPos)
    (hUnm : ∀ i : ℤ, pStart ≤ i → i ≤ ctx.hdrEndPos → A i = ctx.hdrBase i)
    (hSeg : ∀ k : ℕ, (hk : k < (encodeFormula
        (if neg then FOFormula.negRelAtom (τ := τ) (O := O) R vs else .relAtom R vs)).length) →
      ctx.hdrBase (pStart + (k : ℤ)) =
        .tok ((encodeFormula
          (if neg then FOFormula.negRelAtom (τ := τ) (O := O) R vs else .relAtom R vs))[k]'hk)
          false) :
    let pEnd := pStart + 1 + (R.val : ℤ) + ((encodeVarTuple vs).length : ℤ)
    let val : K := evalFOPartial bo π (s₀ ++ qs)
      (if neg then FOFormula.negRelAtom (τ := τ) (O := O) R vs else .relAtom R vs)
    let B := ctx.hdrEndPos.toNat
    let W := B + (rtEnvBody s₀ qs).length + 1
    ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
      regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
      t ≤ 20000 * (B + 1) * W ∧
      EvalTapeAt ctx (setCurAt A pEnd) (val :: stk) qs TFin ∧
      (evalStep (K := K) (bo := bo) allowLe hLe).Runs regs T pStart regsFin TFin pEnd
        (evalStepLo stk.length) (evalStepHi ctx (rtEnvBody s₀ qs).length) t := by
  dsimp only
  set pEnd := pStart + 1 + (R.val : ℤ) + ((encodeVarTuple vs).length : ℤ)
  set B := ctx.hdrEndPos.toNat
  set L := (rtEnvBody s₀ qs).length
  set W := B + L + 1
  set lo := evalStepLo stk.length
  set hi := evalStepHi ctx L
  set mark : MCSym := if neg then .mAtomNeg else .mAtomPos
  set orig : HdrTok := if neg then .tRelNeg else .tRelPos
  set envEnd := ctx.hdrEndPos + 2 + (L : ℤ)
  have hBge3 := hdrEndPos_ge_three ctx
  have hmB := m_le_hdrEndPos ctx
  have hPB := P_le_hdrEndPos ctx
  have htokB := toks_le_hdrEndPos ctx
  have hVtLenPos : 1 ≤ (encodeVarTuple vs).length := by simp [encodeVarTuple_eq]
  have hlenF : (encodeFormula
      (if neg then FOFormula.negRelAtom (τ := τ) (O := O) R vs else .relAtom R vs)).length =
      1 + R.val + (encodeVarTuple vs).length := by cases neg <;> (simp; omega)
  have hAStart : A pStart = .tok orig false := by
    rw [hUnm pStart (le_refl _) (by omega)]
    have h0 := hSeg 0 (by rw [hlenF]; omega)
    simp only [Nat.cast_zero, add_zero] at h0
    rw [h0]; cases neg <;> simp [orig]
  have hRU : ∀ k : ℕ, k < R.val → A (pStart + 1 + (k : ℤ)) = .tok .uOne false := by
    intro k hk
    rw [hUnm _ (by omega) (by omega),
      show pStart + 1 + (k : ℤ) = pStart + ((k + 1 : ℕ) : ℤ) by omega,
      hSeg (k + 1) (by rw [hlenF]; omega)]
    cases neg <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, encodeFormula_relAtom, encodeFormula_negRelAtom,
          List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [encodeUnary_eq_replicate, hk])]
        simp [encodeUnary_eq_replicate]
  have hVt : ∀ q : ℕ, (hq : q < (encodeVarTuple vs).length) →
      A (pStart + 1 + (R.val : ℤ) + (q : ℤ)) = .tok ((encodeVarTuple vs)[q]'hq) false := by
    intro q hq
    rw [hUnm _ (by omega) (by omega),
      show pStart + 1 + (R.val : ℤ) + (q : ℤ) = pStart + ((1 + R.val + q : ℕ) : ℤ) by omega,
      hSeg (1 + R.val + q) (by rw [hlenF]; omega)]
    cases neg <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, encodeFormula_relAtom, encodeFormula_negRelAtom,
          List.cons_append, show 1 + R.val + q = (R.val + q) + 1 by omega, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate])]
        simp [encodeUnary_eq_replicate]
  have hVtEnd : (encodeVarTuple vs)[(encodeVarTuple vs).length - 1]'(by omega) = .tEnd := by
    simp only [encodeVarTuple_eq, List.length_append, List.length_cons, List.length_nil]
    rw [List.getElem_append_right (by omega)]; simp
  have hEnd : A (pEnd - 1) = .tok .tEnd false := by
    have heq : pEnd - 1 =
        pStart + 1 + (R.val : ℤ) + (((encodeVarTuple vs).length - 1 : ℕ) : ℤ) := by
      dsimp only [pEnd]; omega
    rw [heq, hVt _ (by omega), hVtEnd]
  have hNoEnd : ∀ i : ℤ, pStart < i → i < pEnd - 1 → A i ≠ .tok .tEnd false := by
    intro i hi1 hi2
    by_cases h1 : i < pStart + 1 + (R.val : ℤ)
    · set k := (i - (pStart + 1)).toNat
      rw [show i = pStart + 1 + (k : ℤ) by omega, hRU k (by omega)]; simp
    · set q := (i - (pStart + 1 + (R.val : ℤ))).toNat
      have hq : q < ((List.finRange (τ.arity R)).map fun j =>
          .tSep :: encodeUnary (vs j)).flatten.length := by
        have hl : (encodeVarTuple vs).length =
            ((List.finRange (τ.arity R)).map fun j =>
              .tSep :: encodeUnary (vs j)).flatten.length + 1 := by
          simp [encodeVarTuple_eq]
        dsimp only [pEnd] at hi2; omega
      rw [show i = pStart + 1 + (R.val : ℤ) + (q : ℤ) by omega,
        hVt q (by dsimp only [pEnd] at hi2; omega)]
      simp only [encodeVarTuple_eq]
      rw [List.getElem_append_left hq]
      have hmem := List.getElem_mem hq
      simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨_, ⟨j, rfl⟩, hj⟩
      rcases List.mem_cons.mp hj with h | h
      · rw [h]; simp
      · rw [encodeUnary_eq_replicate, List.mem_replicate] at h; rw [h.2]; simp
  -- Step 1: mark `pStart` with `mark` (`.stay`).
  set AM := Function.update A pStart (.sym mark)
  set T1 := Function.update T pStart (.inl (.sym mark))
  have hT1 : EvalTapeAt ctx AM stk qs T1 :=
    hT.update_hdr (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega) (.sym mark)
  have hs1 : (mcWriteSym (K := K) (bo := bo) (.sym mark) .stay).Runs regs T pStart regs T1 pStart
      lo hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym mark) .stay regs T pStart
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    exact hw.mono_band (by
      dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
      (by dsimp only [hi, evalStepHi]; omega)
  -- Step 2: run `computeRelIdxSym neg`.
  have hordV : ctx.wSepPos + 1 + ((1 + m + 1 + (encodeVocab τ).length : ℕ) : ℤ) < pStart := by
    dsimp only [EvalCtx.formStartPos_eq, EvalCtx.posF_eq, EvalCtx.posE_eq] at hp1; omega
  have hcleanAM : ∀ i : ℤ, ctx.wSepPos + 1 < i → i ≤ ctx.hdrEndPos →
      AM i ≠ .tok .domStart false ∧
      (i ≠ ctx.wSepPos + 1 + ((1 + m : ℕ) : ℤ) → AM i ≠ .tok .vocabStart false) ∧
      (i ≠ pStart → AM i ≠ .sym mark) ∧
      AM i ≠ .sym .envEnd ∧ AM i ≠ .sym .idxStart ∧ AM i ≠ .sym .idxSep ∧ AM i ≠ .sym .idxEnd ∧
      AM i ≠ .sym .copyMark ∧ AM i ≠ .sym .argMark ∧ AM i ≠ .sym .vMark ∧ AM i ≠ .sym .uMark ∧
      AM i ≠ .sym .varMark ∧ AM i ≠ .sym .qStart ∧ AM i ≠ .sym .qEnd := by
    intro i hi1 hi2
    dsimp only [AM]
    by_cases h1 : i = pStart
    · subst h1; rw [Function.update_self]
      cases neg <;> refine ⟨by simp [mark], fun _ => by simp [mark], fun h => absurd rfl h,
        by simp [mark], by simp [mark], by simp [mark], by simp [mark], by simp [mark],
        by simp [mark], by simp [mark], by simp [mark], by simp [mark], by simp [mark],
        by simp [mark]⟩
    · rw [Function.update_of_ne h1]
      have hc := hV.no_scratch (by omega) hi2
      refine ⟨hV.no_domStart_gt hi1 hi2,
        fun hne => hV.no_vocabStart_ne hi1 hi2 (by dsimp only [EvalCtx.posV_eq]; omega),
        fun _ => by
          cases neg <;> simp only [mark]
          · exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨AIdx, tIdx, htIdx, hIdx, hResIdx⟩ :=
    runs_computeRelIdxSym (A := AM) (wSepPos := ctx.wSepPos) (hdrEndPos := ctx.hdrEndPos)
      (pA := pStart) (τ := τ) (m := m) (s₀ := s₀) (qs := qs) (R := R) (vs := vs) neg ctx.hm
      hordV hp2
      (by dsimp only [AM]; rw [Function.update_of_ne (by omega),
            hV.hle _ (by
              dsimp only [EvalCtx.formStartPos_eq, EvalCtx.posF_eq, EvalCtx.posE_eq]; omega),
            ctx.hdrBase_domStart])
      (fun k hk => by dsimp only [AM]; rw [Function.update_of_ne (by omega),
            hV.hle _ (by
              dsimp only [EvalCtx.formStartPos_eq, EvalCtx.posF_eq, EvalCtx.posE_eq]; omega),
            ctx.hdrBase_domOne hk])
      (by
        dsimp only [AM]; rw [Function.update_of_ne (by omega),
          hV.hle _ (by
            dsimp only [EvalCtx.formStartPos_eq, EvalCtx.posF_eq, EvalCtx.posE_eq]; omega)]
        exact ctx.hdrBase_vocabStart)
      (fun k hk => by
        dsimp only [AM]; rw [Function.update_of_ne (by omega),
          hV.hle _ (by
            dsimp only [EvalCtx.formStartPos_eq, EvalCtx.posF_eq, EvalCtx.posE_eq]; omega)]
        exact ctx.hdrBase_vocab hk)
      (by
        dsimp only [AM]; rw [Function.update_of_ne (by omega),
          hV.hle _ (by
            dsimp only [EvalCtx.formStartPos_eq, EvalCtx.posF_eq, EvalCtx.posE_eq]; omega)]
        exact ctx.hdrBase_envStart)
      (Function.update_self _ _ _)
      (fun k hk => by dsimp only [AM]; rw [Function.update_of_ne (by omega)]; exact hRU k hk)
      (fun q hq => by dsimp only [AM]; rw [Function.update_of_ne (by omega)]; exact hVt q hq)
      (fun i hi' => by dsimp only [AM]; rw [Function.update_of_ne (by omega)]; exact hV.hgt i hi')
      hcleanAM
  set hiIdx := envEnd + 1 + 3 * (ctx.P : ℤ) + ((encodeVarTuple vs).length : ℤ) + 8
  have hVtLeTok : (encodeVarTuple vs).length ≤ ctx.toks.length := by
    have h1 := ctx.toks_length_eq
    dsimp only [EvalCtx.hdrEndPos_eq, EvalCtx.formStartPos_eq] at hp1 hp2; omega
  have hVocLeTok : (encodeVocab τ).length ≤ ctx.toks.length := by
    have h1 := ctx.toks_length_eq; dsimp only [EvalCtx.posF_eq, EvalCtx.posE_eq] at h1; omega
  have hhiIdx_le : hiIdx ≤ hi := by
    dsimp only [hiIdx, hi, evalStepHi, envEnd, EvalCtx.P_eq]; omega
  have hIdxM := (SymProg.runs_toMCProg (K := K) (bo := bo) (computeRelIdxSym neg) hIdx regs T1
    (fun i hi1 _ => hT1.hright i (by omega))).mono_band
    (lo' := lo) (hi' := hi)
    (by
      dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.wSepPos_eq]; omega) hhiIdx_le
  set val : K := evalFOPartial bo π (s₀ ++ qs)
    (if neg then FOFormula.negRelAtom (τ := τ) (O := O) R vs else .relAtom R vs)
  have htIdxB : tIdx ≤ 18000 * (B + 1) * W := by
    set V := (encodeVocab τ).length + (encodeVarTuple vs).length
    have hVB : V ≤ 2 * B := by omega
    have hDB : (envEnd - ctx.wSepPos).toNat ≤ B + L + 2 := by
      have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.wSepPos_eq, envEnd, B]; omega
    have h1 : 20 * encLength τ m + 12 * V + 32 ≤ 44 * (B + 1) := by
      dsimp only [EvalCtx.P_eq] at hPB; omega
    have h2 : 4 * (envEnd - ctx.wSepPos).toNat + 84 * (L + 2 + 2 * encLength τ m) + 4 * V + 200 ≤
        400 * W := by dsimp only [EvalCtx.P_eq] at hPB; dsimp only [W]; omega
    have hmul := Nat.mul_le_mul h1 h2
    have hring : 44 * (B + 1) * (400 * W) = 17600 * (B + 1) * W := by ring
    change tIdx ≤ (20 * encLength τ m + 12 * V + 32) *
      (4 * (envEnd - ctx.wSepPos).toNat + 84 * (L + 2 + 2 * encLength τ m) + 4 * V + 200) at htIdx
    rw [hring] at hmul
    exact htIdx.trans (hmul.trans (Nat.mul_le_mul_right W
      (Nat.mul_le_mul_right (B + 1) (by omega))))
  have hT1_noMark : ∀ i : ℤ, 0 ≤ i → i < pStart → T1 i ≠ .inl (.sym mark) := by
    intro i hi0 hiP
    by_cases hlt : i < ctx.wSepPos
    · exact hT1.cell_ne_sym_of_lt_wSep (by cases neg <;> simp [mark])
        (by cases neg <;> simp [mark]) (by cases neg <;> simp [mark]) hi0 hlt
    · rw [hT1.hdr_eq (by omega) (by dsimp only [pEnd] at hp2; omega)]
      dsimp only [AM]; rw [Function.update_of_ne (by omega)]
      by_cases hW : i = ctx.wSepPos
      · rw [hW, hV.hle _ (by dsimp only [EvalCtx.formStartPos_eq]; omega), ctx.hdrBase_wSep]
        cases neg <;> simp [mark]
      · have hc := hV.no_scratch (i := i) (by omega) (by dsimp only [pEnd] at hp2; omega)
        cases neg <;> simp only [mark]
        · exact fun h => hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Sum.inl.inj h)
        · exact fun h => hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Sum.inl.inj h)
  -- Step 3: branch on `.flagErr` vs `.idxStart` and obtain `(regs3, T3)` at `pStart`.
  have hMid : ∃ (regs3 : MCReg → K) (T3 : ℤ → MCAlpha ⊕ K) (t3 : ℕ),
      regs3 .rZero = regs .rZero ∧ regs3 .rOne = regs .rOne ∧
      t3 ≤ 1500 * (B + 1) * W ∧
      EvalTapeAt ctx AM (val :: stk) qs T3 ∧
      (mcIteCell (K := K) (bo := bo) (isSym (.sym .flagErr))
        ((mcWriteSym MCAlpha.blank .right).seq <|
         (mcScanL (isSym (.sym .kSep))).seq <|
         (pushKConst 0).seq <|
         mcScanR (isSym (.sym mark)))
        (readPiFromIdx.seq <|
         (mcScanR (isSym (.sym .idxEnd))).seq <|
         ((symEraseL (symEq (.sym .envEnd))).toMCProg).seq <|
         mcScanL (isSym (.sym mark)))).Runs regs
        (fun i => if ctx.wSepPos + 1 ≤ i ∧ i ≤ hiIdx then .inl (AIdx i) else T1 i) (envEnd + 1)
        regs3 T3 pStart lo hi t3 := by
    rcases hResIdx with ⟨args, hargs, rfl⟩ | ⟨⟨i0, hnone⟩, rfl⟩
    · set idx := literalIndex τ m ⟨R, !neg, args⟩
      have hidxLt : idx < ctx.P := literalIndex_lt_encLength τ ctx.hm _
      have hvalEq : val = (encodeInterpFin τ π)[idx]'(by rw [ctx.pi_length]; exact hidxLt) := by
        rw [getElem_encodeInterpFin_literalIndex τ ctx.hm π ⟨R, !neg, args⟩]
        have hall : ∀ i, (envLookup (s₀ ++ qs) (vs i)).isSome = true := fun i => by simp [hargs i]
        have hget : (fun i => (envLookup (s₀ ++ qs) (vs i)).get (hall i)) = args := by
          funext i; simp [hargs i]
        dsimp only [val]
        cases neg <;> simp [evalFOPartial_relAtom, evalFOPartial_negRelAtom, hall, hget]
      set lIdx : List MCAlpha := [.sym .idxStart] ++ List.replicate idx (.tok .uOne false) ++
        [.sym .idxEnd]
      set T2 := tapePatch T1 (envEnd + 1) (lIdx.map Sum.inl)
      have hT2Eq : (fun i => if ctx.wSepPos + 1 ≤ i ∧ i ≤ hiIdx then
          .inl (tapePatch (rtEnvTape AM ctx.hdrEndPos s₀ qs) (envEnd + 1) lIdx i) else T1 i) =
          T2 := by
        funext i; dsimp only [T2]
        by_cases hmem : envEnd + 1 ≤ i ∧ i < envEnd + 1 + (lIdx.length : ℤ)
        · have hin : ctx.wSepPos + 1 ≤ i ∧ i ≤ hiIdx := by
            simp only [lIdx, List.length_append, List.length_cons, List.length_nil,
              List.length_replicate] at hmem
            dsimp only [hiIdx, envEnd, EvalCtx.hdrEndPos_eq, EvalCtx.P_eq] at hmem hidxLt ⊢; omega
          rw [ite_eq_left_iff.mpr (fun h => absurd hin h)]
          set u := (i - (envEnd + 1)).toNat
          have hu : u < lIdx.length := by omega
          rw [show i = envEnd + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ hu,
            tapePatch_apply_of_mem _ _ _ (by simp [hu]), List.getElem_map]
        · have hout : i < envEnd + 1 ∨ envEnd + 1 + (lIdx.length : ℤ) ≤ i := by omega
          rcases hout with hlt | hge
          · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
            split_ifs with hb
            · exact (hT1.hright i (by omega)).symm
            · rfl
          · rw [tapePatch_apply_of_ge _ _ _ hge, tapePatch_apply_of_ge _ _ _ (by simpa using hge)]
            split_ifs with hb
            · exact (hT1.hright i (by omega)).symm
            · rfl
      rw [hT2Eq]
      have hT2_lt : ∀ i : ℤ, i < envEnd + 1 → T2 i = T1 i := fun i hi' =>
        tapePatch_apply_of_lt _ _ _ hi'
      have hT2_stk : KStackAt T2 stk := hT1.hstk.congr_nonpos fun i hi' =>
        hT2_lt i (by dsimp only [envEnd]; omega)
      have hT2_idxStart : T2 (envEnd + 1) = .inl (.sym .idxStart) := by
        have h0 := tapePatch_apply_of_mem T1 (envEnd + 1) (lIdx.map (Sum.inl (β := K))) (k := 0)
          (by simp [lIdx])
        simpa [T2, lIdx] using h0
      have hT2_idxU : ∀ k : ℕ, k < idx → T2 (envEnd + 1 + 1 + (k : ℤ)) = .inl (.tok .uOne false) :=
        fun k hk => by
          rw [show envEnd + 1 + 1 + (k : ℤ) = (envEnd + 1) + ((k + 1 : ℕ) : ℤ) by omega]
          dsimp only [T2]; rw [tapePatch_apply_of_mem _ _ _ (by simp [lIdx]; omega),
            List.getElem_map]
          simp only [lIdx, List.cons_append, List.nil_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simp [hk]), List.getElem_replicate]
      have hT2_idxEnd : T2 (envEnd + 1 + 1 + (idx : ℤ)) = .inl (.sym .idxEnd) := by
        rw [show envEnd + 1 + 1 + (idx : ℤ) = (envEnd + 1) + ((idx + 1 : ℕ) : ℤ) by omega]
        dsimp only [T2]; rw [tapePatch_apply_of_mem _ _ _ (by simp [lIdx]), List.getElem_map]
        simp only [lIdx, List.cons_append, List.nil_append, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp)]; simp
      have hUniq : ∀ i : ℤ, 1 ≤ i → i ≤ envEnd + 1 + (idx : ℤ) + 1 →
          T2 i ≠ .inl (.sym .kSep) ∧
          (i ≠ ctx.piStartPos → T2 i ≠ .inl (.sym .piStart)) ∧
          (i ≠ envEnd + 1 → T2 i ≠ .inl (.sym .idxStart)) ∧
          T2 i ≠ .inl (.sym .piMark) ∧ T2 i ≠ .inl (.sym .uMark) := by
        intro i hi1 hi2
        by_cases hge : envEnd + 1 ≤ i
        · set u := (i - (envEnd + 1)).toNat
          have hu : u < lIdx.length := by simp [lIdx]; omega
          have hiU : T2 i = .inl (lIdx[u]'hu) := by
            rw [show i = envEnd + 1 + (u : ℤ) by omega]; dsimp only [T2]
            rw [tapePatch_apply_of_mem _ _ _ (by simp [hu]), List.getElem_map]
          rw [hiU]
          have hmem := List.getElem_mem hu
          simp only [lIdx, List.mem_append, List.mem_singleton, List.mem_replicate] at hmem
          rcases hmem with ((h | ⟨_, h⟩) | h)
          · rw [h]
            refine ⟨by simp, fun _ => by simp, fun hne => ?_, by simp, by simp⟩
            exfalso
            have hu0 : u = 0 := by
              by_contra hu0'
              have hne1 : lIdx[u]'hu ≠ .sym .idxStart := by
                obtain ⟨u', hu'⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
                simp only [lIdx, hu', List.cons_append, List.nil_append, List.getElem_cons_succ]
                by_cases hlt : u' < idx
                · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]; simp
                · rw [List.getElem_append_right (by simp; omega)]; simp
              exact hne1 h
            exact hne (by omega)
          · rw [h]; exact ⟨by simp, fun _ => by simp, fun _ => by simp, by simp, by simp⟩
          · rw [h]; exact ⟨by simp, fun _ => by simp, fun _ => by simp, by simp, by simp⟩
        · rw [hT2_lt i (by omega)]
          by_cases hltW : i < ctx.wSepPos
          · rw [hT1.hleft i hi1 hltW]
            by_cases h1 : i < ctx.piStartPos
            · rw [ctx.hP.hpad i hi1 h1]
              exact ⟨by simp, fun _ => by simp, fun _ => by simp, by simp, by simp⟩
            · by_cases h2 : i = ctx.piStartPos
              · rw [h2, ctx.hP.hpiStart]
                exact ⟨by simp, fun hne => absurd rfl hne, fun _ => by simp, by simp, by simp⟩
              · set k := (i - (ctx.piStartPos + 1)).toNat
                have hk : k < (encodeInterpFin τ π).length := by
                  rw [ctx.pi_length]; dsimp only [EvalCtx.wSepPos_eq] at hltW; omega
                rw [show i = ctx.piStartPos + 1 + (k : ℤ) by omega, ctx.hP.hpi k hk]
                exact ⟨by simp, fun _ => by simp, fun _ => by simp, by simp, by simp⟩
          · rw [hT1.hright i (by omega)]
            by_cases hW : i = ctx.wSepPos
            · rw [hW, rtEnvTape_lt _ _ _ _ (by dsimp only [EvalCtx.hdrEndPos_eq]; omega)]
              dsimp only [AM]
              rw [Function.update_of_ne (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega),
                hV.hle _ (by dsimp only [EvalCtx.formStartPos_eq]; omega), ctx.hdrBase_wSep]
              exact ⟨by simp, fun _ => by simp, fun _ => by simp, by simp, by simp⟩
            · by_cases hH : i ≤ ctx.hdrEndPos
              · rw [rtEnvTape_lt _ _ _ _ hH]
                dsimp only [AM]
                by_cases hP' : i = pStart
                · subst hP'; rw [Function.update_self]
                  cases neg <;> exact ⟨by simp [mark], fun _ => by simp [mark],
                    fun _ => by simp [mark], by simp [mark], by simp [mark]⟩
                · rw [Function.update_of_ne hP']
                  have hc := hV.no_scratch (by omega) hH
                  exact ⟨fun h => hc.1 (Sum.inl.inj h), fun _ h => hc.2.1 (Sum.inl.inj h),
                    fun _ h => hc.2.2.2.2.2.2.2.2.2.2.2.1 (Sum.inl.inj h),
                    fun h => hc.2.2.1 (Sum.inl.inj h), fun h => hc.2.2.2.2.2.2.2.1 (Sum.inl.inj h)⟩
              · by_cases hS : i = ctx.hdrEndPos + 1
                · rw [hS, rtEnvTape_start]
                  exact ⟨by simp, fun _ => by simp, fun _ => by simp, by simp, by simp⟩
                · by_cases hE : i = envEnd
                  · rw [hE, rtEnvTape_end]
                    exact ⟨by simp, fun _ => by simp, fun _ => by simp, by simp, by simp⟩
                  · set u := (i - (ctx.hdrEndPos + 2)).toNat
                    have hu : u < L := by dsimp only [envEnd] at hge hE; omega
                    rw [show i = ctx.hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
                    rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                      (rw [h]; exact ⟨by simp, fun _ => by simp,
                        fun _ => by simp, by simp, by simp⟩)
      obtain ⟨tRead, htRead, hRead⟩ := runs_readPiFromIdx (K := K) (bo := bo) regs T2 stk
        (piBase := ctx.piStartPos + 1) (idxPos := envEnd + 1)
        (pi := encodeInterpFin τ π) (idx := idx)
        hT2_stk (by have := ctx.piStartPos_ge_one; omega)
        (by rw [show ctx.piStartPos + 1 - 1 = ctx.piStartPos by omega,
              hT2_lt _ (by dsimp only [envEnd, EvalCtx.hdrEndPos_eq, EvalCtx.wSepPos_eq]; omega),
              hT1.hleft _ ctx.piStartPos_ge_one (by dsimp only [EvalCtx.wSepPos_eq]; omega),
              ctx.hP.hpiStart])
        (by rw [ctx.pi_length]; dsimp only [envEnd, EvalCtx.hdrEndPos_eq,
          EvalCtx.wSepPos_eq]; omega)
        (by rw [ctx.pi_length]; exact hidxLt)
        (fun k hk => by
          rw [hT2_lt _ (by
              rw [ctx.pi_length] at hk
              dsimp only [envEnd, EvalCtx.hdrEndPos_eq, EvalCtx.wSepPos_eq]; omega),
            hT1.hleft _ (by have := ctx.piStartPos_ge_one; omega)
              (by rw [ctx.pi_length] at hk; dsimp only [EvalCtx.wSepPos_eq]; omega),
            ctx.hP.hpi k hk])
        hT2_idxStart hT2_idxU hT2_idxEnd
        (fun i hi1 hi2 => by
          have hu := hUniq i hi1 hi2
          exact ⟨hu.1, fun hne => hu.2.1 (by omega), hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩)
      set regs3 := Function.update regs .rSave
        ((encodeInterpFin τ π)[idx]'(by rw [ctx.pi_length]; exact hidxLt))
      set T2p := Function.update T2 (-(stk.length + 1 : ℤ)) (.inr val)
      rw [← hvalEq] at hRead
      have hRead' := hRead.mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [lo, evalStepLo]; omega) (by dsimp only [hi, evalStepHi, envEnd]; omega)
      set pEndIdx := envEnd + 1 + 1 + (idx : ℤ)
      have hpEndIdxPos : 0 ≤ pEndIdx := by dsimp only [pEndIdx, envEnd]; omega
      have hScIdx : (mcScanR (K := K) (bo := bo) (isSym (.sym .idxEnd))).Runs regs3 T2p 0 regs3 T2p
          pEndIdx lo hi (pEndIdx.toNat + 1) := by
        have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym .idxEnd)) regs3 T2p 0 pEndIdx.toNat
          (fun k hk => by
            rw [zero_add]; dsimp only [T2p]; rw [Function.update_of_ne (by omega)]
            by_cases hge : envEnd + 1 ≤ (k : ℤ)
            · set u := ((k : ℤ) - (envEnd + 1)).toNat
              have hu : u < idx + 1 := by dsimp only [pEndIdx] at hk; omega
              rw [show (k : ℤ) = envEnd + 1 + (u : ℤ) by omega]; dsimp only [T2]
              rw [tapePatch_apply_of_mem _ _ _ (by simp [lIdx]; omega), List.getElem_map]
              rcases eq_or_ne u 0 with hu0 | hu0
              · simp [lIdx, hu0]
              · obtain ⟨u', hu'⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
                simp only [lIdx, hu', List.cons_append, List.nil_append, List.getElem_cons_succ]
                rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]; simp
            · rw [hT2_lt (k : ℤ) (by omega)]
              by_cases hltW : (k : ℤ) < ctx.wSepPos
              · have hne := hT1.cell_ne_sym_of_lt_wSep (g := .sym .idxEnd) (by simp) (by simp)
                  (by simp) (by omega) hltW
                rcases hc : T1 (k : ℤ) with g | v
                · simp only [isSym_inl_decide,
                  decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
                · rfl
              · rw [hT1.hright (k : ℤ) (by omega)]
                by_cases hW : (k : ℤ) = ctx.wSepPos
                · rw [hW, rtEnvTape_lt _ _ _ _ (by dsimp only [EvalCtx.hdrEndPos_eq]; omega)]
                  dsimp only [AM]
                  rw [Function.update_of_ne (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega),
                    hV.hle _ (by dsimp only [EvalCtx.formStartPos_eq]; omega), ctx.hdrBase_wSep]
                  simp
                · by_cases hH : (k : ℤ) ≤ ctx.hdrEndPos
                  · rw [rtEnvTape_lt _ _ _ _ hH]; dsimp only [AM]
                    by_cases hP' : (k : ℤ) = pStart
                    · rw [hP', Function.update_self]; cases neg <;> simp [mark]
                    · rw [Function.update_of_ne hP']; simp only [isSym_inl_decide,
                      decide_eq_false_iff_not]
                      exact (hV.no_scratch (by omega) hH).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  · by_cases hS : (k : ℤ) = ctx.hdrEndPos + 1
                    · rw [hS, rtEnvTape_start]; simp
                    · by_cases hE : (k : ℤ) = envEnd
                      · rw [hE, rtEnvTape_end]; simp
                      · set u := ((k : ℤ) - (ctx.hdrEndPos + 2)).toNat
                        have hu : u < L := by dsimp only [envEnd] at hge hE; omega
                        rw [show (k : ℤ) = ctx.hdrEndPos + 2 + (u : ℤ) by omega,
                          rtEnvTape_body _ _ _ _ hu]
                        rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                          (rw [h]; simp))
          (by rw [zero_add, show (pEndIdx.toNat : ℤ) = pEndIdx by omega]
              dsimp only [T2p]; rw [Function.update_of_ne (by omega), hT2_idxEnd]; simp)
        rw [zero_add, show (pEndIdx.toNat : ℤ) = pEndIdx by omega] at hsc
        exact hsc.mono_band (by dsimp only [lo, evalStepLo]; omega)
          (by dsimp only [hi, evalStepHi, pEndIdx, envEnd]; omega)
      -- Erase `[envEnd + 1 .. pEndIdx]` back to `blank`.
      set AIdxS := tapePatch (rtEnvTape AM ctx.hdrEndPos s₀ qs) (envEnd + 1) lIdx
      have hEr := runs_symEraseL (symEq (.sym .envEnd)) AIdxS pEndIdx (idx + 2)
        (fun k hk => by
          set u := idx + 1 - k
          have hu : u < lIdx.length := by simp [lIdx]; omega
          dsimp only [AIdxS]
          rw [show pEndIdx - (k : ℤ) = envEnd + 1 + (u : ℤ) by dsimp only [pEndIdx, u]; omega,
            tapePatch_apply_of_mem _ _ _ hu]
          have hmem := List.getElem_mem hu
          simp only [lIdx, List.mem_append, List.mem_singleton, List.mem_replicate] at hmem
          rcases hmem with ((h | ⟨_, h⟩) | h) <;> (rw [h]; simp))
        (by rw [show pEndIdx - ((idx + 2 : ℕ) : ℤ) = envEnd by dsimp only [pEndIdx]; omega]
            dsimp only [AIdxS]; rw [tapePatch_apply_of_lt _ _ _ (by omega), rtEnvTape_end]; simp)
      have hErEq : tapePatch AIdxS (pEndIdx - ((idx + 2 : ℕ) : ℤ) + 1)
          (List.replicate (idx + 2) MCAlpha.blank) = rtEnvTape AM ctx.hdrEndPos s₀ qs := by
        rw [show pEndIdx - ((idx + 2 : ℕ) : ℤ) + 1 = envEnd + 1 by dsimp only [pEndIdx]; omega]
        funext i; dsimp only [AIdxS]
        by_cases hlt : i < envEnd + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hmem : i < envEnd + 1 + ((idx + 2 : ℕ) : ℤ)
          · set u := (i - (envEnd + 1)).toNat
            rw [show i = envEnd + 1 + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp; omega), List.getElem_replicate,
              rtEnvTape_gt _ _ _ _ (by dsimp only [envEnd] at hlt ⊢; omega)]
            dsimp only [AM]; rw [Function.update_of_ne (by dsimp only [envEnd] at hlt ⊢; omega),
              hV.hgt _ (by dsimp only [envEnd] at hlt ⊢; omega)]
          · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
              tapePatch_apply_of_ge _ _ _ (by simp [lIdx]; omega)]
      rw [hErEq, show pEndIdx - ((idx + 2 : ℕ) : ℤ) = envEnd by dsimp only [pEndIdx]; omega] at hEr
      have hErM := (SymProg.runs_toMCProg (K := K) (bo := bo) (symEraseL (symEq (.sym .envEnd)))
        hEr regs3 T2p (fun i hi1 _ => by
          dsimp only [T2p, T2, AIdxS]
          rw [Function.update_of_ne (by dsimp only [envEnd] at hi1; omega)]
          by_cases h1 : i = envEnd
          · rw [h1, tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ (by omega),
              hT1.hright envEnd (by dsimp only [envEnd, EvalCtx.hdrEndPos_eq]; omega)]
          · set u := (i - (envEnd + 1)).toNat
            by_cases hu : u < lIdx.length
            · rw [show i = envEnd + 1 + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by simp [hu]), List.getElem_map,
                tapePatch_apply_of_mem _ _ _ hu]
            · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                tapePatch_apply_of_ge _ _ _ (by omega),
                hT1.hright i (by
                  dsimp only [envEnd, EvalCtx.hdrEndPos_eq] at hi1; omega)])).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo, envEnd]; omega)
        (by dsimp only [hi, evalStepHi, pEndIdx, envEnd]; omega)
      set T3 := Function.update T1 (-(stk.length + 1 : ℤ)) (.inr val)
      have hT3Eq : (fun i => if envEnd ≤ i ∧ i ≤ pEndIdx then
          .inl (rtEnvTape AM ctx.hdrEndPos s₀ qs i) else T2p i) = T3 := by
        funext i; dsimp only [T3, T2p, T2]
        by_cases hband : envEnd ≤ i ∧ i ≤ pEndIdx
        · rw [ite_eq_left_iff.mpr (fun h => absurd hband h),
            Function.update_of_ne (by dsimp only [envEnd] at hband; omega),
            hT1.hright i (by dsimp only [envEnd, EvalCtx.hdrEndPos_eq] at hband; omega)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hband)]
          by_cases hneg : i = -(stk.length + 1 : ℤ)
          · subst hneg; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hneg, Function.update_of_ne hneg]
            rcases lt_or_ge i envEnd with hlt | hge
            · exact tapePatch_apply_of_lt _ _ _ (by omega)
            · exact tapePatch_apply_of_ge _ _ _ (by simp [lIdx, pEndIdx] at hband ⊢; omega)
      rw [hT3Eq] at hErM
      have hT3 : EvalTapeAt ctx AM (val :: stk) qs T3 := hT1.push_k val
      set dBack := (envEnd - pStart).toNat
      have hdBack : envEnd - (dBack : ℤ) = pStart := by dsimp only [dBack, envEnd]; omega
      have hScBack : (mcScanL (K := K) (bo := bo) (isSym (.sym mark))).Runs regs3 T3 envEnd
          regs3 T3 pStart lo hi (dBack + 1) := by
        have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym mark)) regs3 T3 envEnd dBack
          (fun k hk => by
            set i := envEnd - (k : ℤ)
            rw [hT3.hright i (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega)]
            by_cases hH : i ≤ ctx.hdrEndPos
            · rw [rtEnvTape_lt _ _ _ _ hH]; dsimp only [AM]; rw [Function.update_of_ne (by omega)]
              have hc := hV.no_scratch (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) hH
              simp only [isSym_inl_decide, decide_eq_false_iff_not]
              cases neg <;> simp only [mark]
              · exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              · exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            · by_cases hS : i = ctx.hdrEndPos + 1
              · rw [hS, rtEnvTape_start]; cases neg <;> simp [mark]
              · by_cases hE : i = envEnd
                · rw [hE, rtEnvTape_end]; cases neg <;> simp [mark]
                · set u := (i - (ctx.hdrEndPos + 2)).toNat
                  have hu : u < L := by dsimp only [envEnd] at hE ⊢; omega
                  rw [show i = ctx.hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
                  rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                    (rw [h]; cases neg <;> simp [mark]))
          (by
            rw [hdBack, hT3.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega)
              (by omega)]
            simp [AM])
        rw [hdBack] at hsc
        exact hsc.mono_band (by
          dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
          dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
          (by dsimp only [hi, evalStepHi, envEnd]; omega)
      refine ⟨regs3, T3, _, by simp [regs3], by simp [regs3], ?_, hT3,
        (FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero (isSym (.sym .flagErr)) _ _
          (by rw [hT2_idxStart]; simp)
          (hRead'.seq (hScIdx.seq (hErM.seq hScBack)))).mono_band
          (by dsimp only [lo, evalStepLo, envEnd]; omega)
          (by dsimp only [hi, evalStepHi, envEnd]; omega)⟩
      have hM : (envEnd + 1 + (idx : ℤ) + 2).toNat ≤ 2 * W + 2 := by
        dsimp only [envEnd, W, B]; omega
      have htReadB : tRead ≤ 100 * (B + 1) * W := by
        have h1 : idx + 2 ≤ 2 * (B + 1) := by omega
        have h2 : 2 * (envEnd + 1 + (idx : ℤ) + 2).toNat + 15 ≤ 20 * W := by
          dsimp only [W]; omega
        have hmul := Nat.mul_le_mul h1 h2
        have h3 : 2 * stk.length + 15 ≤ 20 * W := by dsimp only [W, B] at hdB ⊢; omega
        nlinarith only [htRead, hmul, h3]
      have hpE : pEndIdx.toNat ≤ 2 * W + 2 := by dsimp only [pEndIdx, envEnd, W, B]; omega
      have hdBk : dBack ≤ W + 2 := by
        have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq,
          EvalCtx.wSepPos_eq] at hp1
        dsimp only [dBack, envEnd, W, B]; omega
      have hidxW : idx ≤ W := by dsimp only [W, B]; omega
      have hBW : W ≤ (B + 1) * W := Nat.le_mul_of_pos_left W (by omega)
      dsimp only [W] at *; nlinarith only [htReadB, hpE, hdBk, hidxW, hBW]
    · -- Unbound variable: `val = 0`, erase `.flagErr`, push `0`, scan right to `mark`.
      have hval0 : val = 0 := by
        have hnot : ¬ ∀ i, (envLookup (s₀ ++ qs) (vs i)).isSome = true := fun h => by
          have := h i0; simp [hnone] at this
        dsimp only [val]
        cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, evalFOPartial_relAtom,
          evalFOPartial_negRelAtom, hnot, ↓reduceDIte]
      set T2 := Function.update T1 (envEnd + 1) (.inl (.sym .flagErr))
      have hT2Eq : (fun i => if ctx.wSepPos + 1 ≤ i ∧ i ≤ hiIdx then
          .inl (Function.update (rtEnvTape AM ctx.hdrEndPos s₀ qs) (envEnd + 1) (.sym .flagErr) i)
          else T1 i) = T2 := by
        funext i; dsimp only [T2]
        by_cases h1 : i = envEnd + 1
        · subst h1
          rw [ite_eq_left_iff.mpr (fun h =>
            absurd ⟨by dsimp only [envEnd, EvalCtx.hdrEndPos_eq]; omega,
            by dsimp only [hiIdx]; omega⟩ h), Function.update_self, Function.update_self]
        · split_ifs with hb
          · rw [Function.update_of_ne h1, Function.update_of_ne h1, hT1.hright i (by omega)]
          · rw [Function.update_of_ne h1]
      rw [hT2Eq]
      have hRestBlank : Function.update T2 (envEnd + 1) (.inl MCAlpha.blank) = T1 := by
        funext i; dsimp only [T2]
        by_cases h1 : i = envEnd + 1
        · subst h1; rw [Function.update_self,
            hT1.hright _ (by dsimp only [envEnd, EvalCtx.hdrEndPos_eq]; omega),
            rtEnvTape_gt _ _ _ _ (by dsimp only [envEnd]; omega)]
          dsimp only [AM]; rw [Function.update_of_ne (by dsimp only [envEnd]; omega),
            hV.hgt _ (by dsimp only [envEnd]; omega)]
        · rw [Function.update_of_ne h1, Function.update_of_ne h1]
      have ha1 : (mcWriteSym (K := K) (bo := bo) MCAlpha.blank .right).Runs regs T2 (envEnd + 1)
          regs T1 envEnd lo hi 1 := by
        have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero MCAlpha.blank .right regs T2 (envEnd + 1)
        simp only [KTMShift.delta_right, hRestBlank, show envEnd + 1 + -1 = envEnd by omega] at hw
        exact hw.mono_band (by dsimp only [lo, evalStepLo, envEnd]; omega)
          (by dsimp only [hi, evalStepHi, envEnd]; omega)
      have ha2 : (mcScanL (K := K) (bo := bo) (isSym (.sym .kSep))).Runs regs T1 envEnd regs T1 0
          lo hi (envEnd.toNat + 1) := by
        have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym .kSep)) regs T1 envEnd envEnd.toNat
          (fun k hk => by
            dsimp only [T1]
            by_cases hP' : envEnd - (k : ℤ) = pStart
            · rw [hP', Function.update_self]; cases neg <;> simp [mark]
            · rw [Function.update_of_ne hP']
              have hne := hT.no_kSep_pos hV (i := envEnd - (k : ℤ))
                (by dsimp only [envEnd]; omega) (by omega)
              rcases hc : T (envEnd - (k : ℤ)) with g | v
              · simp only [isSym_inl_decide,
                decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
              · rfl)
          (by rw [show envEnd - (envEnd.toNat : ℤ) = 0 by dsimp only [envEnd]; omega, hT1.hstk.sep]
              simp)
        rw [show envEnd - (envEnd.toNat : ℤ) = 0 by dsimp only [envEnd]; omega] at hsc
        exact hsc.mono_band (by dsimp only [lo, evalStepLo]; omega)
          (by dsimp only [hi, evalStepHi, envEnd]; omega)
      have ha3 := (runs_pushKConst (K := K) (bo := bo) (0 : K) regs T1 stk hT1.hstk).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [lo, evalStepLo]; omega)
        (by dsimp only [hi, evalStepHi]; omega)
      set T3 := Function.update T1 (-(stk.length + 1 : ℤ)) (.inr (0 : K))
      have hpStartPos : 0 ≤ pStart := by
        have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq,
          EvalCtx.wSepPos_eq] at hp1
        omega
      have ha4 : (mcScanR (K := K) (bo := bo) (isSym (.sym mark))).Runs regs T3 0 regs T3 pStart
          lo hi (pStart.toNat + 1) := by
        have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym mark)) regs T3 0 pStart.toNat
          (fun k hk => by
            rw [zero_add]; dsimp only [T3]; rw [Function.update_of_ne (by omega)]
            have hne := hT1_noMark (k : ℤ) (by omega) (by omega)
            rcases hc : T1 (k : ℤ) with g | v
            · simp only [isSym_inl_eq_false]; intro he; exact hne (by rw [hc, he])
            · rfl)
          (by rw [zero_add, show (pStart.toNat : ℤ) = pStart by omega]; dsimp only [T3]
              rw [Function.update_of_ne (by omega),
                hT1.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega)]
              simp [AM])
        rw [zero_add, show (pStart.toNat : ℤ) = pStart by omega] at hsc
        exact hsc.mono_band (by dsimp only [lo, evalStepLo]; omega)
          (by dsimp only [hi, evalStepHi]; omega)
      refine ⟨regs, T3, _, rfl, rfl, ?_, by rw [hval0]; exact hT1.push_k 0,
        (FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero (isSym (.sym .flagErr)) _ _
          (by dsimp only [T2]; rw [Function.update_self]; simp)
          (ha1.seq (ha2.seq (ha3.seq ha4)))).mono_band
          (by dsimp only [lo, evalStepLo, envEnd]; omega)
          (by dsimp only [hi, evalStepHi, envEnd]; omega)⟩
      have he1 : envEnd.toNat ≤ B + L + 2 := by dsimp only [envEnd, B]; omega
      have hpS : pStart.toNat ≤ B := by dsimp only [B]; omega
      have hWle : 20 * W ≤ 1500 * (B + 1) * W := by
        have : 20 * W = 20 * 1 * W := by ring
        rw [this]; exact Nat.mul_le_mul_right W (by omega)
      dsimp only [W, B] at *; omega
  obtain ⟨regs3, T3, t3, hr3_0, hr3_1, ht3, hT3, hRun3⟩ := hMid
  obtain ⟨TFin, hTFin, hs4⟩ := runs_atomFinish (K := K) (bo := bo) (ctx := ctx) (A := A) regs3
    (pStart := pStart) (pEnd := pEnd) (lo := lo) (hi := hi) (orig := orig) (mark := mark)
    hT3 hp1 (by dsimp only [pEnd]; omega) (by dsimp only [pEnd]; omega)
    (by
      dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
    (by dsimp only [hi, evalStepHi, pEnd]; omega) hAStart hNoEnd hEnd (hUnm pEnd (by omega) hp2)
  have hDescBody := hs1.seq (hIdxM.seq (hRun3.seq hs4))
  have hSw : (descendStep (K := K) (bo := bo)).Runs regs T pStart regs3 TFin pEnd lo hi
      ((1 + (tIdx + (t3 + ((pEnd - 1 - (pStart + 1)).toNat + 5)))) + 1) := by
    have hsw := FlowProg.runs_switchΓ (K := K) (bo := bo) .rZero id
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
      (by cases neg <;> simpa [hAStart, orig, mark, descendRelAtom_eq] using hDescBody)
    exact hsw.mono_band (lo' := lo) (hi' := hi) (by
      dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
      (by dsimp only [hi, evalStepHi]; omega)
  have hStep := (FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero isCurCell
    (ascendStep allowLe hLe) descendStep
    (by rw [hT.hdr_eq (by dsimp only [EvalCtx.formStartPos_eq] at hp1; omega) (by omega), hAStart]
        cases neg <;> rfl) hSw).mono_band
    (lo' := lo) (hi' := hi) (by
      dsimp only [lo, evalStepLo]; have := ctx.piStartPos_ge_one
      dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1; omega)
    (by dsimp only [hi, evalStepHi]; omega)
  refine ⟨regs3, TFin, _, hr3_0, hr3_1, ?_, hTFin, hStep⟩
  have hdp : (pEnd - 1 - (pStart + 1)).toNat ≤ B := by
    have := ctx.piStartPos_ge_one; dsimp only [EvalCtx.formStartPos_eq, EvalCtx.wSepPos_eq] at hp1
    dsimp only [pEnd, B]; omega
  have hWle : 500 * W ≤ 500 * (B + 1) * W := by
    have : 500 * W = 500 * 1 * W := by ring
    rw [this]; exact Nat.mul_le_mul_right W (Nat.mul_le_mul_left 500 (by omega))
  have hSum : 18000 * (B + 1) * W + 1500 * (B + 1) * W + 500 * (B + 1) * W =
      20000 * (B + 1) * W := by ring
  dsimp only [W] at *; omega

end EvalStepProofs

end Papers.arxiv_2502_12939
