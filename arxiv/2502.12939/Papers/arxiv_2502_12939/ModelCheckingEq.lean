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

public import Papers.arxiv_2502_12939.ModelCheckingEqCmp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symbolic Equality and Inequality Atom Evaluation (`ModelCheckingEq`)

This module verifies exact symbolic evaluation of equality / inequality atoms `x = y` and `x ≠ y`
using `cmpHitWithIdx` (`ModelCheckingEqCmp`) and `lookupVarFromPos` / `lookupVarOver` /
`appendHitToIdxEnd` (`ModelCheckingVarCopy`):

* `evalEqVarSym`: evaluates `eqVar x y` (`isNeq = false`) or `neqVar x y` (`isNeq = true`) on
  `rtEnvTape`, leaving `.flagOk` (for `1 : K`) or `.flagErr` (for `0 : K`) at `envEnd + 1` and
  restoring the runtime environment with zero aliasing even when `x = y`.
-/

public section

namespace Papers.arxiv_2502_12939

private def eqVarBoundX (isNeq : Bool) : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .envEnd))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.write (.sym .idxStart) .left).seq <|
  (SymProg.write (.sym .idxEnd) .right).seq <|
  (SymProg.scanL (symEq (.sym .valHit))).seq <|
  appendHitToIdxEnd.seq <|
  (SymProg.scanL (symEq (.sym .mAtomPos))).seq <|
  (SymProg.scanR (symEq (.tok .tSep false))).seq <|
  (SymProg.move .left).seq <|
  (lookupVarOver .idxEnd).seq <|
  scanValHit.seq <|
  SymProg.ite (symEq (.sym .valHit))
    (cmpHitWithIdx isNeq)
    ((SymProg.scanR (symEq (.sym .idxEnd))).seq <|
     (symEraseL (symEq (.sym .envEnd))).seq <|
     (SymProg.move .left).seq <|
     SymProg.write (.sym .flagErr) .stay)

/-- Evaluate an equality (`isNeq = false`) or inequality (`isNeq = true`) atom starting at
`pF + 1` (with `A pF = .sym .mAtomPos`, followed by `uOne^x, .tSep, uOne^y, .tEnd`). Restores
`rtEnvTape` and writes `.flagOk` (`1 : K`) or `.flagErr` (`0 : K`) at `envEnd + 1`. -/
def evalEqVarSym (isNeq : Bool) : SymProg MCAlpha :=
  lookupVarFromPos.seq <|
  scanValHit.seq <|
  SymProg.ite (symEq (.sym .valHit))
    (eqVarBoundX isNeq)
    ((SymProg.scanR (symEq (.sym .envEnd))).seq <|
     (SymProg.move .left).seq <|
     SymProg.write (.sym .flagErr) .stay)

private theorem runs_eqVarBoundX {A : ℤ → MCAlpha} {lo hdrEndPos pF : ℤ} {m x y : ℕ} {a : Fin m}
    {s₀ qs : List (ℕ × Fin m)} {prefX sufX : List MCAlpha} (isNeq : Bool)
    (hlo : lo ≤ pF) (hord : pF + 1 + (x : ℤ) + 1 + (y : ℤ) ≤ hdrEndPos)
    (hpF : A pF = .sym .mAtomPos)
    (hxU : ∀ j : ℕ, j < x → A (pF + 1 + (j : ℤ)) = .tok .uOne false)
    (hSep : A (pF + 1 + (x : ℤ)) = .tok .tSep false)
    (hyU : ∀ j : ℕ, j < y → A (pF + 1 + (x : ℤ) + 1 + (j : ℤ)) = .tok .uOne false)
    (hEnd : A (pF + 1 + (x : ℤ) + 1 + (y : ℤ)) = .tok .tEnd false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hcleanA : ∀ i : ℤ, pF < i → i ≤ hdrEndPos →
      A i ≠ .sym .mAtomPos ∧ A i ≠ .sym .envEnd ∧ A i ≠ .sym .idxEnd ∧
      A i ≠ .sym .varMark ∧ A i ≠ .sym .copyMark ∧ A i ≠ .sym .qStart ∧ A i ≠ .sym .qEnd)
    (hHX : entriesMarkHit (rtEnvEntries s₀ qs) x =
      prefX ++ [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++ sufX)
    (hBX : entriesBody (rtEnvEntries s₀ qs) =
      prefX ++ [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false) ++ sufX)
    (hhdX : ∀ g, sufX.head? = some g → g ≠ .tok .uOne false) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let pHitX := hdrEndPos + 2 + (prefX.length : ℤ)
    let hi := envEnd + (m : ℤ) + (x : ℤ) + (y : ℤ) + 6
    let D := (envEnd - lo).toNat
    let L := (rtEnvBody s₀ qs).length + 2
    let W := 8 * D + 4 * x + 4 * y + 100 * (L + m) + 200
    let resSym : MCSym :=
      match envLookup (s₀ ++ qs) y with
      | some b => if (if isNeq then a ≠ b else a = b) then .flagOk else .flagErr
      | none => .flagErr
    ∃ t ≤ (y + m + 3) * W,
      (eqVarBoundX isNeq).Runs (rtEnvHitTape A hdrEndPos s₀ qs x) pHitX
        (Function.update (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) (.sym resSym))
        (envEnd + 1) lo hi t := by
  dsimp only
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pHitX := hdrEndPos + 2 + (prefX.length : ℤ)
  set hi := envEnd + (m : ℤ) + (x : ℤ) + (y : ℤ) + 6
  set D := (envEnd - lo).toNat; set L := (rtEnvBody s₀ qs).length + 2
  set W := 8 * D + 4 * x + 4 * y + 100 * (L + m) + 200
  set T0 := rtEnvTape A hdrEndPos s₀ qs; set THX := rtEnvHitTape A hdrEndPos s₀ qs x
  have haLt : a.val < m := a.isLt
  have hlenEqX : (rtEnvBody s₀ qs).length = prefX.length + 1 + a.val + sufX.length := by
    rw [rtEnvBody_eq_entriesBody, hBX]; simp; omega
  have hlenHX : (entriesMarkHit (rtEnvEntries s₀ qs) x).length = (rtEnvBody s₀ qs).length := by
    rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody]
  have hTHX_hit : THX pHitX = .sym .valHit := by
    dsimp only [THX, rtEnvHitTape_eq]
    rw [show pHitX = hdrEndPos + 1 + ((prefX.length + 1 : ℕ) : ℤ) by simp [pHitX]; omega,
      tapePatch_apply_of_mem _ _ _ (by simp [hHX])]
    simp only [hHX, List.cons_append, List.nil_append, List.append_assoc, List.getElem_cons_succ,
      List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
  set dRE := (envEnd - pHitX).toNat
  have hdRE : pHitX + (dRE : ℤ) = envEnd := by simp [dRE, pHitX, envEnd, hlenEqX]; omega
  have hb1 : (SymProg.scanR (symEq (.sym .envEnd))).Runs THX pHitX THX envEnd lo hi (dRE + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .envEnd)) THX pHitX dRE
      (fun q hq => by
        set u := prefX.length + q
        have hu : u < (rtEnvBody s₀ qs).length := by simp [u, dRE, pHitX, envEnd] at hq ⊢; omega
        have huH : u < (entriesMarkHit (rtEnvEntries s₀ qs) x).length := by rw [hlenHX]; exact hu
        dsimp only [THX, rtEnvHitTape_eq]
        rw [show pHitX + (q : ℤ) = hdrEndPos + 1 + ((u + 1 : ℕ) : ℤ) by simp [pHitX, u]; omega,
          tapePatch_apply_of_mem _ _ _ (by simp [hlenHX]; omega)]
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
          List.getElem_append_left huH]
        rcases entriesMarkHit_mem (List.getElem_mem huH) with h | h | h | h | h <;>
          (rw [h]; simp))
      (by rw [hdRE]; dsimp only [THX, rtEnvHitTape_eq]
          rw [show envEnd = hdrEndPos + 1 + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                simp [envEnd]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp [hlenHX])]
          simp [List.getElem_append_right (by rw [hlenHX]), hlenHX])
    rw [hdRE] at hr; exact hr.mono_band (by simp [pHitX]; omega) (by simp [hi]; omega)
  have hb2 : (SymProg.move .left).Runs THX envEnd THX (envEnd + 1) lo hi 1 := by
    have hm := SymProg.runs_move .left THX envEnd
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by simp [hi]; omega)
  set TI1 := Function.update THX (envEnd + 1) (.sym .idxStart)
  have hb3 : (SymProg.write (.sym .idxStart) .left).Runs THX (envEnd + 1) TI1 (envEnd + 2)
      lo hi 1 := by
    have hw := SymProg.runs_write (.sym .idxStart) .left THX (envEnd + 1)
    simp only [KTMShift.delta_left, show envEnd + 1 + 1 = envEnd + 2 by omega] at hw
    exact hw.mono_band (by omega) (by simp [hi]; omega)
  have hTI2eq : Function.update TI1 (envEnd + 2) (.sym .idxEnd) =
      tapePatch THX (envEnd + 1) ([.sym .idxStart] ++ [.sym .idxEnd]) := by
    funext i; dsimp only [TI1]
    by_cases h1' : i = envEnd + 2
    · subst i; rw [Function.update_self, show envEnd + 2 = envEnd + 1 + ((1 : ℕ) : ℤ) by omega,
        tapePatch_apply_of_mem _ _ _ (by simp)]; rfl
    · rw [Function.update_of_ne h1']
      by_cases h2' : i = envEnd + 1
      · subst i; rw [Function.update_self]
        have h0 := tapePatch_apply_of_mem THX (envEnd + 1)
          ([MCAlpha.sym .idxStart] ++ [.sym .idxEnd]) (k := 0) (by simp)
        simp only [Nat.cast_zero, add_zero] at h0
        exact h0.symm
      · rw [Function.update_of_ne h2']
        by_cases hlt : i < envEnd + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt]
        · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]
  set TI2 := tapePatch THX (envEnd + 1) ([.sym .idxStart] ++ [.sym .idxEnd])
  have hb4 : (SymProg.write (.sym .idxEnd) .right).Runs TI1 (envEnd + 2) TI2 (envEnd + 1)
      lo hi 1 := by
    have hw := SymProg.runs_write (.sym .idxEnd) .right TI1 (envEnd + 2)
    simp only [KTMShift.delta_right, hTI2eq, show envEnd + 2 + -1 = envEnd + 1 by omega] at hw
    exact hw.mono_band (by omega) (by simp [hi]; omega)
  set dLH := (envEnd + 1 - pHitX).toNat
  have hdLH : envEnd + 1 - (dLH : ℤ) = pHitX := by simp [dLH, pHitX, envEnd, hlenEqX]; omega
  have hb5 : (SymProg.scanL (symEq (.sym .valHit))).Runs TI2 (envEnd + 1) TI2 pHitX lo hi
      (dLH + 1) := by
    have hr := SymProg.runs_scanL (symEq (.sym .valHit)) TI2 (envEnd + 1) dLH
      (fun q hq => by
        cases q with
        | zero =>
          simp only [Nat.cast_zero, sub_zero, TI2]
          have h0 := tapePatch_apply_of_mem THX (envEnd + 1)
            ([MCAlpha.sym .idxStart] ++ [.sym .idxEnd]) (k := 0) (by simp)
          simp only [Nat.cast_zero, add_zero] at h0
          rw [h0]; simp
        | succ q' =>
          set i := envEnd + 1 - ((q' + 1 : ℕ) : ℤ)
          dsimp only [TI2]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
          by_cases hE : i = envEnd
          · rw [hE]; dsimp only [THX, rtEnvHitTape_eq]
            rw [show envEnd = hdrEndPos + 1 + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                  simp [envEnd]; omega,
              tapePatch_apply_of_mem _ _ _ (by simp [hlenHX])]
            simp [List.getElem_append_right (by rw [hlenHX]), hlenHX]
          · set u := (i - (hdrEndPos + 2)).toNat
            have hu1 : prefX.length < u := by simp [u, i, pHitX, dLH] at hq ⊢; omega
            have hu2 : u < (rtEnvBody s₀ qs).length := by simp [u, i, envEnd] at hE ⊢; omega
            have huH : u < (entriesMarkHit (rtEnvEntries s₀ qs) x).length := by
              rw [hlenHX]; exact hu2
            dsimp only [THX, rtEnvHitTape_eq]
            rw [show i = hdrEndPos + 1 + ((u + 1 : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp [hlenHX]; omega)]
            simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
              List.getElem_append_left huH]
            have hmemB : (entriesMarkHit (rtEnvEntries s₀ qs) x)[u]'huH ∈
                entriesBody (rtEnvEntries s₀ qs) := by
              simp only [hHX, hBX, List.append_assoc]
              rw [List.getElem_append_right (by omega)]
              obtain ⟨v, hv⟩ : ∃ v, u - prefX.length = v + 1 := ⟨u - prefX.length - 1, by omega⟩
              simp only [List.cons_append, List.nil_append, hv, List.getElem_cons_succ]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.getElem_mem _))
            rcases entriesBody_mem hmemB with h | h | h | h <;> (rw [h]; simp))
      (by rw [hdLH]; dsimp only [TI2]
          rw [tapePatch_apply_of_lt _ _ _ (by simp [pHitX, envEnd, hlenEqX]; omega), hTHX_hit]
          simp)
    rw [hdLH] at hr; exact hr.mono_band (by simp [pHitX]; omega) (by simp [hi]; omega)
  obtain ⟨tApp, htApp, hApp⟩ := runs_appendHitToIdxEnd (A := A) (hdrEndPos := hdrEndPos)
    [.sym .idxStart] hHX hBX hhdX (by simp)
  have hApp' := hApp.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi]; omega)
  set trA := [MCAlpha.sym .idxStart] ++ List.replicate a.val (.tok .uOne false) ++ [.sym .idxEnd]
  have htrA_len : trA.length = a.val + 2 := by simp [trA]
  set stopA := envEnd + (trA.length : ℤ)
  have hstopA_eq : envEnd + 1 + (([MCAlpha.sym .idxStart]).length : ℤ) + (a.val : ℤ) = stopA := by
    simp [stopA, htrA_len]; omega
  rw [hstopA_eq] at hApp'
  set TA := tapePatch T0 (envEnd + 1) trA
  set dMA := (stopA - pF).toNat
  have hdMA : stopA - (dMA : ℤ) = pF := by simp [dMA, stopA, envEnd]; omega
  have hb7 : (SymProg.scanL (symEq (.sym .mAtomPos))).Runs TA stopA TA pF lo hi (dMA + 1) := by
    have hr := SymProg.runs_scanL (symEq (.sym .mAtomPos)) TA stopA dMA
      (fun q hq => by
        set i := stopA - (q : ℤ); dsimp only [TA, T0]
        by_cases h1' : i ≤ hdrEndPos
        · rw [tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_lt _ _ _ _ h1']
          exact symEq_of_ne (hcleanA i (by simp [i, dMA] at hq ⊢; omega) h1').1
        · by_cases h2' : i = hdrEndPos + 1
          · rw [h2', tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_start]
            simp
          · by_cases h3' : i < envEnd
            · set u := (i - (hdrEndPos + 2)).toNat
              have hu : u < (rtEnvBody s₀ qs).length := by
                simp [u, envEnd] at h1' h2' h3' ⊢; omega
              rw [tapePatch_apply_of_lt _ _ _ (by omega),
                show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
              rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                (rw [h]; simp)
            · by_cases h4' : i = envEnd
              · rw [h4', tapePatch_apply_of_lt _ _ _ (by omega), rtEnvTape_end]; simp
              · set u := (i - (envEnd + 1)).toNat
                have hu : u < trA.length := by simp [u, i, stopA] at h3' h4' ⊢; omega
                rw [show i = envEnd + 1 + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ hu]
                have hm := List.getElem_mem hu
                simp only [trA, List.mem_append, List.mem_singleton, List.mem_replicate] at hm
                rcases hm with ((h | ⟨_, h⟩) | h) <;> (rw [h]; simp))
      (by rw [hdMA]; dsimp only [TA, T0]
          rw [tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega),
            rtEnvTape_lt _ _ _ _ (by omega), hpF]; simp)
    rw [hdMA] at hr; exact hr.mono_band (by omega) (by simp [hi, stopA, htrA_len]; omega)
  have hb8 : (SymProg.scanR (symEq (.tok .tSep false))).Runs TA pF TA (pF + 1 + (x : ℤ)) lo hi
      (x + 2) := by
    have hr := SymProg.runs_scanR (symEq (.tok .tSep false)) TA pF (x + 1)
      (fun q hq => by
        dsimp only [TA, T0]
        rw [tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_lt _ _ _ _ (by omega)]
        cases q with
        | zero => simp only [Nat.cast_zero, add_zero, hpF]; simp
        | succ q' =>
          rw [show pF + ((q' + 1 : ℕ) : ℤ) = pF + 1 + (q' : ℤ) by omega, hxU q' (by omega)]
          simp)
      (by dsimp only [TA, T0]
          rw [tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega),
            rtEnvTape_lt _ _ _ _ (by omega),
            show pF + ((x + 1 : ℕ) : ℤ) = pF + 1 + (x : ℤ) by omega, hSep]; simp)
    rw [show pF + ((x + 1 : ℕ) : ℤ) = pF + 1 + (x : ℤ) by omega] at hr
    exact hr.mono_band (by omega) (by simp [hi]; omega)
  have hb9 : (SymProg.move .left).Runs TA (pF + 1 + (x : ℤ)) TA (pF + 1 + (x : ℤ) + 1)
      lo hi 1 := by
    have hm := SymProg.runs_move .left TA (pF + 1 + (x : ℤ))
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by simp [hi]; omega)
  have htrA_clean : ∀ g ∈ trA, g ≠ .tok .bindTok false ∧ g ≠ .sym .envWorkStart ∧
      g ≠ .sym .qStart ∧ g ≠ .sym .qEnd ∧ g ≠ .sym .varMark ∧ g ≠ .sym .copyMark ∧
      g ≠ MCAlpha.blank := by
    intro g hg; simp only [trA, List.mem_append, List.mem_singleton, List.mem_replicate] at hg
    rcases hg with ((rfl | ⟨_, rfl⟩) | rfl) <;> simp
  have htrA_before : ∀ k : ℕ, (hk : k < trA.length) →
      ([MCAlpha.sym .envEnd] ++ trA)[k]'(by simp; omega) ≠ .sym .idxEnd := by
    intro k hk
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, trA]
      cases k' with
      | zero => simp
      | succ k'' =>
        simp only [List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [trA] at hk; simp; omega), List.getElem_replicate]
        simp
  have htrA_end : ([MCAlpha.sym .envEnd] ++ trA)[trA.length]'(by simp) = .sym .idxEnd := by
    simp only [List.cons_append, List.nil_append, trA, List.length_append, List.length_cons,
      List.length_nil, List.length_replicate, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]; simp
  obtain ⟨tLY, htLY, hLY⟩ := runs_lookupVarOver (A := A) (lo := lo) (hdrEndPos := hdrEndPos)
    (p := pF + 1 + (x : ℤ) + 1) (x := y) .idxEnd (s₀ := s₀) (qs := qs) trA
    (by omega) (by omega) hyU (by rw [hEnd]; simp) hbl (by simp) htrA_clean htrA_before htrA_end
    (fun i h1 h2 => ⟨(hcleanA i (by omega) h2).2.2.1, (hcleanA i (by omega) h2).2.2.2.1,
      (hcleanA i (by omega) h2).2.2.2.2.1, (hcleanA i (by omega) h2).2.2.2.2.2.1,
      (hcleanA i (by omega) h2).2.2.2.2.2.2⟩)
  have hLY' := hLY.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by simp [hi, htrA_len]; omega)
  have htrA_nvh : ∀ g ∈ trA, g ≠ .sym .valHit ∧ g ≠ .sym .envWorkStart := by
    intro g hg; simp only [trA, List.mem_append, List.mem_singleton, List.mem_replicate] at hg
    rcases hg with ((rfl | ⟨_, rfl⟩) | rfl) <;> simp
  have hD_le1 : dRE ≤ L := by simp [dRE, pHitX, envEnd, L]; omega
  have hD_le2 : dLH ≤ L := by simp [dLH, pHitX, envEnd, L]; omega
  have hD_le3 : dMA ≤ D + m + 2 := by simp [dMA, D, stopA, htrA_len]; omega
  have hD_app : (envEnd + 1 + 1 + (a.val : ℤ) - (hdrEndPos + 1)).toNat ≤ L + m := by
    simp [L, envEnd]; omega
  have htApp' : tApp ≤ m * (2 * (L + m) + 10) + 2 * (L + m) + 10 := by
    change tApp ≤ (a.val + 1) * (2 * (envEnd + 1 + 1 + (a.val : ℤ) - (hdrEndPos + 1)).toNat + 10) +
      2 * (envEnd + 1 + 1 + (a.val : ℤ) - (hdrEndPos + 1)).toNat + 10 at htApp
    have hm1 := Nat.mul_le_mul (show a.val + 1 ≤ m by omega)
      (show 2 * (envEnd + 1 + 1 + (a.val : ℤ) - (hdrEndPos + 1)).toNat + 10 ≤
        2 * (L + m) + 10 by omega)
    omega
  have hDY : (envEnd + (trA.length : ℤ) - lo).toNat ≤ D + m + 2 := by simp [D, htrA_len]; omega
  have hLY_le : (rtEnvBody s₀ qs).length + 2 + trA.length ≤ L + m + 2 := by
    simp [L, htrA_len]; omega
  have htLY' : tLY ≤ (y + 1) * W := by
    change tLY ≤ (y + 1) * (4 * (envEnd + (trA.length : ℤ) - lo).toNat + 2 * y +
      84 * ((rtEnvBody s₀ qs).length + 2 + trA.length) + 100) at htLY
    exact htLY.trans (Nat.mul_le_mul_left (y + 1) (by dsimp only [W]; omega))
  have hSumB : (y + 1) * W + m * W + 2 * W = (y + m + 3) * W := by ring
  cases hlookY : envLookup (s₀ ++ qs) y with
  | none =>
    have hSY := runs_scanValHit_none (A := A) (hdrEndPos := hdrEndPos) (x := y) (s₀ := s₀)
      (qs := qs) trA hlookY htrA_nvh
    have hSY' := hSY.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi, htrA_len]; omega)
    have hHitY : rtEnvHitTape A hdrEndPos s₀ qs y = T0 :=
      rtEnvHitTape_eq_of_none A hdrEndPos s₀ qs hlookY
    rw [hHitY] at hLY' hSY'
    set dEY := (stopA - (hdrEndPos + 1)).toNat
    have hdEY : hdrEndPos + 1 + (dEY : ℤ) = stopA := by simp [dEY, stopA, envEnd]; omega
    have hE1 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs TA (hdrEndPos + 1) TA stopA lo hi
        (dEY + 1) := by
      have hr := SymProg.runs_scanR (symEq (.sym .idxEnd)) TA (hdrEndPos + 1) dEY
        (fun q hq => by
          set i := hdrEndPos + 1 + (q : ℤ); dsimp only [TA, T0]
          by_cases h1' : i = hdrEndPos + 1
          · rw [h1', tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_start]
            simp
          · by_cases h2' : i < envEnd
            · set u := (i - (hdrEndPos + 2)).toNat
              have hu : u < (rtEnvBody s₀ qs).length := by simp [u, envEnd] at h1' h2' ⊢; omega
              rw [tapePatch_apply_of_lt _ _ _ (by omega),
                show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
              rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                (rw [h]; simp)
            · by_cases h3' : i = envEnd
              · rw [h3', tapePatch_apply_of_lt _ _ _ (by omega), rtEnvTape_end]; simp
              · set u := (i - (envEnd + 1)).toNat
                have hu : u + 1 < trA.length := by simp [u, i, dEY, stopA] at hq h2' h3' ⊢; omega
                rw [show i = envEnd + 1 + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _ (by omega)]
                have hne := htrA_before (u + 1) hu
                simp only [List.cons_append, List.nil_append, List.getElem_cons_succ] at hne
                exact symEq_of_ne hne)
        (by rw [hdEY]; dsimp only [TA]
            rw [show stopA = envEnd + 1 + ((a.val + 1 : ℕ) : ℤ) by simp [stopA, htrA_len]; omega,
              tapePatch_apply_of_mem _ _ _ (by rw [htrA_len]; omega)]
            simp only [trA]; rw [List.getElem_append_right (by simp)]; simp)
      rw [hdEY] at hr; exact hr.mono_band (by omega) (by simp [hi, stopA, htrA_len]; omega)
    have hdErY : stopA - ((a.val + 2 : ℕ) : ℤ) = envEnd := by simp [stopA, htrA_len]
    have hE2 := runs_symEraseL (symEq (.sym .envEnd)) TA stopA (a.val + 2)
      (fun q hq => by
        set u := a.val + 1 - q; dsimp only [TA]
        rw [show stopA - (q : ℤ) = envEnd + 1 + (u : ℤ) by simp [stopA, htrA_len, u]; omega,
          tapePatch_apply_of_mem _ _ _ (by rw [htrA_len]; omega)]
        have hm := List.getElem_mem (show u < trA.length by rw [htrA_len]; omega)
        simp only [trA, List.mem_append, List.mem_singleton, List.mem_replicate] at hm
        rcases hm with ((h | ⟨_, h⟩) | h) <;> (rw [h]; simp))
      (by rw [hdErY]; dsimp only [TA, T0]; rw [tapePatch_apply_of_lt _ _ _ (by omega),
            rtEnvTape_end]; simp)
    rw [hdErY] at hE2
    have hErYEq : tapePatch TA (envEnd + 1) (List.replicate (a.val + 2) MCAlpha.blank) = T0 := by
      funext i; dsimp only [TA, T0]
      by_cases h1' : i < envEnd + 1
      · rw [tapePatch_apply_of_lt _ _ _ h1', tapePatch_apply_of_lt _ _ _ h1']
      · by_cases h2' : i < envEnd + 1 + ((a.val + 2 : ℕ) : ℤ)
        · set u := (i - (envEnd + 1)).toNat
          rw [show i = envEnd + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega), List.getElem_replicate,
            rtEnvTape_gt _ _ _ _ (by simp [envEnd] at h1' ⊢; omega),
            hbl _ (by simp [envEnd] at h1' ⊢; omega)]
        · rw [tapePatch_apply_of_ge (l := List.replicate (a.val + 2) MCAlpha.blank) _ _
                (by simp; omega),
            tapePatch_apply_of_ge (l := trA) _ _ (by rw [htrA_len]; omega)]
    rw [hErYEq] at hE2
    have hE2' := hE2.mono_band (lo' := lo) (hi' := hi) (by omega)
      (by simp [hi, stopA, htrA_len]; omega)
    have hE3 : (SymProg.move .left).Runs T0 envEnd T0 (envEnd + 1) lo hi 1 := by
      have hm := SymProg.runs_move .left T0 envEnd
      simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by simp [hi]; omega)
    have hE4 : (SymProg.write (.sym .flagErr) .stay).Runs T0 (envEnd + 1)
        (Function.update T0 (envEnd + 1) (.sym .flagErr)) (envEnd + 1) lo hi 1 := by
      have hw := SymProg.runs_write (.sym .flagErr) .stay T0 (envEnd + 1)
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
      exact hw.mono_band (by omega) (by simp [hi]; omega)
    have hIY := SymProg.runs_ite_false (symEq (.sym .valHit)) (cmpHitWithIdx isNeq) _
      (by dsimp only [TA, T0]; rw [tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega),
            rtEnvTape_start]; simp) (hE1.seq (hE2'.seq (hE3.seq hE4)))
    have hdEY_le : dEY ≤ L + m + 2 := by simp [dEY, L, stopA, envEnd, htrA_len]; omega
    have hAppM : m * (2 * (L + m) + 10) ≤ m * W := Nat.mul_le_mul_left m (by dsimp only [W]; omega)
    have hExtra : dRE + dLH + dMA + x + (rtEnvBody s₀ qs).length + trA.length + dEY +
        2 * (a.val + 2) + 2 * (L + m) + 40 ≤ 2 * W := by
      dsimp only [W, L]; rw [htrA_len]; omega
    refine ⟨_, by omega,
      hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hApp'.seq (hb7.seq (hb8.seq (hb9.seq
        (hLY'.seq (hSY'.seq (hIY.mono_band (by omega) (by simp [hi]; omega))))))))))))⟩
  | some b =>
    have hbLt : b.val < m := b.isLt
    obtain ⟨prefY, sufY, hHY, hBY, hhdY⟩ := entriesMarkHit_body_split_of_some (rtEnvEntries s₀ qs)
      (by rw [rtEnvEntries_snd]; exact hlookY)
    obtain ⟨tSY, htSY, hSY⟩ := runs_scanValHit_some (A := A) (hdrEndPos := hdrEndPos) trA
      hHY hBY htrA_nvh
    have hSY' := hSY.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi, htrA_len]; omega)
    set pHitY := hdrEndPos + 2 + (prefY.length : ℤ)
    have hlenEqY : (rtEnvBody s₀ qs).length = prefY.length + 1 + b.val + sufY.length := by
      rw [rtEnvBody_eq_entriesBody, hBY]; simp; omega
    have hTHY_hit : tapePatch (rtEnvHitTape A hdrEndPos s₀ qs y) (envEnd + 1) trA pHitY =
        .sym .valHit := by
      rw [tapePatch_apply_of_lt _ _ _ (by simp [pHitY, envEnd, hlenEqY]; omega)]
      dsimp only [rtEnvHitTape_eq]
      rw [show pHitY = hdrEndPos + 1 + ((prefY.length + 1 : ℕ) : ℤ) by simp [pHitY]; omega,
        tapePatch_apply_of_mem _ _ _ (by simp [hHY])]
      simp only [hHY, List.cons_append, List.nil_append, List.append_assoc, List.getElem_cons_succ,
        List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    obtain ⟨tCmp, htCmp, hCmp⟩ := runs_cmpHitWithIdx (A := A) (hdrEndPos := hdrEndPos)
      (a := a.val) (b := b) isNeq hHY hBY hhdY hbl
    have hCmp' := hCmp.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi]; omega)
    have hIY := SymProg.runs_ite_true (symEq (.sym .valHit)) (cmpHitWithIdx isNeq)
      ((SymProg.scanR (symEq (.sym .idxEnd))).seq <| (symEraseL (symEq (.sym .envEnd))).seq <|
        (SymProg.move .left).seq <| SymProg.write (.sym .flagErr) .stay)
      (by rw [hTHY_hit]; simp) hCmp'
    have hFinEq : (if (if isNeq then b.val ≠ a.val else b.val = a.val) then MCSym.flagOk
        else .flagErr) = (if (if isNeq then a ≠ b else a = b) then .flagOk else .flagErr) := by
      have hiff : b.val = a.val ↔ a = b := ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
      cases isNeq <;> simp [hiff]
    rw [hFinEq] at hIY
    have hDCmp : (envEnd + 2 + (a.val : ℤ) - (hdrEndPos + 1)).toNat ≤ L + m := by
      simp [L, envEnd]; omega
    have hCmp1 : tCmp ≤ (m + 2) * (4 * (L + m) + 16) + 2 * m + 30 := by
      change tCmp ≤ (min b.val a.val + 3) *
        (4 * (envEnd + 2 + (a.val : ℤ) - (hdrEndPos + 1)).toNat + 16) + 2 * b.val + 30 at htCmp
      have hm1 := Nat.mul_le_mul (show min b.val a.val + 3 ≤ m + 2 by omega)
        (show 4 * (envEnd + 2 + (a.val : ℤ) - (hdrEndPos + 1)).toNat + 16 ≤
          4 * (L + m) + 16 by omega)
      omega
    have hAppCmp : tCmp + tApp ≤ m * W + W := by
      have h1 : (m + 2) * (4 * (L + m) + 16) + m * (2 * (L + m) + 10) =
          m * (6 * (L + m) + 26) + 2 * (4 * (L + m) + 16) := by ring
      have h2 : m * (6 * (L + m) + 26) ≤ m * W := Nat.mul_le_mul_left m (by dsimp only [W]; omega)
      have h3 : 2 * (4 * (L + m) + 16) + 2 * (L + m) + 2 * m + 40 ≤ W := by dsimp only [W]; omega
      omega
    have hExtra : dRE + dLH + dMA + x + tSY + 30 ≤ W := by
      dsimp only [W, L]; rw [htrA_len] at htSY; omega
    refine ⟨_, by omega,
      hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hApp'.seq (hb7.seq (hb8.seq (hb9.seq
        (hLY'.seq (hSY'.seq (hIY.mono_band (by simp; omega)
          (by simp [hi, envEnd, hlenEqY]; omega))))))))))))⟩

/-- Full verification of `evalEqVarSym`: evaluates `eqVar x y` (`isNeq = false`) or `neqVar x y`
(`isNeq = true`) starting at `pF + 1` (with `A pF = .sym .mAtomPos`), restoring `rtEnvTape` and
writing `.flagOk` (for `1 : K`) or `.flagErr` (for `0 : K`) at `envEnd + 1`. -/
theorem runs_evalEqVarSym {A : ℤ → MCAlpha} {lo hdrEndPos pF : ℤ} {m x y : ℕ}
    {s₀ qs : List (ℕ × Fin m)} (isNeq : Bool)
    (hlo : lo ≤ pF) (hord : pF + 1 + (x : ℤ) + 1 + (y : ℤ) ≤ hdrEndPos)
    (hpF : A pF = .sym .mAtomPos)
    (hxU : ∀ j : ℕ, j < x → A (pF + 1 + (j : ℤ)) = .tok .uOne false)
    (hSep : A (pF + 1 + (x : ℤ)) = .tok .tSep false)
    (hyU : ∀ j : ℕ, j < y → A (pF + 1 + (x : ℤ) + 1 + (j : ℤ)) = .tok .uOne false)
    (hEnd : A (pF + 1 + (x : ℤ) + 1 + (y : ℤ)) = .tok .tEnd false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hcleanA : ∀ i : ℤ, pF < i → i ≤ hdrEndPos →
      A i ≠ .sym .mAtomPos ∧ A i ≠ .sym .envEnd ∧ A i ≠ .sym .idxEnd ∧
      A i ≠ .sym .varMark ∧ A i ≠ .sym .copyMark ∧ A i ≠ .sym .qStart ∧ A i ≠ .sym .qEnd) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let hi := envEnd + (m : ℤ) + (x : ℤ) + (y : ℤ) + 6
    let D := (envEnd - lo).toNat
    let L := (rtEnvBody s₀ qs).length + 2
    let resSym : MCSym :=
      match envLookup (s₀ ++ qs) x, envLookup (s₀ ++ qs) y with
      | some a, some b => if (if isNeq then a ≠ b else a = b) then .flagOk else .flagErr
      | _, _ => .flagErr
    ∃ t ≤ (x + y + m + 5) * (8 * D + 4 * x + 4 * y + 100 * (L + m) + 200),
      (evalEqVarSym isNeq).Runs (rtEnvTape A hdrEndPos s₀ qs) (pF + 1)
        (Function.update (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) (.sym resSym))
        (envEnd + 1) lo hi t := by
  dsimp only
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set hi := envEnd + (m : ℤ) + (x : ℤ) + (y : ℤ) + 6
  set D := (envEnd - lo).toNat; set L := (rtEnvBody s₀ qs).length + 2
  set W := 8 * D + 4 * x + 4 * y + 100 * (L + m) + 200
  set T0 := rtEnvTape A hdrEndPos s₀ qs
  obtain ⟨t1, ht1, h1⟩ := runs_lookupVarFromPos (A := A) (lo := lo) (hdrEndPos := hdrEndPos)
    (p := pF + 1) (x := x) (s₀ := s₀) (qs := qs) (by omega) (by omega) hxU (by rw [hSep]; simp) hbl
    (fun i h1 h2 => ⟨(hcleanA i (by omega) h2).2.1, (hcleanA i (by omega) h2).2.2.2.1,
      (hcleanA i (by omega) h2).2.2.2.2.1, (hcleanA i (by omega) h2).2.2.2.2.2.1,
      (hcleanA i (by omega) h2).2.2.2.2.2.2⟩)
  have h1' := h1.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by simp [hi]; omega)
  have ht1' : t1 ≤ (x + 1) * W := by
    change t1 ≤ (x + 1) * (4 * D + 2 * x + 84 * L + 100) at ht1
    exact ht1.trans (Nat.mul_le_mul_left (x + 1) (by dsimp only [W]; omega))
  cases hlookX : envLookup (s₀ ++ qs) x with
  | none =>
    have hHitX : rtEnvHitTape A hdrEndPos s₀ qs x = T0 :=
      rtEnvHitTape_eq_of_none A hdrEndPos s₀ qs hlookX
    have h2 := runs_scanValHit_none (A := A) (hdrEndPos := hdrEndPos) (x := x) (s₀ := s₀) (qs := qs)
      [] hlookX (by simp)
    simp only [tapePatch_nil, List.length_nil, add_zero, Nat.cast_zero] at h2
    have h2' := h2.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi]; omega)
    rw [hHitX] at h1' h2'
    have hS1 : (SymProg.scanR (symEq (.sym .envEnd))).Runs T0 (hdrEndPos + 1) T0 envEnd lo hi
        ((rtEnvBody s₀ qs).length + 2) := by
      have hr := SymProg.runs_scanR (symEq (.sym .envEnd)) T0 (hdrEndPos + 1)
        ((rtEnvBody s₀ qs).length + 1)
        (fun q hq => by
          cases q with
          | zero => simp only [Nat.cast_zero, add_zero, T0, rtEnvTape_start]; simp
          | succ q' =>
            rw [show hdrEndPos + 1 + ((q' + 1 : ℕ) : ℤ) = hdrEndPos + 2 + (q' : ℤ) by omega]
            dsimp only [T0]; rw [rtEnvTape_body _ _ _ _ (by omega)]
            rcases rtEnvBody_mem (List.getElem_mem _) with h | h | h | h <;>
              (rw [h]; simp))
        (by rw [show hdrEndPos + 1 + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) = envEnd by
              simp [envEnd]; omega]; dsimp only [T0]; rw [rtEnvTape_end]; simp)
      rw [show hdrEndPos + 1 + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) = envEnd by
            simp [envEnd]; omega] at hr
      exact hr.mono_band (by omega) (by simp [hi]; omega)
    have hS2 : (SymProg.move .left).Runs T0 envEnd T0 (envEnd + 1) lo hi 1 := by
      have hm := SymProg.runs_move .left T0 envEnd
      simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by simp [hi]; omega)
    have hS3 : (SymProg.write (.sym .flagErr) .stay).Runs T0 (envEnd + 1)
        (Function.update T0 (envEnd + 1) (.sym .flagErr)) (envEnd + 1) lo hi 1 := by
      have hw := SymProg.runs_write (.sym .flagErr) .stay T0 (envEnd + 1)
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
      exact hw.mono_band (by omega) (by simp [hi]; omega)
    have hI := SymProg.runs_ite_false (symEq (.sym .valHit)) (eqVarBoundX isNeq) _
      (by dsimp only [T0]; rw [rtEnvTape_start]; simp) (hS1.seq (hS2.seq hS3))
    have hW1 : (x + 1) * W + W ≤ (x + y + m + 5) * W := by
      have hmul : (x + 2) * W = (x + 1) * W + W := by ring
      have hle := Nat.mul_le_mul_right W (show x + 2 ≤ x + y + m + 5 by omega)
      omega
    have hExtra : 2 * (rtEnvBody s₀ qs).length + 10 ≤ W := by dsimp only [W, L]; omega
    exact ⟨_, by omega, h1'.seq (h2'.seq (hI.mono_band (by omega) (by simp [hi]; omega)))⟩
  | some a =>
    obtain ⟨prefX, sufX, hHX, hBX, hhdX⟩ := entriesMarkHit_body_split_of_some (rtEnvEntries s₀ qs)
      (by rw [rtEnvEntries_snd]; exact hlookX)
    obtain ⟨t2, ht2, h2⟩ := runs_scanValHit_some (A := A) (hdrEndPos := hdrEndPos) []
      hHX hBX (by simp)
    simp only [tapePatch_nil, List.length_nil, add_zero, Nat.cast_zero] at h2
    have h2' := h2.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi]; omega)
    set pHitX := hdrEndPos + 2 + (prefX.length : ℤ)
    have hlenEqX : (rtEnvBody s₀ qs).length = prefX.length + 1 + a.val + sufX.length := by
      rw [rtEnvBody_eq_entriesBody, hBX]; simp; omega
    have hTHX_hit : rtEnvHitTape A hdrEndPos s₀ qs x pHitX = .sym .valHit := by
      dsimp only [rtEnvHitTape_eq]
      rw [show pHitX = hdrEndPos + 1 + ((prefX.length + 1 : ℕ) : ℤ) by simp [pHitX]; omega,
        tapePatch_apply_of_mem _ _ _ (by simp [hHX])]
      simp only [hHX, List.cons_append, List.nil_append, List.append_assoc, List.getElem_cons_succ,
        List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    obtain ⟨tB, htB, hB⟩ := runs_eqVarBoundX isNeq hlo hord hpF hxU hSep hyU hEnd hbl hcleanA
      hHX hBX hhdX
    have htB' : tB ≤ (y + m + 3) * W := htB
    have hIX := (SymProg.runs_ite_true (symEq (.sym .valHit)) (eqVarBoundX isNeq)
      ((SymProg.scanR (symEq (.sym .envEnd))).seq <| (SymProg.move .left).seq <|
        SymProg.write (.sym .flagErr) .stay) (by rw [hTHX_hit]; simp) hB).mono_band
      (lo' := lo) (hi' := hi) (by omega) (by simp [hi, envEnd, hlenEqX]; omega)
    have hSum : (x + 1) * W + (y + m + 3) * W + W = (x + y + m + 5) * W := by ring
    have ht2W : t2 + 1 ≤ W := by dsimp only [W, L]; simp at ht2; omega
    have hgoal : t1 + (t2 + (tB + 1)) ≤ (x + y + m + 5) * W := by omega
    cases hlookY : envLookup (s₀ ++ qs) y with
    | none =>
      simp only [hlookY] at hIX ⊢
      exact ⟨_, hgoal, h1'.seq (h2'.seq hIX)⟩
    | some b =>
      simp only [hlookY] at hIX ⊢
      exact ⟨_, hgoal, h1'.seq (h2'.seq hIX)⟩

end Papers.arxiv_2502_12939
