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

public import Papers.arxiv_2502_12939.ModelCheckingLookup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Header Variable Lookup and Hit-Value Copy (`ModelCheckingVarCopy`)

This module builds the reusable header-to-environment variable lookup and hit-value copy
primitives on top of `slideLookupOver` (`ModelCheckingLookup`):

* `lookupVarOver` / `lookupVarFromPos`: copies a unary variable name `uOne^x` from header position
  `p` into a packet right after an optional clean trailer `tr` (ending in `stopSym`) and executes
  `slideLookupOver stopSym`, marking the rightmost binding of `x` as `.valHit` (if bound).
* `scanValHit` & `appendHitToIdxEnd`: locates `.valHit` (or `.envWorkStart` if unbound), appends
  `uOne^a` before `.idxEnd`, and restores `.valHit ↦ .valTok` (reused by both `evalEqVarSym` and
  `computeRelIdxSym`).
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Tape-Patch Utilities and Generalized Header Lookup -/

theorem tapePatch_cat (B : ℤ → MCAlpha) (p : ℤ) (l₁ l₂ : List MCAlpha) :
    tapePatch (tapePatch B p l₁) (p + (l₁.length : ℤ)) l₂ = tapePatch B p (l₁ ++ l₂) := by
  funext i
  by_cases h1 : i < p
  · rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ h1,
      tapePatch_apply_of_lt _ _ _ h1]
  · by_cases h2 : i < p + (l₁.length : ℤ)
    · set u := (i - p).toNat
      rw [tapePatch_apply_of_lt _ _ _ h2, show i = p + (u : ℤ) by omega,
        tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by simp; omega),
        List.getElem_append_left (by omega)]
    · by_cases h3 : i < p + (l₁.length : ℤ) + (l₂.length : ℤ)
      · set u := (i - (p + (l₁.length : ℤ))).toNat
        rw [show i = p + (l₁.length : ℤ) + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by omega),
          show p + (l₁.length : ℤ) + (u : ℤ) = p + ((l₁.length + u : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega)]
        simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
          tapePatch_apply_of_ge _ _ _ (by simp; omega)]

/-- Initialize an empty packet `[.qStart, .qEnd]` immediately after the first `stopSym` right of
the current header position `p`, returning to `p` without modifying `[lo .. stopPos]`. -/
def initPacketAfter (stopSym : MCSym) : SymProg MCAlpha :=
  SymProg.switch id fun g =>
    (SymProg.write (.sym .varMark) .left).seq <|
    (SymProg.scanR (symEq (.sym stopSym))).seq <|
    (SymProg.move .left).seq <|
    (SymProg.write (.sym .qStart) .left).seq <|
    (SymProg.write (.sym .qEnd) .right).seq <|
    (SymProg.scanL (symEq (.sym .varMark))).seq <|
    SymProg.write g .stay

/-- Copy a unary block `uOne^x` from the header into `[.qStart, uOne^x, .qEnd]` at the end of the
work zone, halting on the first non-`uOne` cell after `uOne^x`. -/
def copyUnaryToPacket : SymProg MCAlpha :=
  SymProg.loop (symEq (.tok .uOne false))
    ((SymProg.write (.sym .copyMark) .left).seq <|
     (SymProg.scanR (symEq (.sym .qEnd))).seq <|
     (SymProg.write (.tok .uOne false) .left).seq <|
     (SymProg.write (.sym .qEnd) .right).seq <|
     (SymProg.scanL (symEq (.sym .copyMark))).seq <|
     SymProg.write (.tok .uOne false) .left)

/-- Copy `uOne^x` from header position `p` into a packet right after `stopSym` (ending a clean
trailer `tr` after `.envEnd`) and execute `slideLookupOver stopSym`. -/
def lookupVarOver (stopSym : MCSym) : SymProg MCAlpha :=
  (initPacketAfter stopSym).seq <|
  copyUnaryToPacket.seq <|
  (SymProg.scanR (symEq (.sym .qStart))).seq <|
  slideLookupOver stopSym

/-- Specialized header-position variable lookup with empty trailer (`stopSym = .envEnd`). -/
abbrev lookupVarFromPos : SymProg MCAlpha := lookupVarOver .envEnd

/-- Scan left from the end of the runtime environment / trailer until `.valHit` or `.envWorkStart`.
-/
def scanValHit : SymProg MCAlpha :=
  SymProg.scanL (fun g => symEq (.sym .valHit) g || symEq (.sym .envWorkStart) g)

/-- Starting on `.valHit` inside `rtEnvHitTape`, append `uOne^a` immediately before `.idxEnd`,
restore `.valHit ↦ .valTok`, and halt on `.idxEnd`. -/
def appendHitToIdxEnd : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false))
    ((SymProg.write (.sym .copyMark) .left).seq <|
     (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
     (SymProg.write (.tok .uOne false) .left).seq <|
     (SymProg.write (.sym .idxEnd) .right).seq <|
     (SymProg.scanL (symEq (.sym .copyMark))).seq <|
     SymProg.write (.tok .uOne false) .left)).seq <|
  (SymProg.scanL (symEq (.sym .valHit))).seq <|
  (SymProg.write (.tok .valTok false) .left).seq <|
  SymProg.scanR (symEq (.sym .idxEnd))


/-! ### Part 2: Verification of `initPacketAfter`, `copyUnaryToPacket`, and `lookupVarOver` -/

theorem runs_initPacketAfter {A : ℤ → MCAlpha} {lo hdrEndPos p : ℤ} {m : ℕ}
    (stopSym : MCSym) {s₀ qs : List (ℕ × Fin m)} (tr : List MCAlpha)
    (hlo : lo ≤ p) (hp : p ≤ hdrEndPos)
    (hstopNE : stopSym ≠ .envWorkStart ∧ stopSym ≠ .qRem ∧ stopSym ≠ .varMark)
    (htrClean : ∀ g ∈ tr, g ≠ .sym .varMark)
    (htrBefore : ∀ k : ℕ, (hk : k < tr.length) →
      ([MCAlpha.sym .envEnd] ++ tr)[k]'(by simp; omega) ≠ .sym stopSym)
    (htrEnd : ([MCAlpha.sym .envEnd] ++ tr)[tr.length]'(by simp) = .sym stopSym)
    (hcleanA : ∀ i : ℤ, p ≤ i → i ≤ hdrEndPos → A i ≠ .sym stopSym ∧ A i ≠ .sym .varMark) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let stopPos := envEnd + (tr.length : ℤ)
    let D := (stopPos - p).toNat
    let T0 := tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) tr
    ∃ t ≤ 2 * D + 10,
      (initPacketAfter stopSym).Runs T0 p (tapePatch T0 (stopPos + 1) (packetList 0))
        p lo (stopPos + 2) t := by
  dsimp only
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set stopPos := envEnd + (tr.length : ℤ)
  set T0 := tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) tr
  set hi := stopPos + 2; set D := (stopPos - p).toNat; set g := A p
  have hcellG : T0 p = g := by
    dsimp only [T0]; rw [tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega)]
    exact rtEnvTape_lt A hdrEndPos s₀ qs hp
  set T1 := Function.update T0 p (.sym .varMark)
  have h1 : (SymProg.write (.sym .varMark) .left).Runs T0 p T1 (p + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .varMark) .left T0 p
    simp only [KTMShift.delta_left] at hw
    exact hw.mono_band (by omega) (by simp [hi, stopPos, envEnd]; omega)
  set dR := (stopPos - (p + 1)).toNat
  have hdR : p + 1 + (dR : ℤ) = stopPos := by simp [dR, stopPos, envEnd]; omega
  have h2 : (SymProg.scanR (symEq (.sym stopSym))).Runs T1 (p + 1) T1 stopPos lo hi (dR + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym stopSym)) T1 (p + 1) dR
      (fun q hq => by
        set i := p + 1 + (q : ℤ)
        dsimp only [T1, T0]; rw [Function.update_of_ne (by omega)]
        by_cases hi1 : i ≤ hdrEndPos
        · rw [tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_lt _ _ _ _ hi1]
          exact symEq_of_ne (hcleanA i (by omega) hi1).1
        · by_cases hi2 : i = hdrEndPos + 1
          · rw [hi2, tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_start]
            simp [hstopNE.1.symm]
          · by_cases hi3 : i < envEnd
            · set u := (i - (hdrEndPos + 2)).toNat
              have hu : u < (rtEnvBody s₀ qs).length := by simp [u, envEnd] at hi1 hi2 hi3 ⊢; omega
              rw [tapePatch_apply_of_lt _ _ _ (by omega), show i = hdrEndPos + 2 + (u : ℤ) by omega,
                rtEnvTape_body _ _ _ _ hu]
              rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                (rw [h]; simp [hstopNE.2.1.symm])
            · by_cases hi4 : i = envEnd
              · rw [hi4, tapePatch_apply_of_lt _ _ _ (by omega), rtEnvTape_end]
                have hpos : 0 < tr.length := by simp [i, dR, stopPos] at hq hi4 ⊢; omega
                exact symEq_of_ne (by simpa using htrBefore 0 hpos)
              · set u := (i - (envEnd + 1)).toNat
                have hu : u + 1 < tr.length := by simp [u, i, dR, stopPos] at hq hi3 hi4 ⊢; omega
                rw [show i = envEnd + 1 + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _ (by omega)]
                have hne := htrBefore (u + 1) hu
                simp only [List.cons_append, List.nil_append, List.getElem_cons_succ] at hne
                exact symEq_of_ne hne)
      (by rw [hdR]; dsimp only [T1, T0]
          rw [Function.update_of_ne (by simp [stopPos, envEnd]; omega)]
          cases htr : tr.length with
          | zero =>
            rw [show stopPos =
              envEnd by simp [stopPos, htr], tapePatch_apply_of_lt _ _ _ (by omega),
              rtEnvTape_end]
            simp only [htr, List.cons_append, List.nil_append, List.getElem_cons_zero] at htrEnd
            rw [htrEnd]; simp
          | succ len' =>
            rw [show stopPos = envEnd + 1 + (len' : ℤ) by simp [stopPos, htr]; omega,
              tapePatch_apply_of_mem _ _ _ (by omega)]
            simp only [htr, List.cons_append, List.nil_append, List.getElem_cons_succ] at htrEnd
            rw [htrEnd]; simp)
    rw [hdR] at hr; exact hr.mono_band (by omega) (by dsimp only [hi, stopPos, envEnd]; omega)
  have h3 : (SymProg.move .left).Runs T1 stopPos T1 (stopPos + 1) lo hi 1 := by
    have hm := SymProg.runs_move .left T1 stopPos
    simp only [KTMShift.delta_left] at hm
    exact hm.mono_band (by dsimp only [stopPos, envEnd]; omega) (by dsimp only [hi]; omega)
  set T2 := Function.update T1 (stopPos + 1) (.sym .qStart)
  have h4 : (SymProg.write (.sym .qStart) .left).Runs T1 (stopPos + 1) T2 (stopPos +
    2) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .qStart) .left T1 (stopPos + 1)
    simp only [KTMShift.delta_left, show stopPos + 1 + 1 = stopPos + 2 by omega] at hw
    exact hw.mono_band (by dsimp only [stopPos, envEnd]; omega) (by dsimp only [hi]; omega)
  set T3 := Function.update T2 (stopPos + 2) (.sym .qEnd)
  have h5 : (SymProg.write (.sym .qEnd) .right).Runs T2 (stopPos + 2) T3 (stopPos + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .qEnd) .right T2 (stopPos + 2)
    simp only [KTMShift.delta_right, show stopPos + 2 + -1 = stopPos + 1 by omega] at hw
    exact hw.mono_band (by dsimp only [stopPos, envEnd]; omega) (by dsimp only [hi]; omega)
  set dL := (stopPos + 1 - p).toNat
  have hdL : stopPos + 1 - (dL : ℤ) = p := by simp [dL, stopPos, envEnd]; omega
  have h6 : (SymProg.scanL (symEq (.sym .varMark))).Runs T3 (stopPos + 1) T3 p lo hi (dL + 1) := by
    have hr := SymProg.runs_scanL (symEq (.sym .varMark)) T3 (stopPos + 1) dL
      (fun q hq => by
        set i := stopPos + 1 - (q : ℤ)
        dsimp only [T3, T2, T1, T0]; rw [Function.update_of_ne (by omega)]
        by_cases hq0 : i = stopPos + 1
        · rw [hq0, Function.update_self]; simp
        · rw [Function.update_of_ne hq0, Function.update_of_ne (by omega)]
          by_cases hi1 : i ≤ hdrEndPos
          · rw [tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_lt _ _ _ _ hi1]
            exact symEq_of_ne (hcleanA i (by omega) hi1).2
          · by_cases hi2 : i = hdrEndPos + 1
            · rw [hi2, tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_start]
              simp
            · by_cases hi3 : i < envEnd
              · set u := (i - (hdrEndPos + 2)).toNat
                have hu : u < (rtEnvBody s₀ qs).length := by
                  simp [u, envEnd] at hi1 hi2 hi3 ⊢; omega
                rw [tapePatch_apply_of_lt _ _ _ (by omega),
                  show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
                rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                  (rw [h]; simp)
              · by_cases hi4 : i = envEnd
                · rw [hi4, tapePatch_apply_of_lt _ _ _ (by omega), rtEnvTape_end]; simp
                · set u := (i - (envEnd + 1)).toNat
                  have hu : u < tr.length := by simp [u, i, stopPos] at hq0 hi3 hi4 ⊢; omega
                  rw [show i = envEnd + 1 + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _ hu]
                  exact symEq_of_ne (htrClean _ (List.getElem_mem hu)))
      (by rw [hdL]; dsimp only [T3, T2, T1]
          rw [Function.update_of_ne (by simp [stopPos, envEnd]; omega),
            Function.update_of_ne (by simp [stopPos, envEnd]; omega), Function.update_self]; simp)
    rw [hdL] at hr; exact hr.mono_band (by omega) (by dsimp only [hi, stopPos, envEnd]; omega)
  have hFinEq : Function.update T3 p g = tapePatch T0 (stopPos + 1) (packetList 0) := by
    funext i; dsimp only [T3, T2, T1]
    by_cases h1' : i = p
    · subst i; rw [Function.update_self,
        tapePatch_apply_of_lt _ _ _ (by simp [stopPos, envEnd]; omega), hcellG]
    · rw [Function.update_of_ne h1']
      by_cases h2' : i = stopPos + 2
      · subst i; rw [Function.update_self,
          show stopPos + 2 = stopPos + 1 + ((1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp [packetList_eq])]; rfl
      · rw [Function.update_of_ne h2']
        by_cases h3' : i = stopPos + 1
        · subst i; rw [Function.update_self]
          simpa [packetList_eq] using (tapePatch_apply_of_mem T0 (stopPos + 1) (packetList 0) (k :=
            0)
            (by simp [packetList_eq])).symm
        · rw [Function.update_of_ne h3', Function.update_of_ne h1']
          by_cases hlt : i < stopPos + 1
          · rw [tapePatch_apply_of_lt _ _ _ hlt]
          · rw [tapePatch_apply_of_ge _ _ _ (by simp [packetList_eq]; omega)]
  have h7 : (SymProg.write g .stay).Runs T3 p (tapePatch T0 (stopPos + 1) (packetList 0)) p
      lo hi 1 := by
    have hw := SymProg.runs_write g .stay T3 p
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hFinEq] at hw
    exact hw.mono_band (by omega) (by simp [hi, stopPos, envEnd]; omega)
  have hseq := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))
  have hSw := SymProg.runs_switch id
    (fun g' =>
      (SymProg.write (.sym .varMark) .left).seq <|
      (SymProg.scanR (symEq (.sym stopSym))).seq <|
      (SymProg.move .left).seq <|
      (SymProg.write (.sym .qStart) .left).seq <|
      (SymProg.write (.sym .qEnd) .right).seq <|
      (SymProg.scanL (symEq (.sym .varMark))).seq <|
      SymProg.write g' .stay)
    (A := T0) (h := p) (by simpa only [id_eq, hcellG] using hseq)
  exact ⟨_, by dsimp only [dR, dL, D]; omega,
    hSw.mono_band (by omega) (by dsimp only [hi, stopPos, envEnd]; omega)⟩

theorem runs_copyUnaryToPacket {A : ℤ → MCAlpha} {lo hdrEndPos p : ℤ} {m x : ℕ}
    {s₀ qs : List (ℕ × Fin m)} (tr : List MCAlpha)
    (hlo : lo ≤ p) (hord : p + (x : ℤ) ≤ hdrEndPos)
    (hU : ∀ j : ℕ, j < x → A (p + (j : ℤ)) = .tok .uOne false)
    (hEnd : A (p + (x : ℤ)) ≠ .tok .uOne false)
    (htrClean : ∀ g ∈ tr, g ≠ .sym .qEnd ∧ g ≠ .sym .copyMark)
    (hcleanA : ∀ i : ℤ, p ≤ i → i ≤ hdrEndPos → A i ≠ .sym .qEnd ∧ A i ≠ .sym .copyMark) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let stopPos := envEnd + (tr.length : ℤ)
    let hi := stopPos + (x : ℤ) + 2
    let D := (hi - p).toNat
    let T0 := tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) tr
    ∃ t ≤ x * (2 * D + 8) + 1,
      copyUnaryToPacket.Runs (tapePatch T0 (stopPos + 1) (packetList 0)) p
        (tapePatch T0 (stopPos + 1) (packetList x)) (p + (x : ℤ)) lo hi t := by
  dsimp only
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set stopPos := envEnd + (tr.length : ℤ)
  set hi := stopPos + (x : ℤ) + 2; set D := (hi - p).toNat
  let mkP (j : ℕ) (B : ℤ → MCAlpha) : ℤ → MCAlpha :=
    tapePatch (tapePatch (rtEnvTape B hdrEndPos s₀ qs) (envEnd + 1) tr) (stopPos + 1) (packetList j)
  have hmkP_lt (j : ℕ) (B : ℤ → MCAlpha) {i : ℤ} (h1 : i ≤ hdrEndPos) : mkP j B i = B i := by
    dsimp only [mkP]
    rw [tapePatch_apply_of_lt _ _ _ (by simp [stopPos, envEnd]; omega),
      tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_lt _ _ _ _ h1]
  have hmkP_mid (j : ℕ) (B : ℤ → MCAlpha) {i : ℤ} (h1 : hdrEndPos < i) (h2 : i ≤ stopPos) :
      mkP j B i ≠ .sym .qEnd ∧ mkP j B i ≠ .sym .copyMark := by
    dsimp only [mkP]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
    by_cases hE : i ≤ envEnd
    · rw [tapePatch_apply_of_lt _ _ _ (by omega)]
      by_cases hS : i = hdrEndPos + 1
      · rw [hS, rtEnvTape_start]; simp
      · by_cases hEq : i = envEnd
        · rw [hEq, rtEnvTape_end]; simp
        · set u := (i - (hdrEndPos + 2)).toNat
          have hu : u < (rtEnvBody s₀ qs).length := by simp [u, envEnd] at h1 hE hS hEq ⊢; omega
          rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
          rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;> (rw [h]; simp)
    · set u := (i - (envEnd + 1)).toNat
      have hu : u < tr.length := by simp [u, stopPos] at hE h2 ⊢; omega
      rw [show i = envEnd + 1 + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ hu]
      exact htrClean _ (List.getElem_mem hu)
  have hmkP_updLt (j : ℕ) (B : ℤ → MCAlpha) {q : ℤ} (hq : q ≤ hdrEndPos) (g : MCAlpha) :
      Function.update (mkP j B) q g = mkP j (Function.update B q g) := by
    funext i; dsimp only [mkP]
    by_cases h1 : i = q
    · subst i; rw [Function.update_self,
        tapePatch_apply_of_lt _ _ _ (by simp [stopPos, envEnd]; omega),
        tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_lt _ _ _ _ hq,
        Function.update_self]
    · rw [Function.update_of_ne h1]
      by_cases hlt1 : i < stopPos + 1
      · rw [tapePatch_apply_of_lt _ _ _ hlt1, tapePatch_apply_of_lt _ _ _ hlt1]
        by_cases hlt2 : i < envEnd + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt2, tapePatch_apply_of_lt _ _ _ hlt2]
          by_cases hH : i ≤ hdrEndPos
          · rw [rtEnvTape_lt _ _ _ _ hH, rtEnvTape_lt _ _ _ _ hH, Function.update_of_ne h1]
          · by_cases hS : i = hdrEndPos + 1
            · rw [hS, rtEnvTape_start, rtEnvTape_start]
            · by_cases hE : i = envEnd
              · rw [hE, rtEnvTape_end, rtEnvTape_end]
              · set u := (i - (hdrEndPos + 2)).toNat
                have hu : u < (rtEnvBody s₀ qs).length := by
                  simp [u, envEnd] at hlt2 hH hS hE ⊢; omega
                rw [show i = hdrEndPos + 2 + (u : ℤ) by omega,
                  rtEnvTape_body _ _ _ _ hu, rtEnvTape_body _ _ _ _ hu]
        · set u := (i - (envEnd + 1)).toNat
          have hu : u < tr.length := by simp [u, stopPos] at hlt1 hlt2 ⊢; omega
          rw [show i = envEnd + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ hu, tapePatch_apply_of_mem _ _ _ hu]
      · by_cases hmem : i < stopPos + 1 + ((packetList j).length : ℤ)
        · set u := (i - (stopPos + 1)).toNat
          rw [show i = stopPos + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
        · rw [tapePatch_apply_of_ge (p := stopPos + 1) _ _ (by omega),
            tapePatch_apply_of_ge (p := stopPos + 1) _ _ (by omega),
            tapePatch_apply_of_ge (p := envEnd + 1) _ _ (by simp [stopPos] at hlt1; omega),
            tapePatch_apply_of_ge (p := envEnd + 1) _ _ (by simp [stopPos] at hlt1; omega),
            rtEnvTape_gt _ _ _ _ (by simp [stopPos, envEnd] at hlt1; omega),
            rtEnvTape_gt _ _ _ _ (by simp [stopPos, envEnd] at hlt1; omega),
            Function.update_of_ne h1]
  have hmkP_grow (j : ℕ) (B : ℤ → MCAlpha) :
      Function.update (Function.update (mkP j B) (stopPos + 1 + ((j + 1 : ℕ) : ℤ))
        (.tok .uOne false)) (stopPos + 1 + ((j + 2 : ℕ) : ℤ)) (.sym .qEnd) = mkP (j + 1) B := by
    funext i; dsimp only [mkP]
    by_cases h1 : i = stopPos + 1 + ((j + 2 : ℕ) : ℤ)
    · subst i; rw [Function.update_self, tapePatch_apply_of_mem _ _ _ (by simp [packetList_eq]),
        packetList_getElem (j + 1) (j + 2) (by omega)]; simp
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = stopPos + 1 + ((j + 1 : ℕ) : ℤ)
      · subst i; rw [Function.update_self, tapePatch_apply_of_mem _ _ _ (by simp [packetList_eq]),
          packetList_getElem (j + 1) (j + 1) (by omega)]; simp
      · rw [Function.update_of_ne h2]
        by_cases hlt : i < stopPos + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hltJ : i < stopPos + 1 + ((j + 1 : ℕ) : ℤ)
          · set u := (i - (stopPos + 1)).toNat
            rw [show i = stopPos + 1 + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp [packetList_eq]; omega),
              tapePatch_apply_of_mem _ _ _ (by simp [packetList_eq]; omega),
              packetList_getElem j u (by omega), packetList_getElem (j + 1) u (by omega)]
            by_cases hu0 : u = 0
            · simp [hu0]
            · simp [hu0, show u ≤ j by omega, show u ≤ j + 1 by omega]
          · rw [tapePatch_apply_of_ge (p := stopPos + 1) (l := packetList j) _
                  (by simp [packetList_eq]; omega),
              tapePatch_apply_of_ge (p := stopPos + 1) (l := packetList (j + 1)) _
                  (by simp [packetList_eq]; omega)]
  have hLoop : ∀ (r : ℕ) (hr : r ≤ x),
      let j := x - r
      ∃ tL ≤ r * (2 * D + 8) + 1,
        copyUnaryToPacket.Runs (mkP j A) (p + (j : ℤ)) (mkP x A) (p + (x : ℤ)) lo hi tL := by
    intro r
    induction r with
    | zero =>
      intro _; simp only [Nat.sub_zero, zero_mul, zero_add]
      have hcell : mkP x A (p + (x : ℤ)) ≠ .tok .uOne false := by rw [hmkP_lt x A hord]; exact hEnd
      exact ⟨1, le_refl 1, (SymProg.runs_loop_stop (symEq (.tok .uOne false)) _ _ _
        (symEq_of_ne hcell)).mono_band (by omega) (by simp [hi, stopPos, envEnd]; omega)⟩
    | succ r ih =>
      intro hr; set j := x - (r + 1); have hj : j < x := by omega
      set pU := p + (j : ℤ)
      have hcellU : mkP j A pU = .tok .uOne false := by
        rw [hmkP_lt j A (by simp [pU]; omega)]; exact hU j hj
      set Am := Function.update A pU (.sym .copyMark)
      have hs1 : (SymProg.write (.sym .copyMark) .left).Runs (mkP j A) pU (mkP j Am) (pU + 1)
          lo hi 1 := by
        have hw := SymProg.runs_write (.sym .copyMark) .left (mkP j A) pU
        simp only [KTMShift.delta_left, hmkP_updLt j A (show pU ≤
          hdrEndPos by simp [pU]; omega)] at hw
        exact hw.mono_band (by dsimp only [pU]; omega)
          (by dsimp only [pU, hi, stopPos, envEnd]; omega)
      set pQ := stopPos + 1 + ((j + 1 : ℕ) : ℤ)
      set dR := (pQ - (pU + 1)).toNat
      have hdR : pU + 1 + (dR : ℤ) = pQ := by simp [dR, pQ, pU, stopPos, envEnd]; omega
      have hs2 : (SymProg.scanR (symEq (.sym .qEnd))).Runs (mkP j Am) (pU + 1) (mkP j Am) pQ
          lo hi (dR + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .qEnd)) (mkP j Am) (pU + 1) dR
          (fun q hq => by
            set i := pU + 1 + (q : ℤ)
            by_cases hi1 : i ≤ hdrEndPos
            · rw [hmkP_lt j Am hi1]; dsimp only [Am]; rw [Function.update_of_ne (by omega)]
              exact symEq_of_ne (hcleanA i (by simp [i, pU]; omega) hi1).1
            · by_cases hi2 : i ≤ stopPos
              · exact symEq_of_ne (hmkP_mid j Am (by omega) hi2).1
              · set u := (i - (stopPos + 1)).toNat
                dsimp only [mkP]
                rw [show i = stopPos + 1 + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _ (by simp [u, i, packetList_eq] at hq ⊢; omega),
                  packetList_getElem j u (by simp [u, i] at hq ⊢; omega)]
                by_cases hu0 : u = 0 <;>
                  simp [hu0, show u ≤ j by simp [u, i] at hq ⊢; omega])
          (by rw [hdR]; dsimp only [mkP]
              rw [tapePatch_apply_of_mem _ _ _ (by simp [packetList_eq]),
                packetList_getElem j (j + 1) (by omega)]; simp)
        rw [hdR] at hr'; exact hr'.mono_band (by simp [pU]; omega) (by simp [pQ, hi]; omega)
      set U1 := Function.update (mkP j Am) pQ (.tok .uOne false)
      have hs3 : (SymProg.write (.tok .uOne false) .left).Runs (mkP j Am) pQ U1 (pQ +
        1) lo hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left (mkP j Am) pQ
        simp only [KTMShift.delta_left] at hw
        exact hw.mono_band (by simp [pQ, stopPos, envEnd]; omega) (by simp [pQ, hi]; omega)
      have hs4 : (SymProg.write (.sym .qEnd) .right).Runs U1 (pQ + 1) (mkP (j +
        1) Am) pQ lo hi 1 := by
        have hw := SymProg.runs_write (.sym .qEnd) .right U1 (pQ + 1)
        have hUpd : Function.update U1 (pQ + 1) (.sym .qEnd) = mkP (j + 1) Am := by
          dsimp only [U1, pQ]
          rw [show stopPos + 1 + ((j + 1 : ℕ) : ℤ) + 1 = stopPos + 1 + ((j + 2 : ℕ) : ℤ) by omega,
            hmkP_grow]
        simp only [KTMShift.delta_right, hUpd, show pQ + 1 + -1 = pQ by omega] at hw
        exact hw.mono_band (by simp [pQ, stopPos, envEnd]; omega) (by simp [pQ, hi]; omega)
      set dL := (pQ - pU).toNat
      have hdL : pQ - (dL : ℤ) = pU := by simp [dL, pQ, pU, stopPos, envEnd]; omega
      have hs5 : (SymProg.scanL (symEq (.sym .copyMark))).Runs (mkP (j + 1) Am) pQ (mkP (j + 1) Am)
          pU lo hi (dL + 1) := by
        have hr' := SymProg.runs_scanL (symEq (.sym .copyMark)) (mkP (j + 1) Am) pQ dL
          (fun q hq => by
            set i := pQ - (q : ℤ)
            by_cases hi1 : i ≤ hdrEndPos
            · rw [hmkP_lt (j + 1) Am hi1]; dsimp only [Am]; rw [Function.update_of_ne (by omega)]
              exact symEq_of_ne (hcleanA i (by omega) hi1).2
            · by_cases hi2 : i ≤ stopPos
              · exact symEq_of_ne (hmkP_mid (j + 1) Am (by omega) hi2).2
              · set u := (i - (stopPos + 1)).toNat
                dsimp only [mkP]
                rw [show i = stopPos + 1 + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _ (by simp [u, i, pQ, packetList_eq]; omega),
                  packetList_getElem (j + 1) u (by simp [u, i, pQ]; omega)]
                split_ifs <;> simp)
          (by rw [hdL, hmkP_lt (j + 1) Am (by simp [pU]; omega)]; simp [Am])
        rw [hdL] at hr'; exact hr'.mono_band (by simp [pU]; omega) (by simp [pQ, hi]; omega)
      have hRestA : Function.update (mkP (j + 1) Am) pU (.tok .uOne false) = mkP (j + 1) A := by
        rw [hmkP_updLt (j + 1) Am (by simp [pU]; omega)]
        have : Function.update Am pU (.tok .uOne false) = A := by
          funext i; dsimp only [Am]
          by_cases h1' : i = pU
          · subst i; rw [Function.update_self, hU j hj]
          · rw [Function.update_of_ne h1', Function.update_of_ne h1']
        rw [this]
      have hs6 : (SymProg.write (.tok .uOne false) .left).Runs (mkP (j + 1) Am) pU
          (mkP (j + 1) A) (p + ((j + 1 : ℕ) : ℤ)) lo hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left (mkP (j + 1) Am) pU
        simp only [KTMShift.delta_left, hRestA,
          show pU + 1 = p + ((j + 1 : ℕ) : ℤ) by simp [pU]; omega] at hw
        exact hw.mono_band (by dsimp only [pU]; omega)
          (by dsimp only [pU, hi, stopPos, envEnd]; omega)
      have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))
      obtain ⟨tR, htR, hRest⟩ := ih (by omega); rw [show x - r = j + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
        (by rw [hcellU]; simp) hbody hRest
      have hdR_le : dR ≤ D := by simp [dR, D, pQ, pU, hi]; omega
      have hdL_le : dL ≤ D := by simp [dL, D, pQ, pU, hi]; omega
      have hmul : (r + 1) * (2 * D + 8) + 1 = r * (2 * D + 8) + 1 + (2 * D + 8) := by ring
      exact ⟨_, by omega, hcomb.mono_band (by simp [pU]; omega)
        (by dsimp only [pU, hi, stopPos, envEnd]; omega)⟩
  obtain ⟨tL, htL, hL⟩ := hLoop x (le_refl x)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hL
  exact ⟨tL, htL, hL⟩

theorem runs_lookupVarOver {A : ℤ → MCAlpha} {lo hdrEndPos p : ℤ} {m x : ℕ}
    (stopSym : MCSym) {s₀ qs : List (ℕ × Fin m)} (tr : List MCAlpha)
    (hlo : lo ≤ p) (hord : p + (x : ℤ) ≤ hdrEndPos)
    (hU : ∀ j : ℕ, j < x → A (p + (j : ℤ)) = .tok .uOne false)
    (hEnd : A (p + (x : ℤ)) ≠ .tok .uOne false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hstop : stopSym ≠ .envWorkStart ∧ stopSym ≠ .qRem ∧ stopSym ≠ .varMark ∧
      stopSym ≠ .qStart ∧ stopSym ≠ .qEnd)
    (htrClean : ∀ g ∈ tr, g ≠ .tok .bindTok false ∧ g ≠ .sym .envWorkStart ∧
      g ≠ .sym .qStart ∧ g ≠ .sym .qEnd ∧ g ≠ .sym .varMark ∧ g ≠ .sym .copyMark ∧
      g ≠ MCAlpha.blank)
    (htrBefore : ∀ k : ℕ, (hk : k < tr.length) →
      ([MCAlpha.sym .envEnd] ++ tr)[k]'(by simp; omega) ≠ .sym stopSym)
    (htrEnd : ([MCAlpha.sym .envEnd] ++ tr)[tr.length]'(by simp) = .sym stopSym)
    (hcleanA : ∀ i : ℤ, p ≤ i → i ≤ hdrEndPos →
      A i ≠ .sym stopSym ∧ A i ≠ .sym .varMark ∧ A i ≠ .sym .copyMark ∧
      A i ≠ .sym .qStart ∧ A i ≠ .sym .qEnd) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let stopPos := envEnd + (tr.length : ℤ)
    let hi := stopPos + (x : ℤ) + 3
    let D := (stopPos - lo).toNat
    let L := (rtEnvBody s₀ qs).length + 2 + tr.length
    ∃ t ≤ (x + 1) * (4 * D + 2 * x + 84 * L + 100),
      (lookupVarOver stopSym).Runs
        (tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) tr) p
        (tapePatch (rtEnvHitTape A hdrEndPos s₀ qs x) (envEnd + 1) tr)
        stopPos lo hi t := by
  dsimp only
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set stopPos := envEnd + (tr.length : ℤ)
  set hi := stopPos + (x : ℤ) + 3; set D := (stopPos - lo).toNat
  set L := (rtEnvBody s₀ qs).length + 2 + tr.length
  obtain ⟨t1, ht1, h1⟩ := runs_initPacketAfter (A := A) (lo := lo) (hdrEndPos := hdrEndPos)
    (p := p) stopSym (s₀ := s₀) (qs := qs) tr hlo (by omega)
    ⟨hstop.1, hstop.2.1, hstop.2.2.1⟩ (fun g hg => (htrClean g hg).2.2.2.2.1) htrBefore htrEnd
    (fun i h1 h2 => ⟨(hcleanA i h1 h2).1, (hcleanA i h1 h2).2.1⟩)
  obtain ⟨t2, ht2, h2⟩ := runs_copyUnaryToPacket (A := A) (lo := lo) (hdrEndPos := hdrEndPos)
    (p := p) (s₀ := s₀) (qs := qs) tr hlo hord hU hEnd
    (fun g hg => ⟨(htrClean g hg).2.2.2.1, (htrClean g hg).2.2.2.2.2.1⟩)
    (fun i h1 h2 => ⟨(hcleanA i h1 h2).2.2.2.2, (hcleanA i h1 h2).2.2.1⟩)
  set T0 := tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) tr
  set Tpk := tapePatch T0 (stopPos + 1) (packetList x)
  set dS := (stopPos + 1 - (p + (x : ℤ))).toNat
  have hdS : p + (x : ℤ) + (dS : ℤ) = stopPos + 1 := by simp [dS, stopPos, envEnd]; omega
  have h3 : (SymProg.scanR (symEq (.sym .qStart))).Runs Tpk (p + (x : ℤ)) Tpk (stopPos + 1)
      lo hi (dS + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .qStart)) Tpk (p + (x : ℤ)) dS
      (fun q hq => by
        set i := p + (x : ℤ) + (q : ℤ)
        dsimp only [Tpk, T0]
        rw [tapePatch_apply_of_lt _ _ _ (by simp [i, dS] at hq ⊢; omega)]
        by_cases hi1 : i ≤ hdrEndPos
        · rw [tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_lt _ _ _ _ hi1]
          exact symEq_of_ne (hcleanA i (by simp [i]; omega) hi1).2.2.2.1
        · by_cases hi2 : i = hdrEndPos + 1
          · rw [hi2, tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega), rtEnvTape_start]
            simp
          · by_cases hi3 : i < envEnd
            · set u := (i - (hdrEndPos + 2)).toNat
              have hu : u < (rtEnvBody s₀ qs).length := by simp [u, envEnd] at hi1 hi2 hi3 ⊢; omega
              rw [tapePatch_apply_of_lt _ _ _ (by omega),
                show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
              rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                (rw [h]; simp)
            · by_cases hi4 : i = envEnd
              · rw [hi4, tapePatch_apply_of_lt _ _ _ (by omega), rtEnvTape_end]; simp
              · set u := (i - (envEnd + 1)).toNat
                have hu : u < tr.length := by simp [u, i, dS, stopPos] at hq hi3 hi4 ⊢; omega
                rw [show i = envEnd + 1 + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ hu]
                exact symEq_of_ne (htrClean _ (List.getElem_mem hu)).2.2.1)
      (by rw [hdS]; dsimp only [Tpk]
          have h0 := tapePatch_apply_of_mem T0 (stopPos + 1) (packetList x) (k := 0) (by simp)
          simp only [Nat.cast_zero, add_zero] at h0
          rw [h0]; simp [packetList_eq])
    rw [hdS] at hr; exact hr.mono_band (by omega) (by simp [hi]; omega)
  obtain ⟨t4, ht4, h4⟩ := runs_slideLookupOver (A := A) (hdrEndPos := hdrEndPos) (x := x)
    stopSym (s₀ := s₀) (qs := qs) tr ⟨hstop.2.2.2.1, hstop.2.2.2.2⟩
    (fun g hg => ⟨(htrClean g hg).1, (htrClean g hg).2.1, (htrClean g hg).2.2.1,
      (htrClean g hg).2.2.2.2.2.2⟩) htrEnd hbl
  have h1' := h1.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by simp [hi]; omega)
  have h2' := h2.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by simp [hi]; omega)
  have h4' := h4.mono_band (lo' := lo) (hi' := hi) (by omega) (le_refl _)
  have htot := h1'.seq (h2'.seq (h3.seq h4'))
  change t1 ≤ 2 * (stopPos - p).toNat + 10 at ht1
  change t2 ≤ x * (2 * (stopPos + (x : ℤ) + 2 - p).toNat + 8) + 1 at ht2
  change t4 ≤ L * (16 * x + 84) + 8 * x + 50 at ht4
  have hD1 : (stopPos - p).toNat ≤ D := by simp [D]; omega
  have hD2 : (stopPos + (x : ℤ) + 2 - p).toNat ≤ D + x + 2 := by simp [D]; omega
  have hdS_le : dS ≤ D + 1 := by simp [dS, D]; omega
  have hm2 : x * (2 * (stopPos + (x : ℤ) + 2 - p).toNat + 8) ≤ x * (2 * D + 2 * x + 12) :=
    Nat.mul_le_mul_left x (by omega)
  have hm4 : L * (16 * x + 84) ≤ (x + 1) * (84 * L) := by
    have h1 : (x + 1) * (84 * L) = L * (84 * x + 84) := by ring
    rw [h1]; exact Nat.mul_le_mul_left L (by omega)
  have hmul : (x + 1) * (4 * D + 2 * x + 84 * L + 100) =
      (x + 1) * (84 * L) + x * (2 * D + 2 * x + 12) + 2 * x * D + 4 * D + 90 * x + 100 := by ring
  exact ⟨_, by omega, htot⟩

theorem runs_lookupVarFromPos {A : ℤ → MCAlpha} {lo hdrEndPos p : ℤ} {m x : ℕ}
    {s₀ qs : List (ℕ × Fin m)}
    (hlo : lo ≤ p) (hord : p + (x : ℤ) ≤ hdrEndPos)
    (hU : ∀ j : ℕ, j < x → A (p + (j : ℤ)) = .tok .uOne false)
    (hEnd : A (p + (x : ℤ)) ≠ .tok .uOne false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hcleanA : ∀ i : ℤ, p ≤ i → i ≤ hdrEndPos →
      A i ≠ .sym .envEnd ∧ A i ≠ .sym .varMark ∧ A i ≠ .sym .copyMark ∧
      A i ≠ .sym .qStart ∧ A i ≠ .sym .qEnd) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let hi := envEnd + (x : ℤ) + 3
    let D := (envEnd - lo).toNat
    let L := (rtEnvBody s₀ qs).length + 2
    ∃ t ≤ (x + 1) * (4 * D + 2 * x + 84 * L + 100),
      lookupVarFromPos.Runs (rtEnvTape A hdrEndPos s₀ qs) p
        (rtEnvHitTape A hdrEndPos s₀ qs x) envEnd lo hi t := by
  simpa [lookupVarFromPos, tapePatch_nil] using runs_lookupVarOver (A := A) (lo := lo)
    (hdrEndPos := hdrEndPos) (p := p) (x := x) .envEnd (s₀ := s₀) (qs := qs) []
    hlo hord hU hEnd hbl (by simp) (by simp) (by simp) (by simp) hcleanA

/-! ### Part 3: Hit-Split Lemmas, `scanValHit`, and `appendHitToIdxEnd` -/

private theorem envLookup_cons {m : ℕ} (y : ℕ) (a : Fin m) (rest : List (ℕ × Fin m)) (x : ℕ) :
    envLookup ((y, a) :: rest) x =
      match envLookup rest x with
      | some b => some b
      | none => if y = x then some a else none := by
  have h1 : (y, a) :: rest = [(y, a)] ++ rest := rfl
  rw [h1, envLookup_append]
  have h2 : [(y, a)] = [] ++ [(y, a)] := rfl
  cases envLookup rest x with
  | some b => rfl
  | none =>
    rw [h2, envLookup_snoc]
    by_cases hxy : y = x
    · subst hxy; simp
    · have hne : x ≠ y := fun h => hxy h.symm
      simp [hxy, Function.update_of_ne hne]

/-- Joint decomposition of `entriesMarkHit es x` and `entriesBody es` around the unique `.valHit`
when `envLookup (es.map Prod.snd) x = some a`. -/
theorem entriesMarkHit_body_split_of_some {m : ℕ} (es : List (Bool × ℕ × Fin m)) {x : ℕ} {a : Fin m}
    (h : envLookup (es.map Prod.snd) x = some a) :
    ∃ (pref suf : List MCAlpha),
      entriesMarkHit es x =
        pref ++ [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++ suf ∧
      entriesBody es =
        pref ++ [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false) ++ suf ∧
      (∀ g, suf.head? = some g → g ≠ .tok .uOne false) := by
  induction es with
  | nil => simp [envLookup_nil] at h
  | cons e rest ih =>
    rcases e with ⟨q, y, b₀⟩
    simp only [List.map_cons, envLookup_cons] at h
    cases hr : envLookup (rest.map Prod.snd) x with
    | some b =>
      rw [hr] at h; have hba : b = a := Option.some.inj h; subst hba
      obtain ⟨pref, suf, hH, hB, hhd⟩ := ih hr
      exact ⟨envEntryTokens q y b₀ ++ pref, suf,
        by simp [entriesMarkHit_cons, hr, hH, List.append_assoc],
        by simp [entriesBody_cons, hB, List.append_assoc], hhd⟩
    | none =>
      rw [hr] at h
      by_cases hex : y = x
      · simp only [hex, ↓reduceIte, Option.some.injEq] at h; subst h
        cases q with
        | true =>
          refine ⟨[.tok .bindTok false] ++ List.replicate y (.tok .uOne false),
            [.sym .qRem] ++ List.replicate (m - 1 - b₀.val) (.tok .uOne false) ++
              entriesBody rest,
            by simp [entriesMarkHit_cons, hr, hex, List.append_assoc],
            by simp [entriesBody_cons, rtQuantFrame_eq, List.append_assoc],
            fun g hg => by
              simp only [List.cons_append, List.nil_append, List.head?_cons,
                Option.some.injEq] at hg
              rw [← hg]; simp⟩
        | false =>
          refine ⟨[.tok .bindTok false] ++ List.replicate y (.tok .uOne false),
            entriesBody rest,
            by simp [entriesMarkHit_cons, hr, hex, List.append_assoc],
            by simp [entriesBody_cons, List.append_assoc],
            fun g hg => by
              cases rest with
              | nil => simp [entriesBody_nil] at hg
              | cons e' rest' =>
                rcases e' with ⟨q', y', b'⟩
                cases q' <;>
                  (simp only [entriesBody_cons, envEntryTokens_eq, rtQuantFrame_eq,
                    Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
                    List.append_assoc, List.head?_cons, Option.some.injEq] at hg
                   rw [← hg]; simp)⟩
      · simp [hex] at h

theorem rtEnvHitTape_update_valTok {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m x : ℕ} {a : Fin m}
    {s₀ qs : List (ℕ × Fin m)} {pref suf : List MCAlpha}
    (hH : entriesMarkHit (rtEnvEntries s₀ qs) x =
      pref ++ [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++ suf)
    (hB : entriesBody (rtEnvEntries s₀ qs) =
      pref ++ [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false) ++ suf) :
    Function.update (rtEnvHitTape A hdrEndPos s₀ qs x) (hdrEndPos + 2 + (pref.length : ℤ))
      (.tok .valTok false) = rtEnvTape A hdrEndPos s₀ qs := by
  funext i; dsimp only [rtEnvHitTape_eq, rtEnvTape_eq, rtEnvList_eq]
  rw [rtEnvBody_eq_entriesBody, hH, hB]
  set base := hdrEndPos + 1
  set L1 := [MCAlpha.sym .envWorkStart] ++
    (pref ++ [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++ suf) ++ [.sym .envEnd]
  set L2 := [MCAlpha.sym .envWorkStart] ++
    (pref ++ [.tok .valTok false] ++
      List.replicate a.val (.tok .uOne false) ++ suf) ++ [.sym .envEnd]
  have hlen : L1.length = L2.length := by simp [L1, L2]
  by_cases h1 : i = hdrEndPos + 2 + (pref.length : ℤ)
  · subst i; rw [Function.update_self,
      show hdrEndPos + 2 + (pref.length : ℤ) = base + ((1 + pref.length : ℕ) : ℤ) by
        simp [base]; omega,
      tapePatch_apply_of_mem _ _ _ (by simp [L2]; omega)]
    simp only [L2, List.cons_append, List.nil_append, List.append_assoc,
      show 1 + pref.length = pref.length + 1 by omega, List.getElem_cons_succ,
      List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
  · rw [Function.update_of_ne h1]
    by_cases hlt : i < base
    · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
    · by_cases hmem : i < base + (L1.length : ℤ)
      · set u := (i - base).toNat
        rw [show i = base + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
        by_cases hu0 : u = 0
        · simp only [hu0, L1, L2, List.cons_append, List.nil_append, List.getElem_cons_zero]
        · obtain ⟨u', hu'⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
          have hneP : u' ≠ pref.length := by intro hc; apply h1; simp [base, u] at hc hu' ⊢; omega
          simp only [hu', L1, L2, List.cons_append, List.nil_append, List.append_assoc,
            List.getElem_cons_succ]
          by_cases hu1 : u' < pref.length
          · rw [List.getElem_append_left hu1, List.getElem_append_left hu1]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            obtain ⟨v, hv⟩ : ∃ v, u' - pref.length = v + 1 := ⟨u' - pref.length - 1, by omega⟩
            simp only [hv, List.getElem_cons_succ]
      · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega)]

theorem runs_scanValHit_none {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m x : ℕ}
    {s₀ qs : List (ℕ × Fin m)} (tr : List MCAlpha)
    (hnone : envLookup (s₀ ++ qs) x = none)
    (htrClean : ∀ g ∈ tr, g ≠ .sym .valHit ∧ g ≠ .sym .envWorkStart) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let stopPos := envEnd + (tr.length : ℤ)
    let T0 := tapePatch (rtEnvHitTape A hdrEndPos s₀ qs x) (envEnd + 1) tr
    (scanValHit).Runs T0 stopPos T0 (hdrEndPos + 1) (hdrEndPos + 1) stopPos
      ((rtEnvBody s₀ qs).length + tr.length + 2) := by
  dsimp only
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set stopPos := envEnd + (tr.length : ℤ)
  have hHitEq : rtEnvHitTape A hdrEndPos s₀ qs x = rtEnvTape A hdrEndPos s₀ qs :=
    rtEnvHitTape_eq_of_none A hdrEndPos s₀ qs hnone
  set T0 := tapePatch (rtEnvHitTape A hdrEndPos s₀ qs x) (envEnd + 1) tr
  set d := (rtEnvBody s₀ qs).length + tr.length + 1
  have hd : stopPos - (d : ℤ) = hdrEndPos + 1 := by simp [stopPos, envEnd, d]; omega
  have hr := SymProg.runs_scanL (fun g => symEq (.sym .valHit) g || symEq (.sym .envWorkStart) g)
    T0 stopPos d
    (fun q hq => by
      set i := stopPos - (q : ℤ)
      dsimp only [T0]; rw [hHitEq]
      by_cases hi1 : i < envEnd
      · rw [tapePatch_apply_of_lt _ _ _ (by omega)]
        set u := (i - (hdrEndPos + 2)).toNat
        have hu : u < (rtEnvBody s₀ qs).length := by
          simp [u, i, stopPos, envEnd, d] at hq hi1 ⊢; omega
        rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
        rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;> (rw [h]; simp)
      · by_cases hi2 : i = envEnd
        · rw [hi2, tapePatch_apply_of_lt _ _ _ (by omega), rtEnvTape_end]; simp
        · set u := (i - (envEnd + 1)).toNat
          have hu : u < tr.length := by simp [u, i, stopPos] at hi1 hi2 ⊢; omega
          rw [show i = envEnd + 1 + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ hu]
          have hc := htrClean _ (List.getElem_mem hu)
          simp [symEq_of_ne hc.1, symEq_of_ne hc.2])
    (by rw [hd]; dsimp only [T0]; rw [hHitEq, tapePatch_apply_of_lt _ _ _ (by simp [envEnd]; omega),
          rtEnvTape_start]; simp)
  rw [hd] at hr; exact hr.mono_band (le_refl _) (le_refl _)

theorem runs_scanValHit_some {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m x : ℕ} {a : Fin m}
    {s₀ qs : List (ℕ × Fin m)} {pref suf : List MCAlpha} (tr : List MCAlpha)
    (hH : entriesMarkHit (rtEnvEntries s₀ qs) x =
      pref ++ [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++ suf)
    (hB : entriesBody (rtEnvEntries s₀ qs) =
      pref ++ [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false) ++ suf)
    (htrClean : ∀ g ∈ tr, g ≠ .sym .valHit ∧ g ≠ .sym .envWorkStart) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let stopPos := envEnd + (tr.length : ℤ)
    let pHit := hdrEndPos + 2 + (pref.length : ℤ)
    let T0 := tapePatch (rtEnvHitTape A hdrEndPos s₀ qs x) (envEnd + 1) tr
    ∃ t ≤ (rtEnvBody s₀ qs).length + tr.length + 2,
      scanValHit.Runs T0 stopPos T0 pHit (hdrEndPos + 1) stopPos t := by
  dsimp only
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set stopPos := envEnd + (tr.length : ℤ); set pHit := hdrEndPos + 2 + (pref.length : ℤ)
  set T0 := tapePatch (rtEnvHitTape A hdrEndPos s₀ qs x) (envEnd + 1) tr
  have hlenEq : (rtEnvBody s₀ qs).length = pref.length + 1 + a.val + suf.length := by
    rw [rtEnvBody_eq_entriesBody, hB]; simp; omega
  set d := (stopPos - pHit).toNat
  have hd : stopPos - (d : ℤ) = pHit := by simp [d, stopPos, envEnd, pHit, hlenEq]; omega
  have hr := SymProg.runs_scanL (fun g => symEq (.sym .valHit) g || symEq (.sym .envWorkStart) g)
    T0 stopPos d
    (fun q hq => by
      set i := stopPos - (q : ℤ)
      dsimp only [T0]
      by_cases hi1 : i < envEnd
      · rw [tapePatch_apply_of_lt _ _ _ (by omega)]
        set u := (i - (hdrEndPos + 2)).toNat
        have hu1 : pref.length < u := by simp [u, i, pHit, d] at hq ⊢; omega
        have hu2 : u < (entriesMarkHit (rtEnvEntries s₀ qs) x).length := by
          rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody]; simp [u, envEnd] at hi1 ⊢; omega
        dsimp only [rtEnvHitTape_eq]
        rw [show i = hdrEndPos + 1 + ((u + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega)]
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
          List.getElem_append_left hu2]
        have hmemB : (entriesMarkHit (rtEnvEntries s₀ qs) x)[u]'hu2 ∈
            entriesBody (rtEnvEntries s₀ qs) := by
          simp only [hH, hB, List.append_assoc]
          rw [List.getElem_append_right (by omega)]
          obtain ⟨v, hv⟩ : ∃ v, u - pref.length = v + 1 := ⟨u - pref.length - 1, by omega⟩
          simp only [List.cons_append, List.nil_append, hv, List.getElem_cons_succ]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.getElem_mem _))
        rcases entriesBody_mem hmemB with h | h | h | h <;> (rw [h]; simp)
      · by_cases hi2 : i = envEnd
        · rw [hi2, tapePatch_apply_of_lt _ _ _ (by omega)]
          dsimp only [rtEnvHitTape_eq]
          have hlenH : (entriesMarkHit (rtEnvEntries s₀ qs) x).length =
            (rtEnvBody s₀ qs).length := by
            rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody]
          rw [show envEnd = hdrEndPos + 1 + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                simp [envEnd]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
          simp [List.getElem_append_right (by rw [hlenH]), hlenH]
        · set u := (i - (envEnd + 1)).toNat
          have hu : u < tr.length := by simp [u, i, stopPos] at hi1 hi2 ⊢; omega
          rw [show i = envEnd + 1 + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ hu]
          have hc := htrClean _ (List.getElem_mem hu)
          simp [symEq_of_ne hc.1, symEq_of_ne hc.2])
    (by rw [hd]; dsimp only [T0, rtEnvHitTape_eq]
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pHit, envEnd, hlenEq]; omega),
          show pHit = hdrEndPos + 1 + ((pref.length + 1 : ℕ) : ℤ) by simp [pHit]; omega,
          tapePatch_apply_of_mem _ _ _ (by
            simp only [List.length_append, List.length_cons, List.length_nil, hH,
              List.length_replicate]; omega)]
        simp only [hH, List.cons_append, List.nil_append, List.append_assoc,
          List.getElem_cons_succ, List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero]; simp)
  rw [hd] at hr
  exact ⟨d + 1, by simp [d, stopPos, envEnd, pHit, hlenEq]; omega,
    hr.mono_band (by simp [pHit]; omega) (le_refl _)⟩

theorem runs_appendHitToIdxEnd {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m x : ℕ} {a : Fin m}
    {s₀ qs : List (ℕ × Fin m)} {pref suf : List MCAlpha} (prefIdx : List MCAlpha)
    (hH : entriesMarkHit (rtEnvEntries s₀ qs) x =
      pref ++ [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++ suf)
    (hB : entriesBody (rtEnvEntries s₀ qs) =
      pref ++ [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false) ++ suf)
    (hhd : ∀ g, suf.head? = some g → g ≠ .tok .uOne false)
    (hprefIdx : ∀ g ∈ prefIdx, g ≠ .sym .idxEnd ∧ g ≠ .sym .copyMark ∧ g ≠ .sym .valHit) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let pHit := hdrEndPos + 2 + (pref.length : ℤ)
    let hi := envEnd + 1 + (prefIdx.length : ℤ) + (a.val : ℤ)
    let D := (hi - (hdrEndPos + 1)).toNat
    ∃ t ≤ (a.val + 1) * (2 * D + 10) + 2 * D + 10,
      appendHitToIdxEnd.Runs
        (tapePatch (rtEnvHitTape A hdrEndPos s₀ qs x) (envEnd + 1) (prefIdx ++ [.sym .idxEnd]))
        pHit
        (tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1)
          (prefIdx ++ List.replicate a.val (.tok .uOne false) ++ [.sym .idxEnd]))
        hi (hdrEndPos + 1) hi t := by
  dsimp only
  set lo := hdrEndPos + 1
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pHit := hdrEndPos + 2 + (pref.length : ℤ)
  set hi := envEnd + 1 + (prefIdx.length : ℤ) + (a.val : ℤ)
  set D := (hi - lo).toNat
  have hlenEq : (rtEnvBody s₀ qs).length = pref.length + 1 + a.val + suf.length := by
    rw [rtEnvBody_eq_entriesBody, hB]; simp; omega
  have hlenH : (entriesMarkHit (rtEnvEntries s₀ qs) x).length = (rtEnvBody s₀ qs).length := by
    rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody]
  let mkI (j : ℕ) (base : ℤ → MCAlpha) : ℤ → MCAlpha :=
    tapePatch base (envEnd + 1) (prefIdx ++ List.replicate j (.tok .uOne false) ++ [.sym .idxEnd])
  set TH := rtEnvHitTape A hdrEndPos s₀ qs x
  have hTH_body (k : ℕ) (hk : k < (rtEnvBody s₀ qs).length) :
      TH (hdrEndPos + 2 + (k : ℤ)) =
        (entriesMarkHit (rtEnvEntries s₀ qs) x)[k]'(by rw [hlenH]; exact hk) := by
    dsimp only [TH, rtEnvHitTape_eq]
    rw [show hdrEndPos + 2 + (k : ℤ) = lo + ((k + 1 : ℕ) : ℤ) by simp [lo]; omega,
      tapePatch_apply_of_mem _ _ _ (by simp [hlenH]; omega)]
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
    exact List.getElem_append_left (by rw [hlenH]; exact hk)
  have hTH_val (k : ℕ) (hk : k < a.val) : TH (pHit + 1 + (k : ℤ)) = .tok .uOne false := by
    rw [show pHit + 1 + (k : ℤ) = hdrEndPos + 2 + ((pref.length + 1 + k : ℕ) : ℤ) by
          simp [pHit]; omega, hTH_body (pref.length + 1 + k) (by omega)]
    simp only [hH, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem_append_right (show pref.length ≤ pref.length + 1 + k by omega)]
    simp only [show pref.length + 1 + k - pref.length = k + 1 by omega, List.getElem_cons_succ,
      List.getElem_append_left
        (show k < (List.replicate a.val (MCAlpha.tok .uOne false)).length by simp [hk]),
      List.getElem_replicate]
  have hTH_after : TH (pHit + 1 + (a.val : ℤ)) ≠ .tok .uOne false := by
    cases hsuf : suf with
    | nil =>
      rw [show pHit + 1 + (a.val : ℤ) = envEnd by simp [pHit, envEnd, hlenEq, hsuf]; omega]
      dsimp only [TH, rtEnvHitTape_eq]
      rw [show envEnd = lo + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by simp [envEnd, lo]; omega,
        tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
      simp [List.getElem_append_right (by rw [hlenH]), hlenH]
    | cons g rest =>
      rw [show pHit + 1 + (a.val : ℤ) = hdrEndPos + 2 + ((pref.length + 1 + a.val : ℕ) : ℤ) by
            simp [pHit]; omega,
        hTH_body (pref.length + 1 + a.val) (by rw [hlenEq, hsuf]; simp)]
      simp only [hH, hsuf, List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getElem_append_right (show pref.length ≤ pref.length + 1 + a.val by omega)]
      simp only [show pref.length + 1 + a.val - pref.length = a.val + 1 by omega,
        List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero]
      exact hhd g (by simp [hsuf])
  have hTH_clean (i : ℤ) (h1 : lo ≤ i) (h2 : i ≤ envEnd) :
      TH i ≠ .sym .idxEnd ∧ TH i ≠ .sym .copyMark ∧ (i ≠ pHit → TH i ≠ .sym .valHit) := by
    by_cases hS : i = lo
    · rw [hS]; dsimp only [TH, rtEnvHitTape_eq]
      rw [show hdrEndPos + 1 = lo from rfl]
      have h0 := tapePatch_apply_of_mem A lo ([MCAlpha.sym .envWorkStart] ++
        entriesMarkHit (rtEnvEntries s₀ qs) x ++ [.sym .envEnd]) (k := 0) (by simp)
      simp only [Nat.cast_zero, add_zero] at h0
      rw [h0]; simp
    · by_cases hE : i = envEnd
      · rw [hE]; dsimp only [TH, rtEnvHitTape_eq]
        rw [show envEnd = lo + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by simp [envEnd, lo]; omega,
          tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
        simp [List.getElem_append_right (by rw [hlenH]), hlenH]
      · set u := (i - (hdrEndPos + 2)).toNat
        have hu : u < (rtEnvBody s₀ qs).length := by simp [u, lo, envEnd] at h1 h2 hS hE ⊢; omega
        rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, hTH_body u hu]
        refine ⟨?_, ?_, fun hne => ?_⟩
        · have hmem := entriesMarkHit_mem (List.getElem_mem (by rw [hlenH]; exact hu))
          rcases hmem with h | h | h | h | h <;> (rw [h]; simp)
        · have hmem := entriesMarkHit_mem (List.getElem_mem (by rw [hlenH]; exact hu))
          rcases hmem with h | h | h | h | h <;> (rw [h]; simp)
        · have hneP : u ≠ pref.length := by intro hc; apply hne; simp [pHit]; omega
          have hmemB : (entriesMarkHit (rtEnvEntries s₀ qs) x)[u]'(by rw [hlenH]; exact hu) ∈
              entriesBody (rtEnvEntries s₀ qs) := by
            simp only [hH, hB, List.append_assoc]
            by_cases hu1 : u < pref.length
            · rw [List.getElem_append_left hu1]
              exact List.mem_append_left _ (List.getElem_mem hu1)
            · rw [List.getElem_append_right (by omega)]
              obtain ⟨v, hv⟩ : ∃ v, u - pref.length = v + 1 := ⟨u - pref.length - 1, by omega⟩
              simp only [List.cons_append, List.nil_append, hv, List.getElem_cons_succ]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.getElem_mem _))
          rcases entriesBody_mem hmemB with h | h | h | h <;> (rw [h]; simp)
  have hmkI_updLt (j : ℕ) (B : ℤ → MCAlpha) {q : ℤ} (hq : q ≤ envEnd) (g : MCAlpha) :
      Function.update (mkI j B) q g = mkI j (Function.update B q g) := by
    funext i; dsimp only [mkI]
    by_cases h1 : i = q
    · subst i; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega),
      Function.update_self]
    · rw [Function.update_of_ne h1]
      by_cases hlt : i < envEnd + 1
      · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
          Function.update_of_ne h1]
      · by_cases hmem : i < envEnd + 1 +
            ((prefIdx ++ List.replicate j (MCAlpha.tok .uOne false) ++
              [MCAlpha.sym .idxEnd]).length : ℤ)
        · set u := (i - (envEnd + 1)).toNat
          rw [show i = envEnd + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
            Function.update_of_ne h1]
  have hmkI_grow (j : ℕ) (B : ℤ → MCAlpha) :
      Function.update (Function.update (mkI j B)
        (envEnd + 1 + ((prefIdx.length + j : ℕ) : ℤ)) (.tok .uOne false))
        (envEnd + 1 + ((prefIdx.length + j + 1 : ℕ) : ℤ)) (.sym .idxEnd) = mkI (j + 1) B := by
    funext i; dsimp only [mkI]
    by_cases h1 : i = envEnd + 1 + ((prefIdx.length + j + 1 : ℕ) : ℤ)
    · subst i; rw [Function.update_self, tapePatch_apply_of_mem _ _ _ (by simp; omega)]
      rw [List.getElem_append_right (by simp; omega)]; simp
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = envEnd + 1 + ((prefIdx.length + j : ℕ) : ℤ)
      · subst i; rw [Function.update_self, tapePatch_apply_of_mem _ _ _ (by simp; omega)]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega),
          List.getElem_replicate]
      · rw [Function.update_of_ne h2]
        by_cases hlt : i < envEnd + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hltJ : i < envEnd + 1 + ((prefIdx.length + j : ℕ) : ℤ)
          · set u := (i - (envEnd + 1)).toNat
            have huJ : u < prefIdx.length + j := by simp [u] at *; omega
            rw [show i = envEnd + 1 + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp; omega),
              tapePatch_apply_of_mem _ _ _ (by simp; omega),
              List.getElem_append_left
                (show u < (prefIdx ++ List.replicate j (MCAlpha.tok .uOne false)).length by
                  simp; omega),
              List.getElem_append_left
                (show u < (prefIdx ++ List.replicate (j + 1) (MCAlpha.tok .uOne false)).length by
                  simp; omega)]
            by_cases huP : u < prefIdx.length
            · rw [List.getElem_append_left huP, List.getElem_append_left huP]
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_replicate, List.getElem_replicate]
          · have hiGe : envEnd + 1 + ((prefIdx.length + j + 2 : ℕ) : ℤ) ≤ i := by omega
            rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
              tapePatch_apply_of_ge _ _ _ (by simp; omega)]
  have hm0 : (SymProg.move .left).Runs (mkI 0 TH) pHit (mkI 0 TH) (pHit + 1) lo hi 1 := by
    have hm := SymProg.runs_move .left (mkI 0 TH) pHit
    simp only [KTMShift.delta_left] at hm
    exact hm.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)
  have hLoop : ∀ (r : ℕ) (hr : r ≤ a.val),
      let j := a.val - r
      ∃ tL ≤ r * (2 * D + 8) + 1,
        (SymProg.loop (symEq (.tok .uOne false))
          ((SymProg.write (.sym .copyMark) .left).seq <|
           (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
           (SymProg.write (.tok .uOne false) .left).seq <|
           (SymProg.write (.sym .idxEnd) .right).seq <|
           (SymProg.scanL (symEq (.sym .copyMark))).seq <|
           SymProg.write (.tok .uOne false) .left)).Runs
          (mkI j TH) (pHit + 1 + (j : ℤ)) (mkI a.val TH) (pHit + 1 + (a.val : ℤ)) lo hi tL := by
    intro r
    induction r with
    | zero =>
      intro _; simp only [Nat.sub_zero, zero_mul, zero_add]
      have hcell : mkI a.val TH (pHit + 1 + (a.val : ℤ)) ≠ .tok .uOne false := by
        dsimp only [mkI]
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pHit, envEnd, hlenEq]; omega)]; exact hTH_after
      exact ⟨1, le_refl 1, (SymProg.runs_loop_stop (symEq (.tok .uOne false)) _ _ _
        (symEq_of_ne hcell)).mono_band (by simp [pHit, lo]; omega)
        (by simp [pHit, hi, envEnd, hlenEq]; omega)⟩
    | succ r ih =>
      intro hr; set j := a.val - (r + 1); have hj : j < a.val := by omega
      set pU := pHit + 1 + (j : ℤ)
      have hpU_le : pU ≤ envEnd := by simp [pU, pHit, envEnd, hlenEq]; omega
      have hcellU : mkI j TH pU = .tok .uOne false := by
        dsimp only [mkI]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]; exact hTH_val j hj
      set THm := Function.update TH pU (.sym .copyMark)
      have hs1 : (SymProg.write (.sym .copyMark) .left).Runs (mkI j TH) pU (mkI j THm) (pU + 1)
          lo hi 1 := by
        have hw := SymProg.runs_write (.sym .copyMark) .left (mkI j TH) pU
        simp only [KTMShift.delta_left, hmkI_updLt j TH hpU_le] at hw
        exact hw.mono_band (by simp [pU, pHit, lo]; omega) (by simp [hi]; omega)
      set pE := envEnd + 1 + ((prefIdx.length + j : ℕ) : ℤ)
      set dR := (pE - (pU + 1)).toNat
      have hdR : pU + 1 + (dR : ℤ) = pE := by simp [dR, pE, pU, pHit, envEnd, hlenEq]; omega
      have hs2 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs (mkI j THm) (pU + 1) (mkI j THm) pE
          lo hi (dR + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .idxEnd)) (mkI j THm) (pU + 1) dR
          (fun q hq => by
            set i := pU + 1 + (q : ℤ)
            dsimp only [mkI]
            by_cases hi1 : i ≤ envEnd
            · rw [tapePatch_apply_of_lt _ _ _ (by omega)]; dsimp only [THm]
              rw [Function.update_of_ne (by omega)]
              exact symEq_of_ne (hTH_clean i (by simp [i, pU, pHit, lo]; omega) hi1).1
            · set u := (i - (envEnd + 1)).toNat
              have hu : u < prefIdx.length + j := by simp [u, i, dR, pE] at hq hi1 ⊢; omega
              rw [show i = envEnd + 1 + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by simp; omega),
                List.getElem_append_left (by simp; omega)]
              by_cases huP : u < prefIdx.length
              · rw [List.getElem_append_left huP]
                exact symEq_of_ne (hprefIdx _ (List.getElem_mem huP)).1
              · rw [List.getElem_append_right (by omega), List.getElem_replicate]; simp)
          (by rw [hdR]; dsimp only [mkI]
              rw [tapePatch_apply_of_mem _ _ _ (by simp),
                List.getElem_append_right (by simp)]; simp)
        rw [hdR] at hr'
        exact hr'.mono_band (by simp [pU, pHit, lo]; omega) (by simp [pE, hi]; omega)
      set U1 := Function.update (mkI j THm) pE (.tok .uOne false)
      have hs3 : (SymProg.write (.tok .uOne false) .left).Runs (mkI j THm) pE U1 (pE +
        1) lo hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left (mkI j THm) pE
        simp only [KTMShift.delta_left] at hw
        exact hw.mono_band (by simp [pE, envEnd, lo]; omega) (by simp [pE, hi]; omega)
      have hs4 : (SymProg.write (.sym .idxEnd) .right).Runs U1 (pE + 1) (mkI (j + 1) THm) pE
          lo hi 1 := by
        have hw := SymProg.runs_write (.sym .idxEnd) .right U1 (pE + 1)
        have hUpd : Function.update U1 (pE + 1) (.sym .idxEnd) = mkI (j + 1) THm := by
          dsimp only [U1, pE]
          rw [show envEnd + 1 + ((prefIdx.length + j : ℕ) : ℤ) + 1 =
                envEnd + 1 + ((prefIdx.length + j + 1 : ℕ) : ℤ) by omega, hmkI_grow]
        simp only [KTMShift.delta_right, hUpd, show pE + 1 + -1 = pE by omega] at hw
        exact hw.mono_band (by simp [pE, envEnd, lo]; omega) (by simp [pE, hi]; omega)
      set dL := (pE - pU).toNat
      have hdL : pE - (dL : ℤ) = pU := by simp [dL, pE, pU, pHit, envEnd, hlenEq]; omega
      have hs5 : (SymProg.scanL (symEq (.sym .copyMark))).Runs (mkI (j + 1) THm) pE (mkI (j +
        1) THm)
          pU lo hi (dL + 1) := by
        have hr' := SymProg.runs_scanL (symEq (.sym .copyMark)) (mkI (j + 1) THm) pE dL
          (fun q hq => by
            set i := pE - (q : ℤ)
            dsimp only [mkI]
            by_cases hi1 : i ≤ envEnd
            · rw [tapePatch_apply_of_lt _ _ _ (by omega)]; dsimp only [THm]
              rw [Function.update_of_ne (by omega)]
              exact symEq_of_ne (hTH_clean i (by simp [i, pU, pHit, lo, dL] at hq ⊢; omega) hi1).2.1
            · set u := (i - (envEnd + 1)).toNat
              have hu : u < prefIdx.length + (j + 1) := by simp [u, i, pE] at hi1 ⊢; omega
              rw [show i = envEnd + 1 + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by simp; omega),
                List.getElem_append_left (by simp; omega)]
              by_cases huP : u < prefIdx.length
              · rw [List.getElem_append_left huP]
                exact symEq_of_ne (hprefIdx _ (List.getElem_mem huP)).2.1
              · rw [List.getElem_append_right (by omega), List.getElem_replicate]; simp)
          (by rw [hdL]; dsimp only [mkI]
              rw [tapePatch_apply_of_lt _ _ _ (by omega)]; simp [THm])
        rw [hdL] at hr'
        exact hr'.mono_band (by simp [pU, pHit, lo]; omega) (by simp [pE, hi]; omega)
      have hRestTH : Function.update (mkI (j + 1) THm) pU (.tok .uOne false) = mkI (j + 1) TH := by
        rw [hmkI_updLt (j + 1) THm hpU_le]
        have : Function.update THm pU (.tok .uOne false) = TH := by
          funext i; dsimp only [THm]
          by_cases h1' : i = pU
          · subst i; rw [Function.update_self, hTH_val j hj]
          · rw [Function.update_of_ne h1', Function.update_of_ne h1']
        rw [this]
      have hs6 : (SymProg.write (.tok .uOne false) .left).Runs (mkI (j + 1) THm) pU
          (mkI (j + 1) TH) (pHit + 1 + ((j + 1 : ℕ) : ℤ)) lo hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left (mkI (j + 1) THm) pU
        simp only [KTMShift.delta_left, hRestTH,
          show pU + 1 = pHit + 1 + ((j + 1 : ℕ) : ℤ) by simp [pU]; omega] at hw
        exact hw.mono_band (by simp [pU, pHit, lo]; omega) (by simp [hi]; omega)
      have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))
      obtain ⟨tR, htR, hRest⟩ := ih (by omega); rw [show a.val - r = j + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
        (by rw [hcellU]; simp) hbody hRest
      have hdR_le : dR ≤ D := by simp [dR, D, pE, pU, pHit, hi, lo]; omega
      have hdL_le : dL ≤ D := by simp [dL, D, pE, pU, pHit, hi, lo]; omega
      have hmul : (r + 1) * (2 * D + 8) + 1 = r * (2 * D + 8) + 1 + (2 * D + 8) := by ring
      exact ⟨_, by omega, hcomb.mono_band (by simp [pU, pHit, lo]; omega)
        (by simp [pU, pHit, hi, envEnd, hlenEq]; omega)⟩
  obtain ⟨tL, htL, hL⟩ := hLoop a.val (le_refl a.val)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hL
  have hL0 : mkI 0 TH = tapePatch TH (envEnd + 1) (prefIdx ++ [.sym .idxEnd]) := by simp [mkI]
  rw [hL0] at hm0 hL
  -- Scan left from `pHit + 1 + a.val` to `pHit` (`.valHit`), restore `.valTok`, scan right to
  -- `.idxEnd`.
  have hPost1 : (SymProg.scanL (symEq (.sym .valHit))).Runs (mkI a.val TH) (pHit + 1 + (a.val : ℤ))
      (mkI a.val TH) pHit lo hi (a.val + 2) := by
    have hr := SymProg.runs_scanL (symEq (.sym .valHit)) (mkI a.val TH) (pHit + 1 + (a.val : ℤ))
      (a.val + 1)
      (fun q hq => by
        set i := pHit + 1 + (a.val : ℤ) - (q : ℤ)
        dsimp only [mkI]
        rw [tapePatch_apply_of_lt _ _ _ (by simp [i, pHit, envEnd, hlenEq]; omega)]
        exact symEq_of_ne ((hTH_clean i (by simp [i, pHit, lo]; omega)
          (by simp [i, pHit, envEnd, hlenEq]; omega)).2.2 (by simp [i]; omega)))
      (by rw [show pHit + 1 + (a.val : ℤ) - ((a.val + 1 : ℕ) : ℤ) = pHit by omega]
          dsimp only [mkI]
          rw [tapePatch_apply_of_lt _ _ _ (by simp [pHit, envEnd, hlenEq]; omega),
            show pHit = hdrEndPos + 2 + (pref.length : ℤ) from rfl,
            hTH_body pref.length (by omega)]
          simp only [hH, List.append_assoc, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.cons_append, List.nil_append, List.getElem_cons_zero]; simp)
    rw [show pHit + 1 + (a.val : ℤ) - ((a.val + 1 : ℕ) : ℤ) = pHit by omega] at hr
    exact hr.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)
  have hUpdRest : Function.update (mkI a.val TH) pHit (.tok .valTok false) =
      mkI a.val (rtEnvTape A hdrEndPos s₀ qs) := by
    rw [hmkI_updLt a.val TH (by simp [pHit, envEnd, hlenEq]; omega)]
    dsimp only [TH, pHit]
    rw [rtEnvHitTape_update_valTok hH hB]
  have hPost2 : (SymProg.write (.tok .valTok false) .left).Runs (mkI a.val TH) pHit
      (mkI a.val (rtEnvTape A hdrEndPos s₀ qs)) (pHit + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.tok .valTok false) .left (mkI a.val TH) pHit
    simp only [KTMShift.delta_left, hUpdRest] at hw
    exact hw.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)
  set dEnd := (hi - (pHit + 1)).toNat
  have hdEnd : pHit + 1 + (dEnd : ℤ) = hi := by simp [dEnd, hi, pHit, envEnd, hlenEq]; omega
  have hPost3 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs
      (mkI a.val (rtEnvTape A hdrEndPos s₀ qs)) (pHit + 1)
      (mkI a.val (rtEnvTape A hdrEndPos s₀ qs)) hi lo hi (dEnd + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .idxEnd)) (mkI a.val (rtEnvTape A hdrEndPos s₀ qs))
      (pHit + 1) dEnd
      (fun q hq => by
        set i := pHit + 1 + (q : ℤ)
        dsimp only [mkI]
        by_cases hi1 : i ≤ envEnd
        · rw [tapePatch_apply_of_lt _ _ _ (by omega)]
          by_cases hE : i = envEnd
          · rw [hE, rtEnvTape_end]; simp
          · set u := (i - (hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by
              simp [u, i, pHit, envEnd] at hi1 hE ⊢; omega
            rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
            rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;> (rw [h]; simp)
        · set u := (i - (envEnd + 1)).toNat
          have hu : u < prefIdx.length + a.val := by simp [u, i, dEnd, hi] at hq hi1 ⊢; omega
          rw [show i = envEnd + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega),
              List.getElem_append_left (by simp; omega)]
          by_cases huP : u < prefIdx.length
          · rw [List.getElem_append_left huP]
            exact symEq_of_ne (hprefIdx _ (List.getElem_mem huP)).1
          · rw [List.getElem_append_right (by omega), List.getElem_replicate]; simp)
      (by rw [hdEnd]; dsimp only [mkI]
          rw [show hi = envEnd + 1 + ((prefIdx.length + a.val : ℕ) : ℤ) by simp [hi]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp), List.getElem_append_right (by simp)]; simp)
    rw [hdEnd] at hr; exact hr.mono_band (by simp [pHit, lo]; omega) (le_refl _)
  have ha_le : a.val ≤ D := by simp [D, hi, lo, envEnd, hlenEq]; omega
  have hdEnd_le : dEnd ≤ D := by simp [dEnd, D, hi, lo, pHit]; omega
  have hmul : (a.val + 1) * (2 * D + 10) = a.val * (2 * D + 10) + (2 * D + 10) := by ring
  have hmul2 : a.val * (2 * D + 8) ≤ a.val * (2 * D + 10) := Nat.mul_le_mul_left a.val (by omega)
  exact ⟨_, by omega, hm0.seq (hL.seq (hPost1.seq (hPost2.seq hPost3)))⟩


end Papers.arxiv_2502_12939
