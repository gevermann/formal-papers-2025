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


public import Papers.arxiv_2502_12939.ModelCheckingVarCopy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hit-to-Index Unary Comparison (`ModelCheckingEqCmp`)

This module implements and verifies `cmpHitWithIdx`: comparing the unary block `uOne^b` after
`.valHit` in `rtEnvHitTape` against `[.idxStart, uOne^a, .idxEnd]` after `.envEnd`, restoring
`rtEnvTape`, erasing the scratch block, and writing `.flagOk`/`.flagErr` at `envEnd + 1`.
-/

public section

namespace Papers.arxiv_2502_12939


private def cmpHitLoopBody : SymProg MCAlpha :=
  (SymProg.write (.sym .uMark) .left).seq <|
  (SymProg.scanR (symEq (.sym .idxStart))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
  SymProg.ite (symEq (.tok .uOne false))
    ((SymProg.write (.sym .uMark) .right).seq <|
     (SymProg.scanL (symEq (.sym .valHit))).seq <|
     (SymProg.move .left).seq <|
     SymProg.scanR (fun g => !symEq (.sym .uMark) g))
    SymProg.nop

private def finishCmpHit (resSym : MCSym) : SymProg MCAlpha :=
  (SymProg.scanL (symEq (.sym .valHit))).seq <|
  (SymProg.write (.tok .valTok false) .left).seq <|
  (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).seq <|
  (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
  (symEraseL (symEq (.sym .envEnd))).seq <|
  (SymProg.move .left).seq <|
  SymProg.write (.sym resSym) .stay

/-- Compare `uOne^b` after `.valHit` against `uOne^a` inside `[.idxStart, uOne^a, .idxEnd]` after
`.envEnd`, restore `rtEnvTape`, erase the scratch block, and write `.flagOk`/`.flagErr` at
`envEnd + 1`. -/
def cmpHitWithIdx (isNeq : Bool) : SymProg MCAlpha :=
  let eqSym : MCSym := if isNeq then .flagErr else .flagOk
  let neqSym : MCSym := if isNeq then .flagOk else .flagErr
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false)) cmpHitLoopBody).seq <|
  SymProg.ite (symEq (.sym .idxEnd))
    (finishCmpHit neqSym)
    ((SymProg.scanR (symEq (.sym .idxStart))).seq <|
     (SymProg.move .left).seq <|
     (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
     SymProg.ite (symEq (.sym .idxEnd))
       (finishCmpHit eqSym)
       (finishCmpHit neqSym))

/-! ### Part 4: Verification of `cmpHitWithIdx` and `evalEqVarSym` -/

private def cmpHitTape (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) (y a d1 d2 : ℕ) (pHit : ℤ) : ℤ → MCAlpha :=
  let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  let base := tapePatch (rtEnvHitTape A hdrEndPos s₀ qs y) (envEnd + 1)
    ([.sym .idxStart] ++ List.replicate d2 (.sym .uMark) ++
      List.replicate (a - d2) (.tok .uOne false) ++ [.sym .idxEnd])
  tapePatch base (pHit + 1) (List.replicate d1 (.sym .uMark))

private theorem rtEnvHit_body_eq {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m y : ℕ}
    {s₀ qs : List (ℕ × Fin m)} {k : ℕ} (hk : k < (rtEnvBody s₀ qs).length) :
    rtEnvHitTape A hdrEndPos s₀ qs y (hdrEndPos + 2 + (k : ℤ)) =
      (entriesMarkHit (rtEnvEntries s₀ qs) y)[k]'(by
        rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody]; exact hk) := by
  have hlenH : (entriesMarkHit (rtEnvEntries s₀ qs) y).length = (rtEnvBody s₀ qs).length := by
    rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody]
  dsimp only [rtEnvHitTape_eq]
  rw [show hdrEndPos + 2 + (k : ℤ) = hdrEndPos + 1 + ((k + 1 : ℕ) : ℤ) by omega,
    tapePatch_apply_of_mem _ _ _ (by simp [hlenH]; omega)]
  simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
  exact List.getElem_append_left (by rw [hlenH]; exact hk)

private theorem rtEnvHit_val_eq {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m y : ℕ} {b : Fin m}
    {s₀ qs : List (ℕ × Fin m)} {pref suf : List MCAlpha}
    (hH : entriesMarkHit (rtEnvEntries s₀ qs) y =
      pref ++ [.sym .valHit] ++ List.replicate b.val (.tok .uOne false) ++ suf)
    {k : ℕ} (hk : k < b.val) :
    rtEnvHitTape A hdrEndPos s₀ qs y (hdrEndPos + 2 + (pref.length : ℤ) + 1 + (k : ℤ)) =
      .tok .uOne false := by
  have hlen : pref.length + 1 + k < (rtEnvBody s₀ qs).length := by
    have h1 := congrArg List.length hH
    rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody] at h1; simp at h1; omega
  rw [show hdrEndPos + 2 + (pref.length : ℤ) + 1 + (k : ℤ) =
        hdrEndPos + 2 + ((pref.length + 1 + k : ℕ) : ℤ) by omega, rtEnvHit_body_eq hlen]
  simp only [hH, List.append_assoc, List.cons_append, List.nil_append]
  rw [List.getElem_append_right (by omega)]
  simp only [show pref.length + 1 + k - pref.length = k + 1 by omega, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp [hk]), List.getElem_replicate]

private theorem cmpHitTape_idx_get {A : ℤ → MCAlpha} {hdrEndPos pHit : ℤ} {m y a d1 d2 k : ℕ}
    {s₀ qs : List (ℕ × Fin m)} (hpHit : pHit + 1 + (d1 : ℤ) ≤ hdrEndPos + 2 +
      ((rtEnvBody s₀ qs).length : ℤ) + 1) (hd2 : d2 ≤ a) (hk : k < a + 2) :
    cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit
        (hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + 1 + (k : ℤ)) =
      if k = 0 then .sym .idxStart
      else if k ≤ d2 then .sym .uMark
      else if k ≤ a then .tok .uOne false
      else .sym .idxEnd := by
  dsimp only [cmpHitTape]
  rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp; omega),
    tapePatch_apply_of_mem _ _ _ (by simp; omega)]
  cases k with
  | zero => simp
  | succ k' =>
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.getElem_cons_succ,
      Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < d2
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show k' + 1 ≤ d2 by omega]
    · rw [List.getElem_append_right (by simp; omega)]
      by_cases h2 : k' < a
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show ¬ (k' + 1 ≤ d2) by omega, show k' + 1 ≤ a by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [show ¬ (k' + 1 ≤ d2) by omega, show ¬ (k' + 1 ≤ a) by omega]

private theorem runs_finishCmpHit {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m y a d1 d2 : ℕ} {b : Fin m}
    {s₀ qs : List (ℕ × Fin m)} {pref suf : List MCAlpha} (resSym : MCSym)
    (hd1 : d1 ≤ b.val) (hd2 : d2 ≤ a)
    (hH : entriesMarkHit (rtEnvEntries s₀ qs) y =
      pref ++ [.sym .valHit] ++ List.replicate b.val (.tok .uOne false) ++ suf)
    (hB : entriesBody (rtEnvEntries s₀ qs) =
      pref ++ [.tok .valTok false] ++ List.replicate b.val (.tok .uOne false) ++ suf)
    (_hhd : ∀ g, suf.head? = some g → g ≠ .tok .uOne false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    {hStart : ℤ} (hh1 : hdrEndPos + 2 + (pref.length : ℤ) < hStart)
    (hh2 : hStart ≤ hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + 2 + (a : ℤ)) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let pHit := hdrEndPos + 2 + (pref.length : ℤ)
    let hi := envEnd + 2 + (a : ℤ)
    let D := (hi - (hdrEndPos + 1)).toNat
    ∃ t ≤ 4 * D + 2 * b.val + 16,
      (finishCmpHit resSym).Runs (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) hStart
        (Function.update (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) (.sym resSym))
        (envEnd + 1) (hdrEndPos + 1) hi t := by
  dsimp only
  set lo := hdrEndPos + 1
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pHit := hdrEndPos + 2 + (pref.length : ℤ); set hi := envEnd + 2 + (a : ℤ)
  set D := (hi - lo).toNat
  have hlenEq : (rtEnvBody s₀ qs).length = pref.length + 1 + b.val + suf.length := by
    rw [rtEnvBody_eq_entriesBody, hB]; simp; omega
  have hlenH : (entriesMarkHit (rtEnvEntries s₀ qs) y).length = (rtEnvBody s₀ qs).length := by
    rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody]
  set idxL := [MCAlpha.sym .idxStart] ++ List.replicate d2 (.sym .uMark) ++
    List.replicate (a - d2) (.tok .uOne false) ++ [.sym .idxEnd]
  have hidxL_len : idxL.length = a + 2 := by simp [idxL]; omega
  have hTH_body (k : ℕ) (hk : k < (rtEnvBody s₀ qs).length) :=
    rtEnvHit_body_eq (A := A) (hdrEndPos := hdrEndPos) (y := y) hk
  have hTH_val (k : ℕ) (hk : k < b.val) :=
    rtEnvHit_val_eq (A := A) (hdrEndPos := hdrEndPos) hH hk
  -- Step 1: `scanL .valHit` from `hStart` to `pHit`.
  set d1L := (hStart - pHit).toNat
  have hd1L : hStart - (d1L : ℤ) = pHit := by omega
  have hs1 : (SymProg.scanL (symEq (.sym .valHit))).Runs
      (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) hStart
      (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) pHit lo hi (d1L + 1) := by
    have hr := SymProg.runs_scanL (symEq (.sym .valHit))
      (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) hStart d1L
      (fun q hq => by
        set i := hStart - (q : ℤ)
        dsimp only [cmpHitTape]
        by_cases hm1 : i < pHit + 1 + (d1 : ℤ)
        · rw [show i = pHit + 1 + ((i - (pHit + 1)).toNat : ℤ) by simp [i, d1L] at hq ⊢; omega,
            tapePatch_apply_of_mem _ _ _ (by simp [i, d1L] at hq hm1 ⊢; omega),
            List.getElem_replicate]; simp
        · rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp; omega)]
          by_cases hE : i < envEnd
          · rw [tapePatch_apply_of_lt _ _ _ (by omega)]
            set u := (i - (hdrEndPos + 2)).toNat
            have hu1 : pref.length < u := by simp [u, i, pHit, d1L] at hq ⊢; omega
            have hu2 : u < (rtEnvBody s₀ qs).length := by simp [u, envEnd] at hE ⊢; omega
            rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, hTH_body u hu2]
            have hmemB : (entriesMarkHit (rtEnvEntries s₀ qs) y)[u]'(by rw [hlenH]; exact hu2) ∈
                entriesBody (rtEnvEntries s₀ qs) := by
              simp only [hH, hB, List.append_assoc]
              rw [List.getElem_append_right (by omega)]
              obtain ⟨v, hv⟩ : ∃ v, u - pref.length = v + 1 := ⟨u - pref.length - 1, by omega⟩
              simp only [List.cons_append, List.nil_append, hv, List.getElem_cons_succ]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.getElem_mem _))
            rcases entriesBody_mem hmemB with h | h | h | h <;> (rw [h]; simp)
          · by_cases hEq : i = envEnd
            · rw [hEq, tapePatch_apply_of_lt _ _ _ (by omega)]
              dsimp only [rtEnvHitTape_eq]
              rw [show envEnd = lo + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                    simp [envEnd, lo]; omega,
                tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
              simp [List.getElem_append_right (by rw [hlenH]), hlenH]
            · set u := (i - (envEnd + 1)).toNat
              have hu : u < idxL.length := by rw [hidxL_len]; simp [u, i] at hE hEq ⊢; omega
              rw [show i = envEnd + 1 + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ hu]
              have hmemI := List.getElem_mem hu
              simp only [idxL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                List.mem_replicate] at hmemI
              rcases hmemI with (((h | ⟨_, h⟩) | ⟨_, h⟩) | h) <;> (rw [h]; simp))
      (by rw [hd1L]; dsimp only [cmpHitTape]
          rw [tapePatch_apply_of_lt _ _ _ (by omega),
            tapePatch_apply_of_lt _ _ _ (by simp [pHit, hlenEq]; omega),
            show pHit = hdrEndPos + 2 + (pref.length : ℤ) from rfl,
            hTH_body pref.length (by omega)]
          simp only [hH, List.append_assoc, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.cons_append, List.nil_append, List.getElem_cons_zero]; simp)
    rw [hd1L] at hr; exact hr.mono_band (by simp [pHit, lo]; omega) (by omega)
  -- Step 2: overwrite `.valHit` with `.valTok`, move `+1`.
  let mkU (done : ℕ) : ℤ → MCAlpha :=
    tapePatch (tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) idxL)
      (pHit + 1 + (done : ℤ)) (List.replicate (d1 - done) (.sym .uMark))
  have hStep2Eq : Function.update (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) pHit
      (.tok .valTok false) = mkU 0 := by
    funext i; dsimp only [cmpHitTape, mkU, idxL]; simp only [Nat.cast_zero, add_zero, Nat.sub_zero]
    by_cases h1 : i = pHit
    · subst i; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega),
        tapePatch_apply_of_lt _ _ _ (by simp [pHit, envEnd, hlenEq]; omega),
        ← rtEnvHitTape_update_valTok (A := A) (hdrEndPos := hdrEndPos) hH hB,
        Function.update_self]
    · rw [Function.update_of_ne h1]
      by_cases hm1 : pHit + 1 ≤ i ∧ i < pHit + 1 + (d1 : ℤ)
      · set u := (i - (pHit + 1)).toNat
        rw [show i = pHit + 1 + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega),
          tapePatch_apply_of_mem _ _ _ (by simp; omega)]
      · by_cases hlt : i < pHit + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
            tapePatch_apply_of_lt _ _ _ (by simp [hlenEq]; omega),
            tapePatch_apply_of_lt _ _ _ (by simp [envEnd, hlenEq]; omega),
            ← rtEnvHitTape_update_valTok (A := A) (hdrEndPos := hdrEndPos) hH hB,
            Function.update_of_ne h1]
        · rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp; omega),
            tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp; omega)]
          by_cases hltI : i < envEnd + 1
          · rw [tapePatch_apply_of_lt _ _ _ hltI, tapePatch_apply_of_lt _ _ _ hltI,
              ← rtEnvHitTape_update_valTok (A := A) (hdrEndPos := hdrEndPos) hH hB,
              Function.update_of_ne h1]
          · by_cases hmemI : i < envEnd + 1 + (idxL.length : ℤ)
            · set u := (i - (envEnd + 1)).toNat
              rw [show i = envEnd + 1 + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by simp [idxL] at hmemI ⊢; omega),
                tapePatch_apply_of_mem _ _ _ (by simp [idxL] at hmemI ⊢; omega)]
            · rw [tapePatch_apply_of_ge (p := envEnd + 1) _ _ (by simp [idxL] at hmemI ⊢; omega),
                tapePatch_apply_of_ge (p := envEnd + 1) _ _ (by simp [idxL] at hmemI ⊢; omega),
                ← rtEnvHitTape_update_valTok (A := A) (hdrEndPos := hdrEndPos) hH hB,
                Function.update_of_ne h1]
  have hs2 : (SymProg.write (.tok .valTok false) .left).Runs
      (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) pHit (mkU 0) (pHit + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.tok .valTok false) .left
      (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) pHit
    simp only [KTMShift.delta_left, hStep2Eq] at hw
    exact hw.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)
  -- Step 3: unmark `d1` cells of `.uMark` back to `.uOne`.
  have hUnmark : ∀ (r : ℕ) (hr : r ≤ d1),
      let done := d1 - r
      (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).Runs
        (mkU done) (pHit + 1 + (done : ℤ)) (mkU d1) (pHit + 1 + (d1 : ℤ)) lo hi (2 * r + 1) := by
    intro r
    induction r with
    | zero =>
      intro _; simp only [Nat.sub_zero, mul_zero, zero_add]
      have hcell : mkU d1 (pHit + 1 + (d1 : ℤ)) ≠ .sym .uMark := by
        dsimp only [mkU]; simp only [Nat.sub_self, List.replicate_zero, tapePatch_nil]
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pHit, envEnd, hlenEq]; omega)]
        by_cases hE : pHit + 1 + (d1 : ℤ) = envEnd
        · rw [hE, rtEnvTape_end]; simp
        · set u := (pHit + 1 + (d1 : ℤ) - (hdrEndPos + 2)).toNat
          have hu : u < (rtEnvBody s₀ qs).length := by simp [u, pHit, envEnd, hlenEq] at hE ⊢; omega
          rw [show pHit + 1 + (d1 : ℤ) = hdrEndPos + 2 + (u : ℤ) by omega,
            rtEnvTape_body _ _ _ _ hu]
          rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;> (rw [h]; simp)
      exact (SymProg.runs_loop_stop (symEq (.sym .uMark)) _ _ _ (symEq_of_ne hcell)).mono_band
        (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)
    | succ r ih =>
      intro hr; set done := d1 - (r + 1)
      have hcellM : mkU done (pHit + 1 + (done : ℤ)) = .sym .uMark := by
        dsimp only [mkU]
        have h0 := tapePatch_apply_of_mem (tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd +
          1) idxL)
          (pHit + 1 + (done : ℤ)) (List.replicate (d1 - done) (.sym .uMark)) (k :=
            0) (by simp; omega)
        simp only [Nat.cast_zero, add_zero, List.getElem_replicate] at h0; exact h0
      have hUpd : Function.update (mkU done) (pHit + 1 + (done : ℤ)) (.tok .uOne false) =
          mkU (done + 1) := by
        funext i; dsimp only [mkU]
        by_cases h1 : i = pHit + 1 + (done : ℤ)
        · subst i; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega),
            tapePatch_apply_of_lt _ _ _ (by simp [pHit, envEnd, hlenEq]; omega),
            ← rtEnvHitTape_update_valTok (A := A) (hdrEndPos := hdrEndPos) hH hB,
            Function.update_of_ne (by omega), hTH_val done (by omega)]
        · rw [Function.update_of_ne h1]
          by_cases hlt1 : i < pHit + 1 + (done : ℤ)
          · rw [tapePatch_apply_of_lt (p := pHit + 1 + (done : ℤ)) _ _ hlt1,
              tapePatch_apply_of_lt (p := pHit + 1 + ((done + 1 : ℕ) : ℤ)) _ _ (by omega)]
          · by_cases hlt2 : i < pHit + 1 + (d1 : ℤ)
            · set u := (i - (pHit + 1 + ((done + 1 : ℕ) : ℤ))).toNat
              rw [show i = pHit + 1 + (done : ℤ) + ((u + 1 : ℕ) : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by simp; omega), List.getElem_replicate,
                show pHit + 1 + (done : ℤ) + ((u + 1 : ℕ) : ℤ) =
                  pHit + 1 + ((done + 1 : ℕ) : ℤ) + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by simp; omega), List.getElem_replicate]
            · rw [tapePatch_apply_of_ge (p := pHit + 1 + (done : ℤ)) _ _ (by simp; omega),
                tapePatch_apply_of_ge (p := pHit + 1 + ((done + 1 : ℕ) : ℤ)) _ _ (by simp; omega)]
      have hw := SymProg.runs_write (.tok .uOne false) .left (mkU done) (pHit + 1 + (done : ℤ))
      simp only [KTMShift.delta_left, hUpd,
        show pHit + 1 + (done : ℤ) + 1 = pHit + 1 + ((done + 1 : ℕ) : ℤ) by omega] at hw
      have hRest := ih (by omega); rw [show d1 - r = done + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.sym .uMark))
        (SymProg.write (.tok .uOne false) .left) (by rw [hcellM]; simp)
        (hw.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)) hRest
      rw [show 1 + (2 * r + 1) + 1 = 2 * (r + 1) + 1 by omega] at hcomb
      exact hcomb.mono_band (by simp [pHit, lo]; omega)
        (by simp [pHit, hi, envEnd, hlenEq]; omega)
  have hs3 := hUnmark d1 (le_refl d1)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hs3
  have hmkUd1 : mkU d1 = tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) idxL := by
    simp [mkU, tapePatch_nil]
  rw [hmkUd1] at hs3
  -- Step 4: `scanR .idxEnd` to `hi`, `symEraseL .envEnd`, `move .left`, `write resSym .stay`.
  set T4 := tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) idxL
  set dEnd := (hi - (pHit + 1 + (d1 : ℤ))).toNat
  have hdEnd : pHit + 1 + (d1 : ℤ) + (dEnd : ℤ) = hi := by
    simp [dEnd, hi, pHit, envEnd, hlenEq]; omega
  have hs4 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs T4 (pHit + 1 + (d1 : ℤ)) T4 hi lo hi
      (dEnd + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .idxEnd)) T4 (pHit + 1 + (d1 : ℤ)) dEnd
      (fun q hq => by
        set i := pHit + 1 + (d1 : ℤ) + (q : ℤ)
        dsimp only [T4]
        by_cases hE : i ≤ envEnd
        · rw [tapePatch_apply_of_lt _ _ _ (by omega)]
          by_cases hEq : i = envEnd
          · rw [hEq, rtEnvTape_end]; simp
          · set u := (i - (hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by
              simp [u, i, pHit, envEnd] at hE hEq ⊢; omega
            rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body _ _ _ _ hu]
            rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;> (rw [h]; simp)
        · set u := (i - (envEnd + 1)).toNat
          have hu : u < a + 1 := by simp [u, i, dEnd, hi] at hq hE ⊢; omega
          rw [show i = envEnd + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [hidxL_len]; omega)]
          set prefI : List MCAlpha :=
            [MCAlpha.sym .idxStart] ++ List.replicate d2 (MCAlpha.sym .uMark) ++
              List.replicate (a - d2) (MCAlpha.tok .uOne false)
          have hprefI_len : prefI.length = a + 1 := by simp [prefI]; omega
          have hmem : idxL[u]'(by rw [hidxL_len]; omega) ∈ prefI := by
            have heq : idxL[u]'(by rw [hidxL_len]; omega) = prefI[u]'(by omega) := by
              change (prefI ++ [.sym .idxEnd])[u]'(by simp [hprefI_len]; omega) = _
              exact List.getElem_append_left (by omega)
            rw [heq]; exact List.getElem_mem _
          simp only [prefI, List.mem_append, List.mem_singleton, List.mem_replicate] at hmem
          rcases hmem with ((h | ⟨_, h⟩) | ⟨_, h⟩) <;> (rw [h]; simp))
      (by rw [hdEnd]; dsimp only [T4]
          rw [show hi = envEnd + 1 + ((a + 1 : ℕ) : ℤ) by simp [hi]; omega,
            tapePatch_apply_of_mem _ _ _ (by rw [hidxL_len]; omega)]
          set prefI : List MCAlpha :=
            [MCAlpha.sym .idxStart] ++ List.replicate d2 (MCAlpha.sym .uMark) ++
              List.replicate (a - d2) (MCAlpha.tok .uOne false)
          have hprefI_len : prefI.length = a + 1 := by simp [prefI]; omega
          have heq : idxL[a + 1]'(by rw [hidxL_len]; omega) = .sym .idxEnd := by
            change (prefI ++ [.sym .idxEnd])[a + 1]'(by simp [hprefI_len]) = _
            rw [List.getElem_append_right (by omega)]; simp [hprefI_len]
          rw [heq]; simp)
    rw [hdEnd] at hr; exact hr.mono_band (by simp [pHit, lo]; omega) (le_refl _)
  have hdEr : hi - ((a + 2 : ℕ) : ℤ) = envEnd := by simp [hi]; omega
  have hs5 := runs_symEraseL (symEq (.sym .envEnd)) T4 hi (a + 2)
    (fun q hq => by
      set u := a + 1 - q
      dsimp only [T4]
      rw [show hi - (q : ℤ) = envEnd + 1 + (u : ℤ) by simp [hi, u]; omega,
        tapePatch_apply_of_mem _ _ _ (by rw [hidxL_len]; omega)]
      have hmem := List.getElem_mem (show u < idxL.length by rw [hidxL_len]; omega)
      simp only [idxL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate] at hmem
      rcases hmem with (((h | ⟨_, h⟩) | ⟨_, h⟩) | h) <;> (rw [h]; simp))
    (by rw [hdEr]; dsimp only [T4]; rw [tapePatch_apply_of_lt _ _ _ (by omega),
      rtEnvTape_end]; simp)
  rw [hdEr] at hs5
  have hErEq : tapePatch T4 (envEnd + 1) (List.replicate (a + 2) MCAlpha.blank) =
      rtEnvTape A hdrEndPos s₀ qs := by
    funext i; dsimp only [T4]
    by_cases h1 : i < envEnd + 1
    · rw [tapePatch_apply_of_lt _ _ _ h1, tapePatch_apply_of_lt _ _ _ h1]
    · by_cases h2 : i < envEnd + 1 + ((a + 2 : ℕ) : ℤ)
      · set u := (i - (envEnd + 1)).toNat
        rw [show i = envEnd + 1 + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega), List.getElem_replicate,
          rtEnvTape_gt _ _ _ _ (by simp [envEnd] at h1 ⊢; omega),
          hbl _ (by simp [envEnd] at h1 ⊢; omega)]
      · rw [tapePatch_apply_of_ge (l := List.replicate (a + 2) MCAlpha.blank) _ _ (by simp; omega),
          tapePatch_apply_of_ge (l := idxL) _ _ (by rw [hidxL_len]; omega)]
  rw [hErEq] at hs5
  have hs6 : (SymProg.move .left).Runs (rtEnvTape A hdrEndPos s₀ qs) envEnd
      (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) lo hi 1 := by
    have hm := SymProg.runs_move .left (rtEnvTape A hdrEndPos s₀ qs) envEnd
    simp only [KTMShift.delta_left] at hm
    exact hm.mono_band (by simp [envEnd, lo]; omega) (by simp [hi]; omega)
  have hs7 : (SymProg.write (.sym resSym) .stay).Runs (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1)
      (Function.update (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) (.sym resSym))
      (envEnd + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.sym resSym) .stay (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1)
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    exact hw.mono_band (by simp [envEnd, lo]; omega) (by simp [hi]; omega)
  have hs5' := hs5.mono_band (lo' := lo) (hi' := hi) (by simp [envEnd, lo]; omega) (le_refl _)
  have hD_le1 : d1L ≤ D := by simp [d1L, D, pHit, lo, hi]; omega
  have hD_le2 : dEnd ≤ D := by simp [dEnd, D, pHit, lo, hi]; omega
  have ha_leD : a + 2 ≤ D := by simp [D, hi, lo, envEnd]; omega
  exact ⟨_, by omega, hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5'.seq (hs6.seq hs7)))))⟩

private theorem runs_cmpHitLoop {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m y a : ℕ} {b : Fin m}
    {s₀ qs : List (ℕ × Fin m)} {pref suf : List MCAlpha}
    (hH : entriesMarkHit (rtEnvEntries s₀ qs) y =
      pref ++ [.sym .valHit] ++ List.replicate b.val (.tok .uOne false) ++ suf)
    (hB : entriesBody (rtEnvEntries s₀ qs) =
      pref ++ [.tok .valTok false] ++ List.replicate b.val (.tok .uOne false) ++ suf)
    (hhd : ∀ g, suf.head? = some g → g ≠ .tok .uOne false) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let pHit := hdrEndPos + 2 + (pref.length : ℤ)
    let hi := envEnd + 2 + (a : ℤ)
    let D := (hi - (hdrEndPos + 1)).toNat
    let mab := min b.val a
    ∀ (r : ℕ), r ≤ mab →
      let j := mab - r
      ∃ (d1 d2 : ℕ) (hEnd : ℤ) (tL : ℕ),
        d1 ≤ b.val ∧ d2 ≤ a ∧ tL ≤ (r + 1) * (4 * D + 16) + 1 ∧
        (SymProg.loop (symEq (.tok .uOne false)) cmpHitLoopBody).Runs
          (cmpHitTape A hdrEndPos s₀ qs y a j j pHit) (pHit + 1 + (j : ℤ))
          (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) hEnd (hdrEndPos + 1) hi tL ∧
        ((b.val ≤ a ∧ d1 = b.val ∧ d2 = b.val ∧ hEnd = pHit + 1 + (b.val : ℤ)) ∨
         (a < b.val ∧ d1 = a + 1 ∧ d2 = a ∧ hEnd = hi)) := by
  dsimp only
  set lo := hdrEndPos + 1
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pHit := hdrEndPos + 2 + (pref.length : ℤ); set hi := envEnd + 2 + (a : ℤ)
  set D := (hi - lo).toNat; set mab := min b.val a
  have hlenEq : (rtEnvBody s₀ qs).length = pref.length + 1 + b.val + suf.length := by
    rw [rtEnvBody_eq_entriesBody, hB]; simp; omega
  have hlenH : (entriesMarkHit (rtEnvEntries s₀ qs) y).length = (rtEnvBody s₀ qs).length := by
    rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody]
  have hTH_body (k : ℕ) (hk : k < (rtEnvBody s₀ qs).length) :=
    rtEnvHit_body_eq (A := A) (hdrEndPos := hdrEndPos) (y := y) hk
  have hTH_val (k : ℕ) (hk : k < b.val) :=
    rtEnvHit_val_eq (A := A) (hdrEndPos := hdrEndPos) hH hk
  have hTH_after : rtEnvHitTape A hdrEndPos s₀ qs y (pHit + 1 + (b.val : ℤ)) ≠
    .tok .uOne false := by
    cases hsuf : suf with
    | nil =>
      rw [show pHit + 1 + (b.val : ℤ) = envEnd by simp [pHit, envEnd, hlenEq, hsuf]; omega]
      dsimp only [rtEnvHitTape_eq]
      rw [show envEnd = lo + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by simp [envEnd, lo]; omega,
        tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
      simp [List.getElem_append_right (by rw [hlenH]), hlenH]
    | cons g rest =>
      rw [show pHit + 1 + (b.val : ℤ) = hdrEndPos + 2 + ((pref.length + 1 + b.val : ℕ) : ℤ) by
            simp [pHit]; omega, hTH_body (pref.length + 1 + b.val) (by rw [hlenEq, hsuf]; simp)]
      simp only [hH, hsuf, List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getElem_append_right (by omega)]
      simp only [show pref.length + 1 + b.val - pref.length = b.val + 1 by omega,
        List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero]
      exact hhd g (by simp [hsuf])
  have hidx_get (d1 d2 k : ℕ) (hd1 : d1 ≤ b.val) (hd2 : d2 ≤ a) (hk : k < a + 2) :=
    cmpHitTape_idx_get (A := A) (hdrEndPos := hdrEndPos) (pHit := pHit) (y := y) (a := a)
      (d1 := d1) (d2 := d2) (k := k) (s₀ := s₀) (qs := qs) (by simp [pHit, hlenEq]; omega) hd2 hk
  have hval_get (d1 d2 k : ℕ) (hd1 : d1 ≤ b.val) (hk : k < b.val) :
      cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit (pHit + 1 + (k : ℤ)) =
        if k < d1 then .sym .uMark else .tok .uOne false := by
    dsimp only [cmpHitTape]
    by_cases h1 : k < d1
    · rw [tapePatch_apply_of_mem _ _ _ (by simp [h1]), List.getElem_replicate]; simp [h1]
    · rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp; omega),
        tapePatch_apply_of_lt _ _ _ (by simp [pHit, hlenEq]; omega), hTH_val k hk]
      simp [h1]
  have hupdL {d1 d2 : ℕ} (hd1 : d1 < b.val) :
      Function.update (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) (pHit + 1 + (d1 : ℤ))
        (.sym .uMark) = cmpHitTape A hdrEndPos s₀ qs y a (d1 + 1) d2 pHit := by
    funext i; dsimp only [cmpHitTape]
    by_cases h1 : i = pHit + 1 + (d1 : ℤ)
    · subst i; rw [Function.update_self, tapePatch_apply_of_mem _ _ _ (by simp),
        List.getElem_replicate]
    · rw [Function.update_of_ne h1]
      by_cases hlt : i < pHit + 1
      · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
      · by_cases hlt2 : i < pHit + 1 + (d1 : ℤ)
        · set u := (i - (pHit + 1)).toNat
          rw [show i = pHit + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega),
            tapePatch_apply_of_mem _ _ _ (by simp; omega),
            List.getElem_replicate, List.getElem_replicate]
        · rw [tapePatch_apply_of_ge (p := pHit + 1) (l := List.replicate d1 (MCAlpha.sym .uMark)) _
                (by simp; omega),
            tapePatch_apply_of_ge (p := pHit + 1) (l :=
              List.replicate (d1 + 1) (MCAlpha.sym .uMark))
              _ (by simp; omega)]
  have hupdR {d1 d2 : ℕ} (hd1 : d1 ≤ b.val) (hd2 : d2 < a) :
      Function.update (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) (envEnd + 2 + (d2 : ℤ))
        (.sym .uMark) = cmpHitTape A hdrEndPos s₀ qs y a d1 (d2 + 1) pHit := by
    funext i
    by_cases h1 : i = envEnd + 2 + (d2 : ℤ)
    · subst i; rw [Function.update_self,
        show envEnd + 2 + (d2 : ℤ) = envEnd + 1 + ((d2 + 1 : ℕ) : ℤ) by omega,
        hidx_get d1 (d2 + 1) (d2 + 1) hd1 (by omega) (by omega)]; simp
    · rw [Function.update_of_ne h1]
      by_cases hlt : i < envEnd + 1
      · dsimp only [cmpHitTape]
        by_cases hm1 : pHit + 1 ≤ i ∧ i < pHit + 1 + (d1 : ℤ)
        · set u := (i - (pHit + 1)).toNat
          rw [show i = pHit + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega),
            tapePatch_apply_of_mem _ _ _ (by simp; omega)]
        · by_cases hltP : i < pHit + 1
          · rw [tapePatch_apply_of_lt _ _ _ hltP, tapePatch_apply_of_lt _ _ _ hltP,
              tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
          · rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp; omega),
              tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp; omega),
              tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
      · by_cases hlt2 : i < envEnd + 1 + ((a + 2 : ℕ) : ℤ)
        · set u := (i - (envEnd + 1)).toNat
          have hneU : u ≠ d2 + 1 := by intro hc; apply h1; omega
          rw [show i = envEnd + 1 + (u : ℤ) by omega,
            hidx_get d1 d2 u hd1 (by omega) (by omega),
            hidx_get d1 (d2 + 1) u hd1 (by omega) (by omega)]
          by_cases hu0 : u = 0
          · simp [hu0]
          · by_cases hu1 : u ≤ d2
            · simp [hu0, hu1, show u ≤ d2 + 1 by omega]
            · simp [hu0, hu1, show ¬ (u ≤ d2 + 1) by omega]
        · dsimp only [cmpHitTape]
          rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp [pHit]; omega),
            tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp [pHit]; omega),
            tapePatch_apply_of_ge (p := envEnd + 1) _ _ (by simp; omega),
            tapePatch_apply_of_ge (p := envEnd + 1) _ _ (by simp; omega)]
  have hScanIdx (d1 d2 : ℕ) (hd1 : d1 ≤ b.val) (hd2 : d2 ≤ a) (h : ℤ)
      (hh1 : pHit < h) (hh2 : h ≤ envEnd + 1) :
      let d := (envEnd + 1 - h).toNat
      (SymProg.scanR (symEq (.sym .idxStart))).Runs (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit)
        h (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) (envEnd + 1) lo hi (d + 1) := by
    dsimp only; set d := (envEnd + 1 - h).toNat; have hd : h + (d : ℤ) = envEnd + 1 := by omega
    have hr := SymProg.runs_scanR (symEq (.sym .idxStart))
      (cmpHitTape A hdrEndPos s₀ qs y a d1 d2 pHit) h d
      (fun q hq => by
        set i := h + (q : ℤ); dsimp only [cmpHitTape]
        by_cases hm1 : i < pHit + 1 + (d1 : ℤ)
        · rw [show i = pHit + 1 + ((i - (pHit + 1)).toNat : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega), List.getElem_replicate]; simp
        · rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp; omega),
            tapePatch_apply_of_lt _ _ _ (by omega)]
          by_cases hE : i = envEnd
          · rw [hE]; dsimp only [rtEnvHitTape_eq]
            rw [show envEnd = lo + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                  simp [envEnd, lo]; omega,
              tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
            simp [List.getElem_append_right (by rw [hlenH]), hlenH]
          · set u := (i - (hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by simp [u, i, envEnd] at hE ⊢; omega
            rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, hTH_body u hu]
            have hm := entriesMarkHit_mem (List.getElem_mem (by rw [hlenH]; exact hu))
            rcases hm with h | h | h | h | h <;> (rw [h]; simp))
      (by rw [hd, show envEnd + 1 = envEnd + 1 + ((0 : ℕ) : ℤ) by omega,
            hidx_get d1 d2 0 hd1 hd2 (by omega)]; simp)
    rw [hd] at hr; exact hr.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
  intro r
  induction r with
  | zero =>
    intro _; simp only [Nat.sub_zero, zero_add, one_mul]
    by_cases hle : b.val ≤ a
    · have hmEq : mab = b.val := min_eq_left hle
      rw [hmEq]
      refine ⟨b.val, b.val, pHit + 1 + (b.val : ℤ), 1, le_refl _, hle, by omega, ?_,
        Or.inl ⟨hle, rfl, rfl, rfl⟩⟩
      have hcell : cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit (pHit + 1 + (b.val : ℤ)) ≠
          .tok .uOne false := by
        dsimp only [cmpHitTape]
        rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp),
          tapePatch_apply_of_lt _ _ _ (by simp [pHit, hlenEq]; omega)]
        exact hTH_after
      exact (SymProg.runs_loop_stop (symEq (.tok .uOne false)) _ _ _
        (symEq_of_ne hcell)).mono_band (by simp [pHit, lo]; omega)
        (by simp [pHit, hi, envEnd, hlenEq]; omega)
    · have halt : a < b.val := by omega
      have hmEq : mab = a := min_eq_right (by omega)
      rw [hmEq]
      have hcellU : cmpHitTape A hdrEndPos s₀ qs y a a a pHit (pHit + 1 + (a : ℤ)) =
          .tok .uOne false := by rw [hval_get a a a (by omega) halt]; simp
      have hs1 : (SymProg.write (.sym .uMark) .left).Runs
          (cmpHitTape A hdrEndPos s₀ qs y a a a pHit) (pHit + 1 + (a : ℤ))
          (cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit) (pHit + 1 + (a : ℤ) + 1) lo hi 1 := by
        have hw := SymProg.runs_write (.sym .uMark) .left
          (cmpHitTape A hdrEndPos s₀ qs y a a a pHit) (pHit + 1 + (a : ℤ))
        simp only [KTMShift.delta_left, hupdL halt] at hw
        exact hw.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)
      have hs2 := hScanIdx (a + 1) a (by omega) (le_refl a) (pHit + 1 + (a : ℤ) + 1)
        (by omega) (by simp [pHit, envEnd, hlenEq]; omega)
      have hs3 : (SymProg.move .left).Runs (cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit)
          (envEnd + 1) (cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit) (envEnd + 2) lo hi 1 := by
        have hm := SymProg.runs_move .left (cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit)
          (envEnd + 1)
        simp only [KTMShift.delta_left, show envEnd + 1 + 1 = envEnd + 2 by omega] at hm
        exact hm.mono_band (by simp [envEnd, lo]; omega) (by simp [hi])
      have hs4 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs
          (cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit) (envEnd + 2)
          (cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit) hi lo hi (a + 1) := by
        have hr' := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g)
          (cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit) (envEnd + 2) a
          (fun q hq => by
            rw [show envEnd + 2 + (q : ℤ) = envEnd + 1 + ((q + 1 : ℕ) : ℤ) by omega,
              hidx_get (a + 1) a (q + 1) (by omega) (le_refl a) (by omega)]
            simp [show q + 1 ≤ a by omega])
          (by rw [show envEnd + 2 + (a : ℤ) = envEnd + 1 + ((a + 1 : ℕ) : ℤ) by omega,
                hidx_get (a + 1) a (a + 1) (by omega) (le_refl a) (by omega)]
              simp)
        rw [show envEnd + 2 + (a : ℤ) = hi by simp [hi]] at hr'
        exact hr'.mono_band (by simp [envEnd, lo]; omega) (le_refl _)
      have hcellE : cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit hi = .sym .idxEnd := by
        rw [show hi = envEnd + 1 + ((a + 1 : ℕ) : ℤ) by simp [hi]; omega,
          hidx_get (a + 1) a (a + 1) (by omega) (le_refl a) (by omega)]; simp
      have hI := SymProg.runs_ite_false (symEq (.tok .uOne false))
        ((SymProg.write (.sym .uMark) .right).seq <|
         (SymProg.scanL (symEq (.sym .valHit))).seq <|
         (SymProg.move .left).seq <|
         SymProg.scanR (fun g => !symEq (.sym .uMark) g))
        SymProg.nop (by rw [hcellE]; simp)
        (SymProg.runs_nop (cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit) hi)
      have hbody : cmpHitLoopBody.Runs (cmpHitTape A hdrEndPos s₀ qs y a a a pHit)
          (pHit + 1 + (a : ℤ)) (cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit) hi lo hi _ :=
        hs1.seq (hs2.seq (hs3.seq (hs4.seq (hI.mono_band
          (by simp [hi, envEnd, lo]; omega) (by omega)))))
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) cmpHitLoopBody
        (by rw [hcellU]; simp) hbody
        ((SymProg.runs_loop_stop (symEq (.tok .uOne false)) cmpHitLoopBody
          (cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit) hi
          (by rw [hcellE]; simp)).mono_band (by simp [hi, envEnd, lo]; omega) (le_refl _))
      have hd1 : (envEnd + 1 - (pHit + 1 + (a : ℤ) + 1)).toNat ≤ D := by
        simp [D, hi, lo, pHit]; omega
      have haD : a ≤ D := by simp [D, hi, lo, envEnd]; omega
      exact ⟨a + 1, a, hi, _, by omega, le_refl a, by omega,
        hcomb.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega),
        Or.inr ⟨halt, rfl, rfl, rfl⟩⟩
  | succ r ih =>
    intro hr; set j := mab - (r + 1)
    have hjb : j < b.val := by omega
    have hja : j < a := by omega
    have hcellU : cmpHitTape A hdrEndPos s₀ qs y a j j pHit (pHit + 1 + (j : ℤ)) =
        .tok .uOne false := by rw [hval_get j j j (by omega) hjb]; simp
    have hs1 : (SymProg.write (.sym .uMark) .left).Runs
        (cmpHitTape A hdrEndPos s₀ qs y a j j pHit) (pHit + 1 + (j : ℤ))
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) j pHit) (pHit + 1 + (j : ℤ) + 1) lo hi 1 := by
      have hw := SymProg.runs_write (.sym .uMark) .left
        (cmpHitTape A hdrEndPos s₀ qs y a j j pHit) (pHit + 1 + (j : ℤ))
      simp only [KTMShift.delta_left, hupdL hjb] at hw
      exact hw.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)
    have hs2 := hScanIdx (j + 1) j (by omega) (by omega) (pHit + 1 + (j : ℤ) + 1)
      (by omega) (by simp [pHit, envEnd, hlenEq]; omega)
    have hs3 : (SymProg.move .left).Runs (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) j pHit)
        (envEnd + 1) (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) j pHit) (envEnd + 2) lo hi 1 := by
      have hm := SymProg.runs_move .left (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) j pHit)
        (envEnd + 1)
      simp only [KTMShift.delta_left, show envEnd + 1 + 1 = envEnd + 2 by omega] at hm
      exact hm.mono_band (by simp [envEnd, lo]; omega) (by simp [hi])
    have hs4 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) j pHit) (envEnd + 2)
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) j pHit) (envEnd + 2 + (j : ℤ)) lo hi (j + 1) := by
      have hr' := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g)
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) j pHit) (envEnd + 2) j
        (fun q hq => by
          rw [show envEnd + 2 + (q : ℤ) = envEnd + 1 + ((q + 1 : ℕ) : ℤ) by omega,
            hidx_get (j + 1) j (q + 1) (by omega) (by omega) (by omega)]
          simp [show q + 1 ≤ j by omega])
        (by rw [show envEnd + 2 + (j : ℤ) = envEnd + 1 + ((j + 1 : ℕ) : ℤ) by omega,
              hidx_get (j + 1) j (j + 1) (by omega) (by omega) (by omega)]
            simp [show ¬ (j + 1 ≤ j) by omega, show j + 1 ≤ a by omega])
      exact hr'.mono_band (by simp [envEnd, lo]; omega) (by simp [hi]; omega)
    have hcellUR : cmpHitTape A hdrEndPos s₀ qs y a (j + 1) j pHit (envEnd + 2 + (j : ℤ)) =
        .tok .uOne false := by
      rw [show envEnd + 2 + (j : ℤ) = envEnd + 1 + ((j + 1 : ℕ) : ℤ) by omega,
        hidx_get (j + 1) j (j + 1) (by omega) (by omega) (by omega)]
      simp [show ¬ (j + 1 ≤ j) by omega, show j + 1 ≤ a by omega]
    have ha1 : (SymProg.write (.sym .uMark) .right).Runs
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) j pHit) (envEnd + 2 + (j : ℤ))
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j + 1) pHit) (envEnd + 1 + (j : ℤ)) lo hi 1 := by
      have hw := SymProg.runs_write (.sym .uMark) .right
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) j pHit) (envEnd + 2 + (j : ℤ))
      simp only [KTMShift.delta_right, hupdR (d1 := j + 1) (by omega) hja,
        show envEnd + 2 + (j : ℤ) + -1 = envEnd + 1 + (j : ℤ) by omega] at hw
      exact hw.mono_band (by simp [envEnd, lo]; omega) (by simp [hi]; omega)
    set dL := (envEnd + 1 + (j : ℤ) - pHit).toNat
    have hdL : envEnd + 1 + (j : ℤ) - (dL : ℤ) = pHit := by
      simp [dL, pHit, envEnd, hlenEq]; omega
    have ha2 : (SymProg.scanL (symEq (.sym .valHit))).Runs
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j + 1) pHit) (envEnd + 1 + (j : ℤ))
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j + 1) pHit) pHit lo hi (dL + 1) := by
      have hr' := SymProg.runs_scanL (symEq (.sym .valHit))
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j + 1) pHit) (envEnd + 1 + (j : ℤ)) dL
        (fun q hq => by
          set i := envEnd + 1 + (j : ℤ) - (q : ℤ)
          by_cases hI : envEnd + 1 ≤ i
          · set u := (i - (envEnd + 1)).toNat
            rw [show i = envEnd + 1 + (u : ℤ) by omega,
              hidx_get (j + 1) (j + 1) u (by omega) (by omega) (by omega)]
            split_ifs <;> simp
          · dsimp only [cmpHitTape]
            by_cases hm1 : i < pHit + 1 + ((j + 1 : ℕ) : ℤ)
            · rw [show i = pHit + 1 + ((i - (pHit + 1)).toNat : ℤ) by simp [i, dL] at hq ⊢; omega,
                tapePatch_apply_of_mem _ _ _ (by simp [i, dL] at hq hm1 ⊢; omega),
                List.getElem_replicate]; simp
            · rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp; omega),
                tapePatch_apply_of_lt _ _ _ (by omega)]
              by_cases hE : i = envEnd
              · rw [hE]; dsimp only [rtEnvHitTape_eq]
                rw [show envEnd = lo + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                      simp [envEnd, lo]; omega,
                  tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
                simp [List.getElem_append_right (by rw [hlenH]), hlenH]
              · set u := (i - (hdrEndPos + 2)).toNat
                have hu1 : pref.length < u := by simp [u, i, pHit, dL] at hq ⊢; omega
                have hu2 : u < (rtEnvBody s₀ qs).length := by simp [u, envEnd] at hI hE ⊢; omega
                rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, hTH_body u hu2]
                have hmemB : (entriesMarkHit (rtEnvEntries s₀ qs) y)[u]'(by rw [hlenH]; exact hu2) ∈
                    entriesBody (rtEnvEntries s₀ qs) := by
                  simp only [hH, hB, List.append_assoc]
                  rw [List.getElem_append_right (by omega)]
                  obtain ⟨v, hv⟩ : ∃ v, u - pref.length = v + 1 := ⟨u - pref.length - 1, by omega⟩
                  simp only [List.cons_append, List.nil_append, hv, List.getElem_cons_succ]
                  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.getElem_mem _))
                rcases entriesBody_mem hmemB with h | h | h | h <;> (rw [h]; simp))
        (by rw [hdL]; dsimp only [cmpHitTape]
            rw [tapePatch_apply_of_lt _ _ _ (by omega),
              tapePatch_apply_of_lt _ _ _ (by simp [pHit, hlenEq]; omega),
              show pHit = hdrEndPos + 2 + (pref.length : ℤ) from rfl,
              hTH_body pref.length (by omega)]
            simp only [hH, List.append_assoc, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.cons_append, List.nil_append, List.getElem_cons_zero]; simp)
      rw [hdL] at hr'; exact hr'.mono_band (by simp [pHit, lo]; omega) (by simp [hi]; omega)
    have ha3 : (SymProg.move .left).Runs (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j + 1) pHit)
        pHit (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j + 1) pHit) (pHit + 1) lo hi 1 := by
      have hm := SymProg.runs_move .left (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j +
        1) pHit) pHit
      simp only [KTMShift.delta_left] at hm
      exact hm.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)
    have ha4 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j + 1) pHit) (pHit + 1)
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j + 1) pHit)
        (pHit + 1 + ((j + 1 : ℕ) : ℤ)) lo hi (j + 2) := by
      have hr' := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g)
        (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j + 1) pHit) (pHit + 1) (j + 1)
        (fun q hq => by rw [hval_get (j + 1) (j + 1) q (by omega) (by omega)]; simp [hq])
        (by by_cases hlt : j + 1 < b.val
            · rw [hval_get (j + 1) (j + 1) (j + 1) (by omega) hlt]; simp
            · have heq : j + 1 = b.val := by omega
              rw [heq]; dsimp only [cmpHitTape]
              rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp),
                tapePatch_apply_of_lt _ _ _ (by simp [pHit, hlenEq]; omega)]
              by_cases hE : pHit + 1 + (b.val : ℤ) = envEnd
              · rw [hE]; dsimp only [rtEnvHitTape_eq]
                rw [show envEnd = lo + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                      simp [envEnd, lo]; omega,
                  tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
                simp [List.getElem_append_right (by rw [hlenH]), hlenH]
              · set u := (pHit + 1 + (b.val : ℤ) - (hdrEndPos + 2)).toNat
                have hu : u < (rtEnvBody s₀ qs).length := by
                  simp [u, pHit, envEnd, hlenEq] at hE ⊢; omega
                rw [show pHit + 1 + (b.val : ℤ) = hdrEndPos + 2 + (u : ℤ) by omega, hTH_body u hu]
                have hm := entriesMarkHit_mem (List.getElem_mem (by rw [hlenH]; exact hu))
                rcases hm with h | h | h | h | h <;> (rw [h]; simp))
      exact hr'.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)
    have hI := SymProg.runs_ite_true (symEq (.tok .uOne false)) _ SymProg.nop
      (by rw [hcellUR]; simp) (ha1.seq (ha2.seq (ha3.seq ha4)))
    have hbody : cmpHitLoopBody.Runs (cmpHitTape A hdrEndPos s₀ qs y a j j pHit)
        (pHit + 1 + (j : ℤ)) (cmpHitTape A hdrEndPos s₀ qs y a (j + 1) (j + 1) pHit)
        (pHit + 1 + ((j + 1 : ℕ) : ℤ)) lo hi _ :=
      hs1.seq (hs2.seq (hs3.seq (hs4.seq (hI.mono_band (by simp [envEnd, lo]; omega)
        (by simp [hi]; omega)))))
    obtain ⟨d1, d2, hEnd, tR, hd1, hd2, htR, hRest, hres⟩ := ih (by omega)
    rw [show mab - r = j + 1 by omega] at hRest
    have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) cmpHitLoopBody
      (by rw [hcellU]; simp) hbody hRest
    have hd1_le : (envEnd + 1 - (pHit + 1 + (j : ℤ) + 1)).toNat ≤ D := by
      simp [D, hi, lo, pHit]; omega
    have hdL_le : dL ≤ D := by simp [dL, D, hi, lo, pHit]; omega
    have hj_le : j ≤ D := by simp [D, hi, lo, envEnd]; omega
    have hmul : (r + 1 + 1) * (4 * D + 16) + 1 = (r + 1) * (4 * D + 16) + 1 + (4 * D + 16) := by
      ring
    exact ⟨d1, d2, hEnd, _, hd1, hd2, by omega,
      hcomb.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega),
      hres⟩

theorem runs_cmpHitWithIdx {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m y a : ℕ} {b : Fin m}
    {s₀ qs : List (ℕ × Fin m)} {pref suf : List MCAlpha} (isNeq : Bool)
    (hH : entriesMarkHit (rtEnvEntries s₀ qs) y =
      pref ++ [.sym .valHit] ++ List.replicate b.val (.tok .uOne false) ++ suf)
    (hB : entriesBody (rtEnvEntries s₀ qs) =
      pref ++ [.tok .valTok false] ++ List.replicate b.val (.tok .uOne false) ++ suf)
    (hhd : ∀ g, suf.head? = some g → g ≠ .tok .uOne false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let pHit := hdrEndPos + 2 + (pref.length : ℤ)
    let hi := envEnd + 2 + (a : ℤ)
    let D := (hi - (hdrEndPos + 1)).toNat
    let resSym : MCSym :=
      if (if isNeq then b.val ≠ a else b.val = a) then .flagOk else .flagErr
    ∃ t ≤ (min b.val a + 3) * (4 * D + 16) + 2 * b.val + 30,
      (cmpHitWithIdx isNeq).Runs
        (tapePatch (rtEnvHitTape A hdrEndPos s₀ qs y) (envEnd + 1)
          ([.sym .idxStart] ++ List.replicate a (.tok .uOne false) ++ [.sym .idxEnd]))
        pHit
        (Function.update (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) (.sym resSym))
        (envEnd + 1) (hdrEndPos + 1) hi t := by
  dsimp only
  set lo := hdrEndPos + 1
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pHit := hdrEndPos + 2 + (pref.length : ℤ); set hi := envEnd + 2 + (a : ℤ)
  set D := (hi - lo).toNat
  set eqSym : MCSym := if isNeq then .flagErr else .flagOk
  set neqSym : MCSym := if isNeq then .flagOk else .flagErr
  have hlenEq : (rtEnvBody s₀ qs).length = pref.length + 1 + b.val + suf.length := by
    rw [rtEnvBody_eq_entriesBody, hB]; simp; omega
  have hlenH : (entriesMarkHit (rtEnvEntries s₀ qs) y).length = (rtEnvBody s₀ qs).length := by
    rw [entriesMarkHit_length, ← rtEnvBody_eq_entriesBody]
  have hT0eq : cmpHitTape A hdrEndPos s₀ qs y a 0 0 pHit =
      tapePatch (rtEnvHitTape A hdrEndPos s₀ qs y) (envEnd + 1)
        ([.sym .idxStart] ++ List.replicate a (.tok .uOne false) ++ [.sym .idxEnd]) := by
    simp [cmpHitTape, tapePatch_nil, envEnd]
  rw [← hT0eq]
  have hm0 : (SymProg.move .left).Runs (cmpHitTape A hdrEndPos s₀ qs y a 0 0 pHit) pHit
      (cmpHitTape A hdrEndPos s₀ qs y a 0 0 pHit) (pHit + 1) lo hi 1 := by
    have hm := SymProg.runs_move .left (cmpHitTape A hdrEndPos s₀ qs y a 0 0 pHit) pHit
    simp only [KTMShift.delta_left] at hm
    exact hm.mono_band (by simp [pHit, lo]; omega) (by simp [pHit, hi, envEnd, hlenEq]; omega)
  set mab := min b.val a
  obtain ⟨d1, d2, hEnd, tL, hd1, hd2, htL, hL, hres⟩ :=
    runs_cmpHitLoop (A := A) (hdrEndPos := hdrEndPos) hH hB hhd mab (le_refl mab)
  change tL ≤ (mab + 1) * (4 * D + 16) + 1 at htL
  simp only [mab, Nat.sub_self, Nat.cast_zero, add_zero] at hL
  rcases hres with ⟨hle, hd1Eq, hd2Eq, hhEnd⟩ | ⟨halt, hd1Eq, hd2Eq, hhEnd⟩
  · subst d1 d2 hEnd
    have hcellNotE : cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit (pHit + 1 + (b.val : ℤ)) ≠
        .sym .idxEnd := by
      dsimp only [cmpHitTape]
      rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp),
        tapePatch_apply_of_lt _ _ _ (by simp [pHit, hlenEq]; omega)]
      by_cases hE : pHit + 1 + (b.val : ℤ) = envEnd
      · rw [hE]; dsimp only [rtEnvHitTape_eq]
        rw [show envEnd = lo + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by simp [envEnd, lo]; omega,
          tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
        simp [List.getElem_append_right (by rw [hlenH]), hlenH]
      · set u := (pHit + 1 + (b.val : ℤ) - (hdrEndPos + 2)).toNat
        have hu : u < (rtEnvBody s₀ qs).length := by simp [u, pHit, envEnd, hlenEq] at hE ⊢; omega
        rw [show pHit + 1 + (b.val : ℤ) = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvHit_body_eq hu]
        rcases entriesMarkHit_mem (List.getElem_mem _) with h | h | h | h | h <;> (rw [h]; simp)
    set dIdx := (envEnd + 1 - (pHit + 1 + (b.val : ℤ))).toNat
    have hdIdx : pHit + 1 + (b.val : ℤ) + (dIdx : ℤ) = envEnd + 1 := by
      simp [dIdx, pHit, envEnd, hlenEq]; omega
    have hr1 : (SymProg.scanR (symEq (.sym .idxStart))).Runs
        (cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit) (pHit + 1 + (b.val : ℤ))
        (cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit) (envEnd + 1) lo hi (dIdx + 1) := by
      have hr := SymProg.runs_scanR (symEq (.sym .idxStart))
        (cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit) (pHit + 1 + (b.val : ℤ)) dIdx
        (fun q hq => by
          set i := pHit + 1 + (b.val : ℤ) + (q : ℤ); dsimp only [cmpHitTape]
          rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp; omega),
            tapePatch_apply_of_lt _ _ _ (by omega)]
          by_cases hE : i = envEnd
          · rw [hE]; dsimp only [rtEnvHitTape_eq]
            rw [show envEnd = lo + (((rtEnvBody s₀ qs).length + 1 : ℕ) : ℤ) by
                  simp [envEnd, lo]; omega,
              tapePatch_apply_of_mem _ _ _ (by simp [hlenH])]
            simp [List.getElem_append_right (by rw [hlenH]), hlenH]
          · set u := (i - (hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by simp [u, i, pHit, envEnd] at hq hE ⊢; omega
            rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvHit_body_eq hu]
            rcases entriesMarkHit_mem (List.getElem_mem _) with h | h | h | h | h <;>
              (rw [h]; simp))
        (by rw [hdIdx]; dsimp only [cmpHitTape]
            rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp [pHit, envEnd, hlenEq]; omega)]
            have h0 := tapePatch_apply_of_mem (rtEnvHitTape A hdrEndPos s₀ qs y) (envEnd + 1)
              ([MCAlpha.sym .idxStart] ++ List.replicate b.val (.sym .uMark) ++
                List.replicate (a - b.val) (.tok .uOne false) ++ [.sym .idxEnd]) (k := 0) (by simp)
            simp only [Nat.cast_zero, add_zero, List.cons_append, List.nil_append,
              List.getElem_cons_zero] at h0
            simp only [List.cons_append, List.nil_append]; rw [h0]; simp)
      rw [hdIdx] at hr; exact hr.mono_band (by simp [pHit, lo]; omega) (by simp [hi]; omega)
    have hr2 : (SymProg.move .left).Runs (cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit)
        (envEnd + 1) (cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit) (envEnd + 2) lo hi 1 := by
      have hm := SymProg.runs_move .left (cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit)
        (envEnd + 1)
      simp only [KTMShift.delta_left, show envEnd + 1 + 1 = envEnd + 2 by omega] at hm
      exact hm.mono_band (by simp [envEnd, lo]; omega) (by simp [hi])
    have hidxB (k : ℕ) (hk : k < a + 2) :=
      cmpHitTape_idx_get (A := A) (hdrEndPos := hdrEndPos) (pHit := pHit) (y := y) (a := a)
        (d1 := b.val) (d2 := b.val) (k := k) (s₀ := s₀) (qs := qs)
        (by simp [pHit, hlenEq]; omega) hle hk
    have hr3 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs
        (cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit) (envEnd + 2)
        (cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit) (envEnd + 2 + (b.val : ℤ))
        lo hi (b.val + 1) := by
      have hr := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g)
        (cmpHitTape A hdrEndPos s₀ qs y a b.val b.val pHit) (envEnd + 2) b.val
        (fun q hq => by
          rw [show envEnd + 2 + (q : ℤ) = envEnd + 1 + ((q + 1 : ℕ) : ℤ) by omega,
            hidxB (q + 1) (by omega)]; simp [show q + 1 ≤ b.val by omega])
        (by rw [show envEnd + 2 + (b.val : ℤ) = envEnd + 1 + ((b.val + 1 : ℕ) : ℤ) by omega,
              hidxB (b.val + 1) (by omega)]
            split_ifs <;> first | omega | simp)
      exact hr.mono_band (by simp [envEnd, lo]; omega) (by simp [hi]; omega)
    have hdIdx_le : dIdx ≤ D := by simp [dIdx, D, hi, lo, pHit]; omega
    have hb_leD : b.val ≤ D := by simp [D, hi, lo, envEnd]; omega
    have hmul : (mab + 3) * (4 * D + 16) =
        (mab + 1) * (4 * D + 16) + 2 * (4 * D + 16) := by ring
    by_cases hba : b.val = a
    · obtain ⟨tF, htF, hF⟩ := runs_finishCmpHit (A := A) (hdrEndPos := hdrEndPos) eqSym
        (le_refl b.val) hle hH hB hhd hbl (hStart := envEnd + 2 + (b.val : ℤ))
        (by simp [envEnd, hlenEq]; omega) (by simp [envEnd]; omega)
      change tF ≤ 4 * D + 2 * b.val + 16 at htF
      have hI2 := SymProg.runs_ite_true (symEq (.sym .idxEnd)) (finishCmpHit eqSym)
        (finishCmpHit neqSym)
        (by rw [show envEnd + 2 + (b.val : ℤ) = envEnd + 1 + ((b.val + 1 : ℕ) : ℤ) by omega,
              hidxB (b.val + 1) (by omega)]; simp [hba]) hF
      have hI1 := SymProg.runs_ite_false (symEq (.sym .idxEnd)) (finishCmpHit neqSym) _
        (symEq_of_ne hcellNotE)
          (hr1.seq (hr2.seq (hr3.seq (hI2.mono_band (by simp [envEnd, lo]; omega)
            (by simp [hi]; omega)))))
      have hResEq : eqSym = (if (if isNeq then b.val ≠ a else b.val =
        a) then .flagOk else .flagErr) := by
        cases isNeq <;> simp [eqSym, hba]
      rw [← hResEq]
      exact ⟨_, by omega, hm0.seq (hL.seq (hI1.mono_band (by simp [pHit, lo]; omega)
        (by simp [pHit, hi, envEnd, hlenEq]; omega)))⟩
    · obtain ⟨tF, htF, hF⟩ := runs_finishCmpHit (A := A) (hdrEndPos := hdrEndPos) neqSym
        (le_refl b.val) hle hH hB hhd hbl (hStart := envEnd + 2 + (b.val : ℤ))
        (by simp [envEnd, hlenEq]; omega) (by simp [envEnd]; omega)
      change tF ≤ 4 * D + 2 * b.val + 16 at htF
      have hI2 := SymProg.runs_ite_false (symEq (.sym .idxEnd)) (finishCmpHit eqSym)
        (finishCmpHit neqSym)
        (by rw [show envEnd + 2 + (b.val : ℤ) = envEnd + 1 + ((b.val + 1 : ℕ) : ℤ) by omega,
              hidxB (b.val + 1) (by omega)]
            simp [show ¬ (b.val + 1 ≤ b.val) by omega, show b.val + 1 ≤ a by omega]) hF
      have hI1 := SymProg.runs_ite_false (symEq (.sym .idxEnd)) (finishCmpHit neqSym) _
        (symEq_of_ne hcellNotE)
          (hr1.seq (hr2.seq (hr3.seq (hI2.mono_band (by simp [envEnd, lo]; omega)
            (by simp [hi]; omega)))))
      have hResEq : neqSym = (if (if isNeq then b.val ≠ a else b.val =
        a) then .flagOk else .flagErr) := by
        cases isNeq <;> simp [neqSym, hba]
      rw [← hResEq]
      exact ⟨_, by omega, hm0.seq (hL.seq (hI1.mono_band (by simp [pHit, lo]; omega)
        (by simp [pHit, hi, envEnd, hlenEq]; omega)))⟩
  · subst d1 d2 hEnd
    have hcellE : cmpHitTape A hdrEndPos s₀ qs y a (a + 1) a pHit hi = .sym .idxEnd := by
      dsimp only [cmpHitTape]
      rw [tapePatch_apply_of_ge (p := pHit + 1) _ _ (by simp [pHit, hi, envEnd, hlenEq]; omega),
        show hi = envEnd + 1 + ((a + 1 : ℕ) : ℤ) by simp [hi]; omega,
        tapePatch_apply_of_mem _ _ _ (by simp)]
      rw [List.getElem_append_right (by simp)]; simp
    obtain ⟨tF, htF, hF⟩ := runs_finishCmpHit (A := A) (hdrEndPos := hdrEndPos) neqSym
      (by omega) (le_refl a) hH hB hhd hbl (hStart := hi)
      (by simp [hi, envEnd, hlenEq]; omega) (le_refl _)
    change tF ≤ 4 * D + 2 * b.val + 16 at htF
    have hI1 := SymProg.runs_ite_true (symEq (.sym .idxEnd)) (finishCmpHit neqSym)
      ((SymProg.scanR (symEq (.sym .idxStart))).seq <|
       (SymProg.move .left).seq <|
       (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
       SymProg.ite (symEq (.sym .idxEnd)) (finishCmpHit eqSym) (finishCmpHit neqSym))
      (by rw [hcellE]; simp) hF
    have hResEq : neqSym = (if (if isNeq then b.val ≠ a else b.val =
      a) then .flagOk else .flagErr) := by
      have hne : b.val ≠ a := by omega
      cases isNeq <;> simp [neqSym, hne]
    rw [← hResEq]
    have hb_leD : b.val ≤ D := by simp [D, hi, lo, envEnd, hlenEq]; omega
    have hmul : (mab + 3) * (4 * D + 16) =
        (mab + 1) * (4 * D + 16) + 2 * (4 * D + 16) := by ring
    exact ⟨_, by omega, hm0.seq (hL.seq (hI1.mono_band (by simp [hi, envEnd]; omega)
      (by simp [hi, envEnd])))⟩


end Papers.arxiv_2502_12939
