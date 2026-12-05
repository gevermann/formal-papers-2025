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

public import Papers.arxiv_2502_12939.ModelCheckingPiVal
public import Papers.arxiv_2502_12939.SymProg
import Mathlib.Tactic.Linarith

/-!
# `π`-Validation Arithmetic Primitives (`runs_advancePiByIdx`, `subRemByDom`, `subRemByIdx`)

Provides the verified symbolic and `K`-valued arithmetic subroutines used by `validatePi`:

* `runs_advancePiByIdx`: verifies `advancePiByIdx` from `ModelCheckingPiVal` (advancing `.piMark`
  by `c ≥ 1` cells using `idxStart, uOne^c, qEnd`).
* `subRemOne`, `subRemByDom`, `subRemByIdx`: decrement the fixed-width remaining-length tally
  `idxSep, uOne^rem, pad^(P - rem), idxEnd` by `1`, `m`, or `cur`.
* `erasePiWork`: verifies `rem = 0` and clears `[idxSep .. idxEnd]` back to blank.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Part 1: Verification of `advancePiByIdx` -/

theorem runs_advancePiByIdx {K : Type u} [Semiring K] {bo : BranchOrder K}
    (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    {pi : List K} {piStartPos idxPos hi : ℤ} {pos c : ℕ}
    (hc : 1 ≤ c) (hpos : pos + c ≤ pi.length)
    (hord : piStartPos + (pi.length : ℤ) + 1 < idxPos)
    (hhi : idxPos + (c : ℤ) + 1 ≤ hi)
    (hSave : regs .rSave = pi[pos]'(by omega))
    (hPi : ∀ k : ℕ, (hk : k < pi.length) →
      T (piStartPos + 1 + (k : ℤ)) =
        if k = pos then .inl (.sym .piMark) else .inr (pi[k]'hk))
    (hwSep : T (piStartPos + (pi.length : ℤ) + 1) = .inl (.sym .wSep))
    (_hIdxS : T idxPos = .inl (.sym .idxStart))
    (hIdxU : ∀ k : ℕ, k < c → T (idxPos + 1 + (k : ℤ)) = .inl (.tok .uOne false))
    (hIdxE : T (idxPos + 1 + (c : ℤ)) = .inl (.sym .qEnd))
    (hNoMarks : ∀ i : ℤ, piStartPos + (pi.length : ℤ) + 1 ≤ i → i ≤ idxPos + (c : ℤ) + 1 →
      T i ≠ .inl (.sym .piMark) ∧ T i ≠ .inl (.sym .uMark)) :
    let pBase : ℤ := piStartPos + 1
    let TBase := Function.update T (pBase + (pos : ℤ)) (.inr (pi[pos]'(by omega)))
    let D := (idxPos + (c : ℤ) + 1 - pBase).toNat
    ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (t : ℕ),
      regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
      t ≤ c * (2 * D + 12) + 4 ∧
      (advancePiByIdx (K := K) (bo := bo)).Runs regs T idxPos regsFin TFin
        (idxPos + 1 + (c : ℤ)) pBase hi t ∧
      (if hlt : pos + c < pi.length then
         regsFin .rSave = pi[pos + c]'hlt ∧
         TFin = Function.update TBase (pBase + ((pos + c : ℕ) : ℤ)) (.inl (.sym .piMark))
       else
         regsFin .rSave = pi[pos + c - 1]'(by omega) ∧ TFin = TBase) := by
  dsimp only
  set wSepPos : ℤ := piStartPos + (pi.length : ℤ) + 1
  set pBase : ℤ := piStartPos + 1
  set TBase := Function.update T (pBase + (pos : ℤ)) (.inr (pi[pos]'(by omega)))
  set D := (idxPos + (c : ℤ) + 1 - pBase).toNat
  have hTBase_pi (k : ℕ) (hk : k < pi.length) : TBase (pBase + (k : ℤ)) = .inr (pi[k]'hk) := by
    dsimp only [TBase]
    by_cases hke : k = pos
    · subst hke; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), hPi k hk]; simp [hke]
  have hTBase_gt (i : ℤ) (hi' : wSepPos ≤ i) : TBase i = T i := by
    dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
  have hm0 : (mcMove (K := K) (bo := bo) .left).Runs regs T idxPos regs T (idxPos + 1)
      pBase hi 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T idxPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  have hLoop : ∀ (rem : ℕ) (hrem1 : 1 ≤ rem) (hremLe : rem ≤ c),
      let j := c - rem
      let rcur := Function.update regs .rSave (pi[pos + j]'(by omega))
      let Tcur := Function.update TBase (pBase + ((pos + j : ℕ) : ℤ)) (.inl (.sym .piMark))
      ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (tL : ℕ),
        regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
        tL ≤ rem * (2 * D + 12) + 1 ∧
        (mcWhile (K := K) (bo := bo) (isSym (.tok .uOne false))
          ((mcWriteSym (.sym .uMark) .right).seq <|
           (mcScanL (isSym (.sym .piMark))).seq <|
           (stepPiMark false).seq <|
           (mcScanR (isSym (.sym .uMark))).seq <|
           mcWriteSym (.tok .uOne false) .left)).Runs
          rcur Tcur (idxPos + 1 + (j : ℤ)) regsFin TFin (idxPos + 1 + (c : ℤ)) pBase hi tL ∧
        (if hlt : pos + c < pi.length then
           regsFin .rSave = pi[pos + c]'hlt ∧
           TFin = Function.update TBase (pBase + ((pos + c : ℕ) : ℤ)) (.inl (.sym .piMark))
         else
           regsFin .rSave = pi[pos + c - 1]'(by omega) ∧ TFin = TBase) := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hremLe
      set j := c - (r + 1)
      have hj_lt : j < c := by omega
      set rcur := Function.update regs .rSave (pi[pos + j]'(by omega))
      set pM : ℤ := pBase + ((pos + j : ℕ) : ℤ)
      set pU : ℤ := idxPos + 1 + (j : ℤ)
      set Tcur := Function.update TBase pM (.inl (.sym .piMark))
      have hcellU : Tcur pU = .inl (.tok .uOne false) := by
        dsimp only [Tcur]; rw [Function.update_of_ne (by omega), hTBase_gt pU (by omega)]
        exact hIdxU j hj_lt
      set T1 := Function.update Tcur pU (.inl (.sym .uMark))
      have hs1 : (mcWriteSym (K := K) (bo := bo) (.sym .uMark) .right).Runs rcur Tcur pU
          rcur T1 (pU - 1) pBase hi 1 := by
        have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (.sym .uMark) .right rcur Tcur pU
        simp only [KTMShift.delta_right, show pU + -1 = pU - 1 by omega] at hw
        exact hw.mono_band (by omega) (by omega)
      set dL := (pU - 1 - pM).toNat
      have hdL : pU - 1 - (dL : ℤ) = pM := by omega
      have hs2 : (mcScanL (K := K) (bo := bo) (isSym (.sym .piMark))).Runs rcur T1 (pU - 1)
          rcur T1 pM pBase hi (dL + 1) := by
        have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym .piMark)) rcur T1 (pU - 1) dL
          (fun k hk => by
            set i := pU - 1 - (k : ℤ)
            dsimp only [T1, Tcur]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            by_cases hltW : i < wSepPos
            · set q := (i - pBase).toNat
              rw [show i = pBase + (q : ℤ) by omega, hTBase_pi q (by omega)]; rfl
            · rw [hTBase_gt i (by omega)]
              have hne := (hNoMarks i (by omega) (by omega)).1
              rcases hc' : T i with g | a
              · rw [hc'] at hne; simp only [isSym_inl_decide, decide_eq_false_iff_not]
                intro he; exact hne (congrArg Sum.inl he)
              · rfl)
          (by rw [hdL]; dsimp only [T1, Tcur]
              rw [Function.update_of_ne (by omega), Function.update_self]; simp)
        rw [hdL] at hsc; exact hsc.mono_band (by omega) (by omega)
      have hRestM : Function.update T1 pM (.inr (rcur .rSave)) =
          Function.update TBase pU (.inl (.sym .uMark)) := by
        have hpMU : pM ≠ pU := by simp [pM, pU, pBase]; omega
        funext i; dsimp only [T1, Tcur, rcur]
        by_cases h1 : i = pM
        · subst h1; simp only [Function.update_self, Function.update_of_ne hpMU]
          exact (hTBase_pi (pos + j) (by omega)).symm
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = pU
          · subst h2; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
      set dR := (pU - (pM + 1)).toNat
      have hdR : pM + 1 + (dR : ℤ) = pU := by omega
      by_cases hltPi : pos + j + 1 < pi.length
      · have hnextK : T1 (pM + 1) = .inr (pi[pos + j + 1]'hltPi) := by
          dsimp only [T1, Tcur]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show pM + 1 = pBase + ((pos + j + 1 : ℕ) : ℤ) by omega]
          exact hTBase_pi (pos + j + 1) hltPi
        have hs3 := runs_stepPiMark_false_K (K := K) (bo := bo) rcur T1 pM
          (pi[pos + j + 1]'hltPi) hnextK
        rw [hRestM] at hs3
        set rnext := Function.update regs .rSave (pi[pos + j + 1]'hltPi)
        have hreq : Function.update rcur .rSave (pi[pos + j + 1]'hltPi) = rnext := by
          simp [rcur, rnext]
        rw [hreq] at hs3
        set T2 := Function.update (Function.update TBase pU (.inl (.sym .uMark))) (pM + 1)
          (.inl (.sym .piMark))
        have hs4 : (mcScanR (K := K) (bo := bo) (isSym (.sym .uMark))).Runs rnext T2 (pM + 1)
            rnext T2 pU pBase hi (dR + 1) := by
          have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (isSym (.sym .uMark)) rnext T2 (pM + 1) dR
            (fun k hk => by
              cases k with
              | zero => simp [T2]
              | succ k' =>
                set i := pM + 1 + ((k' + 1 : ℕ) : ℤ)
                dsimp only [T2]
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                by_cases hltW : i < wSepPos
                · set q := (i - pBase).toNat
                  rw [show i = pBase + (q : ℤ) by omega, hTBase_pi q (by omega)]; rfl
                · rw [hTBase_gt i (by omega)]
                  have hne := (hNoMarks i (by omega) (by omega)).2
                  rcases hc' : T i with g | a
                  · rw [hc'] at hne; simp only [isSym_inl_decide, decide_eq_false_iff_not]
                    intro he; exact hne (congrArg Sum.inl he)
                  · rfl)
            (by rw [hdR]; dsimp only [T2]
                rw [Function.update_of_ne (by omega), Function.update_self]; simp)
          rw [hdR] at hsc; exact hsc.mono_band (by omega) (by omega)
        set Tnext := Function.update TBase (pBase + ((pos + (j + 1) : ℕ) : ℤ)) (.inl (.sym .piMark))
        have hRestU : Function.update T2 pU (.inl (.tok .uOne false)) = Tnext := by
          funext i; dsimp only [T2, Tnext]
          have hpM1 : pM + 1 = pBase + ((pos + (j + 1) : ℕ) : ℤ) := by omega
          rw [hpM1]
          by_cases h1 : i = pU
          · subst h1; rw [Function.update_self, Function.update_of_ne (by omega),
              hTBase_gt pU (by omega), hIdxU j hj_lt]
          · rw [Function.update_of_ne h1]
            by_cases h2 : i = pBase + ((pos + (j + 1) : ℕ) : ℤ)
            · subst h2; rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
        have hs5 : (mcWriteSym (K := K) (bo := bo) (.tok .uOne false) .left).Runs rnext T2 pU
            rnext Tnext (idxPos + 1 + ((j + 1 : ℕ) : ℤ)) pBase hi 1 := by
          have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (.tok .uOne false) .left rnext T2 pU
          simp only [KTMShift.delta_left, hRestU,
            show pU + 1 = idxPos + 1 + ((j + 1 : ℕ) : ℤ) by simp [pU]; omega] at hw
          exact hw.mono_band (by omega) (by omega)
        have hbody := hs1.seq (hs2.seq ((hs3.mono_band (by omega) (by omega)).seq (hs4.seq hs5)))
        cases r with
        | zero =>
          have hj1c : j + 1 = c := by omega
          have hstop := (FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (isSym (.tok .uOne false))
            ((mcWriteSym (.sym .uMark) .right).seq <|
             (mcScanL (isSym (.sym .piMark))).seq <|
             (stepPiMark false).seq <|
             (mcScanR (isSym (.sym .uMark))).seq <|
             mcWriteSym (.tok .uOne false) .left)
            rnext Tnext (idxPos + 1 + (c : ℤ))
            (by dsimp only [Tnext]; rw [Function.update_of_ne (by omega), hTBase_gt _ (by omega),
                  hIdxE]; simp)).mono_band (lo' := pBase) (hi' := hi) (by omega) (by omega)
          rw [hj1c] at hbody
          have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
            (T := Tcur) (h := pU) .rZero (isSym (.tok .uOne false)) _
            (by rw [hcellU]; simp) hbody hstop
          have hltC : pos + c < pi.length := by omega
          refine ⟨rnext, Tnext, _, by simp [rnext], by simp [rnext], ?_,
            hcomb.mono_band (by omega) (by omega), ?_⟩
          · have hdL_le : dL ≤ D := by omega
            have hdR_le : dR ≤ D := by omega
            omega
          · simp only [hltC, ↓reduceDIte]
            exact ⟨by simp only [rnext, Function.update_self]; congr 1; omega,
              by simp [Tnext, hj1c]⟩
        | succ r' =>
          obtain ⟨regsFin, TFin, tR, hr0, hr1, htR, hRest, hres⟩ := ih (by omega) (by omega)
          have hj1Eq : c - (r' + 1) = j + 1 := by omega
          have hRest' : (mcWhile (K := K) (bo := bo) (isSym (.tok .uOne false))
              ((mcWriteSym (.sym .uMark) .right).seq <|
               (mcScanL (isSym (.sym .piMark))).seq <|
               (stepPiMark false).seq <|
               (mcScanR (isSym (.sym .uMark))).seq <|
               mcWriteSym (.tok .uOne false) .left)).Runs
              rnext Tnext (idxPos + 1 + ((j + 1 : ℕ) : ℤ)) regsFin TFin
              (idxPos + 1 + (c : ℤ)) pBase hi tR := by
            simpa only [rnext, Tnext, hj1Eq, show pos + (j + 1) = pos + j + 1 by omega] using hRest
          have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
            (T := Tcur) (h := pU) .rZero (isSym (.tok .uOne false)) _
            (by rw [hcellU]; simp) hbody hRest'
          refine ⟨regsFin, TFin, _, hr0, hr1, ?_, hcomb.mono_band (by omega) (by omega), hres⟩
          have hdL_le : dL ≤ D := by omega
          have hdR_le : dR ≤ D := by omega
          have hmul : (r' + 1 + 1) * (2 * D + 12) + 1 =
              (r' + 1) * (2 * D + 12) + 1 + (2 * D + 12) := by ring
          omega
      · -- `pos + j + 1 = pi.length`, so `r = 0` and `j + 1 = c`!
        have hr0 : r = 0 := by omega
        subst hr0
        have hj1c : j + 1 = c := by omega
        have hpM1 : pM + 1 = wSepPos := by omega
        have hnextW : T1 (pM + 1) = .inl (.sym .wSep) := by
          dsimp only [T1, Tcur]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hpM1,
            hTBase_gt wSepPos (le_refl _), hwSep]
        have hs3 := runs_stepPiMark_false_sym (K := K) (bo := bo) rcur T1 pM (.sym .wSep) hnextW
        rw [hRestM] at hs3
        set T2 := Function.update TBase pU (.inl (.sym .uMark))
        have hs4 : (mcScanR (K := K) (bo := bo) (isSym (.sym .uMark))).Runs rcur T2 (pM + 1)
            rcur T2 pU pBase hi (dR + 1) := by
          have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (isSym (.sym .uMark)) rcur T2 (pM + 1) dR
            (fun k hk => by
              set i := pM + 1 + (k : ℤ)
              dsimp only [T2]; rw [Function.update_of_ne (by omega), hTBase_gt i (by omega)]
              have hne := (hNoMarks i (by omega) (by omega)).2
              rcases hc' : T i with g | a
              · rw [hc'] at hne; simp only [isSym_inl_decide, decide_eq_false_iff_not]
                intro he; exact hne (congrArg Sum.inl he)
              · rfl)
            (by rw [hdR]; dsimp only [T2]; rw [Function.update_self]; simp)
          rw [hdR] at hsc; exact hsc.mono_band (by omega) (by omega)
        have hRestU : Function.update T2 pU (.inl (.tok .uOne false)) = TBase := by
          funext i; dsimp only [T2]
          by_cases h1 : i = pU
          · subst h1; rw [Function.update_self, hTBase_gt pU (by omega), hIdxU j hj_lt]
          · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        have hs5 : (mcWriteSym (K := K) (bo := bo) (.tok .uOne false) .left).Runs rcur T2 pU
            rcur TBase (idxPos + 1 + (c : ℤ)) pBase hi 1 := by
          have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (.tok .uOne false) .left rcur T2 pU
          simp only [KTMShift.delta_left, hRestU,
            show pU + 1 = idxPos + 1 + (c : ℤ) by simp [pU]; omega] at hw
          exact hw.mono_band (by omega) (by omega)
        have hbody := hs1.seq (hs2.seq ((hs3.mono_band (by omega) (by omega)).seq (hs4.seq hs5)))
        have hstop := (FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.tok .uOne false))
          ((mcWriteSym (.sym .uMark) .right).seq <|
           (mcScanL (isSym (.sym .piMark))).seq <|
           (stepPiMark false).seq <|
           (mcScanR (isSym (.sym .uMark))).seq <|
           mcWriteSym (.tok .uOne false) .left)
          rcur TBase (idxPos + 1 + (c : ℤ))
          (by rw [hTBase_gt _ (by omega), hIdxE]; simp)).mono_band
          (lo' := pBase) (hi' := hi) (by omega) (by omega)
        have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
          (T := Tcur) (h := pU) .rZero (isSym (.tok .uOne false)) _
          (by rw [hcellU]; simp) hbody hstop
        have hnotLt : ¬ pos + c < pi.length := by omega
        refine ⟨rcur, TBase, _, by simp [rcur], by simp [rcur], ?_,
          hcomb.mono_band (by omega) (by omega), ?_⟩
        · have hdL_le : dL ≤ D := by omega
          have hdR_le : dR ≤ D := by omega
          omega
        · simp only [hnotLt, ↓reduceDIte]
          exact ⟨by simp only [rcur, Function.update_self]; congr 1; omega, trivial⟩
  obtain ⟨regsFin, TFin, tL, hr0, hr1, htL, hL, hres⟩ := hLoop c hc (le_refl c)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hL
  have hrInit : Function.update regs .rSave (pi[pos]'(by omega)) = regs := by
    funext r; cases r <;> simp [hSave]
  have hTInit : Function.update TBase (pBase + (pos : ℤ)) (.inl (.sym .piMark)) = T := by
    funext i; dsimp only [TBase]
    by_cases h1 : i = pBase + (pos : ℤ)
    · subst h1; rw [Function.update_self]; simpa using (hPi pos (by omega)).symm
    · rw [Function.update_of_ne h1, Function.update_of_ne h1]
  rw [hrInit, hTInit] at hL
  exact ⟨regsFin, TFin, 1 + tL, hr0, hr1, by omega, hm0.seq hL, hres⟩

/-! ### Part 2: Pure-Symbolic `rem` and Capped-Multiply Tape Predicates -/

/-- Symbolic tape right of `hdrEndPos` carrying fixed-width remaining-length tally
`.idxSep, uOne^rem, pad^(P - rem), .idxEnd` at `[hdrEndPos + 1 .. hdrEndPos + P + 2]`. -/
@[expose] def piRemTape (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (P rem : ℕ) : ℤ → MCAlpha :=
  tapePatch A (hdrEndPos + 1)
    ([.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
      List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd])

theorem piRemTape_eq (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (P rem : ℕ) :
    piRemTape A hdrEndPos P rem =
      tapePatch A (hdrEndPos + 1)
        ([.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
          List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd]) := rfl

/-- Tape extending `piRemTape A hdrEndPos P rem` with `.idxStart, uOne^cur, .qEnd` right after
`.idxEnd` (`hdrEndPos + P + 3`). -/
@[expose] def piIdxTape (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (P rem cur : ℕ) : ℤ → MCAlpha :=
  tapePatch (piRemTape A hdrEndPos P rem) (hdrEndPos + (P : ℤ) + 3)
    ([.sym .idxStart] ++ List.replicate cur (.tok .uOne false) ++ [.sym .qEnd])

theorem piIdxTape_eq (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (P rem cur : ℕ) :
    piIdxTape A hdrEndPos P rem cur =
      tapePatch (piRemTape A hdrEndPos P rem) (hdrEndPos + (P : ℤ) + 3)
        ([.sym .idxStart] ++ List.replicate cur (.tok .uOne false) ++ [.sym .qEnd]) := rfl

theorem piRemList_getElem (P rem k : ℕ) (hrem : rem ≤ P)
    (hk : k < ([MCAlpha.sym .idxSep] ++ List.replicate rem (MCAlpha.tok .uOne false) ++
      List.replicate (P - rem) (MCAlpha.sym .pad) ++ [MCAlpha.sym .idxEnd]).length) :
    ([MCAlpha.sym .idxSep] ++ List.replicate rem (MCAlpha.tok .uOne false) ++
      List.replicate (P - rem) (MCAlpha.sym .pad) ++ [MCAlpha.sym .idxEnd])[k]'hk =
      if k = 0 then .sym .idxSep
      else if k ≤ rem then .tok .uOne false
      else if k ≤ P then .sym .pad
      else .sym .idxEnd := by
  cases k with
  | zero => simp
  | succ k' =>
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.append_assoc,
      Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < rem
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show k' + 1 ≤ rem by omega]
    · rw [List.getElem_append_right (by simp; omega)]
      by_cases h2 : k' < P
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show ¬ (k' + 1 ≤ rem) by omega, show k' + 1 ≤ P by omega]
      · have hkP : k' = P := by simp at hk; omega
        simp only [hkP]
        rw [List.getElem_append_right (by simp)]
        simp [show ¬ (P + 1 ≤ rem) by omega, show ¬ (P + 1 ≤ P) by omega]

theorem piIdxList_getElem (cur k : ℕ)
    (hk : k < ([MCAlpha.sym .idxStart] ++ List.replicate cur (MCAlpha.tok .uOne false) ++
      [MCAlpha.sym .qEnd]).length) :
    ([MCAlpha.sym .idxStart] ++ List.replicate cur (MCAlpha.tok .uOne false) ++
      [MCAlpha.sym .qEnd])[k]'hk =
      if k = 0 then .sym .idxStart
      else if k ≤ cur then .tok .uOne false
      else .sym .qEnd := by
  cases k with
  | zero => simp
  | succ k' =>
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
      Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < cur
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show k' + 1 ≤ cur by omega]
    · have hkC : k' = cur := by simp at hk; omega
      subst hkC
      rw [List.getElem_append_right (by simp)]
      simp

private theorem piRemTape_idxSep (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (P rem : ℕ) :
    piRemTape A hdrEndPos P rem (hdrEndPos + 1) = .sym .idxSep := by
  have hm := tapePatch_apply_of_mem A (hdrEndPos + 1)
    ([MCAlpha.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
      List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd]) (k := 0) (by simp)
  simpa [piRemTape] using hm

/-- Decrement `rem` by `1` in `piRemTape A hdrEndPos P rem` (starting at `hdrEndPos + 1`,
`.idxSep`). On `rem > 0`, replaces the last `.uOne` with `.pad` and returns to `.idxSep`; on
`rem = 0`, writes `.flagErr` at `.idxSep`. -/
def subRemOne : SymProg MCAlpha :=
  (SymProg.scanR (fun g => symEq (.sym .pad) g || symEq (.sym .idxEnd) g)).seq <|
  (SymProg.move .right).seq <|
  SymProg.ite (symEq (.tok .uOne false))
    ((SymProg.write (.sym .pad) .right).seq (SymProg.scanL (symEq (.sym .idxSep))))
    (SymProg.write (.sym .flagErr) .stay)

/-- Subtract `m` from `rem` using `domStart, uOne^m, vocabStart` at `wSepPos + 1`, starting and
ending at `wSepPos` (or halting on `.flagErr` if `rem < m`). -/
def subRemByDom : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false))
    ((SymProg.write (.sym .varMark) .left).seq <|
     (SymProg.scanR (symEq (.sym .idxSep))).seq <|
     subRemOne.seq <|
     SymProg.ite (symEq (.sym .flagErr))
       SymProg.nop
       ((SymProg.scanL (symEq (.sym .varMark))).seq <|
        SymProg.write (.tok .uOne false) .left))).seq <|
  SymProg.ite (symEq (.sym .flagErr))
    SymProg.nop
    (SymProg.scanL (symEq (.sym .wSep)))

/-- Subtract `cur` from `rem` using `idxStart, uOne^cur, qEnd` starting and ending at `idxStart`
(or halting on `.flagErr` if `rem < cur`). -/
def subRemByIdx : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false))
    ((SymProg.write (.sym .argMark) .right).seq <|
     (SymProg.scanL (symEq (.sym .idxSep))).seq <|
     subRemOne.seq <|
     SymProg.ite (symEq (.sym .flagErr))
       SymProg.nop
       ((SymProg.scanR (symEq (.sym .argMark))).seq <|
        SymProg.write (.tok .uOne false) .left))).seq <|
  SymProg.ite (symEq (.sym .flagErr))
    SymProg.nop
    (SymProg.scanL (symEq (.sym .idxStart)))

/-- Check `rem = 0` on `piRemTape A hdrEndPos P rem` starting at `wSepPos`: if `rem = 0`, erases
`[hdrEndPos + 1 .. hdrEndPos + P + 2]` back to `blank` and returns to `wSepPos`; if `rem > 0`,
writes `.flagErr`. -/
def erasePiWork : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .idxSep))).seq <|
  (SymProg.move .left).seq <|
  SymProg.ite (symEq (.tok .uOne false))
    (SymProg.write (.sym .flagErr) .stay)
    ((SymProg.scanR (symEq (.sym .idxEnd))).seq <|
     (symEraseL (symEq (.sym .hdrEnd))).seq <|
     SymProg.scanL (symEq (.sym .wSep)))

/-! ### Part 3: Verification of `subRemOne`, `subRemByDom`, `subRemByIdx`, `erasePiWork` -/

theorem runs_subRemOne {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {P rem : ℕ} (hrem : rem ≤ P) :
    let lo := hdrEndPos + 1
    let hi := hdrEndPos + (P : ℤ) + 2
    if 0 < rem then
      subRemOne.Runs (piRemTape A hdrEndPos P rem) lo
        (piRemTape A hdrEndPos P (rem - 1)) lo lo hi (2 * rem + 5)
    else
      subRemOne.Runs (piRemTape A hdrEndPos P rem) lo
        (Function.update (piRemTape A hdrEndPos P rem) lo (.sym .flagErr)) lo lo hi 5 := by
  set lo := hdrEndPos + 1
  set hi := hdrEndPos + (P : ℤ) + 2
  set l0 : List MCAlpha := [.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
    List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd]
  have hl0 : l0.length = P + 2 := by simp [l0]; omega
  have hget0 (k : ℕ) (hk : k < P + 2) :
      piRemTape A hdrEndPos P rem (lo + (k : ℤ)) = l0[k]'(by omega) := by
    dsimp only [piRemTape, lo, l0]
    exact tapePatch_apply_of_mem A (hdrEndPos + 1) l0 (by omega)
  have hsc : (SymProg.scanR (fun g => symEq (.sym .pad) g || symEq (.sym .idxEnd) g)).Runs
      (piRemTape A hdrEndPos P rem) lo (piRemTape A hdrEndPos P rem)
      (lo + ((rem + 1 : ℕ) : ℤ)) lo hi (rem + 2) := by
    have hr := SymProg.runs_scanR (fun g => symEq (.sym .pad) g || symEq (.sym .idxEnd) g)
      (piRemTape A hdrEndPos P rem) lo (rem + 1)
      (fun k hk => by
        rw [hget0 k (by omega)]; simp only [l0, piRemList_getElem P rem k hrem]
        split_ifs <;> first | omega | simp)
      (by
        rw [hget0 (rem + 1) (by omega)]; simp only [l0, piRemList_getElem P rem (rem + 1) hrem]
        split_ifs <;> first | contradiction | omega | simp)
    exact hr.mono_band (by omega) (by omega)
  have hm : (SymProg.move .right).Runs (piRemTape A hdrEndPos P rem) (lo + ((rem + 1 : ℕ) : ℤ))
      (piRemTape A hdrEndPos P rem) (lo + (rem : ℤ)) lo hi 1 := by
    have hr := SymProg.runs_move .right (piRemTape A hdrEndPos P rem) (lo + ((rem + 1 : ℕ) : ℤ))
    simp only [KTMShift.delta_right,
      show lo + ((rem + 1 : ℕ) : ℤ) + -1 = lo + (rem : ℤ) by omega] at hr
    exact hr.mono_band (by omega) (by omega)
  split_ifs with hpos
  · have hcellU : piRemTape A hdrEndPos P rem (lo + (rem : ℤ)) = .tok .uOne false := by
      rw [hget0 rem (by omega)]; simp only [l0, piRemList_getElem P rem rem hrem]
      split_ifs <;> first | omega | rfl
    have hUpd : Function.update (piRemTape A hdrEndPos P rem) (lo + (rem : ℤ)) (.sym .pad) =
        piRemTape A hdrEndPos P (rem - 1) := by
      funext i; dsimp only [piRemTape]
      set l1 : List MCAlpha := [.sym .idxSep] ++ List.replicate (rem - 1) (.tok .uOne false) ++
        List.replicate (P - (rem - 1)) (.sym .pad) ++ [.sym .idxEnd]
      have hl1 : l1.length = P + 2 := by simp [l1]; omega
      by_cases he : i = lo + (rem : ℤ)
      · subst he; rw [Function.update_self]
        rw [show lo + (rem : ℤ) = (hdrEndPos + 1) + (rem : ℤ) by rfl,
          tapePatch_apply_of_mem _ _ l1 (by omega)]
        simp only [l1, piRemList_getElem P (rem - 1) rem (by omega)]
        split_ifs <;> first | omega | rfl
      · rw [Function.update_of_ne he]
        by_cases hlt : i < hdrEndPos + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hge : hdrEndPos + 1 + ((P + 2 : ℕ) : ℤ) ≤ i
          · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
              tapePatch_apply_of_ge _ _ _ (by simp [hl1]; omega)]
          · set k := (i - (hdrEndPos + 1)).toNat
            have hik : i = (hdrEndPos + 1) + (k : ℤ) := by omega
            have hneK : k ≠ rem := by intro hc; apply he; simp [lo, hik, hc]
            rw [hik, tapePatch_apply_of_mem _ _ l0 (by omega),
              tapePatch_apply_of_mem _ _ l1 (by omega)]
            simp only [l0, l1, piRemList_getElem P rem k hrem,
              piRemList_getElem P (rem - 1) k (by omega)]
            split_ifs <;> first | omega | rfl
    have hw : (SymProg.write (.sym .pad) .right).Runs (piRemTape A hdrEndPos P rem)
        (lo + (rem : ℤ)) (piRemTape A hdrEndPos P (rem - 1)) (lo + ((rem - 1 : ℕ) : ℤ))
        lo hi 1 := by
      have hr := SymProg.runs_write (.sym .pad) .right (piRemTape A hdrEndPos P rem)
        (lo + (rem : ℤ))
      simp only [KTMShift.delta_right, hUpd,
        show lo + (rem : ℤ) + -1 = lo + ((rem - 1 : ℕ) : ℤ) by omega] at hr
      exact hr.mono_band (by omega) (by omega)
    have hscL : (SymProg.scanL (symEq (.sym .idxSep))).Runs (piRemTape A hdrEndPos P (rem - 1))
        (lo + ((rem - 1 : ℕ) : ℤ)) (piRemTape A hdrEndPos P (rem - 1)) lo lo hi rem := by
      have hget1 (k : ℕ) (hk : k < P + 2) :
          piRemTape A hdrEndPos P (rem - 1) (lo + (k : ℤ)) =
          ([.sym .idxSep] ++ List.replicate (rem - 1) (.tok .uOne false) ++
            List.replicate (P - (rem - 1)) (.sym .pad) ++ [.sym .idxEnd])[k]'(by simp; omega) :=
        tapePatch_apply_of_mem A (hdrEndPos + 1) _ (by simp; omega)
      have hr := SymProg.runs_scanL (symEq (.sym .idxSep)) (piRemTape A hdrEndPos P (rem - 1))
        (lo + ((rem - 1 : ℕ) : ℤ)) (rem - 1)
        (fun k hk => by
          rw [show lo + ((rem - 1 : ℕ) : ℤ) - (k : ℤ) = lo + ((rem - 1 - k : ℕ) : ℤ) by omega,
            hget1 (rem - 1 - k) (by omega), piRemList_getElem P (rem - 1) (rem - 1 - k) (by omega)]
          split_ifs <;> first | omega | simp)
        (by
          rw [show lo + ((rem - 1 : ℕ) : ℤ) - ((rem - 1 : ℕ) : ℤ) = lo + ((0 : ℕ) : ℤ) by omega,
            hget1 0 (by omega)]; simp)
      rw [show lo + ((rem - 1 : ℕ) : ℤ) - ((rem - 1 : ℕ) : ℤ) = lo by omega,
        show rem - 1 + 1 = rem by omega] at hr
      exact hr.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
      (SymProg.write (.sym .flagErr) .stay) (by rw [hcellU]; simp) (hw.seq hscL)
    have hcomb := hsc.seq (hm.seq (hI.mono_band (by omega) (by omega)))
    have ht : rem + 2 + (1 + (1 + rem + 1)) = 2 * rem + 5 := by omega
    rwa [ht] at hcomb
  · have hrem0 : rem = 0 := by omega
    subst hrem0
    simp only [Nat.cast_zero, add_zero] at hm ⊢
    have hcellS : piRemTape A hdrEndPos P 0 lo = .sym .idxSep := piRemTape_idxSep A hdrEndPos P 0
    have hw := SymProg.runs_write (.sym .flagErr) .stay (piRemTape A hdrEndPos P 0) lo
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hI := SymProg.runs_ite_false (symEq (.tok .uOne false))
      ((SymProg.write (.sym .pad) .right).seq (SymProg.scanL (symEq (.sym .idxSep)))) _
      (by rw [hcellS]; simp) hw
    have hcomb := hsc.seq (hm.seq (hI.mono_band (by omega) (by omega)))
    simpa [subRemOne] using hcomb

theorem runs_subRemByDom {A : ℤ → MCAlpha} {wSepPos hdrEndPos : ℤ} {m P rem : ℕ}
    (hrem : rem ≤ P) (hord : wSepPos + 1 + (m : ℤ) + 1 < hdrEndPos)
    (hwSep : A wSepPos = .sym .wSep)
    (hmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hafterM : A (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hclean : ∀ i : ℤ, wSepPos < i → i ≤ hdrEndPos →
      A i ≠ .sym .wSep ∧ A i ≠ .sym .idxSep ∧ A i ≠ .sym .varMark ∧ A i ≠ .sym .flagErr) :
    let hi := hdrEndPos + (P : ℤ) + 2
    let D := (hdrEndPos - wSepPos).toNat
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ (min m rem + 2) * (2 * D + 2 * P + 16) ∧
      subRemByDom.Runs (piRemTape A hdrEndPos P rem) wSepPos AFin hFin wSepPos hi t ∧
      ((m ≤ rem ∧ AFin = piRemTape A hdrEndPos P (rem - m) ∧ hFin = wSepPos) ∨
       (rem < m ∧ wSepPos ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr)) := by
  dsimp only
  set hi := hdrEndPos + (P : ℤ) + 2
  set D := (hdrEndPos - wSepPos).toNat
  have hm1 : (SymProg.move .left).Runs (piRemTape A hdrEndPos P rem) wSepPos
      (piRemTape A hdrEndPos P rem) (wSepPos + 1) wSepPos hi 1 := by
    have hr := SymProg.runs_move .left (piRemTape A hdrEndPos P rem) wSepPos
    simp only [KTMShift.delta_left] at hr; exact hr.mono_band (by omega) (by omega)
  have hm2 : (SymProg.move .left).Runs (piRemTape A hdrEndPos P rem) (wSepPos + 1)
      (piRemTape A hdrEndPos P rem) (wSepPos + 2) wSepPos hi 1 := by
    have hr := SymProg.runs_move .left (piRemTape A hdrEndPos P rem) (wSepPos + 1)
    simp only [KTMShift.delta_left, show wSepPos + 1 + 1 = wSepPos + 2 by omega] at hr
    exact hr.mono_band (by omega) (by omega)
  have hLoop : ∀ (k : ℕ) (hk : k ≤ m) (r : ℕ) (hr : r ≤ P),
      let j := m - k
      ∃ (AL : ℤ → MCAlpha) (hL : ℤ) (tL : ℕ),
        tL ≤ (min k r + 1) * (2 * D + 2 * P + 16) ∧
        (SymProg.loop (symEq (.tok .uOne false))
          ((SymProg.write (.sym .varMark) .left).seq <|
           (SymProg.scanR (symEq (.sym .idxSep))).seq <|
           subRemOne.seq <|
           SymProg.ite (symEq (.sym .flagErr)) SymProg.nop
             ((SymProg.scanL (symEq (.sym .varMark))).seq <|
              SymProg.write (.tok .uOne false) .left))).Runs
          (piRemTape A hdrEndPos P r) (wSepPos + 2 + (j : ℤ)) AL hL wSepPos hi tL ∧
        ((k ≤ r ∧ AL = piRemTape A hdrEndPos P (r - k) ∧ hL = wSepPos + 2 + (m : ℤ)) ∨
         (r < k ∧ wSepPos ≤ hL ∧ hL ≤ hi ∧ AL hL = .sym .flagErr)) := by
    intro k
    induction k with
    | zero =>
      intro _ r hr
      simp only [Nat.sub_zero, Nat.zero_le, true_and, Nat.zero_min]
      have hcell : piRemTape A hdrEndPos P r (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false := by
        dsimp only [piRemTape]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]; exact hafterM
      refine ⟨piRemTape A hdrEndPos P r, wSepPos + 2 + (m : ℤ), 1, by omega, ?_,
        Or.inl ⟨rfl, rfl⟩⟩
      exact (SymProg.runs_loop_stop (symEq (.tok .uOne false)) _ _ _
        (symEq_of_ne hcell)).mono_band (by omega) (by omega)
    | succ k ih =>
      intro hk r hr
      set j := m - (k + 1)
      have hj_lt : j < m := by omega
      have hcellU : piRemTape A hdrEndPos P r (wSepPos + 2 + (j : ℤ)) = .tok .uOne false := by
        dsimp only [piRemTape]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]; exact hmU j hj_lt
      set pU := wSepPos + 2 + (j : ℤ)
      set Am := Function.update A pU (.sym .varMark)
      have hUpd1 : Function.update (piRemTape A hdrEndPos P r) pU (.sym .varMark) =
          piRemTape Am hdrEndPos P r := by
        funext i; dsimp only [piRemTape, Am]
        by_cases h1 : i = pU
        · subst h1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by simp [pU]; omega),
            Function.update_self]
        · rw [Function.update_of_ne h1]
          by_cases hlt : i < hdrEndPos + 1
          · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
              Function.update_of_ne h1]
          · set l : List MCAlpha := [.sym .idxSep] ++ List.replicate r (.tok .uOne false) ++
              List.replicate (P - r) (.sym .pad) ++ [.sym .idxEnd]
            by_cases hltR : i < hdrEndPos + 1 + (l.length : ℤ)
            · set u := (i - (hdrEndPos + 1)).toNat
              rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
            · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
                Function.update_of_ne h1]
      have hs1 : (SymProg.write (.sym .varMark) .left).Runs (piRemTape A hdrEndPos P r) pU
          (piRemTape Am hdrEndPos P r) (pU + 1) wSepPos hi 1 := by
        have hw := SymProg.runs_write (.sym .varMark) .left (piRemTape A hdrEndPos P r) pU
        simp only [KTMShift.delta_left, hUpd1] at hw; exact hw.mono_band (by omega) (by omega)
      set dR := (hdrEndPos + 1 - (pU + 1)).toNat
      have hdR : pU + 1 + (dR : ℤ) = hdrEndPos + 1 := by omega
      have hs2 : (SymProg.scanR (symEq (.sym .idxSep))).Runs (piRemTape Am hdrEndPos P r) (pU + 1)
          (piRemTape Am hdrEndPos P r) (hdrEndPos + 1) wSepPos hi (dR + 1) := by
        have hsc := SymProg.runs_scanR (symEq (.sym .idxSep)) (piRemTape Am hdrEndPos P r)
          (pU + 1) dR
          (fun q hq => by
            dsimp only [piRemTape, Am]
            rw [tapePatch_apply_of_lt _ _ _ (by omega), Function.update_of_ne (by omega)]
            exact symEq_of_ne (hclean _ (by omega) (by omega)).2.1)
          (by rw [hdR, piRemTape_idxSep]; simp)
        rw [hdR] at hsc; exact hsc.mono_band (by omega) (by omega)
      have hs3 := runs_subRemOne (A := Am) (hdrEndPos := hdrEndPos) hr
      by_cases hrPos : 0 < r
      · simp only [hrPos] at hs3
        have hcellNotErr : piRemTape Am hdrEndPos P (r - 1) (hdrEndPos + 1) ≠ .sym .flagErr := by
          rw [piRemTape_idxSep]; simp
        set dL := (hdrEndPos + 1 - pU).toNat
        have hdL : hdrEndPos + 1 - (dL : ℤ) = pU := by omega
        have hs4a : (SymProg.scanL (symEq (.sym .varMark))).Runs (piRemTape Am hdrEndPos P (r - 1))
            (hdrEndPos + 1) (piRemTape Am hdrEndPos P (r - 1)) pU wSepPos hi (dL + 1) := by
          have hsc := SymProg.runs_scanL (symEq (.sym .varMark))
            (piRemTape Am hdrEndPos P (r - 1)) (hdrEndPos + 1) dL
            (fun q hq => by
              cases q with
              | zero =>
                simp only [Nat.cast_zero, sub_zero, piRemTape_idxSep]; simp
              | succ q' =>
                dsimp only [piRemTape, Am]
                rw [tapePatch_apply_of_lt _ _ _ (by omega), Function.update_of_ne (by omega)]
                exact symEq_of_ne (hclean _ (by omega) (by omega)).2.2.1)
            (by rw [hdL]; dsimp only [piRemTape, Am]
                rw [tapePatch_apply_of_lt _ _ _ (by omega), Function.update_self]; simp)
          rw [hdL] at hsc; exact hsc.mono_band (by omega) (by omega)
        have hRestU : Function.update (piRemTape Am hdrEndPos P (r - 1)) pU (.tok .uOne false) =
            piRemTape A hdrEndPos P (r - 1) := by
          funext i; dsimp only [piRemTape, Am]
          by_cases h1 : i = pU
          · subst h1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by simp [pU]; omega),
              hmU j hj_lt]
          · rw [Function.update_of_ne h1]
            by_cases hlt : i < hdrEndPos + 1
            · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
                Function.update_of_ne h1]
            · set l : List MCAlpha := [.sym .idxSep] ++
                List.replicate (r - 1) (.tok .uOne false) ++
                List.replicate (P - (r - 1)) (.sym .pad) ++ [.sym .idxEnd]
              by_cases hltR : i < hdrEndPos + 1 + (l.length : ℤ)
              · set u := (i - (hdrEndPos + 1)).toNat
                rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
              · rw [tapePatch_apply_of_ge _ _ _ (by omega),
                  tapePatch_apply_of_ge _ _ _ (by omega), Function.update_of_ne h1]
        have hs4b : (SymProg.write (.tok .uOne false) .left).Runs
            (piRemTape Am hdrEndPos P (r - 1)) pU (piRemTape A hdrEndPos P (r - 1))
            (wSepPos + 2 + ((j + 1 : ℕ) : ℤ)) wSepPos hi 1 := by
          have hw := SymProg.runs_write (.tok .uOne false) .left
            (piRemTape Am hdrEndPos P (r - 1)) pU
          simp only [KTMShift.delta_left, hRestU,
            show pU + 1 = wSepPos + 2 + ((j + 1 : ℕ) : ℤ) by simp [pU]; omega] at hw
          exact hw.mono_band (by omega) (by omega)
        have hI := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
          (symEq_of_ne hcellNotErr) (hs4a.seq hs4b)
        have hbody := hs1.seq (hs2.seq ((hs3.mono_band (by omega) (by omega)).seq
          (hI.mono_band (by omega) (by omega))))
        obtain ⟨AL, hL, tR, htR, hRest, hres⟩ := ih (by omega) (r - 1) (by omega)
        rw [show m - k = j + 1 by omega] at hRest
        have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
          (by rw [hcellU]; simp) hbody hRest
        have hdR_le : dR ≤ D := by omega
        have hdL_le : dL ≤ D := by omega
        have hminEq : min (k + 1) r = min k (r - 1) + 1 := by omega
        have hmul : (min k (r - 1) + 1 + 1) * (2 * D + 2 * P + 16) =
            (min k (r - 1) + 1) * (2 * D + 2 * P + 16) + (2 * D + 2 * P + 16) := by ring
        refine ⟨AL, hL, _, by rw [hminEq]; omega, hcomb.mono_band (by omega) (by omega), ?_⟩
        rcases hres with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨by omega, by simpa [show r - 1 - k = r - (k + 1) by omega] using h2, h3⟩
        · exact Or.inr ⟨by omega, h2, h3, h4⟩
      · simp only [hrPos] at hs3
        set AErr := Function.update (piRemTape Am hdrEndPos P r) (hdrEndPos + 1) (.sym .flagErr)
        have hI := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop
          ((SymProg.scanL (symEq (.sym .varMark))).seq (SymProg.write (.tok .uOne false) .left))
          (by dsimp only [AErr]; rw [Function.update_self]; simp) (SymProg.runs_nop AErr _)
        have hbody := hs1.seq (hs2.seq ((hs3.mono_band (by omega) (by omega)).seq
          (hI.mono_band (by omega) (by omega))))
        have hstop := (SymProg.runs_loop_stop (symEq (.tok .uOne false))
          ((SymProg.write (.sym .varMark) .left).seq <|
           (SymProg.scanR (symEq (.sym .idxSep))).seq <|
           subRemOne.seq <|
           SymProg.ite (symEq (.sym .flagErr)) SymProg.nop
             ((SymProg.scanL (symEq (.sym .varMark))).seq <|
              SymProg.write (.tok .uOne false) .left))
          AErr (hdrEndPos + 1)
          (by dsimp only [AErr]; rw [Function.update_self]; simp)).mono_band
          (lo' := wSepPos) (hi' := hi) (by omega) (by omega)
        have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
          (by rw [hcellU]; simp) hbody hstop
        have hdR_le : dR ≤ D := by omega
        have h1 : 1 ≤ min (k + 1) r + 1 := by omega
        have := Nat.le_mul_of_pos_left (2 * D + 2 * P + 16) h1
        exact ⟨AErr, hdrEndPos + 1, _, by omega, hcomb.mono_band (by omega) (by omega),
          Or.inr ⟨by omega, by omega, by omega, Function.update_self _ _ _⟩⟩
  obtain ⟨AL, hL, tL, htL, hrunL, hresL⟩ := hLoop m (le_refl m) rem hrem
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hrunL
  rcases hresL with ⟨hmLe, rfl, rfl⟩ | ⟨hremLt, hloE, hhiE, herrE⟩
  · have hcellNotErr : piRemTape A hdrEndPos P (rem - m) (wSepPos + 2 + (m : ℤ)) ≠
        .sym .flagErr := by
      dsimp only [piRemTape]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
      exact (hclean _ (by omega) (by omega)).2.2.2
    have hscW : (SymProg.scanL (symEq (.sym .wSep))).Runs (piRemTape A hdrEndPos P (rem - m))
        (wSepPos + 2 + (m : ℤ)) (piRemTape A hdrEndPos P (rem - m)) wSepPos wSepPos hi (m + 3) := by
      have hr := SymProg.runs_scanL (symEq (.sym .wSep)) (piRemTape A hdrEndPos P (rem - m))
        (wSepPos + 2 + (m : ℤ)) (m + 2)
        (fun k hk => by
          dsimp only [piRemTape]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
          exact symEq_of_ne (hclean _ (by omega) (by omega)).1)
        (by rw [show wSepPos + 2 + (m : ℤ) - ((m + 2 : ℕ) : ℤ) = wSepPos by omega]
            dsimp only [piRemTape]; rw [tapePatch_apply_of_lt _ _ _ (by omega), hwSep]; simp)
      rw [show wSepPos + 2 + (m : ℤ) - ((m + 2 : ℕ) : ℤ) = wSepPos by omega] at hr
      exact hr.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
      (symEq_of_ne hcellNotErr) hscW
    have hmLeD : m + 2 ≤ D := by omega
    have hexp : (min m rem + 2) * (2 * D + 2 * P + 16) =
        (min m rem + 1) * (2 * D + 2 * P + 16) + (2 * D + 2 * P + 16) := by ring
    exact ⟨piRemTape A hdrEndPos P (rem - m), wSepPos, _, by omega,
      hm1.seq (hm2.seq (hrunL.seq (hI.mono_band (by omega) (by omega)))),
      Or.inl ⟨hmLe, rfl, rfl⟩⟩
  · have hI := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop
      (SymProg.scanL (symEq (.sym .wSep))) (by rw [herrE]; simp) (SymProg.runs_nop AL hL)
    have hexp : (min m rem + 2) * (2 * D + 2 * P + 16) =
        (min m rem + 1) * (2 * D + 2 * P + 16) + (2 * D + 2 * P + 16) := by ring
    exact ⟨AL, hL, _, by omega,
      hm1.seq (hm2.seq (hrunL.seq (hI.mono_band (by omega) (by omega)))),
      Or.inr ⟨hremLt, hloE, hhiE, herrE⟩⟩

theorem runs_subRemByIdx {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {P rem cur : ℕ}
    (hrem : rem ≤ P) (hcur : cur ≤ P) :
    let lo := hdrEndPos + 1
    let idxPos := hdrEndPos + (P : ℤ) + 3
    let hi := idxPos + (cur : ℤ) + 1
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ (min cur rem + 2) * (6 * P + 24) ∧
      subRemByIdx.Runs (piIdxTape A hdrEndPos P rem cur) idxPos AFin hFin lo hi t ∧
      ((cur ≤ rem ∧ AFin = piIdxTape A hdrEndPos P (rem - cur) cur ∧ hFin = idxPos) ∨
       (rem < cur ∧ lo ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr)) := by
  dsimp only
  set lo := hdrEndPos + 1
  set idxPos := hdrEndPos + (P : ℤ) + 3
  set hi := idxPos + (cur : ℤ) + 1
  have hpiIdx_rem (r : ℕ) (i : ℤ) (hi1 : lo ≤ i) (hi2 : i ≤ hdrEndPos + (P : ℤ) + 2) :
      piIdxTape A hdrEndPos P r cur i = piRemTape A hdrEndPos P r i :=
    tapePatch_apply_of_lt _ _ _ (by omega)
  have hpiIdx_get (r : ℕ) (k : ℕ) (hk : k < cur + 2) :
      piIdxTape A hdrEndPos P r cur (idxPos + (k : ℤ)) =
        ([.sym .idxStart] ++ List.replicate cur (.tok .uOne false) ++ [.sym .qEnd])[k]'(by
          simp; omega) :=
    tapePatch_apply_of_mem _ idxPos _ (by simp; omega)
  have hm0 : (SymProg.move .left).Runs (piIdxTape A hdrEndPos P rem cur) idxPos
      (piIdxTape A hdrEndPos P rem cur) (idxPos + 1) lo hi 1 := by
    have hr := SymProg.runs_move .left (piIdxTape A hdrEndPos P rem cur) idxPos
    simp only [KTMShift.delta_left] at hr; exact hr.mono_band (by omega) (by omega)
  have hLoop : ∀ (k : ℕ) (hk : k ≤ cur) (r : ℕ) (hr : r ≤ P),
      let j := cur - k
      ∃ (AL : ℤ → MCAlpha) (hL : ℤ) (tL : ℕ),
        tL ≤ (min k r + 1) * (6 * P + 24) ∧
        (SymProg.loop (symEq (.tok .uOne false))
          ((SymProg.write (.sym .argMark) .right).seq <|
           (SymProg.scanL (symEq (.sym .idxSep))).seq <|
           subRemOne.seq <|
           SymProg.ite (symEq (.sym .flagErr)) SymProg.nop
             ((SymProg.scanR (symEq (.sym .argMark))).seq <|
              SymProg.write (.tok .uOne false) .left))).Runs
          (piIdxTape A hdrEndPos P r cur) (idxPos + 1 + (j : ℤ)) AL hL lo hi tL ∧
        ((k ≤ r ∧ AL = piIdxTape A hdrEndPos P (r - k) cur ∧ hL = idxPos + 1 + (cur : ℤ)) ∨
         (r < k ∧ lo ≤ hL ∧ hL ≤ hi ∧ AL hL = .sym .flagErr)) := by
    intro k
    induction k with
    | zero =>
      intro _ r hr
      simp only [Nat.sub_zero, Nat.zero_le, true_and, Nat.zero_min]
      have hcell : piIdxTape A hdrEndPos P r cur (idxPos + 1 + (cur : ℤ)) = .sym .qEnd := by
        rw [show idxPos + 1 + (cur : ℤ) = idxPos + ((cur + 1 : ℕ) : ℤ) by omega,
          hpiIdx_get r (cur + 1) (by omega), piIdxList_getElem cur (cur + 1)]
        split_ifs <;> first | contradiction | omega | rfl
      refine ⟨piIdxTape A hdrEndPos P r cur, idxPos + 1 + (cur : ℤ), 1, by omega, ?_,
        Or.inl ⟨rfl, rfl⟩⟩
      exact (SymProg.runs_loop_stop (symEq (.tok .uOne false)) _ _ _
        (by rw [hcell]; simp)).mono_band (by omega) (by omega)
    | succ k ih =>
      intro hk r hr
      set j := cur - (k + 1)
      have hj_lt : j < cur := by omega
      set pU := idxPos + 1 + (j : ℤ)
      have hcellU : piIdxTape A hdrEndPos P r cur pU = .tok .uOne false := by
        rw [show pU = idxPos + ((j + 1 : ℕ) : ℤ) by simp [pU]; omega,
          hpiIdx_get r (j + 1) (by omega), piIdxList_getElem cur (j + 1)]
        split_ifs <;> first | omega | rfl
      set B1 := Function.update (piIdxTape A hdrEndPos P r cur) pU (.sym .argMark)
      have hs1 : (SymProg.write (.sym .argMark) .right).Runs (piIdxTape A hdrEndPos P r cur) pU
          B1 (pU - 1) lo hi 1 := by
        have hw := SymProg.runs_write (.sym .argMark) .right (piIdxTape A hdrEndPos P r cur) pU
        simp only [KTMShift.delta_right, show pU + -1 = pU - 1 by omega] at hw
        exact hw.mono_band (by omega) (by omega)
      set dL := (pU - 1 - lo).toNat
      have hdL : pU - 1 - (dL : ℤ) = lo := by omega
      have hs2 : (SymProg.scanL (symEq (.sym .idxSep))).Runs B1 (pU - 1) B1 lo lo hi (dL + 1) := by
        have hsc := SymProg.runs_scanL (symEq (.sym .idxSep)) B1 (pU - 1) dL
          (fun q hq => by
            set i := pU - 1 - (q : ℤ)
            dsimp only [B1]; rw [Function.update_of_ne (by omega)]
            by_cases hltI : i < idxPos
            · rw [hpiIdx_rem r i (by omega) (by simp [idxPos] at hltI; omega)]
              set u := (i - lo).toNat
              have hu : i = lo + (u : ℤ) := by omega
              have huPos : 0 < u := by omega
              dsimp only [piRemTape]
              rw [show i = hdrEndPos + 1 + (u : ℤ) by simp [lo] at hu; omega,
                tapePatch_apply_of_mem _ _ _ (by simp; omega), piRemList_getElem P r u hr]
              split_ifs <;> first | omega | simp
            · set u := (i - idxPos).toNat
              rw [show i = idxPos + (u : ℤ) by omega, hpiIdx_get r u (by omega),
                piIdxList_getElem cur u]
              split_ifs <;> first | omega | simp)
          (by rw [hdL]; dsimp only [B1]
              rw [Function.update_of_ne (by omega), hpiIdx_rem r lo (le_refl _) (by omega),
                piRemTape_idxSep]; simp)
        rw [hdL] at hsc; exact hsc.mono_band (by omega) (by omega)
      have hs3Raw := runs_subRemOne (A := A) (hdrEndPos := hdrEndPos) hr
      have hag1 : ∀ i : ℤ, lo ≤ i → i ≤ hdrEndPos + (P : ℤ) + 2 →
          B1 i = piRemTape A hdrEndPos P r i := fun i h1 h2 => by
        dsimp only [B1]; rw [Function.update_of_ne (by omega)]; exact hpiIdx_rem r i h1 h2
      by_cases hrPos : 0 < r
      · simp only [hrPos] at hs3Raw
        have hs3Tr := hs3Raw.congr_tape hag1
        set B2 := Function.update (piIdxTape A hdrEndPos P (r - 1) cur) pU (.sym .argMark)
        have hB2eq : (fun i => if lo ≤ i ∧ i ≤ hdrEndPos + (P : ℤ) + 2 then
            piRemTape A hdrEndPos P (r - 1) i else B1 i) = B2 := by
          funext i; dsimp only [B1, B2]
          split_ifs with hband
          · rw [Function.update_of_ne (by omega), hpiIdx_rem (r - 1) i hband.1 hband.2]
          · by_cases hp : i = pU
            · subst hp; rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hp, Function.update_of_ne hp]
              dsimp only [piIdxTape]
              by_cases hlt : i < idxPos
              · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
                dsimp only [piRemTape]
                rw [tapePatch_apply_of_lt _ _ _ (by simp [lo, idxPos] at hband hlt ⊢; omega),
                  tapePatch_apply_of_lt _ _ _ (by simp [lo, idxPos] at hband hlt ⊢; omega)]
              · set l : List MCAlpha :=
                  [.sym .idxStart] ++ List.replicate cur (.tok .uOne false) ++ [.sym .qEnd]
                by_cases hltR : i < idxPos + (l.length : ℤ)
                · set u := (i - idxPos).toNat
                  rw [show i = idxPos + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _ (by omega),
                    tapePatch_apply_of_mem _ _ _ (by omega)]
                · rw [tapePatch_apply_of_ge _ _ _ (by omega),
                    tapePatch_apply_of_ge _ _ _ (by omega)]
                  dsimp only [piRemTape]
                  rw [tapePatch_apply_of_ge _ _ _ (by simp [idxPos] at hlt ⊢; omega),
                    tapePatch_apply_of_ge _ _ _ (by simp [idxPos] at hlt ⊢; omega)]
        rw [hB2eq] at hs3Tr
        have hcellNotErr : B2 lo ≠ .sym .flagErr := by
          dsimp only [B2]
          rw [Function.update_of_ne (by omega), hpiIdx_rem _ lo (le_refl _) (by omega),
            piRemTape_idxSep]; simp
        set dR := (pU - lo).toNat
        have hdR : lo + (dR : ℤ) = pU := by omega
        have hs4a : (SymProg.scanR (symEq (.sym .argMark))).Runs B2 lo B2 pU lo hi (dR + 1) := by
          have hsc := SymProg.runs_scanR (symEq (.sym .argMark)) B2 lo dR
            (fun q hq => by
              set i := lo + (q : ℤ)
              dsimp only [B2]; rw [Function.update_of_ne (by omega)]
              by_cases hltI : i < idxPos
              · rw [hpiIdx_rem _ i (by omega) (by simp [idxPos] at hltI; omega)]
                dsimp only [piRemTape]
                rw [show i = hdrEndPos + 1 + (q : ℤ) by simp [i, lo],
                  tapePatch_apply_of_mem _ _ _ (by simp; omega),
                  piRemList_getElem P (r - 1) q (by omega)]
                split_ifs <;> simp
              · set u := (i - idxPos).toNat
                rw [show i = idxPos + (u : ℤ) by omega, hpiIdx_get (r - 1) u (by omega),
                  piIdxList_getElem cur u]
                split_ifs <;> simp)
            (by rw [hdR]; dsimp only [B2]; rw [Function.update_self]; simp)
          rw [hdR] at hsc; exact hsc.mono_band (by omega) (by omega)
        have hRestU : Function.update B2 pU (.tok .uOne false) =
            piIdxTape A hdrEndPos P (r - 1) cur := by
          funext i; dsimp only [B2]
          by_cases h1 : i = pU
          · subst h1; rw [Function.update_self,
              show pU = idxPos + ((j + 1 : ℕ) : ℤ) by simp [pU]; omega,
              hpiIdx_get (r - 1) (j + 1) (by omega), piIdxList_getElem cur (j + 1)]
            split_ifs <;> first | omega | rfl
          · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        have hs4b : (SymProg.write (.tok .uOne false) .left).Runs B2 pU
            (piIdxTape A hdrEndPos P (r - 1) cur) (idxPos + 1 + ((j + 1 : ℕ) : ℤ)) lo hi 1 := by
          have hw := SymProg.runs_write (.tok .uOne false) .left B2 pU
          simp only [KTMShift.delta_left, hRestU,
            show pU + 1 = idxPos + 1 + ((j + 1 : ℕ) : ℤ) by simp [pU]; omega] at hw
          exact hw.mono_band (by omega) (by omega)
        have hI := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
          (symEq_of_ne hcellNotErr) (hs4a.seq hs4b)
        have hbody := hs1.seq (hs2.seq ((hs3Tr.mono_band (by omega) (by omega)).seq
          (hI.mono_band (by omega) (by omega))))
        obtain ⟨AL, hL, tR, htR, hRest, hres⟩ := ih (by omega) (r - 1) (by omega)
        rw [show cur - k = j + 1 by omega] at hRest
        have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
          (by rw [hcellU]; simp) hbody hRest
        have hdL_le : dL ≤ 2 * P + 4 := by omega
        have hdR_le : dR ≤ 2 * P + 4 := by omega
        have hminEq : min (k + 1) r = min k (r - 1) + 1 := by omega
        have hmul : (min k (r - 1) + 1 + 1) * (6 * P + 24) =
            (min k (r - 1) + 1) * (6 * P + 24) + (6 * P + 24) := by ring
        refine ⟨AL, hL, _, by rw [hminEq]; omega, hcomb.mono_band (by omega) (by omega), ?_⟩
        rcases hres with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨by omega, by simpa [show r - 1 - k = r - (k + 1) by omega] using h2, h3⟩
        · exact Or.inr ⟨by omega, h2, h3, h4⟩
      · simp only [hrPos] at hs3Raw
        have hs3Tr := hs3Raw.congr_tape hag1
        set AErr := fun i => if lo ≤ i ∧ i ≤ hdrEndPos + (P : ℤ) + 2 then
          Function.update (piRemTape A hdrEndPos P r) lo (.sym .flagErr) i else B1 i
        have herrCell : AErr lo = .sym .flagErr := by
          dsimp only [AErr]
          have hloLe : lo ≤ hdrEndPos + (P : ℤ) + 2 := by omega
          simp [hloLe]
        have hI := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop
          ((SymProg.scanR (symEq (.sym .argMark))).seq (SymProg.write (.tok .uOne false) .left))
          (by rw [herrCell]; simp) (SymProg.runs_nop AErr lo)
        have hbody := hs1.seq (hs2.seq ((hs3Tr.mono_band (by omega) (by omega)).seq
          (hI.mono_band (by omega) (by omega))))
        have hstop := (SymProg.runs_loop_stop (symEq (.tok .uOne false))
          ((SymProg.write (.sym .argMark) .right).seq <|
           (SymProg.scanL (symEq (.sym .idxSep))).seq <|
           subRemOne.seq <|
           SymProg.ite (symEq (.sym .flagErr)) SymProg.nop
             ((SymProg.scanR (symEq (.sym .argMark))).seq <|
              SymProg.write (.tok .uOne false) .left))
          AErr lo
          (by rw [herrCell]; simp)).mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)
        have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
          (by rw [hcellU]; simp) hbody hstop
        have hdL_le : dL ≤ 2 * P + 4 := by omega
        have := Nat.le_mul_of_pos_left (6 * P + 24) (show 1 ≤ min (k + 1) r + 1 by omega)
        exact ⟨AErr, lo, _, by omega, hcomb.mono_band (by omega) (by omega),
          Or.inr ⟨by omega, le_refl _, by omega, herrCell⟩⟩
  obtain ⟨AL, hL, tL, htL, hrunL, hresL⟩ := hLoop cur (le_refl cur) rem hrem
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hrunL
  rcases hresL with ⟨hcurLe, rfl, rfl⟩ | ⟨hremLt, hloE, hhiE, herrE⟩
  · have hcellEnd : piIdxTape A hdrEndPos P (rem - cur) cur (idxPos + 1 + (cur : ℤ)) =
        .sym .qEnd := by
      rw [show idxPos + 1 + (cur : ℤ) = idxPos + ((cur + 1 : ℕ) : ℤ) by omega,
        hpiIdx_get _ (cur + 1) (by omega)]
      simp [List.getElem_append_right]
    have hscI : (SymProg.scanL (symEq (.sym .idxStart))).Runs
        (piIdxTape A hdrEndPos P (rem - cur) cur) (idxPos + 1 + (cur : ℤ))
        (piIdxTape A hdrEndPos P (rem - cur) cur) idxPos lo hi (cur + 2) := by
      have hr := SymProg.runs_scanL (symEq (.sym .idxStart))
        (piIdxTape A hdrEndPos P (rem - cur) cur) (idxPos + 1 + (cur : ℤ)) (cur + 1)
        (fun q hq => by
          rw [show idxPos + 1 + (cur : ℤ) - (q : ℤ) = idxPos + ((cur + 1 - q : ℕ) : ℤ) by omega,
            hpiIdx_get _ (cur + 1 - q) (by omega), piIdxList_getElem cur (cur + 1 - q)]
          split_ifs <;> first | omega | simp)
        (by rw [show idxPos + 1 + (cur : ℤ) - ((cur + 1 : ℕ) : ℤ) = idxPos + ((0 : ℕ) : ℤ) by
              omega, hpiIdx_get _ 0 (by omega)]; simp)
      rw [show idxPos + 1 + (cur : ℤ) - ((cur + 1 : ℕ) : ℤ) = idxPos by omega] at hr
      exact hr.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
      (by rw [hcellEnd]; simp) hscI
    have hexp : (min cur rem + 2) * (6 * P + 24) =
        (min cur rem + 1) * (6 * P + 24) + (6 * P + 24) := by ring
    exact ⟨piIdxTape A hdrEndPos P (rem - cur) cur, idxPos, _, by omega,
      hm0.seq (hrunL.seq (hI.mono_band (by omega) (by omega))),
      Or.inl ⟨hcurLe, rfl, rfl⟩⟩
  · have hI := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop
      (SymProg.scanL (symEq (.sym .idxStart))) (by rw [herrE]; simp) (SymProg.runs_nop AL hL)
    have hexp : (min cur rem + 2) * (6 * P + 24) =
        (min cur rem + 1) * (6 * P + 24) + (6 * P + 24) := by ring
    exact ⟨AL, hL, _, by omega,
      hm0.seq (hrunL.seq (hI.mono_band (by omega) (by omega))),
      Or.inr ⟨hremLt, hloE, hhiE, herrE⟩⟩

theorem runs_erasePiWork {A : ℤ → MCAlpha} {wSepPos hdrEndPos : ℤ} {P rem : ℕ}
    (hrem : rem ≤ P) (hord : wSepPos < hdrEndPos)
    (hwSep : A wSepPos = .sym .wSep) (hhdrEnd : A hdrEndPos = .sym .hdrEnd)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hclean : ∀ i : ℤ, wSepPos < i → i < hdrEndPos →
      A i ≠ .sym .wSep ∧ A i ≠ .sym .hdrEnd ∧ A i ≠ .sym .idxSep) :
    let hi := hdrEndPos + (P : ℤ) + 2
    let D := (hdrEndPos - wSepPos).toNat
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ 2 * D + 3 * P + 20 ∧
      erasePiWork.Runs (piRemTape A hdrEndPos P rem) wSepPos AFin hFin wSepPos hi t ∧
      ((rem = 0 ∧ AFin = A ∧ hFin = wSepPos) ∨
       (0 < rem ∧ wSepPos ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr)) := by
  dsimp only
  set hi := hdrEndPos + (P : ℤ) + 2
  set D := (hdrEndPos - wSepPos).toNat
  set dS := (hdrEndPos + 1 - wSepPos).toNat
  have hdS : wSepPos + (dS : ℤ) = hdrEndPos + 1 := by omega
  have h1 : (SymProg.scanR (symEq (.sym .idxSep))).Runs (piRemTape A hdrEndPos P rem) wSepPos
      (piRemTape A hdrEndPos P rem) (hdrEndPos + 1) wSepPos hi (dS + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .idxSep)) (piRemTape A hdrEndPos P rem) wSepPos dS
      (fun k hk => by
        dsimp only [piRemTape]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
        by_cases h0 : k = 0
        · subst h0; simp [hwSep]
        · by_cases hE : wSepPos + (k : ℤ) = hdrEndPos
          · rw [hE, hhdrEnd]; simp
          · exact symEq_of_ne (hclean _ (by omega) (by omega)).2.2)
      (by rw [hdS, piRemTape_idxSep]; simp)
    rw [hdS] at hr; exact hr.mono_band (by omega) (by omega)
  have h2 : (SymProg.move .left).Runs (piRemTape A hdrEndPos P rem) (hdrEndPos + 1)
      (piRemTape A hdrEndPos P rem) (hdrEndPos + 2) wSepPos hi 1 := by
    have hr := SymProg.runs_move .left (piRemTape A hdrEndPos P rem) (hdrEndPos + 1)
    simp only [KTMShift.delta_left, show hdrEndPos + 1 + 1 = hdrEndPos + 2 by omega] at hr
    exact hr.mono_band (by omega) (by omega)
  by_cases hr0 : rem = 0
  · subst hr0
    have hcell : piRemTape A hdrEndPos P 0 (hdrEndPos + 2) ≠ .tok .uOne false := by
      dsimp only [piRemTape]
      rw [show hdrEndPos + 2 = (hdrEndPos + 1) + ((1 : ℕ) : ℤ) by omega,
        tapePatch_apply_of_mem _ _ _ (by simp), piRemList_getElem P 0 1 (Nat.zero_le P)]
      split_ifs <;> first | omega | simp
    have h3 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs (piRemTape A hdrEndPos P 0)
        (hdrEndPos + 2) (piRemTape A hdrEndPos P 0) hi wSepPos hi (P + 1) := by
      have hr := SymProg.runs_scanR (symEq (.sym .idxEnd)) (piRemTape A hdrEndPos P 0)
        (hdrEndPos + 2) P
        (fun k hk => by
          dsimp only [piRemTape]
          rw [show hdrEndPos + 2 + (k : ℤ) = (hdrEndPos + 1) + ((k + 1 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega),
            piRemList_getElem P 0 (k + 1) (Nat.zero_le P)]
          split_ifs <;> first | omega | simp)
        (by dsimp only [piRemTape]
            rw [show hdrEndPos + 2 + (P : ℤ) = (hdrEndPos + 1) + ((P + 1 : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp),
              piRemList_getElem P 0 (P + 1) (Nat.zero_le P)]
            split_ifs <;> first | contradiction | omega | simp)
      rw [show hdrEndPos + 2 + (P : ℤ) = hi by omega] at hr
      exact hr.mono_band (by omega) (by omega)
    have h4 : (symEraseL (symEq (.sym .hdrEnd))).Runs (piRemTape A hdrEndPos P 0) hi
        A hdrEndPos wSepPos hi (2 * (P + 2) + 1) := by
      have hr := runs_symEraseL (symEq (.sym .hdrEnd)) (piRemTape A hdrEndPos P 0) hi (P + 2)
        (fun k hk => by
          dsimp only [piRemTape]
          rw [show hi - (k : ℤ) = (hdrEndPos + 1) + ((P + 1 - k : ℕ) : ℤ) by simp [hi]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega),
            piRemList_getElem P 0 (P + 1 - k) (Nat.zero_le P)]
          split_ifs <;> first | omega | simp)
        (by rw [show hi - ((P + 2 : ℕ) : ℤ) = hdrEndPos by omega]
            dsimp only [piRemTape]; rw [tapePatch_apply_of_lt _ _ _ (by omega), hhdrEnd]; simp)
      have hRest : tapePatch (piRemTape A hdrEndPos P 0) (hi - ((P + 2 : ℕ) : ℤ) + 1)
          (List.replicate (P + 2) MCAlpha.blank) = A := by
        funext i
        have hst : hi - ((P + 2 : ℕ) : ℤ) + 1 = hdrEndPos + 1 := by omega
        rw [hst]
        by_cases hlt : i < hdrEndPos + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt]; exact tapePatch_apply_of_lt _ _ _ hlt
        · by_cases hltR : i < hdrEndPos + 1 + ((P + 2 : ℕ) : ℤ)
          · set u := (i - (hdrEndPos + 1)).toNat
            rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp; omega), List.getElem_replicate]
            exact (hbl _ (by omega)).symm
          · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]
            dsimp only [piRemTape]; exact tapePatch_apply_of_ge _ _ _ (by simp; omega)
      rw [hRest, show hi - ((P + 2 : ℕ) : ℤ) = hdrEndPos by omega] at hr
      exact hr.mono_band (by omega) (by omega)
    have h5 : (SymProg.scanL (symEq (.sym .wSep))).Runs A hdrEndPos A wSepPos
        wSepPos hi (D + 1) := by
      have hr := SymProg.runs_scanL (symEq (.sym .wSep)) A hdrEndPos D
        (fun k hk => by
          cases k with
          | zero => simp [hhdrEnd]
          | succ k' => exact symEq_of_ne (hclean _ (by omega) (by omega)).1)
        (by rw [show hdrEndPos - (D : ℤ) = wSepPos by omega, hwSep]; simp)
      rw [show hdrEndPos - (D : ℤ) = wSepPos by omega] at hr
      exact hr.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_false (symEq (.tok .uOne false))
      (SymProg.write (.sym .flagErr) .stay) _ (symEq_of_ne hcell) (h3.seq (h4.seq h5))
    exact ⟨A, wSepPos, _, by omega, h1.seq (h2.seq (hI.mono_band (by omega) (by omega))),
      Or.inl ⟨rfl, rfl, rfl⟩⟩
  · have hrPos : 0 < rem := by omega
    have hcellU : piRemTape A hdrEndPos P rem (hdrEndPos + 2) = .tok .uOne false := by
      dsimp only [piRemTape]
      rw [show hdrEndPos + 2 = (hdrEndPos + 1) + ((1 : ℕ) : ℤ) by omega,
        tapePatch_apply_of_mem _ _ _ (by simp), piRemList_getElem P rem 1 hrem]
      split_ifs <;> first | omega | rfl
    have hw := SymProg.runs_write (.sym .flagErr) .stay (piRemTape A hdrEndPos P rem)
      (hdrEndPos + 2)
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hI := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
      ((SymProg.scanR (symEq (.sym .idxEnd))).seq <|
        (symEraseL (symEq (.sym .hdrEnd))).seq (SymProg.scanL (symEq (.sym .wSep))))
      (by rw [hcellU]; simp) hw
    exact ⟨Function.update _ _ (.sym .flagErr), hdrEndPos + 2, _, by omega,
      h1.seq (h2.seq (hI.mono_band (by omega) (by omega))),
      Or.inr ⟨hrPos, by omega, by omega, Function.update_self _ _ _⟩⟩

end Papers.arxiv_2502_12939

