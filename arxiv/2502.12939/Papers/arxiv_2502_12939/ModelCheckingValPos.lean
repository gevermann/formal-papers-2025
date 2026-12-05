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

public import Papers.arxiv_2502_12939.ModelCheckingValExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-Arity Step Verification for `validatePi` (`ModelCheckingValPos`)

This module proves the positive-arity case (`1 ≤ τ.arity R`) of `validatePiRelStep`
(`runs_validatePiRelStep_pos`), combining `runs_piArityExpLoop` (`ModelCheckingValExp`) with the
two-pass `subRemByIdx` + `advancePiByIdx` advance phase (`runs_piPosAdvanceBoth`).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section ValidatePiPos

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- Post-exponent phase: subtract `blk` twice from `rem`, advance `.piMark` twice, erase the
index scratch block, and restore `.relTok` before advancing to the next vocabulary relation. -/
private theorem runs_piPosAdvanceBoth (regs : MCReg → K) (T T1 : ℤ → MCAlpha ⊕ K)
    {toks : List HdrTok} {pi : List K} {piStartPos : ℤ} {a pos blk posV relOff : ℕ}
    (hP : PostPhase0 T toks pi piStartPos)
    (hblkPos : 1 ≤ blk) (hpos : pos ≤ pi.length) (hblkLe : blk ≤ pi.length - pos)
    (hposNext : posV + 1 + relOff + 1 + a < toks.length)
    (hSave : ∀ hlt : pos < pi.length, regs .rSave = pi[pos]'hlt)
    (htokRel : toks[posV + 1 + relOff]'(by omega) = .relTok)
    (htokU : ∀ j : ℕ, (hj : j < a) → toks[posV + 1 + relOff + 1 + j]'(by omega) = .uOne)
    (htokAfterA_neU : toks[posV + 1 + relOff + 1 + a]'hposNext ≠ .uOne)
    (hAm_clean : ∀ i : ℤ, piStartPos + (pi.length : ℤ) + 1 < i →
      i ≤ piStartPos + (pi.length : ℤ) + 1 + (toks.length : ℤ) + 1 →
      Function.update (symView T) (piStartPos + (pi.length : ℤ) + 1 + 1 +
        ((posV + 1 + relOff : ℕ) : ℤ)) (.sym .vMark) i ≠ .sym .idxStart ∧
      Function.update (symView T) (piStartPos + (pi.length : ℤ) + 1 + 1 +
        ((posV + 1 + relOff : ℕ) : ℤ)) (.sym .vMark) i ≠ .sym .flagErr)
    (hT1_ge : ∀ i : ℤ, piStartPos + (pi.length : ℤ) + 1 ≤ i →
      T1 i = .inl (piRemTape (Function.update (symView T)
        (piStartPos + (pi.length : ℤ) + 1 + 1 + ((posV + 1 + relOff : ℕ) : ℤ)) (.sym .vMark))
        (piStartPos + (pi.length : ℤ) + 1 + (toks.length : ℤ) + 1) pi.length (pi.length - pos) i))
    (hT1_lt : ∀ i : ℤ, i < piStartPos + (pi.length : ℤ) + 1 →
      T1 i = piLoopTape T piStartPos
        (piStartPos + (pi.length : ℤ) + 1 + (toks.length : ℤ) + 1) pi.length pos i) :
    let P := pi.length
    let wSepPos := piStartPos + (P : ℤ) + 1
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let idxPos := hdrEndPos + (P : ℤ) + 3
    let hi := hdrEndPos + 3 * (P : ℤ) + 6
    let pRel := wSepPos + 1 + ((posV + 1 + relOff : ℕ) : ℤ)
    let rem := P - pos
    let C := 20 * (P + toks.length + 1) + 80
    ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (t : ℕ),
      regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
      ((mcScanR (K := K) (bo := bo) (isSym (.sym .idxStart))).seq <|
       (subRemByIdx.toMCProg).seq <|
       mcIteCell (isSym (.sym .flagErr))
         FlowProg.nop
         (advancePiByIdx.seq <|
          (mcScanL (isSym (.sym .idxStart))).seq <|
          (subRemByIdx.toMCProg).seq <|
          mcIteCell (isSym (.sym .flagErr))
            FlowProg.nop
            (advancePiByIdx.seq <|
             ((symEraseL (symEq (.sym .idxEnd))).toMCProg).seq <|
             (mcScanL (isSym (.sym .vMark))).seq <|
             (mcWriteSym (.tok .relTok false) .left).seq <|
             mcScanR (fun x => !isSym (.tok .uOne false) x)))).Runs
        regs (mkIdxTape T1 idxPos blk) (pRel + 1 + (a : ℤ))
        regsFin TFin hFin piStartPos hi t ∧
      ((blk * 2 ≤ rem ∧
        t ≤ (4 * blk + 6) * C ∧
        TFin = piLoopTape T piStartPos hdrEndPos P (pos + blk * 2) ∧
        hFin = wSepPos + 1 + ((posV + 1 + relOff + 1 + a : ℕ) : ℤ) ∧
        (∀ hlt : pos + blk * 2 < P, regsFin .rSave = pi[pos + blk * 2]'hlt)) ∨
       (rem < blk * 2 ∧
        t ≤ (3 * rem + 6) * C ∧
        piStartPos ≤ hFin ∧ hFin ≤ hi ∧ TFin hFin = .inl (.sym .flagErr))) := by
  dsimp only
  set P := pi.length
  set wSepPos := piStartPos + (P : ℤ) + 1
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set idxPos := hdrEndPos + (P : ℤ) + 3
  set hi := hdrEndPos + 3 * (P : ℤ) + 6
  set pRel := wSepPos + 1 + ((posV + 1 + relOff : ℕ) : ℤ)
  set rem := P - pos
  set C := 20 * (P + toks.length + 1) + 80
  set A := symView T
  set Am := Function.update A pRel (.sym .vMark)
  set T0 := piLoopTape T piStartPos hdrEndPos P pos
  have hAwSep : A wSepPos = .sym .wSep := by simp [A, symView_apply, wSepPos, P, hP.hwSep]
  have hAtok (q : ℕ) (hq : q < toks.length) : A (wSepPos + 1 + (q : ℤ)) = .tok (toks[q]'hq) false :=
    by simp [A, symView_apply, wSepPos, P, hP.htoks q hq]
  have hAhdrEnd : A hdrEndPos = .sym .hdrEnd := by
    simp [A, symView_apply, hdrEndPos, wSepPos, P, hP.hhdrEnd]
  have hAbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank := fun i hi' => by
    simp [A, symView_apply, hP.hbl i (by dsimp only [hdrEndPos, wSepPos, P] at hi'; exact hi')]
  have hAm_wSep : Am wSepPos = .sym .wSep := by
    dsimp only [Am]; rw [Function.update_of_ne (by dsimp only [pRel]; omega), hAwSep]
  have hmkIdx_ge {i : ℤ} (hi' : wSepPos ≤ i) :
      mkIdxTape T1 idxPos blk i = .inl (piIdxTape Am hdrEndPos P rem blk i) :=
    mkIdxTape_ge hT1_ge hi'
  have hmkIdx_lt {i : ℤ} (hi' : i < wSepPos) : mkIdxTape T1 idxPos blk i = T0 i := by
    dsimp only [mkIdxTape_eq]
    rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [idxPos, hdrEndPos]; omega), hT1_lt i hi']
  set dI2 := (idxPos - (pRel + 1 + (a : ℤ))).toNat
  have hdI2 : pRel + 1 + (a : ℤ) + (dI2 : ℤ) = idxPos := by
    dsimp only [dI2, idxPos, hdrEndPos, pRel]; omega
  have hc1 : (mcScanR (K := K) (bo := bo) (isSym (.sym .idxStart))).Runs regs
      (mkIdxTape T1 idxPos blk) (pRel + 1 + (a : ℤ)) regs (mkIdxTape T1 idxPos blk)
      idxPos piStartPos hi (dI2 + 1) := by
    have hr' := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .idxStart)) regs (mkIdxTape T1 idxPos blk) (pRel + 1 + (a : ℤ)) dI2
      (fun q hq => by
        set i := pRel + 1 + (a : ℤ) + (q : ℤ)
        rw [hmkIdx_ge (by dsimp only [i, pRel]; omega)]; dsimp only [piIdxTape_eq]
        rw [tapePatch_apply_of_lt _ _ _ (by omega)]; dsimp only [piRemTape_eq]
        by_cases hltR : i < hdrEndPos + 1
        · rw [tapePatch_apply_of_lt _ _ _ hltR]
          have hne := (hAm_clean i (by dsimp only [i, pRel, wSepPos, P]; omega)
            (by dsimp only [hdrEndPos, wSepPos, P] at hltR ⊢; omega)).1
          simp [hne]
        · set u := (i - (hdrEndPos + 1)).toNat
          rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by dsimp only [idxPos] at *; simp; omega),
            piRemList_getElem P rem u (by omega)]
          split_ifs <;> simp)
      (by rw [hdI2, hmkIdx_ge (by dsimp only [idxPos, hdrEndPos]; omega)]; dsimp only [piIdxTape_eq]
          have hm0 := tapePatch_apply_of_mem (piRemTape Am hdrEndPos P rem) idxPos
            ([MCAlpha.sym .idxStart] ++ List.replicate blk (.tok .uOne false) ++ [.sym .qEnd])
            (k := 0) (by simp)
          simpa [idxPos] using hm0)
    rw [hdI2] at hr'
    exact hr'.mono_band (by dsimp only [pRel, wSepPos]; omega) (by dsimp only [hi, idxPos]; omega)
  obtain ⟨AS1, hS1, tS1, htS1, hrunS1, hresS1⟩ :=
    runs_subRemByIdx (A := Am) (hdrEndPos := hdrEndPos) (P := P) (rem := rem) (cur := blk)
      (by omega) (by omega)
  rcases hresS1 with ⟨_, rfl, rfl⟩ | ⟨habs, _⟩
  swap; · omega
  have hrunS1M := (SymProg.runs_toMCProg (K := K) (bo := bo) subRemByIdx hrunS1 regs
    (mkIdxTape T1 idxPos blk) (fun i hi1 _ => hmkIdx_ge (by dsimp only [hdrEndPos] at hi1; omega)))
    |>.mono_band (lo' := piStartPos) (hi' := hi)
      (by dsimp only [hdrEndPos, wSepPos]; omega) (by dsimp only [hi, idxPos]; omega)
  set TS1 := fun i => if hdrEndPos + 1 ≤ i ∧ i ≤ idxPos + (blk : ℤ) + 1 then
      .inl (piIdxTape Am hdrEndPos P (rem - blk) blk i) else mkIdxTape T1 idxPos blk i
  have hTS1_ge : ∀ i : ℤ, wSepPos ≤ i →
      TS1 i = .inl (piIdxTape Am hdrEndPos P (rem - blk) blk i) := by
    intro i hi'
    dsimp only [TS1]
    by_cases hband : hdrEndPos + 1 ≤ i ∧ i ≤ idxPos + (blk : ℤ) + 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hband h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hband), hmkIdx_ge hi']; congr 1
      dsimp only [piIdxTape_eq, piRemTape_eq]
      rcases lt_or_ge i (hdrEndPos + 1) with hlt1 | hge1
      · rw [tapePatch_apply_of_lt _ _ _ (by omega),
          tapePatch_apply_of_lt _ _ _ hlt1,
          tapePatch_apply_of_lt _ _ _ (by omega),
          tapePatch_apply_of_lt _ _ _ hlt1]
      · have hgt : idxPos + (blk : ℤ) + 1 < i := by omega
        rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
          tapePatch_apply_of_ge _ _ _ (by simp; omega),
          tapePatch_apply_of_ge _ _ _ (by dsimp only [idxPos] at hgt ⊢; simp; omega),
          tapePatch_apply_of_ge _ _ _ (by dsimp only [idxPos] at hgt ⊢; simp; omega)]
  have hTS1_lt : ∀ i : ℤ, i < wSepPos → TS1 i = T0 i := fun i hi' => by
    dsimp only [TS1]
    rw [ite_eq_right_iff.mpr (fun h => by dsimp only [hdrEndPos] at h; omega), hmkIdx_lt hi']
  have hTS1_idx : TS1 idxPos = .inl (.sym .idxStart) := by
    rw [hTS1_ge idxPos (by dsimp only [idxPos, hdrEndPos]; omega)]; dsimp only [piIdxTape_eq]
    have hm0 := tapePatch_apply_of_mem (piRemTape Am hdrEndPos P (rem - blk)) idxPos
      ([MCAlpha.sym .idxStart] ++ List.replicate blk (.tok .uOne false) ++ [.sym .qEnd])
      (k := 0) (by simp)
    simpa using congrArg (Sum.inl (β := K)) hm0
  have hposLt1 : pos < P := by omega
  have hTS1_pi : ∀ k : ℕ, (hk : k < P) →
      TS1 (piStartPos + 1 + (k : ℤ)) =
        if k = pos then .inl (.sym .piMark) else .inr (pi[k]'hk) := by
    intro k hk
    rw [hTS1_lt _ (by dsimp only [wSepPos]; omega)]
    dsimp only [T0, piLoopTape_eq]; simp only [hposLt1, ↓reduceIte]
    by_cases hke : k = pos
    · subst hke; rw [Function.update_self]; simp
    · rw [Function.update_of_ne (by omega),
        piBaseTape_lt (by dsimp only [hdrEndPos, wSepPos]; omega), hP.hpi k hk]; simp [hke]
  have hTS1_noMarks : ∀ i : ℤ, wSepPos ≤ i → i ≤ idxPos + (blk : ℤ) + 1 →
      TS1 i ≠ .inl (.sym .piMark) ∧ TS1 i ≠ .inl (.sym .uMark) := by
    intro i hi1 hi2; rw [hTS1_ge i hi1]
    have hm' := piIdxTape_noMarks (pRel := pRel) (rem' := rem - blk) (blk := blk) rfl (by omega)
      hAwSep hAtok hAhdrEnd i hi1 hi2
    exact ⟨fun hc => hm'.1 (Sum.inl.inj hc), fun hc => hm'.2 (Sum.inl.inj hc)⟩
  obtain ⟨rA1, TA1, tA1, hrA1_0, hrA1_1, htA1, hrunA1, hTA1_spec⟩ :=
    runs_advancePiByIdx (K := K) (bo := bo) regs TS1 (pi := pi) (piStartPos := piStartPos)
      (idxPos := idxPos) (hi := hi) (pos := pos) (c := blk) hblkPos (by omega)
      (by dsimp only [idxPos, hdrEndPos, wSepPos, P]; omega)
      (by dsimp only [hi, idxPos]; omega) (hSave hposLt1) hTS1_pi
      (by rw [hTS1_ge wSepPos (le_refl _)]; dsimp only [piIdxTape_eq, piRemTape_eq]
          rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [idxPos, hdrEndPos]; omega),
            tapePatch_apply_of_lt _ _ _ (by dsimp only [hdrEndPos]; omega), hAm_wSep])
      hTS1_idx
      (fun k hk => by
        rw [hTS1_ge _ (by dsimp only [idxPos, hdrEndPos]; omega)]; dsimp only [piIdxTape_eq]
        rw [show idxPos + 1 + (k : ℤ) = idxPos + ((k + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega), piIdxList_getElem blk (k + 1)]
        split_ifs <;> first | contradiction | omega | rfl)
      (by rw [hTS1_ge _ (by dsimp only [idxPos, hdrEndPos]; omega)]; dsimp only [piIdxTape_eq]
          rw [show idxPos + 1 + (blk : ℤ) = idxPos + ((blk + 1 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp), piIdxList_getElem blk (blk + 1)]
          split_ifs <;> first | contradiction | omega | rfl)
      hTS1_noMarks
  have hrunA1' := hrunA1.mono_band (lo' := piStartPos) (hi' := hi) (by omega) (le_refl _)
  have hTA1_ge : ∀ i : ℤ, wSepPos ≤ i →
      TA1 i = .inl (piIdxTape Am hdrEndPos P (rem - blk) blk i) := by
    intro i hi'
    have hEq : TA1 i = TS1 i := by
      split_ifs at hTA1_spec with hlt
      · rw [hTA1_spec.2, Function.update_of_ne (by dsimp only [wSepPos, P] at hi'; omega),
          Function.update_of_ne (by dsimp only [wSepPos, P] at hi'; omega)]
      · rw [hTA1_spec.2, Function.update_of_ne (by dsimp only [wSepPos, P] at hi'; omega)]
    rw [hEq, hTS1_ge i hi']
  have hc3 : (mcScanL (K := K) (bo := bo) (isSym (.sym .idxStart))).Runs rA1 TA1
      (idxPos + 1 + (blk : ℤ)) rA1 TA1 idxPos piStartPos hi (blk + 2) := by
    have hr' := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .idxStart)) rA1 TA1 (idxPos + 1 + (blk : ℤ)) (blk + 1)
      (fun q hq => by
        rw [hTA1_ge _ (by dsimp only [idxPos, hdrEndPos]; omega)]; dsimp only [piIdxTape_eq]
        rw [show idxPos + 1 + (blk : ℤ) - (q : ℤ) = idxPos + ((blk + 1 - q : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega), piIdxList_getElem blk (blk + 1 - q)]
        split_ifs <;> first | omega | simp)
      (by rw [show idxPos + 1 + (blk : ℤ) - ((blk + 1 : ℕ) : ℤ) = idxPos by omega,
            hTA1_ge idxPos (by dsimp only [idxPos, hdrEndPos]; omega)]; dsimp only [piIdxTape_eq]
          have hm0 := tapePatch_apply_of_mem (piRemTape Am hdrEndPos P (rem - blk)) idxPos
            ([MCAlpha.sym .idxStart] ++ List.replicate blk (.tok .uOne false) ++ [.sym .qEnd])
            (k := 0) (by simp)
          simpa [idxPos] using hm0)
    rw [show idxPos + 1 + (blk : ℤ) - ((blk + 1 : ℕ) : ℤ) = idxPos by omega] at hr'
    exact hr'.mono_band (by dsimp only [idxPos, hdrEndPos, wSepPos]; omega)
      (by dsimp only [hi, idxPos]; omega)
  obtain ⟨AS2, hS2, tS2, htS2, hrunS2, hresS2⟩ :=
    runs_subRemByIdx (A := Am) (hdrEndPos := hdrEndPos) (P := P) (rem := rem - blk)
      (cur := blk) (by omega) (by omega)
  have hrunS2M := (SymProg.runs_toMCProg (K := K) (bo := bo) subRemByIdx hrunS2 rA1 TA1
    (fun i hi1 _ => hTA1_ge i (by dsimp only [hdrEndPos] at hi1; omega))).mono_band
    (lo' := piStartPos) (hi' := hi)
    (by dsimp only [hdrEndPos, wSepPos]; omega) (by dsimp only [hi, idxPos]; omega)
  have hdI2_le : dI2 ≤ toks.length + P + 4 := by dsimp only [dI2, pRel, idxPos, hdrEndPos]; omega
  have hD_adv : (idxPos + (blk : ℤ) + 1 - (piStartPos + 1)).toNat ≤ 3 * P + toks.length + 5 := by
    dsimp only [idxPos, hdrEndPos, wSepPos]; omega
  rcases hresS2 with ⟨hblkLe2, rfl, rfl⟩ | ⟨hremLt2, hloES2, hhiES2, herrES2⟩
  · have hposLt2 : pos + blk < pi.length := by omega
    simp only [hposLt2, ↓reduceDIte] at hTA1_spec
    set TS2 := fun i => if hdrEndPos + 1 ≤ i ∧ i ≤ idxPos + (blk : ℤ) + 1 then
        .inl (piIdxTape Am hdrEndPos P (rem - blk - blk) blk i) else TA1 i
    have hTS2_ge : ∀ i : ℤ, wSepPos ≤ i →
        TS2 i = .inl (piIdxTape Am hdrEndPos P (rem - blk - blk) blk i) := by
      intro i hi'
      dsimp only [TS2]
      by_cases hband : hdrEndPos + 1 ≤ i ∧ i ≤ idxPos + (blk : ℤ) + 1
      · rw [ite_eq_left_iff.mpr (fun h => absurd hband h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hband), hTA1_ge i hi']; congr 1
        dsimp only [piIdxTape_eq, piRemTape_eq]
        rcases lt_or_ge i (hdrEndPos + 1) with hlt1 | hge1
        · rw [tapePatch_apply_of_lt _ _ _ (by omega),
            tapePatch_apply_of_lt _ _ _ hlt1,
            tapePatch_apply_of_lt _ _ _ (by omega),
            tapePatch_apply_of_lt _ _ _ hlt1]
        · have hgt : idxPos + (blk : ℤ) + 1 < i := by omega
          rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
            tapePatch_apply_of_ge _ _ _ (by simp; omega),
            tapePatch_apply_of_ge _ _ _ (by dsimp only [idxPos] at hgt ⊢; simp; omega),
            tapePatch_apply_of_ge _ _ _ (by dsimp only [idxPos] at hgt ⊢; simp; omega)]
    have hTS2_pi : ∀ k : ℕ, (hk : k < P) →
        TS2 (piStartPos + 1 + (k : ℤ)) =
          if k = pos + blk then .inl (.sym .piMark) else .inr (pi[k]'hk) := by
      intro k hk
      dsimp only [TS2]
      rw [ite_eq_right_iff.mpr (fun h => by dsimp only [hdrEndPos, wSepPos] at h; omega),
        hTA1_spec.2]
      by_cases hke : k = pos + blk
      · subst hke; rw [Function.update_self]; simp
      · rw [Function.update_of_ne (by omega)]
        by_cases hkp : k = pos
        · subst hkp; rw [Function.update_self]; simp [show blk ≠ 0 by omega]
        · rw [Function.update_of_ne (by omega), hTS1_pi k hk]; simp [hkp, hke]
    have hTS2_idx : TS2 idxPos = .inl (.sym .idxStart) := by
      rw [hTS2_ge idxPos (by dsimp only [idxPos, hdrEndPos]; omega)]; dsimp only [piIdxTape_eq]
      have hm0 := tapePatch_apply_of_mem (piRemTape Am hdrEndPos P (rem - blk - blk)) idxPos
        ([MCAlpha.sym .idxStart] ++ List.replicate blk (.tok .uOne false) ++ [.sym .qEnd])
        (k := 0) (by simp)
      simpa using congrArg (Sum.inl (β := K)) hm0
    have hTS2_noMarks : ∀ i : ℤ, wSepPos ≤ i → i ≤ idxPos + (blk : ℤ) + 1 →
        TS2 i ≠ .inl (.sym .piMark) ∧ TS2 i ≠ .inl (.sym .uMark) := by
      intro i hi1 hi2; rw [hTS2_ge i hi1]
      have hm' := piIdxTape_noMarks (pRel := pRel) (rem' := rem - blk - blk) (blk := blk) rfl
        (by omega) hAwSep hAtok hAhdrEnd i hi1 hi2
      exact ⟨fun hc => hm'.1 (Sum.inl.inj hc), fun hc => hm'.2 (Sum.inl.inj hc)⟩
    obtain ⟨rA2, TA2, tA2, hrA2_0, hrA2_1, htA2, hrunA2, hTA2_spec⟩ :=
      runs_advancePiByIdx (K := K) (bo := bo) rA1 TS2 (pi := pi) (piStartPos := piStartPos)
        (idxPos := idxPos) (hi := hi) (pos := pos + blk) (c := blk) hblkPos (by omega)
        (by dsimp only [idxPos, hdrEndPos, wSepPos, P]; omega)
        (by dsimp only [hi, idxPos]; omega) hTA1_spec.1 hTS2_pi
        (by rw [hTS2_ge wSepPos (le_refl _)]; dsimp only [piIdxTape_eq, piRemTape_eq]
            rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [idxPos, hdrEndPos]; omega),
              tapePatch_apply_of_lt _ _ _ (by dsimp only [hdrEndPos]; omega), hAm_wSep])
        hTS2_idx
        (fun k hk => by
          rw [hTS2_ge _ (by dsimp only [idxPos, hdrEndPos]; omega)]; dsimp only [piIdxTape_eq]
          rw [show idxPos + 1 + (k : ℤ) = idxPos + ((k + 1 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega), piIdxList_getElem blk (k + 1)]
          split_ifs <;> first | contradiction | omega | rfl)
        (by rw [hTS2_ge _ (by dsimp only [idxPos, hdrEndPos]; omega)]; dsimp only [piIdxTape_eq]
            rw [show idxPos + 1 + (blk : ℤ) = idxPos + ((blk + 1 : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp), piIdxList_getElem blk (blk + 1)]
            split_ifs <;> first | contradiction | omega | rfl)
        hTS2_noMarks
    have hrunA2' := hrunA2.mono_band (lo' := piStartPos) (hi' := hi) (by omega) (le_refl _)
    have hTA2_ge : ∀ i : ℤ, wSepPos ≤ i →
        TA2 i = .inl (piIdxTape Am hdrEndPos P (rem - blk - blk) blk i) := by
      intro i hi'
      have hEq : TA2 i = TS2 i := by
        split_ifs at hTA2_spec with hlt
        · rw [hTA2_spec.2, Function.update_of_ne (by dsimp only [wSepPos, P] at hi'; omega),
            Function.update_of_ne (by dsimp only [wSepPos, P] at hi'; omega)]
        · rw [hTA2_spec.2, Function.update_of_ne (by dsimp only [wSepPos, P] at hi'; omega)]
      rw [hEq, hTS2_ge i hi']
    have hErase := runs_symEraseL (symEq (.sym .idxEnd))
      (piIdxTape Am hdrEndPos P (rem - blk - blk) blk) (idxPos + 1 + (blk : ℤ)) (blk + 2)
      (fun q hq => by
        dsimp only [piIdxTape_eq]
        rw [show idxPos + 1 + (blk : ℤ) - (q : ℤ) = idxPos + ((blk + 1 - q : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega), piIdxList_getElem blk (blk + 1 - q)]
        split_ifs <;> first | omega | simp)
      (by rw [show idxPos + 1 + (blk : ℤ) - ((blk + 2 : ℕ) : ℤ) = hdrEndPos + (P : ℤ) + 2 by
            dsimp only [idxPos]; omega]
          dsimp only [piIdxTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
          dsimp only [piRemTape_eq]
          rw [show hdrEndPos + (P : ℤ) + 2 = (hdrEndPos + 1) + ((P + 1 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega),
            piRemList_getElem P (rem - blk - blk) (P + 1) (by omega)]
          split_ifs <;> first | contradiction | omega | simp)
    have hEraseEq : tapePatch (piIdxTape Am hdrEndPos P (rem - blk - blk) blk)
        (idxPos + 1 + (blk : ℤ) - ((blk + 2 : ℕ) : ℤ) + 1)
        (List.replicate (blk + 2) MCAlpha.blank) =
        piRemTape Am hdrEndPos P (rem - blk - blk) := by
      funext i
      rw [show idxPos + 1 + (blk : ℤ) - ((blk + 2 : ℕ) : ℤ) + 1 = idxPos by omega]
      by_cases hlt : i < idxPos
      · rw [tapePatch_apply_of_lt _ _ _ hlt]; exact tapePatch_apply_of_lt _ _ _ hlt
      · by_cases hmem : i < idxPos + ((blk + 2 : ℕ) : ℤ)
        · set u := (i - idxPos).toNat
          rw [show i = idxPos + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega), List.getElem_replicate]
          dsimp only [piRemTape_eq]
          rw [tapePatch_apply_of_ge _ _ _ (by dsimp only [idxPos] at hlt ⊢; simp; omega)]
          dsimp only [Am]
          rw [Function.update_of_ne (by dsimp only [pRel, idxPos, hdrEndPos] at hlt ⊢; omega)]
          exact (hAbl (idxPos + (u : ℤ)) (by dsimp only [idxPos]; omega)).symm
        · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]
          exact tapePatch_apply_of_ge _ _ _ (by simp; omega)
    rw [hEraseEq, show idxPos + 1 + (blk : ℤ) - ((blk + 2 : ℕ) : ℤ) =
      hdrEndPos + (P : ℤ) + 2 by dsimp only [idxPos]; omega] at hErase
    have hc5 := (SymProg.runs_toMCProg (K := K) (bo := bo) (symEraseL (symEq (.sym .idxEnd)))
      hErase rA2 TA2 (fun i hi1 _ => hTA2_ge i (by dsimp only [hdrEndPos] at hi1; omega)))
      |>.mono_band (lo' := piStartPos) (hi' := hi)
        (by dsimp only [hdrEndPos, wSepPos]; omega) (by dsimp only [hi, idxPos]; omega)
    set TCl := fun i => if hdrEndPos + (P : ℤ) + 2 ≤ i ∧ i ≤ idxPos + 1 + (blk : ℤ) then
        .inl (piRemTape Am hdrEndPos P (rem - blk - blk) i) else TA2 i
    have hTCl_ge : ∀ i : ℤ, wSepPos ≤ i →
        TCl i = .inl (piRemTape Am hdrEndPos P (rem - blk - blk) i) := by
      intro i hi'
      dsimp only [TCl]
      by_cases hband : hdrEndPos + (P : ℤ) + 2 ≤ i ∧ i ≤ idxPos + 1 + (blk : ℤ)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hband h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hband), hTA2_ge i hi']; congr 1
        dsimp only [piIdxTape_eq]
        rcases lt_or_ge i idxPos with hltI | hgeI
        · exact tapePatch_apply_of_lt _ _ _ hltI
        · have hgt : idxPos + 1 + (blk : ℤ) < i := by dsimp only [idxPos] at hgeI ⊢; omega
          exact tapePatch_apply_of_ge _ _ _ (by simp; omega)
    set dV2 := (hdrEndPos + (P : ℤ) + 2 - pRel).toNat
    have hdV2 : hdrEndPos + (P : ℤ) + 2 - (dV2 : ℤ) = pRel := by
      dsimp only [dV2, pRel, hdrEndPos]; omega
    have hc6 : (mcScanL (K := K) (bo := bo) (isSym (.sym .vMark))).Runs rA2 TCl
        (hdrEndPos + (P : ℤ) + 2) rA2 TCl pRel piStartPos hi (dV2 + 1) := by
      have hr' := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.sym .vMark)) rA2 TCl (hdrEndPos + (P : ℤ) + 2) dV2
        (fun q hq => by
          set i := hdrEndPos + (P : ℤ) + 2 - (q : ℤ)
          rw [hTCl_ge i (by dsimp only [i, pRel] at *; omega)]; dsimp only [piRemTape_eq]
          by_cases hltR : i < hdrEndPos + 1
          · rw [tapePatch_apply_of_lt _ _ _ hltR]; dsimp only [Am]
            rw [Function.update_of_ne (by omega)]
            by_cases hE : i = hdrEndPos
            · rw [hE, hAhdrEnd]; simp
            · set idx := (i - (wSepPos + 1)).toNat
              have hidx_lt : idx < toks.length := by
                dsimp only [idx, i, hdrEndPos] at hltR hE ⊢; omega
              rw [show i = wSepPos + 1 + (idx : ℤ) by dsimp only [idx, i, pRel] at *; omega,
                hAtok idx hidx_lt]
              simp
          · set u := (i - (hdrEndPos + 1)).toNat
            rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by dsimp only [u, i] at hltR ⊢; simp; omega),
              piRemList_getElem P (rem - blk - blk) u (by omega)]
            split_ifs <;> simp)
        (by rw [hdV2, hTCl_ge pRel (by dsimp only [pRel]; omega)]; dsimp only [piRemTape_eq]
            rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [pRel, hdrEndPos]; omega)]
            simp [Am])
      rw [hdV2] at hr'
      exact hr'.mono_band (by dsimp only [pRel, wSepPos]; omega) (by dsimp only [hi]; omega)
    have hRestT : Function.update TCl pRel (.inl (.tok .relTok false)) =
        piLoopTape T piStartPos hdrEndPos P (pos + blk * 2) := by
      have h2b : pos + blk * 2 = pos + blk + blk := by omega
      have hremEq : P - (pos + blk * 2) = rem - blk - blk := by omega
      funext i
      by_cases hiW : wSepPos ≤ i
      · rw [piLoopTape_ge_wSep (by omega) hiW, hremEq,
          piBaseTape_eq_symView hP (rem - blk - blk) hiW]
        by_cases h1 : i = pRel
        · rw [h1, Function.update_self]; congr 1
          dsimp only [piRemTape_eq]
          rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [pRel, hdrEndPos]; omega)]
          change _ = A pRel; dsimp only [pRel]
          rw [hAtok (posV + 1 + relOff) (by omega), htokRel]
        · rw [Function.update_of_ne h1, hTCl_ge i hiW]; congr 1
          dsimp only [piRemTape_eq]
          by_cases hlt : i < hdrEndPos + 1
          · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
            dsimp only [Am]; rw [Function.update_of_ne h1]
          · set l : List MCAlpha :=
              [MCAlpha.sym .idxSep] ++ List.replicate (rem - blk - blk) (.tok .uOne false) ++
                List.replicate (P - (rem - blk - blk)) (.sym .pad) ++ [.sym .idxEnd]
            by_cases hmem : i < hdrEndPos + 1 + (l.length : ℤ)
            · set u := (i - (hdrEndPos + 1)).toNat
              rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by omega),
                tapePatch_apply_of_mem _ _ _ (by omega)]
            · rw [tapePatch_apply_of_ge _ _ _ (by omega),
                tapePatch_apply_of_ge _ _ _ (by omega)]
              dsimp only [Am]; rw [Function.update_of_ne h1]
      · rw [Function.update_of_ne (by dsimp only [pRel]; omega)]
        dsimp only [TCl]
        rw [ite_eq_right_iff.mpr (fun h => by dsimp only [hdrEndPos] at h; omega)]
        dsimp only [piLoopTape_eq]; rw [hremEq, h2b]
        by_cases hltPi : piStartPos + 1 ≤ i
        · set k := (i - (piStartPos + 1)).toNat
          have hk : k < P := by dsimp only [k, wSepPos] at hiW ⊢; omega
          have hik : i = piStartPos + 1 + (k : ℤ) := by omega
          rw [hik]
          split_ifs at hTA2_spec with hlt2
          · have hlt2' : pos + blk + blk < P := hlt2
            simp only [hlt2', ↓reduceIte]
            rw [hTA2_spec.2]
            by_cases hk2 : k = pos + blk + blk
            · rw [hk2, Function.update_self, Function.update_self]
            · have hne2 : piStartPos + 1 + (k : ℤ) ≠
                  piStartPos + 1 + ((pos + blk + blk : ℕ) : ℤ) := by omega
              rw [Function.update_of_ne hne2, Function.update_of_ne hne2,
                piBaseTape_lt (by dsimp only [hdrEndPos, wSepPos]; omega), hP.hpi k hk]
              by_cases hk1 : k = pos + blk
              · simp only [hk1, Function.update_self]
              · rw [Function.update_of_ne (by omega), hTS2_pi k hk]; simp [hk1]
          · have hlt2' : ¬ pos + blk + blk < P := hlt2
            simp only [hlt2', ↓reduceIte]
            rw [hTA2_spec.2, piBaseTape_lt (by dsimp only [hdrEndPos, wSepPos]; omega), hP.hpi k hk]
            by_cases hk1 : k = pos + blk
            · simp only [hk1, Function.update_self]
            · rw [Function.update_of_ne (by omega), hTS2_pi k hk]; simp [hk1]
        · have hlt1 : i ≠ piStartPos + 1 + ((pos + blk + blk : ℕ) : ℤ) := by omega
          have hTA2_i : TA2 i = TS2 i := by
            split_ifs at hTA2_spec with hlt2
            · rw [hTA2_spec.2, Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
            · rw [hTA2_spec.2, Function.update_of_ne (by omega)]
          have hTS2_i : TS2 i = TA1 i := by
            dsimp only [TS2]
            rw [ite_eq_right_iff.mpr (fun h => by dsimp only [hdrEndPos, wSepPos] at h; omega)]
          have hTA1_i : TA1 i = TS1 i := by
            rw [hTA1_spec.2, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hTS1_i : TS1 i = T0 i := hTS1_lt i (by omega)
          have hT0_i : T0 i = T i := by
            dsimp only [T0, piLoopTape_eq]
            simp only [hposLt1, ↓reduceIte]
            rw [Function.update_of_ne (by omega),
              piBaseTape_lt (by dsimp only [hdrEndPos, wSepPos]; omega)]
          rw [hTA2_i, hTS2_i, hTA1_i, hTS1_i, hT0_i]
          split_ifs
          · rw [Function.update_of_ne hlt1,
              piBaseTape_lt (by dsimp only [hdrEndPos, wSepPos]; omega)]
          · rw [piBaseTape_lt (by dsimp only [hdrEndPos, wSepPos]; omega)]
    have hc7 : (mcWriteSym (K := K) (bo := bo) (.tok .relTok false) .left).Runs rA2 TCl
        pRel rA2 (piLoopTape T piStartPos hdrEndPos P (pos + blk * 2)) (pRel + 1)
        piStartPos hi 1 := by
      have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (.tok .relTok false) .left rA2 TCl pRel
      simp only [KTMShift.delta_left, hRestT] at hw
      exact hw.mono_band (by dsimp only [pRel, wSepPos]; omega)
        (by dsimp only [hi, hdrEndPos, pRel]; omega)
    have hc8 : (mcScanR (K := K) (bo := bo) (fun x => !isSym (.tok .uOne false) x)).Runs rA2
        (piLoopTape T piStartPos hdrEndPos P (pos + blk * 2)) (pRel + 1) rA2
        (piLoopTape T piStartPos hdrEndPos P (pos + blk * 2))
        (wSepPos + 1 + ((posV + 1 + relOff + 1 + a : ℕ) : ℤ))
        piStartPos hi (a + 1) := by
      have hr' := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (fun x => !isSym (.tok .uOne false) x) rA2
        (piLoopTape T piStartPos hdrEndPos P (pos + blk * 2)) (pRel + 1) a
        (fun q hq => by
          rw [piLoopTape_ge_wSep (by omega) (by dsimp only [pRel]; omega),
            piBaseTape_lt (by dsimp only [pRel, hdrEndPos]; omega)]
          have hidx : pRel + 1 + (q : ℤ) =
              piStartPos + (pi.length : ℤ) + 1 + 1 + ((posV + 1 + relOff + 1 + q : ℕ) : ℤ) := by
            dsimp only [pRel, wSepPos, P]; omega
          rw [hidx, hP.htoks _ (by omega), htokU q hq]; simp)
        (by rw [piLoopTape_ge_wSep (by omega) (by dsimp only [pRel]; omega),
              piBaseTape_lt (by dsimp only [pRel, hdrEndPos]; omega)]
            have hidx : pRel + 1 + (a : ℤ) =
                piStartPos + (pi.length : ℤ) + 1 + 1 +
                  ((posV + 1 + relOff + 1 + a : ℕ) : ℤ) := by
              dsimp only [pRel, wSepPos, P]; omega
            rw [hidx, hP.htoks _ hposNext]
            simp [htokAfterA_neU])
      rw [show pRel + 1 + (a : ℤ) = wSepPos + 1 + ((posV + 1 + relOff + 1 + a : ℕ) : ℤ) by
        dsimp only [pRel]; omega] at hr'
      exact hr'.mono_band (by dsimp only [pRel, wSepPos]; omega)
        (by dsimp only [hi, hdrEndPos]; omega)
    have hI3 := FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero (isSym (.sym .flagErr))
      FlowProg.nop _ (by rw [hTS2_idx]; simp)
      (hrunA2'.seq (hc5.seq (hc6.seq (hc7.seq hc8))))
    have hI2 := FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero (isSym (.sym .flagErr))
      FlowProg.nop _ (by rw [hTS1_idx]; simp)
      (hrunA1'.seq (hc3.seq (hrunS2M.seq (hI3.mono_band (by omega)
        (by dsimp only [hi, idxPos]; omega)))))
    have htot := hc1.seq (hrunS1M.seq (hI2.mono_band (by omega)
      (by dsimp only [hi, idxPos]; omega)))
    refine ⟨rA2, piLoopTape T piStartPos hdrEndPos P (pos + blk * 2),
      wSepPos + 1 + ((posV + 1 + relOff + 1 + a : ℕ) : ℤ), _,
      by rw [hrA2_0, hrA1_0], by rw [hrA2_1, hrA1_1], htot,
      Or.inl ⟨by omega, ?_, rfl, rfl, fun hlt => ?_⟩⟩
    · have htS1' : tS1 ≤ (blk + 2) * C :=
        htS1.trans (Nat.mul_le_mul (by omega) (by dsimp only [C]; omega))
      have htS2' : tS2 ≤ (blk + 2) * C :=
        htS2.trans (Nat.mul_le_mul (by omega) (by dsimp only [C]; omega))
      have htA1' : tA1 ≤ blk * C + 4 :=
        htA1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left blk (by dsimp only [C]; omega)) 4)
      have htA2' : tA2 ≤ blk * C + 4 :=
        htA2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left blk (by dsimp only [C]; omega)) 4)
      have hdV2_le : dV2 ≤ toks.length + P + 4 := by dsimp only [dV2, pRel, hdrEndPos]; omega
      have hexp : (4 * blk + 6) * C =
          (blk + 2) * C + (blk + 2) * C + blk * C + blk * C + 2 * C := by ring
      dsimp only [C] at *
      omega
    · have hlt2 : pos + blk + blk < pi.length := by omega
      simp only [hlt2, ↓reduceDIte] at hTA2_spec
      simpa only [show pos + blk * 2 = pos + blk + blk by omega] using hTA2_spec.1
  · set TE2 := fun i => if hdrEndPos + 1 ≤ i ∧ i ≤ idxPos + (blk : ℤ) + 1 then
        .inl (AS2 i) else TA1 i
    have herrTE2 : TE2 hS2 = .inl (.sym .flagErr) := by
      dsimp only [TE2]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hloES2, hhiES2⟩ h), herrES2]
    have hI3 := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero (isSym (.sym .flagErr))
      FlowProg.nop
      (advancePiByIdx.seq <| ((symEraseL (symEq (.sym .idxEnd))).toMCProg).seq <|
        (mcScanL (isSym (.sym .vMark))).seq <| (mcWriteSym (.tok .relTok false) .left).seq <|
        mcScanR (fun x => !isSym (.tok .uOne false) x))
      (by rw [herrTE2]; simp) (FlowProg.runs_nop rA1 TE2 hS2)
    have hI2 := FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero (isSym (.sym .flagErr))
      FlowProg.nop _ (by rw [hTS1_idx]; simp)
      (hrunA1'.seq (hc3.seq (hrunS2M.seq (hI3.mono_band
        (by dsimp only [hdrEndPos, wSepPos] at hloES2; omega)
        (by dsimp only [hi, idxPos] at hhiES2 ⊢; omega)))))
    have htot := hc1.seq (hrunS1M.seq (hI2.mono_band (by omega)
      (by dsimp only [hi, idxPos]; omega)))
    refine ⟨rA1, TE2, hS2, _, hrA1_0, hrA1_1, htot,
      Or.inr ⟨by omega, ?_, by dsimp only [hdrEndPos, wSepPos] at hloES2; omega,
        by dsimp only [hi, idxPos] at hhiES2 ⊢; omega, herrTE2⟩⟩
    have htS1' : tS1 ≤ (rem + 2) * C :=
      htS1.trans (Nat.mul_le_mul (by omega) (by dsimp only [C]; omega))
    have htS2' : tS2 ≤ (rem + 2) * C :=
      htS2.trans (Nat.mul_le_mul (by omega) (by dsimp only [C]; omega))
    have htA1' : tA1 ≤ rem * C + 4 :=
      htA1.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by dsimp only [C]; omega)) 4)
    have hexp : (3 * rem + 6) * C = (rem + 2) * C + (rem + 2) * C + rem * C + 2 * C := by ring
    dsimp only [C] at *
    omega

theorem runs_validatePiRelStep_pos (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    {toks rest : List HdrTok} {pi : List K} {piStartPos : ℤ} {m : ℕ} {τ : RelVocab}
    (hP : PostPhase0 T toks pi piStartPos) (hm : 1 ≤ m)
    (htoks : toks = (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
      .envStart :: rest)
    (hnoDom : ∀ j : ℕ, 0 < j → (hj : j < toks.length) → toks[j]'hj ≠ .domStart)
    {r pos : ℕ} (hr : r < τ.numRels) (hpos : pos ≤ pi.length)
    (hSave : ∀ hlt : pos < pi.length, regs .rSave = pi[pos]'hlt)
    (haPos : 1 ≤ τ.arity ⟨r, hr⟩) :
    let P := pi.length
    let wSepPos := piStartPos + (P : ℤ) + 1
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := hdrEndPos + 3 * (P : ℤ) + 6
    let posV := 1 + m
    let pRel := wSepPos + 1 + ((posV + 1 + vocabRelPos τ r : ℕ) : ℤ)
    let a := τ.arity ⟨r, hr⟩
    let blk := m ^ max a 1
    let rem := P - pos
    let C := 20 * (P + toks.length + 1) + 80
    ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (t : ℕ),
      regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
      (validatePiRelStep (K := K) (bo := bo)).Runs regs
        (piLoopTape T piStartPos hdrEndPos P pos) pRel regsFin TFin hFin piStartPos hi t ∧
      ((blk * 2 ≤ rem ∧
        (a = 0 → ∀ (h2m : pos + 2 * m ≤ P),
          (∀ (j : ℕ) (hj : j < m), pi[pos + j]'(by omega) = pi[pos]'(by omega)) ∧
          (∀ (j : ℕ) (hj : j < m), pi[pos + m + j]'(by omega) = pi[pos + m]'(by omega))) ∧
        t ≤ (20 * blk + 10 * (1 + a)) * C ∧
        TFin = piLoopTape T piStartPos hdrEndPos P (pos + blk * 2) ∧
        hFin = wSepPos + 1 + ((posV + 1 + vocabRelPos τ (r + 1) : ℕ) : ℤ) ∧
        (∀ hlt : pos + blk * 2 < P, regsFin .rSave = pi[pos + blk * 2]'hlt)) ∨
       ((rem < blk * 2 ∨
          (∃ _ : a = 0, ∃ _ : pos + 2 * m ≤ P,
            ¬ ((∀ (j : ℕ), j < m → pi[pos + j]'(by omega) = pi[pos]'(by omega)) ∧
               (∀ (j : ℕ), j < m →
                 pi[pos + m + j]'(by omega) = pi[pos + m]'(by omega))))) ∧
        t ≤ (10 * rem + 10 * a + 16) * C ∧
        piStartPos ≤ hFin ∧ hFin ≤ hi ∧ TFin hFin = .inl (.sym .flagErr))) := by
  dsimp only
  set P := pi.length
  set wSepPos := piStartPos + (P : ℤ) + 1
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set idxPos := hdrEndPos + (P : ℤ) + 3
  set hi := hdrEndPos + 3 * (P : ℤ) + 6
  set posV := 1 + m
  set pRel := wSepPos + 1 + ((posV + 1 + vocabRelPos τ r : ℕ) : ℤ)
  set a := τ.arity ⟨r, hr⟩
  set blk := m ^ max a 1
  set rem := P - pos
  set C := 20 * (P + toks.length + 1) + 80
  set T0 := piLoopTape T piStartPos hdrEndPos P pos
  set A := symView T
  have hposNext_le : posV + 1 + vocabRelPos τ (r + 1) < toks.length := by
    have hvr : vocabRelPos τ (r + 1) ≤ (encodeVocab τ).length :=
      vocabRelPos_le_length τ (by omega)
    have hl := congrArg List.length htoks; simp [encodeUnary_eq_replicate] at hl; omega
  have hvrSucc : vocabRelPos τ (r + 1) = vocabRelPos τ r + 1 + a := by
    rw [vocabRelPos_succ τ hr]; dsimp only [a]; omega
  have hposRel_lt : posV + 1 + vocabRelPos τ r < toks.length := by omega
  have hdropRel : toks.drop (posV + 1 + vocabRelPos τ r) =
      .relTok :: encodeUnary a ++
        (((List.finRange τ.numRels).drop (r + 1)).map fun R =>
          .relTok :: encodeUnary (τ.arity R)).flatten ++ .envStart :: rest := by
    have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]).length =
        posV + 1 := by simp [encodeUnary_eq_replicate, posV]; omega
    have hsub : toks = ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]) ++
        (encodeVocab τ ++ .envStart :: rest) := by rw [htoks]; simp [List.append_assoc]
    have hdropV1 : toks.drop (posV + 1) = encodeVocab τ ++ .envStart :: rest := by
      rw [hsub, List.drop_append, hlen1, Nat.sub_self, List.drop_zero, ← hlen1, List.drop_length,
        List.nil_append]
    have hvrLe : vocabRelPos τ r ≤ (encodeVocab τ).length := vocabRelPos_le_length τ (by omega)
    rw [← List.drop_drop, hdropV1, List.drop_append_of_le_length hvrLe,
      encodeVocab_drop_vocabRelPos τ (by omega)]
    have hdp : (List.finRange τ.numRels).drop r =
        ⟨r, hr⟩ :: (List.finRange τ.numRels).drop (r + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hr])]; simp
    rw [hdp, List.map_cons, List.flatten_cons, List.append_assoc]
  have htokRel : toks[posV + 1 + vocabRelPos τ r]'hposRel_lt = .relTok := by
    have hd := List.drop_eq_getElem_cons hposRel_lt
    rw [hdropRel] at hd; exact (List.cons.inj hd).1.symm
  have htokU : ∀ (k : ℕ) (hk : k < a),
      toks[posV + 1 + vocabRelPos τ r + 1 + k]'(by omega) = .uOne := by
    intro k hk
    have h1 : (toks.drop (posV + 1 + vocabRelPos τ r))[1 + k]'(by simp; omega) =
        toks[posV + 1 + vocabRelPos τ r + (1 + k)]'(by omega) := List.getElem_drop
    have h2 : (toks.drop (posV + 1 + vocabRelPos τ r))[1 + k]'(by simp; omega) = .uOne := by
      simp only [hdropRel, List.cons_append, Nat.add_comm 1 k, List.getElem_cons_succ,
        List.append_assoc]
      rw [List.getElem_append_left (by simp [encodeUnary_eq_replicate, hk])]
      simp [encodeUnary_eq_replicate]
    simpa only [← Nat.add_assoc] using h1.symm.trans h2
  have htokAfterA :
      toks[posV + 1 + vocabRelPos τ (r + 1)]'hposNext_le = .relTok ∨
      toks[posV + 1 + vocabRelPos τ (r + 1)]'hposNext_le = .envStart := by
    have h1 : (toks.drop (posV + 1 + vocabRelPos τ r))[1 + a]'(by simp; omega) =
        toks[posV + 1 + vocabRelPos τ r + (1 + a)]'(by omega) := List.getElem_drop
    have h2 : (toks.drop (posV + 1 + vocabRelPos τ r))[1 + a]'(by simp; omega) =
        ((((List.finRange τ.numRels).drop (r + 1)).map fun R =>
          .relTok :: encodeUnary (τ.arity R)).flatten ++ .envStart :: rest)[0]'(by simp) := by
      simp only [hdropRel, List.cons_append, Nat.add_comm 1 a, List.getElem_cons_succ,
        List.append_assoc]
      rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate])]
      simp [encodeUnary_eq_replicate]
    have hEq : toks[posV + 1 + vocabRelPos τ (r + 1)]'hposNext_le =
        ((((List.finRange τ.numRels).drop (r + 1)).map fun R =>
          .relTok :: encodeUnary (τ.arity R)).flatten ++ .envStart :: rest)[0]'(by simp) := by
      rw [← h2, h1]; congr 1; omega
    rw [hEq]
    have haux : ∀ l : List (Fin τ.numRels),
        ((l.map fun R => HdrTok.relTok :: encodeUnary (τ.arity R)).flatten ++
          HdrTok.envStart :: rest)[0]'(by simp) = .relTok ∨
        ((l.map fun R => HdrTok.relTok :: encodeUnary (τ.arity R)).flatten ++
          HdrTok.envStart :: rest)[0]'(by simp) = .envStart := fun l => by cases l <;> simp
    exact haux _
  have htokAfterA_neU : toks[posV + 1 + vocabRelPos τ (r + 1)]'hposNext_le ≠ .uOne := by
    rcases htokAfterA with h | h <;> (rw [h]; decide)
  have htokAfterA_neU' : toks[posV + 1 + vocabRelPos τ r + 1 + a]'(by omega) ≠ .uOne := by
    have heq : toks[posV + 1 + vocabRelPos τ r + 1 + a]'(by omega) =
        toks[posV + 1 + vocabRelPos τ (r + 1)]'hposNext_le := by congr 1; omega
    rwa [heq]
  have hAtok (q : ℕ) (hq : q < toks.length) :
      A (wSepPos + 1 + (q : ℤ)) = .tok (toks[q]'hq) false := by
    simp [A, symView_apply, wSepPos, P, hP.htoks q hq]
  have hAhdrEnd : A hdrEndPos = .sym .hdrEnd := by
    simp [A, symView_apply, hdrEndPos, wSepPos, P, hP.hhdrEnd]
  have hADom : A (wSepPos + 1) = .tok .domStart false := by
    have h0 : 0 < toks.length := by omega
    have ht0 : toks[0]'h0 = .domStart := by
      simp only [htoks, List.cons_append, List.getElem_cons_zero]
    simpa [ht0] using hAtok 0 h0
  have hAmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false := by
    intro k hk
    have hlt : 1 + k < toks.length := by omega
    have htk : toks[1 + k]'hlt = .uOne := by
      simp only [htoks, List.cons_append, Nat.add_comm 1 k, List.getElem_cons_succ,
        List.append_assoc]
      rw [List.getElem_append_left (by simp [encodeUnary_eq_replicate, hk])]
      simp [encodeUnary_eq_replicate]
    rw [show wSepPos + 2 + (k : ℤ) = wSepPos + 1 + ((1 + k : ℕ) : ℤ) by omega, hAtok (1 + k) hlt,
      htk]
  have hAVocab : A (wSepPos + 2 + (m : ℤ)) = .tok .vocabStart false := by
    have hlt : 1 + m < toks.length := by omega
    have htk : toks[1 + m]'hlt = .vocabStart := by
      simp only [htoks, List.cons_append, Nat.add_comm 1 m, List.getElem_cons_succ,
        List.append_assoc]
      rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate])]
      simp [encodeUnary_eq_replicate]
    rw [show wSepPos + 2 + (m : ℤ) = wSepPos + 1 + ((1 + m : ℕ) : ℤ) by omega, hAtok (1 + m) hlt,
      htk]
  have hAbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank := fun i hi' => by
    simp [A, symView_apply, hP.hbl i (by dsimp only [hdrEndPos, wSepPos, P] at hi'; exact hi')]
  set Am := Function.update A pRel (.sym .vMark)
  have hAm_mU : ∀ j' : ℕ, j' < m → Am (wSepPos + 2 + (j' : ℤ)) = .tok .uOne false := by
    intro j' hj'; dsimp only [Am]
    rw [Function.update_of_ne (by dsimp only [pRel, posV]; omega), hAmU j' hj']
  have hAm_afterM : Am (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false := by
    dsimp only [Am]
    rw [Function.update_of_ne (by dsimp only [pRel, posV]; omega), hAVocab]; simp
  have hAm_clean : ∀ i : ℤ, wSepPos < i → i ≤ hdrEndPos →
      Am i ≠ .sym .wSep ∧ Am i ≠ .sym .idxSep ∧ Am i ≠ .sym .idxStart ∧
      Am i ≠ .sym .varMark ∧ Am i ≠ .sym .flagErr ∧
      (wSepPos + 1 < i → Am i ≠ .tok .domStart false) := by
    intro i hi1 hi2
    dsimp only [Am]
    by_cases h1 : i = pRel
    · subst h1; rw [Function.update_self]
      exact ⟨by simp, by simp, by simp, by simp, by simp, fun _ => by simp⟩
    · rw [Function.update_of_ne h1]
      by_cases hE : i = hdrEndPos
      · rw [hE, hAhdrEnd]
        exact ⟨by simp, by simp, by simp, by simp, by simp, fun _ => by simp⟩
      · set q := (i - (wSepPos + 1)).toNat
        have hq : q < toks.length := by dsimp only [hdrEndPos] at hE hi2; omega
        rw [show i = wSepPos + 1 + (q : ℤ) by omega, hAtok q hq]
        refine ⟨by simp, by simp, by simp, by simp, by simp, fun hgt => ?_⟩
        intro hc; exact hnoDom q (by omega) hq (MCAlpha.tok.inj hc).1
  set T1 := Function.update T0 pRel (.inl (.sym .vMark))
  have hs1 : (mcWriteSym (K := K) (bo := bo) (.sym .vMark) .left).Runs regs T0 pRel regs T1
      (pRel + 1) piStartPos hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .vMark) .left regs T0 pRel
    simp only [KTMShift.delta_left] at hw
    exact hw.mono_band (by dsimp only [pRel, wSepPos]; omega)
      (by dsimp only [hi, hdrEndPos, pRel]; omega)
  have hT1_ge : ∀ i : ℤ, wSepPos ≤ i → T1 i = .inl (piRemTape Am hdrEndPos P rem i) := by
    intro i hi'
    dsimp only [T1, T0]
    by_cases h1 : i = pRel
    · rw [h1, Function.update_self]; dsimp only [piRemTape_eq]
      rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [pRel, hdrEndPos]; omega)]; simp [Am]
    · rw [Function.update_of_ne h1, piLoopTape_ge_wSep (by omega) hi',
        piBaseTape_eq_symView hP rem hi']
      congr 1; dsimp only [piRemTape_eq]
      by_cases hlt : i < hdrEndPos + 1
      · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        dsimp only [Am]; rw [Function.update_of_ne h1]
      · set l : List MCAlpha := [MCAlpha.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
          List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd]
        by_cases hmem : i < hdrEndPos + 1 + (l.length : ℤ)
        · set u := (i - (hdrEndPos + 1)).toNat
          rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega)]
          dsimp only [Am]; rw [Function.update_of_ne h1]
  have hT1_lt : ∀ i : ℤ, i < wSepPos → T1 i = T0 i := fun i hi' => by
    dsimp only [T1]; rw [Function.update_of_ne (by dsimp only [pRel]; omega)]
  have hblkEq : blk = m ^ a := by simp [blk, max_eq_left haPos]
  have hblkPos : 1 ≤ blk := by rw [hblkEq]; exact Nat.one_le_pow a m hm
  have hcellU0 : T1 (pRel + 1) = .inl (.tok .uOne false) := by
    rw [hT1_ge (pRel + 1) (by dsimp only [pRel]; omega)]
    dsimp only [piRemTape_eq]
    rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [pRel, hdrEndPos]; omega)]
    dsimp only [Am]; rw [Function.update_of_ne (by omega)]
    rw [show pRel + 1 = wSepPos + 1 + ((posV + 1 + vocabRelPos τ r + 1 + 0 : ℕ) : ℤ) by
      dsimp only [pRel]; omega, hAtok _ (by omega), htokU 0 (by omega)]
  have hwrapTrue : ∀ {rF : MCReg → K} {TF : ℤ → MCAlpha ⊕ K} {hF : ℤ} {tR : ℕ},
      ((mcScanR (K := K) (bo := bo) (isSym (.sym .idxSep))).seq <|
       (mcMove .left).seq <|
       mcIteCell (isSym (.tok .uOne false))
         ((mcScanR (isSym (.sym .idxEnd))).seq <|
          (mcMove .left).seq <|
          ((SymProg.writeList [.sym .idxStart, .tok .uOne false, .sym .qEnd]).toMCProg).seq <|
          (mcScanL (isSym (.sym .vMark))).seq <|
          (mcMove .left).seq <|
          (mcWhile (isSym (.tok .uOne false)) piExpBody).seq <|
          mcIteCell (isSym (.sym .flagErr))
            FlowProg.nop
            ((mcScanR (isSym (.sym .idxStart))).seq <|
             (subRemByIdx.toMCProg).seq <|
             mcIteCell (isSym (.sym .flagErr))
               FlowProg.nop
               (advancePiByIdx.seq <|
                (mcScanL (isSym (.sym .idxStart))).seq <|
                (subRemByIdx.toMCProg).seq <|
                mcIteCell (isSym (.sym .flagErr))
                  FlowProg.nop
                  (advancePiByIdx.seq <|
                   ((symEraseL (symEq (.sym .idxEnd))).toMCProg).seq <|
                   (mcScanL (isSym (.sym .vMark))).seq <|
                   (mcWriteSym (.tok .relTok false) .left).seq <|
                   mcScanR (fun x => !isSym (.tok .uOne false) x)))))
         (mcWriteSym (.sym .flagErr) .stay)).Runs
        regs T1 (pRel + 1) rF TF hF piStartPos hi tR →
      (validatePiRelStep (K := K) (bo := bo)).Runs regs T0 pRel rF TF hF
        piStartPos hi (1 + (tR + 1)) := fun hrest =>
    runs_validatePiRelStep_pos_of hs1 hcellU0 (by dsimp only [pRel, wSepPos]; omega)
      (by dsimp only [hi, hdrEndPos, pRel]; omega) hrest
  set dSep := (hdrEndPos + 1 - (pRel + 1)).toNat
  have hdSep : pRel + 1 + (dSep : ℤ) = hdrEndPos + 1 := by
    dsimp only [dSep, pRel, hdrEndPos]; omega
  have ha_s1 : (mcScanR (K := K) (bo := bo) (isSym (.sym .idxSep))).Runs regs T1 (pRel + 1)
      regs T1 (hdrEndPos + 1) piStartPos hi (dSep + 1) := by
    have hr' := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .idxSep)) regs T1 (pRel + 1) dSep
      (fun q hq => by
        rw [hT1_ge _ (by dsimp only [pRel]; omega)]; dsimp only [piRemTape_eq]
        rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [dSep, pRel, hdrEndPos] at hq ⊢; omega)]
        have hne := (hAm_clean (pRel + 1 + (q : ℤ)) (by dsimp only [pRel]; omega)
          (by dsimp only [dSep, pRel, hdrEndPos] at hq ⊢; omega)).2.1
        simp only [isSym_inl_decide, decide_eq_false_iff_not]; exact hne)
      (by rw [hdSep, hT1_ge (hdrEndPos + 1) (by dsimp only [hdrEndPos]; omega)]
          dsimp only [piRemTape_eq]
          have hm0 := tapePatch_apply_of_mem Am (hdrEndPos + 1)
            ([MCAlpha.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
              List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd]) (k := 0) (by simp)
          simpa using hm0)
    rw [hdSep] at hr'
    exact hr'.mono_band (by dsimp only [pRel, wSepPos]; omega) (by dsimp only [hi]; omega)
  have ha_s2 : (mcMove (K := K) (bo := bo) .left).Runs regs T1 (hdrEndPos + 1) regs T1
      (hdrEndPos + 2) piStartPos hi 1 := by
    have hm' := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T1 (hdrEndPos + 1)
    simp only [KTMShift.delta_left, show hdrEndPos + 1 + 1 = hdrEndPos + 2 by omega] at hm'
    exact hm'.mono_band (by dsimp only [hdrEndPos, wSepPos]; omega) (by dsimp only [hi]; omega)
  have hdSep_le : dSep ≤ toks.length + 1 := by dsimp only [dSep, pRel, hdrEndPos]; omega
  by_cases hrem0 : rem = 0
  · have hcellNotU2 : T1 (hdrEndPos + 2) ≠ .inl (.tok .uOne false) := by
      rw [hT1_ge (hdrEndPos + 2) (by dsimp only [hdrEndPos]; omega)]; dsimp only [piRemTape_eq]
      rw [show hdrEndPos + 2 = (hdrEndPos + 1) + ((1 : ℕ) : ℤ) by omega,
        tapePatch_apply_of_mem _ _ _ (by simp), hrem0, piRemList_getElem P 0 1 (Nat.zero_le P)]
      split_ifs <;> first | omega | simp
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .flagErr) .stay regs T1 (hdrEndPos + 2)
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hI := FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero (isSym (.tok .uOne false))
      ((mcScanR (isSym (.sym .idxEnd))).seq <|
       (mcMove .left).seq <|
       ((SymProg.writeList [.sym .idxStart, .tok .uOne false, .sym .qEnd]).toMCProg).seq <|
       (mcScanL (isSym (.sym .vMark))).seq <|
       (mcMove .left).seq <|
       (mcWhile (isSym (.tok .uOne false)) piExpBody).seq <|
       mcIteCell (isSym (.sym .flagErr))
         FlowProg.nop
         ((mcScanR (isSym (.sym .idxStart))).seq <|
          (subRemByIdx.toMCProg).seq <|
          mcIteCell (isSym (.sym .flagErr))
            FlowProg.nop
            (advancePiByIdx.seq <|
             (mcScanL (isSym (.sym .idxStart))).seq <|
             (subRemByIdx.toMCProg).seq <|
             mcIteCell (isSym (.sym .flagErr))
               FlowProg.nop
               (advancePiByIdx.seq <|
                ((symEraseL (symEq (.sym .idxEnd))).toMCProg).seq <|
                (mcScanL (isSym (.sym .vMark))).seq <|
                (mcWriteSym (.tok .relTok false) .left).seq <|
                mcScanR (fun x => !isSym (.tok .uOne false) x)))))
      (mcWriteSym (.sym .flagErr) .stay)
      (by rcases hc : T1 (hdrEndPos + 2) with g | v
          · simp only [isSym_inl_decide, decide_eq_false_iff_not]; intro he
            exact hcellNotU2 (by rw [hc, he])
          · rfl)
      (hw.mono_band (lo' := piStartPos) (hi' := hi)
        (by dsimp only [hdrEndPos, wSepPos]; omega) (by dsimp only [hi]; omega))
    have h1 : (10 * rem + 10 * a + 16) * C ≥ C := Nat.le_mul_of_pos_left C (by omega)
    exact ⟨regs, Function.update T1 (hdrEndPos + 2) (.inl (.sym .flagErr)), hdrEndPos + 2, _,
      rfl, rfl, hwrapTrue (ha_s1.seq (ha_s2.seq (hI.mono_band
        (by dsimp only [hdrEndPos, wSepPos]; omega) (by dsimp only [hi]; omega)))),
      Or.inr ⟨Or.inl (by omega), by dsimp only [C, P, a, rem] at *; omega,
        by dsimp only [hdrEndPos, wSepPos]; omega, by dsimp only [hi]; omega,
        Function.update_self _ _ _⟩⟩
  · have hremPos : 1 ≤ rem := by omega
    have hcellU2 : T1 (hdrEndPos + 2) = .inl (.tok .uOne false) := by
      rw [hT1_ge (hdrEndPos + 2) (by dsimp only [hdrEndPos]; omega)]; dsimp only [piRemTape_eq]
      rw [show hdrEndPos + 2 = (hdrEndPos + 1) + ((1 : ℕ) : ℤ) by omega,
        tapePatch_apply_of_mem _ _ _ (by simp), piRemList_getElem P rem 1 (by omega)]
      split_ifs <;> first | contradiction | omega | rfl
    have hb1 : (mcScanR (K := K) (bo := bo) (isSym (.sym .idxEnd))).Runs regs T1 (hdrEndPos + 2)
        regs T1 (hdrEndPos + (P : ℤ) + 2) piStartPos hi (P + 1) := by
      have hr' := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.sym .idxEnd)) regs T1 (hdrEndPos + 2) P
        (fun q hq => by
          rw [hT1_ge _ (by dsimp only [hdrEndPos]; omega)]; dsimp only [piRemTape_eq]
          rw [show hdrEndPos + 2 + (q : ℤ) = (hdrEndPos + 1) + ((q + 1 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega),
            piRemList_getElem P rem (q + 1) (by omega)]
          split_ifs <;> first | omega | simp)
        (by rw [hT1_ge _ (by dsimp only [hdrEndPos]; omega)]; dsimp only [piRemTape_eq]
            rw [show hdrEndPos + 2 + (P : ℤ) = (hdrEndPos + 1) + ((P + 1 : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp; omega),
              piRemList_getElem P rem (P + 1) (by omega)]
            split_ifs <;> first | contradiction | omega | simp)
      rw [show hdrEndPos + 2 + (P : ℤ) = hdrEndPos + (P : ℤ) + 2 by omega] at hr'
      exact hr'.mono_band (by dsimp only [hdrEndPos, wSepPos]; omega) (by dsimp only [hi]; omega)
    have hb2 : (mcMove (K := K) (bo := bo) .left).Runs regs T1 (hdrEndPos + (P : ℤ) + 2)
        regs T1 idxPos piStartPos hi 1 := by
      have hm' := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
        .rZero .left regs T1 (hdrEndPos + (P : ℤ) + 2)
      simp only [KTMShift.delta_left,
        show hdrEndPos + (P : ℤ) + 2 + 1 = idxPos by dsimp only [idxPos]; omega] at hm'
      exact hm'.mono_band (by dsimp only [hdrEndPos, wSepPos]; omega)
        (by dsimp only [hi, idxPos]; omega)
    have hb3 : ((SymProg.writeList [.sym .idxStart, .tok .uOne false, .sym .qEnd]).toMCProg
        (K := K) (bo := bo)).Runs regs T1 idxPos regs (mkIdxTape T1 idxPos 1) (idxPos + 3)
        piStartPos hi 3 := by
      have hw := SymProg.runs_writeList [.sym .idxStart, .tok .uOne false, .sym .qEnd]
        (piRemTape Am hdrEndPos P rem) idxPos
      have hlift := SymProg.runs_toMCProg_patch (K := K) (bo := bo) _
        (le_refl idxPos) (by simp) hw regs T1
        (fun i hi1 _ => hT1_ge i (by dsimp only [idxPos, hdrEndPos] at hi1; omega))
      simpa [mkIdxTape_eq] using hlift.mono_band (lo' := piStartPos) (hi' := hi)
        (by dsimp only [idxPos, hdrEndPos, wSepPos]; omega) (by simp [hi, idxPos]; omega)
    have hmk1_ge : ∀ i : ℤ, wSepPos ≤ i →
        mkIdxTape T1 idxPos 1 i = .inl (piIdxTape Am hdrEndPos P rem 1 i) :=
      fun _ hi' => mkIdxTape_ge hT1_ge hi'
    set dVM := (idxPos + 3 - pRel).toNat
    have hdVM : idxPos + 3 - (dVM : ℤ) = pRel := by dsimp only [dVM, idxPos, pRel, hdrEndPos]; omega
    have hb4 : (mcScanL (K := K) (bo := bo) (isSym (.sym .vMark))).Runs regs
        (mkIdxTape T1 idxPos 1) (idxPos + 3) regs (mkIdxTape T1 idxPos 1) pRel
        piStartPos hi (dVM + 1) := by
      have hr' := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.sym .vMark)) regs (mkIdxTape T1 idxPos 1) (idxPos + 3) dVM
        (fun q hq => by
          set i := idxPos + 3 - (q : ℤ)
          rw [hmk1_ge i (by dsimp only [i, pRel, dVM] at hq ⊢; omega)]
          by_cases hlt1 : i < hdrEndPos + 1
          · dsimp only [piIdxTape_eq, piRemTape_eq]
            rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [idxPos] at *; omega),
              tapePatch_apply_of_lt _ _ _ hlt1]
            dsimp only [Am]; rw [Function.update_of_ne (by omega)]
            by_cases hE : i = hdrEndPos
            · rw [hE, hAhdrEnd]; simp
            · set idx := (i - (wSepPos + 1)).toNat
              have hidx_lt : idx < toks.length := by
                dsimp only [idx, i, hdrEndPos] at hlt1 hE ⊢; omega
              rw [show i = wSepPos + 1 + (idx : ℤ) by dsimp only [idx, i, pRel] at *; omega,
                hAtok idx hidx_lt]
              simp
          · by_cases hlt2 : i < idxPos
            · dsimp only [piIdxTape_eq, piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ hlt2]
              set u := (i - (hdrEndPos + 1)).toNat
              rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by dsimp only [idxPos] at hlt2; simp; omega),
                piRemList_getElem P rem u (by omega)]
              split_ifs <;> simp
            · by_cases hlt3 : i < idxPos + 3
              · dsimp only [piIdxTape_eq]
                set u := (i - idxPos).toNat
                rw [show i = idxPos + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _ (by simp; omega), piIdxList_getElem 1 u]
                split_ifs <;> simp
              · dsimp only [piIdxTape_eq, piRemTape_eq]
                rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                  tapePatch_apply_of_ge _ _ _ (by dsimp only [idxPos] at hlt2 ⊢; simp; omega)]
                dsimp only [Am]
                rw [Function.update_of_ne
                    (by dsimp only [pRel, idxPos, hdrEndPos] at hlt2 ⊢; omega),
                  hAbl i (by dsimp only [idxPos] at hlt2; omega)]
                simp)
        (by rw [hdVM, hmk1_ge pRel (by dsimp only [pRel]; omega)]; dsimp only [piIdxTape_eq,
          piRemTape_eq]
            rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [pRel, idxPos, hdrEndPos]; omega),
              tapePatch_apply_of_lt _ _ _ (by dsimp only [pRel, hdrEndPos]; omega)]
            simp [Am])
      rw [hdVM] at hr'
      exact hr'.mono_band (by dsimp only [pRel, wSepPos]; omega) (by dsimp only [hi, idxPos]; omega)
    have hb5 : (mcMove (K := K) (bo := bo) .left).Runs regs (mkIdxTape T1 idxPos 1) pRel regs
        (mkIdxTape T1 idxPos 1) (pRel + 1) piStartPos hi 1 := by
      have hm' := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
        .rZero .left regs (mkIdxTape T1 idxPos 1) pRel
      simp only [KTMShift.delta_left] at hm'
      exact hm'.mono_band (by dsimp only [pRel, wSepPos]; omega)
        (by dsimp only [hi, hdrEndPos, pRel]; omega)
    obtain ⟨TE, hE, tE, hrunE, hresE⟩ :=
      runs_piArityExpLoop (K := K) (bo := bo) regs T0 T1
        (piStartPos := piStartPos) (wSepPos := wSepPos) (hdrEndPos := hdrEndPos) (pRel := pRel)
        (toks := toks) (P := P) (rem := rem) (m := m) (a := a) (posV := posV)
        (relOff := vocabRelPos τ r)
        (by dsimp only [wSepPos]; omega) rfl rfl rfl rfl hm haPos
        (by omega) (by omega) hADom hAtok hAhdrEnd hAbl htokU htokAfterA_neU'
        hAm_mU hAm_afterM hAm_clean hT1_ge hT1_lt
        a (le_refl a) 1 (le_refl 1) hremPos (Or.inl rfl)
    simp only [Nat.sub_self, Nat.cast_zero, add_zero, one_mul] at hrunE hresE
    have hdVM_le : dVM ≤ toks.length + P + 6 := by dsimp only [dVM, pRel, idxPos, hdrEndPos]; omega
    rcases hresE with ⟨hblkLe, htE, rfl, rfl⟩ | ⟨hremLtB, htE, hloEE, hhiEE, herrEE⟩
    · rw [← hblkEq] at hrunE htE hblkLe
      have hcellNotErr : mkIdxTape T1 idxPos blk (pRel + 1 + (a : ℤ)) ≠ .inl (.sym .flagErr) := by
        dsimp only [mkIdxTape_eq]
        rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [pRel, idxPos, hdrEndPos]; omega),
          hT1_ge _ (by dsimp only [pRel]; omega)]
        dsimp only [piRemTape_eq]
        rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [pRel, hdrEndPos]; omega)]
        have hne := (hAm_clean (pRel + 1 + (a : ℤ)) (by dsimp only [pRel]; omega)
          (by dsimp only [pRel, hdrEndPos]; omega)).2.2.2.2.1
        intro hc; exact hne (Sum.inl.inj hc)
      obtain ⟨rFin, TFin, hFin, tAdv, hr0, hr1, hrunAdv, hresAdv⟩ :=
        runs_piPosAdvanceBoth (K := K) (bo := bo) regs T T1 (a := a) (pos := pos)
          (blk := blk) (posV := posV) (relOff := vocabRelPos τ r) hP hblkPos hpos hblkLe
          (by omega) hSave htokRel htokU htokAfterA_neU'
          (fun i h1 h2 => ⟨(hAm_clean i h1 h2).2.2.1, (hAm_clean i h1 h2).2.2.2.2.1⟩)
          hT1_ge hT1_lt
      have hI1 := FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero (isSym (.sym .flagErr))
        FlowProg.nop _
        (by rcases hc : mkIdxTape T1 idxPos blk (pRel + 1 + (a : ℤ)) with g | v
            · simp only [isSym_inl_decide, decide_eq_false_iff_not]; intro he
              exact hcellNotErr (by rw [hc, he])
            · rfl)
        hrunAdv
      have hIO := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero (isSym (.tok .uOne false)) _
        (mcWriteSym (.sym .flagErr) .stay) (by rw [hcellU2]; simp)
        (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hrunE.seq (hI1.mono_band
          (by omega)
          (by dsimp only [hi, hdrEndPos]; omega))))))))
      have htot := hwrapTrue (ha_s1.seq (ha_s2.seq (hIO.mono_band
        (by dsimp only [hdrEndPos, wSepPos]; omega) (by dsimp only [hi]; omega))))
      rcases hresAdv with ⟨h2b, htAdv, rfl, rfl, hSaveF⟩ | ⟨hremLt2, htAdv, hloF, hhiF, herrF⟩
      · refine ⟨rFin, _, _, _, hr0, hr1, htot,
          Or.inl ⟨h2b, fun h => absurd h (by omega), ?_, rfl,
            by rw [hvrSucc]; dsimp only [wSepPos, P]; omega, hSaveF⟩⟩
        have hbound : (8 * blk + 9 * a + 10) * C ≤ (20 * blk + 10 * (1 + a)) * C :=
          Nat.mul_le_mul_right C (by omega)
        have hexp : (8 * blk + 9 * a + 10) * C =
            (4 * blk + 9 * a) * C + (4 * blk + 6) * C + 4 * C := by ring
        dsimp only [C, P, a, rem] at *
        omega
      · refine ⟨rFin, TFin, hFin, _, hr0, hr1, htot, Or.inr ⟨Or.inl hremLt2, ?_, hloF, hhiF, herrF⟩⟩
        have hle : (4 * blk + 9 * a) * C ≤ (4 * rem + 9 * a) * C :=
          Nat.mul_le_mul_right C (by omega)
        have hbound : (7 * rem + 9 * a + 10) * C ≤ (10 * rem + 10 * a + 16) * C :=
          Nat.mul_le_mul_right C (by omega)
        have hexp : (7 * rem + 9 * a + 10) * C =
            (4 * rem + 9 * a) * C + (3 * rem + 6) * C + 4 * C := by ring
        dsimp only [C, P, a, rem] at *
        omega
    · have hI1 := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero (isSym (.sym .flagErr))
        FlowProg.nop
        ((mcScanR (isSym (.sym .idxStart))).seq <|
         (subRemByIdx.toMCProg).seq <|
         mcIteCell (isSym (.sym .flagErr)) FlowProg.nop
           (advancePiByIdx.seq <| (mcScanL (isSym (.sym .idxStart))).seq <|
            (subRemByIdx.toMCProg).seq <| mcIteCell (isSym (.sym .flagErr)) FlowProg.nop
              (advancePiByIdx.seq <| ((symEraseL (symEq (.sym .idxEnd))).toMCProg).seq <|
               (mcScanL (isSym (.sym .vMark))).seq <|
               (mcWriteSym (.tok .relTok false) .left).seq <|
               mcScanR (fun x => !isSym (.tok .uOne false) x))))
        (by rw [herrEE]; simp) (FlowProg.runs_nop regs TE hE)
      have hIO := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero (isSym (.tok .uOne false)) _
        (mcWriteSym (.sym .flagErr) .stay) (by rw [hcellU2]; simp)
        (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hrunE.seq
          (hI1.mono_band (by omega) (by omega))))))))
      have htot := hwrapTrue (ha_s1.seq (ha_s2.seq (hIO.mono_band
        (by dsimp only [hdrEndPos, wSepPos]; omega) (by dsimp only [hi]; omega))))
      refine ⟨regs, TE, hE, _, rfl, rfl, htot,
        Or.inr ⟨Or.inl (by omega), ?_, hloEE, hhiEE, herrEE⟩⟩
      have hbound : (7 * rem + 9 * a + 11) * C ≤ (10 * rem + 10 * a + 16) * C :=
        Nat.mul_le_mul_right C (by omega)
      have hexp : (7 * rem + 9 * a + 11) * C = (7 * rem + 9 * a + 7) * C + 4 * C := by ring
      dsimp only [C, P, a, rem] at *
      omega

end ValidatePiPos

end Papers.arxiv_2502_12939
