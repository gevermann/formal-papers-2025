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

public import Papers.arxiv_2502_12939.ModelCheckingValStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arity-Exponentiation Loop for `validatePi` (`ModelCheckingValExp`)

This module factors the inner exponentiation loop `runs_piArityExpLoop` (computing `m^a` via
repeated `mulIdxByDom`) and shared index-tape lemmas (`mkIdxTape`, `mkIdxTape_ge`,
`piIdxTape_noMarks`) used by `ModelCheckingValPos`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section ValidatePiExp

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- Loop body multiplying the index tally by `m` for one `.uOne` token of the relation arity. -/
abbrev piExpBody : MCProg K bo :=
  (mcWriteSym (.sym .copyMark) .left).seq <|
  (mcScanR (isSym (.sym .idxStart))).seq <|
  (mulIdxByDom.toMCProg).seq <|
  mcIteCell (isSym (.sym .flagErr))
    FlowProg.nop
    ((mcScanL (isSym (.sym .copyMark))).seq <|
     mcWriteSym (.tok .uOne false) .left)

/-- Patch `[idxStart, uOne^cur, qEnd]` onto `T1` starting at `idxPos`. -/
abbrev mkIdxTape (T1 : ℤ → MCAlpha ⊕ K) (idxPos : ℤ) (cur : ℕ) : ℤ → MCAlpha ⊕ K :=
  tapePatch T1 idxPos
    (([MCAlpha.sym .idxStart] ++ List.replicate cur (MCAlpha.tok .uOne false) ++
      [MCAlpha.sym .qEnd]).map Sum.inl)

omit [Semiring K] in
theorem mkIdxTape_eq (T1 : ℤ → MCAlpha ⊕ K) (idxPos : ℤ) (cur : ℕ) :
    mkIdxTape T1 idxPos cur =
      tapePatch T1 idxPos
        (([MCAlpha.sym .idxStart] ++ List.replicate cur (MCAlpha.tok .uOne false) ++
          [MCAlpha.sym .qEnd]).map Sum.inl) := rfl

omit [Semiring K] in
theorem mkIdxTape_ge {T1 : ℤ → MCAlpha ⊕ K} {A : ℤ → MCAlpha} {wSepPos hdrEndPos : ℤ}
    {P rem cur : ℕ}
    (hT1_ge : ∀ i : ℤ, wSepPos ≤ i → T1 i = .inl (piRemTape A hdrEndPos P rem i))
    {i : ℤ} (hi' : wSepPos ≤ i) :
    mkIdxTape T1 (hdrEndPos + (P : ℤ) + 3) cur i = .inl (piIdxTape A hdrEndPos P rem cur i) := by
  set idxPos := hdrEndPos + (P : ℤ) + 3
  dsimp only [mkIdxTape, piIdxTape_eq]
  set l : List MCAlpha :=
    [MCAlpha.sym .idxStart] ++ List.replicate cur (.tok .uOne false) ++ [.sym .qEnd]
  have hlen : l.length = cur + 2 := by simp [l]
  have hlenM : (l.map (Sum.inl (β := K))).length = cur + 2 := by simp [hlen]
  change tapePatch T1 idxPos (l.map Sum.inl) i =
    .inl (tapePatch (piRemTape A hdrEndPos P rem) idxPos l i)
  by_cases hlt : i < idxPos
  · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]; exact hT1_ge i hi'
  · by_cases hmem : i < idxPos + ((cur + 2 : ℕ) : ℤ)
    · set u := (i - idxPos).toNat
      have hu : u < l.length := by rw [hlen]; omega
      have huM : u < (l.map (Sum.inl (β := K))).length := by rw [hlenM]; omega
      rw [show i = idxPos + (u : ℤ) by omega,
        tapePatch_apply_of_mem T1 idxPos (l.map Sum.inl) huM,
        tapePatch_apply_of_mem _ idxPos l hu, List.getElem_map]
    · rw [tapePatch_apply_of_ge T1 idxPos (l.map Sum.inl) (by rw [hlenM]; omega),
        tapePatch_apply_of_ge _ idxPos l (by rw [hlen]; omega)]
      exact hT1_ge i hi'

theorem piIdxTape_noMarks {A : ℤ → MCAlpha} {wSepPos hdrEndPos pRel : ℤ}
    {toks : List HdrTok} {P rem' blk : ℕ}
    (hhdr : hdrEndPos = wSepPos + (toks.length : ℤ) + 1)
    (hrem' : rem' ≤ P)
    (hAwSep : A wSepPos = .sym .wSep)
    (hAtok : ∀ q : ℕ, (hq : q < toks.length) →
      A (wSepPos + 1 + (q : ℤ)) = .tok (toks[q]'hq) false)
    (hAhdrEnd : A hdrEndPos = .sym .hdrEnd) :
    let Am := Function.update A pRel (.sym .vMark)
    let idxPos := hdrEndPos + (P : ℤ) + 3
    ∀ i : ℤ, wSepPos ≤ i → i ≤ idxPos + (blk : ℤ) + 1 →
      piIdxTape Am hdrEndPos P rem' blk i ≠ .sym .piMark ∧
      piIdxTape Am hdrEndPos P rem' blk i ≠ .sym .uMark := by
  dsimp only
  set Am := Function.update A pRel (.sym .vMark)
  set idxPos := hdrEndPos + (P : ℤ) + 3
  intro i hi1 hi2
  by_cases hlt1 : i < hdrEndPos + 1
  · dsimp only [piIdxTape_eq, piRemTape_eq]
    rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ hlt1]
    dsimp only [Am]
    by_cases h1 : i = pRel
    · rw [h1, Function.update_self]; exact ⟨by simp, by simp⟩
    · rw [Function.update_of_ne h1]
      by_cases hW : i = wSepPos
      · rw [hW, hAwSep]; exact ⟨by simp, by simp⟩
      · by_cases hE : i = hdrEndPos
        · rw [hE, hAhdrEnd]; exact ⟨by simp, by simp⟩
        · set q := (i - (wSepPos + 1)).toNat
          have hq : q < toks.length := by omega
          rw [show i = wSepPos + 1 + (q : ℤ) by omega, hAtok q hq]
          exact ⟨by simp, by simp⟩
  · by_cases hlt2 : i < idxPos
    · dsimp only [piIdxTape_eq, piRemTape_eq]; rw [tapePatch_apply_of_lt _ _ _ hlt2]
      set u := (i - (hdrEndPos + 1)).toNat
      have hu : u < ([MCAlpha.sym .idxSep] ++ List.replicate rem' (MCAlpha.tok .uOne false) ++
          List.replicate (P - rem') (MCAlpha.sym .pad) ++ [MCAlpha.sym .idxEnd]).length := by
        dsimp only [u, idxPos] at hlt2 ⊢; simp; omega
      rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
        tapePatch_apply_of_mem _ _ _ hu, piRemList_getElem P rem' u hrem']
      split_ifs <;> exact ⟨by simp, by simp⟩
    · dsimp only [piIdxTape_eq]
      set u := (i - idxPos).toNat
      rw [show i = idxPos + (u : ℤ) by omega,
        tapePatch_apply_of_mem _ _ _ (by simp; omega), piIdxList_getElem blk u]
      split_ifs <;> exact ⟨by simp, by simp⟩

/-- Inner exponent loop multiplying `cur` by `m` for `k` remaining `.uOne` tokens in `uOne^a`. -/
theorem runs_piArityExpLoop (regs : MCReg → K) (T0 T1 : ℤ → MCAlpha ⊕ K)
    {A : ℤ → MCAlpha} {piStartPos wSepPos hdrEndPos pRel : ℤ}
    {toks : List HdrTok} {P rem m a posV relOff : ℕ}
    (_hlo : piStartPos ≤ wSepPos) (hws : wSepPos = piStartPos + (P : ℤ) + 1)
    (hhdr : hdrEndPos = wSepPos + (toks.length : ℤ) + 1)
    (hpRel : pRel = wSepPos + 1 + ((posV + 1 + relOff : ℕ) : ℤ))
    (hposV : posV = 1 + m) (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hposNext : posV + 1 + relOff + 1 + a < toks.length)
    (hremP : rem ≤ P)
    (hADom : A (wSepPos + 1) = .tok .domStart false)
    (hAtok : ∀ q : ℕ, (hq : q < toks.length) →
      A (wSepPos + 1 + (q : ℤ)) = .tok (toks[q]'hq) false)
    (hAhdrEnd : A hdrEndPos = .sym .hdrEnd)
    (hAbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (htokU : ∀ j : ℕ, (hj : j < a) → toks[posV + 1 + relOff + 1 + j]'(by omega) = .uOne)
    (htokAfterA_neU : toks[posV + 1 + relOff + 1 + a]'hposNext ≠ .uOne)
    (hAm_mU : ∀ j' : ℕ, j' < m →
      Function.update A pRel (.sym .vMark) (wSepPos + 2 + (j' : ℤ)) = .tok .uOne false)
    (hAm_afterM : Function.update A pRel (.sym .vMark) (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hAm_clean : ∀ i : ℤ, wSepPos < i → i ≤ hdrEndPos →
      Function.update A pRel (.sym .vMark) i ≠ .sym .wSep ∧
      Function.update A pRel (.sym .vMark) i ≠ .sym .idxSep ∧
      Function.update A pRel (.sym .vMark) i ≠ .sym .idxStart ∧
      Function.update A pRel (.sym .vMark) i ≠ .sym .varMark ∧
      Function.update A pRel (.sym .vMark) i ≠ .sym .flagErr ∧
      (wSepPos + 1 < i → Function.update A pRel (.sym .vMark) i ≠ .tok .domStart false))
    (hT1_ge : ∀ i : ℤ, wSepPos ≤ i →
      T1 i = .inl (piRemTape (Function.update A pRel (.sym .vMark)) hdrEndPos P rem i))
    (hT1_lt : ∀ i : ℤ, i < wSepPos → T1 i = T0 i) :
    let idxPos := hdrEndPos + (P : ℤ) + 3
    let hi := hdrEndPos + 3 * (P : ℤ) + 6
    let C := 20 * (P + toks.length + 1) + 80
    ∀ (k : ℕ) (_hk : k ≤ a) (cur : ℕ) (_hcur1 : 1 ≤ cur) (_hcurR : cur ≤ rem)
      (_hcurM : cur = 1 ∨ 2 ≤ m),
      let done := a - k
      ∃ (TE : ℤ → MCAlpha ⊕ K) (hE : ℤ) (tE : ℕ),
        (mcWhile (K := K) (bo := bo) (isSym (.tok .uOne false)) piExpBody).Runs
          regs (mkIdxTape T1 idxPos cur) (pRel + 1 + (done : ℤ)) regs TE hE piStartPos hi tE ∧
        ((cur * m ^ k ≤ rem ∧
          tE + 4 * cur * C ≤ (4 * (cur * m ^ k) + 9 * k) * C + 1 ∧
          TE = mkIdxTape T1 idxPos (cur * m ^ k) ∧ hE = pRel + 1 + (a : ℤ)) ∨
         (rem < cur * m ^ k ∧
          tE + 4 * cur * C ≤ (7 * rem + 9 * k + 7) * C ∧
          piStartPos ≤ hE ∧ hE ≤ hi ∧ TE hE = .inl (.sym .flagErr))) := by
  dsimp only
  set Am := Function.update A pRel (.sym .vMark)
  set idxPos := hdrEndPos + (P : ℤ) + 3
  set hi := hdrEndPos + 3 * (P : ℤ) + 6
  set C := 20 * (P + toks.length + 1) + 80
  have hmkIdx_ge (cur : ℕ) {i : ℤ} (hi' : wSepPos ≤ i) :
      mkIdxTape T1 idxPos cur i = .inl (piIdxTape Am hdrEndPos P rem cur i) :=
    mkIdxTape_ge hT1_ge hi'
  have hmkIdx_lt (cur : ℕ) {i : ℤ} (hi' : i < wSepPos) : mkIdxTape T1 idxPos cur i = T0 i := by
    dsimp only [mkIdxTape]
    rw [tapePatch_apply_of_lt _ _ _ (by dsimp only [idxPos]; omega), hT1_lt i hi']
  intro k
  induction k with
  | zero =>
    intro _ cur hcur1 hcurR _
    simp only [Nat.sub_zero, pow_zero, mul_one, mul_zero, add_zero]
    have hcellEnd : mkIdxTape T1 idxPos cur (pRel + 1 + (a : ℤ)) ≠ .inl (.tok .uOne false) := by
      rw [hmkIdx_ge cur (by omega)]; dsimp only [piIdxTape_eq, piRemTape_eq]
      rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ (by omega)]
      dsimp only [Am]; rw [Function.update_of_ne (by omega)]
      have hidx : pRel + 1 + (a : ℤ) =
          wSepPos + 1 + ((posV + 1 + relOff + 1 + a : ℕ) : ℤ) := by omega
      rw [hidx, hAtok _ hposNext]
      intro hc; exact htokAfterA_neU (MCAlpha.tok.inj (Sum.inl.inj hc)).1
    exact ⟨mkIdxTape T1 idxPos cur, pRel + 1 + (a : ℤ), 1,
      (FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .uOne false)) piExpBody regs (mkIdxTape T1 idxPos cur)
        (pRel + 1 + (a : ℤ))
        (by rcases hc : mkIdxTape T1 idxPos cur (pRel + 1 + (a : ℤ)) with g | v
            · simp only [isSym_inl_decide, decide_eq_false_iff_not]; intro he
              exact hcellEnd (by rw [hc, he])
            · rfl)).mono_band (by omega) (by dsimp only [hi]; omega),
      Or.inl ⟨hcurR, by omega, rfl, rfl⟩⟩
  | succ k ih =>
    intro hk cur hcur1 hcurR hcurM
    set done := a - (k + 1)
    have hdone_lt : done < a := by omega
    set pC := pRel + 1 + (done : ℤ)
    have hpC_lt : pC < hdrEndPos := by omega
    have hpC_gt : wSepPos + 1 < pC := by omega
    have hcellU' : mkIdxTape T1 idxPos cur pC = .inl (.tok .uOne false) := by
      rw [hmkIdx_ge cur (by omega)]; dsimp only [piIdxTape_eq, piRemTape_eq]
      rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ (by omega)]
      dsimp only [Am]; rw [Function.update_of_ne (by omega)]
      have hidx : pC = wSepPos + 1 + ((posV + 1 + relOff + 1 + done : ℕ) : ℤ) := by omega
      rw [hidx, hAtok _ (by omega), htokU done hdone_lt]
    set Ac := Function.update Am pC (.sym .copyMark)
    set Tc := Function.update (mkIdxTape T1 idxPos cur) pC (.inl (.sym .copyMark))
    have hTc_ge : ∀ i : ℤ, wSepPos ≤ i →
        Tc i = .inl (piIdxTape Ac hdrEndPos P rem cur i) := by
      intro i hi'
      dsimp only [Tc]
      by_cases h1 : i = pC
      · rw [h1, Function.update_self]; dsimp only [piIdxTape_eq, piRemTape_eq]
        rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ (by omega)]
        simp [Ac]
      · rw [Function.update_of_ne h1, hmkIdx_ge cur hi']; congr 1
        dsimp only [piIdxTape_eq, piRemTape_eq]
        by_cases hltI : i < idxPos
        · rw [tapePatch_apply_of_lt _ _ _ hltI, tapePatch_apply_of_lt _ _ _ hltI]
          by_cases hltR : i < hdrEndPos + 1
          · rw [tapePatch_apply_of_lt _ _ _ hltR, tapePatch_apply_of_lt _ _ _ hltR]
            dsimp only [Ac]; rw [Function.update_of_ne h1]
          · set l : List MCAlpha :=
              [MCAlpha.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
                List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd]
            by_cases hmem : i < hdrEndPos + 1 + (l.length : ℤ)
            · set u := (i - (hdrEndPos + 1)).toNat
              rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by omega),
                tapePatch_apply_of_mem _ _ _ (by omega)]
            · rw [tapePatch_apply_of_ge _ _ _ (by omega),
                tapePatch_apply_of_ge _ _ _ (by omega)]
              dsimp only [Ac]; rw [Function.update_of_ne h1]
        · set lI : List MCAlpha :=
            [MCAlpha.sym .idxStart] ++ List.replicate cur (.tok .uOne false) ++ [.sym .qEnd]
          have hlenI : lI.length = cur + 2 := by simp [lI]
          by_cases hmemI : i < idxPos + (lI.length : ℤ)
          · set u := (i - idxPos).toNat
            rw [show i = idxPos + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by omega),
              tapePatch_apply_of_mem _ _ _ (by omega)]
          · have hgeR : hdrEndPos + 1 + (([MCAlpha.sym .idxSep] ++
                List.replicate rem (MCAlpha.tok .uOne false) ++
                List.replicate (P - rem) (MCAlpha.sym .pad) ++
                [MCAlpha.sym .idxEnd]).length : ℤ) ≤ i := by
              simp only [List.length_append, List.length_cons, List.length_nil,
                List.length_replicate]
              dsimp only [idxPos] at hltI; omega
            rw [tapePatch_apply_of_ge _ _ lI (by dsimp only [idxPos] at hmemI ⊢; omega),
              tapePatch_apply_of_ge _ _ lI (by dsimp only [idxPos] at hmemI ⊢; omega),
              tapePatch_apply_of_ge _ _ _ hgeR, tapePatch_apply_of_ge _ _ _ hgeR]
            dsimp only [Ac]; rw [Function.update_of_ne h1]
    have he1 : (mcWriteSym (K := K) (bo := bo) (.sym .copyMark) .left).Runs regs
        (mkIdxTape T1 idxPos cur) pC regs Tc (pC + 1) piStartPos hi 1 := by
      have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (.sym .copyMark) .left regs (mkIdxTape T1 idxPos cur) pC
      simp only [KTMShift.delta_left] at hw
      exact hw.mono_band (by omega) (by dsimp only [hi]; omega)
    set dIdx := (idxPos - (pC + 1)).toNat
    have hdIdx : pC + 1 + (dIdx : ℤ) = idxPos := by dsimp only [dIdx, idxPos]; omega
    have he2 : (mcScanR (K := K) (bo := bo) (isSym (.sym .idxStart))).Runs regs Tc (pC + 1)
        regs Tc idxPos piStartPos hi (dIdx + 1) := by
      have hr' := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.sym .idxStart)) regs Tc (pC + 1) dIdx
        (fun q hq => by
          set i := pC + 1 + (q : ℤ)
          rw [hTc_ge i (by omega)]
          dsimp only [piIdxTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
          dsimp only [piRemTape_eq]
          by_cases hltR : i < hdrEndPos + 1
          · rw [tapePatch_apply_of_lt _ _ _ hltR]; dsimp only [Ac]
            rw [Function.update_of_ne (by omega)]
            have hne := (hAm_clean i (by omega) (by omega)).2.2.1
            simp [hne]
          · set u := (i - (hdrEndPos + 1)).toNat
            rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by dsimp only [idxPos] at *; simp; omega),
              piRemList_getElem P rem u hremP]
            split_ifs <;> simp)
        (by rw [hdIdx, hTc_ge idxPos (by dsimp only [idxPos]; omega)]; dsimp only [piIdxTape_eq]
            have hm0 := tapePatch_apply_of_mem (piRemTape Ac hdrEndPos P rem) idxPos
              ([MCAlpha.sym .idxStart] ++ List.replicate cur (.tok .uOne false) ++
                [.sym .qEnd]) (k := 0) (by simp)
            simpa [idxPos] using hm0)
      rw [hdIdx] at hr'; exact hr'.mono_band (by omega) (by dsimp only [hi, idxPos]; omega)
    have hAc_dom : Ac (wSepPos + 1) = .tok .domStart false := by
      dsimp only [Ac, Am]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hADom]
    have hAc_mU : ∀ j' : ℕ, j' < m → Ac (wSepPos + 2 + (j' : ℤ)) = .tok .uOne false := by
      intro j' hj'; dsimp only [Ac]
      rw [Function.update_of_ne (by omega), hAm_mU j' hj']
    have hAc_afterM : Ac (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false := by
      dsimp only [Ac]; rw [Function.update_of_ne (by omega)]; exact hAm_afterM
    have hAc_bl : ∀ i : ℤ, hdrEndPos < i → Ac i = MCAlpha.blank := fun i hi' => by
      dsimp only [Ac, Am]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hAbl i hi']
    have hAc_clean : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
        Ac i ≠ .tok .domStart false ∧ Ac i ≠ .sym .idxSep ∧ Ac i ≠ .sym .idxStart ∧
        Ac i ≠ .sym .varMark ∧ Ac i ≠ .sym .flagErr := by
      intro i hi1 hi2; dsimp only [Ac]
      by_cases h1 : i = pC
      · rw [h1, Function.update_self]; exact ⟨by simp, by simp, by simp, by simp, by simp⟩
      · rw [Function.update_of_ne h1]
        have hc := hAm_clean i (by omega) hi2
        exact ⟨hc.2.2.2.2.2 hi1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
    obtain ⟨AMul, hMul, tMul, htMul, hrunMul, hresMul⟩ :=
      runs_mulIdxByDom hm hremP hcur1 hcurR (by omega)
        hAc_dom hAc_mU hAc_afterM hAc_bl hAc_clean
    have hhiM_le : idxPos + (cur : ℤ) + (rem : ℤ) + 3 ≤ hi := by
      dsimp only [hi, idxPos]; omega
    have hrunMulM := (SymProg.runs_toMCProg (K := K) (bo := bo) mulIdxByDom hrunMul regs Tc
      (fun i hi1 _ => hTc_ge i (by omega))).mono_band (lo' := piStartPos) (hi' := hi)
      (by omega) hhiM_le
    rcases hresMul with ⟨hcmLe, rfl, rfl⟩ | ⟨hremLtM, hloEM, hhiEM, herrEM⟩
    · set Tc' := fun i => if wSepPos + 1 ≤ i ∧ i ≤ idxPos + (cur : ℤ) + (rem : ℤ) + 3 then
          .inl (piIdxTape Ac hdrEndPos P rem (cur * m) i) else Tc i
      have hTc'_ge : ∀ i : ℤ, wSepPos ≤ i →
          Tc' i = .inl (piIdxTape Ac hdrEndPos P rem (cur * m) i) := by
        intro i hi'
        dsimp only [Tc']
        by_cases hband : wSepPos + 1 ≤ i ∧ i ≤ idxPos + (cur : ℤ) + (rem : ℤ) + 3
        · rw [ite_eq_left_iff.mpr (fun h => absurd hband h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hband), hTc_ge i hi']
          congr 1; dsimp only [piIdxTape_eq]
          rcases lt_or_ge i (wSepPos + 1) with hltW | hgtW
          · rw [tapePatch_apply_of_lt _ _ _ (by omega),
              tapePatch_apply_of_lt _ _ _ (by omega)]
          · have hgt : idxPos + (cur : ℤ) + (rem : ℤ) + 3 < i := by omega
            rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
              tapePatch_apply_of_ge _ _ _ (by simp; omega)]
      set dCM := (idxPos - pC).toNat
      have hdCM : idxPos - (dCM : ℤ) = pC := by dsimp only [dCM, idxPos]; omega
      have he4a : (mcScanL (K := K) (bo := bo) (isSym (.sym .copyMark))).Runs regs Tc'
          idxPos regs Tc' pC piStartPos hi (dCM + 1) := by
        have hr' := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym .copyMark)) regs Tc' idxPos dCM
          (fun q hq => by
            set i := idxPos - (q : ℤ)
            rw [hTc'_ge i (by omega)]
            cases q with
            | zero =>
              simp only [i, Nat.cast_zero, sub_zero]; dsimp only [piIdxTape_eq]
              have hm0 := tapePatch_apply_of_mem (piRemTape Ac hdrEndPos P rem) idxPos
                ([MCAlpha.sym .idxStart] ++ List.replicate (cur * m) (.tok .uOne false) ++
                  [.sym .qEnd]) (k := 0) (by simp)
              simp only [Nat.cast_zero, add_zero] at hm0
              rw [show hdrEndPos + (P : ℤ) + 3 = idxPos from rfl, hm0]; simp
            | succ q' =>
              dsimp only [piIdxTape_eq]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
              dsimp only [piRemTape_eq]
              by_cases hltR : i < hdrEndPos + 1
              · rw [tapePatch_apply_of_lt _ _ _ hltR]; dsimp only [Ac]
                rw [Function.update_of_ne (by omega)]
                dsimp only [Am]
                by_cases h1 : i = pRel
                · rw [h1, Function.update_self]; simp
                · rw [Function.update_of_ne h1]
                  by_cases hE : i = hdrEndPos
                  · rw [hE, hAhdrEnd]; simp
                  · set idx := (i - (wSepPos + 1)).toNat
                    have hidx_lt : idx < toks.length := by omega
                    rw [show i = wSepPos + 1 + (idx : ℤ) by omega, hAtok idx hidx_lt]
                    simp
              · set u := (i - (hdrEndPos + 1)).toNat
                rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _ (by dsimp only [idxPos] at *; simp; omega),
                  piRemList_getElem P rem u hremP]
                split_ifs <;> simp)
          (by rw [hdCM, hTc'_ge pC (by omega)]
              dsimp only [piIdxTape_eq, piRemTape_eq]
              rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ (by omega)]
              simp [Ac])
        rw [hdCM] at hr'; exact hr'.mono_band (by omega) (by dsimp only [hi, idxPos]; omega)
      have hRestCM : Function.update Tc' pC (.inl (.tok .uOne false)) =
          mkIdxTape T1 idxPos (cur * m) := by
        funext i
        by_cases hiW : wSepPos ≤ i
        · rw [hmkIdx_ge (cur * m) hiW]
          by_cases h1 : i = pC
          · rw [h1, Function.update_self]; congr 1
            dsimp only [piIdxTape_eq, piRemTape_eq]
            rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ (by omega)]
            dsimp only [Am]; rw [Function.update_of_ne (by omega)]
            have hidx : pC = wSepPos + 1 + ((posV + 1 + relOff + 1 + done : ℕ) : ℤ) := by omega
            rw [hidx, hAtok _ (by omega), htokU done hdone_lt]
          · rw [Function.update_of_ne h1, hTc'_ge i hiW]; congr 1
            dsimp only [piIdxTape_eq, piRemTape_eq]
            by_cases hltI : i < idxPos
            · rw [tapePatch_apply_of_lt _ _ _ hltI, tapePatch_apply_of_lt _ _ _ hltI]
              by_cases hltR : i < hdrEndPos + 1
              · rw [tapePatch_apply_of_lt _ _ _ hltR, tapePatch_apply_of_lt _ _ _ hltR]
                dsimp only [Ac]; rw [Function.update_of_ne h1]
              · set l : List MCAlpha :=
                  [MCAlpha.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
                    List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd]
                by_cases hmem : i < hdrEndPos + 1 + (l.length : ℤ)
                · set u := (i - (hdrEndPos + 1)).toNat
                  rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _ (by omega),
                    tapePatch_apply_of_mem _ _ _ (by omega)]
                · rw [tapePatch_apply_of_ge _ _ _ (by omega),
                    tapePatch_apply_of_ge _ _ _ (by omega)]
                  dsimp only [Ac]; rw [Function.update_of_ne h1]
            · set lI : List MCAlpha :=
                [MCAlpha.sym .idxStart] ++ List.replicate (cur * m) (.tok .uOne false) ++
                  [.sym .qEnd]
              by_cases hmemI : i < idxPos + (lI.length : ℤ)
              · set u := (i - idxPos).toNat
                rw [show i = idxPos + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _ (by omega),
                  tapePatch_apply_of_mem _ _ _ (by omega)]
              · have hgeR : hdrEndPos + 1 + (([MCAlpha.sym .idxSep] ++
                    List.replicate rem (MCAlpha.tok .uOne false) ++
                    List.replicate (P - rem) (MCAlpha.sym .pad) ++
                    [MCAlpha.sym .idxEnd]).length : ℤ) ≤ i := by
                  simp only [List.length_append, List.length_cons, List.length_nil,
                    List.length_replicate]
                  dsimp only [idxPos] at hltI; omega
                rw [tapePatch_apply_of_ge _ _ lI (by dsimp only [idxPos] at hmemI ⊢; omega),
                  tapePatch_apply_of_ge _ _ lI (by dsimp only [idxPos] at hmemI ⊢; omega),
                  tapePatch_apply_of_ge _ _ _ hgeR, tapePatch_apply_of_ge _ _ _ hgeR]
                dsimp only [Ac]; rw [Function.update_of_ne h1]
        · rw [Function.update_of_ne (by omega)]
          dsimp only [Tc']; rw [ite_eq_right_iff.mpr (fun h => by omega)]
          dsimp only [Tc]; rw [Function.update_of_ne (by omega)]
          rw [hmkIdx_lt cur (by omega), hmkIdx_lt (cur * m) (by omega)]
      have he4b : (mcWriteSym (K := K) (bo := bo) (.tok .uOne false) .left).Runs regs Tc'
          pC regs (mkIdxTape T1 idxPos (cur * m)) (pRel + 1 + ((done + 1 : ℕ) : ℤ))
          piStartPos hi 1 := by
        have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (.tok .uOne false) .left regs Tc' pC
        simp only [KTMShift.delta_left, hRestCM,
          show pC + 1 = pRel + 1 + ((done + 1 : ℕ) : ℤ) by omega] at hw
        exact hw.mono_band (by omega) (by dsimp only [hi]; omega)
      have hcellIdx : Tc' idxPos = .inl (.sym .idxStart) := by
        rw [hTc'_ge idxPos (by dsimp only [idxPos]; omega)]; dsimp only [piIdxTape_eq]
        have hm0 := tapePatch_apply_of_mem (piRemTape Ac hdrEndPos P rem) idxPos
          ([MCAlpha.sym .idxStart] ++ List.replicate (cur * m) (.tok .uOne false) ++
            [.sym .qEnd]) (k := 0) (by simp)
        simpa using congrArg (Sum.inl (β := K)) hm0
      have hI := FlowProg.runs_iteCell_false (K := K) (bo := bo) .rZero (isSym (.sym .flagErr))
        FlowProg.nop _ (by rw [hcellIdx]; simp) (he4a.seq he4b)
      have hbody := he1.seq (he2.seq (hrunMulM.seq (hI.mono_band (by omega)
        (by dsimp only [hi, idxPos]; omega))))
      have hcurM' : cur * m = 1 ∨ 2 ≤ m := by
        rcases hcurM with rfl | hm2
        · by_cases hm1 : m = 1
          · left; omega
          · right; omega
        · exact Or.inr hm2
      obtain ⟨TE, hE, tRest, hrunRest, hresRest⟩ :=
        ih (by omega) (cur * m) (Nat.mul_pos hcur1 hm) hcmLe hcurM'
      rw [show a - k = done + 1 by omega] at hrunRest
      have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .uOne false)) piExpBody (by rw [hcellU']; simp)
        hbody hrunRest
      have hpowEq : cur * m * m ^ k = cur * m ^ (k + 1) := by rw [pow_succ', mul_assoc]
      have hD_le : (hdrEndPos - wSepPos).toNat ≤ toks.length + 1 := by omega
      have hdIdx_le : dIdx ≤ toks.length + P + 4 := by dsimp only [dIdx, idxPos]; omega
      have hdCM_le : dCM ≤ toks.length + P + 4 := by dsimp only [dCM, idxPos]; omega
      have htMul' : tMul ≤ (cur * m + 2 * cur + 5) * C :=
        htMul.trans (Nat.mul_le_mul (by omega) (by dsimp only [C]; omega))
      have hstep_le : cur * m + 2 * cur + 6 + 4 * cur ≤ 4 * (cur * m) + 9 := by
        rcases hcurM with rfl | hm2
        · nlinarith only [hm]
        · nlinarith only [hm2, hcur1]
      have htele : (1 + (dIdx + 1 + (tMul + (dCM + 1 + 1 + 1))) + 1) + 4 * cur * C ≤
          4 * (cur * m) * C + 9 * C := by
        have h1 : (cur * m + 2 * cur + 6) * C = (cur * m + 2 * cur + 5) * C + C := by ring
        have h2 : (cur * m + 2 * cur + 6) * C + 4 * cur * C =
            (cur * m + 2 * cur + 6 + 4 * cur) * C := by ring
        have h3 : (4 * (cur * m) + 9) * C = 4 * (cur * m) * C + 9 * C := by ring
        have h4 := Nat.mul_le_mul_right C hstep_le
        dsimp only [C] at *
        omega
      refine ⟨TE, hE, _, hcomb.mono_band (by omega) (by dsimp only [hi]; omega), ?_⟩
      rcases hresRest with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
      · have hexp : (4 * (cur * m ^ (k + 1)) + 9 * (k + 1)) * C =
            (4 * (cur * m * m ^ k) + 9 * k) * C + 9 * C := by rw [hpowEq]; ring
        exact Or.inl ⟨by rwa [← hpowEq], by rw [hexp]; omega, by rwa [← hpowEq], h4⟩
      · have hexp : (7 * rem + 9 * (k + 1) + 7) * C =
            (7 * rem + 9 * k + 7) * C + 9 * C := by ring
        exact Or.inr ⟨by rwa [← hpowEq], by rw [hexp]; omega, h3, h4, h5⟩
    · set TErr := fun i => if wSepPos + 1 ≤ i ∧ i ≤ idxPos + (cur : ℤ) + (rem : ℤ) + 3 then
          .inl (AMul i) else Tc i
      have herrTE : TErr hMul = .inl (.sym .flagErr) := by
        dsimp only [TErr]
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hloEM, hhiEM⟩ h), herrEM]
      have hI := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero (isSym (.sym .flagErr))
        FlowProg.nop
        ((mcScanL (isSym (.sym .copyMark))).seq (mcWriteSym (.tok .uOne false) .left))
        (by rw [herrTE]; simp) (FlowProg.runs_nop regs TErr hMul)
      have hbody := he1.seq (he2.seq (hrunMulM.seq (hI.mono_band (by omega) (by omega))))
      have hstop := (FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .uOne false)) piExpBody regs TErr hMul
        (by rw [herrTE]; simp)).mono_band (lo' := piStartPos) (hi' := hi)
        (by omega) (by omega)
      have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .uOne false)) piExpBody (by rw [hcellU']; simp) hbody hstop
      have hD_le : (hdrEndPos - wSepPos).toNat ≤ toks.length + 1 := by omega
      have hdIdx_le : dIdx ≤ toks.length + P + 4 := by dsimp only [dIdx, idxPos]; omega
      have htMul' : tMul ≤ (3 * rem + 5) * C :=
        htMul.trans (Nat.mul_le_mul (by omega) (by dsimp only [C]; omega))
      have hpowGe : cur * m ≤ cur * m ^ (k + 1) := by
        rw [pow_succ', ← mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow k m hm)
      have hcur4 : 4 * cur * C ≤ 4 * rem * C := Nat.mul_le_mul_right C (by omega)
      have hbound : (7 * rem + 7) * C ≤ (7 * rem + 9 * (k + 1) + 7) * C :=
        Nat.mul_le_mul_right C (by omega)
      have hexp : (7 * rem + 7) * C = (3 * rem + 5) * C + 4 * rem * C + 2 * C := by ring
      exact ⟨TErr, hMul, _, hcomb.mono_band (by omega) (by dsimp only [hi]; omega),
        Or.inr ⟨by omega, by dsimp only [C] at *; omega, by omega, by omega, herrTE⟩⟩

end ValidatePiExp

end Papers.arxiv_2502_12939
