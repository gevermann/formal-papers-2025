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

public import Papers.arxiv_2502_12939.ModelCheckingRelPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symbolic Relation-Offset Computation (`ModelCheckingRelOff`)

This module defines and verifies `computeRelOffsetSym neg`, building on `computeArityPowBody`
(`ModelCheckingRelPow`). Starting at `.mAtomPos`/`.mAtomNeg` for a relational atom on
`R : Fin τ.numRels`, `computeRelOffsetSym neg` computes
`baseOff = relOffset τ m R + (if neg then m ^ max (τ.arity R) 1 else 0)` into
`[.idxStart, uOne^baseOff, .idxSep, .idxEnd]` right after `.envEnd`, halting at the first token
of `encodeVarTuple vs`.
-/

public section

namespace Papers.arxiv_2502_12939

private def relOffsetLoopBody : SymProg MCAlpha :=
  (SymProg.write (.sym .varMark) .left).seq <|
  (SymProg.scanL (symEq (.sym .vMark))).seq <|
  computeArityPowBody.seq <|
  (SymProg.scanR (symEq (.tok .relTok false))).seq <|
  (SymProg.write (.sym .vMark) .left).seq <|
  (SymProg.scanR (symEq (.sym .idxSep))).seq <|
  dupSuffix.seq <|
  absorbIdxSepKeep.seq <|
  (SymProg.scanL (symEq (.sym .varMark))).seq <|
  SymProg.write (.tok .uOne false) .left

/-- Compute `baseOff = relOffset τ m R + (if neg then m ^ max (τ.arity R) 1 else 0)` into
`[.idxStart, uOne^baseOff, .idxSep, .idxEnd]` at `envEnd + 1`, starting at `pA` (`.mAtomPos` /
`.mAtomNeg`) and halting on the first token of `encodeVarTuple vs` (`pA + 1 + R.val`). -/
def computeRelOffsetSym (neg : Bool) : SymProg MCAlpha :=
  let atomMark : MCSym := if neg then .mAtomNeg else .mAtomPos
  (SymProg.scanR (symEq (.sym .envEnd))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.write (.sym .idxStart) .left).seq <|
  (SymProg.write (.sym .idxSep) .left).seq <|
  (SymProg.write (.sym .idxEnd) .right).seq <|
  (SymProg.scanL (symEq (.tok .vocabStart false))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.write (.sym .vMark) .left).seq <|
  (SymProg.scanR (symEq (.sym atomMark))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false)) relOffsetLoopBody).seq <|
  (SymProg.scanL (symEq (.sym .vMark))).seq <|
  (if neg then
    computeArityPowBody.seq <|
    (SymProg.scanR (symEq (.sym .idxSep))).seq <|
    absorbIdxSepKeep.seq <|
    (SymProg.scanL (symEq (.sym atomMark)))
   else
    (SymProg.write (.tok .relTok false) .left).seq <|
    (SymProg.scanR (symEq (.sym atomMark)))).seq <|
  SymProg.scanR (fun g => symEq (.tok .tSep false) g || symEq (.tok .tEnd false) g)

/-- Single iteration of `relOffsetLoopBody` advancing from relation `j` to `j + 1`. -/
private theorem runs_relOffsetLoopBody_step {A : ℤ → MCAlpha} {wSepPos hdrEndPos pA : ℤ}
    {τ : RelVocab} {m : ℕ} {s₀ qs : List (ℕ × Fin m)} {R : Fin τ.numRels} (neg : Bool)
    (hm : 1 ≤ m)
    (hordV : wSepPos + 1 + ((1 + m + 1 + (encodeVocab τ).length : ℕ) : ℤ) < pA)
    (hordA : pA + 1 + (R.val : ℤ) < hdrEndPos)
    (hDom : A (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hVocStart : A (wSepPos + 1 + ((1 + m : ℕ) : ℤ)) = .tok .vocabStart false)
    (hVoc : ∀ k : ℕ, (hk : k < (encodeVocab τ).length) →
      A (wSepPos + 1 + ((1 + m + 1 + k : ℕ) : ℤ)) = .tok ((encodeVocab τ)[k]'hk) false)
    (hRU : ∀ k : ℕ, k < R.val → A (pA + 1 + (k : ℤ)) = .tok .uOne false)
    (hcleanA : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
      A i ≠ .tok .domStart false ∧
      (i ≠ wSepPos + 1 + ((1 + m : ℕ) : ℤ) → A i ≠ .tok .vocabStart false) ∧
      (i ≠ pA → A i ≠ .sym (if neg then .mAtomNeg else .mAtomPos)) ∧
      A i ≠ .sym .envEnd ∧ A i ≠ .sym .idxStart ∧ A i ≠ .sym .idxSep ∧ A i ≠ .sym .idxEnd ∧
      A i ≠ .sym .copyMark ∧ A i ≠ .sym .argMark ∧ A i ≠ .sym .vMark ∧ A i ≠ .sym .uMark ∧
      A i ≠ .sym .varMark)
    (hRelPos : ∀ (j : ℕ) (hj : j < τ.numRels),
      vocabRelPos τ j < (encodeVocab τ).length ∧
      (encodeVocab τ)[vocabRelPos τ j]'(by
        have h1 := vocabRelPos_succ τ hj
        have h2 : vocabRelPos τ (j + 1) ≤ (encodeVocab τ).length := by
          rw [← vocabRelPos_numRels τ]; exact vocabRelPos_mono τ (by omega) (le_refl _)
        omega) = .relTok ∧
      (∀ (k : ℕ) (_ : k < τ.arity ⟨j, hj⟩),
        (encodeVocab τ)[vocabRelPos τ j + 1 + k]'(by
          have h1 := vocabRelPos_succ τ hj
          have h2 : vocabRelPos τ (j + 1) ≤ (encodeVocab τ).length := by
            rw [← vocabRelPos_numRels τ]; exact vocabRelPos_mono τ (by omega) (le_refl _)
          omega) = .uOne))
    (hRelAfter : ∀ (j : ℕ) (hj : j < τ.numRels),
      rtEnvTape A hdrEndPos s₀ qs
        (wSepPos + 1 + ((1 + m : ℕ) : ℤ) + 1 + ((vocabRelPos τ j + 1 + τ.arity ⟨j, hj⟩ : ℕ) : ℤ)) =
        if j + 1 < τ.numRels then .tok .relTok false else .tok .envStart false)
    (hT0_bl : ∀ i : ℤ, hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + 1 ≤ i →
      rtEnvTape A hdrEndPos s₀ qs i = MCAlpha.blank)
    (hT0_clean : ∀ i : ℤ, wSepPos + 1 < i → i < hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + 1 →
      rtEnvTape A hdrEndPos s₀ qs i ≠ .tok .domStart false ∧
      rtEnvTape A hdrEndPos s₀ qs i ≠ .sym .idxSep ∧
      rtEnvTape A hdrEndPos s₀ qs i ≠ .sym .idxEnd ∧
      rtEnvTape A hdrEndPos s₀ qs i ≠ .sym .copyMark ∧
      rtEnvTape A hdrEndPos s₀ qs i ≠ .sym .argMark ∧
      rtEnvTape A hdrEndPos s₀ qs i ≠ .sym .vMark ∧
      rtEnvTape A hdrEndPos s₀ qs i ≠ .sym .uMark)
    {j : ℕ} (hjR : j < R.val) :
    let lo := wSepPos + 1
    let T0 := rtEnvTape A hdrEndPos s₀ qs
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let pStart := envEnd + 1
    let hi := pStart + (encLength τ m : ℤ) + 4
    let D := (envEnd - wSepPos).toNat
    let K := 2 * (D + encLength τ m) + 4 * encLength τ m + 40
    let pVoc := wSepPos + 1 + ((1 + m : ℕ) : ℤ)
    let a := τ.arity ⟨j, lt_trans hjR R.isLt⟩
    let blk := m ^ max a 1
    let pRelJ := pVoc + 1 + (vocabRelPos τ j : ℤ)
    let pRelNext := pVoc + 1 + (vocabRelPos τ (j + 1) : ℤ)
    ∃ tStep, tStep + 1 ≤ (10 * blk + 10 * (1 + a)) * K ∧
      relOffsetLoopBody.Runs
        (tapePatch (Function.update T0 pRelJ (.sym .vMark)) pStart
          (offSufList (relOffsetSum τ m j) 0))
        (pA + 1 + (j : ℤ))
        (tapePatch (Function.update T0 pRelNext (.sym .vMark)) pStart
          (offSufList (relOffsetSum τ m (j + 1)) 0))
        (pA + 1 + ((j + 1 : ℕ) : ℤ)) lo hi tStep := by
  dsimp only
  set lo := wSepPos + 1
  set T0 := rtEnvTape A hdrEndPos s₀ qs
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pStart := envEnd + 1
  set hi := pStart + (encLength τ m : ℤ) + 4
  set D := (envEnd - wSepPos).toNat
  set K := 2 * (D + encLength τ m) + 4 * encLength τ m + 40
  set pVoc := wSepPos + 1 + ((1 + m : ℕ) : ℤ)
  have hjN : j < τ.numRels := lt_trans hjR R.isLt
  have hj1N : j + 1 < τ.numRels := by have := R.isLt; omega
  set a := τ.arity ⟨j, hjN⟩
  set blk := m ^ max a 1
  set off := relOffsetSum τ m j
  set pRelJ := pVoc + 1 + (vocabRelPos τ j : ℤ)
  set pRelNext := pVoc + 1 + (vocabRelPos τ (j + 1) : ℤ)
  set pJ := pA + 1 + (j : ℤ)
  have hblk1 : 1 ≤ blk := Nat.one_le_pow _ _ hm
  have hoffNext : relOffsetSum τ m (j + 1) = off + blk * 2 := relOffsetSum_succ τ m hjN
  have hvocNext : vocabRelPos τ (j + 1) = vocabRelPos τ j + (1 + a) := vocabRelPos_succ τ hjN
  have hoffLeEnc : off + blk * 2 ≤ encLength τ m := by
    rw [← hoffNext, ← relOffsetSum_numRels τ m]
    exact relOffsetSum_mono τ m (by omega) (le_refl _)
  have hvocJ_lt : vocabRelPos τ j < (encodeVocab τ).length := (hRelPos j hjN).1
  have hvocN_lt : vocabRelPos τ (j + 1) < (encodeVocab τ).length := (hRelPos (j + 1) hj1N).1
  have hcellJ : tapePatch (Function.update T0 pRelJ (.sym .vMark)) pStart
      (offSufList off 0) pJ = .tok .uOne false := by
    rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pJ]; omega),
      Function.update_of_ne (by simp [pJ, pRelJ, pVoc]; omega)]
    dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by simp [pJ]; omega)]; exact hRU j hjR
  set Tvar := Function.update T0 pJ (.sym .varMark)
  have hMarkVar (B : ℤ → MCAlpha) (k : ℕ) :
      Function.update (tapePatch B pStart (offSufList off k)) pJ (.sym .varMark) =
        tapePatch (Function.update B pJ (.sym .varMark)) pStart (offSufList off k) := by
    exact tapePatch_update_lt B (by simp [pStart, envEnd, pJ]; omega) _ _
  have hcomm : Function.update (Function.update T0 pRelJ (.sym .vMark)) pJ (.sym .varMark) =
      Function.update Tvar pRelJ (.sym .vMark) :=
    Function.update_comm (by simp [pJ, pRelJ, pVoc]; omega) _ _ T0
  have hb1 : (SymProg.write (.sym .varMark) .left).Runs
      (tapePatch (Function.update T0 pRelJ (.sym .vMark)) pStart (offSufList off 0)) pJ
      (tapePatch (Function.update Tvar pRelJ (.sym .vMark)) pStart (offSufList off 0))
      (pJ + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .varMark) .left
      (tapePatch (Function.update T0 pRelJ (.sym .vMark)) pStart (offSufList off 0)) pJ
    simp only [KTMShift.delta_left, hMarkVar, hcomm] at hw
    exact hw.mono_band (by simp [lo, pJ]; omega) (by simp [hi, pStart, envEnd, pJ]; omega)
  set dLV := (pJ + 1 - pRelJ).toNat
  have hdLV : pJ + 1 - (dLV : ℤ) = pRelJ := by simp [dLV, pJ, pRelJ, pVoc]; omega
  have hb2 : (SymProg.scanL (symEq (.sym .vMark))).Runs
      (tapePatch (Function.update Tvar pRelJ (.sym .vMark)) pStart (offSufList off 0)) (pJ + 1)
      (tapePatch (Function.update Tvar pRelJ (.sym .vMark)) pStart (offSufList off 0)) pRelJ
      lo hi (dLV + 1) := by
    have hr' := SymProg.runs_scanL (symEq (.sym .vMark))
      (tapePatch (Function.update Tvar pRelJ (.sym .vMark)) pStart (offSufList off 0))
      (pJ + 1) dLV
      (fun q hq => by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pJ]; omega),
          Function.update_of_ne (by omega)]
        dsimp only [Tvar]
        by_cases hqJ : pJ + 1 - (q : ℤ) = pJ
        · rw [hqJ, Function.update_self]; simp
        · rw [Function.update_of_ne hqJ]
          exact symEq_of_ne (hT0_clean _ (by simp [lo, pRelJ, pVoc] at hdLV ⊢; omega)
            (by simp [pStart, envEnd, pJ]; omega)).2.2.2.2.2.1)
      (by rw [hdLV, tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pRelJ, pVoc]; omega),
            Function.update_self]; simp)
    rw [hdLV] at hr'
    exact hr'.mono_band (by simp [lo, pRelJ, pVoc]; omega)
      (by dsimp only [hi, pStart, envEnd, pJ]; omega)
  obtain ⟨tPow, htPow, hPow⟩ := runs_computeArityPowBody (T := Tvar) (wSepPos := wSepPos)
    (pRel := pRelJ) (pStart := pStart) (m := m) (a := a) (off := off) hm
    (by simp [pRelJ, pVoc]; omega) (by simp [pRelJ, pVoc, pStart, envEnd]; omega)
    (by dsimp only [Tvar, T0]; rw [Function.update_of_ne (by simp [pJ]; omega),
          rtEnvTape_lt _ _ _ _ (by omega)]; exact hDom)
    (fun k hk => by
      dsimp only [Tvar, T0]; rw [Function.update_of_ne (by simp [pJ]; omega),
        rtEnvTape_lt _ _ _ _ (by omega)]; exact hmU k hk)
    (by dsimp only [Tvar, T0]; rw [Function.update_of_ne (by simp [pJ]; omega),
          rtEnvTape_lt _ _ _ _ (by omega),
          show wSepPos + 2 + (m : ℤ) = pVoc by simp [pVoc]; omega, hVocStart]; simp)
    (by dsimp only [Tvar, T0]; rw [Function.update_of_ne (by simp [pRelJ, pJ, pVoc]; omega),
          rtEnvTape_lt _ _ _ _ (by simp [pRelJ, pVoc]; omega),
          show pRelJ = wSepPos + 1 + ((1 + m + 1 + vocabRelPos τ j : ℕ) : ℤ) by
            simp [pRelJ, pVoc]; omega,
          hVoc _ hvocJ_lt, (hRelPos j hjN).2.1])
    (fun k hk => by
      dsimp only [Tvar, T0]; rw [Function.update_of_ne (by simp [pRelJ, pJ, pVoc]; omega),
        rtEnvTape_lt _ _ _ _ (by simp [pRelJ, pVoc]; omega),
        show pRelJ + 1 + (k : ℤ) =
          wSepPos + 1 + ((1 + m + 1 + (vocabRelPos τ j + 1 + k) : ℕ) : ℤ) by
            simp [pRelJ, pVoc]; omega,
        hVoc _ (by omega), (hRelPos j hjN).2.2 k hk])
    (by dsimp only [Tvar]; rw [Function.update_of_ne (by simp [pRelJ, pJ, pVoc]; omega),
          show pRelJ + 1 + (a : ℤ) = pVoc + 1 + ((vocabRelPos τ j + 1 + a : ℕ) : ℤ) by
            simp [pRelJ]; omega, hRelAfter j hjN]; simp [hj1N])
    (fun i hi' => by
      dsimp only [Tvar]
      rw [Function.update_of_ne (by dsimp only [pStart, envEnd, pJ] at hi' ⊢; omega)]
      exact hT0_bl i hi')
    (fun i h1' h2' => by
      dsimp only [Tvar]
      by_cases hiJ : i = pJ
      · subst hiJ; simp
      · rw [Function.update_of_ne hiJ]; exact hT0_clean i h1' h2')
  have hb3 := hPow.mono_band (lo' := lo) (hi' := hi) (le_refl _)
    (by dsimp only [hi]; omega)
  have hb4 : (SymProg.scanR (symEq (.tok .relTok false))).Runs
      (tapePatch Tvar pStart (offSufList off blk)) (pRelJ + 1)
      (tapePatch Tvar pStart (offSufList off blk)) pRelNext lo hi (a + 1) := by
    have hr' := SymProg.runs_scanR (symEq (.tok .relTok false))
      (tapePatch Tvar pStart (offSufList off blk)) (pRelJ + 1) a
      (fun q hq => by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pRelJ, pVoc, pStart, envEnd]; omega)]
        dsimp only [Tvar, T0]
        rw [Function.update_of_ne (by simp [pRelJ, pJ, pVoc]; omega),
          rtEnvTape_lt _ _ _ _ (by simp [pRelJ, pVoc]; omega),
          show pRelJ + 1 + (q : ℤ) =
            wSepPos + 1 + ((1 + m + 1 + (vocabRelPos τ j + 1 + q) : ℕ) : ℤ) by
              simp [pRelJ, pVoc]; omega,
          hVoc _ (by omega), (hRelPos j hjN).2.2 q hq]; simp)
      (by rw [show pRelJ + 1 + (a : ℤ) = pRelNext by simp [pRelJ, pRelNext, hvocNext]; omega,
            tapePatch_apply_of_lt _ _ _ (by simp [pRelNext, pVoc, pStart, envEnd]; omega)]
          dsimp only [Tvar, T0]
          rw [Function.update_of_ne (by simp [pRelNext, pJ, pVoc]; omega),
            rtEnvTape_lt _ _ _ _ (by simp [pRelNext, pVoc]; omega),
            show pRelNext = wSepPos + 1 + ((1 + m + 1 + vocabRelPos τ (j + 1) : ℕ) : ℤ) by
              simp [pRelNext, pVoc]; omega,
            hVoc _ hvocN_lt, (hRelPos (j + 1) hj1N).2.1]; simp)
    rw [show pRelJ + 1 + (a : ℤ) = pRelNext by simp [pRelJ, pRelNext, hvocNext]; omega] at hr'
    exact hr'.mono_band (by simp [lo, pRelJ, pVoc]; omega)
      (by simp [hi, pStart, envEnd, pRelNext, pVoc]; omega)
  set TvarN := Function.update Tvar pRelNext (.sym .vMark)
  have hUpdRelN : Function.update (tapePatch Tvar pStart (offSufList off blk)) pRelNext
      (.sym .vMark) = tapePatch TvarN pStart (offSufList off blk) :=
    tapePatch_update_lt Tvar (by simp [pRelNext, pVoc, pStart, envEnd]; omega) _ _
  have hb5 : (SymProg.write (.sym .vMark) .left).Runs
      (tapePatch Tvar pStart (offSufList off blk)) pRelNext
      (tapePatch TvarN pStart (offSufList off blk)) (pRelNext + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .vMark) .left
      (tapePatch Tvar pStart (offSufList off blk)) pRelNext
    simp only [KTMShift.delta_left, hUpdRelN] at hw
    exact hw.mono_band (by simp [lo, pRelNext, pVoc]; omega)
      (by simp [hi, pStart, envEnd, pRelNext, pVoc]; omega)
  set pSep := pStart + 1 + (off : ℤ)
  set dSep := (pSep - (pRelNext + 1)).toNat
  have hdSep : pRelNext + 1 + (dSep : ℤ) = pSep := by
    simp [dSep, pSep, pRelNext, pVoc, pStart, envEnd]; omega
  have hb6 : (SymProg.scanR (symEq (.sym .idxSep))).Runs
      (tapePatch TvarN pStart (offSufList off blk)) (pRelNext + 1)
      (tapePatch TvarN pStart (offSufList off blk)) pSep lo hi (dSep + 1) := by
    have hr' := SymProg.runs_scanR (symEq (.sym .idxSep))
      (tapePatch TvarN pStart (offSufList off blk)) (pRelNext + 1) dSep
      (fun q hq => by
        by_cases hlt : pRelNext + 1 + (q : ℤ) < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [TvarN, Tvar]
          rw [Function.update_of_ne (by omega)]
          by_cases hiJ : pRelNext + 1 + (q : ℤ) = pJ
          · rw [hiJ, Function.update_self]; simp
          · rw [Function.update_of_ne hiJ]
            exact symEq_of_ne (hT0_clean _ (by simp [lo, pRelNext, pVoc]; omega) hlt).2.1
        · set u := (pRelNext + 1 + (q : ℤ) - pStart).toNat
          rw [show pRelNext + 1 + (q : ℤ) = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _
              (by rw [offSufList_length]; dsimp only [dSep, pSep] at hq ⊢; omega),
            offSufList_getElem]
          have hne : u ≠ off + 1 := by simp [u, dSep, pSep] at hq ⊢; omega
          split_ifs <;> first | omega | simp)
      (by rw [hdSep, show pSep = pStart + ((off + 1 : ℕ) : ℤ) by simp [pSep]; omega,
            tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; omega), offSufList_getElem]
          simp)
    rw [hdSep] at hr'
    exact hr'.mono_band (by simp [lo, pRelNext, pVoc]; omega) (by simp [hi, pSep]; omega)
  -- `dupSuffix` doubles `blk ↦ 2 * blk`.
  have hSplitPref (k : ℕ) : tapePatch TvarN pStart (offSufList off k) =
      tapePatch (tapePatch TvarN pStart (idxPrefList off)) pSep
        ([.sym .idxSep] ++ List.replicate k (.tok .uOne false) ++ [.sym .idxEnd]) := by
    rw [offSufList_eq_append, ← tapePatch_cat, idxPrefList_length]
    congr 1; simp [pSep]; omega
  obtain ⟨tDup, htDup, hDup⟩ := runs_dupSuffix (T := tapePatch TvarN pStart (idxPrefList off))
    (pSep := pSep) (b := blk) (fun i hi' => by
      rw [tapePatch_apply_of_ge _ _ _ (by rw [idxPrefList_length]; simp [pSep] at hi'; omega)]
      dsimp only [TvarN, Tvar]
      rw [Function.update_of_ne
            (by dsimp only [pSep, pRelNext, pVoc, pStart, envEnd] at hi' ⊢; omega),
        Function.update_of_ne (by simp [pSep, pJ, pStart, envEnd] at hi' ⊢; omega)]
      exact hT0_bl i (by simp [pSep] at hi'; omega))
  rw [← hSplitPref blk, ← hSplitPref (2 * blk)] at hDup
  have hb7 := hDup.mono_band (lo' := lo) (hi' := hi) (by simp [lo, pSep, pStart, envEnd]; omega)
    (by simp [hi, pSep]; omega)
  -- `absorbIdxSepKeep` merges `off` and `2 * blk` into `off + blk * 2 = relOffsetSum τ m (j +
  -- 1)`.
  have hAbs := runs_absorbIdxSepKeep (T := TvarN) (pStart := pStart) (off := off)
    (k := 2 * blk) (by omega)
  have hOffNextEq : off + 2 * blk = relOffsetSum τ m (j + 1) := by rw [hoffNext]; omega
  have hAbsFinEq : ([MCAlpha.sym .idxStart] ++
      List.replicate (off + 2 * blk) (.tok .uOne false) ++
      [.sym .idxSep, .sym .idxEnd]) = offSufList (relOffsetSum τ m (j + 1)) 0 := by
    rw [hOffNextEq]; simp [offSufList_eq]
  rw [hAbsFinEq] at hAbs
  have hb8 := hAbs.mono_band (lo' := lo) (hi' := hi)
    (by simp [lo, pStart, envEnd]; omega) (by simp [hi]; omega)
  -- Scan left back to `.varMark` at `pJ` and restore `uOne`.
  set pSep' := pStart + 1 + ((off + 2 * blk : ℕ) : ℤ)
  set dVar := (pSep' - pJ).toNat
  have hdVar : pSep' - (dVar : ℤ) = pJ := by simp [dVar, pSep', pStart, envEnd, pJ]; omega
  have hb9 : (SymProg.scanL (symEq (.sym .varMark))).Runs
      (tapePatch TvarN pStart (offSufList (relOffsetSum τ m (j + 1)) 0)) pSep'
      (tapePatch TvarN pStart (offSufList (relOffsetSum τ m (j + 1)) 0)) pJ
      lo hi (dVar + 1) := by
    have hr' := SymProg.runs_scanL (symEq (.sym .varMark))
      (tapePatch TvarN pStart (offSufList (relOffsetSum τ m (j + 1)) 0)) pSep' dVar
      (fun q hq => by
        by_cases hlt : pSep' - (q : ℤ) < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [TvarN, Tvar]
          rw [Function.update_of_ne (by simp [pRelNext, pVoc, pJ] at hdVar ⊢; omega),
            Function.update_of_ne (by omega)]
          dsimp only [T0]
          by_cases hle : pSep' - (q : ℤ) ≤ hdrEndPos
          · rw [rtEnvTape_lt _ _ _ _ hle]
            have hne := hcleanA _ (by simp [pJ] at hdVar ⊢; omega) hle
            exact symEq_of_ne hne.2.2.2.2.2.2.2.2.2.2.2
          · by_cases hS : pSep' - (q : ℤ) = hdrEndPos + 1
            · rw [hS, rtEnvTape_start]; simp
            · by_cases hE : pSep' - (q : ℤ) = envEnd
              · rw [hE, rtEnvTape_end]; simp
              · set u := (pSep' - (q : ℤ) - (hdrEndPos + 2)).toNat
                have hu : u < (rtEnvBody s₀ qs).length := by
                  simp [u, pStart, envEnd] at hlt hE ⊢; omega
                rw [show pSep' - (q : ℤ) = hdrEndPos + 2 + (u : ℤ) by omega,
                  rtEnvTape_body A hdrEndPos s₀ qs hu]
                rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
              (rw [h]; simp)
        · set u := (pSep' - (q : ℤ) - pStart).toNat
          rw [show pSep' - (q : ℤ) = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _
              (by rw [offSufList_length, ← hOffNextEq]; dsimp only [pSep'] at hlt ⊢; omega),
            offSufList_getElem]
          split_ifs <;> simp)
      (by rw [hdVar, tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pJ]; omega)]
          dsimp only [TvarN, Tvar]
          rw [Function.update_of_ne (by simp [pRelNext, pVoc, pJ]; omega), Function.update_self]
          simp)
    rw [hdVar] at hr'
    exact hr'.mono_band (by simp [lo, pJ]; omega) (by simp [hi, pSep']; omega)
  have hRestVar : Function.update
      (tapePatch TvarN pStart (offSufList (relOffsetSum τ m (j + 1)) 0)) pJ (.tok .uOne false) =
      tapePatch (Function.update T0 pRelNext (.sym .vMark)) pStart
        (offSufList (relOffsetSum τ m (j + 1)) 0) := by
    funext i
    by_cases h1 : i = pJ
    · subst i; rw [Function.update_self,
        tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pJ]; omega),
        Function.update_of_ne (by simp [pJ, pRelNext, pVoc]; omega)]
      dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by simp [pJ]; omega), hRU j hjR]
    · rw [Function.update_of_ne h1]
      by_cases hlt : i < pStart
      · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        dsimp only [TvarN, Tvar]
        by_cases h2 : i = pRelNext
        · subst h2; simp
        · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
      · by_cases hlt2 : i < pStart + ((offSufList (relOffsetSum τ m (j + 1)) 0).length : ℤ)
        · set u := (i - pStart).toNat
          rw [show i = pStart + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ (by omega),
            tapePatch_apply_of_mem _ _ _ (by omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega)]
          dsimp only [TvarN, Tvar]
          have hneR : i ≠ pRelNext := by
            dsimp only [pStart, envEnd, pRelNext, pVoc] at hlt ⊢; omega
          rw [Function.update_of_ne hneR, Function.update_of_ne hneR, Function.update_of_ne h1]
  have hb10 : (SymProg.write (.tok .uOne false) .left).Runs
      (tapePatch TvarN pStart (offSufList (relOffsetSum τ m (j + 1)) 0)) pJ
      (tapePatch (Function.update T0 pRelNext (.sym .vMark)) pStart
        (offSufList (relOffsetSum τ m (j + 1)) 0)) (pA + 1 + ((j + 1 : ℕ) : ℤ)) lo hi 1 := by
    have hw := SymProg.runs_write (.tok .uOne false) .left
      (tapePatch TvarN pStart (offSufList (relOffsetSum τ m (j + 1)) 0)) pJ
    rw [KTMShift.delta_left, hRestVar,
      show pJ + 1 = pA + 1 + ((j + 1 : ℕ) : ℤ) by dsimp only [pJ]; omega] at hw
    exact hw.mono_band (by dsimp only [lo, pJ]; omega)
      (by dsimp only [hi, pStart, envEnd, pJ]; omega)
  have hKpow : 2 * ((pStart - wSepPos).toNat + off) + 4 * blk + 36 ≤ K := by
    dsimp only [K, D, pStart, envEnd]; omega
  have htPow' : tPow ≤ (6 * blk + 7 * a + 6) * K :=
    Nat.le_trans htPow (Nat.mul_le_mul_left _ hKpow)
  have htDup' : tDup ≤ (blk + 2) * K :=
    Nat.le_trans htDup (Nat.mul_le_mul_left _ (by dsimp only [K]; omega))
  have hRemStep : dLV + a + dSep + (2 * blk + 4) + dVar + 14 ≤ 2 * K := by
    have h1' : dLV ≤ D := by dsimp only [dLV, D, pJ, pRelJ, pVoc, envEnd]; omega
    have h2' : a ≤ D := by dsimp only [D, envEnd]; omega
    have h3' : dSep ≤ D + encLength τ m + 2 := by
      dsimp only [dSep, D, pSep, pStart, pRelNext, pVoc, envEnd]; omega
    have h4' : dVar ≤ D + encLength τ m + 2 := by
      dsimp only [dVar, D, pSep', pStart, pJ, envEnd]; omega
    dsimp only [K]; omega
  have hStepSum : (6 * blk + 7 * a + 6) * K + (blk + 2) * K + 2 * K ≤
      (10 * blk + 10 * (1 + a)) * K := by
    have h1' : (6 * blk + 7 * a + 6) * K + (blk + 2) * K + 2 * K =
        (7 * blk + 7 * a + 10) * K := by ring
    rw [h1']; exact Nat.mul_le_mul_right K (by omega)
  have htStep : (1 + (dLV + 1 + (tPow + (a + 1 + (1 + (dSep + 1 + (tDup +
      (2 * blk + 4 + (dVar + 1 + 1))))))))) + 1 ≤ (10 * blk + 10 * (1 + a)) * K := by
    clear hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10
    omega
  exact ⟨_, htStep, hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq (hb7.seq
    (hb8.seq (hb9.seq hb10))))))))⟩

theorem runs_computeRelOffsetSym {A : ℤ → MCAlpha} {wSepPos hdrEndPos pA : ℤ} {τ : RelVocab}
    {m : ℕ} {s₀ qs : List (ℕ × Fin m)} {R : Fin τ.numRels} (neg : Bool)
    (hm : 1 ≤ m)
    (hordV : wSepPos + 1 + ((1 + m + 1 + (encodeVocab τ).length : ℕ) : ℤ) < pA)
    (hordA : pA + 1 + (R.val : ℤ) < hdrEndPos)
    (hDom : A (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hVocStart : A (wSepPos + 1 + ((1 + m : ℕ) : ℤ)) = .tok .vocabStart false)
    (hVoc : ∀ k : ℕ, (hk : k < (encodeVocab τ).length) →
      A (wSepPos + 1 + ((1 + m + 1 + k : ℕ) : ℤ)) = .tok ((encodeVocab τ)[k]'hk) false)
    (hEnvStart : A (wSepPos + 1 + ((1 + m + 1 + (encodeVocab τ).length : ℕ) : ℤ)) =
      .tok .envStart false)
    (hpA : A pA = .sym (if neg then .mAtomNeg else .mAtomPos))
    (hRU : ∀ k : ℕ, k < R.val → A (pA + 1 + (k : ℤ)) = .tok .uOne false)
    (hAfterR : A (pA + 1 + (R.val : ℤ)) = .tok .tSep false ∨
      A (pA + 1 + (R.val : ℤ)) = .tok .tEnd false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hcleanA : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
      A i ≠ .tok .domStart false ∧
      (i ≠ wSepPos + 1 + ((1 + m : ℕ) : ℤ) → A i ≠ .tok .vocabStart false) ∧
      (i ≠ pA → A i ≠ .sym (if neg then .mAtomNeg else .mAtomPos)) ∧
      A i ≠ .sym .envEnd ∧ A i ≠ .sym .idxStart ∧ A i ≠ .sym .idxSep ∧ A i ≠ .sym .idxEnd ∧
      A i ≠ .sym .copyMark ∧ A i ≠ .sym .argMark ∧ A i ≠ .sym .vMark ∧ A i ≠ .sym .uMark ∧
      A i ≠ .sym .varMark) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let baseOff := relOffset τ m R + if neg then m ^ max (τ.arity R) 1 else 0
    let hi := envEnd + 1 + (encLength τ m : ℤ) + 4
    let D := (envEnd - wSepPos).toNat
    let K := 2 * (D + encLength τ m) + 4 * encLength τ m + 40
    ∃ t ≤ (10 * encLength τ m + 10 * (encodeVocab τ).length + 20) * K,
      (computeRelOffsetSym neg).Runs (rtEnvTape A hdrEndPos s₀ qs) pA
        (tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) (offSufList baseOff 0))
        (pA + 1 + (R.val : ℤ)) (wSepPos + 1) hi t := by
  dsimp only
  set atomMark : MCSym := if neg then .mAtomNeg else .mAtomPos
  set lo := wSepPos + 1
  set T0 := rtEnvTape A hdrEndPos s₀ qs
  set envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
  set pStart := envEnd + 1
  set baseOff := relOffset τ m R + if neg then m ^ max (τ.arity R) 1 else 0
  set hi := pStart + (encLength τ m : ℤ) + 4
  set D := (envEnd - wSepPos).toNat
  set K := 2 * (D + encLength τ m) + 4 * encLength τ m + 40
  set pVoc := wSepPos + 1 + ((1 + m : ℕ) : ℤ)
  have hRelPos (j : ℕ) (hj : j < τ.numRels) :
      vocabRelPos τ j < (encodeVocab τ).length ∧
      (encodeVocab τ)[vocabRelPos τ j]'(by
        have h1 := vocabRelPos_succ τ hj
        have h2 : vocabRelPos τ (j + 1) ≤ (encodeVocab τ).length := by
          rw [← vocabRelPos_numRels τ]; exact vocabRelPos_mono τ (by omega) (le_refl _)
        omega) = .relTok ∧
      (∀ (k : ℕ) (_ : k < τ.arity ⟨j, hj⟩),
        (encodeVocab τ)[vocabRelPos τ j + 1 + k]'(by
          have h1 := vocabRelPos_succ τ hj
          have h2 : vocabRelPos τ (j + 1) ≤ (encodeVocab τ).length := by
            rw [← vocabRelPos_numRels τ]; exact vocabRelPos_mono τ (by omega) (le_refl _)
          omega) = .uOne) := by
    have hdrop := encodeVocab_drop_vocabRelPos τ (r := j) (by omega)
    have hdp : (List.finRange τ.numRels).drop j =
      ⟨j, hj⟩ :: (List.finRange τ.numRels).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hj])]; simp
    rw [hdp, List.map_cons, List.flatten_cons] at hdrop
    have hlen1 := vocabRelPos_succ τ hj
    have hleN : vocabRelPos τ (j + 1) ≤ (encodeVocab τ).length := by
      rw [← vocabRelPos_numRels τ]
      exact vocabRelPos_mono τ (by omega) (le_refl _)
    refine ⟨by omega, ?_, fun k hk => ?_⟩
    · have h0 := congrArg (fun l => l[0]?) hdrop
      rw [List.getElem?_drop, add_zero, List.getElem?_eq_getElem (by omega)] at h0
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0
    · have hk' := congrArg (fun l => l[k + 1]?) hdrop
      rw [List.getElem?_drop, show vocabRelPos τ j + (k + 1) = vocabRelPos τ j + 1 + k by omega,
        List.getElem?_eq_getElem (by omega)] at hk'
      simp only [List.cons_append, List.getElem?_cons_succ] at hk'
      rw [List.getElem?_append_left (by simp [encodeUnary_eq_replicate, hk]),
        List.getElem?_eq_getElem (by simp [encodeUnary_eq_replicate, hk])] at hk'
      simp only [encodeUnary_eq_replicate, List.getElem_replicate, Option.some.injEq] at hk'
      exact hk'
  have hRelAfter (j : ℕ) (hj : j < τ.numRels) :
      T0 (pVoc + 1 + ((vocabRelPos τ j + 1 + τ.arity ⟨j, hj⟩ : ℕ) : ℤ)) =
        if hlt : j + 1 < τ.numRels then .tok .relTok false else .tok .envStart false := by
    have hsucc := vocabRelPos_succ τ hj
    have hle : vocabRelPos τ (j + 1) ≤ (encodeVocab τ).length := by
      rw [← vocabRelPos_numRels τ]
      exact vocabRelPos_mono τ (by omega) (le_refl _)
    rw [show vocabRelPos τ j + 1 + τ.arity ⟨j, hj⟩ = vocabRelPos τ (j + 1) by omega]
    dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by simp [pVoc]; omega)]
    split_ifs with hlt
    · rw [show pVoc + 1 + (vocabRelPos τ (j + 1) : ℤ) =
            wSepPos + 1 + ((1 + m + 1 + vocabRelPos τ (j + 1) : ℕ) : ℤ) by simp [pVoc]; omega,
        hVoc _ (hRelPos (j + 1) hlt).1, (hRelPos (j + 1) hlt).2.1]
    · have hjEq : j + 1 = τ.numRels := by omega
      rw [hjEq, vocabRelPos_numRels τ,
        show pVoc + 1 + ((encodeVocab τ).length : ℤ) =
          wSepPos + 1 + ((1 + m + 1 + (encodeVocab τ).length : ℕ) : ℤ) by simp [pVoc]; omega,
        hEnvStart]
  have hT0_bl (i : ℤ) (hi' : pStart ≤ i) : T0 i = MCAlpha.blank := by
    dsimp only [T0]; rw [rtEnvTape_gt _ _ _ _ (by simp [pStart, envEnd] at hi' ⊢; omega)]
    exact hbl i (by simp [pStart, envEnd] at hi' ⊢; omega)
  have hT0_clean (i : ℤ) (h1' : lo < i) (h2' : i < pStart) :
      T0 i ≠ .tok .domStart false ∧ T0 i ≠ .sym .idxSep ∧ T0 i ≠ .sym .idxEnd ∧
      T0 i ≠ .sym .copyMark ∧ T0 i ≠ .sym .argMark ∧ T0 i ≠ .sym .vMark ∧ T0 i ≠ .sym .uMark := by
    dsimp only [T0]
    by_cases hle : i ≤ hdrEndPos
    · rw [rtEnvTape_lt _ _ _ _ hle]
      have hc := hcleanA i h1' hle
      exact ⟨hc.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1⟩
    · by_cases hS : i = hdrEndPos + 1
      · subst hS; rw [rtEnvTape_start]; simp
      · by_cases hE : i = envEnd
        · subst hE; rw [rtEnvTape_end]; simp
        · set u := (i - (hdrEndPos + 2)).toNat
          have hu : u < (rtEnvBody s₀ qs).length := by simp [u, pStart, envEnd] at h2' hE ⊢; omega
          rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body A hdrEndPos s₀ qs hu]
          rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;> rw [h] <;> simp
  have hT0_noAtom (i : ℤ) (h1' : lo < i) (h2' : i < pStart) (hne : i ≠ pA) :
      T0 i ≠ .sym atomMark := by
    dsimp only [T0]
    by_cases hle : i ≤ hdrEndPos
    · rw [rtEnvTape_lt _ _ _ _ hle]; exact (hcleanA i h1' hle).2.2.1 hne
    · by_cases hS : i = hdrEndPos + 1
      · subst hS; rw [rtEnvTape_start]; cases neg <;> simp [atomMark]
      · by_cases hE : i = envEnd
        · subst hE; rw [rtEnvTape_end]; cases neg <;> simp [atomMark]
        · set u := (i - (hdrEndPos + 2)).toNat
          have hu : u < (rtEnvBody s₀ qs).length := by simp [u, pStart, envEnd] at h2' hE ⊢; omega
          rw [show i = hdrEndPos + 2 + (u : ℤ) by omega, rtEnvTape_body A hdrEndPos s₀ qs hu]
          rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
            (rw [h]; cases neg <;> simp [atomMark])
  -- Phase 1: write `[.idxStart, .idxSep, .idxEnd]` at `pStart`, mark `pVoc + 1` with `.vMark`,
  -- return to `pA + 1`.
  set dE := (envEnd - pA).toNat
  have hdE : pA + (dE : ℤ) = envEnd := by simp [dE, envEnd]; omega
  have hP1 : (SymProg.scanR (symEq (.sym .envEnd))).Runs T0 pA T0 envEnd lo hi (dE + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .envEnd)) T0 pA dE
      (fun q hq => by
        by_cases hle : pA + (q : ℤ) ≤ hdrEndPos
        · dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ hle]
          exact symEq_of_ne (hcleanA _ (by omega) hle).2.2.2.1
        · by_cases hS : pA + (q : ℤ) = hdrEndPos + 1
          · rw [hS]; dsimp only [T0]; rw [rtEnvTape_start]; simp
          · set u := (pA + (q : ℤ) - (hdrEndPos + 2)).toNat
            have hu : u < (rtEnvBody s₀ qs).length := by simp [u, dE, envEnd] at hq ⊢; omega
            rw [show pA + (q : ℤ) = hdrEndPos + 2 + (u : ℤ) by omega]
            dsimp only [T0]; rw [rtEnvTape_body A hdrEndPos s₀ qs hu]
            rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
              (rw [h]; simp))
      (by rw [hdE]; dsimp only [T0]; rw [rtEnvTape_end]; simp)
    rw [hdE] at hr; exact hr.mono_band (by simp [lo]; omega) (by simp [hi, pStart]; omega)
  have hP2 : (SymProg.move .left).Runs T0 envEnd T0 pStart lo hi 1 := by
    have hm' := SymProg.runs_move .left T0 envEnd
    simp only [KTMShift.delta_left] at hm'
    exact hm'.mono_band (by simp [lo, envEnd]; omega) (by simp [hi, pStart]; omega)
  set I1 := Function.update T0 pStart (.sym .idxStart)
  set I2 := Function.update I1 (pStart + 1) (.sym .idxSep)
  have hI3eq : Function.update I2 (pStart + 2) (.sym .idxEnd) =
      tapePatch T0 pStart (offSufList 0 0) := by
    funext i; dsimp only [I2, I1]
    by_cases h1 : i = pStart + 2
    · subst i; rw [Function.update_self, show pStart + 2 = pStart + ((2 : ℕ) : ℤ) by omega,
        tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; omega), offSufList_getElem]; simp
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = pStart + 1
      · subst i; rw [Function.update_self, show pStart + 1 = pStart + ((1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; omega), offSufList_getElem]; simp
      · rw [Function.update_of_ne h2]
        by_cases h3 : i = pStart
        · subst i; rw [Function.update_self]
          have hm0 := tapePatch_apply_of_mem T0 pStart (offSufList 0 0) (k := 0)
            (by rw [offSufList_length]; omega)
          simpa [offSufList_eq] using hm0.symm
        · rw [Function.update_of_ne h3]
          by_cases hlt : i < pStart
          · rw [tapePatch_apply_of_lt _ _ _ hlt]
          · rw [tapePatch_apply_of_ge _ _ _ (by rw [offSufList_length]; omega)]
  have hP3 : (SymProg.write (.sym .idxStart) .left).Runs T0 pStart I1 (pStart + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .idxStart) .left T0 pStart
    simp only [KTMShift.delta_left] at hw
    exact hw.mono_band (by simp [lo, pStart, envEnd]; omega) (by simp [hi]; omega)
  have hP4 : (SymProg.write (.sym .idxSep) .left).Runs I1 (pStart + 1) I2 (pStart + 2) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .idxSep) .left I1 (pStart + 1)
    simp only [KTMShift.delta_left, show pStart + 1 + 1 = pStart + 2 by omega] at hw
    exact hw.mono_band (by simp [lo, pStart, envEnd]; omega) (by simp [hi]; omega)
  have hP5 : (SymProg.write (.sym .idxEnd) .right).Runs I2 (pStart + 2)
      (tapePatch T0 pStart (offSufList 0 0)) (pStart + 1) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .idxEnd) .right I2 (pStart + 2)
    simp only [KTMShift.delta_right, hI3eq, show pStart + 2 + -1 = pStart + 1 by omega] at hw
    exact hw.mono_band (by simp [lo, pStart, envEnd]; omega) (by simp [hi]; omega)
  set dV := (pStart + 1 - pVoc).toNat
  have hdV : pStart + 1 - (dV : ℤ) = pVoc := by simp [dV, pStart, envEnd, pVoc]; omega
  have hP6 : (SymProg.scanL (symEq (.tok .vocabStart false))).Runs
      (tapePatch T0 pStart (offSufList 0 0)) (pStart + 1)
      (tapePatch T0 pStart (offSufList 0 0)) pVoc lo hi (dV + 1) := by
    have hr := SymProg.runs_scanL (symEq (.tok .vocabStart false))
      (tapePatch T0 pStart (offSufList 0 0)) (pStart + 1) dV
      (fun q hq => by
        by_cases hlt : pStart + 1 - (q : ℤ) < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [T0]
          by_cases hle : pStart + 1 - (q : ℤ) ≤ hdrEndPos
          · rw [rtEnvTape_lt _ _ _ _ hle]
            exact symEq_of_ne ((hcleanA _ (by simp [pVoc] at hdV; omega) hle).2.1 (by omega))
          · by_cases hS : pStart + 1 - (q : ℤ) = hdrEndPos + 1
            · rw [hS, rtEnvTape_start]; simp
            · by_cases hE : pStart + 1 - (q : ℤ) = envEnd
              · rw [hE, rtEnvTape_end]; simp
              · set u := (pStart + 1 - (q : ℤ) - (hdrEndPos + 2)).toNat
                have hu : u < (rtEnvBody s₀ qs).length := by
                  simp [u, pStart, envEnd] at hlt hE ⊢; omega
                rw [show pStart + 1 - (q : ℤ) = hdrEndPos + 2 + (u : ℤ) by omega,
                  rtEnvTape_body A hdrEndPos s₀ qs hu]
                rcases rtEnvBody_mem (List.getElem_mem hu) with h | h | h | h <;>
                  (rw [h]; simp)
        · set u := (pStart + 1 - (q : ℤ) - pStart).toNat
          rw [show pStart + 1 - (q : ℤ) = pStart + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; omega), offSufList_getElem]
          split_ifs <;> simp)
      (by rw [hdV, tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pVoc]; omega)]
          dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by simp [pVoc]; omega), hVocStart]; simp)
    rw [hdV] at hr; exact hr.mono_band (by simp [lo, pVoc]; omega) (by simp [hi]; omega)
  have hP7 : (SymProg.move .left).Runs (tapePatch T0 pStart (offSufList 0 0)) pVoc
      (tapePatch T0 pStart (offSufList 0 0)) (pVoc + 1) lo hi 1 := by
    have hm' := SymProg.runs_move .left (tapePatch T0 pStart (offSufList 0 0)) pVoc
    simp only [KTMShift.delta_left] at hm'
    exact hm'.mono_band (by simp [lo, pVoc]; omega) (by simp [hi, pStart, envEnd, pVoc]; omega)
  have hMarkPatch (pM : ℤ) (hpM : pM < pStart) (off : ℕ) :
      Function.update (tapePatch T0 pStart (offSufList off 0)) pM (.sym .vMark) =
        tapePatch (Function.update T0 pM (.sym .vMark)) pStart (offSufList off 0) := by
    exact tapePatch_update_lt T0 hpM _ _
  have hP8 : (SymProg.write (.sym .vMark) .left).Runs (tapePatch T0 pStart (offSufList 0 0))
      (pVoc + 1) (tapePatch (Function.update T0 (pVoc + 1) (.sym .vMark)) pStart (offSufList 0 0))
      (pVoc + 2) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .vMark) .left (tapePatch T0 pStart (offSufList 0 0))
      (pVoc + 1)
    simp only [KTMShift.delta_left, hMarkPatch (pVoc + 1) (by simp [pStart, envEnd, pVoc]; omega),
      show pVoc + 1 + 1 = pVoc + 2 by omega] at hw
    exact hw.mono_band (by simp [lo, pVoc]; omega) (by simp [hi, pStart, envEnd, pVoc]; omega)
  set dA0 := (pA - (pVoc + 2)).toNat
  have hdA0 : pVoc + 2 + (dA0 : ℤ) = pA := by
    have hpos0 := (hRelPos 0 (by have := R.isLt; omega)).1
    simp [dA0, pVoc]; omega
  have hP9 : (SymProg.scanR (symEq (.sym atomMark))).Runs
      (tapePatch (Function.update T0 (pVoc + 1) (.sym .vMark)) pStart (offSufList 0 0)) (pVoc + 2)
      (tapePatch (Function.update T0 (pVoc + 1) (.sym .vMark)) pStart (offSufList 0 0)) pA
      lo hi (dA0 + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym atomMark))
      (tapePatch (Function.update T0 (pVoc + 1) (.sym .vMark)) pStart (offSufList 0 0))
      (pVoc + 2) dA0
      (fun q hq => by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pVoc] at hdA0 ⊢; omega),
          Function.update_of_ne (by omega)]
        exact symEq_of_ne (hT0_noAtom _ (by simp [lo, pVoc]; omega)
          (by simp [pStart, envEnd]; omega) (by omega)))
      (by rw [hdA0, tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega),
            Function.update_of_ne (by simp [pVoc] at hdA0 ⊢; omega)]
          dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega), hpA]; simp [atomMark])
    rw [hdA0] at hr
    exact hr.mono_band (by simp [lo, pVoc]; omega) (by simp [hi, pStart, envEnd]; omega)
  have hP10 : (SymProg.move .left).Runs
      (tapePatch (Function.update T0 (pVoc + 1) (.sym .vMark)) pStart (offSufList 0 0)) pA
      (tapePatch (Function.update T0 (pVoc + 1) (.sym .vMark)) pStart (offSufList 0 0)) (pA + 1)
      lo hi 1 := by
    have hm' := SymProg.runs_move .left
      (tapePatch (Function.update T0 (pVoc + 1) (.sym .vMark)) pStart (offSufList 0 0)) pA
    simp only [KTMShift.delta_left] at hm'
    exact hm'.mono_band (by simp [lo]; omega) (by simp [hi, pStart, envEnd]; omega)
  -- Phase 2: loop `R.val` times accumulating `relOffsetSum τ m j`.
  have hRelLoop : ∀ r : ℕ, r ≤ R.val →
      let j := R.val - r
      let pRelJ := pVoc + 1 + (vocabRelPos τ j : ℤ)
      let pRelR := pVoc + 1 + (vocabRelPos τ R.val : ℤ)
      let remOff := relOffsetSum τ m R.val - relOffsetSum τ m j
      let remVoc := vocabRelPos τ R.val - vocabRelPos τ j
      ∃ tL ≤ (6 * remOff + 10 * remVoc + 1) * K,
        (SymProg.loop (symEq (.tok .uOne false)) relOffsetLoopBody).Runs
          (tapePatch (Function.update T0 pRelJ (.sym .vMark)) pStart
            (offSufList (relOffsetSum τ m j) 0)) (pA + 1 + (j : ℤ))
          (tapePatch (Function.update T0 pRelR (.sym .vMark)) pStart
            (offSufList (relOffsetSum τ m R.val) 0)) (pA + 1 + (R.val : ℤ)) lo hi tL := by
    intro r; induction r with
    | zero =>
      intro _; dsimp only; rw [Nat.sub_zero, Nat.sub_self, Nat.sub_self]
      have hcellEnd : tapePatch (Function.update T0 (pVoc + 1 + (vocabRelPos τ R.val : ℤ))
          (.sym .vMark)) pStart (offSufList (relOffsetSum τ m R.val) 0)
          (pA + 1 + (R.val : ℤ)) ≠ .tok .uOne false := by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega),
          Function.update_of_ne (by
            have hle := (hRelPos R.val R.isLt).1; simp [pVoc]; omega)]
        dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega)]
        rcases hAfterR with h | h <;> (rw [h]; simp)
      have hs := SymProg.runs_loop_stop (symEq (.tok .uOne false)) relOffsetLoopBody
        (A := tapePatch (Function.update T0 (pVoc + 1 + (vocabRelPos τ R.val : ℤ)) (.sym .vMark))
          pStart (offSufList (relOffsetSum τ m R.val) 0))
        (h := pA + 1 + (R.val : ℤ)) (symEq_of_ne hcellEnd)
      exact ⟨1, by dsimp only [K]; omega,
        hs.mono_band (by simp [lo]; omega) (by dsimp only [hi, pStart, envEnd]; omega)⟩
    | succ r ih =>
      intro hr; dsimp only; set j := R.val - (r + 1)
      have hjR : j < R.val := by omega
      have hjN : j < τ.numRels := lt_trans hjR R.isLt
      set a := τ.arity ⟨j, hjN⟩
      set blk := m ^ max a 1
      set off := relOffsetSum τ m j
      set pRelJ := pVoc + 1 + (vocabRelPos τ j : ℤ)
      set pRelNext := pVoc + 1 + (vocabRelPos τ (j + 1) : ℤ)
      set pJ := pA + 1 + (j : ℤ)
      have hoffNext : relOffsetSum τ m (j + 1) = off + blk * 2 := relOffsetSum_succ τ m hjN
      have hvocNext : vocabRelPos τ (j + 1) = vocabRelPos τ j + (1 + a) := vocabRelPos_succ τ hjN
      have hvocJ_lt : vocabRelPos τ j < (encodeVocab τ).length := (hRelPos j hjN).1
      have hcellJ : tapePatch (Function.update T0 pRelJ (.sym .vMark)) pStart
          (offSufList off 0) pJ = .tok .uOne false := by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pJ]; omega),
          Function.update_of_ne (by simp [pJ, pRelJ, pVoc]; omega)]
        dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by simp [pJ]; omega)]; exact hRU j hjR
      obtain ⟨tStep, htStep, hbody⟩ := runs_relOffsetLoopBody_step neg hm hordV hordA hDom hmU
        hVocStart hVoc hRU hcleanA hRelPos hRelAfter hT0_bl hT0_clean hjR
      have hjEq : R.val - r = j + 1 := by dsimp only [j]; omega
      obtain ⟨tR, htR, hRest⟩ := ih (by omega)
      have hRest' : (SymProg.loop (symEq (.tok .uOne false)) relOffsetLoopBody).Runs
          (tapePatch (Function.update T0 pRelNext (.sym .vMark)) pStart
            (offSufList (relOffsetSum τ m (j + 1)) 0)) (pA + 1 + ((j + 1 : ℕ) : ℤ))
          (tapePatch (Function.update T0 (pVoc + 1 + (vocabRelPos τ R.val : ℤ)) (.sym .vMark))
            pStart (offSufList (relOffsetSum τ m R.val) 0)) (pA + 1 + (R.val : ℤ)) lo hi tR := by
        simpa only [hjEq, pRelNext] using hRest
      have htR' : tR ≤ (6 * (relOffsetSum τ m R.val - relOffsetSum τ m (j + 1)) +
          10 * (vocabRelPos τ R.val - vocabRelPos τ (j + 1)) + 1) * K := by
        simpa only [hjEq] using htR
      have hStepBd : tStep + 1 ≤ (10 * blk + 10 * (1 + a)) * K := htStep
      have hDiffOff : relOffsetSum τ m R.val - off =
          (relOffsetSum τ m R.val - relOffsetSum τ m (j + 1)) + blk * 2 := by
        have hleR : relOffsetSum τ m (j + 1) ≤ relOffsetSum τ m R.val :=
          relOffsetSum_mono τ m (by omega) (by omega)
        omega
      have hDiffVoc : vocabRelPos τ R.val - vocabRelPos τ j =
          (vocabRelPos τ R.val - vocabRelPos τ (j + 1)) + (1 + a) := by
        have hleR : vocabRelPos τ (j + 1) ≤ vocabRelPos τ R.val :=
          vocabRelPos_mono τ (by omega) (by omega)
        omega
      have hAlg : (6 * (relOffsetSum τ m R.val - off) +
        10 * (vocabRelPos τ R.val - vocabRelPos τ j) + 1) * K =
          (6 * (relOffsetSum τ m R.val - relOffsetSum τ m (j + 1)) +
            10 * (vocabRelPos τ R.val - vocabRelPos τ (j + 1)) + 1) * K +
            (10 * blk + 10 * (1 + a)) * K + 2 * blk * K := by
        rw [hDiffOff, hDiffVoc]; ring
      have htComb : tStep + tR + 1 ≤ (6 * (relOffsetSum τ m R.val - off) +
            10 * (vocabRelPos τ R.val - vocabRelPos τ j) + 1) * K := by
        have hblk1 : 1 ≤ blk := Nat.one_le_pow _ _ hm
        have hK1 : 1 ≤ 2 * blk * K :=
          Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by dsimp only [K]; omega))
        linarith only [hStepBd, htR', hAlg, hK1]
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) relOffsetLoopBody
        (by rw [hcellJ]; simp) hbody hRest'
      exact ⟨_, htComb, hcomb.mono_band (by dsimp only [lo, pJ]; omega)
        (by dsimp only [hi, pStart, envEnd, pJ]; omega)⟩
  obtain ⟨tL, htL, hL⟩ := hRelLoop R.val (le_refl R.val)
  simp only [Nat.sub_self, relOffsetSum_zero, vocabRelPos_zero, Nat.sub_zero, Nat.cast_zero,
    add_zero] at hL htL
  rw [relOffsetSum_eq_relOffset τ m R] at hL htL
  -- Phase 3: scan left to `.vMark` at `pRelR`, handle `neg`, scan right to `pA + 1 + R.val`.
  set pRelR := pVoc + 1 + (vocabRelPos τ R.val : ℤ)
  set aR := τ.arity R
  set blkR := m ^ max aR 1
  have hblkR1 : 1 ≤ blkR := Nat.one_le_pow _ _ hm
  have hrelR_le : relOffset τ m R + blkR * 2 ≤ encLength τ m :=
    relOffset_add_block_le_encLength τ m R
  have hvocR_lt : vocabRelPos τ R.val < (encodeVocab τ).length := (hRelPos R.val R.isLt).1
  set dVR := (pA + 1 + (R.val : ℤ) - pRelR).toNat
  have hdVR : pA + 1 + (R.val : ℤ) - (dVR : ℤ) = pRelR := by simp [dVR, pRelR, pVoc]; omega
  have hQ1 : (SymProg.scanL (symEq (.sym .vMark))).Runs
      (tapePatch (Function.update T0 pRelR (.sym .vMark)) pStart (offSufList (relOffset τ m R) 0))
      (pA + 1 + (R.val : ℤ))
      (tapePatch (Function.update T0 pRelR (.sym .vMark)) pStart (offSufList (relOffset τ m R) 0))
      pRelR lo hi (dVR + 1) := by
    have hr' := SymProg.runs_scanL (symEq (.sym .vMark))
      (tapePatch (Function.update T0 pRelR (.sym .vMark)) pStart (offSufList (relOffset τ m R) 0))
      (pA + 1 + (R.val : ℤ)) dVR
      (fun q hq => by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega),
          Function.update_of_ne (by omega)]
        exact symEq_of_ne (hT0_clean _ (by simp [lo, pRelR, pVoc] at hdVR ⊢; omega)
          (by simp [pStart, envEnd]; omega)).2.2.2.2.2.1)
      (by rw [hdVR, tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd, pRelR, pVoc]; omega),
            Function.update_self]; simp)
    rw [hdVR] at hr'
    exact hr'.mono_band (by simp [lo, pRelR, pVoc]; omega) (by simp [hi, pStart, envEnd]; omega)
  have hPostNeg : ∃ tN ≤ (6 * blkR + 7 * aR + 10) * K,
      (if neg then
        computeArityPowBody.seq <| (SymProg.scanR (symEq (.sym .idxSep))).seq <|
          absorbIdxSepKeep.seq <| SymProg.scanL (symEq (.sym atomMark))
       else
        (SymProg.write (.tok .relTok false) .left).seq <|
          SymProg.scanR (symEq (.sym atomMark))).Runs
        (tapePatch (Function.update T0 pRelR (.sym .vMark)) pStart (offSufList (relOffset τ m R) 0))
        pRelR (tapePatch T0 pStart (offSufList baseOff 0)) pA lo hi tN := by
    cases neg with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      set Tr := tapePatch (Function.update T0 pRelR (.sym .vMark)) pStart
        (offSufList (relOffset τ m R) 0)
      have hRestR : Function.update Tr pRelR (.tok .relTok false) =
          tapePatch T0 pStart (offSufList (relOffset τ m R) 0) := by
        dsimp only [Tr]
        rw [tapePatch_update_lt _ (by simp [pStart, envEnd, pRelR, pVoc]; omega),
          Function.update_idem, Function.update_eq_self_iff.mpr (by
            dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by simp [pRelR, pVoc]; omega),
              show pRelR = wSepPos + 1 + ((1 + m + 1 + vocabRelPos τ R.val : ℕ) : ℤ) by
                simp [pRelR, pVoc]; omega,
              hVoc _ hvocR_lt, (hRelPos R.val R.isLt).2.1])]
      have hf1 : (SymProg.write (.tok .relTok false) .left).Runs Tr pRelR
          (tapePatch T0 pStart (offSufList (relOffset τ m R) 0)) (pRelR + 1) lo hi 1 := by
        have hw := SymProg.runs_write (.tok .relTok false) .left Tr pRelR
        simp only [KTMShift.delta_left, hRestR] at hw
        exact hw.mono_band (by simp [lo, pRelR, pVoc]; omega)
          (by simp [hi, pStart, envEnd, pRelR, pVoc]; omega)
      set dRA := (pA - (pRelR + 1)).toNat
      have hdRA : pRelR + 1 + (dRA : ℤ) = pA := by simp [dRA, pRelR, pVoc]; omega
      have hf2 : (SymProg.scanR (symEq (.sym atomMark))).Runs
          (tapePatch T0 pStart (offSufList (relOffset τ m R) 0)) (pRelR + 1)
          (tapePatch T0 pStart (offSufList (relOffset τ m R) 0)) pA lo hi (dRA + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym atomMark))
          (tapePatch T0 pStart (offSufList (relOffset τ m R) 0)) (pRelR + 1) dRA
          (fun q hq => by
            rw [tapePatch_apply_of_lt _ _ _
              (by dsimp only [pStart, envEnd, pRelR, pVoc] at hdRA ⊢; omega)]
            exact symEq_of_ne (hT0_noAtom _ (by simp [lo, pRelR, pVoc]; omega)
              (by simp [pStart, envEnd]; omega) (by omega)))
          (by rw [hdRA, tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
              dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega), hpA]; simp [atomMark])
        rw [hdRA] at hr'
        exact hr'.mono_band (by simp [lo, pRelR, pVoc]; omega) (by simp [hi, pStart, envEnd]; omega)
      have hdRA_le : 1 + (dRA + 1) ≤ K := by simp [dRA, K, D, pRelR, pVoc, envEnd]; omega
      have hK1 : K ≤ (6 * blkR + 7 * aR + 10) * K :=
        Nat.le_mul_of_pos_left K (by omega)
      exact ⟨_, by omega, hf1.seq hf2⟩
    | true =>
      simp only [↓reduceIte]
      have hvrSuccR : vocabRelPos τ (R.val + 1) = vocabRelPos τ R.val + (1 + aR) :=
        vocabRelPos_succ τ R.isLt
      have hvrLeR : vocabRelPos τ (R.val + 1) ≤ (encodeVocab τ).length := by
        rw [← vocabRelPos_numRels τ]
        exact vocabRelPos_mono τ (by omega) (le_refl _)
      obtain ⟨tPow, htPow, hPow⟩ := runs_computeArityPowBody (T := T0) (wSepPos := wSepPos)
        (pRel := pRelR) (pStart := pStart) (m := m) (a := aR) (off := relOffset τ m R) hm
        (by simp [pRelR, pVoc]; omega)
        (by dsimp only [pRelR, pVoc, pStart, envEnd]; omega)
        (by dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega)]; exact hDom)
        (fun k hk => by dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega)]; exact hmU k hk)
        (by dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega),
              show wSepPos + 2 + (m : ℤ) = pVoc by simp [pVoc]; omega, hVocStart]; simp)
        (by dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by simp [pRelR, pVoc]; omega),
              show pRelR = wSepPos + 1 + ((1 + m + 1 + vocabRelPos τ R.val : ℕ) : ℤ) by
                simp [pRelR, pVoc]; omega,
              hVoc _ hvocR_lt, (hRelPos R.val R.isLt).2.1])
        (fun k hk => by
          dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by simp [pRelR, pVoc]; omega),
            show pRelR + 1 + (k : ℤ) =
              wSepPos + 1 + ((1 + m + 1 + (vocabRelPos τ R.val + 1 + k) : ℕ) : ℤ) by
                simp [pRelR, pVoc]; omega,
            hVoc _ (by omega), (hRelPos R.val R.isLt).2.2 k hk])
        (by rw [show pRelR + 1 + (aR : ℤ) =
              pVoc + 1 + ((vocabRelPos τ R.val + 1 + τ.arity ⟨R.val, R.isLt⟩ : ℕ) : ℤ) by
                simp [pRelR, aR]; omega, hRelAfter R.val R.isLt]; split_ifs <;> simp)
        hT0_bl hT0_clean
      have ht1 := hPow.mono_band (lo' := lo) (hi' := hi) (le_refl _)
        (by simp only [hi]; dsimp only [blkR] at hrelR_le; omega)
      set pSepR := pStart + 1 + (relOffset τ m R : ℤ)
      set dSR := (pSepR - (pRelR + 1)).toNat
      have hdSR : pRelR + 1 + (dSR : ℤ) = pSepR := by
        simp [dSR, pSepR, pRelR, pVoc, pStart, envEnd]; omega
      have ht2 : (SymProg.scanR (symEq (.sym .idxSep))).Runs
          (tapePatch T0 pStart (offSufList (relOffset τ m R) blkR)) (pRelR + 1)
          (tapePatch T0 pStart (offSufList (relOffset τ m R) blkR)) pSepR lo hi (dSR + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .idxSep))
          (tapePatch T0 pStart (offSufList (relOffset τ m R) blkR)) (pRelR + 1) dSR
          (fun q hq => by
            by_cases hlt : pRelR + 1 + (q : ℤ) < pStart
            · rw [tapePatch_apply_of_lt _ _ _ hlt]
              exact symEq_of_ne (hT0_clean _ (by simp [lo, pRelR, pVoc]; omega) hlt).2.1
            · set u := (pRelR + 1 + (q : ℤ) - pStart).toNat
              rw [show pRelR + 1 + (q : ℤ) = pStart + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _
                  (by rw [offSufList_length]; dsimp only [dSR, pSepR] at hq ⊢; omega),
                offSufList_getElem]
              have hne : u ≠ relOffset τ m R + 1 := by simp [u, dSR, pSepR] at hq ⊢; omega
              split_ifs <;> first | omega | simp)
          (by rw [hdSR, show pSepR = pStart + ((relOffset τ m R + 1 : ℕ) : ℤ) by
                dsimp only [pSepR]; omega,
                tapePatch_apply_of_mem _ _ _ (by rw [offSufList_length]; omega), offSufList_getElem]
              simp)
        rw [hdSR] at hr'
        exact hr'.mono_band (by simp [lo, pRelR, pVoc]; omega) (by simp [hi, pSepR]; omega)
      have hAbs := runs_absorbIdxSepKeep (T := T0) (pStart := pStart) (off := relOffset τ m R)
        (k := blkR) hblkR1
      have hAbsFinEq : ([MCAlpha.sym .idxStart] ++
          List.replicate (relOffset τ m R + blkR) (.tok .uOne false) ++
          [.sym .idxSep, .sym .idxEnd]) = offSufList baseOff 0 := by
        simp [baseOff, blkR, aR, offSufList_eq]
      rw [hAbsFinEq] at hAbs
      have ht3 := hAbs.mono_band (lo' := lo) (hi' := hi)
        (by simp [lo, pStart, envEnd]; omega) (by simp [hi]; omega)
      set pSepR' := pStart + 1 + ((relOffset τ m R + blkR : ℕ) : ℤ)
      set dBackA := (pSepR' - pA).toNat
      have hdBackA : pSepR' - (dBackA : ℤ) = pA := by simp [dBackA, pSepR', pStart, envEnd]; omega
      have ht4 : (SymProg.scanL (symEq (.sym atomMark))).Runs
          (tapePatch T0 pStart (offSufList baseOff 0)) pSepR'
          (tapePatch T0 pStart (offSufList baseOff 0)) pA lo hi (dBackA + 1) := by
        have hr' := SymProg.runs_scanL (symEq (.sym atomMark))
          (tapePatch T0 pStart (offSufList baseOff 0)) pSepR' dBackA
          (fun q hq => by
            by_cases hlt : pSepR' - (q : ℤ) < pStart
            · rw [tapePatch_apply_of_lt _ _ _ hlt]
              exact symEq_of_ne (hT0_noAtom _ (by simp [lo] at hdBackA ⊢; omega) hlt (by omega))
            · set u := (pSepR' - (q : ℤ) - pStart).toNat
              rw [show pSepR' - (q : ℤ) = pStart + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by
                  rw [offSufList_length]
                  simp only [u, baseOff, blkR, aR, pSepR', ↓reduceIte] at hlt ⊢; omega),
                offSufList_getElem]
              split_ifs <;> simp [atomMark])
          (by rw [hdBackA, tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
              dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega), hpA]; simp [atomMark])
        rw [hdBackA] at hr'
        exact hr'.mono_band (by simp [lo]; omega) (by simp [hi, pSepR']; omega)
      have hKpow : 2 * ((pStart - wSepPos).toNat + relOffset τ m R) + 4 * blkR + 36 ≤ K := by
        simp [K, D, pStart, envEnd]; omega
      have htPow' : tPow ≤ (6 * blkR + 7 * aR + 6) * K :=
        Nat.le_trans htPow (Nat.mul_le_mul_left _ hKpow)
      have hExtra : dSR + 1 + (blkR + 4) + (dBackA + 1) ≤ 4 * K := by
        have h1' : dSR ≤ D + encLength τ m + 2 := by
          simp [dSR, D, pSepR, pStart, pRelR, pVoc, envEnd]; omega
        have h2' : dBackA ≤ D + encLength τ m + 2 := by
          simp [dBackA, D, pSepR', pStart, envEnd]; omega
        simp [K]; omega
      have hAlg : (6 * blkR + 7 * aR + 10) * K = (6 * blkR + 7 * aR + 6) * K + 4 * K := by ring
      exact ⟨_, by omega, ht1.seq (ht2.seq (ht3.seq ht4))⟩
  obtain ⟨tN, htN, hN⟩ := hPostNeg
  have hQ2 : (SymProg.scanR
      (fun g => symEq (.tok .tSep false) g || symEq (.tok .tEnd false) g)).Runs
      (tapePatch T0 pStart (offSufList baseOff 0)) pA
      (tapePatch T0 pStart (offSufList baseOff 0)) (pA + 1 + (R.val : ℤ)) lo hi (R.val + 2) := by
    have hr' := SymProg.runs_scanR
      (fun g => symEq (.tok .tSep false) g || symEq (.tok .tEnd false) g)
      (tapePatch T0 pStart (offSufList baseOff 0)) pA (R.val + 1)
      (fun q hq => by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
        dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega)]
        cases q with
        | zero => simp only [Nat.cast_zero, add_zero, hpA]; cases neg <;> simp
        | succ q' =>
          rw [show pA + ((q' + 1 : ℕ) : ℤ) = pA + 1 + (q' : ℤ) by omega, hRU q' (by omega)]
          simp)
      (by rw [show pA + ((R.val + 1 : ℕ) : ℤ) = pA + 1 + (R.val : ℤ) by omega,
            tapePatch_apply_of_lt _ _ _ (by simp [pStart, envEnd]; omega)]
          dsimp only [T0]; rw [rtEnvTape_lt _ _ _ _ (by omega)]
          rcases hAfterR with h | h <;> (rw [h]; simp))
    rw [show pA + ((R.val + 1 : ℕ) : ℤ) = pA + 1 + (R.val : ℤ) by omega] at hr'
    exact hr'.mono_band (by simp [lo]; omega) (by simp [hi, pStart, envEnd]; omega)
  have hVocBound : vocabRelPos τ R.val + aR ≤ (encodeVocab τ).length := by
    have h1 : vocabRelPos τ (R.val + 1) = vocabRelPos τ R.val + (1 + aR) :=
      vocabRelPos_succ τ R.isLt
    have h2 : vocabRelPos τ (R.val + 1) ≤ (encodeVocab τ).length := by
      rw [← vocabRelPos_numRels τ]
      exact vocabRelPos_mono τ (by omega) (le_refl _)
    omega
  have hPrep : (dE + 1) + 1 + 1 + 1 + 1 + (dV + 1) + 1 + 1 + (dA0 + 1) + 1 + (dVR + 1) +
      (R.val + 2) ≤ 9 * K := by
    have h1' : dE ≤ D := by simp [dE, D]; omega
    have h2' : dV ≤ D + 2 := by simp [dV, D, pStart, envEnd, pVoc]; omega
    have h3' : dA0 ≤ D := by simp [dA0, D, pVoc, envEnd]; omega
    have h4' : dVR ≤ D := by simp [dVR, D, pRelR, pVoc, envEnd]; omega
    have h5' : R.val ≤ D := by simp [D, envEnd]; omega
    simp [K]; omega
  have hTotK : (6 * relOffset τ m R + 10 * vocabRelPos τ R.val + 1) * K +
      (6 * blkR + 7 * aR + 10) * K + 9 * K ≤
      (10 * encLength τ m + 10 * (encodeVocab τ).length + 20) * K := by
    rw [show (6 * relOffset τ m R + 10 * vocabRelPos τ R.val + 1) * K +
          (6 * blkR + 7 * aR + 10) * K + 9 * K =
        (6 * relOffset τ m R + 6 * blkR + 10 * vocabRelPos τ R.val + 7 * aR + 20) * K by ring]
    exact Nat.mul_le_mul_right K (by omega)
  exact ⟨_, by linarith only [htL, htN, hPrep, hTotK], hP1.seq (hP2.seq (hP3.seq (hP4.seq
    (hP5.seq (hP6.seq (hP7.seq (hP8.seq (hP9.seq (hP10.seq
      (hL.seq (hQ1.seq (hN.seq hQ2))))))))))))⟩

end Papers.arxiv_2502_12939
