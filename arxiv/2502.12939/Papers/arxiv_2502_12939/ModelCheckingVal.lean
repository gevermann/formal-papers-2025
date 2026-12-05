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

public import Papers.arxiv_2502_12939.ModelCheckingValPos
import Mathlib.Tactic.Linarith

/-!
# Total `π`-Section Validation (`runs_validatePi_total`)

Combines the arity-`0` (`runs_validatePiRelStep_zero`) and positive-arity
(`runs_validatePiRelStep_pos`) relation validation steps into the total verification of
`validatePi` over a `PostPhase0` tape with a validated header.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section ValidatePiTotal

variable {K : Type u} [Semiring K] {bo : BranchOrder K}


private theorem runs_validatePiRelStep (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    {toks rest : List HdrTok} {pi : List K} {piStartPos : ℤ} {m : ℕ} {τ : RelVocab}
    (hP : PostPhase0 T toks pi piStartPos) (hm : 1 ≤ m)
    (htoks : toks = (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
      .envStart :: rest)
    (hnoDom : ∀ j : ℕ, 0 < j → (hj : j < toks.length) → toks[j]'hj ≠ .domStart)
    {r pos : ℕ} (hr : r < τ.numRels) (hpos : pos ≤ pi.length)
    (hSave : ∀ hlt : pos < pi.length, regs .rSave = pi[pos]'hlt) :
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
          (∃ _ : a = 0, ∃ h2m : pos + 2 * m ≤ P,
            ¬ ((∀ (j : ℕ) (hj : j < m), pi[pos + j]'(by omega) = pi[pos]'(by omega)) ∧
               (∀ (j : ℕ) (hj : j < m),
                 pi[pos + m + j]'(by omega) = pi[pos + m]'(by omega))))) ∧
        t ≤ (10 * rem + 10 * a + 16) * C ∧
        piStartPos ≤ hFin ∧ hFin ≤ hi ∧ TFin hFin = .inl (.sym .flagErr))) := by
  by_cases ha0 : τ.arity ⟨r, hr⟩ = 0
  · exact runs_validatePiRelStep_zero regs T hP hm htoks hnoDom hr hpos hSave ha0
  · exact runs_validatePiRelStep_pos regs T hP hm htoks hnoDom hr hpos hSave (by omega)

private theorem runs_validatePi_relLoop (T : ℤ → MCAlpha ⊕ K)
    {toks rest : List HdrTok} {pi : List K} {piStartPos : ℤ} {m : ℕ} {τ : RelVocab}
    (hP : PostPhase0 T toks pi piStartPos) (hm : 1 ≤ m)
    (htoks : toks = (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
      .envStart :: rest)
    (hnoDom : ∀ j : ℕ, 0 < j → (hj : j < toks.length) → toks[j]'hj ≠ .domStart)
    (k : ℕ) (hk : k ≤ τ.numRels) (rcur : MCReg → K) :
    let P := pi.length
    let wSepPos := piStartPos + (P : ℤ) + 1
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := hdrEndPos + 3 * (P : ℤ) + 6
    let posV := 1 + m
    let C := 20 * (P + toks.length + 1) + 80
    let r := τ.numRels - k
    let pos := relOffsetSum τ m r
    pos ≤ P →
    (∀ hlt : pos < P, rcur .rSave = pi[pos]'hlt) →
    ∃ (rL : MCReg → K) (TL : ℤ → MCAlpha ⊕ K) (hL : ℤ) (tL : ℕ),
      rL .rZero = rcur .rZero ∧ rL .rOne = rcur .rOne ∧
      tL ≤ (10 * (P - pos) + 11 * (toks.length - (posV + 1 + vocabRelPos τ r)) + 18) * C ∧
      (mcWhile (K := K) (bo := bo) (isSym (.tok .relTok false)) validatePiRelStep).Runs
        rcur (piLoopTape T piStartPos hdrEndPos P pos)
        (wSepPos + 1 + ((posV + 1 + vocabRelPos τ r : ℕ) : ℤ)) rL TL hL piStartPos hi tL ∧
      ((∃ henc : encLength τ m ≤ P,
        (∀ (R : Fin τ.numRels), r ≤ R.val → (h0 : τ.arity R = 0) →
          have hrel : relOffset τ m R + m * 2 ≤ P := by
            have := relOffset_add_block_le_encLength τ m R; simp [h0] at this; omega
          (∀ (j : ℕ) (hj : j < m), pi[relOffset τ m R + j]'(by omega) =
            pi[relOffset τ m R]'(by omega)) ∧
          (∀ (j : ℕ) (hj : j < m), pi[relOffset τ m R + m + j]'(by omega) =
            pi[relOffset τ m R + m]'(by omega))) ∧
        TL = piLoopTape T piStartPos hdrEndPos P (encLength τ m) ∧
        hL = wSepPos + 1 + ((posV + 1 + (encodeVocab τ).length : ℕ) : ℤ)) ∨
       ((P < encLength τ m ∨
          ∃ (R : Fin τ.numRels), r ≤ R.val ∧ ∃ (_ : τ.arity R = 0),
            ∃ (hrel : relOffset τ m R + m * 2 ≤ P),
              ¬ ((∀ (j : ℕ) (hj : j < m), pi[relOffset τ m R + j]'(by omega) =
                  pi[relOffset τ m R]'(by omega)) ∧
                 (∀ (j : ℕ) (hj : j < m), pi[relOffset τ m R + m + j]'(by omega) =
                  pi[relOffset τ m R + m]'(by omega)))) ∧
        piStartPos ≤ hL ∧ hL ≤ hi ∧ TL hL = .inl (.sym .flagErr))) := by
  induction k generalizing rcur with
  | zero =>
    dsimp only; intro hpos hS
    set P := pi.length
    set wSepPos := piStartPos + (P : ℤ) + 1
    set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    set hi := hdrEndPos + 3 * (P : ℤ) + 6
    set posV := 1 + m
    set C := 20 * (P + toks.length + 1) + 80
    simp only [Nat.sub_zero, vocabRelPos_numRels, relOffsetSum_numRels] at hpos hS ⊢
    have hposE_lt : posV + 1 + (encodeVocab τ).length < toks.length := by
      have hl := congrArg List.length htoks; simp [encodeUnary_eq_replicate] at hl; omega
    have htokE : toks[posV + 1 + (encodeVocab τ).length]'hposE_lt = .envStart := by
      have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++
          (HdrTok.vocabStart :: encodeVocab τ)).length = posV + 1 + (encodeVocab τ).length := by
        simp [encodeUnary_eq_replicate, posV]; omega
      have hdropE : toks.drop (posV + 1 + (encodeVocab τ).length) = .envStart :: rest := by
        rw [htoks, List.drop_append, hlen1, Nat.sub_self, List.drop_zero,
          ← hlen1, List.drop_length, List.nil_append]
      rw [List.drop_eq_getElem_cons hposE_lt] at hdropE
      exact (List.cons.inj hdropE).1
    have hcellE : piLoopTape T piStartPos hdrEndPos P (encLength τ m)
        (wSepPos + 1 + ((posV + 1 + (encodeVocab τ).length : ℕ) : ℤ)) =
        .inl (.tok .envStart false) := by
      rw [piLoopTape_ge_wSep (by omega) (by omega), piBaseTape_lt (by omega),
        hP.htoks _ hposE_lt, htokE]
    have h1 : 1 ≤ (10 * (P - encLength τ m) +
        11 * (toks.length - (posV + 1 + (encodeVocab τ).length)) + 18) * C :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by simp [C]))
    exact ⟨rcur, piLoopTape T piStartPos hdrEndPos P (encLength τ m),
      wSepPos + 1 + ((posV + 1 + (encodeVocab τ).length : ℕ) : ℤ), 1, rfl, rfl, h1,
      (FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .relTok false)) validatePiRelStep rcur _ _
        (by rw [hcellE]; simp)).mono_band (by omega) (by omega),
      Or.inl ⟨hpos, fun R hge => absurd hge (by have := R.isLt; omega), rfl, rfl⟩⟩
  | succ k ih =>
    dsimp only; intro hpos hS
    set P := pi.length
    set wSepPos := piStartPos + (P : ℤ) + 1
    set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    set hi := hdrEndPos + 3 * (P : ℤ) + 6
    set posV := 1 + m
    set C := 20 * (P + toks.length + 1) + 80
    set r := τ.numRels - (k + 1)
    have hr : r < τ.numRels := by omega
    set pos := relOffsetSum τ m r
    set a := τ.arity ⟨r, hr⟩
    set blk := m ^ max a 1
    have hposNext_lt : posV + 1 + vocabRelPos τ (r + 1) < toks.length := by
      have hvr : vocabRelPos τ (r + 1) ≤ (encodeVocab τ).length :=
        vocabRelPos_le_length τ (by omega)
      have hl := congrArg List.length htoks; simp [encodeUnary_eq_replicate] at hl; omega
    have hposRel_lt : posV + 1 + vocabRelPos τ r < toks.length := by
      rw [vocabRelPos_succ τ hr] at hposNext_lt; omega
    have htokRel : toks[posV + 1 + vocabRelPos τ r]'hposRel_lt = .relTok := by
      have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]).length =
          posV + 1 := by simp [encodeUnary_eq_replicate, posV]; omega
      have hsub : toks = ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]) ++
          (encodeVocab τ ++ .envStart :: rest) := by rw [htoks]; simp [List.append_assoc]
      have hdropV1 : toks.drop (posV + 1) = encodeVocab τ ++ .envStart :: rest := by
        rw [hsub, List.drop_append, hlen1, Nat.sub_self, List.drop_zero,
          ← hlen1, List.drop_length, List.nil_append]
      have hvrLe : vocabRelPos τ r ≤ (encodeVocab τ).length := vocabRelPos_le_length τ (by omega)
      have hd := List.drop_eq_getElem_cons hposRel_lt
      rw [← List.drop_drop, hdropV1, List.drop_append_of_le_length hvrLe,
        encodeVocab_drop_vocabRelPos τ (by omega)] at hd
      have hdp : (List.finRange τ.numRels).drop r =
          ⟨r, hr⟩ :: (List.finRange τ.numRels).drop (r + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hr])]; simp
      rw [hdp, List.map_cons, List.flatten_cons, List.cons_append] at hd
      exact (List.cons.inj hd).1.symm
    have hcellRel : piLoopTape T piStartPos hdrEndPos P pos
        (wSepPos + 1 + ((posV + 1 + vocabRelPos τ r : ℕ) : ℤ)) = .inl (.tok .relTok false) := by
      rw [piLoopTape_ge_wSep (by omega) (by omega), piBaseTape_lt (by omega),
        hP.htoks _ hposRel_lt, htokRel]
    obtain ⟨rStep, TStep, hStep, tStep, hrS0, hrS1, hrunStep, hresStep⟩ :=
      runs_validatePiRelStep (K := K) (bo := bo) rcur T hP hm htoks hnoDom hr hpos hS
    have hrNext : τ.numRels - k = r + 1 := by omega
    have hposSucc : relOffsetSum τ m (r + 1) = pos + blk * 2 := relOffsetSum_succ τ m hr
    have hrelOff : relOffset τ m ⟨r, hr⟩ = pos := (relOffsetSum_eq_relOffset τ m ⟨r, hr⟩).symm
    rcases hresStep with ⟨hblkLe, hconstR, htStep, rfl, rfl, hSnext⟩ |
        ⟨hfailR, htStep, hloE, hhiE, herrE⟩
    · have hposNextLe : pos + blk * 2 ≤ P := by
        dsimp only [P, pos, blk, a] at hpos hblkLe ⊢; omega
      obtain ⟨rL, TL, hL, tRest, hrL0, hrL1, htRest, hrunRest, hresRest⟩ :=
        ih (by omega) rStep (by rw [hrNext, hposSucc]; exact hposNextLe)
          (fun hlt => by
            have hlt' : pos + blk * 2 < P := by rw [hrNext, hposSucc] at hlt; exact hlt
            convert hSnext hlt' using 2; rw [hrNext, hposSucc])
      rw [hrNext, hposSucc] at hrunRest htRest
      have hvrDiff : toks.length - (posV + 1 + vocabRelPos τ r) =
          toks.length - (posV + 1 + vocabRelPos τ (r + 1)) + (1 + a) := by
        have hvs := vocabRelPos_succ τ hr
        dsimp only [a] at hvs ⊢; omega
      have hremDiff : P - pos = P - (pos + blk * 2) + blk * 2 := by omega
      have hStepBd : tStep ≤ (20 * blk + 10 * (1 + a)) * C := htStep
      have hRestBd : tRest ≤ (10 * (P - (pos + blk * 2)) +
          11 * (toks.length - (posV + 1 + vocabRelPos τ (r + 1))) + 18) * C := htRest
      have htot : (10 * (P - pos) + 11 * (toks.length - (posV + 1 + vocabRelPos τ r)) + 18) * C =
          (10 * (P - (pos + blk * 2)) +
            11 * (toks.length - (posV + 1 + vocabRelPos τ (r + 1))) + 18) * C +
          (20 * blk + 10 * (1 + a)) * C + (1 + a) * C := by rw [hvrDiff, hremDiff]; ring
      have htOk : tStep + tRest + 1 ≤
          (10 * (P - pos) + 11 * (toks.length - (posV + 1 + vocabRelPos τ r)) + 18) * C := by
        have hC1 : 1 ≤ (1 + a) * C :=
          Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by dsimp only [C]; omega))
        linarith only [hStepBd, hRestBd, htot, hC1]
      have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .relTok false)) validatePiRelStep
        (by rw [hcellRel]; simp) hrunStep hrunRest
      refine ⟨rL, TL, hL, _, by rw [hrL0, hrS0], by rw [hrL1, hrS1], htOk,
        hcomb.mono_band (le_min (by clear hrunStep hrunRest hcomb ih; omega) (le_refl _))
          (max_le (by clear hrunStep hrunRest hcomb ih; omega) (le_refl _)), ?_⟩
      rcases hresRest with ⟨hencLe, hconstRest, hTL, hhL⟩ | ⟨hfailRest, hloF, hhiF, herrF⟩
      · refine Or.inl ⟨hencLe, fun R hge h0 => ?_, hTL, hhL⟩
        by_cases hEq : R.val = r
        · have hREq : R = ⟨r, hr⟩ := Fin.ext hEq
          subst hREq
          have h2m : pos + 2 * m ≤ P := by
            have := relOffset_add_block_le_encLength τ m ⟨r, hr⟩
            simp only [h0, hrelOff, max_eq_right (Nat.zero_le 1), pow_one] at this
            dsimp only [P, pos] at hencLe ⊢; omega
          simpa only [hrelOff] using hconstR h0 h2m
        · exact hconstRest R (by omega) h0
      · refine Or.inr ⟨?_, hloF, hhiF, herrF⟩
        rcases hfailRest with hlt | ⟨R, hge, h0, hrel, hnot⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨R, by omega, h0, hrel, hnot⟩
    · have haLe : a ≤ toks.length - (posV + 1 + vocabRelPos τ r) := by
        have hvs := vocabRelPos_succ τ hr
        dsimp only [a] at hvs ⊢; omega
      have hStepBd : tStep ≤ (10 * (P - pos) + 10 * a + 16) * C := htStep
      have hbound : (10 * (P - pos) + 10 * a + 16) * C + 2 ≤
          (10 * (P - pos) + 11 * (toks.length - (posV + 1 + vocabRelPos τ r)) + 18) * C := by
        have h1 := Nat.mul_le_mul_right C (show 10 * (P - pos) + 10 * a + 17 ≤
          10 * (P - pos) + 11 * (toks.length - (posV + 1 + vocabRelPos τ r)) + 18 by
            clear hrunStep ih; omega)
        have h2 : (10 * (P - pos) + 10 * a + 17) * C =
            (10 * (P - pos) + 10 * a + 16) * C + C := by ring
        have hC2 : 2 ≤ C := by dsimp only [C]; omega
        linarith only [h1, h2, hC2]
      have htFail : tStep + 1 + 1 ≤
          (10 * (P - pos) + 11 * (toks.length - (posV + 1 + vocabRelPos τ r)) + 18) * C := by
        linarith only [hStepBd, hbound]
      have hstop := (FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .relTok false)) validatePiRelStep rStep TStep hStep
        (by rw [herrE]; simp)).mono_band (lo' := piStartPos) (hi' := hi) hloE hhiE
      have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .relTok false)) validatePiRelStep
        (by rw [hcellRel]; simp) hrunStep hstop
      refine ⟨rStep, TStep, hStep, _, hrS0, hrS1, htFail,
        hcomb.mono_band (le_min (by clear hrunStep hstop hcomb ih; omega) (le_refl _))
          (max_le (by clear hrunStep hstop hcomb ih; omega) (le_refl _)),
        Or.inr ⟨?_, hloE, hhiE, herrE⟩⟩
      rcases hfailR with hlt | ⟨h0, h2m, hnot⟩
      · have hleEnc : pos + blk * 2 ≤ encLength τ m := by
          have := relOffset_add_block_le_encLength τ m ⟨r, hr⟩
          simpa only [hrelOff] using this
        exact Or.inl (by dsimp only [P, pos, blk, a] at hlt hleEnc ⊢; omega)
      · exact Or.inr ⟨⟨r, hr⟩, le_refl _, h0, by simpa only [hrelOff, mul_comm 2 m] using h2m,
          by simpa only [hrelOff] using hnot⟩

/-! ### Part 4: Total Verification of `validatePi` -/

/-- Total verification of `validatePi`: on a `PostPhase0` tape whose header is `encodeHdrBody τ m φ
s` (`1 ≤ m`), `validatePi` runs in `O((|pi| + |toks|)²)` time and `O(|pi| + |toks|)` space,
restoring `T` at `wSepPos` iff `∃ π : KInterp τ (Fin m) K, encodeInterpFin τ π = pi` (otherwise
halting on `.flagErr`). -/
theorem runs_validatePi_total (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    {τ : RelVocab} {m : ℕ} {O : Set RelOp} {φ : FOFormula τ O} {s : List (ℕ × Fin m)}
    {pi : List K} {piStartPos : ℤ}
    (hm : 1 ≤ m) (hP : PostPhase0 T (encodeHdrBody τ m φ s) pi piStartPos) :
    let toks := encodeHdrBody τ m φ s
    let P := pi.length
    let wSepPos := piStartPos + (P : ℤ) + 1
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := hdrEndPos + 3 * (P : ℤ) + 6
    let C := 20 * (P + toks.length + 1) + 80
    ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (t : ℕ),
      regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
      t ≤ (12 * P + 12 * toks.length + 30) * C ∧
      (validatePi (K := K) (bo := bo)).Runs regs T wSepPos regsFin TFin hFin piStartPos hi t ∧
      ((∃ π : KInterp τ (Fin m) K, encodeInterpFin τ π = pi ∧ TFin = T ∧ hFin = wSepPos) ∨
       (piStartPos ≤ hFin ∧ hFin ≤ hi ∧ TFin hFin = .inl (.sym .flagErr) ∧
        ¬ ∃ π : KInterp τ (Fin m) K, encodeInterpFin τ π = pi)) := by
  dsimp only
  set toks := encodeHdrBody τ m φ s
  set P := pi.length
  set wSepPos := piStartPos + (P : ℤ) + 1
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set hi := hdrEndPos + 3 * (P : ℤ) + 6
  set C := 20 * (P + toks.length + 1) + 80
  set rest := encodeEnv s ++ .formStart :: encodeFormula φ
  have htoks : toks = (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
      .envStart :: rest := by
    simp [toks, encodeHdrBody_eq, rest, List.append_assoc]
  have hnoDom : ∀ j : ℕ, 0 < j → (hj : j < toks.length) → toks[j]'hj ≠ .domStart :=
    fun _ hj0 hj => encodeHdrBody_no_domStart_pos τ m φ s hj0 hj
  set posV := 1 + m
  have hposV_lt : posV < toks.length := by
    have hl := congrArg List.length htoks; simp [encodeUnary_eq_replicate] at hl; omega
  -- Step 1: `measurePiLen`.
  obtain ⟨r1, t1, hr1_0, hr1_1, ht1, hrun1⟩ := runs_measurePiLen (K := K) (bo := bo) regs T hP
  have hT1Eq : tapePatch T (hdrEndPos + 1)
      (([MCAlpha.sym .idxSep] ++ List.replicate P (MCAlpha.tok .uOne false) ++
        [MCAlpha.sym .idxEnd]).map Sum.inl) = piBaseTape T hdrEndPos P P := by
    simp [piBaseTape_eq]
  rw [hT1Eq] at hrun1
  have hrun1' := hrun1.mono_band (lo' := piStartPos) (hi' := hi) (le_refl _) (by simp [hi]; omega)
  -- Step 2: `initPiMark`.
  have hinitRaw := runs_initPiMark (K := K) (bo := bo) r1 (piBaseTape T hdrEndPos P P)
    (pi := pi) (piStartPos := piStartPos) (hi := hi) (by simp [hi, hdrEndPos]; omega)
    (by rw [piBaseTape_lt (by omega)]; exact hP.hpiStart)
    (fun k hk => by rw [piBaseTape_lt (by omega)]; exact hP.hpi k hk)
    (by rw [piBaseTape_lt (by omega)]; exact hP.hwSep)
  obtain ⟨r2, t2, hr2_0, hr2_1, ht2, hrun2, hSave0⟩ :
      ∃ (r2 : MCReg → K) (t2 : ℕ), r2 .rZero = r1 .rZero ∧ r2 .rOne = r1 .rOne ∧
        t2 ≤ 2 * P + 6 ∧
        (initPiMark (K := K) (bo := bo)).Runs r1 (piBaseTape T hdrEndPos P P) wSepPos r2
          (piLoopTape T piStartPos hdrEndPos P 0) wSepPos piStartPos hi t2 ∧
        (∀ hlt : 0 < P, r2 .rSave = pi[0]'hlt) := by
    by_cases hPpos : 0 < pi.length
    · simp only [hPpos, ↓reduceDIte] at hinitRaw
      have hTeq : Function.update (piBaseTape T hdrEndPos P P) (piStartPos + 1)
          (.inl (.sym .piMark)) = piLoopTape T piStartPos hdrEndPos P 0 := by
        simp [piLoopTape_eq, P, hPpos]
      rw [hTeq] at hinitRaw
      exact ⟨Function.update r1 .rSave (pi[0]'hPpos), 2 * P + 6, by simp, by simp, le_refl _,
        hinitRaw, fun _ => by simp⟩
    · simp only [hPpos, ↓reduceDIte] at hinitRaw
      have hTeq : piBaseTape T hdrEndPos P P = piLoopTape T piStartPos hdrEndPos P 0 := by
        simp [piLoopTape_eq, P, hPpos]
      have hinit' : (initPiMark (K := K) (bo := bo)).Runs r1 (piBaseTape T hdrEndPos P P) wSepPos r1
          (piLoopTape T piStartPos hdrEndPos P 0) wSepPos piStartPos hi 4 := by
        rw [← hTeq]; exact hinitRaw
      exact ⟨r1, 4, rfl, rfl, by omega, hinit', fun h => absurd h hPpos⟩
  -- Step 3: Scan right from `wSepPos` to `.vocabStart` (`wSepPos + 1 + posV`), then `+1`.
  have hscV : (mcScanR (K := K) (bo := bo) (isSym (.tok .vocabStart false))).Runs r2
      (piLoopTape T piStartPos hdrEndPos P 0) wSepPos r2
      (piLoopTape T piStartPos hdrEndPos P 0) (wSepPos + 1 + (posV : ℤ))
      piStartPos hi (posV + 2) := by
    have hr' := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.tok .vocabStart false)) r2 (piLoopTape T piStartPos hdrEndPos P 0)
      wSepPos (posV + 1)
      (fun q hq => by
        rw [piLoopTape_ge_wSep (by omega) (by omega), piBaseTape_lt (by omega)]
        cases q with
        | zero =>
          simp only [Nat.cast_zero, add_zero]
          dsimp only [wSepPos, P]; rw [hP.hwSep]; simp
        | succ q' =>
          rw [show wSepPos + ((q' + 1 : ℕ) : ℤ) = wSepPos + 1 + (q' : ℤ) by omega,
            hP.htoks q' (by omega)]
          cases q' with
          | zero =>
            have ht0 : toks[0]'(by omega) = .domStart := by
              have hd := List.drop_eq_getElem_cons (show 0 < toks.length by omega)
              simp only [List.drop_zero, htoks, List.cons_append] at hd
              exact (List.cons.inj hd).1.symm
            simp [ht0]
          | succ q'' =>
            have htu : toks[q'' + 1]'(by omega) = .uOne := by
              simp only [htoks, List.cons_append, List.append_assoc, List.getElem_cons_succ]
              rw [List.getElem_append_left (by
                simp [encodeUnary_eq_replicate, posV] at hq ⊢; omega)]
              simp only [encodeUnary_eq_replicate, List.getElem_replicate]
            simp [htu])
      (by rw [show wSepPos + ((posV + 1 : ℕ) : ℤ) = wSepPos + 1 + (posV : ℤ) by omega,
            piLoopTape_ge_wSep (by omega) (by omega), piBaseTape_lt (by omega),
            hP.htoks posV hposV_lt]
          have htv : toks[posV]'hposV_lt = .vocabStart := by
            simp only [htoks, posV, List.cons_append, Nat.add_comm 1 m, List.getElem_cons_succ,
              List.append_assoc]
            rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate])]
            simp only [encodeUnary_eq_replicate, List.length_replicate, Nat.sub_self]; rfl
          simp [htv])
    rw [show wSepPos + ((posV + 1 : ℕ) : ℤ) = wSepPos + 1 + (posV : ℤ) by omega] at hr'
    exact hr'.mono_band (by omega) (by omega)
  have hmV : (mcMove (K := K) (bo := bo) .left).Runs r2 (piLoopTape T piStartPos hdrEndPos P 0)
      (wSepPos + 1 + (posV : ℤ)) r2 (piLoopTape T piStartPos hdrEndPos P 0)
      (wSepPos + 1 + ((posV + 1 + vocabRelPos τ 0 : ℕ) : ℤ)) piStartPos hi 1 := by
    have hm' := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left r2 (piLoopTape T piStartPos hdrEndPos P 0) (wSepPos + 1 + (posV : ℤ))
    simp only [KTMShift.delta_left,
      show wSepPos + 1 + (posV : ℤ) + 1 = wSepPos + 1 + ((posV + 1 : ℕ) : ℤ) by omega] at hm'
    exact hm'.mono_band (by omega) (by omega)
  -- Step 4: Outer loop over `τ.numRels` relations via `runs_validatePi_relLoop`.
  obtain ⟨rL, TL, hL, tL, hrL0, hrL1, htL, hrunL, hresL⟩ :=
    runs_validatePi_relLoop (K := K) (bo := bo) T hP hm htoks hnoDom τ.numRels (le_refl _) r2
      (by simp [relOffsetSum_zero]) (by simpa [relOffsetSum_zero] using hSave0)
  simp only [Nat.sub_self, relOffsetSum_zero, Nat.sub_zero] at hrunL htL hresL
  have hwrap : ∀ {rF : MCReg → K} {TF : ℤ → MCAlpha ⊕ K} {hF : ℤ} {tI : ℕ},
      (mcIteCell (K := K) (bo := bo) (isSym (.sym .flagErr))
        FlowProg.nop
        ((mcScanL (isSym (.sym .wSep))).seq erasePiWork.toMCProg)).Runs rL TL hL rF TF hF
          piStartPos hi tI →
      (validatePi (K := K) (bo := bo)).Runs regs T wSepPos rF TF hF piStartPos hi
        (t1 + (t2 + (posV + 2 + (1 + (tL + tI))))) := fun hI =>
    hrun1'.seq (hrun2.seq (hscV.seq (hmV.seq (hrunL.seq hI))))
  have ht1' : t1 ≤ (P + 2) * C := by
    have ht1_P : t1 ≤ (P + 1) * (2 * (P + toks.length + P + 4) + 12) +
        2 * (P + toks.length + 4) + 20 := ht1
    have ha' : 2 * (P + toks.length + P + 4) + 12 ≤ C := by simp [C]; omega
    have hb' : 2 * (P + toks.length + 4) + 20 ≤ C := by simp [C]; omega
    have hc' := Nat.mul_le_mul_left (P + 1) ha'
    have hd' : (P + 2) * C = (P + 1) * C + C := by ring
    linarith only [ht1_P, hb', hc', hd']
  -- Helper: any `encodeInterpFin τ π = pi` implies length = `encLength τ m` and arity-0 constancy!
  have hEncProps : ∀ π : KInterp τ (Fin m) K, encodeInterpFin τ π = pi →
      ∃ hlen : P = encLength τ m,
      ∀ (R : Fin τ.numRels) (h0 : τ.arity R = 0),
        have hrel : relOffset τ m R + m * 2 ≤ P := by
          have := relOffset_add_block_le_encLength τ m R; simp [h0] at this; omega
        (∀ (j : ℕ) (hj : j < m), pi[relOffset τ m R + j]'(by omega) =
          pi[relOffset τ m R]'(by omega)) ∧
        (∀ (j : ℕ) (hj : j < m), pi[relOffset τ m R + m + j]'(by omega) =
          pi[relOffset τ m R + m]'(by omega)) := by
    intro π hpi
    have hlen : P = encLength τ m := by dsimp only [P]; rw [← hpi, encodeInterpFin_length]
    refine ⟨hlen, fun R h0 => ?_⟩
    have hrel : relOffset τ m R + m * 2 ≤ P := by
      have := relOffset_add_block_le_encLength τ m R; simp [h0] at this; omega
    have hfl := encodeInterpFin_eq_flatten τ π
    have hrelEq := encodeRel_eq_of_zero τ π R h0
    have hget : ∀ off : ℕ, (hoff : off < m * 2) →
        pi[relOffset τ m R + off]'(by omega) =
          (List.replicate m (π ⟨R, true, fun i => Fin.elim0 (h0 ▸ i)⟩) ++
            List.replicate m (π ⟨R, false, fun i => Fin.elim0 (h0 ▸ i)⟩))[off]'(
              by simp; omega) := by
      intro off hoff
      have hblk : (encodeRel τ π R).length = m * 2 := by rw [encodeRel_length]; simp [h0]
      have hg := getElem_flatten_ofFn (fun S => encodeRel τ π S) R off (by omega)
      have hsum : (∑ S : Fin τ.numRels, if S < R then (encodeRel τ π S).length else 0) =
          relOffset τ m R := by
        rw [relOffset_eq_sum]; exact Finset.sum_congr rfl fun S _ => by simp [encodeRel_length]
      have h1 : pi[relOffset τ m R + off]'(by omega) =
          (encodeInterpFin τ π)[relOffset τ m R + off]'(by rw [hpi]; omega) := by simp [hpi]
      rw [h1]
      have h2 : (encodeInterpFin τ π)[relOffset τ m R + off]'(by rw [hpi]; omega) =
          (encodeRel τ π R)[off]'(by omega) := by
        simp only [hfl]; refine Eq.trans ?_ hg; congr 1; exact congrArg (· + off) hsum.symm
      rw [h2]; simp only [hrelEq]
    constructor
    · intro j hj
      have h0g : pi[relOffset τ m R]'(by omega) =
          (List.replicate m (π ⟨R, true, fun i => Fin.elim0 (h0 ▸ i)⟩) ++
            List.replicate m (π ⟨R, false, fun i => Fin.elim0 (h0 ▸ i)⟩))[0]'(by simp; omega) := by
        simpa only [Nat.add_zero] using hget 0 (by omega)
      rw [hget j (by omega), h0g,
        List.getElem_append_left (by simp [hj]), List.getElem_append_left (by simp; omega),
        List.getElem_replicate, List.getElem_replicate]
    · intro j hj
      have hmj : pi[relOffset τ m R + m + j]'(by omega) =
          pi[relOffset τ m R + (m + j)]'(by omega) := by congr 1; omega
      rw [hmj, hget (m + j) (by omega), hget m (by omega),
        List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
      simp [List.getElem_replicate]
  rcases hresL with ⟨hencLe, hconstAll, rfl, rfl⟩ | ⟨hfailAll, hloE, hhiE, herrE⟩
  · -- Loop succeeded: scan left to `wSepPos` and run `erasePiWork.toMCProg`!
    set remF := P - encLength τ m
    set posE := posV + 1 + (encodeVocab τ).length
    have hposE_lt : posE < toks.length := by
      have hl := congrArg List.length htoks; simp [encodeUnary_eq_replicate] at hl; omega
    have hcellNotErr : piLoopTape T piStartPos hdrEndPos P (encLength τ m)
        (wSepPos + 1 + (posE : ℤ)) ≠ .inl (.sym .flagErr) := by
      rw [piLoopTape_ge_wSep (by omega) (by omega), piBaseTape_lt (by omega),
        hP.htoks posE hposE_lt]; simp
    have hscW : (mcScanL (K := K) (bo := bo) (isSym (.sym .wSep))).Runs rL
        (piLoopTape T piStartPos hdrEndPos P (encLength τ m)) (wSepPos + 1 + (posE : ℤ)) rL
        (piLoopTape T piStartPos hdrEndPos P (encLength τ m)) wSepPos piStartPos hi (posE + 2) := by
      have hr' := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.sym .wSep)) rL (piLoopTape T piStartPos hdrEndPos P (encLength τ m))
        (wSepPos + 1 + (posE : ℤ)) (posE + 1)
        (fun q hq => by
          rw [piLoopTape_ge_wSep (by omega) (by omega), piBaseTape_lt (by omega),
            show wSepPos + 1 + (posE : ℤ) - (q : ℤ) = wSepPos + 1 + ((posE - q : ℕ) : ℤ) by omega,
            hP.htoks (posE - q) (by omega)]; simp)
        (by rw [show wSepPos + 1 + (posE : ℤ) - ((posE + 1 : ℕ) : ℤ) = wSepPos by omega,
              piLoopTape_ge_wSep (by omega) (le_refl _), piBaseTape_lt (by omega), hP.hwSep]
            simp)
      rw [show wSepPos + 1 + (posE : ℤ) - ((posE + 1 : ℕ) : ℤ) = wSepPos by omega] at hr'
      exact hr'.mono_band (by omega) (by omega)
    obtain ⟨AEr, hEr, tEr, htEr, hrunEr, hresEr⟩ :=
      runs_erasePiWork (A := symView T) (wSepPos := wSepPos) (hdrEndPos := hdrEndPos)
        (P := P) (rem := remF) (by omega) (by simp [hdrEndPos]; omega)
        (by dsimp only [symView_apply, wSepPos, P]; rw [hP.hwSep])
        (by dsimp only [symView_apply, hdrEndPos, wSepPos, P]; rw [hP.hhdrEnd])
        (fun i hi' => by
          dsimp only [symView_apply]
          rw [hP.hbl i (by dsimp only [hdrEndPos, wSepPos, P] at hi'; omega)])
        (fun i h1 h2 => by
          set q := (i - (wSepPos + 1)).toNat
          rw [show i = wSepPos + 1 + (q : ℤ) by omega]
          dsimp only [symView_apply, wSepPos, P]
          rw [hP.htoks q (by omega)]
          simp)
    have hrunErM := (SymProg.runs_toMCProg (K := K) (bo := bo) erasePiWork hrunEr rL
      (piLoopTape T piStartPos hdrEndPos P (encLength τ m))
      (fun i hi1 _ => by
        rw [piLoopTape_ge_wSep (by omega) hi1, piBaseTape_eq_symView hP remF hi1])).mono_band
      (lo' := piStartPos) (hi' := hi) (by omega) (by simp [hi]; omega)
    have hI := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
      (by rw [piLoopTape_ge_wSep (by omega) (by omega), piBaseTape_lt (by omega),
            hP.htoks posE hposE_lt]; simp)
      (hscW.seq hrunErM)
    have htEr' : tEr ≤ C := by
      have hD : (hdrEndPos - wSepPos).toNat ≤ toks.length + 1 := by simp [hdrEndPos]; omega
      simp only [C]; omega
    have htot_le : t1 + (t2 + (posV + 2 + (1 + (tL + (posE + 2 + tEr + 1))))) ≤
        (12 * P + 12 * toks.length + 30) * C := by
      have htL_P : tL ≤ (10 * P + 11 * (toks.length - (posV + 1 + vocabRelPos τ 0)) + 18) * C :=
        htL
      have h1 : (10 * P + 11 * (toks.length - (posV + 1 + vocabRelPos τ 0)) + 18) * C ≤
          (10 * P + 11 * toks.length + 18) * C := Nat.mul_le_mul_right C (by omega)
      have h2 : (12 * P + 12 * toks.length + 30) * C =
          (P + 2) * C + (10 * P + 11 * toks.length + 18) * C + (P + toks.length + 10) * C := by
        ring
      have h3 : (P + toks.length + 10) * C ≥ 4 * C := Nat.mul_le_mul_right C (by omega)
      have h4 : t2 + posV + posE + 6 ≤ C := by dsimp only [C]; omega
      linarith only [ht1', htL_P, h1, h2, h3, h4, htEr']
    rcases hresEr with ⟨hrem0, rfl, rfl⟩ | ⟨hremPos, hloEr, hhiEr, herrEr⟩
    · have hlenEq : P = encLength τ m := by omega
      have hTFinEq : (fun i => if wSepPos ≤ i ∧ i ≤ hdrEndPos + (P : ℤ) + 2 then
          .inl (symView T i) else piLoopTape T piStartPos hdrEndPos P (encLength τ m) i) = T := by
        funext i
        by_cases hband : wSepPos ≤ i ∧ i ≤ hdrEndPos + (P : ℤ) + 2
        · rw [ite_eq_left_iff.mpr (fun h => absurd hband h)]
          exact (hP.symView_ge hband.1).symm
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hband)]
          dsimp only [piLoopTape_eq]
          simp only [show ¬ encLength τ m < P by omega, ↓reduceIte]
          dsimp only [piBaseTape_eq]
          rcases lt_or_ge i wSepPos with hltW | hgeW
          · exact tapePatch_apply_of_lt _ _ _ (by omega)
          · have hgt : hdrEndPos + (P : ℤ) + 2 < i := by omega
            exact tapePatch_apply_of_ge _ _ _ (by simp; omega)
      rw [hTFinEq] at hI
      refine ⟨rL, T, wSepPos, _, by rw [hrL0, hr2_0, hr1_0], by rw [hrL1, hr2_1, hr1_1], htot_le,
        hwrap (hI.mono_band (by omega) (by omega)),
        Or.inl ⟨decodeInterp τ hm pi hlenEq, ?_, rfl, rfl⟩⟩
      exact encodeInterpFin_decodeInterp τ hm pi hlenEq fun R h0 =>
        hconstAll R (Nat.zero_le _) h0
    · set TF := fun i => if wSepPos ≤ i ∧ i ≤ hdrEndPos + (P : ℤ) + 2 then
          .inl (AEr i) else piLoopTape T piStartPos hdrEndPos P (encLength τ m) i
      have herrTF : TF hEr = .inl (.sym .flagErr) := by
        dsimp only [TF]; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hloEr, hhiEr⟩ h), herrEr]
      refine ⟨rL, TF, hEr, _, by rw [hrL0, hr2_0, hr1_0], by rw [hrL1, hr2_1, hr1_1], htot_le,
        hwrap (hI.mono_band (by omega) (by omega)),
        Or.inr ⟨by omega, by simp [hi]; omega, herrTF, ?_⟩⟩
      rintro ⟨π, hpi⟩
      have hlen := (hEncProps π hpi).1
      omega
  · -- Loop failed!
    have hI := FlowProg.runs_iteCell_true (K := K) (bo := bo) .rZero (isSym (.sym .flagErr))
      FlowProg.nop ((mcScanL (isSym (.sym .wSep))).seq erasePiWork.toMCProg)
      (by rw [herrE]; simp) (FlowProg.runs_nop rL TL hL)
    have htot_le : t1 + (t2 + (posV + 2 + (1 + (tL + (0 + 1))))) ≤
        (12 * P + 12 * toks.length + 30) * C := by
      have htL_P : tL ≤ (10 * P + 11 * (toks.length - (posV + 1 + vocabRelPos τ 0)) + 18) * C :=
        htL
      have h1 : (10 * P + 11 * (toks.length - (posV + 1 + vocabRelPos τ 0)) + 18) * C ≤
          (10 * P + 11 * toks.length + 18) * C := Nat.mul_le_mul_right C (by omega)
      have h2 : (12 * P + 12 * toks.length + 30) * C =
          (P + 2) * C + (10 * P + 11 * toks.length + 18) * C + (P + toks.length + 10) * C := by
        ring
      have h3 : (P + toks.length + 10) * C ≥ 3 * C := Nat.mul_le_mul_right C (by omega)
      have h4 : t2 + posV + 4 ≤ C := by dsimp only [C]; omega
      linarith only [ht1', htL_P, h1, h2, h3, h4]
    refine ⟨rL, TL, hL, _, by rw [hrL0, hr2_0, hr1_0], by rw [hrL1, hr2_1, hr1_1], htot_le,
      hwrap (hI.mono_band (by omega) (by omega)),
      Or.inr ⟨hloE, hhiE, herrE, ?_⟩⟩
    rintro ⟨π, hpi⟩
    obtain ⟨hlen, hc⟩ := hEncProps π hpi
    rcases hfailAll with hlt | ⟨R, _, h0, _, hnot⟩
    · omega
    · exact hnot (hc R h0)

end ValidatePiTotal

end Papers.arxiv_2502_12939
