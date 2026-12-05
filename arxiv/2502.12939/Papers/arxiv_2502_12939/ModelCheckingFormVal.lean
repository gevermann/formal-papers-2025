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

public import Papers.arxiv_2502_12939.ModelCheckingHdrVal
import Mathlib.Tactic.Linarith

/-!
# Relation-Atom Validator (`validateRelAtom`)

Provides `validateRelAtom`, which validates a relation atom `R, (.tSep, uOne^*)*, .tEnd` against
`encodeVocab τ` (checking `R < τ.numRels` and exact argument count `τ.arity R`) in
`O((consumed + 1) * |toks|)` time inside `[vocabPos .. hdrEnd]`.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Pure-List Helpers for `encodeVarTuple` and `encodeFormula` -/

private theorem encodeVarTuple_of_list (args : List ℕ) :
    let vs : Fin args.length → ℕ := fun i => args[i.val]'i.isLt
    encodeVarTuple vs = (args.map fun x => .tSep :: encodeUnary x).flatten ++ [.tEnd] := by
  dsimp only [encodeVarTuple_eq]
  congr 2
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp

private theorem encodeVarTuple_head {k : ℕ} (vs : Fin k → ℕ) :
    ∃ d r, d ≠ .uOne ∧ encodeVarTuple vs = d :: r := by
  cases k with
  | zero => exact ⟨.tEnd, [], by decide, by simp [encodeVarTuple_eq]⟩
  | succ k' =>
    exact ⟨.tSep, encodeUnary (vs 0) ++
      ((List.finRange k').map fun i => .tSep :: encodeUnary (vs i.succ)).flatten ++ [.tEnd],
      by decide, by simp [encodeVarTuple_eq, List.finRange_succ, List.map_map, Function.comp_def]⟩

private theorem varTuple_list_inj {l₁ l₂ : List ℕ} {d₁ d₂ : HdrTok}
    {r₁ r₂ : List HdrTok}
    (hd₁ : d₁ ≠ .tSep ∧ (l₁ ≠ [] → d₁ ≠ .uOne))
    (hd₂ : d₂ ≠ .tSep ∧ d₂ ≠ .uOne)
    (h : (l₁.map fun x => HdrTok.tSep :: encodeUnary x).flatten ++ d₁ :: r₁ =
         (l₂.map fun x => HdrTok.tSep :: encodeUnary x).flatten ++ d₂ :: r₂) :
    l₁ = l₂ ∧ d₁ = d₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp only [List.map_nil, List.flatten_nil, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
    | cons b l₂ =>
      simp only [List.map_nil, List.flatten_nil, List.nil_append, List.map_cons, List.flatten_cons,
        List.append_assoc, List.cons_append, List.cons.injEq] at h
      exact False.elim (hd₁.1 h.1)
  | cons a l₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.map_nil, List.flatten_nil, List.nil_append, List.map_cons, List.flatten_cons,
        List.append_assoc, List.cons_append, List.cons.injEq] at h
      exact False.elim (hd₂.1 h.1.symm)
    | cons b l₂ =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append,
        List.cons.injEq] at h
      have hd1u : d₁ ≠ .uOne := hd₁.2 (by simp)
      have hhd (l : List ℕ) (d : HdrTok) (r : List HdrTok) (hdu : d ≠ .uOne) :
          ∃ d' r', d' ≠ .uOne ∧
            (l.map fun x => HdrTok.tSep :: encodeUnary x).flatten ++ d :: r = d' :: r' := by
        cases l with
        | nil => exact ⟨d, r, hdu, by simp⟩
        | cons x xs =>
          exact ⟨.tSep, encodeUnary x ++ (xs.map fun y => .tSep :: encodeUnary y).flatten ++
            d :: r, by decide, by simp [List.append_assoc]⟩
      obtain ⟨d₁', r₁', hd₁', ht₁⟩ := hhd l₁ d₁ r₁ hd1u
      obtain ⟨d₂', r₂', hd₂', ht₂⟩ := hhd l₂ d₂ r₂ hd₂.2
      have h' := h.2
      rw [ht₁, ht₂] at h'
      obtain ⟨hab, hdd, hrest⟩ := encodeUnary_delim_inj hd₁' hd₂' h'
      have hnext : (l₁.map fun x => HdrTok.tSep :: encodeUnary x).flatten ++ d₁ :: r₁ =
          (l₂.map fun x => HdrTok.tSep :: encodeUnary x).flatten ++ d₂ :: r₂ := by
        rw [ht₁, ht₂, hdd, hrest]
      obtain ⟨hl, hd, hr⟩ := ih ⟨hd₁.1, fun _ => hd1u⟩ hnext
      exact ⟨by subst hab; subst hl; rfl, hd, hr⟩

/-- Offset in `encodeVocab τ` where the `r`-th `.relTok` starts (`0 ≤ r ≤ τ.numRels`). -/
private def vocabRelOff (τ : RelVocab) (r : ℕ) : ℕ :=
  (((List.finRange τ.numRels).take r).map fun R => 1 + τ.arity R).sum

private theorem vocabRelOff_zero (τ : RelVocab) : vocabRelOff τ 0 = 0 := by
  simp [vocabRelOff]

private theorem vocabRelOff_succ (τ : RelVocab) {r : ℕ} (hr : r < τ.numRels) :
    vocabRelOff τ (r + 1) = vocabRelOff τ r + (1 + τ.arity ⟨r, hr⟩) := by
  unfold vocabRelOff
  have htake : (List.finRange τ.numRels).take (r + 1) =
      (List.finRange τ.numRels).take r ++ [⟨r, hr⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hr])]
    simp
  rw [htake, List.map_append, List.sum_append]
  simp

private theorem vocabRelOff_numRels (τ : RelVocab) :
    vocabRelOff τ τ.numRels = (encodeVocab τ).length := by
  unfold vocabRelOff; rw [encodeVocab_eq]
  rw [List.take_of_length_le (by simp)]
  simp [List.length_flatten, List.map_map, Function.comp_def, encodeUnary_length, Nat.add_comm]

private theorem vocabRelOff_mono (τ : RelVocab) {a b : ℕ} (hab : a ≤ b) :
    vocabRelOff τ a ≤ vocabRelOff τ b := by
  induction hab with
  | refl => exact le_refl _
  | @step m _ ih =>
    by_cases hm : m < τ.numRels
    · rw [vocabRelOff_succ τ hm]; omega
    · unfold vocabRelOff at ih ⊢
      have h1 : (List.finRange τ.numRels).take m = List.finRange τ.numRels :=
        List.take_of_length_le (by simp; omega)
      have h2 : (List.finRange τ.numRels).take m.succ = List.finRange τ.numRels :=
        List.take_of_length_le (by simp; omega)
      rw [h1] at ih; rw [h2]; exact ih

private theorem vocabRelOff_le (τ : RelVocab) {r : ℕ} (hr : r ≤ τ.numRels) :
    vocabRelOff τ r ≤ (encodeVocab τ).length := by
  rw [← vocabRelOff_numRels τ]; exact vocabRelOff_mono τ hr

private theorem vocabRelOff_lt (τ : RelVocab) {r : ℕ} (hr : r < τ.numRels) :
    vocabRelOff τ r < (encodeVocab τ).length := by
  have hs := vocabRelOff_succ τ hr
  have hle := vocabRelOff_le τ (by omega : r + 1 ≤ τ.numRels)
  omega

private theorem encodeVocab_get_rel (τ : RelVocab) {r : ℕ} (hr : r < τ.numRels) :
    (encodeVocab τ)[vocabRelOff τ r]'(vocabRelOff_lt τ hr) = .relTok ∧
    ∀ j : ℕ, (hj : j < τ.arity ⟨r, hr⟩) →
      (encodeVocab τ)[vocabRelOff τ r + 1 + j]'(by
        have hle := vocabRelOff_le τ (by omega : r + 1 ≤ τ.numRels)
        rw [vocabRelOff_succ τ hr] at hle; omega) = .uOne := by
  set P := (((List.finRange τ.numRels).take r).map fun R =>
    .relTok :: encodeUnary (τ.arity R)).flatten
  set M := HdrTok.relTok :: encodeUnary (τ.arity ⟨r, hr⟩)
  set S := (((List.finRange τ.numRels).drop (r + 1)).map fun R =>
    .relTok :: encodeUnary (τ.arity R)).flatten
  have hsplit : encodeVocab τ = P ++ M ++ S := by
    rw [encodeVocab_eq]
    have hfr : List.finRange τ.numRels = (List.finRange τ.numRels).take r ++
        ⟨r, hr⟩ :: (List.finRange τ.numRels).drop (r + 1) := by
      have h1 := List.take_append_drop r (List.finRange τ.numRels)
      have h2 := List.drop_eq_getElem_cons (l := List.finRange τ.numRels) (i := r) (by simp [hr])
      simp only [List.getElem_finRange] at h2
      rw [h2] at h1
      exact h1.symm
    conv_lhs => rw [hfr]
    simp [P, M, S, List.append_assoc]
  have hlenPref : P.length = vocabRelOff τ r := by
    simp [P, vocabRelOff, List.length_flatten, List.map_map, Function.comp_def,
      encodeUnary_length, Nat.add_comm]
  have hlenM : M.length = 1 + τ.arity ⟨r, hr⟩ := by simp [M, encodeUnary_eq_replicate]; omega
  refine ⟨?_, fun j hj => ?_⟩
  · have hget : (P ++ M ++ S)[vocabRelOff τ r]'(by simp [hlenPref, hlenM]) = .relTok := by
      rw [List.getElem_append_left (by simp [hlenPref, hlenM]),
        List.getElem_append_right (by omega)]
      simp [hlenPref, M]
    exact Eq.trans (by congr 1) hget
  · have hget : (P ++ M ++ S)[vocabRelOff τ r + 1 + j]'(by simp [hlenPref, hlenM]; omega) =
        .uOne := by
      rw [List.getElem_append_left (by simp [hlenPref, hlenM]; omega),
        List.getElem_append_right (by omega)]
      have hsub : vocabRelOff τ r + 1 + j - P.length = j + 1 := by omega
      simp [hsub, M, encodeUnary_eq_replicate]
    exact Eq.trans (by congr 1) hget

private theorem encodeVarTuple_cast {a b : ℕ} (hab : a = b) (f : Fin b → ℕ) :
    encodeVarTuple f = encodeVarTuple (fun i : Fin a => f (i.cast hab)) := by
  subst hab; rfl

/-! ### Part 2: Relation-Atom Validator (`validateRelAtom`) -/

private def relFindLoop : SymProg MCAlpha :=
  SymProg.loop (symEq (.tok .uOne false))
    ((SymProg.write (.sym .copyMark) .right).seq <|
     (SymProg.scanL (symEq (.sym .vMark))).seq <|
     (SymProg.write (.tok .relTok false) .left).seq <|
     (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
     SymProg.ite (symEq (.tok .relTok false))
       ((SymProg.write (.sym .vMark) .left).seq <|
        (SymProg.scanR (symEq (.sym .copyMark))).seq <|
        SymProg.write (.tok .uOne false) .left)
       (SymProg.write (.sym .flagErr) .stay))

private def relArgLoop : SymProg MCAlpha :=
  SymProg.loop (symEq (.tok .tSep false))
    ((SymProg.write (.sym .copyMark) .right).seq <|
     (SymProg.scanL (symEq (.sym .vMark))).seq <|
     (SymProg.move .left).seq <|
     (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
     SymProg.ite (symEq (.tok .uOne false))
       ((SymProg.write (.sym .uMark) .left).seq <|
        (SymProg.scanR (symEq (.sym .copyMark))).seq <|
        (SymProg.write (.tok .tSep false) .left).seq <|
        SymProg.scanR (fun g => !symEq (.tok .uOne false) g))
       (SymProg.write (.sym .flagErr) .stay))

private def relCheckEndBody : SymProg MCAlpha :=
  (SymProg.write (.sym .copyMark) .right).seq <|
  (SymProg.scanL (symEq (.sym .vMark))).seq <|
  (SymProg.write (.tok .relTok false) .left).seq <|
  (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).seq <|
  SymProg.ite (symEq (.tok .uOne false))
    (SymProg.write (.sym .flagErr) .stay)
    ((SymProg.scanR (symEq (.sym .copyMark))).seq <| SymProg.write (.tok .tEnd false) .left)

private def relCheckEnd : SymProg MCAlpha :=
  SymProg.ite (symEq (.tok .tEnd false)) relCheckEndBody (SymProg.write (.sym .flagErr) .stay)

private def relPostL1 : SymProg MCAlpha :=
  relArgLoop.seq <| SymProg.ite (symEq (.sym .flagErr)) SymProg.nop relCheckEnd

/-- Validate a relation atom `(.tRelPos/.tRelNeg, uOne^R, (.tSep, uOne^*)*, .tEnd)` starting with
the cursor marked (`isCur`) on `.tRelPos`/`.tRelNeg`. Restores `[vocabPos .. hdrEnd]` and lands
immediately after `.tEnd` on success, or writes `.flagErr` on failure. -/
def validateRelAtom : SymProg MCAlpha :=
  (SymProg.scanL (symEq (.tok .vocabStart false))).seq <|
  (SymProg.move .left).seq <|
  SymProg.ite (symEq (.tok .relTok false))
    ((SymProg.write (.sym .vMark) .left).seq <|
     (SymProg.scanR isCur).seq <|
     clearCur.seq <|
     (SymProg.move .left).seq <|
     relFindLoop.seq <|
     SymProg.ite (symEq (.sym .flagErr)) SymProg.nop relPostL1)
    (SymProg.write (.sym .flagErr) .stay)

private def mkV (A : ℤ → MCAlpha) (τ : RelVocab) (lo : ℤ) (r : ℕ) : ℤ → MCAlpha :=
  Function.update A (lo + 1 + (vocabRelOff τ r : ℤ)) (.sym .vMark)

private def mkArg (A : ℤ → MCAlpha) (τ : RelVocab) (lo : ℤ) (r j : ℕ) : ℤ → MCAlpha :=
  tapePatch (mkV A τ lo r) (lo + 1 + (vocabRelOff τ r : ℤ) + 1)
    (List.replicate j (.sym .uMark))

private theorem runs_relFindLoop {A : ℤ → MCAlpha} {toks remR : List HdrTok} {wSepPos : ℤ}
    {posV pos Rval : ℕ} {τ : RelVocab}
    (hH : HdrTape A toks wSepPos)
    (hpos_ge : posV + 1 + (encodeVocab τ).length + 1 < pos)
    (hpos_lt : pos < toks.length)
    (hgetVocab : ∀ k : ℕ, (hk : k < (encodeVocab τ).length) →
      toks[posV + 1 + k]'(by omega) = (encodeVocab τ)[k]'hk)
    (hgetEnvStart : toks[posV + 1 + (encodeVocab τ).length]'(by omega) = .envStart)
    (hspR : toks.drop (pos + 1) = encodeUnary Rval ++ remR)
    (hdropR : toks.drop (pos + 1 + Rval) = remR)
    (hpuR : pos + 1 + Rval ≤ toks.length)
    (hneR : ∀ t r, remR = t :: r → t ≠ .uOne)
    (rem : ℕ) (hrem : rem ≤ Rval) (hlt0 : Rval - rem < τ.numRels) :
    let lo := wSepPos + 1 + (posV : ℤ)
    let hi := wSepPos + (toks.length : ℤ) + 1
    let D := toks.length + 1
    let p := wSepPos + 1 + (pos : ℤ)
    ∃ (AL1 : ℤ → MCAlpha) (hL1 : ℤ) (tL1 : ℕ),
      tL1 ≤ (min rem (τ.numRels - (Rval - rem)) + 1) * (3 * D + 10) ∧
      relFindLoop.Runs
        (mkV A τ lo (Rval - rem)) (p + 1 + ((Rval - rem : ℕ) : ℤ)) AL1 hL1 lo hi tL1 ∧
      ((∃ _ : Rval < τ.numRels, AL1 = mkV A τ lo Rval ∧ hL1 = p + 1 + (Rval : ℤ)) ∨
       (τ.numRels ≤ Rval ∧ lo ≤ hL1 ∧ hL1 ≤ hi ∧ AL1 hL1 = .sym .flagErr)) := by
  dsimp only
  set lo := wSepPos + 1 + (posV : ℤ)
  set hi := wSepPos + (toks.length : ℤ) + 1
  set D := toks.length + 1
  set p := wSepPos + 1 + (pos : ℤ)
  induction rem with
  | zero =>
    simp only [Nat.sub_zero] at hlt0 ⊢
    have hcell : mkV A τ lo Rval (p + 1 + (Rval : ℤ)) ≠ .tok .uOne false := by
      dsimp only [mkV]; rw [Function.update_of_ne (by
        have h1 := vocabRelOff_lt τ hlt0; simp [lo, p]; omega)]
      have heq : p + 1 + (Rval : ℤ) = wSepPos + 1 + ((pos + 1 + Rval : ℕ) : ℤ) := by
        simp [p]; omega
      rw [heq]
      by_cases hlt' : pos + 1 + Rval < toks.length
      · rw [hH.htoks _ hlt']
        have hcons : remR = toks[pos + 1 + Rval]'hlt' :: toks.drop (pos + 1 + Rval + 1) := by
          rw [← hdropR, List.drop_eq_getElem_cons hlt']
        intro hc; exact hneR _ _ hcons (MCAlpha.tok.inj hc).1
      · have heqE : wSepPos + 1 + ((pos + 1 + Rval : ℕ) : ℤ) = hi := by simp [hi]; omega
        rw [heqE, hH.hhdrEnd]; simp
    refine ⟨mkV A τ lo Rval, p + 1 + (Rval : ℤ), 1, by simp, ?_, Or.inl ⟨hlt0, rfl, rfl⟩⟩
    exact (SymProg.runs_loop_stop (symEq (.tok .uOne false)) _ _ _
      (symEq_of_ne hcell)).mono_band (by omega) (by omega)
  | succ rem ih =>
    set r := Rval - (rem + 1)
    have hr_lt : r < Rval := by omega
    have hr1 : Rval - rem = r + 1 := by omega
    have hvo_lt : vocabRelOff τ r < (encodeVocab τ).length := vocabRelOff_lt τ hlt0
    have hvo1_le : vocabRelOff τ (r + 1) ≤ (encodeVocab τ).length :=
      vocabRelOff_le τ (by omega)
    have hgetU : toks[pos + 1 + r]'(by omega) = .uOne := by
      have hd : (toks.drop (pos + 1))[r]'(by simp; omega) = toks[pos + 1 + r]'(by omega) :=
        List.getElem_drop
      rw [← hd]
      have h2 : (encodeUnary Rval ++ remR)[r]'(by simp; omega) = .uOne := by
        rw [List.getElem_append_left (by simp [hr_lt])]; simp [encodeUnary_eq_replicate]
      exact Eq.trans (by congr 1) h2
    have hcellU : mkV A τ lo r (p + 1 + (r : ℤ)) = .tok .uOne false := by
      dsimp only [mkV]; rw [Function.update_of_ne (by simp [lo, p]; omega)]
      have heq : p + 1 + (r : ℤ) = wSepPos + 1 + ((pos + 1 + r : ℕ) : ℤ) := by simp [p]; omega
      rw [heq, hH.htoks _ (by omega), hgetU]
    set pU := p + 1 + (r : ℤ)
    set pV := lo + 1 + (vocabRelOff τ r : ℤ)
    set B1 := Function.update (mkV A τ lo r) pU (.sym .copyMark)
    have hb1 :
        (SymProg.write (.sym .copyMark) .right).Runs (mkV A τ lo r) pU B1 (pU - 1) lo hi 1 := by
      have hw := SymProg.runs_write (.sym .copyMark) .right (mkV A τ lo r) pU
      simp only [KTMShift.delta_right, show pU + -1 = pU - 1 by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    set dL := (pU - 1 - pV).toNat
    have hdL : pU - 1 - (dL : ℤ) = pV := by omega
    have hb2 : (SymProg.scanL (symEq (.sym .vMark))).Runs B1 (pU - 1) B1 pV lo hi (dL + 1) := by
      have hsc := SymProg.runs_scanL (symEq (.sym .vMark)) B1 (pU - 1) dL
        (fun k hk => by
          dsimp only [B1, mkV]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          set q := (pU - 1 - (k : ℤ) - (wSepPos + 1)).toNat
          rw [show pU - 1 - (k : ℤ) = wSepPos + 1 + (q : ℤ) by omega, hH.htoks q (by omega)]
          simp)
        (by rw [hdL]; dsimp only [B1, mkV]
            rw [Function.update_of_ne (by omega), Function.update_self]; simp)
      rw [hdL] at hsc; exact hsc.mono_band (by omega) (by omega)
    set B2 := Function.update A pU (.sym .copyMark)
    have hB2eq : Function.update B1 pV (.tok .relTok false) = B2 := by
      funext i; dsimp only [B1, mkV, B2]
      by_cases h1 : i = pV
      · subst h1; rw [Function.update_self, Function.update_of_ne (by omega),
          show pV = wSepPos + 1 + ((posV + 1 + vocabRelOff τ r : ℕ) : ℤ) by
            simp [pV, lo]; omega,
          hH.htoks _ (by omega), hgetVocab _ hvo_lt, (encodeVocab_get_rel τ hlt0).1]
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = pU
        · subst h2; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
    have hb3 : (SymProg.write (.tok .relTok false) .left).Runs B1 pV B2 (pV + 1) lo hi 1 := by
      have hw := SymProg.runs_write (.tok .relTok false) .left B1 pV
      simp only [KTMShift.delta_left, hB2eq] at hw; exact hw.mono_band (by omega) (by omega)
    set ar := τ.arity ⟨r, hlt0⟩
    have hpV1 : pV + 1 + (ar : ℤ) = lo + 1 + (vocabRelOff τ (r + 1) : ℤ) := by
      rw [vocabRelOff_succ τ hlt0]; simp [pV, ar]; omega
    have hb4 : (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).Runs B2 (pV + 1)
        B2 (lo + 1 + (vocabRelOff τ (r + 1) : ℤ)) lo hi (ar + 1) := by
      have hsc := SymProg.runs_scanR (fun g => !symEq (.tok .uOne false) g) B2 (pV + 1) ar
        (fun k hk => by
          dsimp only [B2]; rw [Function.update_of_ne (by omega)]
          have hltK : vocabRelOff τ r + 1 + k < (encodeVocab τ).length := by
            rw [vocabRelOff_succ τ hlt0] at hvo1_le; omega
          rw [show pV + 1 + (k : ℤ) = wSepPos + 1 +
              ((posV + 1 + (vocabRelOff τ r + 1 + k) : ℕ) : ℤ) by simp [pV, lo]; omega,
            hH.htoks _ (by omega), hgetVocab _ hltK, (encodeVocab_get_rel τ hlt0).2 k hk]; simp)
        (by
          rw [hpV1]; dsimp only [B2]; rw [Function.update_of_ne (by omega)]
          by_cases hltN : r + 1 < τ.numRels
          · rw [show lo + 1 + (vocabRelOff τ (r + 1) : ℤ) =
                wSepPos + 1 + ((posV + 1 + vocabRelOff τ (r + 1) : ℕ) : ℤ) by simp [lo]; omega,
              hH.htoks _ (by have := vocabRelOff_lt τ hltN; omega),
              hgetVocab _ (vocabRelOff_lt τ hltN), (encodeVocab_get_rel τ hltN).1]; simp
          · have hvoE : vocabRelOff τ (r + 1) = (encodeVocab τ).length := by
              rw [show r + 1 = τ.numRels by omega, vocabRelOff_numRels τ]
            rw [show lo + 1 + (vocabRelOff τ (r + 1) : ℤ) =
                wSepPos + 1 + ((posV + 1 + (encodeVocab τ).length : ℕ) : ℤ) by
                  simp [lo, hvoE]; omega,
              hH.htoks _ (by omega), hgetEnvStart]; simp)
      rw [hpV1] at hsc; exact hsc.mono_band (by omega) (by omega)
    by_cases hltN : r + 1 < τ.numRels
    · have hvo1_lt := vocabRelOff_lt τ hltN
      set pV' := lo + 1 + (vocabRelOff τ (r + 1) : ℤ)
      have hcellR : B2 pV' = .tok .relTok false := by
        dsimp only [B2]; rw [Function.update_of_ne (by omega),
          show pV' = wSepPos + 1 + ((posV + 1 + vocabRelOff τ (r + 1) : ℕ) : ℤ) by
            simp [pV', lo]; omega,
          hH.htoks _ (by omega), hgetVocab _ hvo1_lt, (encodeVocab_get_rel τ hltN).1]
      set B3 := Function.update B2 pV' (.sym .vMark)
      have ht1 : (SymProg.write (.sym .vMark) .left).Runs B2 pV' B3 (pV' + 1) lo hi 1 := by
        have hw := SymProg.runs_write (.sym .vMark) .left B2 pV'
        simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
      set dR := (pU - (pV' + 1)).toNat
      have hdR : pV' + 1 + (dR : ℤ) = pU := by omega
      have ht2 : (SymProg.scanR (symEq (.sym .copyMark))).Runs B3 (pV' + 1) B3 pU
          lo hi (dR + 1) := by
        have hsc := SymProg.runs_scanR (symEq (.sym .copyMark)) B3 (pV' + 1) dR
          (fun k hk => by
            dsimp only [B3, B2]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            set q := (pV' + 1 + (k : ℤ) - (wSepPos + 1)).toNat
            rw [show pV' + 1 + (k : ℤ) = wSepPos + 1 + (q : ℤ) by omega, hH.htoks q (by omega)]
            simp)
          (by rw [hdR]; dsimp only [B3, B2]
              rw [Function.update_of_ne (by omega), Function.update_self]; simp)
        rw [hdR] at hsc; exact hsc.mono_band (by omega) (by omega)
      have hRestU : Function.update B3 pU (.tok .uOne false) = mkV A τ lo (r + 1) := by
        funext i; dsimp only [B3, B2, mkV]
        by_cases h1 : i = pU
        · subst h1; rw [Function.update_self, Function.update_of_ne (by omega),
            show pU = wSepPos + 1 + ((pos + 1 + r : ℕ) : ℤ) by simp [pU, p]; omega,
            hH.htoks _ (by omega), hgetU]
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = pV'
          · subst h2; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
      have ht3 : (SymProg.write (.tok .uOne false) .left).Runs B3 pU (mkV A τ lo (r + 1))
          (p + 1 + ((r + 1 : ℕ) : ℤ)) lo hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left B3 pU
        simp only [KTMShift.delta_left, hRestU,
          show pU + 1 = p + 1 + ((r + 1 : ℕ) : ℤ) by simp [pU]; omega] at hw
        exact hw.mono_band (by omega) (by omega)
      have hI := SymProg.runs_ite_true (symEq (.tok .relTok false)) _
        (SymProg.write (.sym .flagErr) .stay) (by rw [hcellR]; simp) (ht1.seq (ht2.seq ht3))
      have hbody := hb1.seq (hb2.seq (hb3.seq (hb4.seq (hI.mono_band (by omega) (by omega)))))
      obtain ⟨AL1, hL1, tR, htR, hRest, hres⟩ := ih (by omega) (by omega)
      rw [hr1] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
        (by rw [hcellU]; simp) hbody hRest
      refine ⟨AL1, hL1, _, ?_, hcomb.mono_band (by omega) (by omega), hres⟩
      have hdL_le : dL ≤ D := by omega
      have hdR_le : dR ≤ D := by omega
      have har_le : ar ≤ D := by rw [vocabRelOff_succ τ hlt0] at hvo1_le; omega
      have hminEq : min (rem + 1) (τ.numRels - r) = min rem (τ.numRels - (Rval - rem)) + 1 := by
        omega
      rw [hminEq]
      have hmul : (min rem (τ.numRels - (Rval - rem)) + 1 + 1) * (3 * D + 10) =
          (min rem (τ.numRels - (Rval - rem)) + 1) * (3 * D + 10) + (3 * D + 10) := by ring
      omega
    · have hEqN : r + 1 = τ.numRels := by omega
      have hvoE : vocabRelOff τ (r + 1) = (encodeVocab τ).length := by
        rw [hEqN, vocabRelOff_numRels τ]
      set pV' := lo + 1 + (vocabRelOff τ (r + 1) : ℤ)
      have hcellE : B2 pV' = .tok .envStart false := by
        dsimp only [B2]; rw [Function.update_of_ne (by omega)]
        have heq : pV' = wSepPos + 1 + ((posV + 1 + (encodeVocab τ).length : ℕ) : ℤ) := by
          simp [pV', lo, hvoE]; omega
        rw [heq, hH.htoks _ (by omega), hgetEnvStart]
      set BErr := Function.update B2 pV' (.sym .flagErr)
      have hf1 := SymProg.runs_write (.sym .flagErr) .stay B2 pV'
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hf1
      have hI := SymProg.runs_ite_false (symEq (.tok .relTok false))
        ((SymProg.write (.sym .vMark) .left).seq <|
         (SymProg.scanR (symEq (.sym .copyMark))).seq <|
         SymProg.write (.tok .uOne false) .left)
        _ (by rw [hcellE]; simp) hf1
      have hbody := hb1.seq (hb2.seq (hb3.seq (hb4.seq (hI.mono_band (by omega) (by omega)))))
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
        (by rw [hcellU]; simp) hbody
        ((SymProg.runs_loop_stop (symEq (.tok .uOne false)) _ BErr pV'
          (by dsimp only [BErr]; rw [Function.update_self]; simp)).mono_band
          (lo' := lo) (hi' := hi) (by omega) (by omega))
      refine ⟨BErr, pV', _, ?_, hcomb.mono_band (by omega) (by omega),
        Or.inr ⟨by omega, by omega, by omega, Function.update_self _ _ _⟩⟩
      have hdL_le : dL ≤ D := by omega
      have har_le : ar ≤ D := by rw [vocabRelOff_succ τ hlt0] at hvo1_le; omega
      have hmin1 : 1 ≤ min (rem + 1) (τ.numRels - r) := by omega
      have hmul : 2 * (3 * D + 10) ≤ (min (rem + 1) (τ.numRels - r) + 1) * (3 * D + 10) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

private theorem runs_relArgLoop {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    {posV pos Rval : ℕ} {τ : RelVocab}
    (hH : HdrTape A toks wSepPos)
    (hpos_ge : posV + 1 + (encodeVocab τ).length + 1 < pos)
    (hpos_lt : pos < toks.length)
    (hgetVocab : ∀ k : ℕ, (hk : k < (encodeVocab τ).length) →
      toks[posV + 1 + k]'(by omega) = (encodeVocab τ)[k]'hk)
    (hRlt : Rval < τ.numRels)
    (hAfterAr : A (wSepPos + 1 + (posV : ℤ) + 1 + (vocabRelOff τ Rval : ℤ) + 1 +
      (τ.arity ⟨Rval, hRlt⟩ : ℤ)) ≠ .tok .uOne false)
    (n q : ℕ) (rem : List HdrTok) (j : ℕ)
    (hle : rem.length ≤ n) (hsum : q + rem.length = toks.length) (hdp : toks.drop q = rem)
    (hqge : pos + 1 + Rval ≤ q) (hjar : j ≤ τ.arity ⟨Rval, hRlt⟩) :
    let lo := wSepPos + 1 + (posV : ℤ)
    let hi := wSepPos + (toks.length : ℤ) + 1
    let D := toks.length + 1
    let ar := τ.arity ⟨Rval, hRlt⟩
    ∃ (AL2 : ℤ → MCAlpha) (hL2 : ℤ) (tL2 : ℕ),
      relArgLoop.Runs (mkArg A τ lo Rval j) (wSepPos + 1 + (q : ℤ)) AL2 hL2 lo hi tL2 ∧
      ((∃ (args : List ℕ) (rem' : List HdrTok),
          j + args.length ≤ ar ∧
          let seg := (args.map fun x => HdrTok.tSep :: encodeUnary x).flatten
          rem = seg ++ rem' ∧
          (∀ r, rem' = .tSep :: r → False) ∧
          (args ≠ [] → ∀ r, rem' = .uOne :: r → False) ∧
          tL2 ≤ (seg.length + 1) * (3 * D + 14) ∧
          AL2 = mkArg A τ lo Rval (j + args.length) ∧
          hL2 = wSepPos + 1 + ((q + seg.length : ℕ) : ℤ)) ∨
       (tL2 ≤ (rem.length + 1) * (3 * D + 14) ∧
        lo ≤ hL2 ∧ hL2 ≤ hi ∧ AL2 hL2 = .sym .flagErr ∧
        ¬ ∃ (vs : Fin (ar - j) → ℕ) (rem' : List HdrTok),
          rem = encodeVarTuple vs ++ rem')) := by
  dsimp only
  set lo := wSepPos + 1 + (posV : ℤ)
  set hi := wSepPos + (toks.length : ℤ) + 1
  set D := toks.length + 1
  set ar := τ.arity ⟨Rval, hRlt⟩
  set pV := lo + 1 + (vocabRelOff τ Rval : ℤ)
  have hvo_lt := vocabRelOff_lt τ hRlt
  have hvo1_le := vocabRelOff_le τ (by omega : Rval + 1 ≤ τ.numRels)
  have hpV_ar : pV + 1 + (ar : ℤ) < wSepPos + 1 + ((pos + 1 + Rval : ℕ) : ℤ) := by
    have hs := vocabRelOff_succ τ hRlt; simp [pV, lo, ar] at hs ⊢; omega
  induction n generalizing q rem j with
  | zero =>
    have hrem0 : rem = [] := List.eq_nil_of_length_eq_zero (by omega); subst hrem0
    have hcell : mkArg A τ lo Rval j (wSepPos + 1 + (q : ℤ)) = .sym .hdrEnd := by
      dsimp only [mkArg, mkV]
      rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
        Function.update_of_ne (by simp [lo]; omega),
        show wSepPos + 1 + (q : ℤ) = hi by simp [hi] at hsum ⊢; omega]; exact hH.hhdrEnd
    exact ⟨mkArg A τ lo Rval j, wSepPos + 1 + (q : ℤ), 1,
      (SymProg.runs_loop_stop (symEq (.tok .tSep false)) _ _ _
        (by rw [hcell]; simp)).mono_band (by omega) (by omega),
      Or.inl ⟨[], [], by simp [hjar], by simp, (fun _ h => by cases h),
        (fun h => absurd rfl h), by simp, by simp, by simp⟩⟩
  | succ n ih =>
    cases rem with
    | nil =>
      have hcell : mkArg A τ lo Rval j (wSepPos + 1 + (q : ℤ)) = .sym .hdrEnd := by
        dsimp only [mkArg, mkV]
        rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
          Function.update_of_ne (by simp [lo]; omega),
          show wSepPos + 1 + (q : ℤ) = hi by simp [hi] at hsum ⊢; omega]; exact hH.hhdrEnd
      exact ⟨mkArg A τ lo Rval j, wSepPos + 1 + (q : ℤ), 1,
        (SymProg.runs_loop_stop (symEq (.tok .tSep false)) _ _ _
          (by rw [hcell]; simp)).mono_band (by omega) (by omega),
        Or.inl ⟨[], [], by simp [hjar], by simp, (fun _ h => by cases h),
          (fun h => absurd rfl h), by simp, by simp, by simp⟩⟩
    | cons t ts =>
      have hqlt : q < toks.length := by simp at hsum; omega
      have hget : toks[q]'hqlt = t := by
        have hd := List.drop_eq_getElem_cons hqlt
        rw [hdp] at hd; exact (List.cons.inj hd).1.symm
      have hcell : mkArg A τ lo Rval j (wSepPos + 1 + (q : ℤ)) = .tok t false := by
        dsimp only [mkArg, mkV]
        rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
          Function.update_of_ne (by simp [lo]; omega), hH.htoks q hqlt, hget]
      by_cases ht : t = .tSep
      · subst ht
        set pS := wSepPos + 1 + (q : ℤ)
        set C1 := Function.update (mkArg A τ lo Rval j) pS (.sym .copyMark)
        have hc1 : (SymProg.write (.sym .copyMark) .right).Runs
            (mkArg A τ lo Rval j) pS C1 (pS - 1) lo hi 1 := by
          have hw := SymProg.runs_write (.sym .copyMark) .right (mkArg A τ lo Rval j) pS
          simp only [KTMShift.delta_right] at hw
          have heq : pS + -1 = pS - 1 := by omega
          rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
        set dL := (pS - 1 - pV).toNat
        have hdL : pS - 1 - (dL : ℤ) = pV := by omega
        have hc2 : (SymProg.scanL (symEq (.sym .vMark))).Runs C1 (pS - 1) C1 pV lo hi
            (dL + 1) := by
          have hsc := SymProg.runs_scanL (symEq (.sym .vMark)) C1 (pS - 1) dL
            (fun k hk => by
              dsimp only [C1, mkArg, mkV]
              rw [Function.update_of_ne (by omega)]
              set i := pS - 1 - (k : ℤ)
              by_cases hlt' : i < pV + 1 + (j : ℤ)
              · set u := (i - (pV + 1)).toNat
                have hu : i = pV + 1 + (u : ℤ) := by omega
                rw [hu, tapePatch_apply_of_mem _ _ _ (by simp; omega)]; simp
              · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                  Function.update_of_ne (by omega)]
                set idx := (i - (wSepPos + 1)).toNat
                have hidx : i = wSepPos + 1 + (idx : ℤ) := by omega
                rw [hidx, hH.htoks idx (by omega)]; simp)
            (by rw [hdL]; dsimp only [C1, mkArg, mkV]
                rw [Function.update_of_ne (by omega),
                  tapePatch_apply_of_lt _ _ _ (by omega), Function.update_self]; simp)
          rw [hdL] at hsc; exact hsc.mono_band (by omega) (by omega)
        have hc3 : (SymProg.move .left).Runs C1 pV C1 (pV + 1) lo hi 1 := by
          have hm := SymProg.runs_move .left C1 pV
          simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
        have hc4 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs C1 (pV + 1)
            C1 (pV + 1 + (j : ℤ)) lo hi (j + 1) := by
          have hsc := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g) C1 (pV + 1) j
            (fun k hk => by
              dsimp only [C1, mkArg]
              rw [Function.update_of_ne (by omega),
                tapePatch_apply_of_mem _ _ _ (by simp; omega)]; simp)
            (by
              dsimp only [C1, mkArg, mkV]
              rw [Function.update_of_ne (by omega), tapePatch_apply_of_ge _ _ _ (by simp [pV]),
                Function.update_of_ne (by omega)]
              set idx := (pV + 1 + (j : ℤ) - (wSepPos + 1)).toNat
              have hidx : pV + 1 + (j : ℤ) = wSepPos + 1 + (idx : ℤ) := by
                simp [pV, lo]; omega
              rw [hidx, hH.htoks idx (by rw [vocabRelOff_succ τ hRlt] at hvo1_le; omega)]
              simp)
          exact hsc.mono_band (by omega) (by omega)
        by_cases hjlt : j < ar
        · have hcellU : C1 (pV + 1 + (j : ℤ)) = .tok .uOne false := by
            dsimp only [C1, mkArg, mkV]
            rw [Function.update_of_ne (by omega), tapePatch_apply_of_ge _ _ _ (by simp [pV]),
              Function.update_of_ne (by omega)]
            have heq : pV + 1 + (j : ℤ) =
                wSepPos + 1 + ((posV + 1 + (vocabRelOff τ Rval + 1 + j) : ℕ) : ℤ) := by
              simp [pV, lo]; omega
            have hltK : vocabRelOff τ Rval + 1 + j < (encodeVocab τ).length := by
              rw [vocabRelOff_succ τ hRlt] at hvo1_le; omega
            rw [heq, hH.htoks _ (by omega), hgetVocab _ hltK,
              (encodeVocab_get_rel τ hRlt).2 j hjlt]
          set C2 := Function.update C1 (pV + 1 + (j : ℤ)) (.sym .uMark)
          have ht1 : (SymProg.write (.sym .uMark) .left).Runs C1 (pV + 1 + (j : ℤ))
              C2 (pV + 1 + (j : ℤ) + 1) lo hi 1 := by
            have hw := SymProg.runs_write (.sym .uMark) .left C1 (pV + 1 + (j : ℤ))
            simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
          set dR := (pS - (pV + 1 + (j : ℤ) + 1)).toNat
          have hdR : pV + 1 + (j : ℤ) + 1 + (dR : ℤ) = pS := by omega
          have ht2 : (SymProg.scanR (symEq (.sym .copyMark))).Runs C2 (pV + 1 + (j : ℤ) + 1)
              C2 pS lo hi (dR + 1) := by
            have hsc := SymProg.runs_scanR (symEq (.sym .copyMark)) C2
              (pV + 1 + (j : ℤ) + 1) dR
              (fun k hk => by
                dsimp only [C2, C1, mkArg, mkV]
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  tapePatch_apply_of_ge _ _ _ (by simp; omega),
                  Function.update_of_ne (by omega)]
                set idx := (pV + 1 + (j : ℤ) + 1 + (k : ℤ) - (wSepPos + 1)).toNat
                have hidx : pV + 1 + (j : ℤ) + 1 + (k : ℤ) = wSepPos + 1 + (idx : ℤ) := by
                  simp [pV, lo]; omega
                rw [hidx, hH.htoks idx (by omega)]; simp)
              (by rw [hdR]; dsimp only [C2, C1]
                  rw [Function.update_of_ne (by omega), Function.update_self]; simp)
            rw [hdR] at hsc; exact hsc.mono_band (by omega) (by omega)
          have hRestS : Function.update C2 pS (.tok .tSep false) = mkArg A τ lo Rval (j + 1) := by
            funext i; dsimp only [C2, C1, mkArg]
            by_cases h1 : i = pS
            · subst h1; rw [Function.update_self,
                tapePatch_apply_of_ge _ _ _ (by simp; omega)]
              dsimp only [mkV]; rw [Function.update_of_ne (by simp [lo]; omega)]
              dsimp only [pS]; rw [hH.htoks q hqlt, hget]
            · rw [Function.update_of_ne h1]
              by_cases h2 : i = pV + 1 + (j : ℤ)
              · subst h2; rw [Function.update_self]
                simpa using (tapePatch_apply_of_mem (mkV A τ lo Rval) (pV + 1)
                  (List.replicate (j + 1) (.sym .uMark)) (k := j) (by simp)).symm
              · rw [Function.update_of_ne h2, Function.update_of_ne h1]
                by_cases hlt' : i < pV + 1
                · rw [tapePatch_apply_of_lt _ _ _ hlt', tapePatch_apply_of_lt _ _ _ hlt']
                · by_cases hltj : i < pV + 1 + (j : ℤ)
                  · set u := (i - (pV + 1)).toNat
                    have hu : i = pV + 1 + (u : ℤ) := by omega
                    rw [hu, tapePatch_apply_of_mem _ _ _ (by simp; omega),
                      tapePatch_apply_of_mem _ _ _ (by simp; omega)]; simp
                  · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                      tapePatch_apply_of_ge _ _ _ (by simp; omega)]
          have ht3 : (SymProg.write (.tok .tSep false) .left).Runs C2 pS
              (mkArg A τ lo Rval (j + 1)) (wSepPos + 1 + ((q + 1 : ℕ) : ℤ)) lo hi 1 := by
            have hw := SymProg.runs_write (.tok .tSep false) .left C2 pS
            simp only [KTMShift.delta_left, hRestS] at hw
            have heq : pS + 1 = wSepPos + 1 + ((q + 1 : ℕ) : ℤ) := by simp [pS]; omega
            rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
          obtain ⟨hscU, hspU, hdropU, hpuU, hneU⟩ := runs_scanUnary hH (q + 1) (by omega)
          set v := (splitUnary (toks.drop (q + 1))).1
          set remU := (splitUnary (toks.drop (q + 1))).2
          have htsEq : toks.drop (q + 1) = ts := by
            have h1 : (toks.drop q).drop 1 = ts := by rw [hdp]; rfl
            simpa [List.drop_drop, Nat.add_comm] using h1
          have hspU' : ts = encodeUnary v ++ remU := by simpa [htsEq, v, remU] using hspU
          have hlenU : remU.length + v = ts.length := by
            have hl := congrArg List.length hspU'; simp [encodeUnary_eq_replicate] at hl; omega
          have ht4 : (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).Runs
              (mkArg A τ lo Rval (j + 1)) (wSepPos + 1 + ((q + 1 : ℕ) : ℤ))
              (mkArg A τ lo Rval (j + 1)) (wSepPos + 1 + ((q + 1 + v : ℕ) : ℤ))
              lo hi (v + 1) := by
            have htr := hscU.congr_tape (A' := mkArg A τ lo Rval (j + 1)) fun i hi1 hi2 => by
              dsimp only [mkArg, mkV]
              rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                Function.update_of_ne (by simp [lo]; omega)]
            have hEqT : (fun i => if wSepPos + 1 + ((q + 1 : ℕ) : ℤ) ≤ i ∧
                i ≤ wSepPos + 1 + ((q + 1 + v : ℕ) : ℤ) then A i
                else mkArg A τ lo Rval (j + 1) i) = mkArg A τ lo Rval (j + 1) := by
              funext i; split_ifs with hi'
              · dsimp only [mkArg, mkV]
                rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                  Function.update_of_ne (by simp [lo]; omega)]
              · rfl
            rw [hEqT] at htr; exact htr.mono_band (by omega) (by omega)
          have hI := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
            (SymProg.write (.sym .flagErr) .stay) (by rw [hcellU]; simp)
            (ht1.seq (ht2.seq (ht3.seq ht4)))
          have hbody := hc1.seq (hc2.seq (hc3.seq (hc4.seq
            (hI.mono_band (by omega) (by omega)))))
          obtain ⟨AL2, hL2, tR, hRest, hres⟩ :=
            ih (q + 1 + v) remU (j + 1) (by simp at hle; omega)
              (by simp at hsum; omega) hdropU (by omega) (by omega)
          have hcomb := SymProg.runs_loop_step (symEq (.tok .tSep false)) _
            (by rw [hcell]; simp) hbody hRest
          have hdL_le : dL ≤ D := by omega
          have hdR_le : dR ≤ D := by omega
          have hj_le : j ≤ D := by rw [vocabRelOff_succ τ hRlt] at hvo1_le; omega
          have hstep1 :
              1 + (dL + 1 + (1 + (j + 1 + (1 + (dR + 1 + (1 + (v + 1))) + 1)))) + 1 ≤
              (v + 1) * (3 * D + 14) := by
            have h1 : (3 * D + 14) + v * (3 * D + 14) = (v + 1) * (3 * D + 14) := by ring
            have hv1 : v ≤ v * (3 * D + 14) := Nat.le_mul_of_pos_right v (by omega)
            omega
          rcases hres with ⟨args, rem', hjlen, hremUEq, hnoS, hnoU, htR, rfl, rfl⟩ |
              ⟨htR, hloE, hhiE, herrE, hnoV'⟩
          · refine ⟨mkArg A τ lo Rval (j + 1 + args.length), _, _,
              hcomb.mono_band (by omega) (by omega),
              Or.inl ⟨v :: args, rem', by simp; omega, ?_, hnoS, ?_, ?_, ?_, ?_⟩⟩
            · simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append]
              exact congrArg (HdrTok.tSep :: ·) (by rw [hspU', hremUEq])
            · intro _ r hru
              cases args with
              | nil =>
                simp only [List.map_nil, List.flatten_nil, List.nil_append] at hremUEq
                exact hneU .uOne r (by rw [hremUEq, hru]) rfl
              | cons _ _ => exact hnoU (by simp) r hru
            · set seg := (args.map fun x => HdrTok.tSep :: encodeUnary x).flatten
              have hsegEq :
                  ((v :: args).map fun x => HdrTok.tSep :: encodeUnary x).flatten.length =
                  (v + 1) + seg.length := by simp [seg, encodeUnary_eq_replicate]; omega
              rw [hsegEq]
              have hexp : (v + 1 + seg.length + 1) * (3 * D + 14) =
                  (v + 1) * (3 * D + 14) + (seg.length + 1) * (3 * D + 14) := by ring
              omega
            · congr 1; simp; omega
            · congr 1; simp [encodeUnary_eq_replicate]; omega
          · refine ⟨AL2, hL2, _, hcomb.mono_band (by omega) (by omega),
              Or.inr ⟨?_, hloE, hhiE, herrE, ?_⟩⟩
            · have htsLen : (HdrTok.tSep :: ts).length = remU.length + (v + 1) := by
                simp; omega
              rw [htsLen]
              have hexp : (remU.length + (v + 1) + 1) * (3 * D + 14) =
                  (remU.length + 1) * (3 * D + 14) + (v + 1) * (3 * D + 14) := by ring
              omega
            · rintro ⟨vs, rem', heq⟩
              have hsub : ar - j = (ar - (j + 1)) + 1 := by omega
              let vs' : Fin ((ar - (j + 1)) + 1) → ℕ := fun i => vs (i.cast hsub.symm)
              have hvt : encodeVarTuple vs =
                  (.tSep :: encodeUnary (vs' 0)) ++
                    encodeVarTuple (fun i => vs' i.succ) := by
                rw [encodeVarTuple_cast hsub.symm vs]
                simp [encodeVarTuple_eq, List.finRange_succ, List.map_map, Function.comp_def, vs']
              rw [hvt, List.append_assoc, List.cons_append, List.cons.injEq] at heq
              rw [hspU'] at heq
              obtain ⟨d₂, r₂, hd₂, ht₂⟩ := encodeVarTuple_head (fun i => vs' i.succ)
              have heq2 := heq.2
              cases hru : remU with
              | nil =>
                rw [hru, List.append_nil, ht₂, List.cons_append] at heq2
                have hmem : d₂ ∈ encodeUnary v := by rw [heq2]; simp
                rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; exact hd₂ hmem.2
              | cons du ru =>
                rw [hru, ht₂, List.cons_append] at heq2
                obtain ⟨_, hdeq, hrest⟩ := encodeUnary_delim_inj (hneU du ru hru) hd₂ heq2
                apply hnoV'
                refine ⟨fun i => vs' i.succ, rem', ?_⟩
                rw [hru, ht₂, List.cons_append, hdeq, hrest]
        · have hjeq : j = ar := by omega
          have hcellNotU : C1 (pV + 1 + (j : ℤ)) ≠ .tok .uOne false := by
            dsimp only [C1, mkArg, mkV]
            rw [Function.update_of_ne (by omega), tapePatch_apply_of_ge _ _ _ (by simp [pV]),
              Function.update_of_ne (by omega), hjeq]
            exact hAfterAr
          set CErr := Function.update C1 (pV + 1 + (j : ℤ)) (.sym .flagErr)
          have hf1 := SymProg.runs_write (.sym .flagErr) .stay C1 (pV + 1 + (j : ℤ))
          simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hf1
          have hI := SymProg.runs_ite_false (symEq (.tok .uOne false))
            ((SymProg.write (.sym .uMark) .left).seq <|
             (SymProg.scanR (symEq (.sym .copyMark))).seq <|
             (SymProg.write (.tok .tSep false) .left).seq <|
             SymProg.scanR (fun g => !symEq (.tok .uOne false) g))
            _ (symEq_of_ne hcellNotU) hf1
          have hbody := hc1.seq (hc2.seq (hc3.seq (hc4.seq
            (hI.mono_band (by omega) (by omega)))))
          have hcomb := SymProg.runs_loop_step (symEq (.tok .tSep false)) _
            (by rw [hcell]; simp) hbody
            ((SymProg.runs_loop_stop (symEq (.tok .tSep false)) _ CErr (pV + 1 + (j : ℤ))
              (by dsimp only [CErr]; rw [Function.update_self]; simp)).mono_band
              (lo' := lo) (hi' := hi) (by omega) (by omega))
          refine ⟨CErr, pV + 1 + (j : ℤ), _, hcomb.mono_band (by omega) (by omega),
            Or.inr ⟨?_, by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
          · have hdL_le : dL ≤ D := by omega
            have hj_le : j ≤ D := by rw [vocabRelOff_succ τ hRlt] at hvo1_le; omega
            have h1 : 1 ≤ (HdrTok.tSep :: ts).length + 1 := by simp
            have hmul : 3 * D + 14 ≤ ((HdrTok.tSep :: ts).length + 1) * (3 * D + 14) :=
              Nat.le_mul_of_pos_left _ h1
            omega
          · rintro ⟨vs, rem', heq⟩
            have hz : ar - j = 0 := by omega
            have hvt0 : encodeVarTuple vs = [.tEnd] := by
              rw [encodeVarTuple_cast hz.symm vs]; simp [encodeVarTuple_eq]
            rw [hvt0] at heq; simp at heq
      · have hneS : MCAlpha.tok t false ≠ .tok .tSep false :=
          fun hc => ht (MCAlpha.tok.inj hc).1
        refine ⟨mkArg A τ lo Rval j, wSepPos + 1 + (q : ℤ), 1, ?_,
          Or.inl ⟨[], t :: ts, by simp [hjar], by simp, (fun _ h => ht (List.cons.inj h).1),
            (fun h => absurd rfl h), by simp, by simp, by simp⟩⟩
        exact (SymProg.runs_loop_stop (symEq (.tok .tSep false)) _ _ _
          (by rw [hcell]; exact symEq_of_ne hneS)).mono_band (by omega) (by omega)

/-- Verification of `validateRelAtom` on any tape agreeing with `HdrTape A toks wSepPos` on
`[vocabPos .. hdrEnd]` except for the cursor mark `isCur` on `relKind ∈ {.tRelPos, .tRelNeg}` at
`pos`. Operates strictly inside `[vocabPos .. hdrEnd]`, leaving the pending stack untouched! -/
theorem runs_validateRelAtom {A A' : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    {m posV pos : ℕ} {τ : RelVocab} {relKind : HdrTok}
    (hH : HdrTape A toks wSepPos)
    (hposV : posV = 1 + m) (hpos_ge : posV + 1 + (encodeVocab τ).length + 1 < pos)
    (hpos_lt : pos < toks.length)
    (_hrelK : relKind = .tRelPos ∨ relKind = .tRelNeg)
    (hgetP : toks[pos]'hpos_lt = relKind)
    (hvocab : toks.drop posV = .vocabStart :: encodeVocab τ ++ .envStart ::
      toks.drop (posV + 1 + (encodeVocab τ).length + 1))
    (hnoV : ∀ k : ℕ, posV < k → (hk : k < pos) → toks[k]'(by omega) ≠ .vocabStart)
    (hag : ∀ i : ℤ, wSepPos + 1 + (posV : ℤ) ≤ i →
      i ≤ wSepPos + (toks.length : ℤ) + 1 →
      A' i = if i = wSepPos + 1 + (pos : ℤ) then .tok relKind true else A i) :
    let lo := wSepPos + 1 + (posV : ℤ)
    let hi := wSepPos + (toks.length : ℤ) + 1
    let D := toks.length + 1
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      validateRelAtom.Runs A' (wSepPos + 1 + (pos : ℤ)) AFin hFin lo hi t ∧
      (∀ i : ℤ, i < lo ∨ hi < i → AFin i = A' i) ∧
      ((∃ (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) (rem : List HdrTok),
          toks.drop pos = (relKind :: encodeUnary R.val) ++ encodeVarTuple vs ++ rem ∧
          let c := 1 + R.val + (encodeVarTuple vs).length
          t ≤ (c + 1) * (4 * D + 20) ∧
          (∀ i : ℤ, lo ≤ i → i ≤ hi → AFin i = A i) ∧
          hFin = wSepPos + 1 + ((pos + c : ℕ) : ℤ)) ∨
       (t ≤ (toks.length - pos + 2) * (4 * D + 20) ∧
        lo ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr ∧
        ¬ ∃ (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) (rem : List HdrTok),
          toks.drop pos = (relKind :: encodeUnary R.val) ++ encodeVarTuple vs ++ rem)) := by
  dsimp only
  set lo := wSepPos + 1 + (posV : ℤ)
  set hi := wSepPos + (toks.length : ℤ) + 1
  set D := toks.length + 1
  set p := wSepPos + 1 + (pos : ℤ)
  -- Helper: any `SymProg.Runs` on `A` transfers to `A'` via `congr_tape`!
  -- Work directly on `A0 := Function.update A p (.tok relKind true)`, then lift via `congr_tape`!
  set A0 := Function.update A p (.tok relKind true)
  suffices hMain : ∃ (BFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      validateRelAtom.Runs A0 p BFin hFin lo hi t ∧
      ((∃ (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) (rem : List HdrTok),
          toks.drop pos = (relKind :: encodeUnary R.val) ++ encodeVarTuple vs ++ rem ∧
          let c := 1 + R.val + (encodeVarTuple vs).length
          t ≤ (c + 1) * (4 * D + 20) ∧
          BFin = A ∧ hFin = wSepPos + 1 + ((pos + c : ℕ) : ℤ)) ∨
       (t ≤ (toks.length - pos + 2) * (4 * D + 20) ∧
        lo ≤ hFin ∧ hFin ≤ hi ∧ BFin hFin = .sym .flagErr ∧
        ¬ ∃ (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) (rem : List HdrTok),
          toks.drop pos = (relKind :: encodeUnary R.val) ++ encodeVarTuple vs ++ rem)) by
    obtain ⟨BFin, hFin, t, hrun, hres⟩ := hMain
    have htr := hrun.congr_tape (A' := A') fun i hi1 hi2 => by
      rw [hag i hi1 hi2]; dsimp only [A0]
      split_ifs with hip
      · subst hip; rw [Function.update_self]
      · rw [Function.update_of_ne hip]
    refine ⟨fun i => if lo ≤ i ∧ i ≤ hi then BFin i else A' i, hFin, t, htr,
      fun i hi' => by simp only [ite_eq_right_iff]; intro h; omega, ?_⟩
    rcases hres with ⟨R, vs, rem, hdp, ht, rfl, rfl⟩ | ⟨ht, hlo, hhi, herr, hno⟩
    · exact Or.inl ⟨R, vs, rem, hdp, ht, fun i h1 h2 => by simp [h1, h2], rfl⟩
    · exact Or.inr ⟨ht, hlo, hhi, by simp [hlo, hhi, herr], hno⟩
  have hgetV : toks[posV]'(by omega) = .vocabStart := by
    have hd := List.drop_eq_getElem_cons (by omega : posV < toks.length)
    rw [hvocab] at hd; exact (List.cons.inj hd).1.symm
  have hgetVocab : ∀ k : ℕ, (hk : k < (encodeVocab τ).length) →
      toks[posV + 1 + k]'(by omega) = (encodeVocab τ)[k]'hk := by
    intro k hk
    have hd : (toks.drop posV)[1 + k]'(by simp; omega) = toks[posV + (1 + k)]'(by omega) :=
      List.getElem_drop
    have hget2 : (HdrTok.vocabStart :: encodeVocab τ ++
        .envStart :: toks.drop (posV + 1 + (encodeVocab τ).length + 1))[1 + k]'(by simp; omega) =
        (encodeVocab τ)[k]'hk := by
      simp only [List.cons_append, show (1 + k : ℕ) = k + 1 from by omega,
        List.getElem_cons_succ, List.getElem_append_left hk]
    exact (Eq.trans (by congr 1; omega) hd.symm).trans (Eq.trans (by congr 1) hget2)
  have hgetEnvStart : toks[posV + 1 + (encodeVocab τ).length]'(by omega) = .envStart := by
    have hd : (toks.drop posV)[1 + (encodeVocab τ).length]'(by simp; omega) =
        toks[posV + (1 + (encodeVocab τ).length)]'(by omega) := List.getElem_drop
    have hget2 : (HdrTok.vocabStart :: encodeVocab τ ++
        .envStart :: toks.drop (posV + 1 + (encodeVocab τ).length + 1))[
          1 + (encodeVocab τ).length]'(by simp; omega) = .envStart := by
      simp only [List.cons_append,
        show 1 + (encodeVocab τ).length = (encodeVocab τ).length + 1 from by omega,
        List.getElem_cons_succ, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
    exact (Eq.trans (by congr 1; omega) hd.symm).trans (Eq.trans (by congr 1) hget2)
  set dV := (pos - posV)
  have hdV : p - (dV : ℤ) = lo := by simp [p, lo, dV]; omega
  have hs1 : (SymProg.scanL (symEq (.tok .vocabStart false))).Runs A0 p A0 lo lo hi (dV + 1) := by
    have hsc := SymProg.runs_scanL (symEq (.tok .vocabStart false)) A0 p dV
      (fun k hk => by
        cases k with
        | zero => dsimp only [A0]; simp
        | succ k' =>
          dsimp only [A0]; rw [Function.update_of_ne (by omega)]
          have heq : p - ((k' + 1 : ℕ) : ℤ) = wSepPos + 1 + ((pos - (k' + 1) : ℕ) : ℤ) := by
            simp [p]; omega
          rw [heq, hH.htoks (pos - (k' + 1)) (by omega)]
          exact symEq_of_ne (fun hc => hnoV (pos - (k' + 1)) (by omega) (by omega)
            (MCAlpha.tok.inj hc).1))
      (by rw [hdV]; dsimp only [A0]; rw [Function.update_of_ne (by omega)]
          dsimp only [lo]; rw [hH.htoks posV (by omega), hgetV]; simp)
    rw [hdV] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hs2 : (SymProg.move .left).Runs A0 lo A0 (lo + 1) lo hi 1 := by
    have hm := SymProg.runs_move .left A0 lo
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  by_cases hN0 : τ.numRels = 0
  · have hvLen0 : (encodeVocab τ).length = 0 := by
      rw [← vocabRelOff_numRels τ, hN0, vocabRelOff_zero]
    have hcell1 : A0 (lo + 1) = .tok .envStart false := by
      dsimp only [A0]; rw [Function.update_of_ne (by omega)]
      have heq : lo + 1 = wSepPos + 1 + ((posV + 1 + (encodeVocab τ).length : ℕ) : ℤ) := by
        simp [lo, hvLen0]; omega
      rw [heq, hH.htoks _ (by omega), hgetEnvStart]
    have hw := SymProg.runs_write (.sym .flagErr) .stay A0 (lo + 1)
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hI := SymProg.runs_ite_false (symEq (.tok .relTok false))
      ((SymProg.write (.sym .vMark) .left).seq <| (SymProg.scanR isCur).seq <| clearCur.seq <|
       (SymProg.move .left).seq <| relFindLoop.seq <|
       SymProg.ite (symEq (.sym .flagErr)) SymProg.nop relPostL1)
      _ (by rw [hcell1]; simp) hw
    refine ⟨Function.update A0 (lo + 1) (.sym .flagErr), lo + 1, _,
      hs1.seq (hs2.seq (hI.mono_band (by omega) (by omega))),
      Or.inr ⟨?_, by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
    · have h1 : 1 ≤ toks.length - pos + 2 := by omega
      have hmul : 4 * D + 20 ≤ (toks.length - pos + 2) * (4 * D + 20) :=
        Nat.le_mul_of_pos_left _ h1
      omega
    · rintro ⟨R, _, _, _⟩; exact absurd R.isLt (by omega)
  · have h0lt : 0 < τ.numRels := by omega
    have hcell1 : A0 (lo + 1) = .tok .relTok false := by
      dsimp only [A0]; rw [Function.update_of_ne (by omega)]
      have heq : lo + 1 = wSepPos + 1 + ((posV + 1 + vocabRelOff τ 0 : ℕ) : ℤ) := by
        simp [lo, vocabRelOff_zero]; omega
      rw [heq, hH.htoks _ (by have := vocabRelOff_lt τ h0lt; omega),
        hgetVocab _ (vocabRelOff_lt τ h0lt), (encodeVocab_get_rel τ h0lt).1]
    -- Place `.vMark` at `lo + 1`, return to `p`, clear cursor, move to `p + 1`!
    set AV0 := Function.update A0 (lo + 1) (.sym .vMark)
    have hst1 : (SymProg.write (.sym .vMark) .left).Runs A0 (lo + 1) AV0 (lo + 2) lo hi 1 := by
      have hw := SymProg.runs_write (.sym .vMark) .left A0 (lo + 1)
      simp only [KTMShift.delta_left] at hw
      have heq : lo + 1 + 1 = lo + 2 := by omega
      rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
    set dR0 := (p - (lo + 2)).toNat
    have hdR0 : lo + 2 + (dR0 : ℤ) = p := by omega
    have hst2 : (SymProg.scanR isCur).Runs AV0 (lo + 2) AV0 p lo hi (dR0 + 1) := by
      have hsc := SymProg.runs_scanR isCur AV0 (lo + 2) dR0
        (fun k hk => by
          dsimp only [AV0, A0]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          set q := (lo + 2 + (k : ℤ) - (wSepPos + 1)).toNat
          have hq : lo + 2 + (k : ℤ) = wSepPos + 1 + (q : ℤ) := by omega
          rw [hq, hH.htoks q (by omega)]; rfl)
        (by rw [hdR0]; dsimp only [AV0, A0]
            rw [Function.update_of_ne (by omega), Function.update_self]; rfl)
      rw [hdR0] at hsc; exact hsc.mono_band (by omega) (by omega)
    have hClrEq : Function.update AV0 p (.tok relKind false) = mkV A τ lo 0 := by
      funext i; dsimp only [AV0, A0, mkV]
      rw [vocabRelOff_zero, Nat.cast_zero, add_zero]
      by_cases h1 : i = p
      · subst h1; rw [Function.update_self, Function.update_of_ne (by omega)]
        dsimp only [p]; rw [hH.htoks pos hpos_lt, hgetP]
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = lo + 1
        · subst h2; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
    have hst3 : clearCur.Runs AV0 p (mkV A τ lo 0) p lo hi 2 := by
      have hc := runs_clearCur_tok AV0 p relKind
        (by dsimp only [AV0, A0]; rw [Function.update_of_ne (by omega), Function.update_self])
      rw [hClrEq] at hc; exact hc.mono_band (by omega) (by omega)
    have hst4 : (SymProg.move .left).Runs (mkV A τ lo 0) p (mkV A τ lo 0) (p + 1) lo hi 1 := by
      have hm := SymProg.runs_move .left (mkV A τ lo 0) p
      simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
    obtain ⟨_, hspR, hdropR, hpuR, hneR⟩ := runs_scanUnary hH (pos + 1) (by omega)
    set Rval := (splitUnary (toks.drop (pos + 1))).1
    set remR := (splitUnary (toks.drop (pos + 1))).2
    have hdropPos : toks.drop pos = relKind :: encodeUnary Rval ++ remR := by
      have hd := List.drop_eq_getElem_cons hpos_lt
      rw [hgetP, hspR] at hd; simpa using hd
    obtain ⟨AL1, hL1, tL1, htL1, hrunL1, hresL1⟩ :=
      runs_relFindLoop hH hpos_ge hpos_lt hgetVocab hgetEnvStart hspR hdropR hpuR hneR Rval
        (le_refl Rval) (by simpa using h0lt)
    simp only [Nat.sub_self, Nat.cast_zero, add_zero, Nat.sub_zero] at hrunL1 htL1
    rcases hresL1 with ⟨hRlt, rfl, rfl⟩ | ⟨hRge, hloE, hhiE, herrE⟩
    · set R : Fin τ.numRels := ⟨Rval, hRlt⟩
      set ar := τ.arity R
      have harEq : ar = τ.arity ⟨Rval, hRlt⟩ := rfl
      set pV := lo + 1 + (vocabRelOff τ Rval : ℤ)
      have hvo_lt := vocabRelOff_lt τ hRlt
      have hvo1_le := vocabRelOff_le τ (by omega : Rval + 1 ≤ τ.numRels)
      have hpV_ar : pV + 1 + (ar : ℤ) < wSepPos + 1 + ((pos + 1 + Rval : ℕ) : ℤ) := by
        have hs := vocabRelOff_succ τ hRlt; simp [pV, lo, ar, R] at hs ⊢; omega
      have hAfterAr : A (pV + 1 + (ar : ℤ)) ≠ .tok .uOne false := by
        have hpV1 : pV + 1 + (ar : ℤ) = lo + 1 + (vocabRelOff τ (Rval + 1) : ℤ) := by
          rw [vocabRelOff_succ τ hRlt]; simp [pV, ar, R]; omega
        rw [hpV1]
        by_cases hltN : Rval + 1 < τ.numRels
        · have hvo1_lt := vocabRelOff_lt τ hltN
          have heq : lo + 1 + (vocabRelOff τ (Rval + 1) : ℤ) =
              wSepPos + 1 + ((posV + 1 + vocabRelOff τ (Rval + 1) : ℕ) : ℤ) := by
            simp [lo]; omega
          rw [heq, hH.htoks _ (by omega), hgetVocab _ hvo1_lt,
            (encodeVocab_get_rel τ hltN).1]; simp
        · have hEqN : Rval + 1 = τ.numRels := by omega
          have hvoE : vocabRelOff τ (Rval + 1) = (encodeVocab τ).length := by
            rw [hEqN, vocabRelOff_numRels τ]
          have heq : lo + 1 + (vocabRelOff τ (Rval + 1) : ℤ) =
              wSepPos + 1 + ((posV + 1 + (encodeVocab τ).length : ℕ) : ℤ) := by
            simp [lo, hvoE]; omega
          rw [heq, hH.htoks _ (by omega), hgetEnvStart]; simp
      have hlenRemR : pos + 1 + Rval + remR.length = toks.length := by
        have hl := congrArg List.length hdropR; simp at hl; omega
      obtain ⟨AL2, hL2, tL2, hrunL2, hresL2⟩ :=
        runs_relArgLoop hH hpos_ge hpos_lt hgetVocab hRlt hAfterAr remR.length
          (pos + 1 + Rval) remR 0 (le_refl _) hlenRemR hdropR (le_refl _) (Nat.zero_le _)
      simp only [Nat.zero_add, Nat.sub_zero] at hrunL2 hresL2
      have hmkArg0 : mkArg A τ lo Rval 0 = mkV A τ lo Rval := by simp [mkArg]
      rw [hmkArg0] at hrunL2
      have hpL1 : p + 1 + (Rval : ℤ) = wSepPos + 1 + ((pos + 1 + Rval : ℕ) : ℤ) := by
        simp [p]; omega
      rw [hpL1] at hrunL1
      have hcellNotErr1 :
          mkV A τ lo Rval (wSepPos + 1 + ((pos + 1 + Rval : ℕ) : ℤ)) ≠ .sym .flagErr := by
        dsimp only [mkV]; rw [Function.update_of_ne (by simp [lo]; omega)]
        by_cases hlt' : pos + 1 + Rval < toks.length
        · rw [hH.htoks _ hlt']; simp
        · have heq : wSepPos + 1 + ((pos + 1 + Rval : ℕ) : ℤ) = hi := by simp [hi]; omega
          rw [heq, hH.hhdrEnd]; simp
      have ht1' : tL1 ≤ (Rval + 1) * (3 * D + 10) :=
        htL1.trans (Nat.mul_le_mul_right _ (by have := Nat.min_le_left Rval τ.numRels; omega))
      have hdV_le : dV ≤ D := by omega
      have hdR0_le : dR0 ≤ D := by omega
      have hWrapL2 : ∀ {BF : ℤ → MCAlpha} {hF : ℤ} {tC : ℕ},
          (SymProg.ite (symEq (.sym .flagErr)) SymProg.nop relCheckEnd).Runs AL2 hL2 BF hF lo hi
            tC →
          validateRelAtom.Runs A0 p BF hF lo hi
            (dV + 1 + (1 + (1 + (dR0 + 1 + (2 + (1 + (tL1 + (tL2 + tC + 1))))) + 1))) := by
        intro BF hF tC hI3
        have hI2 := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
          (symEq_of_ne hcellNotErr1) (hrunL2.seq hI3)
        have hI1 := SymProg.runs_ite_true (symEq (.tok .relTok false)) _
          (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp)
          (hst1.seq (hst2.seq (hst3.seq (hst4.seq (hrunL1.seq
            (hI2.mono_band (by omega) (by omega)))))))
        exact hs1.seq (hs2.seq (hI1.mono_band (by omega) (by omega)))
      rcases hresL2 with ⟨args, rem', hargsLe, hremREq, hnoS, hnoU, htL2, rfl, rfl⟩ |
          ⟨htL2, hloE2, hhiE2, herrE2, hnoV2⟩
      · have hargsLe' : args.length ≤ ar := hargsLe
        set seg := (args.map fun x => HdrTok.tSep :: encodeUnary x).flatten
        have htL2' : tL2 ≤ (seg.length + 1) * (3 * D + 14) := htL2
        set pEnd := pos + 1 + Rval + seg.length
        have hlenEnd : pEnd + rem'.length = toks.length := by
          have hl := congrArg List.length hremREq; simp at hl; omega
        have hdropEnd : toks.drop pEnd = rem' := by
          have h1 : (toks.drop (pos + 1 + Rval)).drop seg.length = rem' := by
            rw [hdropR, hremREq, List.drop_append_of_le_length (le_refl _)]; simp
          simpa [List.drop_drop, pEnd, Nat.add_comm] using h1
        have hcellNotErr :
            mkArg A τ lo Rval args.length (wSepPos + 1 + (pEnd : ℤ)) ≠ .sym .flagErr := by
          dsimp only [mkArg, mkV]
          rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
            Function.update_of_ne (by simp [lo]; omega)]
          by_cases hlt' : pEnd < toks.length
          · rw [hH.htoks pEnd hlt']; simp
          · have heq : wSepPos + 1 + (pEnd : ℤ) = hi := by simp [hi]; omega
            rw [heq, hH.hhdrEnd]; simp
        -- Check whether `rem'` starts with `.tEnd`!
        by_cases hEndOk : ∃ rem2, rem' = .tEnd :: rem2
        · obtain ⟨rem2, hrem'Eq⟩ := hEndOk
          have hpEndLt : pEnd < toks.length := by simp [hrem'Eq] at hlenEnd; omega
          have hgetEnd : toks[pEnd]'hpEndLt = .tEnd := by
            have hd := List.drop_eq_getElem_cons hpEndLt
            rw [hdropEnd, hrem'Eq] at hd; exact (List.cons.inj hd).1.symm
          have hcellEnd :
              mkArg A τ lo Rval args.length (wSepPos + 1 + (pEnd : ℤ)) = .tok .tEnd false := by
            dsimp only [mkArg, mkV]
            rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
              Function.update_of_ne (by simp [lo]; omega), hH.htoks pEnd hpEndLt, hgetEnd]
          set pE := wSepPos + 1 + (pEnd : ℤ)
          set E1 := Function.update (mkArg A τ lo Rval args.length) pE (.sym .copyMark)
          have he1 : (SymProg.write (.sym .copyMark) .right).Runs
              (mkArg A τ lo Rval args.length) pE E1 (pE - 1) lo hi 1 := by
            have hw := SymProg.runs_write (.sym .copyMark) .right
              (mkArg A τ lo Rval args.length) pE
            simp only [KTMShift.delta_right] at hw
            have heq : pE + -1 = pE - 1 := by omega
            rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
          set dLE := (pE - 1 - pV).toNat
          have hdLE : pE - 1 - (dLE : ℤ) = pV := by omega
          have he2 : (SymProg.scanL (symEq (.sym .vMark))).Runs E1 (pE - 1) E1 pV lo hi
              (dLE + 1) := by
            have hsc := SymProg.runs_scanL (symEq (.sym .vMark)) E1 (pE - 1) dLE
              (fun k hk => by
                dsimp only [E1, mkArg, mkV]; rw [Function.update_of_ne (by omega)]
                set i := pE - 1 - (k : ℤ)
                by_cases hlt' : i < pV + 1 + (args.length : ℤ)
                · set u := (i - (pV + 1)).toNat
                  have hu : i = pV + 1 + (u : ℤ) := by omega
                  rw [hu, tapePatch_apply_of_mem _ _ _ (by simp; omega)]; simp
                · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                    Function.update_of_ne (by omega)]
                  set idx := (i - (wSepPos + 1)).toNat
                  have hidx : i = wSepPos + 1 + (idx : ℤ) := by omega
                  rw [hidx, hH.htoks idx (by omega)]; simp)
              (by rw [hdLE]; dsimp only [E1, mkArg, mkV]
                  rw [Function.update_of_ne (by omega),
                    tapePatch_apply_of_lt _ _ _ (by omega), Function.update_self]; simp)
            rw [hdLE] at hsc; exact hsc.mono_band (by omega) (by omega)
          set EFin := Function.update A pE (.sym .copyMark)
          have hE2eq : Function.update E1 pV (.tok .relTok false) =
              tapePatch EFin (pV + 1) (List.replicate args.length (.sym .uMark)) := by
            funext i; dsimp only [E1, mkArg, mkV, EFin]
            by_cases h1 : i = pV
            · subst h1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega),
                Function.update_of_ne (by omega)]
              have heq : pV = wSepPos + 1 + ((posV + 1 + vocabRelOff τ Rval : ℕ) : ℤ) := by
                simp [pV, lo]; omega
              rw [heq, hH.htoks _ (by omega), hgetVocab _ hvo_lt, (encodeVocab_get_rel τ hRlt).1]
            · rw [Function.update_of_ne h1]
              by_cases h2 : i = pE
              · subst h2; rw [Function.update_self,
                  tapePatch_apply_of_ge _ _ _ (by simp; omega), Function.update_self]
              · rw [Function.update_of_ne h2]
                by_cases hlt' : i < pV + 1
                · rw [tapePatch_apply_of_lt _ _ _ hlt', tapePatch_apply_of_lt _ _ _ hlt',
                    Function.update_of_ne h1, Function.update_of_ne h2]
                · by_cases hlta : i < pV + 1 + (args.length : ℤ)
                  · set u := (i - (pV + 1)).toNat
                    have hu : i = pV + 1 + (u : ℤ) := by omega
                    rw [hu, tapePatch_apply_of_mem _ _ _ (by simp; omega),
                      tapePatch_apply_of_mem _ _ _ (by simp; omega)]
                  · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                      tapePatch_apply_of_ge _ _ _ (by simp; omega),
                      Function.update_of_ne h1, Function.update_of_ne h2]
          have he3 : (SymProg.write (.tok .relTok false) .left).Runs E1 pV
              (tapePatch EFin (pV + 1) (List.replicate args.length (.sym .uMark))) (pV + 1)
              lo hi 1 := by
            have hw := SymProg.runs_write (.tok .relTok false) .left E1 pV
            simp only [KTMShift.delta_left, hE2eq] at hw; exact hw.mono_band (by omega) (by omega)
          have hUnmark : ∀ (r : ℕ) (hr : r ≤ args.length),
              (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).Runs
                (tapePatch EFin (pV + 1 + ((args.length - r : ℕ) : ℤ))
                  (List.replicate r (.sym .uMark)))
                (pV + 1 + ((args.length - r : ℕ) : ℤ)) EFin (pV + 1 + (args.length : ℤ))
                lo hi (2 * r + 1) := by
            intro r
            induction r with
            | zero =>
              intro _
              simp only [Nat.sub_zero, List.replicate_zero, tapePatch_nil, mul_zero, zero_add]
              exact (SymProg.runs_loop_stop (symEq (.sym .uMark)) _ EFin
                (pV + 1 + (args.length : ℤ))
                (by dsimp only [EFin]; rw [Function.update_of_ne (by omega)]
                    set idx := (pV + 1 + (args.length : ℤ) - (wSepPos + 1)).toNat
                    have hidx : pV + 1 + (args.length : ℤ) = wSepPos + 1 + (idx : ℤ) := by
                      simp [pV, lo]; omega
                    rw [hidx, hH.htoks idx (by rw [vocabRelOff_succ τ hRlt] at hvo1_le; omega)]
                    simp)).mono_band (by omega) (by omega)
            | succ r ih =>
              intro hr
              set done := args.length - (r + 1)
              have hdone1 : args.length - r = done + 1 := by omega
              set Ucur :=
                tapePatch EFin (pV + 1 + (done : ℤ)) (List.replicate (r + 1) (.sym .uMark))
              have hUpd : Function.update Ucur (pV + 1 + (done : ℤ)) (.tok .uOne false) =
                  tapePatch EFin (pV + 1 + ((done + 1 : ℕ) : ℤ))
                    (List.replicate r (.sym .uMark)) := by
                funext i; dsimp only [Ucur]
                by_cases h1 : i = pV + 1 + (done : ℤ)
                · subst h1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega)]
                  dsimp only [EFin]; rw [Function.update_of_ne (by omega)]
                  have heq : pV + 1 + (done : ℤ) =
                      wSepPos + 1 +
                        ((posV + 1 + (vocabRelOff τ Rval + 1 + done) : ℕ) : ℤ) := by
                    simp [pV, lo]; omega
                  have hltK : vocabRelOff τ Rval + 1 + done < (encodeVocab τ).length := by
                    rw [vocabRelOff_succ τ hRlt] at hvo1_le; omega
                  rw [heq, hH.htoks _ (by omega), hgetVocab _ hltK,
                    (encodeVocab_get_rel τ hRlt).2 done (by omega)]
                · rw [Function.update_of_ne h1]
                  by_cases hlt' : i < pV + 1 + (done : ℤ)
                  · rw [tapePatch_apply_of_lt _ _ _ hlt', tapePatch_apply_of_lt _ _ _ (by omega)]
                  · by_cases hltR : i < pV + 1 + ((done + 1 : ℕ) : ℤ) + (r : ℤ)
                    · set k := (i - (pV + 1 + ((done + 1 : ℕ) : ℤ))).toNat
                      have hk : i = pV + 1 + ((done + 1 : ℕ) : ℤ) + (k : ℤ) := by omega
                      have hk' : i = pV + 1 + (done : ℤ) + ((k + 1 : ℕ) : ℤ) := by omega
                      have hm1 := tapePatch_apply_of_mem EFin (pV + 1 + (done : ℤ))
                        (List.replicate (r + 1) (.sym .uMark)) (k := k + 1) (by simp; omega)
                      have hm2 := tapePatch_apply_of_mem EFin (pV + 1 + ((done + 1 : ℕ) : ℤ))
                        (List.replicate r (.sym .uMark)) (k := k) (by simp; omega)
                      rw [← hk'] at hm1; rw [← hk] at hm2; rw [hm1, hm2]; simp
                    · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                        tapePatch_apply_of_ge _ _ _ (by simp; omega)]
              have hw := SymProg.runs_write (.tok .uOne false) .left Ucur (pV + 1 + (done : ℤ))
              simp only [KTMShift.delta_left, hUpd] at hw
              have heq1 : pV + 1 + (done : ℤ) + 1 = pV + 1 + ((done + 1 : ℕ) : ℤ) := by omega
              rw [heq1] at hw
              have hRest := ih (by omega); rw [hdone1] at hRest
              have hcellM : Ucur (pV + 1 + (done : ℤ)) = .sym .uMark := by
                dsimp only [Ucur]
                simpa using tapePatch_apply_of_mem EFin (pV + 1 + (done : ℤ))
                  (List.replicate (r + 1) (.sym .uMark)) (k := 0) (by simp)
              have hcomb := SymProg.runs_loop_step (symEq (.sym .uMark)) _
                (by rw [hcellM]; simp)
                (hw.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)) hRest
              have ht : 1 + (2 * r + 1) + 1 = 2 * (r + 1) + 1 := by omega
              rw [ht] at hcomb; exact hcomb.mono_band (by omega) (by omega)
          have he4 := hUnmark args.length (le_refl _)
          simp only [Nat.sub_self, Nat.cast_zero, add_zero] at he4
          by_cases hArEq : args.length = ar
          · have hcellNotU : EFin (pV + 1 + (args.length : ℤ)) ≠ .tok .uOne false := by
              dsimp only [EFin]; rw [Function.update_of_ne (by omega), hArEq]; exact hAfterAr
            set dRE := (pE - (pV + 1 + (args.length : ℤ))).toNat
            have hdRE : pV + 1 + (args.length : ℤ) + (dRE : ℤ) = pE := by omega
            have he5a : (SymProg.scanR (symEq (.sym .copyMark))).Runs EFin
                (pV + 1 + (args.length : ℤ)) EFin pE lo hi (dRE + 1) := by
              have hsc := SymProg.runs_scanR (symEq (.sym .copyMark)) EFin
                (pV + 1 + (args.length : ℤ)) dRE
                (fun k hk => by
                  dsimp only [EFin]; rw [Function.update_of_ne (by omega)]
                  set idx := (pV + 1 + (args.length : ℤ) + (k : ℤ) - (wSepPos + 1)).toNat
                  have hidx : pV + 1 + (args.length : ℤ) + (k : ℤ) =
                      wSepPos + 1 + (idx : ℤ) := by simp [pV, lo]; omega
                  rw [hidx, hH.htoks idx (by omega)]; simp)
                (by rw [hdRE]; dsimp only [EFin]; rw [Function.update_self]; simp)
              rw [hdRE] at hsc; exact hsc.mono_band (by omega) (by omega)
            have hRestE : Function.update EFin pE (.tok .tEnd false) = A := by
              funext i; dsimp only [EFin]
              by_cases h1 : i = pE
              · subst h1; rw [Function.update_self]; dsimp only [pE]
                rw [hH.htoks pEnd hpEndLt, hgetEnd]
              · rw [Function.update_of_ne h1, Function.update_of_ne h1]
            have he5b : (SymProg.write (.tok .tEnd false) .left).Runs EFin pE A (pE + 1)
                lo hi 1 := by
              have hw := SymProg.runs_write (.tok .tEnd false) .left EFin pE
              simp only [KTMShift.delta_left, hRestE] at hw
              exact hw.mono_band (by omega) (by omega)
            have hI5 := SymProg.runs_ite_false (symEq (.tok .uOne false))
              (SymProg.write (.sym .flagErr) .stay) _ (symEq_of_ne hcellNotU) (he5a.seq he5b)
            have hI4 := SymProg.runs_ite_true (symEq (.tok .tEnd false)) _
              (SymProg.write (.sym .flagErr) .stay) (by rw [hcellEnd]; simp)
              (he1.seq (he2.seq (he3.seq (he4.seq (hI5.mono_band (by omega) (by omega))))))
            have hI3 := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
              (symEq_of_ne hcellNotErr)
              (hI4.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega))
            let vs : Fin (τ.arity R) → ℕ := fun i => args[(i.cast hArEq.symm).val]'(by omega)
            have hvtEq : encodeVarTuple vs = seg ++ [.tEnd] := by
              dsimp only [vs]
              rw [← encodeVarTuple_cast hArEq.symm (fun i : Fin args.length => args[i.val])]
              exact encodeVarTuple_of_list args
            refine ⟨A, pE + 1, _, hWrapL2 (hI3.mono_band (by omega) (by omega)),
              Or.inl ⟨R, vs, rem2, ?_, ?_, rfl, ?_⟩⟩
            · rw [hdropPos, hremREq, hrem'Eq, hvtEq]; simp [R, List.append_assoc]
            · have hvtLen : (encodeVarTuple vs).length = seg.length + 1 := by rw [hvtEq]; simp
              rw [show 1 + R.val + (encodeVarTuple vs).length = Rval + seg.length + 2 by
                simp [R, hvtLen]; omega]
              have hdLE_le : dLE ≤ D := by omega
              have hdRE_le : dRE ≤ D := by omega
              have hargs_le : args.length ≤ D := by
                rw [hArEq]; rw [vocabRelOff_succ τ hRlt] at hvo1_le; omega
              have hexp : (Rval + seg.length + 2 + 1) * (4 * D + 20) =
                  (Rval + 1) * (3 * D + 10) + (Rval + 1) * D + 10 * (Rval + 1) +
                  ((seg.length + 1) * (3 * D + 14) + (seg.length + 1) * D +
                    6 * (seg.length + 1)) + (4 * D + 20) := by ring
              have h1 : 2 * D ≤ (Rval + 1) * D + (seg.length + 1) * D := by
                have := Nat.mul_le_mul_right D (show 1 ≤ Rval + 1 by omega)
                have := Nat.mul_le_mul_right D (show 1 ≤ seg.length + 1 by omega); omega
              omega
            · have hvtLen : (encodeVarTuple vs).length = seg.length + 1 := by rw [hvtEq]; simp
              simp [pE, pEnd, R, hvtLen]; omega
          · have hltAr : args.length < ar := by omega
            have hcellU : EFin (pV + 1 + (args.length : ℤ)) = .tok .uOne false := by
              dsimp only [EFin]; rw [Function.update_of_ne (by omega)]
              have hltK : vocabRelOff τ Rval + 1 + args.length < (encodeVocab τ).length := by
                rw [vocabRelOff_succ τ hRlt] at hvo1_le; omega
              rw [show pV + 1 + (args.length : ℤ) = wSepPos + 1 +
                  ((posV + 1 + (vocabRelOff τ Rval + 1 + args.length) : ℕ) : ℤ) by
                    simp [pV, lo]; omega,
                hH.htoks _ (by omega), hgetVocab _ hltK,
                (encodeVocab_get_rel τ hRlt).2 args.length hltAr]
            set EErr := Function.update EFin (pV + 1 + (args.length : ℤ)) (.sym .flagErr)
            have hf1 := SymProg.runs_write (.sym .flagErr) .stay EFin (pV + 1 + (args.length : ℤ))
            simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hf1
            have hI5 := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
              ((SymProg.scanR (symEq (.sym .copyMark))).seq <|
                SymProg.write (.tok .tEnd false) .left) (by rw [hcellU]; simp) hf1
            have hI4 := SymProg.runs_ite_true (symEq (.tok .tEnd false)) _
              (SymProg.write (.sym .flagErr) .stay) (by rw [hcellEnd]; simp)
              (he1.seq (he2.seq (he3.seq (he4.seq (hI5.mono_band (by omega) (by omega))))))
            have hI3 := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
              (symEq_of_ne hcellNotErr)
              (hI4.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega))
            refine ⟨EErr, pV + 1 + (args.length : ℤ), _,
              hWrapL2 (hI3.mono_band (by omega) (by omega)),
              Or.inr ⟨?_, by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
            · have hdLE_le : dLE ≤ D := by omega
              have hargs_le : args.length ≤ D := by
                rw [vocabRelOff_succ τ hRlt] at hvo1_le; omega
              have hmul : (Rval + seg.length + 3) * (4 * D + 20) ≤
                  (toks.length - pos + 2) * (4 * D + 20) := Nat.mul_le_mul_right _ (by omega)
              have hexp : (Rval + seg.length + 3) * (4 * D + 20) =
                  (Rval + 1) * (3 * D + 10) + (Rval + 1) * D + 10 * (Rval + 1) +
                  ((seg.length + 1) * (3 * D + 14) + (seg.length + 1) * D +
                    6 * (seg.length + 1)) + (4 * D + 20) := by ring
              have h1 : 2 * D ≤ (Rval + 1) * D + (seg.length + 1) * D := by
                have := Nat.mul_le_mul_right D (show 1 ≤ Rval + 1 by omega)
                have := Nat.mul_le_mul_right D (show 1 ≤ seg.length + 1 by omega); omega
              omega
            · rintro ⟨R', vs', rem'', heq⟩
              rw [hdropPos, hremREq, hrem'Eq] at heq
              simp only [List.cons_append, List.cons.injEq, List.append_assoc] at heq
              obtain ⟨d₂, r₂, hd₂, ht₂⟩ := encodeVarTuple_head vs'
              have hhd1 : ∃ d₁ r₁, d₁ ≠ .uOne ∧
                  seg ++ .tEnd :: rem2 = d₁ :: r₁ := by
                cases args with
                | nil => exact ⟨.tEnd, rem2, by decide, by simp [seg]⟩
                | cons a as =>
                  exact ⟨.tSep, encodeUnary a ++
                    (as.map fun x => HdrTok.tSep :: encodeUnary x).flatten ++ .tEnd :: rem2,
                    by decide, by simp [seg, List.append_assoc]⟩
              obtain ⟨d₁, r₁, hd₁, ht₁⟩ := hhd1
              have heq2 := heq.2
              rw [ht₁, ht₂, List.cons_append] at heq2
              obtain ⟨hRvalEq, hdeq, hrest⟩ := encodeUnary_delim_inj hd₁ hd₂ heq2
              have hReq : R' = R := Fin.ext hRvalEq.symm
              subst hReq
              have hsegEq : seg ++ .tEnd :: rem2 = encodeVarTuple vs' ++ rem'' := by
                rw [ht₁, ht₂, List.cons_append, hdeq, hrest]
              have hvt' : encodeVarTuple vs' =
                  (((List.finRange ar).map vs').map fun x =>
                    HdrTok.tSep :: encodeUnary x).flatten ++ [.tEnd] := by
                simp [encodeVarTuple_eq, List.map_map, Function.comp_def, ar]
              rw [hvt', List.append_assoc, List.singleton_append] at hsegEq
              obtain ⟨hlEq, _, _⟩ := varTuple_list_inj
                ⟨by decide, fun _ => by decide⟩ ⟨by decide, by decide⟩ hsegEq
              have hlen : args.length = ar := by
                have := congrArg List.length hlEq; simpa using this
              exact hArEq hlen
        · have hcellNotEnd :
              mkArg A τ lo Rval args.length (wSepPos + 1 + (pEnd : ℤ)) ≠ .tok .tEnd false := by
            dsimp only [mkArg, mkV]
            rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
              Function.update_of_ne (by simp [lo]; omega)]
            cases hrem' : rem' with
            | nil =>
              have heq : wSepPos + 1 + (pEnd : ℤ) = hi := by
                simp [hi, hrem'] at hlenEnd ⊢; omega
              rw [heq, hH.hhdrEnd]; simp
            | cons td rd =>
              have hpEndLt : pEnd < toks.length := by simp [hrem'] at hlenEnd; omega
              have hgetd : toks[pEnd]'hpEndLt = td := by
                have hd := List.drop_eq_getElem_cons hpEndLt
                rw [hdropEnd, hrem'] at hd; exact (List.cons.inj hd).1.symm
              rw [hH.htoks pEnd hpEndLt, hgetd]
              intro hc; exact hEndOk ⟨rd, by rw [hrem', (MCAlpha.tok.inj hc).1]⟩
          have hw := SymProg.runs_write (.sym .flagErr) .stay
            (mkArg A τ lo Rval args.length) (wSepPos + 1 + (pEnd : ℤ))
          simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
          have hI4 := SymProg.runs_ite_false (symEq (.tok .tEnd false)) relCheckEndBody _
            (symEq_of_ne hcellNotEnd) hw
          have hI3 := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
            (symEq_of_ne hcellNotErr)
            (hI4.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega))
          refine ⟨Function.update (mkArg A τ lo Rval args.length) _ (.sym .flagErr),
            wSepPos + 1 + (pEnd : ℤ), _, hWrapL2 (hI3.mono_band (by omega) (by omega)),
            Or.inr ⟨?_, by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
          · have hmul := Nat.mul_le_mul_right (4 * D + 20)
              (show Rval + seg.length + 3 ≤ toks.length - pos + 2 by omega)
            have hexp : (Rval + seg.length + 3) * (4 * D + 20) =
                (Rval + 1) * (3 * D + 10) + (Rval + 1) * D + 10 * (Rval + 1) +
                ((seg.length + 1) * (3 * D + 14) + (seg.length + 1) * D +
                  6 * (seg.length + 1)) + (4 * D + 20) := by ring
            omega
          · rintro ⟨R', vs', rem'', heq⟩
            rw [hdropPos, hremREq] at heq
            simp only [List.cons_append, List.cons.injEq, List.append_assoc] at heq
            obtain ⟨d₂, r₂, hd₂, ht₂⟩ := encodeVarTuple_head vs'
            have heq2 := heq.2
            cases hrem' : rem' with
            | nil =>
              rw [hrem', List.append_nil] at heq2
              cases args with
              | nil =>
                simp only [seg, List.map_nil, List.flatten_nil, List.append_nil] at heq2
                rw [ht₂, List.cons_append] at heq2
                have hmem : d₂ ∈ encodeUnary Rval := by rw [heq2]; simp
                rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; exact hd₂ hmem.2
              | cons a as =>
                have hsegCons : seg = .tSep :: (encodeUnary a ++
                    (as.map fun x => HdrTok.tSep :: encodeUnary x).flatten) := by simp [seg]
                rw [hsegCons, ht₂, List.cons_append] at heq2
                obtain ⟨hRvalEq, hdeq, hrest⟩ := encodeUnary_delim_inj (by decide) hd₂ heq2
                have hReq : R' = R := Fin.ext hRvalEq.symm
                subst hReq
                have hsegEq : seg = encodeVarTuple vs' ++ rem'' := by
                  rw [hsegCons, ht₂, List.cons_append, ← hdeq, hrest]
                have hmem : HdrTok.tEnd ∈ seg := by rw [hsegEq]; simp [encodeVarTuple_eq]
                simp only [seg, List.mem_flatten, List.mem_map] at hmem
                rcases hmem with ⟨_, ⟨x, _, rfl⟩, hmem'⟩
                rcases List.mem_cons.mp hmem' with hc | hu
                · cases hc
                · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu; cases hu.2
            | cons td rd =>
              rw [hrem'] at heq2
              have hhd1 : ∃ d₁ r₁, d₁ ≠ .uOne ∧ seg ++ td :: rd = d₁ :: r₁ := by
                cases args with
                | nil =>
                  have htdU : td ≠ .uOne := fun hc =>
                    hneR .uOne rd (by rw [hremREq, hrem', hc]; simp [seg]) rfl
                  exact ⟨td, rd, htdU, by simp [seg]⟩
                | cons a as =>
                  exact ⟨.tSep, encodeUnary a ++
                    (as.map fun x => HdrTok.tSep :: encodeUnary x).flatten ++ td :: rd,
                    by decide, by simp [seg, List.append_assoc]⟩
              obtain ⟨d₁, r₁, hd₁, ht₁⟩ := hhd1
              rw [ht₁, ht₂, List.cons_append] at heq2
              obtain ⟨hRvalEq, hdeq, hrest⟩ := encodeUnary_delim_inj hd₁ hd₂ heq2
              have hReq : R' = R := Fin.ext hRvalEq.symm
              subst hReq
              have hsegEq : seg ++ td :: rd = encodeVarTuple vs' ++ rem'' := by
                rw [ht₁, ht₂, List.cons_append, hdeq, hrest]
              have hvt' : encodeVarTuple vs' =
                  (((List.finRange ar).map vs').map fun x =>
                    HdrTok.tSep :: encodeUnary x).flatten ++ [.tEnd] := by
                simp [encodeVarTuple_eq, List.map_map, Function.comp_def, ar]
              rw [hvt', List.append_assoc, List.singleton_append] at hsegEq
              obtain ⟨_, htdEq, _⟩ := varTuple_list_inj
                ⟨fun hc => hnoS rd (by rw [hrem', hc]),
                  fun hne hc => hnoU hne rd (by rw [hrem', hc])⟩
                ⟨by decide, by decide⟩ hsegEq
              exact hEndOk ⟨rd, by rw [hrem', htdEq]⟩
      · have htL2' : tL2 ≤ (remR.length + 1) * (3 * D + 14) := htL2
        have hI3 := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop relCheckEnd
          (by rw [herrE2]; simp) (SymProg.runs_nop AL2 hL2)
        refine ⟨AL2, hL2, _, hWrapL2 (hI3.mono_band (by omega) (by omega)),
          Or.inr ⟨?_, hloE2, hhiE2, herrE2, ?_⟩⟩
        · have hmul := Nat.mul_le_mul_right (4 * D + 20)
            (show Rval + remR.length + 3 ≤ toks.length - pos + 2 by omega)
          have hexp : (Rval + remR.length + 3) * (4 * D + 20) =
              (Rval + 1) * (3 * D + 10) + (Rval + 1) * D + 10 * (Rval + 1) +
              ((remR.length + 1) * (3 * D + 14) + (remR.length + 1) * D +
                6 * (remR.length + 1)) + (4 * D + 20) := by ring
          omega
        · rintro ⟨R', vs', rem'', heq⟩
          rw [hdropPos] at heq
          simp only [List.cons_append, List.cons.injEq, List.append_assoc] at heq
          obtain ⟨d₂, r₂, hd₂, ht₂⟩ := encodeVarTuple_head vs'
          have heq2 := heq.2
          cases hrr : remR with
          | nil =>
            rw [hrr, List.append_nil, ht₂, List.cons_append] at heq2
            have hmem : d₂ ∈ encodeUnary Rval := by rw [heq2]; simp
            rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; exact hd₂ hmem.2
          | cons dr rr =>
            rw [hrr, ht₂, List.cons_append] at heq2
            obtain ⟨hRvalEq, hdeq, hrest⟩ := encodeUnary_delim_inj (hneR dr rr hrr) hd₂ heq2
            have hReq : R' = R := Fin.ext hRvalEq.symm
            subst hReq
            exact hnoV2 ⟨vs', rem'', by rw [hrr, ht₂, List.cons_append, hdeq, hrest]⟩
    · have hI2 := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop relPostL1
        (by rw [herrE]; simp) (SymProg.runs_nop AL1 hL1)
      have hI1 := SymProg.runs_ite_true (symEq (.tok .relTok false)) _
        (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp)
        (hst1.seq (hst2.seq (hst3.seq (hst4.seq (hrunL1.seq
          (hI2.mono_band (by omega) (by omega)))))))
      refine ⟨AL1, hL1, _, hs1.seq (hs2.seq (hI1.mono_band (by omega) (by omega))),
        Or.inr ⟨?_, hloE, hhiE, herrE, ?_⟩⟩
      · have hdV_le : dV ≤ D := by omega
        have hdR0_le : dR0 ≤ D := by omega
        have ht1' : tL1 ≤ (Rval + 1) * (3 * D + 10) :=
          htL1.trans (Nat.mul_le_mul_right _ (by have := Nat.min_le_left Rval τ.numRels; omega))
        have hmul := Nat.mul_le_mul_right (4 * D + 20)
          (show Rval + 2 ≤ toks.length - pos + 2 by omega)
        have hexp : (Rval + 2) * (4 * D + 20) =
            (Rval + 1) * (3 * D + 10) + (Rval + 1) * D + 10 * (Rval + 1) + (4 * D + 20) := by ring
        omega
      · rintro ⟨R', vs', rem'', heq⟩
        rw [hdropPos] at heq
        simp only [List.cons_append, List.cons.injEq, List.append_assoc] at heq
        obtain ⟨d₂, r₂, hd₂, ht₂⟩ := encodeVarTuple_head vs'
        have heq2 := heq.2
        cases hrr : remR with
        | nil =>
          rw [hrr, List.append_nil, ht₂, List.cons_append] at heq2
          have hmem : d₂ ∈ encodeUnary Rval := by rw [heq2]; simp
          rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; exact hd₂ hmem.2
        | cons dr rr =>
          rw [hrr, ht₂, List.cons_append] at heq2
          obtain ⟨hRvalEq, _, _⟩ := encodeUnary_delim_inj (hneR dr rr hrr) hd₂ heq2
          exact absurd R'.isLt (by omega)

end Papers.arxiv_2502_12939
