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

public import Papers.arxiv_2502_12939.ModelCheckingFormVal
import Mathlib.Tactic.Linarith

/-!
# Formula-Validation Step Primitives (`popPending`, `finishStep`, `formStep`)

Defines the cursor-and-pending-counter tape invariant `formTape` and proves single-step
specifications for all four Polish-notation AST step handlers (`stepEqAtom`, `stepRelAtom`,
`stepQuant`, `stepBinOp`) used by `validateForm` in `ModelCheckingHdrFull`.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Formula Token Helpers -/

theorem encodeFormula_ne_nil {τ : RelVocab} {O : Set RelOp} (φ : FOFormula τ O) :
    encodeFormula φ ≠ [] := by
  cases φ <;> simp

theorem encodeVarTuple_prefix_inj {k : ℕ} {vs₁ vs₂ : Fin k → ℕ}
    {r₁ r₂ : List HdrTok}
    (h : encodeVarTuple vs₁ ++ r₁ = encodeVarTuple vs₂ ++ r₂) :
    vs₁ = vs₂ ∧ r₁ = r₂ := by
  induction k with
  | zero =>
    simp only [encodeVarTuple_eq, List.finRange_zero, List.map_nil, List.flatten_nil,
      List.nil_append, List.singleton_append, List.cons.injEq] at h
    exact ⟨funext fun i => Fin.elim0 i, h.2⟩
  | succ k ih =>
    simp only [encodeVarTuple_eq, List.finRange_succ, List.map_cons, List.flatten_cons,
      List.append_assoc, List.cons_append, List.cons.injEq] at h
    have hhd (vs : Fin k → ℕ) (r : List HdrTok) :
        ∃ d t, d ≠ .uOne ∧
          ((List.finRange k).map fun i => HdrTok.tSep :: encodeUnary (vs i)).flatten ++
            HdrTok.tEnd :: r = d :: t := by
      cases k with
      | zero => exact ⟨.tEnd, r, by decide, by simp⟩
      | succ k' =>
        exact ⟨.tSep, encodeUnary (vs 0) ++
          ((List.finRange k').map fun i => HdrTok.tSep :: encodeUnary (vs i.succ)).flatten ++
          HdrTok.tEnd :: r, by decide,
          by simp [List.finRange_succ, List.map_map, Function.comp_def, List.append_assoc]⟩
    have h2 := h.2
    simp only [List.map_map, Function.comp_def, List.nil_append] at h2
    obtain ⟨d₁, t₁, hd₁, ht₁⟩ := hhd (fun i => vs₁ i.succ) r₁
    obtain ⟨d₂, t₂, hd₂, ht₂⟩ := hhd (fun i => vs₂ i.succ) r₂
    rw [ht₁, ht₂] at h2
    obtain ⟨h0, hdeq, hrest⟩ := encodeUnary_delim_inj hd₁ hd₂ h2
    have htail : encodeVarTuple (fun i => vs₁ i.succ) ++ r₁ =
        encodeVarTuple (fun i => vs₂ i.succ) ++ r₂ := by
      simp only [encodeVarTuple_eq, List.append_assoc, List.singleton_append]
      rw [ht₁, ht₂, hdeq, hrest]
    obtain ⟨hvs, hr⟩ := ih htail
    refine ⟨funext fun i => Fin.cases h0 (fun j => congrFun hvs j) i, hr⟩

theorem no_vocabStart_extend {toks pref rem : List HdrTok} {posV pos posNext : ℕ}
    (hposNext : posNext ≤ toks.length) (hlen : posNext = pos + pref.length)
    (hnoV : ∀ k : ℕ, posV < k → (hk : k < pos) → toks[k]'(by omega) ≠ .vocabStart)
    (hdp : toks.drop pos = pref ++ rem) (hpref : ∀ t ∈ pref, t ≠ .vocabStart) :
    ∀ k : ℕ, posV < k → (hk : k < posNext) → toks[k]'(by omega) ≠ .vocabStart := by
  intro k hk1 hk2
  by_cases hlt : k < pos
  · exact hnoV k hk1 hlt
  · have hmem : toks[k]'(by omega) ∈ pref := by
      have hd : (toks.drop pos)[k - pos]'(by simp; omega) = toks[pos + (k - pos)]'(by omega) :=
        List.getElem_drop
      have hget2 : (pref ++ rem)[k - pos]'(by simp; omega) = pref[k - pos]'(by omega) :=
        List.getElem_append_left (by omega)
      have hEq : toks[k]'(by omega) = pref[k - pos]'(by omega) :=
        (Eq.trans (by congr 1; omega) hd.symm).trans (Eq.trans (by congr 1) hget2)
      rw [hEq]; exact List.getElem_mem _
    exact hpref _ hmem

theorem encodeVarTuple_no_vocabStart {k : ℕ} (vs : Fin k → ℕ) :
    ∀ t ∈ encodeVarTuple vs, t ≠ .vocabStart := by
  intro t ht
  simp only [encodeVarTuple_eq, List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange,
    true_and, List.mem_singleton] at ht
  rcases ht with ⟨_, ⟨i, rfl⟩, ht'⟩ | rfl
  · rcases List.mem_cons.mp ht' with rfl | hu
    · decide
    · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu; rw [hu.2]; decide
  · decide

/-! ### Part 2: Tape Invariant and Step Programs -/

/-- Marked cursor symbol at index `pos` in `toks` (`pos = toks.length` marks `.hdrEndCur`). -/
@[expose]
def curAlpha (toks : List HdrTok) (pos : ℕ) : MCAlpha :=
  if h : pos < toks.length then .tok (toks[pos]'h) true else .sym .hdrEndCur

theorem curAlpha_of_lt {toks : List HdrTok} {pos : ℕ} (h : pos < toks.length) :
    curAlpha toks pos = .tok (toks[pos]'h) true := by
  simp [curAlpha, h]

theorem curAlpha_of_ge {toks : List HdrTok} {pos : ℕ} (h : toks.length ≤ pos) :
    curAlpha toks pos = .sym .hdrEndCur := by
  simp [curAlpha, Nat.not_lt.mpr h]

theorem curAlpha_eq (toks : List HdrTok) (pos : ℕ) :
    curAlpha toks pos =
      if h : pos < toks.length then .tok (toks[pos]'h) true else .sym .hdrEndCur := rfl

/-- Tape invariant for `validateForm`: agrees with `HdrTape A toks wSepPos` on
`[wSepPos .. hdrEnd]` except the active cursor at `pos` is marked (`isCur`), and carries the unary
pending-formula counter `qStart, uOne^k, qEnd` immediately right of `hdrEnd`. -/
@[expose]
def formTape (A : ℤ → MCAlpha) (toks : List HdrTok) (wSepPos : ℤ)
    (pos k : ℕ) : ℤ → MCAlpha :=
  tapePatch (Function.update A (wSepPos + 1 + (pos : ℤ)) (curAlpha toks pos))
    (wSepPos + (toks.length : ℤ) + 2)
    ([.sym .qStart] ++ List.replicate k (.tok .uOne false) ++ [.sym .qEnd])

theorem formTape_eq (A : ℤ → MCAlpha) (toks : List HdrTok) (wSepPos : ℤ) (pos k : ℕ) :
    formTape A toks wSepPos pos k =
      tapePatch (Function.update A (wSepPos + 1 + (pos : ℤ)) (curAlpha toks pos))
        (wSepPos + (toks.length : ℤ) + 2)
        ([.sym .qStart] ++ List.replicate k (.tok .uOne false) ++ [.sym .qEnd]) := rfl

/-- Unmarked tape carrying `HdrTape A toks wSepPos` plus `qStart, uOne^k, qEnd` right of `hdrEnd`.
-/
@[expose]
def formTapeUnmarked (A : ℤ → MCAlpha) (toks : List HdrTok) (wSepPos : ℤ) (k : ℕ) :
    ℤ → MCAlpha :=
  tapePatch A (wSepPos + (toks.length : ℤ) + 2)
    ([.sym .qStart] ++ List.replicate k (.tok .uOne false) ++ [.sym .qEnd])

/-- Decrement the unary pending-subformula counter at the end of the scratch zone. -/
def popPending : SymProg MCAlpha :=
  (SymProg.write (.sym .qEnd) .left).seq <|
  (SymProg.write MCAlpha.blank .right).seq <|
  SymProg.scanL isCur

/-- Mark the new cursor position and push `δ` new pending subformulas onto the counter. -/
def finishStep (δ : ℕ) : SymProg MCAlpha :=
  setCur.seq <|
  (SymProg.scanR (symEq (.sym .qEnd))).seq <|
  match δ with
  | 0 => SymProg.move .right
  | 1 => (SymProg.write (.tok .uOne false) .left).seq (SymProg.write (.sym .qEnd) .right)
  | _ => (SymProg.write (.tok .uOne false) .left).seq <|
         (SymProg.write (.tok .uOne false) .left).seq <|
         SymProg.write (.sym .qEnd) .right

/-- Validate an equality/inequality variable atom and advance past its delimiter. -/
def stepEqAtom : SymProg MCAlpha :=
  clearCur.seq <|
  (SymProg.move .left).seq <|
  (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
  SymProg.ite (symEq (.tok .tSep false))
    ((SymProg.move .left).seq <|
     (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
     SymProg.ite (symEq (.tok .tEnd false))
       ((SymProg.move .left).seq (finishStep 0))
       (SymProg.write (.sym .flagErr) .stay))
    (SymProg.write (.sym .flagErr) .stay)

/-- Validate a relational atom (checking arity against the vocabulary) and finish the step. -/
def stepRelAtom : SymProg MCAlpha :=
  validateRelAtom.seq <|
  SymProg.ite (symEq (.sym .flagErr)) SymProg.nop (finishStep 0)

/-- Validate a quantifier prefix and push 1 pending subformula. -/
def stepQuant : SymProg MCAlpha :=
  clearCur.seq <|
  (SymProg.move .left).seq <|
  (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
  SymProg.ite (symEq (.tok .tBody false))
    ((SymProg.move .left).seq (finishStep 1))
    (SymProg.write (.sym .flagErr) .stay)

/-- Validate a binary connective or comparison operator and push 2 pending subformulas. -/
def stepBinOp : SymProg MCAlpha :=
  clearCur.seq <| (SymProg.move .left).seq (finishStep 2)

/-- Dispatch a single formula-validation step by the current cursor token. -/
@[expose]
def formBranch (allowOp : RelOp → Bool) : MCAlpha → SymProg MCAlpha
  | .tok .tEqVar true | .tok .tNeqVar true => stepEqAtom
  | .tok .tRelPos true | .tok .tRelNeg true => stepRelAtom
  | .tok .tExists true | .tok .tForall true => stepQuant
  | .tok .tAnd true | .tok .tOr true => stepBinOp
  | .tok .tCmpEq true =>
    if allowOp .eq then stepBinOp else SymProg.write (.sym .flagErr) .stay
  | .tok .tCmpNeq true =>
    if allowOp .neq then stepBinOp else SymProg.write (.sym .flagErr) .stay
  | .tok .tCmpLe true =>
    if allowOp .le then stepBinOp else SymProg.write (.sym .flagErr) .stay
  | .tok .tCmpNle true =>
    if allowOp .nle then stepBinOp else SymProg.write (.sym .flagErr) .stay
  | _ => SymProg.write (.sym .flagErr) .stay

@[simp] theorem formBranch_tEqVar (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tEqVar true) = stepEqAtom := rfl
@[simp] theorem formBranch_tNeqVar (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tNeqVar true) = stepEqAtom := rfl
@[simp] theorem formBranch_tRelPos (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tRelPos true) = stepRelAtom := rfl
@[simp] theorem formBranch_tRelNeg (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tRelNeg true) = stepRelAtom := rfl
@[simp] theorem formBranch_tExists (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tExists true) = stepQuant := rfl
@[simp] theorem formBranch_tForall (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tForall true) = stepQuant := rfl
@[simp] theorem formBranch_tAnd (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tAnd true) = stepBinOp := rfl
@[simp] theorem formBranch_tOr (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tOr true) = stepBinOp := rfl
@[simp] theorem formBranch_tCmpEq (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tCmpEq true) =
      if allowOp .eq then stepBinOp else SymProg.write (.sym .flagErr) .stay := rfl
@[simp] theorem formBranch_tCmpNeq (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tCmpNeq true) =
      if allowOp .neq then stepBinOp else SymProg.write (.sym .flagErr) .stay := rfl
@[simp] theorem formBranch_tCmpLe (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tCmpLe true) =
      if allowOp .le then stepBinOp else SymProg.write (.sym .flagErr) .stay := rfl
@[simp] theorem formBranch_tCmpNle (allowOp : RelOp → Bool) :
    formBranch allowOp (.tok .tCmpNle true) =
      if allowOp .nle then stepBinOp else SymProg.write (.sym .flagErr) .stay := rfl

theorem formBranch_eq (allowOp : RelOp → Bool) (g : MCAlpha) :
    formBranch allowOp g =
      match g with
      | .tok .tEqVar true | .tok .tNeqVar true => stepEqAtom
      | .tok .tRelPos true | .tok .tRelNeg true => stepRelAtom
      | .tok .tExists true | .tok .tForall true => stepQuant
      | .tok .tAnd true | .tok .tOr true => stepBinOp
      | .tok .tCmpEq true =>
        if allowOp .eq then stepBinOp else SymProg.write (.sym .flagErr) .stay
      | .tok .tCmpNeq true =>
        if allowOp .neq then stepBinOp else SymProg.write (.sym .flagErr) .stay
      | .tok .tCmpLe true =>
        if allowOp .le then stepBinOp else SymProg.write (.sym .flagErr) .stay
      | .tok .tCmpNle true =>
        if allowOp .nle then stepBinOp else SymProg.write (.sym .flagErr) .stay
      | _ => SymProg.write (.sym .flagErr) .stay := rfl

/-- Execute one pop-and-dispatch step of the prefix-formula validator. -/
@[expose]
def formStep (allowOp : RelOp → Bool) : SymProg MCAlpha :=
  popPending.seq (SymProg.switch id (formBranch allowOp))

/-- Main validation loop repeating `formStep` while pending subformulas remain. -/
@[expose]
def formLoop (allowOp : RelOp → Bool) : SymProg MCAlpha :=
  SymProg.loop (symEq (.tok .uOne false)) (formStep allowOp)

theorem formLoop_eq (allowOp : RelOp → Bool) :
    formLoop allowOp = SymProg.loop (symEq (.tok .uOne false)) (formStep allowOp) := rfl

/-! ### Part 3: Core Lemmas (`runs_popPending`, `runs_finishStep`) -/

private theorem curAlpha_isCur (toks : List HdrTok) (pos : ℕ) :
    isCur (curAlpha toks pos) = true := by
  unfold curAlpha; split_ifs <;> rfl

private theorem curAlpha_ne_qEnd (toks : List HdrTok) (pos : ℕ) :
    curAlpha toks pos ≠ .sym .qEnd := by
  unfold curAlpha; split_ifs <;> simp

private theorem formTape_unmark {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    (hH : HdrTape A toks wSepPos) {pos k' : ℕ} (hplt : pos < toks.length) {t : HdrTok}
    (hget : toks[pos]'hplt = t) :
    Function.update (formTape A toks wSepPos pos k') (wSepPos + 1 + (pos : ℤ)) (.tok t false) =
      formTapeUnmarked A toks wSepPos k' := by
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set pCur := wSepPos + 1 + (pos : ℤ)
  funext i; dsimp only [formTape, formTapeUnmarked]
  rw [show wSepPos + (toks.length : ℤ) + 2 = hdrEndPos + 1 by simp [hdrEndPos]; omega]
  by_cases h1 : i = pCur
  · subst h1; rw [Function.update_self,
      tapePatch_apply_of_lt _ _ _ (by simp [pCur, hdrEndPos]; omega)]
    dsimp only [pCur]; rw [hH.htoks pos hplt, hget]
  · rw [Function.update_of_ne h1]
    by_cases hlt : i < hdrEndPos + 1
    · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
        Function.update_of_ne h1]
    · set l1 : List MCAlpha :=
        [.sym .qStart] ++ List.replicate k' (.tok .uOne false) ++ [.sym .qEnd]
      by_cases hltR : i < hdrEndPos + 1 + (l1.length : ℤ)
      · set u := (i - (hdrEndPos + 1)).toNat
        have hu : i = hdrEndPos + 1 + (u : ℤ) := by omega
        rw [hu, tapePatch_apply_of_mem _ _ _ (by omega),
          tapePatch_apply_of_mem _ _ _ (by omega)]
      · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
          Function.update_of_ne h1]

private theorem runs_scanUnary_unmarked {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    (hH : HdrTape A toks wSepPos) (k' q : ℕ) (hq : q ≤ toks.length) :
    let u := (splitUnary (toks.drop q)).1
    let rem := (splitUnary (toks.drop q)).2
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).Runs
      (formTapeUnmarked A toks wSepPos k') (wSepPos + 1 + (q : ℤ))
      (formTapeUnmarked A toks wSepPos k') (wSepPos + 1 + ((q + u : ℕ) : ℤ))
      wSepPos hi (u + 1) ∧
    toks.drop q = encodeUnary u ++ rem ∧ toks.drop (q + u) = rem ∧
    q + u ≤ toks.length ∧ (∀ t r, rem = t :: r → t ≠ .uOne) := by
  dsimp only
  set hi := wSepPos + 2 * (toks.length : ℤ) + 4
  set Apre := formTapeUnmarked A toks wSepPos k'
  obtain ⟨hsc, hsp, hdp, hpu, hne⟩ := runs_scanUnary hH q hq
  have htr := hsc.congr_tape (A' := Apre) fun i hi1 hi2 => by
    dsimp only [Apre, formTapeUnmarked]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
  have hEqT : (fun i => if wSepPos + 1 + (q : ℤ) ≤ i ∧
      i ≤ wSepPos + 1 + ((q + (splitUnary (toks.drop q)).1 : ℕ) : ℤ) then A i else Apre i) =
      Apre := by
    funext i; split_ifs with hi'
    · dsimp only [Apre, formTapeUnmarked]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
    · rfl
  rw [hEqT] at htr
  exact ⟨htr.mono_band (by omega) (by omega), hsp, hdp, hpu, hne⟩

private theorem pendingList_getElem (n u : ℕ)
    (hu : u < ([MCAlpha.sym .qStart] ++
      List.replicate n (MCAlpha.tok .uOne false) ++ [MCAlpha.sym .qEnd]).length) :
    ([MCAlpha.sym .qStart] ++
      List.replicate n (MCAlpha.tok .uOne false) ++ [MCAlpha.sym .qEnd])[u]'hu =
      if u = 0 then .sym .qStart else if u ≤ n then .tok .uOne false else .sym .qEnd := by
  cases u with
  | zero => simp
  | succ u' =>
    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
      Nat.add_one_ne_zero, ↓reduceIte]
    by_cases hlt : u' < n
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
      simp [show u' + 1 ≤ n by omega]
    · have huEq : u' = n := by simp at hu; omega
      subst huEq
      rw [List.getElem_append_right (by simp)]
      simp

theorem runs_popPending {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    (hH : HdrTape A toks wSepPos) {pos k' : ℕ} (hpos : pos ≤ toks.length)
    (hk' : k' ≤ toks.length) :
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    popPending.Runs (formTape A toks wSepPos pos (k' + 1)) (hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ))
      (formTape A toks wSepPos pos k') (wSepPos + 1 + (pos : ℤ))
      wSepPos hi ((toks.length - pos + k' + 2) + 3) := by
  dsimp only
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set hi := wSepPos + 2 * (toks.length : ℤ) + 4
  set T0 := formTape A toks wSepPos pos (k' + 1)
  set p1 := hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ)
  set T1 := Function.update T0 p1 (.sym .qEnd)
  have h1 : (SymProg.write (.sym .qEnd) .left).Runs T0 p1 T1 (p1 + 1) wSepPos hi 1 := by
    have hw := SymProg.runs_write (.sym .qEnd) .left T0 p1
    simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
  have hT2eq : Function.update T1 (p1 + 1) MCAlpha.blank = formTape A toks wSepPos pos k' := by
    funext i
    set base := Function.update A (wSepPos + 1 + (pos : ℤ)) (curAlpha toks pos)
    set l0 : List MCAlpha :=
      [.sym .qStart] ++ List.replicate (k' + 1) (.tok .uOne false) ++ [.sym .qEnd]
    set l1 : List MCAlpha :=
      [.sym .qStart] ++ List.replicate k' (.tok .uOne false) ++ [.sym .qEnd]
    have hl0 : l0.length = k' + 3 := by simp [l0]
    have hl1 : l1.length = k' + 2 := by simp [l1]
    have hT0eq : T0 = tapePatch base (hdrEndPos + 1) l0 := by
      simp [T0, formTape, base, l0, hdrEndPos]; ring_nf
    have hTfeq : formTape A toks wSepPos pos k' = tapePatch base (hdrEndPos + 1) l1 := by
      simp [formTape, base, l1, hdrEndPos]; ring_nf
    rw [hTfeq]; dsimp only [T1]; rw [hT0eq]
    by_cases he2 : i = p1 + 1
    · subst he2; rw [Function.update_self, tapePatch_apply_of_ge _ _ _ (by simp [hl1, p1]; omega)]
      dsimp only [base]; rw [Function.update_of_ne (by simp [p1, hdrEndPos]; omega)]
      exact (hH.hbl _ (by simp [p1, hdrEndPos]; omega)).symm
    · rw [Function.update_of_ne he2]
      by_cases he1 : i = p1
      · subst he1; rw [Function.update_self]
        have hm := tapePatch_apply_of_mem base (hdrEndPos + 1) l1 (k := k' + 1) (by simp [hl1])
        have hp1' : hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ) = p1 := rfl
        rw [hp1'] at hm; rw [hm]; simp [l1, List.getElem_append_right]
      · rw [Function.update_of_ne he1]
        by_cases hlt : i < hdrEndPos + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hlt1 : i < p1
          · set u := (i - (hdrEndPos + 1)).toNat
            have hu : i = hdrEndPos + 1 + (u : ℤ) := by omega
            rw [hu, tapePatch_apply_of_mem _ _ _ (by simp [hl0]; omega),
              tapePatch_apply_of_mem _ _ _ (by simp [hl1]; omega)]
            simp only [l0, l1, pendingList_getElem]
            have hule : u ≤ k' := by simp [p1] at hlt1; omega
            split_ifs <;> first | rfl | omega
          · rw [tapePatch_apply_of_ge _ _ _ (by simp [hl0, p1] at *; omega),
              tapePatch_apply_of_ge _ _ _ (by simp [hl1, p1] at *; omega)]
  have h2 : (SymProg.write MCAlpha.blank .right).Runs T1 (p1 + 1)
      (formTape A toks wSepPos pos k') p1 wSepPos hi 1 := by
    have hw := SymProg.runs_write MCAlpha.blank .right T1 (p1 + 1)
    simp only [KTMShift.delta_right, hT2eq, show p1 + 1 + -1 = p1 by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  set d := toks.length - pos + k' + 2
  have hd : p1 - (d : ℤ) = wSepPos + 1 + (pos : ℤ) := by simp [p1, hdrEndPos, d]; omega
  have h3 : (SymProg.scanL isCur).Runs (formTape A toks wSepPos pos k') p1
      (formTape A toks wSepPos pos k') (wSepPos + 1 + (pos : ℤ)) wSepPos hi (d + 1) := by
    have hsc := SymProg.runs_scanL isCur (formTape A toks wSepPos pos k') p1 d
      (fun j hj => by
        set i := p1 - (j : ℤ)
        set base := Function.update A (wSepPos + 1 + (pos : ℤ)) (curAlpha toks pos)
        set l1 : List MCAlpha :=
          [.sym .qStart] ++ List.replicate k' (.tok .uOne false) ++ [.sym .qEnd]
        have hl1 : l1.length = k' + 2 := by simp [l1]
        have hTfeq : formTape A toks wSepPos pos k' = tapePatch base (hdrEndPos + 1) l1 := by
          simp [formTape, base, l1, hdrEndPos]; ring_nf
        rw [hTfeq]
        by_cases hlt : i < hdrEndPos + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [base]
          rw [Function.update_of_ne (by simp [i, p1, hdrEndPos, d] at *; omega)]
          by_cases heqE : i = hdrEndPos
          · rw [heqE, hH.hhdrEnd]; rfl
          · set q := (i - (wSepPos + 1)).toNat
            rw [show i = wSepPos + 1 + (q : ℤ) by simp [hdrEndPos] at *; omega,
              hH.htoks q (by simp [hdrEndPos] at *; omega)]; rfl
        · set u := (i - (hdrEndPos + 1)).toNat
          have hu : i = hdrEndPos + 1 + (u : ℤ) := by omega
          rw [hu, tapePatch_apply_of_mem _ _ _ (by simp [hl1, p1, i] at *; omega)]
          simp only [l1, pendingList_getElem]
          split_ifs <;> rfl)
      (by rw [hd]; dsimp only [formTape]
          rw [tapePatch_apply_of_lt _ _ _ (by omega), Function.update_self]
          exact curAlpha_isCur toks pos)
    rw [hd] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hcomb := h1.seq (h2.seq h3)
  have ht : 1 + (1 + (d + 1)) = d + 3 := by omega
  simpa [popPending, d, ht] using hcomb

theorem runs_finishStep {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    (hH : HdrTape A toks wSepPos) {posNext k' δ : ℕ} (hδ : δ ≤ 2)
    (hpos : posNext ≤ toks.length) (hk' : k' + δ ≤ toks.length + 1) :
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    (finishStep δ).Runs (formTapeUnmarked A toks wSepPos k') (wSepPos + 1 + (posNext : ℤ))
      (formTape A toks wSepPos posNext (k' + δ)) (hdrEndPos + 1 + ((k' + δ : ℕ) : ℤ))
      wSepPos hi (2 + (toks.length - posNext + k' + 2 + 1) + (δ + 1)) := by
  dsimp only
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set hi := wSepPos + 2 * (toks.length : ℤ) + 4
  set l1 : List MCAlpha :=
    [.sym .qStart] ++ List.replicate k' (.tok .uOne false) ++ [.sym .qEnd]
  have hl1 : l1.length = k' + 2 := by simp [l1]
  set Apre := formTapeUnmarked A toks wSepPos k'
  have hFormEq : Function.update Apre (wSepPos + 1 + (posNext : ℤ)) (curAlpha toks posNext) =
      formTape A toks wSepPos posNext k' := by
    have hApre : Apre = tapePatch A (hdrEndPos + 1) l1 := by
      simp [Apre, formTapeUnmarked, l1, hdrEndPos]; ring_nf
    have hFT : formTape A toks wSepPos posNext k' =
        tapePatch (Function.update A (wSepPos + 1 + (posNext : ℤ)) (curAlpha toks posNext))
          (hdrEndPos + 1) l1 := by
      simp [formTape, l1, hdrEndPos]; ring_nf
    funext i; rw [hApre, hFT]
    by_cases h1 : i = wSepPos + 1 + (posNext : ℤ)
    · subst h1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by simp [hdrEndPos]; omega),
        Function.update_self]
    · rw [Function.update_of_ne h1]
      by_cases hlt : i < hdrEndPos + 1
      · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
          Function.update_of_ne h1]
      · by_cases hltR : i < hdrEndPos + 1 + (l1.length : ℤ)
        · set u := (i - (hdrEndPos + 1)).toNat
          have hu : i = hdrEndPos + 1 + (u : ℤ) := by omega
          rw [hu, tapePatch_apply_of_mem _ _ _ (by omega),
            tapePatch_apply_of_mem _ _ _ (by omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
            Function.update_of_ne h1]
  have h1 : setCur.Runs Apre (wSepPos + 1 + (posNext : ℤ))
      (formTape A toks wSepPos posNext k') (wSepPos + 1 + (posNext : ℤ)) wSepPos hi 2 := by
    by_cases hlt : posNext < toks.length
    · have hc : Apre (wSepPos + 1 + (posNext : ℤ)) = .tok (toks[posNext]'hlt) false := by
        dsimp only [Apre, formTapeUnmarked]
        rw [tapePatch_apply_of_lt _ _ _ (by omega), hH.htoks posNext hlt]
      have hs := runs_setCur_tok Apre (wSepPos + 1 + (posNext : ℤ)) (toks[posNext]'hlt) hc
      have hca : curAlpha toks posNext = .tok (toks[posNext]'hlt) true := by simp [curAlpha, hlt]
      rw [← hca, hFormEq] at hs; exact hs.mono_band (by omega) (by omega)
    · have hEq : posNext = toks.length := by omega
      have hc : Apre (wSepPos + 1 + (posNext : ℤ)) = .sym .hdrEnd := by
        dsimp only [Apre, formTapeUnmarked]
        rw [tapePatch_apply_of_lt _ _ _ (by omega),
          show wSepPos + 1 + (posNext : ℤ) = hdrEndPos by simp [hdrEndPos, hEq]; omega]
        exact hH.hhdrEnd
      have hs := runs_setCur_hdrEnd Apre (wSepPos + 1 + (posNext : ℤ)) hc
      have hca : curAlpha toks posNext = .sym .hdrEndCur := by simp [curAlpha, hlt]
      rw [← hca, hFormEq] at hs; exact hs.mono_band (by omega) (by omega)
  set d := toks.length - posNext + k' + 2
  set pQ := hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ)
  have hd : wSepPos + 1 + (posNext : ℤ) + (d : ℤ) = pQ := by simp [pQ, hdrEndPos, d]; omega
  have h2 : (SymProg.scanR (symEq (.sym .qEnd))).Runs (formTape A toks wSepPos posNext k')
      (wSepPos + 1 + (posNext : ℤ)) (formTape A toks wSepPos posNext k') pQ wSepPos hi (d + 1) := by
    have hsc := SymProg.runs_scanR (symEq (.sym .qEnd)) (formTape A toks wSepPos posNext k')
      (wSepPos + 1 + (posNext : ℤ)) d
      (fun j hj => by
        set i := wSepPos + 1 + (posNext : ℤ) + (j : ℤ)
        set base := Function.update A (wSepPos + 1 + (posNext : ℤ)) (curAlpha toks posNext)
        have hTfeq : formTape A toks wSepPos posNext k' = tapePatch base (hdrEndPos + 1) l1 := by
          simp [formTape, base, l1, hdrEndPos]; ring_nf
        rw [hTfeq]
        by_cases hlt : i < hdrEndPos + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt]; dsimp only [base]
          by_cases h0 : j = 0
          · subst h0; simp only [i, Nat.cast_zero, add_zero, Function.update_self]
            exact symEq_of_ne (curAlpha_ne_qEnd toks posNext)
          · rw [Function.update_of_ne (by simp [i]; omega)]
            by_cases heqE : i = hdrEndPos
            · rw [heqE, hH.hhdrEnd]; simp
            · set q := (i - (wSepPos + 1)).toNat
              rw [show i = wSepPos + 1 + (q : ℤ) by simp [i, hdrEndPos] at *; omega,
                hH.htoks q (by simp [i, hdrEndPos] at *; omega)]; simp
        · set u := (i - (hdrEndPos + 1)).toNat
          have hu : i = hdrEndPos + 1 + (u : ℤ) := by omega
          rw [hu, tapePatch_apply_of_mem _ _ _ (by simp [hl1, i, d, hdrEndPos] at *; omega)]
          have hule : u ≤ k' := by simp [i, d, hdrEndPos] at *; omega
          simp only [l1, pendingList_getElem, hule, ↓reduceIte]
          split_ifs <;> simp)
      (by rw [hd]; dsimp only [formTape]
          rw [show wSepPos + (toks.length : ℤ) + 2 = hdrEndPos + 1 by simp [hdrEndPos]; omega]
          have hm := tapePatch_apply_of_mem
            (Function.update A (wSepPos + 1 + (posNext : ℤ)) (curAlpha toks posNext))
            (hdrEndPos + 1) l1 (k := k' + 1) (by simp [hl1])
          have hpQ' : hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ) = pQ := rfl
          rw [hpQ'] at hm; rw [hm]; simp [l1, List.getElem_append_right])
    rw [hd] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hBump : ∀ (r : ℕ),
      Function.update
        (Function.update (formTape A toks wSepPos posNext r)
          (hdrEndPos + 1 + ((r + 1 : ℕ) : ℤ)) (.tok .uOne false))
        (hdrEndPos + 1 + ((r + 1 : ℕ) : ℤ) + 1) (.sym .qEnd) =
      formTape A toks wSepPos posNext (r + 1) := by
    intro r; funext i
    set base := Function.update A (wSepPos + 1 + (posNext : ℤ)) (curAlpha toks posNext)
    set lr : List MCAlpha := [.sym .qStart] ++ List.replicate r (.tok .uOne false) ++ [.sym .qEnd]
    set lr1 : List MCAlpha :=
      [.sym .qStart] ++ List.replicate (r + 1) (.tok .uOne false) ++ [.sym .qEnd]
    have hlr : lr.length = r + 2 := by simp [lr]
    have hlr1 : lr1.length = r + 3 := by simp [lr1]
    have hEq0 : formTape A toks wSepPos posNext r = tapePatch base (hdrEndPos + 1) lr := by
      simp [formTape, base, lr, hdrEndPos]; ring_nf
    have hEq1 : formTape A toks wSepPos posNext (r + 1) = tapePatch base (hdrEndPos + 1) lr1 := by
      simp [formTape, base, lr1, hdrEndPos]; ring_nf
    rw [hEq0, hEq1]
    by_cases h2' : i = hdrEndPos + 1 + ((r + 1 : ℕ) : ℤ) + 1
    · subst h2'; rw [Function.update_self]
      have hm := tapePatch_apply_of_mem base (hdrEndPos + 1) lr1 (k := r + 2) (by simp [hlr1])
      rw [show hdrEndPos + 1 + ((r + 1 : ℕ) : ℤ) + 1 = hdrEndPos + 1 + ((r + 2 : ℕ) : ℤ) by omega,
        hm]; simp [lr1, List.getElem_append_right]
    · rw [Function.update_of_ne h2']
      by_cases h1' : i = hdrEndPos + 1 + ((r + 1 : ℕ) : ℤ)
      · subst h1'; rw [Function.update_self]
        have hm := tapePatch_apply_of_mem base (hdrEndPos + 1) lr1 (k := r + 1) (by simp [hlr1])
        rw [hm]
        simp only [lr1, List.append_assoc, List.singleton_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp)]; simp
      · rw [Function.update_of_ne h1']
        by_cases hlt : i < hdrEndPos + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hltR : i < hdrEndPos + 1 + ((r + 1 : ℕ) : ℤ)
          · set u := (i - (hdrEndPos + 1)).toNat
            have hu : i = hdrEndPos + 1 + (u : ℤ) := by omega
            rw [hu, tapePatch_apply_of_mem _ _ _ (by simp [hlr]; omega),
              tapePatch_apply_of_mem _ _ _ (by simp [hlr1]; omega)]
            simp only [lr, lr1, pendingList_getElem]
            have hule : u ≤ r := by omega
            split_ifs <;> first | rfl | omega
          · rw [tapePatch_apply_of_ge _ _ _ (by simp [hlr]; omega),
              tapePatch_apply_of_ge _ _ _ (by simp [hlr1]; omega)]
  match δ with
  | 0 =>
    have h3 : (SymProg.move .right).Runs (formTape A toks wSepPos posNext k') pQ
        (formTape A toks wSepPos posNext k') (hdrEndPos + 1 + (k' : ℤ)) wSepPos hi 1 := by
      have hm := SymProg.runs_move .right (formTape A toks wSepPos posNext k') pQ
      simp only [KTMShift.delta_right,
        show pQ + -1 = hdrEndPos + 1 + (k' : ℤ) by simp [pQ]; omega] at hm
      exact hm.mono_band (by omega) (by omega)
    have hcomb := h1.seq (h2.seq h3)
    rw [show 2 + (d + 1 + 1) = 2 + (d + 1) + (0 + 1) by omega] at hcomb
    exact hcomb
  | 1 =>
    set T1 := Function.update (formTape A toks wSepPos posNext k') pQ (.tok .uOne false)
    have h3a : (SymProg.write (.tok .uOne false) .left).Runs (formTape A toks wSepPos posNext k')
        pQ T1 (pQ + 1) wSepPos hi 1 := by
      have hw := SymProg.runs_write (.tok .uOne false) .left
        (formTape A toks wSepPos posNext k') pQ
      simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
    have h3b : (SymProg.write (.sym .qEnd) .right).Runs T1 (pQ + 1)
        (formTape A toks wSepPos posNext (k' + 1)) pQ wSepPos hi 1 := by
      have hw := SymProg.runs_write (.sym .qEnd) .right T1 (pQ + 1)
      simp only [KTMShift.delta_right, T1, pQ, hBump k',
        show hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ) + 1 + -1 =
          hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ) by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    have hcomb := h1.seq (h2.seq (h3a.seq h3b))
    rw [show 2 + (d + 1 + (1 + 1)) = 2 + (d + 1) + (1 + 1) by omega] at hcomb
    exact hcomb
  | 2 =>
    set T1 := Function.update (formTape A toks wSepPos posNext k') pQ (.tok .uOne false)
    have h3a : (SymProg.write (.tok .uOne false) .left).Runs (formTape A toks wSepPos posNext k')
        pQ T1 (pQ + 1) wSepPos hi 1 := by
      have hw := SymProg.runs_write (.tok .uOne false) .left
        (formTape A toks wSepPos posNext k') pQ
      simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
    set T2 := Function.update T1 (pQ + 1) (.tok .uOne false)
    have h3b : (SymProg.write (.tok .uOne false) .left).Runs T1 (pQ + 1) T2 (pQ + 2)
        wSepPos hi 1 := by
      have hw := SymProg.runs_write (.tok .uOne false) .left T1 (pQ + 1)
      simp only [KTMShift.delta_left, show pQ + 1 + 1 = pQ + 2 by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    have hT3eq : Function.update T2 (pQ + 2) (.sym .qEnd) =
        formTape A toks wSepPos posNext (k' + 2) := by
      have hstep1 : Function.update T1 (pQ + 1) (.sym .qEnd) =
          formTape A toks wSepPos posNext (k' + 1) := hBump k'
      have hstep2 := hBump (k' + 1)
      have hpQ1 : hdrEndPos + 1 + ((k' + 1 + 1 : ℕ) : ℤ) = pQ + 1 := by simp [pQ]; omega
      have hT2eq' : T2 = Function.update (formTape A toks wSepPos posNext (k' + 1))
          (hdrEndPos + 1 + ((k' + 1 + 1 : ℕ) : ℤ)) (.tok .uOne false) := by
        rw [hpQ1, ← hstep1, Function.update_idem]
      rw [hT2eq',
        show pQ + 2 = hdrEndPos + 1 + ((k' + 1 + 1 : ℕ) : ℤ) + 1 by simp [pQ]; omega, hstep2]
    have h3c : (SymProg.write (.sym .qEnd) .right).Runs T2 (pQ + 2)
        (formTape A toks wSepPos posNext (k' + 2)) (pQ + 1) wSepPos hi 1 := by
      have hw := SymProg.runs_write (.sym .qEnd) .right T2 (pQ + 2)
      simp only [KTMShift.delta_right, hT3eq, show pQ + 2 + -1 = pQ + 1 by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    have hcomb := h1.seq (h2.seq (h3a.seq (h3b.seq h3c)))
    rw [show pQ + 1 = hdrEndPos + 1 + ((k' + 2 : ℕ) : ℤ) by simp [pQ]; omega,
      show 2 + (d + 1 + (1 + (1 + 1))) = 2 + (d + 1) + (2 + 1) by omega] at hcomb
    exact hcomb

/-! ### Part 4: Individual Formula-Step Specifications -/

private theorem runs_clearCur_moveLeft_step {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    (hH : HdrTape A toks wSepPos) {pos k' : ℕ} {tok : HdrTok}
    (hplt : pos < toks.length) (hget : toks[pos]'hplt = tok) :
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    let Tpop := formTape A toks wSepPos pos k'
    let pCur := wSepPos + 1 + (pos : ℤ)
    let Apre := formTapeUnmarked A toks wSepPos k'
    clearCur.Runs Tpop pCur Apre pCur wSepPos hi 2 ∧
    (SymProg.move .left).Runs Apre pCur Apre
      (wSepPos + 1 + ((pos + 1 : ℕ) : ℤ)) wSepPos hi 1 := by
  dsimp only
  set hi := wSepPos + 2 * (toks.length : ℤ) + 4
  set Tpop := formTape A toks wSepPos pos k'
  set pCur := wSepPos + 1 + (pos : ℤ)
  set Apre := formTapeUnmarked A toks wSepPos k'
  refine ⟨?_, ?_⟩
  · have hc := runs_clearCur_tok Tpop pCur tok (by
      dsimp only [Tpop, formTape, pCur]
      rw [tapePatch_apply_of_lt _ _ _ (by omega), Function.update_self]
      simp [curAlpha, hplt, hget])
    rw [formTape_unmark hH hplt hget] at hc; exact hc.mono_band (by omega) (by omega)
  · have hm := SymProg.runs_move .left Apre pCur
    simp only [KTMShift.delta_left,
      show pCur + 1 = wSepPos + 1 + ((pos + 1 : ℕ) : ℤ) by simp [pCur]; omega] at hm
    exact hm.mono_band (by omega) (by omega)

theorem runs_stepBinOp {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    (hH : HdrTape A toks wSepPos) {pos k' : ℕ} (hplt : pos < toks.length)
    (hk' : k' + 2 ≤ toks.length + 1) :
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    stepBinOp.Runs (formTape A toks wSepPos pos k') (wSepPos + 1 + (pos : ℤ))
      (formTape A toks wSepPos (pos + 1) (k' + 2)) (hdrEndPos + 1 + ((k' + 2 : ℕ) : ℤ))
      wSepPos hi (2 + (1 + (2 + (toks.length - (pos + 1) + k' + 2 + 1) + 3))) := by
  dsimp only
  obtain ⟨hc1, hc2⟩ := runs_clearCur_moveLeft_step hH (k' := k') hplt rfl
  have hc3 := runs_finishStep hH (posNext := pos + 1) (k' := k') (δ := 2) (le_refl 2)
    (by omega) hk'
  exact hc1.seq (hc2.seq hc3)

theorem runs_stepEqAtom {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    (hH : HdrTape A toks wSepPos) {pos k' : ℕ} {tok : HdrTok}
    (hplt : pos < toks.length) (hget : toks[pos]'hplt = tok) (hk' : k' ≤ toks.length) :
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    let D := toks.length + 1
    ∃ (A1 : ℤ → MCAlpha) (h1 : ℤ) (t1 : ℕ),
      stepEqAtom.Runs (formTape A toks wSepPos pos k') (wSepPos + 1 + (pos : ℤ))
        A1 h1 wSepPos hi t1 ∧
      ((∃ (x y posNext : ℕ),
          posNext = pos + 1 + x + 1 + y + 1 ∧ posNext ≤ toks.length ∧
          toks.drop pos = (tok :: encodeUnary x) ++ (.tSep :: encodeUnary y) ++
            .tEnd :: toks.drop posNext ∧
          t1 ≤ 4 * D + 20 ∧
          A1 = formTape A toks wSepPos posNext k' ∧ h1 = hdrEndPos + 1 + (k' : ℤ)) ∨
       (t1 ≤ 3 * D + 15 ∧ wSepPos ≤ h1 ∧ h1 ≤ hi ∧ A1 h1 = .sym .flagErr ∧
        ¬ ∃ (x y : ℕ) (rem : List HdrTok),
          toks.drop pos = (tok :: encodeUnary x) ++ (.tSep :: encodeUnary y) ++ .tEnd :: rem)) := by
  dsimp only
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set hi := wSepPos + 2 * (toks.length : ℤ) + 4
  set D := toks.length + 1
  set Tpop := formTape A toks wSepPos pos k'
  set pCur := wSepPos + 1 + (pos : ℤ)
  set Apre := formTapeUnmarked A toks wSepPos k'
  have hdropPos : toks.drop pos = tok :: toks.drop (pos + 1) := by
    rw [List.drop_eq_getElem_cons hplt, hget]
  obtain ⟨hc1, hc2⟩ := runs_clearCur_moveLeft_step hH (k' := k') hplt hget
  obtain ⟨hscX, hspX, hdropX, hpuX, hneX⟩ := runs_scanUnary_unmarked hH k' (pos + 1) (by omega)
  set x := (splitUnary (toks.drop (pos + 1))).1
  set remX := (splitUnary (toks.drop (pos + 1))).2
  by_cases hSepOk : ∃ rem1, remX = .tSep :: rem1
  · obtain ⟨rem1, hremXEq⟩ := hSepOk
    have hlt1 : pos + 1 + x < toks.length := by
      have hl := congrArg List.length hdropX; simp [hremXEq] at hl; omega
    have hget1 : toks[pos + 1 + x]'hlt1 = .tSep := by
      have hd := List.drop_eq_getElem_cons hlt1
      rw [hdropX, hremXEq] at hd; exact (List.cons.inj hd).1.symm
    have hcell1 : Apre (wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ)) = .tok .tSep false := by
      dsimp only [Apre, formTapeUnmarked]
      rw [tapePatch_apply_of_lt _ _ _ (by omega), hH.htoks _ hlt1, hget1]
    have hm1 : (SymProg.move .left).Runs Apre (wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ))
        Apre (wSepPos + 1 + ((pos + 1 + x + 1 : ℕ) : ℤ)) wSepPos hi 1 := by
      have hm := SymProg.runs_move .left Apre (wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ))
      simp only [KTMShift.delta_left,
        show wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ) + 1 =
          wSepPos + 1 + ((pos + 1 + x + 1 : ℕ) : ℤ) by omega] at hm
      exact hm.mono_band (by omega) (by omega)
    obtain ⟨hscY, hspY, hdropY, hpuY, hneY⟩ :=
      runs_scanUnary_unmarked hH k' (pos + 1 + x + 1) (by omega)
    set y := (splitUnary (toks.drop (pos + 1 + x + 1))).1
    set remY := (splitUnary (toks.drop (pos + 1 + x + 1))).2
    have hrem1Eq : toks.drop (pos + 1 + x + 1) = rem1 := by
      have h1 : (toks.drop (pos + 1 + x)).drop 1 = rem1 := by rw [hdropX, hremXEq]; rfl
      simpa [List.drop_drop, Nat.add_comm] using h1
    by_cases hEndOk : ∃ rem2, remY = .tEnd :: rem2
    · obtain ⟨rem2, hremYEq⟩ := hEndOk
      have hlt2 : pos + 1 + x + 1 + y < toks.length := by
        have hl := congrArg List.length hdropY; simp [hremYEq] at hl; omega
      have hget2 : toks[pos + 1 + x + 1 + y]'hlt2 = .tEnd := by
        have hd := List.drop_eq_getElem_cons hlt2
        rw [hdropY, hremYEq] at hd; exact (List.cons.inj hd).1.symm
      have hcell2 : Apre (wSepPos + 1 + ((pos + 1 + x + 1 + y : ℕ) : ℤ)) = .tok .tEnd false := by
        dsimp only [Apre, formTapeUnmarked]
        rw [tapePatch_apply_of_lt _ _ _ (by omega), hH.htoks _ hlt2, hget2]
      set posNext := pos + 1 + x + 1 + y + 1
      have hrem2Drop : toks.drop posNext = rem2 := by
        have h1 : (toks.drop (pos + 1 + x + 1 + y)).drop 1 = rem2 := by rw [hdropY, hremYEq]; rfl
        simpa [List.drop_drop, posNext, Nat.add_comm] using h1
      have hm2 : (SymProg.move .left).Runs Apre (wSepPos + 1 + ((pos + 1 + x + 1 + y : ℕ) : ℤ))
          Apre (wSepPos + 1 + (posNext : ℤ)) wSepPos hi 1 := by
        have hm := SymProg.runs_move .left Apre (wSepPos + 1 + ((pos + 1 + x + 1 + y : ℕ) : ℤ))
        simp only [KTMShift.delta_left,
          show wSepPos + 1 + ((pos + 1 + x + 1 + y : ℕ) : ℤ) + 1 =
            wSepPos + 1 + (posNext : ℤ) by simp [posNext]; omega] at hm
        exact hm.mono_band (by omega) (by omega)
      have hfin := runs_finishStep hH (posNext := posNext) (k' := k') (δ := 0)
        (by omega) (by omega) (by omega)
      have hI2 := SymProg.runs_ite_true (symEq (.tok .tEnd false)) _
        (SymProg.write (.sym .flagErr) .stay) (by rw [hcell2]; simp) (hm2.seq hfin)
      have hI1 := SymProg.runs_ite_true (symEq (.tok .tSep false)) _
        (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp)
        (hm1.seq (hscY.seq (hI2.mono_band (by omega) (by omega))))
      refine ⟨formTape A toks wSepPos posNext k', hdrEndPos + 1 + (k' : ℤ), _,
        hc1.seq (hc2.seq (hscX.seq (hI1.mono_band (by omega) (by omega)))),
        Or.inl ⟨x, y, posNext, rfl, by omega, ?_, by omega, rfl, rfl⟩⟩
      rw [hdropPos, hspX, hremXEq, ← hrem1Eq, hspY, hremYEq, ← hrem2Drop]
      simp [List.append_assoc]
    · have hcellNotEnd : Apre (wSepPos + 1 + ((pos + 1 + x + 1 + y : ℕ) : ℤ)) ≠
          .tok .tEnd false := by
        dsimp only [Apre, formTapeUnmarked]
        rw [tapePatch_apply_of_lt _ _ _ (by omega)]
        cases hry : remY with
        | nil =>
          have heq : wSepPos + 1 + ((pos + 1 + x + 1 + y : ℕ) : ℤ) = hdrEndPos := by
            have hl := congrArg List.length hdropY; simp [hry, hdrEndPos] at hl ⊢; omega
          rw [heq, hH.hhdrEnd]; simp
        | cons td rd =>
          have hlt2 : pos + 1 + x + 1 + y < toks.length := by
            have hl := congrArg List.length hdropY; simp [hry] at hl; omega
          have hget2 : toks[pos + 1 + x + 1 + y]'hlt2 = td := by
            have hd := List.drop_eq_getElem_cons hlt2
            rw [hdropY, hry] at hd; exact (List.cons.inj hd).1.symm
          rw [hH.htoks _ hlt2, hget2]
          intro hc; exact hEndOk ⟨rd, by rw [hry, (MCAlpha.tok.inj hc).1]⟩
      have hw := SymProg.runs_write (.sym .flagErr) .stay Apre
        (wSepPos + 1 + ((pos + 1 + x + 1 + y : ℕ) : ℤ))
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
      have hI2 := SymProg.runs_ite_false (symEq (.tok .tEnd false))
        ((SymProg.move .left).seq (finishStep 0)) _ (symEq_of_ne hcellNotEnd) hw
      have hI1 := SymProg.runs_ite_true (symEq (.tok .tSep false)) _
        (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp)
        (hm1.seq (hscY.seq (hI2.mono_band (by omega) (by omega))))
      refine ⟨Function.update Apre _ (.sym .flagErr),
        wSepPos + 1 + ((pos + 1 + x + 1 + y : ℕ) : ℤ), _,
        hc1.seq (hc2.seq (hscX.seq (hI1.mono_band (by omega) (by omega)))),
        Or.inr ⟨by omega, by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
      rintro ⟨x', y', rem', heq⟩
      rw [hdropPos, hspX, hremXEq, ← hrem1Eq, hspY] at heq
      simp only [List.append_assoc, List.cons_append, List.cons.injEq] at heq
      obtain ⟨_, _, h1⟩ := encodeUnary_delim_inj (by decide) (by decide) heq.2
      cases hry : remY with
      | nil =>
        rw [hry, List.append_nil] at h1
        have hmem : HdrTok.tEnd ∈ encodeUnary y := by rw [h1]; simp
        rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; cases hmem.2
      | cons td rd =>
        rw [hry] at h1
        obtain ⟨_, hdeq, _⟩ := encodeUnary_delim_inj (hneY td rd hry) (by decide) h1
        exact hEndOk ⟨rd, by rw [hry, hdeq]⟩
  · have hcellNotSep : Apre (wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ)) ≠ .tok .tSep false := by
      dsimp only [Apre, formTapeUnmarked]
      rw [tapePatch_apply_of_lt _ _ _ (by omega)]
      cases hrx : remX with
      | nil =>
        have heq : wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ) = hdrEndPos := by
          have hl := congrArg List.length hdropX; simp [hrx, hdrEndPos] at hl ⊢; omega
        rw [heq, hH.hhdrEnd]; simp
      | cons td rd =>
        have hlt1 : pos + 1 + x < toks.length := by
          have hl := congrArg List.length hdropX; simp [hrx] at hl; omega
        have hget1 : toks[pos + 1 + x]'hlt1 = td := by
          have hd := List.drop_eq_getElem_cons hlt1
          rw [hdropX, hrx] at hd; exact (List.cons.inj hd).1.symm
        rw [hH.htoks _ hlt1, hget1]
        intro hc; exact hSepOk ⟨rd, by rw [hrx, (MCAlpha.tok.inj hc).1]⟩
    have hw := SymProg.runs_write (.sym .flagErr) .stay Apre
      (wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ))
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hI1 := SymProg.runs_ite_false (symEq (.tok .tSep false))
      ((SymProg.move .left).seq <| (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
        SymProg.ite (symEq (.tok .tEnd false))
          ((SymProg.move .left).seq (finishStep 0))
          (SymProg.write (.sym .flagErr) .stay))
      _ (symEq_of_ne hcellNotSep) hw
    refine ⟨Function.update Apre _ (.sym .flagErr), wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ), _,
      hc1.seq (hc2.seq (hscX.seq (hI1.mono_band (by omega) (by omega)))),
      Or.inr ⟨by omega, by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
    rintro ⟨x', y', rem', heq⟩
    rw [hdropPos, hspX] at heq
    simp only [List.append_assoc, List.cons_append, List.cons.injEq] at heq
    cases hrx : remX with
    | nil =>
      rw [hrx, List.append_nil] at heq
      have hmem : HdrTok.tSep ∈ encodeUnary x := by rw [heq.2]; simp
      rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; cases hmem.2
    | cons td rd =>
      rw [hrx] at heq
      obtain ⟨_, hdeq, _⟩ := encodeUnary_delim_inj (hneX td rd hrx) (by decide) heq.2
      exact hSepOk ⟨rd, by rw [hrx, hdeq]⟩

theorem runs_stepRelAtom {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    {m posV pos k' : ℕ} {τ : RelVocab} {tok : HdrTok}
    (hH : HdrTape A toks wSepPos) (hposV : posV = 1 + m)
    (hpos_ge : posV + 1 + (encodeVocab τ).length + 1 < pos)
    (hplt : pos < toks.length) (hrelK : tok = .tRelPos ∨ tok = .tRelNeg)
    (hget : toks[pos]'hplt = tok) (hk' : k' ≤ toks.length)
    (hvocab : toks.drop posV = .vocabStart :: encodeVocab τ ++ .envStart ::
      toks.drop (posV + 1 + (encodeVocab τ).length + 1))
    (hnoV : ∀ j : ℕ, posV < j → (hj : j < pos) → toks[j]'(by omega) ≠ .vocabStart) :
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    let D := toks.length + 1
    ∃ (A1 : ℤ → MCAlpha) (h1 : ℤ) (t1 : ℕ),
      stepRelAtom.Runs (formTape A toks wSepPos pos k') (wSepPos + 1 + (pos : ℤ))
        A1 h1 wSepPos hi t1 ∧
      ((∃ (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) (rem : List HdrTok),
          toks.drop pos = (tok :: encodeUnary R.val) ++ encodeVarTuple vs ++ rem ∧
          let c := 1 + R.val + (encodeVarTuple vs).length
          pos + c ≤ toks.length ∧ toks.drop (pos + c) = rem ∧
          t1 ≤ (c + 1) * (4 * D + 20) + 2 * D + 15 ∧
          A1 = formTape A toks wSepPos (pos + c) k' ∧ h1 = hdrEndPos + 1 + (k' : ℤ)) ∨
       (t1 ≤ (toks.length - pos + 2) * (4 * D + 20) + 5 ∧
        wSepPos ≤ h1 ∧ h1 ≤ hi ∧ A1 h1 = .sym .flagErr ∧
        ¬ ∃ (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) (rem : List HdrTok),
          toks.drop pos = (tok :: encodeUnary R.val) ++ encodeVarTuple vs ++ rem)) := by
  dsimp only
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set hi := wSepPos + 2 * (toks.length : ℤ) + 4
  set D := toks.length + 1
  set Tpop := formTape A toks wSepPos pos k'
  set Apre := formTapeUnmarked A toks wSepPos k'
  have hcurT : curAlpha toks pos = .tok tok true := by simp [curAlpha, hplt, hget]
  obtain ⟨ARel, hRel, tRel, hrunRel, houtRel, hresRel⟩ :=
    runs_validateRelAtom hH hposV hpos_ge hplt hrelK hget hvocab hnoV
      (A' := Tpop) fun i hi1 hi2 => by
        dsimp only [Tpop, formTape]
        rw [tapePatch_apply_of_lt _ _ _ (by omega)]
        split_ifs with hip
        · subst hip; rw [Function.update_self]; exact hcurT
        · rw [Function.update_of_ne hip]
  rcases hresRel with ⟨R, vs, rem, hdpR, htRel, hagRel, rfl⟩ | ⟨htRel, hloE, hhiE, herrE, hnoR⟩
  · set c := 1 + R.val + (encodeVarTuple vs).length
    have hc_le : pos + c ≤ toks.length := by
      have hl := congrArg List.length hdpR; simp [encodeUnary_eq_replicate] at hl; simp [c]; omega
    have hARelEq : ARel = Apre := by
      funext i
      by_cases hband : wSepPos + 1 + (posV : ℤ) ≤ i ∧ i ≤ hdrEndPos
      · rw [hagRel i hband.1 hband.2]; dsimp only [Apre, formTapeUnmarked]
        rw [tapePatch_apply_of_lt _ _ _ (by simp [hdrEndPos] at hband ⊢; omega)]
      · rw [houtRel i (by omega)]; dsimp only [Tpop, formTape, Apre, formTapeUnmarked]
        rw [show wSepPos + (toks.length : ℤ) + 2 = hdrEndPos + 1 by simp [hdrEndPos]; omega]
        by_cases hlt : i < hdrEndPos + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
            Function.update_of_ne (by omega)]
        · set l1 : List MCAlpha :=
        [.sym .qStart] ++ List.replicate k' (.tok .uOne false) ++ [.sym .qEnd]
          by_cases hltR : i < hdrEndPos + 1 + (l1.length : ℤ)
          · set u := (i - (hdrEndPos + 1)).toNat
            have hu : i = hdrEndPos + 1 + (u : ℤ) := by omega
            rw [hu, tapePatch_apply_of_mem _ _ _ (by omega),
              tapePatch_apply_of_mem _ _ _ (by omega)]
          · rw [tapePatch_apply_of_ge _ _ _ (by omega),
              tapePatch_apply_of_ge _ _ _ (by omega), Function.update_of_ne (by omega)]
    rw [hARelEq] at hrunRel
    have hcellNotErr : Apre (wSepPos + 1 + ((pos + c : ℕ) : ℤ)) ≠ .sym .flagErr := by
      dsimp only [Apre, formTapeUnmarked]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]
      by_cases hlt' : pos + c < toks.length
      · rw [hH.htoks _ hlt']; simp
      · rw [show wSepPos + 1 + ((pos + c : ℕ) : ℤ) = hdrEndPos by simp [hdrEndPos]; omega,
          hH.hhdrEnd]; simp
    have hfin := runs_finishStep hH (posNext := pos + c) (k' := k') (δ := 0)
      (by omega) hc_le (by omega)
    have hI := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop (finishStep 0)
      (symEq_of_ne hcellNotErr) hfin
    have hremDrop : toks.drop (pos + c) = rem := by
      have hlenP : ((tok :: encodeUnary R.val) ++ encodeVarTuple vs).length = c := by
        simp [c, encodeUnary_eq_replicate]; omega
      have h1 : (toks.drop pos).drop c = rem := by
        rw [hdpR, List.drop_append, hlenP, Nat.sub_self, List.drop_zero,
          ← hlenP, List.drop_length, List.nil_append]
      simpa [List.drop_drop, Nat.add_comm] using h1
    have htRel' : tRel ≤ (1 + R.val + (encodeVarTuple vs).length + 1) * (4 * D + 20) := htRel
    refine ⟨formTape A toks wSepPos (pos + c) k', hdrEndPos + 1 + (k' : ℤ), _,
      (hrunRel.mono_band (lo' := wSepPos) (hi' := hi) (by omega) (by omega)).seq
        (hI.mono_band (by omega) (by omega)),
      Or.inl ⟨R, vs, rem, hdpR, hc_le, hremDrop, by omega, rfl, rfl⟩⟩
  · have htRel' : tRel ≤ (toks.length - pos + 2) * (4 * D + 20) := htRel
    have hI := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop (finishStep 0)
      (by rw [herrE]; simp) (SymProg.runs_nop ARel hRel)
    refine ⟨ARel, hRel, _,
      (hrunRel.mono_band (lo' := wSepPos) (hi' := hi) (by omega) (by omega)).seq
        (hI.mono_band (by omega) (by omega)),
      Or.inr ⟨by omega, by omega, by omega, herrE, hnoR⟩⟩

theorem runs_stepQuant {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    (hH : HdrTape A toks wSepPos) {pos k' : ℕ} {tok : HdrTok}
    (hplt : pos < toks.length) (hget : toks[pos]'hplt = tok) (hk' : k' ≤ toks.length) :
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    let D := toks.length + 1
    ∃ (A1 : ℤ → MCAlpha) (h1 : ℤ) (t1 : ℕ),
      stepQuant.Runs (formTape A toks wSepPos pos k') (wSepPos + 1 + (pos : ℤ))
        A1 h1 wSepPos hi t1 ∧
      ((∃ (x posNext : ℕ),
          posNext = pos + 1 + x + 1 ∧ posNext ≤ toks.length ∧
          toks.drop pos = (tok :: encodeUnary x) ++ .tBody :: toks.drop posNext ∧
          t1 ≤ 3 * D + 20 ∧
          A1 = formTape A toks wSepPos posNext (k' + 1) ∧
          h1 = hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ)) ∨
       (t1 ≤ 2 * D + 15 ∧ wSepPos ≤ h1 ∧ h1 ≤ hi ∧ A1 h1 = .sym .flagErr ∧
        ¬ ∃ (x : ℕ) (rem : List HdrTok),
          toks.drop pos = (tok :: encodeUnary x) ++ .tBody :: rem)) := by
  dsimp only
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set hi := wSepPos + 2 * (toks.length : ℤ) + 4
  set D := toks.length + 1
  set Tpop := formTape A toks wSepPos pos k'
  set pCur := wSepPos + 1 + (pos : ℤ)
  set Apre := formTapeUnmarked A toks wSepPos k'
  have hdropPos : toks.drop pos = tok :: toks.drop (pos + 1) := by
    rw [List.drop_eq_getElem_cons hplt, hget]
  obtain ⟨hc1, hc2⟩ := runs_clearCur_moveLeft_step hH (k' := k') hplt hget
  obtain ⟨hscX, hspX, hdropX, hpuX, hneX⟩ := runs_scanUnary_unmarked hH k' (pos + 1) (by omega)
  set x := (splitUnary (toks.drop (pos + 1))).1
  set remX := (splitUnary (toks.drop (pos + 1))).2
  by_cases hBodyOk : ∃ rem1, remX = .tBody :: rem1
  · obtain ⟨rem1, hremXEq⟩ := hBodyOk
    have hlt1 : pos + 1 + x < toks.length := by
      have hl := congrArg List.length hdropX; simp [hremXEq] at hl; omega
    have hget1 : toks[pos + 1 + x]'hlt1 = .tBody := by
      have hd := List.drop_eq_getElem_cons hlt1
      rw [hdropX, hremXEq] at hd; exact (List.cons.inj hd).1.symm
    have hcell1 : Apre (wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ)) = .tok .tBody false := by
      dsimp only [Apre, formTapeUnmarked]
      rw [tapePatch_apply_of_lt _ _ _ (by omega), hH.htoks _ hlt1, hget1]
    set posNext := pos + 1 + x + 1
    have hrem1Drop : toks.drop posNext = rem1 := by
      have h1 : (toks.drop (pos + 1 + x)).drop 1 = rem1 := by rw [hdropX, hremXEq]; rfl
      simpa [List.drop_drop, posNext, Nat.add_comm] using h1
    have hm1 : (SymProg.move .left).Runs Apre (wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ))
        Apre (wSepPos + 1 + (posNext : ℤ)) wSepPos hi 1 := by
      have hm := SymProg.runs_move .left Apre (wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ))
      simp only [KTMShift.delta_left,
        show wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ) + 1 =
          wSepPos + 1 + (posNext : ℤ) by simp [posNext]; omega] at hm
      exact hm.mono_band (by omega) (by omega)
    have hfin := runs_finishStep hH (posNext := posNext) (k' := k') (δ := 1)
      (by omega) (by omega) (by omega)
    have hI1 := SymProg.runs_ite_true (symEq (.tok .tBody false)) _
      (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp) (hm1.seq hfin)
    refine ⟨formTape A toks wSepPos posNext (k' + 1), hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ), _,
      hc1.seq (hc2.seq (hscX.seq (hI1.mono_band (by omega) (by omega)))),
      Or.inl ⟨x, posNext, rfl, by omega, ?_, by omega, rfl, rfl⟩⟩
    rw [hdropPos, hspX, hremXEq, ← hrem1Drop]; simp
  · have hcellNotBody :
        Apre (wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ)) ≠ .tok .tBody false := by
      dsimp only [Apre, formTapeUnmarked]
      rw [tapePatch_apply_of_lt _ _ _ (by omega)]
      cases hrx : remX with
      | nil =>
        have heq : wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ) = hdrEndPos := by
          have hl := congrArg List.length hdropX; simp [hrx, hdrEndPos] at hl ⊢; omega
        rw [heq, hH.hhdrEnd]; simp
      | cons td rd =>
        have hlt1 : pos + 1 + x < toks.length := by
          have hl := congrArg List.length hdropX; simp [hrx] at hl; omega
        have hget1 : toks[pos + 1 + x]'hlt1 = td := by
          have hd := List.drop_eq_getElem_cons hlt1
          rw [hdropX, hrx] at hd; exact (List.cons.inj hd).1.symm
        rw [hH.htoks _ hlt1, hget1]
        intro hc; exact hBodyOk ⟨rd, by rw [hrx, (MCAlpha.tok.inj hc).1]⟩
    have hw := SymProg.runs_write (.sym .flagErr) .stay Apre
      (wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ))
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hI1 := SymProg.runs_ite_false (symEq (.tok .tBody false))
      ((SymProg.move .left).seq (finishStep 1)) _ (symEq_of_ne hcellNotBody) hw
    refine ⟨Function.update Apre _ (.sym .flagErr), wSepPos + 1 + ((pos + 1 + x : ℕ) : ℤ), _,
      hc1.seq (hc2.seq (hscX.seq (hI1.mono_band (by omega) (by omega)))),
      Or.inr ⟨by omega, by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
    rintro ⟨x', rem', heq⟩
    rw [hdropPos, hspX] at heq
    simp only [List.cons_append, List.cons.injEq] at heq
    cases hrx : remX with
    | nil =>
      rw [hrx, List.append_nil] at heq
      have hmem : HdrTok.tBody ∈ encodeUnary x := by rw [heq.2]; simp
      rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; cases hmem.2
    | cons td rd =>
      rw [hrx] at heq
      obtain ⟨_, hdeq, _⟩ := encodeUnary_delim_inj (hneX td rd hrx) (by decide) heq.2
      exact hBodyOk ⟨rd, by rw [hrx, hdeq]⟩

end Papers.arxiv_2502_12939
