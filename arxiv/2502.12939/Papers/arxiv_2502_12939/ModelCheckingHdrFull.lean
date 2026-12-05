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

public import Papers.arxiv_2502_12939.ModelCheckingFormStep
import Mathlib.Tactic.Linarith

/-!
# Formula Validator and Full Header Validator (`validateForm`, `validateHdr`)

Completes the pure-symbolic header validator over `HdrTape A toks wSepPos`:

* `validateForm allowOp`: Polish-notation prefix-order AST validator built from `formLoop`
  (`ModelCheckingFormStep`).
* `validateHdr allowOp`: composes `validateDom`, `validateVocab`, `validateEnv`, and
  `validateForm allowOp` in `O(|toks|²)` time and `O(|toks|)` space, proving total soundness and
  completeness with respect to `encodeHdrBody τ m φ s` (`0 < m`).
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Prefix-Injectivity Helpers -/

private theorem encodeVocab_envStart_inj {τ₁ τ₂ : RelVocab} {r₁ r₂ : List HdrTok}
    (h : encodeVocab τ₁ ++ .envStart :: r₁ = encodeVocab τ₂ ++ .envStart :: r₂) :
    τ₁ = τ₂ ∧ r₁ = r₂ := by
  have haux : ∀ (l₁ l₂ : List ℕ) (r₁ r₂ : List HdrTok),
      (l₁.map fun a => HdrTok.relTok :: encodeUnary a).flatten ++ .envStart :: r₁ =
      (l₂.map fun a => HdrTok.relTok :: encodeUnary a).flatten ++ .envStart :: r₂ →
      l₁ = l₂ ∧ r₁ = r₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ r₁ r₂ heq
      cases l₂ with
      | nil =>
        simp only [List.map_nil, List.flatten_nil, List.nil_append, List.cons.injEq,
          true_and] at heq
        exact ⟨rfl, heq⟩
      | cons b l₂ =>
        simp only [List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
          List.flatten_cons, List.cons_append, List.cons.injEq] at heq
        exact absurd heq.1 (by decide)
    | cons a l₁ ih =>
      intro l₂ r₁ r₂ heq
      cases l₂ with
      | nil =>
        simp only [List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
          List.flatten_cons, List.cons_append, List.cons.injEq] at heq
        exact absurd heq.1 (by decide)
      | cons b l₂ =>
        simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append,
          List.cons.injEq] at heq
        have hhd (l : List ℕ) (r : List HdrTok) :
            ∃ d t, d ≠ .uOne ∧
              (l.map fun x => HdrTok.relTok :: encodeUnary x).flatten ++ .envStart :: r =
                d :: t := by
          cases l with
          | nil => exact ⟨.envStart, r, by decide, by simp⟩
          | cons x xs =>
            exact ⟨.relTok, encodeUnary x ++
              (xs.map fun y => HdrTok.relTok :: encodeUnary y).flatten ++ .envStart :: r,
              by decide, by simp [List.append_assoc]⟩
        obtain ⟨d₁, t₁, hd₁, ht₁⟩ := hhd l₁ r₁
        obtain ⟨d₂, t₂, hd₂, ht₂⟩ := hhd l₂ r₂
        have h2 := heq.2; rw [ht₁, ht₂] at h2
        obtain ⟨hab, hdeq, hrest⟩ := encodeUnary_delim_inj hd₁ hd₂ h2
        have hnext : (l₁.map fun x => HdrTok.relTok :: encodeUnary x).flatten ++ .envStart :: r₁ =
            (l₂.map fun x => HdrTok.relTok :: encodeUnary x).flatten ++ .envStart :: r₂ := by
          rw [ht₁, ht₂, hdeq, hrest]
        obtain ⟨hl, hr⟩ := ih l₂ r₁ r₂ hnext
        exact ⟨by subst hab; subst hl; rfl, hr⟩
  have h1 : encodeVocab τ₁ =
      (((List.finRange τ₁.numRels).map τ₁.arity).map fun a =>
        HdrTok.relTok :: encodeUnary a).flatten := by
    simp [encodeVocab_eq, List.map_map, Function.comp_def]
  have h2 : encodeVocab τ₂ =
      (((List.finRange τ₂.numRels).map τ₂.arity).map fun a =>
        HdrTok.relTok :: encodeUnary a).flatten := by
    simp [encodeVocab_eq, List.map_map, Function.comp_def]
  rw [h1, h2] at h
  obtain ⟨hl, hr⟩ := haux _ _ r₁ r₂ h
  have hlen : τ₁.numRels = τ₂.numRels := by
    have := congrArg List.length hl; simpa using this
  cases τ₁ with
  | mk n₁ a₁ =>
    cases τ₂ with
    | mk n₂ a₂ =>
      simp only at hlen; subst hlen
      have ha : a₁ = a₂ := by
        funext i
        have := congrArg (fun l => l[i.val]?) hl
        simpa [i.isLt] using this
      subst ha; exact ⟨rfl, hr⟩

private theorem encodeEnv_formStart_inj {m : ℕ} {s₁ s₂ : List (ℕ × Fin m)}
    {r₁ r₂ : List HdrTok}
    (h : encodeEnv s₁ ++ .formStart :: r₁ = encodeEnv s₂ ++ .formStart :: r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil =>
      simp only [encodeEnv_eq, List.map_nil, List.flatten_nil, List.nil_append, List.cons.injEq,
        true_and] at h
      exact ⟨rfl, h⟩
    | cons p₂ s₂ =>
      simp only [encodeEnv_eq, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
        List.flatten_cons, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (by decide)
  | cons p₁ s₁ ih =>
    cases s₂ with
    | nil =>
      simp only [encodeEnv_eq, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
        List.flatten_cons, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (by decide)
    | cons p₂ s₂ =>
      simp only [encodeEnv_eq, List.map_cons, List.flatten_cons, List.append_assoc,
        List.cons_append, List.cons.injEq] at h
      obtain ⟨hx, _, hrest1⟩ := encodeUnary_delim_inj (by decide) (by decide) h.2
      have hhd (s : List (ℕ × Fin m)) (r : List HdrTok) :
          ∃ d t, d ≠ .uOne ∧ encodeEnv s ++ .formStart :: r = d :: t := by
        cases s with
        | nil => exact ⟨.formStart, r, by decide, by simp [encodeEnv_eq]⟩
        | cons p ps =>
          exact ⟨.bindTok, encodeUnary p.1 ++ .valTok :: encodeUnary p.2.val ++
            encodeEnv ps ++ .formStart :: r, by decide, by simp [encodeEnv_eq, List.append_assoc]⟩
      change encodeUnary p₁.2.val ++ (encodeEnv s₁ ++ .formStart :: r₁) =
        encodeUnary p₂.2.val ++ (encodeEnv s₂ ++ .formStart :: r₂) at hrest1
      obtain ⟨d₁, t₁, hd₁, ht₁⟩ := hhd s₁ r₁
      obtain ⟨d₂, t₂, hd₂, ht₂⟩ := hhd s₂ r₂
      rw [ht₁, ht₂] at hrest1
      obtain ⟨ha, hdeq, hrest2⟩ := encodeUnary_delim_inj hd₁ hd₂ hrest1
      have hnext : encodeEnv s₁ ++ .formStart :: r₁ = encodeEnv s₂ ++ .formStart :: r₂ := by
        rw [ht₁, ht₂, hdeq, hrest2]
      obtain ⟨hs, hr⟩ := ih hnext
      have hp : p₁ = p₂ := Prod.ext hx (Fin.ext ha)
      exact ⟨by subst hp; subst hs; rfl, hr⟩

private theorem encodeVarTuple_head_append {k : ℕ} (w : Fin k → ℕ) (r : List HdrTok) :
    ∃ d t, d ≠ .uOne ∧ encodeVarTuple w ++ r = d :: t := by
  cases k with
  | zero => exact ⟨.tEnd, r, by decide, by simp [encodeVarTuple_eq]⟩
  | succ k' =>
    exact ⟨.tSep, encodeUnary (w 0) ++
      ((List.finRange k').map fun i => .tSep :: encodeUnary (w i.succ)).flatten ++ .tEnd :: r,
      by decide,
      by simp [encodeVarTuple_eq, List.finRange_succ, List.map_map, Function.comp_def,
        List.append_assoc]⟩

private theorem encodeFormula_prefix_tail {τ : RelVocab} {O : Set RelOp}
    (ψ₁ ψ₂ : FOFormula τ O) (r₁ r₂ : List HdrTok)
    (heq : encodeFormula ψ₁ ++ r₁ = encodeFormula ψ₂ ++ r₂) : r₁ = r₂ := by
  induction ψ₁ generalizing ψ₂ r₁ r₂ with
  | eqVar x₁ y₁ =>
    cases ψ₂ with
    | eqVar x₂ y₂ =>
      simp only [encodeFormula_eqVar, List.append_assoc, List.cons_append, List.cons.injEq] at heq
      obtain ⟨_, _, h1⟩ := encodeUnary_delim_inj (by decide) (by decide) heq.2
      exact (encodeUnary_delim_inj (by decide) (by decide) h1).2.2
    | cmp op _ _ _ => cases op <;> simp at heq
    | _ => simp at heq
  | neqVar x₁ y₁ =>
    cases ψ₂ with
    | neqVar x₂ y₂ =>
      simp only [encodeFormula_neqVar, List.append_assoc, List.cons_append, List.cons.injEq] at heq
      obtain ⟨_, _, h1⟩ := encodeUnary_delim_inj (by decide) (by decide) heq.2
      exact (encodeUnary_delim_inj (by decide) (by decide) h1).2.2
    | cmp op _ _ _ => cases op <;> simp at heq
    | _ => simp at heq
  | relAtom R₁ vs₁ =>
    cases ψ₂ with
    | relAtom R₂ vs₂ =>
      simp only [encodeFormula_relAtom, List.append_assoc, List.cons_append, List.cons.injEq] at heq
      obtain ⟨d₁, t₁, hd₁, ht₁⟩ := encodeVarTuple_head_append vs₁ r₁
      obtain ⟨d₂, t₂, hd₂, ht₂⟩ := encodeVarTuple_head_append vs₂ r₂
      have h2 := heq.2; rw [ht₁, ht₂] at h2
      obtain ⟨hR, hdeq, hrest⟩ := encodeUnary_delim_inj hd₁ hd₂ h2
      have hR' : R₁ = R₂ := Fin.ext hR; subst hR'
      exact (encodeVarTuple_prefix_inj (by rw [ht₁, ht₂, hdeq, hrest])).2
    | cmp op _ _ _ => cases op <;> simp at heq
    | _ => simp at heq
  | negRelAtom R₁ vs₁ =>
    cases ψ₂ with
    | negRelAtom R₂ vs₂ =>
      simp only [encodeFormula_negRelAtom, List.append_assoc, List.cons_append,
        List.cons.injEq] at heq
      obtain ⟨d₁, t₁, hd₁, ht₁⟩ := encodeVarTuple_head_append vs₁ r₁
      obtain ⟨d₂, t₂, hd₂, ht₂⟩ := encodeVarTuple_head_append vs₂ r₂
      have h2 := heq.2; rw [ht₁, ht₂] at h2
      obtain ⟨hR, hdeq, hrest⟩ := encodeUnary_delim_inj hd₁ hd₂ h2
      have hR' : R₁ = R₂ := Fin.ext hR; subst hR'
      exact (encodeVarTuple_prefix_inj (by rw [ht₁, ht₂, hdeq, hrest])).2
    | cmp op _ _ _ => cases op <;> simp at heq
    | _ => simp at heq
  | and a₁ b₁ iha ihb =>
    cases ψ₂ with
    | and a₂ b₂ =>
      simp only [encodeFormula_and, List.cons_append, List.cons.injEq, List.append_assoc] at heq
      exact ihb b₂ r₁ r₂ (iha a₂ _ _ heq.2)
    | cmp op _ _ _ => cases op <;> simp at heq
    | _ => simp at heq
  | or a₁ b₁ iha ihb =>
    cases ψ₂ with
    | or a₂ b₂ =>
      simp only [encodeFormula_or, List.cons_append, List.cons.injEq, List.append_assoc] at heq
      exact ihb b₂ r₁ r₂ (iha a₂ _ _ heq.2)
    | cmp op _ _ _ => cases op <;> simp at heq
    | _ => simp at heq
  | exists_ x₁ a₁ iha =>
    cases ψ₂ with
    | exists_ x₂ a₂ =>
      simp only [encodeFormula_exists, List.append_assoc, List.cons_append, List.cons.injEq] at heq
      exact iha a₂ r₁ r₂ (encodeUnary_delim_inj (by decide) (by decide) heq.2).2.2
    | cmp op _ _ _ => cases op <;> simp at heq
    | _ => simp at heq
  | forall_ x₁ a₁ iha =>
    cases ψ₂ with
    | forall_ x₂ a₂ =>
      simp only [encodeFormula_forall, List.append_assoc, List.cons_append, List.cons.injEq] at heq
      exact iha a₂ r₁ r₂ (encodeUnary_delim_inj (by decide) (by decide) heq.2).2.2
    | cmp op _ _ _ => cases op <;> simp at heq
    | _ => simp at heq
  | cmp op₁ _ a₁ b₁ iha ihb =>
    cases ψ₂ with
    | cmp op₂ _ a₂ b₂ =>
      simp only [encodeFormula_cmp, List.cons_append, List.cons.injEq, List.append_assoc] at heq
      exact ihb b₂ r₁ r₂ (iha a₂ _ _ heq.2)
    | _ => cases op₁ <;> simp at heq

/-! ### Part 2: `validateForm` and `validateHdr` Definitions -/

/-- Phase 4 of `validateHdr`: validate `encodeFormula φ` (`φ : FOFormula τ {op | allowOp op}`)
starting at `.formStart`. Restores the entire tape to `A` and lands at `wSepPos` on success, or
writes `.flagErr` on failure. -/
def validateForm (allowOp : RelOp → Bool) : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  setCur.seq <|
  (SymProg.scanR (fun g => symEq (.sym .hdrEnd) g || symEq (.sym .hdrEndCur) g)).seq <|
  (SymProg.move .left).seq <|
  (SymProg.writeList [.sym .qStart, .tok .uOne false, .sym .qEnd]).seq <|
  (SymProg.move .right).seq <|
  (SymProg.move .right).seq <|
  (formLoop allowOp).seq <|
  SymProg.ite (symEq (.sym .flagErr))
    SymProg.nop
    ((SymProg.write MCAlpha.blank .left).seq <|
     (SymProg.write MCAlpha.blank .right).seq <|
     (SymProg.move .right).seq <|
     SymProg.ite (symEq (.sym .hdrEndCur))
       ((SymProg.write (.sym .hdrEnd) .stay).seq <|
        SymProg.scanL (symEq (.sym .wSep)))
       (SymProg.write (.sym .flagErr) .stay))

/-- Complete pure-symbolic header validator over `HdrTape A toks wSepPos`, starting at `wSepPos`.
Restores `A` and returns to `wSepPos` iff `toks = encodeHdrBody τ m φ s` with `0 < m` and
`φ : FOFormula τ {op | allowOp op = true}`; otherwise writes `.flagErr`. -/
def validateHdr (allowOp : RelOp → Bool) : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  symSeqGuard validateDom <|
  symSeqGuard validateVocab <|
  symSeqGuard validateEnv <|
  validateForm allowOp

/-! ### Part 3: Verification of `formLoop` -/

private def FormSeqOK (τ : RelVocab) (O : Set RelOp) (k : ℕ) (rem : List HdrTok) : Prop :=
  ∃ fs : List (FOFormula τ O), fs.length = k ∧ rem = (fs.map encodeFormula).flatten

private theorem runs_formLoop (allowOp : RelOp → Bool) {A : ℤ → MCAlpha} {toks : List HdrTok}
    {wSepPos : ℤ} {m posV posF : ℕ} {τ : RelVocab}
    (hH : HdrTape A toks wSepPos)
    (hposV : posV = 1 + m) (hposF_gt : posV + 1 + (encodeVocab τ).length + 1 < posF + 1)
    (hposF_le : posF + 1 ≤ toks.length)
    (hvocab : toks.drop posV = .vocabStart :: encodeVocab τ ++ .envStart ::
      toks.drop (posV + 1 + (encodeVocab τ).length + 1))
    (n pos k : ℕ) (hmet : 2 * (toks.length - pos) + k ≤ n)
    (hpos_ge : posF + 1 ≤ pos) (hpos_le : pos ≤ toks.length)
    (hk_le : k ≤ (pos - (posF + 1)) + 1)
    (hnoV : ∀ j : ℕ, posV < j → (hj : j < pos) → toks[j]'(by omega) ≠ .vocabStart) :
    let O : Set RelOp := {op | allowOp op = true}
    let hdrEndPos := wSepPos + (toks.length : ℤ) + 1
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    let D := toks.length + 1
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ (2 * (toks.length - pos) + 2) * (5 * D + 30) ∧
      (formLoop allowOp).Runs (formTape A toks wSepPos pos k) (hdrEndPos + 1 + (k : ℤ))
        AFin hFin wSepPos hi t ∧
      ((∃ (posEnd : ℕ) (fs : List (FOFormula τ O)),
          pos ≤ posEnd ∧ posEnd ≤ toks.length ∧ fs.length = k ∧
          toks.drop pos = (fs.map encodeFormula).flatten ++ toks.drop posEnd ∧
          AFin = formTape A toks wSepPos posEnd 0 ∧ hFin = hdrEndPos + 1) ∨
       (wSepPos ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr ∧
        ¬ FormSeqOK τ O k (toks.drop pos))) := by
  dsimp only
  set O : Set RelOp := {op | allowOp op = true}
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set hi := wSepPos + 2 * (toks.length : ℤ) + 4
  set D := toks.length + 1
  induction n generalizing pos k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    have hcell : formTape A toks wSepPos pos 0 (hdrEndPos + 1 + (0 : ℕ)) = .sym .qStart := by
      dsimp only [formTape_eq]
      rw [show wSepPos + (toks.length : ℤ) + 2 = hdrEndPos + 1 by simp [hdrEndPos]; omega]
      simpa using tapePatch_apply_of_mem
        (Function.update A (wSepPos + 1 + (pos : ℤ)) (curAlpha toks pos))
        (hdrEndPos + 1) [.sym .qStart, .sym .qEnd] (k := 0) (by simp)
    refine ⟨formTape A toks wSepPos pos 0, hdrEndPos + 1, 1,
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_,
      Or.inl ⟨pos, [], le_refl _, hpos_le, rfl, by simp, rfl, rfl⟩⟩
    simpa only [formLoop_eq, Nat.cast_zero, add_zero] using
      (SymProg.runs_loop_stop (symEq (.tok .uOne false)) (formStep allowOp)
        (formTape A toks wSepPos pos 0) (hdrEndPos + 1)
        (by rw [show formTape A toks wSepPos pos 0 (hdrEndPos + 1) = .sym .qStart from by
              simpa only [Nat.cast_zero, add_zero] using hcell]
            simp)).mono_band
        (lo' := wSepPos) (hi' := hi) (by omega) (by omega)
  | succ n ih =>
    cases k with
    | zero =>
      have hcell : formTape A toks wSepPos pos 0 (hdrEndPos + 1 + (0 : ℕ)) = .sym .qStart := by
        dsimp only [formTape_eq]
        rw [show wSepPos + (toks.length : ℤ) + 2 = hdrEndPos + 1 by simp [hdrEndPos]; omega]
        simpa using tapePatch_apply_of_mem
          (Function.update A (wSepPos + 1 + (pos : ℤ)) (curAlpha toks pos))
          (hdrEndPos + 1) [.sym .qStart, .sym .qEnd] (k := 0) (by simp)
      refine ⟨formTape A toks wSepPos pos 0, hdrEndPos + 1, 1,
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_,
        Or.inl ⟨pos, [], le_refl _, hpos_le, rfl, by simp, rfl, rfl⟩⟩
      simpa only [formLoop_eq, Nat.cast_zero, add_zero] using
        (SymProg.runs_loop_stop (symEq (.tok .uOne false)) (formStep allowOp)
          (formTape A toks wSepPos pos 0) (hdrEndPos + 1)
          (by rw [show formTape A toks wSepPos pos 0 (hdrEndPos + 1) = .sym .qStart from by
                simpa only [Nat.cast_zero, add_zero] using hcell]
              simp)).mono_band
          (lo' := wSepPos) (hi' := hi) (by omega) (by omega)
    | succ k' =>
      have hk'_le : k' ≤ toks.length := by omega
      have hcellU : formTape A toks wSepPos pos (k' + 1)
          (hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ)) = .tok .uOne false := by
        dsimp only [formTape_eq]
        rw [show wSepPos + (toks.length : ℤ) + 2 = hdrEndPos + 1 by simp [hdrEndPos]; omega]
        have hm := tapePatch_apply_of_mem
          (Function.update A (wSepPos + 1 + (pos : ℤ)) (curAlpha toks pos))
          (hdrEndPos + 1)
          ([MCAlpha.sym .qStart] ++ List.replicate (k' + 1) (.tok .uOne false) ++ [.sym .qEnd])
          (k := k' + 1) (by simp)
        rw [hm]
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp)]; simp
      have hPop := runs_popPending hH hpos_le hk'_le
      set Tpop := formTape A toks wSepPos pos k'
      set pCur := wSepPos + 1 + (pos : ℤ)
      have hTpopCur : Tpop pCur = curAlpha toks pos := by
        dsimp only [Tpop, formTape_eq, pCur]
        rw [tapePatch_apply_of_lt _ _ _ (by omega), Function.update_self]
      have hWrap : ∀ {B1 : ℤ → MCAlpha} {h1 : ℤ} {tB : ℕ},
          (formBranch allowOp (curAlpha toks pos)).Runs Tpop pCur B1 h1 wSepPos hi tB →
          (formStep allowOp).Runs (formTape A toks wSepPos pos (k' + 1))
            (hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ)) B1 h1 wSepPos hi
            ((toks.length - pos + k' + 2) + 3 + (tB + 1)) := by
        intro B1 h1 tB hbr
        have hsw := SymProg.runs_switch id (formBranch allowOp) (A := Tpop) (h := pCur)
          (by simpa only [id, hTpopCur] using hbr)
        exact hPop.seq (hsw.mono_band (by omega) (by omega))
      have hFail : ∀ {BE : ℤ → MCAlpha} {hE : ℤ} {tB : ℕ},
          (formBranch allowOp (curAlpha toks pos)).Runs Tpop pCur BE hE wSepPos hi tB →
          wSepPos ≤ hE → hE ≤ hi → BE hE = .sym .flagErr →
          ((toks.length - pos + k' + 2) + 3 + (tB + 1)) + 1 + 1 ≤
            (2 * (toks.length - pos) + 2) * (5 * D + 30) →
          ¬ FormSeqOK τ O (k' + 1) (toks.drop pos) →
          ∃ AFin hFin t,
            t ≤ (2 * (toks.length - pos) + 2) * (5 * D + 30) ∧
            (formLoop allowOp).Runs (formTape A toks wSepPos pos (k' + 1))
              (hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ)) AFin hFin wSepPos hi t ∧
            ((∃ (posEnd : ℕ) (fs : List (FOFormula τ O)),
                pos ≤ posEnd ∧ posEnd ≤ toks.length ∧ fs.length = k' + 1 ∧
                toks.drop pos = (fs.map encodeFormula).flatten ++ toks.drop posEnd ∧
                AFin = formTape A toks wSepPos posEnd 0 ∧ hFin = hdrEndPos + 1) ∨
             (wSepPos ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr ∧
              ¬ FormSeqOK τ O (k' + 1) (toks.drop pos))) := by
        intro BE hE tB hbr hloE hhiE herr htB hno
        have hstep := hWrap hbr
        have hstop := (SymProg.runs_loop_stop (symEq (.tok .uOne false)) (formStep allowOp) BE hE
          (by rw [herr]; simp)).mono_band (lo' := wSepPos) (hi' := hi) (by omega) (by omega)
        have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) (formStep allowOp)
          (by rw [hcellU]; simp) hstep hstop
        exact ⟨BE, hE, _, htB, hcomb.mono_band (by omega) (by omega),
          Or.inr ⟨hloE, hhiE, herr, hno⟩⟩
      have hBinCase : ∀ (t : HdrTok) (ctor : FOFormula τ O → FOFormula τ O → FOFormula τ O),
          (hplt : pos < toks.length) → toks[pos]'hplt = t → t ≠ .vocabStart →
          (∀ φ₁ φ₂, encodeFormula (ctor φ₁ φ₂) = t :: (encodeFormula φ₁ ++ encodeFormula φ₂)) →
          (∀ (φ : FOFormula τ O) r, encodeFormula φ ++ r = t :: toks.drop (pos + 1) →
            ∃ φ₁ φ₂ : FOFormula τ O,
              encodeFormula φ₁ ++ encodeFormula φ₂ ++ r = toks.drop (pos + 1)) →
          formBranch allowOp (curAlpha toks pos) = stepBinOp →
          ∃ AFin hFin t',
            t' ≤ (2 * (toks.length - pos) + 2) * (5 * D + 30) ∧
            (formLoop allowOp).Runs (formTape A toks wSepPos pos (k' + 1))
              (hdrEndPos + 1 + ((k' + 1 : ℕ) : ℤ)) AFin hFin wSepPos hi t' ∧
            ((∃ (posEnd : ℕ) (fs : List (FOFormula τ O)),
                pos ≤ posEnd ∧ posEnd ≤ toks.length ∧ fs.length = k' + 1 ∧
                toks.drop pos = (fs.map encodeFormula).flatten ++ toks.drop posEnd ∧
                AFin = formTape A toks wSepPos posEnd 0 ∧ hFin = hdrEndPos + 1) ∨
             (wSepPos ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr ∧
              ¬ FormSeqOK τ O (k' + 1) (toks.drop pos))) := by
        intro t ctor hplt hget htV hctor hinv hbrEq
        have hstep := hWrap (by rw [hbrEq]; exact runs_stepBinOp hH hplt (by omega))
        have hdropPos : toks.drop pos = t :: toks.drop (pos + 1) := by
          rw [List.drop_eq_getElem_cons hplt, hget]
        have hnoV' := no_vocabStart_extend (posNext := pos + 1) (pref := [t])
          (rem := toks.drop (pos + 1)) (by omega) (by simp) hnoV (by simpa using hdropPos)
          (by simp [htV])
        obtain ⟨AFin, hFin, tR, htR, hRest, hres⟩ :=
          ih (pos + 1) (k' + 2) (by omega) (by omega) (by omega) (by omega) hnoV'
        have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) (formStep allowOp)
          (by rw [hcellU]; simp) hstep hRest
        have htTot : ((toks.length - pos + k' + 2) + 3 +
            (2 + (1 + (2 + (toks.length - (pos + 1) + k' + 2 + 1) + 3)) + 1)) + tR + 1 ≤
            (2 * (toks.length - pos) + 2) * (5 * D + 30) := by
          have hmul := Nat.mul_le_mul_right (5 * D + 30)
            (show (2 * (toks.length - (pos + 1)) + 2) + 2 ≤ 2 * (toks.length - pos) + 2 by omega)
          have hexp : (2 * (toks.length - (pos + 1)) + 2 + 2) * (5 * D + 30) =
              (2 * (toks.length - (pos + 1)) + 2) * (5 * D + 30) + 2 * (5 * D + 30) := by ring
          omega
        rcases hres with ⟨posEnd, fs, hpe1, hpe2, hflen, hdp, rfl, rfl⟩ |
            ⟨hloE, hhiE, herrE, hno⟩
        · cases fs with
          | nil => simp at hflen
          | cons f₁ fs1 =>
            cases fs1 with
            | nil => simp at hflen
            | cons f₂ fs2 =>
              refine ⟨formTape A toks wSepPos posEnd 0, hdrEndPos + 1, _, htTot,
                hcomb.mono_band (by omega) (by omega),
                Or.inl ⟨posEnd, ctor f₁ f₂ :: fs2, by omega, hpe2, by simp at hflen ⊢; omega, ?_,
                  rfl, rfl⟩⟩
              rw [hdropPos, hdp]; simp [hctor, List.append_assoc]
        · refine ⟨AFin, hFin, _, htTot, hcomb.mono_band (by omega) (by omega),
            Or.inr ⟨hloE, hhiE, herrE, ?_⟩⟩
          rintro ⟨fs, hflen, hfs⟩
          cases fs with
          | nil => simp at hflen
          | cons f fs' =>
            simp only [List.map_cons, List.flatten_cons] at hfs; rw [hdropPos] at hfs
            obtain ⟨f₁, f₂, h12⟩ := hinv f (fs'.map encodeFormula).flatten hfs.symm
            exact hno ⟨f₁ :: f₂ :: fs', by simp at hflen ⊢; omega,
              by simpa [List.append_assoc] using h12.symm⟩
      by_cases hplt : pos < toks.length
      · set tok := toks[pos]'hplt
        have hcurT : curAlpha toks pos = .tok tok true := by simp [curAlpha_eq, hplt, tok]
        have hdropPos : toks.drop pos = tok :: toks.drop (pos + 1) := by
          rw [List.drop_eq_getElem_cons hplt]
        cases htok : tok with
        | tEqVar | tNeqVar =>
          let mkEq : ℕ → ℕ → FOFormula τ O :=
            if tok = .tEqVar then FOFormula.eqVar else FOFormula.neqVar
          have hmkEnc : ∀ x y, encodeFormula (mkEq x y) =
              (tok :: encodeUnary x) ++ (.tSep :: encodeUnary y) ++ [.tEnd] := by
            intro x y; simp [mkEq, htok]
          have hmkInv : ∀ (f : FOFormula τ O) r, encodeFormula f ++ r = toks.drop pos →
              ∃ x y, encodeFormula f = (tok :: encodeUnary x) ++ (.tSep :: encodeUnary y) ++
                [.tEnd] := by
            intro f r hf; rw [hdropPos] at hf
            cases f with
            | eqVar x y =>
              simp only [encodeFormula_eqVar, List.append_assoc, List.cons_append,
                List.cons.injEq] at hf
              exact ⟨x, y, by rw [← hf.1]; simp⟩
            | neqVar x y =>
              simp only [encodeFormula_neqVar, List.append_assoc, List.cons_append,
                List.cons.injEq] at hf
              exact ⟨x, y, by rw [← hf.1]; simp⟩
            | cmp op _ _ _ => cases op <;> simp [htok] at hf
            | _ => simp [htok] at hf
          have hbrEq : formBranch allowOp (curAlpha toks pos) = stepEqAtom := by
            rw [hcurT, htok]; rfl
          obtain ⟨A1, h1, t1, hrun1, hres1⟩ := runs_stepEqAtom hH hplt rfl hk'_le
          rcases hres1 with ⟨x, y, posNext, hpn, hpnLe, hdp, ht1, rfl, rfl⟩ |
              ⟨ht1, hloE, hhiE, herrE, hnoEq⟩
          · have hstep := hWrap (by rw [hbrEq]; exact hrun1)
            have hdropEq : toks.drop pos = encodeFormula (mkEq x y) ++ toks.drop posNext := by
              rw [hdp, hmkEnc]; simp [tok, List.append_assoc]
            have hnoV' := no_vocabStart_extend (pref := encodeFormula (mkEq x y))
              (rem := toks.drop posNext) hpnLe
              (by simp [hmkEnc, encodeUnary_eq_replicate, hpn]; omega)
              hnoV hdropEq (by
                intro t' ht'; rw [hmkEnc] at ht'
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
                rcases ht' with ((rfl | hu1) | (rfl | hu2)) | rfl
                · rw [htok]; decide
                · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu1; rw [hu1.2]; decide
                · decide
                · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu2; rw [hu2.2]; decide
                · decide)
            obtain ⟨AFin, hFin, tR, htR, hRest, hres⟩ :=
              ih posNext k' (by omega) (by omega) hpnLe (by omega) hnoV'
            have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) (formStep allowOp)
              (by rw [hcellU]; simp) hstep hRest
            have htTot : ((toks.length - pos + k' + 2) + 3 + (t1 + 1)) + tR + 1 ≤
                (2 * (toks.length - pos) + 2) * (5 * D + 30) := by
              have hmul := Nat.mul_le_mul_right (5 * D + 30)
                (show (2 * (toks.length - posNext) + 2) + 2 ≤ 2 * (toks.length - pos) + 2 by omega)
              have hexp : (2 * (toks.length - posNext) + 2 + 2) * (5 * D + 30) =
                  (2 * (toks.length - posNext) + 2) * (5 * D + 30) + 2 * (5 * D + 30) := by ring
              omega
            rcases hres with ⟨posEnd, fs, hpe1, hpe2, hflen, hdp2, rfl, rfl⟩ |
                ⟨hloE, hhiE, herrE, hno⟩
            · refine ⟨formTape A toks wSepPos posEnd 0, hdrEndPos + 1, _, htTot,
                hcomb.mono_band (by omega) (by omega),
                Or.inl ⟨posEnd, mkEq x y :: fs, by omega, hpe2, by simp [hflen], ?_, rfl, rfl⟩⟩
              rw [hdropEq, hdp2]; simp [List.append_assoc]
            · refine ⟨AFin, hFin, _, htTot, hcomb.mono_band (by omega) (by omega),
                Or.inr ⟨hloE, hhiE, herrE, ?_⟩⟩
              rintro ⟨fs, hflen, hfs⟩
              cases fs with
              | nil => simp at hflen
              | cons f fs' =>
                simp only [List.map_cons, List.flatten_cons] at hfs
                obtain ⟨x', y', hfEq⟩ := hmkInv f _ hfs.symm
                rw [hdropEq, hmkEnc, hfEq] at hfs
                simp only [List.append_assoc, List.cons_append, List.cons.injEq] at hfs
                obtain ⟨_, _, h2⟩ := encodeUnary_delim_inj (by decide) (by decide) hfs.2
                obtain ⟨_, _, h3⟩ := encodeUnary_delim_inj (by decide) (by decide) h2
                exact hno ⟨fs', by simp at hflen; omega, h3⟩
          · refine hFail (by rw [hbrEq]; exact hrun1) hloE hhiE herrE ?_ ?_
            · have := Nat.mul_le_mul_right (5 * D + 30)
                (show 2 ≤ 2 * (toks.length - pos) + 2 by omega); omega
            · rintro ⟨fs, hflen, hfs⟩
              cases fs with
              | nil => simp at hflen
              | cons f fs' =>
                simp only [List.map_cons, List.flatten_cons] at hfs
                obtain ⟨x', y', hfEq⟩ := hmkInv f _ hfs.symm
                rw [hfEq] at hfs
                exact hnoEq ⟨x', y', (fs'.map encodeFormula).flatten,
                  by simpa [List.append_assoc] using hfs⟩
        | tRelPos | tRelNeg =>
          let mkRel : ∀ (R : Fin τ.numRels), (Fin (τ.arity R) → ℕ) → FOFormula τ O :=
            if tok = .tRelPos then FOFormula.relAtom else FOFormula.negRelAtom
          have hmkEnc : ∀ (R : Fin τ.numRels) vs,
              encodeFormula (mkRel R vs) = (tok :: encodeUnary R.val) ++ encodeVarTuple vs := by
            intro R vs; simp [mkRel, htok]
          have hmkInv : ∀ (f : FOFormula τ O) r, encodeFormula f ++ r = toks.drop pos →
              ∃ (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ),
                encodeFormula f = (tok :: encodeUnary R.val) ++ encodeVarTuple vs := by
            intro f r hf; rw [hdropPos] at hf
            cases f with
            | relAtom R vs =>
              simp only [encodeFormula_relAtom, List.append_assoc, List.cons_append,
                List.cons.injEq] at hf
              exact ⟨R, vs, by rw [← hf.1]; simp⟩
            | negRelAtom R vs =>
              simp only [encodeFormula_negRelAtom, List.append_assoc, List.cons_append,
                List.cons.injEq] at hf
              exact ⟨R, vs, by rw [← hf.1]; simp⟩
            | cmp op _ _ _ => cases op <;> simp [htok] at hf
            | _ => simp [htok] at hf
          have hbrEq : formBranch allowOp (curAlpha toks pos) = stepRelAtom := by
            rw [hcurT, htok]; rfl
          have hrelK : tok = .tRelPos ∨ tok = .tRelNeg := by rw [htok]; simp
          obtain ⟨A1, h1, t1, hrun1, hres1⟩ :=
            runs_stepRelAtom hH hposV (by omega) hplt hrelK rfl hk'_le hvocab hnoV
          rcases hres1 with ⟨R, vs, rem, hdpR, hc_le, hremDrop, ht1, rfl, rfl⟩ |
              ⟨ht1, hloE, hhiE, herrE, hnoR⟩
          · set c := 1 + R.val + (encodeVarTuple vs).length
            have hc_ge : 2 ≤ c := by simp [c, encodeVarTuple_eq]; omega
            have hstep := hWrap (by rw [hbrEq]; exact hrun1)
            have hnoV' := no_vocabStart_extend
              (pref := (tok :: encodeUnary R.val) ++ encodeVarTuple vs) (rem := rem) hc_le
              (by simp [c, encodeUnary_eq_replicate]; omega) hnoV
              (by simpa [List.append_assoc] using hdpR) (by
                intro t' ht'
                simp only [List.mem_append, List.mem_cons] at ht'
                rcases ht' with (rfl | hu) | hvt
                · rw [htok]; decide
                · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu; rw [hu.2]; decide
                · exact encodeVarTuple_no_vocabStart vs t' hvt)
            obtain ⟨AFin, hFin, tR, htR, hRest, hres⟩ :=
              ih (pos + c) k' (by omega) (by omega) hc_le (by omega) hnoV'
            have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) (formStep allowOp)
              (by rw [hcellU]; simp) hstep hRest
            have htTot : ((toks.length - pos + k' + 2) + 3 + (t1 + 1)) + tR + 1 ≤
                (2 * (toks.length - pos) + 2) * (5 * D + 30) := by
              have hmul := Nat.mul_le_mul_right (5 * D + 30)
                (show (2 * (toks.length - (pos + c)) + 2) + 2 * c ≤ 2 * (toks.length - pos) + 2 by
                  omega)
              have hexp1 : (2 * (toks.length - (pos + c)) + 2 + 2 * c) * (5 * D + 30) =
                  (2 * (toks.length - (pos + c)) + 2) * (5 * D + 30) +
                  2 * c * (5 * D + 30) := by ring
              have hexp2 : (c + 1) * (4 * D + 20) + 4 * D + 30 =
                  4 * (c * D) + 8 * D + 20 * c + 50 := by ring
              have hexp3 : 2 * c * (5 * D + 30) = 10 * (c * D) + 60 * c := by ring
              have h2D : 2 * D ≤ c * D := Nat.mul_le_mul_right D hc_ge
              dsimp only [D] at *
              omega
            rcases hres with ⟨posEnd, fs, hpe1, hpe2, hflen, hdp2, rfl, rfl⟩ |
                ⟨hloE, hhiE, herrE, hno⟩
            · refine ⟨formTape A toks wSepPos posEnd 0, hdrEndPos + 1, _, htTot,
                hcomb.mono_band (by omega) (by omega),
                Or.inl ⟨posEnd, mkRel R vs :: fs, by omega, hpe2, by simp [hflen], ?_, rfl, rfl⟩⟩
              simp only [List.map_cons, List.flatten_cons, hmkEnc, List.append_assoc]
              rw [hdpR, ← hremDrop, hdp2]; simp [tok, List.append_assoc]
            · refine ⟨AFin, hFin, _, htTot, hcomb.mono_band (by omega) (by omega),
                Or.inr ⟨hloE, hhiE, herrE, ?_⟩⟩
              rintro ⟨fs, hflen, hfs⟩
              cases fs with
              | nil => simp at hflen
              | cons f fs' =>
                simp only [List.map_cons, List.flatten_cons] at hfs
                obtain ⟨R', vs', hfEq⟩ := hmkInv f _ hfs.symm
                rw [hdpR, ← hremDrop, hfEq] at hfs
                simp only [List.append_assoc, List.cons_append, List.cons.injEq] at hfs
                obtain ⟨d₁, t₁, hd₁, ht₁⟩ := encodeVarTuple_head_append vs (toks.drop (pos + c))
                obtain ⟨d₂, t₂, hd₂, ht₂⟩ :=
                  encodeVarTuple_head_append vs' (fs'.map encodeFormula).flatten
                have h2 := hfs.2; rw [ht₁, ht₂] at h2
                obtain ⟨hReq, hdeq, hrest⟩ := encodeUnary_delim_inj hd₁ hd₂ h2
                have hR' : R' = R := Fin.ext hReq.symm; subst hR'
                obtain ⟨_, hremEq⟩ := encodeVarTuple_prefix_inj (vs₁ := vs) (vs₂ := vs')
                  (r₁ := toks.drop (pos + c)) (r₂ := (fs'.map encodeFormula).flatten)
                  (by rw [ht₁, ht₂, hdeq, hrest])
                exact hno ⟨fs', by simp at hflen; omega, hremEq⟩
          · refine hFail (by rw [hbrEq]; exact hrun1) hloE hhiE herrE ?_ ?_
            · set R := toks.length - pos
              have hexp1 : (R + 2) * (4 * D + 20) = 4 * (R * D) + 8 * D + 20 * R + 40 := by ring
              have hexp2 : (2 * R + 2) * (5 * D + 30) =
                  10 * (R * D) + 10 * D + 60 * R + 60 := by ring
              dsimp only [D] at *
              omega
            · rintro ⟨fs, hflen, hfs⟩
              cases fs with
              | nil => simp at hflen
              | cons f fs' =>
                simp only [List.map_cons, List.flatten_cons] at hfs
                obtain ⟨R', vs', hfEq⟩ := hmkInv f _ hfs.symm
                rw [hfEq] at hfs
                exact hnoR ⟨R', vs', (fs'.map encodeFormula).flatten,
                  by simpa [List.append_assoc] using hfs⟩
        | tExists | tForall =>
          let mkQ : ℕ → FOFormula τ O → FOFormula τ O :=
            if tok = .tExists then FOFormula.exists_ else FOFormula.forall_
          have hmkEnc : ∀ x φ, encodeFormula (mkQ x φ) =
              (tok :: encodeUnary x) ++ (.tBody :: encodeFormula φ) := by
            intro x φ; simp [mkQ, htok]
          have hmkInv : ∀ (f : FOFormula τ O) r, encodeFormula f ++ r = toks.drop pos →
              ∃ (x : ℕ) (φ : FOFormula τ O),
                encodeFormula f = (tok :: encodeUnary x) ++ (.tBody :: encodeFormula φ) := by
            intro f r hf; rw [hdropPos] at hf
            cases f with
            | exists_ x φ =>
              simp only [encodeFormula_exists, List.append_assoc, List.cons_append,
                List.cons.injEq] at hf
              exact ⟨x, φ, by rw [← hf.1]; simp⟩
            | forall_ x φ =>
              simp only [encodeFormula_forall, List.append_assoc, List.cons_append,
                List.cons.injEq] at hf
              exact ⟨x, φ, by rw [← hf.1]; simp⟩
            | cmp op _ _ _ => cases op <;> simp [htok] at hf
            | _ => simp [htok] at hf
          have hbrEq : formBranch allowOp (curAlpha toks pos) = stepQuant := by
            rw [hcurT, htok]; rfl
          obtain ⟨A1, h1, t1, hrun1, hres1⟩ := runs_stepQuant hH hplt rfl hk'_le
          rcases hres1 with ⟨x, posNext, hpn, hpnLe, hdp, ht1, rfl, rfl⟩ |
              ⟨ht1, hloE, hhiE, herrE, hnoQ⟩
          · have hstep := hWrap (by rw [hbrEq]; exact hrun1)
            have hnoV' := no_vocabStart_extend
              (pref := (tok :: encodeUnary x) ++ [.tBody]) (rem := toks.drop posNext) hpnLe
              (by simp [encodeUnary_eq_replicate,
                hpn]; omega) hnoV (by simpa [List.append_assoc] using hdp) (by
                intro t' ht'
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
                rcases ht' with (rfl | hu) | rfl
                · rw [htok]; decide
                · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu; rw [hu.2]; decide
                · decide)
            obtain ⟨AFin, hFin, tR, htR, hRest, hres⟩ :=
              ih posNext (k' + 1) (by omega) (by omega) hpnLe (by omega) hnoV'
            have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) (formStep allowOp)
              (by rw [hcellU]; simp) hstep hRest
            have htTot : ((toks.length - pos + k' + 2) + 3 + (t1 + 1)) + tR + 1 ≤
                (2 * (toks.length - pos) + 2) * (5 * D + 30) := by
              have hmul := Nat.mul_le_mul_right (5 * D + 30)
                (show (2 * (toks.length - posNext) + 2) + 2 ≤ 2 * (toks.length - pos) + 2 by omega)
              have hexp : (2 * (toks.length - posNext) + 2 + 2) * (5 * D + 30) =
                  (2 * (toks.length - posNext) + 2) * (5 * D + 30) + 2 * (5 * D + 30) := by ring
              omega
            rcases hres with ⟨posEnd, fs, hpe1, hpe2, hflen, hdp2, rfl, rfl⟩ |
                ⟨hloE, hhiE, herrE, hno⟩
            · cases fs with
              | nil => simp at hflen
              | cons f fs' =>
                refine ⟨formTape A toks wSepPos posEnd 0, hdrEndPos + 1, _, htTot,
                  hcomb.mono_band (by omega) (by omega),
                  Or.inl ⟨posEnd, mkQ x f :: fs', by omega, hpe2, by simp at hflen ⊢; omega, ?_,
                    rfl, rfl⟩⟩
                rw [hdp, hdp2]; simp [hmkEnc, tok, List.append_assoc]
            · refine ⟨AFin, hFin, _, htTot, hcomb.mono_band (by omega) (by omega),
                Or.inr ⟨hloE, hhiE, herrE, ?_⟩⟩
              rintro ⟨fs, hflen, hfs⟩
              cases fs with
              | nil => simp at hflen
              | cons f fs' =>
                simp only [List.map_cons, List.flatten_cons] at hfs
                obtain ⟨x', φ', hfEq⟩ := hmkInv f _ hfs.symm
                rw [hdp, hfEq] at hfs
                simp only [List.append_assoc, List.cons_append, List.cons.injEq] at hfs
                obtain ⟨_, _, h2⟩ := encodeUnary_delim_inj (by decide) (by decide) hfs.2
                exact hno ⟨φ' :: fs', by simp at hflen ⊢; omega, by simpa using h2⟩
          · refine hFail (by rw [hbrEq]; exact hrun1) hloE hhiE herrE ?_ ?_
            · have := Nat.mul_le_mul_right (5 * D + 30)
                (show 2 ≤ 2 * (toks.length - pos) + 2 by omega); omega
            · rintro ⟨fs, hflen, hfs⟩
              cases fs with
              | nil => simp at hflen
              | cons f fs' =>
                simp only [List.map_cons, List.flatten_cons] at hfs
                obtain ⟨x', φ', hfEq⟩ := hmkInv f _ hfs.symm
                rw [hfEq] at hfs
                exact hnoQ ⟨x', encodeFormula φ' ++ (fs'.map encodeFormula).flatten,
                  by simpa [List.append_assoc] using hfs⟩
        | tAnd =>
          exact hBinCase .tAnd FOFormula.and hplt htok (by decide) (fun _ _ => rfl)
            (fun f r hf => by
              cases f with
              | and φ₁ φ₂ =>
                simp only [encodeFormula_and, List.cons_append, List.cons.injEq] at hf
                exact ⟨φ₁, φ₂, by simpa [List.append_assoc] using hf.2⟩
              | cmp op _ _ _ => cases op <;> simp at hf
              | _ => simp at hf)
            (by rw [hcurT, htok]; rfl)
        | tOr =>
          exact hBinCase .tOr FOFormula.or hplt htok (by decide) (fun _ _ => rfl)
            (fun f r hf => by
              cases f with
              | or φ₁ φ₂ =>
                simp only [encodeFormula_or, List.cons_append, List.cons.injEq] at hf
                exact ⟨φ₁, φ₂, by simpa [List.append_assoc] using hf.2⟩
              | cmp op _ _ _ => cases op <;> simp at hf
              | _ => simp at hf)
            (by rw [hcurT, htok]; rfl)
        | tCmpEq | tCmpNeq | tCmpLe | tCmpNle =>
          let op : RelOp :=
            if tok = .tCmpEq then .eq
            else if tok = .tCmpNeq then .neq
            else if tok = .tCmpLe then .le
            else .nle
          have htokOp : HdrTok.ofRelOp op = tok := by simp [op, htok]
          by_cases hop : allowOp op = true
          · exact hBinCase tok (fun φ₁ φ₂ => FOFormula.cmp op hop φ₁ φ₂) hplt rfl
              (by rw [htok]; decide) (fun _ _ => by simp [htokOp])
              (fun f r hf => by
                cases f with
                | cmp op' _ φ₁ φ₂ =>
                  simp only [encodeFormula_cmp, List.cons_append, List.cons.injEq] at hf
                  exact ⟨φ₁, φ₂, by simpa [List.append_assoc] using hf.2⟩
                | _ => simp [htok] at hf)
              (by simp [op, htok] at hop; rw [hcurT, htok]; simp [hop])
          · have hw := SymProg.runs_write (.sym .flagErr) .stay Tpop pCur
            simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
            have hbr : formBranch allowOp (curAlpha toks pos) =
                SymProg.write (.sym .flagErr) .stay := by
              simp [op, htok] at hop; rw [hcurT, htok]; simp [hop]
            refine hFail (by
              rw [hbr]
              exact hw.mono_band (lo' := wSepPos) (hi' := hi)
                (by simp [pCur]; omega) (by simp [pCur, hi]; omega))
              (by simp [pCur]; omega) (by simp [hi]; omega) (Function.update_self _ _ _) ?_ ?_
            · have := Nat.mul_le_mul_right (5 * D + 30)
                (show 2 ≤ 2 * (toks.length - pos) + 2 by omega); omega
            · rintro ⟨fs, hflen, hfs⟩
              cases fs with
              | nil => simp at hflen
              | cons f fs' =>
                rw [hdropPos] at hfs; simp only [List.map_cons, List.flatten_cons] at hfs
                cases f with
                | cmp op' hop' _ _ =>
                  simp only [encodeFormula_cmp, List.cons_append, List.cons.injEq] at hfs
                  have hopEq : op' = op :=
                    HdrTok.ofRelOp_injective (hfs.1.symm.trans htokOp.symm)
                  subst hopEq; exact hop hop'
                | _ => simp [htok] at hfs
        | _ =>
          have hw := SymProg.runs_write (.sym .flagErr) .stay Tpop pCur
          simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
          refine hFail (by rw [hcurT, htok]; exact hw.mono_band (by omega) (by omega))
            (by omega) (by omega) (Function.update_self _ _ _) ?_ ?_
          · have := Nat.mul_le_mul_right (5 * D + 30)
              (show 2 ≤ 2 * (toks.length - pos) + 2 by omega); omega
          · rintro ⟨fs, hflen, hfs⟩
            cases fs with
            | nil => simp at hflen
            | cons f fs' =>
              rw [hdropPos] at hfs; simp only [List.map_cons, List.flatten_cons] at hfs
              cases f with
              | cmp op' _ _ _ => cases op' <;> simp [htok] at hfs
              | _ => simp [htok] at hfs
      · have hEq : pos = toks.length := by omega
        have hcurE : curAlpha toks pos = .sym .hdrEndCur := by simp [curAlpha_eq, hplt]
        have hw := SymProg.runs_write (.sym .flagErr) .stay Tpop pCur
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
        refine hFail (by rw [hcurE]; exact hw.mono_band (by omega) (by omega))
          (by omega) (by omega) (Function.update_self _ _ _) ?_ ?_
        · have := Nat.mul_le_mul_right (5 * D + 30)
            (show 2 ≤ 2 * (toks.length - pos) + 2 by omega); omega
        · rintro ⟨fs, hflen, hfs⟩
          cases fs with
          | nil => simp at hflen
          | cons f fs' =>
            rw [hEq, List.drop_length] at hfs
            simp only [List.map_cons, List.flatten_cons] at hfs
            exact encodeFormula_ne_nil f (List.append_eq_nil_iff.mp hfs.symm).1

/-! ### Part 4: Full Verification of `validateForm` and `validateHdr` -/

theorem runs_validateForm (allowOp : RelOp → Bool) {A : ℤ → MCAlpha}
    {toks rest3 : List HdrTok} {wSepPos : ℤ} {m posV posF : ℕ} {τ : RelVocab}
    (hH : HdrTape A toks wSepPos)
    (hposV : posV = 1 + m) (hposF_gt : posV + 1 + (encodeVocab τ).length + 1 < posF + 1)
    (hposF_lt : posF < toks.length)
    (hvocab : toks.drop posV = .vocabStart :: encodeVocab τ ++ .envStart ::
      toks.drop (posV + 1 + (encodeVocab τ).length + 1))
    (hnoV : ∀ k : ℕ, posV < k → (hk : k < posF + 1) → toks[k]'(by omega) ≠ .vocabStart)
    (hdropF : toks.drop posF = .formStart :: rest3) :
    let O : Set RelOp := {op | allowOp op = true}
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    let D := toks.length + 1
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ (2 * rest3.length + 3) * (5 * D + 30) ∧
      (validateForm allowOp).Runs A (wSepPos + 1 + (posF : ℤ)) AFin hFin wSepPos hi t ∧
      ((∃ φ : FOFormula τ O, rest3 = encodeFormula φ ∧ AFin = A ∧ hFin = wSepPos) ∨
       (wSepPos ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr ∧
        ¬ ∃ φ : FOFormula τ O, rest3 = encodeFormula φ)) := by
  dsimp only
  set O : Set RelOp := {op | allowOp op = true}
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  set hi := wSepPos + 2 * (toks.length : ℤ) + 4
  set D := toks.length + 1
  have hdrop1 : toks.drop (posF + 1) = rest3 := by
    have h1 : (toks.drop posF).drop 1 = rest3 := by rw [hdropF]; rfl
    simpa [List.drop_drop, Nat.add_comm] using h1
  have hlenR3 : rest3.length = toks.length - (posF + 1) := by
    have hl := congrArg List.length hdrop1; simp at hl; omega
  have hm0 : (SymProg.move .left).Runs A (wSepPos + 1 + (posF : ℤ)) A
      (wSepPos + 1 + ((posF + 1 : ℕ) : ℤ)) wSepPos hi 1 := by
    have hm := SymProg.runs_move .left A (wSepPos + 1 + (posF : ℤ))
    simp only [KTMShift.delta_left,
      show wSepPos + 1 + (posF : ℤ) + 1 = wSepPos + 1 + ((posF + 1 : ℕ) : ℤ) by omega] at hm
    exact hm.mono_band (by omega) (by omega)
  set A1 := Function.update A (wSepPos + 1 + ((posF + 1 : ℕ) : ℤ)) (curAlpha toks (posF + 1))
  have hs1 : setCur.Runs A (wSepPos + 1 + ((posF + 1 : ℕ) : ℤ))
      A1 (wSepPos + 1 + ((posF + 1 : ℕ) : ℤ)) wSepPos hi 2 := by
    by_cases hlt : posF + 1 < toks.length
    · have hc : A (wSepPos + 1 + ((posF + 1 : ℕ) : ℤ)) = .tok (toks[posF + 1]'hlt) false :=
        hH.htoks (posF + 1) hlt
      have hs := runs_setCur_tok A (wSepPos + 1 + ((posF + 1 : ℕ) : ℤ)) (toks[posF + 1]'hlt) hc
      have hca : curAlpha toks (posF + 1) = .tok (toks[posF + 1]'hlt) true := by
        simp [curAlpha_eq, hlt]
      rw [← hca] at hs; exact hs.mono_band (by omega) (by omega)
    · have hEq : posF + 1 = toks.length := by omega
      have hc : A (wSepPos + 1 + ((posF + 1 : ℕ) : ℤ)) = .sym .hdrEnd := by
        rw [show wSepPos + 1 + ((posF + 1 : ℕ) : ℤ) = hdrEndPos by simp [hdrEndPos, hEq]; omega]
        exact hH.hhdrEnd
      have hs := runs_setCur_hdrEnd A (wSepPos + 1 + ((posF + 1 : ℕ) : ℤ)) hc
      have hca : curAlpha toks (posF + 1) = .sym .hdrEndCur := by simp [curAlpha_eq, hlt]
      rw [← hca] at hs; exact hs.mono_band (by omega) (by omega)
  set dE := toks.length - (posF + 1)
  have hdE : wSepPos + 1 + ((posF + 1 : ℕ) : ℤ) + (dE : ℤ) = hdrEndPos := by
    simp [hdrEndPos, dE]; omega
  have hs2 : (SymProg.scanR (fun g => symEq (.sym .hdrEnd) g || symEq (.sym .hdrEndCur) g)).Runs
      A1 (wSepPos + 1 + ((posF + 1 : ℕ) : ℤ)) A1 hdrEndPos wSepPos hi (dE + 1) := by
    have hsc := SymProg.runs_scanR
      (fun g => symEq (.sym .hdrEnd) g || symEq (.sym .hdrEndCur) g)
      A1 (wSepPos + 1 + ((posF + 1 : ℕ) : ℤ)) dE
      (fun k hk => by
        dsimp only [A1]
        by_cases h0 : k = 0
        · subst h0; simp only [Nat.cast_zero, add_zero, Function.update_self]
          have hlt : posF + 1 < toks.length := by omega
          simp [curAlpha_eq, hlt]
        · rw [Function.update_of_ne (by omega),
            show wSepPos + 1 + ((posF + 1 : ℕ) : ℤ) + (k : ℤ) =
              wSepPos + 1 + ((posF + 1 + k : ℕ) : ℤ) by omega,
            hH.htoks (posF + 1 + k) (by omega)]; simp)
      (by
        rw [hdE]; dsimp only [A1]
        by_cases hlt : posF + 1 < toks.length
        · rw [Function.update_of_ne (by simp [hdrEndPos]; omega), hH.hhdrEnd]; simp
        · rw [show hdrEndPos = wSepPos + 1 + ((posF + 1 : ℕ) : ℤ) by simp [hdrEndPos]; omega,
            Function.update_self]; simp [curAlpha_eq, hlt])
    rw [hdE] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hs3 : (SymProg.move .left).Runs A1 hdrEndPos A1 (hdrEndPos + 1) wSepPos hi 1 := by
    have hm := SymProg.runs_move .left A1 hdrEndPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  have hs4 : (SymProg.writeList [.sym .qStart, .tok .uOne false, .sym .qEnd]).Runs A1
      (hdrEndPos + 1) (formTape A toks wSepPos (posF + 1) 1) (hdrEndPos + 1 + 3) wSepPos hi 3 := by
    have hw := SymProg.runs_writeList [.sym .qStart, .tok .uOne false, .sym .qEnd] A1
      (hdrEndPos + 1)
    have hft : tapePatch A1 (hdrEndPos + 1) [.sym .qStart, .tok .uOne false, .sym .qEnd] =
        formTape A toks wSepPos (posF + 1) 1 := by
      simp [formTape_eq, A1, hdrEndPos]; ring_nf
    rw [hft] at hw
    simpa using hw.mono_band (lo' := wSepPos) (hi' := hi) (by omega)
      (by simp [hdrEndPos, hi]; omega)
  have hs5 : (SymProg.move .right).Runs (formTape A toks wSepPos (posF + 1) 1) (hdrEndPos + 1 + 3)
      (formTape A toks wSepPos (posF + 1) 1) (hdrEndPos + 1 + 2) wSepPos hi 1 := by
    have hm := SymProg.runs_move .right (formTape A toks wSepPos (posF + 1) 1) (hdrEndPos + 1 + 3)
    simp only [KTMShift.delta_right,
      show hdrEndPos + 1 + 3 + -1 = hdrEndPos + 1 + 2 by omega] at hm
    exact hm.mono_band (by omega) (by omega)
  have hs6 : (SymProg.move .right).Runs (formTape A toks wSepPos (posF + 1) 1) (hdrEndPos + 1 + 2)
      (formTape A toks wSepPos (posF + 1) 1) (hdrEndPos + 1 + ((1 : ℕ) : ℤ)) wSepPos hi 1 := by
    have hm := SymProg.runs_move .right (formTape A toks wSepPos (posF + 1) 1) (hdrEndPos + 1 + 2)
    simp only [KTMShift.delta_right,
      show hdrEndPos + 1 + 2 + -1 = hdrEndPos + 1 + ((1 : ℕ) : ℤ) by omega] at hm
    exact hm.mono_band (by omega) (by omega)
  obtain ⟨AL, hL, tL, htL, hrunL, hresL⟩ :=
    runs_formLoop allowOp hH hposV hposF_gt (by omega) hvocab
      (2 * (toks.length - (posF + 1)) + 1) (posF + 1) 1 (le_refl _) (le_refl _) (by omega)
      (by omega) hnoV
  have htL' : tL ≤ (2 * (toks.length - (posF + 1)) + 2) * (5 * D + 30) := htL
  have hwrap : ∀ {AF : ℤ → MCAlpha} {hF : ℤ} {tI : ℕ},
      (SymProg.ite (symEq (.sym .flagErr))
        SymProg.nop
        ((SymProg.write MCAlpha.blank .left).seq <|
         (SymProg.write MCAlpha.blank .right).seq <|
         (SymProg.move .right).seq <|
         SymProg.ite (symEq (.sym .hdrEndCur))
           ((SymProg.write (.sym .hdrEnd) .stay).seq <|
            SymProg.scanL (symEq (.sym .wSep)))
           (SymProg.write (.sym .flagErr) .stay))).Runs AL hL AF hF wSepPos hi tI →
      (validateForm allowOp).Runs A (wSepPos + 1 + (posF : ℤ)) AF hF wSepPos hi
        (1 + (2 + (dE + 1 + (1 + (3 + (1 + (1 + (tL + tI)))))))) := fun hI =>
    hm0.seq (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hrunL.seq hI)))))))
  rcases hresL with ⟨posEnd, fs, hpe1, hpe2, hflen, hdp, rfl, rfl⟩ | ⟨hloE, hhiE, herrE, hno⟩
  · cases fs with
    | nil => simp at hflen
    | cons φ fs' =>
      cases fs' with
      | cons _ _ => simp at hflen
      | nil =>
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil] at hdp
        have hcellQ : formTape A toks wSepPos posEnd 0 (hdrEndPos + 1) = .sym .qStart := by
          dsimp only [formTape_eq]
          rw [show wSepPos + (toks.length : ℤ) + 2 = hdrEndPos + 1 by simp [hdrEndPos]; omega]
          simpa using tapePatch_apply_of_mem
            (Function.update A (wSepPos + 1 + (posEnd : ℤ)) (curAlpha toks posEnd))
            (hdrEndPos + 1) [.sym .qStart, .sym .qEnd] (k := 0) (by simp)
        set Bbase := Function.update A (wSepPos + 1 + (posEnd : ℤ)) (curAlpha toks posEnd)
        set C1 := Function.update (formTape A toks wSepPos posEnd 0) (hdrEndPos + 1) MCAlpha.blank
        have hc1 : (SymProg.write MCAlpha.blank .left).Runs (formTape A toks wSepPos posEnd 0)
            (hdrEndPos + 1) C1 (hdrEndPos + 2) wSepPos hi 1 := by
          have hw := SymProg.runs_write MCAlpha.blank .left (formTape A toks wSepPos posEnd 0)
            (hdrEndPos + 1)
          simp only [KTMShift.delta_left, show hdrEndPos + 1 + 1 = hdrEndPos + 2 by omega] at hw
          exact hw.mono_band (by omega) (by omega)
        have hC2eq : Function.update C1 (hdrEndPos + 2) MCAlpha.blank = Bbase := by
          funext i; dsimp only [C1, formTape_eq, Bbase]
          rw [show wSepPos + (toks.length : ℤ) + 2 = hdrEndPos + 1 by simp [hdrEndPos]; omega]
          by_cases h2 : i = hdrEndPos + 2
          · subst h2; rw [Function.update_self, Function.update_of_ne (by simp [hdrEndPos]; omega)]
            exact (hH.hbl _ (by omega)).symm
          · rw [Function.update_of_ne h2]
            by_cases h1 : i = hdrEndPos + 1
            · subst h1; rw [Function.update_self,
                Function.update_of_ne (by simp [hdrEndPos]; omega)]
              exact (hH.hbl _ (by omega)).symm
            · rw [Function.update_of_ne h1]
              by_cases hlt : i < hdrEndPos + 1
              · exact tapePatch_apply_of_lt _ _ _ hlt
              · exact tapePatch_apply_of_ge _ _ _ (by simp; omega)
        have hc2 : (SymProg.write MCAlpha.blank .right).Runs C1 (hdrEndPos + 2) Bbase
            (hdrEndPos + 1) wSepPos hi 1 := by
          have hw := SymProg.runs_write MCAlpha.blank .right C1 (hdrEndPos + 2)
          simp only [KTMShift.delta_right, hC2eq,
            show hdrEndPos + 2 + -1 = hdrEndPos + 1 by omega] at hw
          exact hw.mono_band (by omega) (by omega)
        have hc3 : (SymProg.move .right).Runs Bbase (hdrEndPos + 1) Bbase hdrEndPos
            wSepPos hi 1 := by
          have hm := SymProg.runs_move .right Bbase (hdrEndPos + 1)
          simp only [KTMShift.delta_right, show hdrEndPos + 1 + -1 = hdrEndPos by omega] at hm
          exact hm.mono_band (by omega) (by omega)
        by_cases hEnd : posEnd = toks.length
        · subst hEnd
          have hcellEC : Bbase hdrEndPos = .sym .hdrEndCur := by
            dsimp only [Bbase]
            rw [show wSepPos + 1 + (toks.length : ℤ) = hdrEndPos by simp [hdrEndPos]; omega,
              Function.update_self]; simp [curAlpha_eq]
          have hRestA : Function.update Bbase hdrEndPos (.sym .hdrEnd) = A := by
            funext i; dsimp only [Bbase]
            rw [show wSepPos + 1 + (toks.length : ℤ) = hdrEndPos by simp [hdrEndPos]; omega]
            by_cases hi1 : i = hdrEndPos
            · subst hi1; rw [Function.update_self, hH.hhdrEnd]
            · rw [Function.update_of_ne hi1, Function.update_of_ne hi1]
          have hc4a : (SymProg.write (.sym .hdrEnd) .stay).Runs Bbase hdrEndPos A hdrEndPos
              wSepPos hi 1 := by
            have hw := SymProg.runs_write (.sym .hdrEnd) .stay Bbase hdrEndPos
            simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hRestA] at hw
            exact hw.mono_band (by omega) (by omega)
          have hdW : hdrEndPos - ((toks.length + 1 : ℕ) : ℤ) = wSepPos := by omega
          have hc4b : (SymProg.scanL (symEq (.sym .wSep))).Runs A hdrEndPos A wSepPos
              wSepPos hi (toks.length + 2) := by
            have hsc := SymProg.runs_scanL (symEq (.sym .wSep)) A hdrEndPos (toks.length + 1)
              (fun k hk => by
                cases k with
                | zero => simp [hdrEndPos, hH.hhdrEnd]
                | succ k' =>
                  rw [show hdrEndPos - ((k' + 1 : ℕ) : ℤ) =
                      wSepPos + 1 + ((toks.length - (k' + 1) : ℕ) : ℤ) by simp [hdrEndPos]; omega,
                    hH.htoks (toks.length - (k' + 1)) (by omega)]; simp)
              (by rw [hdW, hH.hwSep]; simp)
            rw [hdW] at hsc; exact hsc.mono_band (by omega) (by omega)
          have hI2 := SymProg.runs_ite_true (symEq (.sym .hdrEndCur)) _
            (SymProg.write (.sym .flagErr) .stay) (by rw [hcellEC]; simp) (hc4a.seq hc4b)
          have hI1 := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
            (by rw [hcellQ]; simp)
            (hc1.seq (hc2.seq (hc3.seq (hI2.mono_band (by omega) (by omega)))))
          refine ⟨A, wSepPos, _, ?_, hwrap (hI1.mono_band (by omega) (by omega)),
            Or.inl ⟨φ, by rw [← hdrop1, hdp, List.drop_length, List.append_nil], rfl, rfl⟩⟩
          rw [hlenR3]
          dsimp only [dE, D] at *
          have hexp : (2 * (toks.length - (posF + 1)) + 3) * (5 * (toks.length + 1) + 30) =
              (2 * (toks.length - (posF + 1)) + 2) * (5 * (toks.length + 1) + 30) +
                (5 * (toks.length + 1) + 30) := by ring
          omega
        · have hcellNE : Bbase hdrEndPos = .sym .hdrEnd := by
            dsimp only [Bbase]
            rw [Function.update_of_ne (by simp [hdrEndPos]; omega), hH.hhdrEnd]
          have hw := SymProg.runs_write (.sym .flagErr) .stay Bbase hdrEndPos
          simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
          have hI2 := SymProg.runs_ite_false (symEq (.sym .hdrEndCur))
            ((SymProg.write (.sym .hdrEnd) .stay).seq (SymProg.scanL (symEq (.sym .wSep)))) _
            (by rw [hcellNE]; simp) hw
          have hI1 := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
            (by rw [hcellQ]; simp)
            (hc1.seq (hc2.seq (hc3.seq (hI2.mono_band (by omega) (by omega)))))
          refine ⟨Function.update Bbase hdrEndPos (.sym .flagErr), hdrEndPos, _, ?_,
            hwrap (hI1.mono_band (by omega) (by omega)),
            Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
          · rw [hlenR3]
            dsimp only [dE, D] at *
            have hexp : (2 * (toks.length - (posF + 1)) + 3) * (5 * (toks.length + 1) + 30) =
                (2 * (toks.length - (posF + 1)) + 2) * (5 * (toks.length + 1) + 30) +
                  (5 * (toks.length + 1) + 30) := by ring
            omega
          · rintro ⟨φ', hφ'⟩
            rw [← hdrop1, hdp] at hφ'
            have hnil := encodeFormula_prefix_tail φ φ' (toks.drop posEnd) [] (by simpa using hφ')
            have hl := congrArg List.length hnil; simp at hl; omega
  · have hI1 := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop
      ((SymProg.write MCAlpha.blank .left).seq <|
       (SymProg.write MCAlpha.blank .right).seq <|
       (SymProg.move .right).seq <|
       SymProg.ite (symEq (.sym .hdrEndCur))
         ((SymProg.write (.sym .hdrEnd) .stay).seq (SymProg.scanL (symEq (.sym .wSep))))
         (SymProg.write (.sym .flagErr) .stay))
      (by rw [herrE]; simp) (SymProg.runs_nop AL hL)
    refine ⟨AL, hL, _, ?_, hwrap (hI1.mono_band (by omega) (by omega)),
      Or.inr ⟨hloE, hhiE, herrE, ?_⟩⟩
    · rw [hlenR3]
      dsimp only [dE, D] at *
      have hexp : (2 * (toks.length - (posF + 1)) + 3) * (5 * (toks.length + 1) + 30) =
          (2 * (toks.length - (posF + 1)) + 2) * (5 * (toks.length + 1) + 30) +
            (5 * (toks.length + 1) + 30) := by ring
      omega
    · rintro ⟨φ, hφ⟩; exact hno ⟨[φ], rfl, by simp [hdrop1, hφ]⟩

/-- Total verification of `validateHdr allowOp` over `HdrTape A toks wSepPos` in `O(|toks|²)` time
and `O(|toks|)` space: restores `A` and lands at `wSepPos` iff `toks = encodeHdrBody τ m φ s`
with `0 < m` and `φ : FOFormula τ {op | allowOp op = true}`, else halts on `.flagErr`. -/
theorem runs_validateHdr_total (allowOp : RelOp → Bool) {A : ℤ → MCAlpha} {toks : List HdrTok}
    {wSepPos : ℤ} (hH : HdrTape A toks wSepPos) :
    let O : Set RelOp := {op | allowOp op = true}
    let hi := wSepPos + 2 * (toks.length : ℤ) + 4
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ (toks.length + 3) * (15 * toks.length + 120) ∧
      (validateHdr allowOp).Runs A wSepPos AFin hFin wSepPos hi t ∧
      ((∃ (m : ℕ) (τ : RelVocab) (φ : FOFormula τ O) (s : List (ℕ × Fin m)),
          0 < m ∧ toks = encodeHdrBody τ m φ s ∧ AFin = A ∧ hFin = wSepPos) ∨
       (wSepPos ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr ∧
        ¬ ∃ (m : ℕ) (τ : RelVocab) (φ : FOFormula τ O) (s : List (ℕ × Fin m)),
          0 < m ∧ toks = encodeHdrBody τ m φ s)) := by
  dsimp only
  set O : Set RelOp := {op | allowOp op = true}
  set hi := wSepPos + 2 * (toks.length : ℤ) + 4
  have hm0 : (SymProg.move .left).Runs A wSepPos A (wSepPos + 1) wSepPos hi 1 := by
    have hm := SymProg.runs_move .left A wSepPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  obtain ⟨AD, hD, tD, htD, hrunD, hresD⟩ := runs_validateDom hH
  have hrunD' := hrunD.mono_band (lo' := wSepPos) (hi' := hi) (by omega) (by omega)
  rcases hresD with ⟨m, rest1, hm, htoks1, hAD, hhD⟩ | ⟨hloD, hhiD, herrD, hnoD⟩
  · rw [hAD, hhD] at hrunD'
    set posV := 1 + m
    have hposV_lt : posV < toks.length := by
      have hl := congrArg List.length htoks1; simp [encodeUnary_eq_replicate] at hl; omega
    have hdropV : toks.drop posV = .vocabStart :: rest1 := by
      have hlen1 : (HdrTok.domStart :: encodeUnary m).length = posV := by
        simp [encodeUnary_eq_replicate, posV]; omega
      rw [htoks1, List.drop_append, hlen1, Nat.sub_self, List.drop_zero,
        ← hlen1, List.drop_length, List.nil_append]
    have hcellV : A (wSepPos + 1 + ((m + 1 : ℕ) : ℤ)) ≠ .sym .flagErr := by
      rw [show wSepPos + 1 + ((m + 1 : ℕ) : ℤ) = wSepPos + 1 + (posV : ℤ) by simp [posV]; omega,
        hH.htoks posV hposV_lt]; simp
    obtain ⟨AV, hV, tV, htV, hrunV, hresV⟩ := runs_validateVocab hH hposV_lt hdropV
    have hrunV' : validateVocab.Runs A (wSepPos + 1 + ((m + 1 : ℕ) : ℤ)) AV hV wSepPos hi tV := by
      rw [show wSepPos + 1 + ((m + 1 : ℕ) : ℤ) = wSepPos + 1 + (posV : ℤ) by simp [posV]; omega]
      exact hrunV.mono_band (by omega) (by omega)
    rcases hresV with ⟨τ, rest2, hrest1Eq, hAV, hhV⟩ | ⟨hloV, hhiV, herrV, hnoV⟩
    · rw [hAV, hhV] at hrunV'
      set posE := posV + (1 + (encodeVocab τ).length)
      have htoks2 : toks = (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
          .envStart :: rest2 := by
        rw [htoks1, hrest1Eq]; simp [List.append_assoc]
      have hposE_lt : posE < toks.length := by
        have hl := congrArg List.length htoks2; simp [encodeUnary_eq_replicate] at hl; omega
      have hpEeq : wSepPos + 1 + (posV : ℤ) + 1 + ((encodeVocab τ).length : ℤ) =
          wSepPos + 1 + (posE : ℤ) := by simp [posE]; omega
      rw [hpEeq] at hrunV'
      have hcellE : A (wSepPos + 1 + (posE : ℤ)) ≠ .sym .flagErr := by
        rw [hH.htoks posE hposE_lt]; simp
      obtain ⟨AE, hE, tE, htE, hrunE, hresE⟩ :=
        runs_validateEnv hH hm htoks2 (posE := posE) (by simp [posE, posV])
      have hrunE' := hrunE.mono_band (lo' := wSepPos) (hi' := hi) (by omega) (by omega)
      rcases hresE with ⟨s, rest3, hrest2Eq, hAE, hhE⟩ | ⟨hloE, hhiE, herrE, hnoE⟩
      · rw [hAE, hhE] at hrunE'
        set posF := posE + 1 + (encodeEnv s).length
        have htoks3 : toks = (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
            (.envStart :: encodeEnv s) ++ .formStart :: rest3 := by
          rw [htoks2, hrest2Eq]; simp [List.append_assoc]
        have hposF_lt : posF < toks.length := by
          have hl := congrArg List.length htoks3; simp [encodeUnary_eq_replicate] at hl; omega
        have hcellF : A (wSepPos + 1 + (posF : ℤ)) ≠ .sym .flagErr := by
          rw [hH.htoks posF hposF_lt]; simp
        have hvocabDrop : toks.drop posV = .vocabStart :: encodeVocab τ ++ .envStart ::
            toks.drop (posV + 1 + (encodeVocab τ).length + 1) := by
          have hlen2 : ((HdrTok.domStart :: encodeUnary m) ++
              (HdrTok.vocabStart :: encodeVocab τ) ++ [HdrTok.envStart]).length =
              posV + 1 + (encodeVocab τ).length + 1 := by
                simp [encodeUnary_eq_replicate, posV]; omega
          have hsub : toks = (HdrTok.domStart :: encodeUnary m) ++
              (HdrTok.vocabStart :: encodeVocab τ) ++ [HdrTok.envStart] ++ rest2 := by
            rw [htoks2]; simp [List.append_assoc]
          have hdropR2 : toks.drop (posV + 1 + (encodeVocab τ).length + 1) = rest2 := by
            rw [hsub, List.drop_append, hlen2, Nat.sub_self, List.drop_zero,
              ← hlen2, List.drop_length, List.nil_append]
          rw [hdropV, hrest1Eq, hdropR2]; rfl
        have hdropF : toks.drop posF = .formStart :: rest3 := by
          have hlenP : ((HdrTok.domStart :: encodeUnary m) ++
              (HdrTok.vocabStart :: encodeVocab τ) ++ (HdrTok.envStart :: encodeEnv s)).length =
              posF := by simp [encodeUnary_eq_replicate, posF, posE, posV]; omega
          rw [htoks3, List.drop_append, hlenP, Nat.sub_self, List.drop_zero,
            ← hlenP, List.drop_length, List.nil_append]
        have hnoVocabPref : ∀ k : ℕ, posV < k → (hk : k < posF + 1) →
            toks[k]'(by omega) ≠ .vocabStart := by
          intro k hk1 hk2
          set P := encodeVocab τ ++ (.envStart :: encodeEnv s) ++ [.formStart]
          have hlenP : P.length = posF - posV := by simp [P, posF, posE, posV]; omega
          have hsub : toks.drop (posV + 1) = P ++ rest3 := by
            have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]).length =
                posV + 1 := by simp [encodeUnary_eq_replicate, posV]; omega
            have ht' : toks = ((HdrTok.domStart :: encodeUnary m) ++ [HdrTok.vocabStart]) ++
                (P ++ rest3) := by rw [htoks3]; simp [P, List.append_assoc]
            rw [ht', List.drop_append, hlen1, Nat.sub_self, List.drop_zero,
              ← hlen1, List.drop_length, List.nil_append]
          have hmem : toks[k]'(by omega) ∈ P := by
            have hd : (toks.drop (posV + 1))[k - (posV + 1)]'(by simp; omega) =
                toks[posV + 1 + (k - (posV + 1))]'(by omega) := List.getElem_drop
            have hget2 : (P ++ rest3)[k - (posV + 1)]'(by simp; omega) =
                P[k - (posV + 1)]'(by omega) := List.getElem_append_left (by omega)
            have hEq : toks[k]'(by omega) = P[k - (posV + 1)]'(by omega) :=
              (Eq.trans (by congr 1; omega) hd.symm).trans (Eq.trans (by congr 1) hget2)
            rw [hEq]; exact List.getElem_mem _
          simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (hv | h | he) | h
          · rcases encodeVocab_mem_tokens hv with h | h <;> (rw [h]; decide)
          · rw [h]; decide
          · rcases encodeEnv_mem_tokens he with h | h | h <;> (rw [h]; decide)
          · rw [h]; decide
        obtain ⟨AF, hF, tF, htF, hrunF, hresF⟩ :=
          runs_validateForm allowOp hH (m := m) (by simp [posV])
            (by simp [posF, posE, posV]; omega) hposF_lt hvocabDrop hnoVocabPref hdropF
        have htotRun : (validateHdr allowOp).Runs A wSepPos AF hF wSepPos hi
            (1 + (tD + (tV + (tE + (tF + 1) + 1) + 1))) :=
          hm0.seq (runs_symSeqGuard_ok hrunD' hcellV
            (runs_symSeqGuard_ok hrunV' hcellE
              (runs_symSeqGuard_ok hrunE' hcellF hrunF (by omega) (by omega))
              (by omega) (by omega))
            (by omega) (by omega))
        have htTot : 1 + (tD + (tV + (tE + (tF + 1) + 1) + 1)) ≤
            (toks.length + 3) * (15 * toks.length + 120) := by
          have hr1 : rest1.length ≤ toks.length := by
            have hl := congrArg List.length htoks1; simp at hl; omega
          have hr2 : rest2.length ≤ toks.length := by
            have hl := congrArg List.length htoks2; simp at hl; omega
          have hr3 : rest3.length ≤ toks.length := by
            have hl := congrArg List.length htoks3; simp at hl; omega
          have htE' : tE ≤ (toks.length + 2) * (3 * toks.length + 30) :=
            htE.trans (Nat.mul_le_mul_right _ (by omega))
          have htF' : tF ≤ (2 * toks.length + 3) * (5 * (toks.length + 1) + 30) :=
            htF.trans (Nat.mul_le_mul_right _ (by omega))
          have hexp1 : (toks.length + 2) * (3 * toks.length + 30) +
              (2 * toks.length + 3) * (5 * (toks.length + 1) + 30) + 5 * toks.length + 30 =
              13 * (toks.length * toks.length) + 126 * toks.length + 195 := by ring
          have hexp2 : (toks.length + 3) * (15 * toks.length + 120) =
              15 * (toks.length * toks.length) + 165 * toks.length + 360 := by ring
          omega
        rcases hresF with ⟨φ, hrest3Eq, hAF, hhF⟩ | ⟨hloF, hhiF, herrF, hnoF⟩
        · refine ⟨AF, hF, _, htTot, htotRun,
            Or.inl ⟨m, τ, φ, s, hm, by rw [htoks3, hrest3Eq]; rfl, hAF, hhF⟩⟩
        · refine ⟨AF, hF, _, htTot, htotRun, Or.inr ⟨hloF, hhiF, herrF, ?_⟩⟩
          rintro ⟨m', τ', φ', s', _, heq⟩
          rw [htoks3, encodeHdrBody_eq] at heq
          simp only [List.append_assoc, List.cons_append, List.cons.injEq] at heq
          obtain ⟨hmEq, _, h1⟩ := encodeUnary_delim_inj (by decide) (by decide) heq.2
          subst hmEq
          obtain ⟨hτEq, h2⟩ := encodeVocab_envStart_inj (by simpa [List.append_assoc] using h1)
          subst hτEq
          obtain ⟨_, h3⟩ := encodeEnv_formStart_inj (by simpa [List.append_assoc] using h2)
          exact hnoF ⟨φ', h3⟩
      · have htotRun := hm0.seq (runs_symSeqGuard_ok hrunD' hcellV
          (runs_symSeqGuard_ok hrunV' hcellE
            (runs_symSeqGuard_err (P₂ := validateForm allowOp) hrunE' herrE (by omega) (by omega))
            (by omega) (by omega))
          (by omega) (by omega))
        refine ⟨AE, hE, _, ?_, htotRun, Or.inr ⟨by omega, by omega, herrE, ?_⟩⟩
        · have hr1 : rest1.length ≤ toks.length := by
            have hl := congrArg List.length htoks1; simp at hl; omega
          have hr2 : rest2.length ≤ toks.length := by
            have hl := congrArg List.length htoks2; simp at hl; omega
          have htE' : tE ≤ (toks.length + 2) * (3 * toks.length + 30) :=
            htE.trans (Nat.mul_le_mul_right _ (by omega))
          have hexp1 : (toks.length + 2) * (3 * toks.length + 30) + 5 * toks.length + 30 =
              3 * (toks.length * toks.length) + 41 * toks.length + 90 := by ring
          have hexp2 : (toks.length + 3) * (15 * toks.length + 120) =
              15 * (toks.length * toks.length) + 165 * toks.length + 360 := by ring
          omega
        · rintro ⟨m', τ', φ', s', _, heq⟩
          rw [htoks2, encodeHdrBody_eq] at heq
          simp only [List.append_assoc, List.cons_append, List.cons.injEq] at heq
          obtain ⟨hmEq, _, h1⟩ := encodeUnary_delim_inj (by decide) (by decide) heq.2
          subst hmEq
          obtain ⟨_, h2⟩ := encodeVocab_envStart_inj (by simpa [List.append_assoc] using h1)
          exact hnoE ⟨s', encodeFormula φ', by simpa [List.append_assoc] using h2⟩
    · have htotRun := hm0.seq (runs_symSeqGuard_ok hrunD' hcellV
        (runs_symSeqGuard_err (P₂ := symSeqGuard validateEnv (validateForm allowOp))
          hrunV' herrV (by omega) (by omega))
        (by omega) (by omega))
      refine ⟨AV, hV, _, ?_, htotRun, Or.inr ⟨by omega, by omega, herrV, ?_⟩⟩
      · have hr1 : rest1.length ≤ toks.length := by
          have hl := congrArg List.length htoks1; simp at hl; omega
        have hexp : (toks.length + 3) * (15 * toks.length + 120) =
            15 * (toks.length * toks.length) + 165 * toks.length + 360 := by ring
        omega
      · rintro ⟨m', τ', φ', s', _, heq⟩
        rw [htoks1, encodeHdrBody_eq] at heq
        simp only [List.append_assoc, List.cons_append, List.cons.injEq] at heq
        obtain ⟨_, _, h1⟩ := encodeUnary_delim_inj (by decide) (by decide) heq.2
        exact hnoV ⟨τ', encodeEnv s' ++ .formStart :: encodeFormula φ',
          by simpa [List.append_assoc] using h1⟩
  · have htotRun := hm0.seq (runs_symSeqGuard_err
      (P₂ := symSeqGuard validateVocab (symSeqGuard validateEnv (validateForm allowOp)))
      hrunD' herrD (by omega) (by omega))
    refine ⟨AD, hD, _, ?_, htotRun, Or.inr ⟨by omega, by omega, herrD, ?_⟩⟩
    · have hexp : (toks.length + 3) * (15 * toks.length + 120) =
          15 * (toks.length * toks.length) + 165 * toks.length + 360 := by ring
      omega
    · rintro ⟨m', τ', φ', s', hm', heq⟩
      rw [encodeHdrBody_eq] at heq
      exact hnoD ⟨m', encodeVocab τ' ++ .envStart :: encodeEnv s' ++
        .formStart :: encodeFormula φ', hm', by simpa [List.append_assoc] using heq⟩

end Papers.arxiv_2502_12939
