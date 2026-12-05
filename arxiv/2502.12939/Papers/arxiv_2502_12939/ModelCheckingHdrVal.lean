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

public import Papers.arxiv_2502_12939.SymProg
import Mathlib.Tactic.Linarith

/-!
# Header Prefix Validation (`validateDom`, `validateVocab`, `validateEnv`)

This module implements and verifies the first three header-validation phases over the post-Phase-0
symbolic layout `HdrTape A toks wSepPos`:

* `HdrTape A toks wSepPos` and `runs_scanUnary`.
* `validateDom`: validates `.domStart, uOne^m (m ≥ 1), .vocabStart`.
* `validateVocab`: validates `encodeVocab τ ++ [.envStart]`.
* `validateEnv`: validates `encodeEnv s ++ [.formStart]` (checking every assigned value `< m`).
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Header-Tape Predicate and List-Parsing Helpers -/

/-- Symbolic view of the post-Phase-0 header segment `[wSepPos .. ∞)`. -/
structure HdrTape (A : ℤ → MCAlpha) (toks : List HdrTok) (wSepPos : ℤ) : Prop where
  hwSep : A wSepPos = .sym .wSep
  hnoEnd : ∀ t ∈ toks, t ≠ .endHdr
  htoks : ∀ k : ℕ, (hk : k < toks.length) →
    A (wSepPos + 1 + (k : ℤ)) = .tok (toks[k]'hk) false
  hhdrEnd : A (wSepPos + (toks.length : ℤ) + 1) = .sym .hdrEnd
  hbl : ∀ i : ℤ, wSepPos + (toks.length : ℤ) + 1 < i → A i = MCAlpha.blank

/-- Split off the maximal leading run of `.uOne` tokens from a token list. -/
def splitUnary : List HdrTok → ℕ × List HdrTok
  | .uOne :: ts =>
    let r := splitUnary ts
    (r.1 + 1, r.2)
  | ts => (0, ts)

theorem splitUnary_spec (l : List HdrTok) :
    l = encodeUnary (splitUnary l).1 ++ (splitUnary l).2 ∧
    ∀ t r, (splitUnary l).2 = t :: r → t ≠ .uOne := by
  induction l with
  | nil => simp [splitUnary, encodeUnary_eq_replicate]
  | cons x xs ih =>
    cases x <;> simp only [splitUnary, encodeUnary_eq_replicate, List.replicate_zero,
      List.nil_append,
      List.replicate_succ, List.cons_append]
    case uOne =>
      refine ⟨congrArg (HdrTok.uOne :: ·) ih.1, ih.2⟩
    all_goals exact ⟨by simp, fun t r h => by cases h; decide⟩

theorem splitUnary_length (l : List HdrTok) :
    (splitUnary l).1 + (splitUnary l).2.length = l.length := by
  have h := congrArg List.length (splitUnary_spec l).1
  simp only [List.length_append, encodeUnary_length] at h
  omega

/-- Scan rightward past all `.uOne` tokens starting at index `pos` in a `HdrTape`. -/
theorem runs_scanUnary {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    (hH : HdrTape A toks wSepPos) (pos : ℕ) (hpos : pos ≤ toks.length) :
    let u := (splitUnary (toks.drop pos)).1
    let rem := (splitUnary (toks.drop pos)).2
    (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).Runs A
      (wSepPos + 1 + (pos : ℤ)) A (wSepPos + 1 + ((pos + u : ℕ) : ℤ))
      (wSepPos + 1 + (pos : ℤ)) (wSepPos + 1 + ((pos + u : ℕ) : ℤ)) (u + 1) ∧
    toks.drop pos = encodeUnary u ++ rem ∧
    toks.drop (pos + u) = rem ∧
    pos + u ≤ toks.length ∧
    (∀ t r, rem = t :: r → t ≠ .uOne) := by
  set u := (splitUnary (toks.drop pos)).1
  set rem := (splitUnary (toks.drop pos)).2
  obtain ⟨hsp, hne⟩ := splitUnary_spec (toks.drop pos)
  have hlen := splitUnary_length (toks.drop pos)
  have hpu : pos + u ≤ toks.length := by simp at hlen; omega
  have hdrop : toks.drop (pos + u) = rem := by
    have hsp' : toks.drop pos = encodeUnary u ++ rem := hsp
    have h1 : (toks.drop pos).drop u = rem := by
      rw [hsp', List.drop_append_of_le_length (by simp [encodeUnary_eq_replicate])]
      simp [encodeUnary_eq_replicate]
    rw [List.drop_drop] at h1
    exact h1
  have hsc : (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).Runs A
      (wSepPos + 1 + (pos : ℤ)) A (wSepPos + 1 + ((pos + u : ℕ) : ℤ))
      (wSepPos + 1 + (pos : ℤ)) (wSepPos + 1 + ((pos + u : ℕ) : ℤ)) (u + 1) := by
    have hr := SymProg.runs_scanR (fun g => !symEq (.tok .uOne false) g) A
      (wSepPos + 1 + (pos : ℤ)) u
      (fun k hk => by
        have heq : wSepPos + 1 + (pos : ℤ) + (k : ℤ) = wSepPos + 1 + ((pos + k : ℕ) : ℤ) := by
          omega
        rw [heq, hH.htoks (pos + k) (by omega)]
        have hget : toks[pos + k]'(by omega) = .uOne := by
          have hd : (toks.drop pos)[k]'(by simp; omega) = toks[pos + k]'(by omega) :=
            List.getElem_drop
          rw [← hd]
          have hget2 : (encodeUnary u ++ rem)[k]'(by simp; omega) = .uOne := by
            rw [List.getElem_append_left (by simp [hk])]
            simp [encodeUnary_eq_replicate]
          exact Eq.trans (by congr 1) hget2
        rw [hget]; simp)
      (by
        have heq : wSepPos + 1 + (pos : ℤ) + (u : ℤ) = wSepPos + 1 + ((pos + u : ℕ) : ℤ) := by
          omega
        rw [heq]
        by_cases hlt : pos + u < toks.length
        · rw [hH.htoks (pos + u) hlt]
          have hremCons : rem = toks[pos + u]'hlt :: toks.drop (pos + u + 1) := by
            rw [← hdrop, List.drop_eq_getElem_cons hlt]
          have hnt := hne (toks[pos + u]'hlt) _ hremCons
          have hneA : MCAlpha.tok (toks[pos + u]'hlt) false ≠ .tok .uOne false :=
            fun hc => hnt (MCAlpha.tok.inj hc).1
          simp [symEq_of_ne hneA]
        · have heqE : wSepPos + 1 + ((pos + u : ℕ) : ℤ) =
              wSepPos + (toks.length : ℤ) + 1 := by omega
          rw [heqE, hH.hhdrEnd]; simp)
    have heq : wSepPos + 1 + (pos : ℤ) + (u : ℤ) = wSepPos + 1 + ((pos + u : ℕ) : ℤ) := by omega
    rwa [heq] at hr
  exact ⟨hsc, hsp, hdrop, hpu, hne⟩

theorem encodeVocab_mem_tokens {τ : RelVocab} {t : HdrTok} (ht : t ∈ encodeVocab τ) :
    t = .relTok ∨ t = .uOne := by
  simp only [encodeVocab_eq, List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at ht
  rcases ht with ⟨_, ⟨R, rfl⟩, ht'⟩
  rcases List.mem_cons.mp ht' with rfl | hu
  · exact Or.inl rfl
  · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu; exact Or.inr hu.2

theorem encodeEnv_mem_tokens {m : ℕ} {s : List (ℕ × Fin m)} {t : HdrTok} (ht : t ∈ encodeEnv s) :
    t = .bindTok ∨ t = .valTok ∨ t = .uOne := by
  simp only [encodeEnv_eq, List.mem_flatten, List.mem_map] at ht
  rcases ht with ⟨_, ⟨p, _, rfl⟩, ht'⟩
  rcases List.mem_cons.mp ht' with rfl | h1
  · exact Or.inl rfl
  · rcases List.mem_append.mp h1 with hu1 | h2
    · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu1; exact Or.inr (Or.inr hu1.2)
    · rcases List.mem_cons.mp h2 with rfl | hu2
      · exact Or.inr (Or.inl rfl)
      · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu2; exact Or.inr (Or.inr hu2.2)

private theorem encodeVocab_list (arities : List ℕ) :
    let τ : RelVocab := ⟨arities.length, fun R => arities[R.val]'R.isLt⟩
    encodeVocab τ = (arities.map fun a => .relTok :: encodeUnary a).flatten := by
  dsimp only [encodeVocab_eq]
  congr 1
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp

private theorem vocab_delim_eq {l₁ l₂ : List ℕ} {d₁ d₂ : HdrTok} {r₁ r₂ : List HdrTok}
    (hd₁ : d₁ ≠ .relTok ∧ (l₁ ≠ [] → d₁ ≠ .uOne))
    (hd₂ : d₂ ≠ .relTok ∧ d₂ ≠ .uOne)
    (h : (l₁.map fun a => HdrTok.relTok :: encodeUnary a).flatten ++ d₁ :: r₁ =
         (l₂.map fun a => HdrTok.relTok :: encodeUnary a).flatten ++ d₂ :: r₂) :
    d₁ = d₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp only [List.map_nil, List.flatten_nil, List.nil_append, List.cons.injEq] at h
             exact h.1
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
            (l.map fun x => HdrTok.relTok :: encodeUnary x).flatten ++ d :: r = d' :: r' := by
        cases l with
        | nil => exact ⟨d, r, hdu, by simp⟩
        | cons x xs =>
          exact ⟨.relTok, encodeUnary x ++ (xs.map fun y => .relTok :: encodeUnary y).flatten ++
            d :: r, by decide, by simp [List.append_assoc]⟩
      obtain ⟨d₁', r₁', hd₁', ht₁⟩ := hhd l₁ d₁ r₁ hd1u
      obtain ⟨d₂', r₂', hd₂', ht₂⟩ := hhd l₂ d₂ r₂ hd₂.2
      have h' := h.2
      rw [ht₁, ht₂] at h'
      obtain ⟨_, hdd, hrest⟩ := encodeUnary_delim_inj hd₁' hd₂' h'
      have hnext : (l₁.map fun x => HdrTok.relTok :: encodeUnary x).flatten ++ d₁ :: r₁ =
          (l₂.map fun x => HdrTok.relTok :: encodeUnary x).flatten ++ d₂ :: r₂ := by
        rw [ht₁, ht₂, hdd, hrest]
      exact ih ⟨hd₁.1, fun _ => hd1u⟩ hnext

private theorem env_delim_eq {m : ℕ} {s₁ s₂ : List (ℕ × Fin m)} {d₁ d₂ : HdrTok}
    {r₁ r₂ : List HdrTok}
    (hd₁ : d₁ ≠ .bindTok ∧ (s₁ ≠ [] → d₁ ≠ .uOne))
    (hd₂ : d₂ ≠ .bindTok ∧ d₂ ≠ .uOne)
    (h : encodeEnv s₁ ++ d₁ :: r₁ = encodeEnv s₂ ++ d₂ :: r₂) :
    d₁ = d₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => simp only [encodeEnv_eq, List.map_nil, List.flatten_nil, List.nil_append,
               List.cons.injEq] at h
             exact h.1
    | cons p₂ s₂ =>
      simp only [encodeEnv_eq, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
        List.flatten_cons, List.append_assoc, List.cons_append, List.cons.injEq] at h
      exact False.elim (hd₁.1 h.1)
  | cons p₁ s₁ ih =>
    cases s₂ with
    | nil =>
      simp only [encodeEnv_eq, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
        List.flatten_cons, List.append_assoc, List.cons_append, List.cons.injEq] at h
      exact False.elim (hd₂.1 h.1.symm)
    | cons p₂ s₂ =>
      simp only [encodeEnv_eq, List.map_cons, List.flatten_cons, List.append_assoc,
        List.cons_append,
        List.cons.injEq] at h
      obtain ⟨_, _, hrest1⟩ := encodeUnary_delim_inj (by decide) (by decide) h.2
      have hd1u : d₁ ≠ .uOne := hd₁.2 (by simp)
      have hhd (s : List (ℕ × Fin m)) (d : HdrTok) (r : List HdrTok) (hdu : d ≠ .uOne) :
          ∃ d' r', d' ≠ .uOne ∧ encodeEnv s ++ d :: r = d' :: r' := by
        cases s with
        | nil => exact ⟨d, r, hdu, by simp [encodeEnv_eq]⟩
        | cons p ps =>
          exact ⟨.bindTok, encodeUnary p.1 ++ .valTok :: encodeUnary p.2.val ++
            encodeEnv ps ++ d :: r, by decide, by simp [encodeEnv_eq, List.append_assoc]⟩
      obtain ⟨d₁', r₁', hd₁', ht₁⟩ := hhd s₁ d₁ r₁ hd1u
      obtain ⟨d₂', r₂', hd₂', ht₂⟩ := hhd s₂ d₂ r₂ hd₂.2
      change encodeUnary p₁.2.val ++ (encodeEnv s₁ ++ d₁ :: r₁) =
        encodeUnary p₂.2.val ++ (encodeEnv s₂ ++ d₂ :: r₂) at hrest1
      rw [ht₁, ht₂] at hrest1
      obtain ⟨_, hdd, hrest2⟩ := encodeUnary_delim_inj hd₁' hd₂' hrest1
      have hnext : encodeEnv s₁ ++ d₁ :: r₁ = encodeEnv s₂ ++ d₂ :: r₂ := by
        rw [ht₁, ht₂, hdd, hrest2]
      exact ih ⟨hd₁.1, fun _ => hd1u⟩ hnext

/-! ### Part 2: Domain, Vocabulary, and Environment Validators -/

/-- Phase 1 of `validateHdr`: validate `.domStart, uOne^m (m ≥ 1), .vocabStart`, landing at
`.vocabStart` on success or `.flagErr` on failure. -/
def validateDom : SymProg MCAlpha :=
  SymProg.ite (symEq (.tok .domStart false))
    ((SymProg.move .left).seq <|
     SymProg.ite (symEq (.tok .uOne false))
       ((SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
        SymProg.ite (symEq (.tok .vocabStart false))
          SymProg.nop
          (SymProg.write (.sym .flagErr) .stay))
       (SymProg.write (.sym .flagErr) .stay))
    (SymProg.write (.sym .flagErr) .stay)

theorem runs_validateDom {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ}
    (hH : HdrTape A toks wSepPos) :
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ toks.length + 8 ∧
      validateDom.Runs A (wSepPos + 1) AFin hFin
        (wSepPos + 1) (wSepPos + (toks.length : ℤ) + 1) t ∧
      ((∃ (m : ℕ) (rest : List HdrTok), 0 < m ∧
          toks = (.domStart :: encodeUnary m) ++ .vocabStart :: rest ∧
          AFin = A ∧ hFin = wSepPos + 1 + ((m + 1 : ℕ) : ℤ)) ∨
       (wSepPos + 1 ≤ hFin ∧ hFin ≤ wSepPos + (toks.length : ℤ) + 1 ∧
        AFin hFin = .sym .flagErr ∧
        ¬ ∃ (m : ℕ) (rest : List HdrTok), 0 < m ∧
          toks = (.domStart :: encodeUnary m) ++ .vocabStart :: rest)) := by
  set lo := wSepPos + 1
  cases toks with
  | nil =>
    have hcell : A lo = .sym .hdrEnd := by simpa [lo] using hH.hhdrEnd
    have hw := SymProg.runs_write (.sym .flagErr) .stay A lo
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    refine ⟨Function.update A lo (.sym .flagErr), lo, 2, by simp, ?_,
      Or.inr ⟨le_refl _, by simp [lo], Function.update_self _ _ _,
        fun ⟨_, _, _, h⟩ => by simp at h⟩⟩
    exact (SymProg.runs_ite_false (symEq (.tok .domStart false)) _ _
      (by rw [hcell]; simp) hw).mono_band (by simp [lo]) (by simp [lo])
  | cons t0 ts =>
    set hi := wSepPos + ((t0 :: ts).length : ℤ) + 1
    have hcell0 : A lo = .tok t0 false := by
      have h0 := hH.htoks 0 (by simp); simpa [lo] using h0
    by_cases ht0 : t0 = .domStart
    · subst ht0
      have hm1 : (SymProg.move .left).Runs A lo A (lo + 1) lo hi 1 := by
        have hm := SymProg.runs_move .left A lo
        simp only [KTMShift.delta_left] at hm
        exact hm.mono_band (by omega) (by simp [lo, hi])
      cases ts with
      | nil =>
        have hcell1 : A (lo + 1) = .sym .hdrEnd := by
          have heq : lo + 1 = wSepPos + (([HdrTok.domStart].length : ℕ) : ℤ) + 1 := by
            simp [lo]
          rw [heq]; exact hH.hhdrEnd
        have hw := SymProg.runs_write (.sym .flagErr) .stay A (lo + 1)
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
        have hI2 := SymProg.runs_ite_false (symEq (.tok .uOne false))
          ((SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
           SymProg.ite (symEq (.tok .vocabStart false)) SymProg.nop
             (SymProg.write (.sym .flagErr) .stay))
          _ (by rw [hcell1]; simp) hw
        have hI1 := SymProg.runs_ite_true (symEq (.tok .domStart false)) _
          (SymProg.write (.sym .flagErr) .stay) (by rw [hcell0]; simp)
          (hm1.seq (hI2.mono_band (by simp [lo]) (by simp [lo, hi])))
        refine ⟨Function.update A (lo + 1) (.sym .flagErr), lo + 1, _, by simp,
          hI1.mono_band (by omega) (by omega),
          Or.inr ⟨by omega, by simp [lo, hi], Function.update_self _ _ _, ?_⟩⟩
        rintro ⟨m, rest, hm, h⟩
        have hl := congrArg List.length h
        simp [encodeUnary_eq_replicate] at hl
      | cons t1 ts1 =>
        have hcell1 : A (lo + 1) = .tok t1 false := by
          have h1 := hH.htoks 1 (by simp)
          have heq : lo + 1 = wSepPos + 1 + ((1 : ℕ) : ℤ) := by simp [lo]
          rw [heq]; exact h1
        by_cases ht1 : t1 = .uOne
        · subst ht1
          obtain ⟨hsc, hsp, hdrop, hpu, hne⟩ := runs_scanUnary hH 1 (by simp)
          set m := (splitUnary ((HdrTok.domStart :: .uOne :: ts1).drop 1)).1
          set rem := (splitUnary ((HdrTok.domStart :: .uOne :: ts1).drop 1)).2
          have hmPos : 0 < m := by
            simp only [m, List.drop_succ_cons, List.drop_zero, splitUnary]; omega
          have htoksEq : (HdrTok.domStart :: .uOne :: ts1) =
              (.domStart :: encodeUnary m) ++ rem := by
            simp only [List.cons_append]
            exact congrArg (HdrTok.domStart :: ·) (by simpa [m, rem] using hsp)
          have hposEq : wSepPos + 1 + ((1 + m : ℕ) : ℤ) = wSepPos + 1 + ((m + 1 : ℕ) : ℤ) := by
            omega
          have hlo1 : wSepPos + 1 + ((1 : ℕ) : ℤ) = lo + 1 := by simp [lo]
          rw [hlo1] at hsc
          have hmLe : 1 + m ≤ (HdrTok.domStart :: .uOne :: ts1).length := hpu
          cases hrem : rem with
          | nil =>
            have hlen : 1 + m = (HdrTok.domStart :: .uOne :: ts1).length := by
              have hl := congrArg List.length htoksEq
              simp [hrem, encodeUnary_eq_replicate] at hl ⊢
              omega
            have hcellE : A (wSepPos + 1 + ((1 + m : ℕ) : ℤ)) = .sym .hdrEnd := by
              have heq : wSepPos + 1 + ((1 + m : ℕ) : ℤ) = hi := by
                simp only [hi]; omega
              rw [heq]; exact hH.hhdrEnd
            have hw := SymProg.runs_write (.sym .flagErr) .stay A
              (wSepPos + 1 + ((1 + m : ℕ) : ℤ))
            simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
            have hI3 := SymProg.runs_ite_false (symEq (.tok .vocabStart false)) SymProg.nop _
              (by rw [hcellE]; simp) hw
            have hI2 := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
              (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp)
              ((hsc.mono_band (lo' := lo) (hi' := hi) (by simp [lo])
                (by simp only [hi]; omega)).seq
                (hI3.mono_band (by simp [lo]; omega) (by simp only [hi]; omega)))
            have hI1 := SymProg.runs_ite_true (symEq (.tok .domStart false)) _
              (SymProg.write (.sym .flagErr) .stay) (by rw [hcell0]; simp)
              (hm1.seq (hI2.mono_band (by omega) (by omega)))
            refine ⟨Function.update A (wSepPos + 1 + ((1 + m : ℕ) : ℤ)) (.sym .flagErr),
              wSepPos + 1 + ((1 + m : ℕ) : ℤ), _, by omega,
              hI1.mono_band (by omega) (by omega),
              Or.inr ⟨by omega, by simp only [hi]; omega, Function.update_self _ _ _, ?_⟩⟩
            rintro ⟨m', rest', _, heq⟩
            rw [hrem, List.append_nil] at htoksEq
            rw [htoksEq] at heq
            simp only [List.cons_append, List.cons.injEq] at heq
            have hmem : HdrTok.vocabStart ∈ encodeUnary m := by rw [heq.2]; simp
            rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; cases hmem.2
          | cons td rem' =>
            have hlt : 1 + m < (HdrTok.domStart :: .uOne :: ts1).length := by
              have hl := congrArg List.length htoksEq
              simp [hrem, encodeUnary_eq_replicate] at hl ⊢
              omega
            have hgetd : (HdrTok.domStart :: .uOne :: ts1)[1 + m]'hlt = td := by
              have hd := List.drop_eq_getElem_cons hlt
              rw [hdrop, hrem] at hd; exact (List.cons.inj hd).1.symm
            have hcelld : A (wSepPos + 1 + ((1 + m : ℕ) : ℤ)) = .tok td false := by
              rw [hH.htoks (1 + m) hlt, hgetd]
            by_cases htd : td = .vocabStart
            · subst htd
              have hI3 := SymProg.runs_ite_true (symEq (.tok .vocabStart false)) SymProg.nop
                (SymProg.write (.sym .flagErr) .stay)
                (by rw [hcelld]; simp) (SymProg.runs_nop A _)
              have hI2 := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
                (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp)
                ((hsc.mono_band (lo' := lo) (hi' := hi) (by simp [lo])
                  (by simp only [hi]; omega)).seq
                  (hI3.mono_band (by simp [lo]; omega) (by simp only [hi]; omega)))
              have hI1 := SymProg.runs_ite_true (symEq (.tok .domStart false)) _
                (SymProg.write (.sym .flagErr) .stay) (by rw [hcell0]; simp)
                (hm1.seq (hI2.mono_band (by omega) (by omega)))
              rw [hrem] at htoksEq
              exact ⟨A, wSepPos + 1 + ((1 + m : ℕ) : ℤ), _, by omega,
                hI1.mono_band (by omega) (by omega),
                Or.inl ⟨m, rem', hmPos, htoksEq, rfl, hposEq⟩⟩
            · have hneA : MCAlpha.tok td false ≠ .tok .vocabStart false :=
                fun hc => htd (MCAlpha.tok.inj hc).1
              have hw := SymProg.runs_write (.sym .flagErr) .stay A
                (wSepPos + 1 + ((1 + m : ℕ) : ℤ))
              simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
              have hI3 := SymProg.runs_ite_false (symEq (.tok .vocabStart false)) SymProg.nop _
                (by rw [hcelld]; exact symEq_of_ne hneA) hw
              have hI2 := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
                (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp)
                ((hsc.mono_band (lo' := lo) (hi' := hi) (by simp [lo])
                  (by simp only [hi]; omega)).seq
                  (hI3.mono_band (by simp [lo]; omega) (by simp only [hi]; omega)))
              have hI1 := SymProg.runs_ite_true (symEq (.tok .domStart false)) _
                (SymProg.write (.sym .flagErr) .stay) (by rw [hcell0]; simp)
                (hm1.seq (hI2.mono_band (by omega) (by omega)))
              refine ⟨Function.update A (wSepPos + 1 + ((1 + m : ℕ) : ℤ)) (.sym .flagErr),
                wSepPos + 1 + ((1 + m : ℕ) : ℤ), _, by omega,
                hI1.mono_band (by omega) (by omega),
                Or.inr ⟨by omega, by simp only [hi]; omega, Function.update_self _ _ _, ?_⟩⟩
              rintro ⟨m', rest', _, heq⟩
              rw [hrem] at htoksEq; rw [htoksEq] at heq
              simp only [List.cons_append, List.cons.injEq] at heq
              have hnd : td ≠ .uOne := hne td rem' hrem
              obtain ⟨_, hdeq, _⟩ := encodeUnary_delim_inj hnd (by decide) heq.2
              exact htd hdeq
        · have hneA : MCAlpha.tok t1 false ≠ .tok .uOne false :=
            fun hc => ht1 (MCAlpha.tok.inj hc).1
          have hw := SymProg.runs_write (.sym .flagErr) .stay A (lo + 1)
          simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
          have hI2 := SymProg.runs_ite_false (symEq (.tok .uOne false))
            ((SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
             SymProg.ite (symEq (.tok .vocabStart false)) SymProg.nop
               (SymProg.write (.sym .flagErr) .stay))
            _ (by rw [hcell1]; exact symEq_of_ne hneA) hw
          have hI1 := SymProg.runs_ite_true (symEq (.tok .domStart false)) _
            (SymProg.write (.sym .flagErr) .stay) (by rw [hcell0]; simp)
            (hm1.seq (hI2.mono_band (by simp [lo]) (by simp [lo, hi]; omega)))
          refine ⟨Function.update A (lo + 1) (.sym .flagErr), lo + 1, _, by simp,
            hI1.mono_band (by omega) (by omega),
            Or.inr ⟨by omega, by simp [lo, hi]; omega, Function.update_self _ _ _, ?_⟩⟩
          rintro ⟨m, rest, hm, heq⟩
          cases m with
          | zero => omega
          | succ m' =>
            simp only [encodeUnary_eq_replicate, List.replicate_succ, List.cons_append,
              List.cons.injEq] at heq
            exact ht1 heq.2.1
    · have hneA : MCAlpha.tok t0 false ≠ .tok .domStart false :=
        fun hc => ht0 (MCAlpha.tok.inj hc).1
      have hw := SymProg.runs_write (.sym .flagErr) .stay A lo
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
      refine ⟨Function.update A lo (.sym .flagErr), lo, 2, by simp, ?_,
        Or.inr ⟨le_refl _, by simp [lo, hi]; omega, Function.update_self _ _ _, ?_⟩⟩
      · exact (SymProg.runs_ite_false (symEq (.tok .domStart false)) _ _
          (by rw [hcell0]; exact symEq_of_ne hneA) hw).mono_band
          (by omega) (by simp [lo, hi]; omega)
      · rintro ⟨m, rest, _, heq⟩
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ht0 heq.1

/-- Phase 2 of `validateHdr`: starting at `.vocabStart`, validate `encodeVocab τ ++ [.envStart]`
and land at `.envStart` (or write `.flagErr`). -/
def validateVocab : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .relTok false))
    ((SymProg.move .left).seq <|
     SymProg.scanR (fun g => !symEq (.tok .uOne false) g))).seq <|
  SymProg.ite (symEq (.tok .envStart false))
    SymProg.nop
    (SymProg.write (.sym .flagErr) .stay)

theorem runs_validateVocab {A : ℤ → MCAlpha} {toks rest1 : List HdrTok} {wSepPos : ℤ}
    {posV : ℕ} (hH : HdrTape A toks wSepPos) (hposV : posV < toks.length)
    (hdrop : toks.drop posV = .vocabStart :: rest1) :
    let lo := wSepPos + 1 + (posV : ℤ)
    let hi := wSepPos + (toks.length : ℤ) + 1
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ 4 * rest1.length + 8 ∧
      validateVocab.Runs A lo AFin hFin lo hi t ∧
      ((∃ (τ : RelVocab) (rest2 : List HdrTok),
          rest1 = encodeVocab τ ++ .envStart :: rest2 ∧
          AFin = A ∧ hFin = lo + 1 + ((encodeVocab τ).length : ℤ)) ∨
       (lo ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr ∧
        ¬ ∃ (τ : RelVocab) (rest2 : List HdrTok),
          rest1 = encodeVocab τ ++ .envStart :: rest2)) := by
  dsimp only
  set lo := wSepPos + 1 + (posV : ℤ)
  set hi := wSepPos + (toks.length : ℤ) + 1
  have hm0 : (SymProg.move .left).Runs A lo A (lo + 1) lo hi 1 := by
    have hm := SymProg.runs_move .left A lo
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  have hdrop1 : toks.drop (posV + 1) = rest1 := by
    have h1 : (toks.drop posV).drop 1 = rest1 := by rw [hdrop]; rfl
    simpa [List.drop_drop, Nat.add_comm] using h1
  have hlenR1 : posV + 1 + rest1.length = toks.length := by
    have hl := congrArg List.length hdrop1; simp at hl; omega
  have hLoop : ∀ (n : ℕ) (p : ℕ) (rem : List HdrTok),
      rem.length ≤ n → p + rem.length = toks.length → toks.drop p = rem →
      posV + 1 ≤ p →
      ∃ (arities : List ℕ) (rem' : List HdrTok) (tL : ℕ),
        tL ≤ 3 * rem.length + 1 ∧
        rem = (arities.map fun a => .relTok :: encodeUnary a).flatten ++ rem' ∧
        (∀ r, rem' = .relTok :: r → False) ∧
        (arities ≠ [] → ∀ r, rem' = .uOne :: r → False) ∧
        (SymProg.loop (symEq (.tok .relTok false))
          ((SymProg.move .left).seq <|
           SymProg.scanR (fun g => !symEq (.tok .uOne false) g))).Runs
          A (wSepPos + 1 + (p : ℤ)) A
          (wSepPos + 1 +
            ((p + (arities.map fun a => .relTok :: encodeUnary a).flatten.length : ℕ) : ℤ))
          lo hi tL := by
    intro n
    induction n with
    | zero =>
      intro p rem hle hsum hdp hpge
      have hrem0 : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrem0
      have hpeq : wSepPos + 1 + (p : ℤ) = hi := by simp [hi] at hsum ⊢; omega
      have hcell : A (wSepPos + 1 + (p : ℤ)) = .sym .hdrEnd := by rw [hpeq]; exact hH.hhdrEnd
      refine ⟨[], [], 1, by omega, by simp, (fun _ h => by cases h), (fun h => absurd rfl h), ?_⟩
      simpa using (SymProg.runs_loop_stop (symEq (.tok .relTok false)) _ A
        (wSepPos + 1 + (p : ℤ)) (by rw [hcell]; simp)).mono_band (by omega) (by omega)
    | succ n ih =>
      intro p rem hle hsum hdp hpge
      cases rem with
      | nil =>
        have hpeq : wSepPos + 1 + (p : ℤ) = hi := by simp [hi] at hsum ⊢; omega
        have hcell : A (wSepPos + 1 + (p : ℤ)) = .sym .hdrEnd := by rw [hpeq]; exact hH.hhdrEnd
        refine ⟨[], [], 1, by omega, by simp, (fun _ h => by cases h), (fun h => absurd rfl h), ?_⟩
        simpa using (SymProg.runs_loop_stop (symEq (.tok .relTok false)) _ A
          (wSepPos + 1 + (p : ℤ)) (by rw [hcell]; simp)).mono_band (by omega) (by omega)
      | cons t ts =>
        have hplt : p < toks.length := by simp at hsum; omega
        have hget : toks[p]'hplt = t := by
          have hd := List.drop_eq_getElem_cons hplt
          rw [hdp] at hd; exact (List.cons.inj hd).1.symm
        have hcell : A (wSepPos + 1 + (p : ℤ)) = .tok t false := by rw [hH.htoks p hplt, hget]
        by_cases ht : t = .relTok
        · subst ht
          have hm1 : (SymProg.move .left).Runs A (wSepPos + 1 + (p : ℤ)) A
              (wSepPos + 1 + ((p + 1 : ℕ) : ℤ)) lo hi 1 := by
            have hm := SymProg.runs_move .left A (wSepPos + 1 + (p : ℤ))
            simp only [KTMShift.delta_left] at hm
            have heq : wSepPos + 1 + (p : ℤ) + 1 = wSepPos + 1 + ((p + 1 : ℕ) : ℤ) := by omega
            rw [heq] at hm; exact hm.mono_band (by omega) (by omega)
          obtain ⟨hsc, hsp, hdrop2, hpu, hne2⟩ := runs_scanUnary hH (p + 1) (by omega)
          set a := (splitUnary (toks.drop (p + 1))).1
          set rem2 := (splitUnary (toks.drop (p + 1))).2
          have htsEq : toks.drop (p + 1) = ts := by
            have h1 : (toks.drop p).drop 1 = ts := by rw [hdp]; rfl
            simpa [List.drop_drop, Nat.add_comm] using h1
          have hsp' : ts = encodeUnary a ++ rem2 := by simpa [htsEq, a, rem2] using hsp
          have hlen2 : rem2.length + a = ts.length := by
            have hl := congrArg List.length hsp'; simp [encodeUnary_eq_replicate] at hl; omega
          obtain ⟨ars, rem', tR, htR, hrem2Eq, hnoR, hnoU, hRest⟩ :=
            ih (p + 1 + a) rem2 (by simp at hle; omega) (by simp at hsum; omega)
              hdrop2 (by omega)
          have hcomb := SymProg.runs_loop_step (symEq (.tok .relTok false)) _
            (by rw [hcell]; simp)
            (hm1.seq (hsc.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega))) hRest
          refine ⟨a :: ars, rem', 1 + (a + 1) + tR + 1, ?_, ?_, hnoR, ?_, ?_⟩
          · simp; omega
          · simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append]
            exact congrArg (HdrTok.relTok :: ·) (by simp [hsp', hrem2Eq])
          · intro _ r hru
            cases ars with
            | nil =>
              simp only [List.map_nil, List.flatten_nil, List.nil_append] at hrem2Eq
              exact hne2 .uOne r (by rw [hrem2Eq, hru]) rfl
            | cons _ _ => exact hnoU (by simp) r hru
          · have hposEq : p + 1 + a +
                (ars.map fun x => HdrTok.relTok :: encodeUnary x).flatten.length =
                p + ((a :: ars).map fun x => HdrTok.relTok :: encodeUnary x).flatten.length := by
              simp [encodeUnary_eq_replicate]; omega
            rw [hposEq] at hcomb
            exact hcomb.mono_band (by omega) (by omega)
        · have hneA : MCAlpha.tok t false ≠ .tok .relTok false := by
            intro hc; exact ht (by cases hc; rfl)
          refine ⟨[], t :: ts, 1, by simp, by simp, fun _ h => ht (List.cons.inj h).1,
            fun h => absurd rfl h, ?_⟩
          simpa using (SymProg.runs_loop_stop (symEq (.tok .relTok false)) _ A
            (wSepPos + 1 + (p : ℤ)) (by rw [hcell]; exact symEq_of_ne hneA)).mono_band
            (by omega) (by omega)
  obtain ⟨arities, rem', tL, htL, hremEq, hnoR, hnoU, hL⟩ :=
    hLoop rest1.length (posV + 1) rest1 (le_refl _) hlenR1 hdrop1 (le_refl _)
  let τ : RelVocab := ⟨arities.length, fun R => arities[R.val]'R.isLt⟩
  have hτEq : encodeVocab τ = (arities.map fun a => .relTok :: encodeUnary a).flatten :=
    encodeVocab_list arities
  rw [← hτEq] at hremEq hL
  set pEnd := posV + 1 + (encodeVocab τ).length
  have hposLo : wSepPos + 1 + ((posV + 1 : ℕ) : ℤ) = lo + 1 := by simp [lo]; omega
  have hposEnd : wSepPos + 1 + (pEnd : ℤ) = lo + 1 + ((encodeVocab τ).length : ℤ) := by
    simp [lo, pEnd]; omega
  rw [hposLo, hposEnd] at hL
  have hlenRem : pEnd + rem'.length = toks.length := by
    have hl := congrArg List.length hremEq; simp at hl; omega
  have hdropEnd : toks.drop pEnd = rem' := by
    have h1 : (toks.drop (posV + 1)).drop (encodeVocab τ).length = rem' := by
      rw [hdrop1, hremEq, List.drop_append_of_le_length (le_refl _)]; simp
    simpa [List.drop_drop, pEnd, Nat.add_comm] using h1
  cases rem' with
  | nil =>
    have hpeq : lo + 1 + ((encodeVocab τ).length : ℤ) = hi := by
      simp [lo, hi, pEnd] at hlenRem ⊢; omega
    have hcell : A (lo + 1 + ((encodeVocab τ).length : ℤ)) = .sym .hdrEnd := by
      rw [hpeq]; exact hH.hhdrEnd
    have hw := SymProg.runs_write (.sym .flagErr) .stay A (lo + 1 + ((encodeVocab τ).length : ℤ))
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hI := SymProg.runs_ite_false (symEq (.tok .envStart false)) SymProg.nop _
      (by rw [hcell]; simp) hw
    refine ⟨Function.update A _ (.sym .flagErr), lo + 1 + ((encodeVocab τ).length : ℤ), _,
      by omega, hm0.seq (hL.seq (hI.mono_band (by omega) (by omega))),
      Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
    rintro ⟨τ', rest2', heq⟩
    rw [List.append_nil] at hremEq; rw [hremEq] at heq
    have hmem : HdrTok.envStart ∈ encodeVocab τ := by rw [heq]; simp
    rcases encodeVocab_mem_tokens hmem with h | h <;> cases h
  | cons td rem2 =>
    have hlt : pEnd < toks.length := by simp at hlenRem; omega
    have hget : toks[pEnd]'hlt = td := by
      have hd := List.drop_eq_getElem_cons hlt
      rw [hdropEnd] at hd; exact (List.cons.inj hd).1.symm
    have hcell : A (lo + 1 + ((encodeVocab τ).length : ℤ)) = .tok td false := by
      rw [← hposEnd, hH.htoks pEnd hlt, hget]
    by_cases htd : td = .envStart
    · subst htd
      have hI := SymProg.runs_ite_true (symEq (.tok .envStart false)) SymProg.nop
        (SymProg.write (.sym .flagErr) .stay) (by rw [hcell]; simp) (SymProg.runs_nop A _)
      exact ⟨A, lo + 1 + ((encodeVocab τ).length : ℤ), _, by omega,
        hm0.seq (hL.seq (hI.mono_band (by omega) (by omega))),
        Or.inl ⟨τ, rem2, hremEq, rfl, rfl⟩⟩
    · have hneA : MCAlpha.tok td false ≠ .tok .envStart false := by
        intro hc; exact htd (by cases hc; rfl)
      have hw := SymProg.runs_write (.sym .flagErr) .stay A (lo + 1 + ((encodeVocab τ).length : ℤ))
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
      have hI := SymProg.runs_ite_false (symEq (.tok .envStart false)) SymProg.nop _
        (by rw [hcell]; exact symEq_of_ne hneA) hw
      refine ⟨Function.update A _ (.sym .flagErr), lo + 1 + ((encodeVocab τ).length : ℤ), _,
        by omega, hm0.seq (hL.seq (hI.mono_band (by omega) (by omega))),
        Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
      rintro ⟨τ', rest2', heq⟩
      rw [hremEq] at heq
      have hτ' : encodeVocab τ' =
          ((List.finRange τ'.numRels).map τ'.arity |>.map fun a =>
            HdrTok.relTok :: encodeUnary a).flatten := by
        simp [encodeVocab_eq, List.map_map, Function.comp_def]
      rw [hτEq, hτ'] at heq
      have hdeq := vocab_delim_eq
        ⟨fun hc => hnoR rem2 (by rw [hc]), fun hne htu => hnoU hne rem2 (by rw [htu])⟩
        ⟨by decide, by decide⟩ heq
      exact htd hdeq

/-- Phase 3 of `validateHdr`: starting at `.envStart`, validate `encodeEnv s ++ [.formStart]`
(checking each value `< m` via `symCmpUnaryLtDom`) and land at `.formStart` (or `.flagErr`). -/
def validateEnv : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .bindTok false))
    ((SymProg.move .left).seq <|
     (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
     SymProg.ite (symEq (.tok .valTok false))
       ((SymProg.move .left).seq symCmpUnaryLtDom)
       (SymProg.write (.sym .flagErr) .stay))).seq <|
  SymProg.ite (symEq (.sym .flagErr))
    SymProg.nop
    (SymProg.ite (symEq (.tok .formStart false))
      SymProg.nop
      (SymProg.write (.sym .flagErr) .stay))

theorem runs_validateEnv {A : ℤ → MCAlpha} {toks rest2 : List HdrTok} {wSepPos : ℤ}
    {m posE : ℕ} {τ : RelVocab} (hH : HdrTape A toks wSepPos) (hm : 0 < m)
    (hpref : toks = (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
      .envStart :: rest2)
    (hposE : posE = (1 + m) + (1 + (encodeVocab τ).length)) :
    let domPos := wSepPos + 1
    let hi := wSepPos + (toks.length : ℤ) + 1
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ (rest2.length + 2) * (3 * toks.length + 30) ∧
      validateEnv.Runs A (wSepPos + 1 + (posE : ℤ)) AFin hFin domPos hi t ∧
      ((∃ (s : List (ℕ × Fin m)) (rest3 : List HdrTok),
          rest2 = encodeEnv s ++ .formStart :: rest3 ∧
          AFin = A ∧ hFin = wSepPos + 1 + ((posE + 1 + (encodeEnv s).length : ℕ) : ℤ)) ∨
       (domPos ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr ∧
        ¬ ∃ (s : List (ℕ × Fin m)) (rest3 : List HdrTok),
          rest2 = encodeEnv s ++ .formStart :: rest3)) := by
  dsimp only
  set domPos := wSepPos + 1
  set hi := wSepPos + (toks.length : ℤ) + 1
  have hlenTot : toks.length = posE + 1 + rest2.length := by
    have hl := congrArg List.length hpref; simp [encodeUnary_eq_replicate] at hl; omega
  have hdom : A domPos = .tok .domStart false := by
    have h0 : toks[0]'(by omega) = .domStart := by simp [hpref]
    simpa [domPos, h0] using hH.htoks 0 (by omega)
  have hmU : ∀ k : ℕ, k < m → A (domPos + 1 + (k : ℤ)) = .tok .uOne false := by
    intro k hk
    have heq : domPos + 1 + (k : ℤ) = wSepPos + 1 + ((1 + k : ℕ) : ℤ) := by simp [domPos]; omega
    rw [heq, hH.htoks (1 + k) (by omega)]
    have hget : toks[1 + k]'(by omega) = .uOne := by
      have h1 : (HdrTok.domStart :: (encodeUnary m ++ (.vocabStart :: encodeVocab τ) ++
          .envStart :: rest2))[k + 1]'(by simp [encodeUnary_eq_replicate]; omega) = .uOne := by
        rw [List.getElem_cons_succ,
          List.getElem_append_left (by simp [encodeUnary_eq_replicate]; omega),
          List.getElem_append_left (by simp [hk])]
        simp only [encodeUnary_eq_replicate, List.getElem_replicate]
      have h2 : toks = .domStart :: (encodeUnary m ++ (.vocabStart :: encodeVocab τ) ++
          .envStart :: rest2) := by simp [hpref, List.append_assoc]
      exact Eq.trans (by congr 1; omega) h1
    rw [hget]
  have hafterM : A (domPos + 1 + (m : ℤ)) ≠ .tok .uOne false := by
    have heq : domPos + 1 + (m : ℤ) = wSepPos + 1 + ((1 + m : ℕ) : ℤ) := by simp [domPos]; omega
    rw [heq, hH.htoks (1 + m) (by omega)]
    have hget : toks[1 + m]'(by omega) = .vocabStart := by
      have h1 : (HdrTok.domStart :: (encodeUnary m ++ ((.vocabStart :: encodeVocab τ) ++
          .envStart :: rest2)))[m + 1]'(by simp [encodeUnary_eq_replicate]) = .vocabStart := by
        rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
        simp
      have h2 : toks = .domStart :: (encodeUnary m ++ ((.vocabStart :: encodeVocab τ) ++
          .envStart :: rest2)) := by simp [hpref, List.append_assoc]
      exact Eq.trans (by congr 1; omega) h1
    rw [hget]; intro hc; cases hc
  have hdropE : toks.drop posE = .envStart :: rest2 := by
    have hlen1 : ((HdrTok.domStart :: encodeUnary m) ++
        (HdrTok.vocabStart :: encodeVocab τ)).length = posE := by
          simp [encodeUnary_eq_replicate, hposE]; omega
    rw [hpref, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      hlen1, Nat.sub_self, List.drop_zero]
  have hdrop1 : toks.drop (posE + 1) = rest2 := by
    have h1 : (toks.drop posE).drop 1 = rest2 := by rw [hdropE]; rfl
    simpa [List.drop_drop, Nat.add_comm] using h1
  have hprefNoDom : ∀ k : ℕ, 0 < k → (hk : k ≤ posE) → toks[k]'(by omega) ≠ .domStart := by
    intro k hk0 hk
    set P := encodeUnary m ++ (HdrTok.vocabStart :: encodeVocab τ) ++ [HdrTok.envStart]
    have hlenP : P.length = posE := by simp [P, encodeUnary_eq_replicate, hposE]; omega
    have htoksP : toks = (HdrTok.domStart :: P) ++ rest2 := by simp [P, hpref, List.append_assoc]
    have hmem : toks[k]'(by omega) ∈ P := by
      have h1 : ((HdrTok.domStart :: P) ++ rest2)[(k - 1) + 1]'(by simp [hlenP]; omega) =
          P[k - 1]'(by omega) := by
        rw [List.getElem_append_left (by simp [hlenP]; omega), List.getElem_cons_succ]
      have hget : toks[k]'(by omega) = P[k - 1]'(by omega) :=
        Eq.trans (by congr 1; omega) h1
      rw [hget]; exact List.getElem_mem _
    simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (hu | hv0 | hv) | he
    · rw [encodeUnary_eq_replicate, List.mem_replicate] at hu; rw [hu.2]; decide
    · rw [hv0]; decide
    · rcases encodeVocab_mem_tokens hv with h | h <;> (rw [h]; decide)
    · rw [he]; decide
  have hm0 : (SymProg.move .left).Runs A (wSepPos + 1 + (posE : ℤ)) A
      (wSepPos + 1 + ((posE + 1 : ℕ) : ℤ)) domPos hi 1 := by
    have hm' := SymProg.runs_move .left A (wSepPos + 1 + (posE : ℤ))
    simp only [KTMShift.delta_left] at hm'
    have heq : wSepPos + 1 + (posE : ℤ) + 1 = wSepPos + 1 + ((posE + 1 : ℕ) : ℤ) := by omega
    rw [heq] at hm'; exact hm'.mono_band (by omega) (by omega)
  have hLoop : ∀ (n : ℕ) (p : ℕ) (rem : List HdrTok),
      rem.length ≤ n → (hsum : p + rem.length = toks.length) → toks.drop p = rem →
      posE + 1 ≤ p → (∀ k : ℕ, (hk : 0 < k) → (hkp : k < p) → toks[k]'(by omega) ≠ .domStart) →
      ∃ (ALoop : ℤ → MCAlpha) (hLoop : ℤ) (tL : ℕ),
        tL ≤ (rem.length + 1) * (3 * toks.length + 25) ∧
        (SymProg.loop (symEq (.tok .bindTok false))
          ((SymProg.move .left).seq <|
           (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
           SymProg.ite (symEq (.tok .valTok false))
             ((SymProg.move .left).seq symCmpUnaryLtDom)
             (SymProg.write (.sym .flagErr) .stay))).Runs
          A (wSepPos + 1 + (p : ℤ)) ALoop hLoop domPos hi tL ∧
        ((∃ (s : List (ℕ × Fin m)) (rem' : List HdrTok),
            rem = encodeEnv s ++ rem' ∧
            (∀ r, rem' = .bindTok :: r → False) ∧
            (s ≠ [] → ∀ r, rem' = .uOne :: r → False) ∧
            ALoop = A ∧ hLoop = wSepPos + 1 + ((p + (encodeEnv s).length : ℕ) : ℤ)) ∨
         (domPos ≤ hLoop ∧ hLoop ≤ hi ∧ ALoop hLoop = .sym .flagErr ∧
          ¬ ∃ (s : List (ℕ × Fin m)) (r : List HdrTok),
            rem = encodeEnv s ++ .formStart :: r)) := by
    intro n
    induction n with
    | zero =>
      intro p rem hle hsum hdp hpge _
      have hrem0 : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrem0
      have hpeq : wSepPos + 1 + (p : ℤ) = hi := by simp [hi] at hsum ⊢; omega
      have hcell : A (wSepPos + 1 + (p : ℤ)) = .sym .hdrEnd := by rw [hpeq]; exact hH.hhdrEnd
      refine ⟨A, wSepPos + 1 + (p : ℤ), 1, by simp, ?_,
        Or.inl ⟨[], [], by simp [encodeEnv_eq], (fun _ h => by cases h), (fun h => absurd rfl h),
          rfl, by simp [encodeEnv_eq]⟩⟩
      exact (SymProg.runs_loop_stop (symEq (.tok .bindTok false)) _ A
        (wSepPos + 1 + (p : ℤ)) (by rw [hcell]; simp)).mono_band (by omega) (by omega)
    | succ n ih =>
      intro p rem hle hsum hdp hpge hnoDom
      cases rem with
      | nil =>
        have hpeq : wSepPos + 1 + (p : ℤ) = hi := by simp [hi] at hsum ⊢; omega
        have hcell : A (wSepPos + 1 + (p : ℤ)) = .sym .hdrEnd := by rw [hpeq]; exact hH.hhdrEnd
        refine ⟨A, wSepPos + 1 + (p : ℤ), 1, by simp, ?_,
          Or.inl ⟨[], [], by simp [encodeEnv_eq], (fun _ h => by cases h), (fun h => absurd rfl h),
            rfl, by simp [encodeEnv_eq]⟩⟩
        exact (SymProg.runs_loop_stop (symEq (.tok .bindTok false)) _ A
          (wSepPos + 1 + (p : ℤ)) (by rw [hcell]; simp)).mono_band (by omega) (by omega)
      | cons t ts =>
        have hplt : p < toks.length := by simp at hsum; omega
        have hget : toks[p]'hplt = t := by
          have hd := List.drop_eq_getElem_cons hplt
          rw [hdp] at hd; exact (List.cons.inj hd).1.symm
        have hcell : A (wSepPos + 1 + (p : ℤ)) = .tok t false := by rw [hH.htoks p hplt, hget]
        by_cases ht : t = .bindTok
        · subst ht
          have hm1 : (SymProg.move .left).Runs A (wSepPos + 1 + (p : ℤ)) A
              (wSepPos + 1 + ((p + 1 : ℕ) : ℤ)) domPos hi 1 := by
            have hm' := SymProg.runs_move .left A (wSepPos + 1 + (p : ℤ))
            simp only [KTMShift.delta_left] at hm'
            have heq : wSepPos + 1 + (p : ℤ) + 1 = wSepPos + 1 + ((p + 1 : ℕ) : ℤ) := by omega
            rw [heq] at hm'; exact hm'.mono_band (by omega) (by omega)
          obtain ⟨hscX, hspX, hdropX, hpuX, hneX⟩ := runs_scanUnary hH (p + 1) (by omega)
          set x := (splitUnary (toks.drop (p + 1))).1
          set remX := (splitUnary (toks.drop (p + 1))).2
          have htsEq : toks.drop (p + 1) = ts := by
            have h1 : (toks.drop p).drop 1 = ts := by rw [hdp]; rfl
            simpa [List.drop_drop, Nat.add_comm] using h1
          have hspX' : ts = encodeUnary x ++ remX := by simpa [htsEq, x, remX] using hspX
          have hlenX : remX.length + x = ts.length := by
            have hl := congrArg List.length hspX'; simp [encodeUnary_eq_replicate] at hl; omega
          cases hrx : remX with
          | nil =>
            have hpeq : wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ) = hi := by
              simp [hi, hrx] at hsum hlenX ⊢; omega
            have hcellE : A (wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ)) = .sym .hdrEnd := by
              rw [hpeq]; exact hH.hhdrEnd
            have hw := SymProg.runs_write (.sym .flagErr) .stay A
              (wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ))
            simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
            have hI := SymProg.runs_ite_false (symEq (.tok .valTok false))
              ((SymProg.move .left).seq symCmpUnaryLtDom) _ (by rw [hcellE]; simp) hw
            have hbody := hm1.seq ((hscX.mono_band (lo' := domPos) (hi' := hi)
              (by omega) (by omega)).seq (hI.mono_band (by omega) (by omega)))
            have hcomb := SymProg.runs_loop_step (symEq (.tok .bindTok false)) _
              (by rw [hcell]; simp) hbody
              ((SymProg.runs_loop_stop (symEq (.tok .bindTok false)) _ _
                (wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ))
                (by rw [Function.update_self]; simp)).mono_band
                (lo' := domPos) (hi' := hi) (by omega) (by omega))
            refine ⟨Function.update A _ (.sym .flagErr), wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ),
              _, ?_, hcomb.mono_band (by omega) (by omega),
              Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
            · have hxle : x ≤ toks.length := by omega
              have h1 : 1 ≤ (ts.length + 1 + 1) := by omega
              have hmul : 3 * toks.length + 25 ≤ (ts.length + 1 + 1) * (3 * toks.length + 25) :=
                Nat.le_mul_of_pos_left _ h1
              simp; omega
            · rintro ⟨s', r', heq⟩
              cases s' with
              | nil => simp [encodeEnv_eq] at heq
              | cons p' s' =>
                simp only [encodeEnv_eq, List.map_cons, List.flatten_cons, List.append_assoc,
                  List.cons_append, List.cons.injEq] at heq
                rw [hspX', hrx, List.append_nil] at heq
                have hmem : HdrTok.valTok ∈ encodeUnary x := by rw [heq.2]; simp
                rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; cases hmem.2
          | cons tv remV =>
            have hltV : p + 1 + x < toks.length := by simp [hrx] at hsum hlenX; omega
            have hgetV : toks[p + 1 + x]'hltV = tv := by
              have hd := List.drop_eq_getElem_cons hltV
              rw [hdropX, hrx] at hd; exact (List.cons.inj hd).1.symm
            have hcellV : A (wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ)) = .tok tv false := by
              rw [hH.htoks (p + 1 + x) hltV, hgetV]
            by_cases htv : tv = .valTok
            · subst htv
              have hm2 : (SymProg.move .left).Runs A (wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ)) A
                  (wSepPos + 1 + ((p + 1 + x + 1 : ℕ) : ℤ)) domPos hi 1 := by
                have hm' := SymProg.runs_move .left A (wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ))
                simp only [KTMShift.delta_left] at hm'
                have heq : wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ) + 1 =
                    wSepPos + 1 + ((p + 1 + x + 1 : ℕ) : ℤ) := by omega
                rw [heq] at hm'; exact hm'.mono_band (by omega) (by omega)
              set pA := p + 1 + x + 1
              have hremVEq : toks.drop pA = remV := by
                have h1 : (toks.drop (p + 1 + x)).drop 1 = remV := by rw [hdropX, hrx]; rfl
                simpa [List.drop_drop, pA, Nat.add_comm] using h1
              obtain ⟨_, hspA, hdropA, hpuA, hneA⟩ := runs_scanUnary hH pA (by omega)
              set a := (splitUnary (toks.drop pA)).1
              set remA := (splitUnary (toks.drop pA)).2
              have hspA' : remV = encodeUnary a ++ remA := by simpa [hremVEq, a, remA] using hspA
              have hlenA : remA.length + a = remV.length := by
                have hl := congrArg List.length hspA'; simp [encodeUnary_eq_replicate] at hl; omega
              have hha : ∀ k : ℕ, k < a →
                  A (wSepPos + 1 + (pA : ℤ) + (k : ℤ)) = .tok .uOne false := by
                intro k hk
                have heq : wSepPos + 1 + (pA : ℤ) + (k : ℤ) =
                    wSepPos + 1 + ((pA + k : ℕ) : ℤ) := by omega
                rw [heq, hH.htoks (pA + k) (by omega)]
                have hgetA : toks[pA + k]'(by omega) = .uOne := by
                  have hd : (toks.drop pA)[k]'(by simp; omega) = toks[pA + k]'(by omega) :=
                    List.getElem_drop
                  rw [← hd]
                  have hget2 : (encodeUnary a ++ remA)[k]'(by simp; omega) = .uOne := by
                    rw [List.getElem_append_left (by simp [hk])]
                    simp [encodeUnary_eq_replicate]
                  exact Eq.trans (by congr 1) hget2
                rw [hgetA]
              have hafterA : A (wSepPos + 1 + (pA : ℤ) + (a : ℤ)) ≠ .tok .uOne false := by
                have heq : wSepPos + 1 + (pA : ℤ) + (a : ℤ) =
                    wSepPos + 1 + ((pA + a : ℕ) : ℤ) := by omega
                rw [heq]
                by_cases hltA : pA + a < toks.length
                · rw [hH.htoks (pA + a) hltA]
                  have hcons : remA = toks[pA + a]'hltA :: toks.drop (pA + a + 1) := by
                    rw [← hdropA, List.drop_eq_getElem_cons hltA]
                  have hnt := hneA (toks[pA + a]'hltA) _ hcons
                  exact fun hc => hnt (MCAlpha.tok.inj hc).1
                · have heqE : wSepPos + 1 + ((pA + a : ℕ) : ℤ) = hi := by simp [hi]; omega
                  rw [heqE, hH.hhdrEnd]; simp
              have hnoDomNext : ∀ k : ℕ, 0 < k → (hk : k < pA + a) →
                  toks[k]'(by omega) ≠ .domStart := by
                intro k hk0 hkp
                by_cases h1 : k < p
                · exact hnoDom k hk0 h1
                · by_cases h2 : k = p
                  · subst h2; rw [hget]; decide
                  · by_cases h3 : k < p + 1 + x
                    · have hgetU : toks[k]'(by omega) = .uOne := by
                        have hsub : (p + 1) + (k - (p + 1)) = k := by omega
                        have hd : (toks.drop (p + 1))[k - (p + 1)]'(by simp; omega) =
                            toks[k]'(by omega) :=
                          (List.getElem_drop (xs := toks) (i := p + 1) (j := k - (p + 1))
                            (h := by simp; omega)).trans (by congr 1)
                        rw [← hd]
                        have h2' : (encodeUnary x ++ remX)[k - (p + 1)]'(by simp; omega) =
                            .uOne := by
                          rw [List.getElem_append_left (by simp; omega)]
                          simp [encodeUnary_eq_replicate]
                        exact Eq.trans (by congr 1) h2'
                      rw [hgetU]; decide
                    · by_cases h4 : k = p + 1 + x
                      · subst h4; rw [hgetV]; decide
                      · have hgetU : toks[k]'(by omega) = .uOne := by
                          have hsub : pA + (k - pA) = k := by omega
                          have hd : (toks.drop pA)[k - pA]'(by simp; omega) =
                              toks[k]'(by omega) :=
                            (List.getElem_drop (xs := toks) (i := pA) (j := k - pA)
                              (h := by simp; omega)).trans (by congr 1)
                          rw [← hd]
                          have h2' : (encodeUnary a ++ remA)[k - pA]'(by simp; omega) = .uOne := by
                            rw [List.getElem_append_left (by simp; omega)]
                            simp [encodeUnary_eq_replicate]
                          exact Eq.trans (by congr 1) h2'
                        rw [hgetU]; decide
              obtain ⟨ACmp, hCmp, tCmp, htCmp, hrunCmp, hresCmp⟩ :=
                runs_symCmpUnaryLtDom A (domPos := domPos) (h := wSepPos + 1 + (pA : ℤ))
                  (m := m) (a := a) (by simp [domPos, pA]; omega) hdom hmU hafterM hha
                  hafterA (fun i hi1 hi2 => by
                    by_cases heqH : i = hi
                    · subst heqH; rw [hH.hhdrEnd]
                      exact ⟨fun _ => by simp, by simp, by simp, by simp⟩
                    · set k := (i - (wSepPos + 1)).toNat
                      have hk : k < toks.length := by omega
                      have hik : i = wSepPos + 1 + (k : ℤ) := by omega
                      rw [hik, hH.htoks k hk]
                      refine ⟨fun hlti => ?_, by simp, by simp, by simp⟩
                      exact fun hc => hnoDomNext k (by omega) (by omega) (MCAlpha.tok.inj hc).1)
              have hI := SymProg.runs_ite_true (symEq (.tok .valTok false))
                ((SymProg.move .left).seq symCmpUnaryLtDom)
                (SymProg.write (.sym .flagErr) .stay) (by rw [hcellV]; simp)
                (hm2.seq (hrunCmp.mono_band (lo' := domPos) (hi' := hi) (by omega) (by omega)))
              have hbody := hm1.seq ((hscX.mono_band (lo' := domPos) (hi' := hi)
                (by omega) (by omega)).seq (hI.mono_band (by omega) (by omega)))
              have hDle : (wSepPos + 1 + (pA : ℤ) + (a : ℤ) - domPos).toNat ≤ toks.length := by
                simp [domPos]; omega
              rcases hresCmp with ⟨ham, hACeq, hHCeq⟩ | ⟨hma, hloC, hhiC, herrC⟩
              · rw [hACeq, hHCeq] at hbody
                obtain ⟨ALoop, hLoop, tR, htR, hRest, hresR⟩ :=
                  ih (pA + a) remA (by simp [hrx] at hle hlenX hlenA ⊢; omega)
                    (by simp [hrx, pA] at hsum hlenX hlenA ⊢; omega) hdropA (by omega) hnoDomNext
                have hposA : wSepPos + 1 + (pA : ℤ) + (a : ℤ) =
                    wSepPos + 1 + ((pA + a : ℕ) : ℤ) := by omega
                rw [hposA] at hbody
                have hcomb := SymProg.runs_loop_step (symEq (.tok .bindTok false)) _
                  (by rw [hcell]; simp) hbody hRest
                have hminLe : min a m ≤ a := Nat.min_le_left a m
                have hstepBound : 1 + (x + 1 + (1 + tCmp + 1)) + tR + 1 ≤
                    ((HdrTok.bindTok :: ts).length + 1) * (3 * toks.length + 25) := by
                  have htCmp' : tCmp ≤ (a + 2) * (3 * toks.length + 14) := by
                    have h1 : (min a m + 2) *
                        (3 * (wSepPos + 1 + (pA : ℤ) + (a : ℤ) - domPos).toNat + 14) ≤
                        (a + 2) * (3 * toks.length + 14) :=
                      Nat.mul_le_mul (by omega) (by omega)
                    exact htCmp.trans h1
                  have htsLen : (HdrTok.bindTok :: ts).length = remA.length + a + x + 2 := by
                    simp [hrx] at hlenX hlenA ⊢; omega
                  rw [htsLen]
                  have hexp : (remA.length + a + x + 2 + 1) * (3 * toks.length + 25) =
                      (remA.length + 1) * (3 * toks.length + 25) +
                        (a + 2) * (3 * toks.length + 25) + x * (3 * toks.length + 25) := by ring
                  have h1 : (a + 2) * (3 * toks.length + 14) + x + 6 ≤
                      (a + 2) * (3 * toks.length + 25) + x * (3 * toks.length + 25) := by
                    have hx1 : x ≤ x * (3 * toks.length + 25) :=
                      Nat.le_mul_of_pos_right x (by omega)
                    have ha1 : (a + 2) * (3 * toks.length + 14) + 11 * (a + 2) =
                        (a + 2) * (3 * toks.length + 25) := by ring
                    omega
                  omega
                rcases hresR with ⟨s', rem', hremAEq, hnoB', hnoU', hALeq, hHLeq⟩ |
                    ⟨hloE, hhiE, herrE, hnoR⟩
                · rw [hALeq, hHLeq] at hcomb
                  refine ⟨A, wSepPos + 1 + ((pA + a + (encodeEnv s').length : ℕ) : ℤ), _,
                    hstepBound, hcomb.mono_band (by omega) (by omega),
                    Or.inl ⟨(x, ⟨a, ham⟩) :: s', rem', ?_, hnoB', ?_, rfl, ?_⟩⟩
                  · simp only [encodeEnv_eq, List.map_cons, List.flatten_cons, List.append_assoc,
                      List.cons_append]
                    rw [hspX', hrx, hspA', hremAEq]
                    simp [encodeEnv_eq]
                  · intro _ r hru
                    cases s' with
                    | nil =>
                      simp only [encodeEnv_eq, List.map_nil, List.flatten_nil,
                        List.nil_append] at hremAEq
                      exact hneA .uOne r (by rw [hremAEq, hru]) rfl
                    | cons _ _ => exact hnoU' (by simp) r hru
                  · congr 1; simp [pA, encodeEnv_eq, encodeUnary_eq_replicate]; omega
                · refine ⟨ALoop, hLoop, _, hstepBound, hcomb.mono_band (by omega) (by omega),
                    Or.inr ⟨hloE, hhiE, herrE, ?_⟩⟩
                  rintro ⟨s', r', heq⟩
                  cases s' with
                  | nil => simp [encodeEnv_eq] at heq
                  | cons p' s' =>
                    simp only [encodeEnv_eq, List.map_cons, List.flatten_cons, List.append_assoc,
                      List.cons_append, List.cons.injEq] at heq
                    rw [hspX', hrx, hspA'] at heq
                    obtain ⟨_, _, h1⟩ := encodeUnary_delim_inj (by decide) (by decide) heq.2
                    change encodeUnary a ++ remA =
                      encodeUnary p'.2.val ++ (encodeEnv s' ++ .formStart :: r') at h1
                    have hhd (s : List (ℕ × Fin m)) (r : List HdrTok) :
                        ∃ d' r'', d' ≠ .uOne ∧ encodeEnv s ++ .formStart :: r = d' :: r'' := by
                      cases s with
                      | nil => exact ⟨.formStart, r, by decide, by simp [encodeEnv_eq]⟩
                      | cons q qs =>
                        exact ⟨.bindTok, encodeUnary q.1 ++ .valTok :: encodeUnary q.2.val ++
                          encodeEnv qs ++ .formStart :: r, by decide,
                          by simp [encodeEnv_eq, List.append_assoc]⟩
                    obtain ⟨d₂, r₂, hd₂, ht₂⟩ := hhd s' r'
                    cases hremA : remA with
                    | nil =>
                      rw [hremA, List.append_nil, ht₂] at h1
                      have hmem : d₂ ∈ encodeUnary a := by rw [h1]; simp
                      rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; exact hd₂ hmem.2
                    | cons da ra =>
                      rw [hremA, ht₂] at h1
                      obtain ⟨_, hdeq, hrest⟩ :=
                        encodeUnary_delim_inj (hneA da ra hremA) hd₂ h1
                      apply hnoR
                      refine ⟨s', r', ?_⟩
                      rw [hremA, ht₂, hdeq, hrest]
              · have hcomb := SymProg.runs_loop_step (symEq (.tok .bindTok false)) _
                  (by rw [hcell]; simp) hbody
                  ((SymProg.runs_loop_stop (symEq (.tok .bindTok false)) _ ACmp hCmp
                    (by rw [herrC]; simp)).mono_band
                    (lo' := domPos) (hi' := hi) (by omega) (by omega))
                refine ⟨ACmp, hCmp, _, ?_, hcomb.mono_band (by omega) (by omega),
                  Or.inr ⟨by omega, by omega, herrC, ?_⟩⟩
                · have hminLe : min a m ≤ a := Nat.min_le_left a m
                  have htCmp' : tCmp ≤ (a + 2) * (3 * toks.length + 14) := by
                    have h1 : (min a m + 2) *
                        (3 * (wSepPos + 1 + (pA : ℤ) + (a : ℤ) - domPos).toNat + 14) ≤
                        (a + 2) * (3 * toks.length + 14) :=
                      Nat.mul_le_mul (by omega) (by omega)
                    exact htCmp.trans h1
                  have htsLen : (HdrTok.bindTok :: ts).length = remA.length + a + x + 2 := by
                    simp [hrx] at hlenX hlenA ⊢; omega
                  rw [htsLen]
                  have hexp : (remA.length + a + x + 2 + 1) * (3 * toks.length + 25) =
                      (remA.length + 1) * (3 * toks.length + 25) +
                        (a + 2) * (3 * toks.length + 25) + x * (3 * toks.length + 25) := by ring
                  have h1 : (a + 2) * (3 * toks.length + 14) + x + 8 ≤
                      (a + 2) * (3 * toks.length + 25) + x * (3 * toks.length + 25) := by
                    have hx1 : x ≤ x * (3 * toks.length + 25) :=
                      Nat.le_mul_of_pos_right x (by omega)
                    have ha1 : (a + 2) * (3 * toks.length + 14) + 11 * (a + 2) =
                        (a + 2) * (3 * toks.length + 25) := by ring
                    omega
                  omega
                · rintro ⟨s', r', heq⟩
                  cases s' with
                  | nil => simp [encodeEnv_eq] at heq
                  | cons p' s' =>
                    simp only [encodeEnv_eq, List.map_cons, List.flatten_cons, List.append_assoc,
                      List.cons_append, List.cons.injEq] at heq
                    rw [hspX', hrx, hspA'] at heq
                    obtain ⟨_, _, h1⟩ := encodeUnary_delim_inj (by decide) (by decide) heq.2
                    change encodeUnary a ++ remA =
                      encodeUnary p'.2.val ++ (encodeEnv s' ++ .formStart :: r') at h1
                    have hhd (s : List (ℕ × Fin m)) (r : List HdrTok) :
                        ∃ d' r'', d' ≠ .uOne ∧ encodeEnv s ++ .formStart :: r = d' :: r'' := by
                      cases s with
                      | nil => exact ⟨.formStart, r, by decide, by simp [encodeEnv_eq]⟩
                      | cons q qs =>
                        exact ⟨.bindTok, encodeUnary q.1 ++ .valTok :: encodeUnary q.2.val ++
                          encodeEnv qs ++ .formStart :: r, by decide,
                          by simp [encodeEnv_eq, List.append_assoc]⟩
                    obtain ⟨d₂, r₂, hd₂, ht₂⟩ := hhd s' r'
                    cases hremA : remA with
                    | nil =>
                      rw [hremA, List.append_nil, ht₂] at h1
                      have hmem : d₂ ∈ encodeUnary a := by rw [h1]; simp
                      rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; exact hd₂ hmem.2
                    | cons da ra =>
                      rw [hremA, ht₂] at h1
                      obtain ⟨haEq, _, _⟩ := encodeUnary_delim_inj (hneA da ra hremA) hd₂ h1
                      have hltm : p'.2.val < m := p'.2.isLt
                      omega
            · have hneVal : MCAlpha.tok tv false ≠ .tok .valTok false :=
                fun hc => htv (MCAlpha.tok.inj hc).1
              have hw := SymProg.runs_write (.sym .flagErr) .stay A
                (wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ))
              simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
              have hI := SymProg.runs_ite_false (symEq (.tok .valTok false))
                ((SymProg.move .left).seq symCmpUnaryLtDom) _
                (by rw [hcellV]; exact symEq_of_ne hneVal) hw
              have hbody := hm1.seq ((hscX.mono_band (lo' := domPos) (hi' := hi)
                (by omega) (by omega)).seq (hI.mono_band (by omega) (by omega)))
              have hcomb := SymProg.runs_loop_step (symEq (.tok .bindTok false)) _
                (by rw [hcell]; simp) hbody
                ((SymProg.runs_loop_stop (symEq (.tok .bindTok false)) _ _
                  (wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ))
                  (by rw [Function.update_self]; simp)).mono_band
                  (lo' := domPos) (hi' := hi) (by omega) (by omega))
              refine ⟨Function.update A _ (.sym .flagErr), wSepPos + 1 + ((p + 1 + x : ℕ) : ℤ),
                _, ?_, hcomb.mono_band (by omega) (by omega),
                Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
              · have hxle : x ≤ toks.length := by omega
                have h1 : 1 ≤ (ts.length + 1 + 1) := by omega
                have hmul : 3 * toks.length + 25 ≤ (ts.length + 1 + 1) * (3 * toks.length + 25) :=
                  Nat.le_mul_of_pos_left _ h1
                simp; omega
              · rintro ⟨s', r', heq⟩
                cases s' with
                | nil => simp [encodeEnv_eq] at heq
                | cons p' s' =>
                  simp only [encodeEnv_eq, List.map_cons, List.flatten_cons, List.append_assoc,
                    List.cons_append, List.cons.injEq] at heq
                  rw [hspX', hrx] at heq
                  obtain ⟨_, hdeq, _⟩ := encodeUnary_delim_inj (hneX tv remV hrx) (by decide) heq.2
                  exact htv hdeq
        · have hneB : MCAlpha.tok t false ≠ .tok .bindTok false :=
            fun hc => ht (MCAlpha.tok.inj hc).1
          refine ⟨A, wSepPos + 1 + (p : ℤ), 1, ?_, ?_,
            Or.inl ⟨[], t :: ts, by simp [encodeEnv_eq], fun _ h => ht (List.cons.inj h).1,
              fun h => absurd rfl h, rfl, by simp [encodeEnv_eq]⟩⟩
          · have h1 : 1 ≤ (t :: ts).length + 1 := by simp
            have := Nat.le_mul_of_pos_left (3 * toks.length + 25) h1; omega
          · exact (SymProg.runs_loop_stop (symEq (.tok .bindTok false)) _ A
              (wSepPos + 1 + (p : ℤ)) (by rw [hcell]; exact symEq_of_ne hneB)).mono_band
              (by omega) (by omega)
  obtain ⟨ALoop, hLoop, tL, htL, hL, hLres⟩ :=
    hLoop rest2.length (posE + 1) rest2 (le_refl _) (by omega) hdrop1 (le_refl _)
      (fun k hk0 hkp => hprefNoDom k hk0 (by omega))
  rcases hLres with ⟨s, rem', hremEq, hnoB, hnoU, hALeq, hHLeq⟩ | ⟨hloE, hhiE, herrE, hnoS⟩
  · rw [hALeq, hHLeq] at hL
    set pEnd := posE + 1 + (encodeEnv s).length
    have hlenRem : pEnd + rem'.length = toks.length := by
      have hl := congrArg List.length hremEq; simp at hl; omega
    have hdropEnd : toks.drop pEnd = rem' := by
      have h1 : (toks.drop (posE + 1)).drop (encodeEnv s).length = rem' := by
        rw [hdrop1, hremEq, List.drop_append_of_le_length (le_refl _)]; simp
      simpa [List.drop_drop, pEnd, Nat.add_comm] using h1
    cases rem' with
    | nil =>
      have hpeq : wSepPos + 1 + (pEnd : ℤ) = hi := by simp [hi, pEnd] at hlenRem ⊢; omega
      have hcell : A (wSepPos + 1 + (pEnd : ℤ)) = .sym .hdrEnd := by rw [hpeq]; exact hH.hhdrEnd
      have hw := SymProg.runs_write (.sym .flagErr) .stay A (wSepPos + 1 + (pEnd : ℤ))
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
      have hI2 := SymProg.runs_ite_false (symEq (.tok .formStart false)) SymProg.nop _
        (by rw [hcell]; simp) hw
      have hI1 := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
        (by rw [hcell]; simp) hI2
      refine ⟨Function.update A _ (.sym .flagErr), wSepPos + 1 + (pEnd : ℤ), _, ?_,
        hm0.seq (hL.seq (hI1.mono_band (by omega) (by omega))),
        Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
      · have h1 : (rest2.length + 1) * (3 * toks.length + 25) + 10 ≤
            (rest2.length + 2) * (3 * toks.length + 30) := by
          have hexp : (rest2.length + 2) * (3 * toks.length + 30) =
              (rest2.length + 1) * (3 * toks.length + 30) + (3 * toks.length + 30) := by ring
          have hm' : (rest2.length + 1) * (3 * toks.length + 25) ≤
              (rest2.length + 1) * (3 * toks.length + 30) := Nat.mul_le_mul_left _ (by omega)
          omega
        omega
      · rintro ⟨s', r', heq⟩
        rw [List.append_nil] at hremEq; rw [hremEq] at heq
        have hmem : HdrTok.formStart ∈ encodeEnv s := by rw [heq]; simp
        rcases encodeEnv_mem_tokens hmem with h | h | h <;> cases h
    | cons td rem3 =>
      have hlt : pEnd < toks.length := by simp at hlenRem; omega
      have hget : toks[pEnd]'hlt = td := by
        have hd := List.drop_eq_getElem_cons hlt
        rw [hdropEnd] at hd; exact (List.cons.inj hd).1.symm
      have hcell : A (wSepPos + 1 + (pEnd : ℤ)) = .tok td false := by
        rw [hH.htoks pEnd hlt, hget]
      by_cases htd : td = .formStart
      · subst htd
        have hI2 := SymProg.runs_ite_true (symEq (.tok .formStart false)) SymProg.nop
          (SymProg.write (.sym .flagErr) .stay) (by rw [hcell]; simp) (SymProg.runs_nop A _)
        have hI1 := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
          (by rw [hcell]; simp) hI2
        refine ⟨A, wSepPos + 1 + (pEnd : ℤ), _, ?_,
          hm0.seq (hL.seq (hI1.mono_band (by omega) (by omega))),
          Or.inl ⟨s, rem3, hremEq, rfl, rfl⟩⟩
        have h1 : (rest2.length + 1) * (3 * toks.length + 25) + 10 ≤
            (rest2.length + 2) * (3 * toks.length + 30) := by
          have hexp : (rest2.length + 2) * (3 * toks.length + 30) =
              (rest2.length + 1) * (3 * toks.length + 30) + (3 * toks.length + 30) := by ring
          have hm' : (rest2.length + 1) * (3 * toks.length + 25) ≤
              (rest2.length + 1) * (3 * toks.length + 30) := Nat.mul_le_mul_left _ (by omega)
          omega
        omega
      · have hneF : MCAlpha.tok td false ≠ .tok .formStart false := by
          intro hc; exact htd (by cases hc; rfl)
        have hw := SymProg.runs_write (.sym .flagErr) .stay A (wSepPos + 1 + (pEnd : ℤ))
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
        have hI2 := SymProg.runs_ite_false (symEq (.tok .formStart false)) SymProg.nop _
          (by rw [hcell]; exact symEq_of_ne hneF) hw
        have hI1 := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
          (by rw [hcell]; simp) hI2
        refine ⟨Function.update A _ (.sym .flagErr), wSepPos + 1 + (pEnd : ℤ), _, ?_,
          hm0.seq (hL.seq (hI1.mono_band (by omega) (by omega))),
          Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
        · have h1 : (rest2.length + 1) * (3 * toks.length + 25) + 10 ≤
              (rest2.length + 2) * (3 * toks.length + 30) := by
            have hexp : (rest2.length + 2) * (3 * toks.length + 30) =
                (rest2.length + 1) * (3 * toks.length + 30) + (3 * toks.length + 30) := by ring
            have hm' : (rest2.length + 1) * (3 * toks.length + 25) ≤
                (rest2.length + 1) * (3 * toks.length + 30) := Nat.mul_le_mul_left _ (by omega)
            omega
          omega
        · rintro ⟨s', r', heq⟩
          rw [hremEq] at heq
          have hdeq := env_delim_eq
            ⟨fun hc => hnoB rem3 (by rw [hc]), fun hne htu => hnoU hne rem3 (by rw [htu])⟩
            ⟨by decide, by decide⟩ heq
          exact htd hdeq
  · have hI1 := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop
      (SymProg.ite (symEq (.tok .formStart false)) SymProg.nop
        (SymProg.write (.sym .flagErr) .stay))
      (by rw [herrE]; simp) (SymProg.runs_nop ALoop hLoop)
    refine ⟨ALoop, hLoop, _, ?_, hm0.seq (hL.seq (hI1.mono_band (by omega) (by omega))),
      Or.inr ⟨hloE, hhiE, herrE, hnoS⟩⟩
    have hexp : (rest2.length + 2) * (3 * toks.length + 30) =
        (rest2.length + 1) * (3 * toks.length + 30) + (3 * toks.length + 30) := by ring
    have hm' : (rest2.length + 1) * (3 * toks.length + 25) ≤
        (rest2.length + 1) * (3 * toks.length + 30) := Nat.mul_le_mul_left _ (by omega)
    omega


end Papers.arxiv_2502_12939
