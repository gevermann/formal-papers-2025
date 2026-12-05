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
# Fixed-Formula Header Splicer (`spliceFixedHdr`)

This module implements and verifies `spliceFixedHdr τ φ : SymProg MCAlpha`, which validates a
post-Phase-0 fixed-formula header `encodeFixedHdrBody m s` (`0 < m`) and splices in
`.vocabStart :: encodeVocab τ` and `.formStart :: encodeFormula φ` in
`O((|τ| + |φ| + 1) * (|toks| + 1))` time so fixed-formula model checking `FOKMC_φ` reuses the
exact combined-complexity evaluator.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 3: Fixed-Formula Splicer (`spliceFixedHdr`) -/

/-- Shift the suffix `[p .. hdrEnd]` right by `k` cells (inserting `k` blanks at `[p .. p+k-1]`),
starting at `p` (where `A (p - 1)` satisfies `stopL`) and returning to `p - 1` + 1 = `p`. -/
def symShiftRightN (stopL : MCAlpha → Bool) : ℕ → SymProg MCAlpha
  | 0 => SymProg.nop
  | k + 1 =>
    (SymProg.scanR (symEq MCAlpha.blank)).seq <|
    (symShiftRightOne stopL).seq <|
    (SymProg.move .left).seq <|
    (SymProg.write (.sym .pad) .left).seq <|
    symShiftRightN (symEq (.sym .pad)) k

private def spliceEnvBody (τ : RelVocab) {O : Set RelOp} (φ : FOFormula τ O) :
    SymProg MCAlpha :=
  let vToks : List MCAlpha := (.vocabStart :: encodeVocab τ).map (fun t => .tok t false)
  let fToks : List MCAlpha :=
    ((.formStart :: encodeFormula φ).map (fun t => .tok t false)) ++ [.sym .hdrEnd]
  (SymProg.move .right).seq <|
  (SymProg.write (.sym .uMark) .left).seq <|
  (symShiftRightN (symEq (.sym .uMark)) vToks.length).seq <|
  (SymProg.scanL (symEq (.sym .uMark))).seq <|
  (SymProg.write (.tok .uOne false) .left).seq <|
  (SymProg.writeList vToks).seq <|
  (SymProg.scanR (symEq (.sym .hdrEnd))).seq <|
  (SymProg.writeList fToks).seq <|
  SymProg.scanL (symEq (.sym .wSep))

private def spliceDomAfterU (τ : RelVocab) {O : Set RelOp} (φ : FOFormula τ O) :
    SymProg MCAlpha :=
  (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
  SymProg.ite (symEq (.tok .envStart false))
    (spliceEnvBody τ φ)
    (SymProg.write (.sym .flagErr) .stay)

private def spliceDomBody (τ : RelVocab) {O : Set RelOp} (φ : FOFormula τ O) : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  SymProg.ite (symEq (.tok .uOne false))
    (spliceDomAfterU τ φ)
    (SymProg.write (.sym .flagErr) .stay)

/-- Splice fixed `vocabStart :: encodeVocab τ` and `formStart :: encodeFormula φ` into a
post-Phase-0 fixed-formula header `encodeFixedHdrBody m s` (`domStart, uOne^m, envStart, ...`),
starting and ending at `wSepPos`. On any invalid prefix, writes `.flagErr`. -/
def spliceFixedHdr (τ : RelVocab) {O : Set RelOp} (φ : FOFormula τ O) : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  SymProg.ite (symEq (.tok .domStart false))
    (spliceDomBody τ φ)
    (SymProg.write (.sym .flagErr) .stay)

private theorem runs_symShiftRightN (stopL : MCAlpha → Bool) (k : ℕ) (A : ℤ → MCAlpha)
    (p : ℤ) (l : List MCAlpha) (hstop : stopL (A (p - 1)) = true)
    (hseg : ∀ j : ℕ, (hj : j < l.length) → A (p + (j : ℤ)) = l[j]'hj)
    (hbl : ∀ i : ℤ, p + (l.length : ℤ) ≤ i → A i = MCAlpha.blank)
    (hmiss : ∀ g ∈ l, stopL g = false ∧ g ≠ MCAlpha.blank ∧ g ≠ .sym .pad) :
    (symShiftRightN stopL k).Runs A p
      (tapePatch A p (List.replicate k (.sym .pad) ++ l)) (p + (k : ℤ))
      (p - 1) (p + (k : ℤ) + (l.length : ℤ)) (k * (6 * l.length + 5)) := by
  induction k generalizing stopL A p with
  | zero =>
    simp only [symShiftRightN, List.replicate_zero, List.nil_append, Nat.cast_zero, add_zero,
      zero_mul]
    have hEq : tapePatch A p l = A := by
      funext i
      by_cases hlt : i < p
      · exact tapePatch_apply_of_lt A p l hlt
      · by_cases hge : p + (l.length : ℤ) ≤ i
        · exact tapePatch_apply_of_ge A p l hge
        · set j := (i - p).toNat
          have hj : j < l.length := by omega
          have hij : i = p + (j : ℤ) := by omega
          rw [hij, tapePatch_apply_of_mem A p l hj, hseg j hj]
    rw [hEq]
    exact (SymProg.runs_nop A p).mono_band (by omega) (by omega)
  | succ k ih =>
    set lo := p - 1
    set hi := p + ((k + 1 : ℕ) : ℤ) + (l.length : ℤ)
    have h1 : (SymProg.scanR (symEq MCAlpha.blank)).Runs A p A (p + (l.length : ℤ))
        lo hi (l.length + 1) := by
      have hsc := SymProg.runs_scanR (symEq MCAlpha.blank) A p l.length
        (fun j hj => by rw [hseg j hj]; exact symEq_of_ne (hmiss _ (List.getElem_mem hj)).2.1)
        (by rw [hbl (p + (l.length : ℤ)) (le_refl _)]; simp)
      exact hsc.mono_band (by omega) (by omega)
    have h2 : (symShiftRightOne stopL).Runs A (p + (l.length : ℤ))
        (tapePatch A p (MCAlpha.blank :: l)) (p - 1) lo hi (5 * l.length + 2) :=
      (runs_symShiftRightOne stopL A p l hstop hseg (hbl _ (le_refl _))
        (fun g hg => (hmiss g hg).1)).mono_band (by omega) (by omega)
    set A1 := tapePatch A p (MCAlpha.blank :: l)
    have h3 : (SymProg.move .left).Runs A1 (p - 1) A1 p lo hi 1 := by
      have hm := SymProg.runs_move .left A1 (p - 1)
      simp only [KTMShift.delta_left] at hm
      have heq : p - 1 + 1 = p := by omega
      rw [heq] at hm; exact hm.mono_band (by omega) (by omega)
    set A2 := Function.update A1 p (.sym .pad)
    have hA2eq : A2 = tapePatch A p (.sym .pad :: l) := by
      funext i; dsimp only [A2, A1]
      rw [tapePatch_cons, tapePatch_cons]
      by_cases hi1 : i = p
      · subst hi1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega),
          Function.update_self]
      · rw [Function.update_of_ne hi1]
        by_cases hlt : i < p + 1
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
            Function.update_of_ne hi1, Function.update_of_ne hi1]
        · by_cases hge : p + 1 + (l.length : ℤ) ≤ i
          · rw [tapePatch_apply_of_ge _ _ _ hge, tapePatch_apply_of_ge _ _ _ hge,
              Function.update_of_ne hi1, Function.update_of_ne hi1]
          · set j := (i - (p + 1)).toNat
            have hj : j < l.length := by omega
            have hij : i = p + 1 + (j : ℤ) := by omega
            rw [hij, tapePatch_apply_of_mem _ _ _ hj, tapePatch_apply_of_mem _ _ _ hj]
    have h4 : (SymProg.write (.sym .pad) .left).Runs A1 p A2 (p + 1) lo hi 1 := by
      have hw := SymProg.runs_write (.sym .pad) .left A1 p
      simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
    have hrec := ih (symEq (.sym .pad)) A2 (p + 1)
      (by rw [hA2eq]; have heq : p + 1 - 1 = p := by omega
          rw [heq]; have hm := tapePatch_apply_of_mem A p (.sym .pad :: l) (k := 0) (by simp)
          simp only [Nat.cast_zero, add_zero, List.getElem_cons_zero] at hm
          rw [hm]; simp)
      (fun j hj => by
        rw [hA2eq, tapePatch_cons, tapePatch_apply_of_mem _ _ _ hj])
      (fun i hi' => by
        rw [hA2eq, tapePatch_cons, tapePatch_apply_of_ge _ _ _ hi',
          Function.update_of_ne (by omega)]
        exact hbl i (by omega))
      (fun g hg => ⟨symEq_of_ne (hmiss g hg).2.2, (hmiss g hg).2.1, (hmiss g hg).2.2⟩)
    have hPatchEq : tapePatch A2 (p + 1) (List.replicate k (.sym .pad) ++ l) =
        tapePatch A p (List.replicate (k + 1) (.sym .pad) ++ l) := by
      rw [hA2eq, List.replicate_succ, List.cons_append, tapePatch_cons, tapePatch_cons]
      funext i
      by_cases hlt : i < p + 1
      · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
          tapePatch_apply_of_lt _ _ _ hlt]
      · by_cases hge : p + 1 + ((List.replicate k (MCAlpha.sym MCSym.pad) ++ l).length : ℤ) ≤ i
        · rw [tapePatch_apply_of_ge _ _ _ hge, tapePatch_apply_of_ge _ _ _ hge,
            tapePatch_apply_of_ge _ _ _ (by simp at hge ⊢; omega)]
        · set j := (i - (p + 1)).toNat
          have hj : j < (List.replicate k (MCAlpha.sym MCSym.pad) ++ l).length := by omega
          have hij : i = p + 1 + (j : ℤ) := by omega
          rw [hij, tapePatch_apply_of_mem _ _ _ hj, tapePatch_apply_of_mem _ _ _ hj]
    have hposEq : p + 1 + (k : ℤ) = p + ((k + 1 : ℕ) : ℤ) := by omega
    rw [hPatchEq, hposEq] at hrec
    have hcomb := h1.seq (h2.seq (h3.seq (h4.seq (hrec.mono_band (by omega) (by omega)))))
    have ht : l.length + 1 + (5 * l.length + 2 + (1 + (1 + k * (6 * l.length + 5)))) =
        (k + 1) * (6 * l.length + 5) := by ring
    simpa [symShiftRightN, ht] using hcomb

theorem runs_spliceFixedHdr (τ : RelVocab) {O : Set RelOp} (φ : FOFormula τ O)
    {A : ℤ → MCAlpha} {toks : List HdrTok} {wSepPos : ℤ} (hH : HdrTape A toks wSepPos) :
    let vLen := 1 + (encodeVocab τ).length
    let fLen := 1 + (encodeFormula φ).length
    let hi := wSepPos + (toks.length : ℤ) + (vLen : ℤ) + (fLen : ℤ) + 2
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ (vLen + 4) * (6 * toks.length + 12) + 2 * fLen + 20 ∧
      (spliceFixedHdr τ φ).Runs A wSepPos AFin hFin wSepPos hi t ∧
      ((∃ (m : ℕ) (rest : List HdrTok), 0 < m ∧
          toks = (.domStart :: encodeUnary m) ++ .envStart :: rest ∧
          let toks' := (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
            (.envStart :: rest) ++ (.formStart :: encodeFormula φ)
          HdrTape AFin toks' wSepPos ∧ hFin = wSepPos) ∨
       (wSepPos ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr ∧
        ¬ ∃ (m : ℕ) (rest : List HdrTok), 0 < m ∧
          toks = (.domStart :: encodeUnary m) ++ .envStart :: rest)) := by
  dsimp only
  set vToks : List MCAlpha := (.vocabStart :: encodeVocab τ).map (fun t => .tok t false)
  set fToks : List MCAlpha :=
    ((.formStart :: encodeFormula φ).map (fun t => .tok t false)) ++ [.sym .hdrEnd]
  set vLen := 1 + (encodeVocab τ).length
  set fLen := 1 + (encodeFormula φ).length
  set hi := wSepPos + (toks.length : ℤ) + (vLen : ℤ) + (fLen : ℤ) + 2
  have hvLen : vToks.length = vLen := by simp [vToks, vLen]; omega
  have hfLen : fToks.length = fLen + 1 := by simp [fToks, fLen]; omega
  have hm0 : (SymProg.move .left).Runs A wSepPos A (wSepPos + 1) wSepPos hi 1 := by
    have hm := SymProg.runs_move .left A wSepPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  cases toks with
  | nil =>
    have hcell : A (wSepPos + 1) = .sym .hdrEnd := by simpa using hH.hhdrEnd
    have hw := SymProg.runs_write (.sym .flagErr) .stay A (wSepPos + 1)
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hI := SymProg.runs_ite_false (symEq (.tok .domStart false)) (spliceDomBody τ φ) _
      (by rw [hcell]; simp) hw
    refine ⟨Function.update A (wSepPos + 1) (.sym .flagErr), wSepPos + 1, _, ?_,
      hm0.seq (hI.mono_band (by omega) (by omega)),
      Or.inr ⟨by omega, by omega, Function.update_self _ _ _,
        fun ⟨_, _, _, h⟩ => by simp at h⟩⟩
    have h1 : 4 * 12 ≤ (vLen + 4) * 12 := Nat.mul_le_mul_right 12 (by omega)
    simp only [List.length_nil, mul_zero, zero_add]; omega
  | cons t0 ts =>
    have hcell0 : A (wSepPos + 1) = .tok t0 false := by
      have h0 := hH.htoks 0 (by simp); simpa using h0
    by_cases ht0 : t0 = .domStart
    · subst ht0
      have hm1 : (SymProg.move .left).Runs A (wSepPos + 1) A (wSepPos + 2) wSepPos hi 1 := by
        have hm := SymProg.runs_move .left A (wSepPos + 1)
        simp only [KTMShift.delta_left] at hm
        have heq : wSepPos + 1 + 1 = wSepPos + 2 := by omega
        rw [heq] at hm; exact hm.mono_band (by omega) (by omega)
      cases ts with
      | nil =>
        have hcell1 : A (wSepPos + 2) = .sym .hdrEnd := by
          have heq : wSepPos + 2 = wSepPos + ((List.length [HdrTok.domStart] : ℕ) : ℤ) + 1 := by
            simp; omega
          rw [heq]; exact hH.hhdrEnd
        have hw := SymProg.runs_write (.sym .flagErr) .stay A (wSepPos + 2)
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
        have hI2 := SymProg.runs_ite_false (symEq (.tok .uOne false)) (spliceDomAfterU τ φ) _
          (by rw [hcell1]; simp) hw
        have hI1 := SymProg.runs_ite_true (symEq (.tok .domStart false)) _
          (SymProg.write (.sym .flagErr) .stay) (by rw [hcell0]; simp)
          (hm1.seq (hI2.mono_band (by omega) (by omega)))
        refine ⟨Function.update A (wSepPos + 2) (.sym .flagErr), wSepPos + 2, _, ?_,
          hm0.seq (hI1.mono_band (by omega) (by omega)),
          Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
        · have h1 : 4 * 18 ≤ (vLen + 4) * 18 := Nat.mul_le_mul_right 18 (by omega)
          simp only [List.length_singleton]; omega
        · rintro ⟨m, _, hm, h⟩
          have hl := congrArg List.length h; simp [encodeUnary_eq_replicate] at hl
      | cons t1 ts1 =>
        have hcell1 : A (wSepPos + 2) = .tok t1 false := by
          have heq : wSepPos + 2 = wSepPos + 1 + ((1 : ℕ) : ℤ) := by omega
          have h1 := hH.htoks 1 (by simp)
          rw [heq]; simpa using h1
        by_cases ht1 : t1 = .uOne
        · subst ht1
          obtain ⟨hsc, hsp, hdrop, hpu, hne⟩ := runs_scanUnary hH 1 (by simp)
          set m := (splitUnary ((HdrTok.domStart :: .uOne :: ts1).drop 1)).1
          set rem := (splitUnary ((HdrTok.domStart :: .uOne :: ts1).drop 1)).2
          have hmPos : 0 < m := by
            by_contra h0
            have hm0' : m = 0 := by omega
            have hsp' : HdrTok.uOne :: ts1 = encodeUnary m ++ rem := by simpa [m, rem] using hsp
            rw [hm0', encodeUnary_eq_replicate, List.replicate_zero, List.nil_append] at hsp'
            exact hne .uOne ts1 hsp'.symm rfl
          have htoksEq : (HdrTok.domStart :: .uOne :: ts1) =
              (.domStart :: encodeUnary m) ++ rem := by
            simp only [List.cons_append]
            exact congrArg (HdrTok.domStart :: ·) (by simpa [m, rem] using hsp)
          have hpos2 : wSepPos + 1 + (1 : ℕ) = wSepPos + 2 := by omega
          rw [hpos2] at hsc
          cases hrem : rem with
          | nil =>
            have hlen : 1 + m = (HdrTok.domStart :: .uOne :: ts1).length := by
              have hl := congrArg List.length htoksEq; simp [hrem,
                encodeUnary_eq_replicate] at hl ⊢; omega
            have hcellE : A (wSepPos + 1 + ((1 + m : ℕ) : ℤ)) = .sym .hdrEnd := by
              have heq : wSepPos + 1 + ((1 + m : ℕ) : ℤ) =
                  wSepPos + ((HdrTok.domStart :: .uOne :: ts1).length : ℤ) + 1 := by omega
              rw [heq]; exact hH.hhdrEnd
            have hw := SymProg.runs_write (.sym .flagErr) .stay A
              (wSepPos + 1 + ((1 + m : ℕ) : ℤ))
            simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
            have hI3 := SymProg.runs_ite_false (symEq (.tok .envStart false)) (spliceEnvBody τ φ) _
              (by rw [hcellE]; simp) hw
            have hI2 := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
              (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp)
              ((hsc.mono_band (lo' := wSepPos) (hi' := hi) (by omega) (by omega)).seq
                (hI3.mono_band (by omega) (by omega)))
            have hI1 := SymProg.runs_ite_true (symEq (.tok .domStart false)) _
              (SymProg.write (.sym .flagErr) .stay) (by rw [hcell0]; simp)
              (hm1.seq (hI2.mono_band (by omega) (by omega)))
            refine ⟨Function.update A _ (.sym .flagErr),
              wSepPos + 1 + ((1 + m : ℕ) : ℤ), _, ?_,
              hm0.seq (hI1.mono_band (by omega) (by omega)),
              Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
            · have h1 : 4 * (6 * (HdrTok.domStart :: .uOne :: ts1).length + 12) ≤
                  (vLen + 4) * (6 * (HdrTok.domStart :: .uOne :: ts1).length + 12) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            · rintro ⟨m', _, _, heq⟩
              rw [hrem, List.append_nil] at htoksEq; rw [htoksEq] at heq
              simp only [List.cons_append, List.cons.injEq] at heq
              have hmem : HdrTok.envStart ∈ encodeUnary m := by rw [heq.2]; simp
              rw [encodeUnary_eq_replicate, List.mem_replicate] at hmem; cases hmem.2
          | cons td rest =>
            have hlt : 1 + m < (HdrTok.domStart :: .uOne :: ts1).length := by
              have hl := congrArg List.length htoksEq; simp [hrem,
                encodeUnary_eq_replicate] at hl ⊢; omega
            have hgetd : (HdrTok.domStart :: .uOne :: ts1)[1 + m]'hlt = td := by
              have hd := List.drop_eq_getElem_cons hlt
              rw [hdrop, hrem] at hd; exact (List.cons.inj hd).1.symm
            have hcelld : A (wSepPos + 1 + ((1 + m : ℕ) : ℤ)) = .tok td false := by
              rw [hH.htoks (1 + m) hlt, hgetd]
            by_cases htd : td = .envStart
            · subst htd
              set pEnv : ℤ := wSepPos + 1 + ((1 + m : ℕ) : ℤ)
              set suf : List MCAlpha :=
                ((HdrTok.envStart :: rest).map (fun t => .tok t false)) ++ [.sym .hdrEnd]
              have hsufLen : suf.length = rest.length + 2 := by simp [suf]
              have htotLen :
                  (HdrTok.domStart :: .uOne :: ts1).length = 1 + m + (rest.length + 1) := by
                have hl := congrArg List.length htoksEq; simp [hrem,
                  encodeUnary_eq_replicate] at hl ⊢; omega
              have hts1Len : ts1.length + 2 = 1 + m + (rest.length + 1) := by
                simpa using htotLen
              have hprevU : A (pEnv - 1) = .tok .uOne false := by
                have heq : pEnv - 1 = wSepPos + 1 + (m : ℤ) := by simp [pEnv]; omega
                rw [heq, hH.htoks m (by omega)]
                have hgetm : (HdrTok.domStart :: .uOne :: ts1)[m]'(by omega) = .uOne := by
                  have hd : ((HdrTok.domStart :: .uOne :: ts1).drop 1)[m - 1]'(by simp; omega) =
                      (HdrTok.domStart :: .uOne :: ts1)[1 + (m - 1)]'(by omega) := List.getElem_drop
                  have h2 : (encodeUnary m ++ rem)[m - 1]'(by simp; omega) = .uOne := by
                    rw [List.getElem_append_left (by simp; omega)]; simp [encodeUnary_eq_replicate]
                  exact (Eq.trans (by congr 1; omega) hd.symm).trans
                    (Eq.trans (by congr 1) h2)
                rw [hgetm]
              have hsufSeg : ∀ j : ℕ, (hj : j < suf.length) →
                  A (pEnv + (j : ℤ)) = suf[j]'hj := by
                intro j hj
                by_cases hlast : j = rest.length + 1
                · subst hlast
                  have heq : pEnv + ((rest.length + 1 : ℕ) : ℤ) =
                      wSepPos + ((HdrTok.domStart :: .uOne :: ts1).length : ℤ) + 1 := by
                    simp [pEnv]; omega
                  rw [heq, hH.hhdrEnd]
                  simp [suf, List.getElem_append_right]
                · have hlt' : j < (HdrTok.envStart :: rest).length := by simp at hj ⊢; omega
                  have heq : pEnv + (j : ℤ) = wSepPos + 1 + ((1 + m + j : ℕ) : ℤ) := by
                    simp [pEnv]; omega
                  rw [heq, hH.htoks (1 + m + j) (by omega)]
                  have hgetJ : (HdrTok.domStart :: .uOne :: ts1)[1 + m + j]'(by omega) =
                      (HdrTok.envStart :: rest)[j]'hlt' := by
                    have hd :
                        ((HdrTok.domStart :: .uOne :: ts1).drop (1 + m))[j]'(by simp; omega) =
                        (HdrTok.domStart :: .uOne :: ts1)[1 + m + j]'(by omega) := List.getElem_drop
                    have hdrop' : (HdrTok.domStart :: .uOne :: ts1).drop (1 + m) =
                        .envStart :: rest := by rw [hdrop, hrem]
                    exact hd.symm.trans (by congr 1)
                  dsimp only [suf]
                  rw [List.getElem_append_left (by simpa using hlt'), List.getElem_map, hgetJ]
              have hsufBl : ∀ i : ℤ,
                  pEnv + (suf.length : ℤ) ≤ i → A i = MCAlpha.blank := by
                intro i hi'; exact hH.hbl i (by simp [pEnv, hsufLen] at hi' ⊢; omega)
              have hsufMiss : ∀ g ∈ suf, symEq (.sym .uMark) g = false ∧
                  g ≠ MCAlpha.blank ∧ g ≠ .sym .pad := by
                intro g hg
                simp only [suf, List.mem_append, List.mem_map, List.mem_singleton] at hg
                rcases hg with ⟨t, _, rfl⟩ | rfl
                · exact ⟨by simp, by simp, by simp⟩
                · exact ⟨by simp, by simp, by simp⟩
              have hb1 : (SymProg.move .right).Runs A pEnv A (pEnv - 1) wSepPos hi 1 := by
                have hm' := SymProg.runs_move .right A pEnv
                simp only [KTMShift.delta_right] at hm'
                have heq : pEnv + -1 = pEnv - 1 := by omega
                rw [heq] at hm'; exact hm'.mono_band (by omega) (by omega)
              set AM := Function.update A (pEnv - 1) (.sym .uMark)
              have hb2 : (SymProg.write (.sym .uMark) .left).Runs A (pEnv - 1) AM pEnv
                  wSepPos hi 1 := by
                have hw := SymProg.runs_write (.sym .uMark) .left A (pEnv - 1)
                simp only [KTMShift.delta_left] at hw
                have heq : pEnv - 1 + 1 = pEnv := by omega
                rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
              have hb3 := runs_symShiftRightN (symEq (.sym .uMark)) vToks.length AM pEnv suf
                (by dsimp only [AM]; rw [Function.update_self]; simp)
                (fun j hj => by
                  dsimp only [AM]; rw [Function.update_of_ne (by omega)]; exact hsufSeg j hj)
                (fun i hi' => by
                  dsimp only [AM]; rw [Function.update_of_ne (by omega)]; exact hsufBl i hi')
                hsufMiss
              set AS := tapePatch AM pEnv (List.replicate vToks.length (.sym .pad) ++ suf)
              have hb4 : (SymProg.scanL (symEq (.sym .uMark))).Runs AS
                  (pEnv + (vToks.length : ℤ)) AS (pEnv - 1) wSepPos hi (vToks.length + 2) := by
                have hsc := SymProg.runs_scanL (symEq (.sym .uMark)) AS
                  (pEnv + (vToks.length : ℤ)) (vToks.length + 1)
                  (fun k hk => by
                    dsimp only [AS]
                    by_cases h0 : k = 0
                    · subst h0; simp only [Nat.cast_zero, sub_zero]
                      have hmem := tapePatch_apply_of_mem AM pEnv
                        (List.replicate vToks.length (.sym .pad) ++ suf) (k := vToks.length)
                        (by simp [suf])
                      rw [hmem, List.getElem_append_right (by simp)]
                      simp [suf]
                    · set j := vToks.length - k
                      have hj : pEnv + (vToks.length : ℤ) - (k : ℤ) =
                          pEnv + (j : ℤ) := by omega
                      rw [hj, tapePatch_apply_of_mem AM pEnv _ (by simp; omega),
                        List.getElem_append_left (by simp; omega), List.getElem_replicate]
                      simp)
                  (by
                    have heq : pEnv + (vToks.length : ℤ) - ((vToks.length + 1 : ℕ) : ℤ) =
                        pEnv - 1 := by omega
                    rw [heq]; dsimp only [AS]
                    rw [tapePatch_apply_of_lt _ _ _ (by omega)]
                    dsimp only [AM]; rw [Function.update_self]; simp)
                have heq : pEnv + (vToks.length : ℤ) - ((vToks.length + 1 : ℕ) : ℤ) =
                    pEnv - 1 := by omega
                rw [heq] at hsc; exact hsc.mono_band (by omega) (by omega)
              set AR := tapePatch A pEnv (List.replicate vToks.length (.sym .pad) ++ suf)
              have hRestM : Function.update AS (pEnv - 1) (.tok .uOne false) = AR := by
                funext i; dsimp only [AS, AR, AM]
                by_cases h1 : i = pEnv - 1
                · subst h1
                  rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega), hprevU]
                · rw [Function.update_of_ne h1]
                  by_cases hlt' : i < pEnv
                  · rw [tapePatch_apply_of_lt _ _ _ hlt', tapePatch_apply_of_lt _ _ _ hlt',
                      Function.update_of_ne h1]
                  · by_cases hge' :
                      pEnv + ((List.replicate vToks.length (MCAlpha.sym MCSym.pad) ++ suf).length :
                        ℤ) ≤ i
                    · rw [tapePatch_apply_of_ge _ _ _ hge', tapePatch_apply_of_ge _ _ _ hge',
                        Function.update_of_ne h1]
                    · set j := (i - pEnv).toNat
                      have hj :
                          j < (List.replicate vToks.length (MCAlpha.sym MCSym.pad) ++ suf).length :=
                        by omega
                      have hij : i = pEnv + (j : ℤ) := by omega
                      rw [hij, tapePatch_apply_of_mem _ _ _ hj, tapePatch_apply_of_mem _ _ _ hj]
              have hb5 : (SymProg.write (.tok .uOne false) .left).Runs AS (pEnv - 1) AR pEnv
                  wSepPos hi 1 := by
                have hw := SymProg.runs_write (.tok .uOne false) .left AS (pEnv - 1)
                simp only [KTMShift.delta_left, hRestM] at hw
                have heq : pEnv - 1 + 1 = pEnv := by omega
                rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
              have hb6 := SymProg.runs_writeList vToks AR pEnv
              set AV := tapePatch AR pEnv vToks
              have hAVeq : AV = tapePatch A pEnv (vToks ++ suf) := by
                funext i; dsimp only [AV, AR]
                by_cases hlt' : i < pEnv
                · rw [tapePatch_apply_of_lt _ _ _ hlt', tapePatch_apply_of_lt _ _ _ hlt',
                    tapePatch_apply_of_lt _ _ _ hlt']
                · by_cases hltV : i < pEnv + (vToks.length : ℤ)
                  · set j := (i - pEnv).toNat
                    have hj : j < vToks.length := by omega
                    have hij : i = pEnv + (j : ℤ) := by omega
                    rw [hij, tapePatch_apply_of_mem _ _ _ hj,
                      tapePatch_apply_of_mem _ _ _ (by simp; omega),
                      List.getElem_append_left hj]
                  · rw [tapePatch_apply_of_ge _ _ _ (by omega)]
                    by_cases hltS : i < pEnv + ((vToks ++ suf).length : ℤ)
                    · set j := (i - pEnv).toNat
                      have hj1 :
                          j < (List.replicate vToks.length (MCAlpha.sym MCSym.pad) ++ suf).length :=
                        by simp at hltS ⊢; omega
                      have hj2 : j < (vToks ++ suf).length := by omega
                      have hij : i = pEnv + (j : ℤ) := by omega
                      rw [hij, tapePatch_apply_of_mem _ _ _ hj1, tapePatch_apply_of_mem _ _ _ hj2]
                      simp only [List.getElem_append_right
                          (by simp; omega :
                            (List.replicate vToks.length (MCAlpha.sym MCSym.pad)).length ≤ j),
                        List.getElem_append_right (by omega : vToks.length ≤ j),
                        List.length_replicate]
                    · rw [tapePatch_apply_of_ge _ _ _ (by simp at hltS ⊢; omega),
                        tapePatch_apply_of_ge _ _ _ (by omega)]
              set pHdrOld : ℤ := pEnv + (vToks.length : ℤ) + ((rest.length + 1 : ℕ) : ℤ)
              have hb7 : (SymProg.scanR (symEq (.sym .hdrEnd))).Runs AV
                  (pEnv + (vToks.length : ℤ)) AV pHdrOld wSepPos hi (rest.length + 2) := by
                have hsc := SymProg.runs_scanR (symEq (.sym .hdrEnd)) AV
                  (pEnv + (vToks.length : ℤ)) (rest.length + 1)
                  (fun k hk => by
                    rw [hAVeq]
                    have heq : pEnv + (vToks.length : ℤ) + (k : ℤ) =
                        pEnv + ((vToks.length + k : ℕ) : ℤ) := by omega
                    rw [heq, tapePatch_apply_of_mem A pEnv (vToks ++ suf) (by simp [suf]; omega),
                      List.getElem_append_right (by omega)]
                    have hsub : vToks.length + k - vToks.length = k := by omega
                    simp only [hsub, suf]
                    rw [List.getElem_append_left (by simp; omega), List.getElem_map]
                    simp)
                  (by
                    rw [hAVeq]
                    have heq : pEnv + (vToks.length : ℤ) + ((rest.length + 1 : ℕ) : ℤ) =
                        pEnv + ((vToks.length + (rest.length + 1) : ℕ) : ℤ) := by omega
                    rw [heq, tapePatch_apply_of_mem A pEnv (vToks ++ suf) (by simp [suf]),
                      List.getElem_append_right (by omega)]
                    have hsub : vToks.length + (rest.length + 1) - vToks.length =
                        rest.length + 1 := by omega
                    simp only [hsub, suf]
                    rw [List.getElem_append_right (by simp)]
                    simp)
                exact hsc.mono_band (by omega) (by omega)
              have hb8 := SymProg.runs_writeList fToks AV pHdrOld
              set AFin := tapePatch AV pHdrOld fToks
              set toks' := (.domStart :: encodeUnary m) ++ (.vocabStart :: encodeVocab τ) ++
                (.envStart :: rest) ++ (.formStart :: encodeFormula φ)
              have htoks'Len : toks'.length = 1 + m + vLen + (rest.length + 1) + fLen := by
                simp [toks', encodeUnary_eq_replicate, vLen, fLen]; omega
              have hHdrFin : HdrTape AFin toks' wSepPos := by
                have hAFinPatch : AFin = tapePatch A pEnv
                    (vToks ++ ((HdrTok.envStart :: rest).map (fun t => .tok t false)) ++
                      fToks) := by
                  funext i; dsimp only [AFin]; rw [hAVeq]
                  have hsplit : vToks ++ suf =
                      (vToks ++ ((HdrTok.envStart :: rest).map (fun t => .tok t false))) ++
                        [.sym .hdrEnd] := by simp [suf, List.append_assoc]
                  have hp1 : pEnv + ((vToks ++ ((HdrTok.envStart :: rest).map
                      (fun t => MCAlpha.tok t false))).length : ℤ) = pHdrOld := by
                    simp [pHdrOld]; omega
                  have h1 : tapePatch A pEnv (vToks ++ suf) =
                      tapePatch (tapePatch A pEnv
                        (vToks ++ ((HdrTok.envStart :: rest).map (fun t => .tok t false))))
                        pHdrOld [.sym .hdrEnd] := by
                    rw [hsplit, tapePatch_append, hp1]
                  have h2 : tapePatch A pEnv
                        (vToks ++ ((HdrTok.envStart :: rest).map (fun t => .tok t false)) ++
                          fToks) =
                      tapePatch (tapePatch A pEnv
                        (vToks ++ ((HdrTok.envStart :: rest).map (fun t => .tok t false))))
                        pHdrOld fToks := by
                    rw [tapePatch_append, hp1]
                  rw [h1, h2]
                  by_cases hlt' : i < pHdrOld
                  · rw [tapePatch_apply_of_lt _ _ _ hlt', tapePatch_apply_of_lt _ _ _ hlt',
                      tapePatch_apply_of_lt _ _ _ hlt']
                  · by_cases hltF : i < pHdrOld + (fToks.length : ℤ)
                    · set j := (i - pHdrOld).toNat
                      have hj : j < fToks.length := by omega
                      have hij : i = pHdrOld + (j : ℤ) := by omega
                      rw [hij, tapePatch_apply_of_mem _ _ _ hj, tapePatch_apply_of_mem _ _ _ hj]
                    · rw [tapePatch_apply_of_ge _ pHdrOld fToks (by omega),
                        tapePatch_apply_of_ge _ pHdrOld fToks (by omega),
                        tapePatch_apply_of_ge _ pHdrOld _ (by simp [hfLen] at hltF ⊢; omega)]
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · rw [hAFinPatch, tapePatch_apply_of_lt _ _ _ (by simp [pEnv]; omega), hH.hwSep]
                · intro t ht
                  simp only [toks', List.mem_append, List.mem_cons] at ht
                  rcases ht with (((rfl | hu) | (rfl | hv)) | (rfl | hr)) | (rfl | hf)
                  · decide
                  · exact encodeUnary_no_endHdr m t hu
                  · decide
                  · exact encodeVocab_no_endHdr τ t hv
                  · decide
                  · exact hH.hnoEnd t (by rw [htoksEq, hrem]; simp [hr])
                  · decide
                  · exact encodeFormula_no_endHdr φ t hf
                · intro k hk
                  rw [hAFinPatch]
                  by_cases hk1 : k < 1 + m
                  · rw [tapePatch_apply_of_lt _ _ _ (by simp [pEnv]; omega),
                      hH.htoks k (by omega)]
                    have hget1 : (HdrTok.domStart :: .uOne :: ts1)[k]'(by omega) =
                        toks'[k]'hk := by
                      have hL1 : (HdrTok.domStart :: encodeUnary m).length = 1 + m := by
                        simp [encodeUnary_eq_replicate]; omega
                      have hgA : ((HdrTok.domStart :: encodeUnary m) ++ (.envStart :: rest))[k]'(by
                          simp [encodeUnary_eq_replicate]; omega) =
                          (HdrTok.domStart :: encodeUnary m)[k]'(by omega) :=
                        List.getElem_append_left (by omega)
                      have hgB : toks'[k]'hk =
                          (HdrTok.domStart :: encodeUnary m)[k]'(by omega) := by
                        simp only [toks', List.append_assoc]
                        exact List.getElem_append_left (by omega)
                      rw [hrem] at htoksEq
                      exact (Eq.trans (by congr 1) hgA).trans hgB.symm
                    rw [hget1]
                  · set j := k - (1 + m)
                    have hpos : wSepPos + 1 + (k : ℤ) = pEnv + (j : ℤ) := by simp [pEnv]; omega
                    rw [hpos, tapePatch_apply_of_mem _ _ _
                      (by simp [vToks, fToks] at hk htoks'Len ⊢; omega)]
                    have htoks'Split : toks' = (HdrTok.domStart :: encodeUnary m) ++
                        ((.vocabStart :: encodeVocab τ) ++ (.envStart :: rest) ++
                          (.formStart :: encodeFormula φ)) := by
                      simp [toks', List.append_assoc]
                    have hlistEq :
                        vToks ++ ((HdrTok.envStart :: rest).map (fun t => .tok t false)) ++ fToks =
                        (((.vocabStart :: encodeVocab τ) ++ (.envStart :: rest) ++
                          (.formStart :: encodeFormula φ)).map (fun t => .tok t false)) ++
                          [.sym .hdrEnd] := by
                      simp [vToks, fToks, List.append_assoc]
                    have hjLt : j < ((.vocabStart :: encodeVocab τ) ++ (.envStart :: rest) ++
                        (.formStart :: encodeFormula φ)).length := by
                      simp [vLen, fLen] at hk htoks'Len ⊢; omega
                    have hgetR :
                        (vToks ++ ((HdrTok.envStart :: rest).map (fun t => .tok t false)) ++
                          fToks)[j]'(by simp [vToks, fToks] at hk htoks'Len ⊢; omega) =
                        MCAlpha.tok (((.vocabStart :: encodeVocab τ) ++ (.envStart :: rest) ++
                          (.formStart :: encodeFormula φ))[j]'hjLt) false := by
                      have hg2 : ((((.vocabStart :: encodeVocab τ) ++ (.envStart :: rest) ++
                            (.formStart :: encodeFormula φ)).map (fun t => .tok t false)) ++
                            [MCAlpha.sym MCSym.hdrEnd])[j]'(by simp; omega) =
                          MCAlpha.tok (((.vocabStart :: encodeVocab τ) ++ (.envStart :: rest) ++
                            (.formStart :: encodeFormula φ))[j]'hjLt) false := by
                        rw [List.getElem_append_left (by simpa using hjLt), List.getElem_map]
                      exact Eq.trans (by congr 1) hg2
                    rw [hgetR]
                    congr 1
                    have hgT : toks'[k]'hk =
                        (((.vocabStart :: encodeVocab τ) ++ (.envStart :: rest) ++
                          (.formStart :: encodeFormula φ))[j]'hjLt) := by
                      simp only [htoks'Split]
                      rw [List.getElem_append_right (by simp [encodeUnary_eq_replicate]; omega)]
                      congr 1; simp [encodeUnary_eq_replicate, j]; omega
                    exact hgT.symm
                · rw [hAFinPatch]
                  set jEnd := vToks.length + (rest.length + 1) + fLen
                  have heq : wSepPos + (toks'.length : ℤ) + 1 = pEnv + (jEnd : ℤ) := by
                    simp [pEnv, jEnd, htoks'Len, hvLen]; omega
                  rw [heq, tapePatch_apply_of_mem _ _ _ (by simp [jEnd, hfLen]; omega)]
                  rw [List.getElem_append_right (by simp [jEnd])]
                  simp only [show jEnd - (vToks ++ List.map (fun t => MCAlpha.tok t false)
                      (HdrTok.envStart :: rest)).length = fLen by simp [jEnd]]
                  have hsub : 1 + (encodeFormula φ).length = (encodeFormula φ).length + 1 := by
                    omega
                  simp only [fToks, fLen, List.map_cons, List.cons_append, hsub,
                    List.getElem_cons_succ, List.getElem_append_right
                      (by simp : (List.map (fun t => MCAlpha.tok t false)
                        (encodeFormula φ)).length ≤ (encodeFormula φ).length)]
                  simp
                · intro i hi'
                  rw [hAFinPatch, tapePatch_apply_of_ge _ _ _
                    (by simp [pEnv, hvLen, hfLen, htoks'Len] at hi' ⊢; omega)]
                  exact hH.hbl i (by simp [htoks'Len, htotLen] at hi' ⊢; omega)
              set dBack := (pHdrOld + (fToks.length : ℤ) - wSepPos).toNat
              have hdBack : pHdrOld + (fToks.length : ℤ) - (dBack : ℤ) = wSepPos := by omega
              have hb9 : (SymProg.scanL (symEq (.sym .wSep))).Runs AFin
                  (pHdrOld + (fToks.length : ℤ)) AFin wSepPos wSepPos hi (dBack + 1) := by
                have hsc := SymProg.runs_scanL (symEq (.sym .wSep)) AFin
                  (pHdrOld + (fToks.length : ℤ)) dBack
                  (fun k hk => by
                    set i := pHdrOld + (fToks.length : ℤ) - (k : ℤ)
                    by_cases hgt : wSepPos + (toks'.length : ℤ) + 1 < i
                    · rw [hHdrFin.hbl i hgt]; simp
                    · by_cases heqE : i = wSepPos + (toks'.length : ℤ) + 1
                      · rw [heqE, hHdrFin.hhdrEnd]; simp
                      · set q := (i - (wSepPos + 1)).toNat
                        have hq : i = wSepPos + 1 + (q : ℤ) := by omega
                        rw [hq, hHdrFin.htoks q (by omega)]; simp)
                  (by rw [hdBack, hHdrFin.hwSep]; simp)
                rw [hdBack] at hsc; exact hsc.mono_band (by omega) (by omega)
              have hbody := hb1.seq (hb2.seq ((hb3.mono_band (lo' := wSepPos) (hi' := hi)
                (by omega) (by omega)).seq (hb4.seq (hb5.seq
                ((hb6.mono_band (lo' := wSepPos) (hi' := hi) (by omega) (by omega)).seq
                (hb7.seq ((hb8.mono_band (lo' := wSepPos) (hi' := hi) (by omega) (by omega)).seq
                hb9)))))))
              have hI3 := SymProg.runs_ite_true (symEq (.tok .envStart false)) _
                (SymProg.write (.sym .flagErr) .stay) (by rw [hcelld]; simp) hbody
              have hI2 := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
                (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp)
                ((hsc.mono_band (lo' := wSepPos) (hi' := hi) (by omega) (by omega)).seq
                  (hI3.mono_band (by omega) (by omega)))
              have hI1 := SymProg.runs_ite_true (symEq (.tok .domStart false)) _
                (SymProg.write (.sym .flagErr) .stay) (by rw [hcell0]; simp)
                (hm1.seq (hI2.mono_band (by omega) (by omega)))
              rw [hrem] at htoksEq
              refine ⟨AFin, wSepPos, _, ?_, hm0.seq (hI1.mono_band (by omega) (by omega)),
                Or.inl ⟨m, rest, hmPos, htoksEq, hHdrFin, rfl⟩⟩
              have hdB : dBack ≤ (HdrTok.domStart :: .uOne :: ts1).length + vLen + fLen + 2 := by
                simp [dBack, pHdrOld, pEnv, hvLen, hfLen, htotLen]; omega
              have hgap : 6 * suf.length + 5 + 4 ≤
                  6 * (HdrTok.domStart :: .uOne :: ts1).length + 12 := by
                simp [hsufLen, htotLen]; omega
              have hmul1 : vToks.length * (6 * suf.length + 5) + 4 * vLen ≤
                  vLen * (6 * (HdrTok.domStart :: .uOne :: ts1).length + 12) := by
                rw [hvLen]
                have h1 := Nat.mul_le_mul_left vLen hgap
                have h2 : vLen * (6 * suf.length + 5 + 4) =
                    vLen * (6 * suf.length + 5) + 4 * vLen := by ring
                omega
              have hexp : (vLen + 4) * (6 * (HdrTok.domStart :: .uOne :: ts1).length + 12) =
                  vLen * (6 * (HdrTok.domStart :: .uOne :: ts1).length + 12) +
                    4 * (6 * (HdrTok.domStart :: .uOne :: ts1).length + 12) := by ring
              omega
            · have hneA : MCAlpha.tok td false ≠ .tok .envStart false :=
                fun hc => htd (MCAlpha.tok.inj hc).1
              have hw := SymProg.runs_write (.sym .flagErr) .stay A
                (wSepPos + 1 + ((1 + m : ℕ) : ℤ))
              simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
              have hI3 := SymProg.runs_ite_false (symEq (.tok .envStart false))
                (spliceEnvBody τ φ) _ (by rw [hcelld]; exact symEq_of_ne hneA) hw
              have hI2 := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
                (SymProg.write (.sym .flagErr) .stay) (by rw [hcell1]; simp)
                ((hsc.mono_band (lo' := wSepPos) (hi' := hi) (by omega) (by omega)).seq
                  (hI3.mono_band (by omega) (by omega)))
              have hI1 := SymProg.runs_ite_true (symEq (.tok .domStart false)) _
                (SymProg.write (.sym .flagErr) .stay) (by rw [hcell0]; simp)
                (hm1.seq (hI2.mono_band (by omega) (by omega)))
              refine ⟨Function.update A _ (.sym .flagErr),
                wSepPos + 1 + ((1 + m : ℕ) : ℤ), _, ?_,
                hm0.seq (hI1.mono_band (by omega) (by omega)),
                Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
              · have h1 : 4 * (6 * (HdrTok.domStart :: .uOne :: ts1).length + 12) ≤
                    (vLen + 4) * (6 * (HdrTok.domStart :: .uOne :: ts1).length + 12) :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              · rintro ⟨m', rest', _, heq⟩
                rw [hrem] at htoksEq; rw [htoksEq] at heq
                simp only [List.cons_append, List.cons.injEq] at heq
                obtain ⟨_, hdeq, _⟩ :=
                  encodeUnary_delim_inj (hne td rest hrem) (by decide) heq.2
                exact htd hdeq
        · have hneA : MCAlpha.tok t1 false ≠ .tok .uOne false :=
            fun hc => ht1 (MCAlpha.tok.inj hc).1
          have hw := SymProg.runs_write (.sym .flagErr) .stay A (wSepPos + 2)
          simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
          have hI2 := SymProg.runs_ite_false (symEq (.tok .uOne false)) (spliceDomAfterU τ φ) _
            (by rw [hcell1]; exact symEq_of_ne hneA) hw
          have hI1 := SymProg.runs_ite_true (symEq (.tok .domStart false)) _
            (SymProg.write (.sym .flagErr) .stay) (by rw [hcell0]; simp)
            (hm1.seq (hI2.mono_band (by omega) (by omega)))
          refine ⟨Function.update A (wSepPos + 2) (.sym .flagErr), wSepPos + 2, _, ?_,
            hm0.seq (hI1.mono_band (by omega) (by omega)),
            Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
          · have h1 : 4 * (6 * (HdrTok.domStart :: t1 :: ts1).length + 12) ≤
                (vLen + 4) * (6 * (HdrTok.domStart :: t1 :: ts1).length + 12) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · rintro ⟨m, _, hm, heq⟩
            cases m with
            | zero => omega
            | succ m' =>
              simp only [encodeUnary_eq_replicate, List.replicate_succ, List.cons_append,
                List.cons.injEq] at heq
              exact ht1 heq.2.1
    · have hneA : MCAlpha.tok t0 false ≠ .tok .domStart false :=
        fun hc => ht0 (MCAlpha.tok.inj hc).1
      have hw := SymProg.runs_write (.sym .flagErr) .stay A (wSepPos + 1)
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
      have hI1 := SymProg.runs_ite_false (symEq (.tok .domStart false)) (spliceDomBody τ φ) _
        (by rw [hcell0]; exact symEq_of_ne hneA) hw
      refine ⟨Function.update A (wSepPos + 1) (.sym .flagErr), wSepPos + 1, _, ?_,
        hm0.seq (hI1.mono_band (by omega) (by omega)),
        Or.inr ⟨by omega, by omega, Function.update_self _ _ _, ?_⟩⟩
      · have h1 : 4 * (6 * (t0 :: ts).length + 12) ≤
            (vLen + 4) * (6 * (t0 :: ts).length + 12) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · rintro ⟨_, _, _, heq⟩
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ht0 heq.1

end Papers.arxiv_2502_12939

