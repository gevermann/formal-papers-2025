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

public import Papers.arxiv_2502_12939.ModelCheckingExtArith
import Mathlib.Tactic.Linarith

/-!
# Input Indexing, Length Comparison, and Slot Comparison (`ModelCheckingExtSub`)

This module provides the remaining verified `ExtTape` subroutines used by `ModelCheckingExt`:

1. `eraseScratch`: erases any non-blank scratch suffix `suf` right of `.workEnd` back to `.blank`.
2. `readInputAtScratch`: non-destructively reads `xs[idx]` into `rSave` (given `uOne^idx` right of
   `.workEnd`, `idx < xs.length`), preserving `xs` intact and erasing scratch back to `.blank`.
3. `compareScratchWithN`: non-destructively compares scratch tally `L` against `xs.length`,
   leaving `.uMark2` (`L < N`), `.uMark` (`L = N`), or `.sep` (`L > N`) at `wEnd + 1`.
4. `cmpSlotsNeq`: compares two unary slots `k₁, k₂`, leaving `.uMark2` at `wEnd + 1` iff
   `slotVal m vals k₁ ≠ slotVal m vals k₂` and `.blank` otherwise.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section ScratchComparisonAndInput

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}
variable {σ : RelVocab} {subM : Fin σ.numRels × Bool → KTuringMachine K bo} {D : ℕ}

/-- Erase every non-blank cell starting at `wEnd + 1` up to the first `.blank`, returning to `wEnd`.
-/
def eraseScratch : ExtProg σ subM D :=
  (KTMProg.move rDef .left).seq <|
  (KTMProg.whileCell rDef (extNotSym .blank) (KTMProg.writeSym rDef .blank .left)).seq <|
  KTMProg.scanLeft rDef (extIsSym .workEnd)

theorem runs_eraseScratch {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (suf : List (ExtSym σ subM ⊕ K))
    (hsuf : ∀ x ∈ suf, x ≠ .inl .blank) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (eraseScratch (σ := σ) (subM := subM) (D := D)).Runs
      regs (extPatch T (wEnd + 1) suf) wEnd regs T wEnd wEnd (wEnd + (suf.length : ℤ) + 1) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set hi : ℤ := wEnd + (suf.length : ℤ) + 1
  have h1 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs (extPatch T (wEnd + 1) suf) wEnd).mono_band
    (lo' := wEnd) (hi' := hi) (by simp) (by dsimp only [hi, KTMShift.delta_left]; omega)
  simp only [KTMShift.delta_left] at h1
  let TSt : ℕ → (ℤ → ExtSym σ subM ⊕ K) := fun done =>
    extPatch T (wEnd + 1) (List.replicate done (.inl .blank) ++ suf.drop done)
  have hTSt0 : TSt 0 = extPatch T (wEnd + 1) suf := by simp [TSt]
  have hTStF : TSt suf.length = T := by
    funext i; dsimp only [TSt]
    rw [List.drop_eq_nil_of_le (le_refl _), List.append_nil]
    by_cases h1i : wEnd + 1 ≤ i ∧ i < wEnd + 1 + (suf.length : ℤ)
    · set u := (i - (wEnd + 1)).toNat
      rw [show i = wEnd + 1 + (u : ℤ) by omega,
        extPatch_mem _ _ _ (by simp; omega), List.getElem_replicate,
        hT.hgt_wEnd _ (by omega)]
    · by_cases hlt : i < wEnd + 1
      · rw [extPatch_lt _ _ _ hlt]
      · rw [extPatch_ge _ _ _ (by simp; omega)]
  have hLoop : ∀ rem done : ℕ, done + rem = suf.length →
      ∃ t : ℕ, (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .blank)
        (KTMProg.writeSym rDef .blank .left)).Runs
        regs (TSt done) (wEnd + 1 + (done : ℤ))
        regs T (wEnd + 1 + (suf.length : ℤ)) wEnd hi t := by
    intro rem
    induction rem with
    | zero =>
      intro done hd
      have hdeq : done = suf.length := by omega
      subst hdeq
      rw [hTStF]
      have hbl : T (wEnd + 1 + (suf.length : ℤ)) = .inl .blank := hT.hgt_wEnd _ (by omega)
      exact ⟨1, (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .blank) _ regs T
        (wEnd + 1 + (suf.length : ℤ)) (by rw [hbl]; simp)).mono_band
        (lo' := wEnd) (hi' := hi) (by omega) (by dsimp only [hi]; omega)⟩
    | succ rem ih =>
      intro done hd
      have hdl : done < suf.length := by omega
      have hAtD : TSt done (wEnd + 1 + (done : ℤ)) = suf[done]'hdl := by
        dsimp only [TSt]
        rw [extPatch_mem _ _ _ (by simp; omega), List.getElem_append_right (by simp)]
        simp
      have hNotB : suf[done]'hdl ≠ .inl .blank := hsuf _ (List.getElem_mem hdl)
      have hUpd : Function.update (TSt done) (wEnd + 1 + (done : ℤ)) (.inl .blank) =
          TSt (done + 1) := by
        funext i; dsimp only [TSt]
        by_cases h1i : i = wEnd + 1 + (done : ℤ)
        · subst h1i
          rw [Function.update_self, extPatch_mem _ _ _ (by simp; omega),
            List.getElem_append_left (by simp), List.getElem_replicate]
        · rw [Function.update_of_ne h1i]
          by_cases hlt : i < wEnd + 1
          · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
          · by_cases hin : i < wEnd + 1 + (suf.length : ℤ)
            · set u := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (u : ℤ) by omega,
                extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
              by_cases hu : u < done
              · rw [List.getElem_append_left (by simp [hu]),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_replicate, List.getElem_replicate]
              · have hugt : done < u := by omega
                rw [List.getElem_append_right (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp only [List.length_replicate, List.getElem_drop]
                congr 1; omega
            · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega)]
      have hW := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .blank .left regs (TSt done)
        (wEnd + 1 + (done : ℤ))).mono_band (lo' := wEnd) (hi' := hi)
        (by simp; omega) (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left, hUpd,
        show wEnd + 1 + (done : ℤ) + 1 = wEnd + 1 + ((done + 1 : ℕ) : ℤ) by omega] at hW
      obtain ⟨tR, hR⟩ := ih (done + 1) (by omega)
      exact ⟨_, (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .blank)
        (KTMProg.writeSym rDef .blank .left)
        (by
          rw [hAtD]
          rcases hc : suf[done]'hdl with g | v
          · simp only [extNotSym_inl_decide, Bool.not_eq_true', decide_eq_false_iff_not]
            intro he; exact hNotB (by rw [hc, he])
          · rfl) hW hR).mono_band
        (lo' := wEnd) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)⟩
  obtain ⟨tL, hL⟩ := hLoop suf.length 0 (zero_add _)
  rw [hTSt0, Nat.cast_zero, add_zero] at hL
  have hBack : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
      regs T (wEnd + 1 + (suf.length : ℤ)) regs T wEnd wEnd hi (suf.length + 2) := by
    have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd) regs T
      (wEnd + 1 + (suf.length : ℤ)) (suf.length + 1)
      (fun j hj => by rw [hT.hgt_wEnd _ (by omega)]; simp)
      (by rw [show wEnd + 1 + (suf.length : ℤ) - ((suf.length + 1 : ℕ) : ℤ) = wEnd by omega,
            hT.hat_wEnd]; simp)
    rw [show wEnd + 1 + (suf.length : ℤ) - ((suf.length + 1 : ℕ) : ℤ) = wEnd by omega] at hsc
    exact hsc.mono_band (le_refl _) (by dsimp only [hi]; omega)
  exact ⟨_, h1.seq (hL.seq hBack)⟩

/-- Helper: scan right from `1 + j` (where `1 + j` holds `.uMark2`) to `.workEnd`, preserving
any tape equal to `T` on `[1 + j + 1, wEnd]`. -/
private theorem scanR_wEnd_from_mark2 {xs : List K} {m : ℕ} {vals : List ℕ}
    {T T' : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) {pos : ℤ}
    (hpos : pos ≤ extWEnd (σ := σ) (subM := subM) xs m vals)
    (hAgree : ∀ i : ℤ, pos ≤ i → i ≤ extWEnd (σ := σ) (subM := subM) xs m vals → T' i = T i) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
      regs T' pos regs T' wEnd pos wEnd ((wEnd - pos).toNat + 1) := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  have hsc := (scanR_wEnd_runs (D := D) hT regs hpos).congr_tape (T₂ := T') hAgree
  have hEq : (fun i => if pos ≤ i ∧ i ≤ wEnd then T i else T' i) = T' := by
    funext i; split_ifs with hb
    · exact (hAgree i hb.1 hb.2).symm
    · rfl
  rwa [hEq] at hsc

/-- Non-destructively read `xs[idx]` into `rSave` given `uOne^idx` right of `wEnd` (`idx < N`),
restoring `xs` bit-for-bit and erasing scratch back to `.blank`. -/
def readInputAtScratch : ExtProg σ subM D :=
  (KTMProg.scanLeft rDef (extIsSym .cell0)).seq <|
  (KTMProg.move rDef .left).seq <|
  (KTMProg.move rDef .left).seq <|
  (KTMProg.loadReg rSave .stay).seq <|
  (KTMProg.writeSym rDef .uMark2 .left).seq <|
  (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
  (KTMProg.move rDef .left).seq <|
  (KTMProg.whileCell rDef (extIsSym .uOne) <|
    (KTMProg.writeSym rDef .uMark .right).seq <|
    (KTMProg.scanLeft rDef (extIsSym .uMark2)).seq <|
    (KTMProg.restoreFromReg rDef rSave .left).seq <|
    (KTMProg.loadReg rSave .stay).seq <|
    (KTMProg.writeSym rDef .uMark2 .left).seq <|
    (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
    (KTMProg.move rDef .left).seq <|
    KTMProg.scanRight rDef (extNotSym .uMark)).seq <|
  (KTMProg.scanLeft rDef (extIsSym .uMark2)).seq <|
  (KTMProg.restoreFromReg rDef rSave .left).seq <|
  (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
  eraseScratch

theorem runs_readInputAtScratch {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) {idx : ℕ} (hidx : idx < xs.length) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (readInputAtScratch (σ := σ) (subM := subM) (D := D)).Runs
      regs (extPatch T (wEnd + 1) (List.replicate idx (.inl .uOne))) wEnd
      (Function.update regs rSave (xs[idx]'hidx)) T wEnd
      (-1) (wEnd + (idx : ℤ) + 2) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set hi : ℤ := wEnd + (idx : ℤ) + 2
  have hwGt := hT.wEnd_gt_inEnd
  have hN := hT.hN
  -- State builder at cursor `j ≤ idx`: cell `1 + j` has `.uMark2`, scratch has `uMark^j ++
  -- uOne^(idx - j)`.
  let TCur : ℕ → (ℤ → ExtSym σ subM ⊕ K) := fun j =>
    extPatch (Function.update T (1 + (j : ℤ)) (.inl .uMark2)) (wEnd + 1)
      (List.replicate j (.inl .uMark) ++ List.replicate (idx - j) (.inl .uOne))
  have hTCur_m2 (j : ℕ) (hj : j ≤ idx) : TCur j (1 + (j : ℤ)) = .inl .uMark2 := by
    dsimp only [TCur]; rw [extPatch_lt _ _ _ (by omega), Function.update_self]
  have hTCur_ne_m2 (j : ℕ) (hj : j ≤ idx) {i : ℤ} (hi1 : 1 + (j : ℤ) < i) :
      TCur j i ≠ .inl .uMark2 := by
    dsimp only [TCur]
    by_cases hle : i < wEnd + 1
    · rw [extPatch_lt _ _ _ hle, Function.update_of_ne (by omega)]; exact hT.ne_uMark2 i
    · by_cases hin : i < wEnd + 1 + (idx : ℤ)
      · set u := (i - (wEnd + 1)).toNat
        have hu : u < (List.replicate j (Sum.inl (β := K) (ExtSym.uMark (σ := σ) (subM := subM))) ++
            List.replicate (idx - j)
              (Sum.inl (β := K) (ExtSym.uOne (σ := σ) (subM := subM)))).length := by simp; omega
        rw [show i = wEnd + 1 + (u : ℤ) by omega, extPatch_mem _ _ _ hu]
        have hmem := List.getElem_mem hu
        simp only [List.mem_append, List.mem_replicate] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; simp)
      · rw [extPatch_ge _ _ _ (by simp; omega),
        Function.update_of_ne (by omega)]; exact hT.ne_uMark2 i
  -- Step 1: scanLeft to `.cell0` (`-1`), move right twice to `1`, load `xs[0]`, write `.uMark2
  -- .left`,
  -- scanRight to `wEnd`, move `.left` to `wEnd + 1`.
  set T0 := extPatch T (wEnd + 1) (List.replicate idx (.inl .uOne))
  have h1 := ((scanL_cell0_runs (D := D) hT regs (h := wEnd) (by omega) (le_refl _)).congr_tape
    (T₂ := T0) (fun i _ hi2 => extPatch_lt _ _ _ (by omega))).mono_band (lo' := -1) (hi' := hi)
    (le_refl _) (by dsimp only [hi]; omega)
  have hT0Eq : (fun i => if -1 ≤ i ∧ i ≤ wEnd then T i else T0 i) = T0 := by
    funext i; split_ifs with hb
    · exact (extPatch_lt T (wEnd + 1) _ (by omega)).symm
    · rfl
  rw [hT0Eq] at h1
  have h2 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs T0 (-1)).mono_band
    (lo' := -1) (hi' := hi) (by simp) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_left, show (-1 : ℤ) + 1 = 0 by omega] at h2
  have h3 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs T0 0).mono_band
    (lo' := -1) (hi' := hi) (by simp) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_left, zero_add] at h3
  have hT0_1 : T0 1 = .inr (xs[0]'(by omega)) := by
    dsimp only [T0]; rw [extPatch_lt _ _ _ (by omega)]
    simpa using hT.hxs 0 (by omega)
  have h4 := (KTMProg.runs_loadReg (K := K) (bo := bo) (blank := .blank)
    (rSave (σ := σ) (subM := subM) (D := D)) .stay regs T0 1 hT0_1).mono_band
    (lo' := -1) (hi' := hi) (by simp) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_stay, add_zero] at h4
  have hUpd0 : Function.update T0 1 (.inl .uMark2) = TCur 0 := by
    funext i; dsimp only [T0, TCur]
    by_cases h1i : i = 1
    · subst h1i
      rw [Function.update_self, extPatch_lt _ _ _ (by omega)]
      simp only [Nat.cast_zero, add_zero, Function.update_self]
    · rw [Function.update_of_ne h1i]
      by_cases hlt : i < wEnd + 1
      · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt, Function.update_of_ne (by omega)]
      · by_cases hin : i < wEnd + 1 + (idx : ℤ)
        · set u := (i - (wEnd + 1)).toNat
          rw [show i = wEnd + 1 + (u : ℤ) by omega,
            extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
          simp
        · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega),
            Function.update_of_ne (by omega)]
  have h5 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .left
    (Function.update regs rSave (xs[0]'(by omega))) T0 1).mono_band
    (lo' := -1) (hi' := hi) (by simp) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_left, hUpd0, show (1 : ℤ) + 1 = 2 by omega] at h5
  have h6 := (scanR_wEnd_from_mark2 (D := D) hT (Function.update regs rSave (xs[0]'(by omega)))
    (T' := TCur 0) (pos := 2) (by omega)
    (fun i hi1 hi2 => by
      dsimp only [TCur]; rw [extPatch_lt _ _ _ (by omega),
        Function.update_of_ne (by omega)])).mono_band
    (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
  have h7 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left
    (Function.update regs rSave (xs[0]'(by omega))) (TCur 0) wEnd).mono_band
    (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_left] at h7
  -- Step 2: advance cursor `j = 0 → idx`!
  have hLoop : ∀ (rem j : ℕ) (hjr : j + rem = idx),
      ∃ t : ℕ, (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne)
        ((KTMProg.writeSym rDef .uMark .right).seq <|
         (KTMProg.scanLeft rDef (extIsSym .uMark2)).seq <|
         (KTMProg.restoreFromReg rDef rSave .left).seq <|
         (KTMProg.loadReg rSave .stay).seq <|
         (KTMProg.writeSym rDef .uMark2 .left).seq <|
         (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
         (KTMProg.move rDef .left).seq <|
         KTMProg.scanRight rDef (extNotSym .uMark))).Runs
        (Function.update regs rSave (xs[j]'(by omega))) (TCur j) (wEnd + 1 + (j : ℤ))
        (Function.update regs rSave (xs[idx]'hidx)) (TCur idx) (wEnd + 1 + (idx : ℤ))
        (-1) hi t := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      simp only [Nat.add_zero] at hj
      subst j
      have hbl : TCur idx (wEnd + 1 + (idx : ℤ)) = .inl .blank := by
        dsimp only [TCur]
        rw [extPatch_ge _ _ _ (by simp), Function.update_of_ne (by omega),
          hT.hgt_wEnd _ (by omega)]
      exact ⟨1, (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne)
        ((KTMProg.writeSym rDef .uMark .right).seq <|
         (KTMProg.scanLeft rDef (extIsSym .uMark2)).seq <|
         (KTMProg.restoreFromReg rDef rSave .left).seq <|
         (KTMProg.loadReg rSave .stay).seq <|
         (KTMProg.writeSym rDef .uMark2 .left).seq <|
         (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
         (KTMProg.move rDef .left).seq <|
         KTMProg.scanRight rDef (extNotSym .uMark))
        (Function.update regs rSave (xs[idx]'hidx)) (TCur idx) (wEnd + 1 + (idx : ℤ))
        (by rw [hbl]; simp)).mono_band (lo' := -1) (hi' := hi) (by omega)
        (by dsimp only [hi]; omega)⟩
    | succ rem ih =>
      intro j hj
      have hjlt : j < idx := by omega
      set regsJ := Function.update regs rSave (xs[j]'(by omega))
      have hAtU : TCur j (wEnd + 1 + (j : ℤ)) = .inl .uOne := by
        dsimp only [TCur]
        rw [extPatch_mem _ _ _ (by simp; omega), List.getElem_append_right (by simp)]
        simp [List.getElem_replicate]
      -- 2a: mark `wEnd + 1 + j` as `.uMark`, move `.right`.
      set TM1 := extPatch (Function.update T (1 + (j : ℤ)) (.inl .uMark2)) (wEnd + 1)
        (List.replicate (j + 1) (.inl .uMark) ++ List.replicate (idx - (j + 1)) (.inl .uOne))
      have hUpd1 : Function.update (TCur j) (wEnd + 1 + (j : ℤ)) (.inl .uMark) = TM1 := by
        funext i; dsimp only [TCur, TM1]
        by_cases h1i : i = wEnd + 1 + (j : ℤ)
        · subst h1i
          rw [Function.update_self, extPatch_mem _ _ _ (by simp; omega),
            List.getElem_append_left (by simp), List.getElem_replicate]
        · rw [Function.update_of_ne h1i]
          by_cases hlt : i < wEnd + 1
          · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
          · by_cases hin : i < wEnd + 1 + (idx : ℤ)
            · set u := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (u : ℤ) by omega,
                extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
              by_cases hu : u < j
              · rw [List.getElem_append_left (by simp [hu]),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_replicate, List.getElem_replicate]
              · rw [List.getElem_append_right (by simp; omega),
                  List.getElem_append_right (by simp; omega),
                  List.getElem_replicate, List.getElem_replicate]
            · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega)]
      have hs1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uMark .right regsJ (TCur j)
        (wEnd + 1 + (j : ℤ))).mono_band (lo' := -1) (hi' := hi) (by simp; omega)
        (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_right, hUpd1,
        show wEnd + 1 + (j : ℤ) + -1 = wEnd + (j : ℤ) by omega] at hs1
      -- 2b: scanLeft to `.uMark2` (`1 + j`).
      set dL := (wEnd + (j : ℤ) - (1 + (j : ℤ))).toNat
      have hdL : wEnd + (j : ℤ) - (dL : ℤ) = 1 + (j : ℤ) := by dsimp only [dL]; omega
      have hs2 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2)).Runs
          regsJ TM1 (wEnd + (j : ℤ)) regsJ TM1 (1 + (j : ℤ)) (-1) hi (dL + 1) := by
        have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) regsJ TM1 (wEnd + (j : ℤ)) dL
          (fun k hk => by
            set pos := wEnd + (j : ℤ) - (k : ℤ)
            have hne : TM1 pos ≠ .inl .uMark2 := by
              dsimp only [TM1]
              by_cases hle : pos < wEnd + 1
              · rw [extPatch_lt _ _ _ hle,
                  Function.update_of_ne (by dsimp only [pos, dL] at *; omega)]
                exact hT.ne_uMark2 pos
              · set u := (pos - (wEnd + 1)).toNat
                have hu : u < (List.replicate (j + 1)
                    (Sum.inl (β := K) (ExtSym.uMark (σ := σ) (subM := subM))) ++
                    List.replicate (idx - (j + 1))
                      (Sum.inl (β := K) (ExtSym.uOne (σ := σ) (subM := subM)))).length := by
                  simp only [List.length_append, List.length_replicate]
                  dsimp only [pos] at *; omega
                rw [show pos = wEnd + 1 + (u : ℤ) by omega, extPatch_mem _ _ _ hu]
                have hmem := List.getElem_mem hu
                simp only [List.mem_append, List.mem_replicate] at hmem
                rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; simp)
            rcases hc : TM1 pos with g | v
            · simp only [extIsSym_inl_decide,
              decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
            · rfl)
          (by rw [hdL]; dsimp only [TM1]; rw [extPatch_lt _ _ _ (by omega), Function.update_self]
              simp)
        rw [hdL] at hsc
        exact hsc.mono_band (by omega) (by dsimp only [hi]; omega)
      -- 2c: restore `xs[j]` at `1 + j`, move `.left` to `1 + (j + 1)`, load `xs[j + 1]`, write
      -- `.uMark2 .left`.
      set TM2 := extPatch T (wEnd + 1)
        (List.replicate (j + 1) (.inl .uMark) ++ List.replicate (idx - (j + 1)) (.inl .uOne))
      have hUpd2 : Function.update TM1 (1 + (j : ℤ)) (.inr (regsJ rSave)) = TM2 := by
        funext i; dsimp only [TM1, TM2, regsJ]
        by_cases h1i : i = 1 + (j : ℤ)
        · subst h1i
          rw [Function.update_self, Function.update_self, extPatch_lt _ _ _ (by omega),
            hT.hxs j (by omega)]
        · rw [Function.update_of_ne h1i]
          by_cases hlt : i < wEnd + 1
          · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt, Function.update_of_ne h1i]
          · by_cases hin : i < wEnd + 1 + (idx : ℤ)
            · set u := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (u : ℤ) by omega,
                extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
            · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega),
                Function.update_of_ne h1i]
      have hs3 := (KTMProg.runs_restoreFromReg (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) rSave .left regsJ TM1 (1 + (j : ℤ))).mono_band
        (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left, hUpd2,
        show 1 + (j : ℤ) + 1 = 1 + ((j + 1 : ℕ) : ℤ) by omega] at hs3
      have hTM2_next : TM2 (1 + ((j + 1 : ℕ) : ℤ)) = .inr (xs[j + 1]'(by omega)) := by
        dsimp only [TM2]; rw [extPatch_lt _ _ _ (by omega), hT.hxs (j + 1) (by omega)]
      have hs4 := (KTMProg.runs_loadReg (K := K) (bo := bo) (blank := .blank)
        (rSave (σ := σ) (subM := subM) (D := D)) .stay regsJ TM2 (1 + ((j + 1 : ℕ) : ℤ))
        hTM2_next).mono_band (lo' := -1) (hi' := hi) (by simp; omega)
        (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_stay, add_zero] at hs4
      have hRegUpd : Function.update regsJ rSave (xs[j + 1]'(by omega)) =
          Function.update regs rSave (xs[j + 1]'(by omega)) := by
        simp [regsJ]
      rw [hRegUpd] at hs4
      have hUpd3 : Function.update TM2 (1 + ((j + 1 : ℕ) : ℤ)) (.inl .uMark2) = TCur (j + 1) := by
        funext i; dsimp only [TM2, TCur]
        by_cases h1i : i = 1 + ((j + 1 : ℕ) : ℤ)
        · subst h1i; rw [Function.update_self, extPatch_lt _ _ _ (by omega), Function.update_self]
        · rw [Function.update_of_ne h1i]
          by_cases hlt : i < wEnd + 1
          · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt, Function.update_of_ne h1i]
          · by_cases hin : i < wEnd + 1 + (idx : ℤ)
            · set u := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (u : ℤ) by omega,
                extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
            · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega),
                Function.update_of_ne h1i]
      have hs5 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .left
        (Function.update regs rSave (xs[j + 1]'(by omega))) TM2
        (1 + ((j + 1 : ℕ) : ℤ))).mono_band (lo' := -1) (hi' := hi) (by simp; omega)
        (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left, hUpd3] at hs5
      -- 2d: scanRight to `wEnd`, move `.left`, scanRight past `j + 1` `.uMark`s to `wEnd + 1 + (j +
      -- 1)`.
      have hs6 := (scanR_wEnd_from_mark2 (D := D) hT
        (Function.update regs rSave (xs[j + 1]'(by omega))) (T' := TCur (j + 1))
        (pos := 1 + ((j + 1 : ℕ) : ℤ) + 1) (by omega)
        (fun i hi1 hi2 => by
          dsimp only [TCur]; rw [extPatch_lt _ _ _ (by omega),
            Function.update_of_ne (by omega)])).mono_band
        (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
      have hs7 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .left
        (Function.update regs rSave (xs[j + 1]'(by omega))) (TCur (j + 1)) wEnd).mono_band
        (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left] at hs7
      have hs8 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark)).Runs
          (Function.update regs rSave (xs[j + 1]'(by omega))) (TCur (j + 1)) (wEnd + 1)
          (Function.update regs rSave (xs[j + 1]'(by omega))) (TCur (j + 1))
          (wEnd + 1 + ((j + 1 : ℕ) : ℤ)) (-1) hi (j + 2) := by
        have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark)
          (Function.update regs rSave (xs[j + 1]'(by omega))) (TCur (j + 1)) (wEnd + 1) (j + 1)
          (fun u hu => by
            dsimp only [TCur]
            rw [extPatch_mem _ _ _ (by simp; omega), List.getElem_append_left (by simp [hu]),
              List.getElem_replicate]
            simp)
          (by
            dsimp only [TCur]
            by_cases hlast : j + 1 = idx
            · rw [extPatch_ge _ _ _ (by simp; omega), Function.update_of_ne (by omega),
                hT.hgt_wEnd _ (by omega)]
              simp
            · rw [extPatch_mem _ _ _ (by simp; omega), List.getElem_append_right (by simp),
                List.getElem_replicate]
              simp)
        exact hsc.mono_band (by omega) (by dsimp only [hi]; omega)
      obtain ⟨tR, hR⟩ := ih (j + 1) (by omega)
      have hBody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq hs8))))))
      exact ⟨_, (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) _
        (by rw [hAtU]; simp) hBody hR).mono_band (lo' := -1) (hi' := hi)
        (by simp; omega) (by dsimp only [hi]; simp; omega)⟩
  obtain ⟨tL, hL⟩ := hLoop idx 0 (zero_add idx)
  simp only [Nat.cast_zero, add_zero] at hL
  -- Step 3: scanLeft to `.uMark2` (`1 + idx`), restore `xs[idx]`, scanRight to `wEnd`,
  -- `eraseScratch`!
  set regsF := Function.update regs rSave (xs[idx]'hidx)
  set dEnd := (wEnd + 1 + (idx : ℤ) - (1 + (idx : ℤ))).toNat
  have hdEnd : wEnd + 1 + (idx : ℤ) - (dEnd : ℤ) = 1 + (idx : ℤ) := by dsimp only [dEnd]; omega
  have h8 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2)).Runs
      regsF (TCur idx) (wEnd + 1 + (idx : ℤ)) regsF (TCur idx) (1 + (idx : ℤ))
      (-1) hi (dEnd + 1) := by
    have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) regsF (TCur idx)
      (wEnd + 1 + (idx : ℤ)) dEnd
      (fun k hk => by
        have hne := hTCur_ne_m2 idx (le_refl _) (i := wEnd + 1 + (idx : ℤ) - (k : ℤ))
          (by dsimp only [dEnd] at hk; omega)
        rcases hc : TCur idx (wEnd + 1 + (idx : ℤ) - (k : ℤ)) with g | v
        · simp only [extIsSym_inl_eq_false]; intro he; exact hne (by rw [hc, he])
        · rfl)
      (by rw [hdEnd, hTCur_m2 idx (le_refl _)]; simp)
    rw [hdEnd] at hsc
    exact hsc.mono_band (by omega) (by dsimp only [hi]; omega)
  set TClean := extPatch T (wEnd + 1) (List.replicate idx (.inl .uMark))
  have hRestEnd : Function.update (TCur idx) (1 + (idx : ℤ)) (.inr (regsF rSave)) = TClean := by
    funext i; dsimp only [TCur, TClean, regsF]
    by_cases h1i : i = 1 + (idx : ℤ)
    · subst h1i
      rw [Function.update_self, Function.update_self, extPatch_lt _ _ _ (by omega), hT.hxs idx hidx]
    · rw [Function.update_of_ne h1i]
      by_cases hlt : i < wEnd + 1
      · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt, Function.update_of_ne h1i]
      · by_cases hin : i < wEnd + 1 + (idx : ℤ)
        · set u := (i - (wEnd + 1)).toNat
          rw [show i = wEnd + 1 + (u : ℤ) by omega,
            extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
          simp
        · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega),
            Function.update_of_ne h1i]
  have h9 := (KTMProg.runs_restoreFromReg (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) rSave .left regsF (TCur idx) (1 + (idx : ℤ))).mono_band
    (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_left, hRestEnd] at h9
  have h10 := (scanR_wEnd_from_mark2 (D := D) hT regsF (T' := TClean)
    (pos := 1 + (idx : ℤ) + 1) (by omega)
    (fun i hi1 hi2 => extPatch_lt _ _ _ (by omega))).mono_band
    (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
  obtain ⟨tEr, hEr⟩ := runs_eraseScratch (D := D) hT regsF (List.replicate idx (.inl .uMark))
    (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; simp)
  have h11 := hEr.mono_band (lo' := -1) (hi' := hi) (by omega) (by simp [hi]; omega)
  exact ⟨_, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (hL.seq
    (h8.seq (h9.seq (h10.seq h11))))))))))⟩

/-- Non-destructively compare scratch tally `uOne^L` against `xs.length` (`1 ≤ xs.length`):
leaves `.uMark2` at `wEnd + 1` if `L < N`, `.uMark` if `L = N`, and `.sep` if `L > N`,
erasing the rest of scratch back to `.blank` and preserving `xs` intact. -/
def compareScratchWithN : ExtProg σ subM D :=
  (KTMProg.move rDef .left).seq <|
  KTMProg.iteCell rDef (extIsSym .blank)
    (KTMProg.writeSym rDef .uMark2 .right)
    ((KTMProg.writeSym rDef .uMark .right).seq <|
     (KTMProg.scanLeft rDef (extIsSym .cell0)).seq <|
     (KTMProg.move rDef .left).seq <|
     (KTMProg.move rDef .left).seq <|
     (KTMProg.loadReg rSave .stay).seq <|
     (KTMProg.writeSym rDef .uMark2 .left).seq <|
     (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
     (KTMProg.move rDef .left).seq <|
     (KTMProg.move rDef .left).seq <|
     (KTMProg.whileCell rDef (extIsSym .uOne) <|
       (KTMProg.scanLeft rDef (extIsSym .uMark2)).seq <|
       (KTMProg.restoreFromReg rDef rSave .left).seq <|
       KTMProg.iteCell rDef extIsK
         ((KTMProg.loadReg rSave .stay).seq <|
          (KTMProg.writeSym rDef .uMark2 .left).seq <|
          (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
          (KTMProg.move rDef .left).seq <|
          (KTMProg.scanRight rDef (extNotSym .uMark)).seq <|
          KTMProg.writeSym rDef .uMark .left)
         ((KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
          eraseScratch.seq <|
          (KTMProg.move rDef .left).seq <|
          KTMProg.writeSym rDef .sep .stay)).seq <|
     KTMProg.iteCell rDef (extIsSym .sep)
       (KTMProg.move rDef .right)
       ((KTMProg.scanLeft rDef (extIsSym .uMark2)).seq <|
        (KTMProg.restoreFromReg rDef rSave .left).seq <|
        KTMProg.iteCell rDef extIsK
          ((KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
           eraseScratch.seq <|
           (KTMProg.move rDef .left).seq <|
           KTMProg.writeSym rDef .uMark2 .right)
          ((KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
           eraseScratch.seq <|
           (KTMProg.move rDef .left).seq <|
           KTMProg.writeSym rDef .uMark .right)))

theorem runs_compareScratchWithN {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (L : ℕ) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    let res : ExtSym σ subM :=
      if L < xs.length then .uMark2 else if L = xs.length then .uMark else .sep
    ∃ (regsFin : ExtReg σ subM D → K) (t : ℕ),
      (∀ r : ExtReg σ subM D, r ≠ rSave → regsFin r = regs r) ∧
      (compareScratchWithN (σ := σ) (subM := subM) (D := D)).Runs
        regs (extPatch T (wEnd + 1) (List.replicate L (.inl .uOne))) wEnd
        regsFin (Function.update T (wEnd + 1) (.inl res)) wEnd
        (-1) (wEnd + (L : ℤ) + 2) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set hi : ℤ := wEnd + (L : ℤ) + 2
  have hwGt := hT.wEnd_gt_inEnd
  have hN := hT.hN
  set T0 := extPatch T (wEnd + 1) (List.replicate L (.inl .uOne))
  have hMv0 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs T0 wEnd).mono_band
    (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_left] at hMv0
  cases L with
  | zero =>
    have h0Lt : 0 < xs.length := by omega
    have hT0Eq : T0 = T := by simp [T0, extPatch_nil]
    rw [hT0Eq] at hMv0 ⊢
    have hbl : T (wEnd + 1) = .inl .blank := hT.hgt_wEnd _ (by omega)
    have hW := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .right regs T (wEnd + 1)).mono_band
      (lo' := -1) (hi' := hi) (by simp only [KTMShift.delta_right]; omega)
      (by dsimp only [hi, KTMShift.delta_right]; omega)
    simp only [KTMShift.delta_right, show wEnd + 1 + -1 = wEnd by omega] at hW
    simp only [h0Lt, ↓reduceIte]
    exact ⟨regs, _, fun _ _ => rfl, hMv0.seq ((KTMProg.runs_iteCell_true (K := K) (bo := bo)
      (blank := .blank) (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank) _ _
      (by rw [hbl]; simp) hW).mono_band (lo' := -1) (hi' := hi)
      (by omega) (by dsimp only [hi]; omega))⟩
  | succ L' =>
    set L := L' + 1
    let loopThenP : ExtProg σ subM D :=
      (KTMProg.loadReg rSave .stay).seq <|
      (KTMProg.writeSym rDef .uMark2 .left).seq <|
      (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
      (KTMProg.move rDef .left).seq <|
      (KTMProg.scanRight rDef (extNotSym .uMark)).seq <|
      KTMProg.writeSym rDef .uMark .left
    let loopElseP : ExtProg σ subM D :=
      (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
      eraseScratch.seq <|
      (KTMProg.move rDef .left).seq <|
      KTMProg.writeSym rDef .sep .stay
    let loopBody : ExtProg σ subM D :=
      (KTMProg.scanLeft rDef (extIsSym .uMark2)).seq <|
      (KTMProg.restoreFromReg rDef rSave .left).seq <|
      KTMProg.iteCell rDef extIsK loopThenP loopElseP
    let tailThenK : ExtProg σ subM D :=
      (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
      eraseScratch.seq <|
      (KTMProg.move rDef .left).seq <|
      KTMProg.writeSym rDef .uMark2 .right
    let tailElseK : ExtProg σ subM D :=
      (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
      eraseScratch.seq <|
      (KTMProg.move rDef .left).seq <|
      KTMProg.writeSym rDef .uMark .right
    let tailElseSep : ExtProg σ subM D :=
      (KTMProg.scanLeft rDef (extIsSym .uMark2)).seq <|
      (KTMProg.restoreFromReg rDef rSave .left).seq <|
      KTMProg.iteCell rDef extIsK tailThenK tailElseK
    have hAt1 : T0 (wEnd + 1) = .inl .uOne := by
      have h0 := extPatch_mem T (wEnd + 1)
        (List.replicate L (Sum.inl (β := K) (ExtSym.uOne (σ := σ) (subM := subM))))
        (k := 0) (by simp [L])
      simp only [Nat.cast_zero, add_zero, List.getElem_replicate] at h0
      exact h0
    -- State builder for `1 ≤ j ≤ min L N`: cell `j` holds `.uMark2` (`rSave = xs[j-1]`),
    -- scratch has `uMark^j ++ uOne^(L - j)`.
    let TSt : ℕ → (ℤ → ExtSym σ subM ⊕ K) := fun j =>
      extPatch (Function.update T (j : ℤ) (.inl .uMark2)) (wEnd + 1)
        (List.replicate j (.inl .uMark) ++ List.replicate (L - j) (.inl .uOne))
    have hTSt_m2 (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ xs.length) : TSt j (j : ℤ) = .inl .uMark2 := by
      dsimp only [TSt]; rw [extPatch_lt _ _ _ (by omega), Function.update_self]
    have hTSt_ne_m2 (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ L) {i : ℤ} (hgt : (j : ℤ) < i) :
        TSt j i ≠ .inl .uMark2 := by
      dsimp only [TSt]
      by_cases hlt : i < wEnd + 1
      · rw [extPatch_lt _ _ _ hlt, Function.update_of_ne (by omega)]; exact hT.ne_uMark2 i
      · by_cases hin : i < wEnd + 1 + (L : ℤ)
        · set u := (i - (wEnd + 1)).toNat
          have hu : u < (List.replicate j
              (Sum.inl (β := K) (ExtSym.uMark (σ := σ) (subM := subM))) ++
              List.replicate (L - j)
                (Sum.inl (β := K) (ExtSym.uOne (σ := σ) (subM := subM)))).length := by simp; omega
          rw [show i = wEnd + 1 + (u : ℤ) by omega, extPatch_mem _ _ _ hu]
          have hmem := List.getElem_mem hu
          simp only [List.mem_append, List.mem_replicate] at hmem
          rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h]; simp)
        · rw [extPatch_ge _ _ _ (by simp; omega), Function.update_of_ne (by omega)]
          exact hT.ne_uMark2 i
    -- Setup: mark `wEnd + 1` as `.uMark`, put `.uMark2` at `1` (`rSave = xs[0]`), arrive at `wEnd +
    -- 2`.
    set T1 := extPatch T (wEnd +
      1) (List.replicate 1 (.inl .uMark) ++ List.replicate (L - 1) (.inl .uOne))
    have hUpd0 : Function.update T0 (wEnd + 1) (.inl .uMark) = T1 := by
      funext i; dsimp only [T0, T1]
      by_cases h1i : i = wEnd + 1
      · subst h1i
        have h0 := extPatch_mem T (wEnd + 1)
          (List.replicate 1 (Sum.inl (β := K) (ExtSym.uMark (σ := σ) (subM := subM))) ++
            List.replicate (L - 1) (.inl .uOne)) (k := 0) (by simp)
        simp only [Nat.cast_zero, add_zero, List.replicate_one, List.singleton_append,
          List.getElem_cons_zero] at h0
        rw [Function.update_self]
        simp only [List.replicate_one, List.singleton_append]
        exact h0.symm
      · rw [Function.update_of_ne h1i]
        by_cases hlt : i < wEnd + 1
        · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
        · by_cases hin : i < wEnd + 1 + (L : ℤ)
          · set u := (i - (wEnd + 1)).toNat
            rw [show i = wEnd + 1 + (u : ℤ) by omega,
              extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_replicate,
              List.getElem_replicate]
          · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega)]
    have ha1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .uMark .right regs T0 (wEnd + 1)).mono_band
      (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
    simp only [KTMShift.delta_right, hUpd0, show wEnd + 1 + -1 = wEnd by omega] at ha1
    have ha2 := ((scanL_cell0_runs (D := D) hT regs (h := wEnd) (by omega) (le_refl _)).congr_tape
      (T₂ := T1) (fun i _ hi2 => extPatch_lt _ _ _ (by omega))).mono_band (lo' := -1) (hi' := hi)
      (le_refl _) (by dsimp only [hi]; omega)
    have hT1Eq : (fun i => if -1 ≤ i ∧ i ≤ wEnd then T i else T1 i) = T1 := by
      funext i; split_ifs with hb
      · exact (extPatch_lt T (wEnd + 1) _ (by omega)).symm
      · rfl
    rw [hT1Eq] at ha2
    have ha3 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .left regs T1 (-1)).mono_band
      (lo' := -1) (hi' := hi) (by simp) (by dsimp only [hi]; simp; omega)
    simp only [KTMShift.delta_left, show (-1 : ℤ) + 1 = 0 by omega] at ha3
    have ha4 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .left regs T1 0).mono_band
      (lo' := -1) (hi' := hi) (by simp) (by dsimp only [hi]; simp; omega)
    simp only [KTMShift.delta_left, zero_add] at ha4
    have hT1_1 : T1 1 = .inr (xs[0]'(by omega)) := by
      dsimp only [T1]; rw [extPatch_lt _ _ _ (by omega)]; simpa using hT.hxs 0 (by omega)
    have ha5 := (KTMProg.runs_loadReg (K := K) (bo := bo) (blank := .blank)
      (rSave (σ := σ) (subM := subM) (D := D)) .stay regs T1 1 hT1_1).mono_band
      (lo' := -1) (hi' := hi) (by simp) (by dsimp only [hi]; simp; omega)
    simp only [KTMShift.delta_stay, add_zero] at ha5
    have hUpd1 : Function.update T1 1 (.inl .uMark2) = TSt 1 := by
      funext i; dsimp only [T1, TSt]
      by_cases h1i : i = 1
      · subst h1i
        rw [Function.update_self, extPatch_lt _ _ _ (by omega)]
        simp only [Nat.cast_one, Function.update_self]
      · rw [Function.update_of_ne h1i]
        by_cases hlt : i < wEnd + 1
        · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt, Function.update_of_ne (by omega)]
        · by_cases hin : i < wEnd + 1 + (L : ℤ)
          · set u := (i - (wEnd + 1)).toNat
            rw [show i = wEnd + 1 + (u : ℤ) by omega,
              extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
          · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega),
              Function.update_of_ne (by omega)]
    set regs1 := Function.update regs rSave (xs[0]'(by omega))
    have ha6 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .left regs1 T1 1).mono_band
      (lo' := -1) (hi' := hi) (by simp) (by dsimp only [hi]; simp; omega)
    simp only [KTMShift.delta_left, hUpd1, show (1 : ℤ) + 1 = 2 by omega] at ha6
    have ha7 := (scanR_wEnd_from_mark2 (D := D) hT regs1 (T' := TSt 1) (pos := 2) (by omega)
      (fun i hi1 hi2 => by
        dsimp only [TSt]; rw [extPatch_lt _ _ _ (by omega),
          Function.update_of_ne (by omega)])).mono_band
      (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
    have ha8 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .left regs1 (TSt 1) wEnd).mono_band
      (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
    simp only [KTMShift.delta_left] at ha8
    have ha9 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .left regs1 (TSt 1) (wEnd + 1)).mono_band
      (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
    simp only [KTMShift.delta_left, show wEnd + 1 + 1 = wEnd + 1 + ((1 : ℕ) : ℤ) by omega] at ha9
    -- Main loop up to `kFin := min L xs.length`.
    set kFin := min L xs.length
    have hMainLoop : ∀ (rem j : ℕ) (hj1 : 1 ≤ j) (hjk : j + rem = kFin),
        ∃ (regsM : ExtReg σ subM D → K) (TM : ℤ → ExtSym σ subM ⊕ K) (hM : ℤ) (t : ℕ),
          (∀ r, r ≠ rSave → regsM r = regs r) ∧
          (if hgt : L > xs.length then
            TM = Function.update T (wEnd + 1) (.inl .sep) ∧ hM = wEnd + 1
          else
            regsM = Function.update regs rSave (xs[L - 1]'(by dsimp only [L]; omega)) ∧
            TM = TSt L ∧ hM = wEnd + 1 + (L : ℤ)) ∧
          (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne)
            ((KTMProg.scanLeft rDef (extIsSym .uMark2)).seq <|
             (KTMProg.restoreFromReg rDef rSave .left).seq <|
             KTMProg.iteCell rDef extIsK
               ((KTMProg.loadReg rSave .stay).seq <|
                (KTMProg.writeSym rDef .uMark2 .left).seq <|
                (KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
                (KTMProg.move rDef .left).seq <|
                (KTMProg.scanRight rDef (extNotSym .uMark)).seq <|
                KTMProg.writeSym rDef .uMark .left)
               ((KTMProg.scanRight rDef (extIsSym .workEnd)).seq <|
                eraseScratch.seq <|
                (KTMProg.move rDef .left).seq <|
                KTMProg.writeSym rDef .sep .stay))).Runs
            (Function.update regs rSave (xs[j - 1]'(by dsimp only [kFin] at hjk; omega)))
            (TSt j) (wEnd + 1 + (j : ℤ)) regsM TM hM (-1) hi t := by
      intro rem
      induction rem with
      | zero =>
        intro j hj1 hjk
        have hjEq : j = kFin := by omega
        subst hjEq
        by_cases hgt : L > xs.length
        · have hkN : kFin = xs.length := by dsimp only [kFin]; omega
          have hkLtL : kFin < L := by omega
          have hAtU : TSt kFin (wEnd + 1 + (kFin : ℤ)) = .inl .uOne := by
            dsimp only [TSt]
            rw [extPatch_mem _ _ _ (by simp; omega), List.getElem_append_right (by simp),
              List.getElem_replicate]
          set regsK := Function.update regs rSave (xs[kFin - 1]'(by omega))
          set dL := (wEnd + 1 + (kFin : ℤ) - (kFin : ℤ)).toNat
          have hdL : wEnd + 1 + (kFin : ℤ) - (dL : ℤ) = (kFin : ℤ) := by dsimp only [dL]; omega
          have hb1 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
              (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2)).Runs
              regsK (TSt kFin) (wEnd + 1 + (kFin : ℤ)) regsK (TSt kFin) (kFin : ℤ)
              (-1) hi (dL + 1) := by
            have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
              (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) regsK (TSt kFin)
              (wEnd + 1 + (kFin : ℤ)) dL
              (fun u hu => by
                have hne := hTSt_ne_m2 kFin hj1 (by omega)
                  (i := wEnd + 1 + (kFin : ℤ) - (u : ℤ)) (by dsimp only [dL] at hu; omega)
                rcases hc : TSt kFin (wEnd + 1 + (kFin : ℤ) - (u : ℤ)) with g | v
                · simp only [extIsSym_inl_eq_false]; intro he; exact hne (by rw [hc, he])
                · rfl)
              (by rw [hdL, hTSt_m2 kFin hj1 (by omega)]; simp)
            rw [hdL] at hsc
            exact hsc.mono_band (by omega) (by dsimp only [hi]; omega)
          set TSuf := extPatch T (wEnd + 1)
            (List.replicate kFin (.inl .uMark) ++ List.replicate (L - kFin) (.inl .uOne))
          have hRestN : Function.update (TSt kFin) (kFin : ℤ) (.inr (regsK rSave)) = TSuf := by
            funext i; dsimp only [TSt, TSuf, regsK]
            by_cases h1i : i = (kFin : ℤ)
            · subst h1i
              rw [Function.update_self, Function.update_self, extPatch_lt _ _ _ (by omega),
                show (kFin : ℤ) = 1 + ((kFin - 1 : ℕ) : ℤ) by omega, hT.hxs (kFin - 1) (by omega)]
            · rw [Function.update_of_ne h1i]
              by_cases hlt : i < wEnd + 1
              · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt, Function.update_of_ne h1i]
              · by_cases hin : i < wEnd + 1 + (L : ℤ)
                · set u := (i - (wEnd + 1)).toNat
                  rw [show i = wEnd + 1 + (u : ℤ) by omega,
                    extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
                · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega),
                    Function.update_of_ne h1i]
          have hb2 := (KTMProg.runs_restoreFromReg (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D :=
              D)) rSave .left regsK (TSt kFin) (kFin : ℤ)).mono_band
            (lo' := -1) (hi' := hi) (by simp only [KTMShift.delta_left]; omega)
            (by dsimp only [hi, KTMShift.delta_left]; omega)
          simp only [KTMShift.delta_left, hRestN] at hb2
          have hAtInEnd : TSuf ((kFin : ℤ) + 1) = .inl .inputEnd := by
            dsimp only [TSuf]; rw [extPatch_lt _ _ _ (by omega), hkN, hT.hat_inEnd]
          have hb3 := (scanR_wEnd_from_mark2 (D := D) hT regsK (T' := TSuf)
            (pos := (kFin : ℤ) + 1) (by omega)
            (fun i hi1 hi2 => extPatch_lt _ _ _ (by omega))).mono_band
            (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
          obtain ⟨tEr, hEr⟩ := runs_eraseScratch (D := D) hT regsK
            (List.replicate kFin (.inl .uMark) ++ List.replicate (L - kFin) (.inl .uOne))
            (fun x hx => by
              simp only [List.mem_append, List.mem_replicate] at hx
              rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
          have hb4 := hEr.mono_band (lo' := -1) (hi' := hi) (by omega) (by simp [hi]; omega)
          have hb5 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) .left regsK T wEnd).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
          simp only [KTMShift.delta_left] at hb5
          have hb6 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) .sep .stay regsK T (wEnd + 1)).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
          simp only [KTMShift.delta_stay, add_zero] at hb6
          have hIteF := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) extIsK loopThenP loopElseP
            (by rw [hAtInEnd]; rfl) (hb3.seq (hb4.seq (hb5.seq hb6)))).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
          have hStop := (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) loopBody regsK
            (Function.update T (wEnd + 1) (.inl .sep)) (wEnd + 1)
            (by rw [Function.update_self]; simp)).mono_band
            (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
          have hRun := (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) loopBody
            (by rw [hAtU]; simp) (hb1.seq (hb2.seq hIteF)) hStop).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
          refine ⟨regsK, Function.update T (wEnd + 1) (.inl .sep), wEnd + 1, _,
            fun r hr => Function.update_of_ne hr _ _, ?_, hRun⟩
          simp only [hgt, ↓reduceDIte, and_self]
        · have hkL : kFin = L := by dsimp only [kFin]; omega
          have hbl : TSt kFin (wEnd + 1 + (kFin : ℤ)) = .inl .blank := by
            dsimp only [TSt]; rw [hkL, extPatch_ge _ _ _ (by simp),
              Function.update_of_ne (by omega), hT.hgt_wEnd _ (by omega)]
          have hStop := (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) loopBody
            (Function.update regs rSave (xs[kFin - 1]'(by omega))) (TSt kFin)
            (wEnd + 1 + (kFin : ℤ)) (by rw [hbl]; simp)).mono_band
            (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
          refine ⟨Function.update regs rSave (xs[kFin - 1]'(by omega)), TSt kFin,
            wEnd + 1 + (kFin : ℤ), 1, fun r hr => Function.update_of_ne hr _ _, ?_, hStop⟩
          simp only [hgt, ↓reduceDIte, hkL, and_self]
      | succ rem ih =>
        intro j hj1 hjk
        have hjLtK : j < kFin := by omega
        have hjLtL : j < L := by dsimp only [kFin] at hjLtK; omega
        have hjLtN : j < xs.length := by dsimp only [kFin] at hjLtK; omega
        set regsJ := Function.update regs rSave (xs[j - 1]'(by omega))
        have hAtU : TSt j (wEnd + 1 + (j : ℤ)) = .inl .uOne := by
          dsimp only [TSt]
          rw [extPatch_mem _ _ _ (by simp; omega), List.getElem_append_right (by simp),
            List.getElem_replicate]
        set dL := (wEnd + 1 + (j : ℤ) - (j : ℤ)).toNat
        have hdL : wEnd + 1 + (j : ℤ) - (dL : ℤ) = (j : ℤ) := by dsimp only [dL]; omega
        have hb1 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2)).Runs
            regsJ (TSt j) (wEnd + 1 + (j : ℤ)) regsJ (TSt j) (j : ℤ) (-1) hi (dL + 1) := by
          have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) regsJ (TSt j)
            (wEnd + 1 + (j : ℤ)) dL
            (fun u hu => by
              have hne := hTSt_ne_m2 j hj1 (by omega)
                (i := wEnd + 1 + (j : ℤ) - (u : ℤ)) (by dsimp only [dL] at hu; omega)
              rcases hc : TSt j (wEnd + 1 + (j : ℤ) - (u : ℤ)) with g | v
              · simp only [extIsSym_inl_decide,
                decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
              · rfl)
            (by rw [hdL, hTSt_m2 j hj1 (by omega)]; simp)
          rw [hdL] at hsc
          exact hsc.mono_band (by omega) (by dsimp only [hi]; omega)
        set TRest := extPatch T (wEnd + 1)
          (List.replicate j (.inl .uMark) ++ List.replicate (L - j) (.inl .uOne))
        have hRestJ : Function.update (TSt j) (j : ℤ) (.inr (regsJ rSave)) = TRest := by
          funext i; dsimp only [TSt, TRest, regsJ]
          by_cases h1i : i = (j : ℤ)
          · subst h1i
            rw [Function.update_self, Function.update_self, extPatch_lt _ _ _ (by omega),
              show (j : ℤ) = 1 + ((j - 1 : ℕ) : ℤ) by omega, hT.hxs (j - 1) (by omega)]
          · rw [Function.update_of_ne h1i]
            by_cases hlt : i < wEnd + 1
            · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt, Function.update_of_ne h1i]
            · by_cases hin : i < wEnd + 1 + (L : ℤ)
              · set u := (i - (wEnd + 1)).toNat
                rw [show i = wEnd + 1 + (u : ℤ) by omega,
                  extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
              · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega),
                  Function.update_of_ne h1i]
        have hb2 := (KTMProg.runs_restoreFromReg (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) rSave .left regsJ (TSt j) (j : ℤ)).mono_band
          (lo' := -1) (hi' := hi) (by simp only [KTMShift.delta_left]; omega)
          (by dsimp only [hi, KTMShift.delta_left]; omega)
        simp only [KTMShift.delta_left, hRestJ] at hb2
        have hAtK : TRest ((j : ℤ) + 1) = .inr (xs[j]'hjLtN) := by
          dsimp only [TRest]; rw [extPatch_lt _ _ _ (by omega),
            show (j : ℤ) + 1 = 1 + (j : ℤ) by omega, hT.hxs j hjLtN]
        have hb3 := (KTMProg.runs_loadReg (K := K) (bo := bo) (blank := .blank)
          (rSave (σ := σ) (subM := subM) (D := D)) .stay regsJ TRest ((j : ℤ) + 1) hAtK).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        simp only [KTMShift.delta_stay, add_zero] at hb3
        set regsJ1 := Function.update regs rSave (xs[j]'hjLtN)
        have hRegUpd : Function.update regsJ rSave (xs[j]'hjLtN) = regsJ1 := by simp [regsJ, regsJ1]
        rw [hRegUpd] at hb3
        set TM2 := Function.update TRest ((j : ℤ) + 1) (.inl .uMark2)
        have hb4 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .left regsJ1 TRest
          ((j : ℤ) + 1)).mono_band (lo' := -1) (hi' := hi) (by simp; omega)
          (by dsimp only [hi]; simp; omega)
        simp only [KTMShift.delta_left] at hb4
        have hb5 := (scanR_wEnd_from_mark2 (D := D) hT regsJ1 (T' := TM2)
          (pos := (j : ℤ) + 1 + 1) (by omega)
          (fun i hi1 hi2 => by
            dsimp only [TM2, TRest]
            rw [Function.update_of_ne (by omega), extPatch_lt _ _ _ (by omega)])).mono_band
          (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
        have hb6 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .left regsJ1 TM2 wEnd).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        simp only [KTMShift.delta_left] at hb6
        have hb7 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark)).Runs
            regsJ1 TM2 (wEnd + 1) regsJ1 TM2 (wEnd + 1 + (j : ℤ)) (-1) hi (j + 1) := by
          have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark) regsJ1 TM2 (wEnd + 1) j
            (fun u hu => by
              dsimp only [TM2, TRest]
              rw [Function.update_of_ne (by omega), extPatch_mem _ _ _ (by simp; omega),
                List.getElem_append_left (by simp [hu]), List.getElem_replicate]
              simp)
            (by
              dsimp only [TM2, TRest]
              rw [Function.update_of_ne (by omega), extPatch_mem _ _ _ (by simp; omega),
                List.getElem_append_right (by simp), List.getElem_replicate]
              simp)
          exact hsc.mono_band (by omega) (by dsimp only [hi]; omega)
        have hUpdNext : Function.update TM2 (wEnd + 1 + (j : ℤ)) (.inl .uMark) = TSt (j + 1) := by
          funext i; dsimp only [TM2, TRest, TSt]
          by_cases h1i : i = wEnd + 1 + (j : ℤ)
          · subst h1i
            rw [Function.update_self, extPatch_mem _ _ _ (by simp; omega),
              List.getElem_append_left (by simp), List.getElem_replicate]
          · rw [Function.update_of_ne h1i]
            by_cases h2i : i = (j : ℤ) + 1
            · subst h2i
              rw [Function.update_self, extPatch_lt _ _ _ (by omega),
                show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega, Function.update_self]
            · rw [Function.update_of_ne h2i]
              by_cases hlt : i < wEnd + 1
              · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt,
                  Function.update_of_ne (by omega)]
              · by_cases hin : i < wEnd + 1 + (L : ℤ)
                · set u := (i - (wEnd + 1)).toNat
                  rw [show i = wEnd + 1 + (u : ℤ) by omega,
                    extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
                  by_cases hu : u < j
                  · rw [List.getElem_append_left (by simp [hu]),
                      List.getElem_append_left (by simp; omega),
                      List.getElem_replicate, List.getElem_replicate]
                  · rw [List.getElem_append_right (by simp; omega),
                      List.getElem_append_right (by simp; omega),
                      List.getElem_replicate, List.getElem_replicate]
                · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega),
                    Function.update_of_ne (by omega)]
        have hb8 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .uMark .left regsJ1 TM2
          (wEnd + 1 + (j : ℤ))).mono_band (lo' := -1) (hi' := hi) (by simp; omega)
          (by dsimp only [hi]; simp; omega)
        simp only [KTMShift.delta_left, hUpdNext,
          show wEnd + 1 + (j : ℤ) + 1 = wEnd + 1 + ((j + 1 : ℕ) : ℤ) by omega] at hb8
        have hIteT := (KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) extIsK loopThenP loopElseP
          (by rw [hAtK]; rfl) (hb3.seq (hb4.seq (hb5.seq (hb6.seq (hb7.seq hb8)))))).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        obtain ⟨regsM, TM, hM, tR, hRM, hSpecM, hRunR⟩ := ih (j + 1) (by omega) (by omega)
        refine ⟨regsM, TM, hM, _, hRM, hSpecM,
          (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) loopBody
            (by rw [hAtU]; simp) (hb1.seq (hb2.seq hIteT)) hRunR).mono_band
            (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)⟩
    obtain ⟨regsM, TM, hM, tMain, hRM, hSpecM, hRunMain⟩ := hMainLoop (kFin - 1) 1 (le_refl 1)
      (by dsimp only [kFin]; omega)
    by_cases hgt : L > xs.length
    · simp only [hgt] at hSpecM
      rcases hSpecM with ⟨rfl, rfl⟩
      have hMvBack := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .right regsM
        (Function.update T (wEnd + 1) (.inl .sep)) (wEnd + 1)).mono_band
        (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_right, show wEnd + 1 + -1 = wEnd by omega] at hMvBack
      have hIteSep := (KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep) (KTMProg.move rDef .right)
        tailElseSep (by rw [Function.update_self]; simp) hMvBack).mono_band
        (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
      have hIteMain := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank)
        (KTMProg.writeSym rDef .uMark2 .right) _
        (by rw [hAt1]; simp)
        (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (ha8.seq
          (ha9.seq (hRunMain.seq hIteSep))))))))))).mono_band
        (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
      have hNotLt : ¬ L < xs.length := by omega
      have hNotEq : L ≠ xs.length := by omega
      simp only [hNotLt, hNotEq, ↓reduceIte]
      exact ⟨regsM, _, hRM, hMv0.seq hIteMain⟩
    · simp only [hgt] at hSpecM
      rcases hSpecM with ⟨hRegsEq, rfl, rfl⟩
      have hbl : TSt L (wEnd + 1 + (L : ℤ)) = .inl .blank := by
        dsimp only [TSt]; rw [extPatch_ge _ _ _ (by simp), Function.update_of_ne (by omega),
          hT.hgt_wEnd _ (by omega)]
      set dL := (wEnd + 1 + (L : ℤ) - (L : ℤ)).toNat
      have hdL : wEnd + 1 + (L : ℤ) - (dL : ℤ) = (L : ℤ) := by dsimp only [dL]; omega
      have hc1 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2)).Runs
          regsM (TSt L) (wEnd + 1 + (L : ℤ)) regsM (TSt L) (L : ℤ) (-1) hi (dL + 1) := by
        have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) regsM (TSt L)
          (wEnd + 1 + (L : ℤ)) dL
          (fun u hu => by
            have hne := hTSt_ne_m2 L (by omega) (le_refl _)
              (i := wEnd + 1 + (L : ℤ) - (u : ℤ)) (by dsimp only [dL] at hu; omega)
            rcases hc : TSt L (wEnd + 1 + (L : ℤ) - (u : ℤ)) with g | v
            · simp only [extIsSym_inl_decide,
              decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
            · rfl)
          (by rw [hdL, hTSt_m2 L (by omega) (by omega)]; simp)
        rw [hdL] at hsc
        exact hsc.mono_band (by omega) (by dsimp only [hi]; omega)
      set TClean := extPatch T (wEnd + 1) (List.replicate L (.inl .uMark))
      have hRestL : Function.update (TSt L) (L : ℤ) (.inr (regsM rSave)) = TClean := by
        funext i; dsimp only [TSt, TClean]; rw [hRegsEq]
        by_cases h1i : i = (L : ℤ)
        · subst h1i
          rw [Function.update_self, Function.update_self, extPatch_lt _ _ _ (by omega),
            show (L : ℤ) = 1 + ((L - 1 : ℕ) : ℤ) by omega, hT.hxs (L - 1) (by omega)]
        · rw [Function.update_of_ne h1i]
          by_cases hlt : i < wEnd + 1
          · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt, Function.update_of_ne h1i]
          · by_cases hin : i < wEnd + 1 + (L : ℤ)
            · set u := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (u : ℤ) by omega,
                extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
              simp
            · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega),
                Function.update_of_ne h1i]
      have hc2 := (KTMProg.runs_restoreFromReg (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) rSave .left regsM (TSt L) (L : ℤ)).mono_band
        (lo' := -1) (hi' := hi) (by simp only [KTMShift.delta_left]; omega)
        (by dsimp only [hi, KTMShift.delta_left]; omega)
      simp only [KTMShift.delta_left, hRestL] at hc2
      have hc3 := (scanR_wEnd_from_mark2 (D := D) hT regsM (T' := TClean)
        (pos := (L : ℤ) + 1) (by omega)
        (fun i hi1 hi2 => extPatch_lt _ _ _ (by omega))).mono_band
        (lo' := -1) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
      obtain ⟨tEr, hEr⟩ := runs_eraseScratch (D := D) hT regsM (List.replicate L (.inl .uMark))
        (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; simp)
      have hc4 := hEr.mono_band (lo' := -1) (hi' := hi) (by omega) (by simp [hi]; omega)
      have hc5 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .left regsM T wEnd).mono_band
        (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left] at hc5
      by_cases hlt : L < xs.length
      · have hAtK : TClean ((L : ℤ) + 1) = .inr (xs[L]'hlt) := by
          dsimp only [TClean]; rw [extPatch_lt _ _ _ (by omega),
            show (L : ℤ) + 1 = 1 + (L : ℤ) by omega, hT.hxs L hlt]
        have hc6 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .right regsM T (wEnd + 1)).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        simp only [KTMShift.delta_right, show wEnd + 1 + -1 = wEnd by omega] at hc6
        have hIteK := (KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) extIsK tailThenK tailElseK
          (by rw [hAtK]; rfl) (hc3.seq (hc4.seq (hc5.seq hc6)))).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        have hIteSep := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep) (KTMProg.move rDef .right)
          tailElseSep (by rw [hbl]; simp) (hc1.seq (hc2.seq hIteK))).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        have hIteMain := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank)
          (KTMProg.writeSym rDef .uMark2 .right) _
          (by rw [hAt1]; simp)
          (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (ha8.seq
            (ha9.seq (hRunMain.seq hIteSep))))))))))).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        simp only [hlt, ↓reduceIte]
        exact ⟨regsM, _, hRM, hMv0.seq hIteMain⟩
      · have hEqN : L = xs.length := by omega
        have hAtIn : TClean ((L : ℤ) + 1) = .inl .inputEnd := by
          dsimp only [TClean]; rw [extPatch_lt _ _ _ (by omega), hEqN, hT.hat_inEnd]
        have hc6 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .uMark .right regsM T (wEnd + 1)).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        simp only [KTMShift.delta_right, show wEnd + 1 + -1 = wEnd by omega] at hc6
        have hIteK := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) extIsK tailThenK tailElseK
          (by rw [hAtIn]; rfl) (hc3.seq (hc4.seq (hc5.seq hc6)))).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        have hIteSep := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep) (KTMProg.move rDef .right)
          tailElseSep (by rw [hbl]; simp) (hc1.seq (hc2.seq hIteK))).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        have hIteMain := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank)
          (KTMProg.writeSym rDef .uMark2 .right) _
          (by rw [hAt1]; simp)
          (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (ha8.seq
            (ha9.seq (hRunMain.seq hIteSep))))))))))).mono_band
          (lo' := -1) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        simp only [hlt, ↓reduceIte]
        simp only [hEqN, ↓reduceIte]
        exact ⟨regsM, _, hRM, hMv0.seq hIteMain⟩


end ScratchComparisonAndInput

end Papers.arxiv_2502_12939
