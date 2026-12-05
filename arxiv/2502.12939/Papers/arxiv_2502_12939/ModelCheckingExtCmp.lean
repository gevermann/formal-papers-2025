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

public import Papers.arxiv_2502_12939.ModelCheckingExtSub
import Mathlib.Tactic.Linarith

/-!
# Unary Slot Inequality Comparison (`ModelCheckingExtCmp`)

This module defines `cmpSlotsNeq` and proves `runs_cmpSlotsNeq`, testing inequality of two unary
slots on an `ExtTape` in support of fixed-sentence `FO(O, PolySpaceArb)` evaluation.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section SlotComparison

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}
variable {σ : RelVocab} {subM : Fin σ.numRels × Bool → KTuringMachine K bo} {D : ℕ}

/-- Compare two unary slots `k₁, k₂`: leaves `.uMark2` at `wEnd + 1` if `v₁ ≠ v₂`, else `.blank`
at `wEnd + 1` (erasing all scratch `> wEnd + 1` and returning head to `wEnd`). -/
def cmpSlotsNeq (d k₁ k₂ : ℕ) : ExtProg σ subM D :=
  (appendSlotAtBlank d k₁).seq <|
  (appendSymAtBlank .sep).seq <|
  (appendSlotAtBlank d k₂).seq <|
  (KTMProg.move rDef .left).seq <|
  (KTMProg.whileCell rDef (extIsSym .uOne) <|
    (KTMProg.writeSym rDef .uMark .left).seq <|
    (KTMProg.scanRight rDef (extIsSym .sep)).seq <|
    (KTMProg.move rDef .left).seq <|
    (KTMProg.scanRight rDef (extNotSym .uMark)).seq <|
    KTMProg.iteCell rDef (extIsSym .uOne)
      ((KTMProg.writeSym rDef .uMark .right).seq <|
       (KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
       (KTMProg.move rDef .left).seq <|
       KTMProg.scanRight rDef (extNotSym .uMark))
      ((KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
       eraseScratch.seq <|
       (KTMProg.move rDef .left).seq <|
       KTMProg.writeSym rDef .uMark2 .stay)).seq <|
  KTMProg.iteCell rDef (extIsSym .uMark2)
    (KTMProg.move rDef .right)
    ((KTMProg.move rDef .left).seq <|
     (KTMProg.scanRight rDef (extNotSym .uMark)).seq <|
     KTMProg.iteCell rDef (extIsSym .uOne)
       ((KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
        eraseScratch.seq <|
        (KTMProg.move rDef .left).seq <|
        KTMProg.writeSym rDef .uMark2 .right)
       ((KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
        eraseScratch))

theorem runs_cmpSlotsNeq {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ vals.length) (hk₂ : k₂ ≤ vals.length) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    let v₁ := slotVal m vals k₁
    let v₂ := slotVal m vals k₂
    ∃ t : ℕ, (cmpSlotsNeq (σ := σ) (subM := subM) (D := D) vals.length k₁ k₂).Runs
      regs T wEnd regs (Function.update T (wEnd + 1) (.inl (if v₁ ≠ v₂ then .uMark2 else .blank)))
      wEnd ((xs.length : ℤ) + 1) (wEnd + (v₁ : ℤ) + (v₂ : ℤ) + 3) t := by
  dsimp only
  let innerThen : ExtProg σ subM D :=
    (KTMProg.writeSym rDef .uMark .right).seq <|
    (KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
    (KTMProg.move rDef .left).seq <|
    KTMProg.scanRight rDef (extNotSym .uMark)
  let innerElse : ExtProg σ subM D :=
    (KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
    eraseScratch.seq <|
    (KTMProg.move rDef .left).seq <|
    KTMProg.writeSym rDef .uMark2 .stay
  let loopBody : ExtProg σ subM D :=
    (KTMProg.writeSym rDef .uMark .left).seq <|
    (KTMProg.scanRight rDef (extIsSym .sep)).seq <|
    (KTMProg.move rDef .left).seq <|
    (KTMProg.scanRight rDef (extNotSym .uMark)).seq <|
    KTMProg.iteCell rDef (extIsSym .uOne) innerThen innerElse
  let tailThenOne : ExtProg σ subM D :=
    (KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
    eraseScratch.seq <|
    (KTMProg.move rDef .left).seq <|
    KTMProg.writeSym rDef .uMark2 .right
  let tailElseOne : ExtProg σ subM D :=
    (KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
    eraseScratch
  let tailElseMark2 : ExtProg σ subM D :=
    (KTMProg.move rDef .left).seq <|
    (KTMProg.scanRight rDef (extNotSym .uMark)).seq <|
    KTMProg.iteCell rDef (extIsSym .uOne) tailThenOne tailElseOne
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set v₁ := slotVal m vals k₁
  set v₂ := slotVal m vals k₂
  set lo : ℤ := (xs.length : ℤ) + 1
  set hi : ℤ := wEnd + (v₁ : ℤ) + (v₂ : ℤ) + 3
  have hwGt := hT.wEnd_gt_inEnd
  -- Steps 1–3: materialize `uOne^v₁ ++ [.sep] ++ uOne^v₂`.
  obtain ⟨t1, h1⟩ := runs_appendSlotAtBlank (D := D) hT regs k₁ hk₁ [] (fun _ h => by cases h)
  simp only [List.nil_append, List.length_nil, Nat.cast_zero, add_zero, extPatch_nil] at h1
  have h1' := h1.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by dsimp only [hi]; omega)
  obtain ⟨t2, h2⟩ := runs_appendSymAtBlank (D := D) hT regs (List.replicate v₁ (.inl .uOne))
    (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; simp) .sep
  have h2' := h2.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi]; omega)
  obtain ⟨t3, h3⟩ := runs_appendSlotAtBlank (D := D) hT regs k₂ hk₂
    (List.replicate v₁ (.inl .uOne) ++ [.inl .sep])
    (fun x hx => by
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with ⟨_, rfl⟩ | rfl <;> simp)
  have h3' := h3.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by simp [hi]; omega)
  -- State builder for `j ≤ min v₁ v₂`.
  let TSt : ℕ → ℕ → (ℤ → ExtSym σ subM ⊕ K) := fun j₁ j₂ =>
    extPatch T (wEnd + 1)
      (List.replicate j₁ (.inl .uMark) ++ List.replicate (v₁ - j₁) (.inl .uOne) ++ [.inl .sep] ++
       List.replicate j₂ (.inl .uMark) ++ List.replicate (v₂ - j₂) (.inl .uOne))
  have hTSt_eq0 : extPatch T (wEnd + 1)
      (List.replicate v₁ (.inl .uOne) ++ [.inl .sep] ++ List.replicate v₂ (.inl .uOne)) =
        TSt 0 0 := by
    simp [TSt]
  rw [hTSt_eq0] at h3'
  set pSep : ℤ := wEnd + 1 + (v₁ : ℤ)
  have hTSt_m1 (j₁ j₂ : ℕ) (h1 : j₁ ≤ v₁) (h2 : j₂ ≤ v₂) {u : ℕ} (hu : u < j₁) :
      TSt j₁ j₂ (wEnd + 1 + (u : ℤ)) = .inl .uMark := by
    dsimp only [TSt]; rw [extPatch_mem _ _ _ (by simp; omega)]
    simp only [List.append_assoc]; rw [List.getElem_append_left (by simp [hu]),
      List.getElem_replicate]
  have hTSt_u1 (j₁ j₂ : ℕ) (h1 : j₁ ≤ v₁) (h2 : j₂ ≤ v₂) {u : ℕ} (hu1 : j₁ ≤ u) (hu2 : u < v₁) :
      TSt j₁ j₂ (wEnd + 1 + (u : ℤ)) = .inl .uOne := by
    dsimp only [TSt]; rw [extPatch_mem _ _ _ (by simp; omega)]
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by simp [hu1]), List.getElem_append_left (by simp; omega),
      List.getElem_replicate]
  have hTSt_sep (j₁ j₂ : ℕ) (h1 : j₁ ≤ v₁) (h2 : j₂ ≤ v₂) : TSt j₁ j₂ pSep = .inl .sep := by
    dsimp only [TSt, pSep]; rw [extPatch_mem _ _ _ (by simp; omega)]
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp)]
    simp
  have hTSt_m2 (j₁ j₂ : ℕ) (h1 : j₁ ≤ v₁) (h2 : j₂ ≤ v₂) {u : ℕ} (hu : u < j₂) :
      TSt j₁ j₂ (pSep + 1 + (u : ℤ)) = .inl .uMark := by
    dsimp only [TSt, pSep]
    rw [show wEnd + 1 + (v₁ : ℤ) + 1 + (u : ℤ) = wEnd + 1 + ((v₁ + 1 + u : ℕ) : ℤ) by omega,
      extPatch_mem _ _ _ (by simp; omega)]
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, show v₁ + 1 + u - j₁ - (v₁ - j₁) = u + 1 by omega,
      List.cons_append, List.nil_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [hu]), List.getElem_replicate]
  have hTSt_u2 (j₁ j₂ : ℕ) (h1 : j₁ ≤ v₁) (h2 : j₂ ≤ v₂) {u : ℕ} (hu1 : j₂ ≤ u) (hu2 : u < v₂) :
      TSt j₁ j₂ (pSep + 1 + (u : ℤ)) = .inl .uOne := by
    dsimp only [TSt, pSep]
    rw [show wEnd + 1 + (v₁ : ℤ) + 1 + (u : ℤ) = wEnd + 1 + ((v₁ + 1 + u : ℕ) : ℤ) by omega,
      extPatch_mem _ _ _ (by simp; omega)]
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, show v₁ + 1 + u - j₁ - (v₁ - j₁) = u + 1 by omega,
      List.cons_append, List.nil_append, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp [hu1]), List.getElem_replicate]
  have hTSt_bl (j₁ j₂ : ℕ) (h1 : j₁ ≤ v₁) (h2 : j₂ ≤ v₂) {i : ℤ}
      (hi' : pSep + 1 + (v₂ : ℤ) ≤ i) : TSt j₁ j₂ i = .inl .blank := by
    dsimp only [TSt, pSep] at hi' ⊢
    rw [extPatch_ge _ _ _ (by simp; omega), hT.hgt_wEnd i (by omega)]
  have hScanW_TSt (j₁ j₂ : ℕ) (h1 : j₁ ≤ v₁) (h2 : j₂ ≤ v₂) (pos : ℤ)
      (hp1 : wEnd ≤ pos) (hp2 : pos ≤ pSep + 1 + (v₂ : ℤ)) :
      (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
        regs (TSt j₁ j₂) pos regs (TSt j₁ j₂) wEnd lo hi ((pos - wEnd).toNat + 1) := by
    set d := (pos - wEnd).toNat
    have hd : pos - (d : ℤ) = wEnd := by dsimp only [d]; omega
    have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd) regs (TSt j₁ j₂) pos d
      (fun u hu => by
        set q := pos - (u : ℤ)
        by_cases hA : q < pSep
        · set r := (q - (wEnd + 1)).toNat
          have hr : q = wEnd + 1 + (r : ℤ) := by dsimp only [q, d] at *; omega
          rw [hr]
          by_cases hlt1 : r < j₁
          · rw [hTSt_m1 j₁ j₂ h1 h2 hlt1]; simp
          · rw [hTSt_u1 j₁ j₂ h1 h2 (by omega) (by dsimp only [pSep] at hA; omega)]; simp
        · by_cases hS : q = pSep
          · rw [hS, hTSt_sep j₁ j₂ h1 h2]; simp
          · by_cases hB : q < pSep + 1 + (v₂ : ℤ)
            · set r := (q - (pSep + 1)).toNat
              rw [show q = pSep + 1 + (r : ℤ) by omega]
              by_cases hlt2 : r < j₂
              · rw [hTSt_m2 j₁ j₂ h1 h2 hlt2]; simp
              · rw [hTSt_u2 j₁ j₂ h1 h2 (by omega) (by omega)]; simp
            · rw [hTSt_bl j₁ j₂ h1 h2 (by omega)]; simp)
      (by rw [hd]; dsimp only [TSt]; rw [extPatch_lt _ _ _ (by omega),
        hT.hat_wEnd]; simp)
    rw [hd] at hsc
    exact hsc.mono_band (by omega) (by dsimp only [pSep, hi] at hp2 ⊢; omega)
  have hMvStart := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs (TSt 0 0) wEnd).mono_band
    (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_left] at hMvStart
  -- Main matching loop up to `kFin := min v₁ v₂`.
  set kFin := min v₁ v₂
  have hLoop : ∀ rem j : ℕ, j + rem = kFin →
      ∃ (TM : ℤ → ExtSym σ subM ⊕ K) (hM : ℤ) (t : ℕ),
        (if v₂ < v₁ then
          TM = Function.update T (wEnd + 1) (.inl .uMark2) ∧ hM = wEnd + 1
        else
          TM = TSt v₁ v₁ ∧ hM = pSep) ∧
        (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne)
          ((KTMProg.writeSym rDef .uMark .left).seq <|
           (KTMProg.scanRight rDef (extIsSym .sep)).seq <|
           (KTMProg.move rDef .left).seq <|
           (KTMProg.scanRight rDef (extNotSym .uMark)).seq <|
           KTMProg.iteCell rDef (extIsSym .uOne)
             ((KTMProg.writeSym rDef .uMark .right).seq <|
              (KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
              (KTMProg.move rDef .left).seq <|
              KTMProg.scanRight rDef (extNotSym .uMark))
             ((KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
              eraseScratch.seq <|
              (KTMProg.move rDef .left).seq <|
              KTMProg.writeSym rDef .uMark2 .stay))).Runs
          regs (TSt j j) (wEnd + 1 + (j : ℤ)) regs TM hM lo hi t := by
    intro rem
    induction rem with
    | zero =>
      intro j hjk
      have hjEq : j = kFin := by omega
      subst hjEq
      by_cases hgt : v₂ < v₁
      · have hk2 : kFin = v₂ := by dsimp only [kFin]; omega
        have hAtU : TSt kFin kFin (wEnd + 1 + (kFin : ℤ)) = .inl .uOne :=
          hTSt_u1 kFin kFin (by omega) (by omega) (le_refl _) (by omega)
        have hUpd1 : Function.update (TSt kFin kFin) (wEnd + 1 + (kFin : ℤ)) (.inl .uMark) =
            TSt (kFin + 1) kFin := by
          funext i
          by_cases h1i : i = wEnd + 1 + (kFin : ℤ)
          · subst h1i; rw [Function.update_self, hTSt_m1 (kFin +
            1) kFin (by omega) (by omega) (by omega)]
          · rw [Function.update_of_ne h1i]
            by_cases hlt : i < wEnd + 1
            · dsimp only [TSt]; rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
            · by_cases hA : i < pSep
              · set u := (i - (wEnd + 1)).toNat
                rw [show i = wEnd + 1 + (u : ℤ) by omega]
                by_cases hu : u < kFin
                · rw [hTSt_m1 kFin kFin (by omega) (by omega) hu,
                    hTSt_m1 (kFin + 1) kFin (by omega) (by omega) (by omega)]
                · rw [hTSt_u1 kFin kFin (by omega) (by omega) (by omega)
                  (by dsimp only [pSep] at hA; omega),
                    hTSt_u1 (kFin +
                      1) kFin (by omega) (by omega) (by omega) (by dsimp only [pSep] at hA; omega)]
              · by_cases hS : i = pSep
                · subst hS; rw [hTSt_sep _ _ (by omega) (by omega),
                  hTSt_sep _ _ (by omega) (by omega)]
                · by_cases hB : i < pSep + 1 + (v₂ : ℤ)
                  · set u := (i - (pSep + 1)).toNat
                    rw [show i = pSep + 1 + (u : ℤ) by omega,
                      hTSt_m2 kFin kFin (by omega) (by omega) (by omega),
                      hTSt_m2 (kFin + 1) kFin (by omega) (by omega) (by omega)]
                  · rw [hTSt_bl _ _ (by omega) (by omega) (by omega),
                      hTSt_bl _ _ (by omega) (by omega) (by omega)]
        have hs1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .uMark .left regs (TSt kFin kFin)
          (wEnd + 1 + (kFin : ℤ))).mono_band (lo' := lo) (hi' := hi)
          (by simp; omega) (by dsimp only [hi]; simp; omega)
        simp only [KTMShift.delta_left, hUpd1] at hs1
        have hs2 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep)).Runs
            regs (TSt (kFin + 1) kFin) (wEnd + 1 + (kFin : ℤ) + 1)
            regs (TSt (kFin + 1) kFin) pSep lo hi (v₁ - (kFin + 1) + 1) := by
          have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep) regs (TSt (kFin + 1) kFin)
            (wEnd + 1 + (kFin : ℤ) + 1) (v₁ - (kFin + 1))
            (fun u hu => by
              rw [show wEnd + 1 + (kFin : ℤ) + 1 + (u : ℤ) =
                  wEnd + 1 + ((kFin + 1 + u : ℕ) : ℤ) by omega,
                hTSt_u1 (kFin + 1) kFin (by omega) (by omega) (by omega) (by omega)]
              simp)
            (by rw [show wEnd + 1 + (kFin : ℤ) + 1 + ((v₁ - (kFin + 1) : ℕ) : ℤ) = pSep by
                  dsimp only [pSep]; omega, hTSt_sep _ _ (by omega) (by omega)]; simp)
          rw [show wEnd + 1 + (kFin : ℤ) + 1 + ((v₁ - (kFin + 1) : ℕ) : ℤ) = pSep by
            dsimp only [pSep]; omega] at hsc
          exact hsc.mono_band (by omega) (by dsimp only [pSep, hi]; omega)
        have hs3 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .left regs (TSt (kFin + 1) kFin) pSep).mono_band
          (lo' := lo) (hi' := hi) (by dsimp only [pSep]; simp; omega)
          (by dsimp only [pSep, hi]; simp; omega)
        simp only [KTMShift.delta_left] at hs3
        have hs4 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark)).Runs
            regs (TSt (kFin + 1) kFin) (pSep + 1) regs (TSt (kFin + 1) kFin)
            (pSep + 1 + (v₂ : ℤ)) lo hi (v₂ + 1) := by
          have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
            (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark) regs (TSt (kFin + 1) kFin)
            (pSep + 1) v₂
            (fun u hu => by
              rw [hTSt_m2 (kFin + 1) kFin (by omega) (by omega) (by omega)]; simp)
            (by rw [hTSt_bl (kFin + 1) kFin (by omega) (by omega) (le_refl _)]; simp)
          exact hsc.mono_band (by dsimp only [pSep]; omega) (by dsimp only [pSep, hi]; omega)
        have hbl : TSt (kFin + 1) kFin (pSep + 1 + (v₂ : ℤ)) = .inl .blank :=
          hTSt_bl _ _ (by omega) (by omega) (le_refl _)
        have hs5 := hScanW_TSt (kFin + 1) kFin (by omega) (by omega) (pSep + 1 + (v₂ : ℤ))
          (by dsimp only [pSep]; omega) (le_refl _)
        obtain ⟨tEr, hEr⟩ := runs_eraseScratch (D := D) hT regs
          (List.replicate (kFin + 1) (.inl .uMark) ++ List.replicate (v₁ - (kFin +
            1)) (.inl .uOne) ++
           [.inl .sep] ++ List.replicate kFin (.inl .uMark) ++ List.replicate (v₂ -
             kFin) (.inl .uOne))
          (fun x hx => by
            simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
            rcases hx with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> simp)
        have hs6 := hEr.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi]; omega)
        have hs7 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .left regs T wEnd).mono_band
          (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        simp only [KTMShift.delta_left] at hs7
        have hs8 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .stay regs T (wEnd + 1)).mono_band
          (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        simp only [KTMShift.delta_stay, add_zero] at hs8
        have hIteF := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) innerThen innerElse
          (by rw [hbl]; simp) (hs5.seq (hs6.seq (hs7.seq hs8)))).mono_band
          (lo' := lo) (hi' := hi) (by dsimp only [pSep]; simp; omega)
          (by dsimp only [pSep, hi]; simp; omega)
        have hStop := (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) loopBody regs
          (Function.update T (wEnd + 1) (.inl .uMark2)) (wEnd + 1)
          (by rw [Function.update_self]; simp)).mono_band
          (lo' := lo) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
        have hRun := (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) loopBody
          (by rw [hAtU]; simp)
            (hs1.seq (hs2.seq (hs3.seq (hs4.seq hIteF)))) hStop).mono_band
          (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
        exact ⟨Function.update T (wEnd + 1) (.inl .uMark2), wEnd + 1, _, by simp [hgt], hRun⟩
      · have hk1 : kFin = v₁ := by dsimp only [kFin]; omega
        have hAtSep : TSt kFin kFin (wEnd + 1 + (kFin : ℤ)) = .inl .sep := by
          rw [hk1]; exact hTSt_sep v₁ v₁ (le_refl _) (by omega)
        have hStop := (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) loopBody regs
          (TSt kFin kFin) (wEnd + 1 + (kFin : ℤ))
          (by rw [hAtSep]; simp)).mono_band
          (lo' := lo) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
        refine ⟨TSt v₁ v₁, pSep, 1, by simp [hgt], ?_⟩
        simpa [hk1, pSep] using hStop
    | succ rem ih =>
      intro j hjk
      have hjLt1 : j < v₁ := by dsimp only [kFin] at hjk; omega
      have hjLt2 : j < v₂ := by dsimp only [kFin] at hjk; omega
      have hAtU1 : TSt j j (wEnd + 1 + (j : ℤ)) = .inl .uOne :=
        hTSt_u1 j j (by omega) (by omega) (le_refl _) hjLt1
      have hUpd1 : Function.update (TSt j j) (wEnd + 1 + (j : ℤ)) (.inl .uMark) =
        TSt (j + 1) j := by
        funext i
        by_cases h1i : i = wEnd + 1 + (j : ℤ)
        · subst h1i; rw [Function.update_self, hTSt_m1 (j + 1) j (by omega) (by omega) (by omega)]
        · rw [Function.update_of_ne h1i]
          by_cases hlt : i < wEnd + 1
          · dsimp only [TSt]; rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
          · by_cases hA : i < pSep
            · set u := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (u : ℤ) by omega]
              by_cases hu : u < j
              · rw [hTSt_m1 j j (by omega) (by omega) hu,
                  hTSt_m1 (j + 1) j (by omega) (by omega) (by omega)]
              · rw [hTSt_u1 j j (by omega) (by omega) (by omega)
                (by dsimp only [pSep] at hA; omega),
                  hTSt_u1 (j + 1) j (by omega) (by omega) (by omega)
                    (by dsimp only [pSep] at hA; omega)]
            · by_cases hS : i = pSep
              · subst hS; rw [hTSt_sep _ _ (by omega) (by omega),
                hTSt_sep _ _ (by omega) (by omega)]
              · by_cases hB : i < pSep + 1 + (v₂ : ℤ)
                · set u := (i - (pSep + 1)).toNat
                  rw [show i = pSep + 1 + (u : ℤ) by omega]
                  by_cases hu : u < j
                  · rw [hTSt_m2 j j (by omega) (by omega) hu, hTSt_m2 (j +
                    1) j (by omega) (by omega) hu]
                  · rw [hTSt_u2 j j (by omega) (by omega) (by omega) (by omega),
                      hTSt_u2 (j + 1) j (by omega) (by omega) (by omega) (by omega)]
                · rw [hTSt_bl _ _ (by omega) (by omega) (by omega),
                    hTSt_bl _ _ (by omega) (by omega) (by omega)]
      have hs1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uMark .left regs (TSt j j)
        (wEnd + 1 + (j : ℤ))).mono_band (lo' := lo) (hi' := hi)
        (by simp; omega) (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left, hUpd1] at hs1
      have hs2 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep)).Runs
          regs (TSt (j + 1) j) (wEnd + 1 + (j : ℤ) + 1)
          regs (TSt (j + 1) j) pSep lo hi (v₁ - (j + 1) + 1) := by
        have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep) regs (TSt (j + 1) j)
          (wEnd + 1 + (j : ℤ) + 1) (v₁ - (j + 1))
          (fun u hu => by
            rw [show wEnd + 1 + (j : ℤ) + 1 + (u : ℤ) = wEnd + 1 + ((j + 1 + u : ℕ) : ℤ) by omega,
              hTSt_u1 (j + 1) j (by omega) (by omega) (by omega) (by omega)]
            simp)
          (by rw [show wEnd + 1 + (j : ℤ) + 1 + ((v₁ - (j + 1) : ℕ) : ℤ) = pSep by
                dsimp only [pSep]; omega, hTSt_sep _ _ (by omega) (by omega)]; simp)
        rw [show wEnd + 1 + (j : ℤ) + 1 + ((v₁ - (j + 1) : ℕ) : ℤ) = pSep by
          dsimp only [pSep]; omega] at hsc
        exact hsc.mono_band (by omega) (by dsimp only [pSep, hi]; omega)
      have hs3 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .left regs (TSt (j + 1) j) pSep).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [pSep]; simp; omega)
        (by dsimp only [pSep, hi]; simp; omega)
      simp only [KTMShift.delta_left] at hs3
      have hs4 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark)).Runs
          regs (TSt (j + 1) j) (pSep + 1) regs (TSt (j + 1) j) (pSep + 1 + (j : ℤ))
          lo hi (j + 1) := by
        have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark) regs (TSt (j + 1) j)
          (pSep + 1) j
          (fun u hu => by rw [hTSt_m2 (j + 1) j (by omega) (by omega) hu]; simp)
          (by rw [hTSt_u2 (j + 1) j (by omega) (by omega) (le_refl _) hjLt2]; simp)
        exact hsc.mono_band (by dsimp only [pSep]; omega) (by dsimp only [pSep, hi]; omega)
      have hAtU2 : TSt (j + 1) j (pSep + 1 + (j : ℤ)) = .inl .uOne :=
        hTSt_u2 (j + 1) j (by omega) (by omega) (le_refl _) hjLt2
      have hUpd2 : Function.update (TSt (j + 1) j) (pSep + 1 + (j : ℤ)) (.inl .uMark) =
          TSt (j + 1) (j + 1) := by
        funext i
        by_cases h1i : i = pSep + 1 + (j : ℤ)
        · subst h1i; rw [Function.update_self, hTSt_m2 (j + 1) (j +
          1) (by omega) (by omega) (by omega)]
        · rw [Function.update_of_ne h1i]
          by_cases hlt : i < wEnd + 1
          · dsimp only [TSt]; rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
          · by_cases hA : i < pSep
            · set u := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (u : ℤ) by omega]
              by_cases hu : u < j + 1
              · rw [hTSt_m1 (j + 1) j (by omega) (by omega) hu,
                  hTSt_m1 (j + 1) (j + 1) (by omega) (by omega) hu]
              · rw [hTSt_u1 (j +
                1) j (by omega) (by omega) (by omega) (by dsimp only [pSep] at hA; omega),
                  hTSt_u1 (j + 1) (j +
                    1) (by omega) (by omega) (by omega) (by dsimp only [pSep] at hA; omega)]
            · by_cases hS : i = pSep
              · subst hS; rw [hTSt_sep _ _ (by omega) (by omega),
                hTSt_sep _ _ (by omega) (by omega)]
              · by_cases hB : i < pSep + 1 + (v₂ : ℤ)
                · set u := (i - (pSep + 1)).toNat
                  rw [show i = pSep + 1 + (u : ℤ) by omega]
                  by_cases hu : u < j
                  · rw [hTSt_m2 (j + 1) j (by omega) (by omega) hu,
                      hTSt_m2 (j + 1) (j + 1) (by omega) (by omega) (by omega)]
                  · rw [hTSt_u2 (j + 1) j (by omega) (by omega) (by omega) (by omega),
                      hTSt_u2 (j + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)]
                · rw [hTSt_bl _ _ (by omega) (by omega) (by omega),
                    hTSt_bl _ _ (by omega) (by omega) (by omega)]
      have hs5 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uMark .right regs (TSt (j + 1) j)
        (pSep + 1 + (j : ℤ))).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [pSep]; simp; omega) (by dsimp only [pSep, hi]; simp; omega)
      simp only [KTMShift.delta_right, hUpd2] at hs5
      have hs6 := hScanW_TSt (j + 1) (j + 1) (by omega) (by omega) (pSep + 1 + (j : ℤ) + -1)
        (by dsimp only [pSep]; omega) (by dsimp only [pSep]; omega)
      have hs7 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .left regs (TSt (j + 1) (j + 1)) wEnd).mono_band
        (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left] at hs7
      have hs8 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark)).Runs
          regs (TSt (j + 1) (j + 1)) (wEnd + 1) regs (TSt (j + 1) (j + 1))
          (wEnd + 1 + ((j + 1 : ℕ) : ℤ)) lo hi (j + 2) := by
        have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark) regs (TSt (j + 1) (j + 1))
          (wEnd + 1) (j + 1)
          (fun u hu => by rw [hTSt_m1 (j + 1) (j + 1) (by omega) (by omega) hu]; simp)
          (by
            by_cases hlast : j + 1 = v₁
            · rw [show wEnd + 1 + ((j + 1 : ℕ) : ℤ) = pSep by dsimp only [pSep]; omega,
                hTSt_sep _ _ (by omega) (by omega)]
              simp
            · rw [hTSt_u1 (j + 1) (j + 1) (by omega) (by omega) (le_refl _) (by omega)]
              simp)
        exact hsc.mono_band (by omega) (by dsimp only [hi]; omega)
      have hIteT := (KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) innerThen innerElse
        (by rw [hAtU2]; simp) (hs5.seq (hs6.seq (hs7.seq hs8)))).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [pSep]; simp; omega)
        (by dsimp only [pSep, hi]; simp; omega)
      obtain ⟨TM, hM, tR, hSpec, hRunR⟩ := ih (j + 1) (by omega)
      exact ⟨TM, hM, _, hSpec,
        (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) loopBody
          (by rw [hAtU1]; simp) (hs1.seq (hs2.seq (hs3.seq (hs4.seq hIteT))))
          hRunR).mono_band (lo' := lo) (hi' := hi) (by simp; omega)
          (by dsimp only [hi]; simp; omega)⟩
  obtain ⟨TM, hM, tLoop, hSpec, hRunLoop⟩ := hLoop kFin 0 (zero_add kFin)
  simp only [Nat.cast_zero, add_zero] at hRunLoop
  by_cases hgt : v₂ < v₁
  · simp only [hgt, ↓reduceIte] at hSpec
    rcases hSpec with ⟨rfl, rfl⟩
    have hBack := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .right regs
      (Function.update T (wEnd + 1) (.inl .uMark2)) (wEnd + 1)).mono_band
      (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
    simp only [KTMShift.delta_right, show wEnd + 1 + -1 = wEnd by omega] at hBack
    have hIte := (KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) (KTMProg.move rDef .right)
      tailElseMark2 (by rw [Function.update_self]; simp) hBack).mono_band
      (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
    have hne : v₁ ≠ v₂ := by omega
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    exact ⟨_, h1'.seq (h2'.seq (h3'.seq (hMvStart.seq (hRunLoop.seq hIte))))⟩
  · simp only [hgt, ↓reduceIte] at hSpec
    rcases hSpec with ⟨rfl, rfl⟩
    have hAtSep : TSt v₁ v₁ pSep = .inl .sep := hTSt_sep v₁ v₁ (le_refl _) (by omega)
    have hc1 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .left regs (TSt v₁ v₁) pSep).mono_band
      (lo' := lo) (hi' := hi) (by dsimp only [pSep]; simp; omega)
      (by dsimp only [pSep, hi]; simp; omega)
    simp only [KTMShift.delta_left] at hc1
    have hc2 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark)).Runs
        regs (TSt v₁ v₁) (pSep + 1) regs (TSt v₁ v₁) (pSep + 1 + (v₁ : ℤ))
        lo hi (v₁ + 1) := by
      have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark) regs (TSt v₁ v₁) (pSep + 1) v₁
        (fun u hu => by rw [hTSt_m2 v₁ v₁ (le_refl _) (by omega) hu]; simp)
        (by
          by_cases hlt : v₁ < v₂
          · rw [hTSt_u2 v₁ v₁ (le_refl _) (by omega) (le_refl _) hlt]; simp
          · rw [hTSt_bl v₁ v₁ (le_refl _) (by omega) (by omega)]; simp)
      exact hsc.mono_band (by dsimp only [pSep]; omega) (by dsimp only [pSep, hi]; omega)
    have hc3 := hScanW_TSt v₁ v₁ (le_refl _) (by omega) (pSep + 1 + (v₁ : ℤ))
      (by dsimp only [pSep]; omega) (by dsimp only [pSep]; omega)
    obtain ⟨tEr, hEr⟩ := runs_eraseScratch (D := D) hT regs
      (List.replicate v₁ (.inl .uMark) ++ List.replicate (v₁ - v₁) (.inl .uOne) ++ [.inl .sep] ++
       List.replicate v₁ (.inl .uMark) ++ List.replicate (v₂ - v₁) (.inl .uOne))
      (fun x hx => by
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> simp)
    have hc4 := hEr.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi]; omega)
    by_cases hlt : v₁ < v₂
    · have hAtU : TSt v₁ v₁ (pSep + 1 + (v₁ : ℤ)) = .inl .uOne :=
        hTSt_u2 v₁ v₁ (le_refl _) (by omega) (le_refl _) hlt
      have hc5 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .left regs T wEnd).mono_band
        (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left] at hc5
      have hc6 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .right regs T (wEnd + 1)).mono_band
        (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_right, show wEnd + 1 + -1 = wEnd by omega] at hc6
      have hIte2 := (KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) tailThenOne tailElseOne
        (by rw [hAtU]; simp) (hc3.seq (hc4.seq (hc5.seq hc6)))).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [pSep]; simp; omega)
        (by dsimp only [pSep, hi]; simp; omega)
      have hIte1 := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) (KTMProg.move rDef .right)
        tailElseMark2 (by rw [hAtSep]; simp) (hc1.seq (hc2.seq hIte2))).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [pSep]; simp; omega)
        (by dsimp only [pSep, hi]; simp; omega)
      have hne : v₁ ≠ v₂ := by omega
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨_, h1'.seq (h2'.seq (h3'.seq (hMvStart.seq (hRunLoop.seq hIte1))))⟩
    · have heq : v₁ = v₂ := by omega
      have hAtB : TSt v₁ v₁ (pSep + 1 + (v₁ : ℤ)) = .inl .blank :=
        hTSt_bl v₁ v₁ (le_refl _) (by omega) (by omega)
      have hIte2 := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) tailThenOne tailElseOne
        (by rw [hAtB]; simp) (hc3.seq hc4)).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [pSep]; simp; omega)
        (by dsimp only [pSep, hi]; simp; omega)
      have hIte1 := (KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) (KTMProg.move rDef .right)
        tailElseMark2 (by rw [hAtSep]; simp) (hc1.seq (hc2.seq hIte2))).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [pSep]; simp; omega)
        (by dsimp only [pSep, hi]; simp; omega)
      have hUpdBl : Function.update T (wEnd + 1) (.inl .blank) = T := by
        funext i; by_cases hi' : i = wEnd + 1
        · subst hi'; rw [Function.update_self, hT.hgt_wEnd _ (by omega)]
        · rw [Function.update_of_ne hi']
      simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, hUpdBl]
      exact ⟨_, h1'.seq (h2'.seq (h3'.seq (hMvStart.seq (hRunLoop.seq hIte1))))⟩


end SlotComparison

end Papers.arxiv_2502_12939
