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

public import Papers.arxiv_2502_12939.ModelCheckingExtOps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unary Scratch Arithmetic for Fixed-Sentence Model Checking (`ModelCheckingExtArith`)

This module provides verified unary scratch arithmetic right of `.workEnd` on `ExtTape`:

1. `mulAfterSep`: transforms `uOne^a ++ [.sep] ++ uOne^b` into `uOne^a ++ [.sep] ++ uOne^(b * m)`.
2. `mergeSep`: removes the single separator (`uOne^a ++ [.sep] ++ uOne^b ↦ uOne^(a + b)`).
3. `addPowM`: adds `m ^ e` to the unary scratch tally (`uOne^a ↦ uOne^(a + m ^ e)`).
4. `computeEncLengthProg`: computes `encLength τ m` in unary right of `.workEnd`.
5. `computeLiteralIndexProg`: computes `literalIndex τ m l` in unary right of `.workEnd`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section ScratchArith

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}
variable {σ : RelVocab} {subM : Fin σ.numRels × Bool → KTuringMachine K bo} {D : ℕ}

/-- Multiply the unary tally after `.sep` by domain size `m` (`m ≥ 1`), starting and ending at
`wEnd`: `uOne^a ++ [.sep] ++ uOne^b ↦ uOne^a ++ [.sep] ++ uOne^(b * m)`. -/
def mulAfterSep (d : ℕ) : ExtProg σ subM D :=
  (KTMProg.scanRight rDef (extIsSym .sep)).seq <|
  (KTMProg.move rDef .left).seq <|
  (KTMProg.whileCell rDef (extIsSym .uOne) (KTMProg.writeSym rDef .uMark2 .left)).seq <|
  (KTMProg.scanLeft rDef (extIsSym .sep)).seq <|
  (KTMProg.move rDef .left).seq <|
  (KTMProg.whileCell rDef (extIsSym .uMark2) <|
    (KTMProg.scanRight rDef (extNotSym .uMark2)).seq <|
    (KTMProg.move rDef .right).seq <|
    (KTMProg.writeSym rDef .uOne .right).seq <|
    (KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
    (appendSlotAtBlank d 0).seq <|
    (KTMProg.scanRight rDef (extIsSym .blank)).seq <|
    (KTMProg.move rDef .right).seq <|
    (KTMProg.writeSym rDef .blank .right).seq <|
    (KTMProg.scanLeft rDef (extIsSym .sep)).seq <|
    KTMProg.move rDef .left).seq <|
  KTMProg.scanLeft rDef (extIsSym .workEnd)

theorem runs_mulAfterSep {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (a b : ℕ) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    let suf0 : List (ExtSym σ subM ⊕ K) :=
      List.replicate a (.inl .uOne) ++ [.inl .sep] ++ List.replicate b (.inl .uOne)
    let sufF : List (ExtSym σ subM ⊕ K) :=
      List.replicate a (.inl .uOne) ++ [.inl .sep] ++ List.replicate (b * m) (.inl .uOne)
    ∃ t : ℕ, (mulAfterSep (σ := σ) (subM := subM) (D := D) vals.length).Runs
      regs (extPatch T (wEnd + 1) suf0) wEnd regs (extPatch T (wEnd + 1) sufF) wEnd
      ((xs.length : ℤ) + 1) (wEnd + (a : ℤ) + ((b * m : ℕ) : ℤ) + (b : ℤ) + (m : ℤ) + 4) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set lo : ℤ := (xs.length : ℤ) + 1
  set hi : ℤ := wEnd + (a : ℤ) + ((b * m : ℕ) : ℤ) + (b : ℤ) + (m : ℤ) + 4
  have hwGt := hT.wEnd_gt_inEnd
  have hm := hT.hm
  set pSep : ℤ := wEnd + 1 + (a : ℤ)
  -- Helper tape builder: `uOne^a ++ [.sep] ++ uMark2^p ++ uOne^w`
  let TMk : ℕ → ℕ → (ℤ → ExtSym σ subM ⊕ K) := fun p w =>
    extPatch T (wEnd + 1)
      (List.replicate a (.inl .uOne) ++ [.inl .sep] ++
       List.replicate p (.inl .uMark2) ++ List.replicate w (.inl .uOne))
  have hTMk_uA (p w : ℕ) {j : ℕ} (hj : j < a) :
      TMk p w (wEnd + 1 + (j : ℤ)) = .inl .uOne := by
    dsimp only [TMk]
    rw [extPatch_mem _ _ _ (by simp; omega)]
    simp only [List.append_assoc]
    rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
  have hTMk_sep (p w : ℕ) : TMk p w pSep = .inl .sep := by
    dsimp only [TMk, pSep]
    rw [extPatch_mem _ _ _
      (by simp only [List.length_append, List.length_replicate, List.length_singleton]; omega)]
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by simp)]
    simp
  have hTMk_m2 (p w : ℕ) {j : ℕ} (hj : j < p) :
      TMk p w (pSep + 1 + (j : ℤ)) = .inl .uMark2 := by
    dsimp only [TMk, pSep]
    rw [show wEnd + 1 + (a : ℤ) + 1 + (j : ℤ) = wEnd + 1 + ((a + 1 + j : ℕ) : ℤ) by omega,
      extPatch_mem _ _ _ (by simp; omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, show a + 1 + j - a = j + 1 by omega, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
  have hTMk_uW (p w : ℕ) {j : ℕ} (hj : j < w) :
      TMk p w (pSep + 1 + (p : ℤ) + (j : ℤ)) = .inl .uOne := by
    dsimp only [TMk, pSep]
    rw [show wEnd + 1 + (a : ℤ) + 1 + (p : ℤ) + (j : ℤ) =
        wEnd + 1 + ((a + 1 + p + j : ℕ) : ℤ) by omega,
      extPatch_mem _ _ _ (by simp; omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, show a + 1 + p + j - a = (p + j) + 1 by omega,
      List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp), List.getElem_replicate]
  have hTMk_bl (p w : ℕ) {i : ℤ} (hi' : pSep + 1 + (p : ℤ) + (w : ℤ) ≤ i) :
      TMk p w i = .inl .blank := by
    dsimp only [TMk, pSep] at hi' ⊢
    rw [extPatch_ge _ _ _ (by simp; omega), hT.hgt_wEnd i (by omega)]
  -- Step 1: scan right from `wEnd` to `.sep` (`pSep`), move `.left` to `pSep + 1`.
  have hScSep0 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep)).Runs
      regs (TMk 0 b) wEnd regs (TMk 0 b) pSep lo hi (a + 2) := by
    have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep) regs (TMk 0 b) wEnd (a + 1)
      (fun j hj => by
        cases j with
        | zero =>
          rw [Nat.cast_zero, add_zero]; dsimp only [TMk]
          rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp
        | succ j' =>
          rw [show wEnd + ((j' + 1 : ℕ) : ℤ) = wEnd + 1 + (j' : ℤ) by omega,
            hTMk_uA 0 b (by omega)]
          simp)
      (by rw [show wEnd + ((a + 1 : ℕ) : ℤ) = pSep by dsimp only [pSep]; omega, hTMk_sep]
          simp)
    rw [show wEnd + ((a + 1 : ℕ) : ℤ) = pSep by dsimp only [pSep]; omega] at hsc
    exact hsc.mono_band (by omega) (by dsimp only [pSep, hi]; omega)
  have hMv0 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs (TMk 0 b) pSep).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [pSep, KTMShift.delta_left]; omega)
    (by dsimp only [pSep, hi, KTMShift.delta_left]; omega)
  simp only [KTMShift.delta_left] at hMv0
  -- Step 2: convert `uOne^b` into `uMark2^b`.
  have hConvLoop : ∀ rem done : ℕ, done + rem = b →
      ∃ t : ℕ, (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne)
        (KTMProg.writeSym rDef .uMark2 .left)).Runs
        regs (TMk done rem) (pSep + 1 + (done : ℤ))
        regs (TMk b 0) (pSep + 1 + (b : ℤ)) lo hi t := by
    intro rem
    induction rem with
    | zero =>
      intro done hdb
      have hd : done = b := by omega
      rw [hd]
      have hbl := hTMk_bl b 0 (i := pSep + 1 + (b : ℤ)) (by omega)
      exact ⟨1, (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) _ regs (TMk b 0)
        (pSep + 1 + (b : ℤ)) (by rw [hbl]; simp)).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [pSep]; omega) (by dsimp only [pSep, hi]; omega)⟩
    | succ rem ih =>
      intro done hdb
      have hU : TMk done (rem + 1) (pSep + 1 + (done : ℤ)) = .inl .uOne := by
        simpa using hTMk_uW done (rem + 1) (j := 0) (by omega)
      have hUpd : Function.update (TMk done (rem + 1)) (pSep + 1 + (done : ℤ)) (.inl .uMark2) =
          TMk (done + 1) rem := by
        funext i
        by_cases h1 : i = pSep + 1 + (done : ℤ)
        · subst h1
          rw [Function.update_self, hTMk_m2 (done + 1) rem (by omega)]
        · rw [Function.update_of_ne h1]
          by_cases hlt : i < wEnd + 1
          · dsimp only [TMk]; rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
          · by_cases hA : i < pSep
            · set j := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (j : ℤ) by omega,
                hTMk_uA done (rem + 1) (by dsimp only [pSep] at hA; omega),
                hTMk_uA (done + 1) rem (by dsimp only [pSep] at hA; omega)]
            · by_cases hS : i = pSep
              · subst hS; rw [hTMk_sep, hTMk_sep]
              · by_cases hM : i < pSep + 1 + (done : ℤ)
                · set j := (i - (pSep + 1)).toNat
                  rw [show i = pSep + 1 + (j : ℤ) by omega,
                    hTMk_m2 done (rem + 1) (by omega), hTMk_m2 (done + 1) rem (by omega)]
                · by_cases hW : i < pSep + 1 + ((done + 1 : ℕ) : ℤ) + (rem : ℤ)
                  · set j := (i - (pSep + 1 + ((done + 1 : ℕ) : ℤ))).toNat
                    rw [show i = pSep + 1 + (done : ℤ) + ((j + 1 : ℕ) : ℤ) by omega,
                      hTMk_uW done (rem + 1) (j := j + 1) (by omega)]
                    rw [show pSep + 1 + (done : ℤ) + ((j + 1 : ℕ) : ℤ) =
                        pSep + 1 + ((done + 1 : ℕ) : ℤ) + (j : ℤ) by omega,
                      hTMk_uW (done + 1) rem (j := j) (by omega)]
                  · rw [hTMk_bl done (rem + 1) (by omega), hTMk_bl (done + 1) rem (by omega)]
      have hW := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uMark2 .left regs (TMk done (rem + 1))
        (pSep + 1 + (done : ℤ))).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [pSep, KTMShift.delta_left]; omega)
        (by dsimp only [pSep, hi, KTMShift.delta_left]; omega)
      simp only [KTMShift.delta_left, hUpd,
        show pSep + 1 + (done : ℤ) + 1 = pSep + 1 + ((done + 1 : ℕ) : ℤ) by omega] at hW
      obtain ⟨tR, hR⟩ := ih (done + 1) (by omega)
      exact ⟨_, (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) _
        (by rw [hU]; simp) hW hR).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [pSep]; omega) (by dsimp only [pSep, hi]; omega)⟩
  obtain ⟨tC, hC⟩ := hConvLoop b 0 (zero_add b)
  simp only [Nat.cast_zero, add_zero] at hC
  -- Step 3: scan left to `.sep` (`pSep`), move `.left` to `pSep + 1`.
  have hScSep1 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep)).Runs
      regs (TMk b 0) (pSep + 1 + (b : ℤ)) regs (TMk b 0) pSep lo hi (b + 2) := by
    have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep) regs (TMk b 0)
      (pSep + 1 + (b : ℤ)) (b + 1)
      (fun j hj => by
        cases j with
        | zero =>
          rw [Nat.cast_zero, sub_zero, hTMk_bl b 0 (by omega)]; simp
        | succ j' =>
          rw [show pSep + 1 + (b : ℤ) - ((j' + 1 : ℕ) : ℤ) =
              pSep + 1 + ((b - 1 - j' : ℕ) : ℤ) by omega,
            hTMk_m2 b 0 (by omega)]
          simp)
      (by rw [show pSep + 1 + (b : ℤ) - ((b + 1 : ℕ) : ℤ) = pSep by omega, hTMk_sep]
          simp)
    rw [show pSep + 1 + (b : ℤ) - ((b + 1 : ℕ) : ℤ) = pSep by omega] at hsc
    exact hsc.mono_band (by dsimp only [pSep]; omega) (by dsimp only [pSep, hi]; omega)
  have hMv1 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs (TMk b 0) pSep).mono_band
    (lo' := lo) (hi' := hi) (by dsimp only [pSep, KTMShift.delta_left]; omega)
    (by dsimp only [pSep, hi, KTMShift.delta_left]; omega)
  simp only [KTMShift.delta_left] at hMv1
  -- Step 4: main loop: each `.uMark2` turns into `m` `.uOne`s!
  have hMulLoop : ∀ p k : ℕ, p + k = b →
      ∃ t : ℕ, (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2)
        ((KTMProg.scanRight rDef (extNotSym .uMark2)).seq <|
         (KTMProg.move rDef .right).seq <|
         (KTMProg.writeSym rDef .uOne .right).seq <|
         (KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
         (appendSlotAtBlank vals.length 0).seq <|
         (KTMProg.scanRight rDef (extIsSym .blank)).seq <|
         (KTMProg.move rDef .right).seq <|
         (KTMProg.writeSym rDef .blank .right).seq <|
         (KTMProg.scanLeft rDef (extIsSym .sep)).seq <|
         KTMProg.move rDef .left)).Runs
        regs (TMk p (k * m)) (pSep + 1) regs (TMk 0 (b * m)) (pSep + 1) lo hi t := by
    intro p
    induction p with
    | zero =>
      intro k hkb
      have hk : k = b := by omega
      rw [hk]
      have hNotM2 : TMk 0 (b * m) (pSep + 1) ≠ .inl .uMark2 := by
        cases hbm : b * m with
        | zero => rw [hTMk_bl 0 0 (by omega)]; simp
        | succ w' =>
          have hu := hTMk_uW 0 (w' + 1) (j := 0) (by omega)
          simp only [Nat.cast_zero, add_zero] at hu
          rw [hu]; simp
      exact ⟨1, (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2)
        ((KTMProg.scanRight rDef (extNotSym .uMark2)).seq <|
         (KTMProg.move rDef .right).seq <|
         (KTMProg.writeSym rDef .uOne .right).seq <|
         (KTMProg.scanLeft rDef (extIsSym .workEnd)).seq <|
         (appendSlotAtBlank vals.length 0).seq <|
         (KTMProg.scanRight rDef (extIsSym .blank)).seq <|
         (KTMProg.move rDef .right).seq <|
         (KTMProg.writeSym rDef .blank .right).seq <|
         (KTMProg.scanLeft rDef (extIsSym .sep)).seq <|
         KTMProg.move rDef .left) regs (TMk 0 (b * m)) (pSep + 1)
        (by
          rcases hc : TMk 0 (b * m) (pSep + 1) with g | v
          · simp only [extIsSym_inl_decide,
            decide_eq_false_iff_not]; intro he; exact hNotM2 (by rw [hc, he])
          · rfl)).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [pSep]; omega) (by dsimp only [pSep, hi]; omega)⟩
    | succ p ih =>
      intro k hpk
      set w := k * m
      have hwLe : w ≤ b * m := Nat.mul_le_mul_right m (by omega)
      have hAtM2 : TMk (p + 1) w (pSep + 1) = .inl .uMark2 := by
        simpa using hTMk_m2 (p + 1) w (j := 0) (by omega)
      -- 4a: scanRight past `p + 1` `.uMark2`s to `pSep + 1 + (p + 1)`.
      have hs1 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark2)).Runs
          regs (TMk (p + 1) w) (pSep + 1) regs (TMk (p + 1) w) (pSep + 1 + ((p + 1 : ℕ) : ℤ))
          lo hi (p + 2) := by
        have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extNotSym .uMark2) regs (TMk (p + 1) w)
          (pSep + 1) (p + 1)
          (fun j hj => by rw [hTMk_m2 (p + 1) w hj]; simp)
          (by
            cases w with
            | zero => rw [hTMk_bl (p + 1) 0 (by omega)]; simp
            | succ w' =>
              have hu := hTMk_uW (p + 1) (w' + 1) (j := 0) (by omega)
              simp only [Nat.cast_zero, add_zero] at hu
              rw [hu]; simp)
        exact hsc.mono_band (by dsimp only [pSep]; omega) (by dsimp only [pSep, hi]; omega)
      -- 4b: move `.right` to `pSep + 1 + p`, write `.uOne .right` → `TMk p (w + 1)` at `pSep + p`.
      have hs2 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .right regs (TMk (p + 1) w)
        (pSep + 1 + ((p + 1 : ℕ) : ℤ))).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [pSep]; simp; omega) (by dsimp only [pSep, hi]; simp; omega)
      simp only [KTMShift.delta_right,
        show pSep + 1 + ((p + 1 : ℕ) : ℤ) + -1 = pSep + 1 + (p : ℤ) by omega] at hs2
      have hUpd1 : Function.update (TMk (p + 1) w) (pSep + 1 + (p : ℤ)) (.inl .uOne) =
          TMk p (w + 1) := by
        funext i
        by_cases h1 : i = pSep + 1 + (p : ℤ)
        · subst h1
          rw [Function.update_self]
          simpa using (hTMk_uW p (w + 1) (j := 0) (by omega)).symm
        · rw [Function.update_of_ne h1]
          by_cases hlt : i < wEnd + 1
          · dsimp only [TMk]; rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
          · by_cases hA : i < pSep
            · set j := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (j : ℤ) by omega,
                hTMk_uA (p + 1) w (by dsimp only [pSep] at hA; omega),
                hTMk_uA p (w + 1) (by dsimp only [pSep] at hA; omega)]
            · by_cases hS : i = pSep
              · subst hS; rw [hTMk_sep, hTMk_sep]
              · by_cases hM : i < pSep + 1 + (p : ℤ)
                · set j := (i - (pSep + 1)).toNat
                  rw [show i = pSep + 1 + (j : ℤ) by omega,
                    hTMk_m2 (p + 1) w (by omega), hTMk_m2 p (w + 1) (by omega)]
                · by_cases hW : i < pSep + 1 + ((p + 1 : ℕ) : ℤ) + (w : ℤ)
                  · set j := (i - (pSep + 1 + ((p + 1 : ℕ) : ℤ))).toNat
                    rw [show i = pSep + 1 + ((p + 1 : ℕ) : ℤ) + (j : ℤ) by omega,
                      hTMk_uW (p + 1) w (j := j) (by omega)]
                    rw [show pSep + 1 + ((p + 1 : ℕ) : ℤ) + (j : ℤ) =
                        pSep + 1 + (p : ℤ) + ((j + 1 : ℕ) : ℤ) by omega,
                      hTMk_uW p (w + 1) (j := j + 1) (by omega)]
                  · rw [hTMk_bl (p + 1) w (by omega), hTMk_bl p (w + 1) (by omega)]
      have hs3 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uOne .right regs (TMk (p + 1) w)
        (pSep + 1 + (p : ℤ))).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [pSep]; simp; omega) (by dsimp only [pSep, hi]; simp; omega)
      simp only [KTMShift.delta_right, hUpd1,
        show pSep + 1 + (p : ℤ) + -1 = pSep + (p : ℤ) by omega] at hs3
      -- 4c: scanLeft to `.workEnd` (`wEnd`).
      have hs4 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
          regs (TMk p (w + 1)) (pSep + (p : ℤ)) regs (TMk p (w + 1)) wEnd lo hi
          (a + 1 + p + 1) := by
        have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd) regs (TMk p (w + 1))
          (pSep + (p : ℤ)) (a + 1 + p)
          (fun j hj => by
            set pos := pSep + (p : ℤ) - (j : ℤ)
            by_cases hA : pos < pSep
            · set u := (pos - (wEnd + 1)).toNat
              rw [show pos = wEnd + 1 + (u : ℤ) by dsimp only [pos, pSep] at *; omega,
                hTMk_uA p (w + 1) (by dsimp only [pos, pSep] at *; omega)]
              simp
            · by_cases hS : pos = pSep
              · rw [hS, hTMk_sep]; simp
              · set u := (pos - (pSep + 1)).toNat
                rw [show pos = pSep + 1 + (u : ℤ) by omega,
                  hTMk_m2 p (w + 1) (by dsimp only [pos] at *; omega)]
                simp)
          (by rw [show pSep + (p : ℤ) - ((a + 1 + p : ℕ) : ℤ) = wEnd by dsimp only [pSep]; omega]
              dsimp only [TMk]; rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp)
        rw [show pSep + (p : ℤ) - ((a + 1 + p : ℕ) : ℤ) = wEnd by dsimp only [pSep]; omega] at hsc
        exact hsc.mono_band (by omega) (by dsimp only [pSep, hi]; omega)
      -- 4d: `appendSlotAtBlank vals.length 0` appends `m` `.uOne`s → `TMk p (w + 1 + m)`!
      set sufM : List (ExtSym σ subM ⊕ K) :=
        List.replicate a (.inl .uOne) ++ [.inl .sep] ++
        List.replicate p (.inl .uMark2) ++ List.replicate (w + 1) (.inl .uOne)
      obtain ⟨tApp, hApp⟩ := runs_appendSlotAtBlank (D := D) hT regs 0 (Nat.zero_le _) sufM
        (fun x hx => by
          simp only [sufM, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
          rcases hx with (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> simp)
      have hSufApp : sufM ++ List.replicate m (.inl .uOne) =
          List.replicate a (.inl .uOne) ++ [.inl .sep] ++
          List.replicate p (.inl .uMark2) ++ List.replicate (w + 1 + m) (.inl .uOne) := by
        simp only [sufM, List.append_assoc, List.replicate_append_replicate]
      simp only [slotVal_zero, hSufApp] at hApp
      have hs5 := hApp.mono_band (lo' := lo) (hi' := hi) (le_refl _)
        (by simp only [sufM, List.length_append, List.length_replicate, List.length_singleton,
              hi]; omega)
      -- 4e: scanRight to `.blank`, move `.right`, erase rightmost `.uOne` → `TMk p (w + m)`!
      have hs6 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank)).Runs
          regs (TMk p (w + 1 + m)) wEnd regs (TMk p (w + 1 + m))
          (pSep + 1 + (p : ℤ) + ((w + 1 + m : ℕ) : ℤ)) lo hi (a + 1 + p + (w + 1 + m) + 2) := by
        have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank) regs (TMk p (w + 1 + m)) wEnd
          (a + 1 + p + (w + 1 + m) + 1)
          (fun j hj => by
            cases j with
            | zero =>
              rw [Nat.cast_zero, add_zero]; dsimp only [TMk]
              rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp
            | succ j' =>
              set pos := wEnd + 1 + (j' : ℤ)
              rw [show wEnd + ((j' + 1 : ℕ) : ℤ) = pos by dsimp only [pos]; omega]
              by_cases hA : j' < a
              · rw [hTMk_uA p (w + 1 + m) hA]; simp
              · by_cases hS : j' = a
                · subst hS; rw [show pos = pSep from rfl, hTMk_sep]
                  simp
                · by_cases hM : j' < a + 1 + p
                  · rw [show pos =
                    pSep + 1 + ((j' - (a + 1) : ℕ) : ℤ) by dsimp only [pos, pSep]; omega,
                      hTMk_m2 p (w + 1 + m) (by omega)]
                    simp
                  · rw [show pos = pSep + 1 + (p : ℤ) + ((j' - (a + 1 + p) : ℕ) : ℤ) by
                        dsimp only [pos, pSep]; omega,
                      hTMk_uW p (w + 1 + m) (by omega)]
                    simp)
          (by
            rw [show wEnd + ((a + 1 + p + (w + 1 + m) + 1 : ℕ) : ℤ) =
                pSep + 1 + (p : ℤ) + ((w + 1 + m : ℕ) : ℤ) by dsimp only [pSep]; omega,
              hTMk_bl p (w + 1 + m) (le_refl _)]
            simp)
        rw [show wEnd + ((a + 1 + p + (w + 1 + m) + 1 : ℕ) : ℤ) =
            pSep + 1 + (p : ℤ) + ((w + 1 + m : ℕ) : ℤ) by dsimp only [pSep]; omega] at hsc
        exact hsc.mono_band (by omega) (by dsimp only [pSep, hi]; omega)
      have hs7 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .right regs (TMk p (w + 1 + m))
        (pSep + 1 + (p : ℤ) + ((w + 1 + m : ℕ) : ℤ))).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [pSep]; simp; omega) (by dsimp only [pSep, hi]; simp; omega)
      simp only [KTMShift.delta_right,
        show pSep + 1 + (p : ℤ) + ((w + 1 + m : ℕ) : ℤ) + -1 =
          pSep + 1 + (p : ℤ) + ((w + m : ℕ) : ℤ) by omega] at hs7
      have hUpd2 : Function.update (TMk p (w + 1 + m))
          (pSep + 1 + (p : ℤ) + ((w + m : ℕ) : ℤ)) (.inl .blank) = TMk p (w + m) := by
        funext i
        by_cases h1 : i = pSep + 1 + (p : ℤ) + ((w + m : ℕ) : ℤ)
        · subst h1; rw [Function.update_self, hTMk_bl p (w + m) (le_refl _)]
        · rw [Function.update_of_ne h1]
          by_cases hlt : i < wEnd + 1
          · dsimp only [TMk]; rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
          · by_cases hA : i < pSep
            · set j := (i - (wEnd + 1)).toNat
              rw [show i = wEnd + 1 + (j : ℤ) by omega,
                hTMk_uA p (w + 1 + m) (by dsimp only [pSep] at hA; omega),
                hTMk_uA p (w + m) (by dsimp only [pSep] at hA; omega)]
            · by_cases hS : i = pSep
              · subst hS; rw [hTMk_sep, hTMk_sep]
              · by_cases hM : i < pSep + 1 + (p : ℤ)
                · set j := (i - (pSep + 1)).toNat
                  rw [show i = pSep + 1 + (j : ℤ) by omega,
                    hTMk_m2 p (w + 1 + m) (by omega), hTMk_m2 p (w + m) (by omega)]
                · by_cases hW : i < pSep + 1 + (p : ℤ) + ((w + m : ℕ) : ℤ)
                  · set j := (i - (pSep + 1 + (p : ℤ))).toNat
                    rw [show i = pSep + 1 + (p : ℤ) + (j : ℤ) by omega,
                      hTMk_uW p (w + 1 + m) (by omega), hTMk_uW p (w + m) (by omega)]
                  · rw [hTMk_bl p (w + 1 + m) (by omega), hTMk_bl p (w + m) (by omega)]
      have hs8 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .blank .right regs (TMk p (w + 1 + m))
        (pSep + 1 + (p : ℤ) + ((w + m : ℕ) : ℤ))).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [pSep]; simp; omega) (by dsimp only [pSep, hi]; simp; omega)
      simp only [KTMShift.delta_right, hUpd2,
        show pSep + 1 + (p : ℤ) + ((w + m : ℕ) : ℤ) + -1 =
          pSep + (p : ℤ) + ((w + m : ℕ) : ℤ) by omega] at hs8
      -- 4f: scanLeft to `.sep` (`pSep`), move `.left` to `pSep + 1`.
      have hs9 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep)).Runs
          regs (TMk p (w + m)) (pSep + (p : ℤ) + ((w + m : ℕ) : ℤ))
          regs (TMk p (w + m)) pSep lo hi (p + (w + m) + 1) := by
        have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep) regs (TMk p (w + m))
          (pSep + (p : ℤ) + ((w + m : ℕ) : ℤ)) (p + (w + m))
          (fun j hj => by
            set u := p + (w + m) - 1 - j
            have hu : pSep + (p : ℤ) + ((w + m : ℕ) : ℤ) - (j : ℤ) = pSep + 1 + (u : ℤ) := by
              dsimp only [u]; omega
            rw [hu]
            by_cases hM : u < p
            · rw [hTMk_m2 p (w + m) hM]; simp
            · rw [show pSep + 1 + (u : ℤ) = pSep + 1 + (p : ℤ) + ((u - p : ℕ) : ℤ) by omega,
                hTMk_uW p (w + m) (by omega)]
              simp)
          (by
            rw [show pSep + (p : ℤ) + ((w + m : ℕ) : ℤ) - ((p + (w + m) : ℕ) : ℤ) = pSep by omega,
              hTMk_sep]
            simp)
        rw [show pSep + (p : ℤ) + ((w + m : ℕ) : ℤ) - ((p + (w + m) : ℕ) : ℤ) =
          pSep by omega] at hsc
        exact hsc.mono_band (by dsimp only [pSep]; omega) (by dsimp only [pSep, hi]; omega)
      have hs10 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .left regs (TMk p (w + m)) pSep).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [pSep]; simp; omega)
        (by dsimp only [pSep, hi]; simp; omega)
      simp only [KTMShift.delta_left] at hs10
      have hkm : (k + 1) * m = w + m := by dsimp only [w]; ring
      obtain ⟨tR, hR⟩ := ih (k + 1) (by omega)
      rw [hkm] at hR
      have hBody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq
        (hs8.seq (hs9.seq hs10))))))))
      exact ⟨_, (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark2) _
        (by rw [hAtM2]; simp) hBody hR).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [pSep]; simp; omega) (by dsimp only [pSep, hi]; simp; omega)⟩
  obtain ⟨tM, hM⟩ := hMulLoop b 0 (add_zero b)
  simp only [Nat.zero_mul] at hM
  -- Step 5: scanLeft from `pSep + 1` back to `.workEnd` (`wEnd`).
  have hEndSc : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
      regs (TMk 0 (b * m)) (pSep + 1) regs (TMk 0 (b * m)) wEnd lo hi (a + 3) := by
    have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd) regs (TMk 0 (b * m))
      (pSep + 1) (a + 2)
      (fun j hj => by
        cases j with
        | zero =>
          simp only [Nat.cast_zero, sub_zero]
          cases hbm : b * m with
          | zero => rw [hTMk_bl 0 0 (by omega)]; simp
          | succ w' =>
            have hu := hTMk_uW 0 (w' + 1) (j := 0) (by omega)
            simp only [Nat.cast_zero, add_zero] at hu; rw [hu]; simp
        | succ j' =>
          cases j' with
          | zero =>
            rw [show pSep + 1 - ((1 : ℕ) : ℤ) = pSep by omega, hTMk_sep]; simp
          | succ j'' =>
            rw [show pSep + 1 - ((j'' + 2 : ℕ) : ℤ) = wEnd + 1 + ((a - 1 - j'' : ℕ) : ℤ) by
                  dsimp only [pSep]; omega,
              hTMk_uA 0 (b * m) (by omega)]
            simp)
      (by rw [show pSep + 1 - ((a + 2 : ℕ) : ℤ) = wEnd by dsimp only [pSep]; omega]
          dsimp only [TMk]; rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp)
    rw [show pSep + 1 - ((a + 2 : ℕ) : ℤ) = wEnd by dsimp only [pSep]; omega] at hsc
    exact hsc.mono_band (by omega) (by dsimp only [pSep, hi]; omega)
  have hTMk0 : TMk 0 b = extPatch T (wEnd + 1)
      (List.replicate a (.inl .uOne) ++ [.inl .sep] ++ List.replicate b (.inl .uOne)) := by
    simp [TMk]
  have hTMkF : TMk 0 (b * m) = extPatch T (wEnd + 1)
      (List.replicate a (.inl .uOne) ++ [.inl .sep] ++ List.replicate (b * m) (.inl .uOne)) := by
    simp [TMk]
  have hAll := hScSep0.seq (hMv0.seq (hC.seq (hScSep1.seq (hMv1.seq (hM.seq hEndSc)))))
  rw [hTMk0, hTMkF] at hAll
  exact ⟨_, hAll⟩

/-- Remove the single `.sep` between two unary blocks right of `wEnd`:
`uOne^a ++ [.sep] ++ uOne^b ↦ uOne^(a + b)`. -/
def mergeSep : ExtProg σ subM D :=
  (KTMProg.scanRight rDef (extIsSym .sep)).seq <|
  (KTMProg.move rDef .left).seq <|
  KTMProg.iteCell rDef (extIsSym .uOne)
    ((KTMProg.move rDef .right).seq <|
     (KTMProg.writeSym rDef .uOne .left).seq <|
     (KTMProg.scanRight rDef (extIsSym .blank)).seq <|
     (KTMProg.move rDef .right).seq <|
     (KTMProg.writeSym rDef .blank .right).seq <|
     KTMProg.scanLeft rDef (extIsSym .workEnd))
    ((KTMProg.move rDef .right).seq <|
     (KTMProg.writeSym rDef .blank .right).seq <|
     KTMProg.scanLeft rDef (extIsSym .workEnd))

theorem runs_mergeSep {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (a b : ℕ) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    let suf0 : List (ExtSym σ subM ⊕ K) :=
      List.replicate a (.inl .uOne) ++ [.inl .sep] ++ List.replicate b (.inl .uOne)
    let sufF : List (ExtSym σ subM ⊕ K) := List.replicate (a + b) (.inl .uOne)
    ∃ t : ℕ, (mergeSep (σ := σ) (subM := subM) (D := D)).Runs
      regs (extPatch T (wEnd + 1) suf0) wEnd regs (extPatch T (wEnd + 1) sufF) wEnd
      wEnd (wEnd + (a : ℤ) + (b : ℤ) + 3) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set hi : ℤ := wEnd + (a : ℤ) + (b : ℤ) + 3
  set pSep : ℤ := wEnd + 1 + (a : ℤ)
  set T0 := extPatch T (wEnd + 1)
    (List.replicate a (.inl .uOne) ++ [.inl .sep] ++ List.replicate b (.inl .uOne))
  have hT0_uA : ∀ j < a, T0 (wEnd + 1 + (j : ℤ)) = .inl .uOne := fun j hj => by
    dsimp only [T0]; rw [extPatch_mem _ _ _ (by simp; omega)]
    simp only [List.append_assoc]; rw [List.getElem_append_left (by simp [hj]),
      List.getElem_replicate]
  have hT0_sep : T0 pSep = .inl .sep := by
    dsimp only [T0, pSep]
    rw [extPatch_mem _ _ _
      (by simp only [List.length_append, List.length_replicate, List.length_singleton]; omega)]
    simp only [List.append_assoc]; rw [List.getElem_append_right (by simp)]; simp
  have hT0_uB : ∀ j < b, T0 (pSep + 1 + (j : ℤ)) = .inl .uOne := fun j hj => by
    dsimp only [T0, pSep]
    rw [show wEnd + 1 + (a : ℤ) + 1 + (j : ℤ) = wEnd + 1 + ((a + 1 + j : ℕ) : ℤ) by omega,
      extPatch_mem _ _ _ (by simp; omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, show a + 1 + j - a = j + 1 by omega, List.getElem_cons_succ,
      List.getElem_replicate]
  have hT0_bl : ∀ i : ℤ, pSep + 1 + (b : ℤ) ≤ i → T0 i = .inl .blank := fun i hi' => by
    dsimp only [T0, pSep] at hi' ⊢
    rw [extPatch_ge _ _ _ (by simp; omega), hT.hgt_wEnd i (by omega)]
  have hSc : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep)).Runs
      regs T0 wEnd regs T0 pSep wEnd hi (a + 2) := by
    have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep) regs T0 wEnd (a + 1)
      (fun j hj => by
        cases j with
        | zero =>
          rw [Nat.cast_zero, add_zero]; dsimp only [T0]
          rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp
        | succ j' =>
          rw [show wEnd + ((j' + 1 : ℕ) : ℤ) = wEnd + 1 + (j' : ℤ) by omega, hT0_uA j' (by omega)]
          simp)
      (by rw [show wEnd + ((a + 1 : ℕ) : ℤ) =
        pSep by dsimp only [pSep]; omega, hT0_sep]; simp)
    rw [show wEnd + ((a + 1 : ℕ) : ℤ) = pSep by dsimp only [pSep]; omega] at hsc
    exact hsc.mono_band (le_refl _) (by dsimp only [pSep, hi]; omega)
  have hMv := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs T0 pSep).mono_band
    (lo' := wEnd) (hi' := hi) (by dsimp only [pSep]; simp; omega)
    (by dsimp only [pSep, hi]; simp; omega)
  simp only [KTMShift.delta_left] at hMv
  cases b with
  | zero =>
    have hAt : T0 (pSep + 1) = .inl .blank := hT0_bl _ (by omega)
    have h1 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .right regs T0 (pSep + 1)).mono_band
      (lo' := wEnd) (hi' := hi) (by dsimp only [pSep]; simp; omega)
      (by dsimp only [pSep, hi]; simp; omega)
    simp only [KTMShift.delta_right, show pSep + 1 + -1 = pSep by omega] at h1
    set TF := extPatch T (wEnd + 1) (List.replicate (a + 0) (.inl .uOne))
    have hUpd : Function.update T0 pSep (.inl .blank) = TF := by
      funext i; dsimp only [TF]
      by_cases h1i : i = pSep
      · subst h1i; rw [Function.update_self, extPatch_ge _ _ _ (by simp [pSep]),
          hT.hgt_wEnd _ (by dsimp only [pSep]; omega)]
      · rw [Function.update_of_ne h1i]
        by_cases hlt : i < wEnd + 1
        · dsimp only [T0]; rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
        · by_cases hA : i < pSep
          · set j := (i - (wEnd + 1)).toNat
            rw [show i = wEnd + 1 + (j : ℤ) by omega, hT0_uA j (by dsimp only [pSep] at hA; omega),
              extPatch_mem _ _ _ (by simp; dsimp only [pSep] at hA; omega), List.getElem_replicate]
          · rw [hT0_bl i (by omega), extPatch_ge _ _ _ (by simp [pSep] at *; omega),
              hT.hgt_wEnd i (by dsimp only [pSep] at *; omega)]
    have h2 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .blank .right regs T0 pSep).mono_band
      (lo' := wEnd) (hi' := hi) (by dsimp only [pSep]; simp only [KTMShift.delta_right]; omega)
      (by dsimp only [pSep, hi]; simp only [KTMShift.delta_right]; omega)
    simp only [KTMShift.delta_right, hUpd, show pSep + -1 =
      wEnd + (a : ℤ) by dsimp only [pSep]; omega] at h2
    have h3 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
        regs TF (wEnd + (a : ℤ)) regs TF wEnd wEnd hi (a + 1) := by
      have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd) regs TF (wEnd + (a : ℤ)) a
        (fun j hj => by
          rw [show wEnd + (a : ℤ) - (j : ℤ) = wEnd + 1 + ((a - 1 - j : ℕ) : ℤ) by omega]
          dsimp only [TF]; rw [extPatch_mem _ _ _ (by simp; omega), List.getElem_replicate]
          simp)
        (by rw [show wEnd + (a : ℤ) - (a : ℤ) = wEnd by omega]
            dsimp only [TF]; rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp)
      rw [show wEnd + (a : ℤ) - (a : ℤ) = wEnd by omega] at hsc
      exact hsc.mono_band (le_refl _) (by dsimp only [hi]; omega)
    exact ⟨_, hSc.seq (hMv.seq ((KTMProg.runs_iteCell_false (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) _ _
      (by rw [hAt]; simp) (h1.seq (h2.seq h3))).mono_band (lo' := wEnd) (hi' := hi)
      (by dsimp only [pSep]; simp; omega) (by dsimp only [pSep, hi]; simp; omega)))⟩
  | succ b' =>
    have hAt : T0 (pSep + 1) = .inl .uOne := by simpa using hT0_uB 0 (by omega)
    have h1 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .right regs T0 (pSep + 1)).mono_band
      (lo' := wEnd) (hi' := hi) (by dsimp only [pSep]; simp; omega)
      (by dsimp only [pSep, hi]; simp; omega)
    simp only [KTMShift.delta_right, show pSep + 1 + -1 = pSep by omega] at h1
    set T1 := extPatch T (wEnd + 1) (List.replicate (a + (b' + 1) + 1) (.inl .uOne))
    have hUpd1 : Function.update T0 pSep (.inl .uOne) = T1 := by
      funext i; dsimp only [T1]
      by_cases h1i : i = pSep
      · subst h1i
        rw [Function.update_self, show pSep = wEnd + 1 + (a : ℤ) by rfl,
          extPatch_mem _ _ _ (by simp only [List.length_replicate]; omega), List.getElem_replicate]
      · rw [Function.update_of_ne h1i]
        by_cases hlt : i < wEnd + 1
        · dsimp only [T0]; rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
        · by_cases hA : i < pSep
          · set j := (i - (wEnd + 1)).toNat
            rw [show i = wEnd + 1 + (j : ℤ) by omega, hT0_uA j (by dsimp only [pSep] at hA; omega),
              extPatch_mem _ _ _ (by simp; dsimp only [pSep] at hA; omega), List.getElem_replicate]
          · by_cases hB : i < pSep + 1 + ((b' + 1 : ℕ) : ℤ)
            · set j := (i - (pSep + 1)).toNat
              rw [show i = pSep + 1 + (j : ℤ) by omega, hT0_uB j (by omega),
                show pSep + 1 + (j : ℤ) =
                  wEnd + 1 + ((a + 1 + j : ℕ) : ℤ) by dsimp only [pSep]; omega,
                extPatch_mem _ _ _ (by simp; omega), List.getElem_replicate]
            · rw [hT0_bl i (by omega), extPatch_ge _ _ _ (by simp [pSep] at *; omega),
                hT.hgt_wEnd i (by dsimp only [pSep] at *; omega)]
    have h2 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .uOne .left regs T0 pSep).mono_band
      (lo' := wEnd) (hi' := hi) (by dsimp only [pSep]; simp; omega)
      (by dsimp only [pSep, hi]; simp; omega)
    simp only [KTMShift.delta_left, hUpd1] at h2
    have h3 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank)).Runs
        regs T1 (pSep + 1) regs T1 (pSep + 1 + ((b' + 1 : ℕ) : ℤ)) wEnd hi (b' + 2) := by
      have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank) regs T1 (pSep + 1) (b' + 1)
        (fun j hj => by
          rw [show pSep + 1 + (j : ℤ) =
            wEnd + 1 + ((a + 1 + j : ℕ) : ℤ) by dsimp only [pSep]; omega]
          dsimp only [T1]; rw [extPatch_mem _ _ _ (by simp; omega), List.getElem_replicate]
          simp)
        (by
          dsimp only [T1]
          rw [extPatch_ge _ _ _ (by simp [pSep]; omega),
            hT.hgt_wEnd _ (by dsimp only [pSep]; omega)]
          simp)
      exact hsc.mono_band (by dsimp only [pSep]; omega) (by dsimp only [pSep, hi]; omega)
    have h4 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D :=
        D)) .right regs T1 (pSep + 1 + ((b' + 1 : ℕ) : ℤ))).mono_band
      (lo' := wEnd) (hi' := hi) (by dsimp only [pSep]; simp; omega)
      (by dsimp only [pSep, hi]; simp; omega)
    simp only [KTMShift.delta_right,
      show pSep + 1 + ((b' + 1 : ℕ) : ℤ) + -1 = wEnd + 1 + ((a + (b' + 1) : ℕ) : ℤ) by
        dsimp only [pSep]; omega] at h4
    set TF := extPatch T (wEnd + 1) (List.replicate (a + (b' + 1)) (.inl .uOne))
    have hUpd2 : Function.update T1 (wEnd + 1 + ((a + (b' + 1) : ℕ) : ℤ)) (.inl .blank) = TF := by
      funext i; dsimp only [TF, T1]
      by_cases h1i : i = wEnd + 1 + ((a + (b' + 1) : ℕ) : ℤ)
      · subst h1i; rw [Function.update_self, extPatch_ge _ _ _ (by simp), hT.hgt_wEnd _ (by omega)]
      · rw [Function.update_of_ne h1i]
        by_cases hlt : i < wEnd + 1
        · rw [extPatch_lt _ _ _ hlt, extPatch_lt _ _ _ hlt]
        · by_cases hL : i < wEnd + 1 + ((a + (b' + 1) : ℕ) : ℤ)
          · set j := (i - (wEnd + 1)).toNat
            rw [show i = wEnd + 1 + (j : ℤ) by omega,
              extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega),
              List.getElem_replicate, List.getElem_replicate]
          · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega)]
    have h5 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .blank .right regs T1
      (wEnd + 1 + ((a + (b' + 1) : ℕ) : ℤ))).mono_band (lo' := wEnd) (hi' := hi)
      (by simp; omega) (by dsimp only [hi]; simp; omega)
    simp only [KTMShift.delta_right, hUpd2,
      show wEnd + 1 + ((a + (b' + 1) : ℕ) : ℤ) + -1 =
        wEnd + ((a + (b' + 1) : ℕ) : ℤ) by omega] at h5
    have h6 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
        regs TF (wEnd + ((a + (b' + 1) : ℕ) : ℤ)) regs TF wEnd wEnd hi (a + (b' + 1) + 1) := by
      have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd) regs TF
        (wEnd + ((a + (b' + 1) : ℕ) : ℤ)) (a + (b' + 1))
        (fun j hj => by
          rw [show wEnd + ((a + (b' + 1) : ℕ) : ℤ) - (j : ℤ) =
              wEnd + 1 + ((a + (b' + 1) - 1 - j : ℕ) : ℤ) by omega]
          dsimp only [TF]; rw [extPatch_mem _ _ _ (by simp; omega), List.getElem_replicate]
          simp)
        (by rw [show wEnd + ((a + (b' + 1) : ℕ) : ℤ) - ((a + (b' + 1) : ℕ) : ℤ) = wEnd by omega]
            dsimp only [TF]; rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp)
      rw [show wEnd + ((a + (b' + 1) : ℕ) : ℤ) - ((a + (b' + 1) : ℕ) : ℤ) = wEnd by omega] at hsc
      exact hsc.mono_band (le_refl _) (by dsimp only [hi]; omega)
    exact ⟨_, hSc.seq (hMv.seq ((KTMProg.runs_iteCell_true (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) _ _
      (by rw [hAt]; simp) (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6)))))).mono_band
      (lo' := wEnd) (hi' := hi) (by dsimp only [pSep]; simp; omega)
      (by dsimp only [pSep, hi]; simp; omega)))⟩

/-- Append a single symbol `s` at the first `.blank` right of `wEnd` and return to `wEnd`. -/
def appendSymAtBlank (s : ExtSym σ subM) : ExtProg σ subM D :=
  (KTMProg.scanRight rDef (extIsSym .blank)).seq <|
  (KTMProg.writeSym rDef s .right).seq <|
  KTMProg.scanLeft rDef (extIsSym .workEnd)

theorem runs_appendSymAtBlank {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (suf : List (ExtSym σ subM ⊕ K))
    (hsuf : ∀ x ∈ suf, x ≠ .inl .blank ∧ x ≠ .inl .workEnd) (s : ExtSym σ subM) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (appendSymAtBlank (σ := σ) (subM := subM) (D := D) s).Runs
      regs (extPatch T (wEnd + 1) suf) wEnd
      regs (extPatch T (wEnd + 1) (suf ++ [.inl s])) wEnd
      wEnd (wEnd + (suf.length : ℤ) + 1) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set T0 := extPatch T (wEnd + 1) suf
  set pB : ℤ := wEnd + 1 + (suf.length : ℤ)
  have h1 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank)).Runs
      regs T0 wEnd regs T0 pB wEnd pB (suf.length + 2) := by
    have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank) regs T0 wEnd (suf.length + 1)
      (fun j hj => by
        cases j with
        | zero =>
          rw [Nat.cast_zero, add_zero]; dsimp only [T0]
          rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp
        | succ j' =>
          rw [show wEnd + ((j' + 1 : ℕ) : ℤ) = wEnd + 1 + (j' : ℤ) by omega]
          dsimp only [T0]; rw [extPatch_mem _ _ _ (by omega)]
          have hnb := (hsuf _ (List.getElem_mem (n := j') (by omega))).1
          rcases hc : suf[j']'(by omega) with g | v
          · simp only [extIsSym_inl_decide,
            decide_eq_false_iff_not]; intro he; exact hnb (by rw [hc, he])
          · rfl)
      (by rw [show wEnd + ((suf.length + 1 : ℕ) : ℤ) = pB by dsimp only [pB]; omega]
          dsimp only [T0]; rw [extPatch_ge _ _ _ (by dsimp only [pB]; omega),
            hT.hgt_wEnd _ (by dsimp only [pB]; omega)]; simp)
    rw [show wEnd + ((suf.length + 1 : ℕ) : ℤ) = pB by dsimp only [pB]; omega] at hsc
    exact hsc
  set T1 := extPatch T (wEnd + 1) (suf ++ [.inl s])
  have hUpd : Function.update T0 pB (.inl s) = T1 := by
    dsimp only [T0, T1, pB]; exact extPatch_update_end T (wEnd + 1) suf (.inl s)
  have h2 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) s .right regs T0 pB).mono_band
    (lo' := wEnd) (hi' := pB) (by dsimp only [pB]; simp only [KTMShift.delta_right]; omega)
    (by dsimp only [pB]; simp only [KTMShift.delta_right]; omega)
  simp only [KTMShift.delta_right, hUpd,
    show pB + -1 = wEnd + (suf.length : ℤ) by dsimp only [pB]; omega] at h2
  have h3 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
      regs T1 (wEnd + (suf.length : ℤ)) regs T1 wEnd wEnd pB (suf.length + 1) := by
    have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd) regs T1
      (wEnd + (suf.length : ℤ)) suf.length
      (fun j hj => by
        set u := suf.length - 1 - j
        rw [show wEnd + (suf.length : ℤ) - (j : ℤ) = wEnd + 1 + (u : ℤ) by dsimp only [u]; omega]
        dsimp only [T1]
        rw [extPatch_mem _ _ _ (by simp; omega), List.getElem_append_left (by omega)]
        have hne := (hsuf _ (List.getElem_mem (n := u) (by omega))).2
        rcases hc : suf[u]'(by omega) with g | v
        · simp only [extIsSym_inl_eq_false]; intro he; exact hne (by rw [hc, he])
        · rfl)
      (by rw [show wEnd + (suf.length : ℤ) - (suf.length : ℤ) = wEnd by omega]
          dsimp only [T1]; rw [extPatch_lt _ _ _ (by omega), hT.hat_wEnd]; simp)
    rw [show wEnd + (suf.length : ℤ) - (suf.length : ℤ) = wEnd by omega] at hsc
    exact hsc.mono_band (le_refl _) (by dsimp only [pB]; omega)
  exact ⟨_, (h1.seq (h2.seq h3)).mono_band (le_refl _) (by dsimp only [pB]; omega)⟩

/-- Repeat `mulAfterSep d` `e` times. -/
def mulAfterSepPow (d : ℕ) : ℕ → ExtProg σ subM D
  | 0 => KTMProg.nop
  | e + 1 => (mulAfterSepPow d e).seq (mulAfterSep d)

/-- Add `m ^ e` to the unary scratch tally right of `wEnd` (`uOne^a ↦ uOne^(a + m ^ e)`). -/
def addPowM (d e : ℕ) : ExtProg σ subM D :=
  (appendSymAtBlank .sep).seq <|
  (appendSymAtBlank .uOne).seq <|
  (mulAfterSepPow d e).seq <|
  mergeSep

theorem runs_addPowM {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (a e : ℕ) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (addPowM (σ := σ) (subM := subM) (D := D) vals.length e).Runs
      regs (extPatch T (wEnd + 1) (List.replicate a (.inl .uOne))) wEnd
      regs (extPatch T (wEnd + 1) (List.replicate (a + m ^ e) (.inl .uOne))) wEnd
      ((xs.length : ℤ) + 1) (wEnd + (a : ℤ) + 2 * ((m ^ e : ℕ) : ℤ) + (m : ℤ) + 5) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set lo : ℤ := (xs.length : ℤ) + 1
  set hi : ℤ := wEnd + (a : ℤ) + 2 * ((m ^ e : ℕ) : ℤ) + (m : ℤ) + 5
  have hwGt := hT.wEnd_gt_inEnd
  have hm := hT.hm
  obtain ⟨t1, h1⟩ := runs_appendSymAtBlank (D := D) hT regs (List.replicate a (.inl .uOne))
    (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; simp) .sep
  have h1' := h1.mono_band (lo' := lo) (hi' := hi) (by omega)
    (by simp only [List.length_replicate, hi]; omega)
  obtain ⟨t2, h2⟩ := runs_appendSymAtBlank (D := D) hT regs
    (List.replicate a (.inl .uOne) ++ [.inl .sep])
    (fun x hx => by
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with ⟨_, rfl⟩ | rfl <;> simp) .uOne
  have h2' := h2.mono_band (lo' := lo) (hi' := hi) (by omega)
    (by simp only [List.length_append, List.length_replicate, List.length_singleton, hi]; omega)
  have hPow : ∀ k : ℕ, k ≤ e →
      ∃ t : ℕ, (mulAfterSepPow (σ := σ) (subM := subM) (D := D) vals.length k).Runs
        regs (extPatch T (wEnd + 1)
          (List.replicate a (.inl .uOne) ++ [.inl .sep] ++ List.replicate 1 (.inl .uOne))) wEnd
        regs (extPatch T (wEnd + 1)
          (List.replicate a (.inl .uOne) ++ [.inl .sep] ++ List.replicate (m ^ k)
            (.inl .uOne))) wEnd
        lo hi t := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [mulAfterSepPow, pow_zero]
      exact ⟨0, (KTMProg.runs_nop regs _ wEnd).mono_band (by omega) (by dsimp only [hi]; omega)⟩
    | succ k ih =>
      intro hke
      obtain ⟨tP, hP⟩ := ih (by omega)
      obtain ⟨tM, hM⟩ := runs_mulAfterSep (D := D) hT regs a (m ^ k)
      have hle1 : m ^ k ≤ m ^ e := Nat.pow_le_pow_right hm (by omega)
      have hle2 : m ^ k * m ≤ m ^ e := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right hm hke
      have hM' := hM.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by dsimp only [hi]; omega)
      rw [← pow_succ] at hM'
      exact ⟨_, hP.seq hM'⟩
  obtain ⟨t3, h3⟩ := hPow e (le_refl _)
  obtain ⟨t4, h4⟩ := runs_mergeSep (D := D) hT regs a (m ^ e)
  have h4' := h4.mono_band (lo' := lo) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
  exact ⟨_, h1'.seq (h2'.seq (h3.seq h4'))⟩

/-- Add `2 * m ^ max (τ.arity R) 1` for each `R` in a list `rs : List (Fin τ.numRels)`. -/
def addRelSizes (τ : RelVocab) (d : ℕ) : List (Fin τ.numRels) → ExtProg σ subM D
  | [] => KTMProg.nop
  | R :: rs =>
    (addPowM d (max (τ.arity R) 1)).seq <|
    (addPowM d (max (τ.arity R) 1)).seq <|
    addRelSizes τ d rs

private theorem runs_addRelSizes {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (τ : RelVocab) (rs : List (Fin τ.numRels)) (a : ℕ) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    let S := (rs.map fun R => m ^ max (τ.arity R) 1 * 2).sum
    ∃ t : ℕ, (addRelSizes (σ := σ) (subM := subM) (D := D) τ vals.length rs).Runs
      regs (extPatch T (wEnd + 1) (List.replicate a (.inl .uOne))) wEnd
      regs (extPatch T (wEnd + 1) (List.replicate (a + S) (.inl .uOne))) wEnd
      ((xs.length : ℤ) + 1) (wEnd + (a : ℤ) + 2 * (S : ℤ) + (m : ℤ) + 5) t := by
  induction rs generalizing a with
  | nil =>
    dsimp only [addRelSizes, List.map_nil, List.sum_nil, add_zero]
    have hwGt := hT.wEnd_gt_inEnd
    exact ⟨0, (KTMProg.runs_nop regs _ _).mono_band (by omega) (by omega)⟩
  | cons R tl ih =>
    dsimp only [addRelSizes, List.map_cons, List.sum_cons]
    set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    set e := max (τ.arity R) 1
    set p := m ^ e
    set S' := (tl.map fun R => m ^ max (τ.arity R) 1 * 2).sum
    set hi : ℤ := wEnd + (a : ℤ) + 2 * ((p * 2 + S' : ℕ) : ℤ) + (m : ℤ) + 5
    obtain ⟨t1, h1⟩ := runs_addPowM (D := D) hT regs a e
    have h1' := h1.mono_band (lo' := (xs.length : ℤ) + 1) (hi' := hi) (le_refl _)
      (by dsimp only [hi, p]; omega)
    obtain ⟨t2, h2⟩ := runs_addPowM (D := D) hT regs (a + p) e
    have h2' := h2.mono_band (lo' := (xs.length : ℤ) + 1) (hi' := hi) (le_refl _)
      (by dsimp only [hi, p]; omega)
    obtain ⟨t3, h3⟩ := ih (a + p + p)
    have h3' := h3.mono_band (lo' := (xs.length : ℤ) + 1) (hi' := hi) (le_refl _)
      (by dsimp only [hi, p, S']; omega)
    have hEq : a + p + p + S' = a + (p * 2 + S') := by omega
    rw [hEq] at h3'
    exact ⟨_, h1'.seq (h2'.seq h3')⟩

/-- Compute `encLength τ m` in unary right of `wEnd`. -/
def computeEncLengthProg (τ : RelVocab) (d : ℕ) : ExtProg σ subM D :=
  addRelSizes τ d (List.finRange τ.numRels)

theorem runs_computeEncLengthProg {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (τ : RelVocab) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (computeEncLengthProg (σ := σ) (subM := subM) (D := D) τ vals.length).Runs
      regs T wEnd regs (extPatch T (wEnd + 1) (List.replicate (encLength τ m) (.inl .uOne))) wEnd
      ((xs.length : ℤ) + 1) (wEnd + 2 * (encLength τ m : ℤ) + (m : ℤ) + 5) t := by
  dsimp only [computeEncLengthProg]
  obtain ⟨t, h⟩ := runs_addRelSizes (D := D) hT regs τ (List.finRange τ.numRels) 0
  have hSum : ((List.finRange τ.numRels).map fun R => m ^ max (τ.arity R) 1 * 2).sum =
      encLength τ m := by
    rw [encLength_eq_sum, ← Fin.sum_univ_def]
  simp only [List.replicate_zero, extPatch_nil, zero_add, Nat.cast_zero, add_zero, hSum] at h
  exact ⟨t, h⟩

/-- Horner accumulation of tuple slots `argSlots : List ℕ` after `.sep`:
`uOne^base ++ [.sep] ++ uOne^acc ↦ uOne^base ++ [.sep] ++ uOne^(acc * m^k + ...)`. -/
def hornerSlotsAfterSep (d : ℕ) : List ℕ → ExtProg σ subM D
  | [] => KTMProg.nop
  | k :: ks =>
    (mulAfterSep d).seq <|
    (appendSlotAtBlank d k).seq <|
    hornerSlotsAfterSep d ks

/-- Compute `literalIndex τ m ⟨R, pos, args⟩` in unary right of `wEnd`. -/
def computeLiteralIndexProg (τ : RelVocab) (d : ℕ) (R : Fin τ.numRels) (pos : Bool)
    (argSlots : Fin (τ.arity R) → ℕ) : ExtProg σ subM D :=
  let prevRels := (List.finRange τ.numRels).filter (· < R)
  let baseProg :=
    (addRelSizes τ d prevRels).seq <|
      if pos then KTMProg.nop else addPowM d (max (τ.arity R) 1)
  if τ.arity R = 0 then
    baseProg
  else
    baseProg.seq <|
    (appendSymAtBlank .sep).seq <|
    (hornerSlotsAfterSep d (List.ofFn argSlots)).seq <|
    mergeSep

private theorem relOffset_eq_filter_sum (τ : RelVocab) (m : ℕ) (R : Fin τ.numRels) :
    (((List.finRange τ.numRels).filter (· < R)).map fun S => m ^ max (τ.arity S) 1 * 2).sum =
      relOffset τ m R := by
  rw [relOffset_eq_sum]
  have h1 : ∀ (l : List (Fin τ.numRels)),
      ((l.filter (· < R)).map fun S => m ^ max (τ.arity S) 1 * 2).sum =
      (l.map fun S => if S < R then m ^ max (τ.arity S) 1 * 2 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h : x < R
      · simp [h, ih]
      · simp [h, ih]
  rw [h1, ← Fin.sum_univ_def]

private theorem horner_eq_finPowEquiv_symm (m : ℕ) :
    ∀ (k : ℕ) (a : Fin k → Fin m),
      (List.ofFn fun i : Fin k => (a i).val).foldl (fun acc v => acc * m + v) 0 =
        ((finPowEquiv m k).symm a).val := by
  intro k
  induction k with
  | zero =>
    intro a
    simp only [List.ofFn_zero, List.foldl_nil]
    have hlt : ((finPowEquiv m 0).symm a).val < 1 :=
      lt_of_lt_of_eq ((finPowEquiv m 0).symm a).isLt (pow_zero m)
    omega
  | succ k ih =>
    intro a
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [finPowEquiv_symm_succ_val]
    have hinit : (fun i : Fin k => (a i.castSucc).val) = fun i : Fin k => (Fin.init a i).val := rfl
    rw [hinit, ih (Fin.init a)]

theorem runs_computeLiteralIndexProg {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (τ : RelVocab) (R : Fin τ.numRels) (pos : Bool)
    (argSlots : Fin (τ.arity R) → ℕ)
    (hSlotsLe : ∀ i, argSlots i ≤ vals.length)
    (hSlotsLtM : ∀ i, slotVal m vals (argSlots i) < m) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    let args : Fin (τ.arity R) → Fin m := fun i => ⟨slotVal m vals (argSlots i), hSlotsLtM i⟩
    let idx := literalIndex τ m ⟨R, pos, args⟩
    ∃ t : ℕ, (computeLiteralIndexProg (σ := σ) (subM := subM) (D := D) τ vals.length R pos
        argSlots).Runs
      regs T wEnd regs (extPatch T (wEnd + 1) (List.replicate idx (.inl .uOne))) wEnd
      ((xs.length : ℤ) + 1) (wEnd + 4 * (encLength τ m : ℤ) + (m : ℤ) + 8) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set args : Fin (τ.arity R) → Fin m := fun i => ⟨slotVal m vals (argSlots i), hSlotsLtM i⟩
  set idx := literalIndex τ m ⟨R, pos, args⟩
  set lo : ℤ := (xs.length : ℤ) + 1
  set hi : ℤ := wEnd + 4 * (encLength τ m : ℤ) + (m : ℤ) + 8
  have hwGt := hT.wEnd_gt_inEnd
  have hm := hT.hm
  have hRelLe : relOffset τ m R + m ^ max (τ.arity R) 1 * 2 ≤ encLength τ m := by
    rw [relOffset_eq_sum, encLength_eq_sum]
    have hsplit : (∑ S : Fin τ.numRels, if S < R then m ^ max (τ.arity S) 1 * 2 else 0) +
        m ^ max (τ.arity R) 1 * 2 =
        ∑ S : Fin τ.numRels, if S ≤ R then m ^ max (τ.arity S) 1 * 2 else 0 := by
      have hR : m ^ max (τ.arity R) 1 * 2 =
          ∑ S : Fin τ.numRels, if S = R then m ^ max (τ.arity S) 1 * 2 else 0 := by simp
      rw [hR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h1 : S < R
      · simp [h1, le_of_lt h1, ne_of_lt h1]
      · by_cases h2 : S = R
        · subst h2; simp
        · have h3 : ¬ S ≤ R := fun h => h1 (lt_of_le_of_ne h h2)
          simp [h1, h2, h3]
    rw [hsplit]
    exact Finset.sum_le_sum fun S _ => by split_ifs <;> omega
  set base := relOffset τ m R + (if pos then 0 else m ^ max (τ.arity R) 1)
  have hbaseLe : base ≤ encLength τ m := by dsimp only [base]; split_ifs <;> omega
  -- Step 1: run `baseProg` producing `uOne^base`.
  obtain ⟨tPrev, hPrev⟩ := runs_addRelSizes (D := D) hT regs τ
    ((List.finRange τ.numRels).filter (· < R)) 0
  rw [relOffset_eq_filter_sum] at hPrev
  simp only [List.replicate_zero, extPatch_nil, zero_add, Nat.cast_zero, add_zero] at hPrev
  have hPrev' := hPrev.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by dsimp only [hi]; omega)
  have hBaseRun : ∃ t : ℕ, ((addRelSizes (σ := σ) (subM := subM) (D := D) τ vals.length
      ((List.finRange τ.numRels).filter (· < R))).seq
      (if pos then KTMProg.nop else addPowM vals.length (max (τ.arity R) 1))).Runs
      regs T wEnd regs (extPatch T (wEnd + 1) (List.replicate base (.inl .uOne))) wEnd
      lo hi t := by
    cases pos with
    | true =>
      have hNop := (KTMProg.runs_nop (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
        (R := ExtReg σ subM D) regs
        (extPatch T (wEnd + 1) (List.replicate (relOffset τ m R) (.inl .uOne))) wEnd).mono_band
        (lo' := lo) (hi' := hi) (by omega) (by dsimp only [hi]; omega)
      simpa [base] using ⟨_, hPrev'.seq hNop⟩
    | false =>
      obtain ⟨tP, hP⟩ := runs_addPowM (D := D) hT regs (relOffset τ m R) (max (τ.arity R) 1)
      have hP' := hP.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by dsimp only [hi]; omega)
      simpa [base] using ⟨_, hPrev'.seq hP'⟩
  obtain ⟨tB, hB⟩ := hBaseRun
  unfold computeLiteralIndexProg
  by_cases h0 : τ.arity R = 0
  · simp only [h0, ↓reduceIte]
    have hidxEq : idx = base := by
      dsimp only [idx, base]
      rw [literalIndex_eq_of_zero τ m _ h0, h0]
      simp
    rw [← hidxEq, h0] at hB
    exact ⟨tB, hB⟩
  · simp only [h0, ↓reduceIte]
    have hmax : max (τ.arity R) 1 = τ.arity R := max_eq_left (by omega)
    have hidxEq : idx = base + ((finPowEquiv m (τ.arity R)).symm args).val := by
      dsimp only [idx, base]
      rw [literalIndex_eq_of_ne_zero τ m _ h0, hmax]
    have htupLt : ((finPowEquiv m (τ.arity R)).symm args).val < m ^ τ.arity R :=
      ((finPowEquiv m (τ.arity R)).symm args).isLt
    -- Append `.sep`.
    obtain ⟨tSep, hSep⟩ := runs_appendSymAtBlank (D := D) hT regs
      (List.replicate base (.inl .uOne))
      (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; simp) .sep
    have hSep' := hSep.mono_band (lo' := lo) (hi' := hi) (by omega) (by simp [hi]; omega)
    -- Run Horner accumulation over `List.ofFn argSlots`.
    have hHorn : ∀ (ks : List ℕ) (acc : ℕ),
        (∀ k ∈ ks, k ≤ vals.length) →
        (∀ k ∈ ks, slotVal m vals k < m) →
        acc * m ^ ks.length < m ^ τ.arity R →
        (ks.foldl (fun c k => c * m + slotVal m vals k) acc) < m ^ τ.arity R →
        ∃ t : ℕ, (hornerSlotsAfterSep (σ := σ) (subM := subM) (D := D) vals.length ks).Runs
          regs (extPatch T (wEnd + 1)
            (List.replicate base (.inl .uOne) ++ [.inl .sep] ++
              List.replicate acc (.inl .uOne))) wEnd
          regs (extPatch T (wEnd + 1)
            (List.replicate base (.inl .uOne) ++ [.inl .sep] ++
              List.replicate (ks.foldl (fun c k => c * m +
                slotVal m vals k) acc) (.inl .uOne))) wEnd
          lo hi t := by
      intro ks
      induction ks with
      | nil =>
        intro acc _ _ _ _
        simp only [hornerSlotsAfterSep, List.foldl_nil]
        exact ⟨0, (KTMProg.runs_nop regs _ wEnd).mono_band (by omega) (by dsimp only [hi]; omega)⟩
      | cons k tl ih =>
        intro acc hksLe hksLt hAccB hFinB
        have hkLe : k ≤ vals.length := hksLe k List.mem_cons_self
        have hkLt : slotVal m vals k < m := hksLt k List.mem_cons_self
        have hpow1 : 1 ≤ m ^ tl.length := Nat.one_le_pow _ _ hm
        have hAccM : acc * m < m ^ τ.arity R := by
          have : acc * m ≤ acc * (m * m ^ tl.length) := by
            rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hpow1
          simp only [List.length_cons, pow_succ'] at hAccB
          omega
        have hAccLe : acc ≤ acc * m := Nat.le_mul_of_pos_right acc hm
        have hNextB : (acc * m + slotVal m vals k) * m ^ tl.length < m ^ τ.arity R := by
          have h1 : (acc * m + slotVal m vals k) * m ^ tl.length < (acc +
            1) * m * m ^ tl.length := by
            have hlt1 : acc * m + slotVal m vals k < (acc + 1) * m := by nlinarith
            exact Nat.mul_lt_mul_of_pos_right hlt1 hpow1
          have h2 : acc * m ^ (tl.length + 1) + m ^ (tl.length + 1) =
              (acc + 1) * m * m ^ tl.length := by rw [pow_succ']; ring
          have hmulDiv : (acc * m + slotVal m vals k) * m ^ tl.length ≤
              tl.foldl (fun c j => c * m + slotVal m vals j) (acc * m + slotVal m vals k) := by
            have hgen : ∀ (l : List ℕ) (x : ℕ),
                x * m ^ l.length ≤ l.foldl (fun c j => c * m + slotVal m vals j) x := by
              intro l
              induction l with
              | nil => intro x; simp
              | cons j u ihu =>
                intro x
                simp only [List.foldl_cons, List.length_cons, pow_succ']
                have hle : x * (m * m ^ u.length) ≤ (x * m + slotVal m vals j) * m ^ u.length := by
                  rw [← mul_assoc]
                  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
                exact hle.trans (ihu _)
            exact hgen tl _
          simp only [List.foldl_cons] at hFinB
          omega
        obtain ⟨tM, hM⟩ := runs_mulAfterSep (D := D) hT regs base acc
        have hM' := hM.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by
          have : m ^ τ.arity R ≤ encLength τ m := by rw [← hmax]; omega
          dsimp only [hi]; omega)
        set sufA : List (ExtSym σ subM ⊕ K) :=
          List.replicate base (.inl .uOne) ++ [.inl .sep] ++ List.replicate (acc * m) (.inl .uOne)
        obtain ⟨tA, hA⟩ := runs_appendSlotAtBlank (D := D) hT regs k hkLe sufA
          (fun x hx => by
            simp only [sufA, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
            rcases hx with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) <;> simp)
        have hSufEq : sufA ++ List.replicate (slotVal m vals k) (.inl .uOne) =
            List.replicate base (.inl .uOne) ++ [.inl .sep] ++
              List.replicate (acc * m + slotVal m vals k) (.inl .uOne) := by
          simp only [sufA, List.append_assoc, List.replicate_append_replicate]
        rw [hSufEq] at hA
        have hA' := hA.mono_band (lo' := lo) (hi' := hi) (le_refl _) (by
          have : m ^ τ.arity R ≤ encLength τ m := by rw [← hmax]; omega
          simp only [sufA, List.length_append, List.length_replicate, List.length_singleton, hi]
          omega)
        obtain ⟨tTl, hTl⟩ := ih (acc * m + slotVal m vals k)
          (fun j hj => hksLe j (List.mem_cons_of_mem k hj))
          (fun j hj => hksLt j (List.mem_cons_of_mem k hj)) hNextB (by simpa using hFinB)
        exact ⟨_, hM'.seq (hA'.seq hTl)⟩
    have hFoldEq : (List.ofFn argSlots).foldl (fun c k => c * m + slotVal m vals k) 0 =
        ((finPowEquiv m (τ.arity R)).symm args).val := by
      have hmap : (List.ofFn fun i : Fin (τ.arity R) => (args i).val) =
          (List.ofFn argSlots).map (slotVal m vals) := by
        simp [List.ofFn_eq_map, args, Function.comp_def]
      rw [← horner_eq_finPowEquiv_symm m (τ.arity R) args, hmap, List.foldl_map]
    obtain ⟨tH, hH⟩ := hHorn (List.ofFn argSlots) 0
      (fun k hk => by rw [List.mem_ofFn] at hk; rcases hk with ⟨i, rfl⟩; exact hSlotsLe i)
      (fun k hk => by rw [List.mem_ofFn] at hk; rcases hk with ⟨i, rfl⟩; exact hSlotsLtM i)
      (by simp [Nat.pow_pos hm])
      (by rw [hFoldEq]; exact htupLt)
    rw [hFoldEq] at hH
    simp only [List.replicate_zero, List.append_nil] at hH
    -- Merge `.sep`.
    obtain ⟨tMg, hMg⟩ := runs_mergeSep (D := D) hT regs base
      ((finPowEquiv m (τ.arity R)).symm args).val
    have hMg' := hMg.mono_band (lo' := lo) (hi' := hi) (by omega) (by
      have : m ^ τ.arity R ≤ encLength τ m := by rw [← hmax]; omega
      dsimp only [hi]; omega)
    rw [← hidxEq] at hMg'
    exact ⟨_, hB.seq (hSep'.seq (hH.seq hMg'))⟩

end ScratchArith

end Papers.arxiv_2502_12939
