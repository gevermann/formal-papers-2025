module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.BigNTMSim
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs

/-!
# Odometer, Folded Simulation Step, and Round Reset Proofs for `simBigNTM`

This module proves the deterministic Phase 2 odometer and append segments (`p2_odo_inc_full`,
`p2_odo_overflow`, `p2_append_bit`, `p2_finish_det`), the Phase 3 folded `MultiTapeTM` step and
full-run simulation (`sim_full_run`), and the Phase 4 `TFNP₁` round reset (`phase4_next_round`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing Turing.MultiTapeTM

section SimStep

/-! ### Phase-2 Odometer, Witness-Guessing, and Finish Segments -/

private theorem p2_odo_digit_inc {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x w : List Bool) (odo : Fin d → ℕ) (j : Fin d) (b : Bool)
    (hjlt : odo j < x.length + 1) :
    let B := simBigNTM hd tm loopMode
    BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, 0, .p2OdoFind j b⟩
      ⟨p2Tape x w (Function.update odo j (odo j + 1)), 0, .p2SeekAppend b⟩
      (2 * x.length + 5) [] 0 := by
  intro B
  have hfind : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, 0, .p2OdoFind j b⟩
      ⟨p2Tape x w odo, odo j, .p2OdoFind j b⟩ (odo j) [] 0 := by
    simpa using bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨p2Tape x w odo, t, .p2OdoFind j b⟩) (odo j) 1
      fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p2OdoFind j b) (a' := p2Tape x w odo t)
          (mv := .right)
        · apply simBigNTM_trans_singleton; simp [show t ≠ odo j by omega]
        · exact bigCfg_eq fun_update_self_sym rfl rfl
        · rfl
        · rfl
  let tpClr : ℕ → SimCell k d := fun i =>
    if i = odo j then
      { p2Tape (k := k) x w odo (odo j) with
        odo := Function.update (p2Tape (k := k) x w odo (odo j)).odo j false }
    else p2Tape x w odo i
  have hclr : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, odo j, .p2OdoFind j b⟩
      ⟨tpClr, odo j + 1, .p2OdoSet j b⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p2OdoSet j b)
      (a' :=
        { p2Tape (k := k) x w odo (odo j) with
          odo := Function.update (p2Tape (k := k) x w odo (odo j)).odo j false })
      (mv := .right)
    · apply simBigNTM_trans_singleton; simp [show odo j ≠ x.length + 1 by omega]
    · exact bigCfg_eq rfl rfl rfl
    · rfl
    · rfl
  have hset : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpClr, odo j + 1, .p2OdoSet j b⟩
      ⟨p2Tape x w (Function.update odo j (odo j + 1)), odo j, .p2OdoDoneRew b⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p2OdoDoneRew b)
      (a' := { tpClr (odo j + 1) with odo := Function.update (tpClr (odo j + 1)).odo j true })
      (mv := .left)
    · rfl
    · refine bigCfg_eq ?_ (by simp) rfl
      funext i
      by_cases hi1 : i = odo j + 1
      · subst hi1
        apply SimCell.ext; all_goals try (simp [tpClr]; done)
        funext j'; by_cases hjj : j' = j <;> simp [tpClr, hjj]
      · by_cases hi0 : i = odo j
        · subst hi0
          apply SimCell.ext; all_goals try (simp [tpClr]; done)
          funext j'; by_cases hjj : j' = j
          · subst hjj; simp [tpClr]
          · simp [tpClr, hjj]
        · apply SimCell.ext; all_goals try (simp [hi1, hi0, tpClr]; done)
          funext j'; by_cases hjj : j' = j <;> simp [tpClr, hjj, hi1, hi0]
    · rfl
    · rfl
  have hrew : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w (Function.update odo j (odo j + 1)), odo j, .p2OdoDoneRew b⟩
      ⟨p2Tape x w (Function.update odo j (odo j + 1)), 0, .p2OdoDoneRew b⟩ (odo j) [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨p2Tape x w (Function.update odo j (odo j + 1)), odo j - t, .p2OdoDoneRew b⟩)
      (odo j) 1 fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p2OdoDoneRew b)
          (a' := p2Tape x w (Function.update odo j (odo j + 1)) (odo j - t)) (mv := .left)
        · apply simBigNTM_trans_singleton; simp [show odo j - t ≠ 0 by omega]
        · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
        · rfl
        · rfl
    simpa using h
  have hdone : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w (Function.update odo j (odo j + 1)), 0, .p2OdoDoneRew b⟩
      ⟨p2Tape x w (Function.update odo j (odo j + 1)), 0, .p2SeekAppend b⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p2SeekAppend b)
      (a' := p2Tape x w (Function.update odo j (odo j + 1)) 0) (mv := .stay)
    · apply simBigNTM_trans_singleton; simp
    · exact bigCfg_eq fun_update_self_sym rfl rfl
    · rfl
    · rfl
  exact bigDetSeg_mono (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans
    hfind hclr) hset) hrew) hdone) (by omega)

private theorem p2_odo_digit_carry {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x w : List Bool) (odo : Fin d → ℕ) (j : Fin d) (b : Bool)
    (hjeq : odo j = x.length + 1) :
    let B := simBigNTM hd tm loopMode
    let nextCfg : BigCfg B :=
      if h : j.val + 1 < d then ⟨p2Tape x w (Function.update odo j 0), 0, .p2OdoFind ⟨j.val +
        1, h⟩ b⟩
      else ⟨p2Tape x w (Function.update odo j 0), 1, .p2FinishSeek⟩
    BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, 0, .p2OdoFind j b⟩ nextCfg (2 * x.length + 5) [] 0 := by
  intro B nextCfg
  have hfind : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, 0, .p2OdoFind j b⟩
      ⟨p2Tape x w odo, x.length + 1, .p2OdoFind j b⟩ (x.length + 1) [] 0 := by
    simpa using bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨p2Tape x w odo, t, .p2OdoFind j b⟩)
      (x.length + 1) 1 fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p2OdoFind j b) (a' := p2Tape x w odo t)
          (mv := .right)
        · apply simBigNTM_trans_singleton; simp [hjeq, show t ≠ x.length + 1 by omega]
        · exact bigCfg_eq fun_update_self_sym rfl rfl
        · rfl
        · rfl
  let tpClr : ℕ → SimCell k d := fun i =>
    if i = x.length + 1 then
      { p2Tape (k := k) x w odo (x.length + 1) with
        odo := Function.update (p2Tape (k := k) x w odo (x.length + 1)).odo j false }
    else p2Tape x w odo i
  have hclr : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, x.length + 1, .p2OdoFind j b⟩
      ⟨tpClr, x.length, .p2OdoCarryRew j b⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p2OdoCarryRew j b)
      (a' :=
        { p2Tape (k := k) x w odo (x.length + 1) with
          odo := Function.update (p2Tape (k := k) x w odo (x.length + 1)).odo j false })
      (mv := .left)
    · apply simBigNTM_trans_singleton; simp [hjeq]
    · exact bigCfg_eq rfl (by simp) rfl
    · rfl
    · rfl
  have hrew : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpClr, x.length, .p2OdoCarryRew j b⟩ ⟨tpClr, 0, .p2OdoCarryRew j b⟩ x.length [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨tpClr, x.length - t, .p2OdoCarryRew j b⟩) x.length 1 fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p2OdoCarryRew j b)
          (a' := tpClr (x.length - t)) (mv := .left)
        · apply simBigNTM_trans_singleton
          simp [tpClr, show x.length - t ≠ x.length + 1 by omega, show x.length - t ≠ 0 by omega]
        · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
        · rfl
        · rfl
    simpa using h
  have htpEq : (fun i => if i = 0 then { tpClr 0 with odo := Function.update (tpClr 0).odo j true }
      else tpClr i) = p2Tape x w (Function.update odo j 0) := by
    funext i
    by_cases h0 : i = 0
    · subst h0
      apply SimCell.ext; all_goals try (simp [tpClr]; done)
      funext j'; by_cases hjj : j' = j <;> simp [tpClr, hjj]
    · by_cases h1 : i = x.length + 1
      · subst h1
        apply SimCell.ext; all_goals try (simp [tpClr]; done)
        funext j'; by_cases hjj : j' = j
        · subst hjj; simp [tpClr]
        · simp [tpClr, hjj]
      · apply SimCell.ext; all_goals try (simp [h0, h1, tpClr]; done)
        funext j'; by_cases hjj : j' = j
        · subst hjj; simp [tpClr, h0, hjeq, h1]
        · simp [tpClr, h0, h1, hjj]
  have hdone : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpClr, 0, .p2OdoCarryRew j b⟩ nextCfg 1 [] 0 := by
    by_cases hlt : j.val + 1 < d
    · apply bigDetSeg_step_plain B _ _ (q' := .p2OdoFind ⟨j.val + 1, hlt⟩ b)
        (a' := { tpClr 0 with odo := Function.update (tpClr 0).odo j true }) (mv := .stay)
      · apply simBigNTM_trans_singleton; simp [tpClr, hlt]
      · simp only [nextCfg, hlt, ↓reduceDIte]
        exact bigCfg_eq htpEq rfl rfl
      · rfl
      · rfl
    · apply bigDetSeg_step_plain B _ _ (q' := .p2FinishSeek)
        (a' := { tpClr 0 with odo := Function.update (tpClr 0).odo j true }) (mv := .right)
      · apply simBigNTM_trans_singleton; simp [tpClr, hlt]
      · simp only [nextCfg, hlt, ↓reduceDIte]
        exact bigCfg_eq htpEq rfl rfl
      · rfl
      · rfl
  exact bigDetSeg_mono (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans hfind hclr) hrew) hdone)
    (by omega)

/-- Full `d`-digit base-`(|x|+2)` odometer increment below `(x.length + 2)^d`. -/
theorem p2_odo_inc_full {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x w : List Bool) (m : ℕ) (hm : m + 1 < (x.length + 2) ^ d) (b : Bool) :
    let B := simBigNTM hd tm loopMode
    let odoM : Fin d → ℕ := fun j => odoDigit (x.length + 2) m j.val
    let odoM1 : Fin d → ℕ := fun j => odoDigit (x.length + 2) (m + 1) j.val
    BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odoM, 0, .p2OdoFind ⟨0, hd⟩ b⟩
      ⟨p2Tape x w odoM1, 0, .p2SeekAppend b⟩ (d * (2 * x.length + 5)) [] 0 := by
  intro B odoM odoM1
  obtain ⟨j0, hj0, hlow, hlt⟩ := exists_lt_of_add_one_lt_pow (by omega) hm
  let odoStep (t : ℕ) : Fin d → ℕ := fun j => if j.val < t then 0 else odoM j
  have hcarry : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w (odoStep 0), 0, .p2OdoFind ⟨0, hd⟩ b⟩
      ⟨p2Tape x w (odoStep j0), 0, .p2OdoFind ⟨j0, hj0⟩ b⟩
      (j0 * (2 * x.length + 5)) [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => if ht : t < d then ⟨p2Tape x w (odoStep t), 0, .p2OdoFind ⟨t, ht⟩ b⟩
        else ⟨p2Tape x w (odoStep t), 0, .p2FinishSeek⟩) j0 (2 * x.length + 5) fun t ht => by
          have ht1 : t < d := by omega
          have ht2 : t + 1 < d := by omega
          simp only [ht1, ht2, ↓reduceDIte]
          have hjeq : odoStep t ⟨t, ht1⟩ = x.length + 1 := by
            simp only [odoStep, lt_irrefl, ↓reduceIte, odoM]
            have := hlow t ht; omega
          have hstep := p2_odo_digit_carry hd tm loopMode x w (odoStep t) ⟨t, ht1⟩ b hjeq
          simp only [ht2, ↓reduceDIte] at hstep
          have hupd : Function.update (odoStep t) ⟨t, ht1⟩ 0 = odoStep (t + 1) := by
            funext j; by_cases hjt : j.val = t
            · have : j = ⟨t, ht1⟩ := Fin.ext hjt; subst this; simp [odoStep]
            · have hne : j ≠ ⟨t, ht1⟩ := fun h => hjt (congrArg Fin.val h)
              simp [Function.update_of_ne hne, odoStep, show (j.val < t) ↔ (j.val ≤ t) by omega]
          rwa [hupd] at hstep
    simpa [hd, hj0] using h
  have h0eq : odoStep 0 = odoM := by funext j; simp [odoStep]
  have hinc : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w (odoStep j0), 0, .p2OdoFind ⟨j0, hj0⟩ b⟩
      ⟨p2Tape x w odoM1, 0, .p2SeekAppend b⟩ (2 * x.length + 5) [] 0 := by
    have hjlt : odoStep j0 ⟨j0, hj0⟩ < x.length + 1 := by
      simp only [odoStep, lt_irrefl, ↓reduceIte, odoM]; omega
    have hstep := p2_odo_digit_inc hd tm loopMode x w (odoStep j0) ⟨j0, hj0⟩ b hjlt
    have hupd : Function.update (odoStep j0) ⟨j0, hj0⟩ (odoStep j0 ⟨j0, hj0⟩ + 1) = odoM1 := by
      funext j
      have hd1 := odoDigit_add_one (base := x.length + 2) (m := m) (j0 :=
        j0) (by omega) hlow hlt j.val
      change _ = odoDigit (x.length + 2) (m + 1) j.val
      rw [hd1]
      by_cases hje : j.val = j0
      · have : j = ⟨j0, hj0⟩ := Fin.ext hje; subst this; simp [odoStep, odoM]
      · simp [Function.update_of_ne (show j ≠ ⟨j0, hj0⟩ from fun h => hje (congrArg Fin.val h)),
          odoStep, odoM, hje]
    rwa [hupd] at hstep
  rw [h0eq] at hcarry
  refine bigDetSeg_mono (bigDetSeg_trans hcarry hinc) ?_
  have : j0 + 1 ≤ d := by omega
  nlinarith

/-- Full `d`-digit odometer overflow at `(x.length + 2)^d - 1` exits to `.p2FinishSeek`. -/
theorem p2_odo_overflow {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x w : List Bool) (m : ℕ) (hm : m + 1 = (x.length + 2) ^ d) (b : Bool) :
    let B := simBigNTM hd tm loopMode
    let odoM : Fin d → ℕ := fun j => odoDigit (x.length + 2) m j.val
    BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odoM, 0, .p2OdoFind ⟨0, hd⟩ b⟩
      ⟨p2Tape x w (fun _ => 0), 1, .p2FinishSeek⟩ (d * (2 * x.length + 5)) [] 0 := by
  intro B odoM
  let odoStep (t : ℕ) : Fin d → ℕ := fun j => if j.val < t then 0 else odoM j
  have hcarry : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w (odoStep 0), 0, .p2OdoFind ⟨0, hd⟩ b⟩
      ⟨p2Tape x w (odoStep d), 1, .p2FinishSeek⟩ (d * (2 * x.length + 5)) [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => if ht : t < d then ⟨p2Tape x w (odoStep t), 0, .p2OdoFind ⟨t, ht⟩ b⟩
        else ⟨p2Tape x w (odoStep t), 1, .p2FinishSeek⟩) d (2 * x.length + 5) fun t ht => by
          have hjeq : odoStep t ⟨t, ht⟩ = x.length + 1 := by
            simp only [odoStep, lt_irrefl, ↓reduceIte, odoM]
            have := odoDigit_all_max_of_add_one_eq_pow (by omega) hm t ht; omega
          have hstep := p2_odo_digit_carry hd tm loopMode x w (odoStep t) ⟨t, ht⟩ b hjeq
          have hupd : Function.update (odoStep t) ⟨t, ht⟩ 0 = odoStep (t + 1) := by
            funext j; by_cases hjt : j.val = t
            · have : j = ⟨t, ht⟩ := Fin.ext hjt; subst this; simp [odoStep]
            · simp [Function.update_of_ne (show j ≠ ⟨t, ht⟩ from fun h => hjt (congrArg Fin.val h)),
                odoStep, show (j.val < t) ↔ (j.val ≤ t) by omega]
          simp only [ht, ↓reduceDIte]
          by_cases ht2 : t + 1 < d
          · simp only [ht2, ↓reduceDIte] at hstep ⊢; rwa [hupd] at hstep
          · simp only [ht2, ↓reduceDIte] at hstep ⊢; rwa [hupd] at hstep
    simpa [hd] using h
  have h0eq : odoStep 0 = odoM := by funext j; simp [odoStep]
  have hdeq : odoStep d = fun _ => 0 := by funext j; simp [odoStep, j.isLt]
  rwa [h0eq, hdeq] at hcarry

/-- Appending one guessed bit `b` emits `[b]` in `extGuessBit` and returns to `.p2Choice`. -/
theorem p2_append_bit {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x w : List Bool) (odo : Fin d → ℕ) (b : Bool) :
    let B := simBigNTM hd tm loopMode
    let L := (frame x ++ w).length
    BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, 0, .p2SeekAppend b⟩
      ⟨p2Tape x (w ++ [b]) odo, 0, .p2Choice⟩ (2 * L + 5) [b] 0 := by
  intro B L
  have hseek : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, 0, .p2SeekAppend b⟩
      ⟨p2Tape x w odo, L + 1, .p2SeekAppend b⟩ (L + 1) [] 0 := by
    simpa using bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨p2Tape x w odo, t, .p2SeekAppend b⟩) (L + 1) 1
      fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p2SeekAppend b) (a' := p2Tape x w odo t)
          (mv := .right)
        · have ht' : t ≤ 2 * x.length + 1 + w.length := by simp [L] at ht; omega
          apply simBigNTM_trans_singleton; simp [ht']
        · exact bigCfg_eq fun_update_self_sym rfl rfl
        · rfl
        · rfl
  have henter : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, L + 1, .p2SeekAppend b⟩
      ⟨p2Tape x w odo, L + 1, .guessWrite b⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .guessWrite b) (a' := p2Tape x w odo (L + 1))
      (mv := .stay)
    · apply simBigNTM_trans_singleton; simp [L]
    · exact bigCfg_eq fun_update_self_sym rfl rfl
    · rfl
    · rfl
  have hwrite : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, L + 1, .guessWrite b⟩
      ⟨p2Tape x (w ++ [b]) odo, L, .p2AppendRew⟩ 1 [b] 0 := by
    have h := bigDetSeg_step B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (c₁ := ⟨p2Tape x w odo, L + 1, .guessWrite b⟩)
      (c₂ := ⟨p2Tape x (w ++ [b]) odo, L, .p2AppendRew⟩)
      (q' := .p2AppendRew) (a' := { p2Tape x w odo (L + 1) with inited := true, simIn := some b })
      (mv := .left) rfl (by
        refine bigCfg_eq ?_ (by simp) rfl
        funext i
        have hLval : L = 2 * x.length + 1 + w.length := by simp [L]
        have happ : frame x ++ (w ++ [b]) = (frame x ++ w) ++ [b] := (List.append_assoc _ _ _).symm
        have hLdef : (frame x ++ w).length = L := rfl
        by_cases hi : i = L + 1
        · subst hi
          apply SimCell.ext <;> simp [hLval]
        · have hi' : i ≠ 2 * x.length + 1 + w.length + 1 := by omega
          apply SimCell.ext; all_goals try (simp [hi', hLval]; done)
          · simp only [hi, ↓reduceIte, p2Tape_inited, List.length_append, List.length_singleton]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          · simp only [hi, ↓reduceIte, p2Tape_simIn, List.length_append, List.length_singleton]
            by_cases h1 : 1 ≤ i ∧ i ≤ 2 * x.length + 1 + w.length
            · simp only [h1, and_self, ↓reduceIte,
                show 1 ≤ i ∧ i ≤ 2 * x.length + 1 + (w.length + 1) by omega, happ]
              exact (List.getElem?_append_left (by rw [hLdef, hLval]; omega)).symm
            · simp [h1, show ¬ (1 ≤ i ∧ i ≤ 2 * x.length + 1 + (w.length + 1)) by omega])
    exact h
  have hrew : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x (w ++ [b]) odo, L, .p2AppendRew⟩
      ⟨p2Tape x (w ++ [b]) odo, 0, .p2AppendRew⟩ L [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨p2Tape x (w ++ [b]) odo, L - t, .p2AppendRew⟩) L 1
      fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p2AppendRew)
          (a' := p2Tape x (w ++ [b]) odo (L - t)) (mv := .left)
        · apply simBigNTM_trans_singleton; simp [show L - t ≠ 0 by omega]
        · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
        · rfl
        · rfl
    simpa using h
  have hdone : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x (w ++ [b]) odo, 0, .p2AppendRew⟩
      ⟨p2Tape x (w ++ [b]) odo, 0, .p2Choice⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p2Choice) (a' := p2Tape x (w ++ [b]) odo 0)
      (mv := .stay)
    · apply simBigNTM_trans_singleton; simp
    · exact bigCfg_eq fun_update_self_sym rfl rfl
    · rfl
    · rfl
  simpa using bigDetSeg_mono
    (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans hseek henter) hwrite)
      hrew) hdone) (by omega)

/-! ### Phase-3 Simulation Invariant and Proof (`simRead` / `simFwd` / `simBwd`) -/


/-- Finishing Phase 2 marks the right input boundary and enters Phase 3 `.simRead`. -/
theorem p2_finish_det {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x w : List Bool) (odo : Fin d → ℕ) :
    let B := simBigNTM hd tm loopMode
    let L := (frame x ++ w).length
    BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, 1, .p2FinishSeek⟩
      ⟨simTape x w odo (Cfg.init tm.q₀ (frame x ++ w)) (L + 1), 0,
        .simRead tm.q₀ none (fun _ => none) .empty⟩ (2 * L + 5) [] 0 := by
  intro B L
  have hLpos : 1 ≤ L := by simp [L]; omega
  have hseek : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, 1, .p2FinishSeek⟩
      ⟨p2Tape x w odo, L + 1, .p2FinishSeek⟩ L [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨p2Tape x w odo, 1 + t, .p2FinishSeek⟩) L 1
      fun t ht => by
        apply bigDetSeg_step_plain B _ _ (q' := .p2FinishSeek) (a' := p2Tape x w odo (1 + t))
          (mv := .right)
        · have ht' : 1 + t ≤ 2 * x.length + 1 + w.length := by simp [L] at ht; omega
          apply simBigNTM_trans_singleton; simp [ht']
        · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
        · rfl
        · rfl
    simpa [show 1 + L = L + 1 by omega] using h
  let tpMark : ℕ → SimCell k d := fun i =>
    if i = L + 1 then { p2Tape x w odo (L + 1) with inited := true, simInMark := 2 }
    else p2Tape x w odo i
  have hmark : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨p2Tape x w odo, L + 1, .p2FinishSeek⟩
      ⟨tpMark, L, .p2SetHeadRew⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p2SetHeadRew)
      (a' := { p2Tape x w odo (L + 1) with inited := true, simInMark := 2 }) (mv := .left)
    · apply simBigNTM_trans_singleton; simp [L]
    · exact bigCfg_eq rfl (by simp) rfl
    · rfl
    · rfl
  have hrew : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpMark, L, .p2SetHeadRew⟩ ⟨tpMark, 0, .p2SetHeadRew⟩ L [] 0 := by
    have h := bigDetSeg_loop B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      (fun t => ⟨tpMark, L - t, .p2SetHeadRew⟩) L 1 fun t ht => by
      apply bigDetSeg_step_plain B _ _ (q' := .p2SetHeadRew) (a' := tpMark (L - t)) (mv := .left)
      · apply simBigNTM_trans_singleton
        simp [tpMark, show L - t ≠ L + 1 by omega, show L - t ≠ 0 by omega]
      · exact bigCfg_eq fun_update_self_sym (by simp; omega) rfl
      · rfl
      · rfl
    simpa using h
  have hturn : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpMark, 0, .p2SetHeadRew⟩ ⟨tpMark, 1, .p2SetHead⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .p2SetHead) (a' := tpMark 0) (mv := .right)
    · apply simBigNTM_trans_singleton; simp [tpMark]
    · exact bigCfg_eq fun_update_self_sym rfl rfl
    · rfl
    · rfl
  have hset : BigDetSeg B (extGuessBit hd tm loopMode) (isRoundDoneTrans hd tm loopMode)
      ⟨tpMark, 1, .p2SetHead⟩
      ⟨simTape x w odo (Cfg.init tm.q₀ (frame x ++ w)) (L + 1), 0,
        .simRead tm.q₀ none (fun _ => none) .empty⟩ 1 [] 0 := by
    apply bigDetSeg_step_plain B _ _ (q' := .simRead tm.q₀ none (fun _ => none) .empty)
      (a' := { tpMark 1 with simInHead := true }) (mv := .left)
    · rfl
    · refine bigCfg_eq ?_ (by simp) rfl
      have hLval : L = 2 * x.length + 1 + w.length := by simp [L]
      funext i
      by_cases hi1 : i = 1
      · subst hi1
        apply SimCell.ext <;>
          simp [tpMark, Cfg.init, hLval, show 1 ≤ 2 * x.length + 1 + w.length by omega]
      · by_cases hiL : i = L + 1
        · subst hiL
          apply SimCell.ext; all_goals try (simp [tpMark, Cfg.init, hLval]; done)
          funext t
          simp only [hi1, ↓reduceIte, tpMark]
          simp only [p2Tape_workHead, simTape_workHead, Cfg.init, hLval,
            show ¬ 2 * x.length + 1 + w.length + 1 = 0 by omega, ↓reduceIte]
          split_ifs <;> first | rfl | (exfalso; omega)
        · by_cases h0 : i = 0
          · subst h0
            apply SimCell.ext <;> simp [hi1, tpMark, Cfg.init, hLval]
          · have hiL' : i ≠ 2 * x.length + 1 + w.length + 1 := by omega
            apply SimCell.ext
            all_goals try (simp [hi1, hiL', h0, tpMark, Cfg.init, hLval]; done)
            · simp only [hi1, hiL, ↓reduceIte, tpMark]
              simp only [p2Tape_inited, simTape_inited, hLval]
              apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
            · funext t
              simp only [hi1, hiL, ↓reduceIte, tpMark]
              simp only [p2Tape_workHead, simTape_workHead, Cfg.init, h0, ↓reduceIte]
              split_ifs <;> first | rfl | (exfalso; omega)
    · rfl
    · rfl
  exact bigDetSeg_mono
    (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans (bigDetSeg_trans hseek hmark) hrew) hturn)
      hset) (by omega)

end SimStep

end Papers.arxiv_2504_04639
