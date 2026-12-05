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

public import Papers.arxiv_2502_12939.ModelCheckingIdxMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Suffix Doubling and Index-Separator Absorption (`ModelCheckingIdxOps`)

This module provides the remaining scratch-index arithmetic operations needed by
`ModelCheckingIdx` to compute `literalIndex τ m l`:

* `dupSuffix`: doubles `uOne^b` between `.idxSep` and `.idxEnd` in-place (`b ↦ 2 * b`).
* `absorbIdxSepKeep`: merges `[.idxStart, uOne^off, .idxSep, uOne^k, .idxEnd]` (`k ≥ 1`) into
  `[.idxStart, uOne^(off + k), .idxSep, .idxEnd]`, halting on `.idxSep`.
* `absorbIdxSepDrop`: merges `[.idxStart, uOne^off, .idxSep, uOne^k, .idxEnd]` (`k ≥ 0`) into
  `[.idxStart, uOne^(off + k), .idxEnd]`, halting on `.idxStart`.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Program Definitions -/

/-- Double `uOne^b` between `.idxSep` and `.idxEnd` in-place (`b ↦ 2 * b`), starting and ending at
`.idxSep`. Works for all `b ≥ 0`. -/
def dupSuffix : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
  (SymProg.write (.sym .qStart) .left).seq <|
  (SymProg.write (.sym .idxEnd) .right).seq <|
  (SymProg.scanL (symEq (.sym .idxSep))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false))
    ((SymProg.write (.sym .uMark) .left).seq <|
     (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
     (SymProg.write (.tok .uOne false) .left).seq <|
     (SymProg.write (.sym .idxEnd) .right).seq <|
     (SymProg.scanL (symEq (.sym .uMark))).seq <|
     SymProg.write (.sym .argMark) .left)).seq <|
  (SymProg.move .left).seq <|
  (SymProg.ite (symEq (.sym .idxEnd))
    ((SymProg.write MCAlpha.blank .right).seq <|
     SymProg.write (.sym .idxEnd) .stay)
    ((SymProg.move .right).seq <|
     (SymProg.write (.tok .uOne false) .left).seq <|
     (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
     (SymProg.move .right).seq <|
     (SymProg.write (.sym .idxEnd) .left).seq <|
     SymProg.write MCAlpha.blank .right)).seq <|
  (SymProg.scanL (symEq (.sym .idxSep))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.sym .argMark)) (SymProg.write (.tok .uOne false) .left)).seq <|
  SymProg.scanL (symEq (.sym .idxSep))

/-- Shift `.idxSep` right across `uOne^k` (`k ≥ 1`) in `[.idxStart, uOne^off, .idxSep, uOne^k,
.idxEnd]`, turning it into `[.idxStart, uOne^(off + k), .idxSep, .idxEnd]` and halting on `.idxSep`.
-/
def absorbIdxSepKeep : SymProg MCAlpha :=
  (SymProg.write (.tok .uOne false) .left).seq <|
  (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
  (SymProg.move .right).seq <|
  SymProg.write (.sym .idxSep) .stay

/-- Drop `.idxSep` from `[.idxStart, uOne^off, .idxSep, uOne^k, .idxEnd]` (for any `k ≥ 0`),
turning it into `[.idxStart, uOne^(off + k), .idxEnd]` and halting on `.idxStart`. -/
def absorbIdxSepDrop : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  (SymProg.ite (symEq (.sym .idxEnd))
    ((SymProg.write MCAlpha.blank .right).seq <|
     SymProg.write (.sym .idxEnd) .stay)
    ((SymProg.move .right).seq <|
     (SymProg.write (.tok .uOne false) .left).seq <|
     (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
     (SymProg.move .right).seq <|
     (SymProg.write (.sym .idxEnd) .left).seq <|
     SymProg.write MCAlpha.blank .right)).seq <|
  SymProg.scanL (symEq (.sym .idxStart))

/-! ### Part 2: Verification of `dupSuffix` -/

private def dupList (b j : ℕ) : List MCAlpha :=
  [.sym .idxSep] ++ List.replicate j (.sym .argMark) ++
    List.replicate (b - j) (.tok .uOne false) ++
    [.sym .qStart] ++ List.replicate j (.tok .uOne false) ++ [.sym .idxEnd]

private theorem dupList_length {b j : ℕ} (hj : j ≤ b) : (dupList b j).length = b + j + 3 := by
  simp [dupList]; omega

private theorem dupList_getElem {b j k : ℕ} (hj : j ≤ b) (hk : k < (dupList b j).length) :
    (dupList b j)[k]'hk =
      if k = 0 then .sym .idxSep
      else if k ≤ j then .sym .argMark
      else if k ≤ b then .tok .uOne false
      else if k = b + 1 then .sym .qStart
      else if k ≤ b + 1 + j then .tok .uOne false
      else .sym .idxEnd := by
  have hk' : k < b + j + 3 := by rw [dupList_length hj] at hk; exact hk
  cases k with
  | zero => simp [dupList]
  | succ k' =>
    simp only [dupList, List.cons_append, List.nil_append, List.append_assoc,
      List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < j
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      simp [show k' + 1 ≤ j by omega]
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
      have h1' : ¬ (k' + 1 ≤ j) := by omega
      by_cases h2 : k' - j < b - j
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [h1', show k' + 1 ≤ b by omega]
      · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
        have h2' : ¬ (k' + 1 ≤ b) := by omega
        by_cases h3 : k' - j - (b - j) = 0
        · simp only [h3, List.getElem_cons_zero]
          simp [show k' + 1 = b + 1 by omega, show j < b + 1 by omega]
        · obtain ⟨u, hu⟩ : ∃ u, k' - j - (b - j) = u + 1 := ⟨k' - j - (b - j) - 1, by omega⟩
          simp only [hu, List.getElem_cons_succ]
          by_cases h4 : u < j
          · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
            simp [h1', h2', show k' ≠ b by omega, show k' + 1 ≤ b + 1 + j by omega]
          · rw [List.getElem_append_right (by simp; omega)]
            simp [h1', h2', show k' ≠ b by omega, show ¬ (k' + 1 ≤ b + 1 + j) by omega]

private def dupUnmarkList (b j : ℕ) : List MCAlpha :=
  [.sym .idxSep] ++ List.replicate j (.tok .uOne false) ++
    List.replicate (b - j) (.sym .argMark) ++
    List.replicate b (.tok .uOne false) ++ [.sym .idxEnd]

private theorem dupUnmarkList_length {b j : ℕ} (hj : j ≤ b) :
    (dupUnmarkList b j).length = 2 * b + 2 := by
  simp [dupUnmarkList]; omega

private theorem dupUnmarkList_getElem {b j k : ℕ} (hj : j ≤ b)
    (hk : k < (dupUnmarkList b j).length) :
    (dupUnmarkList b j)[k]'hk =
      if k = 0 then .sym .idxSep
      else if k ≤ j then .tok .uOne false
      else if k ≤ b then .sym .argMark
      else if k ≤ 2 * b then .tok .uOne false
      else .sym .idxEnd := by
  have hk' : k < 2 * b + 2 := by rw [dupUnmarkList_length hj] at hk; exact hk
  cases k with
  | zero => simp [dupUnmarkList]
  | succ k' =>
    simp only [dupUnmarkList, List.cons_append, List.nil_append, List.append_assoc,
      List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < j
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      simp [show k' + 1 ≤ j by omega]
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
      have h1' : ¬ (k' + 1 ≤ j) := by omega
      by_cases h2 : k' - j < b - j
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [h1', show k' + 1 ≤ b by omega]
      · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
        have h2' : ¬ (k' + 1 ≤ b) := by omega
        by_cases h3 : k' - j - (b - j) < b
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          simp [h1', h2', show k' + 1 ≤ 2 * b by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [h1', h2', show ¬ (k' + 1 ≤ 2 * b) by omega]

theorem runs_dupSuffix {T : ℤ → MCAlpha} {pSep : ℤ} {b : ℕ}
    (hbl : ∀ i : ℤ, pSep ≤ i → T i = MCAlpha.blank) :
    let initL := [MCAlpha.sym .idxSep] ++ List.replicate b (.tok .uOne false) ++ [.sym .idxEnd]
    let finL := [MCAlpha.sym .idxSep] ++ List.replicate (2 * b) (.tok .uOne false) ++ [.sym .idxEnd]
    ∃ t ≤ (b + 2) * (2 * b + 12),
      dupSuffix.Runs (tapePatch T pSep initL) pSep (tapePatch T pSep finL) pSep
        pSep (pSep + 2 * (b : ℤ) + 2) t := by
  dsimp only
  set hi := pSep + 2 * (b : ℤ) + 2
  set initL := [MCAlpha.sym .idxSep] ++ List.replicate b (.tok .uOne false) ++ [.sym .idxEnd]
  set finL := [MCAlpha.sym .idxSep] ++ List.replicate (2 * b) (.tok .uOne false) ++ [.sym .idxEnd]
  have hinit_get (k : ℕ) (hk : k < b + 2) :
      initL[k]'(by simp [initL]; omega) =
        if k = 0 then .sym .idxSep else if k ≤ b then .tok .uOne false else .sym .idxEnd := by
    cases k with
    | zero => simp [initL]
    | succ k' =>
      simp only [initL, List.cons_append, List.nil_append, List.getElem_cons_succ,
        Nat.add_one_ne_zero, ↓reduceIte]
      by_cases h1 : k' < b
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show k' + 1 ≤ b by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [show ¬ (k' + 1 ≤ b) by omega]
  have hfin_get (k : ℕ) (hk : k < 2 * b + 2) :
      finL[k]'(by simp [finL]; omega) =
        if k = 0 then .sym .idxSep else if k ≤ 2 * b then .tok .uOne false else .sym .idxEnd := by
    cases k with
    | zero => simp [finL]
    | succ k' =>
      simp only [finL, List.cons_append, List.nil_append, List.getElem_cons_succ,
        Nat.add_one_ne_zero, ↓reduceIte]
      by_cases h1 : k' < 2 * b
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show k' + 1 ≤ 2 * b by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [show ¬ (k' + 1 ≤ 2 * b) by omega]
  -- Phase 1: insert `.qStart` before `.idxEnd` -> `dupList b 0`.
  have hI1 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs (tapePatch T pSep initL) pSep
      (tapePatch T pSep initL) (pSep + ((b + 1 : ℕ) : ℤ)) pSep hi (b + 2) := by
    have hr := SymProg.runs_scanR (symEq (.sym .idxEnd)) (tapePatch T pSep initL) pSep (b + 1)
      (fun q hq => by
        rw [tapePatch_apply_of_mem _ _ _ (by simp [initL]; omega), hinit_get q (by omega)]
        split_ifs <;> first | omega | simp)
      (by rw [tapePatch_apply_of_mem _ _ _ (by simp [initL]), hinit_get (b + 1) (by omega)]; simp)
    exact hr.mono_band (le_refl _) (by simp [hi]; omega)
  set I1 := Function.update (tapePatch T pSep initL) (pSep + ((b + 1 : ℕ) : ℤ)) (.sym .qStart)
  have hI2 : (SymProg.write (.sym .qStart) .left).Runs (tapePatch T pSep initL)
      (pSep + ((b + 1 : ℕ) : ℤ)) I1 (pSep + ((b + 2 : ℕ) : ℤ)) pSep hi 1 := by
    have hw := SymProg.runs_write (.sym .qStart) .left (tapePatch T pSep initL)
      (pSep + ((b + 1 : ℕ) : ℤ))
    simp only [KTMShift.delta_left,
      show pSep + ((b + 1 : ℕ) : ℤ) + 1 = pSep + ((b + 2 : ℕ) : ℤ) by omega] at hw
    exact hw.mono_band (by omega) (by simp [hi]; omega)
  have hI3eq : Function.update I1 (pSep + ((b + 2 : ℕ) : ℤ)) (.sym .idxEnd) =
      tapePatch T pSep (dupList b 0) := by
    funext i; dsimp only [I1]
    by_cases h1 : i = pSep + ((b + 2 : ℕ) : ℤ)
    · subst i; rw [Function.update_self,
        tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (Nat.zero_le _)]; omega),
        dupList_getElem (Nat.zero_le _)]; simp
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = pSep + ((b + 1 : ℕ) : ℤ)
      · subst i; rw [Function.update_self,
          tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (Nat.zero_le _)]; omega),
          dupList_getElem (Nat.zero_le _)]; simp
      · rw [Function.update_of_ne h2]
        by_cases hlt : i < pSep
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hlt2 : i < pSep + ((b + 1 : ℕ) : ℤ)
          · set u := (i - pSep).toNat
            rw [show i = pSep + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp [initL]; omega),
              tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (Nat.zero_le _)]; omega),
              hinit_get u (by omega), dupList_getElem (Nat.zero_le _)]
            by_cases hu0 : u = 0 <;> simp [hu0, show u ≤ b by omega]
          · rw [tapePatch_apply_of_ge _ _ _ (by simp [initL]; omega),
              tapePatch_apply_of_ge _ _ _ (by rw [dupList_length (Nat.zero_le _)]; omega)]
  have hI3 : (SymProg.write (.sym .idxEnd) .right).Runs I1 (pSep + ((b + 2 : ℕ) : ℤ))
      (tapePatch T pSep (dupList b 0)) (pSep + ((b + 1 : ℕ) : ℤ)) pSep hi 1 := by
    have hw := SymProg.runs_write (.sym .idxEnd) .right I1 (pSep + ((b + 2 : ℕ) : ℤ))
    simp only [KTMShift.delta_right, hI3eq,
      show pSep + ((b + 2 : ℕ) : ℤ) + -1 = pSep + ((b + 1 : ℕ) : ℤ) by omega] at hw
    exact hw.mono_band (by omega) (by simp [hi]; omega)
  have hI4 : (SymProg.scanL (symEq (.sym .idxSep))).Runs (tapePatch T pSep (dupList b 0))
      (pSep + ((b + 1 : ℕ) : ℤ)) (tapePatch T pSep (dupList b 0)) pSep pSep hi (b + 2) := by
    have hr := SymProg.runs_scanL (symEq (.sym .idxSep)) (tapePatch T pSep (dupList b 0))
      (pSep + ((b + 1 : ℕ) : ℤ)) (b + 1)
      (fun q hq => by
        rw [show pSep + ((b + 1 : ℕ) : ℤ) - (q : ℤ) = pSep + ((b + 1 - q : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (Nat.zero_le _)]; omega),
          dupList_getElem (Nat.zero_le _)]
        have hpos : b + 1 - q ≠ 0 := by omega
        split_ifs <;> first | omega | simp)
      (by rw [show pSep + ((b + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = pSep + ((0 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (Nat.zero_le _)]; omega),
            dupList_getElem (Nat.zero_le _)]; simp)
    rw [show pSep + ((b + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = pSep by omega] at hr
    exact hr.mono_band (le_refl _) (by simp [hi]; omega)
  have hI5 : (SymProg.move .left).Runs (tapePatch T pSep (dupList b 0)) pSep
      (tapePatch T pSep (dupList b 0)) (pSep + 1) pSep hi 1 := by
    have hm := SymProg.runs_move .left (tapePatch T pSep (dupList b 0)) pSep
    simp only [KTMShift.delta_left] at hm
    exact hm.mono_band (by omega) (by simp [hi]; omega)
  -- Phase 2: copy loop `b` times (`dupList b j ↦ dupList b (j + 1)`).
  have hLoop : ∀ r : ℕ, r ≤ b →
      let j := b - r
      ∃ t ≤ r * (2 * b + 8) + 1,
        (SymProg.loop (symEq (.tok .uOne false))
          ((SymProg.write (.sym .uMark) .left).seq <|
           (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
           (SymProg.write (.tok .uOne false) .left).seq <|
           (SymProg.write (.sym .idxEnd) .right).seq <|
           (SymProg.scanL (symEq (.sym .uMark))).seq <|
           SymProg.write (.sym .argMark) .left)).Runs
          (tapePatch T pSep (dupList b j)) (pSep + 1 + (j : ℤ))
          (tapePatch T pSep (dupList b b)) (pSep + 1 + (b : ℤ)) pSep hi t := by
    intro r; induction r with
    | zero =>
      intro _; dsimp only; rw [Nat.sub_zero]
      have hcell : tapePatch T pSep (dupList b b) (pSep + 1 + (b : ℤ)) = .sym .qStart := by
        rw [show pSep + 1 + (b : ℤ) = pSep + ((b + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (le_refl _)]; omega),
          dupList_getElem (le_refl _)]; simp
      have hs := SymProg.runs_loop_stop (symEq (.tok .uOne false))
        ((SymProg.write (.sym .uMark) .left).seq <|
         (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
         (SymProg.write (.tok .uOne false) .left).seq <|
         (SymProg.write (.sym .idxEnd) .right).seq <|
         (SymProg.scanL (symEq (.sym .uMark))).seq <|
         SymProg.write (.sym .argMark) .left)
        (A := tapePatch T pSep (dupList b b)) (h := pSep + 1 + (b : ℤ))
        (by rw [hcell]; simp)
      exact ⟨1, by omega, hs.mono_band (by omega) (by simp [hi]; omega)⟩
    | succ r ih =>
      intro hr; dsimp only; set j := b - (r + 1)
      have hj : j < b := by omega
      have hcell : tapePatch T pSep (dupList b j) (pSep + 1 + (j : ℤ)) = .tok .uOne false := by
        rw [show pSep + 1 + (j : ℤ) = pSep + ((j + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (by omega)]; omega),
          dupList_getElem (by omega)]
        simp [show j + 1 ≤ b by omega]
      set T1 := Function.update (tapePatch T pSep (dupList b j)) (pSep + 1 + (j : ℤ)) (.sym .uMark)
      have hb1 : (SymProg.write (.sym .uMark) .left).Runs (tapePatch T pSep (dupList b j))
          (pSep + 1 + (j : ℤ)) T1 (pSep + 2 + (j : ℤ)) pSep hi 1 := by
        have hw := SymProg.runs_write (.sym .uMark) .left (tapePatch T pSep (dupList b j))
          (pSep + 1 + (j : ℤ))
        simp only [KTMShift.delta_left, show pSep + 1 + (j : ℤ) + 1 = pSep + 2 + (j : ℤ) by omega]
          at hw
        exact hw.mono_band (by omega) (by simp [hi]; omega)
      have hb2 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs T1 (pSep + 2 + (j : ℤ)) T1
          (pSep + ((b + j + 2 : ℕ) : ℤ)) pSep hi (b + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .idxEnd)) T1 (pSep + 2 + (j : ℤ)) b
          (fun q hq => by
            dsimp only [T1]; rw [Function.update_of_ne (by omega),
              show pSep + 2 + (j : ℤ) + (q : ℤ) = pSep + ((j + 2 + q : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (by omega)]; omega),
              dupList_getElem (by omega)]
            have hle : j + 2 + q ≤ b + 1 + j := by omega
            split_ifs <;> first | omega | simp)
          (by dsimp only [T1]; rw [Function.update_of_ne (by omega),
                show pSep + 2 + (j : ℤ) + (b : ℤ) = pSep + ((b + j + 2 : ℕ) : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (by omega)]; omega),
                dupList_getElem (by omega)]
              split_ifs <;> first | contradiction | omega | simp)
        rw [show pSep + 2 + (j : ℤ) + (b : ℤ) = pSep + ((b + j + 2 : ℕ) : ℤ) by omega] at hr'
        exact hr'.mono_band (by omega) (by simp [hi]; omega)
      set T2 := Function.update T1 (pSep + ((b + j + 2 : ℕ) : ℤ)) (.tok .uOne false)
      have hb3 : (SymProg.write (.tok .uOne false) .left).Runs T1 (pSep + ((b + j + 2 : ℕ) : ℤ))
          T2 (pSep + ((b + j + 3 : ℕ) : ℤ)) pSep hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left T1 (pSep + ((b + j + 2 : ℕ) : ℤ))
        simp only [KTMShift.delta_left,
          show pSep + ((b + j + 2 : ℕ) : ℤ) + 1 = pSep + ((b + j + 3 : ℕ) : ℤ) by omega] at hw
        exact hw.mono_band (by omega) (by simp [hi]; omega)
      set T3 := Function.update T2 (pSep + ((b + j + 3 : ℕ) : ℤ)) (.sym .idxEnd)
      have hb4 : (SymProg.write (.sym .idxEnd) .right).Runs T2 (pSep + ((b + j + 3 : ℕ) : ℤ))
          T3 (pSep + ((b + j + 2 : ℕ) : ℤ)) pSep hi 1 := by
        have hw := SymProg.runs_write (.sym .idxEnd) .right T2 (pSep + ((b + j + 3 : ℕ) : ℤ))
        simp only [KTMShift.delta_right,
          show pSep + ((b + j + 3 : ℕ) : ℤ) + -1 = pSep + ((b + j + 2 : ℕ) : ℤ) by omega] at hw
        exact hw.mono_band (by omega) (by simp [hi]; omega)
      have hb5 : (SymProg.scanL (symEq (.sym .uMark))).Runs T3 (pSep + ((b + j + 2 : ℕ) : ℤ))
          T3 (pSep + 1 + (j : ℤ)) pSep hi (b + 2) := by
        have hr' := SymProg.runs_scanL (symEq (.sym .uMark)) T3 (pSep + ((b + j + 2 : ℕ) : ℤ))
          (b + 1)
          (fun q hq => by
            dsimp only [T3, T2, T1]; rw [Function.update_of_ne (by omega)]
            by_cases hq0 : q = 0
            · subst hq0; simp only [Nat.cast_zero, sub_zero, Function.update_self]; simp
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                show pSep + ((b + j + 2 : ℕ) : ℤ) - (q : ℤ) =
                  pSep + ((b + j + 2 - q : ℕ) : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (by omega)]; omega),
                dupList_getElem (by omega)]
              split_ifs <;> simp)
          (by dsimp only [T3, T2, T1]; rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by omega),
                show pSep + ((b + j + 2 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) =
                  pSep + 1 + (j : ℤ) by omega, Function.update_self]; simp)
        rw [show pSep + ((b + j + 2 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) =
          pSep + 1 + (j : ℤ) by omega] at hr'
        exact hr'.mono_band (by omega) (by simp [hi]; omega)
      have hT4eq : Function.update T3 (pSep + 1 + (j : ℤ)) (.sym .argMark) =
          tapePatch T pSep (dupList b (j + 1)) := by
        funext i; dsimp only [T3, T2, T1]
        by_cases h1 : i = pSep + 1 + (j : ℤ)
        · subst i; rw [Function.update_self,
            show pSep + 1 + (j : ℤ) = pSep + ((j + 1 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (by omega)]; omega),
            dupList_getElem (by omega)]; simp
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = pSep + ((b + j + 3 : ℕ) : ℤ)
          · subst i; rw [Function.update_self,
              tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (by omega)]; omega),
              dupList_getElem (by omega)]
            simp [show ¬ (b + j + 3 ≤ j + 1) by omega, show ¬ (b + j + 3 ≤ b) by omega,
              show b + j + 3 ≠ b + 1 by omega, show ¬ (b + j + 3 ≤ b + 1 + (j + 1)) by omega]
          · rw [Function.update_of_ne h2]
            by_cases h3 : i = pSep + ((b + j + 2 : ℕ) : ℤ)
            · subst i; rw [Function.update_self,
                tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (by omega)]; omega),
                dupList_getElem (by omega)]
              simp [show ¬ (b + j + 2 ≤ j + 1) by omega, show ¬ (b + j + 2 ≤ b) by omega,
                show b + j + 2 ≠ b + 1 by omega, show b + j + 2 ≤ b + 1 + (j + 1) by omega]
            · rw [Function.update_of_ne h3, Function.update_of_ne h1]
              by_cases hlt : i < pSep
              · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
              · by_cases hlt2 : i < pSep + ((b + j + 2 : ℕ) : ℤ)
                · set u := (i - pSep).toNat
                  have hne : u ≠ j + 1 := by intro hc; apply h1; omega
                  rw [show i = pSep + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (by omega)]; omega),
                    tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (by omega)]; omega),
                    dupList_getElem (by omega), dupList_getElem (by omega)]
                  by_cases hu0 : u = 0
                  · simp [hu0]
                  · by_cases huj : u ≤ j
                    · simp [hu0, huj, show u ≤ j + 1 by omega]
                    · have hgt : ¬ (u ≤ j + 1) := by omega
                      by_cases hub : u ≤ b
                      · simp [hu0, huj, hgt, hub]
                      · by_cases hub1 : u = b + 1
                        · simp [hub1, show ¬ (b + 1 ≤ j) by omega, show ¬ (b + 1 ≤ j + 1) by omega]
                        · simp [hu0, huj, hgt, hub, hub1, show u ≤ b + 1 + j by omega,
                            show u ≤ b + 1 + (j + 1) by omega]
                · rw [tapePatch_apply_of_ge _ _ _ (by rw [dupList_length (by omega)]; omega),
                    tapePatch_apply_of_ge _ _ _ (by rw [dupList_length (by omega)]; omega)]
      have hb6 : (SymProg.write (.sym .argMark) .left).Runs T3 (pSep + 1 + (j : ℤ))
          (tapePatch T pSep (dupList b (j + 1))) (pSep + 1 + ((j + 1 : ℕ) : ℤ)) pSep hi 1 := by
        have hw := SymProg.runs_write (.sym .argMark) .left T3 (pSep + 1 + (j : ℤ))
        simp only [KTMShift.delta_left, hT4eq,
          show pSep + 1 + (j : ℤ) + 1 = pSep + 1 + ((j + 1 : ℕ) : ℤ) by omega] at hw
        exact hw.mono_band (by omega) (by simp [hi]; omega)
      obtain ⟨tR, htR, hRest⟩ := ih (by omega)
      rw [show b - r = j + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _ (by rw [hcell]; simp)
        (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq hb6))))) hRest
      have hmul : (r + 1) * (2 * b + 8) + 1 = r * (2 * b + 8) + 1 + (2 * b + 8) := by ring
      exact ⟨_, by omega, hcomb.mono_band (by omega) (by simp [hi]; omega)⟩
  obtain ⟨tL, htL, hL⟩ := hLoop b (le_refl b)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hL
  -- Phase 3: remove `.qStart` -> `dupUnmarkList b 0`.
  have hmQ : (SymProg.move .left).Runs (tapePatch T pSep (dupList b b)) (pSep + 1 + (b : ℤ))
      (tapePatch T pSep (dupList b b)) (pSep + 2 + (b : ℤ)) pSep hi 1 := by
    have hm := SymProg.runs_move .left (tapePatch T pSep (dupList b b)) (pSep + 1 + (b : ℤ))
    simp only [KTMShift.delta_left, show pSep + 1 + (b : ℤ) + 1 = pSep + 2 + (b : ℤ) by omega] at hm
    exact hm.mono_band (by omega) (by simp [hi]; omega)
  have hDropQ : ∃ hMid tD, pSep ≤ hMid ∧ hMid ≤ pSep + 2 * (b : ℤ) + 1 ∧ tD ≤ b + 8 ∧
      (SymProg.ite (symEq (.sym .idxEnd))
        ((SymProg.write MCAlpha.blank .right).seq <| SymProg.write (.sym .idxEnd) .stay)
        ((SymProg.move .right).seq <| (SymProg.write (.tok .uOne false) .left).seq <|
         (SymProg.scanR (symEq (.sym .idxEnd))).seq <| (SymProg.move .right).seq <|
         (SymProg.write (.sym .idxEnd) .left).seq <| SymProg.write MCAlpha.blank .right)).Runs
        (tapePatch T pSep (dupList b b)) (pSep + 2 + (b : ℤ))
        (tapePatch T pSep (dupUnmarkList b 0)) hMid pSep hi tD := by
    by_cases hb0 : b = 0
    · subst hb0
      have hcell : tapePatch T pSep (dupList 0 0) (pSep + 2 + (0 : ℤ)) = .sym .idxEnd := by
        rw [show pSep + 2 + (0 : ℤ) = pSep + ((2 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (le_refl 0)]; omega),
          dupList_getElem (le_refl 0)]; simp
      set Z1 := Function.update (tapePatch T pSep (dupList 0 0)) (pSep + 2) MCAlpha.blank
      have hz1 : (SymProg.write MCAlpha.blank .right).Runs (tapePatch T pSep (dupList 0 0))
          (pSep + 2 + (0 : ℤ)) Z1 (pSep + 1) pSep hi 1 := by
        have hw := SymProg.runs_write MCAlpha.blank .right (tapePatch T pSep (dupList 0 0))
          (pSep + 2 + (0 : ℤ))
        have hpos : pSep + 2 + (0 : ℤ) + KTMShift.right.delta = pSep + 1 := by simp; omega
        have hT : Function.update (tapePatch T pSep (dupList 0 0)) (pSep + 2 + (0 : ℤ))
            MCAlpha.blank = Z1 := by simp [Z1]
        rw [hpos, hT] at hw
        exact hw.mono_band (by omega) (by simp [hi])
      have hZ2eq : Function.update Z1 (pSep + 1) (.sym .idxEnd) =
          tapePatch T pSep (dupUnmarkList 0 0) := by
        funext i; dsimp only [Z1]
        by_cases h1 : i = pSep + 1
        · subst i; rw [Function.update_self, show pSep + 1 = pSep + ((1 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [dupUnmarkList_length (le_refl 0)]; omega),
            dupUnmarkList_getElem (le_refl 0)]; simp
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = pSep + 2
          · subst i; rw [Function.update_self,
              tapePatch_apply_of_ge _ _ _ (by rw [dupUnmarkList_length (le_refl 0)]; omega),
              hbl _ (by omega)]
          · rw [Function.update_of_ne h2]
            by_cases hlt : i < pSep
            · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
            · by_cases h0 : i = pSep
              · subst i
                have ha := tapePatch_apply_of_mem T pSep (dupList 0 0) (k := 0)
                  (by rw [dupList_length (le_refl 0)]; omega)
                have hb := tapePatch_apply_of_mem T pSep (dupUnmarkList 0 0) (k := 0)
                  (by rw [dupUnmarkList_length (le_refl 0)]; omega)
                simp only [Nat.cast_zero, add_zero] at ha hb
                rw [ha, hb, dupList_getElem (le_refl 0), dupUnmarkList_getElem (le_refl 0)]; simp
              · rw [tapePatch_apply_of_ge _ _ _ (by rw [dupList_length (le_refl 0)]; omega),
                  tapePatch_apply_of_ge _ _ _ (by rw [dupUnmarkList_length (le_refl 0)]; omega)]
      have hz2 : (SymProg.write (.sym .idxEnd) .stay).Runs Z1 (pSep + 1)
          (tapePatch T pSep (dupUnmarkList 0 0)) (pSep + 1) pSep hi 1 := by
        have hw := SymProg.runs_write (.sym .idxEnd) .stay Z1 (pSep + 1)
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hZ2eq] at hw
        exact hw.mono_band (by omega) (by simp [hi])
      have hI := SymProg.runs_ite_true (symEq (.sym .idxEnd)) _
        ((SymProg.move .right).seq <| (SymProg.write (.tok .uOne false) .left).seq <|
         (SymProg.scanR (symEq (.sym .idxEnd))).seq <| (SymProg.move .right).seq <|
         (SymProg.write (.sym .idxEnd) .left).seq <| SymProg.write MCAlpha.blank .right)
        (by rw [hcell]; simp) (hz1.seq hz2)
      exact ⟨pSep + 1, _, by omega, by omega, by omega,
        hI.mono_band (by omega) (by simp [hi])⟩
    · have hbPos : 1 ≤ b := by omega
      have hcell : tapePatch T pSep (dupList b b) (pSep + 2 + (b : ℤ)) = .tok .uOne false := by
        rw [show pSep + 2 + (b : ℤ) = pSep + ((b + 2 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (le_refl _)]; omega),
          dupList_getElem (le_refl _)]
        have h1 : ¬ (b + 2 ≤ b) := by omega
        have h3 : b + 2 ≤ b + 1 + b := by omega
        simp [h1, h3]
      have hz1 : (SymProg.move .right).Runs (tapePatch T pSep (dupList b b)) (pSep + 2 + (b : ℤ))
          (tapePatch T pSep (dupList b b)) (pSep + 1 + (b : ℤ)) pSep hi 1 := by
        have hm := SymProg.runs_move .right (tapePatch T pSep (dupList b b)) (pSep + 2 + (b : ℤ))
        simp only [KTMShift.delta_right,
          show pSep + 2 + (b : ℤ) + -1 = pSep + 1 + (b : ℤ) by omega] at hm
        exact hm.mono_band (by omega) (by simp [hi]; omega)
      set Z1 := Function.update (tapePatch T pSep (dupList b b)) (pSep + 1 + (b : ℤ))
        (.tok .uOne false)
      have hz2 : (SymProg.write (.tok .uOne false) .left).Runs (tapePatch T pSep (dupList b b))
          (pSep + 1 + (b : ℤ)) Z1 (pSep + 2 + (b : ℤ)) pSep hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left (tapePatch T pSep (dupList b b))
          (pSep + 1 + (b : ℤ))
        simp only [KTMShift.delta_left,
          show pSep + 1 + (b : ℤ) + 1 = pSep + 2 + (b : ℤ) by omega] at hw
        exact hw.mono_band (by omega) (by simp [hi]; omega)
      have hz3 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs Z1 (pSep + 2 + (b : ℤ)) Z1 hi
          pSep hi (b + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .idxEnd)) Z1 (pSep + 2 + (b : ℤ)) b
          (fun q hq => by
            dsimp only [Z1]; rw [Function.update_of_ne (by omega),
              show pSep + 2 + (b : ℤ) + (q : ℤ) = pSep + ((b + 2 + q : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (le_refl _)]; omega),
              dupList_getElem (le_refl _)]
            have hle : b + 2 + q ≤ b + 1 + b := by omega
            split_ifs <;> first | omega | simp)
          (by dsimp only [Z1]; rw [Function.update_of_ne (by omega),
                show pSep + 2 + (b : ℤ) + (b : ℤ) = pSep + ((2 * b + 2 : ℕ) : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by rw [dupList_length (le_refl _)]; omega),
                dupList_getElem (le_refl _)]
              split_ifs <;> first | contradiction | omega | simp)
        rw [show pSep + 2 + (b : ℤ) + (b : ℤ) = hi by simp [hi]; omega] at hr'
        exact hr'.mono_band (by omega) (le_refl _)
      have hz4 : (SymProg.move .right).Runs Z1 hi Z1 (hi - 1) pSep hi 1 := by
        have hm := SymProg.runs_move .right Z1 hi
        simp only [KTMShift.delta_right, show hi + -1 = hi - 1 by omega] at hm
        exact hm.mono_band (by simp [hi]; omega) (by omega)
      set Z2 := Function.update Z1 (hi - 1) (.sym .idxEnd)
      have hz5 : (SymProg.write (.sym .idxEnd) .left).Runs Z1 (hi - 1) Z2 hi pSep hi 1 := by
        have hw := SymProg.runs_write (.sym .idxEnd) .left Z1 (hi - 1)
        simp only [KTMShift.delta_left, show hi - 1 + 1 = hi by omega] at hw
        exact hw.mono_band (by simp [hi]; omega) (by omega)
      have hZ3eq : Function.update Z2 hi MCAlpha.blank =
          tapePatch T pSep (dupUnmarkList b 0) := by
        funext i; dsimp only [Z2, Z1]
        by_cases h1 : i = hi
        · subst i; rw [Function.update_self,
            tapePatch_apply_of_ge _ _ _
              (by rw [dupUnmarkList_length (Nat.zero_le _)]; simp [hi]; omega),
            hbl _ (by simp [hi]; omega)]
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = hi - 1
          · subst i; rw [Function.update_self,
              show hi - 1 = pSep + ((2 * b + 1 : ℕ) : ℤ) by simp [hi]; omega,
              tapePatch_apply_of_mem _ _ _ (by rw [dupUnmarkList_length (Nat.zero_le _)]; omega),
              dupUnmarkList_getElem (Nat.zero_le _)]
            simp [show ¬ (2 * b + 1 ≤ b) by omega, show ¬ (2 * b + 1 ≤ 2 * b) by omega]
          · rw [Function.update_of_ne h2]
            by_cases h3 : i = pSep + 1 + (b : ℤ)
            · subst i; rw [Function.update_self,
                show pSep + 1 + (b : ℤ) = pSep + ((b + 1 : ℕ) : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by rw [dupUnmarkList_length (Nat.zero_le _)]; omega),
                dupUnmarkList_getElem (Nat.zero_le _)]
              simp [show b + 1 ≤ 2 * b by omega]
            · rw [Function.update_of_ne h3]
              by_cases hlt : i < pSep
              · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
              · by_cases hlt2 : i < hi - 1
                · set u := (i - pSep).toNat
                  have hne : u ≠ b + 1 := by intro hc; apply h3; omega
                  rw [show i = pSep + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _
                      (by rw [dupList_length (le_refl _)]; simp [hi] at hlt2; omega),
                    tapePatch_apply_of_mem _ _ _
                      (by rw [dupUnmarkList_length (Nat.zero_le _)]; simp [hi] at hlt2; omega),
                    dupList_getElem (le_refl _), dupUnmarkList_getElem (Nat.zero_le _)]
                  have hule : u ≤ 2 * b := by simp [hi] at hlt2; omega
                  by_cases hu0 : u = 0
                  · simp [hu0]
                  · by_cases hub : u ≤ b
                    · simp [hu0, hub]
                    · simp [hu0, hub, hne, hule, show u ≤ b + 1 + b by omega]
                · rw [tapePatch_apply_of_ge _ _ _
                      (by rw [dupList_length (le_refl _)]; simp [hi] at h1 h2 hlt2 ⊢; omega),
                    tapePatch_apply_of_ge _ _ _
                      (by rw [dupUnmarkList_length (Nat.zero_le _)]; simp [hi] at h1 h2 hlt2 ⊢;
                          omega)]
      have hz6 : (SymProg.write MCAlpha.blank .right).Runs Z2 hi
          (tapePatch T pSep (dupUnmarkList b 0)) (hi - 1) pSep hi 1 := by
        have hw := SymProg.runs_write MCAlpha.blank .right Z2 hi
        simp only [KTMShift.delta_right, hZ3eq, show hi + -1 = hi - 1 by omega] at hw
        exact hw.mono_band (by simp [hi]; omega) (by omega)
      have hI := SymProg.runs_ite_false (symEq (.sym .idxEnd))
        ((SymProg.write MCAlpha.blank .right).seq <| SymProg.write (.sym .idxEnd) .stay) _
        (by rw [hcell]; simp) (hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq hz6)))))
      exact ⟨hi - 1, _, by simp [hi]; omega, by simp [hi]; omega, by omega,
        hI.mono_band (by omega) (by simp [hi]; omega)⟩
  obtain ⟨hMid, tD, hMid1, hMid2, htD, hDrop⟩ := hDropQ
  -- Phase 4: scan back to `pSep`, unmark `.argMark^b ↦ uOne^b`, return to `pSep`.
  set dBack1 := (hMid - pSep).toNat
  have hdBack1 : hMid - (dBack1 : ℤ) = pSep := by omega
  have hB1 : (SymProg.scanL (symEq (.sym .idxSep))).Runs (tapePatch T pSep (dupUnmarkList b 0))
      hMid (tapePatch T pSep (dupUnmarkList b 0)) pSep pSep hi (dBack1 + 1) := by
    have hr := SymProg.runs_scanL (symEq (.sym .idxSep)) (tapePatch T pSep (dupUnmarkList b 0))
      hMid dBack1
      (fun q hq => by
        rw [show hMid - (q : ℤ) = pSep + ((dBack1 - q : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [dupUnmarkList_length (Nat.zero_le _)]; omega),
          dupUnmarkList_getElem (Nat.zero_le _)]
        have hpos : dBack1 - q ≠ 0 := by omega
        split_ifs <;> first | omega | simp)
      (by rw [hdBack1]
          have h0 := tapePatch_apply_of_mem T pSep (dupUnmarkList b 0) (k := 0)
            (by rw [dupUnmarkList_length (Nat.zero_le _)]; omega)
          simp only [Nat.cast_zero, add_zero] at h0
          rw [h0, dupUnmarkList_getElem (Nat.zero_le _)]; simp)
    rw [hdBack1] at hr; exact hr.mono_band (le_refl _) (by simp [hi]; omega)
  have hB2 : (SymProg.move .left).Runs (tapePatch T pSep (dupUnmarkList b 0)) pSep
      (tapePatch T pSep (dupUnmarkList b 0)) (pSep + 1) pSep hi 1 := by
    have hm := SymProg.runs_move .left (tapePatch T pSep (dupUnmarkList b 0)) pSep
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by simp [hi]; omega)
  have hUnm : ∀ r : ℕ, r ≤ b →
      let j := b - r
      (SymProg.loop (symEq (.sym .argMark)) (SymProg.write (.tok .uOne false) .left)).Runs
        (tapePatch T pSep (dupUnmarkList b j)) (pSep + 1 + (j : ℤ))
        (tapePatch T pSep (dupUnmarkList b b)) (pSep + 1 + (b : ℤ)) pSep hi (2 * r + 1) := by
    intro r; induction r with
    | zero =>
      intro _; dsimp only; rw [Nat.sub_zero]
      have hcell : tapePatch T pSep (dupUnmarkList b b) (pSep + 1 + (b : ℤ)) ≠ .sym .argMark := by
        rw [show pSep + 1 + (b : ℤ) = pSep + ((b + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [dupUnmarkList_length (le_refl _)]; omega),
          dupUnmarkList_getElem (le_refl _)]
        split_ifs <;> first | omega | simp
      have hs := SymProg.runs_loop_stop (symEq (.sym .argMark))
        (SymProg.write (.tok .uOne false) .left)
        (A := tapePatch T pSep (dupUnmarkList b b)) (h := pSep + 1 + (b : ℤ))
        (symEq_of_ne hcell)
      exact hs.mono_band (by omega) (by simp [hi]; omega)
    | succ r ih =>
      intro hr; dsimp only; set j := b - (r + 1)
      have hj : j < b := by omega
      have hcell : tapePatch T pSep (dupUnmarkList b j) (pSep + 1 + (j : ℤ)) = .sym .argMark := by
        rw [show pSep + 1 + (j : ℤ) = pSep + ((j + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [dupUnmarkList_length (by omega)]; omega),
          dupUnmarkList_getElem (by omega)]
        simp [show j + 1 ≤ b by omega]
      have hUpd : Function.update (tapePatch T pSep (dupUnmarkList b j)) (pSep + 1 + (j : ℤ))
          (.tok .uOne false) = tapePatch T pSep (dupUnmarkList b (j + 1)) := by
        funext i
        by_cases h1 : i = pSep + 1 + (j : ℤ)
        · subst i; rw [Function.update_self,
            show pSep + 1 + (j : ℤ) = pSep + ((j + 1 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [dupUnmarkList_length (by omega)]; omega),
            dupUnmarkList_getElem (by omega)]; simp
        · rw [Function.update_of_ne h1]
          by_cases hlt : i < pSep
          · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
          · by_cases hlt2 : i < pSep + ((2 * b + 2 : ℕ) : ℤ)
            · set u := (i - pSep).toNat
              have hne : u ≠ j + 1 := by intro hc; apply h1; omega
              rw [show i = pSep + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by rw [dupUnmarkList_length (by omega)]; omega),
                tapePatch_apply_of_mem _ _ _ (by rw [dupUnmarkList_length (by omega)]; omega),
                dupUnmarkList_getElem (by omega), dupUnmarkList_getElem (by omega)]
              by_cases hu0 : u = 0
              · simp [hu0]
              · by_cases huj : u ≤ j
                · simp [hu0, huj, show u ≤ j + 1 by omega]
                · simp [hu0, huj, show ¬ (u ≤ j + 1) by omega]
            · rw [tapePatch_apply_of_ge _ _ _ (by rw [dupUnmarkList_length (by omega)]; omega),
                tapePatch_apply_of_ge _ _ _ (by rw [dupUnmarkList_length (by omega)]; omega)]
      have hw : (SymProg.write (.tok .uOne false) .left).Runs
          (tapePatch T pSep (dupUnmarkList b j)) (pSep + 1 + (j : ℤ))
          (tapePatch T pSep (dupUnmarkList b (j + 1))) (pSep + 1 + ((j + 1 : ℕ) : ℤ))
          pSep hi 1 := by
        have hw' := SymProg.runs_write (.tok .uOne false) .left
          (tapePatch T pSep (dupUnmarkList b j)) (pSep + 1 + (j : ℤ))
        simp only [KTMShift.delta_left, hUpd,
          show pSep + 1 + (j : ℤ) + 1 = pSep + 1 + ((j + 1 : ℕ) : ℤ) by omega] at hw'
        exact hw'.mono_band (by omega) (by simp [hi]; omega)
      have hRest := ih (by omega)
      rw [show b - r = j + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.sym .argMark)) _ (by rw [hcell]; simp) hw hRest
      rw [show 1 + (2 * r + 1) + 1 = 2 * (r + 1) + 1 by omega] at hcomb
      exact hcomb.mono_band (by omega) (by simp [hi]; omega)
  have hB3 := hUnm b (le_refl b)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hB3
  have hFinEq : dupUnmarkList b b = finL := by
    simp only [dupUnmarkList, finL, Nat.sub_self, List.replicate_zero, List.append_nil,
      List.append_assoc, List.replicate_append_replicate, show b + b = 2 * b by omega]
  rw [hFinEq] at hB3
  have hB4 : (SymProg.scanL (symEq (.sym .idxSep))).Runs (tapePatch T pSep finL)
      (pSep + 1 + (b : ℤ)) (tapePatch T pSep finL) pSep pSep hi (b + 2) := by
    have hr := SymProg.runs_scanL (symEq (.sym .idxSep)) (tapePatch T pSep finL)
      (pSep + 1 + (b : ℤ)) (b + 1)
      (fun q hq => by
        rw [show pSep + 1 + (b : ℤ) - (q : ℤ) = pSep + ((b + 1 - q : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp [finL]; omega), hfin_get (b + 1 - q) (by omega)]
        have hpos : b + 1 - q ≠ 0 := by omega
        split_ifs <;> first | omega | simp)
      (by rw [show pSep + 1 + (b : ℤ) - ((b + 1 : ℕ) : ℤ) = pSep + ((0 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp [finL]), hfin_get 0 (by omega)]; simp)
    rw [show pSep + 1 + (b : ℤ) - ((b + 1 : ℕ) : ℤ) = pSep by omega] at hr
    exact hr.mono_band (le_refl _) (by simp [hi]; omega)
  have hdBack1_le : dBack1 ≤ 2 * b + 1 := by omega
  have hmul : (b + 2) * (2 * b + 12) = b * (2 * b + 8) + 8 * b + 24 := by ring
  exact ⟨_, by omega,
    hI1.seq (hI2.seq (hI3.seq (hI4.seq (hI5.seq (hL.seq (hmQ.seq (hDrop.seq
      (hB1.seq (hB2.seq (hB3.seq hB4))))))))))⟩

/-! ### Part 3: Verification of `absorbIdxSepKeep` and `absorbIdxSepDrop` -/

private def sepIdxList (off k : ℕ) : List MCAlpha :=
  [.sym .idxStart] ++ List.replicate off (.tok .uOne false) ++
    [.sym .idxSep] ++ List.replicate k (.tok .uOne false) ++ [.sym .idxEnd]

private theorem sepIdxList_length (off k : ℕ) : (sepIdxList off k).length = off + k + 3 := by
  simp [sepIdxList]; omega

private theorem sepIdxList_getElem {off k u : ℕ} (hu : u < (sepIdxList off k).length) :
    (sepIdxList off k)[u]'hu =
      if u = 0 then .sym .idxStart
      else if u ≤ off then .tok .uOne false
      else if u = off + 1 then .sym .idxSep
      else if u ≤ off + 1 + k then .tok .uOne false
      else .sym .idxEnd := by
  have hu' : u < off + k + 3 := by rw [sepIdxList_length] at hu; exact hu
  cases u with
  | zero => simp [sepIdxList]
  | succ u' =>
    simp only [sepIdxList, List.cons_append, List.nil_append, List.append_assoc,
      List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : u' < off
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      simp [show u' + 1 ≤ off by omega]
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
      have h1' : ¬ (u' + 1 ≤ off) := by omega
      by_cases h2 : u' - off = 0
      · simp only [h2, List.getElem_cons_zero]
        simp [show u' + 1 = off + 1 by omega]
      · obtain ⟨v, hv⟩ : ∃ v, u' - off = v + 1 := ⟨u' - off - 1, by omega⟩
        simp only [hv, List.getElem_cons_succ]
        by_cases h3 : v < k
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          simp [h1', show u' ≠ off by omega, show u' + 1 ≤ off + 1 + k by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [h1', show u' ≠ off by omega, show ¬ (u' + 1 ≤ off + 1 + k) by omega]

theorem runs_absorbIdxSepKeep {T : ℤ → MCAlpha} {pStart : ℤ} {off k : ℕ} (hk : 1 ≤ k) :
    let initL := [MCAlpha.sym .idxStart] ++ List.replicate off (.tok .uOne false) ++
      [.sym .idxSep] ++ List.replicate k (.tok .uOne false) ++ [.sym .idxEnd]
    let finL := [MCAlpha.sym .idxStart] ++ List.replicate (off + k) (.tok .uOne false) ++
      [.sym .idxSep, .sym .idxEnd]
    let pSep := pStart + 1 + (off : ℤ)
    let pSep' := pStart + 1 + ((off + k : ℕ) : ℤ)
    absorbIdxSepKeep.Runs (tapePatch T pStart initL) pSep (tapePatch T pStart finL) pSep'
      pStart (pStart + 2 + (off : ℤ) + (k : ℤ)) (k + 4) := by
  dsimp only
  set pSep := pStart + 1 + (off : ℤ)
  set pSep' := pStart + 1 + ((off + k : ℕ) : ℤ)
  set hi := pStart + 2 + (off : ℤ) + (k : ℤ)
  have hinitEq : [MCAlpha.sym .idxStart] ++ List.replicate off (.tok .uOne false) ++
      [.sym .idxSep] ++ List.replicate k (.tok .uOne false) ++ [.sym .idxEnd] =
      sepIdxList off k := rfl
  have hfinEq : [MCAlpha.sym .idxStart] ++ List.replicate (off + k) (.tok .uOne false) ++
      [.sym .idxSep, .sym .idxEnd] = sepIdxList (off + k) 0 := by
    simp [sepIdxList]
  rw [hinitEq, hfinEq]
  set T1 := Function.update (tapePatch T pStart (sepIdxList off k)) pSep (.tok .uOne false)
  have h1 : (SymProg.write (.tok .uOne false) .left).Runs (tapePatch T pStart (sepIdxList off k))
      pSep T1 (pSep + 1) pStart hi 1 := by
    have hw := SymProg.runs_write (.tok .uOne false) .left (tapePatch T pStart (sepIdxList off k))
      pSep
    simp only [KTMShift.delta_left] at hw
    exact hw.mono_band (by simp [pSep]; omega) (by simp [pSep, hi]; omega)
  have h2 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs T1 (pSep + 1) T1 hi pStart hi (k + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .idxEnd)) T1 (pSep + 1) k
      (fun q hq => by
        dsimp only [T1]; rw [Function.update_of_ne (by omega),
          show pSep + 1 + (q : ℤ) = pStart + ((off + 2 + q : ℕ) : ℤ) by simp [pSep]; omega,
          tapePatch_apply_of_mem _ _ _ (by rw [sepIdxList_length]; omega), sepIdxList_getElem]
        have hle : off + 2 + q ≤ off + 1 + k := by omega
        split_ifs <;> first | omega | simp)
      (by dsimp only [T1]; rw [Function.update_of_ne (by omega),
            show pSep + 1 + (k : ℤ) = pStart + ((off + k + 2 : ℕ) : ℤ) by simp [pSep]; omega,
            tapePatch_apply_of_mem _ _ _ (by rw [sepIdxList_length]; omega), sepIdxList_getElem]
          split_ifs <;> first | contradiction | omega | simp)
    rw [show pSep + 1 + (k : ℤ) = hi by simp [pSep, hi]; omega] at hr
    exact hr.mono_band (by simp [pSep]; omega) (le_refl _)
  have h3 : (SymProg.move .right).Runs T1 hi T1 pSep' pStart hi 1 := by
    have hm := SymProg.runs_move .right T1 hi
    simp only [KTMShift.delta_right, show hi + -1 = pSep' by simp [hi, pSep']; omega] at hm
    exact hm.mono_band (by simp [pSep']; omega) (by simp [hi, pSep']; omega)
  have hFinT : Function.update T1 pSep' (.sym .idxSep) =
      tapePatch T pStart (sepIdxList (off + k) 0) := by
    funext i; dsimp only [T1]
    by_cases h1' : i = pSep'
    · subst i; rw [Function.update_self,
        show pSep' = pStart + ((off + k + 1 : ℕ) : ℤ) by simp [pSep']; omega,
        tapePatch_apply_of_mem _ _ _ (by rw [sepIdxList_length]; omega), sepIdxList_getElem]; simp
    · rw [Function.update_of_ne h1']
      by_cases h2' : i = pSep
      · subst i; rw [Function.update_self,
          show pSep = pStart + ((off + 1 : ℕ) : ℤ) by simp [pSep]; omega,
          tapePatch_apply_of_mem _ _ _ (by rw [sepIdxList_length]; omega), sepIdxList_getElem]
        simp [show off + 1 ≤ off + k by omega]
      · rw [Function.update_of_ne h2']
        by_cases hlt : i < pStart
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hlt2 : i < pStart + ((off + k + 3 : ℕ) : ℤ)
          · set u := (i - pStart).toNat
            have hne1 : u ≠ off + 1 := by intro hc; apply h2'; simp [pSep]; omega
            have hne2 : u ≠ off + k + 1 := by intro hc; apply h1'; simp [pSep']; omega
            rw [show i = pStart + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [sepIdxList_length]; omega),
              tapePatch_apply_of_mem _ _ _ (by rw [sepIdxList_length]; omega),
              sepIdxList_getElem, sepIdxList_getElem]
            by_cases hu0 : u = 0
            · simp [hu0]
            · by_cases huo : u ≤ off
              · simp [hu0, huo, show u ≤ off + k by omega]
              · by_cases huk : u ≤ off + 1 + k
                · simp [hu0, huo, hne1, huk, show u ≤ off + k by omega]
                · simp [hu0, huo, hne1, hne2, huk, show ¬ (u ≤ off + k) by omega,
                    show ¬ (u ≤ off + k + 1) by omega]
          · rw [tapePatch_apply_of_ge _ _ _ (by rw [sepIdxList_length]; omega),
              tapePatch_apply_of_ge _ _ _ (by rw [sepIdxList_length]; omega)]
  have h4 : (SymProg.write (.sym .idxSep) .stay).Runs T1 pSep'
      (tapePatch T pStart (sepIdxList (off + k) 0)) pSep' pStart hi 1 := by
    have hw := SymProg.runs_write (.sym .idxSep) .stay T1 pSep'
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hFinT] at hw
    exact hw.mono_band (by simp [pSep']; omega) (by simp [pSep', hi]; omega)
  have hcomb := h1.seq (h2.seq (h3.seq h4))
  rw [show 1 + (k + 1 + (1 + 1)) = k + 4 by omega] at hcomb
  exact hcomb

theorem runs_absorbIdxSepDrop {T : ℤ → MCAlpha} {pStart : ℤ} {off k : ℕ}
    (hbl : ∀ i : ℤ, pStart ≤ i → T i = MCAlpha.blank) :
    let initL := [MCAlpha.sym .idxStart] ++ List.replicate off (.tok .uOne false) ++
      [.sym .idxSep] ++ List.replicate k (.tok .uOne false) ++ [.sym .idxEnd]
    let finL := [MCAlpha.sym .idxStart] ++ List.replicate (off + k) (.tok .uOne false) ++
      [.sym .idxEnd]
    let pSep := pStart + 1 + (off : ℤ)
    ∃ t ≤ off + 2 * k + 10,
      absorbIdxSepDrop.Runs (tapePatch T pStart initL) pSep (tapePatch T pStart finL) pStart
        pStart (pStart + 2 + (off : ℤ) + (k : ℤ)) t := by
  dsimp only
  set pSep := pStart + 1 + (off : ℤ)
  set hi := pStart + 2 + (off : ℤ) + (k : ℤ)
  set finL := [MCAlpha.sym .idxStart] ++ List.replicate (off + k) (.tok .uOne false) ++
    [.sym .idxEnd]
  have hinitEq : [MCAlpha.sym .idxStart] ++ List.replicate off (.tok .uOne false) ++
      [.sym .idxSep] ++ List.replicate k (.tok .uOne false) ++ [.sym .idxEnd] =
      sepIdxList off k := rfl
  rw [hinitEq]
  have hfin_get (u : ℕ) (hu : u < off + k + 2) :
      finL[u]'(by simp [finL]; omega) =
        if u = 0 then .sym .idxStart else if u ≤
          off + k then .tok .uOne false else .sym .idxEnd := by
    cases u with
    | zero => simp [finL]
    | succ u' =>
      simp only [finL, List.cons_append, List.nil_append, List.getElem_cons_succ,
        Nat.add_one_ne_zero, ↓reduceIte]
      by_cases h1 : u' < off + k
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show u' + 1 ≤ off + k by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [show ¬ (u' + 1 ≤ off + k) by omega]
  have hm0 : (SymProg.move .left).Runs (tapePatch T pStart (sepIdxList off k)) pSep
      (tapePatch T pStart (sepIdxList off k)) (pSep + 1) pStart hi 1 := by
    have hm := SymProg.runs_move .left (tapePatch T pStart (sepIdxList off k)) pSep
    simp only [KTMShift.delta_left] at hm
    exact hm.mono_band (by simp [pSep]; omega) (by simp [pSep, hi]; omega)
  have hDrop : ∃ tD ≤ k + 7,
      (SymProg.ite (symEq (.sym .idxEnd))
        ((SymProg.write MCAlpha.blank .right).seq <| SymProg.write (.sym .idxEnd) .stay)
        ((SymProg.move .right).seq <| (SymProg.write (.tok .uOne false) .left).seq <|
         (SymProg.scanR (symEq (.sym .idxEnd))).seq <| (SymProg.move .right).seq <|
         (SymProg.write (.sym .idxEnd) .left).seq <| SymProg.write MCAlpha.blank .right)).Runs
        (tapePatch T pStart (sepIdxList off k)) (pSep + 1) (tapePatch T pStart finL)
        (pStart + 1 + ((off + k : ℕ) : ℤ)) pStart hi tD := by
    by_cases hk0 : k = 0
    · subst hk0
      have hcell : tapePatch T pStart (sepIdxList off 0) (pSep + 1) = .sym .idxEnd := by
        rw [show pSep + 1 = pStart + ((off + 2 : ℕ) : ℤ) by simp [pSep]; omega,
          tapePatch_apply_of_mem _ _ _ (by rw [sepIdxList_length]; omega), sepIdxList_getElem]; simp
      set Z1 := Function.update (tapePatch T pStart (sepIdxList off 0)) (pSep + 1) MCAlpha.blank
      have hz1 : (SymProg.write MCAlpha.blank .right).Runs (tapePatch T pStart (sepIdxList off 0))
          (pSep + 1) Z1 pSep pStart hi 1 := by
        have hw := SymProg.runs_write MCAlpha.blank .right (tapePatch T pStart (sepIdxList off 0))
          (pSep + 1)
        simp only [KTMShift.delta_right, show pSep + 1 + -1 = pSep by omega] at hw
        exact hw.mono_band (by simp [pSep]; omega) (by simp [pSep, hi]; omega)
      have hZ2eq : Function.update Z1 pSep (.sym .idxEnd) = tapePatch T pStart finL := by
        funext i; dsimp only [Z1]
        by_cases h1 : i = pSep
        · subst i; rw [Function.update_self,
            show pSep = pStart + ((off + 1 : ℕ) : ℤ) by simp [pSep]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp [finL]), hfin_get (off + 1) (by omega)]; simp
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = pSep + 1
          · subst i; rw [Function.update_self,
              tapePatch_apply_of_ge _ _ _ (by simp [finL, pSep]; omega),
              hbl _ (by simp [pSep]; omega)]
          · rw [Function.update_of_ne h2]
            by_cases hlt : i < pStart
            · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
            · by_cases hlt2 : i < pSep
              · set u := (i - pStart).toNat
                rw [show i = pStart + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _
                    (by rw [sepIdxList_length]; simp [pSep] at hlt2; omega),
                  tapePatch_apply_of_mem _ _ _ (by simp [finL, pSep] at hlt2 ⊢; omega),
                  sepIdxList_getElem, hfin_get u (by simp [pSep] at hlt2; omega)]
                by_cases hu0 : u = 0 <;> simp [hu0, show u ≤ off by simp [pSep] at hlt2; omega]
              · rw [tapePatch_apply_of_ge _ _ _
                    (by rw [sepIdxList_length]; simp [pSep] at h1 h2 hlt2 ⊢; omega),
                  tapePatch_apply_of_ge _ _ _ (by simp [finL, pSep] at h1 h2 hlt2 ⊢; omega)]
      have hz2 : (SymProg.write (.sym .idxEnd) .stay).Runs Z1 pSep (tapePatch T pStart finL)
          (pStart + 1 + ((off + 0 : ℕ) : ℤ)) pStart hi 1 := by
        have hw := SymProg.runs_write (.sym .idxEnd) .stay Z1 pSep
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hZ2eq] at hw
        rw [show pSep = pStart + 1 + ((off + 0 : ℕ) : ℤ) by simp [pSep]] at hw
        exact hw.mono_band (by omega) (by simp [hi])
      have hI := SymProg.runs_ite_true (symEq (.sym .idxEnd)) _
        ((SymProg.move .right).seq <| (SymProg.write (.tok .uOne false) .left).seq <|
         (SymProg.scanR (symEq (.sym .idxEnd))).seq <| (SymProg.move .right).seq <|
         (SymProg.write (.sym .idxEnd) .left).seq <| SymProg.write MCAlpha.blank .right)
        (by rw [hcell]; simp) (hz1.seq hz2)
      exact ⟨_, by omega, hI.mono_band (by simp [pSep]; omega) (by simp [pSep, hi]; omega)⟩
    · have hkPos : 1 ≤ k := by omega
      have hcell : tapePatch T pStart (sepIdxList off k) (pSep + 1) = .tok .uOne false := by
        rw [show pSep + 1 = pStart + ((off + 2 : ℕ) : ℤ) by simp [pSep]; omega,
          tapePatch_apply_of_mem _ _ _ (by rw [sepIdxList_length]; omega), sepIdxList_getElem]
        simp [show off + 2 ≤ off + 1 + k by omega]
      have hz1 : (SymProg.move .right).Runs (tapePatch T pStart (sepIdxList off k)) (pSep + 1)
          (tapePatch T pStart (sepIdxList off k)) pSep pStart hi 1 := by
        have hm := SymProg.runs_move .right (tapePatch T pStart (sepIdxList off k)) (pSep + 1)
        simp only [KTMShift.delta_right, show pSep + 1 + -1 = pSep by omega] at hm
        exact hm.mono_band (by simp [pSep]; omega) (by simp [pSep, hi]; omega)
      set Z1 := Function.update (tapePatch T pStart (sepIdxList off k)) pSep (.tok .uOne false)
      have hz2 : (SymProg.write (.tok .uOne false) .left).Runs
          (tapePatch T pStart (sepIdxList off k)) pSep Z1 (pSep + 1) pStart hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left
          (tapePatch T pStart (sepIdxList off k)) pSep
        simp only [KTMShift.delta_left] at hw
        exact hw.mono_band (by simp [pSep]; omega) (by simp [pSep, hi]; omega)
      have hz3 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs Z1 (pSep + 1) Z1 hi pStart hi
          (k + 1) := by
        have hr := SymProg.runs_scanR (symEq (.sym .idxEnd)) Z1 (pSep + 1) k
          (fun q hq => by
            dsimp only [Z1]; rw [Function.update_of_ne (by omega),
              show pSep + 1 + (q : ℤ) = pStart + ((off + 2 + q : ℕ) : ℤ) by simp [pSep]; omega,
              tapePatch_apply_of_mem _ _ _ (by rw [sepIdxList_length]; omega), sepIdxList_getElem]
            have hle : off + 2 + q ≤ off + 1 + k := by omega
            split_ifs <;> first | omega | simp)
          (by dsimp only [Z1]; rw [Function.update_of_ne (by omega),
                show pSep + 1 + (k : ℤ) = pStart + ((off + k + 2 : ℕ) : ℤ) by simp [pSep]; omega,
                tapePatch_apply_of_mem _ _ _ (by rw [sepIdxList_length]; omega), sepIdxList_getElem]
              split_ifs <;> first | contradiction | omega | simp)
        rw [show pSep + 1 + (k : ℤ) = hi by simp [pSep, hi]; omega] at hr
        exact hr.mono_band (by simp [pSep]; omega) (le_refl _)
      have hz4 : (SymProg.move .right).Runs Z1 hi Z1 (hi - 1) pStart hi 1 := by
        have hm := SymProg.runs_move .right Z1 hi
        simp only [KTMShift.delta_right, show hi + -1 = hi - 1 by omega] at hm
        exact hm.mono_band (by simp [hi]; omega) (by omega)
      set Z2 := Function.update Z1 (hi - 1) (.sym .idxEnd)
      have hz5 : (SymProg.write (.sym .idxEnd) .left).Runs Z1 (hi - 1) Z2 hi pStart hi 1 := by
        have hw := SymProg.runs_write (.sym .idxEnd) .left Z1 (hi - 1)
        simp only [KTMShift.delta_left, show hi - 1 + 1 = hi by omega] at hw
        exact hw.mono_band (by simp [hi]; omega) (by omega)
      have hZ3eq : Function.update Z2 hi MCAlpha.blank = tapePatch T pStart finL := by
        funext i; dsimp only [Z2, Z1]
        by_cases h1 : i = hi
        · subst i; rw [Function.update_self,
            tapePatch_apply_of_ge _ _ _ (by simp [finL, hi]; omega), hbl _ (by simp [hi]; omega)]
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = hi - 1
          · subst i; rw [Function.update_self,
              show hi - 1 = pStart + ((off + k + 1 : ℕ) : ℤ) by simp [hi]; omega,
              tapePatch_apply_of_mem _ _ _ (by simp [finL]), hfin_get (off + k +
                1) (by omega)]; simp
          · rw [Function.update_of_ne h2]
            by_cases h3 : i = pSep
            · subst i; rw [Function.update_self,
                show pSep = pStart + ((off + 1 : ℕ) : ℤ) by simp [pSep]; omega,
                tapePatch_apply_of_mem _ _ _ (by simp [finL]; omega),
                hfin_get (off + 1) (by omega)]; simp [show off + 1 ≤ off + k by omega]
            · rw [Function.update_of_ne h3]
              by_cases hlt : i < pStart
              · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
              · by_cases hlt2 : i < hi - 1
                · set u := (i - pStart).toNat
                  have hne : u ≠ off + 1 := by intro hc; apply h3; simp [pSep]; omega
                  rw [show i = pStart + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _
                      (by rw [sepIdxList_length]; simp [hi] at hlt2; omega),
                    tapePatch_apply_of_mem _ _ _ (by simp [finL, hi] at hlt2 ⊢; omega),
                    sepIdxList_getElem, hfin_get u (by simp [hi] at hlt2; omega)]
                  have hule : u ≤ off + k := by simp [hi] at hlt2; omega
                  by_cases hu0 : u = 0
                  · simp [hu0]
                  · by_cases huo : u ≤ off
                    · simp [hu0, huo, hule]
                    · simp [hu0, huo, hne, hule, show u ≤ off + 1 + k by omega]
                · rw [tapePatch_apply_of_ge _ _ _
                      (by rw [sepIdxList_length]; simp [hi] at h1 h2 hlt2 ⊢; omega),
                    tapePatch_apply_of_ge _ _ _ (by simp [finL, hi] at h1 h2 hlt2 ⊢; omega)]
      have hz6 : (SymProg.write MCAlpha.blank .right).Runs Z2 hi (tapePatch T pStart finL)
          (pStart + 1 + ((off + k : ℕ) : ℤ)) pStart hi 1 := by
        have hw := SymProg.runs_write MCAlpha.blank .right Z2 hi
        simp only [KTMShift.delta_right, hZ3eq,
          show hi + -1 = pStart + 1 + ((off + k : ℕ) : ℤ) by simp [hi]; omega] at hw
        exact hw.mono_band (by simp [hi]; omega) (by simp [hi]; omega)
      have hI := SymProg.runs_ite_false (symEq (.sym .idxEnd))
        ((SymProg.write MCAlpha.blank .right).seq <| SymProg.write (.sym .idxEnd) .stay) _
        (by rw [hcell]; simp) (hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq hz6)))))
      exact ⟨_, by omega, hI.mono_band (by simp [pSep]; omega) (by simp [pSep, hi]; omega)⟩
  obtain ⟨tD, htD, hD⟩ := hDrop
  have hBack : (SymProg.scanL (symEq (.sym .idxStart))).Runs (tapePatch T pStart finL)
      (pStart + 1 + ((off + k : ℕ) : ℤ)) (tapePatch T pStart finL) pStart pStart hi
      (off + k + 2) := by
    have hr := SymProg.runs_scanL (symEq (.sym .idxStart)) (tapePatch T pStart finL)
      (pStart + 1 + ((off + k : ℕ) : ℤ)) (off + k + 1)
      (fun q hq => by
        rw [show pStart + 1 + ((off + k : ℕ) : ℤ) - (q : ℤ) =
              pStart + ((off + k + 1 - q : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp [finL]; omega),
          hfin_get (off + k + 1 - q) (by omega)]
        have hpos : off + k + 1 - q ≠ 0 := by omega
        split_ifs <;> first | omega | simp)
      (by rw [show pStart + 1 + ((off + k : ℕ) : ℤ) - ((off + k + 1 : ℕ) : ℤ) =
                pStart + ((0 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp [finL]), hfin_get 0 (by omega)]; simp)
    rw [show pStart + 1 + ((off + k : ℕ) : ℤ) - ((off + k + 1 : ℕ) : ℤ) = pStart by omega] at hr
    exact hr.mono_band (le_refl _) (by simp [hi]; omega)
  exact ⟨_, by omega, hm0.seq (hD.seq hBack)⟩

end Papers.arxiv_2502_12939
