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

public import Papers.arxiv_2502_12939.ModelCheckingVarCopy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uncapped Unary Multiplication (`ModelCheckingIdxMul`)

This module provides the uncapped unary multiplication subroutine used to compute
`literalIndex τ m l` during Algorithm 1's relational-atom evaluation (`ModelCheckingIdx`):

* `mulSuffixByDom`: multiplies `[prefIdx, .idxSep, uOne^cur, .idxEnd]` in-place to
  `[prefIdx, .idxSep, uOne^(cur * m), .idxEnd]` for any `cur ≥ 0` and `m ≥ 1` (including `cur = 0`
  and `m = 1`), preserving the header and runtime environment.
* Geometric-series bounds (`sum_pow_le_two_mul_pow_add`, `arity_mul_le_pow_add`) keeping total
  relation-offset and Horner-rule work strictly `O(n · (n + q · m))`.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Geometric-Series Arithmetic Bounds -/

theorem sum_pow_le_two_mul_pow_add (m k : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range k, m ^ (j + 1)) ≤ 2 * m ^ k + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have hm2 : 2 ≤ m := by omega
      have hpow : m ^ (k + 1) = m * m ^ k := by rw [pow_succ, mul_comm]
      have hmul : 2 * m ^ k + m ^ (k + 1) ≤ 2 * m ^ (k + 1) := by
        rw [hpow]
        have : 2 * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right (m ^ k) hm2
        omega
      omega

theorem arity_mul_le_pow_add (m k : ℕ) (hm : 1 ≤ m) : k * m ≤ m ^ max k 1 + k := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hm2 : 2 ≤ m := by omega
    cases k with
    | zero => simp
    | succ k' =>
      have hle : k' + 1 ≤ m ^ k' := by
        induction k' with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          have h1 : (n + 1) * 2 ≤ m ^ n * m := Nat.mul_le_mul ih hm2
          omega
      have hmax : max (k' + 1) 1 = k' + 1 := by omega
      rw [hmax]
      have h1 : (k' + 1) * m ≤ m ^ k' * m := Nat.mul_le_mul_right m hle
      rw [pow_succ]; omega

/-! ### Part 2: Program Definitions -/

private def mulSuffixInner : SymProg MCAlpha :=
  (SymProg.write (.sym .copyMark) .left).seq <|
  (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
  (SymProg.write (.tok .uOne false) .left).seq <|
  (SymProg.write (.sym .idxEnd) .right).seq <|
  (SymProg.scanL (symEq (.sym .copyMark))).seq <|
  SymProg.write (.tok .uOne false) .left

private def mulSuffixOuter : SymProg MCAlpha :=
  (SymProg.write (.sym .argMark) .left).seq <|
  (SymProg.scanL (symEq (.tok .domStart false))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false)) mulSuffixInner).seq <|
  (SymProg.scanR (symEq (.sym .idxSep))).seq <|
  (SymProg.move .left).seq <|
  SymProg.scanR (fun g => !symEq (.sym .argMark) g)

private def mulSuffixCollapse : SymProg MCAlpha :=
  (SymProg.scanL (symEq (.sym .idxSep))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.sym .argMark))
    ((SymProg.write (.tok .uOne false) .left).seq <|
     (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
     (SymProg.move .right).seq <|
     (SymProg.write (.sym .idxEnd) .left).seq <|
     (SymProg.write MCAlpha.blank .right).seq <|
     (SymProg.scanL (symEq (.sym .idxSep))).seq <|
     (SymProg.move .left).seq <|
     SymProg.scanR (fun g => !symEq (.tok .uOne false) g))).seq <|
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
  SymProg.scanL (symEq (.sym .idxSep))

/-- Uncapped in-place unary multiplication `[.idxSep, uOne^cur, .idxEnd] ↦
[.idxSep, uOne^(cur * m), .idxEnd]` using `domStart, uOne^m` in the header, starting and ending at
`.idxSep`. Works for all `cur ≥ 0` and `m ≥ 1`. -/
def mulSuffixByDom : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
  (SymProg.write (.sym .qStart) .left).seq <|
  (SymProg.write (.sym .idxEnd) .right).seq <|
  (SymProg.scanL (symEq (.sym .idxSep))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false)) mulSuffixOuter).seq <|
  mulSuffixCollapse

/-! ### Part 3: Verification of `mulSuffixByDom` -/

private def mulSufList (cur aDone prod : ℕ) : List MCAlpha :=
  [.sym .idxSep] ++ List.replicate aDone (.sym .argMark) ++
    List.replicate (cur - aDone) (.tok .uOne false) ++
    [.sym .qStart] ++ List.replicate prod (.tok .uOne false) ++ [.sym .idxEnd]

private theorem mulSufList_length {cur aDone prod : ℕ} (ha : aDone ≤ cur) :
    (mulSufList cur aDone prod).length = cur + prod + 3 := by
  simp [mulSufList]; omega

private theorem mulSufList_getElem {cur aDone prod k : ℕ} (ha : aDone ≤ cur)
    (hk : k < (mulSufList cur aDone prod).length) :
    (mulSufList cur aDone prod)[k]'hk =
      if k = 0 then .sym .idxSep
      else if k ≤ aDone then .sym .argMark
      else if k ≤ cur then .tok .uOne false
      else if k = cur + 1 then .sym .qStart
      else if k ≤ cur + 1 + prod then .tok .uOne false
      else .sym .idxEnd := by
  have hk' : k < cur + prod + 3 := by rw [mulSufList_length ha] at hk; exact hk
  cases k with
  | zero => simp [mulSufList]
  | succ k' =>
    simp only [mulSufList, List.cons_append, List.nil_append, List.append_assoc,
      List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < aDone
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show k' + 1 ≤ aDone by omega]
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
      by_cases h2 : k' < cur
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show ¬ (k' + 1 ≤ aDone) by omega, show k' + 1 ≤ cur by omega]
      · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
        by_cases h3 : k' = cur
        · have hz : k' - aDone - (cur - aDone) = 0 := by omega
          simp only [hz, List.getElem_cons_zero]
          simp only [show ¬ (k' + 1 ≤ aDone) by omega, show ¬ (k' + 1 ≤ cur) by omega, ↓reduceIte]
          simp [show k' + 1 = cur + 1 by omega]
        · obtain ⟨v, hv⟩ : ∃ v, k' - aDone - (cur - aDone) = v + 1 :=
            ⟨k' - aDone - (cur - aDone) - 1, by omega⟩
          simp only [hv, List.getElem_cons_succ]
          by_cases h4 : v < prod
          · rw [List.getElem_append_left (by simp [h4]), List.getElem_replicate]
            simp [show ¬ (k' + 1 ≤ aDone) by omega, show ¬ (k' + 1 ≤ cur) by omega,
              h3, show k' + 1 ≤ cur + 1 + prod by omega]
          · rw [List.getElem_append_right (by simp; omega)]
            simp [show ¬ (k' + 1 ≤ aDone) by omega, show ¬ (k' + 1 ≤ cur) by omega,
              h3, show ¬ (k' + 1 ≤ cur + 1 + prod) by omega]

private def colSufList (cur done prod : ℕ) : List MCAlpha :=
  [.sym .idxSep] ++ List.replicate done (.tok .uOne false) ++
    List.replicate (cur - done) (.sym .argMark) ++
    [.sym .qStart] ++ List.replicate (prod - done) (.tok .uOne false) ++ [.sym .idxEnd]

private theorem colSufList_length {cur done prod : ℕ} (hd : done ≤ cur) (hp : done ≤ prod) :
    (colSufList cur done prod).length = cur + (prod - done) + 3 := by
  simp [colSufList]; omega

private theorem colSufList_getElem {cur done prod k : ℕ} (hd : done ≤ cur) (hp : done ≤ prod)
    (hk : k < (colSufList cur done prod).length) :
    (colSufList cur done prod)[k]'hk =
      if k = 0 then .sym .idxSep
      else if k ≤ done then .tok .uOne false
      else if k ≤ cur then .sym .argMark
      else if k = cur + 1 then .sym .qStart
      else if k ≤ cur + 1 + (prod - done) then .tok .uOne false
      else .sym .idxEnd := by
  have hk' : k < cur + (prod - done) + 3 := by rw [colSufList_length hd hp] at hk; exact hk
  cases k with
  | zero => simp [colSufList]
  | succ k' =>
    simp only [colSufList, List.cons_append, List.nil_append, List.append_assoc,
      List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < done
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show k' + 1 ≤ done by omega]
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
      by_cases h2 : k' < cur
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show ¬ (k' + 1 ≤ done) by omega, show k' + 1 ≤ cur by omega]
      · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
        by_cases h3 : k' = cur
        · have hz : k' - done - (cur - done) = 0 := by omega
          simp only [hz, List.getElem_cons_zero]
          simp only [show ¬ (k' + 1 ≤ done) by omega, show ¬ (k' + 1 ≤ cur) by omega, ↓reduceIte]
          simp [show k' + 1 = cur + 1 by omega]
        · obtain ⟨v, hv⟩ : ∃ v, k' - done - (cur - done) = v + 1 :=
            ⟨k' - done - (cur - done) - 1, by omega⟩
          simp only [hv, List.getElem_cons_succ]
          by_cases h4 : v < prod - done
          · rw [List.getElem_append_left (by simp [h4]), List.getElem_replicate]
            simp [show ¬ (k' + 1 ≤ done) by omega, show ¬ (k' + 1 ≤ cur) by omega,
              h3, show k' + 1 ≤ cur + 1 + (prod - done) by omega]
          · rw [List.getElem_append_right (by simp; omega)]
            simp [show ¬ (k' + 1 ≤ done) by omega, show ¬ (k' + 1 ≤ cur) by omega,
              h3, show ¬ (k' + 1 ≤ cur + 1 + (prod - done)) by omega]

private theorem runs_mulSuffixCollapse {T : ℤ → MCAlpha} {pSep : ℤ} {cur prod : ℕ}
    (hcp : cur ≤ prod) (hbl : ∀ i : ℤ, pSep ≤ i → T i = MCAlpha.blank) :
    let hi := pSep + (cur : ℤ) + (prod : ℤ) + 2
    let finL := [MCAlpha.sym .idxSep] ++ List.replicate prod (.tok .uOne false) ++ [.sym .idxEnd]
    ∃ t ≤ (cur + 2) * (2 * (cur + prod + 3) + 12),
      mulSuffixCollapse.Runs
        (tapePatch T pSep (mulSufList cur cur prod)) (pSep + 1 + (cur : ℤ))
        (tapePatch T pSep finL) pSep pSep hi t := by
  dsimp only
  set hi := pSep + (cur : ℤ) + (prod : ℤ) + 2
  set finL := [MCAlpha.sym .idxSep] ++ List.replicate prod (.tok .uOne false) ++ [.sym .idxEnd]
  have hfinL_get (k : ℕ) (hk : k < prod + 2) :
      finL[k]'(by simp [finL]; omega) =
        if k = 0 then .sym .idxSep else if k ≤ prod then .tok .uOne false else .sym .idxEnd := by
    cases k with
    | zero => simp [finL]
    | succ k' =>
      simp only [finL, List.cons_append, List.nil_append, List.getElem_cons_succ,
        Nat.add_one_ne_zero, ↓reduceIte]
      by_cases h1 : k' < prod
      · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
        simp [show k' + 1 ≤ prod by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [show ¬ (k' + 1 ≤ prod) by omega]
  have hStartEq : mulSufList cur cur prod = colSufList cur 0 prod := by
    simp [mulSufList, colSufList]
  rw [hStartEq]
  have hs0 : (SymProg.scanL (symEq (.sym .idxSep))).Runs
      (tapePatch T pSep (colSufList cur 0 prod)) (pSep + 1 + (cur : ℤ))
      (tapePatch T pSep (colSufList cur 0 prod)) pSep pSep hi (cur + 2) := by
    have hr := SymProg.runs_scanL (symEq (.sym .idxSep))
      (tapePatch T pSep (colSufList cur 0 prod)) (pSep + 1 + (cur : ℤ)) (cur + 1)
      (fun q hq => by
        rw [show pSep + 1 + (cur : ℤ) - (q : ℤ) = pSep + ((cur + 1 - q : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _
            (by rw [colSufList_length (Nat.zero_le _) (Nat.zero_le _)]; omega),
          colSufList_getElem (Nat.zero_le _) (Nat.zero_le _)]
        split_ifs <;> first | omega | simp)
      (by rw [show pSep + 1 + (cur : ℤ) - ((cur + 1 : ℕ) : ℤ) = pSep + ((0 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _
            (by rw [colSufList_length (Nat.zero_le _) (Nat.zero_le _)]; omega),
            colSufList_getElem (Nat.zero_le _) (Nat.zero_le _)]; simp)
    rw [show pSep + 1 + (cur : ℤ) - ((cur + 1 : ℕ) : ℤ) = pSep by omega] at hr
    exact hr.mono_band (le_refl _) (by simp [hi]; omega)
  have hs1 : (SymProg.move .left).Runs (tapePatch T pSep (colSufList cur 0 prod)) pSep
      (tapePatch T pSep (colSufList cur 0 prod)) (pSep + 1) pSep hi 1 := by
    have hm := SymProg.runs_move .left (tapePatch T pSep (colSufList cur 0 prod)) pSep
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by simp [hi]; omega)
  have hLoop : ∀ (r : ℕ) (hr : r ≤ cur),
      let done := cur - r
      ∃ tL ≤ r * (2 * (cur + prod + 3) + 10) + 1,
        (SymProg.loop (symEq (.sym .argMark))
          ((SymProg.write (.tok .uOne false) .left).seq <|
           (SymProg.scanR (symEq (.sym .idxEnd))).seq <|
           (SymProg.move .right).seq <|
           (SymProg.write (.sym .idxEnd) .left).seq <|
           (SymProg.write MCAlpha.blank .right).seq <|
           (SymProg.scanL (symEq (.sym .idxSep))).seq <|
           (SymProg.move .left).seq <|
           SymProg.scanR (fun g => !symEq (.tok .uOne false) g))).Runs
          (tapePatch T pSep (colSufList cur done prod)) (pSep + 1 + (done : ℤ))
          (tapePatch T pSep (colSufList cur cur prod)) (pSep + 1 + (cur : ℤ)) pSep hi tL := by
    intro r
    induction r with
    | zero =>
      intro _; simp only [Nat.sub_zero, zero_mul, zero_add]
      have hcell : tapePatch T pSep (colSufList cur cur prod) (pSep + 1 + (cur : ℤ)) =
        .sym .qStart := by
        rw [show pSep + 1 + (cur : ℤ) = pSep + ((cur + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [colSufList_length (le_refl _) hcp]; omega),
          colSufList_getElem (le_refl _) hcp]
        simp only [Nat.add_one_ne_zero, show ¬ (cur + 1 ≤ cur) by omega, ↓reduceIte]
      exact ⟨1, le_refl 1, (SymProg.runs_loop_stop (symEq (.sym .argMark)) _ _ _
        (by rw [hcell]; simp)).mono_band (by omega) (by simp [hi]; omega)⟩
    | succ r ih =>
      intro hr; set done := cur - (r + 1); have hdl : done < cur := by omega
      have hdp : done < prod := by omega
      set T0 := tapePatch T pSep (colSufList cur done prod)
      have hcellA : T0 (pSep + 1 + (done : ℤ)) = .sym .argMark := by
        dsimp only [T0]
        rw [show pSep + 1 + (done : ℤ) = pSep + ((done + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [colSufList_length (by omega) (by omega)]; omega),
          colSufList_getElem (by omega) (by omega)]
        simp [show ¬ (done + 1 ≤ done) by omega, show done + 1 ≤ cur by omega]
      set T1 := Function.update T0 (pSep + 1 + (done : ℤ)) (.tok .uOne false)
      have h1 : (SymProg.write (.tok .uOne false) .left).Runs T0 (pSep + 1 + (done : ℤ)) T1
          (pSep + 1 + (done : ℤ) + 1) pSep hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left T0 (pSep + 1 + (done : ℤ))
        simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by simp [hi]; omega)
      set pE := pSep + ((cur + (prod - done) + 2 : ℕ) : ℤ)
      set dR := (pE - (pSep + 1 + (done : ℤ) + 1)).toNat
      have hdR : pSep + 1 + (done : ℤ) + 1 + (dR : ℤ) = pE := by simp [dR, pE]; omega
      have h2 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs T1 (pSep + 1 + (done : ℤ) + 1) T1 pE
          pSep hi (dR + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .idxEnd)) T1 (pSep + 1 + (done : ℤ) + 1) dR
          (fun q hq => by
            dsimp only [T1, T0]; rw [Function.update_of_ne (by omega),
              show pSep + 1 + (done : ℤ) + 1 + (q : ℤ) = pSep + ((done + 2 + q : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [colSufList_length (by omega) (by omega)]; omega),
              colSufList_getElem (by omega) (by omega)]
            have hle : done + 2 + q ≤ cur + 1 + (prod - done) := by simp [dR, pE] at hq; omega
            split_ifs <;> first | omega | simp)
          (by rw [hdR]; dsimp only [T1, T0]; rw [Function.update_of_ne (by simp [pE]; omega),
                tapePatch_apply_of_mem _ _ _
                  (by rw [colSufList_length (by omega) (by omega)]; omega),
                colSufList_getElem (by omega) (by omega)]
              split_ifs <;> first | contradiction | omega | simp)
        rw [hdR] at hr'; exact hr'.mono_band (by omega) (by simp [pE, hi]; omega)
      have h3 : (SymProg.move .right).Runs T1 pE T1 (pE - 1) pSep hi 1 := by
        have hm := SymProg.runs_move .right T1 pE
        simp only [KTMShift.delta_right, show pE + -1 = pE - 1 by omega] at hm
        exact hm.mono_band (by simp [pE]; omega) (by simp [pE, hi]; omega)
      set T2 := Function.update T1 (pE - 1) (.sym .idxEnd)
      have h4 : (SymProg.write (.sym .idxEnd) .left).Runs T1 (pE - 1) T2 pE pSep hi 1 := by
        have hw := SymProg.runs_write (.sym .idxEnd) .left T1 (pE - 1)
        simp only [KTMShift.delta_left, show pE - 1 + 1 = pE by omega] at hw
        exact hw.mono_band (by simp [pE]; omega) (by simp [pE, hi]; omega)
      have hT3eq : Function.update T2 pE MCAlpha.blank =
          tapePatch T pSep (colSufList cur (done + 1) prod) := by
        funext i; dsimp only [T2, T1, T0]
        by_cases hc1 : i = pE
        · subst i; rw [Function.update_self,
            tapePatch_apply_of_ge _ _ _
              (by rw [colSufList_length (by omega) (by omega)]; simp [pE]; omega),
            hbl _ (by simp [pE]; omega)]
        · rw [Function.update_of_ne hc1]
          by_cases hc2 : i = pE - 1
          · subst i; rw [Function.update_self,
              show pE - 1 = pSep + ((cur + (prod - (done + 1)) + 2 : ℕ) : ℤ) by simp [pE]; omega,
              tapePatch_apply_of_mem _ _ _ (by rw [colSufList_length (by omega) (by omega)]; omega),
              colSufList_getElem (by omega) (by omega)]
            split_ifs <;> first | contradiction | omega | rfl
          · rw [Function.update_of_ne hc2]
            by_cases hc3 : i = pSep + 1 + (done : ℤ)
            · subst i; rw [Function.update_self,
                show pSep + 1 + (done : ℤ) = pSep + ((done + 1 : ℕ) : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _
                  (by rw [colSufList_length (by omega) (by omega)]; omega),
                colSufList_getElem (by omega) (by omega)]; simp
            · rw [Function.update_of_ne hc3]
              by_cases hlt : i < pSep
              · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
              · by_cases hlt2 : i < pE - 1
                · set u := (i - pSep).toNat
                  have hneU : u ≠ done + 1 := by intro hc; apply hc3; omega
                  rw [show i = pSep + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _
                      (by rw [colSufList_length (by omega) (by omega)]; simp [pE] at hlt2; omega),
                    tapePatch_apply_of_mem _ _ _
                      (by rw [colSufList_length (by omega) (by omega)]; simp [pE] at hlt2; omega),
                    colSufList_getElem (by omega) (by omega),
                    colSufList_getElem (by omega) (by omega)]
                  have hule : u ≤ cur + 1 + (prod - (done + 1)) := by simp [pE] at hlt2; omega
                  by_cases hu0 : u = 0
                  · simp [hu0]
                  · by_cases huD : u ≤ done
                    · simp [hu0, huD, show u ≤ done + 1 by omega]
                    · by_cases huC : u ≤ cur
                      · simp [hu0, huD, show ¬ (u ≤ done + 1) by omega, huC]
                      · by_cases huQ : u = cur + 1
                        · rw [huQ]
                          simp [show ¬ (cur + 1 ≤ done) by omega,
                            show ¬ (cur + 1 ≤ done + 1) by omega]
                        · simp [hu0, huD, show ¬ (u ≤ done + 1) by omega, huC, huQ, hule,
                            show u ≤ cur + 1 + (prod - done) by omega]
                · rw [tapePatch_apply_of_ge (l := colSufList cur done prod) _ _
                        (by rw [colSufList_length (by omega)
                          (by omega)]; simp [pE] at hc1 hc2 hlt2 ⊢; omega),
                    tapePatch_apply_of_ge (l := colSufList cur (done + 1) prod) _ _
                        (by rw [colSufList_length (by omega)
                          (by omega)]; simp [pE] at hc1 hc2 hlt2 ⊢; omega)]
      set T3 := tapePatch T pSep (colSufList cur (done + 1) prod)
      have h5 : (SymProg.write MCAlpha.blank .right).Runs T2 pE T3 (pE - 1) pSep hi 1 := by
        have hw := SymProg.runs_write MCAlpha.blank .right T2 pE
        simp only [KTMShift.delta_right, hT3eq, show pE + -1 = pE - 1 by omega] at hw
        exact hw.mono_band (by simp [pE]; omega) (by simp [pE, hi]; omega)
      set dL := (pE - 1 - pSep).toNat
      have hdL : pE - 1 - (dL : ℤ) = pSep := by simp [dL, pE]; omega
      have h6 : (SymProg.scanL (symEq (.sym .idxSep))).Runs T3 (pE - 1) T3 pSep pSep hi (dL +
        1) := by
        have hr' := SymProg.runs_scanL (symEq (.sym .idxSep)) T3 (pE - 1) dL
          (fun q hq => by
            dsimp only [T3]
            rw [show pE - 1 - (q : ℤ) = pSep + ((dL - q : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _
                (by rw [colSufList_length (by omega) (by omega)]; simp [dL, pE]; omega),
              colSufList_getElem (by omega) (by omega)]
            have hpos : dL - q ≠ 0 := by omega
            split_ifs <;> first | omega | simp)
          (by rw [hdL]; dsimp only [T3]
              have h0 := tapePatch_apply_of_mem T pSep (colSufList cur (done + 1) prod) (k := 0)
                (by rw [colSufList_length (by omega) (by omega)]; omega)
              rw [colSufList_getElem (by omega) (by omega)] at h0
              simp only [Nat.cast_zero, add_zero, ↓reduceIte] at h0
              rw [h0]; simp)
        rw [hdL] at hr'; exact hr'.mono_band (le_refl _) (by simp [pE, hi]; omega)
      have h7 : (SymProg.move .left).Runs T3 pSep T3 (pSep + 1) pSep hi 1 := by
        have hm := SymProg.runs_move .left T3 pSep
        simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by simp [hi]; omega)
      have h8 : (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).Runs T3 (pSep + 1) T3
          (pSep + 1 + ((done + 1 : ℕ) : ℤ)) pSep hi (done + 2) := by
        have hr' := SymProg.runs_scanR (fun g => !symEq (.tok .uOne false) g) T3 (pSep + 1) (done +
          1)
          (fun q hq => by
            dsimp only [T3]
            rw [show pSep + 1 + (q : ℤ) = pSep + ((q + 1 : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [colSufList_length (by omega) (by omega)]; omega),
              colSufList_getElem (by omega) (by omega)]
            simp [show q + 1 ≤ done + 1 by omega])
          (by dsimp only [T3]
              rw [show pSep + 1 + ((done + 1 : ℕ) : ℤ) = pSep + ((done + 2 : ℕ) : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _
                  (by rw [colSufList_length (by omega) (by omega)]; omega),
                colSufList_getElem (by omega) (by omega)]
              have hne : ¬ (done + 2 ≤ done + 1) := by omega
              by_cases hc : done + 2 ≤ cur
              · simp [hne, hc]
              · have hcc : done + 2 = cur + 1 := by omega
                rw [hcc]; simp [show ¬ (cur + 1 ≤ done + 1) by omega])
        exact hr'.mono_band (by omega) (by simp [hi]; omega)
      have hbody := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8))))))
      obtain ⟨tR, htR, hRest⟩ := ih (by omega); rw [show cur - r = done + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.sym .argMark)) _
        (by rw [hcellA]; simp) hbody hRest
      have hdR_le : dR + done ≤ cur + prod + 3 := by simp [dR, pE]; omega
      have hdL_le : dL ≤ cur + prod + 3 := by simp [dL, pE]; omega
      have hmul : (r + 1) * (2 * (cur + prod + 3) + 10) + 1 =
          r * (2 * (cur + prod + 3) + 10) + 1 + (2 * (cur + prod + 3) + 10) := by ring
      exact ⟨_, by omega, hcomb.mono_band (by omega) (by simp [hi]; omega)⟩
  obtain ⟨tL, htL, hL⟩ := hLoop cur (le_refl cur)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hL
  set TC := tapePatch T pSep (colSufList cur cur prod)
  have hmQ : (SymProg.move .left).Runs TC (pSep + 1 + (cur : ℤ)) TC (pSep + 2 + (cur : ℤ))
      pSep hi 1 := by
    have hm := SymProg.runs_move .left TC (pSep + 1 + (cur : ℤ))
    simp only [KTMShift.delta_left, show pSep + 1 + (cur : ℤ) + 1 =
      pSep + 2 + (cur : ℤ) by omega] at hm
    exact hm.mono_band (by omega) (by simp [hi]; omega)
  have hTail : ∃ (hMid : ℤ) (tT : ℕ), pSep ≤ hMid ∧ hMid ≤ pSep + (prod : ℤ) + 1 ∧
      tT ≤ (prod - cur) + 8 ∧
      (SymProg.ite (symEq (.sym .idxEnd))
        ((SymProg.write MCAlpha.blank .right).seq <| SymProg.write (.sym .idxEnd) .stay)
        ((SymProg.move .right).seq <| (SymProg.write (.tok .uOne false) .left).seq <|
         (SymProg.scanR (symEq (.sym .idxEnd))).seq <| (SymProg.move .right).seq <|
         (SymProg.write (.sym .idxEnd) .left).seq <| SymProg.write MCAlpha.blank .right)).Runs
        TC (pSep + 2 + (cur : ℤ)) (tapePatch T pSep finL) hMid pSep hi tT := by
    by_cases hEq : cur = prod
    · subst hEq
      have hcellE : TC (pSep + 2 + (cur : ℤ)) = .sym .idxEnd := by
        dsimp only [TC]
        rw [show pSep + 2 + (cur : ℤ) = pSep + ((cur + 2 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [colSufList_length (le_refl _) (le_refl _)]; omega),
          colSufList_getElem (le_refl _) (le_refl _)]; simp
      set Z1 := Function.update TC (pSep + 2 + (cur : ℤ)) MCAlpha.blank
      have hz1 : (SymProg.write MCAlpha.blank .right).Runs TC (pSep + 2 + (cur : ℤ)) Z1
          (pSep + 1 + (cur : ℤ)) pSep hi 1 := by
        have hw := SymProg.runs_write MCAlpha.blank .right TC (pSep + 2 + (cur : ℤ))
        simp only [KTMShift.delta_right,
          show pSep + 2 + (cur : ℤ) + -1 = pSep + 1 + (cur : ℤ) by omega] at hw
        exact hw.mono_band (by omega) (by simp [hi]; omega)
      have hZ2eq : Function.update Z1 (pSep + 1 + (cur : ℤ)) (.sym .idxEnd) =
          tapePatch T pSep finL := by
        funext i; dsimp only [Z1, TC]
        by_cases h1 : i = pSep + 1 + (cur : ℤ)
        · subst i; rw [Function.update_self,
            show pSep + 1 + (cur : ℤ) = pSep + ((cur + 1 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp [finL]), hfinL_get (cur + 1) (by omega)]; simp
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = pSep + 2 + (cur : ℤ)
          · subst i; rw [Function.update_self,
              tapePatch_apply_of_ge _ _ _ (by simp [finL]; omega), hbl _ (by omega)]
          · rw [Function.update_of_ne h2]
            by_cases hlt : i < pSep
            · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
            · by_cases hlt2 : i < pSep + 1 + (cur : ℤ)
              · set u := (i - pSep).toNat
                rw [show i = pSep + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _
                    (by rw [colSufList_length (le_refl _) (le_refl _)]; omega),
                  tapePatch_apply_of_mem _ _ _ (by simp [finL]; omega),
                  colSufList_getElem (le_refl _) (le_refl _), hfinL_get u (by omega)]
                by_cases hu0 : u = 0
                · simp [hu0]
                · simp [hu0, show u ≤ cur by omega]
              · rw [tapePatch_apply_of_ge (l := colSufList cur cur cur) _ _
                      (by rw [colSufList_length (le_refl _) (le_refl _)]; omega),
                  tapePatch_apply_of_ge (l := finL) _ _ (by simp [finL]; omega)]
      have hz2 : (SymProg.write (.sym .idxEnd) .stay).Runs Z1 (pSep + 1 + (cur : ℤ))
          (tapePatch T pSep finL) (pSep + 1 + (cur : ℤ)) pSep hi 1 := by
        have hw := SymProg.runs_write (.sym .idxEnd) .stay Z1 (pSep + 1 + (cur : ℤ))
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hZ2eq] at hw
        exact hw.mono_band (by omega) (by simp [hi]; omega)
      have hI := SymProg.runs_ite_true (symEq (.sym .idxEnd)) _
        ((SymProg.move .right).seq <| (SymProg.write (.tok .uOne false) .left).seq <|
         (SymProg.scanR (symEq (.sym .idxEnd))).seq <| (SymProg.move .right).seq <|
         (SymProg.write (.sym .idxEnd) .left).seq <| SymProg.write MCAlpha.blank .right)
        (by rw [hcellE]; simp) (hz1.seq hz2)
      exact ⟨pSep + 1 + (cur : ℤ), _, by omega, by omega, by omega,
        hI.mono_band (by omega) (by simp [hi]; omega)⟩
    · have hltP : cur < prod := by omega
      have hcellU : TC (pSep + 2 + (cur : ℤ)) = .tok .uOne false := by
        dsimp only [TC]
        rw [show pSep + 2 + (cur : ℤ) = pSep + ((cur + 2 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [colSufList_length (le_refl _) hcp]; omega),
          colSufList_getElem (le_refl _) hcp]
        simp [show ¬ (cur + 2 ≤ cur) by omega,
          show cur + 2 ≤ cur + 1 + (prod - cur) by omega]
      have hz1 : (SymProg.move .right).Runs TC (pSep + 2 + (cur : ℤ)) TC (pSep + 1 + (cur : ℤ))
          pSep hi 1 := by
        have hm := SymProg.runs_move .right TC (pSep + 2 + (cur : ℤ))
        simp only [KTMShift.delta_right,
          show pSep + 2 + (cur : ℤ) + -1 = pSep + 1 + (cur : ℤ) by omega] at hm
        exact hm.mono_band (by omega) (by simp [hi]; omega)
      set Z1 := Function.update TC (pSep + 1 + (cur : ℤ)) (.tok .uOne false)
      have hz2 : (SymProg.write (.tok .uOne false) .left).Runs TC (pSep + 1 + (cur : ℤ)) Z1
          (pSep + 2 + (cur : ℤ)) pSep hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left TC (pSep + 1 + (cur : ℤ))
        simp only [KTMShift.delta_left,
          show pSep + 1 + (cur : ℤ) + 1 = pSep + 2 + (cur : ℤ) by omega] at hw
        exact hw.mono_band (by omega) (by simp [hi]; omega)
      set pE := pSep + ((prod + 2 : ℕ) : ℤ)
      set dR := prod - cur
      have hdR : pSep + 2 + (cur : ℤ) + (dR : ℤ) = pE := by simp [dR, pE]; omega
      have hz3 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs Z1 (pSep + 2 + (cur : ℤ)) Z1 pE
          pSep hi (dR + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .idxEnd)) Z1 (pSep + 2 + (cur : ℤ)) dR
          (fun q hq => by
            dsimp only [Z1, TC]; rw [Function.update_of_ne (by omega),
              show pSep + 2 + (cur : ℤ) + (q : ℤ) = pSep + ((cur + 2 + q : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [colSufList_length (le_refl _) hcp]; omega),
              colSufList_getElem (le_refl _) hcp]
            have hle : cur + 2 + q ≤ cur + 1 + (prod - cur) := by simp [dR] at hq; omega
            split_ifs <;> first | omega | simp)
          (by rw [hdR]; dsimp only [Z1, TC]; rw [Function.update_of_ne (by simp [pE]; omega),
                show pE = pSep + ((prod + 2 : ℕ) : ℤ) from rfl,
                tapePatch_apply_of_mem _ _ _ (by rw [colSufList_length (le_refl _) hcp]; omega),
                colSufList_getElem (le_refl _) hcp]
              split_ifs <;> first | contradiction | omega | simp)
        rw [hdR] at hr'; exact hr'.mono_band (by omega) (by simp [pE, hi]; omega)
      have hz4 : (SymProg.move .right).Runs Z1 pE Z1 (pE - 1) pSep hi 1 := by
        have hm := SymProg.runs_move .right Z1 pE
        simp only [KTMShift.delta_right, show pE + -1 = pE - 1 by omega] at hm
        exact hm.mono_band (by simp [pE]; omega) (by simp [pE, hi]; omega)
      set Z2 := Function.update Z1 (pE - 1) (.sym .idxEnd)
      have hz5 : (SymProg.write (.sym .idxEnd) .left).Runs Z1 (pE - 1) Z2 pE pSep hi 1 := by
        have hw := SymProg.runs_write (.sym .idxEnd) .left Z1 (pE - 1)
        simp only [KTMShift.delta_left, show pE - 1 + 1 = pE by omega] at hw
        exact hw.mono_band (by simp [pE]; omega) (by simp [pE, hi]; omega)
      have hZ3eq : Function.update Z2 pE MCAlpha.blank = tapePatch T pSep finL := by
        funext i; dsimp only [Z2, Z1, TC]
        by_cases h1 : i = pE
        · subst i; rw [Function.update_self,
            tapePatch_apply_of_ge _ _ _ (by simp [finL, pE]; omega), hbl _ (by simp [pE]; omega)]
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = pE - 1
          · subst i; rw [Function.update_self,
              show pE - 1 = pSep + ((prod + 1 : ℕ) : ℤ) by simp [pE]; omega,
              tapePatch_apply_of_mem _ _ _ (by simp [finL]), hfinL_get (prod + 1) (by omega)]; simp
          · rw [Function.update_of_ne h2]
            by_cases h3 : i = pSep + 1 + (cur : ℤ)
            · subst i; rw [Function.update_self,
                show pSep + 1 + (cur : ℤ) = pSep + ((cur + 1 : ℕ) : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by simp [finL]; omega),
                hfinL_get (cur + 1) (by omega)]; simp [show cur + 1 ≤ prod by omega]
            · rw [Function.update_of_ne h3]
              by_cases hlt : i < pSep
              · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
              · by_cases hlt2 : i < pE - 1
                · set u := (i - pSep).toNat
                  have hneC : u ≠ cur + 1 := by intro hc; apply h3; omega
                  rw [show i = pSep + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _
                      (by rw [colSufList_length (le_refl _) hcp]; simp [pE] at hlt2; omega),
                    tapePatch_apply_of_mem _ _ _ (by simp [finL, pE] at hlt2 ⊢; omega),
                    colSufList_getElem (le_refl _) hcp, hfinL_get u (by simp [pE] at hlt2; omega)]
                  have hule : u ≤ prod := by simp [pE] at hlt2; omega
                  by_cases hu0 : u = 0
                  · simp [hu0]
                  · by_cases huC : u ≤ cur
                    · simp [hu0, huC, hule]
                    · simp [hu0, huC, hneC, hule, show u ≤ cur + 1 + (prod - cur) by omega]
                · rw [tapePatch_apply_of_ge (l := colSufList cur cur prod) _ _
                        (by rw [colSufList_length (le_refl _) hcp]
                            simp [pE] at h1 h2 hlt2 ⊢; omega),
                    tapePatch_apply_of_ge (l := finL) _ _
                        (by simp [finL, pE] at h1 h2 hlt2 ⊢; omega)]
      have hz6 : (SymProg.write MCAlpha.blank .right).Runs Z2 pE (tapePatch T pSep finL) (pE - 1)
          pSep hi 1 := by
        have hw := SymProg.runs_write MCAlpha.blank .right Z2 pE
        simp only [KTMShift.delta_right, hZ3eq, show pE + -1 = pE - 1 by omega] at hw
        exact hw.mono_band (by simp [pE]; omega) (by simp [pE, hi]; omega)
      have hI := SymProg.runs_ite_false (symEq (.sym .idxEnd))
        ((SymProg.write MCAlpha.blank .right).seq <| SymProg.write (.sym .idxEnd) .stay) _
        (by rw [hcellU]; simp) (hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq hz6)))))
      exact ⟨pE - 1, _, by simp [pE]; omega, by simp [pE]; omega, by omega,
        hI.mono_band (by omega) (by simp [hi]; omega)⟩
  obtain ⟨hMid, tT, hMid1, hMid2, htT, hT⟩ := hTail
  set dBack := (hMid - pSep).toNat
  have hdBack : hMid - (dBack : ℤ) = pSep := by omega
  have hBack : (SymProg.scanL (symEq (.sym .idxSep))).Runs (tapePatch T pSep finL) hMid
      (tapePatch T pSep finL) pSep pSep hi (dBack + 1) := by
    have hr := SymProg.runs_scanL (symEq (.sym .idxSep)) (tapePatch T pSep finL) hMid dBack
      (fun q hq => by
        rw [show hMid - (q : ℤ) = pSep + ((dBack - q : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp [finL]; omega), hfinL_get (dBack - q) (by omega)]
        have hpos : dBack - q ≠ 0 := by omega
        split_ifs <;> first | omega | simp)
      (by rw [hdBack]
          have h0 := tapePatch_apply_of_mem T pSep finL (k := 0) (by simp [finL])
          simp only [Nat.cast_zero, add_zero, hfinL_get 0 (by omega), ↓reduceIte] at h0
          rw [h0]; simp)
    rw [hdBack] at hr; exact hr.mono_band (le_refl _) (by simp [hi]; omega)
  have hdBack_le : dBack ≤ prod + 1 := by omega
  have hmul : (cur + 2) * (2 * (cur + prod + 3) + 12) =
      cur * (2 * (cur + prod + 3) + 12) + 4 * (cur + prod + 3) + 24 := by ring
  have hmul2 : cur * (2 * (cur + prod + 3) + 10) ≤ cur * (2 * (cur + prod + 3) + 12) :=
    Nat.mul_le_mul_left cur (by omega)
  exact ⟨_, by omega, hs0.seq (hs1.seq (hL.seq (hmQ.seq (hT.seq hBack))))⟩

/-- Full verification of `mulSuffixByDom`: multiplies `[.idxSep, uOne^cur, .idxEnd]` at `pSep` by
`m ≥ 1` in-place, halting at `pSep` with `[.idxSep, uOne^(cur * m), .idxEnd]`. -/
theorem runs_mulSuffixByDom {T : ℤ → MCAlpha} {wSepPos pSep : ℤ} {m cur : ℕ}
    (hm : 1 ≤ m) (hord : wSepPos + 1 + (m : ℤ) + 1 < pSep)
    (hDom : T (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ k : ℕ, k < m → T (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hafterM : T (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hbl : ∀ i : ℤ, pSep ≤ i → T i = MCAlpha.blank)
    (hclean : ∀ i : ℤ, wSepPos + 1 < i → i < pSep →
      T i ≠ .tok .domStart false ∧ T i ≠ .sym .idxSep ∧ T i ≠ .sym .idxEnd ∧
      T i ≠ .sym .copyMark ∧ T i ≠ .sym .argMark) :
    let hi := pSep + (cur : ℤ) + ((cur * m : ℕ) : ℤ) + 2
    let D := (pSep - wSepPos).toNat
    let initL := [MCAlpha.sym .idxSep] ++ List.replicate cur (.tok .uOne false) ++ [.sym .idxEnd]
    let finL := [MCAlpha.sym .idxSep] ++ List.replicate (cur * m)
      (.tok .uOne false) ++ [.sym .idxEnd]
    ∃ t ≤ (cur * m + 2 * cur + 3) * (2 * D + 2 * (cur * m) + 2 * cur + 24),
      mulSuffixByDom.Runs (tapePatch T pSep initL) pSep (tapePatch T pSep finL) pSep
        (wSepPos + 1) hi t := by
  dsimp only
  set lo := wSepPos + 1; set hi := pSep + (cur : ℤ) + ((cur * m : ℕ) : ℤ) + 2
  set D := (pSep - wSepPos).toNat
  set K := 2 * D + 2 * (cur * m) + 2 * cur + 24
  have hcm : cur ≤ cur * m := Nat.le_mul_of_pos_right cur hm
  set initL := [MCAlpha.sym .idxSep] ++ List.replicate cur (.tok .uOne false) ++ [.sym .idxEnd]
  set finL := [MCAlpha.sym .idxSep] ++ List.replicate (cur * m) (.tok .uOne false) ++ [.sym .idxEnd]
  have hinit_get (k : ℕ) (hk : k < cur + 2) :
      initL[k]'(by simp [initL]; omega) =
        if k = 0 then .sym .idxSep else if k ≤ cur then .tok .uOne false else .sym .idxEnd := by
    cases k with
    | zero => simp [initL]
    | succ k' =>
      simp only [initL, List.cons_append, List.nil_append, List.getElem_cons_succ,
        Nat.add_one_ne_zero, ↓reduceIte]
      by_cases h1 : k' < cur
      · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
        simp [show k' + 1 ≤ cur by omega]
      · rw [List.getElem_append_right (by simp; omega)]; simp [show ¬ (k' + 1 ≤ cur) by omega]
  -- Init: replace `.idxEnd` with `.qStart, .idxEnd`, return to `pSep + 1`.
  have hI1 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs (tapePatch T pSep initL) pSep
      (tapePatch T pSep initL) (pSep + ((cur + 1 : ℕ) : ℤ)) lo hi (cur + 2) := by
    have hr := SymProg.runs_scanR (symEq (.sym .idxEnd)) (tapePatch T pSep initL) pSep (cur + 1)
      (fun q hq => by
        rw [tapePatch_apply_of_mem _ _ _ (by simp [initL]; omega), hinit_get q (by omega)]
        split_ifs <;> first | omega | simp)
      (by rw [tapePatch_apply_of_mem _ _ _ (by simp [initL]), hinit_get (cur + 1) (by omega)]; simp)
    exact hr.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
  set U1 := Function.update (tapePatch T pSep initL) (pSep + ((cur + 1 : ℕ) : ℤ)) (.sym .qStart)
  have hI2 : (SymProg.write (.sym .qStart) .left).Runs (tapePatch T pSep initL)
      (pSep + ((cur + 1 : ℕ) : ℤ)) U1 (pSep + ((cur + 2 : ℕ) : ℤ)) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .qStart) .left (tapePatch T pSep initL)
      (pSep + ((cur + 1 : ℕ) : ℤ))
    simp only [KTMShift.delta_left,
      show pSep + ((cur + 1 : ℕ) : ℤ) + 1 = pSep + ((cur + 2 : ℕ) : ℤ) by omega] at hw
    exact hw.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
  have hU2eq : Function.update U1 (pSep + ((cur + 2 : ℕ) : ℤ)) (.sym .idxEnd) =
      tapePatch T pSep (mulSufList cur 0 0) := by
    funext i; dsimp only [U1]
    by_cases h1 : i = pSep + ((cur + 2 : ℕ) : ℤ)
    · subst i; rw [Function.update_self,
        tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (Nat.zero_le _)]; omega),
        mulSufList_getElem (Nat.zero_le _)]; simp
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = pSep + ((cur + 1 : ℕ) : ℤ)
      · subst i; rw [Function.update_self,
          tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (Nat.zero_le _)]; omega),
          mulSufList_getElem (Nat.zero_le _)]
        simp only [Nat.add_one_ne_zero, show ¬ (cur + 1 ≤ 0) by omega,
          show ¬ (cur + 1 ≤ cur) by omega, ↓reduceIte]
      · rw [Function.update_of_ne h2]
        by_cases hlt : i < pSep
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hlt2 : i < pSep + ((cur + 1 : ℕ) : ℤ)
          · set u := (i - pSep).toNat
            rw [show i = pSep + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp [initL]; omega),
              tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (Nat.zero_le _)]; omega),
              hinit_get u (by omega), mulSufList_getElem (Nat.zero_le _)]
            by_cases hu0 : u = 0
            · simp [hu0]
            · simp [hu0, show u ≤ cur by omega]
          · rw [tapePatch_apply_of_ge (l := initL) _ _ (by simp [initL]; omega),
              tapePatch_apply_of_ge (l := mulSufList cur 0 0) _ _
                (by rw [mulSufList_length (Nat.zero_le _)]; omega)]
  have hI3 : (SymProg.write (.sym .idxEnd) .right).Runs U1 (pSep + ((cur + 2 : ℕ) : ℤ))
      (tapePatch T pSep (mulSufList cur 0 0)) (pSep + ((cur + 1 : ℕ) : ℤ)) lo hi 1 := by
    have hw := SymProg.runs_write (.sym .idxEnd) .right U1 (pSep + ((cur + 2 : ℕ) : ℤ))
    simp only [KTMShift.delta_right, hU2eq,
      show pSep + ((cur + 2 : ℕ) : ℤ) + -1 = pSep + ((cur + 1 : ℕ) : ℤ) by omega] at hw
    exact hw.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
  have hI4 : (SymProg.scanL (symEq (.sym .idxSep))).Runs (tapePatch T pSep (mulSufList cur 0 0))
      (pSep + ((cur + 1 : ℕ) : ℤ)) (tapePatch T pSep (mulSufList cur 0 0)) pSep lo hi (cur +
        2) := by
    have hr := SymProg.runs_scanL (symEq (.sym .idxSep)) (tapePatch T pSep (mulSufList cur 0 0))
      (pSep + ((cur + 1 : ℕ) : ℤ)) (cur + 1)
      (fun q hq => by
        rw [show pSep + ((cur + 1 : ℕ) : ℤ) - (q : ℤ) = pSep + ((cur + 1 - q : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (Nat.zero_le _)]; omega),
          mulSufList_getElem (Nat.zero_le _)]
        split_ifs <;> first | omega | simp)
      (by rw [show pSep + ((cur + 1 : ℕ) : ℤ) - ((cur + 1 : ℕ) : ℤ) = pSep + ((0 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (Nat.zero_le _)]; omega),
            mulSufList_getElem (Nat.zero_le _)]; simp)
    rw [show pSep + ((cur + 1 : ℕ) : ℤ) - ((cur + 1 : ℕ) : ℤ) = pSep by omega] at hr
    exact hr.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
  have hI5 : (SymProg.move .left).Runs (tapePatch T pSep (mulSufList cur 0 0)) pSep
      (tapePatch T pSep (mulSufList cur 0 0)) (pSep + 1) lo hi 1 := by
    have hm := SymProg.runs_move .left (tapePatch T pSep (mulSufList cur 0 0)) pSep
    simp only [KTMShift.delta_left] at hm
    exact hm.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
  -- Helper: update `T` strictly left of `pSep` commutes with `tapePatch _ pSep _`.
  have hupdLt (B : ℤ → MCAlpha) (L : List MCAlpha) {q : ℤ} (hq : q < pSep) (g : MCAlpha) :
      Function.update (tapePatch B pSep L) q g = tapePatch (Function.update B q g) pSep L := by
    funext i
    by_cases h1 : i = q
    · subst i; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ hq, Function.update_self]
    · rw [Function.update_of_ne h1]
      by_cases hlt : i < pSep
      · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
        Function.update_of_ne h1]
      · by_cases hmem : i < pSep + (L.length : ℤ)
        · set u := (i - pSep).toNat
          rw [show i = pSep + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
            Function.update_of_ne h1]
  have hgrowProd (B : ℤ → MCAlpha) (aDone prod : ℕ) (ha : aDone ≤ cur) :
      Function.update (Function.update (tapePatch B pSep (mulSufList cur aDone prod))
        (pSep + ((cur + prod + 2 : ℕ) : ℤ)) (.tok .uOne false))
        (pSep + ((cur + prod + 3 : ℕ) : ℤ)) (.sym .idxEnd) =
        tapePatch B pSep (mulSufList cur aDone (prod + 1)) := by
    funext i
    by_cases h1 : i = pSep + ((cur + prod + 3 : ℕ) : ℤ)
    · subst i; rw [Function.update_self,
        tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length ha]; omega),
        mulSufList_getElem ha]; split_ifs <;> first | contradiction | omega | rfl
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = pSep + ((cur + prod + 2 : ℕ) : ℤ)
      · subst i; rw [Function.update_self,
          tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length ha]; omega),
          mulSufList_getElem ha]; split_ifs <;> first | contradiction | omega | rfl
      · rw [Function.update_of_ne h2]
        by_cases hlt : i < pSep
        · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
        · by_cases hlt2 : i < pSep + ((cur + prod + 2 : ℕ) : ℤ)
          · set u := (i - pSep).toNat
            rw [show i = pSep + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length ha]; omega),
              tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length ha]; omega),
              mulSufList_getElem ha, mulSufList_getElem ha]
            have hule : u ≤ cur + 1 + prod := by omega
            by_cases hu0 : u = 0
            · simp [hu0]
            · by_cases hu1 : u ≤ aDone
              · simp [hu0, hu1]
              · by_cases hu2 : u ≤ cur
                · simp [hu0, hu1, hu2]
                · by_cases hu3 : u = cur + 1
                  · rw [hu3]; simp [show ¬ (cur + 1 ≤ aDone) by omega]
                  · simp [hu0, hu1, hu2, hu3, hule, show u ≤ cur + 1 + (prod + 1) by omega]
          · rw [tapePatch_apply_of_ge (l := mulSufList cur aDone prod) _ _
                  (by rw [mulSufList_length ha]; omega),
              tapePatch_apply_of_ge (l := mulSufList cur aDone (prod + 1)) _ _
                  (by rw [mulSufList_length ha]; omega)]
  -- Inner loop: for fixed `aDone ≤ cur` and `prod0` with `prod0 + m ≤ cur * m`, copies `uOne^m`.
  have hInner (aDone prod0 : ℕ) (ha : aDone ≤ cur) (hpr : prod0 + m ≤ cur * m) :
      ∀ (r : ℕ) (hr : r ≤ m),
        let j := m - r
        ∃ tIn ≤ r * (2 * D + 2 * (cur * m) + 2 * cur + 14) + 1,
          (SymProg.loop (symEq (.tok .uOne false)) mulSuffixInner).Runs
            (tapePatch T pSep (mulSufList cur aDone (prod0 + j))) (wSepPos + 2 + (j : ℤ))
            (tapePatch T pSep (mulSufList cur aDone (prod0 + m))) (wSepPos + 2 + (m : ℤ))
            lo hi tIn := by
    intro r
    induction r with
    | zero =>
      intro _; simp only [Nat.sub_zero, zero_mul, zero_add]
      have hcell : tapePatch T pSep (mulSufList cur aDone (prod0 + m)) (wSepPos + 2 + (m : ℤ)) ≠
          .tok .uOne false := by
        rw [tapePatch_apply_of_lt _ _ _ (by omega)]; exact hafterM
      exact ⟨1, le_refl 1, (SymProg.runs_loop_stop (symEq (.tok .uOne false)) mulSuffixInner _ _
        (symEq_of_ne hcell)).mono_band (by simp [lo]; omega) (by simp [hi]; omega)⟩
    | succ r ih =>
      intro hr; set j := m - (r + 1); have hj : j < m := by omega
      set pU := wSepPos + 2 + (j : ℤ); set pE := pSep + ((cur + (prod0 + j) + 2 : ℕ) : ℤ)
      have hcellU : tapePatch T pSep (mulSufList cur aDone (prod0 + j)) pU = .tok .uOne false := by
        rw [tapePatch_apply_of_lt _ _ _ (by simp [pU]; omega)]; exact hmU j hj
      set Tm := Function.update T pU (.sym .copyMark)
      have hs1 : (SymProg.write (.sym .copyMark) .left).Runs
          (tapePatch T pSep (mulSufList cur aDone (prod0 + j))) pU
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j))) (pU + 1) lo hi 1 := by
        have hw := SymProg.runs_write (.sym .copyMark) .left
          (tapePatch T pSep (mulSufList cur aDone (prod0 + j))) pU
        simp only [KTMShift.delta_left, hupdLt T _ (show pU < pSep by simp [pU]; omega)] at hw
        exact hw.mono_band (by simp [pU, lo]; omega) (by simp [pU, hi]; omega)
      set dR := (pE - (pU + 1)).toNat
      have hdR : pU + 1 + (dR : ℤ) = pE := by simp [dR, pE, pU]; omega
      have hs2 : (SymProg.scanR (symEq (.sym .idxEnd))).Runs
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j))) (pU + 1)
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j))) pE lo hi (dR + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .idxEnd))
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j))) (pU + 1) dR
          (fun q hq => by
            set i := pU + 1 + (q : ℤ)
            by_cases hi1 : i < pSep
            · rw [tapePatch_apply_of_lt _ _ _ hi1]; dsimp only [Tm]
              rw [Function.update_of_ne (by omega)]
              exact symEq_of_ne (hclean i (by simp [i, pU]; omega) hi1).2.2.1
            · set u := (i - pSep).toNat
              have hu : u < (mulSufList cur aDone (prod0 + j)).length := by
                rw [mulSufList_length ha]; simp [u, i, dR, pE] at hq hi1 ⊢; omega
              rw [show i = pSep + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ hu,
                mulSufList_getElem ha]
              have hle : u ≤ cur + 1 + (prod0 + j) := by simp [u, i, dR, pE] at hq hi1 ⊢; omega
              split_ifs <;> first | omega | simp)
          (by rw [hdR, tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length ha]; omega),
                mulSufList_getElem ha]; split_ifs <;> first | contradiction | omega | simp)
        rw [hdR] at hr'; exact hr'.mono_band (by simp [pU, lo]; omega) (by simp [pE, hi]; omega)
      set V1 := Function.update (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j))) pE
        (.tok .uOne false)
      have hs3 : (SymProg.write (.tok .uOne false) .left).Runs
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j))) pE V1 (pE + 1) lo hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j))) pE
        simp only [KTMShift.delta_left] at hw
        exact hw.mono_band (by simp [pE, lo]; omega) (by simp [pE, hi]; omega)
      have hs4 : (SymProg.write (.sym .idxEnd) .right).Runs V1 (pE + 1)
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j + 1))) pE lo hi 1 := by
        have hw := SymProg.runs_write (.sym .idxEnd) .right V1 (pE + 1)
        have hUpd : Function.update V1 (pE + 1) (.sym .idxEnd) =
            tapePatch Tm pSep (mulSufList cur aDone (prod0 + j + 1)) := by
          dsimp only [V1, pE]
          rw [show pSep + ((cur + (prod0 + j) + 2 : ℕ) : ℤ) + 1 =
                pSep + ((cur + (prod0 + j) + 3 : ℕ) : ℤ) by omega,
              hgrowProd Tm aDone (prod0 + j) ha]
        simp only [KTMShift.delta_right, hUpd, show pE + 1 + -1 = pE by omega] at hw
        exact hw.mono_band (by simp [pE, lo]; omega) (by simp [pE, hi]; omega)
      set dL := (pE - pU).toNat
      have hdL : pE - (dL : ℤ) = pU := by simp [dL, pE, pU]; omega
      have hs5 : (SymProg.scanL (symEq (.sym .copyMark))).Runs
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j + 1))) pE
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j + 1))) pU lo hi (dL + 1) := by
        have hr' := SymProg.runs_scanL (symEq (.sym .copyMark))
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j + 1))) pE dL
          (fun q hq => by
            set i := pE - (q : ℤ)
            by_cases hi1 : i < pSep
            · rw [tapePatch_apply_of_lt _ _ _ hi1]; dsimp only [Tm]
              rw [Function.update_of_ne (by omega)]
              exact symEq_of_ne (hclean i (by simp [i, pU, dL] at hq ⊢; omega) hi1).2.2.2.1
            · set u := (i - pSep).toNat
              have hu : u < (mulSufList cur aDone (prod0 + j + 1)).length := by
                rw [mulSufList_length ha]; simp [u, i, pE] at hi1 ⊢; omega
              rw [show i = pSep + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ hu,
                mulSufList_getElem ha]; split_ifs <;> simp)
          (by rw [hdL, tapePatch_apply_of_lt _ _ _ (by simp [pU]; omega)]; simp [Tm])
        rw [hdL] at hr'; exact hr'.mono_band (by simp [pU, lo]; omega) (by simp [pE, hi]; omega)
      have hRestT : Function.update (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j + 1)))
          pU (.tok .uOne false) = tapePatch T pSep (mulSufList cur aDone (prod0 + j + 1)) := by
        rw [hupdLt Tm _ (show pU < pSep by simp [pU]; omega)]
        have : Function.update Tm pU (.tok .uOne false) = T := by
          funext i; dsimp only [Tm]
          by_cases h1 : i = pU
          · subst i; rw [Function.update_self, hmU j hj]
          · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        rw [this]
      have hs6 : (SymProg.write (.tok .uOne false) .left).Runs
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j + 1))) pU
          (tapePatch T pSep (mulSufList cur aDone (prod0 + j + 1)))
          (wSepPos + 2 + ((j + 1 : ℕ) : ℤ)) lo hi 1 := by
        have hw := SymProg.runs_write (.tok .uOne false) .left
          (tapePatch Tm pSep (mulSufList cur aDone (prod0 + j + 1))) pU
        simp only [KTMShift.delta_left, hRestT,
          show pU + 1 = wSepPos + 2 + ((j + 1 : ℕ) : ℤ) by simp [pU]; omega] at hw
        exact hw.mono_band (by simp [pU, lo]; omega) (by simp [pU, hi]; omega)
      have hbody : mulSuffixInner.Runs (tapePatch T pSep (mulSufList cur aDone (prod0 + j))) pU
          (tapePatch T pSep (mulSufList cur aDone (prod0 + j + 1)))
          (wSepPos + 2 + ((j + 1 : ℕ) : ℤ)) lo hi _ :=
        hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))
      obtain ⟨tR, htR, hRest⟩ := ih (by omega)
      rw [show prod0 + (m - r) = prod0 + j + 1 by omega, show m - r = j + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) mulSuffixInner
        (by rw [hcellU]; simp) hbody hRest
      have hdR_le : dR ≤ D + cur + cur * m + 2 := by simp [dR, D, pE, pU]; omega
      have hdL_le : dL ≤ D + cur + cur * m + 2 := by simp [dL, D, pE, pU]; omega
      have hmul : (r + 1) * (2 * D + 2 * (cur * m) + 2 * cur + 14) + 1 =
          r * (2 * D + 2 * (cur * m) + 2 * cur + 14) + 1 +
            (2 * D + 2 * (cur * m) + 2 * cur + 14) := by ring
      exact ⟨_, by omega, hcomb.mono_band (by simp [lo, pU]; omega) (by simp [hi, pU]; omega)⟩
  -- Outer loop: runs `cur` times, incrementing `aDone` from `0` to `cur` and `prod` from `0` to
  -- `cur * m`.
  have hOuter : ∀ (r : ℕ) (hr : r ≤ cur),
      let aDone := cur - r
      ∃ tO ≤ (r * m + r) * K + 1,
        (SymProg.loop (symEq (.tok .uOne false)) mulSuffixOuter).Runs
          (tapePatch T pSep (mulSufList cur aDone (aDone * m))) (pSep + 1 + (aDone : ℤ))
          (tapePatch T pSep (mulSufList cur cur (cur * m))) (pSep + 1 + (cur : ℤ)) lo hi tO := by
    intro r
    induction r with
    | zero =>
      intro _; simp only [Nat.sub_zero, zero_mul, add_zero]
      have hcell : tapePatch T pSep (mulSufList cur cur (cur * m)) (pSep + 1 + (cur : ℤ)) =
          .sym .qStart := by
        rw [show pSep + 1 + (cur : ℤ) = pSep + ((cur + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (le_refl _)]; omega),
          mulSufList_getElem (le_refl _)]
        simp only [Nat.add_one_ne_zero, show ¬ (cur + 1 ≤ cur) by omega, ↓reduceIte]
      exact ⟨1, le_refl 1, (SymProg.runs_loop_stop (symEq (.tok .uOne false)) mulSuffixOuter _ _
        (by rw [hcell]; simp)).mono_band (by simp [lo]; omega) (by simp [hi]; omega)⟩
    | succ r ih =>
      intro hr; set aDone := cur - (r + 1); have ha : aDone < cur := by omega
      have hcellU : tapePatch T pSep (mulSufList cur aDone (aDone * m)) (pSep + 1 + (aDone : ℤ)) =
          .tok .uOne false := by
        rw [show pSep + 1 + (aDone : ℤ) = pSep + ((aDone + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (by omega)]; omega),
          mulSufList_getElem (by omega)]
        simp [show ¬ (aDone + 1 ≤ aDone) by omega, show aDone + 1 ≤ cur by omega]
      have hUpdA : Function.update (tapePatch T pSep (mulSufList cur aDone (aDone * m)))
          (pSep + 1 + (aDone : ℤ)) (.sym .argMark) =
          tapePatch T pSep (mulSufList cur (aDone + 1) (aDone * m)) := by
        funext i
        by_cases h1 : i = pSep + 1 + (aDone : ℤ)
        · subst i; rw [Function.update_self,
            show pSep + 1 + (aDone : ℤ) = pSep + ((aDone + 1 : ℕ) : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (by omega)]; omega),
            mulSufList_getElem (by omega)]; simp
        · rw [Function.update_of_ne h1]
          by_cases hlt : i < pSep
          · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
          · by_cases hlt2 : i < pSep + ((cur + aDone * m + 3 : ℕ) : ℤ)
            · set u := (i - pSep).toNat
              have hneU : u ≠ aDone + 1 := by intro hc; apply h1; omega
              rw [show i = pSep + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (by omega)]; omega),
                tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (by omega)]; omega),
                mulSufList_getElem (by omega), mulSufList_getElem (by omega)]
              by_cases hu0 : u = 0
              · simp [hu0]
              · by_cases hu1 : u ≤ aDone
                · simp [hu0, hu1, show u ≤ aDone + 1 by omega]
                · simp [hu0, hu1, show ¬ (u ≤ aDone + 1) by omega]
            · rw [tapePatch_apply_of_ge (l := mulSufList cur aDone (aDone * m)) _ _
                    (by rw [mulSufList_length (by omega)]; omega),
                tapePatch_apply_of_ge (l := mulSufList cur (aDone + 1) (aDone * m)) _ _
                    (by rw [mulSufList_length (by omega)]; omega)]
      have ho1 : (SymProg.write (.sym .argMark) .left).Runs
          (tapePatch T pSep (mulSufList cur aDone (aDone * m))) (pSep + 1 + (aDone : ℤ))
          (tapePatch T pSep (mulSufList cur (aDone + 1) (aDone * m)))
          (pSep + 1 + (aDone : ℤ) + 1) lo hi 1 := by
        have hw := SymProg.runs_write (.sym .argMark) .left
          (tapePatch T pSep (mulSufList cur aDone (aDone * m))) (pSep + 1 + (aDone : ℤ))
        simp only [KTMShift.delta_left, hUpdA] at hw
        exact hw.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
      set dDom := (pSep + 1 + (aDone : ℤ) + 1 - lo).toNat
      have hdDom : pSep + 1 + (aDone : ℤ) + 1 - (dDom : ℤ) = lo := by simp [dDom, lo]; omega
      have ho2 : (SymProg.scanL (symEq (.tok .domStart false))).Runs
          (tapePatch T pSep (mulSufList cur (aDone + 1) (aDone * m))) (pSep + 1 + (aDone : ℤ) + 1)
          (tapePatch T pSep (mulSufList cur (aDone + 1) (aDone * m))) lo lo hi (dDom + 1) := by
        have hr' := SymProg.runs_scanL (symEq (.tok .domStart false))
          (tapePatch T pSep (mulSufList cur (aDone + 1) (aDone * m))) (pSep + 1 + (aDone : ℤ) +
            1) dDom
          (fun q hq => by
            set i := pSep + 1 + (aDone : ℤ) + 1 - (q : ℤ)
            by_cases hi1 : i < pSep
            · rw [tapePatch_apply_of_lt _ _ _ hi1]
              exact symEq_of_ne (hclean i (by simp [i, dDom, lo] at hq ⊢; omega) hi1).1
            · set u := (i - pSep).toNat
              rw [show i = pSep + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (by omega)]; omega),
                mulSufList_getElem (by omega)]; split_ifs <;> simp)
          (by rw [hdDom, tapePatch_apply_of_lt _ _ _ (by simp [lo]; omega), hDom]; simp)
        rw [hdDom] at hr'; exact hr'.mono_band (le_refl _) (by simp [hi]; omega)
      have ho3 : (SymProg.move .left).Runs
          (tapePatch T pSep (mulSufList cur (aDone + 1) (aDone * m))) lo
          (tapePatch T pSep (mulSufList cur (aDone + 1) (aDone * m))) (wSepPos + 2) lo hi 1 := by
        have hm' := SymProg.runs_move .left
          (tapePatch T pSep (mulSufList cur (aDone + 1) (aDone * m))) lo
        simp only [KTMShift.delta_left, show lo + 1 = wSepPos + 2 by simp [lo]; omega] at hm'
        exact hm'.mono_band (by simp [lo]) (by simp [hi]; omega)
      have hprLe : aDone * m + m ≤ cur * m := by
        have : (aDone + 1) * m = aDone * m + m := by ring
        rw [← this]; exact Nat.mul_le_mul_right m (by omega)
      obtain ⟨tIn, htIn, hIn⟩ := hInner (aDone + 1) (aDone * m) (by omega) hprLe m (le_refl m)
      simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hIn
      have hProdEq : aDone * m + m = (aDone + 1) * m := by ring
      rw [hProdEq] at hIn
      set dSep := (pSep - (wSepPos + 2 + (m : ℤ))).toNat
      have hdSep : wSepPos + 2 + (m : ℤ) + (dSep : ℤ) = pSep := by simp [dSep]; omega
      have ho5 : (SymProg.scanR (symEq (.sym .idxSep))).Runs
          (tapePatch T pSep (mulSufList cur (aDone + 1) ((aDone + 1) * m))) (wSepPos + 2 + (m : ℤ))
          (tapePatch T pSep (mulSufList cur (aDone + 1) ((aDone + 1) * m))) pSep lo hi (dSep +
            1) := by
        have hr' := SymProg.runs_scanR (symEq (.sym .idxSep))
          (tapePatch T pSep (mulSufList cur (aDone + 1) ((aDone + 1) * m)))
          (wSepPos + 2 + (m : ℤ)) dSep
          (fun q hq => by
            rw [tapePatch_apply_of_lt _ _ _ (by simp [dSep] at hq; omega)]
            exact symEq_of_ne (hclean _ (by omega) (by simp [dSep] at hq; omega)).2.1)
          (by rw [hdSep]
              have h0 := tapePatch_apply_of_mem T pSep
                (mulSufList cur (aDone + 1) ((aDone + 1) * m)) (k := 0)
                (by rw [mulSufList_length (by omega)]; omega)
              rw [mulSufList_getElem (by omega)] at h0
              simp only [Nat.cast_zero, add_zero, ↓reduceIte] at h0
              rw [h0]; simp)
        rw [hdSep] at hr'; exact hr'.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
      have ho6 : (SymProg.move .left).Runs
          (tapePatch T pSep (mulSufList cur (aDone + 1) ((aDone + 1) * m))) pSep
          (tapePatch T pSep (mulSufList cur (aDone + 1) ((aDone + 1) * m))) (pSep + 1) lo hi 1 := by
        have hm' := SymProg.runs_move .left
          (tapePatch T pSep (mulSufList cur (aDone + 1) ((aDone + 1) * m))) pSep
        simp only [KTMShift.delta_left] at hm'
        exact hm'.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
      have ho7 : (SymProg.scanR (fun g => !symEq (.sym .argMark) g)).Runs
          (tapePatch T pSep (mulSufList cur (aDone + 1) ((aDone + 1) * m))) (pSep + 1)
          (tapePatch T pSep (mulSufList cur (aDone + 1) ((aDone + 1) * m)))
          (pSep + 1 + ((aDone + 1 : ℕ) : ℤ)) lo hi (aDone + 2) := by
        have hr' := SymProg.runs_scanR (fun g => !symEq (.sym .argMark) g)
          (tapePatch T pSep (mulSufList cur (aDone + 1) ((aDone + 1) * m))) (pSep + 1) (aDone + 1)
          (fun q hq => by
            rw [show pSep + 1 + (q : ℤ) = pSep + ((q + 1 : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (by omega)]; omega),
              mulSufList_getElem (by omega)]
            simp [show q + 1 ≤ aDone + 1 by omega])
          (by rw [show pSep + 1 + ((aDone + 1 : ℕ) : ℤ) = pSep + ((aDone + 2 : ℕ) : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by rw [mulSufList_length (by omega)]; omega),
                mulSufList_getElem (by omega)]
              have hne : ¬ (aDone + 2 ≤ aDone + 1) := by omega
              by_cases hc : aDone + 2 ≤ cur
              · simp [hne, hc]
              · have hcc : aDone + 2 = cur + 1 := by omega
                rw [hcc]; simp [show ¬ (cur + 1 ≤ aDone + 1) by omega])
        exact hr'.mono_band (by simp [lo]; omega) (by simp [hi]; omega)
      have hbody : mulSuffixOuter.Runs
          (tapePatch T pSep (mulSufList cur aDone (aDone * m))) (pSep + 1 + (aDone : ℤ))
          (tapePatch T pSep (mulSufList cur (aDone + 1) ((aDone + 1) * m)))
          (pSep + 1 + ((aDone + 1 : ℕ) : ℤ)) lo hi _ :=
        ho1.seq (ho2.seq (ho3.seq (hIn.seq (ho5.seq (ho6.seq ho7)))))
      obtain ⟨tR, htR, hRest⟩ := ih (by omega)
      rw [show cur - r = aDone + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) mulSuffixOuter
        (by rw [hcellU]; simp) hbody hRest
      have hdDom_le : dDom ≤ D + cur + 2 := by simp [dDom, D, lo]; omega
      have hdSep_le : dSep ≤ D := by simp [dSep, D]; omega
      have hmIn : m * (2 * D + 2 * (cur * m) + 2 * cur + 14) ≤ m * K :=
        Nat.mul_le_mul_left m (by dsimp only [K]; omega)
      have hExtra : dDom + dSep + aDone + 20 ≤ K := by dsimp only [K]; omega
      have hmul : ((r + 1) * m + (r + 1)) * K = (r * m + r) * K + m * K + K := by ring
      exact ⟨_, by omega,
        hcomb.mono_band (by simp [lo]; omega) (by simp [hi]; omega)⟩
  obtain ⟨tO, htO, hO⟩ := hOuter cur (le_refl cur)
  simp only [Nat.sub_self, zero_mul, Nat.cast_zero, add_zero] at hO
  obtain ⟨tC, htC, hC⟩ := runs_mulSuffixCollapse (T := T) (pSep := pSep)
    (Nat.le_mul_of_pos_right cur hm) hbl
  have hC' := hC.mono_band (lo' := lo) (hi' := hi) (by simp [lo]; omega) (le_refl _)
  have hCol_le : (cur + 2) * (2 * (cur + cur * m + 3) + 12) ≤ (cur + 2) * K :=
    Nat.mul_le_mul_left (cur + 2) (by dsimp only [K]; omega)
  have hExtra0 : 2 * cur + 10 ≤ K := by dsimp only [K]; omega
  have hTot : (cur * m + 2 * cur + 3) * K = (cur * m + cur) * K + (cur + 2) * K + K := by ring
  exact ⟨_, by omega,
    hI1.seq (hI2.seq (hI3.seq (hI4.seq (hI5.seq (hO.seq hC')))))⟩

end Papers.arxiv_2502_12939
