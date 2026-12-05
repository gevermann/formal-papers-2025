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

public import Papers.arxiv_2502_12939.ModelCheckingPiArith
import Mathlib.Tactic.Linarith

/-!
# Capped In-Place Unary Multiplication (`mulIdxByDom`)

Implements and verifies `mulIdxByDom`, which multiplies the unary counter `idxStart, uOne^cur, qEnd`
by the domain size `m` (read from `domStart, uOne^m`), capping the product at the remaining-length
budget `rem` in `piRemTape A hdrEndPos P rem` so workspace never exceeds `O(P)`.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Programs -/

/-- Inner multiply step for `mulIdxByDom`: for one `.uOne` in `domStart, uOne^m`, consume one
`.uOne` in `idxSep, uOne^rem` (marking it `.uMark`) and append one `.uOne` before `.qEnd`, or write
`.flagErr` if `rem` is exhausted. -/
private def mulInnerStep : SymProg MCAlpha :=
  (SymProg.write (.sym .varMark) .left).seq <|
  (SymProg.scanR (symEq (.sym .idxSep))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
  SymProg.ite (symEq (.tok .uOne false))
    ((SymProg.write (.sym .uMark) .left).seq <|
     (SymProg.scanR (symEq (.sym .qEnd))).seq <|
     (SymProg.write (.tok .uOne false) .left).seq <|
     (SymProg.write (.sym .qEnd) .right).seq <|
     (SymProg.scanL (symEq (.sym .varMark))).seq <|
     SymProg.write (.tok .uOne false) .left)
    (SymProg.write (.sym .flagErr) .stay)

/-- Collapse `.idxStart, argMark^cur, .qStart, uOne^prod, .qEnd` (`cur ≤ prod`) into
`.idxStart, uOne^prod, .qEnd` and return to `.idxStart`. -/
private def collapseProd : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.sym .argMark))
    ((SymProg.write (.tok .uOne false) .left).seq <|
     (SymProg.scanR (symEq (.sym .qEnd))).seq <|
     (SymProg.move .right).seq <|
     (SymProg.write (.sym .qEnd) .left).seq <|
     (SymProg.write MCAlpha.blank .right).seq <|
     (SymProg.scanL (symEq (.sym .idxStart))).seq <|
     (SymProg.move .left).seq <|
     SymProg.scanR (fun g => !symEq (.tok .uOne false) g))).seq <|
  (SymProg.write (.tok .uOne false) .left).seq <|
  (SymProg.scanR (symEq (.sym .qEnd))).seq <|
  (SymProg.move .right).seq <|
  (SymProg.write (.sym .qEnd) .left).seq <|
  (SymProg.write MCAlpha.blank .right).seq <|
  SymProg.scanL (symEq (.sym .idxStart))

private abbrev mulOuterBody : SymProg MCAlpha :=
  (SymProg.write (.sym .argMark) .right).seq <|
  (SymProg.scanL (symEq (.tok .domStart false))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false)) mulInnerStep).seq <|
  SymProg.ite (symEq (.sym .flagErr))
    SymProg.nop
    ((SymProg.scanR (symEq (.sym .idxStart))).seq <|
     (SymProg.move .left).seq <|
     SymProg.scanR (fun g => !symEq (.sym .argMark) g))

private def mulIdxFinish : SymProg MCAlpha :=
  (SymProg.scanL (symEq (.sym .idxSep))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).seq <|
  (SymProg.scanR (symEq (.sym .idxStart))).seq <|
  collapseProd

/-- Capped in-place multiplication `cur ↦ cur * m` on `piIdxTape A hdrEndPos P rem cur` (`1 ≤ cur`,
`1 ≤ m`, `cur ≤ rem`), starting and ending at `idxStart`. Succeeds iff `cur * m ≤ rem`, leaving
`domStart` and `uOne^rem` intact and updating `uOne^cur` to `uOne^(cur * m)`; otherwise halts on
`.flagErr` without exceeding `hdrEndPos + P + 3 + cur + rem + 3`. -/
def mulIdxByDom : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .qEnd))).seq <|
  (SymProg.write (.sym .qStart) .left).seq <|
  (SymProg.write (.sym .qEnd) .right).seq <|
  (SymProg.scanL (symEq (.sym .idxStart))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false)) mulOuterBody).seq <|
  SymProg.ite (symEq (.sym .flagErr)) SymProg.nop mulIdxFinish

/-! ### Part 2: Tape-List Indexing Helpers -/

private def mulRemList (P rem prod : ℕ) : List MCAlpha :=
  [MCAlpha.sym .idxSep] ++ List.replicate prod (MCAlpha.sym .uMark) ++
    List.replicate (rem - prod) (MCAlpha.tok .uOne false) ++
    List.replicate (P - rem) (MCAlpha.sym .pad) ++ [MCAlpha.sym .idxEnd]

private def mulIdxList (cur aDone prod : ℕ) : List MCAlpha :=
  [MCAlpha.sym .idxStart] ++ List.replicate aDone (MCAlpha.sym .argMark) ++
    List.replicate (cur - aDone) (MCAlpha.tok .uOne false) ++
    [MCAlpha.sym .qStart] ++ List.replicate prod (MCAlpha.tok .uOne false) ++
    [MCAlpha.sym .qEnd]

private def collapseList (cur done prod : ℕ) : List MCAlpha :=
  [MCAlpha.sym .idxStart] ++ List.replicate done (MCAlpha.tok .uOne false) ++
    List.replicate (cur - done) (MCAlpha.sym .argMark) ++
    [MCAlpha.sym .qStart] ++ List.replicate (prod - done) (MCAlpha.tok .uOne false) ++
    [MCAlpha.sym .qEnd]

private theorem mulRemList_length {P rem prod : ℕ} (hpr : prod ≤ rem) (hrP : rem ≤ P) :
    (mulRemList P rem prod).length = P + 2 := by
  simp [mulRemList]; omega

private theorem mulIdxList_length {cur aDone prod : ℕ} (ha : aDone ≤ cur) :
    (mulIdxList cur aDone prod).length = cur + prod + 3 := by
  simp [mulIdxList]; omega

private theorem collapseList_length {cur done prod : ℕ} (hd : done ≤ cur) :
    (collapseList cur done prod).length = cur + (prod - done) + 3 := by
  simp [collapseList]; omega

private theorem mulRemList_getElem {P rem prod k : ℕ} (hpr : prod ≤ rem) (hrP : rem ≤ P)
    (hk : k < (mulRemList P rem prod).length) :
    (mulRemList P rem prod)[k]'hk =
      if k = 0 then .sym .idxSep
      else if k ≤ prod then .sym .uMark
      else if k ≤ rem then .tok .uOne false
      else if k ≤ P then .sym .pad
      else .sym .idxEnd := by
  have hk' : k < P + 2 := by rw [mulRemList_length hpr hrP] at hk; exact hk
  cases k with
  | zero => simp [mulRemList]
  | succ k' =>
    simp only [mulRemList, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.append_assoc, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < prod
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show k' + 1 ≤ prod by omega]
    · rw [List.getElem_append_right (by simp; omega)]
      by_cases h2 : k' < rem
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show ¬ (k' + 1 ≤ prod) by omega, show k' + 1 ≤ rem by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases h3 : k' < P
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          simp [show ¬ (k' + 1 ≤ prod) by omega, show ¬ (k' + 1 ≤ rem) by omega,
            show k' + 1 ≤ P by omega]
        · have hkP : k' = P := by omega
          simp only [hkP]
          rw [List.getElem_append_right (by simp; omega)]
          simp [show ¬ (P + 1 ≤ prod) by omega, show ¬ (P + 1 ≤ rem) by omega,
            show ¬ (P + 1 ≤ P) by omega]

private theorem mulIdxList_getElem {cur aDone prod k : ℕ} (ha : aDone ≤ cur)
    (hk : k < (mulIdxList cur aDone prod).length) :
    (mulIdxList cur aDone prod)[k]'hk =
      if k = 0 then .sym .idxStart
      else if k ≤ aDone then .sym .argMark
      else if k ≤ cur then .tok .uOne false
      else if k = cur + 1 then .sym .qStart
      else if k ≤ cur + 1 + prod then .tok .uOne false
      else .sym .qEnd := by
  have hk' : k < cur + prod + 3 := by rw [mulIdxList_length ha] at hk; exact hk
  cases k with
  | zero => simp [mulIdxList]
  | succ k' =>
    simp only [mulIdxList, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.append_assoc, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < aDone
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show k' + 1 ≤ aDone by omega]
    · rw [List.getElem_append_right (by simp; omega)]
      by_cases h2 : k' < cur
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show ¬ (k' + 1 ≤ aDone) by omega, show k' + 1 ≤ cur by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases h3 : k' = cur
        · simp only [h3]
          simp [show ¬ (cur + 1 ≤ aDone) by omega, show ¬ (cur + 1 ≤ cur) by omega]
        · have hgt : cur < k' := by omega
          simp only [List.length_replicate,
            show k' - aDone - (cur - aDone) = (k' - cur - 1) + 1 by omega,
            List.getElem_cons_succ]
          by_cases h4 : k' - cur - 1 < prod
          · rw [List.getElem_append_left (by simp [h4]), List.getElem_replicate]
            simp [h3, show ¬ (k' + 1 ≤ aDone) by omega, show ¬ (k' + 1 ≤ cur) by omega,
              show k' + 1 ≤ cur + 1 + prod by omega]
          · have hkE : k' - cur - 1 = prod := by omega
            rw [List.getElem_append_right (by simp; omega)]
            simp [h3, show ¬ (k' + 1 ≤ aDone) by omega, show ¬ (k' + 1 ≤ cur) by omega,
              show ¬ (k' + 1 ≤ cur + 1 + prod) by omega]

private theorem collapseList_getElem {cur done prod k : ℕ} (hd : done ≤ cur)
    (hk : k < (collapseList cur done prod).length) :
    (collapseList cur done prod)[k]'hk =
      if k = 0 then .sym .idxStart
      else if k ≤ done then .tok .uOne false
      else if k ≤ cur then .sym .argMark
      else if k = cur + 1 then .sym .qStart
      else if k ≤ cur + 1 + (prod - done) then .tok .uOne false
      else .sym .qEnd := by
  have hk' : k < cur + (prod - done) + 3 := by rw [collapseList_length hd] at hk; exact hk
  cases k with
  | zero => simp [collapseList]
  | succ k' =>
    simp only [collapseList, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.append_assoc, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < done
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show k' + 1 ≤ done by omega]
    · rw [List.getElem_append_right (by simp; omega)]
      by_cases h2 : k' < cur
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show ¬ (k' + 1 ≤ done) by omega, show k' + 1 ≤ cur by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases h3 : k' = cur
        · simp only [h3]
          simp [show ¬ (cur + 1 ≤ done) by omega, show ¬ (cur + 1 ≤ cur) by omega]
        · have hgt : cur < k' := by omega
          simp only [List.length_replicate,
            show k' - done - (cur - done) = (k' - cur - 1) + 1 by omega,
            List.getElem_cons_succ]
          by_cases h4 : k' - cur - 1 < prod - done
          · rw [List.getElem_append_left (by simp [h4]), List.getElem_replicate]
            simp [h3, show ¬ (k' + 1 ≤ done) by omega, show ¬ (k' + 1 ≤ cur) by omega,
              show k' + 1 ≤ cur + 1 + (prod - done) by omega]
          · rw [List.getElem_append_right (by simp; omega)]
            simp [h3, show ¬ (k' + 1 ≤ done) by omega, show ¬ (k' + 1 ≤ cur) by omega,
              show ¬ (k' + 1 ≤ cur + 1 + (prod - done)) by omega]

private def mulTape (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (P rem cur aDone prod : ℕ) : ℤ → MCAlpha :=
  tapePatch
    (tapePatch A (hdrEndPos + 1) (mulRemList P rem prod))
    (hdrEndPos + (P : ℤ) + 3)
    (mulIdxList cur aDone prod)

/-! ### Part 3: Verification of `collapseProd` -/

private def collapseTape (A : ℤ → MCAlpha) (hdrEndPos : ℤ) (P rem cur done prod : ℕ) :
    ℤ → MCAlpha :=
  tapePatch (piRemTape A hdrEndPos P rem) (hdrEndPos + (P : ℤ) + 3) (collapseList cur done prod)

private theorem collapseTape_get (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {P rem cur done prod k : ℕ}
    (hd : done ≤ cur) (hk : k < cur + (prod - done) + 3) :
    collapseTape A hdrEndPos P rem cur done prod (hdrEndPos + (P : ℤ) + 3 + (k : ℤ)) =
      (collapseList cur done prod)[k]'(by rw [collapseList_length hd]; exact hk) :=
  tapePatch_apply_of_mem _ _ _ (by rw [collapseList_length hd]; exact hk)

private theorem runs_collapseLoop {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {P rem cur prod : ℕ}
    (hrem : rem ≤ P) (hcp : cur ≤ prod) (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank) :
    let idxPos := hdrEndPos + (P : ℤ) + 3
    let hi := idxPos + (cur : ℤ) + (prod : ℤ) + 2
    ∀ (r : ℕ), r ≤ cur →
      let done := cur - r
      ∃ tL ≤ r * (2 * (cur + prod + 3) + 12) + 1,
        (SymProg.loop (symEq (.sym .argMark))
          ((SymProg.write (.tok .uOne false) .left).seq <|
           (SymProg.scanR (symEq (.sym .qEnd))).seq <|
           (SymProg.move .right).seq <|
           (SymProg.write (.sym .qEnd) .left).seq <|
           (SymProg.write MCAlpha.blank .right).seq <|
           (SymProg.scanL (symEq (.sym .idxStart))).seq <|
           (SymProg.move .left).seq <|
           SymProg.scanR (fun g => !symEq (.tok .uOne false) g))).Runs
          (collapseTape A hdrEndPos P rem cur done prod) (idxPos + 1 + (done : ℤ))
          (collapseTape A hdrEndPos P rem cur cur prod) (idxPos + 1 + (cur : ℤ))
          idxPos hi tL := by
  dsimp only
  set idxPos := hdrEndPos + (P : ℤ) + 3
  set hi := idxPos + (cur : ℤ) + (prod : ℤ) + 2
  have hblRem : ∀ i : ℤ, idxPos ≤ i → piRemTape A hdrEndPos P rem i = MCAlpha.blank := by
    intro i hi'
    dsimp only [piRemTape_eq]
    rw [tapePatch_apply_of_ge _ _ _ (by simp [idxPos] at hi' ⊢; omega)]
    exact hbl i (by simp [idxPos] at hi'; omega)
  intro r
  induction r with
  | zero =>
    intro _
    simp only [Nat.sub_zero, zero_mul, zero_add]
    have hcell : collapseTape A hdrEndPos P rem cur cur prod (idxPos + 1 + (cur : ℤ)) =
        .sym .qStart := by
      rw [show idxPos + 1 + (cur : ℤ) = idxPos + ((cur + 1 : ℕ) : ℤ) by omega,
        collapseTape_get A hdrEndPos (le_refl _) (by omega), collapseList_getElem (le_refl _)]
      split_ifs <;> first | contradiction | omega | rfl
    exact ⟨1, le_refl 1, (SymProg.runs_loop_stop (symEq (.sym .argMark)) _ _ _
      (by rw [hcell]; simp)).mono_band (by omega) (by omega)⟩
  | succ r ih =>
    intro hr
    set done := cur - (r + 1)
    have hdl : done < cur := by omega
    set pA := idxPos + 1 + (done : ℤ)
    have hcellA : collapseTape A hdrEndPos P rem cur done prod pA = .sym .argMark := by
      rw [show pA = idxPos + ((done + 1 : ℕ) : ℤ) by simp [pA]; omega,
        collapseTape_get A hdrEndPos (by omega) (by omega), collapseList_getElem (by omega)]
      split_ifs <;> first | contradiction | omega | rfl
    set B1 := Function.update (collapseTape A hdrEndPos P rem cur done prod) pA (.tok .uOne false)
    have hs1 : (SymProg.write (.tok .uOne false) .left).Runs
        (collapseTape A hdrEndPos P rem cur done prod) pA B1 (pA + 1) idxPos hi 1 := by
      have hw := SymProg.runs_write (.tok .uOne false) .left
        (collapseTape A hdrEndPos P rem cur done prod) pA
      simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
    set pQ := idxPos + ((cur + 2 + (prod - done) : ℕ) : ℤ)
    set dR := (pQ - (pA + 1)).toNat
    have hdR : pA + 1 + (dR : ℤ) = pQ := by omega
    have hs2 : (SymProg.scanR (symEq (.sym .qEnd))).Runs B1 (pA + 1) B1 pQ idxPos hi (dR + 1) := by
      have hr := SymProg.runs_scanR (symEq (.sym .qEnd)) B1 (pA + 1) dR
        (fun q hq => by
          dsimp only [B1]; rw [Function.update_of_ne (by omega)]
          set u := done + 2 + q
          rw [show pA + 1 + (q : ℤ) = idxPos + (u : ℤ) by simp [pA, u]; omega,
            collapseTape_get A hdrEndPos (by omega) (by simp [u] at hq ⊢; omega),
            collapseList_getElem (by omega)]
          have hule : u ≤ cur + 1 + (prod - done) := by simp [u] at hq ⊢; omega
          split_ifs <;> first | omega | simp)
        (by rw [hdR]; dsimp only [B1]; rw [Function.update_of_ne (by omega),
              collapseTape_get A hdrEndPos (by omega) (by omega),
              collapseList_getElem (by omega)]
            split_ifs <;> first | omega | simp)
      rw [hdR] at hr; exact hr.mono_band (by omega) (by omega)
    have hs3 : (SymProg.move .right).Runs B1 pQ B1 (pQ - 1) idxPos hi 1 := by
      have hm := SymProg.runs_move .right B1 pQ
      simp only [KTMShift.delta_right, show pQ + -1 = pQ - 1 by omega] at hm
      exact hm.mono_band (by omega) (by omega)
    set B2 := Function.update B1 (pQ - 1) (.sym .qEnd)
    have hs4 : (SymProg.write (.sym .qEnd) .left).Runs B1 (pQ - 1) B2 pQ idxPos hi 1 := by
      have hw := SymProg.runs_write (.sym .qEnd) .left B1 (pQ - 1)
      simp only [KTMShift.delta_left, show pQ - 1 + 1 = pQ by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    have hB3eq : Function.update B2 pQ MCAlpha.blank =
        collapseTape A hdrEndPos P rem cur (done + 1) prod := by
      funext i; dsimp only [B2, B1]
      by_cases h1 : i = pQ
      · subst h1; rw [Function.update_self]; dsimp only [collapseTape]
        rw [tapePatch_apply_of_ge _ _ _
              (by rw [collapseList_length (by omega)]; simp [pQ, idxPos]; omega),
          hblRem _ (by simp [pQ]; omega)]
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = pQ - 1
        · subst h2; rw [Function.update_self,
            show pQ - 1 = idxPos + ((cur + 2 + (prod - (done + 1)) : ℕ) : ℤ) by simp [pQ]; omega,
            collapseTape_get A hdrEndPos (by omega) (by omega),
            collapseList_getElem (by omega)]
          split_ifs <;> first | rfl | omega
        · rw [Function.update_of_ne h2]
          by_cases h3 : i = pA
          · subst h3; rw [Function.update_self,
              show pA = idxPos + ((done + 1 : ℕ) : ℤ) by simp [pA]; omega,
              collapseTape_get A hdrEndPos (by omega) (by omega),
              collapseList_getElem (by omega)]
            split_ifs <;> first | omega | rfl
          · rw [Function.update_of_ne h3]
            by_cases hlt : i < idxPos
            · dsimp only [collapseTape]
              rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
            · by_cases hltR : i < pQ - 1
              · set u := (i - idxPos).toNat
                have hu : i = idxPos + (u : ℤ) := by omega
                have hneU : u ≠ done + 1 := by intro hc; apply h3; omega
                rw [hu, collapseTape_get A hdrEndPos (by omega) (by simp [pQ] at hltR; omega),
                  collapseTape_get A hdrEndPos (by omega) (by simp [pQ] at hltR; omega),
                  collapseList_getElem (by omega), collapseList_getElem (by omega)]
                have hule : u ≤ cur + 1 + (prod - (done + 1)) := by simp [pQ] at hltR; omega
                split_ifs <;> first | omega | rfl
              · dsimp only [collapseTape]
                rw [tapePatch_apply_of_ge _ _ _
                      (by rw [collapseList_length (by omega)]
                          simp [pQ, idxPos] at h1 h2 hltR ⊢; omega),
                  tapePatch_apply_of_ge _ _ _
                      (by rw [collapseList_length (by omega)]
                          simp [pQ, idxPos] at h1 h2 hltR ⊢; omega)]
    have hs5 : (SymProg.write MCAlpha.blank .right).Runs B2 pQ
        (collapseTape A hdrEndPos P rem cur (done + 1) prod) (pQ - 1) idxPos hi 1 := by
      have hw := SymProg.runs_write MCAlpha.blank .right B2 pQ
      simp only [KTMShift.delta_right, hB3eq, show pQ + -1 = pQ - 1 by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    set dL := (pQ - 1 - idxPos).toNat
    have hdL : pQ - 1 - (dL : ℤ) = idxPos := by omega
    have hs6 : (SymProg.scanL (symEq (.sym .idxStart))).Runs
        (collapseTape A hdrEndPos P rem cur (done + 1) prod) (pQ - 1)
        (collapseTape A hdrEndPos P rem cur (done + 1) prod) idxPos idxPos hi (dL + 1) := by
      have hr := SymProg.runs_scanL (symEq (.sym .idxStart))
        (collapseTape A hdrEndPos P rem cur (done + 1) prod) (pQ - 1) dL
        (fun q hq => by
          set u := dL - q
          rw [show pQ - 1 - (q : ℤ) = idxPos + (u : ℤ) by simp [u]; omega,
            collapseTape_get A hdrEndPos (by omega) (by simp [u, dL, pQ] at hq ⊢; omega),
            collapseList_getElem (by omega)]
          have huPos : 0 < u := by simp [u, dL] at hq ⊢; omega
          split_ifs <;> first | omega | simp)
        (by rw [hdL, show idxPos = idxPos + ((0 : ℕ) : ℤ) by omega,
              collapseTape_get A hdrEndPos (by omega) (by omega)]; simp [collapseList])
      rw [hdL] at hr; exact hr.mono_band (by omega) (by omega)
    have hs7 : (SymProg.move .left).Runs (collapseTape A hdrEndPos P rem cur (done + 1) prod) idxPos
        (collapseTape A hdrEndPos P rem cur (done + 1) prod) (idxPos + 1) idxPos hi 1 := by
      have hm := SymProg.runs_move .left (collapseTape A hdrEndPos P rem cur (done + 1) prod) idxPos
      simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
    have hs8 : (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).Runs
        (collapseTape A hdrEndPos P rem cur (done + 1) prod) (idxPos + 1)
        (collapseTape A hdrEndPos P rem cur (done + 1) prod)
        (idxPos + 1 + ((done + 1 : ℕ) : ℤ)) idxPos hi (done + 2) := by
      have hr := SymProg.runs_scanR (fun g => !symEq (.tok .uOne false) g)
        (collapseTape A hdrEndPos P rem cur (done + 1) prod) (idxPos + 1) (done + 1)
        (fun q hq => by
          rw [show idxPos + 1 + (q : ℤ) = idxPos + ((q + 1 : ℕ) : ℤ) by omega,
            collapseTape_get A hdrEndPos (by omega) (by omega), collapseList_getElem (by omega)]
          split_ifs <;> first | contradiction | omega | simp)
        (by rw [show idxPos + 1 + ((done + 1 : ℕ) : ℤ) = idxPos + ((done + 2 : ℕ) : ℤ) by omega,
              collapseTape_get A hdrEndPos (by omega) (by omega), collapseList_getElem (by omega)]
            split_ifs <;> first | omega | simp)
      exact hr.mono_band (by omega) (by omega)
    have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq hs8))))))
    obtain ⟨tR, htR, hRest⟩ := ih (by omega)
    rw [show cur - r = done + 1 by omega] at hRest
    have hcomb := SymProg.runs_loop_step (symEq (.sym .argMark)) _
      (by rw [hcellA]; simp) hbody hRest
    have hmul : (r + 1) * (2 * (cur + prod + 3) + 12) + 1 =
        r * (2 * (cur + prod + 3) + 12) + 1 + (2 * (cur + prod + 3) + 12) := by ring
    have hdR_le : dR + done + 1 ≤ cur + prod + 3 := by omega
    have hdL_le : dL ≤ cur + prod + 3 := by omega
    exact ⟨_, by omega, hcomb.mono_band (by omega) (by omega)⟩

private theorem runs_collapseProd {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {P rem cur prod : ℕ}
    (hrem : rem ≤ P) (_hcur : 1 ≤ cur) (hcp : cur ≤ prod) (_hpr : prod ≤ rem)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank) :
    let idxPos := hdrEndPos + (P : ℤ) + 3
    let hi := idxPos + (cur : ℤ) + (prod : ℤ) + 2
    let T0 := tapePatch (piRemTape A hdrEndPos P rem) idxPos (mulIdxList cur cur prod)
    ∃ t ≤ (cur + 2) * (2 * (cur + prod + 3) + 12),
      collapseProd.Runs T0 idxPos (piIdxTape A hdrEndPos P rem prod) idxPos idxPos hi t := by
  dsimp only
  set idxPos := hdrEndPos + (P : ℤ) + 3
  set hi := idxPos + (cur : ℤ) + (prod : ℤ) + 2
  have hblRem : ∀ i : ℤ, idxPos ≤ i → piRemTape A hdrEndPos P rem i = MCAlpha.blank := by
    intro i hi'
    dsimp only [piRemTape_eq]
    rw [tapePatch_apply_of_ge _ _ _ (by simp [idxPos] at hi' ⊢; omega)]
    exact hbl i (by simp [idxPos] at hi'; omega)
  have hm0 : (SymProg.move .left).Runs (collapseTape A hdrEndPos P rem cur 0 prod) idxPos
      (collapseTape A hdrEndPos P rem cur 0 prod) (idxPos + 1) idxPos hi 1 := by
    have hr := SymProg.runs_move .left (collapseTape A hdrEndPos P rem cur 0 prod) idxPos
    simp only [KTMShift.delta_left] at hr; exact hr.mono_band (by omega) (by omega)
  obtain ⟨tL, htL, hL⟩ := runs_collapseLoop (A := A) (hdrEndPos := hdrEndPos) (P := P) (rem := rem)
    hrem hcp hbl cur (le_refl cur)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hL
  set pS := idxPos + 1 + (cur : ℤ)
  set F1 := Function.update (collapseTape A hdrEndPos P rem cur cur prod) pS (.tok .uOne false)
  have hf1 : (SymProg.write (.tok .uOne false) .left).Runs
      (collapseTape A hdrEndPos P rem cur cur prod) pS F1 (pS + 1) idxPos hi 1 := by
    have hw := SymProg.runs_write (.tok .uOne false) .left
      (collapseTape A hdrEndPos P rem cur cur prod) pS
    simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
  set pQ := idxPos + ((prod + 2 : ℕ) : ℤ)
  set dRF := (pQ - (pS + 1)).toNat
  have hdRF : pS + 1 + (dRF : ℤ) = pQ := by omega
  have hf2 : (SymProg.scanR (symEq (.sym .qEnd))).Runs F1 (pS + 1) F1 pQ idxPos hi (dRF + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .qEnd)) F1 (pS + 1) dRF
      (fun q hq => by
        dsimp only [F1]; rw [Function.update_of_ne (by omega)]
        rw [show pS + 1 + (q : ℤ) = idxPos + ((cur + 2 + q : ℕ) : ℤ) by simp [pS]; omega,
          collapseTape_get A hdrEndPos (le_refl _) (by omega),
          collapseList_getElem (le_refl _)]
        have hle : cur + 2 + q ≤ cur + 1 + (prod - cur) := by omega
        split_ifs <;> first | omega | simp)
      (by rw [hdRF]; dsimp only [F1]; rw [Function.update_of_ne (by omega),
            collapseTape_get A hdrEndPos (le_refl _) (by omega), collapseList_getElem (le_refl _)]
          split_ifs <;> first | contradiction | omega | simp)
    rw [hdRF] at hr; exact hr.mono_band (by omega) (by omega)
  have hf3 : (SymProg.move .right).Runs F1 pQ F1 (pQ - 1) idxPos hi 1 := by
    have hm := SymProg.runs_move .right F1 pQ
    simp only [KTMShift.delta_right, show pQ + -1 = pQ - 1 by omega] at hm
    exact hm.mono_band (by omega) (by omega)
  set F2 := Function.update F1 (pQ - 1) (.sym .qEnd)
  have hf4 : (SymProg.write (.sym .qEnd) .left).Runs F1 (pQ - 1) F2 pQ idxPos hi 1 := by
    have hw := SymProg.runs_write (.sym .qEnd) .left F1 (pQ - 1)
    simp only [KTMShift.delta_left, show pQ - 1 + 1 = pQ by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  have hF3eq : Function.update F2 pQ MCAlpha.blank = piIdxTape A hdrEndPos P rem prod := by
    funext i; dsimp only [F2, F1]
    by_cases h1 : i = pQ
    · subst h1; rw [Function.update_self]; dsimp only [piIdxTape_eq]
      rw [tapePatch_apply_of_ge _ _ _ (by simp [pQ, idxPos]; omega), hblRem _ (by simp [pQ]; omega)]
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = pQ - 1
      · subst h2; rw [Function.update_self]; dsimp only [piIdxTape_eq]
        rw [show pQ - 1 = idxPos + ((prod + 1 : ℕ) : ℤ) by simp [pQ]; omega,
          tapePatch_apply_of_mem _ _ _ (by simp), piIdxList_getElem prod (prod + 1)]
        split_ifs <;> first | contradiction | omega | rfl
      · rw [Function.update_of_ne h2]
        by_cases h3 : i = pS
        · subst h3; rw [Function.update_self]; dsimp only [piIdxTape_eq]
          have hltP : cur < prod := by simp [pS, pQ] at h2; omega
          rw [show pS = idxPos + ((cur + 1 : ℕ) : ℤ) by simp [pS]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega), piIdxList_getElem prod (cur + 1)]
          split_ifs <;> first | contradiction | omega | rfl
        · rw [Function.update_of_ne h3]
          by_cases hlt : i < idxPos
          · dsimp only [collapseTape, piIdxTape_eq]
            rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
          · by_cases hltR : i < pQ - 1
            · set u := (i - idxPos).toNat
              have hu : i = idxPos + (u : ℤ) := by omega
              have hneC : u ≠ cur + 1 := by intro hc; apply h3; omega
              rw [hu, collapseTape_get A hdrEndPos (le_refl _) (by simp [pQ] at hltR; omega),
                collapseList_getElem (le_refl _)]
              dsimp only [piIdxTape_eq]
              rw [tapePatch_apply_of_mem _ _ _ (by simp; simp [pQ] at hltR; omega),
                piIdxList_getElem prod u]
              have hule : u ≤ prod := by simp [pQ] at hltR; omega
              by_cases hu0 : u = 0
              · simp [hu0]
              · by_cases huC : u ≤ cur
                · simp [hu0, huC, hule]
                · simp [hu0, huC, hneC, hule, show u ≤ cur + 1 + (prod - cur) by omega]
            · dsimp only [collapseTape, piIdxTape_eq]
              have hge1 :
                  hdrEndPos + (P : ℤ) + 3 + ((collapseList cur cur prod).length : ℤ) ≤ i := by
                rw [collapseList_length (le_refl _)]; simp [pQ, idxPos] at h1 h2 hltR ⊢; omega
              have hge2 : hdrEndPos + (P : ℤ) + 3 +
                  (([MCAlpha.sym .idxStart] ++ List.replicate prod (MCAlpha.tok .uOne false) ++
                    [MCAlpha.sym .qEnd]).length : ℤ) ≤ i := by
                simp only [List.length_append, List.length_cons, List.length_nil,
                  List.length_replicate]
                simp [pQ, idxPos] at h1 h2 hltR ⊢; omega
              rw [tapePatch_apply_of_ge _ _ _ hge1, tapePatch_apply_of_ge _ _ _ hge2]
  have hf5 : (SymProg.write MCAlpha.blank .right).Runs F2 pQ (piIdxTape A hdrEndPos P rem prod)
      (pQ - 1) idxPos hi 1 := by
    have hw := SymProg.runs_write MCAlpha.blank .right F2 pQ
    simp only [KTMShift.delta_right, hF3eq, show pQ + -1 = pQ - 1 by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  have hf6 : (SymProg.scanL (symEq (.sym .idxStart))).Runs (piIdxTape A hdrEndPos P rem prod)
      (pQ - 1) (piIdxTape A hdrEndPos P rem prod) idxPos idxPos hi (prod + 2) := by
    have hstop : symEq (.sym .idxStart) (piIdxTape A hdrEndPos P rem prod idxPos) = true := by
      dsimp only [piIdxTape_eq]
      have h0 := tapePatch_apply_of_mem (piRemTape A hdrEndPos P rem) (hdrEndPos + (P : ℤ) + 3)
        ([MCAlpha.sym .idxStart] ++ List.replicate prod (.tok .uOne false) ++ [.sym .qEnd])
        (k := 0) (by simp)
      simp only [Nat.cast_zero, add_zero, List.cons_append, List.nil_append,
        List.getElem_cons_zero] at h0
      simp only [List.cons_append, List.nil_append]
      rw [show idxPos = hdrEndPos + (P : ℤ) + 3 from rfl, h0]; simp
    have hr := SymProg.runs_scanL (symEq (.sym .idxStart)) (piIdxTape A hdrEndPos P rem prod)
      (pQ - 1) (prod + 1)
      (fun q hq => by
        dsimp only [piIdxTape_eq]
        rw [show pQ - 1 - (q : ℤ) = idxPos + ((prod + 1 - q : ℕ) : ℤ) by simp [pQ]; omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega), piIdxList_getElem prod (prod + 1 - q)]
        split_ifs <;> first | omega | simp)
      (by rw [show pQ - 1 - ((prod + 1 : ℕ) : ℤ) = idxPos by simp [pQ]; omega]; exact hstop)
    rw [show pQ - 1 - ((prod + 1 : ℕ) : ℤ) = idxPos by simp [pQ]; omega] at hr
    exact hr.mono_band (by omega) (by omega)
  have hT0eq : tapePatch (piRemTape A hdrEndPos P rem) idxPos (mulIdxList cur cur prod) =
      collapseTape A hdrEndPos P rem cur 0 prod := by
    simp [collapseTape, idxPos, mulIdxList, collapseList]
  rw [hT0eq]
  have hdRF_le : dRF ≤ prod + 1 := by omega
  have hexp' : (cur + 2) * (2 * (cur + prod + 3) + 12) =
      cur * (2 * (cur + prod + 3) + 12) + 2 * (2 * (cur + prod + 3) + 12) := by ring
  exact ⟨_, by omega,
    hm0.seq (hL.seq (hf1.seq (hf2.seq (hf3.seq (hf4.seq (hf5.seq hf6))))))⟩

/-! ### Part 4: Verification of `mulInnerStep` and `mulIdxByDom` -/

private theorem mulTape_lt_hdrEnd {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {P rem cur aDone prod : ℕ}
    {i : ℤ} (hi : i < hdrEndPos + 1) :
    mulTape A hdrEndPos P rem cur aDone prod i = A i := by
  dsimp only [mulTape]
  rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ hi]

private theorem mulTape_rem {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {P rem cur aDone prod k : ℕ}
    (hpr : prod ≤ rem) (hrP : rem ≤ P) (hk : k < P + 2) :
    mulTape A hdrEndPos P rem cur aDone prod (hdrEndPos + 1 + (k : ℤ)) =
      (mulRemList P rem prod)[k]'(by rw [mulRemList_length hpr hrP]; exact hk) := by
  dsimp only [mulTape]
  rw [tapePatch_apply_of_lt _ _ _ (by omega),
    tapePatch_apply_of_mem _ _ _ (by rw [mulRemList_length hpr hrP]; exact hk)]

private theorem mulTape_idx {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {P rem cur aDone prod k : ℕ}
    (ha : aDone ≤ cur) (hk : k < cur + prod + 3) :
    mulTape A hdrEndPos P rem cur aDone prod (hdrEndPos + (P : ℤ) + 3 + (k : ℤ)) =
      (mulIdxList cur aDone prod)[k]'(by rw [mulIdxList_length ha]; exact hk) := by
  dsimp only [mulTape]
  exact tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length ha]; exact hk)

private theorem mulTape_update_lt {A : ℤ → MCAlpha} {hdrEndPos p : ℤ}
    {P rem cur aDone prod : ℕ} {g : MCAlpha} (hp : p < hdrEndPos + 1) :
    Function.update (mulTape A hdrEndPos P rem cur aDone prod) p g =
      mulTape (Function.update A p g) hdrEndPos P rem cur aDone prod := by
  funext i; dsimp only [mulTape]
  by_cases h1 : i = p
  · subst h1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega),
      tapePatch_apply_of_lt _ _ _ hp, Function.update_self]
  · rw [Function.update_of_ne h1]
    by_cases hltI : i < hdrEndPos + (P : ℤ) + 3
    · rw [tapePatch_apply_of_lt _ _ _ hltI, tapePatch_apply_of_lt _ _ _ hltI]
      by_cases hltR : i < hdrEndPos + 1
      · rw [tapePatch_apply_of_lt _ _ _ hltR, tapePatch_apply_of_lt _ _ _ hltR,
          Function.update_of_ne h1]
      · by_cases hmemR : i < hdrEndPos + 1 + ((mulRemList P rem prod).length : ℤ)
        · set u := (i - (hdrEndPos + 1)).toNat
          rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
            Function.update_of_ne h1]
    · by_cases hmemI : i < hdrEndPos + (P : ℤ) + 3 + ((mulIdxList cur aDone prod).length : ℤ)
      · set u := (i - (hdrEndPos + (P : ℤ) + 3)).toNat
        rw [show i = hdrEndPos + (P : ℤ) + 3 + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
      · rw [tapePatch_apply_of_ge (l := mulIdxList cur aDone prod) _ _ (by omega),
          tapePatch_apply_of_ge (l := mulIdxList cur aDone prod) _ _ (by omega)]
        by_cases hmemR : i < hdrEndPos + 1 + ((mulRemList P rem prod).length : ℤ)
        · set u := (i - (hdrEndPos + 1)).toNat
          rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by omega),
            Function.update_of_ne h1]

private theorem runs_mulInnerStep {A : ℤ → MCAlpha} {wSepPos hdrEndPos : ℤ}
    {m P rem cur aDone prod j : ℕ}
    (hrem : rem ≤ P) (hcurRem : cur ≤ rem) (ha : aDone ≤ cur) (hpr : prod ≤ rem) (hj : j < m)
    (hord : wSepPos + 1 + (m : ℤ) + 1 < hdrEndPos)
    (hmU : A (wSepPos + 2 + (j : ℤ)) = .tok .uOne false)
    (hclean : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
      A i ≠ .sym .idxSep ∧ A i ≠ .sym .varMark) :
    let idxPos := hdrEndPos + (P : ℤ) + 3
    let hi := idxPos + (cur : ℤ) + (rem : ℤ) + 3
    let D := (hdrEndPos - wSepPos).toNat
    let pU := wSepPos + 2 + (j : ℤ)
    if prod < rem then
      ∃ t ≤ 2 * D + 8 * P + 30,
        mulInnerStep.Runs (mulTape A hdrEndPos P rem cur aDone prod) pU
          (mulTape A hdrEndPos P rem cur aDone (prod + 1)) (pU + 1) (wSepPos + 1) hi t
    else
      ∃ t ≤ D + P + 10,
        mulInnerStep.Runs (mulTape A hdrEndPos P rem cur aDone prod) pU
          (Function.update (mulTape (Function.update A pU (.sym .varMark)) hdrEndPos P rem cur
            aDone prod) (hdrEndPos + 2 + (prod : ℤ)) (.sym .flagErr))
          (hdrEndPos + 2 + (prod : ℤ)) (wSepPos + 1) hi t := by
  dsimp only
  set idxPos := hdrEndPos + (P : ℤ) + 3
  set hi := idxPos + (cur : ℤ) + (rem : ℤ) + 3
  set D := (hdrEndPos - wSepPos).toNat
  set pU := wSepPos + 2 + (j : ℤ)
  set Am := Function.update A pU (.sym .varMark)
  have hpU_lt : pU < hdrEndPos + 1 := by simp [pU]; omega
  have hs1 : (SymProg.write (.sym .varMark) .left).Runs
      (mulTape A hdrEndPos P rem cur aDone prod) pU
      (mulTape Am hdrEndPos P rem cur aDone prod) (pU + 1) (wSepPos + 1) hi 1 := by
    have hw := SymProg.runs_write (.sym .varMark) .left
      (mulTape A hdrEndPos P rem cur aDone prod) pU
    simp only [KTMShift.delta_left, mulTape_update_lt hpU_lt] at hw
    exact hw.mono_band (by omega) (by omega)
  set dS := (hdrEndPos + 1 - (pU + 1)).toNat
  have hdS : pU + 1 + (dS : ℤ) = hdrEndPos + 1 := by omega
  have hs2 : (SymProg.scanR (symEq (.sym .idxSep))).Runs
      (mulTape Am hdrEndPos P rem cur aDone prod) (pU + 1)
      (mulTape Am hdrEndPos P rem cur aDone prod) (hdrEndPos + 1) (wSepPos + 1) hi (dS + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .idxSep))
      (mulTape Am hdrEndPos P rem cur aDone prod) (pU + 1) dS
      (fun q hq => by
        rw [mulTape_lt_hdrEnd (by omega)]; dsimp only [Am]
        rw [Function.update_of_ne (by omega)]
        exact symEq_of_ne (hclean _ (by omega) (by omega)).1)
      (by rw [hdS, show hdrEndPos + 1 = hdrEndPos + 1 + ((0 : ℕ) : ℤ) by omega,
            mulTape_rem hpr hrem (by omega)]; simp [mulRemList])
    rw [hdS] at hr; exact hr.mono_band (by omega) (by omega)
  have hs3 : (SymProg.move .left).Runs (mulTape Am hdrEndPos P rem cur aDone prod) (hdrEndPos + 1)
      (mulTape Am hdrEndPos P rem cur aDone prod) (hdrEndPos + 2) (wSepPos + 1) hi 1 := by
    have hr := SymProg.runs_move .left (mulTape Am hdrEndPos P rem cur aDone prod) (hdrEndPos + 1)
    simp only [KTMShift.delta_left, show hdrEndPos + 1 + 1 = hdrEndPos + 2 by omega] at hr
    exact hr.mono_band (by omega) (by omega)
  have hs4 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs
      (mulTape Am hdrEndPos P rem cur aDone prod) (hdrEndPos + 2)
      (mulTape Am hdrEndPos P rem cur aDone prod) (hdrEndPos + 2 + (prod : ℤ))
      (wSepPos + 1) hi (prod + 1) := by
    have hr := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g)
      (mulTape Am hdrEndPos P rem cur aDone prod) (hdrEndPos + 2) prod
      (fun q hq => by
        rw [show hdrEndPos + 2 + (q : ℤ) = hdrEndPos + 1 + ((q + 1 : ℕ) : ℤ) by omega,
          mulTape_rem hpr hrem (by omega), mulRemList_getElem hpr hrem]
        split_ifs <;> first | contradiction | omega | simp)
      (by rw [show hdrEndPos + 2 + (prod : ℤ) = hdrEndPos + 1 + ((prod + 1 : ℕ) : ℤ) by omega,
            mulTape_rem hpr hrem (by omega), mulRemList_getElem hpr hrem]
          split_ifs <;> first | omega | simp)
    exact hr.mono_band (by omega) (by omega)
  split_ifs with hlt
  · have hcellU : mulTape Am hdrEndPos P rem cur aDone prod (hdrEndPos + 2 + (prod : ℤ)) =
        .tok .uOne false := by
      rw [show hdrEndPos + 2 + (prod : ℤ) = hdrEndPos + 1 + ((prod + 1 : ℕ) : ℤ) by omega,
        mulTape_rem hpr hrem (by omega), mulRemList_getElem hpr hrem]
      split_ifs <;> first | contradiction | omega | rfl
    set T2 := Function.update (mulTape Am hdrEndPos P rem cur aDone prod)
      (hdrEndPos + 2 + (prod : ℤ)) (.sym .uMark)
    have hT2_eq : T2 = tapePatch (tapePatch Am (hdrEndPos + 1) (mulRemList P rem (prod + 1)))
        idxPos (mulIdxList cur aDone prod) := by
      funext i; dsimp only [T2, mulTape]
      by_cases h1 : i = hdrEndPos + 2 + (prod : ℤ)
      · subst h1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by simp [idxPos]; omega),
          show hdrEndPos + 2 + (prod : ℤ) = hdrEndPos + 1 + ((prod + 1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by rw [mulRemList_length (by omega) hrem]; omega),
          mulRemList_getElem (by omega) hrem]
        split_ifs <;> first | contradiction | omega | rfl
      · rw [Function.update_of_ne h1]
        by_cases hltI : i < idxPos
        · rw [tapePatch_apply_of_lt _ _ _ hltI, tapePatch_apply_of_lt _ _ _ hltI]
          by_cases hltR : i < hdrEndPos + 1
          · rw [tapePatch_apply_of_lt _ _ _ hltR, tapePatch_apply_of_lt _ _ _ hltR]
          · set u := (i - (hdrEndPos + 1)).toNat
            have hu : i = hdrEndPos + 1 + (u : ℤ) := by omega
            have hneU : u ≠ prod + 1 := by intro hc; apply h1; omega
            rw [hu, tapePatch_apply_of_mem _ _ _ (by rw [mulRemList_length hpr hrem]; omega),
              tapePatch_apply_of_mem _ _ _ (by rw [mulRemList_length (by omega) hrem]; omega),
              mulRemList_getElem hpr hrem, mulRemList_getElem (by omega) hrem]
            split_ifs <;> first | omega | rfl
        · by_cases hmemI : i < idxPos + ((mulIdxList cur aDone prod).length : ℤ)
          · set u := (i - idxPos).toNat
            rw [show i = idxPos + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
          · rw [tapePatch_apply_of_ge (l := mulIdxList cur aDone prod) _ _ (by omega),
              tapePatch_apply_of_ge (l := mulIdxList cur aDone prod) _ _ (by omega),
              tapePatch_apply_of_ge _ _ _
                (by rw [mulRemList_length hpr hrem]; simp [idxPos] at hltI; omega),
              tapePatch_apply_of_ge _ _ _
                (by rw [mulRemList_length (by omega) hrem]; simp [idxPos] at hltI; omega)]
    have ha1 : (SymProg.write (.sym .uMark) .left).Runs
        (mulTape Am hdrEndPos P rem cur aDone prod) (hdrEndPos + 2 + (prod : ℤ))
        T2 (hdrEndPos + 3 + (prod : ℤ)) (wSepPos + 1) hi 1 := by
      have hw := SymProg.runs_write (.sym .uMark) .left
        (mulTape Am hdrEndPos P rem cur aDone prod) (hdrEndPos + 2 + (prod : ℤ))
      simp only [KTMShift.delta_left,
        show hdrEndPos + 2 + (prod : ℤ) + 1 = hdrEndPos + 3 + (prod : ℤ) by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    set pQ := idxPos + ((cur + prod + 2 : ℕ) : ℤ)
    set dQ := (pQ - (hdrEndPos + 3 + (prod : ℤ))).toNat
    have hdQ : hdrEndPos + 3 + (prod : ℤ) + (dQ : ℤ) = pQ := by omega
    have ha2 : (SymProg.scanR (symEq (.sym .qEnd))).Runs T2 (hdrEndPos + 3 + (prod : ℤ))
        T2 pQ (wSepPos + 1) hi (dQ + 1) := by
      have hr := SymProg.runs_scanR (symEq (.sym .qEnd)) T2 (hdrEndPos + 3 + (prod : ℤ)) dQ
        (fun q hq => by
          rw [hT2_eq]
          set i := hdrEndPos + 3 + (prod : ℤ) + (q : ℤ)
          by_cases hltI : i < idxPos
          · rw [tapePatch_apply_of_lt _ _ _ hltI]
            set u := (i - (hdrEndPos + 1)).toNat
            rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [mulRemList_length (by omega) hrem]; omega),
              mulRemList_getElem (by omega) hrem]
            split_ifs <;> simp
          · set u := (i - idxPos).toNat
            rw [show i = idxPos + (u : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length ha]; omega),
              mulIdxList_getElem ha]
            have hule : u ≤ cur + 1 + prod := by omega
            split_ifs <;> first | omega | simp)
        (by rw [hdQ, hT2_eq]
            rw [tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length ha]; omega),
              mulIdxList_getElem ha]
            split_ifs <;> first | contradiction | omega | simp)
      rw [hdQ] at hr; exact hr.mono_band (by omega) (by omega)
    set T3 := Function.update T2 pQ (.tok .uOne false)
    have ha3 : (SymProg.write (.tok .uOne false) .left).Runs T2 pQ T3 (pQ + 1)
        (wSepPos + 1) hi 1 := by
      have hw := SymProg.runs_write (.tok .uOne false) .left T2 pQ
      simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
    have hT4eq : Function.update T3 (pQ + 1) (.sym .qEnd) =
        mulTape Am hdrEndPos P rem cur aDone (prod + 1) := by
      funext i; dsimp only [T3]; rw [hT2_eq]; dsimp only [mulTape]
      by_cases h1 : i = pQ + 1
      · subst h1; rw [Function.update_self,
          show pQ + 1 = idxPos + ((cur + (prod + 1) + 2 : ℕ) : ℤ) by simp [pQ]; omega,
          tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length ha]; omega), mulIdxList_getElem ha]
        split_ifs <;> first | contradiction | omega | rfl
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = pQ
        · subst h2; rw [Function.update_self,
            tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length ha]; omega),
            mulIdxList_getElem ha]
          split_ifs <;> first | contradiction | omega | rfl
        · rw [Function.update_of_ne h2]
          by_cases hltI : i < idxPos
          · rw [tapePatch_apply_of_lt _ _ _ hltI, tapePatch_apply_of_lt _ _ _ hltI]
          · by_cases hltQ : i < pQ
            · set u := (i - idxPos).toNat
              have hu : i = idxPos + (u : ℤ) := by omega
              rw [hu,
                tapePatch_apply_of_mem _ _ _
                  (by rw [mulIdxList_length ha]; simp [pQ] at hltQ; omega),
                tapePatch_apply_of_mem _ _ _
                  (by rw [mulIdxList_length ha]; simp [pQ] at hltQ; omega),
                mulIdxList_getElem ha, mulIdxList_getElem ha]
              have hule : u ≤ cur + 1 + prod := by simp [pQ] at hltQ; omega
              split_ifs <;> first | omega | rfl
            · rw [tapePatch_apply_of_ge (l := mulIdxList cur aDone prod) _ _
                    (by rw [mulIdxList_length ha]; simp [pQ] at h1 h2 hltQ ⊢; omega),
                tapePatch_apply_of_ge (l := mulIdxList cur aDone (prod + 1)) _ _
                    (by rw [mulIdxList_length ha]; simp [pQ] at h1 h2 hltQ ⊢; omega)]
    have ha4 : (SymProg.write (.sym .qEnd) .right).Runs T3 (pQ + 1)
        (mulTape Am hdrEndPos P rem cur aDone (prod + 1)) pQ (wSepPos + 1) hi 1 := by
      have hw := SymProg.runs_write (.sym .qEnd) .right T3 (pQ + 1)
      simp only [KTMShift.delta_right, hT4eq, show pQ + 1 + -1 = pQ by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    set dL := (pQ - pU).toNat
    have hdL : pQ - (dL : ℤ) = pU := by omega
    have ha5 : (SymProg.scanL (symEq (.sym .varMark))).Runs
        (mulTape Am hdrEndPos P rem cur aDone (prod + 1)) pQ
        (mulTape Am hdrEndPos P rem cur aDone (prod + 1)) pU (wSepPos + 1) hi (dL + 1) := by
      have hr := SymProg.runs_scanL (symEq (.sym .varMark))
        (mulTape Am hdrEndPos P rem cur aDone (prod + 1)) pQ dL
        (fun q hq => by
          set i := pQ - (q : ℤ)
          by_cases hlt1 : i < hdrEndPos + 1
          · rw [mulTape_lt_hdrEnd hlt1]; dsimp only [Am]
            rw [Function.update_of_ne (by omega)]
            exact symEq_of_ne (hclean _ (by omega) (by omega)).2
          · by_cases hlt2 : i < idxPos
            · set u := (i - (hdrEndPos + 1)).toNat
              rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                mulTape_rem (by omega) hrem (by simp [idxPos] at hlt2; omega),
                mulRemList_getElem (by omega) hrem]
              split_ifs <;> simp
            · set u := (i - idxPos).toNat
              rw [show i = idxPos + (u : ℤ) by omega,
                mulTape_idx ha (by omega), mulIdxList_getElem ha]
              split_ifs <;> simp)
        (by rw [hdL, mulTape_lt_hdrEnd hpU_lt]; simp [Am])
      rw [hdL] at hr; exact hr.mono_band (by omega) (by omega)
    have hRestA : Function.update (mulTape Am hdrEndPos P rem cur aDone (prod + 1)) pU
        (.tok .uOne false) = mulTape A hdrEndPos P rem cur aDone (prod + 1) := by
      rw [mulTape_update_lt hpU_lt]
      have : Function.update Am pU (.tok .uOne false) = A := by
        funext i; dsimp only [Am]
        by_cases h1 : i = pU
        · subst h1; simp [hmU]
        · rw [Function.update_of_ne h1, Function.update_of_ne h1]
      rw [this]
    have ha6 : (SymProg.write (.tok .uOne false) .left).Runs
        (mulTape Am hdrEndPos P rem cur aDone (prod + 1)) pU
        (mulTape A hdrEndPos P rem cur aDone (prod + 1)) (pU + 1) (wSepPos + 1) hi 1 := by
      have hw := SymProg.runs_write (.tok .uOne false) .left
        (mulTape Am hdrEndPos P rem cur aDone (prod + 1)) pU
      simp only [KTMShift.delta_left, hRestA] at hw
      exact hw.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_true (symEq (.tok .uOne false)) _
      (SymProg.write (.sym .flagErr) .stay) (by rw [hcellU]; simp)
      (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq ha6)))))
    have hdS_le : dS ≤ D := by omega
    have hdQ_le : dQ ≤ 3 * P + 6 := by omega
    have hdL_le : dL ≤ D + 3 * P + 8 := by omega
    exact ⟨_, by omega, hs1.seq (hs2.seq (hs3.seq (hs4.seq (hI.mono_band (by omega) (by omega)))))⟩
  · have hcellNotU : mulTape Am hdrEndPos P rem cur aDone prod (hdrEndPos + 2 + (prod : ℤ)) ≠
        .tok .uOne false := by
      rw [show hdrEndPos + 2 + (prod : ℤ) = hdrEndPos + 1 + ((prod + 1 : ℕ) : ℤ) by omega,
        mulTape_rem hpr hrem (by omega), mulRemList_getElem hpr hrem]
      split_ifs <;> first | contradiction | omega | simp
    have hw := SymProg.runs_write (.sym .flagErr) .stay
      (mulTape Am hdrEndPos P rem cur aDone prod) (hdrEndPos + 2 + (prod : ℤ))
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hI := SymProg.runs_ite_false (symEq (.tok .uOne false))
      ((SymProg.write (.sym .uMark) .left).seq <|
       (SymProg.scanR (symEq (.sym .qEnd))).seq <|
       (SymProg.write (.tok .uOne false) .left).seq <|
       (SymProg.write (.sym .qEnd) .right).seq <|
       (SymProg.scanL (symEq (.sym .varMark))).seq <|
       SymProg.write (.tok .uOne false) .left)
      _ (symEq_of_ne hcellNotU) hw
    have hdS_le : dS ≤ D := by omega
    exact ⟨_, by omega, hs1.seq (hs2.seq (hs3.seq (hs4.seq (hI.mono_band (by omega) (by omega)))))⟩

private theorem runs_mulInnerLoop {A : ℤ → MCAlpha} {wSepPos hdrEndPos : ℤ} {m P rem cur : ℕ}
    (hrem : rem ≤ P) (hcurRem : cur ≤ rem) (hord : wSepPos + 1 + (m : ℤ) + 1 < hdrEndPos)
    (hmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hafterM : A (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hclean : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
      A i ≠ .sym .idxSep ∧ A i ≠ .sym .varMark) :
    let idxPos := hdrEndPos + (P : ℤ) + 3
    let hi := idxPos + (cur : ℤ) + (rem : ℤ) + 3
    let D := (hdrEndPos - wSepPos).toNat
    ∀ (aDone : ℕ), aDone ≤ cur → ∀ (k : ℕ), k ≤ m → ∀ (prod : ℕ), prod ≤ rem →
      let j := m - k
      ∃ (AIn : ℤ → MCAlpha) (hIn : ℤ) (tIn : ℕ),
        (SymProg.loop (symEq (.tok .uOne false)) mulInnerStep).Runs
          (mulTape A hdrEndPos P rem cur aDone prod) (wSepPos + 2 + (j : ℤ))
          AIn hIn (wSepPos + 1) hi tIn ∧
        ((k ≤ rem - prod ∧ tIn ≤ k * (2 * D + 8 * P + 31) + 1 ∧
            AIn = mulTape A hdrEndPos P rem cur aDone (prod + k) ∧ hIn = wSepPos + 2 + (m : ℤ)) ∨
         (rem - prod < k ∧ tIn ≤ (rem - prod) * (2 * D + 8 * P + 31) + D + P + 13 ∧
            wSepPos + 1 ≤ hIn ∧ hIn ≤ hi ∧ AIn hIn = .sym .flagErr)) := by
  dsimp only; set idxPos := hdrEndPos + (P : ℤ) + 3; set hi := idxPos + (cur : ℤ) + (rem : ℤ) + 3
  set D := (hdrEndPos - wSepPos).toNat
  intro aDone ha k
  induction k with
  | zero =>
    intro _ prod hpr
    simp only [Nat.sub_zero, zero_mul, zero_add, add_zero]
    have hcell : mulTape A hdrEndPos P rem cur aDone prod (wSepPos + 2 + (m : ℤ)) ≠
        .tok .uOne false := by rw [mulTape_lt_hdrEnd (by omega)]; exact hafterM
    exact ⟨_, _, 1, (SymProg.runs_loop_stop (symEq (.tok .uOne false)) mulInnerStep _ _
      (symEq_of_ne hcell)).mono_band (by omega) (by omega),
      Or.inl ⟨Nat.zero_le _, le_refl 1, rfl, rfl⟩⟩
  | succ k ih =>
    intro hk prod hpr
    set j := m - (k + 1)
    have hj : j < m := by omega
    have hcellU : mulTape A hdrEndPos P rem cur aDone prod (wSepPos + 2 + (j : ℤ)) =
        .tok .uOne false := by rw [mulTape_lt_hdrEnd (by omega)]; exact hmU j hj
    have hst := runs_mulInnerStep (A := A) (wSepPos := wSepPos) (hdrEndPos := hdrEndPos)
      hrem hcurRem ha hpr hj hord (hmU j hj) hclean
    by_cases hlt : prod < rem
    · simp only [hlt] at hst
      obtain ⟨tStep, htStep, hrunStep⟩ := hst
      obtain ⟨AIn, hIn, tRest, hrunRest, hres⟩ := ih (by omega) (prod + 1) (by omega)
      rw [show m - k = j + 1 by omega] at hrunRest
      rw [show wSepPos + 2 + (j : ℤ) + 1 = wSepPos + 2 + ((j + 1 : ℕ) : ℤ) by omega] at hrunStep
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) mulInnerStep
        (by rw [hcellU]; simp) hrunStep hrunRest
      refine ⟨AIn, hIn, _, hcomb.mono_band (by omega) (by omega), ?_⟩
      rcases hres with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
      · have hmul : (k + 1) * (2 * D + 8 * P + 31) + 1 =
            k * (2 * D + 8 * P + 31) + 1 + (2 * D + 8 * P + 31) := by ring
        dsimp only [D] at *
        exact Or.inl ⟨by omega, by omega, by simpa [show prod + 1 + k = prod + (k + 1) by omega]
          using h3, h4⟩
      · have hsub : rem - prod = (rem - (prod + 1)) + 1 := by omega
        have hmul : (rem - prod) * (2 * D + 8 * P + 31) =
            (rem - (prod + 1)) * (2 * D + 8 * P + 31) + (2 * D + 8 * P + 31) := by rw [hsub]; ring
        dsimp only [D] at *
        exact Or.inr ⟨by omega, by omega, h3, h4, h5⟩
    · simp only [hlt] at hst
      obtain ⟨tStep, htStep, hrunStep⟩ := hst
      set AErr := Function.update (mulTape (Function.update A (wSepPos + 2 + (j : ℤ))
        (.sym .varMark)) hdrEndPos P rem cur aDone prod)
        (hdrEndPos + 2 + (prod : ℤ)) (.sym .flagErr)
      have hstop := (SymProg.runs_loop_stop (symEq (.tok .uOne false)) mulInnerStep AErr
        (hdrEndPos + 2 + (prod : ℤ))
        (by dsimp only [AErr]; rw [Function.update_self]; simp)).mono_band
        (lo' := wSepPos + 1) (hi' := hi) (by omega) (by omega)
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) mulInnerStep
        (by rw [hcellU]; simp) hrunStep hstop
      have hrem0 : rem - prod = 0 := by omega
      dsimp only [D] at *
      exact ⟨AErr, hdrEndPos + 2 + (prod : ℤ), _, hcomb.mono_band (by omega) (by omega),
        Or.inr ⟨by omega, by rw [hrem0]; omega, by omega, by omega, Function.update_self _ _ _⟩⟩

private theorem runs_mulOuterLoop {A : ℤ → MCAlpha} {wSepPos hdrEndPos : ℤ} {m P rem cur : ℕ}
    (hrem : rem ≤ P) (hcurRem : cur ≤ rem) (hord : wSepPos + 1 + (m : ℤ) + 1 < hdrEndPos)
    (hDom : A (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hafterM : A (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hclean : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
      A i ≠ .tok .domStart false ∧ A i ≠ .sym .idxSep ∧ A i ≠ .sym .idxStart ∧
      A i ≠ .sym .varMark ∧ A i ≠ .sym .flagErr) :
    let idxPos := hdrEndPos + (P : ℤ) + 3
    let hi := idxPos + (cur : ℤ) + (rem : ℤ) + 3
    let D := (hdrEndPos - wSepPos).toNat
    let K := 2 * D + 8 * P + 32
    ∀ (r : ℕ), r ≤ cur → ∀ (prod : ℕ), prod ≤ rem →
      let aDone := cur - r
      ∃ (AO : ℤ → MCAlpha) (hO : ℤ) (tO : ℕ),
        tO ≤ (min (r * m) (rem - prod) + r + 1) * K ∧
        (SymProg.loop (symEq (.tok .uOne false)) mulOuterBody).Runs
          (mulTape A hdrEndPos P rem cur aDone prod) (idxPos + 1 + (aDone : ℤ))
          AO hO (wSepPos + 1) hi tO ∧
        ((r * m ≤ rem - prod ∧ AO = mulTape A hdrEndPos P rem cur cur (prod + r * m) ∧
            hO = idxPos + 1 + (cur : ℤ)) ∨
         (rem - prod < r * m ∧ wSepPos + 1 ≤ hO ∧ hO ≤ hi ∧ AO hO = .sym .flagErr)) := by
  dsimp only; set idxPos := hdrEndPos + (P : ℤ) + 3; set hi := idxPos + (cur : ℤ) + (rem : ℤ) + 3
  set D := (hdrEndPos - wSepPos).toNat; set K := 2 * D + 8 * P + 32
  intro r
  induction r with
  | zero =>
    intro _ prod hpr
    simp only [Nat.sub_zero, zero_mul, Nat.zero_min, zero_add, one_mul, add_zero]
    have hcell : mulTape A hdrEndPos P rem cur cur prod (idxPos + 1 + (cur : ℤ)) =
        .sym .qStart := by
      rw [show idxPos + 1 + (cur : ℤ) = idxPos + ((cur + 1 : ℕ) : ℤ) by omega,
        mulTape_idx (le_refl _) (by omega), mulIdxList_getElem (le_refl _)]
      split_ifs <;> first | contradiction | omega | rfl
    exact ⟨_, _, 1, by dsimp only [K]; omega,
      (SymProg.runs_loop_stop (symEq (.tok .uOne false)) mulOuterBody _ _
        (by rw [hcell]; simp)).mono_band (by omega) (by omega),
      Or.inl ⟨Nat.zero_le _, rfl, rfl⟩⟩
  | succ r ih =>
    intro hr prod hpr
    set aDone := cur - (r + 1); have haLt : aDone < cur := by omega
    set pA := idxPos + 1 + (aDone : ℤ)
    have hcellU : mulTape A hdrEndPos P rem cur aDone prod pA = .tok .uOne false := by
      rw [show pA = idxPos + ((aDone + 1 : ℕ) : ℤ) by simp [pA]; omega,
        mulTape_idx (by omega) (by omega), mulIdxList_getElem (by omega)]
      split_ifs <;> first | contradiction | omega | rfl
    have hMarkEq : Function.update (mulTape A hdrEndPos P rem cur aDone prod) pA (.sym .argMark) =
        mulTape A hdrEndPos P rem cur (aDone + 1) prod := by
      funext i; dsimp only [mulTape]
      by_cases h1 : i = pA
      · subst h1; rw [Function.update_self,
          show pA = idxPos + ((aDone + 1 : ℕ) : ℤ) by simp [pA]; omega,
          tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length (by omega)]; omega),
          mulIdxList_getElem (by omega)]
        split_ifs <;> first | contradiction | omega | rfl
      · rw [Function.update_of_ne h1]
        by_cases hltI : i < idxPos
        · rw [tapePatch_apply_of_lt _ _ _ hltI, tapePatch_apply_of_lt _ _ _ hltI]
        · by_cases hmemI : i < idxPos + ((cur + prod + 3 : ℕ) : ℤ)
          · set u := (i - idxPos).toNat; have hu : i = idxPos + (u : ℤ) := by omega
            have hneU : u ≠ aDone + 1 := by intro hc; apply h1; omega
            rw [hu, tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length (by omega)]; omega),
              tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length (by omega)]; omega),
              mulIdxList_getElem (by omega), mulIdxList_getElem (by omega)]
            split_ifs <;> first | omega | rfl
          · rw [tapePatch_apply_of_ge (l := mulIdxList cur aDone prod) _ _
                  (by rw [mulIdxList_length (by omega)]; omega),
              tapePatch_apply_of_ge (l := mulIdxList cur (aDone + 1) prod) _ _
                  (by rw [mulIdxList_length (by omega)]; omega)]
    have ho1 : (SymProg.write (.sym .argMark) .right).Runs
        (mulTape A hdrEndPos P rem cur aDone prod) pA
        (mulTape A hdrEndPos P rem cur (aDone + 1) prod) (pA - 1) (wSepPos + 1) hi 1 := by
      have hw := SymProg.runs_write (.sym .argMark) .right
        (mulTape A hdrEndPos P rem cur aDone prod) pA
      simp only [KTMShift.delta_right, hMarkEq, show pA + -1 = pA - 1 by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    set dD := (pA - 1 - (wSepPos + 1)).toNat; have hdD : pA - 1 - (dD : ℤ) = wSepPos + 1 := by omega
    have ho2 : (SymProg.scanL (symEq (.tok .domStart false))).Runs
        (mulTape A hdrEndPos P rem cur (aDone + 1) prod) (pA - 1)
        (mulTape A hdrEndPos P rem cur (aDone + 1) prod) (wSepPos + 1)
        (wSepPos + 1) hi (dD + 1) := by
      have hr := SymProg.runs_scanL (symEq (.tok .domStart false))
        (mulTape A hdrEndPos P rem cur (aDone + 1) prod) (pA - 1) dD
        (fun q hq => by
          set i := pA - 1 - (q : ℤ)
          by_cases hlt1 : i < hdrEndPos + 1
          · rw [mulTape_lt_hdrEnd hlt1]; exact symEq_of_ne (hclean _ (by omega) (by omega)).1
          · by_cases hlt2 : i < idxPos
            · set u := (i - (hdrEndPos + 1)).toNat
              rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                mulTape_rem hpr hrem (by simp [idxPos] at hlt2; omega),
                mulRemList_getElem hpr hrem]
              split_ifs <;> simp
            · set u := (i - idxPos).toNat
              rw [show i = idxPos + (u : ℤ) by omega,
                mulTape_idx (by omega) (by omega), mulIdxList_getElem (by omega)]
              split_ifs <;> simp)
        (by rw [hdD, mulTape_lt_hdrEnd (by omega), hDom]; simp)
      rw [hdD] at hr; exact hr.mono_band (by omega) (by omega)
    have ho3 : (SymProg.move .left).Runs (mulTape A hdrEndPos P rem cur (aDone + 1) prod)
        (wSepPos + 1) (mulTape A hdrEndPos P rem cur (aDone + 1) prod) (wSepPos + 2)
        (wSepPos + 1) hi 1 := by
      have hr := SymProg.runs_move .left (mulTape A hdrEndPos P rem cur (aDone + 1) prod)
        (wSepPos + 1)
      simp only [KTMShift.delta_left, show wSepPos + 1 + 1 = wSepPos + 2 by omega] at hr
      exact hr.mono_band (by omega) (by omega)
    obtain ⟨AIn, hIn, tIn, hrunIn, hresIn⟩ := runs_mulInnerLoop hrem hcurRem hord hmU hafterM
      (fun i h1 h2 => ⟨(hclean i h1 h2).2.1, (hclean i h1 h2).2.2.2.1⟩)
      (aDone + 1) (by omega) m (le_refl m) prod hpr
    simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hrunIn
    rcases hresIn with ⟨hmLe, htIn, rfl, rfl⟩ | ⟨hremLt, htIn, hloE, hhiE, herrE⟩
    · have hcellNotErr : mulTape A hdrEndPos P rem cur (aDone + 1) (prod + m)
          (wSepPos + 2 + (m : ℤ)) ≠ .sym .flagErr := by
        rw [mulTape_lt_hdrEnd (by omega)]; exact (hclean _ (by omega) (by omega)).2.2.2.2
      set dI := (idxPos - (wSepPos + 2 + (m : ℤ))).toNat
      have hdI : wSepPos + 2 + (m : ℤ) + (dI : ℤ) = idxPos := by omega
      have ho5a : (SymProg.scanR (symEq (.sym .idxStart))).Runs
          (mulTape A hdrEndPos P rem cur (aDone + 1) (prod + m)) (wSepPos + 2 + (m : ℤ))
          (mulTape A hdrEndPos P rem cur (aDone + 1) (prod + m)) idxPos
          (wSepPos + 1) hi (dI + 1) := by
        have hr := SymProg.runs_scanR (symEq (.sym .idxStart))
          (mulTape A hdrEndPos P rem cur (aDone + 1) (prod + m)) (wSepPos + 2 + (m : ℤ)) dI
          (fun q hq => by
            set i := wSepPos + 2 + (m : ℤ) + (q : ℤ)
            by_cases hlt1 : i < hdrEndPos + 1
            · rw [mulTape_lt_hdrEnd hlt1]; exact symEq_of_ne (hclean _ (by omega) (by omega)).2.2.1
            · set u := (i - (hdrEndPos + 1)).toNat
              rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                mulTape_rem (by omega) hrem (by omega), mulRemList_getElem (by omega) hrem]
              split_ifs <;> simp)
          (by rw [hdI, show idxPos = idxPos + ((0 : ℕ) : ℤ) by omega,
                mulTape_idx (by omega) (by omega)]; simp [mulIdxList])
        rw [hdI] at hr; exact hr.mono_band (by omega) (by omega)
      have ho5b : (SymProg.move .left).Runs (mulTape A hdrEndPos P rem cur (aDone + 1) (prod + m))
          idxPos (mulTape A hdrEndPos P rem cur (aDone + 1) (prod + m)) (idxPos + 1)
          (wSepPos + 1) hi 1 := by
        have hr := SymProg.runs_move .left
          (mulTape A hdrEndPos P rem cur (aDone + 1) (prod + m)) idxPos
        simp only [KTMShift.delta_left] at hr; exact hr.mono_band (by omega) (by omega)
      have ho5c : (SymProg.scanR (fun g => !symEq (.sym .argMark) g)).Runs
          (mulTape A hdrEndPos P rem cur (aDone + 1) (prod + m)) (idxPos + 1)
          (mulTape A hdrEndPos P rem cur (aDone + 1) (prod + m))
          (idxPos + 1 + ((aDone + 1 : ℕ) : ℤ)) (wSepPos + 1) hi (aDone + 2) := by
        have hr := SymProg.runs_scanR (fun g => !symEq (.sym .argMark) g)
          (mulTape A hdrEndPos P rem cur (aDone + 1) (prod + m)) (idxPos + 1) (aDone + 1)
          (fun q hq => by
            rw [show idxPos + 1 + (q : ℤ) = idxPos + ((q + 1 : ℕ) : ℤ) by omega,
              mulTape_idx (by omega) (by omega), mulIdxList_getElem (by omega)]
            simp [show q + 1 ≤ aDone + 1 by omega])
          (by rw [show idxPos + 1 + ((aDone + 1 : ℕ) : ℤ) =
                    idxPos + ((aDone + 2 : ℕ) : ℤ) by omega,
                mulTape_idx (by omega) (by omega), mulIdxList_getElem (by omega)]
              by_cases hltC : aDone + 2 ≤ cur
              · simp [show ¬ (aDone + 2 ≤ aDone + 1) by omega, hltC]
              · simp [haLt, show aDone + 2 = cur + 1 by omega])
        exact hr.mono_band (by omega) (by omega)
      have hI := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop _
        (symEq_of_ne hcellNotErr) (ho5a.seq (ho5b.seq ho5c))
      have hbody := ho1.seq (ho2.seq (ho3.seq (hrunIn.seq (hI.mono_band (by omega) (by omega)))))
      obtain ⟨AO, hO, tR, htR, hRest, hres⟩ := ih (by omega) (prod + m) (by omega)
      rw [show cur - r = aDone + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) mulOuterBody
        (by rw [hcellU]; simp) hbody hRest
      have hdD_le : dD ≤ D + 2 * P + 4 := by omega
      have hdI_le : dI ≤ D + P + 4 := by omega
      have hminEq : min ((r + 1) * m) (rem - prod) = m + min (r * m) (rem - (prod + m)) := by
        have : (r + 1) * m = m + r * m := by ring
        omega
      have hK1 : m * (2 * D + 8 * P + 31) ≤ m * K := Nat.mul_le_mul_left m (by simp [K])
      dsimp only [D] at hK1
      have hmul : (m + min (r * m) (rem - (prod + m)) + (r + 1) + 1) * K =
          (min (r * m) (rem - (prod + m)) + r + 1) * K + m * K + K := by ring
      refine ⟨AO, hO, _, by rw [hminEq, hmul]; omega, hcomb.mono_band (by omega) (by omega), ?_⟩
      rcases hres with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
      · have hm2 : (r + 1) * m = m + r * m := by ring
        exact Or.inl ⟨by omega, by simpa [show prod + m + r * m = prod + (r + 1) * m by omega]
          using h2, h3⟩
      · have hm2 : (r + 1) * m = m + r * m := by ring
        exact Or.inr ⟨by omega, h2, h3, h4⟩
    · have hI := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop
        ((SymProg.scanR (symEq (.sym .idxStart))).seq <|
          (SymProg.move .left).seq (SymProg.scanR (fun g => !symEq (.sym .argMark) g)))
        (by rw [herrE]; simp) (SymProg.runs_nop AIn hIn)
      have hbody := ho1.seq (ho2.seq (ho3.seq (hrunIn.seq (hI.mono_band (by omega) (by omega)))))
      have hstop := (SymProg.runs_loop_stop (symEq (.tok .uOne false)) mulOuterBody AIn hIn
        (by rw [herrE]; simp)).mono_band (lo' := wSepPos + 1) (hi' := hi)
        (by omega) (by omega)
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) mulOuterBody
        (by rw [hcellU]; simp) hbody hstop
      have hdD_le : dD ≤ D + 2 * P + 4 := by omega
      have hm2 : m ≤ (r + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos r)
      have hminEq : min ((r + 1) * m) (rem - prod) = rem - prod := by omega
      have hK1 : (rem - prod) * (2 * D + 8 * P + 31) ≤ (rem - prod) * K :=
        Nat.mul_le_mul_left (rem - prod) (by simp [K])
      dsimp only [D] at hK1
      have hmul : (rem - prod + (r + 1) + 1) * K ≥ (rem - prod) * K + K := by
        have : (rem - prod + 1) * K = (rem - prod) * K + K := by ring
        have := Nat.mul_le_mul_right K (show rem - prod + 1 ≤ rem - prod + (r + 1) + 1 by omega)
        omega
      exact ⟨AIn, hIn, _, by rw [hminEq]; omega, hcomb.mono_band (by omega) (by omega),
        Or.inr ⟨by omega, hloE, hhiE, herrE⟩⟩

private theorem runs_mulIdxFinish {A : ℤ → MCAlpha} {wSepPos hdrEndPos : ℤ} {P rem cur prod : ℕ}
    (hrem : rem ≤ P) (hcur : 1 ≤ cur) (hcp : cur ≤ prod) (hcmLe : prod ≤ rem)
    (hord : wSepPos + 1 < hdrEndPos) (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank) :
    let idxPos := hdrEndPos + (P : ℤ) + 3
    let hi := idxPos + (cur : ℤ) + (rem : ℤ) + 3
    ∃ t ≤ 5 * P + 12 + (cur + 2) * (2 * (cur + prod + 3) + 12),
      mulIdxFinish.Runs (mulTape A hdrEndPos P rem cur cur prod) (idxPos + 1 + (cur : ℤ))
        (piIdxTape A hdrEndPos P rem prod) idxPos (wSepPos + 1) hi t := by
  dsimp only
  set idxPos := hdrEndPos + (P : ℤ) + 3; set hi := idxPos + (cur : ℤ) + (rem : ℤ) + 3
  set dSep := (idxPos + 1 + (cur : ℤ) - (hdrEndPos + 1)).toNat
  have hdSep : idxPos + 1 + (cur : ℤ) - (dSep : ℤ) = hdrEndPos + 1 := by omega
  have hf1 : (SymProg.scanL (symEq (.sym .idxSep))).Runs
      (mulTape A hdrEndPos P rem cur cur prod) (idxPos + 1 + (cur : ℤ))
      (mulTape A hdrEndPos P rem cur cur prod) (hdrEndPos + 1) (wSepPos + 1) hi (dSep + 1) := by
    have hr := SymProg.runs_scanL (symEq (.sym .idxSep))
      (mulTape A hdrEndPos P rem cur cur prod) (idxPos + 1 + (cur : ℤ)) dSep
      (fun q hq => by
        set i := idxPos + 1 + (cur : ℤ) - (q : ℤ)
        by_cases hltI : i < idxPos
        · set u := (i - (hdrEndPos + 1)).toNat
          rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
            mulTape_rem hcmLe hrem (by simp [idxPos] at hltI; omega),
            mulRemList_getElem hcmLe hrem]
          have huPos : 0 < u := by omega
          split_ifs <;> first | omega | simp
        · set u := (i - idxPos).toNat
          rw [show i = idxPos + (u : ℤ) by omega,
            mulTape_idx (le_refl _) (by omega), mulIdxList_getElem (le_refl _)]
          split_ifs <;> simp)
      (by rw [hdSep, show hdrEndPos + 1 = hdrEndPos + 1 + ((0 : ℕ) : ℤ) by omega,
            mulTape_rem hcmLe hrem (by omega)]; simp [mulRemList])
    rw [hdSep] at hr; exact hr.mono_band (by omega) (by omega)
  have hf2 : (SymProg.move .left).Runs (mulTape A hdrEndPos P rem cur cur prod) (hdrEndPos + 1)
      (mulTape A hdrEndPos P rem cur cur prod) (hdrEndPos + 2) (wSepPos + 1) hi 1 := by
    have hr := SymProg.runs_move .left (mulTape A hdrEndPos P rem cur cur prod) (hdrEndPos + 1)
    simp only [KTMShift.delta_left, show hdrEndPos + 1 + 1 = hdrEndPos + 2 by omega] at hr
    exact hr.mono_band (by omega) (by omega)
  let remL (done : ℕ) : List MCAlpha :=
    [MCAlpha.sym .idxSep] ++ List.replicate done (.tok .uOne false) ++
      List.replicate (prod - done) (.sym .uMark) ++
      List.replicate (rem - prod) (.tok .uOne false) ++
      List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd]
  have hremL_len (done : ℕ) (hd : done ≤ prod) : (remL done).length = P + 2 := by
    simp only [remL, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  let mkU (done : ℕ) : ℤ → MCAlpha :=
    tapePatch (tapePatch A (hdrEndPos + 1) (remL done)) idxPos (mulIdxList cur cur prod)
  have hmkU_get (done : ℕ) (hd : done ≤ prod) (k : ℕ) (hk : k < P + 2) :
      mkU done (hdrEndPos + 1 + (k : ℤ)) =
        if k = 0 then .sym .idxSep
        else if k ≤ done then .tok .uOne false
        else if k ≤ prod then .sym .uMark
        else if k ≤ rem then .tok .uOne false
        else if k ≤ P then .sym .pad else .sym .idxEnd := by
    dsimp only [mkU]
    rw [tapePatch_apply_of_lt _ _ _ (by omega),
      tapePatch_apply_of_mem _ _ _ (by rw [hremL_len done hd]; exact hk)]
    cases k with
    | zero => simp [remL]
    | succ k' =>
      simp only [remL, List.cons_append, List.nil_append, List.getElem_cons_succ, List.append_assoc,
        Nat.add_one_ne_zero, ↓reduceIte]
      by_cases h1 : k' < done
      · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
        simp [show k' + 1 ≤ done by omega]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases h2 : k' < prod
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          simp [show ¬ (k' + 1 ≤ done) by omega, show k' + 1 ≤ prod by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          by_cases h3 : k' < rem
          · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
            simp [show ¬ (k' + 1 ≤ done) by omega, show ¬ (k' + 1 ≤ prod) by omega,
              show k' + 1 ≤ rem by omega]
          · rw [List.getElem_append_right (by simp; omega)]
            by_cases h4 : k' < P
            · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
              simp [show ¬ (k' + 1 ≤ done) by omega, show ¬ (k' + 1 ≤ prod) by omega,
                show ¬ (k' + 1 ≤ rem) by omega, show k' + 1 ≤ P by omega]
            · rw [List.getElem_append_right (by simp; omega)]
              simp [show ¬ (k' + 1 ≤ done) by omega, show ¬ (k' + 1 ≤ prod) by omega,
                show ¬ (k' + 1 ≤ rem) by omega, show ¬ (k' + 1 ≤ P) by omega]
  have hUnmark : ∀ (r : ℕ) (hr : r ≤ prod),
      let done := prod - r
      (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).Runs
        (mkU done) (hdrEndPos + 2 + (done : ℤ)) (mkU prod) (hdrEndPos + 2 + (prod : ℤ))
        (wSepPos + 1) hi (2 * r + 1) := by
    intro r
    induction r with
    | zero =>
      intro _; simp only [Nat.sub_zero, mul_zero, zero_add]
      have hcell : mkU prod (hdrEndPos + 2 + (prod : ℤ)) ≠ .sym .uMark := by
        rw [show hdrEndPos + 2 + (prod : ℤ) = hdrEndPos + 1 + ((prod + 1 : ℕ) : ℤ) by omega,
          hmkU_get prod (le_refl _) (prod + 1) (by omega)]
        split_ifs <;> first | contradiction | omega | simp
      exact (SymProg.runs_loop_stop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)
        _ _ (symEq_of_ne hcell)).mono_band (by omega) (by omega)
    | succ r ih =>
      intro hr; set done := prod - (r + 1)
      have hcellM : mkU done (hdrEndPos + 2 + (done : ℤ)) = .sym .uMark := by
        rw [show hdrEndPos + 2 + (done : ℤ) = hdrEndPos + 1 + ((done + 1 : ℕ) : ℤ) by omega,
          hmkU_get done (by omega) (done + 1) (by omega)]
        simp only [Nat.add_one_ne_zero, show ¬ (done + 1 ≤ done) by omega,
          show done + 1 ≤ prod by omega, ↓reduceIte]
      have hUpdM : Function.update (mkU done) (hdrEndPos + 2 + (done : ℤ)) (.tok .uOne false) =
          mkU (done + 1) := by
        funext i
        by_cases h1 : i = hdrEndPos + 2 + (done : ℤ)
        · subst h1; rw [Function.update_self,
            show hdrEndPos + 2 + (done : ℤ) = hdrEndPos + 1 + ((done + 1 : ℕ) : ℤ) by omega,
            hmkU_get (done + 1) (by omega) (done + 1) (by omega)]; simp
        · rw [Function.update_of_ne h1]
          by_cases hlt1 : i < hdrEndPos + 1
          · dsimp only [mkU]; rw [tapePatch_apply_of_lt _ _ _ (by omega),
              tapePatch_apply_of_lt _ _ _ hlt1, tapePatch_apply_of_lt _ _ _ (by omega),
              tapePatch_apply_of_lt _ _ _ hlt1]
          · by_cases hlt2 : i < idxPos
            · set u := (i - (hdrEndPos + 1)).toNat
              have hneU : u ≠ done + 1 := by intro hc; apply h1; omega
              rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
                hmkU_get done (by omega) u (by simp [idxPos] at hlt2; omega),
                hmkU_get (done + 1) (by omega) u (by simp [idxPos] at hlt2; omega)]
              by_cases h0 : u = 0
              · simp [h0]
              · by_cases hle : u ≤ done
                · simp [h0, hle, show u ≤ done + 1 by omega]
                · simp [h0, hle, show ¬ (u ≤ done + 1) by omega]
            · dsimp only [mkU]
              by_cases hmemI : i < idxPos + ((mulIdxList cur cur prod).length : ℤ)
              · set u := (i - idxPos).toNat
                rw [show i = idxPos + (u : ℤ) by omega,
                  tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
              · have hI : hdrEndPos + (P : ℤ) + 3 ≤ i := by simp [idxPos] at hlt2; omega
                rw [tapePatch_apply_of_ge (l := mulIdxList cur cur prod) _ _ (by omega),
                  tapePatch_apply_of_ge (l := mulIdxList cur cur prod) _ _ (by omega),
                  tapePatch_apply_of_ge (l := remL done) _ _
                    (by rw [hremL_len done (by omega)]; omega),
                  tapePatch_apply_of_ge (l := remL (done + 1)) _ _
                    (by rw [hremL_len (done + 1) (by omega)]; omega)]
      have hw := SymProg.runs_write (.tok .uOne false) .left (mkU done) (hdrEndPos + 2 + (done : ℤ))
      simp only [KTMShift.delta_left, hUpdM,
        show hdrEndPos + 2 + (done : ℤ) + 1 = hdrEndPos + 2 + ((done + 1 : ℕ) : ℤ) by omega] at hw
      have hRest := ih (by omega); rw [show prod - r = done + 1 by omega] at hRest
      have hcomb := SymProg.runs_loop_step (symEq (.sym .uMark))
        (SymProg.write (.tok .uOne false) .left) (by rw [hcellM]; simp)
        (hw.mono_band (by omega) (by omega)) hRest
      rw [show 1 + (2 * r + 1) + 1 = 2 * (r + 1) + 1 by omega] at hcomb
      exact hcomb.mono_band (by omega) (by omega)
  have hmkU0 : mkU 0 = mulTape A hdrEndPos P rem cur cur prod := by
    simp [mkU, remL, mulTape, mulRemList, idxPos]
  have hmkUP : mkU prod = tapePatch (piRemTape A hdrEndPos P rem) idxPos
      (mulIdxList cur cur prod) := by
    funext i
    by_cases hlt1 : i < hdrEndPos + 1
    · dsimp only [mkU, piRemTape_eq]
      rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ hlt1,
        tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ hlt1]
    · by_cases hlt2 : i < idxPos
      · set u := (i - (hdrEndPos + 1)).toNat
        rw [show i = hdrEndPos + 1 + (u : ℤ) by omega,
          hmkU_get prod (le_refl _) u (by simp [idxPos] at hlt2; omega),
          tapePatch_apply_of_lt _ _ _ (by omega)]
        dsimp only [piRemTape_eq]
        rw [tapePatch_apply_of_mem _ _ _ (by simp; omega), piRemList_getElem P rem u hrem]
        by_cases h0 : u = 0
        · simp [h0]
        · by_cases hp : u ≤ prod
          · simp [h0, hp, show u ≤ rem by omega]
          · simp [h0, hp]
      · dsimp only [mkU, piRemTape_eq]
        by_cases hmemI : i < idxPos + ((mulIdxList cur cur prod).length : ℤ)
        · set u := (i - idxPos).toNat
          rw [show i = idxPos + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by omega), tapePatch_apply_of_mem _ _ _ (by omega)]
        · have hI : hdrEndPos + (P : ℤ) + 3 ≤ i := by simp [idxPos] at hlt2; omega
          rw [tapePatch_apply_of_ge (l := mulIdxList cur cur prod) _ _ (by omega),
            tapePatch_apply_of_ge (l := mulIdxList cur cur prod) _ _ (by omega),
            tapePatch_apply_of_ge (l := remL prod) _ _ (by rw [hremL_len prod (le_refl _)]; omega),
            tapePatch_apply_of_ge _ _ _ (by simp; omega)]
  have hf3 := hUnmark prod (le_refl prod)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero, hmkU0, hmkUP] at hf3
  set TPre := tapePatch (piRemTape A hdrEndPos P rem) idxPos (mulIdxList cur cur prod)
  set dBI := (idxPos - (hdrEndPos + 2 + (prod : ℤ))).toNat
  have hdBI : hdrEndPos + 2 + (prod : ℤ) + (dBI : ℤ) = idxPos := by omega
  have hf4 : (SymProg.scanR (symEq (.sym .idxStart))).Runs TPre (hdrEndPos + 2 + (prod : ℤ))
      TPre idxPos (wSepPos + 1) hi (dBI + 1) := by
    have hr := SymProg.runs_scanR (symEq (.sym .idxStart)) TPre (hdrEndPos + 2 + (prod : ℤ)) dBI
      (fun q hq => by
        dsimp only [TPre]; rw [tapePatch_apply_of_lt _ _ _ (by omega)]; dsimp only [piRemTape_eq]
        rw [show hdrEndPos + 2 + (prod : ℤ) + (q : ℤ) =
              hdrEndPos + 1 + ((prod + 1 + q : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp at hq ⊢; omega),
          piRemList_getElem P rem (prod + 1 + q) hrem]
        split_ifs <;> simp)
      (by rw [hdBI]; dsimp only [TPre]
          have h0 := tapePatch_apply_of_mem (piRemTape A hdrEndPos P rem) idxPos
            (mulIdxList cur cur prod) (k := 0) (by rw [mulIdxList_length (le_refl _)]; omega)
          simp only [Nat.cast_zero, add_zero, mulIdxList, List.cons_append, List.nil_append,
            List.getElem_cons_zero] at h0
          simp only [mulIdxList, List.cons_append, List.nil_append]
          rw [h0]; simp)
    rw [hdBI] at hr; exact hr.mono_band (by omega) (by omega)
  obtain ⟨tCol, htCol, hCol⟩ := runs_collapseProd hrem hcur hcp hcmLe hbl
  exact ⟨_, by omega, hf1.seq (hf2.seq (hf3.seq (hf4.seq (hCol.mono_band (by omega) (by omega)))))⟩

theorem runs_mulIdxByDom {A : ℤ → MCAlpha} {wSepPos hdrEndPos : ℤ} {m P rem cur : ℕ}
    (hm : 1 ≤ m) (hrem : rem ≤ P) (hcur : 1 ≤ cur) (hcurRem : cur ≤ rem)
    (hord : wSepPos + 1 + (m : ℤ) + 1 < hdrEndPos)
    (hDom : A (wSepPos + 1) = .tok .domStart false)
    (hmU : ∀ k : ℕ, k < m → A (wSepPos + 2 + (k : ℤ)) = .tok .uOne false)
    (hafterM : A (wSepPos + 2 + (m : ℤ)) ≠ .tok .uOne false)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank)
    (hclean : ∀ i : ℤ, wSepPos + 1 < i → i ≤ hdrEndPos →
      A i ≠ .tok .domStart false ∧ A i ≠ .sym .idxSep ∧ A i ≠ .sym .idxStart ∧
      A i ≠ .sym .varMark ∧ A i ≠ .sym .flagErr) :
    let idxPos := hdrEndPos + (P : ℤ) + 3
    let hi := idxPos + (cur : ℤ) + (rem : ℤ) + 3
    let D := (hdrEndPos - wSepPos).toNat
    ∃ (AFin : ℤ → MCAlpha) (hFin : ℤ) (t : ℕ),
      t ≤ (min (cur * m) rem + 2 * cur + 5) * (2 * D + 8 * P + 32) ∧
      mulIdxByDom.Runs (piIdxTape A hdrEndPos P rem cur) idxPos AFin hFin (wSepPos + 1) hi t ∧
      ((cur * m ≤ rem ∧ AFin = piIdxTape A hdrEndPos P rem (cur * m) ∧ hFin = idxPos) ∨
       (rem < cur * m ∧ wSepPos + 1 ≤ hFin ∧ hFin ≤ hi ∧ AFin hFin = .sym .flagErr)) := by
  dsimp only
  set idxPos := hdrEndPos + (P : ℤ) + 3; set hi := idxPos + (cur : ℤ) + (rem : ℤ) + 3
  set D := (hdrEndPos - wSepPos).toNat; set K := 2 * D + 8 * P + 32
  have hpiIdx_get (k : ℕ) (hk : k < cur + 2) :
      piIdxTape A hdrEndPos P rem cur (idxPos + (k : ℤ)) =
        ([MCAlpha.sym .idxStart] ++ List.replicate cur (.tok .uOne false) ++
          [.sym .qEnd])[k]'(by simp; omega) :=
    tapePatch_apply_of_mem _ idxPos _ (by simp; omega)
  have hInit1 : (SymProg.scanR (symEq (.sym .qEnd))).Runs (piIdxTape A hdrEndPos P rem cur) idxPos
      (piIdxTape A hdrEndPos P rem cur) (idxPos + ((cur + 1 : ℕ) : ℤ))
      (wSepPos + 1) hi (cur + 2) := by
    have hr := SymProg.runs_scanR (symEq (.sym .qEnd)) (piIdxTape A hdrEndPos P rem cur) idxPos
      (cur + 1)
      (fun q hq => by
        rw [hpiIdx_get q (by omega), piIdxList_getElem cur q]
        split_ifs <;> first | omega | simp)
      (by rw [hpiIdx_get (cur + 1) (by omega), piIdxList_getElem cur (cur + 1)]
          split_ifs <;> first | contradiction | omega | simp)
    exact hr.mono_band (by omega) (by omega)
  set I1 := Function.update (piIdxTape A hdrEndPos P rem cur)
    (idxPos + ((cur + 1 : ℕ) : ℤ)) (.sym .qStart)
  have hInit2 : (SymProg.write (.sym .qStart) .left).Runs (piIdxTape A hdrEndPos P rem cur)
      (idxPos + ((cur + 1 : ℕ) : ℤ)) I1 (idxPos + ((cur + 2 : ℕ) : ℤ)) (wSepPos + 1) hi 1 := by
    have hw := SymProg.runs_write (.sym .qStart) .left (piIdxTape A hdrEndPos P rem cur)
      (idxPos + ((cur + 1 : ℕ) : ℤ))
    simp only [KTMShift.delta_left,
      show idxPos + ((cur + 1 : ℕ) : ℤ) + 1 = idxPos + ((cur + 2 : ℕ) : ℤ) by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  have hInitEq : Function.update I1 (idxPos + ((cur + 2 : ℕ) : ℤ)) (.sym .qEnd) =
      mulTape A hdrEndPos P rem cur 0 0 := by
    funext i; dsimp only [I1, mulTape, piIdxTape_eq, piRemTape_eq]
    have hrem0 : mulRemList P rem 0 = [.sym .idxSep] ++ List.replicate rem (.tok .uOne false) ++
        List.replicate (P - rem) (.sym .pad) ++ [.sym .idxEnd] := by simp [mulRemList]
    rw [hrem0]
    by_cases h1 : i = idxPos + ((cur + 2 : ℕ) : ℤ)
    · subst h1; rw [Function.update_self,
        tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length (Nat.zero_le _)]; omega),
        mulIdxList_getElem (Nat.zero_le _)]
      split_ifs <;> first | contradiction | omega | rfl
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = idxPos + ((cur + 1 : ℕ) : ℤ)
      · subst h2; rw [Function.update_self,
          tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length (Nat.zero_le _)]; omega),
          mulIdxList_getElem (Nat.zero_le _)]
        split_ifs <;> first | contradiction | omega | rfl
      · rw [Function.update_of_ne h2]
        by_cases hltI : i < idxPos
        · rw [tapePatch_apply_of_lt _ _ _ hltI, tapePatch_apply_of_lt _ _ _ hltI]
        · by_cases hltQ : i < idxPos + ((cur + 1 : ℕ) : ℤ)
          · set u := (i - idxPos).toNat
            rw [show i = idxPos + (u : ℤ) by omega, tapePatch_apply_of_mem _ _ _ (by simp; omega),
              tapePatch_apply_of_mem _ _ _ (by rw [mulIdxList_length (Nat.zero_le _)]; omega),
              piIdxList_getElem cur u, mulIdxList_getElem (Nat.zero_le _)]
            have hule : u ≤ cur := by omega
            split_ifs <;> first | omega | rfl
          · rw [tapePatch_apply_of_ge (l := [MCAlpha.sym .idxStart] ++
                  List.replicate cur (MCAlpha.tok .uOne false) ++ [MCAlpha.sym .qEnd]) _ _
                  (by simp; omega),
              tapePatch_apply_of_ge (l := mulIdxList cur 0 0) _ _
                (by rw [mulIdxList_length (Nat.zero_le _)]; omega)]
  have hInit3 : (SymProg.write (.sym .qEnd) .right).Runs I1 (idxPos + ((cur + 2 : ℕ) : ℤ))
      (mulTape A hdrEndPos P rem cur 0 0) (idxPos + ((cur + 1 : ℕ) : ℤ)) (wSepPos + 1) hi 1 := by
    have hw := SymProg.runs_write (.sym .qEnd) .right I1 (idxPos + ((cur + 2 : ℕ) : ℤ))
    simp only [KTMShift.delta_right, hInitEq,
      show idxPos + ((cur + 2 : ℕ) : ℤ) + -1 = idxPos + ((cur + 1 : ℕ) : ℤ) by omega] at hw
    exact hw.mono_band (by omega) (by omega)
  have hInit4 : (SymProg.scanL (symEq (.sym .idxStart))).Runs (mulTape A hdrEndPos P rem cur 0 0)
      (idxPos + ((cur + 1 : ℕ) : ℤ)) (mulTape A hdrEndPos P rem cur 0 0) idxPos
      (wSepPos + 1) hi (cur + 2) := by
    have hr := SymProg.runs_scanL (symEq (.sym .idxStart)) (mulTape A hdrEndPos P rem cur 0 0)
      (idxPos + ((cur + 1 : ℕ) : ℤ)) (cur + 1)
      (fun q hq => by
        rw [show idxPos + ((cur + 1 : ℕ) : ℤ) - (q : ℤ) = idxPos + ((cur + 1 - q : ℕ) : ℤ) by omega,
          mulTape_idx (Nat.zero_le _) (by omega), mulIdxList_getElem (Nat.zero_le _)]
        split_ifs <;> first | omega | simp)
      (by rw [show idxPos + ((cur + 1 : ℕ) : ℤ) - ((cur + 1 : ℕ) : ℤ) = idxPos + ((0 : ℕ) : ℤ) by
            omega, mulTape_idx (Nat.zero_le _) (by omega)]; simp [mulIdxList])
    rw [show idxPos + ((cur + 1 : ℕ) : ℤ) - ((cur + 1 : ℕ) : ℤ) = idxPos by omega] at hr
    exact hr.mono_band (by omega) (by omega)
  have hInit5 : (SymProg.move .left).Runs (mulTape A hdrEndPos P rem cur 0 0) idxPos
      (mulTape A hdrEndPos P rem cur 0 0) (idxPos + 1) (wSepPos + 1) hi 1 := by
    have hr := SymProg.runs_move .left (mulTape A hdrEndPos P rem cur 0 0) idxPos
    simp only [KTMShift.delta_left] at hr; exact hr.mono_band (by omega) (by omega)
  obtain ⟨AO, hO, tO, htO, hrunO, hresO⟩ := runs_mulOuterLoop hrem hcurRem hord hDom hmU hafterM
    hclean cur (le_refl cur) 0 (Nat.zero_le rem)
  simp only [Nat.sub_self, Nat.sub_zero, Nat.cast_zero, add_zero, zero_add] at hrunO htO hresO
  have htO' : tO ≤ (min (cur * m) rem + cur + 1) * K := htO
  rcases hresO with ⟨hcmLe, rfl, rfl⟩ | ⟨hremLt, hloE, hhiE, herrE⟩
  · set prod := cur * m
    have hcellNotErr : mulTape A hdrEndPos P rem cur cur prod (idxPos + 1 + (cur : ℤ)) ≠
        .sym .flagErr := by
      rw [show idxPos + 1 + (cur : ℤ) = idxPos + ((cur + 1 : ℕ) : ℤ) by omega,
        mulTape_idx (le_refl _) (by omega), mulIdxList_getElem (le_refl _)]
      split_ifs <;> first | contradiction | omega | simp
    obtain ⟨tF, htF, hFin⟩ := runs_mulIdxFinish hrem hcur (Nat.le_mul_of_pos_right cur hm) hcmLe
      (by omega) hbl
    have hI := SymProg.runs_ite_false (symEq (.sym .flagErr)) SymProg.nop mulIdxFinish
      (symEq_of_ne hcellNotErr) hFin
    have hCol_le : (cur + 2) * (2 * (cur + cur * m + 3) + 12) ≤ (cur + 2) * K :=
      Nat.mul_le_mul_left (cur + 2) (by simp [K]; omega)
    have htF_le : tF ≤ (cur + 2) * K + 5 * P + 12 := by omega
    have hK_le : 2 * cur + 5 * P + 20 ≤ 2 * K := by simp [K]; omega
    have htO_prod : tO ≤ (min prod rem + cur + 1) * K := htO'
    have htot : (min prod rem + 2 * cur + 5) * K =
        (min prod rem + cur + 1) * K + (cur + 2) * K + 2 * K := by ring
    exact ⟨piIdxTape A hdrEndPos P rem prod, idxPos, _, by omega,
      hInit1.seq (hInit2.seq (hInit3.seq (hInit4.seq (hInit5.seq
        (hrunO.seq (hI.mono_band (by omega) (by omega))))))),
      Or.inl ⟨hcmLe, rfl, rfl⟩⟩
  · have hI := SymProg.runs_ite_true (symEq (.sym .flagErr)) SymProg.nop mulIdxFinish
      (by rw [herrE]; simp) (SymProg.runs_nop AO hO)
    have htot : (min (cur * m) rem + cur + 1) * K + K ≤ (min (cur * m) rem + 2 * cur + 5) * K := by
      have h1 : (min (cur * m) rem + cur + 2) * K = (min (cur * m) rem + cur + 1) * K + K := by ring
      rw [← h1]; exact Nat.mul_le_mul_right K (by omega)
    exact ⟨AO, hO, _, by simp [K] at htO' htot ⊢; omega,
      hInit1.seq (hInit2.seq (hInit3.seq (hInit4.seq (hInit5.seq
        (hrunO.seq (hI.mono_band (by omega) (by omega))))))),
      Or.inr ⟨hremLt, hloE, hhiE, herrE⟩⟩

end Papers.arxiv_2502_12939
