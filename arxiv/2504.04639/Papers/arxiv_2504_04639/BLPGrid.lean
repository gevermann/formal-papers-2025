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

public import Papers.arxiv_2504_04639.BLPSuperGrid
public import Papers.arxiv_2504_04639.BLPGridBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3.2 (Part 2): 5-Ary BLP Grid Pattern and Theorem `th:BLP_main`

This module completes Section 6.3.2 of Larrauri (`arXiv:2504.04639`, `main.tex:2152-2183`) and
assembles **Theorem `th:BLP_main`** (`main.tex:480-490`):

- `blpGridBlockSpec`, `blpGridPatternInst`, `blpGridPattern`: 5-ary polynomial-time pattern over
  `K_2^5`.
- `th_BLP_main`: parts (1)–(4) for `BLP`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section BLPGridPattern

/-- 5-ary `PatternBlockSpec` for the 2-ary BLP grid interpretation (`main.tex:2152-2183`). -/
@[expose] def blpGridBlockSpec : PatternBlockSpec gridSig 5 where
  domAr := 2
  domAr_le := by decide
  relAr
    | .O => 2
    | .E1 => 4
    | .E2 => 5
  relAr_le R := by cases R <;> decide
  projMap
    | .O, _ => [0, 1]
    | .E1, i => if i.val = 0 then [0, 0, 1, 1] else [0, 1, 1, 1]
    | .E2, i => if i.val = 0 then [0, 0, 0, 1, 1] else [0, 1, 1, 1, 1]
  projMap_len R i := by cases R <;> fin_cases i <;> decide
  projMap_lt R i y hy := by cases R <;> fin_cases i <;> (change y < 2; simp at hy; omega)
  globArs _ := [2, 2, 3, 2]
  globEqs _ := [((0, 0), [0, 0]), ((1, 1), [1, 0]),
                ((2, 2), [2, 0, 1]), ((2, 2), [1, 2, 0]), ((3, 2), [0, 1, 1])]
  refIdx _ := 0
  refIdx_lt _ := by decide
  refAr := 2
  refAr_eq _ := rfl
  globValid _ := by
    refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 5; simp at ha; omega, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide, fun y hy => by
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
          or_false] at hy ⊢; omega⟩
  relGadget
    | .O => ⟨[], [⟨.prev, .prev, [0, 0]⟩]⟩
    | .E1 => ⟨[], [⟨.glob 1, .prev, [0, 1, 0, 1]⟩, ⟨.glob 1, .prev, [1, 0, 0, 1]⟩]⟩
    | .E2 => ⟨[], [⟨.glob 3, .prev, [0, 1, 1, 0, 1]⟩, ⟨.glob 3, .prev, [1, 0, 1, 0, 1]⟩,
                   ⟨.glob 3, .prev, [1, 1, 0, 0, 1]⟩]⟩
  relGadget_valid _ R := by
    cases R <;> refine ⟨(fun a ha => by cases ha), fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · subst he; exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  originGadget := ⟨[], [⟨.prev, .prev, [0, 0]⟩]⟩
  originGadget_valid _ := by
    refine ⟨(fun a ha => by cases ha), fun e he => ?_⟩
    simp only [List.mem_singleton] at he; subst he
    exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  stepGadgets :=
    [ ⟨[4], [⟨.glob 1, .aux 0, [0, 1, 0, 1]⟩, ⟨.glob 1, .aux 0, [1, 0, 0, 1]⟩,
             ⟨.prev, .aux 0, [0, 0, 1, 1]⟩, ⟨.next, .aux 0, [0, 1, 1, 1]⟩]⟩,
      ⟨[5], [⟨.glob 3, .aux 0, [0, 1, 1, 0, 1]⟩, ⟨.glob 3, .aux 0, [1, 0, 1, 0, 1]⟩,
             ⟨.glob 3, .aux 0, [1, 1, 0, 0, 1]⟩,
             ⟨.prev, .aux 0, [0, 0, 0, 1, 1]⟩, ⟨.next, .aux 0, [0, 1, 1, 1, 1]⟩]⟩ ]
  defaultStep :=
    ⟨[4], [⟨.glob 1, .aux 0, [0, 1, 0, 1]⟩, ⟨.glob 1, .aux 0, [1, 0, 0, 1]⟩,
           ⟨.prev, .aux 0, [0, 0, 1, 1]⟩, ⟨.next, .aux 0, [0, 1, 1, 1]⟩]⟩
  stepAuxLen := 1
  stepAuxLen_eq g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rfl
  stepGadget_valid _ g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 5; simp at ha; omega, fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl | rfl | rfl <;>
        exact ⟨by simp, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl | rfl | rfl <;>
        exact ⟨by simp, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩
  steps := aipWarmupBlockSpec.steps
  globArs_poly := ComputableInPolyTime.const [2, 2, 3, 2]
  globEqs_poly := ComputableInPolyTime.const [((0, 0), [0, 0]), ((1, 1), [1, 0]),
    ((2, 2), [2, 0, 1]), ((2, 2), [1, 2, 0]), ((3, 2), [0, 1, 1])]
  refIdx_poly := ComputableInPolyTime.const 0
  steps_poly := aipWarmupBlockSpec.steps_poly

private theorem blpGridBlockSpec_stepAt_0 : blpGridBlockSpec.stepAt 0 =
    ⟨[4], [⟨.glob 1, .aux 0, [0, 1, 0, 1]⟩, ⟨.glob 1, .aux 0, [1, 0, 0, 1]⟩,
           ⟨.prev, .aux 0, [0, 0, 1, 1]⟩, ⟨.next, .aux 0, [0, 1, 1, 1]⟩]⟩ := rfl
private theorem blpGridBlockSpec_stepAt_1 : blpGridBlockSpec.stepAt 1 =
    ⟨[5], [⟨.glob 3, .aux 0, [0, 1, 1, 0, 1]⟩, ⟨.glob 3, .aux 0, [1, 0, 1, 0, 1]⟩,
           ⟨.glob 3, .aux 0, [1, 1, 0, 0, 1]⟩,
           ⟨.prev, .aux 0, [0, 0, 0, 1, 1]⟩, ⟨.next, .aux 0, [0, 1, 1, 1, 1]⟩]⟩ := rfl
private theorem blpGridBlockSpec_stepAt_add2 (k : ℕ) : blpGridBlockSpec.stepAt (k + 2) =
    blpGridBlockSpec.defaultStep :=
  blpGridBlockSpec.stepAt_of_ge (by change 2 ≤ k + 2; omega)

/-- Extract `PatternInstance` for the 2-ary BLP grid pattern (`K_2^5`). -/
@[expose] def blpGridPatternInst (J : FinRelStruct gridSig) :
    PatternInstance blpGridInterp blpGridDesc 5 J where
  cond := blpGridBlockSpec.blockCond J
  varV := blpGridBlockSpec.blockVarV J
  varV_ar := blpGridBlockSpec.blockVarV_ar J
  varR := blpGridBlockSpec.blockVarR J
  varR_ar R r := (blpGridBlockSpec.blockVarR_ar J R r).trans (by cases R <;> rfl)
  refV a v := by
    suffices h : blpGridBlockSpec.valAt J a ((blpGridBlockSpec.globArs J.size).length + v.val)
        (blpGridBlockSpec.vert_lt J v.isLt) (blpGridBlockSpec.blockArs_getD_vert J v.isLt) ∈
        (blpGridInterp.dom.quot blpGridDesc).pred by exact h
    have hHalf : ∀ r : BLPElem 2,
        (quotMk blpGridDesc).toFun r =
          blpGridBlockSpec.valAt J a 1
            (blpGridBlockSpec.glob_lt J (by simp [blpGridBlockSpec])) rfl →
        r.val 0 = 1 / 2 := by
      intro r hr
      have hEq := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a (e := ((1, 1), [1, 0]))
        (blpGridBlockSpec.mem_blockEqs_glob J (by simp [blpGridBlockSpec]))
        (n₁ := 2) (n₂ := 2) rfl rfl
      have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [1, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          (![1, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
      dsimp only at hEq; rw [hm] at hEq; exact blpGrid_quot_half_of_swap hEq r hr
    have hThird : ∀ r : BLPElem 2,
        (quotMk blpGridDesc).toFun r =
          blpGridBlockSpec.valAt J a 3
            (blpGridBlockSpec.glob_lt J (by simp [blpGridBlockSpec])) rfl →
        r.val 0 = 1 / 3 := by
      intro r hr
      have hEq1 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a (e := ((2, 2), [2, 0, 1]))
        (blpGridBlockSpec.mem_blockEqs_glob J (by simp [blpGridBlockSpec]))
        (n₁ := 3) (n₂ := 3) rfl rfl
      have hEq2 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a (e := ((2, 2), [1, 2, 0]))
        (blpGridBlockSpec.mem_blockEqs_glob J (by simp [blpGridBlockSpec]))
        (n₁ := 3) (n₂ := 3) rfl rfl
      have hEq3 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a (e := ((3, 2), [0, 1, 1]))
        (blpGridBlockSpec.mem_blockEqs_glob J (by simp [blpGridBlockSpec]))
        (n₁ := 2) (n₂ := 3) rfl rfl
      have hm1 : rawMinorMap (n₁ := 3) (n₂ := 3) [2, 0, 1] rfl
          (fun y hy => by change y < 3; simp at hy; omega) =
          (![2, 0, 1] : Fin (3 : ℕ+) → Fin (3 : ℕ+)) := by funext k; fin_cases k <;> rfl
      have hm2 : rawMinorMap (n₁ := 3) (n₂ := 3) [1, 2, 0] rfl
          (fun y hy => by change y < 3; simp at hy; omega) =
          (![1, 2, 0] : Fin (3 : ℕ+) → Fin (3 : ℕ+)) := by funext k; fin_cases k <;> rfl
      have hm3 : rawMinorMap (n₁ := 2) (n₂ := 3) [0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          (![0, 1, 1] : Fin (3 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
      dsimp only at hEq1 hEq2 hEq3
      rw [hm1] at hEq1; rw [hm2] at hEq2; rw [hm3] at hEq3
      exact blpGrid_quot_third_of_cyc hEq1 hEq2 hEq3 r hr
    let L := ((blpGridBlockSpec.steps J).getD v.val []).length
    have hstepU : ∀ s (hs : s ≤ L),
        blpGridBlockSpec.valAt J a (blpGridBlockSpec.nodeIdx J v.val s)
          (blpGridBlockSpec.nodeIdx_lt J v.isLt hs)
          (blpGridBlockSpec.blockArs_getD_node J v.isLt hs) ∈
          (blpGridInterp.dom.quot blpGridDesc).pred := by
      intro s
      induction s with
      | zero =>
        intro hs0
        set x0 := blpGridBlockSpec.valAt J a (blpGridBlockSpec.nodeIdx J v.val 0)
          (blpGridBlockSpec.nodeIdx_lt J v.isLt hs0)
          (blpGridBlockSpec.blockArs_getD_node J v.isLt hs0)
        obtain ⟨r, hr⟩ := Quotient.exists_rep x0
        change (quotMk blpGridDesc).toFun r = x0 at hr
        have hEq := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
          (e := ((blpGridBlockSpec.nodeIdx J v.val 0, blpGridBlockSpec.nodeIdx J v.val 0), [0, 0]))
          (blpGridBlockSpec.mem_blockEqs_origin J v (by simp [blpGridBlockSpec]))
          (n₁ := 2) (n₂ := 2)
          (blpGridBlockSpec.blockArs_getD_node J v.isLt hs0)
          (blpGridBlockSpec.blockArs_getD_node J v.isLt hs0)
        have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
            (fun y hy => by change y < 2; simp at hy; omega) =
            (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
        dsimp only at hEq; rw [hm] at hEq
        exact ⟨r, ⟨0, 0, by rw [blpGrid_quot_O_of_fix hEq r hr]; norm_num⟩, hr⟩
      | succ s ih =>
        intro hs1
        have hs : s < L := by omega
        obtain ⟨ry, hryU, hryEq⟩ := ih (le_of_lt hs)
        set t := ((blpGridBlockSpec.steps J).getD v.val []).getD s 0
        have hMemG : ∀ e ∈ (blpGridBlockSpec.stepAt t).eqs,
            ((e.lhs.resolve (blpGridBlockSpec.nodeIdx J v.val s)
                (blpGridBlockSpec.nodeIdx J v.val (s + 1)) 0
                (blpGridBlockSpec.stepAuxBase J v.val s),
              e.rhs.resolve (blpGridBlockSpec.nodeIdx J v.val s)
                (blpGridBlockSpec.nodeIdx J v.val (s + 1)) 0
                (blpGridBlockSpec.stepAuxBase J v.val s)), e.map) ∈
            blpGridBlockSpec.blockEqs J := fun e he =>
          blpGridBlockSpec.mem_blockEqs_step J v hs (List.mem_map.mpr ⟨e, he, rfl⟩)
        by_cases ht1 : t = 1
        · have harAux : (blpGridBlockSpec.blockArs J).getD
              (blpGridBlockSpec.stepAuxBase J v.val s) 0 = (5 : ℕ+).val :=
            (blpGridBlockSpec.blockArs_getD_stepAux J v.isLt hs (k := 0) (by decide)).trans
              (by change (blpGridBlockSpec.stepAt t).auxArs.getD 0 0 = 5; rw [ht1]; rfl)
          set z := blpGridBlockSpec.valAt J a (blpGridBlockSpec.stepAuxBase J v.val s)
            (by simpa using blpGridBlockSpec.stepAux_lt J v.isLt hs (k := 0) (by decide)) harAux
          obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep z
          change (quotMk blpGridDesc).toFun rz = z at hrzEq
          have hE0 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.glob 3, .aux 0, [0, 1, 1, 0, 1]⟩
              (by rw [ht1, blpGridBlockSpec_stepAt_1]; simp)) (n₁ := 2) (n₂ := 5)
            rfl harAux
          have hE1 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.glob 3, .aux 0, [1, 0, 1, 0, 1]⟩
              (by rw [ht1, blpGridBlockSpec_stepAt_1]; simp)) (n₁ := 2) (n₂ := 5)
            rfl harAux
          have hE2 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.glob 3, .aux 0, [1, 1, 0, 0, 1]⟩
              (by rw [ht1, blpGridBlockSpec_stepAt_1]; simp)) (n₁ := 2) (n₂ := 5)
            rfl harAux
          have hEprev := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.prev, .aux 0, [0, 0, 0, 1, 1]⟩
              (by rw [ht1, blpGridBlockSpec_stepAt_1]; simp)) (n₁ := 2) (n₂ := 5)
            (blpGridBlockSpec.blockArs_getD_node J v.isLt (le_of_lt hs)) harAux
          have hEnext := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 1, 1, 1]⟩
              (by rw [ht1, blpGridBlockSpec_stepAt_1]; simp)) (n₁ := 2) (n₂ := 5)
            (blpGridBlockSpec.blockArs_getD_node J v.isLt hs1) harAux
          have hm0 : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 0, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              bgMapE2c0 := by funext k; fin_cases k <;> rfl
          have hm1 : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 0, 1, 0, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              bgMapE2c1 := by funext k; fin_cases k <;> rfl
          have hm2 : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 0, 0, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              bgMapE2c2 := by funext k; fin_cases k <;> rfl
          have hmP : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 0, 0, 1, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              bgMapE2p0 := by funext k; fin_cases k <;> rfl
          have hmN : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              bgMapE2p1 := by funext k; fin_cases k <;> rfl
          have hr0 := hThird (blpMinion.minor rz bgMapE2c0) (by
            change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hm0]; exact hE0.symm)
          have hr1 := hThird (blpMinion.minor rz bgMapE2c1) (by
            change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hm1]; exact hE1.symm)
          have hr2 := hThird (blpMinion.minor rz bgMapE2c2) (by
            change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hm2]; exact hE2.symm)
          erw [blpGrid_minor_E2_check0] at hr0; erw [blpGrid_minor_E2_check1] at hr1
          erw [blpGrid_minor_E2_check2] at hr2
          have heqY : descEquiv blpGridDesc ry (blpMinion.minor rz bgMapE2p0) := by
            apply (quotMk_eq_iff blpGridDesc).mp
            dsimp only at hEprev
            exact hryEq.trans (hEprev.trans
              ((congrArg (fun u => (quotMinion blpGridDesc).minor u _) hrzEq.symm).trans
                (congrArg ((quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz)) hmP)))
          obtain ⟨m', n', hmn⟩ := blpGridInterp_isDescStable.1 heqY hryU
          erw [blpGrid_minor_E2_p0] at hmn
          refine ⟨blpMinion.minor rz bgMapE2p1, ⟨m', n' + 1, ?_⟩, ?_⟩
          · erw [blpGrid_minor_E2_p1]; rw [pow_succ]
            have h3 : rz.val 0 = (rz.val 0 + rz.val 1 + rz.val 2) / 3 := by linarith
            rw [h3, hmn]; push_cast; ring
          · change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hmN]; exact hEnext.symm
        · have hstep0 : blpGridBlockSpec.stepAt t = blpGridBlockSpec.defaultStep := by
            match ht : t with
            | 0 => exact blpGridBlockSpec_stepAt_0
            | 1 => exact (ht1 rfl).elim
            | k + 2 => exact blpGridBlockSpec_stepAt_add2 k
          have harAux : (blpGridBlockSpec.blockArs J).getD
              (blpGridBlockSpec.stepAuxBase J v.val s) 0 = (4 : ℕ+).val :=
            (blpGridBlockSpec.blockArs_getD_stepAux J v.isLt hs (k := 0) (by decide)).trans
              (by rw [hstep0]; rfl)
          set z := blpGridBlockSpec.valAt J a (blpGridBlockSpec.stepAuxBase J v.val s)
            (by simpa using blpGridBlockSpec.stepAux_lt J v.isLt hs (k := 0) (by decide)) harAux
          obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep z
          change (quotMk blpGridDesc).toFun rz = z at hrzEq
          have hE0 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.glob 1, .aux 0, [0, 1, 0, 1]⟩ (by rw [hstep0]; simp [blpGridBlockSpec]))
            (n₁ := 2) (n₂ := 4) rfl harAux
          have hE1 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.glob 1, .aux 0, [1, 0, 0, 1]⟩ (by rw [hstep0]; simp [blpGridBlockSpec]))
            (n₁ := 2) (n₂ := 4) rfl harAux
          have hEprev := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.prev, .aux 0, [0, 0, 1, 1]⟩ (by rw [hstep0]; simp [blpGridBlockSpec]))
            (n₁ := 2) (n₂ := 4)
            (blpGridBlockSpec.blockArs_getD_node J v.isLt (le_of_lt hs)) harAux
          have hEnext := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 1, 1]⟩ (by rw [hstep0]; simp [blpGridBlockSpec]))
            (n₁ := 2) (n₂ := 4)
            (blpGridBlockSpec.blockArs_getD_node J v.isLt hs1) harAux
          have hm0 : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 0, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              bgMapE1c0 := by funext k; fin_cases k <;> rfl
          have hm1 : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 0, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              bgMapE1c1 := by funext k; fin_cases k <;> rfl
          have hmP : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 0, 1, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              bgMapE1p0 := by funext k; fin_cases k <;> rfl
          have hmN : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              bgMapE1p1 := by funext k; fin_cases k <;> rfl
          have hr0 := hHalf (blpMinion.minor rz bgMapE1c0) (by
            change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hm0]; exact hE0.symm)
          have hr1 := hHalf (blpMinion.minor rz bgMapE1c1) (by
            change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hm1]; exact hE1.symm)
          erw [blpGrid_minor_E1_check0] at hr0; erw [blpGrid_minor_E1_check1] at hr1
          have heqY : descEquiv blpGridDesc ry (blpMinion.minor rz bgMapE1p0) := by
            apply (quotMk_eq_iff blpGridDesc).mp
            dsimp only at hEprev
            exact hryEq.trans (hEprev.trans
              ((congrArg (fun u => (quotMinion blpGridDesc).minor u _) hrzEq.symm).trans
                (congrArg ((quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz)) hmP)))
          obtain ⟨m', n', hmn⟩ := blpGridInterp_isDescStable.1 heqY hryU
          erw [blpGrid_minor_E1_p0] at hmn
          refine ⟨blpMinion.minor rz bgMapE1p1, ⟨m' + 1, n', ?_⟩, ?_⟩
          · erw [blpGrid_minor_E1_p1]; rw [pow_succ]
            have h2 : rz.val 0 = (rz.val 0 + rz.val 1) / 2 := by linarith
            rw [h2, hmn]; push_cast; ring
          · change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hmN]; exact hEnext.symm
    have hL := hstepU L le_rfl
    have hnodeL : blpGridBlockSpec.nodeIdx J v.val L =
        (blpGridBlockSpec.globArs J.size).length + v.val :=
      blpGridBlockSpec.nodeIdx_length J v.val
    have hvalEq : ∀ {i₁ i₂} (hi₁ : i₁ < (blpGridBlockSpec.blockArs J).length)
        (hi₂ : i₂ < (blpGridBlockSpec.blockArs J).length)
        (ha₁ : (blpGridBlockSpec.blockArs J).getD i₁ 0 = blpGridBlockSpec.domAr.val)
        (ha₂ : (blpGridBlockSpec.blockArs J).getD i₂ 0 = blpGridBlockSpec.domAr.val),
        i₁ = i₂ →
        blpGridBlockSpec.valAt J a i₁ hi₁ (n := blpGridBlockSpec.domAr) ha₁ =
        blpGridBlockSpec.valAt J a i₂ hi₂ (n := blpGridBlockSpec.domAr) ha₂ := by
      intro _ _ _ _ _ _ he; subst he; rfl
    exact hvalEq _ _ _ _ hnodeL ▸ hL
  refR a R r := by
    have hHalf : ∀ x : BLPElem 2,
        (quotMk blpGridDesc).toFun x =
          blpGridBlockSpec.valAt J a 1
            (blpGridBlockSpec.glob_lt J (by simp [blpGridBlockSpec])) rfl →
        x.val 0 = 1 / 2 := by
      intro x hx
      have hEq := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a (e := ((1, 1), [1, 0]))
        (blpGridBlockSpec.mem_blockEqs_glob J (by simp [blpGridBlockSpec]))
        (n₁ := 2) (n₂ := 2) rfl rfl
      have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [1, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          (![1, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
      dsimp only at hEq; rw [hm] at hEq; exact blpGrid_quot_half_of_swap hEq x hx
    have hThird : ∀ x : BLPElem 2,
        (quotMk blpGridDesc).toFun x =
          blpGridBlockSpec.valAt J a 3
            (blpGridBlockSpec.glob_lt J (by simp [blpGridBlockSpec])) rfl →
        x.val 0 = 1 / 3 := by
      intro x hx
      have hEq1 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a (e := ((2, 2), [2, 0, 1]))
        (blpGridBlockSpec.mem_blockEqs_glob J (by simp [blpGridBlockSpec]))
        (n₁ := 3) (n₂ := 3) rfl rfl
      have hEq2 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a (e := ((2, 2), [1, 2, 0]))
        (blpGridBlockSpec.mem_blockEqs_glob J (by simp [blpGridBlockSpec]))
        (n₁ := 3) (n₂ := 3) rfl rfl
      have hEq3 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a (e := ((3, 2), [0, 1, 1]))
        (blpGridBlockSpec.mem_blockEqs_glob J (by simp [blpGridBlockSpec]))
        (n₁ := 2) (n₂ := 3) rfl rfl
      have hm1 : rawMinorMap (n₁ := 3) (n₂ := 3) [2, 0, 1] rfl
          (fun y hy => by change y < 3; simp at hy; omega) =
          (![2, 0, 1] : Fin (3 : ℕ+) → Fin (3 : ℕ+)) := by funext k; fin_cases k <;> rfl
      have hm2 : rawMinorMap (n₁ := 3) (n₂ := 3) [1, 2, 0] rfl
          (fun y hy => by change y < 3; simp at hy; omega) =
          (![1, 2, 0] : Fin (3 : ℕ+) → Fin (3 : ℕ+)) := by funext k; fin_cases k <;> rfl
      have hm3 : rawMinorMap (n₁ := 2) (n₂ := 3) [0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          (![0, 1, 1] : Fin (3 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
      dsimp only at hEq1 hEq2 hEq3
      rw [hm1] at hEq1; rw [hm2] at hEq2; rw [hm3] at hEq3
      exact blpGrid_quot_third_of_cyc hEq1 hEq2 hEq3 x hx
    cases R with
    | O =>
      have harO : (blpGridBlockSpec.blockArs J).getD
          (blpGridBlockSpec.relBase J .O r.val) 0 = (2 : ℕ+).val := by
        simpa [blpGridBlockSpec] using
          blpGridBlockSpec.blockArs_getD_rel J .O r.isLt (j := 0) (by decide)
      obtain ⟨x, hx⟩ := Quotient.exists_rep (blpGridBlockSpec.valAt J a
        (blpGridBlockSpec.relBase J .O r.val)
        (by simpa using blpGridBlockSpec.rel_lt J .O r.isLt (j := 0) (by decide)) (n := 2) harO)
      change (quotMk blpGridDesc).toFun x = _ at hx
      have hEq := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((blpGridBlockSpec.relBase J .O r.val, blpGridBlockSpec.relBase J .O r.val), [0, 0]))
        (blpGridBlockSpec.mem_blockEqs_relGadget J .O r (by simp [blpGridBlockSpec]))
        (n₁ := 2) (n₂ := 2)
        harO harO
      have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
      dsimp only at hEq; rw [hm] at hEq
      exact ⟨x, blpGrid_quot_O_of_fix hEq x hx, hx⟩
    | E1 =>
      have harE1 : (blpGridBlockSpec.blockArs J).getD
          (blpGridBlockSpec.relBase J .E1 r.val) 0 = (4 : ℕ+).val := by
        simpa [blpGridBlockSpec] using
          blpGridBlockSpec.blockArs_getD_rel J .E1 r.isLt (j := 0) (by decide)
      obtain ⟨x, hx⟩ := Quotient.exists_rep (blpGridBlockSpec.valAt J a
        (blpGridBlockSpec.relBase J .E1 r.val)
        (by simpa using blpGridBlockSpec.rel_lt J .E1 r.isLt (j := 0) (by decide)) (n := 4) harE1)
      change (quotMk blpGridDesc).toFun x = _ at hx
      have hEq0 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((1, blpGridBlockSpec.relBase J .E1 r.val), [0, 1, 0, 1]))
        (blpGridBlockSpec.mem_blockEqs_relGadget J .E1 r (by simp [blpGridBlockSpec]))
        (n₁ := 2) (n₂ := 4)
        rfl harE1
      have hEq1 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((1, blpGridBlockSpec.relBase J .E1 r.val), [1, 0, 0, 1]))
        (blpGridBlockSpec.mem_blockEqs_relGadget J .E1 r (by simp [blpGridBlockSpec]))
        (n₁ := 2) (n₂ := 4)
        rfl harE1
      have hm0 : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE1c0 := by funext k; fin_cases k <;> rfl
      have hm1 : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE1c1 := by funext k; fin_cases k <;> rfl
      have hx0 := hHalf (blpMinion.minor x bgMapE1c0) (by
        change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun x) _ = _
        erw [hx, ← hm0]; exact hEq0.symm)
      have hx1 := hHalf (blpMinion.minor x bgMapE1c1) (by
        change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun x) _ = _
        erw [hx, ← hm1]; exact hEq1.symm)
      erw [blpGrid_minor_E1_check0] at hx0; erw [blpGrid_minor_E1_check1] at hx1
      exact ⟨x, ⟨hx0, hx1⟩, hx⟩
    | E2 =>
      have harE2 : (blpGridBlockSpec.blockArs J).getD
          (blpGridBlockSpec.relBase J .E2 r.val) 0 = (5 : ℕ+).val := by
        simpa [blpGridBlockSpec] using
          blpGridBlockSpec.blockArs_getD_rel J .E2 r.isLt (j := 0) (by decide)
      obtain ⟨x, hx⟩ := Quotient.exists_rep (blpGridBlockSpec.valAt J a
        (blpGridBlockSpec.relBase J .E2 r.val)
        (by simpa using blpGridBlockSpec.rel_lt J .E2 r.isLt (j := 0) (by decide)) (n := 5) harE2)
      change (quotMk blpGridDesc).toFun x = _ at hx
      have hEq0 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((3, blpGridBlockSpec.relBase J .E2 r.val), [0, 1, 1, 0, 1]))
        (blpGridBlockSpec.mem_blockEqs_relGadget J .E2 r (by simp [blpGridBlockSpec]))
        (n₁ := 2) (n₂ := 5)
        rfl harE2
      have hEq1 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((3, blpGridBlockSpec.relBase J .E2 r.val), [1, 0, 1, 0, 1]))
        (blpGridBlockSpec.mem_blockEqs_relGadget J .E2 r (by simp [blpGridBlockSpec]))
        (n₁ := 2) (n₂ := 5)
        rfl harE2
      have hEq2 := blpGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((3, blpGridBlockSpec.relBase J .E2 r.val), [1, 1, 0, 0, 1]))
        (blpGridBlockSpec.mem_blockEqs_relGadget J .E2 r (by simp [blpGridBlockSpec]))
        (n₁ := 2) (n₂ := 5)
        rfl harE2
      have hm0 : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE2c0 := by funext k; fin_cases k <;> rfl
      have hm1 : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE2c1 := by funext k; fin_cases k <;> rfl
      have hm2 : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE2c2 := by funext k; fin_cases k <;> rfl
      have hx0 := hThird (blpMinion.minor x bgMapE2c0) (by
        change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun x) _ = _
        erw [hx, ← hm0]; exact hEq0.symm)
      have hx1 := hThird (blpMinion.minor x bgMapE2c1) (by
        change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun x) _ = _
        erw [hx, ← hm1]; exact hEq1.symm)
      have hx2 := hThird (blpMinion.minor x bgMapE2c2) (by
        change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun x) _ = _
        erw [hx, ← hm2]; exact hEq2.symm)
      erw [blpGrid_minor_E2_check0] at hx0; erw [blpGrid_minor_E2_check1] at hx1
      erw [blpGrid_minor_E2_check2] at hx2
      exact ⟨x, ⟨hx0, hx1, hx2⟩, hx⟩
  has_compat := blpGridBlockSpec.has_compat_of_proj blpGridInterp
    (fun R => by cases R <;> rfl)
    (fun R i k => by cases R <;> fin_cases i <;> fin_cases k <;> rfl) J

private theorem blpGrid_origSat (x : BLPElem 2) (hx : x = blpOne2)
    (refEl : Σ n : ℕ+, blpMinion.Elem n) (globVals : List (Σ n : ℕ+, blpMinion.Elem n))
    (hOneFix : blpOne2 = blpMinion.minor blpOne2
      (rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
        (fun y hy => by change y < 2; simp at hy; omega))) :
    blpGridBlockSpec.originGadget.Sat ⟨2, x⟩ ⟨2, x⟩ refEl globVals [] := by
  subst hx
  intro e he
  simp only [blpGridBlockSpec, List.mem_singleton] at he; subst he
  exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneFix⟩

private theorem blpGrid_stepSat0 (d : ℕ) (hd : 1 ≤ d) (t : ℕ) (ht : t = 0)
    (prevEl nextEl blpHalf2 blpThird2 : BLPElem 2) (blpThird3 : BLPElem 3)
    (refEl : Σ n : ℕ+, blpMinion.Elem n)
    (aux : List (Σ n : ℕ+, blpMinion.Elem n)) (haux : aux = [⟨4, blpGridE1Elem d hd⟩])
    (hE1c0 : blpHalf2 = blpMinion.minor (blpGridE1Elem d hd)
      (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 0, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE1c1 : blpHalf2 = blpMinion.minor (blpGridE1Elem d hd)
      (rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 0, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE1p0 : prevEl = blpMinion.minor (blpGridE1Elem d hd)
      (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 0, 1, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE1p1 : nextEl = blpMinion.minor (blpGridE1Elem d hd)
      (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega))) :
    (blpGridBlockSpec.stepAt t).Sat ⟨2, prevEl⟩ ⟨2, nextEl⟩ refEl
      [⟨2, blpOne2⟩, ⟨2, blpHalf2⟩, ⟨3, blpThird3⟩, ⟨2, blpThird2⟩] aux := by
  subst ht; subst haux
  intro e he
  rw [blpGridBlockSpec_stepAt_0] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1c0⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1c1⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1p0⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1p1⟩

private theorem blpGrid_stepSat1 (d : ℕ) (hd : 1 ≤ d) (t : ℕ) (ht : t = 1)
    (prevEl nextEl blpHalf2 blpThird2 : BLPElem 2) (blpThird3 : BLPElem 3)
    (refEl : Σ n : ℕ+, blpMinion.Elem n)
    (aux : List (Σ n : ℕ+, blpMinion.Elem n)) (haux : aux = [⟨5, blpGridE2Elem d hd⟩])
    (hE2c0 : blpThird2 = blpMinion.minor (blpGridE2Elem d hd)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 0, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE2c1 : blpThird2 = blpMinion.minor (blpGridE2Elem d hd)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [1, 0, 1, 0, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE2c2 : blpThird2 = blpMinion.minor (blpGridE2Elem d hd)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 0, 0, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE2p0 : prevEl = blpMinion.minor (blpGridE2Elem d hd)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 0, 0, 1, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE2p1 : nextEl = blpMinion.minor (blpGridE2Elem d hd)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega))) :
    (blpGridBlockSpec.stepAt t).Sat ⟨2, prevEl⟩ ⟨2, nextEl⟩ refEl
      [⟨2, blpOne2⟩, ⟨2, blpHalf2⟩, ⟨3, blpThird3⟩, ⟨2, blpThird2⟩] aux := by
  subst ht; subst haux
  intro e he
  rw [blpGridBlockSpec_stepAt_1] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c0⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c1⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c2⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2p0⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2p1⟩

/-- 5-ary `Σ_Γ`-pattern over `M_BLP` for the 2-ary grid interpretation (`main.tex:2152-2183`). -/
def blpGridPattern : Pattern gridSig blpMinion blpGridInterp blpGridDesc 5 where
  stable := blpGridInterp_isDescStable
  inst := blpGridPatternInst
  cond_poly := blpGridBlockSpec.computableInPolyTime_blockCond
  varV_poly := blpGridBlockSpec.computableInPolyTime_blockVarV
  sat_of_hasHom J hHom := by
    have hGrid : HasHom J.toRelStruct gridStruct := ⟨blpGridProj.comp hHom.some⟩
    obtain ⟨hLen, hBnd, F, hF⟩ := gridCoordsPoly_spec J hGrid
    let coord (v : Fin J.size) : ℕ × ℕ := (gridCoordsPoly J).getD v.val (1, 1)
    have hPos : ∀ v : Fin J.size, 1 ≤ (coord v).1 ∧ 1 ≤ (coord v).2 := fun v =>
      ⟨(hBnd v.val v.isLt).1, (hBnd v.val v.isLt).2.2.1⟩
    have hStepsEq : ∀ v : Fin J.size, (blpGridBlockSpec.steps J).getD v.val [] =
        (List.range ((coord v).1 - 1)).map (fun _ => 0) ++
        (List.range ((coord v).2 - 1)).map (fun _ => 1) := by
      intro v; simp only [blpGridBlockSpec, aipWarmupBlockSpec_steps, coord]
      rw [List.getD_eq_getElem _ _ (by simp [hLen, v.isLt]), List.getElem_map,
        List.getD_eq_getElem _ _ (by rw [hLen]; exact v.isLt)]
    have hStepLen : ∀ v : Fin J.size, ((blpGridBlockSpec.steps J).getD v.val []).length =
        ((coord v).1 - 1) + ((coord v).2 - 1) := by intro v; rw [hStepsEq v]; simp
    let nodeCoord (v : Fin J.size) (s : ℕ) : ℕ × ℕ :=
      if s ≤ (coord v).1 - 1 then (1 + s, 1) else ((coord v).1, 1 + (s - ((coord v).1 - 1)))
    have hNode0 : ∀ v : Fin J.size, nodeCoord v 0 = (1, 1) := fun v => by simp [nodeCoord]
    have hNodeEnd : ∀ v : Fin J.size,
        nodeCoord v ((blpGridBlockSpec.steps J).getD v.val []).length = coord v := by
      intro v; rw [hStepLen v]; have hp := hPos v; dsimp only [nodeCoord]
      split_ifs with h
      · have h2 : (coord v).2 - 1 = 0 := by omega
        ext <;> omega
      · ext <;> omega
    let ptDen (p : ℕ × ℕ) : ℕ := 2 ^ (p.1 - 1) * 3 ^ (p.2 - 1)
    have hPtPos : ∀ p : ℕ × ℕ, 1 ≤ ptDen p := fun _ =>
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    let mkV (d : ℕ) (hd : 1 ≤ d) : BLPElem 2 := blpElem2 (1 / (d : ℚ)) (by positivity)
      (by rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd)
    let blpHalf2 : BLPElem 2 := blpElem2 (1 / 2) (by norm_num) (by norm_num)
    let blpThird3 : BLPElem 3 := blpElem3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
    let blpThird2 : BLPElem 2 := blpElem2 (1 / 3) (by norm_num) (by norm_num)
    let vertVal (v : Fin J.size) : BLPElem 2 := mkV (ptDen (coord v)) (hPtPos _)
    let relVal : (R : gridSig.Sym) → Fin (J.rels R).length → BLPElem (blpGridBlockSpec.relAr R)
      | .O, _ => blpOne2
      | .E1, r => blpGridE1Elem (ptDen (coord ((J.rels .E1)[r.val] 0))) (hPtPos _)
      | .E2, r => blpGridE2Elem (ptDen (coord ((J.rels .E2)[r.val] 0))) (hPtPos _)
    have hOneFix : blpOne2 = blpMinion.minor blpOne2
        (rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := by
      let π : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
      have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega) = π := by
        funext k; fin_cases k <;> rfl
      rw [hm]; apply blpElem2_eq_of_val0
      change 1 = (blpMinion.minor blpOne2 π).val 0; erw [blpMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π j = 0) = Finset.univ :=
        Finset.filter_true_of_mem (fun j _ => by fin_cases j <;> rfl)
      rw [hf]; exact blpOne2.sum_eq.symm
    have hHalfFix : blpHalf2 = blpMinion.minor blpHalf2
        (rawMinorMap (n₁ := 2) (n₂ := 2) [1, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := by
      let π : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![1, 0]
      have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [1, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega) = π := by
        funext k; fin_cases k <;> rfl
      rw [hm]; apply blpElem2_eq_of_val0
      change 1 / 2 = (blpMinion.minor blpHalf2 π).val 0; erw [blpMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π j = 0) = {1} := by
        ext j; fin_cases j <;> decide
      rw [hf, Finset.sum_singleton]; simp [blpHalf2]; norm_num
    have hTh1 : blpThird3 = blpMinion.minor blpThird3
        (rawMinorMap (n₁ := 3) (n₂ := 3) [2, 0, 1] rfl
          (fun y hy => by change y < 3; simp at hy; omega)) := by
      let π : Fin (3 : ℕ+) → Fin (3 : ℕ+) := ![2, 0, 1]
      have hm : rawMinorMap (n₁ := 3) (n₂ := 3) [2, 0, 1] rfl
          (fun y hy => by change y < 3; simp at hy; omega) = π := by
        funext k; fin_cases k <;> rfl
      rw [hm]; apply blpElem3_eq_of_coords
      · change 1 / 3 = (blpMinion.minor blpThird3 π).val 0; erw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => π j = 0) = {1} := by
          ext j; fin_cases j <;> decide
        rw [hf, Finset.sum_singleton]; rfl
      · change 1 / 3 = (blpMinion.minor blpThird3 π).val 1; erw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => π j = 1) = {2} := by
          ext j; fin_cases j <;> decide
        rw [hf, Finset.sum_singleton]; simp [blpThird3]; norm_num
    have hTh2 : blpThird3 = blpMinion.minor blpThird3
        (rawMinorMap (n₁ := 3) (n₂ := 3) [1, 2, 0] rfl
          (fun y hy => by change y < 3; simp at hy; omega)) := by
      let π : Fin (3 : ℕ+) → Fin (3 : ℕ+) := ![1, 2, 0]
      have hm : rawMinorMap (n₁ := 3) (n₂ := 3) [1, 2, 0] rfl
          (fun y hy => by change y < 3; simp at hy; omega) = π := by
        funext k; fin_cases k <;> rfl
      rw [hm]; apply blpElem3_eq_of_coords
      · change 1 / 3 = (blpMinion.minor blpThird3 π).val 0; erw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => π j = 0) = {2} := by
          ext j; fin_cases j <;> decide
        rw [hf, Finset.sum_singleton]; simp [blpThird3]; norm_num
      · change 1 / 3 = (blpMinion.minor blpThird3 π).val 1; erw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => π j = 1) = {0} := by
          ext j; fin_cases j <;> decide
        rw [hf, Finset.sum_singleton]; rfl
    have hTh3 : blpThird2 = blpMinion.minor blpThird3
        (rawMinorMap (n₁ := 2) (n₂ := 3) [0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 3) [0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 0 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0 (by rw [blp_minor_projCoord2_val0]; rfl)
    have hE1c0 : ∀ (d : ℕ) (hd : 1 ≤ d), blpHalf2 = blpMinion.minor (blpGridE1Elem d hd)
        (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun d hd => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE1c0 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0
        (by rw [blpGrid_minor_E1_check0]; simp [blpHalf2])
    have hE1c1 : ∀ (d : ℕ) (hd : 1 ≤ d), blpHalf2 = blpMinion.minor (blpGridE1Elem d hd)
        (rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun d hd => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE1c1 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0
        (by rw [blpGrid_minor_E1_check1]; simp [blpHalf2])
    have hE1p0 : ∀ (d : ℕ) (hd : 1 ≤ d), mkV d hd = blpMinion.minor (blpGridE1Elem d hd)
        (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun d hd => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE1p0 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0
        (by rw [blpGrid_minor_E1_p0]; simp [mkV]; ring)
    have hE1p1 : ∀ (d : ℕ) (hd : 1 ≤ d), mkV (2 * d) (by omega) =
        blpMinion.minor (blpGridE1Elem d hd)
        (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun d hd => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE1p1 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0
        (by rw [blpGrid_minor_E1_p1]; simp [mkV])
    have hE2c0 : ∀ (d : ℕ) (hd : 1 ≤ d), blpThird2 = blpMinion.minor (blpGridE2Elem d hd)
        (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun d hd => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE2c0 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0
        (by rw [blpGrid_minor_E2_check0]; simp [blpThird2])
    have hE2c1 : ∀ (d : ℕ) (hd : 1 ≤ d), blpThird2 = blpMinion.minor (blpGridE2Elem d hd)
        (rawMinorMap (n₁ := 2) (n₂ := 5) [1, 0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun d hd => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE2c1 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0
        (by rw [blpGrid_minor_E2_check1]; simp [blpThird2])
    have hE2c2 : ∀ (d : ℕ) (hd : 1 ≤ d), blpThird2 = blpMinion.minor (blpGridE2Elem d hd)
        (rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun d hd => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE2c2 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0
        (by rw [blpGrid_minor_E2_check2]; simp [blpThird2])
    have hE2p0 : ∀ (d : ℕ) (hd : 1 ≤ d), mkV d hd = blpMinion.minor (blpGridE2Elem d hd)
        (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 0, 0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun d hd => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 0, 0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE2p0 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0
        (by rw [blpGrid_minor_E2_p0]; simp [mkV]; ring)
    have hE2p1 : ∀ (d : ℕ) (hd : 1 ≤ d), mkV (3 * d) (by omega) =
        blpMinion.minor (blpGridE2Elem d hd)
        (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun d hd => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          bgMapE2p1 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0
        (by rw [blpGrid_minor_E2_p1]; simp [mkV])
    have hTagEq : ∀ v : Fin J.size, ∀ s : Fin ((blpGridBlockSpec.steps J).getD v.val []).length,
        ((blpGridBlockSpec.steps J).getD v.val []).getD s.val 0 =
          if s.val < (coord v).1 - 1 then 0 else 1 := by
      intro v s; rw [List.getD_eq_getElem _ _ s.isLt]
      have hse := hStepsEq v
      have hlt : s.val < ((List.range ((coord v).1 - 1)).map (fun _ => 0) ++
          (List.range ((coord v).2 - 1)).map (fun _ => 1)).length := by rw [← hse]; exact s.isLt
      have hcongr : ∀ {l₁ l₂ : List ℕ} (he : l₁ = l₂) {i} (h1 : i < l₁.length)
          (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
        intro _ _ he _ _ _; subst he; rfl
      rw [hcongr hse s.isLt hlt]; split_ifs with hs1
      · rw [List.getElem_append_left (by simp [hs1])]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp
    refine ⟨blpGridBlockSpec.blockAssign_of_sections J
      [⟨2, blpOne2⟩, ⟨2, blpHalf2⟩, ⟨3, blpThird3⟩, ⟨2, blpThird2⟩] rfl vertVal relVal
      (fun _ _ => []) (fun R _ => by cases R <;> rfl)
      (fun _ => []) (fun _ => rfl)
      (fun v s => mkV (ptDen (nodeCoord v s.val)) (hPtPos _))
      (fun v s => if s.val < (coord v).1 - 1 then
                    [⟨4, blpGridE1Elem (ptDen (nodeCoord v s.val)) (hPtPos _)⟩]
                  else [⟨5, blpGridE2Elem (ptDen (nodeCoord v s.val)) (hPtPos _)⟩])
      (fun v s => by rw [hTagEq v s]; split_ifs <;> rfl)
      ?_ ?_ ?_ ?_ ?_⟩
    · intro e he
      simp only [blpGridBlockSpec, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneFix⟩
      · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hHalfFix⟩
      · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega, hTh1⟩
      · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega, hTh2⟩
      · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hTh3⟩
    · intro R r i
      cases R with
      | O =>
        fin_cases i
        have hFO : F.toFun ((J.rels .O)[r.val] 0) = ⟨1, 1⟩ :=
          F.map_rel .O (J.rels .O)[r.val] (List.getElem_mem r.isLt)
        have hF0 := hF ((J.rels .O)[r.val] 0)
        have h1 : (coord ((J.rels .O)[r.val] 0)).1 = 1 := by rw [← hF0.1, hFO]; rfl
        have h2 : (coord ((J.rels .O)[r.val] 0)).2 = 1 := by rw [← hF0.2, hFO]; rfl
        have hmid : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 1] rfl
            (fun y hy => by change y < 2; simp at hy; omega) = id := by
          funext k; fin_cases k <;> rfl
        change mkV (ptDen (coord ((J.rels .O)[r.val] 0))) (hPtPos _) =
          blpMinion.minor blpOne2 (rawMinorMap (n₁ := 2) (n₂ := 2) [0, 1] _ _)
        rw [hmid]; erw [blpMinion.minor_id]
        exact blpElem2_eq_of_val0 (by
          simp only [mkV, ptDen, blpElem2_val_zero, blpOne2_val_zero]; rw [h1, h2]; norm_num)
      | E1 =>
        have hFE : F.toFun ((J.rels .E1)[r.val] 1) =
            ⟨(F.toFun ((J.rels .E1)[r.val] 0)).fst + 1, (F.toFun ((J.rels .E1)[r.val] 0)).snd⟩ :=
          F.map_rel .E1 (J.rels .E1)[r.val] (List.getElem_mem r.isLt)
        have hF0 := hF ((J.rels .E1)[r.val] 0); have hF1 := hF ((J.rels .E1)[r.val] 1)
        fin_cases i
        · exact hE1p0 _ (hPtPos _)
        · have hx : (coord ((J.rels .E1)[r.val] 1)).1 - 1 =
              ((coord ((J.rels .E1)[r.val] 0)).1 - 1) + 1 := by
            rw [← hF0.1, ← hF1.1, hFE]; dsimp only
            rw [PNat.add_coe, PNat.val_ofNat]
            have := (F.toFun ((J.rels .E1)[r.val] 0)).fst.pos; omega
          have hy : (coord ((J.rels .E1)[r.val] 1)).2 = (coord ((J.rels .E1)[r.val] 0)).2 := by
            rw [← hF0.2, ← hF1.2, hFE]
          have hpt : ptDen (coord ((J.rels .E1)[r.val] 1)) =
              2 * ptDen (coord ((J.rels .E1)[r.val] 0)) := by
            dsimp only [ptDen]; rw [hx, hy, pow_succ]; ring
          change mkV (ptDen (coord ((J.rels .E1)[r.val] 1))) (hPtPos _) =
            blpMinion.minor (blpGridE1Elem (ptDen (coord ((J.rels .E1)[r.val] 0))) (hPtPos _))
              (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] _ _)
          exact (blpElem2_eq_of_val0 (by
            simp only [mkV, blpElem2_val_zero]; rw [hpt])).trans (hE1p1 _ (hPtPos _))
      | E2 =>
        have hFE : F.toFun ((J.rels .E2)[r.val] 1) =
            ⟨(F.toFun ((J.rels .E2)[r.val] 0)).fst, (F.toFun ((J.rels .E2)[r.val] 0)).snd + 1⟩ :=
          F.map_rel .E2 (J.rels .E2)[r.val] (List.getElem_mem r.isLt)
        have hF0 := hF ((J.rels .E2)[r.val] 0); have hF1 := hF ((J.rels .E2)[r.val] 1)
        fin_cases i
        · exact hE2p0 _ (hPtPos _)
        · have hx : (coord ((J.rels .E2)[r.val] 1)).1 = (coord ((J.rels .E2)[r.val] 0)).1 := by
            rw [← hF0.1, ← hF1.1, hFE]
          have hy : (coord ((J.rels .E2)[r.val] 1)).2 - 1 =
              ((coord ((J.rels .E2)[r.val] 0)).2 - 1) + 1 := by
            rw [← hF0.2, ← hF1.2, hFE]; dsimp only
            rw [PNat.add_coe, PNat.val_ofNat]
            have := (F.toFun ((J.rels .E2)[r.val] 0)).snd.pos; omega
          have hpt : ptDen (coord ((J.rels .E2)[r.val] 1)) =
              3 * ptDen (coord ((J.rels .E2)[r.val] 0)) := by
            dsimp only [ptDen]; rw [hx, hy, pow_succ]; ring
          change mkV (ptDen (coord ((J.rels .E2)[r.val] 1))) (hPtPos _) =
            blpMinion.minor (blpGridE2Elem (ptDen (coord ((J.rels .E2)[r.val] 0))) (hPtPos _))
              (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] _ _)
          exact (blpElem2_eq_of_val0 (by
            simp only [mkV, blpElem2_val_zero]; rw [hpt])).trans (hE2p1 _ (hPtPos _))
    · intro R r; dsimp only
      cases R with
      | O =>
        intro e he; simp only [blpGridBlockSpec, List.mem_singleton] at he; subst he
        exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneFix⟩
      | E1 =>
        intro e he
        simp only [blpGridBlockSpec, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1c0 _ (hPtPos _)⟩
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1c1 _ (hPtPos _)⟩
      | E2 =>
        intro e he
        simp only [blpGridBlockSpec, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c0 _ (hPtPos _)⟩
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c1 _ (hPtPos _)⟩
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c2 _ (hPtPos _)⟩
    · intro v; dsimp only
      have hn0 : (if h0 : 0 < ((blpGridBlockSpec.steps J).getD v.val []).length then
          mkV (ptDen (nodeCoord v 0)) (hPtPos _) else vertVal v) = blpOne2 := by
        by_cases h0 : 0 < ((blpGridBlockSpec.steps J).getD v.val []).length
        · rw [dite_eq_left h0]
          apply blpElem2_eq_of_val0; rw [hNode0]; simp [mkV, ptDen]
        · rw [dite_eq_right h0]
          have hL0 : ((blpGridBlockSpec.steps J).getD v.val []).length = 0 := by omega
          have heq := hNodeEnd v; rw [hL0, hNode0] at heq
          apply blpElem2_eq_of_val0; simp [vertVal, mkV, ptDen, ← heq]
      exact blpGrid_origSat _ hn0 _ _ hOneFix
    · intro v s; dsimp only
      have hnextEq : (if hs1 : s.val + 1 < ((blpGridBlockSpec.steps J).getD v.val []).length then
          mkV (ptDen (nodeCoord v (s.val + 1))) (hPtPos _) else vertVal v) =
          mkV (ptDen (nodeCoord v (s.val + 1))) (hPtPos _) := by
        by_cases hs1 : s.val + 1 < ((blpGridBlockSpec.steps J).getD v.val []).length
        · rw [dite_eq_left hs1]
        · rw [dite_eq_right hs1]
          have hEqL : s.val + 1 = ((blpGridBlockSpec.steps J).getD v.val []).length := by
            have := s.isLt; omega
          apply blpElem2_eq_of_val0
          simp only [vertVal, mkV, blpElem2_val_zero, hEqL, hNodeEnd v]
      by_cases hs1 : s.val < (coord v).1 - 1
      · have ht0 : ((blpGridBlockSpec.steps J).getD v.val []).getD s.val 0 = 0 := by
          rw [hTagEq v s, ite_eq_left hs1]
        have hnc1 : nodeCoord v (s.val + 1) =
            ((nodeCoord v s.val).1 + 1, (nodeCoord v s.val).2) := by
          simp only [nodeCoord, show s.val ≤ (coord v).1 - 1 by omega,
            show s.val + 1 ≤ (coord v).1 - 1 by omega, ↓reduceIte]; ext <;> omega
        have hncPos : 1 ≤ (nodeCoord v s.val).1 := by
          dsimp only [nodeCoord]; split_ifs <;> [omega; exact (hPos v).1]
        have hpt : ptDen (nodeCoord v (s.val + 1)) = 2 * ptDen (nodeCoord v s.val) := by
          rw [hnc1]; dsimp only [ptDen]
          have hsub : (nodeCoord v s.val).1 + 1 - 1 = ((nodeCoord v s.val).1 - 1) + 1 := by omega
          rw [hsub, pow_succ]; ring
        have haux : (if s.val < (coord v).1 - 1 then
            ([⟨4, blpGridE1Elem (ptDen (nodeCoord v s.val)) (hPtPos _)⟩] :
              List (Σ n : ℕ+, blpMinion.Elem n))
            else [⟨5, blpGridE2Elem (ptDen (nodeCoord v s.val)) (hPtPos _)⟩]) =
            [⟨4, blpGridE1Elem (ptDen (nodeCoord v s.val)) (hPtPos _)⟩] := by rw [ite_eq_left hs1]
        exact blpGrid_stepSat0 _ (hPtPos _) _ ht0 _ _ blpHalf2 blpThird2 blpThird3 _ _ haux
          (hE1c0 _ (hPtPos _)) (hE1c1 _ (hPtPos _)) (hE1p0 _ (hPtPos _))
          (hnextEq.trans ((blpElem2_eq_of_val0 (by simp [mkV, hpt])).trans
            (hE1p1 _ (hPtPos _))))
      · have ht1 : ((blpGridBlockSpec.steps J).getD v.val []).getD s.val 0 = 1 := by
          rw [hTagEq v s, ite_eq_right hs1]
        have hnc1 : nodeCoord v (s.val + 1) =
            ((nodeCoord v s.val).1, (nodeCoord v s.val).2 + 1) := by
          by_cases heq : s.val = (coord v).1 - 1
          · have hp := hPos v
            simp only [nodeCoord, heq, le_refl, ↓reduceIte,
              show ¬ ((coord v).1 - 1 + 1 ≤ (coord v).1 - 1) by omega]; ext <;> omega
          · simp only [nodeCoord, show ¬ (s.val ≤ (coord v).1 - 1) by omega,
              show ¬ (s.val + 1 ≤ (coord v).1 - 1) by omega, ↓reduceIte]; ext <;> omega
        have hncPos : 1 ≤ (nodeCoord v s.val).2 := by
          dsimp only [nodeCoord]; split_ifs <;> omega
        have hpt : ptDen (nodeCoord v (s.val + 1)) = 3 * ptDen (nodeCoord v s.val) := by
          rw [hnc1]; dsimp only [ptDen]
          have hsub : (nodeCoord v s.val).2 + 1 - 1 = ((nodeCoord v s.val).2 - 1) + 1 := by omega
          rw [hsub, pow_succ]; ring
        have haux : (if s.val < (coord v).1 - 1 then
            ([⟨4, blpGridE1Elem (ptDen (nodeCoord v s.val)) (hPtPos _)⟩] :
              List (Σ n : ℕ+, blpMinion.Elem n))
            else [⟨5, blpGridE2Elem (ptDen (nodeCoord v s.val)) (hPtPos _)⟩]) =
            [⟨5, blpGridE2Elem (ptDen (nodeCoord v s.val)) (hPtPos _)⟩] := by rw [ite_eq_right hs1]
        exact blpGrid_stepSat1 _ (hPtPos _) _ ht1 _ _ blpHalf2 blpThird2 blpThird3 _ _ haux
          (hE2c0 _ (hPtPos _)) (hE2c1 _ (hPtPos _)) (hE2c2 _ (hPtPos _)) (hE2p0 _ (hPtPos _))
          (hnextEq.trans ((blpElem2_eq_of_val0 (by simp [mkV, hpt])).trans
            (hE2p1 _ (hPtPos _))))

/-- **Theorem `th:BLP_main`** (`main.tex:480-490, 1700-2183`):
1. The family `sPCSP_BLP(K_5^6, B)` over templates in `S^BLP_5` is `TFNP`-hard;
2. The family `sPCSP_BLP(K_2^5, B)` over templates in `S^BLP_2` is `TFNP₁`-hard;
3. `S^BLP_2` (`RelaxTemplateSet .blp 2`) is undecidable; and
4. There exists a left-Boolean template `(K_2^5, B)` solved by `BLP` for which there is no
   computable minion homomorphism `M_BLP → Pol(K_2^5, B)`. -/
theorem th_BLP_main :
    TFNPHardFamily
      (ι := { B : FinRelStruct (completeSig 5 6) //
        HasMinionHom blpMinion (polMinion (completeStruct 5 6).toRelStruct B.toRelStruct) })
      (fun _ => FinRelStruct (completeSig 5 6))
      (fun _ => encFinRelStruct (completeSig 5 6))
      (fun B => sPCSPRelax .blp (completeStruct 5 6) B.val) ∧
    TFNP1HardFamily
      (ι := { B : FinRelStruct (completeSig 2 5) //
        HasMinionHom blpMinion (polMinion (completeStruct 2 5).toRelStruct B.toRelStruct) })
      (fun _ => FinRelStruct (completeSig 2 5))
      (fun _ => encFinRelStruct (completeSig 2 5))
      (fun B => sPCSPRelax .blp (completeStruct 2 5) B.val) ∧
    ¬ ComputablePred (RelaxTemplateSet .blp 2) ∧
    ∃ B : FinRelStruct (completeSig 2 5),
      HasMinionHom blpMinion (polMinion (completeStruct 2 5).toRelStruct B.toRelStruct) ∧
      ¬ ∃ H : MinionHom blpMinion (polMinion (completeStruct 2 5).toRelStruct B.toRelStruct),
        Computable (fun p : blpMinion.Total =>
          (⟨p.1, H.toFun p.2⟩ :
            (polMinion (completeStruct 2 5).toRelStruct B.toRelStruct).Total)) := by
  have hfe : FinitelyEquivalent (globalStruct blpGridInterp) gridStruct := fun J =>
    ⟨fun ⟨F⟩ => ⟨blpGridProj.comp F⟩, fun ⟨F⟩ => ⟨blpGridEmbed.comp F⟩⟩
  have har : ∀ k : blpGridDesc.Idx, (blpGridDesc.prop k).ar ≤ 2 := fun k =>
    match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => by change (2 : ℕ+) ≤ 2; decide
  refine ⟨tfnpHard_sPCSP_blp, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨T, hGT⟩, hredG⟩ := tfnp1Hard_sPCSP_grid R hR
    obtain ⟨B, hMPol, hredB⟩ := polyRed_sPCSP_freeStruct_of_pattern blpGridDesc_isFinite
      blpGridPattern (by decide : (2 : ℕ+) ≤ 5) hfe har (by decide) T hGT
    refine ⟨⟨B, hMPol⟩, ?_⟩
    dsimp only
    rw [sPCSPRelax_eq_sPCSP_freeStruct .blp]
    exact hredG.trans hredB
  · exact undecidable_relaxTemplateSet_of_complete (r := 2) (h := 5) blpMinion_elem1_nonempty
      (undecidable_minionHom_of_interpretation blpGridDesc_isFinite
        not_computablePred_homSet_grid blpGridInterp_isInternal hfe (by decide) har (by decide))
  · let _ : Primcodable gridStruct.Dom := inferInstanceAs (Primcodable GridPt)
    obtain ⟨T, hGT, hNoComp⟩ := exists_noncomputable_hom_grid
    exact exists_noncomputable_minionHom_of_interpretation blpGridDesc_isFinite hGT hNoComp
      blpGridInterp_isInternal hfe ⟨blpGridEmbed, computable_blpGridEmbed⟩
      (by decide) har (by decide)

end BLPGridPattern

end Papers.arxiv_2504_04639
