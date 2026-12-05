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

public import Papers.arxiv_2504_04639.BLPAIPBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.4 (Part 2): 6-Ary `BLP+AIP` Pattern and Theorem `th:BLP+AIP_main`

This module completes Section 6.4 of Larrauri (`arXiv:2504.04639`, `main.tex:2420-2471`):

- `blpAipSuperBlockSpec`, `blpAipSuperPatternInst`, `blpAipSuperPattern`: 6-ary polynomial-time
  pattern for `blpAipSuperInterp` over `K_5^6`.
- `th_BLP_AIP_main` (**Theorem `th:BLP+AIP_main`**, `main.tex:492-497, 2420-2471`):
  (1) `TFNP`-hardness of `sPCSP_{BLP+AIP}(K_5^6, B)` over `S^{BLP+AIP}_5`, and
  (2) undecidability of `S^{BLP+AIP}_5`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section BLPAIPSuperGridPattern

/-- 6-ary `PatternBlockSpec` for the `BLP+AIP` super-grid interpretation (`main.tex:2428-2471`). -/
@[expose] def blpAipSuperBlockSpec : PatternBlockSpec superGridSig 6 where
  domAr := 5
  domAr_le := by decide
  relAr
    | .O => 5
    | _ => 6
  relAr_le R := by cases R <;> decide
  projMap
    | .O, _ => [0, 1, 2, 3, 4]
    | .E1, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 0, 4]
    | .E2, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 1, 4]
    | .E3, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 2, 4]
    | .Ebb1, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 0, 4]
    | .Ebb2, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 1, 4]
    | .Ebb3, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 2, 4]
  projMap_len R i := by cases R <;> fin_cases i <;> decide
  projMap_lt R i y hy := by
    cases R <;> fin_cases i <;> (change y < 5; simp at hy; omega)
  globArs _ := [2, 5, 3, 3, 3]
  globEqs _ :=
    [ ((0, 1), [0, 1, 1, 1, 1]),
      ((2, 1), [0, 1, 2, 2, 2]), ((2, 1), [1, 0, 2, 2, 2]),
      ((3, 1), [0, 2, 1, 2, 2]), ((3, 1), [1, 2, 0, 2, 2]),
      ((4, 1), [2, 2, 2, 0, 1]), ((4, 1), [2, 2, 2, 1, 0]) ]
  refIdx _ := 0
  refIdx_lt _ := by decide
  refAr := 2
  refAr_eq _ := rfl
  globValid _ := by
    refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 6; simp at ha; omega, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide, fun y hy => by simp at hy ⊢; omega⟩
  relGadget
    | .O => ⟨[3, 3, 3],
        [ ⟨.ref, .prev, [0, 1, 1, 1, 1]⟩,
          ⟨.aux 0, .prev, [0, 1, 2, 2, 2]⟩, ⟨.aux 0, .prev, [1, 0, 2, 2, 2]⟩,
          ⟨.aux 1, .prev, [0, 2, 1, 2, 2]⟩, ⟨.aux 1, .prev, [1, 2, 0, 2, 2]⟩,
          ⟨.aux 2, .prev, [0, 2, 2, 1, 2]⟩, ⟨.aux 2, .prev, [1, 2, 2, 0, 2]⟩ ]⟩
    | .E1 | .E2 | .E3 => ⟨[3],
        [ ⟨.aux 0, .prev, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 2, 1, 0, 2]⟩ ]⟩
    | .Ebb1 => ⟨[3],
        [ ⟨.aux 0, .prev, [0, 2, 2, 2, 1, 2]⟩, ⟨.aux 0, .prev, [1, 2, 2, 2, 0, 2]⟩ ]⟩
    | .Ebb2 => ⟨[3],
        [ ⟨.aux 0, .prev, [2, 0, 2, 2, 1, 2]⟩, ⟨.aux 0, .prev, [2, 1, 2, 2, 0, 2]⟩ ]⟩
    | .Ebb3 => ⟨[3],
        [ ⟨.aux 0, .prev, [2, 2, 0, 2, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 1, 2, 0, 2]⟩ ]⟩
  relGadget_valid _ R := by
    cases R <;>
      refine ⟨(fun a ha => by change 1 ≤ a ∧ a ≤ 6; simp at ha; omega), fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    all_goals
      rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  originGadget := ⟨[3, 3, 3],
    [ ⟨.ref, .prev, [0, 1, 1, 1, 1]⟩,
      ⟨.aux 0, .prev, [0, 1, 2, 2, 2]⟩, ⟨.aux 0, .prev, [1, 0, 2, 2, 2]⟩,
      ⟨.aux 1, .prev, [0, 2, 1, 2, 2]⟩, ⟨.aux 1, .prev, [1, 2, 0, 2, 2]⟩,
      ⟨.aux 2, .prev, [0, 2, 2, 1, 2]⟩, ⟨.aux 2, .prev, [1, 2, 2, 0, 2]⟩ ]⟩
  originGadget_valid _ := by
    refine ⟨(fun a ha => by change 1 ≤ a ∧ a ≤ 6; simp at ha; omega), fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  stepGadgets := blpSuperBlockSpec.stepGadgets
  defaultStep := blpSuperBlockSpec.defaultStep
  stepAuxLen := 2
  stepAuxLen_eq g hg := blpSuperBlockSpec.stepAuxLen_eq g hg
  stepGadget_valid _ g hg := by
    simp only [blpSuperBlockSpec_defaultStep, blpSuperBlockSpec_stepGadgets, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 6; simp at ha; omega, fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩
  steps J := (superGridCoordsPoly J).map superGridClimbTags
  globArs_poly := ComputableInPolyTime.const [2, 5, 3, 3, 3]
  globEqs_poly := ComputableInPolyTime.const
    [ ((0, 1), [0, 1, 1, 1, 1]),
      ((2, 1), [0, 1, 2, 2, 2]), ((2, 1), [1, 0, 2, 2, 2]),
      ((3, 1), [0, 2, 1, 2, 2]), ((3, 1), [1, 2, 0, 2, 2]),
      ((4, 1), [2, 2, 2, 0, 1]), ((4, 1), [2, 2, 2, 1, 0]) ]
  refIdx_poly := ComputableInPolyTime.const 0
  steps_poly := computableInPolyTime_superGridClimbTags

private theorem blpAipSuperBlockSpec_stepAt_eq (t : ℕ) :
    blpAipSuperBlockSpec.stepAt t = blpSuperBlockSpec.stepAt t := rfl

private theorem blpAipSuper_ref_not_div2 (J : FinRelStruct superGridSig)
    (a : MinorAssignment (blpAipSuperBlockSpec.blockCond J) (quotMinion blpAipSuperDesc)) :
    ∀ r : BLPAIPElem 2,
      (quotMk blpAipSuperDesc).toFun r =
        blpAipSuperBlockSpec.valAt J a 0
          (blpAipSuperBlockSpec.glob_lt J (k := 0) (by simp [blpAipSuperBlockSpec])) (n := 2)
          ((blpAipSuperBlockSpec.blockArs_getD_glob J (k := 0)
            (by simp [blpAipSuperBlockSpec])).trans rfl) →
      r.blp.val 0 < 1 / 3 ∧ ¬ (2 ∣ r.aip.val 0) := by
  have hmem := fun e (he : e ∈ blpAipSuperBlockSpec.globEqs J.size) =>
    blpAipSuperBlockSpec.mem_blockEqs_glob J he
  have har0 : (blpAipSuperBlockSpec.blockArs J).getD 0 0 = (2 : ℕ+).val :=
    (blpAipSuperBlockSpec.blockArs_getD_glob J (k := 0) (by simp [blpAipSuperBlockSpec])).trans rfl
  have har1 : (blpAipSuperBlockSpec.blockArs J).getD 1 0 = (5 : ℕ+).val :=
    (blpAipSuperBlockSpec.blockArs_getD_glob J (k := 1) (by simp [blpAipSuperBlockSpec])).trans rfl
  have hSw : ∀ (gIdx : ℕ) (hgar : (blpAipSuperBlockSpec.blockArs J).getD gIdx 0 = 3)
      (m1 m2 : List ℕ) (hm1l : m1.length = 5) (hm2l : m2.length = 5)
      (hm1b : ∀ y ∈ m1, y < 3) (hm2b : ∀ y ∈ m2, y < 3)
      (p q : Fin (5 : ℕ+)),
      rawMinorMap (n₁ := 3) (n₂ := 5) m1 hm1l hm1b = blpProjPair3 p q →
      rawMinorMap (n₁ := 3) (n₂ := 5) m2 hm2l hm2b = blpProjPair3 q p →
      ((gIdx, 1), m1) ∈ blpAipSuperBlockSpec.globEqs J.size →
      ((gIdx, 1), m2) ∈ blpAipSuperBlockSpec.globEqs J.size →
      (quotMinion blpAipSuperDesc).minor
        (blpAipSuperBlockSpec.valAt J a 1
          (blpAipSuperBlockSpec.glob_lt J (k := 1) (by simp [blpAipSuperBlockSpec])) (n := 5) har1)
        (blpProjPair3 p q) =
      (quotMinion blpAipSuperDesc).minor
        (blpAipSuperBlockSpec.valAt J a 1
          (blpAipSuperBlockSpec.glob_lt J (k := 1) (by simp [blpAipSuperBlockSpec])) (n := 5) har1)
        (blpProjPair3 q p) := fun gIdx hgar m1 m2 hm1l hm2l hm1b hm2b p q h1 h2 he1 he2 => by
    have e1 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a (hmem _ he1)
      (n₁ := 3) (n₂ := 5) hgar har1
    have e2 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a (hmem _ he2)
      (n₁ := 3) (n₂ := 5) hgar har1
    dsimp only at e1 e2
    rw [← h1, ← h2]; exact e1.symm.trans e2
  have h01 := hSw 2
    ((blpAipSuperBlockSpec.blockArs_getD_glob J (k := 2)
      (by simp [blpAipSuperBlockSpec])).trans rfl)
    [0, 1, 2, 2, 2] [1, 0, 2, 2, 2] rfl rfl
    (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 1
    (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
    (List.Mem.tail _ (List.Mem.head _)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have h02 := hSw 3
    ((blpAipSuperBlockSpec.blockArs_getD_glob J (k := 3)
      (by simp [blpAipSuperBlockSpec])).trans rfl)
    [0, 2, 1, 2, 2] [1, 2, 0, 2, 2] rfl rfl
    (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 2
    (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have h34 := hSw 4
    ((blpAipSuperBlockSpec.blockArs_getD_glob J (k := 4)
      (by simp [blpAipSuperBlockSpec])).trans rfl)
    [2, 2, 2, 0, 1] [2, 2, 2, 1, 0] rfl rfl
    (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 3 4
    (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _))))))
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  have hq0 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
    (hmem ((0, 1), [0, 1, 1, 1, 1]) (List.Mem.head _)) (n₁ := 2) (n₂ := 5) har0 har1
  have hm0 : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
      (fun y hy => by change y < 2; simp at hy; omega) = projCoord2 0 := by
    funext k; fin_cases k <;> rfl
  dsimp only at hq0
  rw [hm0] at hq0
  exact blpAipSuper_quot_not_div2 h01 h02 h34 hq0

/-- Extract `PatternInstance` for the 6-ary `BLP+AIP` super-grid pattern (`K_5^6`). -/
@[expose] def blpAipSuperPatternInst (J : FinRelStruct superGridSig) :
    PatternInstance blpAipSuperInterp blpAipSuperDesc 6 J where
  cond := blpAipSuperBlockSpec.blockCond J
  varV := blpAipSuperBlockSpec.blockVarV J
  varV_ar := blpAipSuperBlockSpec.blockVarV_ar J
  varR := blpAipSuperBlockSpec.blockVarR J
  varR_ar R r := (blpAipSuperBlockSpec.blockVarR_ar J R r).trans (by cases R <;> rfl)
  refV a v := by
    have hRef := blpAipSuper_ref_not_div2 J a
    let L := ((blpAipSuperBlockSpec.steps J).getD v.val []).length
    have hstepU : ∀ s (hs : s ≤ L),
        blpAipSuperBlockSpec.valAt J a (blpAipSuperBlockSpec.nodeIdx J v.val s)
          (blpAipSuperBlockSpec.nodeIdx_lt J v.isLt hs)
          (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs) ∈
          (blpAipSuperInterp.dom.quot blpAipSuperDesc).pred := by
      intro s
      induction s with
      | zero =>
        intro hs0
        obtain ⟨x0, hx⟩ := Quotient.exists_rep (blpAipSuperBlockSpec.valAt J a
          (blpAipSuperBlockSpec.nodeIdx J v.val 0)
          (blpAipSuperBlockSpec.nodeIdx_lt J v.isLt hs0)
          (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs0))
        let x : BLPAIPElem 5 := x0
        change (quotMk blpAipSuperDesc).toFun x = _ at hx
        have hEqRef := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
          (blpAipSuperBlockSpec.mem_blockEqs_origin J v
            (e := ((0, blpAipSuperBlockSpec.nodeIdx J v.val 0), [0, 1, 1, 1, 1]))
            (List.mem_map.mpr ⟨⟨.ref, .prev, [0, 1, 1, 1, 1]⟩, List.Mem.head _, rfl⟩))
          (n₁ := 2) (n₂ := 5)
          ((blpAipSuperBlockSpec.blockArs_getD_glob J (k := 0)
            (by simp [blpAipSuperBlockSpec])).trans rfl)
          (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
        have hmRef : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
            (fun y hy => by change y < 2; simp at hy; omega) = projCoord2 0 := by
          funext k; fin_cases k <;> rfl
        have hnd := hRef (blpAipMinion.minor x (projCoord2 0)) (by
          have hm := (quotMk blpAipSuperDesc).map_minor x (projCoord2 0)
          dsimp only at hEqRef
          erw [hm, hx, ← hmRef]; exact hEqRef.symm)
        have hx0 := blpAip_minor_projCoord2_val0 x 0
        change (blpAipMinion.minor x (projCoord2 0)).blp.val 0 < _ ∧ _ at hnd
        rw [hx0.1, hx0.2] at hnd
        have hPair : ∀ (jAux : ℕ) (hjAux : jAux < 3) (m1 m2 : List ℕ)
            (hm1l : m1.length = 5) (hm2l : m2.length = 5)
            (hm1b : ∀ y ∈ m1, y < 3) (hm2b : ∀ y ∈ m2, y < 3)
            (p q : Fin (5 : ℕ+)) (hpq : p ≠ q),
            rawMinorMap (n₁ := 3) (n₂ := 5) m1 hm1l hm1b = blpProjPair3 p q →
            rawMinorMap (n₁ := 3) (n₂ := 5) m2 hm2l hm2b = blpProjPair3 q p →
            ⟨.aux jAux, .prev, m1⟩ ∈ blpAipSuperBlockSpec.originGadget.eqs →
            ⟨.aux jAux, .prev, m2⟩ ∈ blpAipSuperBlockSpec.originGadget.eqs →
            x.blp.val p = x.blp.val q ∧ x.aip.val p = x.aip.val q :=
          fun jAux hjAux m1 m2 _ _ _ _ p q hpq h1 h2 he1 he2 => by
          have harA : (blpAipSuperBlockSpec.blockArs J).getD
              (blpAipSuperBlockSpec.vOff J v.val + jAux) 0 = 3 := by
            have hA := blpAipSuperBlockSpec.blockArs_getD_origAux J v.isLt (k := jAux) hjAux
            have hj3 : blpAipSuperBlockSpec.originGadget.auxArs.getD jAux 0 = 3 := by
              rcases (show jAux = 0 ∨ jAux = 1 ∨ jAux = 2 by omega) with rfl | rfl | rfl <;> rfl
            exact hA.trans hj3
          have e1 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (blpAipSuperBlockSpec.mem_blockEqs_origin J v
              (e := ((blpAipSuperBlockSpec.vOff J v.val + jAux,
                blpAipSuperBlockSpec.nodeIdx J v.val 0), m1))
              (List.mem_map.mpr ⟨_, he1, rfl⟩))
            (n₁ := 3) (n₂ := 5) harA (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
          have e2 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (blpAipSuperBlockSpec.mem_blockEqs_origin J v
              (e := ((blpAipSuperBlockSpec.vOff J v.val + jAux,
                blpAipSuperBlockSpec.nodeIdx J v.val 0), m2))
              (List.mem_map.mpr ⟨_, he2, rfl⟩))
            (n₁ := 3) (n₂ := 5) harA (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
          have hsw := e1.symm.trans e2; dsimp only at hsw; erw [h1, h2, ← hx] at hsw
          exact blpAipSuper_quot_eq_of_swap hpq hsw
        have h01 := hPair 0 (by decide) [0, 1, 2, 2, 2] [1, 0, 2, 2, 2] rfl rfl
          (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 1 (by decide)
          (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
          (List.Mem.tail _ (List.Mem.head _)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        have h02 := hPair 1 (by decide) [0, 2, 1, 2, 2] [1, 2, 0, 2, 2] rfl rfl
          (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 2 (by decide)
          (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
        have h03 := hPair 2 (by decide) [0, 2, 2, 1, 2] [1, 2, 2, 0, 2] rfl rfl
          (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 3 (by decide)
          (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.head _))))))
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
        refine ⟨x, ⟨h03.1 ▸ hnd.1, h03.2 ▸ hnd.2,
          ⟨1, by simp [h03.1], by simp [h03.2]⟩,
          ⟨1, by simp [h01.1.symm.trans h03.1], by simp [h01.2.symm.trans h03.2]⟩,
          ⟨1, by simp [h02.1.symm.trans h03.1], by simp [h02.2.symm.trans h03.2]⟩⟩, hx⟩
      | succ s ih =>
        intro hs1
        have hsLt : s < L := by omega
        obtain ⟨ry0, hryU, hryEq⟩ := ih (by omega)
        let ry : BLPAIPElem 5 := ry0
        set t := ((blpAipSuperBlockSpec.steps J).getD v.val []).getD s 0 with ht
        have harAux0 : (blpAipSuperBlockSpec.blockArs J).getD
            (blpAipSuperBlockSpec.stepAuxBase J v.val s + 0) 0 = 6 := by
          have hA := blpAipSuperBlockSpec.blockArs_getD_stepAux J v.isLt hsLt (k := 0) (by decide)
          exact hA.trans (blpSuper_stepAt_aux0 t)
        have harAux1 : (blpAipSuperBlockSpec.blockArs J).getD
            (blpAipSuperBlockSpec.stepAuxBase J v.val s + 1) 0 = 3 := by
          have hA := blpAipSuperBlockSpec.blockArs_getD_stepAux J v.isLt hsLt (k := 1) (by decide)
          exact hA.trans (blpSuper_stepAt_aux1 t)
        have hltAux0 : blpAipSuperBlockSpec.stepAuxBase J v.val s <
            (blpAipSuperBlockSpec.blockArs J).length := by
          simpa using blpAipSuperBlockSpec.stepAux_lt J v.isLt hsLt (k := 0) (by decide)
        obtain ⟨rz0, hrzEq⟩ := Quotient.exists_rep
          (blpAipSuperBlockSpec.valAt J a (blpAipSuperBlockSpec.stepAuxBase J v.val s)
            hltAux0 (n := 6) (by simpa using harAux0))
        let rz : BLPAIPElem 6 := rz0
        change (quotMk blpAipSuperDesc).toFun rz = _ at hrzEq
        have hMemG : ∀ g ∈ (blpAipSuperBlockSpec.stepAt t).eqs,
            ((g.lhs.resolve (blpAipSuperBlockSpec.nodeIdx J v.val s)
                (blpAipSuperBlockSpec.nodeIdx J v.val (s + 1)) 0
                (blpAipSuperBlockSpec.stepAuxBase J v.val s),
              g.rhs.resolve (blpAipSuperBlockSpec.nodeIdx J v.val s)
                (blpAipSuperBlockSpec.nodeIdx J v.val (s + 1)) 0
                (blpAipSuperBlockSpec.stepAuxBase J v.val s)), g.map) ∈
            blpAipSuperBlockSpec.blockEqs J :=
          fun g hg => blpAipSuperBlockSpec.mem_blockEqs_step J v hsLt
            (List.mem_map.mpr ⟨g, hg, rfl⟩)
        have hmBase : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 4, 4] rfl
            (fun y hy => by change y < 5; simp at hy; omega) = bsgMapBase := by
          funext k; fin_cases k <;> rfl
        have hmN0 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 0, 4] rfl
            (fun y hy => by change y < 5; simp at hy; omega) = bsgMapAdd0 := by
          funext k; fin_cases k <;> rfl
        have hmN1 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 1, 4] rfl
            (fun y hy => by change y < 5; simp at hy; omega) = bsgMapAdd1 := by
          funext k; fin_cases k <;> rfl
        have hmN2 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 2, 4] rfl
            (fun y hy => by change y < 5; simp at hy; omega) = bsgMapAdd2 := by
          funext k; fin_cases k <;> rfl
        have hrzU : ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩ ∈ (blpAipSuperBlockSpec.stepAt t).eqs →
            rz.blp.val 3 < 1 / 3 ∧ ¬ (2 ∣ rz.aip.val 3) ∧
            (∃ m : ℕ+, rz.blp.val 0 = (m.val : ℚ) * rz.blp.val 3 ∧
              rz.aip.val 0 = (m.val : ℤ) * rz.aip.val 3) ∧
            (∃ n : ℕ+, rz.blp.val 1 = (n.val : ℚ) * rz.blp.val 3 ∧
              rz.aip.val 1 = (n.val : ℤ) * rz.aip.val 3) ∧
            (∃ o : ℕ+, rz.blp.val 2 = (o.val : ℚ) * rz.blp.val 3 ∧
              rz.aip.val 2 = (o.val : ℤ) * rz.aip.val 3) := by
          intro hgP
          have hEp := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a (hMemG _ hgP)
            (n₁ := 5) (n₂ := 6) (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt (by omega))
            (by simpa using harAux0)
          have hdeq : descEquiv blpAipSuperDesc (n := 5) ry (blpAipMinion.minor rz bsgMapBase) := by
            apply (quotMk_eq_iff blpAipSuperDesc).mp
            change (quotMk blpAipSuperDesc).toFun ry =
              (quotMinion blpAipSuperDesc).minor ((quotMk blpAipSuperDesc).toFun rz) bsgMapBase
            erw [hryEq, hEp, hrzEq, ← hmBase]; rfl
          obtain ⟨hB3, hA3, ⟨m, hmB, hmA⟩, ⟨n, hnB, hnA⟩, ⟨o, hoB, hoA⟩⟩ :=
            blpAipSuperInterp_isDescStable.1 hdeq hryU
          have mb := blpSuper_minor_base rz.blp; have ma := aipSuper6_minor_base rz.aip
          exact ⟨mb.2.2.2 ▸ hB3, ma.2.2.2 ▸ hA3,
            ⟨m, mb.1.symm.trans (hmB.trans (congrArg ((m.val : ℚ) * ·) mb.2.2.2)),
              ma.1.symm.trans (hmA.trans (congrArg ((m.val : ℤ) * ·) ma.2.2.2))⟩,
            ⟨n, mb.2.1.symm.trans (hnB.trans (congrArg ((n.val : ℚ) * ·) mb.2.2.2)),
              ma.2.1.symm.trans (hnA.trans (congrArg ((n.val : ℤ) * ·) ma.2.2.2))⟩,
            ⟨o, mb.2.2.1.symm.trans (hoB.trans (congrArg ((o.val : ℚ) * ·) mb.2.2.2)),
              ma.2.2.1.symm.trans (hoA.trans (congrArg ((o.val : ℤ) * ·) ma.2.2.2))⟩⟩
        have hAuxEq : ∀ (p : Fin (6 : ℕ+)) (hp : p ≠ 4) (m1 m2 : List ℕ)
            (hm1l : m1.length = (6 : ℕ+).val) (hm2l : m2.length = (6 : ℕ+).val)
            (hm1b : ∀ y ∈ m1, y < (3 : ℕ+).val) (hm2b : ∀ y ∈ m2, y < (3 : ℕ+).val),
            rawMinorMap (n₁ := 3) (n₂ := 6) m1 hm1l hm1b = blpProjPair3 p 4 →
            rawMinorMap (n₁ := 3) (n₂ := 6) m2 hm2l hm2b = blpProjPair3 4 p →
            ⟨.aux 1, .aux 0, m1⟩ ∈ (blpAipSuperBlockSpec.stepAt t).eqs →
            ⟨.aux 1, .aux 0, m2⟩ ∈ (blpAipSuperBlockSpec.stepAt t).eqs →
            rz.blp.val p = rz.blp.val 4 ∧ rz.aip.val p = rz.aip.val 4 := by
          intro p hp m1 m2 hm1l hm2l hm1b hm2b h1 h2 h1m h2m
          have e1 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a (hMemG _ h1m)
            (n₁ := 3) (n₂ := 6) harAux1 (by simpa using harAux0)
          have e2 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a (hMemG _ h2m)
            (n₁ := 3) (n₂ := 6) harAux1 (by simpa using harAux0)
          have hsw := e1.symm.trans e2; dsimp only at hsw; erw [h1, h2, ← hrzEq] at hsw
          exact blpAipSuper_quot_eq_of_swap hp hsw
        match htm : t with
        | 0 | _ + 6 =>
          obtain ⟨hB3, hA3, ⟨m, hmB, hmA⟩, ⟨n, hnB, hnA⟩, ⟨o, hoB, hoA⟩⟩ := hrzU
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have h34 := hAuxEq 3 (by decide) [2, 2, 2, 0, 1, 2] [2, 2, 2, 1, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have hEn := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩
              (by simp [blpAipSuperBlockSpec_stepAt_eq, htm]))
            (n₁ := 5) (n₂ := 6) (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have mb := blpSuper_minor_add0 rz.blp; have ma := aipSuper6_minor_add0 rz.aip
          refine ⟨blpAipMinion.minor rz bsgMapAdd0,
            ⟨mb.2.2.2.symm ▸ hB3, ma.2.2.2.symm ▸ hA3,
            ⟨m + 1, by erw [mb.1, mb.2.2.2]; rw [← h34.1, hmB]; simp [PNat.add_coe]; ring,
              by erw [ma.1, ma.2.2.2]; rw [← h34.2, hmA]; simp [PNat.add_coe]; ring⟩,
            ⟨n, by erw [mb.2.1, mb.2.2.2]; exact hnB, by erw [ma.2.1, ma.2.2.2]; exact hnA⟩,
            ⟨o, by erw [mb.2.2.1, mb.2.2.2]; exact hoB, by erw [ma.2.2.1, ma.2.2.2]; exact hoA⟩⟩,
            ?_⟩
          have hm := (quotMk blpAipSuperDesc).map_minor rz bsgMapAdd0
          dsimp only at hEn; erw [hm, hrzEq, ← hmN0]; exact hEn.symm
        | 1 =>
          obtain ⟨hB3, hA3, ⟨m, hmB, hmA⟩, ⟨n, hnB, hnA⟩, ⟨o, hoB, hoA⟩⟩ := hrzU
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have h34 := hAuxEq 3 (by decide) [2, 2, 2, 0, 1, 2] [2, 2, 2, 1, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have hEn := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩
              (by simp [blpAipSuperBlockSpec_stepAt_eq, htm]))
            (n₁ := 5) (n₂ := 6) (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have mb := blpSuper_minor_add1 rz.blp; have ma := aipSuper6_minor_add1 rz.aip
          refine ⟨blpAipMinion.minor rz bsgMapAdd1,
            ⟨mb.2.2.2.symm ▸ hB3, ma.2.2.2.symm ▸ hA3,
            ⟨m, by erw [mb.1, mb.2.2.2]; exact hmB, by erw [ma.1, ma.2.2.2]; exact hmA⟩,
            ⟨n + 1, by erw [mb.2.1, mb.2.2.2]; rw [← h34.1, hnB]; simp [PNat.add_coe]; ring,
              by erw [ma.2.1, ma.2.2.2]; rw [← h34.2, hnA]; simp [PNat.add_coe]; ring⟩,
            ⟨o, by erw [mb.2.2.1, mb.2.2.2]; exact hoB, by erw [ma.2.2.1, ma.2.2.2]; exact hoA⟩⟩,
            ?_⟩
          have hm := (quotMk blpAipSuperDesc).map_minor rz bsgMapAdd1
          dsimp only at hEn; erw [hm, hrzEq, ← hmN1]; exact hEn.symm
        | 2 =>
          obtain ⟨hB3, hA3, ⟨m, hmB, hmA⟩, ⟨n, hnB, hnA⟩, ⟨o, hoB, hoA⟩⟩ := hrzU
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have h34 := hAuxEq 3 (by decide) [2, 2, 2, 0, 1, 2] [2, 2, 2, 1, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have hEn := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩
              (by simp [blpAipSuperBlockSpec_stepAt_eq, htm]))
            (n₁ := 5) (n₂ := 6) (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have mb := blpSuper_minor_add2 rz.blp; have ma := aipSuper6_minor_add2 rz.aip
          refine ⟨blpAipMinion.minor rz bsgMapAdd2,
            ⟨mb.2.2.2.symm ▸ hB3, ma.2.2.2.symm ▸ hA3,
            ⟨m, by erw [mb.1, mb.2.2.2]; exact hmB, by erw [ma.1, ma.2.2.2]; exact hmA⟩,
            ⟨n, by erw [mb.2.1, mb.2.2.2]; exact hnB, by erw [ma.2.1, ma.2.2.2]; exact hnA⟩,
            ⟨o + 1, by erw [mb.2.2.1, mb.2.2.2]; rw [← h34.1, hoB]; simp [PNat.add_coe]; ring,
              by erw [ma.2.2.1, ma.2.2.2]; rw [← h34.2, hoA]; simp [PNat.add_coe]; ring⟩⟩, ?_⟩
          have hm := (quotMk blpAipSuperDesc).map_minor rz bsgMapAdd2
          dsimp only at hEn; erw [hm, hrzEq, ← hmN2]; exact hEn.symm
        | 3 =>
          obtain ⟨hB3, hA3, ⟨m, hmB, hmA⟩, ⟨n, hnB, hnA⟩, ⟨o, hoB, hoA⟩⟩ := hrzU
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have h04 := hAuxEq 0 (by decide) [0, 2, 2, 2, 1, 2] [1, 2, 2, 2, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have hEn := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩
              (by simp [blpAipSuperBlockSpec_stepAt_eq, htm]))
            (n₁ := 5) (n₂ := 6) (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have mb := blpSuper_minor_add0 rz.blp; have ma := aipSuper6_minor_add0 rz.aip
          refine ⟨blpAipMinion.minor rz bsgMapAdd0,
            ⟨mb.2.2.2.symm ▸ hB3, ma.2.2.2.symm ▸ hA3,
            ⟨2 * m, by
              erw [mb.1, mb.2.2.2]; rw [← h04.1, hmB]
              simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring,
            by
              erw [ma.1, ma.2.2.2]; rw [← h04.2, hmA]
              simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring⟩,
            ⟨n, by erw [mb.2.1, mb.2.2.2]; exact hnB, by erw [ma.2.1, ma.2.2.2]; exact hnA⟩,
            ⟨o, by erw [mb.2.2.1, mb.2.2.2]; exact hoB, by erw [ma.2.2.1, ma.2.2.2]; exact hoA⟩⟩,
            ?_⟩
          have hm := (quotMk blpAipSuperDesc).map_minor rz bsgMapAdd0
          dsimp only at hEn; erw [hm, hrzEq, ← hmN0]; exact hEn.symm
        | 4 =>
          obtain ⟨hB3, hA3, ⟨m, hmB, hmA⟩, ⟨n, hnB, hnA⟩, ⟨o, hoB, hoA⟩⟩ := hrzU
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have h14 := hAuxEq 1 (by decide) [2, 0, 2, 2, 1, 2] [2, 1, 2, 2, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have hEn := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩
              (by simp [blpAipSuperBlockSpec_stepAt_eq, htm]))
            (n₁ := 5) (n₂ := 6) (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have mb := blpSuper_minor_add1 rz.blp; have ma := aipSuper6_minor_add1 rz.aip
          refine ⟨blpAipMinion.minor rz bsgMapAdd1,
            ⟨mb.2.2.2.symm ▸ hB3, ma.2.2.2.symm ▸ hA3,
            ⟨m, by erw [mb.1, mb.2.2.2]; exact hmB, by erw [ma.1, ma.2.2.2]; exact hmA⟩,
            ⟨2 * n, by
              erw [mb.2.1, mb.2.2.2]; rw [← h14.1, hnB]
              simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring,
            by
              erw [ma.2.1, ma.2.2.2]; rw [← h14.2, hnA]
              simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring⟩,
            ⟨o, by erw [mb.2.2.1, mb.2.2.2]; exact hoB, by erw [ma.2.2.1, ma.2.2.2]; exact hoA⟩⟩,
            ?_⟩
          have hm := (quotMk blpAipSuperDesc).map_minor rz bsgMapAdd1
          dsimp only at hEn; erw [hm, hrzEq, ← hmN1]; exact hEn.symm
        | 5 =>
          obtain ⟨hB3, hA3, ⟨m, hmB, hmA⟩, ⟨n, hnB, hnA⟩, ⟨o, hoB, hoA⟩⟩ := hrzU
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have h24 := hAuxEq 2 (by decide) [2, 2, 0, 2, 1, 2] [2, 2, 1, 2, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
            (by simp [blpAipSuperBlockSpec_stepAt_eq, htm])
          have hEn := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩
              (by simp [blpAipSuperBlockSpec_stepAt_eq, htm]))
            (n₁ := 5) (n₂ := 6) (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have mb := blpSuper_minor_add2 rz.blp; have ma := aipSuper6_minor_add2 rz.aip
          refine ⟨blpAipMinion.minor rz bsgMapAdd2,
            ⟨mb.2.2.2.symm ▸ hB3, ma.2.2.2.symm ▸ hA3,
            ⟨m, by erw [mb.1, mb.2.2.2]; exact hmB, by erw [ma.1, ma.2.2.2]; exact hmA⟩,
            ⟨n, by erw [mb.2.1, mb.2.2.2]; exact hnB, by erw [ma.2.1, ma.2.2.2]; exact hnA⟩,
            ⟨2 * o, by
              erw [mb.2.2.1, mb.2.2.2]; rw [← h24.1, hoB]
              simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring,
            by
              erw [ma.2.2.1, ma.2.2.2]; rw [← h24.2, hoA]
              simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring⟩⟩, ?_⟩
          have hm := (quotMk blpAipSuperDesc).map_minor rz bsgMapAdd2
          dsimp only at hEn; erw [hm, hrzEq, ← hmN2]; exact hEn.symm
    have hL := hstepU L le_rfl
    have hnodeL : blpAipSuperBlockSpec.nodeIdx J v.val L =
        (blpAipSuperBlockSpec.globArs J.size).length + v.val :=
      blpAipSuperBlockSpec.nodeIdx_length J v.val
    have hvalEq : ∀ {i₁ i₂} (hi : i₁ = i₂) (hi₁ hi₂ ha₁ ha₂),
        blpAipSuperBlockSpec.valAt J a i₁ hi₁ (n := blpAipSuperBlockSpec.domAr) ha₁ =
        blpAipSuperBlockSpec.valAt J a i₂ hi₂ (n := blpAipSuperBlockSpec.domAr) ha₂ :=
      fun hi _ _ _ _ => by subst hi; rfl
    change blpAipSuperBlockSpec.valAt J a ((blpAipSuperBlockSpec.globArs J.size).length + v.val)
        (blpAipSuperBlockSpec.vert_lt J v.isLt)
        (blpAipSuperBlockSpec.blockArs_getD_vert J v.isLt) ∈
        (blpAipSuperInterp.dom.quot blpAipSuperDesc).pred
    exact hvalEq hnodeL (blpAipSuperBlockSpec.nodeIdx_lt J v.isLt le_rfl)
      (blpAipSuperBlockSpec.vert_lt J v.isLt)
      (blpAipSuperBlockSpec.blockArs_getD_node J v.isLt le_rfl)
      (blpAipSuperBlockSpec.blockArs_getD_vert J v.isLt) ▸ hL
  refR a R r := by
    have hRef := blpAipSuper_ref_not_div2 J a
    have hRefSwap : ∀ (R0 : superGridSig.Sym) (r0 : Fin (J.rels R0).length)
        (p : Fin (6 : ℕ+)) (hp : p ≠ 4) (m1 m2 : List ℕ)
        (hm1l : m1.length = (6 : ℕ+).val) (hm2l : m2.length = (6 : ℕ+).val)
        (hm1b : ∀ y ∈ m1, y < (3 : ℕ+).val) (hm2b : ∀ y ∈ m2, y < (3 : ℕ+).val)
        (h1 : rawMinorMap (n₁ := 3) (n₂ := 6) m1 hm1l hm1b = blpProjPair3 p 4)
        (h2 : rawMinorMap (n₁ := 3) (n₂ := 6) m2 hm2l hm2b = blpProjPair3 4 p)
        (hAr : blpAipSuperBlockSpec.relAr R0 = 6)
        (hGad : blpAipSuperBlockSpec.relGadget R0 =
          ⟨[3], [⟨.aux 0, .prev, m1⟩, ⟨.aux 0, .prev, m2⟩]⟩),
        blpAipSuperBlockSpec.valAt J a (blpAipSuperBlockSpec.relBase J R0 r0.val)
          (by
            have h0 : 0 < blpAipSuperBlockSpec.relStride R0 := blpAipSuperBlockSpec.relStride_pos R0
            simpa using blpAipSuperBlockSpec.rel_lt J R0 r0.isLt (j := 0) h0)
          (n := 6)
          (by
            have h0 : 0 < blpAipSuperBlockSpec.relStride R0 := blpAipSuperBlockSpec.relStride_pos R0
            have h := blpAipSuperBlockSpec.blockArs_getD_rel J R0 r0.isLt (j := 0) h0
            simpa [hAr] using h) ∈
          ((⟨6, {g : BLPAIPElem 6 | g.blp.val p = g.blp.val 4 ∧
            g.aip.val p = g.aip.val 4}⟩ : MinionProp blpAipMinion).quot blpAipSuperDesc).pred := by
      intro R0 r0 p hp m1 m2 hm1l hm2l hm1b hm2b h1 h2 hAr hGad
      have h0 : 0 < blpAipSuperBlockSpec.relStride R0 := blpAipSuperBlockSpec.relStride_pos R0
      have har0 : (blpAipSuperBlockSpec.blockArs J).getD
          (blpAipSuperBlockSpec.relBase J R0 r0.val) 0 = (6 : ℕ+).val := by
        simpa [hAr] using blpAipSuperBlockSpec.blockArs_getD_rel J R0 r0.isLt (j := 0) h0
      have har1 : (blpAipSuperBlockSpec.blockArs J).getD
          (blpAipSuperBlockSpec.relBase J R0 r0.val + 1) 0 = (3 : ℕ+).val := by
        have h1lt : 1 < blpAipSuperBlockSpec.relStride R0 := by
          simp [PatternBlockSpec.relStride_eq, hGad]
        simpa [hGad] using blpAipSuperBlockSpec.blockArs_getD_rel J R0 r0.isLt (j := 1) h1lt
      obtain ⟨x0, hx⟩ := Quotient.exists_rep (blpAipSuperBlockSpec.valAt J a
        (blpAipSuperBlockSpec.relBase J R0 r0.val)
        (by simpa using blpAipSuperBlockSpec.rel_lt J R0 r0.isLt (j := 0) h0) har0)
      let x : BLPAIPElem 6 := x0
      change (quotMk blpAipSuperDesc).toFun x = _ at hx
      have e1 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (blpAipSuperBlockSpec.mem_blockEqs_relGadget J R0 r0
          (e := ((blpAipSuperBlockSpec.relBase J R0 r0.val + 1,
            blpAipSuperBlockSpec.relBase J R0 r0.val), m1))
          (by simp [hGad])) (n₁ := 3) (n₂ := 6) har1 har0
      have e2 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (blpAipSuperBlockSpec.mem_blockEqs_relGadget J R0 r0
          (e := ((blpAipSuperBlockSpec.relBase J R0 r0.val + 1,
            blpAipSuperBlockSpec.relBase J R0 r0.val), m2))
          (by simp [hGad])) (n₁ := 3) (n₂ := 6) har1 har0
      have hsw := e1.symm.trans e2; dsimp only at hsw; erw [h1, h2, ← hx] at hsw
      exact ⟨x, blpAipSuper_quot_eq_of_swap hp hsw, hx⟩
    cases R with
    | O =>
      have h0O : 0 < blpAipSuperBlockSpec.relStride .O := blpAipSuperBlockSpec.relStride_pos .O
      have harO : (blpAipSuperBlockSpec.blockArs J).getD
          (blpAipSuperBlockSpec.relBase J .O r.val) 0 = (5 : ℕ+).val := by
        simpa [blpAipSuperBlockSpec] using
          blpAipSuperBlockSpec.blockArs_getD_rel J .O r.isLt (j := 0) h0O
      obtain ⟨x0, hx⟩ := Quotient.exists_rep (blpAipSuperBlockSpec.valAt J a
        (blpAipSuperBlockSpec.relBase J .O r.val)
        (by simpa using blpAipSuperBlockSpec.rel_lt J .O r.isLt (j := 0) h0O) harO)
      let x : BLPAIPElem 5 := x0
      change (quotMk blpAipSuperDesc).toFun x = _ at hx
      have hEqRef := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (blpAipSuperBlockSpec.mem_blockEqs_relGadget J .O r
          (e := ((0, blpAipSuperBlockSpec.relBase J .O r.val), [0, 1, 1, 1, 1]))
          (List.mem_map.mpr ⟨⟨.ref, .prev, [0, 1, 1, 1, 1]⟩, List.Mem.head _, rfl⟩))
        (n₁ := 2) (n₂ := 5)
        ((blpAipSuperBlockSpec.blockArs_getD_glob J (k := 0)
          (by simp [blpAipSuperBlockSpec])).trans rfl) harO
      have hmRef : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) = projCoord2 0 := by
        funext k; fin_cases k <;> rfl
      have hnd := hRef (blpAipMinion.minor x (projCoord2 0)) (by
        have hm := (quotMk blpAipSuperDesc).map_minor x (projCoord2 0)
        dsimp only at hEqRef
        erw [hm, hx, ← hmRef]; exact hEqRef.symm)
      have hx0 := blpAip_minor_projCoord2_val0 x 0
      change (blpAipMinion.minor x (projCoord2 0)).blp.val 0 < _ ∧ _ at hnd
      rw [hx0.1, hx0.2] at hnd
      have hPair : ∀ (jAux : ℕ) (hjAux : jAux < 3) (m1 m2 : List ℕ)
          (hm1l : m1.length = 5) (hm2l : m2.length = 5)
          (hm1b : ∀ y ∈ m1, y < 3) (hm2b : ∀ y ∈ m2, y < 3)
          (p q : Fin (5 : ℕ+)) (hpq : p ≠ q),
          rawMinorMap (n₁ := 3) (n₂ := 5) m1 hm1l hm1b = blpProjPair3 p q →
          rawMinorMap (n₁ := 3) (n₂ := 5) m2 hm2l hm2b = blpProjPair3 q p →
          ⟨.aux jAux, .prev, m1⟩ ∈ (blpAipSuperBlockSpec.relGadget .O).eqs →
          ⟨.aux jAux, .prev, m2⟩ ∈ (blpAipSuperBlockSpec.relGadget .O).eqs →
          x.blp.val p = x.blp.val q ∧ x.aip.val p = x.aip.val q :=
        fun jAux hjAux m1 m2 _ _ _ _ p q hpq h1 h2 he1 he2 => by
        have harA : (blpAipSuperBlockSpec.blockArs J).getD
            (blpAipSuperBlockSpec.relBase J .O r.val + 1 + jAux) 0 = 3 := by
          have hA := blpAipSuperBlockSpec.blockArs_getD_rel J .O r.isLt (j := 1 + jAux)
            (by change 1 + jAux < 4; omega)
          have hj3 : (5 :: [3, 3, 3]).getD (1 + jAux) 0 = 3 := by
            rcases (show jAux = 0 ∨ jAux = 1 ∨ jAux = 2 by omega) with rfl | rfl | rfl <;> rfl
          simpa [Nat.add_assoc] using hA.trans hj3
        have e1 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
          (blpAipSuperBlockSpec.mem_blockEqs_relGadget J .O r
            (e := ((blpAipSuperBlockSpec.relBase J .O r.val + 1 + jAux,
              blpAipSuperBlockSpec.relBase J .O r.val), m1))
            (List.mem_map.mpr ⟨_, he1, rfl⟩)) (n₁ := 3) (n₂ := 5) harA harO
        have e2 := blpAipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
          (blpAipSuperBlockSpec.mem_blockEqs_relGadget J .O r
            (e := ((blpAipSuperBlockSpec.relBase J .O r.val + 1 + jAux,
              blpAipSuperBlockSpec.relBase J .O r.val), m2))
            (List.mem_map.mpr ⟨_, he2, rfl⟩)) (n₁ := 3) (n₂ := 5) harA harO
        have hsw := e1.symm.trans e2; dsimp only at hsw; erw [h1, h2, ← hx] at hsw
        exact blpAipSuper_quot_eq_of_swap hpq hsw
      have h01 := hPair 0 (by decide) [0, 1, 2, 2, 2] [1, 0, 2, 2, 2] rfl rfl
        (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 1 (by decide)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
        (List.Mem.tail _ (List.Mem.head _)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      have h02 := hPair 1 (by decide) [0, 2, 1, 2, 2] [1, 2, 0, 2, 2] rfl rfl
        (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 2 (by decide)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      have h03 := hPair 2 (by decide) [0, 2, 2, 1, 2] [1, 2, 2, 0, 2] rfl rfl
        (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 3 (by decide)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.head _))))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
      exact ⟨x, ⟨h03.1 ▸ hnd.1, h03.2 ▸ hnd.2, h03.1, h03.2, h01.1.symm.trans h03.1,
        h01.2.symm.trans h03.2, h02.1.symm.trans h03.1, h02.2.symm.trans h03.2⟩, hx⟩
    | E1 | E2 | E3 =>
      exact hRefSwap _ r 3 (by decide) [2, 2, 2, 0, 1, 2] [2, 2, 2, 1, 0, 2] rfl rfl
        (fun y hy => by change y < 3; simp at hy; omega)
        (fun y hy => by change y < 3; simp at hy; omega)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) rfl rfl
    | Ebb1 =>
      exact hRefSwap .Ebb1 r 0 (by decide) [0, 2, 2, 2, 1, 2] [1, 2, 2, 2, 0, 2] rfl rfl
        (fun y hy => by change y < 3; simp at hy; omega)
        (fun y hy => by change y < 3; simp at hy; omega)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) rfl rfl
    | Ebb2 =>
      exact hRefSwap .Ebb2 r 1 (by decide) [2, 0, 2, 2, 1, 2] [2, 1, 2, 2, 0, 2] rfl rfl
        (fun y hy => by change y < 3; simp at hy; omega)
        (fun y hy => by change y < 3; simp at hy; omega)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) rfl rfl
    | Ebb3 =>
      exact hRefSwap .Ebb3 r 2 (by decide) [2, 2, 0, 2, 1, 2] [2, 2, 1, 2, 0, 2] rfl rfl
        (fun y hy => by change y < 3; simp at hy; omega)
        (fun y hy => by change y < 3; simp at hy; omega)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) rfl rfl
  has_compat := blpAipSuperBlockSpec.has_compat_of_proj blpAipSuperInterp
    (fun R => by cases R <;> rfl)
    (fun R i k => by cases R <;> fin_cases i <;> fin_cases k <;> rfl) J

private def blpAipSuperCoord (J : FinRelStruct superGridSig) (v : Fin J.size) : ℕ × (ℕ × ℕ) :=
  (superGridCoordsPoly J).getD v.val (1, (1, 1))

private def blpAipSuperG0 (d : ℕ) (hd : 5 ≤ d) : BLPAIPElem 2 :=
  { blp := blpElem2 (1 / (d : ℚ)) (by positivity)
      (by rw [div_le_one (by exact_mod_cast (show 0 < d by omega))]
          exact_mod_cast (by omega : 1 ≤ d))
    aip := ⟨![1, 0], by
      change ∑ i : Fin 2, (![1, 0] : Fin 2 → ℤ) i = 1
      rw [Fin.sum_univ_two]; decide⟩
    supp := fun i hi => by
      have hd0 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
      have hlt : 1 / (d : ℚ) < 1 := by rw [div_lt_one hd0]; exact_mod_cast (by omega : 1 < d)
      exfalso; fin_cases i
      · exact ne_of_gt (div_pos one_pos hd0) hi
      · change 1 - 1 / (d : ℚ) = 0 at hi; linarith }

private def blpAipSuperG1 (d : ℕ) (hd : 5 ≤ d) : BLPAIPElem 5 :=
  { blp :=
      { val := ![1 / (d : ℚ), 1 / (d : ℚ), 1 / (d : ℚ),
                 (1 - 3 / (d : ℚ)) / 2, (1 - 3 / (d : ℚ)) / 2]
        nonneg := fun i => by
          have hd0 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
          have h3d : 3 / (d : ℚ) < 1 := by rw [div_lt_one hd0]; exact_mod_cast (by omega : 3 < d)
          fin_cases i
          · change 0 ≤ 1 / (d : ℚ); positivity
          · change 0 ≤ 1 / (d : ℚ); positivity
          · change 0 ≤ 1 / (d : ℚ); positivity
          · change 0 ≤ (1 - 3 / (d : ℚ)) / 2; linarith
          · change 0 ≤ (1 - 3 / (d : ℚ)) / 2; linarith
        sum_eq := by
          change ∑ i : Fin 5, ![1 / (d : ℚ), 1 / (d : ℚ), 1 / (d : ℚ),
            (1 - 3 / (d : ℚ)) / 2, (1 - 3 / (d : ℚ)) / 2] i = 1
          rw [Fin.sum_univ_five]; dsimp; ring }
    aip := ⟨![1, 1, 1, -1, -1], by
      change ∑ i : Fin 5, (![1, 1, 1, -1, -1] : Fin 5 → ℤ) i = 1
      rw [Fin.sum_univ_five]; decide⟩
    supp := fun i hi => by
      have hd0 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
      have h3d : 3 / (d : ℚ) < 1 := by rw [div_lt_one hd0]; exact_mod_cast (by omega : 3 < d)
      exfalso; fin_cases i
      · exact ne_of_gt (div_pos one_pos hd0) hi
      · exact ne_of_gt (div_pos one_pos hd0) hi
      · exact ne_of_gt (div_pos one_pos hd0) hi
      · change (1 - 3 / (d : ℚ)) / 2 = 0 at hi; linarith
      · change (1 - 3 / (d : ℚ)) / 2 = 0 at hi; linarith }

private def blpAipSuperGlobVals (d : ℕ) (hd : 5 ≤ d) : List (Σ n : ℕ+, blpAipMinion.Elem n) :=
  let g1 := blpAipSuperG1 d hd
  [ ⟨2, blpAipSuperG0 d hd⟩, ⟨5, g1⟩,
    ⟨3, blpAipMinion.minor g1 (blpProjPair3 0 1)⟩,
    ⟨3, blpAipMinion.minor g1 (blpProjPair3 0 2)⟩,
    ⟨3, blpAipMinion.minor g1 (blpProjPair3 3 4)⟩ ]

private theorem blpAip_eq_minor_of_map {n₁ n₂ : ℕ+} {x : BLPAIPElem n₁} {y : BLPAIPElem n₂}
    {f g : Fin n₂ → Fin n₁} (hfg : f = g) (h : x = blpAipMinion.minor y g) :
    x = blpAipMinion.minor y f := hfg ▸ h

private theorem blpAipSuper_globSat (J : FinRelStruct superGridSig) (d : ℕ) (hd : 5 ≤ d)
    (e : RawMinorEq) (he : e ∈ blpAipSuperBlockSpec.globEqs J.size)
    (hl : e.1.1 < (blpAipSuperGlobVals d hd).length)
    (hr : e.1.2 < (blpAipSuperGlobVals d hd).length) :
    ∃ (hlen : e.2.length = ((blpAipSuperGlobVals d hd)[e.1.2]'hr).1.val)
      (hlt : ∀ y ∈ e.2, y < ((blpAipSuperGlobVals d hd)[e.1.1]'hl).1.val),
      ((blpAipSuperGlobVals d hd)[e.1.1]'hl).2 =
        blpAipMinion.minor ((blpAipSuperGlobVals d hd)[e.1.2]'hr).2 (rawMinorMap e.2 hlen hlt) := by
  simp only [blpAipSuperBlockSpec, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, ?_⟩
    have hmc := blpAip_minor_projCoord2_val0 (blpAipSuperG1 d hd) 0
    exact blpAip_eq_minor_of_map (g := projCoord2 0) (by funext k; fin_cases k <;> rfl)
      (BLPAIPElem.ext (blpElem2_eq_of_val0 hmc.1.symm) (aipElem2_eq_of_val0 hmc.2.symm))
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 0 1) (by funext k; fin_cases k <;> rfl) rfl⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 1 0) (by funext k; fin_cases k <;> rfl)
        (blpAip_minor_projPair3_swap_eq (blpAipSuperG1 d hd) (by decide) rfl rfl)⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 0 2) (by funext k; fin_cases k <;> rfl) rfl⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 2 0) (by funext k; fin_cases k <;> rfl)
        (blpAip_minor_projPair3_swap_eq (blpAipSuperG1 d hd) (by decide) rfl rfl)⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 3 4) (by funext k; fin_cases k <;> rfl) rfl⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 4 3) (by funext k; fin_cases k <;> rfl)
        (blpAip_minor_projPair3_swap_eq (blpAipSuperG1 d hd) (by decide) rfl rfl)⟩

private theorem blpAipSuper_origSat (d : ℕ) (hd : 5 ≤ d) (x y : BLPAIPElem 5)
    (hx : x = mkBlpAipNode d 1 1 1 le_rfl le_rfl le_rfl (by omega))
    (hy : y = mkBlpAipNode d 1 1 1 le_rfl le_rfl le_rfl (by omega))
    (globVals : List (Σ n : ℕ+, blpAipMinion.Elem n)) :
    blpAipSuperBlockSpec.originGadget.Sat ⟨5, x⟩ ⟨5, x⟩ ⟨2, blpAipSuperG0 d hd⟩ globVals
      [ ⟨3, blpAipMinion.minor y (blpProjPair3 0 1)⟩,
        ⟨3, blpAipMinion.minor y (blpProjPair3 0 2)⟩,
        ⟨3, blpAipMinion.minor y (blpProjPair3 0 3)⟩ ] := by
  subst hx; subst hy
  intro e he
  simp only [blpAipSuperBlockSpec, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, ?_⟩
    have hmc := blpAip_minor_projCoord2_val0
      (mkBlpAipNode d 1 1 1 le_rfl le_rfl le_rfl (by omega)) 0
    exact blpAip_eq_minor_of_map (g := projCoord2 0) (by funext k; fin_cases k <;> rfl)
      (BLPAIPElem.ext (blpElem2_eq_of_val0 (by rw [hmc.1]; rfl))
        (aipElem2_eq_of_val0 (by rw [hmc.2]; rfl)))
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 0 1) (by funext k; fin_cases k <;> rfl) rfl⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 1 0) (by funext k; fin_cases k <;> rfl)
        (blpAip_minor_projPair3_swap_eq _ (by decide) rfl rfl)⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 0 2) (by funext k; fin_cases k <;> rfl) rfl⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 2 0) (by funext k; fin_cases k <;> rfl)
        (blpAip_minor_projPair3_swap_eq _ (by decide) rfl rfl)⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 0 3) (by funext k; fin_cases k <;> rfl) rfl⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpAip_eq_minor_of_map (g := blpProjPair3 3 0) (by funext k; fin_cases k <;> rfl)
        (blpAip_minor_projPair3_swap_eq _ (by decide) rfl rfl)⟩

private def blpAipStepDelta (c : ℕ × (ℕ × ℕ)) (t : ℕ) : ℕ :=
  if t = 3 then c.1 else if t = 4 then c.2.1 else if t = 5 then c.2.2 else 1

private theorem blpAipStepDelta_pos (c : ℕ × (ℕ × ℕ)) (t : ℕ)
    (h1 : 1 ≤ c.1) (h2 : 1 ≤ c.2.1) (h3 : 1 ≤ c.2.2) : 1 ≤ blpAipStepDelta c t := by
  unfold blpAipStepDelta; split_ifs <;> omega

private theorem blpAipStepDelta_le (c : ℕ × (ℕ × ℕ)) (t B : ℕ)
    (h1 : c.1 ≤ B) (h2 : c.2.1 ≤ B) (h3 : c.2.2 ≤ B) (hB : 1 ≤ B) :
    blpAipStepDelta c t ≤ B := by
  unfold blpAipStepDelta; split_ifs <;> omega

private def blpAipStepAuxMap (t : ℕ) : Fin (6 : ℕ+) → Fin (3 : ℕ+) :=
  match t with
  | 3 => blpProjPair3 0 4 | 4 => blpProjPair3 1 4 | 5 => blpProjPair3 2 4
  | _ => blpProjPair3 3 4

private theorem blpAipSuper_stepGadget_case (d : ℕ) (c c' : ℕ × (ℕ × ℕ)) (t : ℕ) (ht : t < 6)
    (hStep : c' = superGridClimbStep c t)
    (hc1 : 1 ≤ c.1) (hc2 : 1 ≤ c.2.1) (hc3 : 1 ≤ c.2.2) (hcd : c.1 + c.2.1 + c.2.2 + 1 < d)
    (hc1' : 1 ≤ c'.1) (hc2' : 1 ≤ c'.2.1) (hc3' : 1 ≤ c'.2.2)
    (hcd' : c'.1 + c'.2.1 + c'.2.2 + 1 < d)
    (nextEl : BLPAIPElem 5)
    (hnext : nextEl = mkBlpAipNode d c'.1 c'.2.1 c'.2.2 hc1' hc2' hc3' hcd')
    (he1 : 1 ≤ blpAipStepDelta c t)
    (hed : c.1 + c.2.1 + c.2.2 + 1 + blpAipStepDelta c t < d)
    (refEl : Σ n : ℕ+, blpAipMinion.Elem n) (globVals : List (Σ n : ℕ+, blpAipMinion.Elem n)) :
    let z := mkBlpAipEdge d c.1 c.2.1 c.2.2 (blpAipStepDelta c t) hc1 hc2 hc3 he1 hed
    (blpAipSuperBlockSpec.stepAt t).Sat
      ⟨5, mkBlpAipNode d c.1 c.2.1 c.2.2 hc1 hc2 hc3 hcd⟩
      ⟨5, nextEl⟩
      refEl globVals [⟨6, z⟩, ⟨3, blpAipMinion.minor z (blpAipStepAuxMap t)⟩] := by
  subst hnext; subst hStep; dsimp only
  have hmBase : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 4, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) = bsgMapBase := by
    funext k; fin_cases k <;> rfl
  have hmA0 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 0, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) = bsgMapAdd0 := by
    funext k; fin_cases k <;> rfl
  have hmA1 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 1, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) = bsgMapAdd1 := by
    funext k; fin_cases k <;> rfl
  have hmA2 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 2, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) = bsgMapAdd2 := by
    funext k; fin_cases k <;> rfl
  revert ht hc1' hc2' hc3' hcd' he1 hed
  match t with
  | 0 =>
    intro _ he1 hed hc1' hc2' hc3' hcd' e he
    have hcases : e = ⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩ ∨
        e = ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩ ∨
        e = ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩ ∨
        e = ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩ := by
      revert he; simp [blpAipSuperBlockSpec_stepAt_eq]
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 3 4) (by funext k; fin_cases k <;> rfl) rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 4 3) (by funext k; fin_cases k <;> rfl)
          (blpAip_minor_projPair3_swap_eq _ (by decide) rfl rfl)⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmBase (mkBlpAipEdge_minor_base hc1 hc2 hc3 he1 hed).symm⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmA0 (mkBlpAipEdge_minor_add0 hc1 hc2 hc3 he1 hed).symm⟩
  | 1 =>
    intro _ he1 hed hc1' hc2' hc3' hcd' e he
    have hcases : e = ⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩ ∨
        e = ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩ ∨
        e = ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩ ∨
        e = ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩ := by
      revert he; simp [blpAipSuperBlockSpec_stepAt_eq]
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 3 4) (by funext k; fin_cases k <;> rfl) rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 4 3) (by funext k; fin_cases k <;> rfl)
          (blpAip_minor_projPair3_swap_eq _ (by decide) rfl rfl)⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmBase (mkBlpAipEdge_minor_base hc1 hc2 hc3 he1 hed).symm⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmA1 (mkBlpAipEdge_minor_add1 hc1 hc2 hc3 he1 hed).symm⟩
  | 2 =>
    intro _ he1 hed hc1' hc2' hc3' hcd' e he
    have hcases : e = ⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩ ∨
        e = ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩ ∨
        e = ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩ ∨
        e = ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩ := by
      revert he; simp [blpAipSuperBlockSpec_stepAt_eq]
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 3 4) (by funext k; fin_cases k <;> rfl) rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 4 3) (by funext k; fin_cases k <;> rfl)
          (blpAip_minor_projPair3_swap_eq _ (by decide) rfl rfl)⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmBase (mkBlpAipEdge_minor_base hc1 hc2 hc3 he1 hed).symm⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmA2 (mkBlpAipEdge_minor_add2 hc1 hc2 hc3 he1 hed).symm⟩
  | 3 =>
    intro _ he1 hed hc1' hc2' hc3' hcd' e he
    have hcases : e = ⟨.aux 1, .aux 0, [0, 2, 2, 2, 1, 2]⟩ ∨
        e = ⟨.aux 1, .aux 0, [1, 2, 2, 2, 0, 2]⟩ ∨
        e = ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩ ∨
        e = ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩ := by
      revert he; simp [blpAipSuperBlockSpec_stepAt_eq]
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 0 4) (by funext k; fin_cases k <;> rfl) rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 4 0) (by funext k; fin_cases k <;> rfl)
          (blpAip_minor_projPair3_swap_eq _ (by decide) rfl rfl)⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmBase (mkBlpAipEdge_minor_base hc1 hc2 hc3 he1 hed).symm⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmA0 (Eq.trans
          (by apply blpAip5_eq_of_first4 <;>
                simp [blpAipStepDelta, two_mul])
          (mkBlpAipEdge_minor_add0 hc1 hc2 hc3 he1 hed).symm)⟩
  | 4 =>
    intro _ he1 hed hc1' hc2' hc3' hcd' e he
    have hcases : e = ⟨.aux 1, .aux 0, [2, 0, 2, 2, 1, 2]⟩ ∨
        e = ⟨.aux 1, .aux 0, [2, 1, 2, 2, 0, 2]⟩ ∨
        e = ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩ ∨
        e = ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩ := by
      revert he; simp [blpAipSuperBlockSpec_stepAt_eq]
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 1 4) (by funext k; fin_cases k <;> rfl) rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 4 1) (by funext k; fin_cases k <;> rfl)
          (blpAip_minor_projPair3_swap_eq _ (by decide) rfl rfl)⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmBase (mkBlpAipEdge_minor_base hc1 hc2 hc3 he1 hed).symm⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmA1 (Eq.trans
          (by apply blpAip5_eq_of_first4 <;>
                simp [blpAipStepDelta, two_mul])
          (mkBlpAipEdge_minor_add1 hc1 hc2 hc3 he1 hed).symm)⟩
  | 5 =>
    intro _ he1 hed hc1' hc2' hc3' hcd' e he
    have hcases : e = ⟨.aux 1, .aux 0, [2, 2, 0, 2, 1, 2]⟩ ∨
        e = ⟨.aux 1, .aux 0, [2, 2, 1, 2, 0, 2]⟩ ∨
        e = ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩ ∨
        e = ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩ := by
      revert he; simp [blpAipSuperBlockSpec_stepAt_eq]
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 2 4) (by funext k; fin_cases k <;> rfl) rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpAip_eq_minor_of_map (g := blpProjPair3 4 2) (by funext k; fin_cases k <;> rfl)
          (blpAip_minor_projPair3_swap_eq _ (by decide) rfl rfl)⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmBase (mkBlpAipEdge_minor_base hc1 hc2 hc3 he1 hed).symm⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        blpAip_eq_minor_of_map hmA2 (Eq.trans
          (by apply blpAip5_eq_of_first4 <;>
                simp [blpAipStepDelta, two_mul])
          (mkBlpAipEdge_minor_add2 hc1 hc2 hc3 he1 hed).symm)⟩
  | _ + 6 => intro ht; omega

private def blpAipSuperVertEl (J : FinRelStruct superGridSig) (B d : ℕ) (hd : d = 4 * B + 10)
    (hPos : ∀ v : Fin J.size,
      1 ≤ (blpAipSuperCoord J v).1 ∧ (blpAipSuperCoord J v).1 ≤ B ∧
      1 ≤ (blpAipSuperCoord J v).2.1 ∧ (blpAipSuperCoord J v).2.1 ≤ B ∧
      1 ≤ (blpAipSuperCoord J v).2.2 ∧ (blpAipSuperCoord J v).2.2 ≤ B)
    (v : Fin J.size) : BLPAIPElem 5 :=
  let hp := hPos v
  mkBlpAipNode d (blpAipSuperCoord J v).1 (blpAipSuperCoord J v).2.1
    (blpAipSuperCoord J v).2.2 hp.1 hp.2.2.1 hp.2.2.2.2.1 (by omega)

private def blpAipSuperRelEl (J : FinRelStruct superGridSig) (B d : ℕ) (hd : d = 4 * B + 10)
    (hPos : ∀ v : Fin J.size,
      1 ≤ (blpAipSuperCoord J v).1 ∧ (blpAipSuperCoord J v).1 ≤ B ∧
      1 ≤ (blpAipSuperCoord J v).2.1 ∧ (blpAipSuperCoord J v).2.1 ≤ B ∧
      1 ≤ (blpAipSuperCoord J v).2.2 ∧ (blpAipSuperCoord J v).2.2 ≤ B) :
    (R : SuperGridSym) → Fin (J.rels R).length → BLPAIPElem (blpAipSuperBlockSpec.relAr R)
  | .O, r => blpAipSuperVertEl J B d hd hPos ((J.rels .O)[r.val] 0)
  | .E1, r => let t := (J.rels .E1)[r.val]; let hp := hPos (t 0)
    mkBlpAipEdge d (blpAipSuperCoord J (t 0)).1 (blpAipSuperCoord J (t 0)).2.1
      (blpAipSuperCoord J (t 0)).2.2 1 hp.1 hp.2.2.1 hp.2.2.2.2.1 le_rfl (by omega)
  | .E2, r => let t := (J.rels .E2)[r.val]; let hp := hPos (t 0)
    mkBlpAipEdge d (blpAipSuperCoord J (t 0)).1 (blpAipSuperCoord J (t 0)).2.1
      (blpAipSuperCoord J (t 0)).2.2 1 hp.1 hp.2.2.1 hp.2.2.2.2.1 le_rfl (by omega)
  | .E3, r => let t := (J.rels .E3)[r.val]; let hp := hPos (t 0)
    mkBlpAipEdge d (blpAipSuperCoord J (t 0)).1 (blpAipSuperCoord J (t 0)).2.1
      (blpAipSuperCoord J (t 0)).2.2 1 hp.1 hp.2.2.1 hp.2.2.2.2.1 le_rfl (by omega)
  | .Ebb1, r => let t := (J.rels .Ebb1)[r.val]; let hp := hPos (t 0)
    mkBlpAipEdge d (blpAipSuperCoord J (t 0)).1 (blpAipSuperCoord J (t 0)).2.1
      (blpAipSuperCoord J (t 0)).2.2 (blpAipSuperCoord J (t 0)).1
      hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.1 (by omega)
  | .Ebb2, r => let t := (J.rels .Ebb2)[r.val]; let hp := hPos (t 0)
    mkBlpAipEdge d (blpAipSuperCoord J (t 0)).1 (blpAipSuperCoord J (t 0)).2.1
      (blpAipSuperCoord J (t 0)).2.2 (blpAipSuperCoord J (t 0)).2.1
      hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.1 (by omega)
  | .Ebb3, r => let t := (J.rels .Ebb3)[r.val]; let hp := hPos (t 0)
    mkBlpAipEdge d (blpAipSuperCoord J (t 0)).1 (blpAipSuperCoord J (t 0)).2.1
      (blpAipSuperCoord J (t 0)).2.2 (blpAipSuperCoord J (t 0)).2.2
      hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.1 (by omega)

private def blpAipSuperRelAuxVals (J : FinRelStruct superGridSig) (B d : ℕ) (hd : d = 4 * B + 10)
    (hPos : ∀ v : Fin J.size,
      1 ≤ (blpAipSuperCoord J v).1 ∧ (blpAipSuperCoord J v).1 ≤ B ∧
      1 ≤ (blpAipSuperCoord J v).2.1 ∧ (blpAipSuperCoord J v).2.1 ≤ B ∧
      1 ≤ (blpAipSuperCoord J v).2.2 ∧ (blpAipSuperCoord J v).2.2 ≤ B) :
    (R : SuperGridSym) → Fin (J.rels R).length → List (Σ n : ℕ+, blpAipMinion.Elem n)
  | .O, r =>
    [ ⟨3, blpAipMinion.minor (blpAipSuperRelEl J B d hd hPos .O r) (blpProjPair3 0 1)⟩,
      ⟨3, blpAipMinion.minor (blpAipSuperRelEl J B d hd hPos .O r) (blpProjPair3 0 2)⟩,
      ⟨3, blpAipMinion.minor (blpAipSuperRelEl J B d hd hPos .O r) (blpProjPair3 0 3)⟩ ]
  | .E1, r => [⟨3, blpAipMinion.minor (blpAipSuperRelEl J B d hd hPos .E1 r) (blpProjPair3 3 4)⟩]
  | .E2, r => [⟨3, blpAipMinion.minor (blpAipSuperRelEl J B d hd hPos .E2 r) (blpProjPair3 3 4)⟩]
  | .E3, r => [⟨3, blpAipMinion.minor (blpAipSuperRelEl J B d hd hPos .E3 r) (blpProjPair3 3 4)⟩]
  | .Ebb1, r =>
    [⟨3, blpAipMinion.minor (blpAipSuperRelEl J B d hd hPos .Ebb1 r) (blpProjPair3 0 4)⟩]
  | .Ebb2, r =>
    [⟨3, blpAipMinion.minor (blpAipSuperRelEl J B d hd hPos .Ebb2 r) (blpProjPair3 1 4)⟩]
  | .Ebb3, r =>
    [⟨3, blpAipMinion.minor (blpAipSuperRelEl J B d hd hPos .Ebb3 r) (blpProjPair3 2 4)⟩]

private theorem blpAipSuper_relCompat (J : FinRelStruct superGridSig)
    (F : RelHom J.toRelStruct superGridStruct)
    (hF : ∀ v : Fin J.size,
      (F.toFun v).fst.val = (blpAipSuperCoord J v).1 ∧
      (F.toFun v).snd.val = (blpAipSuperCoord J v).2.1 ∧
      (F.toFun v).thd.val = (blpAipSuperCoord J v).2.2)
    (B d : ℕ) (hd : d = 4 * B + 10)
    (hPos : ∀ v : Fin J.size,
      1 ≤ (blpAipSuperCoord J v).1 ∧ (blpAipSuperCoord J v).1 ≤ B ∧
      1 ≤ (blpAipSuperCoord J v).2.1 ∧ (blpAipSuperCoord J v).2.1 ≤ B ∧
      1 ≤ (blpAipSuperCoord J v).2.2 ∧ (blpAipSuperCoord J v).2.2 ≤ B)
    (R : superGridSig.Sym) (r : Fin (J.rels R).length) (i : Fin (superGridSig.ar R)) :
    blpAipSuperVertEl J B d hd hPos (((J.rels R)[r.val]'r.isLt) i) =
      blpAipMinion.minor (blpAipSuperRelEl J B d hd hPos R r)
        (rawMinorMap (blpAipSuperBlockSpec.projMap R i) (blpAipSuperBlockSpec.projMap_len R i)
          (blpAipSuperBlockSpec.projMap_lt R i)) := by
  have hmBase : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 4, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) = bsgMapBase := by
    funext k; fin_cases k <;> rfl
  have hmA0 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 0, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) = bsgMapAdd0 := by
    funext k; fin_cases k <;> rfl
  have hmA1 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 1, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) = bsgMapAdd1 := by
    funext k; fin_cases k <;> rfl
  have hmA2 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 2, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) = bsgMapAdd2 := by
    funext k; fin_cases k <;> rfl
  have hFrel := F.map_rel R (J.rels R)[r.val] (List.getElem_mem r.isLt)
  cases R with
  | O =>
    fin_cases i
    have hm : rawMinorMap (n₁ := 5) (n₂ := 5) [0, 1, 2, 3, 4] rfl
        (fun y hy => by change y < 5; simp at hy; omega) = id := by
      funext k; fin_cases k <;> rfl
    exact blpAip_eq_minor_of_map hm (blpAipMinion.minor_id _).symm
  | E1 =>
    let t := (J.rels .E1)[r.val]; have hp := hPos (t 0)
    have hE : F.toFun (t 1) = ⟨(F.toFun (t 0)).fst + 1, (F.toFun (t 0)).snd, (F.toFun (t 0)).thd⟩ :=
      hFrel
    have hc0 := hF (t 0); have hc1 := hF (t 1)
    have h1 : (blpAipSuperCoord J (t 1)).1 = (blpAipSuperCoord J (t 0)).1 + 1 := by
      rw [← hc1.1, ← hc0.1, hE]; rfl
    have h2 : (blpAipSuperCoord J (t 1)).2.1 = (blpAipSuperCoord J (t 0)).2.1 := by
      rw [← hc1.2.1, ← hc0.2.1, hE]
    have h3 : (blpAipSuperCoord J (t 1)).2.2 = (blpAipSuperCoord J (t 0)).2.2 := by
      rw [← hc1.2.2, ← hc0.2.2, hE]
    fin_cases i
    · exact blpAip_eq_minor_of_map hmBase
        (mkBlpAipEdge_minor_base hp.1 hp.2.2.1 hp.2.2.2.2.1 le_rfl (by omega)).symm
    · refine blpAip_eq_minor_of_map hmA0 (Eq.trans ?_
        (mkBlpAipEdge_minor_add0 hp.1 hp.2.2.1 hp.2.2.2.2.1 le_rfl (by omega)).symm)
      change blpAipSuperVertEl J B d hd hPos (t 1) = _
      apply blpAip5_eq_of_first4 <;> simp [blpAipSuperVertEl, h1, h2, h3]
  | E2 =>
    let t := (J.rels .E2)[r.val]; have hp := hPos (t 0)
    have hE : F.toFun (t 1) = ⟨(F.toFun (t 0)).fst, (F.toFun (t 0)).snd + 1, (F.toFun (t 0)).thd⟩ :=
      hFrel
    have hc0 := hF (t 0); have hc1 := hF (t 1)
    have h1 : (blpAipSuperCoord J (t 1)).1 = (blpAipSuperCoord J (t 0)).1 := by
      rw [← hc1.1, ← hc0.1, hE]
    have h2 : (blpAipSuperCoord J (t 1)).2.1 = (blpAipSuperCoord J (t 0)).2.1 + 1 := by
      rw [← hc1.2.1, ← hc0.2.1, hE]; rfl
    have h3 : (blpAipSuperCoord J (t 1)).2.2 = (blpAipSuperCoord J (t 0)).2.2 := by
      rw [← hc1.2.2, ← hc0.2.2, hE]
    fin_cases i
    · exact blpAip_eq_minor_of_map hmBase
        (mkBlpAipEdge_minor_base hp.1 hp.2.2.1 hp.2.2.2.2.1 le_rfl (by omega)).symm
    · refine blpAip_eq_minor_of_map hmA1 (Eq.trans ?_
        (mkBlpAipEdge_minor_add1 hp.1 hp.2.2.1 hp.2.2.2.2.1 le_rfl (by omega)).symm)
      change blpAipSuperVertEl J B d hd hPos (t 1) = _
      apply blpAip5_eq_of_first4 <;> simp [blpAipSuperVertEl, h1, h2, h3]
  | E3 =>
    let t := (J.rels .E3)[r.val]; have hp := hPos (t 0)
    have hE : F.toFun (t 1) = ⟨(F.toFun (t 0)).fst, (F.toFun (t 0)).snd, (F.toFun (t 0)).thd + 1⟩ :=
      hFrel
    have hc0 := hF (t 0); have hc1 := hF (t 1)
    have h1 : (blpAipSuperCoord J (t 1)).1 = (blpAipSuperCoord J (t 0)).1 := by
      rw [← hc1.1, ← hc0.1, hE]
    have h2 : (blpAipSuperCoord J (t 1)).2.1 = (blpAipSuperCoord J (t 0)).2.1 := by
      rw [← hc1.2.1, ← hc0.2.1, hE]
    have h3 : (blpAipSuperCoord J (t 1)).2.2 = (blpAipSuperCoord J (t 0)).2.2 + 1 := by
      rw [← hc1.2.2, ← hc0.2.2, hE]; rfl
    fin_cases i
    · exact blpAip_eq_minor_of_map hmBase
        (mkBlpAipEdge_minor_base hp.1 hp.2.2.1 hp.2.2.2.2.1 le_rfl (by omega)).symm
    · refine blpAip_eq_minor_of_map hmA2 (Eq.trans ?_
        (mkBlpAipEdge_minor_add2 hp.1 hp.2.2.1 hp.2.2.2.2.1 le_rfl (by omega)).symm)
      change blpAipSuperVertEl J B d hd hPos (t 1) = _
      apply blpAip5_eq_of_first4 <;> simp [blpAipSuperVertEl, h1, h2, h3]
  | Ebb1 =>
    let t := (J.rels .Ebb1)[r.val]; have hp := hPos (t 0)
    have hE : F.toFun (t 1) =
        ⟨2 * (F.toFun (t 0)).fst, (F.toFun (t 0)).snd, (F.toFun (t 0)).thd⟩ := hFrel
    have hc0 := hF (t 0); have hc1 := hF (t 1)
    have h1 : (blpAipSuperCoord J (t 1)).1 =
        (blpAipSuperCoord J (t 0)).1 + (blpAipSuperCoord J (t 0)).1 := by
      rw [← hc1.1, ← hc0.1, hE]; simp only [PNat.mul_coe, PNat.val_ofNat]; omega
    have h2 : (blpAipSuperCoord J (t 1)).2.1 = (blpAipSuperCoord J (t 0)).2.1 := by
      rw [← hc1.2.1, ← hc0.2.1, hE]
    have h3 : (blpAipSuperCoord J (t 1)).2.2 = (blpAipSuperCoord J (t 0)).2.2 := by
      rw [← hc1.2.2, ← hc0.2.2, hE]
    fin_cases i
    · exact blpAip_eq_minor_of_map hmBase
        (mkBlpAipEdge_minor_base hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.1 (by omega)).symm
    · refine blpAip_eq_minor_of_map hmA0 (Eq.trans ?_
        (mkBlpAipEdge_minor_add0 hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.1 (by omega)).symm)
      change blpAipSuperVertEl J B d hd hPos (t 1) = _
      apply blpAip5_eq_of_first4 <;> simp [blpAipSuperVertEl, h1, h2, h3]
  | Ebb2 =>
    let t := (J.rels .Ebb2)[r.val]; have hp := hPos (t 0)
    have hE : F.toFun (t 1) =
        ⟨(F.toFun (t 0)).fst, 2 * (F.toFun (t 0)).snd, (F.toFun (t 0)).thd⟩ := hFrel
    have hc0 := hF (t 0); have hc1 := hF (t 1)
    have h1 : (blpAipSuperCoord J (t 1)).1 = (blpAipSuperCoord J (t 0)).1 := by
      rw [← hc1.1, ← hc0.1, hE]
    have h2 : (blpAipSuperCoord J (t 1)).2.1 =
        (blpAipSuperCoord J (t 0)).2.1 + (blpAipSuperCoord J (t 0)).2.1 := by
      rw [← hc1.2.1, ← hc0.2.1, hE]; simp only [PNat.mul_coe, PNat.val_ofNat]; omega
    have h3 : (blpAipSuperCoord J (t 1)).2.2 = (blpAipSuperCoord J (t 0)).2.2 := by
      rw [← hc1.2.2, ← hc0.2.2, hE]
    fin_cases i
    · exact blpAip_eq_minor_of_map hmBase
        (mkBlpAipEdge_minor_base hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.1 (by omega)).symm
    · refine blpAip_eq_minor_of_map hmA1 (Eq.trans ?_
        (mkBlpAipEdge_minor_add1 hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.1 (by omega)).symm)
      change blpAipSuperVertEl J B d hd hPos (t 1) = _
      apply blpAip5_eq_of_first4 <;> simp [blpAipSuperVertEl, h1, h2, h3]
  | Ebb3 =>
    let t := (J.rels .Ebb3)[r.val]; have hp := hPos (t 0)
    have hE : F.toFun (t 1) =
        ⟨(F.toFun (t 0)).fst, (F.toFun (t 0)).snd, 2 * (F.toFun (t 0)).thd⟩ := hFrel
    have hc0 := hF (t 0); have hc1 := hF (t 1)
    have h1 : (blpAipSuperCoord J (t 1)).1 = (blpAipSuperCoord J (t 0)).1 := by
      rw [← hc1.1, ← hc0.1, hE]
    have h2 : (blpAipSuperCoord J (t 1)).2.1 = (blpAipSuperCoord J (t 0)).2.1 := by
      rw [← hc1.2.1, ← hc0.2.1, hE]
    have h3 : (blpAipSuperCoord J (t 1)).2.2 =
        (blpAipSuperCoord J (t 0)).2.2 + (blpAipSuperCoord J (t 0)).2.2 := by
      rw [← hc1.2.2, ← hc0.2.2, hE]; simp only [PNat.mul_coe, PNat.val_ofNat]; omega
    fin_cases i
    · exact blpAip_eq_minor_of_map hmBase
        (mkBlpAipEdge_minor_base hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.1 (by omega)).symm
    · refine blpAip_eq_minor_of_map hmA2 (Eq.trans ?_
        (mkBlpAipEdge_minor_add2 hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.1 (by omega)).symm)
      change blpAipSuperVertEl J B d hd hPos (t 1) = _
      apply blpAip5_eq_of_first4 <;> simp [blpAipSuperVertEl, h1, h2, h3]

private theorem blpAipSuper_relGadget_pair (z : BLPAIPElem 6) (p : Fin (6 : ℕ+)) (hp : p ≠ 4)
    (m1 m2 : List ℕ) (hm1l : m1.length = 6) (hm2l : m2.length = 6)
    (hm1b : ∀ y ∈ m1, y < 3) (hm2b : ∀ y ∈ m2, y < 3)
    (h1 : rawMinorMap (n₁ := 3) (n₂ := 6) m1 hm1l hm1b = blpProjPair3 p 4)
    (h2 : rawMinorMap (n₁ := 3) (n₂ := 6) m2 hm2l hm2b = blpProjPair3 4 p)
    (hB : z.blp.val p = z.blp.val 4) (hA : z.aip.val p = z.aip.val 4)
    (refEl : Σ n : ℕ+, blpAipMinion.Elem n) (globVals : List (Σ n : ℕ+, blpAipMinion.Elem n)) :
    (⟨[3], [⟨.aux 0, .prev, m1⟩, ⟨.aux 0, .prev, m2⟩]⟩ : StepGadget).Sat
      ⟨6, z⟩ ⟨6, z⟩ refEl globVals [⟨3, blpAipMinion.minor z (blpProjPair3 p 4)⟩] := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hm1l, hm1b, blpAip_eq_minor_of_map h1 rfl⟩
  · exact ⟨hm2l, hm2b, blpAip_eq_minor_of_map h2 (blpAip_minor_projPair3_swap_eq z hp hB hA)⟩

private theorem blpAipSuper_relGadget (J : FinRelStruct superGridSig)
    (F : RelHom J.toRelStruct superGridStruct)
    (hF : ∀ v : Fin J.size,
      (F.toFun v).fst.val = (blpAipSuperCoord J v).1 ∧
      (F.toFun v).snd.val = (blpAipSuperCoord J v).2.1 ∧
      (F.toFun v).thd.val = (blpAipSuperCoord J v).2.2)
    (B d : ℕ) (hd : d = 4 * B + 10) (hd5 : 5 ≤ d)
    (hPos : ∀ v : Fin J.size,
      1 ≤ (blpAipSuperCoord J v).1 ∧ (blpAipSuperCoord J v).1 ≤ B ∧
      1 ≤ (blpAipSuperCoord J v).2.1 ∧ (blpAipSuperCoord J v).2.1 ≤ B ∧
      1 ≤ (blpAipSuperCoord J v).2.2 ∧ (blpAipSuperCoord J v).2.2 ≤ B)
    (globVals : List (Σ n : ℕ+, blpAipMinion.Elem n))
    (R : superGridSig.Sym) (r : Fin (J.rels R).length) :
    (blpAipSuperBlockSpec.relGadget R).Sat
      ⟨blpAipSuperBlockSpec.relAr R, blpAipSuperRelEl J B d hd hPos R r⟩
      ⟨blpAipSuperBlockSpec.relAr R, blpAipSuperRelEl J B d hd hPos R r⟩
      ⟨2, blpAipSuperG0 d hd5⟩ globVals (blpAipSuperRelAuxVals J B d hd hPos R r) := by
  cases R with
  | O =>
    have hO : F.toFun ((J.rels .O)[r.val] 0) = ⟨1, 1, 1⟩ :=
      F.map_rel .O (J.rels .O)[r.val] (List.getElem_mem r.isLt)
    have hc := hF ((J.rels .O)[r.val] 0)
    have h1 : (blpAipSuperCoord J ((J.rels .O)[r.val] 0)).1 = 1 := by rw [← hc.1, hO]; rfl
    have h2 : (blpAipSuperCoord J ((J.rels .O)[r.val] 0)).2.1 = 1 := by rw [← hc.2.1, hO]; rfl
    have h3 : (blpAipSuperCoord J ((J.rels .O)[r.val] 0)).2.2 = 1 := by rw [← hc.2.2, hO]; rfl
    have hOeq : blpAipSuperRelEl J B d hd hPos .O r =
        mkBlpAipNode d 1 1 1 le_rfl le_rfl le_rfl (by omega) := by
      have hmk : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ ha₁ hb₁ hc₁ hs₁ ha₂ hb₂ hc₂ hs₂},
          a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
          mkBlpAipNode d a₁ b₁ c₁ ha₁ hb₁ hc₁ hs₁ = mkBlpAipNode d a₂ b₂ c₂ ha₂ hb₂ hc₂ hs₂ := by
        rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
      dsimp only [blpAipSuperRelEl, blpAipSuperVertEl]
      exact hmk h1 h2 h3
    exact blpAipSuper_origSat d hd5 _ _ hOeq hOeq _
  | E1 =>
    exact blpAipSuper_relGadget_pair _ 3 (by decide) [2, 2, 2, 0, 1, 2] [2, 2, 2, 1, 0, 2] rfl rfl
      (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega)
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) rfl rfl _ _
  | E2 =>
    exact blpAipSuper_relGadget_pair _ 3 (by decide) [2, 2, 2, 0, 1, 2] [2, 2, 2, 1, 0, 2] rfl rfl
      (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega)
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) rfl rfl _ _
  | E3 =>
    exact blpAipSuper_relGadget_pair _ 3 (by decide) [2, 2, 2, 0, 1, 2] [2, 2, 2, 1, 0, 2] rfl rfl
      (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega)
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) rfl rfl _ _
  | Ebb1 =>
    exact blpAipSuper_relGadget_pair _ 0 (by decide) [0, 2, 2, 2, 1, 2] [1, 2, 2, 2, 0, 2] rfl rfl
      (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega)
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) rfl rfl _ _
  | Ebb2 =>
    exact blpAipSuper_relGadget_pair _ 1 (by decide) [2, 0, 2, 2, 1, 2] [2, 1, 2, 2, 0, 2] rfl rfl
      (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega)
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) rfl rfl _ _
  | Ebb3 =>
    exact blpAipSuper_relGadget_pair _ 2 (by decide) [2, 2, 0, 2, 1, 2] [2, 2, 1, 2, 0, 2] rfl rfl
      (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega)
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) rfl rfl _ _

/-- The 6-ary polynomial-time pattern for `blpAipSuperInterp` over `K_5^6`
(`main.tex:2428-2471`). -/
def blpAipSuperPattern : Pattern superGridSig blpAipMinion blpAipSuperInterp blpAipSuperDesc 6 where
  stable := blpAipSuperInterp_isDescStable
  inst := blpAipSuperPatternInst
  cond_poly := blpAipSuperBlockSpec.computableInPolyTime_blockCond
  varV_poly := blpAipSuperBlockSpec.computableInPolyTime_blockVarV
  sat_of_hasHom J hHom := by
    have hSG : HasHom J.toRelStruct superGridStruct := ⟨blpAipSuperGlobalProj.comp hHom.some⟩
    obtain ⟨hCLen, hCBnd, ⟨F, hF⟩⟩ := superGridCoordsPoly_spec J hSG
    set B : ℕ := 6 * (J.size + 1) * 2 ^ (3 * J.size + 2)
    set d : ℕ := 4 * B + 10
    have hd5 : 5 ≤ d := by omega
    have hPos : ∀ v : Fin J.size,
        1 ≤ (blpAipSuperCoord J v).1 ∧ (blpAipSuperCoord J v).1 ≤ B ∧
        1 ≤ (blpAipSuperCoord J v).2.1 ∧ (blpAipSuperCoord J v).2.1 ≤ B ∧
        1 ≤ (blpAipSuperCoord J v).2.2 ∧ (blpAipSuperCoord J v).2.2 ≤ B :=
      fun v => hCBnd v.val v.isLt
    have hStepEq (v : Fin J.size) :
        (blpAipSuperBlockSpec.steps J).getD v.val [] =
          superGridClimbTags (blpAipSuperCoord J v) := by
      dsimp [blpAipSuperBlockSpec, blpAipSuperCoord]
      rw [List.getD_eq_getElem _ _ (by simp [hCLen, v.isLt]), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]
    have hNodeBnd : ∀ (v : Fin J.size) (s : ℕ),
        s ≤ ((blpAipSuperBlockSpec.steps J).getD v.val []).length →
        let c := superGridClimbNode (blpAipSuperCoord J v) s
        1 ≤ c.1 ∧ c.1 ≤ B ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ B ∧ 1 ≤ c.2.2 ∧ c.2.2 ≤ B := by
      intro v s hs
      have hp := hPos v
      have hb := superGridClimbNode_bounds hp.1 hp.2.2.1 hp.2.2.2.2.1 (s := s)
        (by rw [← hStepEq v]; exact hs)
      exact ⟨hb.1, le_trans hb.2.1 hp.2.1, hb.2.2.1, le_trans hb.2.2.2.1 hp.2.2.2.1,
        hb.2.2.2.2.1, le_trans hb.2.2.2.2.2 hp.2.2.2.2.2⟩
    let nodeEl : ∀ (v : Fin J.size) (s : ℕ),
        s ≤ ((blpAipSuperBlockSpec.steps J).getD v.val []).length → BLPAIPElem 5 := fun v s hs =>
      let c := superGridClimbNode (blpAipSuperCoord J v) s
      let hb := hNodeBnd v s hs
      mkBlpAipNode d c.1 c.2.1 c.2.2 hb.1 hb.2.2.1 hb.2.2.2.2.1
        (by dsimp only [c] at hb ⊢; omega)
    let stepAuxVals : ∀ (v : Fin J.size)
        (s : Fin ((blpAipSuperBlockSpec.steps J).getD v.val []).length),
        List (Σ n : ℕ+, blpAipMinion.Elem n) := fun v s =>
      let c := superGridClimbNode (blpAipSuperCoord J v) s.val
      let hb := hNodeBnd v s.val (le_of_lt s.isLt)
      let t := ((blpAipSuperBlockSpec.steps J).getD v.val []).getD s.val 0
      let e := blpAipStepDelta c t
      let he1 : 1 ≤ e := blpAipStepDelta_pos c t hb.1 hb.2.2.1 hb.2.2.2.2.1
      let hed : c.1 + c.2.1 + c.2.2 + 1 + e < d := by
        dsimp only [c] at hb ⊢
        have hle := blpAipStepDelta_le c t B hb.2.1 hb.2.2.2.1 hb.2.2.2.2.2 (by omega)
        dsimp only [e]; omega
      let z := mkBlpAipEdge d c.1 c.2.1 c.2.2 e hb.1 hb.2.2.1 hb.2.2.2.2.1 he1 hed
      [⟨6, z⟩, ⟨3, blpAipMinion.minor z (blpAipStepAuxMap t)⟩]
    refine ⟨blpAipSuperBlockSpec.blockAssign_of_sections (M := blpAipMinion) J
      (blpAipSuperGlobVals d hd5) rfl (blpAipSuperVertEl J B d rfl hPos)
      (blpAipSuperRelEl J B d rfl hPos) (blpAipSuperRelAuxVals J B d rfl hPos)
      (fun R _ => by cases R <;> rfl)
      (fun v =>
        [ ⟨3, blpAipMinion.minor (nodeEl v 0 (Nat.zero_le _)) (blpProjPair3 0 1)⟩,
          ⟨3, blpAipMinion.minor (nodeEl v 0 (Nat.zero_le _)) (blpProjPair3 0 2)⟩,
          ⟨3, blpAipMinion.minor (nodeEl v 0 (Nat.zero_le _)) (blpProjPair3 0 3)⟩ ])
      (fun _ => rfl)
      (fun v s => nodeEl v s.val (le_of_lt s.isLt)) stepAuxVals
      (fun v s => by
        let t' := ((blpAipSuperBlockSpec.steps J).getD v.val []).getD s.val 0
        change [6, 3] = (blpAipSuperBlockSpec.stepAt t').auxArs
        generalize t' = u
        match u with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl)
      (fun e he => blpAipSuper_globSat J d hd5 e he _ _)
      (blpAipSuper_relCompat J F hF B d rfl hPos)
      (blpAipSuper_relGadget J F hF B d rfl hd5 hPos _) ?_ ?_⟩
    · intro v; dsimp only
      have h0 : superGridClimbNode (blpAipSuperCoord J v) 0 = (1, (1, 1)) :=
        superGridClimbNode_zero _
      have hn0 : (if h0' : 0 < ((blpAipSuperBlockSpec.steps J).getD v.val []).length then
          nodeEl v 0 (le_of_lt h0') else blpAipSuperVertEl J B d rfl hPos v) =
          nodeEl v 0 (Nat.zero_le _) := by
        by_cases h0' : 0 < ((blpAipSuperBlockSpec.steps J).getD v.val []).length
        · rw [dite_eq_left h0']
        · rw [dite_eq_right h0']
          have hL0 : (superGridClimbTags (blpAipSuperCoord J v)).length = 0 := by
            rw [← hStepEq v]; omega
          have hEnd := superGridClimbNode_end (hPos v).1 (hPos v).2.2.1 (hPos v).2.2.2.2.1
          rw [hL0, h0] at hEnd
          apply blpAip5_eq_of_first4 <;>
            simp [blpAipSuperVertEl, nodeEl, ← hEnd, superGridClimbNode_zero]
      have hnode0 : nodeEl v 0 (Nat.zero_le _) =
          mkBlpAipNode d 1 1 1 le_rfl le_rfl le_rfl (by omega) := by
        apply blpAip5_eq_of_first4 <;> simp [nodeEl, h0]
      exact blpAipSuper_origSat d hd5 _ _ (hn0.trans hnode0) hnode0 _
    · intro v s; dsimp only
      have hsLt : s.val < (superGridClimbTags (blpAipSuperCoord J v)).length := by
        rw [← hStepEq v]; exact s.isLt
      have htEq : (superGridClimbTags (blpAipSuperCoord J v)).getD s.val 0 =
          ((blpAipSuperBlockSpec.steps J).getD v.val []).getD s.val 0 :=
        congrArg (fun l => l.getD s.val 0) (hStepEq v).symm
      have hTagLt : ((blpAipSuperBlockSpec.steps J).getD v.val []).getD s.val 0 < 6 := by
        rw [← htEq]; exact superGridClimbTags_lt (blpAipSuperCoord J v) hsLt
      have hSucc : superGridClimbNode (blpAipSuperCoord J v) (s.val + 1) =
          superGridClimbStep (superGridClimbNode (blpAipSuperCoord J v) s.val)
            (((blpAipSuperBlockSpec.steps J).getD v.val []).getD s.val 0) := by
        rw [← htEq]; exact superGridClimbNode_succ (blpAipSuperCoord J v) hsLt
      have hnextEq : (if h : s.val + 1 < ((blpAipSuperBlockSpec.steps J).getD v.val []).length then
          nodeEl v (s.val + 1) (le_of_lt h) else blpAipSuperVertEl J B d rfl hPos v) =
          nodeEl v (s.val + 1) (Nat.succ_le_of_lt s.isLt) := by
        by_cases hlt : s.val + 1 < ((blpAipSuperBlockSpec.steps J).getD v.val []).length
        · rw [dite_eq_left hlt]
        · rw [dite_eq_right hlt]
          have heqL : s.val + 1 = (superGridClimbTags (blpAipSuperCoord J v)).length := by
            rw [← hStepEq v]; omega
          have hEnd := superGridClimbNode_end (hPos v).1 (hPos v).2.2.1 (hPos v).2.2.2.2.1
          apply blpAip5_eq_of_first4 <;>
            simp [blpAipSuperVertEl, nodeEl, heqL, hEnd]
      exact blpAipSuper_stepGadget_case d
        (superGridClimbNode (blpAipSuperCoord J v) s.val)
        (superGridClimbNode (blpAipSuperCoord J v) (s.val + 1)) _ hTagLt hSucc
        _ _ _ _ _ _ _ _ _ hnextEq _ _ _ _

/-- **Theorem `th:BLP+AIP_main`** (`main.tex:492-497, 2420-2471`):
1. The family of rounding problems `sPCSP_{BLP+AIP}(K_5^6, B)` over templates in `S^{BLP+AIP}_5`
   is `TFNP`-hard; and
2. The family `S^{BLP+AIP}_5` (`RelaxTemplateSet .blpAip 5`) is undecidable. -/
theorem th_BLP_AIP_main :
    TFNPHardFamily
      (ι := { B : FinRelStruct (completeSig 5 6) //
        HasMinionHom blpAipMinion (polMinion (completeStruct 5 6).toRelStruct B.toRelStruct) })
      (fun _ => FinRelStruct (completeSig 5 6))
      (fun _ => encFinRelStruct (completeSig 5 6))
      (fun B => sPCSPRelax .blpAip (completeStruct 5 6) B.val) ∧
    ¬ ComputablePred (RelaxTemplateSet .blpAip 5) := by
  refine ⟨?_, ?_⟩
  · intro R hR
    obtain ⟨⟨T, hGT⟩, hredG⟩ := tfnpHard_sPCSP_superGrid R hR
    obtain ⟨B, hMPol, hredB⟩ := polyRed_sPCSP_freeStruct_of_pattern blpAipSuperDesc_isFinite
      blpAipSuperPattern (by decide : (5 : ℕ+) ≤ 6) blpAipSuperInterp_finitelyEquivalent
      blpAipSuperDesc_ar_le_five (by decide) T hGT
    refine ⟨⟨B, hMPol⟩, ?_⟩
    dsimp only
    rw [sPCSPRelax_eq_sPCSP_freeStruct .blpAip]
    exact hredG.trans hredB
  · exact undecidable_relaxTemplateSet_of_complete (r := 5) (h := 6) blpAipMinion_elem1_nonempty
      (undecidable_minionHom_of_interpretation blpAipSuperDesc_isFinite
        not_computablePred_homSet_superGrid blpAipSuperInterp_isInternal
        blpAipSuperInterp_finitelyEquivalent (by decide)
        blpAipSuperDesc_ar_le_five (by decide))

end BLPAIPSuperGridPattern

end Papers.arxiv_2504_04639
