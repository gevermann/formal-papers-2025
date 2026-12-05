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

public import Papers.arxiv_2504_04639.AIPSuperGridBase
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 6.2.1: AIP Super-Grid Pattern and `TFNP`-Hardness (`th:AIP_main` (1))

This module completes Section 6.2.1 of Larrauri (`arXiv:2504.04639`, `main.tex:1498-1540`):

- `aipSuperPatternInst`, `aipSuperPattern`: 5-ary polynomial-time pattern for `aipSuperInterp`
  over `M_AIP` using the binary climb `superGridClimbTags`.
- `tfnpHard_sPCSP_aip` (**Theorem `th:AIP_main` (1)**, `main.tex:471-472, 1498-1537`):
  `TFNP`-hardness of `sPCSP_AIP(K_4^5, B)` over finite templates solved by `AIP`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section AIPSuperGrid

private theorem aipSuperBlock_glob0_val0 (J : FinRelStruct superGridSig)
    (a : MinorAssignment (aipSuperBlockSpec.blockCond J) (quotMinion aipSuperDesc))
    (r : AIPElem 2)
    (hr : (quotMk aipSuperDesc).toFun r =
      aipSuperBlockSpec.valAt J a 0
        (aipSuperBlockSpec.glob_lt J (by simp [aipSuperBlockSpec])) rfl) :
    r.val 0 = 1 := by
  have hEq := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
    (aipSuperBlockSpec.mem_blockEqs_glob J List.mem_cons_self) (n₁ := 2) (n₂ := 2) rfl rfl
  have hmap : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega) =
      (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
  dsimp only at hEq; rw [hmap] at hEq
  exact aipSuper_quot_D1_of_fix hEq r hr

/-- Extract `PatternInstance` for the AIP super-grid pattern on any finite `Σ_{Γ^+}`-structure. -/
@[expose] def aipSuperPatternInst (J : FinRelStruct superGridSig) :
    PatternInstance aipSuperInterp aipSuperDesc 5 J where
  cond := aipSuperBlockSpec.blockCond J
  varV := aipSuperBlockSpec.blockVarV J
  varV_ar := aipSuperBlockSpec.blockVarV_ar J
  varR := aipSuperBlockSpec.blockVarR J
  varR_ar R r := (aipSuperBlockSpec.blockVarR_ar J R r).trans (by cases R <;> rfl)
  refV a v := by
    suffices h : aipSuperBlockSpec.valAt J a ((aipSuperBlockSpec.globArs J.size).length + v.val)
        (aipSuperBlockSpec.vert_lt J v.isLt) (aipSuperBlockSpec.blockArs_getD_vert J v.isLt) ∈
        (aipSuperInterp.dom.quot aipSuperDesc).pred by exact h
    have hD1 := aipSuperBlock_glob0_val0 J a
    let L := ((aipSuperBlockSpec.steps J).getD v.val []).length
    have hstepU : ∀ s (hs : s ≤ L),
        aipSuperBlockSpec.valAt J a (aipSuperBlockSpec.nodeIdx J v.val s)
          (aipSuperBlockSpec.nodeIdx_lt J v.isLt hs)
          (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs) ∈
          (aipSuperInterp.dom.quot aipSuperDesc).pred := by
      intro s
      induction s with
      | zero =>
        intro hs0
        set x0 := aipSuperBlockSpec.valAt J a (aipSuperBlockSpec.nodeIdx J v.val 0)
          (aipSuperBlockSpec.nodeIdx_lt J v.isLt hs0)
          (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
        obtain ⟨r, hr⟩ := Quotient.exists_rep x0
        change (quotMk aipSuperDesc).toFun r = x0 at hr
        have hEq0 := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
          (e := ((0, aipSuperBlockSpec.nodeIdx J v.val 0), [0, 1, 1, 1]))
          (aipSuperBlockSpec.mem_blockEqs_origin J v (by simp)) (n₁ := 2) (n₂ := 4)
          rfl (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
        have hEq1 := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
          (e := ((0, aipSuperBlockSpec.nodeIdx J v.val 0), [1, 0, 1, 1]))
          (aipSuperBlockSpec.mem_blockEqs_origin J v (by simp)) (n₁ := 2) (n₂ := 4)
          rfl (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
        have hEq2 := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
          (e := ((0, aipSuperBlockSpec.nodeIdx J v.val 0), [1, 1, 0, 1]))
          (aipSuperBlockSpec.mem_blockEqs_origin J v (by simp)) (n₁ := 2) (n₂ := 4)
          rfl (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
        have hm0 : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] (by decide)
            (fun y hy => by change y < 2; simp at hy; omega) =
            projCoord2 0 := by funext k; fin_cases k <;> rfl
        have hm1 : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 1, 1] (by decide)
            (fun y hy => by change y < 2; simp at hy; omega) =
            projCoord2 1 := by funext k; fin_cases k <;> rfl
        have hm2 : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 1, 0, 1] (by decide)
            (fun y hy => by change y < 2; simp at hy; omega) =
            projCoord2 2 := by funext k; fin_cases k <;> rfl
        have hr0 : r.val 0 = 1 := by
          have h := hD1 (aipMinion.minor r (projCoord2 (n := 4) 0)) (by
            change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun r)
              (projCoord2 (n := 4) 0) = _
            rw [hr, ← hm0]; exact hEq0.symm)
          exact (aip_minor_projCoord2_val0 r 0).symm.trans h
        have hr1 : r.val 1 = 1 := by
          have h := hD1 (aipMinion.minor r (projCoord2 (n := 4) 1)) (by
            change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun r)
              (projCoord2 (n := 4) 1) = _
            rw [hr, ← hm1]; exact hEq1.symm)
          exact (aip_minor_projCoord2_val0 r 1).symm.trans h
        have hr2 : r.val 2 = 1 := by
          have h := hD1 (aipMinion.minor r (projCoord2 (n := 4) 2)) (by
            change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun r)
              (projCoord2 (n := 4) 2) = _
            rw [hr, ← hm2]; exact hEq2.symm)
          exact (aip_minor_projCoord2_val0 r 2).symm.trans h
        exact ⟨r, ⟨by erw [hr0]; decide, by erw [hr1]; decide, by erw [hr2]; decide⟩, hr⟩
      | succ s ih =>
        intro hs1
        have hs : s < L := by omega
        obtain ⟨ry, hryU, hryEq⟩ := ih (le_of_lt hs)
        set t := ((aipSuperBlockSpec.steps J).getD v.val []).getD s 0
        have harAux0 : (aipSuperBlockSpec.blockArs J).getD
            (aipSuperBlockSpec.stepAuxBase J v.val s) 0 = (5 : ℕ+).val := by
          simpa using (aipSuperBlockSpec.blockArs_getD_stepAux J v.isLt hs (k :=
            0) (by decide)).trans
            (aipSuper_stepAt_aux0 t)
        have harAux1 : (aipSuperBlockSpec.blockArs J).getD
            (aipSuperBlockSpec.stepAuxBase J v.val s + 1) 0 = (3 : ℕ+).val :=
          (aipSuperBlockSpec.blockArs_getD_stepAux J v.isLt hs (k := 1) (by decide)).trans
            (aipSuper_stepAt_aux1 t)
        set z := aipSuperBlockSpec.valAt J a (aipSuperBlockSpec.stepAuxBase J v.val s)
          (by simpa using aipSuperBlockSpec.stepAux_lt J v.isLt hs (k := 0) (by decide))
          (n := 5) harAux0
        obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep z
        change (quotMk aipSuperDesc).toFun rz = z at hrzEq
        have hMemG : ∀ e ∈ (aipSuperBlockSpec.stepAt t).eqs,
            ((e.lhs.resolve (aipSuperBlockSpec.nodeIdx J v.val s)
                (aipSuperBlockSpec.nodeIdx J v.val (s + 1)) 0
                (aipSuperBlockSpec.stepAuxBase J v.val s),
              e.rhs.resolve (aipSuperBlockSpec.nodeIdx J v.val s)
                (aipSuperBlockSpec.nodeIdx J v.val (s + 1)) 0
                (aipSuperBlockSpec.stepAuxBase J v.val s)), e.map) ∈
            aipSuperBlockSpec.blockEqs J := fun e he =>
          aipSuperBlockSpec.mem_blockEqs_step J v hs (List.mem_map.mpr ⟨e, he, rfl⟩)
        have hmP : rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 3, 3] (by decide)
            (fun y hy => by change y < 4; simp at hy; omega) =
            sgMapBase := by funext k; fin_cases k <;> rfl
        have hmN0 : rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 0, 3] (by decide)
            (fun y hy => by change y < 4; simp at hy; omega) =
            sgMapAdd0 := by funext k; fin_cases k <;> rfl
        have hmN1 : rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 1, 3] (by decide)
            (fun y hy => by change y < 4; simp at hy; omega) =
            sgMapAdd1 := by funext k; fin_cases k <;> rfl
        have hmN2 : rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 2, 3] (by decide)
            (fun y hy => by change y < 4; simp at hy; omega) =
            sgMapAdd2 := by funext k; fin_cases k <;> rfl
        have hrzPos : ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩ ∈ (aipSuperBlockSpec.stepAt t).eqs →
            0 < rz.val 0 ∧ 0 < rz.val 1 ∧ 0 < rz.val 2 := by
          intro hprevMem
          have hEprev := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (e := ((aipSuperBlockSpec.nodeIdx J v.val s,
              aipSuperBlockSpec.stepAuxBase J v.val s), [0, 1, 2, 3, 3]))
            (by simpa using hMemG _ hprevMem)
            (n₁ := 4) (n₂ := 5) (aipSuperBlockSpec.blockArs_getD_node J v.isLt (le_of_lt hs))
            harAux0
          have heqY : descEquiv aipSuperDesc ry (aipMinion.minor rz sgMapBase) := by
            apply (quotMk_eq_iff aipSuperDesc).mp
            dsimp only at hEprev
            exact hryEq.trans (hEprev.trans
              ((congrArg (fun u => (quotMinion aipSuperDesc).minor u _) hrzEq.symm).trans
                (congrArg ((quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun rz)) hmP)))
          have hU : 0 < (aipMinion.minor rz sgMapBase).val 0 ∧
              0 < (aipMinion.minor rz sgMapBase).val 1 ∧
              0 < (aipMinion.minor rz sgMapBase).val 2 := aipSuperInterp_isDescStable.1 heqY hryU
          have mb := aipSuper_minor_base rz
          erw [mb.1, mb.2.1, mb.2.2] at hU; exact hU
        have hrz3OfRef : ⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩ ∈ (aipSuperBlockSpec.stepAt t).eqs →
            rz.val 3 = 1 := by
          intro hrefMem
          have hEref := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (e := ((0, aipSuperBlockSpec.stepAuxBase J v.val s), [1, 1, 1, 0, 1]))
            (by simpa using hMemG _ hrefMem) (n₁ := 2) (n₂ := 5) rfl harAux0
          have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 1, 0, 1] (by decide)
              (fun y hy => by change y < 2; simp at hy; omega) =
              projCoord2 3 := by funext k; fin_cases k <;> rfl
          have h := hD1 (aipMinion.minor rz (projCoord2 3)) (by
            change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun rz)
              (projCoord2 3) = _
            rw [hrzEq, ← hm]; exact hEref.symm)
          exact (aip_minor_projCoord2_val0 rz 3).symm.trans h
        have hAuxEq : ∀ {m1 m2 : List ℕ} (hm1l : m1.length = (5 : ℕ+).val)
            (hm2l : m2.length = (5 : ℕ+).val)
            (hm1b : ∀ y ∈ m1, y < (3 : ℕ+).val) (hm2b : ∀ y ∈ m2, y < (3 : ℕ+).val),
            ⟨.aux 1, .aux 0, m1⟩ ∈ (aipSuperBlockSpec.stepAt t).eqs →
            ⟨.aux 1, .aux 0, m2⟩ ∈ (aipSuperBlockSpec.stepAt t).eqs →
            (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun rz)
              (rawMinorMap (n₁ := 3) (n₂ := 5) m1 hm1l hm1b) =
            (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun rz)
              (rawMinorMap (n₁ := 3) (n₂ := 5) m2 hm2l hm2b) := by
          intro m1 m2 hm1l hm2l hm1b hm2b h1m h2m
          have hE1 := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (e := ((aipSuperBlockSpec.stepAuxBase J v.val s + 1,
              aipSuperBlockSpec.stepAuxBase J v.val s), m1))
            (by simpa using hMemG _ h1m) (n₁ := 3) (n₂ := 5) harAux1 harAux0
          have hE2 := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (e := ((aipSuperBlockSpec.stepAuxBase J v.val s + 1,
              aipSuperBlockSpec.stepAuxBase J v.val s), m2))
            (by simpa using hMemG _ h2m) (n₁ := 3) (n₂ := 5) harAux1 harAux0
          dsimp only at hE1 hE2
          exact (congrArg (fun u => (quotMinion aipSuperDesc).minor u _) hrzEq).trans
            (hE1.symm.trans (hE2.trans
              (congrArg (fun u => (quotMinion aipSuperDesc).minor u _) hrzEq.symm)))
        have hAdd0Step : (0 < rz.val 0 ∧ 0 < rz.val 1 ∧ 0 < rz.val 2) → 0 < rz.val 3 →
            ⟨.next, .aux 0, [0, 1, 2, 0, 3]⟩ ∈ (aipSuperBlockSpec.stepAt t).eqs →
            aipSuperBlockSpec.valAt J a (aipSuperBlockSpec.nodeIdx J v.val (s + 1))
              (aipSuperBlockSpec.nodeIdx_lt J v.isLt hs1)
              (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs1) ∈
              (aipSuperInterp.dom.quot aipSuperDesc).pred := by
          intro hU h3 hmem
          have hEnext := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (e := ((aipSuperBlockSpec.nodeIdx J v.val (s + 1),
              aipSuperBlockSpec.stepAuxBase J v.val s), [0, 1, 2, 0, 3]))
            (by simpa using hMemG _ hmem)
            (n₁ := 4) (n₂ := 5) (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs1) harAux0
          have ma := aipSuper_minor_add0 rz
          refine ⟨aipMinion.minor rz sgMapAdd0,
            ⟨by erw [ma.1]; omega, by erw [ma.2.1]; exact hU.2.1,
             by erw [ma.2.2]; exact hU.2.2⟩, ?_⟩
          change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun rz) sgMapAdd0 = _
          rw [hrzEq, ← hmN0]; exact hEnext.symm
        have hAdd1Step : (0 < rz.val 0 ∧ 0 < rz.val 1 ∧ 0 < rz.val 2) → 0 < rz.val 3 →
            ⟨.next, .aux 0, [0, 1, 2, 1, 3]⟩ ∈ (aipSuperBlockSpec.stepAt t).eqs →
            aipSuperBlockSpec.valAt J a (aipSuperBlockSpec.nodeIdx J v.val (s + 1))
              (aipSuperBlockSpec.nodeIdx_lt J v.isLt hs1)
              (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs1) ∈
              (aipSuperInterp.dom.quot aipSuperDesc).pred := by
          intro hU h3 hmem
          have hEnext := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (e := ((aipSuperBlockSpec.nodeIdx J v.val (s + 1),
              aipSuperBlockSpec.stepAuxBase J v.val s), [0, 1, 2, 1, 3]))
            (by simpa using hMemG _ hmem)
            (n₁ := 4) (n₂ := 5) (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs1) harAux0
          have ma := aipSuper_minor_add1 rz
          refine ⟨aipMinion.minor rz sgMapAdd1,
            ⟨by erw [ma.1]; exact hU.1, by erw [ma.2.1]; omega,
             by erw [ma.2.2]; exact hU.2.2⟩, ?_⟩
          change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun rz) sgMapAdd1 = _
          rw [hrzEq, ← hmN1]; exact hEnext.symm
        have hAdd2Step : (0 < rz.val 0 ∧ 0 < rz.val 1 ∧ 0 < rz.val 2) → 0 < rz.val 3 →
            ⟨.next, .aux 0, [0, 1, 2, 2, 3]⟩ ∈ (aipSuperBlockSpec.stepAt t).eqs →
            aipSuperBlockSpec.valAt J a (aipSuperBlockSpec.nodeIdx J v.val (s + 1))
              (aipSuperBlockSpec.nodeIdx_lt J v.isLt hs1)
              (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs1) ∈
              (aipSuperInterp.dom.quot aipSuperDesc).pred := by
          intro hU h3 hmem
          have hEnext := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (e := ((aipSuperBlockSpec.nodeIdx J v.val (s + 1),
              aipSuperBlockSpec.stepAuxBase J v.val s), [0, 1, 2, 2, 3]))
            (by simpa using hMemG _ hmem)
            (n₁ := 4) (n₂ := 5) (aipSuperBlockSpec.blockArs_getD_node J v.isLt hs1) harAux0
          have ma := aipSuper_minor_add2 rz
          refine ⟨aipMinion.minor rz sgMapAdd2,
            ⟨by erw [ma.1]; exact hU.1, by erw [ma.2.1]; exact hU.2.1,
             by erw [ma.2.2]; omega⟩, ?_⟩
          change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun rz) sgMapAdd2 = _
          rw [hrzEq, ← hmN2]; exact hEnext.symm
        match ht : t with
        | 0 =>
          have hU := hrzPos (by simp [ht])
          have h3 := hrz3OfRef (by simp [ht])
          exact hAdd0Step hU (by omega) (by simp [ht])
        | 1 =>
          have hU := hrzPos (by simp [ht])
          have h3 := hrz3OfRef (by simp [ht])
          exact hAdd1Step hU (by omega) (by simp [ht])
        | 2 =>
          have hU := hrzPos (by simp [ht])
          have h3 := hrz3OfRef (by simp [ht])
          exact hAdd2Step hU (by omega) (by simp [ht])
        | 3 =>
          have hU := hrzPos (by simp [ht])
          have hsw := hAuxEq (m1 := [0, 2, 2, 1, 2]) (m2 := [1, 2, 2, 0, 2])
            (by decide) (by decide) (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by simp [ht])
            (by simp [ht])
          have hmp1 : rawMinorMap (n₁ := 3) (n₂ := 5) [0, 2, 2, 1, 2] (by decide)
              (fun y hy => by change y < 3; simp at hy; omega) =
              projPair3 0 3 := by funext k; fin_cases k <;> rfl
          have hmp2 : rawMinorMap (n₁ := 3) (n₂ := 5) [1, 2, 2, 0, 2] (by decide)
              (fun y hy => by change y < 3; simp at hy; omega) =
              projPair3 3 0 := by funext k; fin_cases k <;> rfl
          rw [hmp1, hmp2] at hsw
          have h3 : rz.val 0 = rz.val 3 := aipSuper_quot_eq_of_swap (by decide) hsw
          exact hAdd0Step hU (by omega) (by simp [ht])
        | 4 =>
          have hU := hrzPos (by simp [ht])
          have hsw := hAuxEq (m1 := [2, 0, 2, 1, 2]) (m2 := [2, 1, 2, 0, 2])
            (by decide) (by decide) (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by simp [ht])
            (by simp [ht])
          have hmp1 : rawMinorMap (n₁ := 3) (n₂ := 5) [2, 0, 2, 1, 2] (by decide)
              (fun y hy => by change y < 3; simp at hy; omega) =
              projPair3 1 3 := by funext k; fin_cases k <;> rfl
          have hmp2 : rawMinorMap (n₁ := 3) (n₂ := 5) [2, 1, 2, 0, 2] (by decide)
              (fun y hy => by change y < 3; simp at hy; omega) =
              projPair3 3 1 := by funext k; fin_cases k <;> rfl
          rw [hmp1, hmp2] at hsw
          have h3 : rz.val 1 = rz.val 3 := aipSuper_quot_eq_of_swap (by decide) hsw
          exact hAdd1Step hU (by omega) (by simp [ht])
        | 5 =>
          have hU := hrzPos (by simp [ht])
          have hsw := hAuxEq (m1 := [2, 2, 0, 1, 2]) (m2 := [2, 2, 1, 0, 2])
            (by decide) (by decide) (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by simp [ht])
            (by simp [ht])
          have hmp1 : rawMinorMap (n₁ := 3) (n₂ := 5) [2, 2, 0, 1, 2] (by decide)
              (fun y hy => by change y < 3; simp at hy; omega) =
              projPair3 2 3 := by funext k; fin_cases k <;> rfl
          have hmp2 : rawMinorMap (n₁ := 3) (n₂ := 5) [2, 2, 1, 0, 2] (by decide)
              (fun y hy => by change y < 3; simp at hy; omega) =
              projPair3 3 2 := by funext k; fin_cases k <;> rfl
          rw [hmp1, hmp2] at hsw
          have h3 : rz.val 2 = rz.val 3 := aipSuper_quot_eq_of_swap (by decide) hsw
          exact hAdd2Step hU (by omega) (by simp [ht])
        | _ + 6 =>
          have hU := hrzPos (by simp [ht])
          have h3 := hrz3OfRef (by simp [ht])
          exact hAdd0Step hU (by omega) (by simp [ht])
    have hL := hstepU L le_rfl
    have hnodeL : aipSuperBlockSpec.nodeIdx J v.val L =
        (aipSuperBlockSpec.globArs J.size).length + v.val :=
      aipSuperBlockSpec.nodeIdx_length J v.val
    have hvalEq : ∀ {i₁ i₂ : ℕ} (hi : i₁ = i₂) (h1 : i₁ < (aipSuperBlockSpec.blockArs J).length)
        (h2 : i₂ < (aipSuperBlockSpec.blockArs J).length)
        (ha1 : (aipSuperBlockSpec.blockArs J).getD i₁ 0 = 4)
        (ha2 : (aipSuperBlockSpec.blockArs J).getD i₂ 0 = 4),
        aipSuperBlockSpec.valAt J a i₁ h1 (n := 4) ha1 =
          aipSuperBlockSpec.valAt J a i₂ h2 (n := 4) ha2 := fun hi _ _ _ _ => by subst hi; rfl
    exact hvalEq hnodeL _ _ _ _ ▸ hL
  refR a R r := by
    have hD1 := aipSuperBlock_glob0_val0 J a
    have hRefE : ∀ (R : superGridSig.Sym) (r : Fin (J.rels R).length)
        (hlt : aipSuperBlockSpec.relBase J R r.val < (aipSuperBlockSpec.blockArs J).length)
        (har : (aipSuperBlockSpec.blockArs J).getD (aipSuperBlockSpec.relBase J R r.val) 0 =
          (5 : ℕ+).val)
        (hmem : ((0, aipSuperBlockSpec.relBase J R r.val), [1, 1, 1, 0, 1]) ∈
          aipSuperBlockSpec.blockEqs J),
        ∃ x : AIPElem 5, x.val 3 = 1 ∧ (quotMk aipSuperDesc).toFun x =
          aipSuperBlockSpec.valAt J a (aipSuperBlockSpec.relBase J R r.val) hlt (n := 5) har := by
      intro R r hlt har hmem
      obtain ⟨x, hx⟩ := Quotient.exists_rep
        (aipSuperBlockSpec.valAt J a (aipSuperBlockSpec.relBase J R r.val) hlt (n := 5) har)
      change (quotMk aipSuperDesc).toFun x = _ at hx
      have hEq := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipSuperBlockSpec.relBase J R r.val), [1, 1, 1, 0, 1])) hmem
        (n₁ := 2) (n₂ := 5) rfl har
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 1, 0, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 3 := by funext k; fin_cases k <;> rfl
      have hx3 : x.val 3 = 1 := by
        have h := hD1 (aipMinion.minor x (projCoord2 3)) (by
          change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun x) (projCoord2 3) = _
          rw [hx, ← hm]; exact hEq.symm)
        exact (aip_minor_projCoord2_val0 x 3).symm.trans h
      exact ⟨x, hx3, hx⟩
    have hRefEbb : ∀ (R : superGridSig.Sym) (r : Fin (J.rels R).length) (i : Fin (5 : ℕ+))
        (hi : i ≠ 3) (m1 m2 : List ℕ) (hl1 : m1.length = (5 : ℕ+).val)
        (hl2 : m2.length = (5 : ℕ+).val)
        (hb1 : ∀ y ∈ m1, y < (3 : ℕ+).val) (hb2 : ∀ y ∈ m2, y < (3 : ℕ+).val)
        (hm1 : rawMinorMap (n₁ := 3) (n₂ := 5) m1 hl1 hb1 = projPair3 i 3)
        (hm2 : rawMinorMap (n₁ := 3) (n₂ := 5) m2 hl2 hb2 = projPair3 3 i)
        (hlt : aipSuperBlockSpec.relBase J R r.val < (aipSuperBlockSpec.blockArs J).length)
        (har0 : (aipSuperBlockSpec.blockArs J).getD (aipSuperBlockSpec.relBase J R r.val) 0 =
          (5 : ℕ+).val)
        (har1 : (aipSuperBlockSpec.blockArs J).getD (aipSuperBlockSpec.relBase J R r.val + 1) 0 =
          (3 : ℕ+).val)
        (hmem1 : ((aipSuperBlockSpec.relBase J R r.val + 1,
          aipSuperBlockSpec.relBase J R r.val), m1) ∈ aipSuperBlockSpec.blockEqs J)
        (hmem2 : ((aipSuperBlockSpec.relBase J R r.val + 1,
          aipSuperBlockSpec.relBase J R r.val), m2) ∈ aipSuperBlockSpec.blockEqs J),
        ∃ x : AIPElem 5, x.val 3 = x.val i ∧ (quotMk aipSuperDesc).toFun x =
          aipSuperBlockSpec.valAt J a (aipSuperBlockSpec.relBase J R r.val) hlt (n := 5) har0 := by
      intro R r i hi m1 m2 hl1 hl2 hb1 hb2 hm1 hm2 hlt har0 har1 hmem1 hmem2
      obtain ⟨x, hx⟩ := Quotient.exists_rep
        (aipSuperBlockSpec.valAt J a (aipSuperBlockSpec.relBase J R r.val) hlt (n := 5) har0)
      change (quotMk aipSuperDesc).toFun x = _ at hx
      have hEq1 := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((aipSuperBlockSpec.relBase J R r.val + 1, aipSuperBlockSpec.relBase J R r.val), m1))
        hmem1 (n₁ := 3) (n₂ := 5) har1 har0
      have hEq2 := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((aipSuperBlockSpec.relBase J R r.val + 1, aipSuperBlockSpec.relBase J R r.val), m2))
        hmem2 (n₁ := 3) (n₂ := 5) har1 har0
      dsimp only at hEq1 hEq2
      have hsw : (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun x) (projPair3 i 3) =
          (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun x) (projPair3 3 i) := by
        rw [hx, ← hm1, ← hm2]; exact hEq1.symm.trans hEq2
      exact ⟨x, (aipSuper_quot_eq_of_swap hi hsw).symm, hx⟩
    cases R with
    | O =>
      have harO : (aipSuperBlockSpec.blockArs J).getD
          (aipSuperBlockSpec.relBase J .O r.val) 0 = (4 : ℕ+).val := by
        simpa using aipSuperBlockSpec.blockArs_getD_rel J .O r.isLt (j := 0) (by decide)
      obtain ⟨x, hx⟩ := Quotient.exists_rep (aipSuperBlockSpec.valAt J a
        (aipSuperBlockSpec.relBase J .O r.val)
        (by simpa using aipSuperBlockSpec.rel_lt J .O r.isLt (j := 0) (by decide)) (n := 4) harO)
      change (quotMk aipSuperDesc).toFun x = _ at hx
      have hEq0 := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipSuperBlockSpec.relBase J .O r.val), [0, 1, 1, 1]))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .O r (by simp)) (n₁ := 2) (n₂ := 4)
        rfl harO
      have hEq1 := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipSuperBlockSpec.relBase J .O r.val), [1, 0, 1, 1]))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .O r (by simp)) (n₁ := 2) (n₂ := 4)
        rfl harO
      have hEq2 := aipSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipSuperBlockSpec.relBase J .O r.val), [1, 1, 0, 1]))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .O r (by simp)) (n₁ := 2) (n₂ := 4)
        rfl harO
      have hm0 : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 0 := by funext k; fin_cases k <;> rfl
      have hm1 : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 1, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 1 := by funext k; fin_cases k <;> rfl
      have hm2 : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 1, 0, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 2 := by funext k; fin_cases k <;> rfl
      have hx0 : x.val 0 = 1 := by
        have h := hD1 (aipMinion.minor x (projCoord2 0)) (by
          change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun x) (projCoord2 0) = _
          rw [hx, ← hm0]; exact hEq0.symm)
        exact (aip_minor_projCoord2_val0 x 0).symm.trans h
      have hx1 : x.val 1 = 1 := by
        have h := hD1 (aipMinion.minor x (projCoord2 1)) (by
          change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun x) (projCoord2 1) = _
          rw [hx, ← hm1]; exact hEq1.symm)
        exact (aip_minor_projCoord2_val0 x 1).symm.trans h
      have hx2 : x.val 2 = 1 := by
        have h := hD1 (aipMinion.minor x (projCoord2 2)) (by
          change (quotMinion aipSuperDesc).minor ((quotMk aipSuperDesc).toFun x) (projCoord2 2) = _
          rw [hx, ← hm2]; exact hEq2.symm)
        exact (aip_minor_projCoord2_val0 x 2).symm.trans h
      exact ⟨x, ⟨hx0, hx1, hx2⟩, hx⟩
    | E1 =>
      exact hRefE .E1 r (by simpa using aipSuperBlockSpec.rel_lt J .E1 r.isLt (j := 0) (by decide))
        (by simpa using aipSuperBlockSpec.blockArs_getD_rel J .E1 r.isLt (j := 0) (by decide))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .E1 r (by simp))
    | E2 =>
      exact hRefE .E2 r (by simpa using aipSuperBlockSpec.rel_lt J .E2 r.isLt (j := 0) (by decide))
        (by simpa using aipSuperBlockSpec.blockArs_getD_rel J .E2 r.isLt (j := 0) (by decide))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .E2 r (by simp))
    | E3 =>
      exact hRefE .E3 r (by simpa using aipSuperBlockSpec.rel_lt J .E3 r.isLt (j := 0) (by decide))
        (by simpa using aipSuperBlockSpec.blockArs_getD_rel J .E3 r.isLt (j := 0) (by decide))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .E3 r (by simp))
    | Ebb1 =>
      exact hRefEbb .Ebb1 r 0 (by decide) [0, 2, 2, 1, 2] [1, 2, 2, 0, 2] (by decide) (by decide)
        (fun y hy => by change y < 3; simp at hy; omega)
        (fun y hy => by change y < 3; simp at hy; omega)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
        (by simpa using aipSuperBlockSpec.rel_lt J .Ebb1 r.isLt (j := 0) (by decide))
        (by simpa using aipSuperBlockSpec.blockArs_getD_rel J .Ebb1 r.isLt (j := 0) (by decide))
        (by simpa using aipSuperBlockSpec.blockArs_getD_rel J .Ebb1 r.isLt (j := 1) (by decide))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .Ebb1 r (by simp))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .Ebb1 r (by simp))
    | Ebb2 =>
      exact hRefEbb .Ebb2 r 1 (by decide) [2, 0, 2, 1, 2] [2, 1, 2, 0, 2] (by decide) (by decide)
        (fun y hy => by change y < 3; simp at hy; omega)
        (fun y hy => by change y < 3; simp at hy; omega)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
        (by simpa using aipSuperBlockSpec.rel_lt J .Ebb2 r.isLt (j := 0) (by decide))
        (by simpa using aipSuperBlockSpec.blockArs_getD_rel J .Ebb2 r.isLt (j := 0) (by decide))
        (by simpa using aipSuperBlockSpec.blockArs_getD_rel J .Ebb2 r.isLt (j := 1) (by decide))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .Ebb2 r (by simp))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .Ebb2 r (by simp))
    | Ebb3 =>
      exact hRefEbb .Ebb3 r 2 (by decide) [2, 2, 0, 1, 2] [2, 2, 1, 0, 2] (by decide) (by decide)
        (fun y hy => by change y < 3; simp at hy; omega)
        (fun y hy => by change y < 3; simp at hy; omega)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
        (by simpa using aipSuperBlockSpec.rel_lt J .Ebb3 r.isLt (j := 0) (by decide))
        (by simpa using aipSuperBlockSpec.blockArs_getD_rel J .Ebb3 r.isLt (j := 0) (by decide))
        (by simpa using aipSuperBlockSpec.blockArs_getD_rel J .Ebb3 r.isLt (j := 1) (by decide))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .Ebb3 r (by simp))
        (aipSuperBlockSpec.mem_blockEqs_relGadget J .Ebb3 r (by simp))
  has_compat := aipSuperBlockSpec.has_compat_of_proj aipSuperInterp
    (fun R => by cases R <;> rfl)
    (fun R i k => by cases R <;> fin_cases i <;> fin_cases k <;> rfl) J

private def aipSuperCoord (J : FinRelStruct superGridSig) (v : Fin J.size) : ℕ × (ℕ × ℕ) :=
  (superGridCoordsPoly J).getD v.val (1, (1, 1))

private def aipSuperVertVal (J : FinRelStruct superGridSig) (v : Fin J.size) : AIPElem 4 :=
  aipElem4 (aipSuperCoord J v).1 (aipSuperCoord J v).2.1 (aipSuperCoord J v).2.2

private def aipSuperRelVal (J : FinRelStruct superGridSig) :
    (R : superGridSig.Sym) → Fin (J.rels R).length → AIPElem (aipSuperBlockSpec.relAr R)
  | .O, _ => aipElem4 1 1 1
  | .E1, r => let c := aipSuperCoord J ((J.rels .E1)[r.val] 0); aipElem5E c.1 c.2.1 c.2.2 1
  | .E2, r => let c := aipSuperCoord J ((J.rels .E2)[r.val] 0); aipElem5E c.1 c.2.1 c.2.2 1
  | .E3, r => let c := aipSuperCoord J ((J.rels .E3)[r.val] 0); aipElem5E c.1 c.2.1 c.2.2 1
  | .Ebb1, r => let c := aipSuperCoord J ((J.rels .Ebb1)[r.val] 0); aipElem5E c.1 c.2.1 c.2.2 c.1
  | .Ebb2, r => let c := aipSuperCoord J ((J.rels .Ebb2)[r.val] 0); aipElem5E c.1 c.2.1 c.2.2 c.2.1
  | .Ebb3, r => let c := aipSuperCoord J ((J.rels .Ebb3)[r.val] 0); aipElem5E c.1 c.2.1 c.2.2 c.2.2

private def aipSuperRelAuxVal (J : FinRelStruct superGridSig) :
    (R : superGridSig.Sym) → Fin (J.rels R).length → List (Σ n : ℕ+, aipMinion.Elem n)
  | .Ebb1, r => let c := aipSuperCoord J ((J.rels .Ebb1)[r.val] 0); [⟨3, aipElem3 c.1 c.1⟩]
  | .Ebb2, r => let c := aipSuperCoord J ((J.rels .Ebb2)[r.val] 0); [⟨3, aipElem3 c.2.1 c.2.1⟩]
  | .Ebb3, r => let c := aipSuperCoord J ((J.rels .Ebb3)[r.val] 0); [⟨3, aipElem3 c.2.2 c.2.2⟩]
  | _, _ => []

private def aipSuperStepAux5Of (c : ℕ × (ℕ × ℕ)) : ℕ → AIPElem 5
  | 0 | 1 | 2 => aipElem5E c.1 c.2.1 c.2.2 1
  | 3 => aipElem5E c.1 c.2.1 c.2.2 c.1
  | 4 => aipElem5E c.1 c.2.1 c.2.2 c.2.1
  | 5 => aipElem5E c.1 c.2.1 c.2.2 c.2.2
  | _ => aipElem5E c.1 c.2.1 c.2.2 1

private def aipSuperStepAux3Of (c : ℕ × (ℕ × ℕ)) : ℕ → AIPElem 3
  | 3 => aipElem3 c.1 c.1
  | 4 => aipElem3 c.2.1 c.2.1
  | 5 => aipElem3 c.2.2 c.2.2
  | _ => aipElem3 1 1

private def aipSuperStepAux5 (J : FinRelStruct superGridSig) (v : Fin J.size)
    (s : Fin ((aipSuperBlockSpec.steps J).getD v.val []).length) : AIPElem 5 :=
  aipSuperStepAux5Of (superGridClimbNode (aipSuperCoord J v) s.val)
    (((aipSuperBlockSpec.steps J).getD v.val []).getD s.val 0)

private def aipSuperStepAux3 (J : FinRelStruct superGridSig) (v : Fin J.size)
    (s : Fin ((aipSuperBlockSpec.steps J).getD v.val []).length) : AIPElem 3 :=
  aipSuperStepAux3Of (superGridClimbNode (aipSuperCoord J v) s.val)
    (((aipSuperBlockSpec.steps J).getD v.val []).getD s.val 0)

private theorem aipSuper_oneFix : aipOne2 = aipMinion.minor aipOne2
    (rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega)) := by
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
  have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega) = π00 := by
    funext k; fin_cases k <;> rfl
  rw [hm]; apply aipElem2_eq_of_val0; erw [aipMinion_minor_val]
  have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
    ext j; fin_cases j <;> decide
  rw [hf]; exact aipOne2.sum_eq.symm

private theorem aipSuper_oneOf4_0 : aipOne2 = aipMinion.minor (aipElem4 1 1 1)
    (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega) =
      projCoord2 0 := by funext k; fin_cases k <;> rfl
  rw [hm]; exact aipElem2_eq_of_val0 (aip_minor_projCoord2_val0 (aipElem4 1 1 1) 0).symm

private theorem aipSuper_oneOf4_1 : aipOne2 = aipMinion.minor (aipElem4 1 1 1)
    (rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 1, 1] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 1, 1] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega) =
      projCoord2 1 := by funext k; fin_cases k <;> rfl
  rw [hm]; exact aipElem2_eq_of_val0 (aip_minor_projCoord2_val0 (aipElem4 1 1 1) 1).symm

private theorem aipSuper_oneOf4_2 : aipOne2 = aipMinion.minor (aipElem4 1 1 1)
    (rawMinorMap (n₁ := 2) (n₂ := 4) [1, 1, 0, 1] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 1, 0, 1] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega) =
      projCoord2 2 := by funext k; fin_cases k <;> rfl
  rw [hm]; exact aipElem2_eq_of_val0 (aip_minor_projCoord2_val0 (aipElem4 1 1 1) 2).symm

private theorem aipSuper_oneOf5 (a b c : ℤ) : aipOne2 = aipMinion.minor (aipElem5E a b c 1)
    (rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 1, 0, 1] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 1, 0, 1] (by decide)
      (fun y hy => by change y < 2; simp at hy; omega) =
      projCoord2 3 := by funext k; fin_cases k <;> rfl
  rw [hm]; exact aipElem2_eq_of_val0 (aip_minor_projCoord2_val0 (aipElem5E a b c 1) 3).symm

private theorem aipSuper_pair5 (i : Fin (5 : ℕ+)) (hi : i ≠ 3) (m : List ℕ)
    (hml : m.length = (5 : ℕ+).val) (hmb : ∀ y ∈ m, y < (3 : ℕ+).val)
    (hpi : rawMinorMap (n₁ := 3) (n₂ := 5) m hml hmb = projPair3 i 3 ∨
      rawMinorMap (n₁ := 3) (n₂ := 5) m hml hmb = projPair3 3 i)
    (a b c d : ℤ) (heq : (aipElem5E a b c d).val i = d) :
    aipElem3 d d =
      aipMinion.minor (aipElem5E a b c d) (rawMinorMap (n₁ := 3) (n₂ := 5) m hml hmb) := by
  have h01 : (aipMinion.minor (aipElem5E a b c d)
        (rawMinorMap (n₁ := 3) (n₂ := 5) m hml hmb)).val 0 = d ∧
      (aipMinion.minor (aipElem5E a b c d)
        (rawMinorMap (n₁ := 3) (n₂ := 5) m hml hmb)).val 1 = d := by
    rcases hpi with h | h <;> rw [h]
    · exact ⟨(aip_minor_projPair3 _ hi).1.trans heq, (aip_minor_projPair3 _ hi).2⟩
    · exact ⟨(aip_minor_projPair3 _ hi.symm).1, (aip_minor_projPair3 _ hi.symm).2.trans heq⟩
  exact aipElem3_eq_of_coords h01.1.symm h01.2.symm

private theorem aipSuper_base (a b c d : ℤ) : aipElem4 a b c = aipMinion.minor (aipElem5E a b c d)
    (rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 3, 3] (by decide)
      (fun y hy => by change y < 4; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 3, 3] (by decide)
      (fun y hy => by change y < 4; simp at hy; omega) =
      sgMapBase := by funext k; fin_cases k <;> rfl
  rw [hm]; have m := aipSuper_minor_base (aipElem5E a b c d)
  exact aipElem4_eq_of_coords m.1.symm m.2.1.symm m.2.2.symm

private theorem aipSuper_add0 (a b c d : ℤ) :
    aipElem4 (a + d) b c = aipMinion.minor (aipElem5E a b c d)
      (rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 0, 3] (by decide)
        (fun y hy => by change y < 4; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 0, 3] (by decide)
      (fun y hy => by change y < 4; simp at hy; omega) =
      sgMapAdd0 := by funext k; fin_cases k <;> rfl
  rw [hm]; have m := aipSuper_minor_add0 (aipElem5E a b c d)
  exact aipElem4_eq_of_coords m.1.symm m.2.1.symm m.2.2.symm

private theorem aipSuper_add1 (a b c d : ℤ) :
    aipElem4 a (b + d) c = aipMinion.minor (aipElem5E a b c d)
      (rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 1, 3] (by decide)
        (fun y hy => by change y < 4; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 1, 3] (by decide)
      (fun y hy => by change y < 4; simp at hy; omega) =
      sgMapAdd1 := by funext k; fin_cases k <;> rfl
  rw [hm]; have m := aipSuper_minor_add1 (aipElem5E a b c d)
  exact aipElem4_eq_of_coords m.1.symm m.2.1.symm m.2.2.symm

private theorem aipSuper_add2 (a b c d : ℤ) :
    aipElem4 a b (c + d) = aipMinion.minor (aipElem5E a b c d)
      (rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 2, 3] (by decide)
        (fun y hy => by change y < 4; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 4) (n₂ := 5) [0, 1, 2, 2, 3] (by decide)
      (fun y hy => by change y < 4; simp at hy; omega) =
      sgMapAdd2 := by funext k; fin_cases k <;> rfl
  rw [hm]; have m := aipSuper_minor_add2 (aipElem5E a b c d)
  exact aipElem4_eq_of_coords m.1.symm m.2.1.symm m.2.2.symm

private theorem aipSuper_relCompat (J : FinRelStruct superGridSig)
    (F : RelHom J.toRelStruct superGridStruct)
    (hF : ∀ v : Fin J.size,
      (F.toFun v).fst.val = (aipSuperCoord J v).1 ∧
      (F.toFun v).snd.val = (aipSuperCoord J v).2.1 ∧
      (F.toFun v).thd.val = (aipSuperCoord J v).2.2)
    (R : superGridSig.Sym) (r : Fin (J.rels R).length) (i : Fin (superGridSig.ar R)) :
    aipSuperVertVal J (((J.rels R)[r.val]'r.isLt) i) =
      aipMinion.minor (aipSuperRelVal J R r)
        (rawMinorMap (aipSuperBlockSpec.projMap R i) (aipSuperBlockSpec.projMap_len R i)
          (aipSuperBlockSpec.projMap_lt R i)) := by
  cases R with
  | O =>
    fin_cases i
    have hFO := F.map_rel .O (J.rels .O)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .O)[r.val] 0)
    have h1 : (aipSuperCoord J ((J.rels .O)[r.val] 0)).1 = 1 := by
      rw [← hF0.1]; exact congrArg (fun p : SuperGridPt => p.fst.val) hFO
    have h2 : (aipSuperCoord J ((J.rels .O)[r.val] 0)).2.1 = 1 := by
      rw [← hF0.2.1]; exact congrArg (fun p : SuperGridPt => p.snd.val) hFO
    have h3 : (aipSuperCoord J ((J.rels .O)[r.val] 0)).2.2 = 1 := by
      rw [← hF0.2.2]; exact congrArg (fun p : SuperGridPt => p.thd.val) hFO
    have hmid : rawMinorMap (n₁ := 4) (n₂ := 4) [0, 1, 2, 3] (by decide)
        (fun y hy => by change y < 4; simp at hy; omega) = id := by
      funext k; fin_cases k <;> rfl
    change aipElem4 ((aipSuperCoord J ((J.rels .O)[r.val] 0)).1 : ℤ)
        ((aipSuperCoord J ((J.rels .O)[r.val] 0)).2.1 : ℤ)
        ((aipSuperCoord J ((J.rels .O)[r.val] 0)).2.2 : ℤ) =
      aipMinion.minor (aipElem4 1 1 1) (rawMinorMap (n₁ := 4) (n₂ := 4) [0, 1, 2, 3] _ _)
    rw [h1, h2, h3, hmid]; exact (aipMinion.minor_id (aipElem4 1 1 1)).symm
  | E1 =>
    have hFE := F.map_rel .E1 (J.rels .E1)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .E1)[r.val] 0); have hF1 := hF ((J.rels .E1)[r.val] 1)
    fin_cases i
    · exact aipSuper_base _ _ _ _
    · have hx : ((aipSuperCoord J ((J.rels .E1)[r.val] 1)).1 : ℤ) =
          ((aipSuperCoord J ((J.rels .E1)[r.val] 0)).1 : ℤ) + 1 := by
        rw [← hF0.1, ← hF1.1]
        have h := congrArg (fun p : SuperGridPt => p.fst.val) hFE
        change (F.toFun _).fst.val = ((F.toFun _).fst + 1 : ℕ+).val at h
        rw [PNat.add_coe, PNat.val_ofNat] at h; exact_mod_cast h
      have hy : ((aipSuperCoord J ((J.rels .E1)[r.val] 1)).2.1 : ℤ) =
          ((aipSuperCoord J ((J.rels .E1)[r.val] 0)).2.1 : ℤ) := by
        rw [← hF0.2.1, ← hF1.2.1]
        have h := congrArg (fun p : SuperGridPt => p.snd.val) hFE; exact_mod_cast h
      have hz : ((aipSuperCoord J ((J.rels .E1)[r.val] 1)).2.2 : ℤ) =
          ((aipSuperCoord J ((J.rels .E1)[r.val] 0)).2.2 : ℤ) := by
        rw [← hF0.2.2, ← hF1.2.2]
        have h := congrArg (fun p : SuperGridPt => p.thd.val) hFE; exact_mod_cast h
      change aipElem4 ((aipSuperCoord J ((J.rels .E1)[r.val] 1)).1 : ℤ)
          ((aipSuperCoord J ((J.rels .E1)[r.val] 1)).2.1 : ℤ)
          ((aipSuperCoord J ((J.rels .E1)[r.val] 1)).2.2 : ℤ) =
        aipMinion.minor (aipElem5E _ _ _ 1) (rawMinorMap (n₁ := 4) (n₂ := 5) _ _ _)
      rw [hx, hy, hz]; exact aipSuper_add0 _ _ _ _
  | E2 =>
    have hFE := F.map_rel .E2 (J.rels .E2)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .E2)[r.val] 0); have hF1 := hF ((J.rels .E2)[r.val] 1)
    fin_cases i
    · exact aipSuper_base _ _ _ _
    · have hx : ((aipSuperCoord J ((J.rels .E2)[r.val] 1)).1 : ℤ) =
          ((aipSuperCoord J ((J.rels .E2)[r.val] 0)).1 : ℤ) := by
        rw [← hF0.1, ← hF1.1]
        have h := congrArg (fun p : SuperGridPt => p.fst.val) hFE; exact_mod_cast h
      have hy : ((aipSuperCoord J ((J.rels .E2)[r.val] 1)).2.1 : ℤ) =
          ((aipSuperCoord J ((J.rels .E2)[r.val] 0)).2.1 : ℤ) + 1 := by
        rw [← hF0.2.1, ← hF1.2.1]
        have h := congrArg (fun p : SuperGridPt => p.snd.val) hFE
        change (F.toFun _).snd.val = ((F.toFun _).snd + 1 : ℕ+).val at h
        rw [PNat.add_coe, PNat.val_ofNat] at h; exact_mod_cast h
      have hz : ((aipSuperCoord J ((J.rels .E2)[r.val] 1)).2.2 : ℤ) =
          ((aipSuperCoord J ((J.rels .E2)[r.val] 0)).2.2 : ℤ) := by
        rw [← hF0.2.2, ← hF1.2.2]
        have h := congrArg (fun p : SuperGridPt => p.thd.val) hFE; exact_mod_cast h
      change aipElem4 ((aipSuperCoord J ((J.rels .E2)[r.val] 1)).1 : ℤ)
          ((aipSuperCoord J ((J.rels .E2)[r.val] 1)).2.1 : ℤ)
          ((aipSuperCoord J ((J.rels .E2)[r.val] 1)).2.2 : ℤ) =
        aipMinion.minor (aipElem5E _ _ _ 1) (rawMinorMap (n₁ := 4) (n₂ := 5) _ _ _)
      rw [hx, hy, hz]; exact aipSuper_add1 _ _ _ _
  | E3 =>
    have hFE := F.map_rel .E3 (J.rels .E3)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .E3)[r.val] 0); have hF1 := hF ((J.rels .E3)[r.val] 1)
    fin_cases i
    · exact aipSuper_base _ _ _ _
    · have hx : ((aipSuperCoord J ((J.rels .E3)[r.val] 1)).1 : ℤ) =
          ((aipSuperCoord J ((J.rels .E3)[r.val] 0)).1 : ℤ) := by
        rw [← hF0.1, ← hF1.1]
        have h := congrArg (fun p : SuperGridPt => p.fst.val) hFE; exact_mod_cast h
      have hy : ((aipSuperCoord J ((J.rels .E3)[r.val] 1)).2.1 : ℤ) =
          ((aipSuperCoord J ((J.rels .E3)[r.val] 0)).2.1 : ℤ) := by
        rw [← hF0.2.1, ← hF1.2.1]
        have h := congrArg (fun p : SuperGridPt => p.snd.val) hFE; exact_mod_cast h
      have hz : ((aipSuperCoord J ((J.rels .E3)[r.val] 1)).2.2 : ℤ) =
          ((aipSuperCoord J ((J.rels .E3)[r.val] 0)).2.2 : ℤ) + 1 := by
        rw [← hF0.2.2, ← hF1.2.2]
        have h := congrArg (fun p : SuperGridPt => p.thd.val) hFE
        change (F.toFun _).thd.val = ((F.toFun _).thd + 1 : ℕ+).val at h
        rw [PNat.add_coe, PNat.val_ofNat] at h; exact_mod_cast h
      change aipElem4 ((aipSuperCoord J ((J.rels .E3)[r.val] 1)).1 : ℤ)
          ((aipSuperCoord J ((J.rels .E3)[r.val] 1)).2.1 : ℤ)
          ((aipSuperCoord J ((J.rels .E3)[r.val] 1)).2.2 : ℤ) =
        aipMinion.minor (aipElem5E _ _ _ 1) (rawMinorMap (n₁ := 4) (n₂ := 5) _ _ _)
      rw [hx, hy, hz]; exact aipSuper_add2 _ _ _ _
  | Ebb1 =>
    have hFE := F.map_rel .Ebb1 (J.rels .Ebb1)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .Ebb1)[r.val] 0); have hF1 := hF ((J.rels .Ebb1)[r.val] 1)
    fin_cases i
    · exact aipSuper_base _ _ _ _
    · have hx : ((aipSuperCoord J ((J.rels .Ebb1)[r.val] 1)).1 : ℤ) =
          ((aipSuperCoord J ((J.rels .Ebb1)[r.val] 0)).1 : ℤ) +
            ((aipSuperCoord J ((J.rels .Ebb1)[r.val] 0)).1 : ℤ) := by
        rw [← hF0.1, ← hF1.1]
        have h := congrArg (fun p : SuperGridPt => p.fst.val) hFE
        change (F.toFun _).fst.val = (2 * (F.toFun _).fst : ℕ+).val at h
        rw [PNat.mul_coe, PNat.val_ofNat] at h; omega
      have hy : ((aipSuperCoord J ((J.rels .Ebb1)[r.val] 1)).2.1 : ℤ) =
          ((aipSuperCoord J ((J.rels .Ebb1)[r.val] 0)).2.1 : ℤ) := by
        rw [← hF0.2.1, ← hF1.2.1]
        have h := congrArg (fun p : SuperGridPt => p.snd.val) hFE; exact_mod_cast h
      have hz : ((aipSuperCoord J ((J.rels .Ebb1)[r.val] 1)).2.2 : ℤ) =
          ((aipSuperCoord J ((J.rels .Ebb1)[r.val] 0)).2.2 : ℤ) := by
        rw [← hF0.2.2, ← hF1.2.2]
        have h := congrArg (fun p : SuperGridPt => p.thd.val) hFE; exact_mod_cast h
      change aipElem4 ((aipSuperCoord J ((J.rels .Ebb1)[r.val] 1)).1 : ℤ)
          ((aipSuperCoord J ((J.rels .Ebb1)[r.val] 1)).2.1 : ℤ)
          ((aipSuperCoord J ((J.rels .Ebb1)[r.val] 1)).2.2 : ℤ) =
        aipMinion.minor (aipElem5E _ _ _ _) (rawMinorMap (n₁ := 4) (n₂ := 5) _ _ _)
      rw [hx, hy, hz]; exact aipSuper_add0 _ _ _ _
  | Ebb2 =>
    have hFE := F.map_rel .Ebb2 (J.rels .Ebb2)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .Ebb2)[r.val] 0); have hF1 := hF ((J.rels .Ebb2)[r.val] 1)
    fin_cases i
    · exact aipSuper_base _ _ _ _
    · have hx : ((aipSuperCoord J ((J.rels .Ebb2)[r.val] 1)).1 : ℤ) =
          ((aipSuperCoord J ((J.rels .Ebb2)[r.val] 0)).1 : ℤ) := by
        rw [← hF0.1, ← hF1.1]
        have h := congrArg (fun p : SuperGridPt => p.fst.val) hFE; exact_mod_cast h
      have hy : ((aipSuperCoord J ((J.rels .Ebb2)[r.val] 1)).2.1 : ℤ) =
          ((aipSuperCoord J ((J.rels .Ebb2)[r.val] 0)).2.1 : ℤ) +
            ((aipSuperCoord J ((J.rels .Ebb2)[r.val] 0)).2.1 : ℤ) := by
        rw [← hF0.2.1, ← hF1.2.1]
        have h := congrArg (fun p : SuperGridPt => p.snd.val) hFE
        change (F.toFun _).snd.val = (2 * (F.toFun _).snd : ℕ+).val at h
        rw [PNat.mul_coe, PNat.val_ofNat] at h; omega
      have hz : ((aipSuperCoord J ((J.rels .Ebb2)[r.val] 1)).2.2 : ℤ) =
          ((aipSuperCoord J ((J.rels .Ebb2)[r.val] 0)).2.2 : ℤ) := by
        rw [← hF0.2.2, ← hF1.2.2]
        have h := congrArg (fun p : SuperGridPt => p.thd.val) hFE; exact_mod_cast h
      change aipElem4 ((aipSuperCoord J ((J.rels .Ebb2)[r.val] 1)).1 : ℤ)
          ((aipSuperCoord J ((J.rels .Ebb2)[r.val] 1)).2.1 : ℤ)
          ((aipSuperCoord J ((J.rels .Ebb2)[r.val] 1)).2.2 : ℤ) =
        aipMinion.minor (aipElem5E _ _ _ _) (rawMinorMap (n₁ := 4) (n₂ := 5) _ _ _)
      rw [hx, hy, hz]; exact aipSuper_add1 _ _ _ _
  | Ebb3 =>
    have hFE := F.map_rel .Ebb3 (J.rels .Ebb3)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .Ebb3)[r.val] 0); have hF1 := hF ((J.rels .Ebb3)[r.val] 1)
    fin_cases i
    · exact aipSuper_base _ _ _ _
    · have hx : ((aipSuperCoord J ((J.rels .Ebb3)[r.val] 1)).1 : ℤ) =
          ((aipSuperCoord J ((J.rels .Ebb3)[r.val] 0)).1 : ℤ) := by
        rw [← hF0.1, ← hF1.1]
        have h := congrArg (fun p : SuperGridPt => p.fst.val) hFE; exact_mod_cast h
      have hy : ((aipSuperCoord J ((J.rels .Ebb3)[r.val] 1)).2.1 : ℤ) =
          ((aipSuperCoord J ((J.rels .Ebb3)[r.val] 0)).2.1 : ℤ) := by
        rw [← hF0.2.1, ← hF1.2.1]
        have h := congrArg (fun p : SuperGridPt => p.snd.val) hFE; exact_mod_cast h
      have hz : ((aipSuperCoord J ((J.rels .Ebb3)[r.val] 1)).2.2 : ℤ) =
          ((aipSuperCoord J ((J.rels .Ebb3)[r.val] 0)).2.2 : ℤ) +
            ((aipSuperCoord J ((J.rels .Ebb3)[r.val] 0)).2.2 : ℤ) := by
        rw [← hF0.2.2, ← hF1.2.2]
        have h := congrArg (fun p : SuperGridPt => p.thd.val) hFE
        change (F.toFun _).thd.val = (2 * (F.toFun _).thd : ℕ+).val at h
        rw [PNat.mul_coe, PNat.val_ofNat] at h; omega
      change aipElem4 ((aipSuperCoord J ((J.rels .Ebb3)[r.val] 1)).1 : ℤ)
          ((aipSuperCoord J ((J.rels .Ebb3)[r.val] 1)).2.1 : ℤ)
          ((aipSuperCoord J ((J.rels .Ebb3)[r.val] 1)).2.2 : ℤ) =
        aipMinion.minor (aipElem5E _ _ _ _) (rawMinorMap (n₁ := 4) (n₂ := 5) _ _ _)
      rw [hx, hy, hz]; exact aipSuper_add2 _ _ _ _

private theorem aipSuper_relGadget (J : FinRelStruct superGridSig)
    (R : superGridSig.Sym) (r : Fin (J.rels R).length) :
    (aipSuperBlockSpec.relGadget R).Sat ⟨aipSuperBlockSpec.relAr R, aipSuperRelVal J R r⟩
      ⟨aipSuperBlockSpec.relAr R, aipSuperRelVal J R r⟩
      ⟨2, aipOne2⟩ [⟨2, aipOne2⟩] (aipSuperRelAuxVal J R r) := by
  cases R with
  | O =>
    intro e he
    change e ∈ [⟨.ref, .prev, [0, 1, 1, 1]⟩, ⟨.ref, .prev, [1, 0, 1, 1]⟩,
      ⟨.ref, .prev, [1, 1, 0, 1]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, aipSuper_oneOf4_0⟩
    · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, aipSuper_oneOf4_1⟩
    · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, aipSuper_oneOf4_2⟩
  | E1 | E2 | E3 =>
    intro e he; change e ∈ [⟨.ref, .prev, [1, 1, 1, 0, 1]⟩] at he
    simp only [List.mem_singleton] at he; subst he
    exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, aipSuper_oneOf5 _ _ _⟩
  | Ebb1 =>
    intro e he
    change e ∈ [⟨.aux 0, .prev, [0, 2, 2, 1, 2]⟩, ⟨.aux 0, .prev, [1, 2, 2, 0, 2]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 0 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 0 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
  | Ebb2 =>
    intro e he
    change e ∈ [⟨.aux 0, .prev, [2, 0, 2, 1, 2]⟩, ⟨.aux 0, .prev, [2, 1, 2, 0, 2]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 1 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 1 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
  | Ebb3 =>
    intro e he
    change e ∈ [⟨.aux 0, .prev, [2, 2, 0, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 1, 0, 2]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 2 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 2 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩

private theorem aipSuper_stepGadget_case (c c' : ℕ × (ℕ × ℕ)) (t : ℕ) (ht : t < 6)
    (hStep : c' = superGridClimbStep c t) :
    (aipSuperBlockSpec.stepAt t).Sat
      ⟨4, aipElem4 c.1 c.2.1 c.2.2⟩ ⟨4, aipElem4 c'.1 c'.2.1 c'.2.2⟩
      ⟨2, aipOne2⟩ [⟨2, aipOne2⟩]
      ([⟨5, aipSuperStepAux5Of c t⟩, ⟨3, aipSuperStepAux3Of c t⟩] :
        List (Σ n : ℕ+, aipMinion.Elem n)) := by
  subst hStep
  match t with
  | 0 =>
    intro e he
    change e ∈ [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩, ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩,
      ⟨.next, .aux 0, [0, 1, 2, 0, 3]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, aipSuper_oneOf5 _ _ _⟩
    · exact ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, aipSuper_base _ _ _ _⟩
    · refine ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, ?_⟩
      simp only [superGridClimbStep_0, aipSuperStepAux5Of]; push_cast; exact aipSuper_add0 _ _ _ _
  | 1 =>
    intro e he
    change e ∈ [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩, ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩,
      ⟨.next, .aux 0, [0, 1, 2, 1, 3]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, aipSuper_oneOf5 _ _ _⟩
    · exact ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, aipSuper_base _ _ _ _⟩
    · refine ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, ?_⟩
      simp only [superGridClimbStep_1, aipSuperStepAux5Of]; push_cast; exact aipSuper_add1 _ _ _ _
  | 2 =>
    intro e he
    change e ∈ [⟨.ref, .aux 0, [1, 1, 1, 0, 1]⟩, ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩,
      ⟨.next, .aux 0, [0, 1, 2, 2, 3]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, aipSuper_oneOf5 _ _ _⟩
    · exact ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, aipSuper_base _ _ _ _⟩
    · refine ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, ?_⟩
      simp only [superGridClimbStep_2, aipSuperStepAux5Of]; push_cast; exact aipSuper_add2 _ _ _ _
  | 3 =>
    intro e he
    change e ∈ [⟨.aux 1, .aux 0, [0, 2, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [1, 2, 2, 0, 2]⟩,
      ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 0, 3]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 0 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 0 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, aipSuper_base _ _ _ _⟩
    · refine ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, ?_⟩
      change aipElem4 ((2 * c.1 : ℕ) : ℤ) (c.2.1 : ℤ) (c.2.2 : ℤ) =
        aipMinion.minor (aipElem5E (c.1 : ℤ) (c.2.1 : ℤ) (c.2.2 : ℤ) (c.1 : ℤ)) _
      have h2x : ((2 * c.1 : ℕ) : ℤ) = (c.1 : ℤ) + (c.1 : ℤ) := by push_cast; ring
      rw [h2x]; exact aipSuper_add0 _ _ _ _
  | 4 =>
    intro e he
    change e ∈ [⟨.aux 1, .aux 0, [2, 0, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 1, 2, 0, 2]⟩,
      ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 1, 3]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 1 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 1 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, aipSuper_base _ _ _ _⟩
    · refine ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, ?_⟩
      change aipElem4 (c.1 : ℤ) ((2 * c.2.1 : ℕ) : ℤ) (c.2.2 : ℤ) =
        aipMinion.minor (aipElem5E (c.1 : ℤ) (c.2.1 : ℤ) (c.2.2 : ℤ) (c.2.1 : ℤ)) _
      have h2y : ((2 * c.2.1 : ℕ) : ℤ) = (c.2.1 : ℤ) + (c.2.1 : ℤ) := by push_cast; ring
      rw [h2y]; exact aipSuper_add1 _ _ _ _
  | 5 =>
    intro e he
    change e ∈ [⟨.aux 1, .aux 0, [2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 1, 0, 2]⟩,
      ⟨.prev, .aux 0, [0, 1, 2, 3, 3]⟩, ⟨.next, .aux 0, [0, 1, 2, 2, 3]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 2 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        aipSuper_pair5 2 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl)) _ _ _ _ rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, aipSuper_base _ _ _ _⟩
    · refine ⟨rfl, fun y hy => by change y < 4; simp at hy; omega, ?_⟩
      change aipElem4 (c.1 : ℤ) (c.2.1 : ℤ) ((2 * c.2.2 : ℕ) : ℤ) =
        aipMinion.minor (aipElem5E (c.1 : ℤ) (c.2.1 : ℤ) (c.2.2 : ℤ) (c.2.2 : ℤ)) _
      have h2z : ((2 * c.2.2 : ℕ) : ℤ) = (c.2.2 : ℤ) + (c.2.2 : ℤ) := by push_cast; ring
      rw [h2z]; exact aipSuper_add2 _ _ _ _
  | _ + 6 => omega

private theorem aipSuper_stepGadget (J : FinRelStruct superGridSig)
    (hStepsEq : ∀ v : Fin J.size,
      (aipSuperBlockSpec.steps J).getD v.val [] = superGridClimbTags (aipSuperCoord J v))
    (hNodeEnd : ∀ v : Fin J.size,
      superGridClimbNode (aipSuperCoord J v) ((aipSuperBlockSpec.steps J).getD v.val []).length =
        aipSuperCoord J v)
    (v : Fin J.size) (s : Fin ((aipSuperBlockSpec.steps J).getD v.val []).length) :
    let nextEl : AIPElem 4 :=
      if s.val + 1 < ((aipSuperBlockSpec.steps J).getD v.val []).length then
        let c := superGridClimbNode (aipSuperCoord J v) (s.val + 1); aipElem4 c.1 c.2.1 c.2.2
      else aipSuperVertVal J v
    (aipSuperBlockSpec.stepAt (((aipSuperBlockSpec.steps J).getD v.val []).getD s.val 0)).Sat
      ⟨4, let c := superGridClimbNode (aipSuperCoord J v) s.val; aipElem4 c.1 c.2.1 c.2.2⟩
      ⟨4, nextEl⟩ ⟨2, aipOne2⟩ [⟨2, aipOne2⟩]
      ([⟨5, aipSuperStepAux5 J v s⟩, ⟨3, aipSuperStepAux3 J v s⟩] :
        List (Σ n : ℕ+, aipMinion.Elem n)) := by
  dsimp only
  have hsLt : s.val < (superGridClimbTags (aipSuperCoord J v)).length := by
    rw [← hStepsEq v]; exact s.isLt
  have hnextEq : (if s.val + 1 < ((aipSuperBlockSpec.steps J).getD v.val []).length then
      let c := superGridClimbNode (aipSuperCoord J v) (s.val + 1); aipElem4 c.1 c.2.1 c.2.2
      else aipSuperVertVal J v) =
      let c := superGridClimbNode (aipSuperCoord J v) (s.val + 1); aipElem4 c.1 c.2.1 c.2.2 := by
    split_ifs with hs1
    · rfl
    · have hEqL : s.val + 1 = ((aipSuperBlockSpec.steps J).getD v.val []).length := by
        have := s.isLt; omega
      dsimp only [aipSuperVertVal]; rw [hEqL, hNodeEnd]
  have htEq : (superGridClimbTags (aipSuperCoord J v)).getD s.val 0 =
      ((aipSuperBlockSpec.steps J).getD v.val []).getD s.val 0 :=
    congrArg (fun l => l.getD s.val 0) (hStepsEq v).symm
  have hStep := superGridClimbNode_succ (aipSuperCoord J v) hsLt
  rw [htEq] at hStep
  have htLt : ((aipSuperBlockSpec.steps J).getD v.val []).getD s.val 0 < 6 := by
    rw [← htEq]; exact superGridClimbTags_lt (aipSuperCoord J v) hsLt
  rw [hnextEq]
  exact aipSuper_stepGadget_case (superGridClimbNode (aipSuperCoord J v) s.val)
    (superGridClimbNode (aipSuperCoord J v) (s.val + 1)) _ htLt hStep

/-- 5-ary `Σ_{Γ^+}`-pattern over `M_AIP` (`main.tex:1498-1536`). -/
def aipSuperPattern : Pattern superGridSig aipMinion aipSuperInterp aipSuperDesc 5 where
  stable := aipSuperInterp_isDescStable
  inst := aipSuperPatternInst
  cond_poly := aipSuperBlockSpec.computableInPolyTime_blockCond
  varV_poly := aipSuperBlockSpec.computableInPolyTime_blockVarV
  sat_of_hasHom J hHom := by
    have hSG : HasHom J.toRelStruct superGridStruct :=
      ⟨aipSuperGlobalIso.symm.toRelHom.comp hHom.some⟩
    obtain ⟨hLen, hBnd, F, hF⟩ := superGridCoordsPoly_spec J hSG
    have hStepsEq : ∀ v : Fin J.size,
        (aipSuperBlockSpec.steps J).getD v.val [] = superGridClimbTags (aipSuperCoord J v) := by
      intro v; simp only [aipSuperBlockSpec_steps, aipSuperCoord]
      rw [List.getD_eq_getElem _ _ (by simp [hLen, v.isLt]), List.getElem_map,
        List.getD_eq_getElem _ _ (by rw [hLen]; exact v.isLt)]
    have hNodeEnd : ∀ v : Fin J.size,
        superGridClimbNode (aipSuperCoord J v) ((aipSuperBlockSpec.steps J).getD v.val []).length =
          aipSuperCoord J v := by
      intro v; rw [hStepsEq v]
      have hb := hBnd v.val v.isLt
      exact superGridClimbNode_end hb.1 hb.2.2.1 hb.2.2.2.2.1
    refine ⟨aipSuperBlockSpec.blockAssign_of_sections (M := aipMinion) J
      [⟨2, aipOne2⟩] rfl (aipSuperVertVal J) (aipSuperRelVal J) (aipSuperRelAuxVal J)
      (fun R _ => by cases R <;> rfl) (fun _ => []) (fun _ => rfl)
      (fun v s => let c := superGridClimbNode (aipSuperCoord J v) s.val; aipElem4 c.1 c.2.1 c.2.2)
      (fun v s => [⟨5, aipSuperStepAux5 J v s⟩, ⟨3, aipSuperStepAux3 J v s⟩])
      (fun v s => by
        match ((aipSuperBlockSpec.steps J).getD v.val []).getD s.val 0 with
        | 0 | 1 | 2 | 3 | 4 | 5 => rfl
        | k + 6 => rw [aipSuperBlockSpec_stepAt_add6]; rfl)
      ?_ (aipSuper_relCompat J F hF) (aipSuper_relGadget J) ?_
      (aipSuper_stepGadget J hStepsEq hNodeEnd)⟩
    · intro e he
      simp only [aipSuperBlockSpec_globEqs, List.mem_singleton] at he; subst he
      exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, aipSuper_oneFix⟩
    · intro v; dsimp only; intro e he
      have hn0 : (if h0 : 0 < ((aipSuperBlockSpec.steps J).getD v.val []).length then
          let c := superGridClimbNode (aipSuperCoord J v) 0; aipElem4 c.1 c.2.1 c.2.2
          else aipSuperVertVal J v) = aipElem4 1 1 1 := by
        split_ifs with h0
        · simp [superGridClimbNode_zero]
        · have hL0 : ((aipSuperBlockSpec.steps J).getD v.val []).length = 0 := by omega
          have heq := hNodeEnd v; rw [hL0, superGridClimbNode_zero] at heq
          dsimp only [aipSuperVertVal]; rw [← heq]; simp
      change e ∈ [⟨.ref, .prev, [0, 1, 1, 1]⟩, ⟨.ref, .prev, [1, 0, 1, 1]⟩,
        ⟨.ref, .prev, [1, 1, 0, 1]⟩] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, by
          dsimp only; erw [hn0]; exact aipSuper_oneOf4_0⟩
      · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, by
          dsimp only; erw [hn0]; exact aipSuper_oneOf4_1⟩
      · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, by
          dsimp only; erw [hn0]; exact aipSuper_oneOf4_2⟩

/-- **Theorem `th:AIP_main` (1)** (`main.tex:471-472, 1498-1537`):
The family of rounding problems `sPCSP_AIP(K_4^5, B)` over finite templates solved by `AIP`
(with `|A| = 4 ≤ 4`) is `TFNP`-hard. -/
theorem tfnpHard_sPCSP_aip :
    TFNPHardFamily
      (ι := { B : FinRelStruct (completeSig 4 5) //
        HasMinionHom aipMinion (polMinion (completeStruct 4 5).toRelStruct B.toRelStruct) })
      (fun _ => FinRelStruct (completeSig 4 5))
      (fun _ => encFinRelStruct (completeSig 4 5))
      (fun B => sPCSPRelax .aip (completeStruct 4 5) B.val) := by
  have hfe : FinitelyEquivalent (globalStruct aipSuperInterp) superGridStruct := fun J =>
    ⟨fun ⟨F⟩ => ⟨aipSuperGlobalIso.symm.toRelHom.comp F⟩,
     fun ⟨F⟩ => ⟨aipSuperGlobalIso.toRelHom.comp F⟩⟩
  intro R hR
  obtain ⟨⟨T, hGT⟩, hredSG⟩ := tfnpHard_sPCSP_superGrid R hR
  obtain ⟨B, hMPol, hredB⟩ := polyRed_sPCSP_freeStruct_of_pattern aipSuperDesc_isFinite
    aipSuperPattern (by decide : (4 : ℕ+) ≤ 5) hfe
    (fun k => match k with
      | ⟨0, _⟩ => by change (2 : ℕ+) ≤ 4; decide
      | ⟨1, _⟩ => by change (3 : ℕ+) ≤ 4; decide)
    (by decide) T hGT
  refine ⟨⟨B, hMPol⟩, ?_⟩
  dsimp only; rw [sPCSPRelax_eq_sPCSP_freeStruct .aip]
  exact hredSG.trans hredB

end AIPSuperGrid

end Papers.arxiv_2504_04639
