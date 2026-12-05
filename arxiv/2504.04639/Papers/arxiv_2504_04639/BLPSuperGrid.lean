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

public import Papers.arxiv_2504_04639.BLPSuperGridBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3.1 (Part 2): 6-Ary BLP Super-Grid Pattern and `TFNP`-Hardness (`th:BLP_main` (1))

This module completes Section 6.3.1 of Larrauri (`arXiv:2504.04639`, `main.tex:1983-2014`):

- `blpSuperPatternInst` and `blpSuperPattern`: the 6-ary polynomial-time pattern over `K_5^6`.
- `tfnpHard_sPCSP_blp` (**Theorem `th:BLP_main` (1)**, `main.tex:483-484, 1983-2014`):
  `TFNP`-hardness of `sPCSP_BLP(K_5^6, B)` over finite templates solved by `BLP`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section BLPSuperGridPattern

/-- Extract `PatternInstance` for the 6-ary BLP super-grid pattern (`K_5^6`). -/
@[expose] def blpSuperPatternInst (J : FinRelStruct superGridSig) :
    PatternInstance blpSuperInterp blpSuperDesc 6 J where
  cond := blpSuperBlockSpec.blockCond J
  varV := blpSuperBlockSpec.blockVarV J
  varV_ar := blpSuperBlockSpec.blockVarV_ar J
  varR := blpSuperBlockSpec.blockVarR J
  varR_ar R r := (blpSuperBlockSpec.blockVarR_ar J R r).trans (by cases R <;> rfl)
  refV a v := by
    suffices h : blpSuperBlockSpec.valAt J a ((blpSuperBlockSpec.globArs J.size).length + v.val)
        (blpSuperBlockSpec.vert_lt J v.isLt) (blpSuperBlockSpec.blockArs_getD_vert J v.isLt) ∈
        (blpSuperInterp.dom.quot blpSuperDesc).pred by exact h
    have hRef := blpSuper_ref_mem_Dp J a
    let L := ((blpSuperBlockSpec.steps J).getD v.val []).length
    have hstepU : ∀ s (hs : s ≤ L),
        blpSuperBlockSpec.valAt J a (blpSuperBlockSpec.nodeIdx J v.val s)
          (blpSuperBlockSpec.nodeIdx_lt J v.isLt hs)
          (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs) ∈
          (blpSuperInterp.dom.quot blpSuperDesc).pred := by
      intro s
      induction s with
      | zero =>
        intro hs0
        set x0 := blpSuperBlockSpec.valAt J a (blpSuperBlockSpec.nodeIdx J v.val 0)
          (blpSuperBlockSpec.nodeIdx_lt J v.isLt hs0)
          (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
        obtain ⟨r0, hr⟩ := Quotient.exists_rep x0
        let r : BLPElem 5 := r0
        change (quotMk blpSuperDesc).toFun r = x0 at hr
        have hEqRef := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
          (blpSuperBlockSpec.mem_blockEqs_origin J v
            (e := ((blpSuperBlockSpec.refIdx J.size, blpSuperBlockSpec.nodeIdx J v.val 0),
              [0, 1, 1, 1, 1]))
            (List.mem_map.mpr ⟨⟨.ref, .prev, [0, 1, 1, 1, 1]⟩, List.Mem.head _, rfl⟩))
          (n₁ := 2) (n₂ := 5)
          ((blpSuperBlockSpec.blockArs_getD_glob J (blpSuperBlockSpec.refIdx_lt J.size)).trans
            (blpSuperBlockSpec.refAr_eq J.size))
          (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
        have hmRef : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
            (fun y hy => by change y < 2; simp at hy; omega) =
            projCoord2 0 := by funext k; fin_cases k <;> rfl
        obtain ⟨i, hi⟩ := hRef (blpMinion.minor r (projCoord2 0)) (by
          change (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun r) (projCoord2 0) = _
          erw [hr, ← hmRef]; exact hEqRef.symm)
        change (blpMinion.minor r (projCoord2 0)).val 0 = _ at hi
        rw [blp_minor_projCoord2_val0] at hi
        have hOrigSwap : ∀ (k : ℕ) (hk : k < 3) (p q : Fin (5 : ℕ+)) (hpq : p ≠ q)
            (m1 m2 : List ℕ) (hm1l : m1.length = 5) (hm2l : m2.length = 5)
            (hm1b : ∀ y ∈ m1, y < 3) (hm2b : ∀ y ∈ m2, y < 3),
            rawMinorMap (n₁ := 3) (n₂ := 5) m1 hm1l hm1b = blpProjPair3 p q →
            rawMinorMap (n₁ := 3) (n₂ := 5) m2 hm2l hm2b = blpProjPair3 q p →
            ⟨.aux k, .prev, m1⟩ ∈ blpSuperBlockSpec.originGadget.eqs →
            ⟨.aux k, .prev, m2⟩ ∈ blpSuperBlockSpec.originGadget.eqs →
            r.val p = r.val q := fun k hk p q hpq m1 m2 _ _ _ _ h1 h2 he1 he2 => by
          have harA : (blpSuperBlockSpec.blockArs J).getD
              (blpSuperBlockSpec.vOff J v.val + k) 0 = (3 : ℕ+).val :=
            (blpSuperBlockSpec.blockArs_getD_origAux J v.isLt (k := k) hk).trans
              (by rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl)
          have hEa := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (blpSuperBlockSpec.mem_blockEqs_origin J v
              (e := ((blpSuperBlockSpec.vOff J v.val + k, blpSuperBlockSpec.nodeIdx J v.val 0), m1))
              (List.mem_map.mpr ⟨_, he1, rfl⟩))
            (n₁ := 3) (n₂ := 5) harA (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
          have hEb := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (blpSuperBlockSpec.mem_blockEqs_origin J v
              (e := ((blpSuperBlockSpec.vOff J v.val + k, blpSuperBlockSpec.nodeIdx J v.val 0), m2))
              (List.mem_map.mpr ⟨_, he2, rfl⟩))
            (n₁ := 3) (n₂ := 5) harA (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs0)
          have hsw := hEa.symm.trans hEb; dsimp only [x0] at hr; erw [h1, h2, ← hr] at hsw
          exact blpSuper_quot_eq_of_swap hpq hsw
        have hr01 := hOrigSwap 0 (by decide) 0 1 (by decide) [0, 1, 2, 2, 2] [1, 0, 2, 2, 2] rfl rfl
          (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega)
          (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
          (List.Mem.tail _ (List.Mem.head _)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        have hr02 := hOrigSwap 1 (by decide) 0 2 (by decide) [0, 2, 1, 2, 2] [1, 2, 0, 2, 2] rfl rfl
          (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega)
          (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
        have hr03 := hOrigSwap 2 (by decide) 0 3 (by decide) [0, 2, 2, 1, 2] [1, 2, 2, 0, 2] rfl rfl
          (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega)
          (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.head _))))))
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
        have hiPos := blpSuper_pnat_of_four_inv_pow hi (hr01.symm.trans hi)
          (hr02.symm.trans hi) (hr03.symm.trans hi)
        exact ⟨r, ⟨⟨i, hiPos⟩, 1, 1, 1, by simpa using hi, by simpa using hr01.symm.trans hi,
          by simpa using hr02.symm.trans hi, hr03.symm.trans hi⟩, hr⟩
      | succ s ih =>
        intro hs1
        have hs : s < L := by omega
        obtain ⟨ry0, hryU, hryEq⟩ := ih (le_of_lt hs)
        let ry : BLPElem 5 := ry0
        set t := ((blpSuperBlockSpec.steps J).getD v.val []).getD s 0
        have harAux0 : (blpSuperBlockSpec.blockArs J).getD
            (blpSuperBlockSpec.stepAuxBase J v.val s + 0) 0 = (6 : ℕ+).val :=
          (blpSuperBlockSpec.blockArs_getD_stepAux J v.isLt hs (k := 0) (by decide)).trans
            (blpSuper_stepAt_aux0 t)
        have harAux1 : (blpSuperBlockSpec.blockArs J).getD
            (blpSuperBlockSpec.stepAuxBase J v.val s + 1) 0 = (3 : ℕ+).val :=
          (blpSuperBlockSpec.blockArs_getD_stepAux J v.isLt hs (k := 1) (by decide)).trans
            (blpSuper_stepAt_aux1 t)
        set z := blpSuperBlockSpec.valAt J a (blpSuperBlockSpec.stepAuxBase J v.val s)
          (by simpa using blpSuperBlockSpec.stepAux_lt J v.isLt hs (k := 0) (by decide))
          (n := 6) (by simpa using harAux0)
        obtain ⟨rz0, hrzEq⟩ := Quotient.exists_rep z
        let rz : BLPElem 6 := rz0
        change (quotMk blpSuperDesc).toFun rz = z at hrzEq
        have hMemG : ∀ e ∈ (blpSuperBlockSpec.stepAt t).eqs,
            ((e.lhs.resolve (blpSuperBlockSpec.nodeIdx J v.val s)
                (blpSuperBlockSpec.nodeIdx J v.val (s + 1)) (blpSuperBlockSpec.refIdx J.size)
                (blpSuperBlockSpec.stepAuxBase J v.val s),
              e.rhs.resolve (blpSuperBlockSpec.nodeIdx J v.val s)
                (blpSuperBlockSpec.nodeIdx J v.val (s + 1)) (blpSuperBlockSpec.refIdx J.size)
                (blpSuperBlockSpec.stepAuxBase J v.val s)), e.map) ∈
            blpSuperBlockSpec.blockEqs J := fun e he =>
          blpSuperBlockSpec.mem_blockEqs_step J v hs (List.mem_map.mpr ⟨e, he, rfl⟩)
        have hmP : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 4, 4] rfl
            (fun y hy => by change y < 5; simp at hy; omega) =
            bsgMapBase := by funext k; fin_cases k <;> rfl
        have hmN0 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 0, 4] rfl
            (fun y hy => by change y < 5; simp at hy; omega) =
            bsgMapAdd0 := by funext k; fin_cases k <;> rfl
        have hmN1 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 1, 4] rfl
            (fun y hy => by change y < 5; simp at hy; omega) =
            bsgMapAdd1 := by funext k; fin_cases k <;> rfl
        have hmN2 : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 2, 4] rfl
            (fun y hy => by change y < 5; simp at hy; omega) =
            bsgMapAdd2 := by funext k; fin_cases k <;> rfl
        have hrzU : ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩ ∈ (blpSuperBlockSpec.stepAt t).eqs →
            ∃ j m n o : ℕ+, rz.val 0 = (m.val : ℚ) / 2 ^ j.val ∧
              rz.val 1 = (n.val : ℚ) / 2 ^ j.val ∧ rz.val 2 = (o.val : ℚ) / 2 ^ j.val ∧
              rz.val 3 = 1 / 2 ^ j.val := by
          intro hpm
          have hEp := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a (hMemG _ hpm)
            (n₁ := 5) (n₂ := 6) (blpSuperBlockSpec.blockArs_getD_node J v.isLt (le_of_lt hs))
            (by simpa using harAux0)
          have heqY : descEquiv blpSuperDesc (n := 5) ry (blpMinion.minor rz bsgMapBase) := by
            apply (quotMk_eq_iff blpSuperDesc).mp
            change (quotMk blpSuperDesc).toFun ry =
              (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun rz) bsgMapBase
            erw [hryEq, hEp, hrzEq, ← hmP]; rfl
          obtain ⟨j, m, n, o, h0, h1, h2, h3⟩ := blpSuperInterp_isDescStable.1 heqY hryU
          have mb := blpSuper_minor_base rz
          change (blpMinion.minor rz bsgMapBase).val 0 = _ at h0
          change (blpMinion.minor rz bsgMapBase).val 1 = _ at h1
          change (blpMinion.minor rz bsgMapBase).val 2 = _ at h2
          change (blpMinion.minor rz bsgMapBase).val 3 = _ at h3
          rw [mb.1] at h0; rw [mb.2.1] at h1; rw [mb.2.2.1] at h2; rw [mb.2.2.2] at h3
          exact ⟨j, m, n, o, h0, h1, h2, h3⟩
        have hAuxSw : ∀ {m1 m2 : List ℕ}
            (hm1l : m1.length = (6 : ℕ+).val) (hm2l : m2.length = (6 : ℕ+).val)
            (hm1b : ∀ y ∈ m1, y < (3 : ℕ+).val) (hm2b : ∀ y ∈ m2, y < (3 : ℕ+).val),
            ⟨.aux 1, .aux 0, m1⟩ ∈ (blpSuperBlockSpec.stepAt t).eqs →
            ⟨.aux 1, .aux 0, m2⟩ ∈ (blpSuperBlockSpec.stepAt t).eqs →
            (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun rz)
              (rawMinorMap (n₁ := 3) (n₂ := 6) m1 hm1l hm1b) =
            (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun rz)
              (rawMinorMap (n₁ := 3) (n₂ := 6) m2 hm2l hm2b) := by
          intro m1 m2 hm1l hm2l hm1b hm2b h1m h2m
          have hE1 := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a (hMemG _ h1m)
            (n₁ := 3) (n₂ := 6) harAux1 (by simpa using harAux0)
          have hE2 := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a (hMemG _ h2m)
            (n₁ := 3) (n₂ := 6) harAux1 (by simpa using harAux0)
          erw [hrzEq]; exact hE1.symm.trans hE2
        have hAuxEq : ∀ (p : Fin (6 : ℕ+)) (hp : p ≠ 4) (m1 m2 : List ℕ)
            (hm1l : m1.length = (6 : ℕ+).val) (hm2l : m2.length = (6 : ℕ+).val)
            (hm1b : ∀ y ∈ m1, y < (3 : ℕ+).val) (hm2b : ∀ y ∈ m2, y < (3 : ℕ+).val),
            rawMinorMap (n₁ := 3) (n₂ := 6) m1 hm1l hm1b = blpProjPair3 p 4 →
            rawMinorMap (n₁ := 3) (n₂ := 6) m2 hm2l hm2b = blpProjPair3 4 p →
            ⟨.aux 1, .aux 0, m1⟩ ∈ (blpSuperBlockSpec.stepAt t).eqs →
            ⟨.aux 1, .aux 0, m2⟩ ∈ (blpSuperBlockSpec.stepAt t).eqs →
            rz.val p = rz.val 4 := by
          intro p hp m1 m2 hm1l hm2l hm1b hm2b h1 h2 h1m h2m
          have hsw := hAuxSw hm1l hm2l hm1b hm2b h1m h2m
          rw [h1, h2] at hsw; exact blpSuper_quot_eq_of_swap hp hsw
        match ht : t with
        | 0 | _ + 6 =>
          obtain ⟨j, m, n, o, h0, h1, h2, h3⟩ := hrzU (by simp [ht])
          have h34 := hAuxEq 3 (by decide) [2, 2, 2, 0, 1, 2] [2, 2, 2, 1, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [ht]) (by simp [ht])
          have hEn := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩ (by simp [ht]))
            (n₁ := 5) (n₂ := 6) (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have ma := blpSuper_minor_add0 rz
          let w : BLPElem 5 := blpMinion.minor rz bsgMapAdd0
          have hwU : w ∈ blpSuperInterp.dom.pred := ⟨j, m + 1, n, o,
            by dsimp only [w]; rw [ma.1, ← h34, h0, h3, ← add_div]; simp [PNat.add_coe],
            ma.2.1.trans h1, ma.2.2.1.trans h2, ma.2.2.2.trans h3⟩
          exact ⟨w, hwU, by
            change (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun rz) bsgMapAdd0 = _
            erw [hrzEq, ← hmN0]; exact hEn.symm⟩
        | 1 =>
          obtain ⟨j, m, n, o, h0, h1, h2, h3⟩ := hrzU (by simp [ht])
          have h34 := hAuxEq 3 (by decide) [2, 2, 2, 0, 1, 2] [2, 2, 2, 1, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [ht]) (by simp [ht])
          have hEn := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩ (by simp [ht]))
            (n₁ := 5) (n₂ := 6) (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have ma := blpSuper_minor_add1 rz
          let w : BLPElem 5 := blpMinion.minor rz bsgMapAdd1
          have hwU : w ∈ blpSuperInterp.dom.pred := ⟨j, m, n + 1, o, ma.1.trans h0,
            by dsimp only [w]; rw [ma.2.1, ← h34, h1, h3, ← add_div]; simp [PNat.add_coe],
            ma.2.2.1.trans h2, ma.2.2.2.trans h3⟩
          exact ⟨w, hwU, by
            change (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun rz) bsgMapAdd1 = _
            erw [hrzEq, ← hmN1]; exact hEn.symm⟩
        | 2 =>
          obtain ⟨j, m, n, o, h0, h1, h2, h3⟩ := hrzU (by simp [ht])
          have h34 := hAuxEq 3 (by decide) [2, 2, 2, 0, 1, 2] [2, 2, 2, 1, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [ht]) (by simp [ht])
          have hEn := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩ (by simp [ht]))
            (n₁ := 5) (n₂ := 6) (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have ma := blpSuper_minor_add2 rz
          let w : BLPElem 5 := blpMinion.minor rz bsgMapAdd2
          have hwU : w ∈ blpSuperInterp.dom.pred := ⟨j, m, n, o + 1, ma.1.trans h0, ma.2.1.trans h1,
            by dsimp only [w]; rw [ma.2.2.1, ← h34, h2, h3, ← add_div]; simp [PNat.add_coe],
            ma.2.2.2.trans h3⟩
          exact ⟨w, hwU, by
            change (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun rz) bsgMapAdd2 = _
            erw [hrzEq, ← hmN2]; exact hEn.symm⟩
        | 3 =>
          obtain ⟨j, m, n, o, h0, h1, h2, h3⟩ := hrzU (by simp [ht])
          have h04 := hAuxEq 0 (by decide) [0, 2, 2, 2, 1, 2] [1, 2, 2, 2, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [ht]) (by simp [ht])
          have hEn := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩ (by simp [ht]))
            (n₁ := 5) (n₂ := 6) (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have ma := blpSuper_minor_add0 rz
          let w : BLPElem 5 := blpMinion.minor rz bsgMapAdd0
          have hwU : w ∈ blpSuperInterp.dom.pred := ⟨j, 2 * m, n, o,
            by dsimp only [w]; rw [ma.1, ← h04, h0, ← add_div]
               simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring,
            ma.2.1.trans h1, ma.2.2.1.trans h2, ma.2.2.2.trans h3⟩
          exact ⟨w, hwU, by
            change (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun rz) bsgMapAdd0 = _
            erw [hrzEq, ← hmN0]; exact hEn.symm⟩
        | 4 =>
          obtain ⟨j, m, n, o, h0, h1, h2, h3⟩ := hrzU (by simp [ht])
          have h14 := hAuxEq 1 (by decide) [2, 0, 2, 2, 1, 2] [2, 1, 2, 2, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [ht]) (by simp [ht])
          have hEn := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩ (by simp [ht]))
            (n₁ := 5) (n₂ := 6) (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have ma := blpSuper_minor_add1 rz
          let w : BLPElem 5 := blpMinion.minor rz bsgMapAdd1
          have hwU : w ∈ blpSuperInterp.dom.pred := ⟨j, m, 2 * n, o, ma.1.trans h0,
            by dsimp only [w]; rw [ma.2.1, ← h14, h1, ← add_div]
               simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring,
            ma.2.2.1.trans h2, ma.2.2.2.trans h3⟩
          exact ⟨w, hwU, by
            change (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun rz) bsgMapAdd1 = _
            erw [hrzEq, ← hmN1]; exact hEn.symm⟩
        | 5 =>
          obtain ⟨j, m, n, o, h0, h1, h2, h3⟩ := hrzU (by simp [ht])
          have h24 := hAuxEq 2 (by decide) [2, 2, 0, 2, 1, 2] [2, 2, 1, 2, 0, 2] rfl rfl
            (fun y hy => by change y < 3; simp at hy; omega)
            (fun y hy => by change y < 3; simp at hy; omega)
            (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
            (by simp [ht]) (by simp [ht])
          have hEn := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩ (by simp [ht]))
            (n₁ := 5) (n₂ := 6) (blpSuperBlockSpec.blockArs_getD_node J v.isLt hs1)
            (by simpa using harAux0)
          have ma := blpSuper_minor_add2 rz
          let w : BLPElem 5 := blpMinion.minor rz bsgMapAdd2
          have hwU : w ∈ blpSuperInterp.dom.pred := ⟨j, m, n, 2 * o, ma.1.trans h0, ma.2.1.trans h1,
            by dsimp only [w]; rw [ma.2.2.1, ← h24, h2, ← add_div]
               simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring,
            ma.2.2.2.trans h3⟩
          exact ⟨w, hwU, by
            change (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun rz) bsgMapAdd2 = _
            erw [hrzEq, ← hmN2]; exact hEn.symm⟩
    have hL := hstepU L le_rfl
    have hnodeL : blpSuperBlockSpec.nodeIdx J v.val L =
        (blpSuperBlockSpec.globArs J.size).length + v.val :=
      blpSuperBlockSpec.nodeIdx_length J v.val
    have hvalEq : ∀ {i₁ i₂ : ℕ} (hi : i₁ = i₂) (hlt₁ hlt₂) (har₁ har₂),
        blpSuperBlockSpec.valAt J a i₁ hlt₁ (n := blpSuperBlockSpec.domAr) har₁ =
        blpSuperBlockSpec.valAt J a i₂ hlt₂ (n := blpSuperBlockSpec.domAr) har₂ :=
      fun hi _ _ _ _ => by subst hi; rfl
    exact hvalEq hnodeL (blpSuperBlockSpec.nodeIdx_lt J v.isLt le_rfl)
      (blpSuperBlockSpec.vert_lt J v.isLt)
      (blpSuperBlockSpec.blockArs_getD_node J v.isLt le_rfl)
      (blpSuperBlockSpec.blockArs_getD_vert J v.isLt) ▸ hL
  refR a R r := by
    have hRef := blpSuper_ref_mem_Dp J a
    have hRefSwap : ∀ (R0 : superGridSig.Sym) (r0 : Fin (J.rels R0).length)
        (p : Fin (6 : ℕ+)) (hp : p ≠ 4) (m1 m2 : List ℕ)
        (hm1l : m1.length = (6 : ℕ+).val) (hm2l : m2.length = (6 : ℕ+).val)
        (hm1b : ∀ y ∈ m1, y < (3 : ℕ+).val) (hm2b : ∀ y ∈ m2, y < (3 : ℕ+).val)
        (h1 : rawMinorMap (n₁ := 3) (n₂ := 6) m1 hm1l hm1b = blpProjPair3 p 4)
        (h2 : rawMinorMap (n₁ := 3) (n₂ := 6) m2 hm2l hm2b = blpProjPair3 4 p)
        (hAr : blpSuperBlockSpec.relAr R0 = 6)
        (hGad : blpSuperBlockSpec.relGadget R0 =
          ⟨[3], [⟨.aux 0, .prev, m1⟩, ⟨.aux 0, .prev, m2⟩]⟩),
        blpSuperBlockSpec.valAt J a (blpSuperBlockSpec.relBase J R0 r0.val)
          (by
            have h0 := blpSuperBlockSpec.relStride_pos R0
            simpa using blpSuperBlockSpec.rel_lt J R0 r0.isLt (j := 0) h0)
          (n := 6)
          (by
            have h0 := blpSuperBlockSpec.relStride_pos R0
            have h := blpSuperBlockSpec.blockArs_getD_rel J R0 r0.isLt (j := 0) h0
            simpa [hAr] using h) ∈
          ((⟨6, {g : BLPElem 6 | g.val p = g.val 4}⟩ :
            MinionProp blpMinion).quot blpSuperDesc).pred := by
      intro R0 r0 p hp m1 m2 hm1l hm2l hm1b hm2b h1 h2 hAr hGad
      have h0 := blpSuperBlockSpec.relStride_pos R0
      have har0 : (blpSuperBlockSpec.blockArs J).getD
          (blpSuperBlockSpec.relBase J R0 r0.val) 0 = (6 : ℕ+).val := by
        have h := blpSuperBlockSpec.blockArs_getD_rel J R0 r0.isLt (j := 0) h0
        simpa [hAr] using h
      have har1 : (blpSuperBlockSpec.blockArs J).getD
          (blpSuperBlockSpec.relBase J R0 r0.val + 1) 0 = (3 : ℕ+).val := by
        have h := blpSuperBlockSpec.blockArs_getD_rel J R0 r0.isLt (j := 1)
          (by rw [blpSuperBlockSpec.relStride_eq R0, hGad]; dsimp only; decide)
        simpa [hGad] using h
      obtain ⟨x0, hx⟩ := Quotient.exists_rep (blpSuperBlockSpec.valAt J a
        (blpSuperBlockSpec.relBase J R0 r0.val)
        (by simpa using blpSuperBlockSpec.rel_lt J R0 r0.isLt (j := 0) h0) har0)
      let x : BLPElem 6 := x0
      change (quotMk blpSuperDesc).toFun x = _ at hx
      have hE1 := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (blpSuperBlockSpec.mem_blockEqs_relGadget J R0 r0
          (e := ((blpSuperBlockSpec.relBase J R0 r0.val + 1,
            blpSuperBlockSpec.relBase J R0 r0.val), m1))
          (by simp [hGad])) (n₁ := 3) (n₂ := 6) har1 har0
      have hE2 := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (blpSuperBlockSpec.mem_blockEqs_relGadget J R0 r0
          (e := ((blpSuperBlockSpec.relBase J R0 r0.val + 1,
            blpSuperBlockSpec.relBase J R0 r0.val), m2))
          (by simp [hGad])) (n₁ := 3) (n₂ := 6) har1 har0
      have hsw := hE1.symm.trans hE2; dsimp only at hsw; erw [h1, h2, ← hx] at hsw
      exact ⟨x, blpSuper_quot_eq_of_swap hp hsw, hx⟩
    cases R with
    | O =>
      have harO : (blpSuperBlockSpec.blockArs J).getD
          (blpSuperBlockSpec.relBase J .O r.val) 0 = (5 : ℕ+).val := by
        simpa using blpSuperBlockSpec.blockArs_getD_rel J .O r.isLt (j := 0) (by decide)
      obtain ⟨x0, hx⟩ := Quotient.exists_rep (blpSuperBlockSpec.valAt J a
        (blpSuperBlockSpec.relBase J .O r.val)
        (by simpa using blpSuperBlockSpec.rel_lt J .O r.isLt (j := 0) (by decide)) harO)
      let x : BLPElem 5 := x0
      change (quotMk blpSuperDesc).toFun x = _ at hx
      have hEqRef := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (blpSuperBlockSpec.mem_blockEqs_relGadget J .O r
          (e := ((blpSuperBlockSpec.refIdx J.size, blpSuperBlockSpec.relBase J .O r.val),
            [0, 1, 1, 1, 1]))
          (List.mem_map.mpr ⟨⟨.ref, .prev, [0, 1, 1, 1, 1]⟩, List.Mem.head _, rfl⟩))
        (n₁ := 2) (n₂ := 5)
        ((blpSuperBlockSpec.blockArs_getD_glob J (blpSuperBlockSpec.refIdx_lt J.size)).trans
          (blpSuperBlockSpec.refAr_eq J.size)) harO
      have hmRef : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 0 := by funext k; fin_cases k <;> rfl
      obtain ⟨i, hi⟩ := hRef (blpMinion.minor x (projCoord2 0)) (by
        change (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun x) (projCoord2 0) = _
        erw [hx, ← hmRef]; exact hEqRef.symm)
      change (blpMinion.minor x (projCoord2 0)).val 0 = _ at hi
      rw [blp_minor_projCoord2_val0] at hi
      have hPair : ∀ (jAux : ℕ) (hjAux : jAux < 3) (m1 m2 : List ℕ)
          (hm1l : m1.length = 5) (hm2l : m2.length = 5)
          (hm1b : ∀ y ∈ m1, y < 3) (hm2b : ∀ y ∈ m2, y < 3)
          (p q : Fin (5 : ℕ+)) (hpq : p ≠ q),
          rawMinorMap (n₁ := 3) (n₂ := 5) m1 hm1l hm1b = blpProjPair3 p q →
          rawMinorMap (n₁ := 3) (n₂ := 5) m2 hm2l hm2b = blpProjPair3 q p →
          ((blpSuperBlockSpec.relBase J .O r.val + 1 + jAux,
            blpSuperBlockSpec.relBase J .O r.val), m1) ∈ blpSuperBlockSpec.blockEqs J →
          ((blpSuperBlockSpec.relBase J .O r.val + 1 + jAux,
            blpSuperBlockSpec.relBase J .O r.val), m2) ∈ blpSuperBlockSpec.blockEqs J →
          x.val p = x.val q := fun jAux hjAux m1 m2 hm1l hm2l hm1b hm2b p q hpq h1 h2 he1 he2 => by
        have harA : (blpSuperBlockSpec.blockArs J).getD
            (blpSuperBlockSpec.relBase J .O r.val + (1 + jAux)) 0 = (3 : ℕ+).val := by
          have h := blpSuperBlockSpec.blockArs_getD_rel J .O r.isLt (j := 1 + jAux)
            (by rw [blpSuperBlockSpec.relStride_eq .O]; simp; omega)
          have h3 : (5 :: [3, 3, 3]).getD (1 + jAux) 0 = 3 := by
            rcases (show jAux = 0 ∨ jAux = 1 ∨ jAux = 2 by omega) with rfl | rfl | rfl <;> rfl
          exact h.trans h3
        have hE1 := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a he1 (n₁ := 3) (n₂ := 5)
          (by rwa [Nat.add_assoc]) harO
        have hE2 := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a he2 (n₁ := 3) (n₂ := 5)
          (by rwa [Nat.add_assoc]) harO
        have hsw := hE1.symm.trans hE2; erw [h1, h2, ← hx] at hsw
        exact blpSuper_quot_eq_of_swap hpq hsw
      have hx01 := hPair 0 (by decide) [0, 1, 2, 2, 2] [1, 0, 2, 2, 2] rfl rfl
        (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 1 (by decide)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
        (blpSuperBlockSpec.mem_blockEqs_relGadget J .O r
          (List.mem_map.mpr ⟨⟨.aux 0, .prev, [0, 1, 2, 2, 2]⟩,
            List.Mem.tail _ (List.Mem.head _), rfl⟩))
        (blpSuperBlockSpec.mem_blockEqs_relGadget J .O r
          (List.mem_map.mpr ⟨⟨.aux 0, .prev, [1, 0, 2, 2, 2]⟩,
            List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩))
      have hx02 := hPair 1 (by decide) [0, 2, 1, 2, 2] [1, 2, 0, 2, 2] rfl rfl
        (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 2 (by decide)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
        (blpSuperBlockSpec.mem_blockEqs_relGadget J .O r
          (List.mem_map.mpr ⟨⟨.aux 1, .prev, [0, 2, 1, 2, 2]⟩,
            List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl⟩))
        (blpSuperBlockSpec.mem_blockEqs_relGadget J .O r
          (List.mem_map.mpr ⟨⟨.aux 1, .prev, [1, 2, 0, 2, 2]⟩,
            List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.head _)))), rfl⟩))
      have hx03 := hPair 2 (by decide) [0, 2, 2, 1, 2] [1, 2, 2, 0, 2] rfl rfl
        (fun y hy => by simp at hy; omega) (fun y hy => by simp at hy; omega) 0 3 (by decide)
        (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
        (blpSuperBlockSpec.mem_blockEqs_relGadget J .O r
          (List.mem_map.mpr ⟨⟨.aux 2, .prev, [0, 2, 2, 1, 2]⟩,
            List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.head _))))), rfl⟩))
        (blpSuperBlockSpec.mem_blockEqs_relGadget J .O r
          (List.mem_map.mpr ⟨⟨.aux 2, .prev, [1, 2, 2, 0, 2]⟩,
            List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), rfl⟩))
      have hiPos := blpSuper_pnat_of_four_inv_pow hi (hx01.symm.trans hi)
        (hx02.symm.trans hi) (hx03.symm.trans hi)
      exact ⟨x, ⟨⟨i, hiPos⟩, hi, hx01.symm.trans hi, hx02.symm.trans hi, hx03.symm.trans hi⟩, hx⟩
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
  has_compat := blpSuperBlockSpec.has_compat_of_proj blpSuperInterp
    (fun R => by cases R <;> rfl)
    (fun R i k => by cases R <;> fin_cases i <;> fin_cases k <;> rfl) J

private theorem three_mul_superGridBound_le_pow2 (N : ℕ) :
    3 * (6 * (N + 1) * 2 ^ (3 * N + 2)) + 1 ≤ 2 ^ (4 * N + 7) := by
  have hN : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
  set X : ℕ := (N + 1) * 2 ^ (3 * N + 2)
  have hp : 1 ≤ X := Nat.mul_pos (Nat.succ_pos N) (Nat.pow_pos (by decide))
  have h1 : 3 * (6 * (N + 1) * 2 ^ (3 * N + 2)) + 1 ≤ 19 * X := by
    have hmul : 6 * (N + 1) * 2 ^ (3 * N + 2) = 6 * X := by dsimp [X]; ring
    rw [hmul]; omega
  have h2 : 19 * X ≤ 32 * 2 ^ N * 2 ^ (3 * N + 2) := by
    calc 19 * ((N + 1) * 2 ^ (3 * N + 2))
        = (19 * (N + 1)) * 2 ^ (3 * N + 2) := by ring
      _ ≤ (32 * (N + 1)) * 2 ^ (3 * N + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ (32 * 2 ^ N) * 2 ^ (3 * N + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
  have h3 : 32 * 2 ^ N * 2 ^ (3 * N + 2) = 2 ^ (4 * N + 7) := by
    have h32 : (32 : ℕ) = 2 ^ 5 := by decide
    rw [h32, ← pow_add, ← pow_add]; congr 1; omega
  omega

private def blpSuperCoord (J : FinRelStruct superGridSig) (v : Fin J.size) : ℕ × (ℕ × ℕ) :=
  (superGridCoordsPoly J).getD v.val (1, (1, 1))

private def blpSuperWK (k : ℕ) : BLPElem 2 :=
  blpElem2 (1 / (2 : ℚ) ^ k) (by positivity) (by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow)

private def blpSuperZK (k : ℕ) : BLPElem 3 :=
  blpElem3 (1 / (2 : ℚ) ^ (k + 1)) (1 / (2 : ℚ) ^ (k + 1))
    (by positivity) (by positivity) (by
      rw [pow_succ]; have : (1 : ℚ) / ((2 : ℚ) ^ k * 2) + 1 / ((2 : ℚ) ^ k * 2) =
        1 / (2 : ℚ) ^ k := by ring
      rw [this, div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow)

private def blpSuperMkV (j a b c : ℕ) (h : a + b + c + 1 ≤ 2 ^ j) : BLPElem 5 :=
  blpElem5 ((a : ℚ) / (2 : ℚ) ^ j) ((b : ℚ) / (2 : ℚ) ^ j) ((c : ℚ) / (2 : ℚ) ^ j)
    (1 / (2 : ℚ) ^ j) (by positivity) (by positivity) (by positivity) (by positivity)
    (nat_div_pow2_sum_le_one h)

private def blpSuperMkE (j a b c e : ℕ) (h : a + b + c + 1 + e ≤ 2 ^ j) : BLPElem 6 :=
  blpElem6 ((a : ℚ) / (2 : ℚ) ^ j) ((b : ℚ) / (2 : ℚ) ^ j) ((c : ℚ) / (2 : ℚ) ^ j)
    (1 / (2 : ℚ) ^ j) ((e : ℚ) / (2 : ℚ) ^ j) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (nat_div_pow2_sum5_le_one h)

private def blpSuperMkPair (j a : ℕ) (h : a + a ≤ 2 ^ j) : BLPElem 3 :=
  blpElem3 ((a : ℚ) / (2 : ℚ) ^ j) ((a : ℚ) / (2 : ℚ) ^ j) (by positivity) (by positivity) (by
    rw [← add_div, div_le_one (by positivity), ← Nat.cast_add]; exact_mod_cast h)

private def blpSuperGlobVals (j : ℕ) : List (Σ n : ℕ+, blpMinion.Elem n) :=
  (List.range j).flatMap (fun k => [⟨2, blpSuperWK k⟩, ⟨3, blpSuperZK k⟩]) ++ [⟨2, blpSuperWK j⟩]

private theorem blpSuperGlobVals_map (N : ℕ) :
    (blpSuperGlobVals (4 * N + 7)).map (fun p => p.1.val) = blpSuperBlockSpec.globArs N := by
  rw [blpSuperBlockSpec_globArs, blpHalveArs_eq]
  simp [blpSuperGlobVals, List.map_flatMap]

private theorem blpSuperGlobVals_getElem (j : ℕ) :
    (blpSuperGlobVals j).length = 2 * j + 1 ∧
    (∀ k, k ≤ j → ∀ (h : 2 * k < (blpSuperGlobVals j).length),
      (blpSuperGlobVals j)[2 * k]'h = ⟨2, blpSuperWK k⟩) ∧
    (∀ k, k < j → ∀ (h : 2 * k + 1 < (blpSuperGlobVals j).length),
      (blpSuperGlobVals j)[2 * k + 1]'h = ⟨3, blpSuperZK k⟩) := by
  have hcongr : ∀ {l₁ l₂ : List (Σ m : ℕ+, blpMinion.Elem m)} (he : l₁ = l₂) {i}
      (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
    intro _ _ he _ _ _; subst he; rfl
  have hfm : ∀ n : ℕ,
      ((List.range n).flatMap fun i =>
        ([⟨2, blpSuperWK i⟩, ⟨3, blpSuperZK i⟩] : List (Σ m : ℕ+, blpMinion.Elem m))).length =
        2 * n ∧
      (∀ k (hk : k < n) (h : 2 * k < _),
        ((List.range n).flatMap fun i =>
          ([⟨2, blpSuperWK i⟩, ⟨3, blpSuperZK i⟩] : List (Σ m : ℕ+, blpMinion.Elem m)))[2 * k]'h =
          ⟨2, blpSuperWK k⟩) ∧
      (∀ k (hk : k < n) (h : 2 * k + 1 < _),
        ((List.range n).flatMap fun i =>
          ([⟨2, blpSuperWK i⟩, ⟨3, blpSuperZK i⟩] :
            List (Σ m : ℕ+, blpMinion.Elem m)))[2 * k + 1]'h = ⟨3, blpSuperZK k⟩) := by
    intro n; induction n with
    | zero => exact ⟨rfl, fun _ h => by omega, fun _ h => by omega⟩
    | succ n ih =>
      have hsp : (List.range (n + 1)).flatMap
          (fun i => ([⟨2, blpSuperWK i⟩, ⟨3, blpSuperZK i⟩] : List (Σ m : ℕ+, blpMinion.Elem m))) =
          ((List.range n).flatMap fun i => [⟨2, blpSuperWK i⟩, ⟨3, blpSuperZK i⟩]) ++
            [⟨2, blpSuperWK n⟩, ⟨3, blpSuperZK n⟩] := by
        simp [List.range_succ, List.flatMap_append]
      have hlen : ((List.range (n + 1)).flatMap fun i =>
          ([⟨2, blpSuperWK i⟩, ⟨3, blpSuperZK i⟩] : List (Σ m : ℕ+, blpMinion.Elem m))).length =
          2 * (n + 1) := by rw [hsp]; simp [ih.1]; omega
      refine ⟨hlen, fun k hk h => ?_, fun k hk h => ?_⟩
      · rw [hcongr hsp h (by rw [← hsp]; exact h)]
        by_cases hkn : k < n
        · rw [List.getElem_append_left (by rw [ih.1]; omega)]; exact ih.2.1 k hkn _
        · have hkeq : k = n := by omega
          subst hkeq; rw [List.getElem_append_right (by rw [ih.1])]; simp [ih.1]
      · rw [hcongr hsp h (by rw [← hsp]; exact h)]
        by_cases hkn : k < n
        · rw [List.getElem_append_left (by rw [ih.1]; omega)]; exact ih.2.2 k hkn _
        · have hkeq : k = n := by omega
          subst hkeq; rw [List.getElem_append_right (by rw [ih.1]; omega)]; simp [ih.1]
  have hf := hfm j
  have hlen : (blpSuperGlobVals j).length = 2 * j + 1 := by
    simp [blpSuperGlobVals, hf.1]
  refine ⟨hlen, fun k hk h => ?_, fun k hk h => ?_⟩
  · dsimp only [blpSuperGlobVals] at h ⊢
    by_cases hlt : k < j
    · rw [List.getElem_append_left (by rw [hf.1]; omega)]; exact hf.2.1 k hlt _
    · have hkeq : k = j := by omega
      subst hkeq; rw [List.getElem_append_right (by rw [hf.1])]; simp [hf.1]
  · dsimp only [blpSuperGlobVals] at h ⊢
    rw [List.getElem_append_left (by rw [hf.1]; omega)]; exact hf.2.2 k hk _

private theorem blpSuper_globSat (J : FinRelStruct superGridSig) (e : RawMinorEq)
    (he : e ∈ blpSuperBlockSpec.globEqs J.size)
    (hl : e.1.1 < (blpSuperGlobVals (4 * J.size + 7)).length)
    (hr : e.1.2 < (blpSuperGlobVals (4 * J.size + 7)).length) :
    ∃ (hlen : e.2.length = ((blpSuperGlobVals (4 * J.size + 7))[e.1.2]'hr).1.val)
      (hlt : ∀ y ∈ e.2, y < ((blpSuperGlobVals (4 * J.size + 7))[e.1.1]'hl).1.val),
      ((blpSuperGlobVals (4 * J.size + 7))[e.1.1]'hl).2 =
        blpMinion.minor ((blpSuperGlobVals (4 * J.size + 7))[e.1.2]'hr).2
          (rawMinorMap e.2 hlen hlt) := by
  have hG := blpSuperGlobVals_getElem (4 * J.size + 7)
  have hIdx : ∀ {l : List (Σ n : ℕ+, blpMinion.Elem n)} {i₁ i₂ : ℕ} (hi : i₁ = i₂)
      (h1 : i₁ < l.length) (h2 : i₂ < l.length), l[i₁]'h1 = l[i₂]'h2 :=
    fun hi _ _ => by subst hi; rfl
  rw [blpSuperBlockSpec_globEqs, mem_blpHalveEqs_iff] at he
  rcases he with rfl | ⟨k, hk, rfl | rfl | rfl⟩
  · have hEq : ∀ {p q : Σ n : ℕ+, blpMinion.Elem n} (hp : p = ⟨2, blpSuperWK 0⟩)
        (hq : q = ⟨2, blpSuperWK 0⟩),
        ∃ (hlen : [0, 0].length = q.1.val) (hlt : ∀ y ∈ [0, 0], y < p.1.val),
          p.2 = blpMinion.minor q.2 (rawMinorMap [0, 0] hlen hlt) := by
      intro p q hp hq; subst hp; subst hq
      refine ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, ?_⟩
      apply blpElem2_eq_of_val0; rw [blpMinion_minor_val]
      have hf : Finset.univ.filter (fun i : Fin (2 : ℕ+) =>
          rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
            (fun y hy => by change y < 2; simp at hy; omega) i = 0) =
          Finset.univ := Finset.filter_true_of_mem (fun i _ => by fin_cases i <;> rfl)
      rw [hf, (blpSuperWK 0).sum_eq]; simp [blpSuperWK]
    exact hEq (hG.2.1 0 (Nat.zero_le _) hl) (hG.2.1 0 (Nat.zero_le _) hr)
  · have hEq : ∀ {p q : Σ n : ℕ+, blpMinion.Elem n} (hp : p = ⟨3, blpSuperZK k⟩)
        (hq : q = ⟨3, blpSuperZK k⟩),
        ∃ (hlen : [1, 0, 2].length = q.1.val) (hlt : ∀ y ∈ [1, 0, 2], y < p.1.val),
          p.2 = blpMinion.minor q.2 (rawMinorMap [1, 0, 2] hlen hlt) := by
      intro p q hp hq; subst hp; subst hq
      refine ⟨rfl, fun y hy => by change y < 3; simp at hy; omega, ?_⟩
      let πsw : Fin (3 : ℕ+) → Fin (3 : ℕ+) := ![1, 0, 2]
      have hm : rawMinorMap (n₁ := 3) (n₂ := 3) [1, 0, 2] rfl
          (fun y hy => by change y < 3; simp at hy; omega) = πsw := by
        funext i; fin_cases i <;> rfl
      have h0 : (blpMinion.minor (blpSuperZK k) πsw).val 0 = (blpSuperZK k).val 1 := by
        rw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun i : Fin (3 : ℕ+) => πsw i = 0) = {1} := by
          ext i; fin_cases i <;> decide
        rw [hf, Finset.sum_singleton]
      have h1 : (blpMinion.minor (blpSuperZK k) πsw).val 1 = (blpSuperZK k).val 0 := by
        rw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun i : Fin (3 : ℕ+) => πsw i = 1) = {0} := by
          ext i; fin_cases i <;> decide
        rw [hf, Finset.sum_singleton]
      rw [hm]; exact blpElem3_eq_of_coords (by rw [h0]; rfl) (by rw [h1]; rfl)
    exact hEq (hG.2.2 k hk hl) (hG.2.2 k hk hr)
  · have hEq : ∀ {p q : Σ n : ℕ+, blpMinion.Elem n} (hp : p = ⟨2, blpSuperWK k⟩)
        (hq : q = ⟨3, blpSuperZK k⟩),
        ∃ (hlen : [0, 0, 1].length = q.1.val) (hlt : ∀ y ∈ [0, 0, 1], y < p.1.val),
          p.2 = blpMinion.minor q.2 (rawMinorMap [0, 0, 1] hlen hlt) := by
      intro p q hp hq; subst hp; subst hq
      refine ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, ?_⟩
      let π001 : Fin (3 : ℕ+) → Fin (2 : ℕ+) := ![0, 0, 1]
      have hm : rawMinorMap (n₁ := 2) (n₂ := 3) [0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) = π001 := by
        funext i; fin_cases i <;> rfl
      rw [hm]; apply blpElem2_eq_of_val0; rw [blpMinion_minor_val]
      have hf : Finset.univ.filter (fun i : Fin (3 : ℕ+) => π001 i = 0) = {0, 1} := by
        ext i; fin_cases i <;> decide
      rw [hf, Finset.sum_pair (show (0 : Fin (3 : ℕ+)) ≠ 1 by decide)]
      simp only [blpSuperWK, blpSuperZK, blpElem2_val_zero, blpElem3_val_zero, blpElem3_val_one]
      rw [pow_succ]; ring
    exact hEq (hG.2.1 k (le_of_lt hk) hl) (hG.2.2 k hk hr)
  · have hEq : ∀ {p q : Σ n : ℕ+, blpMinion.Elem n} (hp : p = ⟨2, blpSuperWK (k + 1)⟩)
        (hq : q = ⟨3, blpSuperZK k⟩),
        ∃ (hlen : [0, 1, 1].length = q.1.val) (hlt : ∀ y ∈ [0, 1, 1], y < p.1.val),
          p.2 = blpMinion.minor q.2 (rawMinorMap [0, 1, 1] hlen hlt) := by
      intro p q hp hq; subst hp; subst hq
      refine ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, ?_⟩
      have hm : rawMinorMap (n₁ := 2) (n₂ := 3) [0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 (n := 3) 0 := by funext i; fin_cases i <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0 (by rw [blp_minor_projCoord2_val0]; rfl)
    have hgL : (blpSuperGlobVals (4 * J.size + 7))[2 * k + 2]'hl = ⟨2, blpSuperWK (k + 1)⟩ :=
      (hIdx (show 2 * k + 2 = 2 * (k + 1) by omega) hl (by omega)).trans (hG.2.1 (k + 1) hk _)
    exact hEq hgL (hG.2.2 k hk hr)

private theorem blpSuper_pair6 (j : ℕ) (p q : Fin (6 : ℕ+)) (hpq : p ≠ q) (m : List ℕ)
    (hml : m.length = (6 : ℕ+).val) (hmb : ∀ y ∈ m, y < (3 : ℕ+).val)
    (hpi : rawMinorMap (n₁ := 3) (n₂ := 6) m hml hmb = blpProjPair3 p q ∨
      rawMinorMap (n₁ := 3) (n₂ := 6) m hml hmb = blpProjPair3 q p)
    (a b c e : ℕ) (h : a + b + c + 1 + e ≤ 2 ^ j) (x : ℕ) (hx : x + x ≤ 2 ^ j)
    (hp : (blpSuperMkE j a b c e h).val p = (x : ℚ) / (2 : ℚ) ^ j)
    (hq : (blpSuperMkE j a b c e h).val q = (x : ℚ) / (2 : ℚ) ^ j) :
    blpSuperMkPair j x hx = blpMinion.minor (blpSuperMkE j a b c e h)
      (rawMinorMap (n₁ := 3) (n₂ := 6) m hml hmb) := by
  have h01 :
      (blpMinion.minor (blpSuperMkE j a b c e h)
        (rawMinorMap (n₁ := 3) (n₂ := 6) m hml hmb)).val 0 = (x : ℚ) / (2 : ℚ) ^ j ∧
      (blpMinion.minor (blpSuperMkE j a b c e h)
        (rawMinorMap (n₁ := 3) (n₂ := 6) m hml hmb)).val 1 = (x : ℚ) / (2 : ℚ) ^ j := by
    rcases hpi with h' | h' <;> rw [h']
    · exact ⟨(blp_minor_projPair3 _ hpq).1.trans hp, (blp_minor_projPair3 _ hpq).2.trans hq⟩
    · exact ⟨(blp_minor_projPair3 _ hpq.symm).1.trans hq,
        (blp_minor_projPair3 _ hpq.symm).2.trans hp⟩
  exact blpElem3_eq_of_coords h01.1.symm h01.2.symm

private theorem blpSuper_origPair (j : ℕ) (h4 : 1 + 1 + 1 + 1 ≤ 2 ^ j) (h2 : 1 + 1 ≤ 2 ^ j)
    (p q : Fin (5 : ℕ+)) (hpq : p ≠ q) (m : List ℕ) (hml : m.length = (5 : ℕ+).val)
    (hmb : ∀ y ∈ m, y < (3 : ℕ+).val)
    (hpi : rawMinorMap (n₁ := 3) (n₂ := 5) m hml hmb = blpProjPair3 p q ∨
      rawMinorMap (n₁ := 3) (n₂ := 5) m hml hmb = blpProjPair3 q p)
    (hp : (blpSuperMkV j 1 1 1 h4).val p = 1 / (2 : ℚ) ^ j)
    (hq : (blpSuperMkV j 1 1 1 h4).val q = 1 / (2 : ℚ) ^ j) :
    blpSuperMkPair j 1 h2 = blpMinion.minor (blpSuperMkV j 1 1 1 h4)
      (rawMinorMap (n₁ := 3) (n₂ := 5) m hml hmb) := by
  have h01 :
      (blpMinion.minor (blpSuperMkV j 1 1 1 h4)
        (rawMinorMap (n₁ := 3) (n₂ := 5) m hml hmb)).val 0 = 1 / (2 : ℚ) ^ j ∧
      (blpMinion.minor (blpSuperMkV j 1 1 1 h4)
        (rawMinorMap (n₁ := 3) (n₂ := 5) m hml hmb)).val 1 = 1 / (2 : ℚ) ^ j := by
    rcases hpi with h' | h' <;> rw [h']
    · exact ⟨(blp_minor_projPair3 _ hpq).1.trans hp, (blp_minor_projPair3 _ hpq).2.trans hq⟩
    · exact ⟨(blp_minor_projPair3 _ hpq.symm).1.trans hq,
        (blp_minor_projPair3 _ hpq.symm).2.trans hp⟩
  exact blpElem3_eq_of_coords (by simpa [blpSuperMkPair] using h01.1.symm)
    (by simpa [blpSuperMkPair] using h01.2.symm)

private theorem blpSuper_origRef (j : ℕ) (h4 : 1 + 1 + 1 + 1 ≤ 2 ^ j) :
    blpSuperWK j = blpMinion.minor (blpSuperMkV j 1 1 1 h4)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
      (fun y hy => by change y < 2; simp at hy; omega) =
      projCoord2 (n := 5) 0 := by funext k; fin_cases k <;> rfl
  rw [hm]; exact blpElem2_eq_of_val0 (by
    rw [blp_minor_projCoord2_val0]; simp [blpSuperWK, blpSuperMkV])

private theorem blpSuper_base (j a b c e : ℕ) (h : a + b + c + 1 + e ≤ 2 ^ j) :
    blpSuperMkV j a b c (by omega) = blpMinion.minor (blpSuperMkE j a b c e h)
      (rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 4, 4] rfl
        (fun y hy => by change y < 5; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 4, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) =
      bsgMapBase := by funext k; fin_cases k <;> rfl
  rw [hm]; have m := blpSuper_minor_base (blpSuperMkE j a b c e h)
  exact blpElem5_eq_of_coords m.1.symm m.2.1.symm m.2.2.1.symm m.2.2.2.symm

private theorem blpSuper_add0 (j a b c e : ℕ) (h : a + b + c + 1 + e ≤ 2 ^ j) :
    blpSuperMkV j (a + e) b c (by omega) = blpMinion.minor (blpSuperMkE j a b c e h)
      (rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 0, 4] rfl
        (fun y hy => by change y < 5; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 0, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) =
      bsgMapAdd0 := by funext k; fin_cases k <;> rfl
  rw [hm]; have m := blpSuper_minor_add0 (blpSuperMkE j a b c e h)
  exact blpElem5_eq_of_coords
    (by rw [m.1]; simp [blpSuperMkV, blpSuperMkE, add_div])
    m.2.1.symm m.2.2.1.symm m.2.2.2.symm

private theorem blpSuper_add1 (j a b c e : ℕ) (h : a + b + c + 1 + e ≤ 2 ^ j) :
    blpSuperMkV j a (b + e) c (by omega) = blpMinion.minor (blpSuperMkE j a b c e h)
      (rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 1, 4] rfl
        (fun y hy => by change y < 5; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 1, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) =
      bsgMapAdd1 := by funext k; fin_cases k <;> rfl
  rw [hm]; have m := blpSuper_minor_add1 (blpSuperMkE j a b c e h)
  exact blpElem5_eq_of_coords m.1.symm
    (by rw [m.2.1]; simp [blpSuperMkV, blpSuperMkE, add_div])
    m.2.2.1.symm m.2.2.2.symm

private theorem blpSuper_add2 (j a b c e : ℕ) (h : a + b + c + 1 + e ≤ 2 ^ j) :
    blpSuperMkV j a b (c + e) (by omega) = blpMinion.minor (blpSuperMkE j a b c e h)
      (rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 2, 4] rfl
        (fun y hy => by change y < 5; simp at hy; omega)) := by
  have hm : rawMinorMap (n₁ := 5) (n₂ := 6) [0, 1, 2, 3, 2, 4] rfl
      (fun y hy => by change y < 5; simp at hy; omega) =
      bsgMapAdd2 := by funext k; fin_cases k <;> rfl
  rw [hm]; have m := blpSuper_minor_add2 (blpSuperMkE j a b c e h)
  exact blpElem5_eq_of_coords m.1.symm m.2.1.symm
    (by rw [m.2.2.1]; simp [blpSuperMkV, blpSuperMkE, add_div])
    m.2.2.2.symm

private theorem blpSuper_origSat (j : ℕ) (h4le : 1 + 1 + 1 + 1 ≤ 2 ^ j) (h2le : 1 + 1 ≤ 2 ^ j)
    (x : BLPElem 5) (hx : x = blpSuperMkV j 1 1 1 h4le)
    (refEl : Σ n : ℕ+, blpMinion.Elem n) (href : refEl = ⟨2, blpSuperWK j⟩)
    (globVals : List (Σ n : ℕ+, blpMinion.Elem n)) :
    blpSuperBlockSpec.originGadget.Sat ⟨5, x⟩ ⟨5, x⟩ refEl globVals
      [⟨3, blpSuperMkPair j 1 h2le⟩,
       ⟨3, blpSuperMkPair j 1 h2le⟩,
       ⟨3, blpSuperMkPair j 1 h2le⟩] := by
  subst hx; subst href
  intro e he
  change e ∈ blpSuperBlockSpec.originGadget.eqs at he
  simp only [blpSuperBlockSpec_originGadget, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, blpSuper_origRef j h4le⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpSuper_origPair j h4le h2le 0 1 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
        (by simp [blpSuperMkV]) (by simp [blpSuperMkV])⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpSuper_origPair j h4le h2le 0 1 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
        (by simp [blpSuperMkV]) (by simp [blpSuperMkV])⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpSuper_origPair j h4le h2le 0 2 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
        (by simp [blpSuperMkV]) (by simp [blpSuperMkV])⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpSuper_origPair j h4le h2le 0 2 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
        (by simp [blpSuperMkV]) (by simp [blpSuperMkV])⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpSuper_origPair j h4le h2le 0 3 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
        (by simp [blpSuperMkV]) (by simp [blpSuperMkV])⟩
  · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
      blpSuper_origPair j h4le h2le 0 3 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
        (by simp [blpSuperMkV]) (by simp [blpSuperMkV])⟩

private theorem blpSuperMkV_eq_of_coords {j a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    {h₁ : a₁ + b₁ + c₁ + 1 ≤ 2 ^ j} {h₂ : a₂ + b₂ + c₂ + 1 ≤ 2 ^ j}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    blpSuperMkV j a₁ b₁ c₁ h₁ = blpSuperMkV j a₂ b₂ c₂ h₂ := by
  subst ha hb hc; rfl

private theorem blpSuperMkV_eq_of_tuple {j : ℕ} {c₁ c₂ : ℕ × (ℕ × ℕ)}
    {h₁ : c₁.1 + c₁.2.1 + c₁.2.2 + 1 ≤ 2 ^ j} {h₂ : c₂.1 + c₂.2.1 + c₂.2.2 + 1 ≤ 2 ^ j}
    (h : c₁ = c₂) :
    blpSuperMkV j c₁.1 c₁.2.1 c₁.2.2 h₁ = blpSuperMkV j c₂.1 c₂.2.1 c₂.2.2 h₂ := by
  subst h; rfl

private theorem blpSuper_relCompat (J : FinRelStruct superGridSig)
    (F : RelHom J.toRelStruct superGridStruct)
    (hF : ∀ v : Fin J.size,
      (F.toFun v).fst.val = (blpSuperCoord J v).1 ∧
      (F.toFun v).snd.val = (blpSuperCoord J v).2.1 ∧
      (F.toFun v).thd.val = (blpSuperCoord J v).2.2)
    (hCoordBnd : ∀ v : Fin J.size,
      (blpSuperCoord J v).1 + (blpSuperCoord J v).2.1 + (blpSuperCoord J v).2.2 + 1 ≤
        2 ^ (4 * J.size + 7))
    (hRelSum : ∀ (R : superGridSig.Sym) (r : Fin (J.rels R).length),
      let c := blpSuperCoord J ((J.rels R)[r.val] 0)
      match R with
      | .O => 1 + 1 + 1 + 1 ≤ 2 ^ (4 * J.size + 7)
      | .E1 | .E2 | .E3 => c.1 + c.2.1 + c.2.2 + 1 + 1 ≤ 2 ^ (4 * J.size + 7)
      | .Ebb1 => c.1 + c.2.1 + c.2.2 + 1 + c.1 ≤ 2 ^ (4 * J.size + 7)
      | .Ebb2 => c.1 + c.2.1 + c.2.2 + 1 + c.2.1 ≤ 2 ^ (4 * J.size + 7)
      | .Ebb3 => c.1 + c.2.1 + c.2.2 + 1 + c.2.2 ≤ 2 ^ (4 * J.size + 7))
    (R : superGridSig.Sym) (r : Fin (J.rels R).length) (i : Fin (superGridSig.ar R)) :
    let j := 4 * J.size + 7
    let vertVal (v : Fin J.size) : BLPElem 5 :=
      blpSuperMkV j (blpSuperCoord J v).1 (blpSuperCoord J v).2.1 (blpSuperCoord J v).2.2
        (hCoordBnd v)
    let relVal : (R : superGridSig.Sym) → Fin (J.rels R).length →
        BLPElem (blpSuperBlockSpec.relAr R)
      | .O, r => blpSuperMkV j 1 1 1 (hRelSum .O r)
      | .E1, r => let c := blpSuperCoord J ((J.rels .E1)[r.val] 0)
                  blpSuperMkE j c.1 c.2.1 c.2.2 1 (hRelSum .E1 r)
      | .E2, r => let c := blpSuperCoord J ((J.rels .E2)[r.val] 0)
                  blpSuperMkE j c.1 c.2.1 c.2.2 1 (hRelSum .E2 r)
      | .E3, r => let c := blpSuperCoord J ((J.rels .E3)[r.val] 0)
                  blpSuperMkE j c.1 c.2.1 c.2.2 1 (hRelSum .E3 r)
      | .Ebb1, r => let c := blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)
                    blpSuperMkE j c.1 c.2.1 c.2.2 c.1 (hRelSum .Ebb1 r)
      | .Ebb2, r => let c := blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)
                    blpSuperMkE j c.1 c.2.1 c.2.2 c.2.1 (hRelSum .Ebb2 r)
      | .Ebb3, r => let c := blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)
                    blpSuperMkE j c.1 c.2.1 c.2.2 c.2.2 (hRelSum .Ebb3 r)
    vertVal (((J.rels R)[r.val]'r.isLt) i) =
      blpMinion.minor (relVal R r)
        (rawMinorMap (blpSuperBlockSpec.projMap R i) (blpSuperBlockSpec.projMap_len R i)
          (blpSuperBlockSpec.projMap_lt R i)) := by
  dsimp only
  cases R with
  | O =>
    fin_cases i
    have hFO : F.toFun ((J.rels .O)[r.val] 0) = ⟨1, 1, 1⟩ :=
      F.map_rel .O (J.rels .O)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .O)[r.val] 0)
    have h1 : (blpSuperCoord J ((J.rels .O)[r.val] 0)).1 = 1 := by
      rw [← hF0.1]; exact congrArg (fun p : SuperGridPt => p.fst.val) hFO
    have h2 : (blpSuperCoord J ((J.rels .O)[r.val] 0)).2.1 = 1 := by
      rw [← hF0.2.1]; exact congrArg (fun p : SuperGridPt => p.snd.val) hFO
    have h3 : (blpSuperCoord J ((J.rels .O)[r.val] 0)).2.2 = 1 := by
      rw [← hF0.2.2]; exact congrArg (fun p : SuperGridPt => p.thd.val) hFO
    have hmid : rawMinorMap (n₁ := 5) (n₂ := 5) [0, 1, 2, 3, 4] rfl
        (fun y hy => by change y < 5; simp at hy; omega) = id := by
      funext k; fin_cases k <;> rfl
    change blpSuperMkV _ (blpSuperCoord J ((J.rels .O)[r.val] 0)).1
        (blpSuperCoord J ((J.rels .O)[r.val] 0)).2.1
        (blpSuperCoord J ((J.rels .O)[r.val] 0)).2.2 _ =
      blpMinion.minor (blpSuperMkV _ 1 1 1 _) (rawMinorMap (n₁ := 5) (n₂ := 5) [0, 1, 2, 3, 4] _ _)
    rw [hmid]; erw [blpMinion.minor_id]
    exact blpSuperMkV_eq_of_coords h1 h2 h3
  | E1 =>
    have hFE : F.toFun ((J.rels .E1)[r.val] 1) =
        ⟨(F.toFun ((J.rels .E1)[r.val] 0)).fst + 1, (F.toFun ((J.rels .E1)[r.val] 0)).snd,
         (F.toFun ((J.rels .E1)[r.val] 0)).thd⟩ :=
      F.map_rel .E1 (J.rels .E1)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .E1)[r.val] 0); have hF1 := hF ((J.rels .E1)[r.val] 1)
    fin_cases i
    · exact blpSuper_base _ _ _ _ _ _
    · have hx : (blpSuperCoord J ((J.rels .E1)[r.val] 1)).1 =
          (blpSuperCoord J ((J.rels .E1)[r.val] 0)).1 + 1 := by rw [← hF0.1, ← hF1.1, hFE]; rfl
      have hy : (blpSuperCoord J ((J.rels .E1)[r.val] 1)).2.1 =
          (blpSuperCoord J ((J.rels .E1)[r.val] 0)).2.1 := by rw [← hF0.2.1, ← hF1.2.1, hFE]
      have hz : (blpSuperCoord J ((J.rels .E1)[r.val] 1)).2.2 =
          (blpSuperCoord J ((J.rels .E1)[r.val] 0)).2.2 := by rw [← hF0.2.2, ← hF1.2.2, hFE]
      change blpSuperMkV _ (blpSuperCoord J ((J.rels .E1)[r.val] 1)).1
          (blpSuperCoord J ((J.rels .E1)[r.val] 1)).2.1
          (blpSuperCoord J ((J.rels .E1)[r.val] 1)).2.2 _ =
        blpMinion.minor (blpSuperMkE _ _ _ _ 1 _) (rawMinorMap (n₁ := 5) (n₂ := 6) _ _ _)
      refine Eq.trans ?_ (blpSuper_add0 _ _ _ _ _ (hRelSum .E1 r))
      exact blpSuperMkV_eq_of_coords hx hy hz
  | E2 =>
    have hFE : F.toFun ((J.rels .E2)[r.val] 1) =
        ⟨(F.toFun ((J.rels .E2)[r.val] 0)).fst, (F.toFun ((J.rels .E2)[r.val] 0)).snd + 1,
         (F.toFun ((J.rels .E2)[r.val] 0)).thd⟩ :=
      F.map_rel .E2 (J.rels .E2)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .E2)[r.val] 0); have hF1 := hF ((J.rels .E2)[r.val] 1)
    fin_cases i
    · exact blpSuper_base _ _ _ _ _ _
    · have hx : (blpSuperCoord J ((J.rels .E2)[r.val] 1)).1 =
          (blpSuperCoord J ((J.rels .E2)[r.val] 0)).1 := by rw [← hF0.1, ← hF1.1, hFE]
      have hy : (blpSuperCoord J ((J.rels .E2)[r.val] 1)).2.1 =
          (blpSuperCoord J ((J.rels .E2)[r.val] 0)).2.1 + 1 := by
        rw [← hF0.2.1, ← hF1.2.1, hFE]; rfl
      have hz : (blpSuperCoord J ((J.rels .E2)[r.val] 1)).2.2 =
          (blpSuperCoord J ((J.rels .E2)[r.val] 0)).2.2 := by rw [← hF0.2.2, ← hF1.2.2, hFE]
      change blpSuperMkV _ (blpSuperCoord J ((J.rels .E2)[r.val] 1)).1
          (blpSuperCoord J ((J.rels .E2)[r.val] 1)).2.1
          (blpSuperCoord J ((J.rels .E2)[r.val] 1)).2.2 _ =
        blpMinion.minor (blpSuperMkE _ _ _ _ 1 _) (rawMinorMap (n₁ := 5) (n₂ := 6) _ _ _)
      refine Eq.trans ?_ (blpSuper_add1 _ _ _ _ _ (hRelSum .E2 r))
      exact blpSuperMkV_eq_of_coords hx hy hz
  | E3 =>
    have hFE : F.toFun ((J.rels .E3)[r.val] 1) =
        ⟨(F.toFun ((J.rels .E3)[r.val] 0)).fst, (F.toFun ((J.rels .E3)[r.val] 0)).snd,
         (F.toFun ((J.rels .E3)[r.val] 0)).thd + 1⟩ :=
      F.map_rel .E3 (J.rels .E3)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .E3)[r.val] 0); have hF1 := hF ((J.rels .E3)[r.val] 1)
    fin_cases i
    · exact blpSuper_base _ _ _ _ _ _
    · have hx : (blpSuperCoord J ((J.rels .E3)[r.val] 1)).1 =
          (blpSuperCoord J ((J.rels .E3)[r.val] 0)).1 := by rw [← hF0.1, ← hF1.1, hFE]
      have hy : (blpSuperCoord J ((J.rels .E3)[r.val] 1)).2.1 =
          (blpSuperCoord J ((J.rels .E3)[r.val] 0)).2.1 := by rw [← hF0.2.1, ← hF1.2.1, hFE]
      have hz : (blpSuperCoord J ((J.rels .E3)[r.val] 1)).2.2 =
          (blpSuperCoord J ((J.rels .E3)[r.val] 0)).2.2 + 1 := by
        rw [← hF0.2.2, ← hF1.2.2, hFE]; rfl
      change blpSuperMkV _ (blpSuperCoord J ((J.rels .E3)[r.val] 1)).1
          (blpSuperCoord J ((J.rels .E3)[r.val] 1)).2.1
          (blpSuperCoord J ((J.rels .E3)[r.val] 1)).2.2 _ =
        blpMinion.minor (blpSuperMkE _ _ _ _ 1 _) (rawMinorMap (n₁ := 5) (n₂ := 6) _ _ _)
      refine Eq.trans ?_ (blpSuper_add2 _ _ _ _ _ (hRelSum .E3 r))
      exact blpSuperMkV_eq_of_coords hx hy hz
  | Ebb1 =>
    have hFE : F.toFun ((J.rels .Ebb1)[r.val] 1) =
        ⟨2 * (F.toFun ((J.rels .Ebb1)[r.val] 0)).fst, (F.toFun ((J.rels .Ebb1)[r.val] 0)).snd,
         (F.toFun ((J.rels .Ebb1)[r.val] 0)).thd⟩ :=
      F.map_rel .Ebb1 (J.rels .Ebb1)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .Ebb1)[r.val] 0); have hF1 := hF ((J.rels .Ebb1)[r.val] 1)
    fin_cases i
    · exact blpSuper_base _ _ _ _ _ _
    · have hx : (blpSuperCoord J ((J.rels .Ebb1)[r.val] 1)).1 =
          (blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)).1 +
            (blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)).1 := by
        rw [← hF0.1, ← hF1.1, hFE]; simp only [PNat.mul_coe, PNat.val_ofNat]; omega
      have hy : (blpSuperCoord J ((J.rels .Ebb1)[r.val] 1)).2.1 =
          (blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)).2.1 := by rw [← hF0.2.1, ← hF1.2.1, hFE]
      have hz : (blpSuperCoord J ((J.rels .Ebb1)[r.val] 1)).2.2 =
          (blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)).2.2 := by rw [← hF0.2.2, ← hF1.2.2, hFE]
      change blpSuperMkV _ (blpSuperCoord J ((J.rels .Ebb1)[r.val] 1)).1
          (blpSuperCoord J ((J.rels .Ebb1)[r.val] 1)).2.1
          (blpSuperCoord J ((J.rels .Ebb1)[r.val] 1)).2.2 _ =
        blpMinion.minor (blpSuperMkE _ _ _ _ _ _) (rawMinorMap (n₁ := 5) (n₂ := 6) _ _ _)
      refine Eq.trans ?_ (blpSuper_add0 _ _ _ _ _ (hRelSum .Ebb1 r))
      exact blpSuperMkV_eq_of_coords hx hy hz
  | Ebb2 =>
    have hFE : F.toFun ((J.rels .Ebb2)[r.val] 1) =
        ⟨(F.toFun ((J.rels .Ebb2)[r.val] 0)).fst, 2 * (F.toFun ((J.rels .Ebb2)[r.val] 0)).snd,
         (F.toFun ((J.rels .Ebb2)[r.val] 0)).thd⟩ :=
      F.map_rel .Ebb2 (J.rels .Ebb2)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .Ebb2)[r.val] 0); have hF1 := hF ((J.rels .Ebb2)[r.val] 1)
    fin_cases i
    · exact blpSuper_base _ _ _ _ _ _
    · have hx : (blpSuperCoord J ((J.rels .Ebb2)[r.val] 1)).1 =
          (blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)).1 := by rw [← hF0.1, ← hF1.1, hFE]
      have hy : (blpSuperCoord J ((J.rels .Ebb2)[r.val] 1)).2.1 =
          (blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)).2.1 +
            (blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)).2.1 := by
        rw [← hF0.2.1, ← hF1.2.1, hFE]; simp only [PNat.mul_coe, PNat.val_ofNat]; omega
      have hz : (blpSuperCoord J ((J.rels .Ebb2)[r.val] 1)).2.2 =
          (blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)).2.2 := by rw [← hF0.2.2, ← hF1.2.2, hFE]
      change blpSuperMkV _ (blpSuperCoord J ((J.rels .Ebb2)[r.val] 1)).1
          (blpSuperCoord J ((J.rels .Ebb2)[r.val] 1)).2.1
          (blpSuperCoord J ((J.rels .Ebb2)[r.val] 1)).2.2 _ =
        blpMinion.minor (blpSuperMkE _ _ _ _ _ _) (rawMinorMap (n₁ := 5) (n₂ := 6) _ _ _)
      refine Eq.trans ?_ (blpSuper_add1 _ _ _ _ _ (hRelSum .Ebb2 r))
      exact blpSuperMkV_eq_of_coords hx hy hz
  | Ebb3 =>
    have hFE : F.toFun ((J.rels .Ebb3)[r.val] 1) =
        ⟨(F.toFun ((J.rels .Ebb3)[r.val] 0)).fst, (F.toFun ((J.rels .Ebb3)[r.val] 0)).snd,
         2 * (F.toFun ((J.rels .Ebb3)[r.val] 0)).thd⟩ :=
      F.map_rel .Ebb3 (J.rels .Ebb3)[r.val] (List.getElem_mem r.isLt)
    have hF0 := hF ((J.rels .Ebb3)[r.val] 0); have hF1 := hF ((J.rels .Ebb3)[r.val] 1)
    fin_cases i
    · exact blpSuper_base _ _ _ _ _ _
    · have hx : (blpSuperCoord J ((J.rels .Ebb3)[r.val] 1)).1 =
          (blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)).1 := by rw [← hF0.1, ← hF1.1, hFE]
      have hy : (blpSuperCoord J ((J.rels .Ebb3)[r.val] 1)).2.1 =
          (blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)).2.1 := by rw [← hF0.2.1, ← hF1.2.1, hFE]
      have hz : (blpSuperCoord J ((J.rels .Ebb3)[r.val] 1)).2.2 =
          (blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)).2.2 +
            (blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)).2.2 := by
        rw [← hF0.2.2, ← hF1.2.2, hFE]; simp only [PNat.mul_coe, PNat.val_ofNat]; omega
      change blpSuperMkV _ (blpSuperCoord J ((J.rels .Ebb3)[r.val] 1)).1
          (blpSuperCoord J ((J.rels .Ebb3)[r.val] 1)).2.1
          (blpSuperCoord J ((J.rels .Ebb3)[r.val] 1)).2.2 _ =
        blpMinion.minor (blpSuperMkE _ _ _ _ _ _) (rawMinorMap (n₁ := 5) (n₂ := 6) _ _ _)
      refine Eq.trans ?_ (blpSuper_add2 _ _ _ _ _ (hRelSum .Ebb3 r))
      exact blpSuperMkV_eq_of_coords hx hy hz

private def blpSuperStepDelta (c : ℕ × (ℕ × ℕ)) : ℕ → ℕ
  | 3 => c.1
  | 4 => c.2.1
  | 5 => c.2.2
  | _ => 1

private theorem blpSuper_stepGadget_case (j : ℕ) (c c' : ℕ × (ℕ × ℕ)) (t : ℕ) (ht : t < 6)
    (hStep : c' = superGridClimbStep c t)
    (hc : c.1 + c.2.1 + c.2.2 + 1 ≤ 2 ^ j) (hc' : c'.1 + c'.2.1 + c'.2.2 + 1 ≤ 2 ^ j)
    (nextEl : BLPElem 5) (hnext : nextEl = blpSuperMkV j c'.1 c'.2.1 c'.2.2 hc')
    (hsum : c.1 + c.2.1 + c.2.2 + 1 + blpSuperStepDelta c t ≤ 2 ^ j)
    (hp : blpSuperStepDelta c t + blpSuperStepDelta c t ≤ 2 ^ j)
    (refEl : Σ n : ℕ+, blpMinion.Elem n) (globVals : List (Σ n : ℕ+, blpMinion.Elem n)) :
    (blpSuperBlockSpec.stepAt t).Sat
      ⟨5, blpSuperMkV j c.1 c.2.1 c.2.2 hc⟩ ⟨5, nextEl⟩
      refEl globVals
      [⟨6, blpSuperMkE j c.1 c.2.1 c.2.2 (blpSuperStepDelta c t) hsum⟩,
       ⟨3, blpSuperMkPair j (blpSuperStepDelta c t) hp⟩] := by
  subst hnext; subst hStep
  match t with
  | 0 =>
    intro e he
    simp only [blpSuperBlockSpec_stepAt_0, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 3 4 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
          _ _ _ 1 hsum 1 hp (by simp [blpSuperMkE]) (by simp [blpSuperMkE])⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 3 4 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
          _ _ _ 1 hsum 1 hp (by simp [blpSuperMkE]) (by simp [blpSuperMkE])⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega, blpSuper_base j _ _ _ 1 hsum⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega, blpSuper_add0 j _ _ _ 1 hsum⟩
  | 1 =>
    intro e he
    simp only [blpSuperBlockSpec_stepAt_1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 3 4 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
          _ _ _ 1 hsum 1 hp (by simp [blpSuperMkE]) (by simp [blpSuperMkE])⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 3 4 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
          _ _ _ 1 hsum 1 hp (by simp [blpSuperMkE]) (by simp [blpSuperMkE])⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega, blpSuper_base j _ _ _ 1 hsum⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega, blpSuper_add1 j _ _ _ 1 hsum⟩
  | 2 =>
    intro e he
    simp only [blpSuperBlockSpec_stepAt_2, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 3 4 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
          _ _ _ 1 hsum 1 hp (by simp [blpSuperMkE]) (by simp [blpSuperMkE])⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 3 4 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
          _ _ _ 1 hsum 1 hp (by simp [blpSuperMkE]) (by simp [blpSuperMkE])⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega, blpSuper_base j _ _ _ 1 hsum⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega, blpSuper_add2 j _ _ _ 1 hsum⟩
  | 3 =>
    intro e he
    simp only [blpSuperBlockSpec_stepAt_3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 0 4 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
          _ _ _ _ hsum _ hp rfl rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 0 4 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
          _ _ _ _ hsum _ hp rfl rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega, blpSuper_base j _ _ _ c.1 hsum⟩
    · refine ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        Eq.trans ?_ (blpSuper_add0 j c.1 c.2.1 c.2.2 c.1 hsum)⟩
      apply blpElem5_eq_of_coords <;> simp [blpSuperMkV, two_mul]
  | 4 =>
    intro e he
    simp only [blpSuperBlockSpec_stepAt_4, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 1 4 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
          _ _ _ _ hsum _ hp rfl rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 1 4 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
          _ _ _ _ hsum _ hp rfl rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega, blpSuper_base j _ _ _ c.2.1 hsum⟩
    · refine ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        Eq.trans ?_ (blpSuper_add1 j c.1 c.2.1 c.2.2 c.2.1 hsum)⟩
      apply blpElem5_eq_of_coords <;> simp [blpSuperMkV, two_mul]
  | 5 =>
    intro e he
    simp only [blpSuperBlockSpec_stepAt_5, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 2 4 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
          _ _ _ _ hsum _ hp rfl rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 j 2 4 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
          _ _ _ _ hsum _ hp rfl rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 5; simp at hy; omega, blpSuper_base j _ _ _ c.2.2 hsum⟩
    · refine ⟨rfl, fun y hy => by change y < 5; simp at hy; omega,
        Eq.trans ?_ (blpSuper_add2 j c.1 c.2.1 c.2.2 c.2.2 hsum)⟩
      apply blpElem5_eq_of_coords <;> simp [blpSuperMkV, two_mul]
  | _ + 6 => omega

private theorem blpSuper_relSum (J : FinRelStruct superGridSig)
    (F : RelHom J.toRelStruct superGridStruct)
    (hF : ∀ v : Fin J.size,
      (F.toFun v).fst.val = (blpSuperCoord J v).1 ∧
      (F.toFun v).snd.val = (blpSuperCoord J v).2.1 ∧
      (F.toFun v).thd.val = (blpSuperCoord J v).2.2)
    (hCoordBnd : ∀ v : Fin J.size,
      (blpSuperCoord J v).1 + (blpSuperCoord J v).2.1 + (blpSuperCoord J v).2.2 + 1 ≤
        2 ^ (4 * J.size + 7))
    (h4le : 1 + 1 + 1 + 1 ≤ 2 ^ (4 * J.size + 7))
    (R : superGridSig.Sym) (r : Fin (J.rels R).length) :
    let c := blpSuperCoord J ((J.rels R)[r.val] 0)
    match R with
    | .O => 1 + 1 + 1 + 1 ≤ 2 ^ (4 * J.size + 7)
    | .E1 | .E2 | .E3 => c.1 + c.2.1 + c.2.2 + 1 + 1 ≤ 2 ^ (4 * J.size + 7)
    | .Ebb1 => c.1 + c.2.1 + c.2.2 + 1 + c.1 ≤ 2 ^ (4 * J.size + 7)
    | .Ebb2 => c.1 + c.2.1 + c.2.2 + 1 + c.2.1 ≤ 2 ^ (4 * J.size + 7)
    | .Ebb3 => c.1 + c.2.1 + c.2.2 + 1 + c.2.2 ≤ 2 ^ (4 * J.size + 7) := by
  have hFrel := F.map_rel R _ (List.getElem_mem r.isLt)
  cases R with
  | O => exact h4le
  | E1 =>
    let u := F.toFun ((J.rels .E1)[r.val] 0); have hF0 := hF ((J.rels .E1)[r.val] 0)
    have hF1 := hF ((J.rels .E1)[r.val] 1); have h1 := hCoordBnd ((J.rels .E1)[r.val] 1)
    have hFE : F.toFun ((J.rels .E1)[r.val] 1) = ⟨u.fst + 1, u.snd, u.thd⟩ := hFrel
    rw [← hF1.1, ← hF1.2.1, ← hF1.2.2, hFE] at h1; dsimp only [u] at h1
    simp only [PNat.add_coe, PNat.val_ofNat] at h1; omega
  | E2 =>
    let u := F.toFun ((J.rels .E2)[r.val] 0); have hF0 := hF ((J.rels .E2)[r.val] 0)
    have hF1 := hF ((J.rels .E2)[r.val] 1); have h1 := hCoordBnd ((J.rels .E2)[r.val] 1)
    have hFE : F.toFun ((J.rels .E2)[r.val] 1) = ⟨u.fst, u.snd + 1, u.thd⟩ := hFrel
    rw [← hF1.1, ← hF1.2.1, ← hF1.2.2, hFE] at h1; dsimp only [u] at h1
    simp only [PNat.add_coe, PNat.val_ofNat] at h1; omega
  | E3 =>
    let u := F.toFun ((J.rels .E3)[r.val] 0); have hF0 := hF ((J.rels .E3)[r.val] 0)
    have hF1 := hF ((J.rels .E3)[r.val] 1); have h1 := hCoordBnd ((J.rels .E3)[r.val] 1)
    have hFE : F.toFun ((J.rels .E3)[r.val] 1) = ⟨u.fst, u.snd, u.thd + 1⟩ := hFrel
    rw [← hF1.1, ← hF1.2.1, ← hF1.2.2, hFE] at h1; dsimp only [u] at h1
    simp only [PNat.add_coe, PNat.val_ofNat] at h1; omega
  | Ebb1 =>
    let u := F.toFun ((J.rels .Ebb1)[r.val] 0); have hF0 := hF ((J.rels .Ebb1)[r.val] 0)
    have hF1 := hF ((J.rels .Ebb1)[r.val] 1); have h1 := hCoordBnd ((J.rels .Ebb1)[r.val] 1)
    have hFE : F.toFun ((J.rels .Ebb1)[r.val] 1) = ⟨2 * u.fst, u.snd, u.thd⟩ := hFrel
    rw [← hF1.1, ← hF1.2.1, ← hF1.2.2, hFE] at h1; dsimp only [u] at h1
    simp only [PNat.mul_coe, PNat.val_ofNat] at h1; omega
  | Ebb2 =>
    let u := F.toFun ((J.rels .Ebb2)[r.val] 0); have hF0 := hF ((J.rels .Ebb2)[r.val] 0)
    have hF1 := hF ((J.rels .Ebb2)[r.val] 1); have h1 := hCoordBnd ((J.rels .Ebb2)[r.val] 1)
    have hFE : F.toFun ((J.rels .Ebb2)[r.val] 1) = ⟨u.fst, 2 * u.snd, u.thd⟩ := hFrel
    rw [← hF1.1, ← hF1.2.1, ← hF1.2.2, hFE] at h1; dsimp only [u] at h1
    simp only [PNat.mul_coe, PNat.val_ofNat] at h1; omega
  | Ebb3 =>
    let u := F.toFun ((J.rels .Ebb3)[r.val] 0); have hF0 := hF ((J.rels .Ebb3)[r.val] 0)
    have hF1 := hF ((J.rels .Ebb3)[r.val] 1); have h1 := hCoordBnd ((J.rels .Ebb3)[r.val] 1)
    have hFE : F.toFun ((J.rels .Ebb3)[r.val] 1) = ⟨u.fst, u.snd, 2 * u.thd⟩ := hFrel
    rw [← hF1.1, ← hF1.2.1, ← hF1.2.2, hFE] at h1; dsimp only [u] at h1
    simp only [PNat.mul_coe, PNat.val_ofNat] at h1; omega

private theorem blpSuper_relGadget (J : FinRelStruct superGridSig)
    (h4le : 1 + 1 + 1 + 1 ≤ 2 ^ (4 * J.size + 7)) (h2le : 1 + 1 ≤ 2 ^ (4 * J.size + 7))
    (hRelSum : ∀ (R : superGridSig.Sym) (r : Fin (J.rels R).length),
      let c := blpSuperCoord J ((J.rels R)[r.val] 0)
      match R with
      | .O => 1 + 1 + 1 + 1 ≤ 2 ^ (4 * J.size + 7)
      | .E1 | .E2 | .E3 => c.1 + c.2.1 + c.2.2 + 1 + 1 ≤ 2 ^ (4 * J.size + 7)
      | .Ebb1 => c.1 + c.2.1 + c.2.2 + 1 + c.1 ≤ 2 ^ (4 * J.size + 7)
      | .Ebb2 => c.1 + c.2.1 + c.2.2 + 1 + c.2.1 ≤ 2 ^ (4 * J.size + 7)
      | .Ebb3 => c.1 + c.2.1 + c.2.2 + 1 + c.2.2 ≤ 2 ^ (4 * J.size + 7))
    (refEl : Σ n : ℕ+, blpMinion.Elem n) (href : refEl = ⟨2, blpSuperWK (4 * J.size + 7)⟩)
    (globVals : List (Σ n : ℕ+, blpMinion.Elem n))
    (R : superGridSig.Sym) (r : Fin (J.rels R).length) :
    let j := 4 * J.size + 7
    let origPair : BLPElem 3 := blpSuperMkPair j 1 h2le
    let relVal : (R : superGridSig.Sym) → Fin (J.rels R).length →
        BLPElem (blpSuperBlockSpec.relAr R)
      | .O, r => blpSuperMkV j 1 1 1 (hRelSum .O r)
      | .E1, r => let c := blpSuperCoord J ((J.rels .E1)[r.val] 0)
                  blpSuperMkE j c.1 c.2.1 c.2.2 1 (hRelSum .E1 r)
      | .E2, r => let c := blpSuperCoord J ((J.rels .E2)[r.val] 0)
                  blpSuperMkE j c.1 c.2.1 c.2.2 1 (hRelSum .E2 r)
      | .E3, r => let c := blpSuperCoord J ((J.rels .E3)[r.val] 0)
                  blpSuperMkE j c.1 c.2.1 c.2.2 1 (hRelSum .E3 r)
      | .Ebb1, r => let c := blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)
                    blpSuperMkE j c.1 c.2.1 c.2.2 c.1 (hRelSum .Ebb1 r)
      | .Ebb2, r => let c := blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)
                    blpSuperMkE j c.1 c.2.1 c.2.2 c.2.1 (hRelSum .Ebb2 r)
      | .Ebb3, r => let c := blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)
                    blpSuperMkE j c.1 c.2.1 c.2.2 c.2.2 (hRelSum .Ebb3 r)
    let relAuxVal : (R : superGridSig.Sym) → Fin (J.rels R).length →
        List (Σ n : ℕ+, blpMinion.Elem n)
      | .O, _ => [⟨3, origPair⟩, ⟨3, origPair⟩, ⟨3, origPair⟩]
      | .E1, _ | .E2, _ | .E3, _ => [⟨3, origPair⟩]
      | .Ebb1, r =>
        let c := blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)
        [⟨3, blpSuperMkPair j c.1 (by have h := hRelSum .Ebb1 r; dsimp [c, j] at h ⊢; omega)⟩]
      | .Ebb2, r =>
        let c := blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)
        [⟨3, blpSuperMkPair j c.2.1 (by have h := hRelSum .Ebb2 r; dsimp [c, j] at h ⊢; omega)⟩]
      | .Ebb3, r =>
        let c := blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)
        [⟨3, blpSuperMkPair j c.2.2 (by have h := hRelSum .Ebb3 r; dsimp [c, j] at h ⊢; omega)⟩]
    (blpSuperBlockSpec.relGadget R).Sat ⟨blpSuperBlockSpec.relAr R, relVal R r⟩
      ⟨blpSuperBlockSpec.relAr R, relVal R r⟩ refEl globVals (relAuxVal R r) := by
  dsimp only
  cases R with
  | O => exact blpSuper_origSat _ h4le h2le _ rfl _ href _
  | E1 | E2 | E3 =>
    intro e he
    change e ∈ [⟨.aux 0, .prev, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 2, 1, 0, 2]⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 _ 3 4 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl)) _ _ _ 1
          (hRelSum _ r) 1 h2le (by simp [blpSuperMkE]) (by simp [blpSuperMkE])⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 _ 3 4 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl)) _ _ _ 1
          (hRelSum _ r) 1 h2le (by simp [blpSuperMkE]) (by simp [blpSuperMkE])⟩
  | Ebb1 =>
    intro e he
    simp only [blpSuperBlockSpec_relGadget_Ebb1, List.mem_cons, List.not_mem_nil, or_false] at he
    have hp : (blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)).1 +
        (blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)).1 ≤ 2 ^ (4 * J.size + 7) := by
      have h := hRelSum .Ebb1 r; dsimp at h; omega
    rcases he with rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 _ 0 4 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
          _ _ _ _ (hRelSum .Ebb1 r) _ hp rfl rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 _ 0 4 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
          _ _ _ _ (hRelSum .Ebb1 r) _ hp rfl rfl⟩
  | Ebb2 =>
    intro e he
    simp only [blpSuperBlockSpec_relGadget_Ebb2, List.mem_cons, List.not_mem_nil, or_false] at he
    have hp : (blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)).2.1 +
        (blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)).2.1 ≤ 2 ^ (4 * J.size + 7) := by
      have h := hRelSum .Ebb2 r; dsimp at h; omega
    rcases he with rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 _ 1 4 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
          _ _ _ _ (hRelSum .Ebb2 r) _ hp rfl rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 _ 1 4 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
          _ _ _ _ (hRelSum .Ebb2 r) _ hp rfl rfl⟩
  | Ebb3 =>
    intro e he
    simp only [blpSuperBlockSpec_relGadget_Ebb3, List.mem_cons, List.not_mem_nil, or_false] at he
    have hp : (blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)).2.2 +
        (blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)).2.2 ≤ 2 ^ (4 * J.size + 7) := by
      have h := hRelSum .Ebb3 r; dsimp at h; omega
    rcases he with rfl | rfl
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 _ 2 4 (by decide) _ _ _ (.inl (by funext k; fin_cases k <;> rfl))
          _ _ _ _ (hRelSum .Ebb3 r) _ hp rfl rfl⟩
    · exact ⟨rfl, fun y hy => by change y < 3; simp at hy; omega,
        blpSuper_pair6 _ 2 4 (by decide) _ _ _ (.inr (by funext k; fin_cases k <;> rfl))
          _ _ _ _ (hRelSum .Ebb3 r) _ hp rfl rfl⟩

/-- 6-ary `Σ_{Γ^+}`-pattern over `M_BLP` (`main.tex:1983-2014`). -/
def blpSuperPattern : Pattern superGridSig blpMinion blpSuperInterp blpSuperDesc 6 where
  stable := blpSuperInterp_isDescStable
  inst := blpSuperPatternInst
  cond_poly := blpSuperBlockSpec.computableInPolyTime_blockCond
  varV_poly := blpSuperBlockSpec.computableInPolyTime_blockVarV
  sat_of_hasHom J hHom := by
    have hSG : HasHom J.toRelStruct superGridStruct := ⟨blpSuperGlobalProj.comp hHom.some⟩
    obtain ⟨hLen, hBnd, F, hF⟩ := superGridCoordsPoly_spec J hSG
    let j : ℕ := 4 * J.size + 7
    have hCoordBnd : ∀ v : Fin J.size,
        (blpSuperCoord J v).1 + (blpSuperCoord J v).2.1 + (blpSuperCoord J v).2.2 + 1 ≤ 2 ^ j :=
      fun v => by
        have hb := hBnd v.val v.isLt; dsimp only [blpSuperCoord]
        exact le_trans (by omega) (three_mul_superGridBound_le_pow2 J.size)
    have hStepsEq : ∀ v : Fin J.size,
        (blpSuperBlockSpec.steps J).getD v.val [] = superGridClimbTags (blpSuperCoord J v) := by
      intro v; simp only [blpSuperBlockSpec_steps, blpSuperCoord]
      rw [List.getD_eq_getElem _ _ (by simp [hLen, v.isLt]), List.getElem_map,
        List.getD_eq_getElem _ _ (by rw [hLen]; exact v.isLt)]
    have hNodeEnd : ∀ v : Fin J.size,
        superGridClimbNode (blpSuperCoord J v) ((blpSuperBlockSpec.steps J).getD v.val []).length =
          blpSuperCoord J v := by
      intro v; rw [hStepsEq v]; have hb := hBnd v.val v.isLt
      exact superGridClimbNode_end hb.1 hb.2.2.1 hb.2.2.2.2.1
    have hNodeSum : ∀ (v : Fin J.size) (s : ℕ), s ≤
      ((blpSuperBlockSpec.steps J).getD v.val []).length →
        let c := superGridClimbNode (blpSuperCoord J v) s
        c.1 + c.2.1 + c.2.2 + 1 ≤ 2 ^ j := fun v s hs => by
      have hb := hBnd v.val v.isLt
      have hnb := superGridClimbNode_bounds hb.1 hb.2.2.1 hb.2.2.2.2.1 (s := s)
        (by change s ≤ (superGridClimbTags (blpSuperCoord J v)).length; rw [← hStepsEq v]; exact hs)
      have hv := hCoordBnd v
      dsimp only [blpSuperCoord] at hnb hv ⊢; omega
    have h4le : 1 + 1 + 1 + 1 ≤ 2 ^ j := by
      have : (4 : ℕ) ≤ 2 ^ 7 := by decide
      exact le_trans this (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
    have h2le : 1 + 1 ≤ 2 ^ j := by omega
    have hRelSum := blpSuper_relSum J F hF hCoordBnd h4le
    have hStepSum : ∀ (v : Fin J.size) (s : Fin ((blpSuperBlockSpec.steps J).getD v.val []).length),
        let c := superGridClimbNode (blpSuperCoord J v) s.val
        c.1 + c.2.1 + c.2.2 + 1 +
          blpSuperStepDelta c (((blpSuperBlockSpec.steps J).getD v.val []).getD s.val 0) ≤
          2 ^ j := by
      intro v s
      have hsLt : s.val < (superGridClimbTags (blpSuperCoord J v)).length := by
        rw [← hStepsEq v]; exact s.isLt
      have hNext := hNodeSum v (s.val + 1) s.isLt
      have hSt := superGridClimbNode_succ (blpSuperCoord J v) hsLt
      have htEq : (superGridClimbTags (blpSuperCoord J v)).getD s.val 0 =
          ((blpSuperBlockSpec.steps J).getD v.val []).getD s.val 0 :=
        congrArg (fun l => l.getD s.val 0) (hStepsEq v).symm
      rw [htEq] at hSt
      have htLt : ((blpSuperBlockSpec.steps J).getD v.val []).getD s.val 0 < 6 := by
        rw [← htEq]; exact superGridClimbTags_lt (blpSuperCoord J v) hsLt
      dsimp only at hNext ⊢; rw [hSt] at hNext
      revert hNext htLt
      generalize ((blpSuperBlockSpec.steps J).getD v.val []).getD s.val 0 = t'
      intro hNext htLt
      rcases (show t' = 0 ∨ t' = 1 ∨ t' = 2 ∨ t' = 3 ∨ t' = 4 ∨ t' = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [superGridClimbStep_0, superGridClimbStep_1, superGridClimbStep_2,
          superGridClimbStep_3, superGridClimbStep_4, superGridClimbStep_5,
          blpSuperStepDelta] at hNext ⊢; omega)
    have hStepPair (v : Fin J.size) (s : Fin ((blpSuperBlockSpec.steps J).getD v.val []).length) :
        let c := superGridClimbNode (blpSuperCoord J v) s.val
        let d := blpSuperStepDelta c (((blpSuperBlockSpec.steps J).getD v.val []).getD s.val 0)
        d + d ≤ 2 ^ j := by
      have h := hStepSum v s; dsimp only at h ⊢
      have hd : blpSuperStepDelta (superGridClimbNode (blpSuperCoord J v) s.val)
          (((blpSuperBlockSpec.steps J).getD v.val []).getD s.val 0) ≤
          (superGridClimbNode (blpSuperCoord J v) s.val).1 +
          (superGridClimbNode (blpSuperCoord J v) s.val).2.1 +
          (superGridClimbNode (blpSuperCoord J v) s.val).2.2 + 1 := by
        unfold blpSuperStepDelta; split <;> omega
      omega
    have href : (blpSuperGlobVals j)[blpSuperBlockSpec.refIdx J.size]'(by
        have := (blpSuperGlobVals_getElem j).1; change 2 * j < _; omega) = ⟨2, blpSuperWK j⟩ :=
      (blpSuperGlobVals_getElem j).2.1 j le_rfl _
    let origPair : BLPElem 3 := blpSuperMkPair j 1 h2le
    let vertVal (v : Fin J.size) : BLPElem 5 :=
      blpSuperMkV j (blpSuperCoord J v).1 (blpSuperCoord J v).2.1 (blpSuperCoord J v).2.2
        (hCoordBnd v)
    let relVal : (R : superGridSig.Sym) → Fin (J.rels R).length →
        BLPElem (blpSuperBlockSpec.relAr R)
      | .O, r => blpSuperMkV j 1 1 1 (hRelSum .O r)
      | .E1, r => let c := blpSuperCoord J ((J.rels .E1)[r.val] 0)
                  blpSuperMkE j c.1 c.2.1 c.2.2 1 (hRelSum .E1 r)
      | .E2, r => let c := blpSuperCoord J ((J.rels .E2)[r.val] 0)
                  blpSuperMkE j c.1 c.2.1 c.2.2 1 (hRelSum .E2 r)
      | .E3, r => let c := blpSuperCoord J ((J.rels .E3)[r.val] 0)
                  blpSuperMkE j c.1 c.2.1 c.2.2 1 (hRelSum .E3 r)
      | .Ebb1, r => let c := blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)
                    blpSuperMkE j c.1 c.2.1 c.2.2 c.1 (hRelSum .Ebb1 r)
      | .Ebb2, r => let c := blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)
                    blpSuperMkE j c.1 c.2.1 c.2.2 c.2.1 (hRelSum .Ebb2 r)
      | .Ebb3, r => let c := blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)
                    blpSuperMkE j c.1 c.2.1 c.2.2 c.2.2 (hRelSum .Ebb3 r)
    let relAuxVal : (R : superGridSig.Sym) → Fin (J.rels R).length →
        List (Σ n : ℕ+, blpMinion.Elem n)
      | .O, _ => [⟨3, origPair⟩, ⟨3, origPair⟩, ⟨3, origPair⟩]
      | .E1, _ | .E2, _ | .E3, _ => [⟨3, origPair⟩]
      | .Ebb1, r =>
        let c := blpSuperCoord J ((J.rels .Ebb1)[r.val] 0)
        [⟨3, blpSuperMkPair j c.1 (by have h := hRelSum .Ebb1 r; dsimp [c, j] at h ⊢; omega)⟩]
      | .Ebb2, r =>
        let c := blpSuperCoord J ((J.rels .Ebb2)[r.val] 0)
        [⟨3, blpSuperMkPair j c.2.1 (by have h := hRelSum .Ebb2 r; dsimp [c, j] at h ⊢; omega)⟩]
      | .Ebb3, r =>
        let c := blpSuperCoord J ((J.rels .Ebb3)[r.val] 0)
        [⟨3, blpSuperMkPair j c.2.2 (by have h := hRelSum .Ebb3 r; dsimp [c, j] at h ⊢; omega)⟩]
    refine ⟨blpSuperBlockSpec.blockAssign_of_sections (M := blpMinion) J
      (blpSuperGlobVals j) (blpSuperGlobVals_map J.size) vertVal relVal relAuxVal
      (fun R _ => by cases R <;> rfl)
      (fun _ => [⟨3, origPair⟩, ⟨3, origPair⟩, ⟨3, origPair⟩]) (fun _ => rfl)
      (fun v s => let c := superGridClimbNode (blpSuperCoord J v) s.val
                  blpSuperMkV j c.1 c.2.1 c.2.2 (hNodeSum v s.val (le_of_lt s.isLt)))
      (fun v s =>
        let c := superGridClimbNode (blpSuperCoord J v) s.val
        let d := blpSuperStepDelta c (((blpSuperBlockSpec.steps J).getD v.val []).getD s.val 0)
        [⟨6, blpSuperMkE j c.1 c.2.1 c.2.2 d (hStepSum v s)⟩,
         ⟨3, blpSuperMkPair j d (hStepPair v s)⟩])
      (fun v s => by
        let t' := ((blpSuperBlockSpec.steps J).getD v.val []).getD s.val 0
        change [6, 3] = (blpSuperBlockSpec.stepAt t').auxArs
        generalize t' = u
        match u with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl)
      (fun e he => blpSuper_globSat J e he _ _)
      (blpSuper_relCompat J F hF hCoordBnd hRelSum)
      (blpSuper_relGadget J h4le h2le hRelSum _ href _) ?_ ?_⟩
    · intro v; dsimp only
      have hn0 : (if h0 : 0 < ((blpSuperBlockSpec.steps J).getD v.val []).length then
          let c := superGridClimbNode (blpSuperCoord J v) 0
          blpSuperMkV j c.1 c.2.1 c.2.2 (hNodeSum v 0 (le_of_lt h0)) else vertVal v) =
          blpSuperMkV j 1 1 1 h4le := by
        by_cases h0 : 0 < ((blpSuperBlockSpec.steps J).getD v.val []).length
        · rw [dite_eq_left h0]
          exact blpSuperMkV_eq_of_tuple (c₂ := (1, 1, 1)) (superGridClimbNode_zero _)
        · rw [dite_eq_right h0]
          have hL0 : ((blpSuperBlockSpec.steps J).getD v.val []).length = 0 := by omega
          have heq := hNodeEnd v; rw [hL0, superGridClimbNode_zero] at heq
          exact blpSuperMkV_eq_of_tuple (c₂ := (1, 1, 1)) heq.symm
      exact blpSuper_origSat j h4le h2le _ hn0 _ href _
    · intro v s; dsimp only
      have hsLt : s.val < (superGridClimbTags (blpSuperCoord J v)).length := by
        rw [← hStepsEq v]; exact s.isLt
      have hnextEq : (if hs1 : s.val + 1 < ((blpSuperBlockSpec.steps J).getD v.val []).length then
          let c' := superGridClimbNode (blpSuperCoord J v) (s.val + 1)
          blpSuperMkV j c'.1 c'.2.1 c'.2.2 (hNodeSum v (s.val + 1) (le_of_lt hs1))
          else vertVal v) =
          let c' := superGridClimbNode (blpSuperCoord J v) (s.val + 1)
          blpSuperMkV j c'.1 c'.2.1 c'.2.2 (hNodeSum v (s.val + 1) s.isLt) := by
        by_cases hs1 : s.val + 1 < ((blpSuperBlockSpec.steps J).getD v.val []).length
        · rw [dite_eq_left hs1]
        · rw [dite_eq_right hs1]
          have hEqL : s.val + 1 = ((blpSuperBlockSpec.steps J).getD v.val []).length := by
            have := s.isLt; omega
          exact blpSuperMkV_eq_of_tuple (by rw [hEqL, hNodeEnd v])
      have htEq : (superGridClimbTags (blpSuperCoord J v)).getD s.val 0 =
          ((blpSuperBlockSpec.steps J).getD v.val []).getD s.val 0 :=
        congrArg (fun l => l.getD s.val 0) (hStepsEq v).symm
      have hStep := superGridClimbNode_succ (blpSuperCoord J v) hsLt
      rw [htEq] at hStep
      have htLt : ((blpSuperBlockSpec.steps J).getD v.val []).getD s.val 0 < 6 := by
        rw [← htEq]; exact superGridClimbTags_lt (blpSuperCoord J v) hsLt
      exact blpSuper_stepGadget_case j (superGridClimbNode (blpSuperCoord J v) s.val)
        (superGridClimbNode (blpSuperCoord J v) (s.val + 1)) _ htLt hStep
        (hNodeSum v s.val (le_of_lt s.isLt)) (hNodeSum v (s.val + 1) s.isLt)
        _ hnextEq (hStepSum v s) (hStepPair v s) _ _

/-- **Theorem `th:BLP_main` (1)** (`main.tex:483-484, 1983-2014`):
The family of rounding problems `sPCSP_BLP(K_5^6, B)` over finite templates solved by `BLP`
(with `|A| = 5 ≤ 5`) is `TFNP`-hard. -/
theorem tfnpHard_sPCSP_blp :
    TFNPHardFamily
      (ι := { B : FinRelStruct (completeSig 5 6) //
        HasMinionHom blpMinion (polMinion (completeStruct 5 6).toRelStruct B.toRelStruct) })
      (fun _ => FinRelStruct (completeSig 5 6))
      (fun _ => encFinRelStruct (completeSig 5 6))
      (fun B => sPCSPRelax .blp (completeStruct 5 6) B.val) := by
  intro R hR
  obtain ⟨⟨T, hGT⟩, hredSG⟩ := tfnpHard_sPCSP_superGrid R hR
  obtain ⟨B, hMPol, hredB⟩ := polyRed_sPCSP_freeStruct_of_pattern blpSuperDesc_isFinite
    blpSuperPattern (by decide : (5 : ℕ+) ≤ 6) blpSuperInterp_finitelyEquivalent
    (fun k => match k with
      | ⟨0, _⟩ => by change (2 : ℕ+) ≤ 5; decide
      | ⟨1, _⟩ => by change (3 : ℕ+) ≤ 5; decide
      | ⟨2, _⟩ => by change (5 : ℕ+) ≤ 5; decide) (by decide) T hGT
  refine ⟨⟨B, hMPol⟩, ?_⟩
  dsimp only
  rw [sPCSPRelax_eq_sPCSP_freeStruct .blp]
  exact hredSG.trans hredB

end BLPSuperGridPattern

end Papers.arxiv_2504_04639
