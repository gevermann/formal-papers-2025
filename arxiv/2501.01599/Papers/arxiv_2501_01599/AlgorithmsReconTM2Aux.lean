module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.AlgorithmsReconTM2
import Mathlib.Tactic.Ring

/-!
# Auxiliary Microcode & Decision Lemmas for `reconSpec`

This module provides `reconInputList_summary`, `evalProg_reconScalar`,
`evalProg_reconShift_flatMap`, and `decideReconPos_rev_eq_with` for `AlgorithmsReconTM2Proofs.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

private lemma list_sum_countP_signs (l : List ℤ) (hl : ∀ z ∈ l, z = 0 ∨ z = 1 ∨ z = -1) :
    l.sum = (l.countP (fun z ↦ decide (z = 1)) : ℤ) -
      (l.countP (fun z ↦ decide (z = -1)) : ℤ) ∧
    l.countP (fun z ↦ decide (z = 1)) + l.countP (fun z ↦ decide (z = -1)) ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := hl a List.mem_cons_self
    have ⟨hsum, hlen⟩ := ih (fun z hz ↦ hl z (List.mem_cons_of_mem _ hz))
    simp only [List.sum_cons, List.countP_cons, List.length_cons]
    rcases ha with rfl | rfl | rfl <;> simp <;> omega

lemma reconInputList_summary {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    let L := reconInputList x φ ψ
    L.map (·.symX) = cycleStringList x ∧
    (L.all fun sym ↦ sym.symX == .fwd) = decide (∀ i : ZMod m, x i = .fwd) ∧
    (L.all fun sym ↦ sym.symX == .bwd) = decide (∀ i : ZMod m, x i = .bwd) ∧
    ((L.countP fun sym ↦ decide (cycleStepSign sym.phiCurr sym.phiNext = 1) : ℤ) -
      (L.countP fun sym ↦ decide (cycleStepSign sym.phiCurr sym.phiNext = -1) : ℤ)) =
      homIncrease φ ∧
    ((L.countP fun sym ↦ decide (cycleStepSign sym.psiCurr sym.psiNext = 1) : ℤ) -
      (L.countP fun sym ↦ decide (cycleStepSign sym.psiCurr sym.psiNext = -1) : ℤ)) =
      homIncrease ψ ∧
    (L.countP fun sym ↦ decide (cycleStepSign sym.psiCurr sym.psiNext = 1)) +
      (L.countP fun sym ↦ decide (cycleStepSign sym.psiCurr sym.psiNext = -1)) ≤ m := by
  have hmap : (reconInputList x φ ψ).map (·.symX) = cycleStringList x := by
    refine List.ext_getElem (by simp [length_reconInputList, length_cycleStringList])
      fun i h₁ h₂ ↦ ?_
    simp only [List.getElem_map, reconInputList_def, cycleStringList_def, List.getElem_ofFn]
  have hall : ∀ c : OrientationSym,
      ((reconInputList x φ ψ).all fun sym ↦ sym.symX == c) = decide (∀ i : ZMod m, x i = c) := by
    intro c
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    simp only [reconInputList_def, List.mem_ofFn, beq_iff_eq, forall_exists_index]
    constructor
    · intro h i
      have hi := h _ ⟨i.val, ZMod.val_lt i⟩ rfl
      rwa [ZMod.natCast_zmod_val] at hi
    · intro h _ k rfl
      exact h _
  have hsum : ∀ χ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      ((List.finRange m).map fun k : Fin m ↦
        cycleStepSign (χ (k.val : ZMod m)) (χ ((k.val + 1 : ℕ) : ZMod m))).sum =
      homIncrease χ := by
    intro χ
    rw [homIncrease_def, ← Fin.sum_univ_def]
    let e : Fin m ≃ ZMod m :=
      { toFun := fun k ↦ (k.val : ZMod m)
        invFun := fun i ↦ ⟨i.val, ZMod.val_lt i⟩
        left_inv := fun k ↦ Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])
        right_inv := fun i ↦ ZMod.natCast_zmod_val i }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcast : ((k.val + 1 : ℕ) : ZMod m) = e k + 1 := by simp [e]
    rw [hcast]; rfl
  have hsign : ∀ (χ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
      (f : ReconInputSym n → ℤ)
      (hf : ∀ k : Fin m, f ⟨x (k.val : ZMod m), φ (k.val : ZMod m),
        φ ((k.val + 1 : ℕ) : ZMod m), ψ (k.val : ZMod m), ψ ((k.val + 1 : ℕ) : ZMod m)⟩ =
        cycleStepSign (χ (k.val : ZMod m)) (χ ((k.val + 1 : ℕ) : ZMod m))),
      (((reconInputList x φ ψ).countP fun sym ↦ decide (f sym = 1) : ℤ) -
        ((reconInputList x φ ψ).countP fun sym ↦ decide (f sym = -1) : ℤ)) = homIncrease χ ∧
      (reconInputList x φ ψ).countP (fun sym ↦ decide (f sym = 1)) +
        (reconInputList x φ ψ).countP (fun sym ↦ decide (f sym = -1)) ≤ m := by
    intro χ f hf
    let ls := (reconInputList x φ ψ).map f
    have hmem : ∀ z ∈ ls, z = 0 ∨ z = 1 ∨ z = -1 := by
      intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨sym, hsym, rfl⟩
      simp only [reconInputList_def, List.mem_ofFn] at hsym
      rcases hsym with ⟨k, rfl⟩
      rw [hf k]
      have hcast : ((k.val + 1 : ℕ) : ZMod m) = (k.val : ZMod m) + 1 := by push_cast; ring
      rw [hcast]
      exact cycleStepSign_hom_mem hn χ (k.val : ZMod m)
    obtain ⟨hs, hl⟩ := list_sum_countP_signs ls hmem
    have hls_eq : ls = (List.finRange m).map fun k : Fin m ↦
        cycleStepSign (χ (k.val : ZMod m)) (χ ((k.val + 1 : ℕ) : ZMod m)) := by
      dsimp only [ls]
      rw [reconInputList_def, List.ofFn_eq_map, List.map_map]
      exact List.map_congr_left fun k _ ↦ hf k
    have hs' : ls.sum = homIncrease χ := by rw [hls_eq, hsum χ]
    rw [hs'] at hs
    simp only [ls, List.countP_map, Function.comp_def, List.length_map,
      length_reconInputList] at hs hl
    exact ⟨hs.symm, hl⟩
  obtain ⟨hp, _⟩ := hsign φ (fun sym ↦ cycleStepSign sym.phiCurr sym.phiNext) (fun _ ↦ rfl)
  obtain ⟨hq, hql⟩ := hsign ψ (fun sym ↦ cycleStepSign sym.psiCurr sym.psiNext) (fun _ ↦ rfl)
  exact ⟨hmap, hall .fwd, hall .bwd, hp, hq, hql⟩

private lemma subAbs_step1 (m : ℕ) : max ((m + 1) * 2) 1 - min ((m + 1) * 2) 1 = 2 * m + 1 := by
  omega

private lemma subAbs_step2 {m wPsi : ℕ} (hw : wPsi ≤ m) :
    max (2 * m + 1) wPsi - min (2 * m + 1) wPsi = 2 * m + 1 - wPsi := by
  omega

private lemma subAbs_step3 {m wPsi : ℕ} (hw : wPsi ≤ m) :
    max ((m + 1) * 2) (2 * m + 1 - wPsi) - min ((m + 1) * 2) (2 * m + 1 - wPsi) = wPsi + 1 := by
  omega

private lemma evalProg_append' {S : Type} {N mr mo : ℕ}
    (p₁ p₂ : List (MicroInstr S N mr mo)) (es : ExecState S N) :
    evalProg (p₁ ++ p₂) es = evalProg p₂ (evalProg p₁ es) :=
  evalProg_append_def p₁ p₂ es

private abbrev scReg (s k : ℕ) (hk : k < 8 := by omega) : Fin (2 * s + 8) :=
  ⟨2 * s + k, by omega⟩

private lemma evalProg_reconScalar_A1 {n s : ℕ}
    (es0 : ExecState (ReconState n s) (2 * s + 8))
    (pPos pNeg qPos qNeg m wPhi wPsi : ℕ)
    (hpPos : es0.regs (scReg s 0) = pPos)
    (hpNeg : es0.regs (scReg s 1) = pNeg)
    (hqPos : es0.regs (scReg s 2) = qPos)
    (hqNeg : es0.regs (scReg s 3) = qNeg)
    (hmReg : es0.regs (scReg s 4) = m)
    (ht1Reg : es0.regs (scReg s 5) = m + 1)
    (ht2Reg : es0.regs (scReg s 6) = m + 1)
    (hwPhi : max pPos pNeg - min pPos pNeg = wPhi)
    (hwPsi : max qPos qNeg - min qPos qNeg = wPsi) :
    let progA1 : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
      [ .subAbs (scReg s 0) (scReg s 1) (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with phiCmp := cmp }),
        .subAbs (scReg s 2) (scReg s 3) (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with psiCmp := cmp }) ]
    let es := evalProg progA1 es0
    es.out = es0.out ∧
    es.st = { es0.st with phiCmp := compare pPos pNeg, psiCmp := compare qPos qNeg } ∧
    es.regs (scReg s 0) = wPhi ∧ es.regs (scReg s 2) = wPsi ∧ es.regs (scReg s 4) = m ∧
    es.regs (scReg s 5) = m + 1 ∧ es.regs (scReg s 6) = m + 1 ∧
    (∀ r : Fin (2 * s + 8), r.val < 2 * s → es.regs r = es0.regs r) := by
  intro progA1
  let e1 := evalMicroInstr (.subAbs (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    (scReg s 0) (scReg s 1) (fin_ne_add (by omega))
    (fun st cmp _ ↦ { st with phiCmp := cmp })) es0
  let e2 := evalMicroInstr (.subAbs (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    (scReg s 2) (scReg s 3) (fin_ne_add (by omega))
    (fun st cmp _ ↦ { st with psiCmp := cmp })) e1
  change e2.out = es0.out ∧ _
  have he1_p : e1.regs (scReg s 0) = wPhi := by
    simp only [e1, evalMicroInstr_subAbs_def, Function.update_self, hpPos, hpNeg, hwPhi]
  have he1_qp : e1.regs (scReg s 2) = qPos := by
    simp only [e1, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), hqPos]
  have he1_qn : e1.regs (scReg s 3) = qNeg := by
    simp only [e1, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), hqNeg]
  have he1_m : e1.regs (scReg s 4) = m := by
    simp only [e1, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), hmReg]
  have he1_t1 : e1.regs (scReg s 5) = m + 1 := by
    simp only [e1, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), ht1Reg]
  have he1_t2 : e1.regs (scReg s 6) = m + 1 := by
    simp only [e1, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), ht2Reg]
  have he2_p : e2.regs (scReg s 0) = wPhi := by
    simp only [e2, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), he1_p]
  have he2_qp : e2.regs (scReg s 2) = wPsi := by
    simp only [e2, evalMicroInstr_subAbs_def, Function.update_self, he1_qp, he1_qn, hwPsi]
  have he2_m : e2.regs (scReg s 4) = m := by
    simp only [e2, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), he1_m]
  have he2_t1 : e2.regs (scReg s 5) = m + 1 := by
    simp only [e2, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), he1_t1]
  have he2_t2 : e2.regs (scReg s 6) = m + 1 := by
    simp only [e2, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), he1_t2]
  have hst : e2.st = { es0.st with phiCmp := compare pPos pNeg, psiCmp := compare qPos qNeg } := by
    simp only [e2, evalMicroInstr_subAbs_def]
    rw [he1_qp, he1_qn]
    simp only [e1, evalMicroInstr_subAbs_def]
    rw [hpPos, hpNeg]
  have hlt : ∀ r : Fin (2 * s + 8), r.val < 2 * s → e2.regs r = es0.regs r := fun r hr ↦ by
    have h0 : r ≠ scReg s 0 := fin_ne_add (by omega)
    have h2 : r ≠ scReg s 2 := fin_ne_add (by omega)
    simp only [e2, evalMicroInstr_subAbs_def]; rw [Function.update_of_ne h2]
    simp only [e1, evalMicroInstr_subAbs_def]; rw [Function.update_of_ne h0]
  exact ⟨rfl, hst, he2_p, he2_qp, he2_m, he2_t1, he2_t2, hlt⟩

private lemma evalProg_reconScalar_A2 {n s : ℕ}
    (es2 : ExecState (ReconState n s) (2 * s + 8)) (m wPhi wPsi : ℕ)
    (hp : es2.regs (scReg s 0) = wPhi)
    (hqp : es2.regs (scReg s 2) = wPsi)
    (hm : es2.regs (scReg s 4) = m)
    (ht1 : es2.regs (scReg s 5) = m + 1)
    (ht2 : es2.regs (scReg s 6) = m + 1) :
    let progA2 : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
      [ .subAbs (scReg s 0) (scReg s 2) (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with sameWind := (st.phiCmp == st.psiCmp) && (cmp == .eq) }),
        .subAbs (scReg s 4) (scReg s 2) (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with mulEq := (cmp == .eq) }) ]
    let es := evalProg progA2 es2
    es.out = es2.out ∧
    es.st = { es2.st with
      sameWind := ((es2.st.phiCmp == es2.st.psiCmp) && (compare wPhi wPsi == .eq)),
      mulEq := (compare m wPsi == .eq) } ∧
    es.regs (scReg s 2) = wPsi ∧ es.regs (scReg s 5) = m + 1 ∧ es.regs (scReg s 6) = m + 1 ∧
    (∀ r : Fin (2 * s + 8), r.val < 2 * s → es.regs r = es2.regs r) := by
  intro progA2
  let e3 := evalMicroInstr (.subAbs (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    (scReg s 0) (scReg s 2) (fin_ne_add (by omega))
    (fun st cmp _ ↦ { st with sameWind := (st.phiCmp == st.psiCmp) && (cmp == .eq) })) es2
  let e4 := evalMicroInstr (.subAbs (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    (scReg s 4) (scReg s 2) (fin_ne_add (by omega))
    (fun st cmp _ ↦ { st with mulEq := (cmp == .eq) })) e3
  change e4.out = es2.out ∧ _
  have he3_qp : e3.regs (scReg s 2) = wPsi := by
    simp only [e3, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), hqp]
  have he3_m : e3.regs (scReg s 4) = m := by
    simp only [e3, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), hm]
  have he3_t1 : e3.regs (scReg s 5) = m + 1 := by
    simp only [e3, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), ht1]
  have he3_t2 : e3.regs (scReg s 6) = m + 1 := by
    simp only [e3, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), ht2]
  have he4_qp : e4.regs (scReg s 2) = wPsi := by
    simp only [e4, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), he3_qp]
  have he4_t1 : e4.regs (scReg s 5) = m + 1 := by
    simp only [e4, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), he3_t1]
  have he4_t2 : e4.regs (scReg s 6) = m + 1 := by
    simp only [e4, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (fin_ne_add (by omega)), he3_t2]
  have hst : e4.st = { es2.st with
      sameWind := ((es2.st.phiCmp == es2.st.psiCmp) && (compare wPhi wPsi == .eq)),
      mulEq := (compare m wPsi == .eq) } := by
    simp only [e4, evalMicroInstr_subAbs_def]
    rw [he3_m, he3_qp]
    simp only [e3, evalMicroInstr_subAbs_def]
    rw [hp, hqp]
  have hlt : ∀ r : Fin (2 * s + 8), r.val < 2 * s → e4.regs r = es2.regs r := fun r hr ↦ by
    have h0 : r ≠ scReg s 0 := fin_ne_add (by omega)
    have h4 : r ≠ scReg s 4 := fin_ne_add (by omega)
    simp only [e4, evalMicroInstr_subAbs_def]; rw [Function.update_of_ne h4]
    simp only [e3, evalMicroInstr_subAbs_def]; rw [Function.update_of_ne h0]
  exact ⟨rfl, hst, he4_qp, he4_t1, he4_t2, hlt⟩

private lemma evalProg_reconScalar_A {n s : ℕ}
    (es0 : ExecState (ReconState n s) (2 * s + 8))
    (pPos pNeg qPos qNeg m wPhi wPsi : ℕ)
    (hpPos : es0.regs (scReg s 0) = pPos)
    (hpNeg : es0.regs (scReg s 1) = pNeg)
    (hqPos : es0.regs (scReg s 2) = qPos)
    (hqNeg : es0.regs (scReg s 3) = qNeg)
    (hmReg : es0.regs (scReg s 4) = m)
    (ht1Reg : es0.regs (scReg s 5) = m + 1)
    (ht2Reg : es0.regs (scReg s 6) = m + 1)
    (hwPhi : max pPos pNeg - min pPos pNeg = wPhi)
    (hwPsi : max qPos qNeg - min qPos qNeg = wPsi) :
    let progA : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
      [ .subAbs (scReg s 0) (scReg s 1) (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with phiCmp := cmp }),
        .subAbs (scReg s 2) (scReg s 3) (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with psiCmp := cmp }),
        .subAbs (scReg s 0) (scReg s 2) (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with sameWind := (st.phiCmp == st.psiCmp) && (cmp == .eq) }),
        .subAbs (scReg s 4) (scReg s 2) (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with mulEq := (cmp == .eq) }) ]
    let es := evalProg progA es0
    es.out = es0.out ∧
    es.st.seenFirst = es0.st.seenFirst ∧ es.st.phi0 = es0.st.phi0 ∧
    es.st.psi0 = es0.st.psi0 ∧ es.st.xAllFwd = es0.st.xAllFwd ∧
    es.st.xAllBwd = es0.st.xAllBwd ∧
    es.st.fwdGamma = es0.st.fwdGamma ∧ es.st.fwdStrict = es0.st.fwdStrict ∧
    es.st.revGamma = es0.st.revGamma ∧ es.st.revStrict = es0.st.revStrict ∧
    es.st.phiCmp = compare pPos pNeg ∧ es.st.psiCmp = compare qPos qNeg ∧
    es.st.sameWind = ((compare pPos pNeg == compare qPos qNeg) && (compare wPhi wPsi == .eq)) ∧
    es.st.mulEq = (compare m wPsi == .eq) ∧
    es.regs (scReg s 2) = wPsi ∧ es.regs (scReg s 5) = m + 1 ∧ es.regs (scReg s 6) = m + 1 ∧
    (∀ r : Fin (2 * s + 8), r.val < 2 * s → es.regs r = es0.regs r) := by
  intro progA
  let p1 : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
    [ .subAbs (scReg s 0) (scReg s 1) (fin_ne_add (by omega))
        (fun st cmp _ ↦ { st with phiCmp := cmp }),
      .subAbs (scReg s 2) (scReg s 3) (fin_ne_add (by omega))
        (fun st cmp _ ↦ { st with psiCmp := cmp }) ]
  let p2 : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
    [ .subAbs (scReg s 0) (scReg s 2) (fin_ne_add (by omega))
        (fun st cmp _ ↦ { st with sameWind := (st.phiCmp == st.psiCmp) && (cmp == .eq) }),
      .subAbs (scReg s 4) (scReg s 2) (fin_ne_add (by omega))
        (fun st cmp _ ↦ { st with mulEq := (cmp == .eq) }) ]
  have hsplit : progA = p1 ++ p2 := rfl
  have heq : evalProg progA es0 = evalProg p2 (evalProg p1 es0) := by
    rw [hsplit, evalProg_append']
  change (fun es : ExecState (ReconState n s) (2 * s + 8) ↦
    es.out = es0.out ∧
    es.st.seenFirst = es0.st.seenFirst ∧ es.st.phi0 = es0.st.phi0 ∧
    es.st.psi0 = es0.st.psi0 ∧ es.st.xAllFwd = es0.st.xAllFwd ∧
    es.st.xAllBwd = es0.st.xAllBwd ∧
    es.st.fwdGamma = es0.st.fwdGamma ∧ es.st.fwdStrict = es0.st.fwdStrict ∧
    es.st.revGamma = es0.st.revGamma ∧ es.st.revStrict = es0.st.revStrict ∧
    es.st.phiCmp = compare pPos pNeg ∧ es.st.psiCmp = compare qPos qNeg ∧
    es.st.sameWind = ((compare pPos pNeg == compare qPos qNeg) && (compare wPhi wPsi == .eq)) ∧
    es.st.mulEq = (compare m wPsi == .eq) ∧
    es.regs (scReg s 2) = wPsi ∧ es.regs (scReg s 5) = m + 1 ∧ es.regs (scReg s 6) = m + 1 ∧
    (∀ r : Fin (2 * s + 8), r.val < 2 * s → es.regs r = es0.regs r)) (evalProg progA es0)
  rw [heq]
  dsimp only
  obtain ⟨ho1, hst1, hp1, hqp1, hm1, ht11, ht21, hlt1⟩ :=
    evalProg_reconScalar_A1 es0 pPos pNeg qPos qNeg m wPhi wPsi hpPos hpNeg hqPos hqNeg hmReg
      ht1Reg ht2Reg hwPhi hwPsi
  obtain ⟨ho2, hst2, hqp2, ht12, ht22, hlt2⟩ :=
    evalProg_reconScalar_A2 _ m wPhi wPsi hp1 hqp1 hm1 ht11 ht21
  have hst : (evalProg p2 (evalProg p1 es0)).st =
      { es0.st with
        phiCmp := compare pPos pNeg,
        psiCmp := compare qPos qNeg,
        sameWind := ((compare pPos pNeg == compare qPos qNeg) && (compare wPhi wPsi == .eq)),
        mulEq := (compare m wPsi == .eq) } := by
    rw [hst2, hst1]
  refine ⟨ho2.trans ho1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hqp2, ht12, ht22, fun r hr ↦ (hlt2 r hr).trans (hlt1 r hr)⟩
  all_goals rw [hst]

private lemma evalProg_reconScalar_B {n s : ℕ}
    (es4 : ExecState (ReconState n s) (2 * s + 8)) (m wPsi : ℕ)
    (hqp : es4.regs ⟨2 * s + 2, by omega⟩ = wPsi)
    (ht1 : es4.regs ⟨2 * s + 5, by omega⟩ = m + 1)
    (ht2 : es4.regs ⟨2 * s + 6, by omega⟩ = m + 1) :
    let rPsiPos : Fin (2 * s + 8) := ⟨2 * s + 2, by omega⟩
    let rT1 : Fin (2 * s + 8) := ⟨2 * s + 5, by omega⟩
    let rT2 : Fin (2 * s + 8) := ⟨2 * s + 6, by omega⟩
    let rConst : Fin (2 * s + 8) := ⟨2 * s + 7, by omega⟩
    let progB : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
      [ .mulConst rT1 2 le_rfl,
        .mulConst rT2 2 le_rfl,
        .loadConst rConst (encodeBinaryNat 1) (stripTrailingFalse_encodeBinaryNat 1) ]
    let es := evalProg progB es4
    es.out = es4.out ∧ es.st = es4.st ∧
    es.regs rPsiPos = wPsi ∧ es.regs rT1 = (m + 1) * 2 ∧ es.regs rT2 = (m + 1) * 2 ∧
    es.regs rConst = 1 ∧
    (∀ r : Fin (2 * s + 8), r.val < 2 * s → es.regs r = es4.regs r) := by
  intro rPsiPos rT1 rT2 rConst progB
  let e5 := evalMicroInstr (.mulConst (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    rT1 2 le_rfl) es4
  let e6 := evalMicroInstr (.mulConst (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    rT2 2 le_rfl) e5
  let e7 := evalMicroInstr (.loadConst (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    rConst (encodeBinaryNat 1) (stripTrailingFalse_encodeBinaryNat 1)) e6
  change e7.out = es4.out ∧ _
  have hPsiPos4 : es4.regs rPsiPos = wPsi := hqp
  have hT14 : es4.regs rT1 = m + 1 := ht1
  have hT24 : es4.regs rT2 = m + 1 := ht2
  have he5_qp : e5.regs rPsiPos = wPsi := by
    simp only [e5, evalMicroInstr_mulConst_def]
    rw [Function.update_of_ne (by simp [rPsiPos, rT1, Fin.ext_iff]), hPsiPos4]
  have he5_t1 : e5.regs rT1 = (m + 1) * 2 := by
    simp only [e5, evalMicroInstr_mulConst_def]; rw [Function.update_self, hT14]
  have he5_t2 : e5.regs rT2 = m + 1 := by
    simp only [e5, evalMicroInstr_mulConst_def]
    rw [Function.update_of_ne (by simp [rT2, rT1, Fin.ext_iff]), hT24]
  have he6_qp : e6.regs rPsiPos = wPsi := by
    simp only [e6, evalMicroInstr_mulConst_def]
    rw [Function.update_of_ne (by simp [rPsiPos, rT2, Fin.ext_iff]), he5_qp]
  have he6_t1 : e6.regs rT1 = (m + 1) * 2 := by
    simp only [e6, evalMicroInstr_mulConst_def]
    rw [Function.update_of_ne (by simp [rT1, rT2, Fin.ext_iff]), he5_t1]
  have he6_t2 : e6.regs rT2 = (m + 1) * 2 := by
    simp only [e6, evalMicroInstr_mulConst_def]; rw [Function.update_self, he5_t2]
  have he7_qp : e7.regs rPsiPos = wPsi := by
    simp only [e7, evalMicroInstr_loadConst_def]
    rw [Function.update_of_ne (by simp [rPsiPos, rConst, Fin.ext_iff]), he6_qp]
  have he7_t1 : e7.regs rT1 = (m + 1) * 2 := by
    simp only [e7, evalMicroInstr_loadConst_def]
    rw [Function.update_of_ne (by simp [rT1, rConst, Fin.ext_iff]), he6_t1]
  have he7_t2 : e7.regs rT2 = (m + 1) * 2 := by
    simp only [e7, evalMicroInstr_loadConst_def]
    rw [Function.update_of_ne (by simp [rT2, rConst, Fin.ext_iff]), he6_t2]
  have he7_c : e7.regs rConst = 1 := by
    simp only [e7, evalMicroInstr_loadConst_def]
    rw [Function.update_self, natOfBits_encodeBinaryNat]
  have hlt : ∀ r : Fin (2 * s + 8), r.val < 2 * s → e7.regs r = es4.regs r := fun r hr ↦ by
    have h5 : r ≠ rT1 := fun h ↦ Nat.not_le_of_lt hr (h ▸ Nat.le_add_right (2 * s) 5)
    have h6 : r ≠ rT2 := fun h ↦ Nat.not_le_of_lt hr (h ▸ Nat.le_add_right (2 * s) 6)
    have h7 : r ≠ rConst := fun h ↦ Nat.not_le_of_lt hr (h ▸ Nat.le_add_right (2 * s) 7)
    simp only [e7, evalMicroInstr_loadConst_def]; rw [Function.update_of_ne h7]
    simp only [e6, evalMicroInstr_mulConst_def]; rw [Function.update_of_ne h6]
    simp only [e5, evalMicroInstr_mulConst_def]; rw [Function.update_of_ne h5]
  exact ⟨rfl, rfl, he7_qp, he7_t1, he7_t2, he7_c, hlt⟩

private lemma evalProg_reconScalar_C {n s : ℕ}
    (es7 : ExecState (ReconState n s) (2 * s + 8)) (m wPsi : ℕ)
    (hqp : es7.regs ⟨2 * s + 2, by omega⟩ = wPsi)
    (ht1 : es7.regs ⟨2 * s + 5, by omega⟩ = (m + 1) * 2)
    (ht2 : es7.regs ⟨2 * s + 6, by omega⟩ = (m + 1) * 2)
    (hc : es7.regs ⟨2 * s + 7, by omega⟩ = 1)
    (hwPsi_le : wPsi ≤ m) :
    let rPsiPos : Fin (2 * s + 8) := ⟨2 * s + 2, by omega⟩
    let rT1 : Fin (2 * s + 8) := ⟨2 * s + 5, by omega⟩
    let rT2 : Fin (2 * s + 8) := ⟨2 * s + 6, by omega⟩
    let rConst : Fin (2 * s + 8) := ⟨2 * s + 7, by omega⟩
    let progC : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
      [ .subAbs rT1 rConst (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .subAbs rT1 rPsiPos (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .subAbs rT2 rT1 (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .loadConst rConst (encodeBinaryNat (s - 1)) (stripTrailingFalse_encodeBinaryNat _) ]
    let es := evalProg progC es7
    es.out = es7.out ∧ es.st = es7.st ∧
    es.regs rT2 = wPsi + 1 ∧ es.regs rConst = s - 1 ∧
    (∀ r : Fin (2 * s + 8), r.val < 2 * s → es.regs r = es7.regs r) := by
  intro rPsiPos rT1 rT2 rConst progC
  let e8 := evalMicroInstr (.subAbs (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    rT1 rConst (fin_ne_add (by omega)) (fun st _ _ ↦ st)) es7
  let e9 := evalMicroInstr (.subAbs (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    rT1 rPsiPos (fin_ne_add (by omega)) (fun st _ _ ↦ st)) e8
  let e10 := evalMicroInstr (.subAbs (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    rT2 rT1 (fin_ne_add (by omega)) (fun st _ _ ↦ st)) e9
  let e11 := evalMicroInstr (.loadConst (S := ReconState n s) (maxRem := 2) (maxOut := 1)
    rConst (encodeBinaryNat (s - 1)) (stripTrailingFalse_encodeBinaryNat _)) e10
  change e11.out = es7.out ∧ _
  have hqp7 : es7.regs rPsiPos = wPsi := hqp
  have ht17 : es7.regs rT1 = (m + 1) * 2 := ht1
  have ht27 : es7.regs rT2 = (m + 1) * 2 := ht2
  have hc7 : es7.regs rConst = 1 := hc
  have he8_qp : e8.regs rPsiPos = wPsi := by
    simp only [e8, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (by simp [rPsiPos, rT1, Fin.ext_iff]), hqp7]
  have he8_t1 : e8.regs rT1 = 2 * m + 1 := by
    simp only [e8, evalMicroInstr_subAbs_def]; rw [Function.update_self, ht17, hc7, subAbs_step1]
  have he8_t2 : e8.regs rT2 = (m + 1) * 2 := by
    simp only [e8, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (by simp [rT2, rT1, Fin.ext_iff]), ht27]
  have he9_t1 : e9.regs rT1 = 2 * m + 1 - wPsi := by
    simp only [e9, evalMicroInstr_subAbs_def]
    rw [Function.update_self, he8_t1, he8_qp, subAbs_step2 hwPsi_le]
  have he9_t2 : e9.regs rT2 = (m + 1) * 2 := by
    simp only [e9, evalMicroInstr_subAbs_def]
    rw [Function.update_of_ne (by simp [rT2, rT1, Fin.ext_iff]), he8_t2]
  have he10_t2 : e10.regs rT2 = wPsi + 1 := by
    simp only [e10, evalMicroInstr_subAbs_def]
    rw [Function.update_self, he9_t2, he9_t1, subAbs_step3 hwPsi_le]
  have he11_t2 : e11.regs rT2 = wPsi + 1 := by
    simp only [e11, evalMicroInstr_loadConst_def]
    rw [Function.update_of_ne (by simp [rT2, rConst, Fin.ext_iff]), he10_t2]
  have he11_c : e11.regs rConst = s - 1 := by
    simp only [e11, evalMicroInstr_loadConst_def]
    rw [Function.update_self, natOfBits_encodeBinaryNat]
  have hlt : ∀ r : Fin (2 * s + 8), r.val < 2 * s → e11.regs r = es7.regs r := fun r hr ↦ by
    have h5 : r ≠ rT1 := fun h ↦ Nat.not_le_of_lt hr (h ▸ Nat.le_add_right (2 * s) 5)
    have h6 : r ≠ rT2 := fun h ↦ Nat.not_le_of_lt hr (h ▸ Nat.le_add_right (2 * s) 6)
    have h7 : r ≠ rConst := fun h ↦ Nat.not_le_of_lt hr (h ▸ Nat.le_add_right (2 * s) 7)
    simp only [e11, evalMicroInstr_loadConst_def]; rw [Function.update_of_ne h7]
    simp only [e10, evalMicroInstr_subAbs_def]; rw [Function.update_of_ne h6]
    simp only [e9, evalMicroInstr_subAbs_def]; rw [Function.update_of_ne h5]
    simp only [e8, evalMicroInstr_subAbs_def]; rw [Function.update_of_ne h5]
  exact ⟨rfl, rfl, he11_t2, he11_c, hlt⟩

lemma evalProg_reconScalar {n s : ℕ}
    (es0 : ExecState (ReconState n s) (2 * s + 8))
    (pPos pNeg qPos qNeg m wPhi wPsi : ℕ)
    (hpPos : es0.regs ⟨2 * s, by omega⟩ = pPos)
    (hpNeg : es0.regs ⟨2 * s + 1, by omega⟩ = pNeg)
    (hqPos : es0.regs ⟨2 * s + 2, by omega⟩ = qPos)
    (hqNeg : es0.regs ⟨2 * s + 3, by omega⟩ = qNeg)
    (hmReg : es0.regs ⟨2 * s + 4, by omega⟩ = m)
    (ht1Reg : es0.regs ⟨2 * s + 5, by omega⟩ = m + 1)
    (ht2Reg : es0.regs ⟨2 * s + 6, by omega⟩ = m + 1)
    (hwPhi : max pPos pNeg - min pPos pNeg = wPhi)
    (hwPsi : max qPos qNeg - min qPos qNeg = wPsi)
    (hwPsi_le : wPsi ≤ m) :
    let rPhiPos : Fin (2 * s + 8) := ⟨2 * s, by omega⟩
    let rPhiNeg : Fin (2 * s + 8) := ⟨2 * s + 1, by omega⟩
    let rPsiPos : Fin (2 * s + 8) := ⟨2 * s + 2, by omega⟩
    let rPsiNeg : Fin (2 * s + 8) := ⟨2 * s + 3, by omega⟩
    let rM : Fin (2 * s + 8) := ⟨2 * s + 4, by omega⟩
    let rT1 : Fin (2 * s + 8) := ⟨2 * s + 5, by omega⟩
    let rT2 : Fin (2 * s + 8) := ⟨2 * s + 6, by omega⟩
    let rConst : Fin (2 * s + 8) := ⟨2 * s + 7, by omega⟩
    let progScalar : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
      [ .subAbs rPhiPos rPhiNeg (fin_ne_add (by omega)) (fun st cmp _ ↦ { st with phiCmp := cmp }),
        .subAbs rPsiPos rPsiNeg (fin_ne_add (by omega)) (fun st cmp _ ↦ { st with psiCmp := cmp }),
        .subAbs rPhiPos rPsiPos (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with sameWind := (st.phiCmp == st.psiCmp) && (cmp == .eq) }),
        .subAbs rM rPsiPos (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with mulEq := (cmp == .eq) }),
        .mulConst rT1 2 le_rfl,
        .mulConst rT2 2 le_rfl,
        .loadConst rConst (encodeBinaryNat 1) (stripTrailingFalse_encodeBinaryNat 1),
        .subAbs rT1 rConst (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .subAbs rT1 rPsiPos (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .subAbs rT2 rT1 (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .loadConst rConst (encodeBinaryNat (s - 1)) (stripTrailingFalse_encodeBinaryNat _) ]
    let es := evalProg progScalar es0
    es.out = es0.out ∧
    es.st.seenFirst = es0.st.seenFirst ∧ es.st.phi0 = es0.st.phi0 ∧
    es.st.psi0 = es0.st.psi0 ∧ es.st.xAllFwd = es0.st.xAllFwd ∧
    es.st.xAllBwd = es0.st.xAllBwd ∧
    es.st.fwdGamma = es0.st.fwdGamma ∧ es.st.fwdStrict = es0.st.fwdStrict ∧
    es.st.revGamma = es0.st.revGamma ∧ es.st.revStrict = es0.st.revStrict ∧
    es.st.phiCmp = compare pPos pNeg ∧ es.st.psiCmp = compare qPos qNeg ∧
    es.st.sameWind = ((compare pPos pNeg == compare qPos qNeg) && (compare wPhi wPsi == .eq)) ∧
    es.st.mulEq = (compare m wPsi == .eq) ∧
    es.regs rT2 = wPsi + 1 ∧ es.regs rConst = s - 1 ∧
    (∀ r : Fin (2 * s + 8), r.val < 2 * s → es.regs r = es0.regs r) := by
  intro rPhiPos rPhiNeg rPsiPos rPsiNeg rM rT1 rT2 rConst progScalar
  let progA : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
    [ .subAbs (scReg s 0) (scReg s 1) (fin_ne_add (by omega))
        (fun st cmp _ ↦ { st with phiCmp := cmp }),
      .subAbs (scReg s 2) (scReg s 3) (fin_ne_add (by omega))
        (fun st cmp _ ↦ { st with psiCmp := cmp }),
      .subAbs (scReg s 0) (scReg s 2) (fin_ne_add (by omega))
        (fun st cmp _ ↦ { st with sameWind := (st.phiCmp == st.psiCmp) && (cmp == .eq) }),
      .subAbs (scReg s 4) (scReg s 2) (fin_ne_add (by omega))
        (fun st cmp _ ↦ { st with mulEq := (cmp == .eq) }) ]
  let progB : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
    [ .mulConst rT1 2 le_rfl,
      .mulConst rT2 2 le_rfl,
      .loadConst rConst (encodeBinaryNat 1) (stripTrailingFalse_encodeBinaryNat 1) ]
  let progC : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
    [ .subAbs rT1 rConst (fin_ne_add (by omega)) (fun st _ _ ↦ st),
      .subAbs rT1 rPsiPos (fin_ne_add (by omega)) (fun st _ _ ↦ st),
      .subAbs rT2 rT1 (fin_ne_add (by omega)) (fun st _ _ ↦ st),
      .loadConst rConst (encodeBinaryNat (s - 1)) (stripTrailingFalse_encodeBinaryNat _) ]
  have hsplit : progScalar = (progA ++ progB) ++ progC := rfl
  have heq : evalProg progScalar es0 = evalProg progC (evalProg progB (evalProg progA es0)) := by
    rw [hsplit, evalProg_append', evalProg_append']
  change (fun es : ExecState (ReconState n s) (2 * s + 8) ↦
    es.out = es0.out ∧
    es.st.seenFirst = es0.st.seenFirst ∧ es.st.phi0 = es0.st.phi0 ∧
    es.st.psi0 = es0.st.psi0 ∧ es.st.xAllFwd = es0.st.xAllFwd ∧
    es.st.xAllBwd = es0.st.xAllBwd ∧
    es.st.fwdGamma = es0.st.fwdGamma ∧ es.st.fwdStrict = es0.st.fwdStrict ∧
    es.st.revGamma = es0.st.revGamma ∧ es.st.revStrict = es0.st.revStrict ∧
    es.st.phiCmp = compare pPos pNeg ∧ es.st.psiCmp = compare qPos qNeg ∧
    es.st.sameWind = ((compare pPos pNeg == compare qPos qNeg) && (compare wPhi wPsi == .eq)) ∧
    es.st.mulEq = (compare m wPsi == .eq) ∧
    es.regs rT2 = wPsi + 1 ∧ es.regs rConst = s - 1 ∧
    (∀ r : Fin (2 * s + 8), r.val < 2 * s → es.regs r = es0.regs r)) (evalProg progScalar es0)
  rw [heq]
  dsimp only
  obtain ⟨hoA, hsfA, hp0A, hq0A, hxfA, hxbA, hfgA, hfsA, hrgA, hrsA, hpcA, hqcA, hswA, hmeA,
    hqpA, ht1A, ht2A, hltA⟩ :=
    evalProg_reconScalar_A es0 pPos pNeg qPos qNeg m wPhi wPsi hpPos hpNeg hqPos hqNeg hmReg
      ht1Reg ht2Reg hwPhi hwPsi
  obtain ⟨hoB, hstB, hqpB, ht1B, ht2B, hcB, hltB⟩ :=
    evalProg_reconScalar_B _ m wPsi hqpA ht1A ht2A
  obtain ⟨hoC, hstC, ht2C, hcC, hltC⟩ :=
    evalProg_reconScalar_C _ m wPsi hqpB ht1B ht2B hcB hwPsi_le
  refine ⟨hoC.trans (hoB.trans hoA), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ht2C, hcC, fun r hr ↦ (hltC r hr).trans ((hltB r hr).trans (hltA r hr))⟩
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hsfA
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hp0A
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hq0A
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hxfA
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hxbA
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hfgA
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hfsA
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hrgA
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hrsA
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hpcA
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hqcA
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hswA
  · dsimp only [progA, progB, progC, rT1, rT2, rConst, rPsiPos]; rw [hstC, hstB]; exact hmeA

lemma evalProg_reconShift_flatMap {n s : ℕ} (isRev : Bool)
    (l : List (Fin s)) (hl : l.Nodup) (es : ExecState (ReconState n s) (2 * s + 8))
    (t2 tc : ℕ)
    (ht2 : es.regs ⟨2 * s + 6, by omega⟩ = t2)
    (htc : es.regs ⟨2 * s + 7, by omega⟩ = tc)
    (htc_val : tc = s - 1) :
    let es' := evalProg (l.flatMap fun i : Fin s ↦
      reconShiftCheckInstr (n := n)
        ⟨(if isRev then s + i.val else i.val), by split_ifs <;> have := i.isLt <;> omega⟩
        ⟨2 * s + 6, by omega⟩ ⟨2 * s + 7, by omega⟩
        (fin_ne_add (by split_ifs <;> have := i.isLt <;> omega))
        (fin_ne_add (by split_ifs <;> have := i.isLt <;> omega))
        isRev i) es
    es'.out = es.out ∧
    es'.st.seenFirst = es.st.seenFirst ∧ es'.st.phi0 = es.st.phi0 ∧
    es'.st.psi0 = es.st.psi0 ∧ es'.st.xAllFwd = es.st.xAllFwd ∧
    es'.st.xAllBwd = es.st.xAllBwd ∧ es'.st.phiCmp = es.st.phiCmp ∧
    es'.st.psiCmp = es.st.psiCmp ∧ es'.st.sameWind = es.st.sameWind ∧
    es'.st.mulEq = es.st.mulEq ∧
    es'.regs ⟨2 * s + 6, by omega⟩ = t2 ∧
    es'.regs ⟨2 * s + 7, by omega⟩ = tc ∧
    (isRev = false → es'.st.revGamma = es.st.revGamma ∧ es'.st.revStrict = es.st.revStrict ∧
      (∀ k : Fin s, es'.regs ⟨s + k.val, by have := k.isLt; omega⟩ =
        es.regs ⟨s + k.val, by have := k.isLt; omega⟩) ∧
      es'.st.fwdGamma = (fun j ↦ if j ∈ l then
        decide (t2 ≤ es.regs ⟨j.val, by omega⟩) else es.st.fwdGamma j) ∧
      es'.st.fwdStrict = (fun j ↦ if j ∈ l then
        decide (t2 + (s - 1) ≤ es.regs ⟨j.val, by omega⟩) else es.st.fwdStrict j)) ∧
    (isRev = true → es'.st.fwdGamma = es.st.fwdGamma ∧ es'.st.fwdStrict = es.st.fwdStrict ∧
      es'.st.revGamma = (fun j ↦ if j ∈ l then
        decide (t2 ≤ es.regs ⟨s + j.val, by omega⟩) else es.st.revGamma j) ∧
      es'.st.revStrict = (fun j ↦ if j ∈ l then
        decide (t2 + (s - 1) ≤ es.regs ⟨s + j.val, by omega⟩) else es.st.revStrict j)) := by
  induction l generalizing es with
  | nil =>
    simp only [List.flatMap_nil, evalProg_nil_def, List.not_mem_nil, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ht2, htc, fun _ ↦ ⟨trivial, trivial, fun _ ↦ trivial, trivial, trivial⟩,
      fun _ ↦ ⟨trivial, trivial, trivial, trivial⟩⟩
  | cons i is ih =>
    dsimp only at ih ⊢
    rw [List.flatMap_cons, evalProg_append']
    have hni : i ∉ is := (List.nodup_cons.mp hl).1
    have hnd : is.Nodup := (List.nodup_cons.mp hl).2
    let r : Fin (2 * s + 8) := ⟨if isRev then s + i.val else i.val, by
      split_ifs <;> have := i.isLt <;> omega⟩
    let rT2 : Fin (2 * s + 8) := ⟨2 * s + 6, by omega⟩
    let rC : Fin (2 * s + 8) := ⟨2 * s + 7, by omega⟩
    have hrT2 : r ≠ rT2 := fin_ne_add (by dsimp [r]; split_ifs <;> have := i.isLt <;> omega)
    have hrC : r ≠ rC := fin_ne_add (by dsimp [r]; split_ifs <;> have := i.isLt <;> omega)
    let es1 := evalProg (reconShiftCheckInstr r rT2 rC hrT2 hrC isRev i) es
    have hes1_eq : evalProg (reconShiftCheckInstr (n := n)
        ⟨(if isRev then s + i.val else i.val), by split_ifs <;> have := i.isLt <;> omega⟩
        ⟨2 * s + 6, by omega⟩ ⟨2 * s + 7, by omega⟩
        (fin_ne_add (by split_ifs <;> have := i.isLt <;> omega))
        (fin_ne_add (by split_ifs <;> have := i.isLt <;> omega))
        isRev i) es = es1 := rfl
    rw [hes1_eq]
    have hstep1 : es1.out = es.out ∧
        es1.st.seenFirst = es.st.seenFirst ∧ es1.st.phi0 = es.st.phi0 ∧
        es1.st.psi0 = es.st.psi0 ∧ es1.st.xAllFwd = es.st.xAllFwd ∧
        es1.st.xAllBwd = es.st.xAllBwd ∧ es1.st.phiCmp = es.st.phiCmp ∧
        es1.st.psiCmp = es.st.psiCmp ∧ es1.st.sameWind = es.st.sameWind ∧
        es1.st.mulEq = es.st.mulEq ∧
        es1.regs rT2 = t2 ∧ es1.regs rC = tc ∧
        (∀ j : Fin s, j ≠ i →
          es1.regs ⟨if isRev then s + j.val else j.val, by
            split_ifs <;> have := j.isLt <;> omega⟩ =
          es.regs ⟨if isRev then s + j.val else j.val, by
            split_ifs <;> have := j.isLt <;> omega⟩) ∧
        (isRev = false → es1.st.revGamma = es.st.revGamma ∧ es1.st.revStrict = es.st.revStrict ∧
          (∀ k : Fin s, es1.regs ⟨s + k.val, by have := k.isLt; omega⟩ =
            es.regs ⟨s + k.val, by have := k.isLt; omega⟩) ∧
          es1.st.fwdGamma = Function.update es.st.fwdGamma i (decide (t2 ≤ es.regs r)) ∧
          es1.st.fwdStrict = Function.update es.st.fwdStrict i
            (decide (t2 + (s - 1) ≤ es.regs r))) ∧
        (isRev = true → es1.st.fwdGamma = es.st.fwdGamma ∧ es1.st.fwdStrict = es.st.fwdStrict ∧
          es1.st.revGamma = Function.update es.st.revGamma i (decide (t2 ≤ es.regs r)) ∧
          es1.st.revStrict = Function.update es.st.revStrict i
            (decide (t2 + (s - 1) ≤ es.regs r))) := by
      dsimp only [es1]
      rw [reconShiftCheckInstr_def, evalProg_cons_def, evalMicroInstr_subAbs_def,
        evalProg_cons_def, evalMicroInstr_subAbs_def, evalProg_nil_def]
      dsimp only
      have hcmp1 : (compare (es.regs r) (es.regs rT2) != .lt) = decide (t2 ≤ es.regs r) := by
        rw [ht2]
        rcases Nat.lt_or_ge (es.regs r) t2 with h | h
        · rw [Nat.compare_eq_lt.mpr h]; symm; exact decide_eq_false (by omega)
        · rw [decide_eq_true h]
          cases hc : compare (es.regs r) t2
          · exact absurd (Nat.compare_eq_lt.mp hc) (by omega)
          · rfl
          · rfl
      have hdiff1 : max (es.regs r) (es.regs rT2) - min (es.regs r) (es.regs rT2) =
          if t2 ≤ es.regs r then es.regs r - t2 else t2 - es.regs r := by
        rw [ht2]; split_ifs with h
        · rw [max_eq_left h, min_eq_right h]
        · have := Nat.le_of_not_ge h; rw [max_eq_right this, min_eq_left this]
      have hcmp2 : (decide (t2 ≤ es.regs r) &&
            (compare (max (es.regs r) (es.regs rT2) - min (es.regs r) (es.regs rT2))
              (es.regs rC) != .lt)) =
          decide (t2 + (s - 1) ≤ es.regs r) := by
        rw [hdiff1, htc, htc_val]
        by_cases h1 : t2 ≤ es.regs r
        · simp only [h1, ↓reduceIte, decide_true, Bool.true_and]
          rcases Nat.lt_or_ge (es.regs r - t2) (s - 1) with h2 | h2
          · rw [Nat.compare_eq_lt.mpr h2]; symm; exact decide_eq_false (by omega)
          · have h2' : t2 + (s - 1) ≤ es.regs r := by omega
            rw [decide_eq_true h2']
            cases hc : compare (es.regs r - t2) (s - 1)
            · exact absurd (Nat.compare_eq_lt.mp hc) (by omega)
            · rfl
            · rfl
        · simp only [h1, ↓reduceIte, decide_false, Bool.false_and]
          symm; exact decide_eq_false (by omega)
      have hupd_ne : ∀ (v₁ v₂ : ℕ) (q : Fin (2 * s + 8)), q ≠ r →
          (Function.update (Function.update es.regs r v₁) r v₂) q = es.regs q := by
        intro v₁ v₂ q hqr; rw [Function.update_of_ne hqr, Function.update_of_ne hqr]
      have hregT2 : ∀ v₁ v₂ : ℕ,
          (Function.update (Function.update es.regs r v₁) r v₂) rT2 = t2 := fun v₁ v₂ ↦
        (hupd_ne v₁ v₂ rT2 hrT2.symm).trans ht2
      have hregC : ∀ v₁ v₂ : ℕ,
          (Function.update (Function.update es.regs r v₁) r v₂) rC = tc := fun v₁ v₂ ↦
        (hupd_ne v₁ v₂ rC hrC.symm).trans htc
      have hregj : ∀ (v₁ v₂ : ℕ) (j : Fin s), j ≠ i →
          (Function.update (Function.update es.regs r v₁) r v₂)
            ⟨if isRev then s + j.val else j.val, by split_ifs <;> have := j.isLt <;> omega⟩ =
          es.regs ⟨if isRev then s + j.val else j.val, by
            split_ifs <;> have := j.isLt <;> omega⟩ := by
        intro v₁ v₂ j hij
        have hne : (⟨if isRev then s + j.val else j.val, by
            split_ifs <;> have := j.isLt <;> omega⟩ : Fin (2 * s + 8)) ≠ r := by
          intro heq
          apply hij; apply Fin.ext
          have hv := congrArg (Fin.val : Fin (2 * s + 8) → ℕ) heq
          dsimp only [r] at hv
          cases isRev <;> simp at hv <;> omega
        exact hupd_ne v₁ v₂ _ hne
      cases isRev
      · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hregT2 _ _, hregC _ _,
          hregj _ _, ?_, ?_⟩
        · intro _
          simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self,
            Function.update_of_ne hrC.symm]
          have hrevReg : ∀ (v₁ v₂ : ℕ) (k : Fin s),
              (Function.update (Function.update es.regs r v₁) r v₂)
                ⟨s + k.val, by have := k.isLt; omega⟩ =
              es.regs ⟨s + k.val, by have := k.isLt; omega⟩ := by
            intro v₁ v₂ k
            have hne : (⟨s + k.val, by have := k.isLt; omega⟩ : Fin (2 * s + 8)) ≠ r := by
              intro heq
              have hv := congrArg (Fin.val : Fin (2 * s + 8) → ℕ) heq
              dsimp only [r] at hv; simp at hv; omega
            exact hupd_ne v₁ v₂ _ hne
          exact ⟨trivial, trivial, hrevReg _ _, congrArg (Function.update es.st.fwdGamma i) hcmp1,
            congrArg (Function.update es.st.fwdStrict i) (by rw [hcmp1, hcmp2])⟩
        · intro h; cases h
      · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hregT2 _ _, hregC _ _,
          hregj _ _, ?_, ?_⟩
        · intro h; cases h
        · intro _
          simp only [↓reduceIte, Function.update_self, Function.update_of_ne hrC.symm]
          exact ⟨trivial, trivial, congrArg (Function.update es.st.revGamma i) hcmp1,
            congrArg (Function.update es.st.revStrict i) (by rw [hcmp1, hcmp2])⟩
    have hrec := ih hnd es1 hstep1.2.2.2.2.2.2.2.2.2.2.1 hstep1.2.2.2.2.2.2.2.2.2.2.2.1
    rcases hstep1 with ⟨o1, sf1, p1, q1, xf1, xb1, pc1, qc1, sw1, me1, _, _, hrj1, hf1, ht1⟩
    rcases hrec with ⟨o2, sf2, p2, q2, xf2, xb2, pc2, qc2, sw2, me2, t2', tc', hf2, ht2'⟩
    refine ⟨o2.trans o1, sf2.trans sf1, p2.trans p1, q2.trans q1, xf2.trans xf1, xb2.trans xb1,
      pc2.trans pc1, qc2.trans qc1, sw2.trans sw1, me2.trans me1, t2', tc', ?_, ?_⟩
    · intro his
      obtain ⟨rg1, rs1, hrr1, fg1, fs1⟩ := hf1 his
      obtain ⟨rg2, rs2, hrr2, fg2, fs2⟩ := hf2 his
      refine ⟨rg2.trans rg1, rs2.trans rs1, fun k ↦ (hrr2 k).trans (hrr1 k), ?_, ?_⟩
      · ext j; rw [fg2]; by_cases hj : j ∈ is
        · have hij : j ≠ i := fun h ↦ hni (h ▸ hj)
          have hrj := hrj1 j hij; simp only [his, Bool.false_eq_true, ↓reduceIte] at hrj
          simp [hj, List.mem_cons, hrj]
        · by_cases hij : j = i
          · subst hij; simp [hj, List.mem_cons, fg1, r, his]
          · simp [hj, hij, List.mem_cons, fg1]
      · ext j; rw [fs2]; by_cases hj : j ∈ is
        · have hij : j ≠ i := fun h ↦ hni (h ▸ hj)
          have hrj := hrj1 j hij; simp only [his, Bool.false_eq_true, ↓reduceIte] at hrj
          simp [hj, List.mem_cons, hrj]
        · by_cases hij : j = i
          · subst hij; simp [hj, List.mem_cons, fs1, r, his]
          · simp [hj, hij, List.mem_cons, fs1]
    · intro his
      obtain ⟨fg1, fs1, rg1, rs1⟩ := ht1 his
      obtain ⟨fg2, fs2, rg2, rs2⟩ := ht2' his
      refine ⟨fg2.trans fg1, fs2.trans fs1, ?_, ?_⟩
      · ext j; rw [rg2]; by_cases hj : j ∈ is
        · have hij : j ≠ i := fun h ↦ hni (h ▸ hj)
          have hrj := hrj1 j hij; simp only [his, ↓reduceIte] at hrj
          simp [hj, List.mem_cons, hrj]
        · by_cases hij : j = i
          · subst hij; simp [hj, List.mem_cons, rg1, r, his]
          · simp [hj, hij, List.mem_cons, rg1]
      · ext j; rw [rs2]; by_cases hj : j ∈ is
        · have hij : j ≠ i := fun h ↦ hni (h ▸ hj)
          have hrj := hrj1 j hij; simp only [his, ↓reduceIte] at hrj
          simp [hj, List.mem_cons, hrj]
        · by_cases hij : j = i
          · subst hij; simp [hj, List.mem_cons, rs1, r, his]
          · simp [hj, hij, List.mem_cons, rs1]

lemma decideReconPos_rev_eq_with {m n s₁ s₂ : ℕ} [NeZero m] [NeZero n]
    [NeZero s₁] [NeZero s₂] (hs : s₁ = s₂)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (w : ℕ) (φ₀ ψ₀ : ZMod n) :
    (let rootY₁ : ZMod s₁ → OrientationSym := fun j ↦ revStr y (j.val : ZMod n)
     if (∀ j : ZMod n, revStr y j = .sym) ∧
         ((∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd)) then
       true
     else if ∃ i : ZMod s₁,
         w * n + s₁ ≤ greedyRepeatCount (shiftStr i rootY₁) (cycleStringList x) then
       true
     else if m = w * n then
       decide (φ₀ = ψ₀)
     else if ∀ i : ZMod s₁,
         w * n + 1 ≤ greedyRepeatCount (shiftStr i rootY₁) (cycleStringList x) then
       true
     else
       decide ((∀ c < (ψ₀ - φ₀).val,
           w * n + 1 ≤ greedyRepeatCount
             (shiftStr (((φ₀ + (c : ZMod n)).val : ZMod s₁)) rootY₁) (cycleStringList x)) ∨
         (∀ c < (φ₀ - ψ₀).val,
           w * n + 1 ≤ greedyRepeatCount
             (shiftStr (((ψ₀ + (c : ZMod n)).val : ZMod s₁)) rootY₁) (cycleStringList x)))) =
    (let yAllSym := decide (∀ j : ZMod n, y j = .sym)
     let xAllFwd := decide (∀ i : ZMod m, x i = .fwd)
     let xAllBwd := decide (∀ i : ZMod m, x i = .bwd)
     let rootY₂ : ZMod s₂ → OrientationSym := fun j ↦ revStr y (j.val : ZMod n)
     let revStrict : ZMod s₂ → Bool := fun i ↦
       decide (w * n + s₂ ≤ greedyRepeatCount (shiftStr i rootY₂) (cycleStringList x))
     let revGamma : ZMod s₂ → Bool := fun i ↦
       decide (w * n + 1 ≤ greedyRepeatCount (shiftStr i rootY₂) (cycleStringList x))
     if yAllSym && (xAllFwd || xAllBwd) then
       true
     else if ∃ i : ZMod s₂, revStrict i = true then
       true
     else if decide (m = w * n) then
       decide (φ₀ = ψ₀)
     else if ∀ i : ZMod s₂, revGamma i = true then
       true
     else
       decide ((∀ c < (ψ₀ - φ₀).val,
           revGamma (((φ₀ + (c : ZMod n)).val : ZMod s₂)) = true) ∨
         (∀ c < (φ₀ - ψ₀).val,
           revGamma (((ψ₀ + (c : ZMod n)).val : ZMod s₂)) = true))) := by
  subst hs
  have hsym : (∀ j : ZMod n, revStr y j = .sym) ↔ (∀ j : ZMod n, y j = .sym) := by
    constructor <;> intro h j
    · simpa [revStr_apply] using h (-1 - j)
    · simp only [revStr_apply]; rw [h (-1 - j)]; rfl
  simp only [hsym, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

end Papers.arxiv_2501_01599
