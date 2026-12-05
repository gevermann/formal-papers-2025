module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgQuadPrepCallA

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic `prepCall` Routine and Matrix Writer for Theorem 4.3(2)

Implements and certifies `quadFillMatCode` (`exec_quadFillMatCode`) and `quadPrepCall0`
(`exec_quadPrepCall0`) on `quadBankSize F k` registers under standard Lean axioms, populating even
memory `2 * a` with `encodeRectMatMul (quadChildMat ...)` before each rectangular matrix
multiplication subroutine call.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma finR_ne {R : ℕ} {a b : Fin R}
    (h : a.val ≠ b.val := by (try dsimp +zetaDelta only [qR]); decide) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private lemma qd {p : Prop}
    (h : p := by (try dsimp +zetaDelta only [qR]); decide) : p := h

private lemma exec_bin_p {R w : ℕ} (op : BinOp) (d a b : Fin R) (x : Data R) (v : ℕ)
    (hv : op.eval (x.regs a) (x.regs b) = v) (hf : Fits w v) :
    ExecWithin w (.op (.bin op d a b)) x (x.set d v) 1 := by
  have hf' : Fits w (op.eval (x.regs a) (x.regs b)) := by rw [hv]; exact hf
  simpa only [hv] using (ExecWithin.bin hf' : ExecWithin w (.op (.bin op d a b)) x _ 1)

/-! ### 4. Reusable Sentinel-Padded Matrix Writer `quadFillMatCode` -/

/-- Double loop writing a sentinel-padded `(dimR + 1) × (dimS + 1)` cross-edge matrix between
`partR` and `partS` into even memory `2 * (vBase + i * (dimS + 1) + l)` (for `i < dimR, l < dimS`,
plus sentinel `1` at `(dimR, dimS)`), preserving all odd memory, registers `0..25`, `35..40`, and
`rVBase = 43 + 2 * k`. -/
def quadFillMatCode (F : ConstraintFamily) (k aR aS : ℕ)
    (haR1 : 1 ≤ aR) (haS1 : 1 ≤ aS) (haR_k : aR ≤ k) (haS_k : aS ≤ k)
    (partR partS : Fin 3)
    (rTargetW rBoxR rBoxS rDimR rDimS : Fin (quadBankSize F k)) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rOne : Fin R := (qR 24)
  let rValR : Fin R := (qR 26)
  let rOut : Fin R := (qR 27)
  let rVIdx : Fin R := (qR 28)
  let rAddr : Fin R := (qR 29)
  let rI : Fin R := (qR 41)
  let rL : Fin R := (qR 42)
  let rVBase : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
  let innerBody : Code .standard R :=
    .seq (.op (.bin .mul rVIdx rBoxS rDimS)) <|
    .seq (.op (.bin .add rVIdx rVIdx rL)) <|
    .seq (quadLoadTupleCode F k aS partS k (by omega) rOut) <|
    .seq (quadCrossEdgeCode F k aR aS haR1 haS1 haR_k haS_k rTargetW) <|
    .seq (.op (.bin .add rAddr rDimS rOne)) <|
    .seq (.op (.bin .mul rAddr rI rAddr)) <|
    .seq (.op (.bin .add rAddr rAddr rL)) <|
    .seq (.op (.bin .add rAddr rVBase rAddr)) <|
    .seq (.op (.bin .add rAddr rAddr rAddr)) <|
    .seq (.op (.store rAddr rOut)) <|
    .op (.bin .add rL rL rOne)
  let outerBody : Code .standard R :=
    .seq (.op (.bin .mul rVIdx rBoxR rDimR)) <|
    .seq (.op (.bin .add rVIdx rVIdx rI)) <|
    .seq (quadLoadTupleCode F k aR partR 0 (by omega) rValR) <|
    .seq (.op (.const rL 0)) <|
    .seq (.loop (.lt rL rDimS) innerBody) <|
    .op (.bin .add rI rI rOne)
  .seq (.op (.const rI 0)) <|
  .seq (.loop (.lt rI rDimR) outerBody) <|
  .seq (.op (.bin .add rAddr rDimS rOne)) <|
  .seq (.op (.bin .mul rAddr rDimR rAddr)) <|
  .seq (.op (.bin .add rAddr rAddr rDimS)) <|
  .seq (.op (.bin .add rAddr rVBase rAddr)) <|
  .seq (.op (.bin .add rAddr rAddr rAddr)) <|
  .op (.store rAddr rOne)

private lemma quadCrossEdgeInd_eq_decide {F : ConstraintFamily} (Φ : CSPInstance F)
    (P ar as : ℕ) (har1 : 1 ≤ ar) (has1 : 1 ≤ as)
    (codeR valR codeS valS : ℕ → ℕ) (wTarget vR vS : ℕ)
    (hvalidR : valR vR = 1 → ∀ i : Fin ar, decodeBaseVec P ar (codeR vR) i < Φ.n)
    (hvalidS : valS vS = 1 → ∀ j : Fin as, decodeBaseVec P as (codeS vS) j < Φ.n) :
    let okCode : Prop :=
      ∃ (hvR : valR vR = 1) (hvS : valS vS = 1),
        let tr (i : Fin ar) : Fin Φ.n := ⟨decodeBaseVec P ar (codeR vR) i, hvalidR hvR i⟩
        let ts (j : Fin as) : Fin Φ.n := ⟨decodeBaseVec P as (codeS vS) j, hvalidS hvS j⟩
        tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧
        quadCrossWeight Φ tr ts = wTarget
    (if (Classical.propDecidable okCode).decide then 1 else 0) =
      quadCrossEdgeInd Φ P ar as har1 has1 codeR valR codeS valS wTarget vR vS := by
  intro okCode
  rw [quadCrossEdgeInd_eq_ite]
  have hiff : okCode ↔
      (valR vR = 1 ∧ valS vS = 1 ∧
        ∃ (hR : ∀ i : Fin ar, decodeBaseVec P ar (codeR vR) i < Φ.n)
          (hS : ∀ j : Fin as, decodeBaseVec P as (codeS vS) j < Φ.n),
          let tr (i : Fin ar) : Fin Φ.n := ⟨decodeBaseVec P ar (codeR vR) i, hR i⟩
          let ts (j : Fin as) : Fin Φ.n := ⟨decodeBaseVec P as (codeS vS) j, hS j⟩
          tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧
          quadCrossWeight Φ tr ts = wTarget) := by
    constructor
    · rintro ⟨hvR, hvS, hlt, hcw⟩
      exact ⟨hvR, hvS, hvalidR hvR, hvalidS hvS, hlt, hcw⟩
    · rintro ⟨hvR, hvS, hR, hS, hlt, hcw⟩
      exact ⟨hvR, hvS, hlt, hcw⟩
  by_cases h : okCode
  · have h2 := hiff.mp h
    cases Classical.propDecidable okCode with
    | isTrue _ =>
      cases Classical.propDecidable _ with
      | isTrue _ => rfl
      | isFalse hn => exact absurd h2 hn
    | isFalse hn => exact absurd h hn
  · have h2 : ¬_ := mt hiff.mpr h
    cases Classical.propDecidable okCode with
    | isFalse _ =>
      cases Classical.propDecidable _ with
      | isFalse _ => rfl
      | isTrue ht => exact absurd ht h2
    | isTrue ht => exact absurd ht h

/-- Execution certificate for `quadFillMatCode`. -/
theorem exec_quadFillMatCode {F : ConstraintFamily} {k aR aS w D P oddStart : ℕ}
    (har : familyMaxArity F ≤ 2)
    (haR1 : 1 ≤ aR) (haS1 : 1 ≤ aS) (haR_k : aR ≤ k) (haS_k : aS ≤ k)
    (partR partS : Fin 3)
    (hparR : quadPartArity k partR = aR) (hparS : quadPartArity k partS = aS)
    (rTargetW rBoxR rBoxS rDimR rDimS : Fin (quadBankSize F k))
    (htw_lt : rTargetW.val < 26)
    (hbox_regs : rBoxR.val ∈ ({35, 36, 37} : Finset ℕ) ∧ rBoxS.val ∈ ({35, 36, 37} : Finset ℕ) ∧
      rDimR.val ∈ ({38, 39, 40} : Finset ℕ) ∧ rDimS.val ∈ ({38, 39, 40} : Finset ℕ))
    (Φ : CSPInstance F) (x : Data (quadBankSize F k))
    (hstat : QuadStaticTables Φ D P k oddStart x.mem)
    (hstatic_fits : ∀ s < (mkQuadSlots Φ.n Φ.constraints.length P k).prev1,
      Fits w (x.mem (oddStart + 2 * s)))
    (vBase boxR boxS dimR dimS wTgt : ℕ)
    (hbdR : (boxR + 1) * dimR ≤ P ^ aR) (hbdS : (boxS + 1) * dimS ≤ P ^ aS)
    (hr_n : x.regs (qR 4) = Φ.n) (hr_os : x.regs (qR 6) = oddStart)
    (hr_p : x.regs (qR 11) = P) (hr_tw : x.regs rTargetW = wTgt)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_1 : x.regs (qR 24) = 1)
    (hr_bR : x.regs rBoxR = boxR) (hr_bS : x.regs rBoxS = boxS)
    (hr_dR : x.regs rDimR = dimR) (hr_dS : x.regs rDimS = dimS)
    (hr_vb : x.regs ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩ = vBase)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      4 * (Φ.n + 1) ^ 2 + quadCrossShift F aR aS + 16 * aR * aS * Φ.constraints.length +
      2 * (vBase + (dimR + 1) * (dimS + 1)) + P ^ k + P + 40)) :
    let R := quadBankSize F k
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    let cR (v : ℕ) := x.mem (oddStart + 2 * (quadPartCodeSlot sl partR + v))
    let vR (v : ℕ) := x.mem (oddStart + 2 * (quadPartValSlot sl partR + v))
    let cS (v : ℕ) := x.mem (oddStart + 2 * (quadPartCodeSlot sl partS + v))
    let vS (v : ℕ) := x.mem (oddStart + 2 * (quadPartValSlot sl partS + v))
    let C_in := 12 * (aR * aS) + 2 * aS + 58
    ∃ y : Data R,
      ExecWithin w
        (quadFillMatCode F k aR aS haR1 haS1 haR_k haS_k partR partS rTargetW rBoxR rBoxS
          rDimR rDimS) x y (dimR * (dimS * C_in + 2 * aR + 30) + 12) ∧
      (∀ i < dimR, ∀ l < dimS,
        y.mem (2 * (vBase + i * (dimS + 1) + l)) =
          quadCrossEdgeInd Φ P aR aS haR1 haS1 cR vR cS vS wTgt (boxR * dimR + i)
            (boxS * dimS + l)) ∧
      y.mem (2 * (vBase + dimR * (dimS + 1) + dimS)) = 1 ∧
      (∀ addr : ℕ,
        (∀ i < dimR, ∀ l < dimS, addr ≠ 2 * (vBase + i * (dimS + 1) + l)) →
        addr ≠ 2 * (vBase + dimR * (dimS + 1) + dimS) →
        y.mem addr = x.mem addr) ∧
      ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ) ∨
        reg.val = 43 + 2 * k → y.regs reg = x.regs reg := by
  intro R sl cR vR cS vS C_in
  have hodd : oddStart % 2 = 1 := hstat.oddStart_odd
  have hP_pos : 0 < P := by rw [hstat.dyadic_bounds.2.1]; exact Nat.two_pow_pos D
  have hPa_le : ∀ e ≤ k, P ^ e ≤ P ^ k := fun e he ↦ Nat.pow_le_pow_right hP_pos he
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + 4 * (Φ.n + 1) ^ 2 + quadCrossShift F aR aS +
      16 * aR * aS * Φ.constraints.length + 2 * (vBase + (dimR + 1) * (dimS + 1)) + P ^ k + P + 40,
      Fits w u := fun _ hu ↦ hfit.of_le hu
  have hsorted_of : ∀ (pt : Fin 3) (a : ℕ) (hpa : quadPartArity k pt = a),
      QuadSortedPart Φ P a
        (fun v ↦ x.mem (oddStart + 2 * (quadPartCodeSlot sl pt + v)))
        (fun v ↦ x.mem (oddStart + 2 * (quadPartValSlot sl pt + v)))
        (fun v ↦ x.mem (oddStart + 2 * (quadPartNWSlot sl pt + v))) := by
    intro pt a hpa
    rcases pt with ⟨pv, hpv⟩
    match pv, hpv with
    | 0, _ => subst hpa; exact hstat.sorted1
    | 1, _ => subst hpa; exact hstat.sorted2
    | 2, _ => subst hpa; exact hstat.sorted3
    | _ + 3, h => omega
  have hsortR := hsorted_of partR aR hparR
  have hsortS := hsorted_of partS aS hparS
  have hcodeSlot_lt : ∀ (pt : Fin 3) (v : ℕ), v < P ^ quadPartArity k pt →
      quadPartCodeSlot sl pt + v < sl.prev1 := fun pt v hv ↦ by
    rcases pt with ⟨pv, hpv⟩
    match pv, hpv with
    | 0, _ => simp [sl] at hv ⊢; omega
    | 1, _ => simp [sl] at hv ⊢; omega
    | 2, _ => simp [sl] at hv ⊢; omega
    | _ + 3, h => omega
  let rOne : Fin R := (qR 24); let rValR : Fin R := (qR 26)
  let rOut : Fin R := (qR 27); let rVIdx : Fin R := (qR 28)
  let rAddr : Fin R := (qR 29); let rI : Fin R := (qR 41)
  let rL : Fin R := (qR 42)
  let rVBase : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
  let Keep (reg : Fin R) : Prop :=
    reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ) ∨ reg.val = 43 + 2 * k
  have hKeep_regs : Keep rBoxR ∧ Keep rBoxS ∧ Keep rDimR ∧ Keep rDimS ∧ Keep rTargetW ∧
      Keep rVBase := by
    have hsub1 : ({35, 36, 37} : Finset ℕ) ⊆ {35, 36, 37, 38, 39, 40} := by decide
    have hsub2 : ({38, 39, 40} : Finset ℕ) ⊆ {35, 36, 37, 38, 39, 40} := by decide
    refine ⟨Or.inr (Or.inl (hsub1 hbox_regs.1)), Or.inr (Or.inl (hsub1 hbox_regs.2.1)),
      Or.inr (Or.inl (hsub2 hbox_regs.2.2.1)), Or.inr (Or.inl (hsub2 hbox_regs.2.2.2)),
      Or.inl htw_lt, Or.inr (Or.inr rfl)⟩
  let u0 := x.set rI 0
  have eu0 : ExecWithin (B := .standard) w (.op (.const rI 0)) x u0 1 :=
    ExecWithin.const (fits_zero w)
  let OuterInv (s : Data R) : Prop :=
    let i := s.regs rI
    i ≤ dimR ∧
    (∀ i' < i, ∀ l < dimS,
      s.mem (2 * (vBase + i' * (dimS + 1) + l)) =
        quadCrossEdgeInd Φ P aR aS haR1 haS1 cR vR cS vS wTgt (boxR * dimR + i')
          (boxS * dimS + l)) ∧
    (∀ addr : ℕ, (∀ i' < i, ∀ l < dimS, addr ≠ 2 * (vBase + i' * (dimS + 1) + l)) →
      s.mem addr = x.mem addr) ∧
    ∀ reg : Fin R, Keep reg → s.regs reg = x.regs reg
  have hKeep_ne : ∀ {reg : Fin R}, Keep reg →
      reg ≠ rI ∧ reg ≠ rL ∧ reg ≠ rValR ∧ reg ≠ rOut ∧ reg ≠ rVIdx ∧ reg ≠ rAddr := by
    intro reg hk
    have hne : reg.val ≠ 41 ∧ reg.val ≠ 42 ∧ reg.val ≠ 26 ∧ reg.val ≠ 27 ∧
        reg.val ≠ 28 ∧ reg.val ≠ 29 := by
      rcases hk with h1 | h2 | h3
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
      · omega
    exact ⟨finR_ne hne.1, finR_ne hne.2.1, finR_ne hne.2.2.1, finR_ne hne.2.2.2.1,
      finR_ne hne.2.2.2.2.1, finR_ne hne.2.2.2.2.2⟩
  have hOuter0 : OuterInv u0 :=
    ⟨by simp [u0], fun _ hi ↦ by simp [u0] at hi, fun _ _ ↦ rfl,
      fun reg hk ↦ by simp [u0, Function.update_of_ne (hKeep_ne hk).1]⟩
  have hOuter_step : ∀ s : Data R, OuterInv s → s.regs rI < s.regs rDimR →
      ∃ t : Data R,
        ExecWithin w
          (.seq (.op (.bin .mul rVIdx rBoxR rDimR)) <|
           .seq (.op (.bin .add rVIdx rVIdx rI)) <|
           .seq (quadLoadTupleCode F k aR partR 0 (by omega) rValR) <|
           .seq (.op (.const rL 0)) <|
           .seq (.loop (.lt rL rDimS)
             (.seq (.op (.bin .mul rVIdx rBoxS rDimS)) <|
              .seq (.op (.bin .add rVIdx rVIdx rL)) <|
              .seq (quadLoadTupleCode F k aS partS k (by omega) rOut) <|
              .seq (quadCrossEdgeCode F k aR aS haR1 haS1 haR_k haS_k rTargetW) <|
              .seq (.op (.bin .add rAddr rDimS rOne)) <|
              .seq (.op (.bin .mul rAddr rI rAddr)) <|
              .seq (.op (.bin .add rAddr rAddr rL)) <|
              .seq (.op (.bin .add rAddr rVBase rAddr)) <|
              .seq (.op (.bin .add rAddr rAddr rAddr)) <|
              .seq (.op (.store rAddr rOut)) <|
              .op (.bin .add rL rL rOne))) <|
           .op (.bin .add rI rI rOne)) s t (dimS * C_in + 2 * aR + 28) ∧
        OuterInv t ∧ t.regs rI = s.regs rI + 1 := by
    intro s ⟨hi_le, hs_wr, hs_out, hs_keep⟩ hi_lt_reg
    set i := s.regs rI
    have hi_lt : i < dimR := by rwa [hs_keep rDimR hKeep_regs.2.2.1, hr_dR] at hi_lt_reg
    have hodd_agree : ∀ slot : ℕ, s.mem (oddStart + 2 * slot) = x.mem (oddStart + 2 * slot) :=
      fun slot ↦ hs_out _ (fun _ _ _ _ ↦ by omega)
    have hs_stat : QuadStaticTables Φ D P k oddStart s.mem :=
      hstat.of_mem_agree (fun slot _ ↦ hodd_agree slot)
    have hvR_lt : boxR * dimR + i < P ^ aR := by
      have : (boxR + 1) * dimR = boxR * dimR + dimR := by ring
      omega
    let a1s := s.set rVIdx (boxR * dimR); let a2s := a1s.set rVIdx (boxR * dimR + i)
    have ea1 : ExecWithin w (.op (.bin .mul rVIdx rBoxR rDimR)) s a1s 1 :=
      exec_bin_p .mul rVIdx rBoxR rDimR s (boxR * dimR)
        (by rw [BinOp.eval, hs_keep rBoxR hKeep_regs.1, hr_bR, hs_keep rDimR hKeep_regs.2.2.1,
              hr_dR])
        (hb _ (by have := hPa_le aR haR_k; omega))
    have ea2 : ExecWithin w (.op (.bin .add rVIdx rVIdx rI)) a1s a2s 1 :=
      exec_bin_p .add rVIdx rVIdx rI a1s (boxR * dimR + i)
        (by simp [a1s, rVIdx, rI, Fin.ext_iff, BinOp.eval, i])
        (hb _ (by have := hPa_le aR haR_k; omega))
    have ha2_k : ∀ reg : Fin R, Keep reg → a2s.regs reg = x.regs reg := fun reg hk ↦ by
      simp [a2s, a1s, Function.update_of_ne (hKeep_ne hk).2.2.2.2.1, hs_keep reg hk]
    have ha2_vidx : a2s.regs rVIdx = boxR * dimR + i := by simp [a2s]
    obtain ⟨a3s, ea3, ha3_m, ha3_valR, ha3_tR, ha3_f⟩ :=
      exec_quadLoadTupleCode (a := aR) (w := w) partR 0 (by omega) rValR (Or.inl rfl) Φ a2s hs_stat
        ((ha2_k (qR 4) (Or.inl qd)).trans hr_n)
        ((ha2_k (qR 6) (Or.inl qd)).trans hr_os)
        ((ha2_k (qR 11) (Or.inl qd)).trans hr_p)
        ((ha2_k (qR 20) (Or.inl qd)).trans hr_n1)
        ((ha2_k (qR 21) (Or.inl qd)).trans hr_n2)
        ((ha2_k (qR 22) (Or.inl qd)).trans hr_n3)
        ((ha2_k (qR 24) (Or.inl qd)).trans hr_1)
        (by rw [ha2_vidx, hparR]; exact hvR_lt)
        (by rw [ha2_vidx]; change Fits w (s.mem _); rw [hodd_agree]
            exact hstatic_fits _ (hcodeSlot_lt partR _ (by rw [hparR]; exact hvR_lt)))
        (hb _ (by dsimp only [sl]; omega))
    rw [ha2_vidx] at ha3_valR ha3_tR
    have ha3_valR_eq : a3s.regs rValR = vR (boxR * dimR + i) := by
      rw [ha3_valR]; exact hodd_agree _
    have ha3_tR_eq : ∀ u : Fin aR,
        a3s.regs ⟨43 + u.val, lt_quadBankSize (by omega)⟩ =
          decodeBaseVec P aR (cR (boxR * dimR + i)) u := fun u ↦ by
      have h := ha3_tR u
      simpa only [Nat.add_zero, a2s, a1s, Data.set_mem, hodd_agree] using h
    let a4s := a3s.set rL 0
    have ea4 : ExecWithin (B := .standard) w (.op (.const rL 0)) a3s a4s 1 :=
      ExecWithin.const (fits_zero w)
    have ha4_keep : ∀ reg : Fin R, Keep reg → a4s.regs reg = x.regs reg := fun reg hk ↦ by
      have hnk := hKeep_ne hk
      simp only [a4s, Data.set_regs, Function.update_of_ne hnk.2.1]
      refine (ha3_f reg hnk.2.2.1 ?_ ?_).trans (ha2_k reg hk)
      · rcases hk with h1 | h2 | h3
        · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
        · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at h2 hm; omega
        · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
      · intro u
        rcases hk with h1 | h2 | h3
        · omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
        · have := u.isLt; omega
    have ha4_i : a4s.regs rI = i := by
      simp only [a4s, Data.set_regs, Function.update_of_ne (finR_ne : rI ≠ rL)]
      rw [ha3_f rI (finR_ne) qd (fun u ↦ by simp [rI]; omega)]
      simp [a2s, a1s, rI, rVIdx, Fin.ext_iff, i]
    have ha4_valR : a4s.regs rValR = vR (boxR * dimR + i) := by
      simp [a4s, Function.update_of_ne (finR_ne : rValR ≠ rL), ha3_valR_eq]
    have ha4_tR : ∀ u : Fin aR,
        a4s.regs ⟨43 + u.val, lt_quadBankSize (by omega)⟩ =
          decodeBaseVec P aR (cR (boxR * dimR + i)) u := fun u ↦ by
      simp only [a4s, Data.set_regs,
        Function.update_of_ne (finR_ne (by simp [rL]; omega) :
          (⟨43 + u.val, lt_quadBankSize (by omega)⟩ : Fin R) ≠ rL), ha3_tR_eq u]
    -- Inner loop over `l = 0 .. dimS - 1`:
    let InnerInv (q : Data R) : Prop :=
      let l := q.regs rL
      l ≤ dimS ∧
      q.regs rI = i ∧
      q.regs rValR = vR (boxR * dimR + i) ∧
      (∀ u : Fin aR,
        q.regs ⟨43 + u.val, lt_quadBankSize (by omega)⟩ =
          decodeBaseVec P aR (cR (boxR * dimR + i)) u) ∧
      (∀ l' < l,
        q.mem (2 * (vBase + i * (dimS + 1) + l')) =
          quadCrossEdgeInd Φ P aR aS haR1 haS1 cR vR cS vS wTgt (boxR * dimR + i)
            (boxS * dimS + l')) ∧
      (∀ addr : ℕ, (∀ l' < l, addr ≠ 2 * (vBase + i * (dimS + 1) + l')) →
        q.mem addr = s.mem addr) ∧
      ∀ reg : Fin R, Keep reg → q.regs reg = x.regs reg
    have hInner0 : InnerInv a4s :=
      ⟨by simp [a4s], ha4_i, ha4_valR, ha4_tR, fun _ hl ↦ by simp [a4s] at hl,
        fun _ _ ↦ by simp [a4s, ha3_m, a2s, a1s], ha4_keep⟩
    have hInner_step : ∀ q : Data R, InnerInv q → q.regs rL < q.regs rDimS →
        ∃ q' : Data R,
          ExecWithin w
            (.seq (.op (.bin .mul rVIdx rBoxS rDimS)) <|
             .seq (.op (.bin .add rVIdx rVIdx rL)) <|
             .seq (quadLoadTupleCode F k aS partS k (by omega) rOut) <|
             .seq (quadCrossEdgeCode F k aR aS haR1 haS1 haR_k haS_k rTargetW) <|
             .seq (.op (.bin .add rAddr rDimS rOne)) <|
             .seq (.op (.bin .mul rAddr rI rAddr)) <|
             .seq (.op (.bin .add rAddr rAddr rL)) <|
             .seq (.op (.bin .add rAddr rVBase rAddr)) <|
             .seq (.op (.bin .add rAddr rAddr rAddr)) <|
             .seq (.op (.store rAddr rOut)) <|
             .op (.bin .add rL rL rOne)) q q' (C_in - 2) ∧
          InnerInv q' ∧ q'.regs rL = q.regs rL + 1 := by
      intro q ⟨hl_le, hq_i, hq_vR, hq_tR, hq_wr, hq_out, hq_keep⟩ hl_lt_reg
      set l := q.regs rL
      have hl_lt : l < dimS := by rwa [hq_keep rDimS hKeep_regs.2.2.2.1, hr_dS] at hl_lt_reg
      have hq_odd : ∀ slot : ℕ, q.mem (oddStart + 2 * slot) = x.mem (oddStart + 2 * slot) :=
        fun slot ↦ (hq_out _ (fun _ _ ↦ by omega)).trans (hodd_agree slot)
      have hq_stat : QuadStaticTables Φ D P k oddStart q.mem :=
        hstat.of_mem_agree (fun slot _ ↦ hq_odd slot)
      have hvS_lt : boxS * dimS + l < P ^ aS := by
        have : (boxS + 1) * dimS = boxS * dimS + dimS := by ring
        omega
      let b1 := q.set rVIdx (boxS * dimS); let b2 := b1.set rVIdx (boxS * dimS + l)
      have eb1 : ExecWithin w (.op (.bin .mul rVIdx rBoxS rDimS)) q b1 1 :=
        exec_bin_p .mul rVIdx rBoxS rDimS q (boxS * dimS)
          (by rw [BinOp.eval, hq_keep rBoxS hKeep_regs.2.1, hr_bS,
                hq_keep rDimS hKeep_regs.2.2.2.1, hr_dS])
          (hb _ (by have := hPa_le aS haS_k; omega))
      have eb2 : ExecWithin w (.op (.bin .add rVIdx rVIdx rL)) b1 b2 1 :=
        exec_bin_p .add rVIdx rVIdx rL b1 (boxS * dimS + l)
          (by simp [b1, rVIdx, rL, Fin.ext_iff, BinOp.eval, l])
          (hb _ (by have := hPa_le aS haS_k; omega))
      have hb2_k : ∀ reg : Fin R, Keep reg → b2.regs reg = x.regs reg := fun reg hk ↦ by
        simp [b2, b1, Function.update_of_ne (hKeep_ne hk).2.2.2.2.1, hq_keep reg hk]
      have hb2_vidx : b2.regs rVIdx = boxS * dimS + l := by simp [b2]
      obtain ⟨b3, eb3, hb3_m, hb3_valS, hb3_tS, hb3_f⟩ :=
        exec_quadLoadTupleCode (a := aS) (w := w) partS k (by omega) rOut (Or.inr rfl) Φ b2 hq_stat
          ((hb2_k (qR 4) (Or.inl qd)).trans hr_n)
          ((hb2_k (qR 6) (Or.inl qd)).trans hr_os)
          ((hb2_k (qR 11) (Or.inl qd)).trans hr_p)
          ((hb2_k (qR 20) (Or.inl qd)).trans hr_n1)
          ((hb2_k (qR 21) (Or.inl qd)).trans hr_n2)
          ((hb2_k (qR 22) (Or.inl qd)).trans hr_n3)
          ((hb2_k (qR 24) (Or.inl qd)).trans hr_1)
          (by rw [hb2_vidx, hparS]; exact hvS_lt)
          (by rw [hb2_vidx]; change Fits w (q.mem _); rw [hq_odd]
              exact hstatic_fits _ (hcodeSlot_lt partS _ (by rw [hparS]; exact hvS_lt)))
          (hb _ (by dsimp only [sl]; omega))
      rw [hb2_vidx] at hb3_valS hb3_tS
      have hb3_k : ∀ reg : Fin R, Keep reg → b3.regs reg = x.regs reg := fun reg hk ↦ by
        have hnk := hKeep_ne hk
        refine (hb3_f reg hnk.2.2.2.1 ?_ ?_).trans (hb2_k reg hk)
        · rcases hk with h1 | h2 | h3
          · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
          · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at h2 hm; omega
          · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
        · intro u
          rcases hk with h1 | h2 | h3
          · omega
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
          · have := u.isLt; omega
      have hb3_valR : b3.regs rValR = vR (boxR * dimR + i) := by
        rw [hb3_f rValR (finR_ne) qd (fun u ↦ by simp [rValR]; omega)]
        simp [b2, b1, rValR, rVIdx, Fin.ext_iff, hq_vR]
      have hb3_valS_eq : b3.regs rOut = vS (boxS * dimS + l) := by
        rw [hb3_valS]; exact hq_odd _
      have hb3_tR : ∀ u : Fin aR,
          b3.regs ⟨43 + u.val, lt_quadBankSize (by omega)⟩ =
            decodeBaseVec P aR (cR (boxR * dimR + i)) u := fun u ↦ by
        rw [hb3_f _ (finR_ne (by simp [rOut]; omega))
          (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
          (fun j ↦ by dsimp only; have := u.isLt; omega)]
        simp only [b2, b1, Data.set_regs,
          Function.update_of_ne (finR_ne (by simp [rVIdx]; omega) :
            (⟨43 + u.val, lt_quadBankSize (by omega)⟩ : Fin R) ≠ rVIdx), hq_tR u]
      have hb3_tS_eq : ∀ j : Fin aS,
          b3.regs ⟨43 + k + j.val, lt_quadBankSize (by omega)⟩ =
            decodeBaseVec P aS (cS (boxS * dimS + l)) j := fun j ↦ by
        rw [hb3_tS j]; simp only [b2, b1, Data.set_mem, hq_odd]; rfl
      have hvalR_bd : b3.regs rValR = 1 →
          ∀ u : Fin aR, b3.regs ⟨43 + u.val, lt_quadBankSize (by omega)⟩ <
            Φ.n := fun hv1 u ↦ by
        rw [hb3_valR] at hv1; rw [hb3_tR u]
        exact (hsortR.sound_valid _ hvR_lt hv1).1 u
      have hvalS_bd : b3.regs rOut = 1 →
          ∀ j : Fin aS, b3.regs ⟨43 + k + j.val, lt_quadBankSize (by omega)⟩ <
            Φ.n := fun hv1 j ↦ by
        rw [hb3_valS_eq] at hv1; rw [hb3_tS_eq j]
        exact (hsortS.sound_valid _ hvS_lt hv1).1 j
      obtain ⟨b4, eb4, hb4_m, hb4_out, hb4_f⟩ :=
        exec_quadCrossEdgeCode (w := w) har haR1 haS1 haR_k haS_k rTargetW htw_lt Φ oddStart b3
          ((hb3_k (qR 4) (Or.inl qd)).trans hr_n)
          ((hb3_k (qR 6) (Or.inl qd)).trans hr_os)
          ((hb3_k (qR 24) (Or.inl qd)).trans hr_1)
          (fun addr ha ↦ by rw [hb3_m]; exact hq_stat.posCell_eq addr ha)
          (fun addr ha ↦ by rw [hb3_m]; exact hq_stat.negCell_eq addr ha)
          hvalR_bd hvalS_bd (hb _ (by omega))
      have hb4_out_eq : b4.regs rOut =
          quadCrossEdgeInd Φ P aR aS haR1 haS1 cR vR cS vS wTgt (boxR * dimR + i)
            (boxS * dimS + l) := by
        rw [hb4_out]
        have hvalidR : vR (boxR * dimR + i) = 1 →
            ∀ u : Fin aR, decodeBaseVec P aR (cR (boxR * dimR + i)) u < Φ.n :=
          fun hv1 ↦ (hsortR.sound_valid _ hvR_lt hv1).1
        have hvalidS : vS (boxS * dimS + l) = 1 →
            ∀ j : Fin aS, decodeBaseVec P aS (cS (boxS * dimS + l)) j < Φ.n :=
          fun hv1 ↦ (hsortS.sound_valid _ hvS_lt hv1).1
        rw [← quadCrossEdgeInd_eq_decide Φ P aR aS haR1 haS1 cR vR cS vS wTgt _ _ hvalidR hvalidS]
        have heq_p :
            (∃ (hvR : b3.regs rValR = 1) (hvS : b3.regs rOut = 1),
              let tr (u : Fin aR) : Fin Φ.n :=
                ⟨b3.regs ⟨43 + u.val, lt_quadBankSize (by omega)⟩,
                  hvalR_bd hvR u⟩
              let ts (j : Fin aS) : Fin Φ.n :=
                ⟨b3.regs ⟨43 + k + j.val, lt_quadBankSize (by omega)⟩,
                  hvalS_bd hvS j⟩
              tr ⟨aR - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧
              quadCrossWeight Φ tr ts = b3.regs rTargetW) ↔
            (∃ (hvR : vR (boxR * dimR + i) = 1) (hvS : vS (boxS * dimS + l) = 1),
              let tr (u : Fin aR) : Fin Φ.n :=
                ⟨decodeBaseVec P aR (cR (boxR * dimR + i)) u, hvalidR hvR u⟩
              let ts (j : Fin aS) : Fin Φ.n :=
                ⟨decodeBaseVec P aS (cS (boxS * dimS + l)) j, hvalidS hvS j⟩
              tr ⟨aR - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧
              quadCrossWeight Φ tr ts = wTgt) := by
          have htw_eq : b3.regs rTargetW = wTgt := (hb3_k rTargetW hKeep_regs.2.2.2.2.1).trans hr_tw
          constructor
          · rintro ⟨hvR, hvS, hlt, hcw⟩
            refine ⟨hb3_valR ▸ hvR, hb3_valS_eq ▸ hvS, ?_, ?_⟩
            · have hR := hb3_tR ⟨aR - 1, by omega⟩
              have hS := hb3_tS_eq ⟨0, by omega⟩
              exact Fin.lt_def.mpr (lt_of_eq_of_lt hR.symm (lt_of_lt_of_eq (Fin.lt_def.mp hlt) hS))
            · rw [← htw_eq, ← hcw]
              exact congrArg₂ (quadCrossWeight Φ)
                (funext fun u ↦ Fin.ext (hb3_tR u).symm)
                (funext fun u ↦ Fin.ext (hb3_tS_eq u).symm)
          · rintro ⟨hvR, hvS, hlt, hcw⟩
            refine ⟨hb3_valR.symm ▸ hvR, hb3_valS_eq.symm ▸ hvS, ?_, ?_⟩
            · have hR := hb3_tR ⟨aR - 1, by omega⟩
              have hS := hb3_tS_eq ⟨0, by omega⟩
              exact Fin.lt_def.mpr (lt_of_eq_of_lt hR (lt_of_lt_of_eq (Fin.lt_def.mp hlt) hS.symm))
            · rw [htw_eq, ← hcw]
              exact congrArg₂ (quadCrossWeight Φ)
                (funext fun u ↦ Fin.ext (hb3_tR u))
                (funext fun u ↦ Fin.ext (hb3_tS_eq u))
        have hdec_iff : ∀ {A B : Prop}, (A ↔ B) →
            (if (Classical.propDecidable A).decide then (1 : ℕ) else 0) =
              (if (Classical.propDecidable B).decide then 1 else 0) := fun {A B} h ↦ by
          by_cases hA : A
          · simp [hA, h.mp hA]
          · simp [hA, mt h.mpr hA]
        exact hdec_iff heq_p
      have hb4_k : ∀ reg : Fin R, Keep reg → b4.regs reg = x.regs reg := fun reg hk ↦ by
        refine (hb4_f reg ?_).trans (hb3_k reg hk)
        rcases hk with h1 | h2 | h3
        · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
        · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at h2 hm; omega
        · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
      have hb4_i : b4.regs rI = i := by
        rw [hb4_f rI qd, hb3_f rI (finR_ne) qd (fun j ↦ by simp [rI]; omega)]
        simp [b2, b1, rI, rVIdx, Fin.ext_iff, hq_i]
      have hb4_l : b4.regs rL = l := by
        rw [hb4_f rL qd, hb3_f rL (finR_ne) qd (fun j ↦ by simp [rL]; omega)]
        simp [b2, b1, rL, rVIdx, Fin.ext_iff, l]
      have hpos_lt : i * (dimS + 1) + l < (dimR + 1) * (dimS + 1) := by
        clear * - hi_lt hl_lt; nlinarith
      let c1s := b4.set rAddr (dimS + 1)
      let c2s := c1s.set rAddr (i * (dimS + 1))
      let c3s := c2s.set rAddr (i * (dimS + 1) + l)
      let c4s := c3s.set rAddr (vBase + (i * (dimS + 1) + l))
      let c5s := c4s.set rAddr (2 * (vBase + (i * (dimS + 1) + l)))
      let c6s := c5s.write (2 * (vBase + i * (dimS + 1) + l)) (b4.regs rOut)
      let q' := c6s.set rL (l + 1)
      have ec1 : ExecWithin w (.op (.bin .add rAddr rDimS rOne)) b4 c1s 1 :=
        exec_bin_p .add rAddr rDimS rOne b4 (dimS + 1)
          (by rw [BinOp.eval, hb4_k rDimS hKeep_regs.2.2.2.1, hr_dS,
                hb4_k rOne (Or.inl qd), hr_1])
          (hb _ (by have : dimS + 1 ≤ (dimR + 1) * (dimS + 1) :=
                      Nat.le_mul_of_pos_left _ (by omega)
                    omega))
      have ec2 : ExecWithin w (.op (.bin .mul rAddr rI rAddr)) c1s c2s 1 :=
        exec_bin_p .mul rAddr rI rAddr c1s (i * (dimS + 1))
          (by simp [c1s, rI, rAddr, Fin.ext_iff, hb4_i, BinOp.eval])
          (hb _ (by omega))
      have ec3 : ExecWithin w (.op (.bin .add rAddr rAddr rL)) c2s c3s 1 :=
        exec_bin_p .add rAddr rAddr rL c2s (i * (dimS + 1) + l)
          (by simp [c2s, c1s, rL, rAddr, Fin.ext_iff, hb4_l, BinOp.eval])
          (hb _ (by omega))
      have ec4 : ExecWithin w (.op (.bin .add rAddr rVBase rAddr)) c3s c4s 1 :=
        exec_bin_p .add rAddr rVBase rAddr c3s (vBase + (i * (dimS + 1) + l))
          (by rw [BinOp.eval]
              simp only [c3s, c2s, c1s, Data.set_regs, Function.update_self,
                Function.update_of_ne (finR_ne (by simp [rVBase, rAddr]; omega) :
                  rVBase ≠ rAddr)]
              rw [hb4_k rVBase hKeep_regs.2.2.2.2.2, hr_vb])
          (hb _ (by omega))
      have ec5 : ExecWithin w (.op (.bin .add rAddr rAddr rAddr)) c4s c5s 1 :=
        exec_bin_p .add rAddr rAddr rAddr c4s (2 * (vBase + (i * (dimS + 1) + l)))
          (by simp [c4s, BinOp.eval]; omega)
          (hb _ (by omega))
      have ec6 : ExecWithin (B := .standard) w (.op (.store rAddr rOut)) c5s c6s 1 := by
        have ha : c5s.regs rAddr = 2 * (vBase + i * (dimS + 1) + l) := by simp [c5s]; ring
        have hv : c5s.regs rOut = b4.regs rOut := by
          simp [c5s, c4s, c3s, c2s, c1s, rOut, rAddr, Fin.ext_iff]
        rw [show c6s = c5s.write (c5s.regs rAddr) (c5s.regs rOut) by rw [ha, hv]]
        exact ExecWithin.store
      have ec7 : ExecWithin w (.op (.bin .add rL rL rOne)) c6s q' 1 :=
        exec_bin_p .add rL rL rOne c6s (l + 1)
          (by simp [c6s, c5s, c4s, c3s, c2s, c1s, rL, rOne, rAddr, Fin.ext_iff, hb4_l,
                hb4_k rOne (Or.inl qd), hr_1, BinOp.eval])
          (hb _ (by have : l + 1 ≤ (dimR + 1) * (dimS + 1) := by
                      have h1 : dimS + 1 ≤ (dimR + 1) * (dimS + 1) :=
                        Nat.le_mul_of_pos_left _ (by omega)
                      omega
                    omega))
      have eIn := eb1.seq (eb2.seq (eb3.seq (eb4.seq (ec1.seq (ec2.seq (ec3.seq (ec4.seq
        (ec5.seq (ec6.seq ec7)))))))))
      have hq'_mem : q'.mem = Function.update q.mem (2 * (vBase + i * (dimS + 1) + l))
          (b4.regs rOut) := by
        simp [q', c6s, c5s, c4s, c3s, c2s, c1s, hb4_m, hb3_m, b2, b1]
      refine ⟨q', eIn.mono (by dsimp [C_in]; omega),
        ⟨by simp [q']; omega,
         by simp [q', c6s, c5s, c4s, c3s, c2s, c1s, rI, rL, rAddr, Fin.ext_iff, hb4_i],
         by simp [q', c6s, c5s, c4s, c3s, c2s, c1s, rValR, rL, rAddr, Fin.ext_iff,
              hb4_f rValR qd, hb3_valR],
         fun u ↦ by
           simp only [q', c6s, c5s, c4s, c3s, c2s, c1s, Data.set_regs, Data.write_regs,
             Function.update_of_ne (finR_ne (by simp [rL]; omega) :
               (⟨43 + u.val, lt_quadBankSize (by omega)⟩ : Fin R) ≠ rL),
             Function.update_of_ne (finR_ne (by simp [rAddr]; omega) :
               (⟨43 + u.val, lt_quadBankSize (by omega)⟩ : Fin R) ≠ rAddr)]
           rw [hb4_f _ (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                           omega), hb3_tR u],
         fun l' hl' ↦ ?_,
         fun addr hne ↦ ?_,
         fun reg hk ↦ by
           have hnk := hKeep_ne hk
           simp [q', c6s, c5s, c4s, c3s, c2s, c1s, Function.update_of_ne hnk.2.1,
             Function.update_of_ne hnk.2.2.2.2.2, hb4_k reg hk]⟩,
        by simp [q', l]⟩
      · simp only [q', Data.set_regs, Function.update_self] at hl'
        rw [hq'_mem]
        by_cases hll : l' = l
        · subst hll; simp [hb4_out_eq]
        · rw [Function.update_of_ne (by omega)]; exact hq_wr l' (by omega)
      · simp only [q', Data.set_regs, Function.update_self] at hne
        rw [hq'_mem, Function.update_of_ne (hne l (Nat.lt_succ_self l))]
        exact hq_out addr fun l' hl' ↦ hne l' (Nat.lt_succ_of_lt hl')
    obtain ⟨a5s, ea5, ha5_inv, ha5_ge⟩ :=
      alg_loop_count1 InnerInv (fun q hq ↦ (hq.2.2.2.2.2.2 rDimS hKeep_regs.2.2.2.1).trans hr_dS)
        hInner_step (by simp [a4s]) hInner0
    have ha5_l : a5s.regs rL = dimS :=
      le_antisymm ha5_inv.1 (by rwa [(ha5_inv.2.2.2.2.2.2 rDimS hKeep_regs.2.2.2.1).trans hr_dS] at
        ha5_ge)
    obtain ⟨_, ha5_i, _, _, ha5_wr, ha5_out, ha5_keep⟩ := ha5_inv
    rw [ha5_l] at ha5_wr ha5_out
    let t := a5s.set rI (i + 1)
    have ea6 : ExecWithin w (.op (.bin .add rI rI rOne)) a5s t 1 :=
      exec_bin_p .add rI rI rOne a5s (i + 1)
        (by rw [BinOp.eval, ha5_i, ha5_keep rOne (Or.inl qd), hr_1])
        (hb _ (by have : dimR + 1 ≤ (dimR + 1) * (dimS + 1) :=
                    Nat.le_mul_of_pos_right _ (by omega)
                  omega))
    have eOut := ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq ea6))))
    refine ⟨t, eOut.mono (by
        have hCin : 2 ≤ C_in := by dsimp only [C_in]; omega
        simp only [a4s, Data.set_regs, Function.update_self, Nat.sub_zero,
          Nat.sub_add_cancel hCin]
        clear * -; omega),
      ⟨by simp [t]; omega,
       fun i' hi' l hl ↦ ?_,
       fun addr hne ↦ ?_,
       fun reg hk ↦ by simp [t, Function.update_of_ne (hKeep_ne hk).1, ha5_keep reg hk]⟩,
      by simp [t, i]⟩
    · simp only [t, Data.set_regs, Function.update_self] at hi'
      simp only [t, Data.set_mem]
      by_cases hii : i' = i
      · subst hii; exact ha5_wr l hl
      · rw [ha5_out _ (fun l' hl' ↦ by
          have hlt : i' + 1 ≤ i := by omega
          clear * - hlt hl hl'; nlinarith)]
        exact hs_wr i' (by omega) l hl
    · simp only [t, Data.set_regs, Function.update_self] at hne
      simp only [t, Data.set_mem]
      rw [ha5_out addr fun l hl ↦ hne i (Nat.lt_succ_self i) l hl]
      exact hs_out addr fun i' hi' l hl ↦ hne i' (Nat.lt_succ_of_lt hi') l hl
  obtain ⟨u1, eu1, hu1_inv, hu1_ge⟩ :=
    alg_loop_count1 OuterInv (fun s hs ↦ (hs.2.2.2 rDimR hKeep_regs.2.2.1).trans hr_dR)
      hOuter_step (by simp [u0]) hOuter0
  have hu1_i : u1.regs rI = dimR :=
    le_antisymm hu1_inv.1 (by rwa [(hu1_inv.2.2.2 rDimR hKeep_regs.2.2.1).trans hr_dR] at hu1_ge)
  obtain ⟨_, hu1_wr, hu1_out, hu1_keep⟩ := hu1_inv
  rw [hu1_i] at hu1_wr hu1_out
  -- Write sentinel `1` at `2 * (vBase + dimR * (dimS + 1) + dimS)`:
  have hsent_le : dimR * (dimS + 1) + dimS < (dimR + 1) * (dimS + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  let f1 := u1.set rAddr (dimS + 1)
  let f2 := f1.set rAddr (dimR * (dimS + 1))
  let f3 := f2.set rAddr (dimR * (dimS + 1) + dimS)
  let f4 := f3.set rAddr (vBase + (dimR * (dimS + 1) + dimS))
  let f5 := f4.set rAddr (2 * (vBase + (dimR * (dimS + 1) + dimS)))
  let y := f5.write (2 * (vBase + dimR * (dimS + 1) + dimS)) 1
  have ef1 : ExecWithin w (.op (.bin .add rAddr rDimS rOne)) u1 f1 1 :=
    exec_bin_p .add rAddr rDimS rOne u1 (dimS + 1)
      (by rw [BinOp.eval, hu1_keep rDimS hKeep_regs.2.2.2.1, hr_dS,
            hu1_keep rOne (Or.inl qd), hr_1])
      (hb _ (by have : dimS + 1 ≤ (dimR + 1) * (dimS + 1) :=
                  Nat.le_mul_of_pos_left _ (by omega)
                omega))
  have ef2 : ExecWithin w (.op (.bin .mul rAddr rDimR rAddr)) f1 f2 1 :=
    exec_bin_p .mul rAddr rDimR rAddr f1 (dimR * (dimS + 1))
      (by rw [BinOp.eval]
          simp only [f1, Data.set_regs, Function.update_self,
            Function.update_of_ne (hKeep_ne hKeep_regs.2.2.1).2.2.2.2.2,
            hu1_keep rDimR hKeep_regs.2.2.1, hr_dR])
      (hb _ (by omega))
  have ef3 : ExecWithin w (.op (.bin .add rAddr rAddr rDimS)) f2 f3 1 :=
    exec_bin_p .add rAddr rAddr rDimS f2 (dimR * (dimS + 1) + dimS)
      (by rw [BinOp.eval]
          simp only [f2, f1, Data.set_regs, Function.update_self,
            Function.update_of_ne (hKeep_ne hKeep_regs.2.2.2.1).2.2.2.2.2,
            hu1_keep rDimS hKeep_regs.2.2.2.1, hr_dS])
      (hb _ (by omega))
  have ef4 : ExecWithin w (.op (.bin .add rAddr rVBase rAddr)) f3 f4 1 :=
    exec_bin_p .add rAddr rVBase rAddr f3 (vBase + (dimR * (dimS + 1) + dimS))
      (by rw [BinOp.eval]
          simp only [f3, f2, f1, Data.set_regs, Function.update_self,
            Function.update_of_ne (hKeep_ne hKeep_regs.2.2.2.2.2).2.2.2.2.2]
          rw [hu1_keep rVBase hKeep_regs.2.2.2.2.2, hr_vb])
      (hb _ (by omega))
  have ef5 : ExecWithin w (.op (.bin .add rAddr rAddr rAddr)) f4 f5 1 :=
    exec_bin_p .add rAddr rAddr rAddr f4 (2 * (vBase + (dimR * (dimS + 1) + dimS)))
      (by simp [f4, BinOp.eval]; omega)
      (hb _ (by omega))
  have ef6 : ExecWithin (B := .standard) w (.op (.store rAddr rOne)) f5 y 1 := by
    have ha : f5.regs rAddr = 2 * (vBase + dimR * (dimS + 1) + dimS) := by simp [f5]; ring
    have hv : f5.regs rOne = 1 := by
      simp [f5, f4, f3, f2, f1, rOne, rAddr, Fin.ext_iff, hu1_keep rOne (Or.inl qd), hr_1]
    rw [show y = f5.write (f5.regs rAddr) (f5.regs rOne) by rw [ha, hv]]
    exact ExecWithin.store
  have eAll := eu0.seq (eu1.seq (ef1.seq (ef2.seq (ef3.seq (ef4.seq (ef5.seq ef6))))))
  refine ⟨y, eAll.mono (by
      simp only [u0, Data.set_regs, Function.update_self, Nat.sub_zero]
      have h30 : dimS * C_in + 2 * aR + 28 + 2 = dimS * C_in + 2 * aR + 30 := by omega
      rw [h30]; clear * -; omega),
    fun i hi l hl ↦ by
      simp only [y, Data.write_mem, f5, f4, f3, f2, f1, Data.set_mem]
      rw [Function.update_of_ne (by clear * - hi hl; nlinarith)]
      exact hu1_wr i hi l hl,
    by simp [y],
    fun addr hne1 hne2 ↦ by
      simp only [y, Data.write_mem, f5, f4, f3, f2, f1, Data.set_mem,
        Function.update_of_ne hne2]
      exact hu1_out addr hne1,
    fun reg hk ↦ by
      simp [y, f5, f4, f3, f2, f1, Function.update_of_ne (hKeep_ne hk).2.2.2.2.2, hu1_keep reg hk]⟩

/-! ### 5. Complete `quadPrepCall0` Routine and Execution Certificate -/

/-- Complete `prepCall` routine on `quadBankSize F k` registers (`3 ≤ k`): decodes the current child
box `(I1, I2, I3)` and box dimensions `(p, q, r)` into `35..40` and writes the sentinel-padded
`encodeRectMatMul (quadChildMat ...)` to even memory `2 * a`, preserving all odd memory and
persistent registers `0..25`. -/
def quadPrepCall0 (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  let ha := quadA_pos_and_sum hk
  let rW12 : Fin R := (qR 13); let rW23 : Fin R := (qR 14)
  let rOne : Fin R := (qR 24); let rZero : Fin R := (qR 25)
  let rP1 : Fin R := (qR 26); let rQ1 : Fin R := (qR 27)
  let rR1 : Fin R := (qR 28); let rPQ : Fin R := (qR 29)
  let rQR : Fin R := (qR 30); let rTot : Fin R := (qR 31)
  let rAddr : Fin R := (qR 32)
  let rI1 : Fin R := (qR 35); let rI2 : Fin R := (qR 36)
  let rI3 : Fin R := (qR 37); let rDimP : Fin R := (qR 38)
  let rDimQ : Fin R := (qR 39); let rDimR : Fin R := (qR 40)
  let rVBase : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
  .seq (quadDecodeChildBoxCode F k) <|
  .seq (.op (.bin .add rP1 rDimP rOne)) <|
  .seq (.op (.bin .add rQ1 rDimQ rOne)) <|
  .seq (.op (.bin .add rR1 rDimR rOne)) <|
  .seq (.op (.bin .mul rPQ rP1 rQ1)) <|
  .seq (.op (.bin .mul rQR rQ1 rR1)) <|
  .seq (.op (.const rTot 3)) <|
  .seq (.op (.bin .add rTot rTot rPQ)) <|
  .seq (.op (.bin .add rTot rTot rQR)) <|
  .seq (.op (.store rZero rTot)) <|
  .seq (.op (.const rAddr 2)) <|
  .seq (.op (.store rAddr rP1)) <|
  .seq (.op (.const rAddr 4)) <|
  .seq (.op (.store rAddr rQ1)) <|
  .seq (.op (.const rAddr 6)) <|
  .seq (.op (.store rAddr rR1)) <|
  .seq (.op (.const rVBase 4)) <|
  .seq (quadFillMatCode F k a1 a2 ha.1 ha.2.1 (by omega) (by omega) 0 1
    rW12 rI1 rI2 rDimP rDimQ) <|
  .seq (.op (.bin .add rP1 rDimP rOne)) <|
  .seq (.op (.bin .add rQ1 rDimQ rOne)) <|
  .seq (.op (.bin .mul rPQ rP1 rQ1)) <|
  .seq (.op (.const rVBase 4)) <|
  .seq (.op (.bin .add rVBase rVBase rPQ)) <|
  quadFillMatCode F k a2 a3 ha.2.1 ha.2.2.1 (by omega) (by omega) 1 2
    rW23 rI2 rI3 rDimQ rDimR

private lemma quadPrepCall0_mem_eq {F : ConstraintFamily} {k P oddStart r_mm : ℕ}
    (hk : 3 ≤ k) (Φ : CSPInstance F) (sNext w12 w23 : ℕ) (child : Box3)
    (memX memH memA memY : ℕ → ℕ)
    (hodd : oddStart % 2 = 1)
    (heven_zero : ∀ u, 4 ≤ u → memH (2 * u) = 0)
    (hh_0 : memH 0 = 3 + (sNext ^ quadA1 k + 1) * (sNext ^ quadA2 k + 1) +
      (sNext ^ quadA2 k + 1) * (sNext ^ quadA3 k + 1))
    (hh_2 : memH 2 = sNext ^ quadA1 k + 1)
    (hh_4 : memH 4 = sNext ^ quadA2 k + 1)
    (hh_6 : memH 6 = sNext ^ quadA3 k + 1)
    (hh_odd : ∀ b : ℕ, memH (2 * b + 1) = memX (2 * b + 1))
    (hmA_odd : ∀ b : ℕ, memA (2 * b + 1) = memX (2 * b + 1))
    (hmA_in : ∀ i < sNext ^ quadA1 k, ∀ l < sNext ^ quadA2 k,
      let sl := mkQuadSlots Φ.n Φ.constraints.length P k
      let ha := quadA_pos_and_sum hk
      memA (2 * (4 + i * (sNext ^ quadA2 k + 1) + l)) =
        quadCrossEdgeInd Φ P (quadA1 k) (quadA2 k) ha.1 ha.2.1
          (fun v ↦ memH (oddStart + 2 * (quadPartCodeSlot sl 0 + v)))
          (fun v ↦ memH (oddStart + 2 * (quadPartValSlot sl 0 + v)))
          (fun v ↦ memH (oddStart + 2 * (quadPartCodeSlot sl 1 + v)))
          (fun v ↦ memH (oddStart + 2 * (quadPartValSlot sl 1 + v)))
          w12 (child.1 * sNext ^ quadA1 k + i) (child.2.1 * sNext ^ quadA2 k + l))
    (hmA_sent : memA (2 * (4 + sNext ^ quadA1 k * (sNext ^ quadA2 k + 1) + sNext ^ quadA2 k)) = 1)
    (hmA_out : ∀ addr : ℕ,
      (∀ i < sNext ^ quadA1 k, ∀ l < sNext ^ quadA2 k,
        addr ≠ 2 * (4 + i * (sNext ^ quadA2 k + 1) + l)) →
      addr ≠ 2 * (4 + sNext ^ quadA1 k * (sNext ^ quadA2 k + 1) + sNext ^ quadA2 k) →
      memA addr = memH addr)
    (hy_in : ∀ l < sNext ^ quadA2 k, ∀ j < sNext ^ quadA3 k,
      let sl := mkQuadSlots Φ.n Φ.constraints.length P k
      let ha := quadA_pos_and_sum hk
      memY (2 * (4 + (sNext ^ quadA1 k + 1) * (sNext ^ quadA2 k + 1) +
        l * (sNext ^ quadA3 k + 1) + j)) =
        quadCrossEdgeInd Φ P (quadA2 k) (quadA3 k) ha.2.1 ha.2.2.1
          (fun v ↦ memA (oddStart + 2 * (quadPartCodeSlot sl 1 + v)))
          (fun v ↦ memA (oddStart + 2 * (quadPartValSlot sl 1 + v)))
          (fun v ↦ memA (oddStart + 2 * (quadPartCodeSlot sl 2 + v)))
          (fun v ↦ memA (oddStart + 2 * (quadPartValSlot sl 2 + v)))
          w23 (child.2.1 * sNext ^ quadA2 k + l) (child.2.2 * sNext ^ quadA3 k + j))
    (hy_sent : memY (2 * (4 + (sNext ^ quadA1 k + 1) * (sNext ^ quadA2 k + 1) +
      sNext ^ quadA2 k * (sNext ^ quadA3 k + 1) + sNext ^ quadA3 k)) = 1)
    (hy_out : ∀ addr : ℕ,
      (∀ l < sNext ^ quadA2 k, ∀ j < sNext ^ quadA3 k,
        addr ≠ 2 * (4 + (sNext ^ quadA1 k + 1) * (sNext ^ quadA2 k + 1) +
          l * (sNext ^ quadA3 k + 1) + j)) →
      addr ≠ 2 * (4 + (sNext ^ quadA1 k + 1) * (sNext ^ quadA2 k + 1) +
        sNext ^ quadA2 k * (sNext ^ quadA3 k + 1) + sNext ^ quadA3 k) →
      memY addr = memA addr)
    (a : ℕ) :
    let M := quadChildMat Φ P k oddStart hk memX child sNext w12 w23
    memY (2 * a) = (Data.init (encodeRectMatMul M) : Data r_mm).mem a := by
  intro M
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  let p := sNext ^ a1; let q := sNext ^ a2; let r := sNext ^ a3
  obtain ⟨ha1, ha2, ha3, _⟩ := quadA_pos_and_sum hk
  change ∀ addr, (∀ i < p, ∀ l < q, addr ≠ 2 * (4 + i * (q + 1) + l)) →
    addr ≠ 2 * (4 + p * (q + 1) + q) → memA addr = memH addr at hmA_out
  change ∀ addr, (∀ l < q, ∀ j < r, addr ≠ 2 * (4 + (p + 1) * (q + 1) + l * (r + 1) + j)) →
    addr ≠ 2 * (4 + (p + 1) * (q + 1) + q * (r + 1) + r) → memY addr = memA addr at hy_out
  rw [init_mem_encodeRectMatMul]
  have hMp : M.p = p + 1 := rfl
  have hMq : M.q = q + 1 := rfl
  have hMr : M.r = r + 1 := rfl
  have hmA_even_geB : ∀ u, 4 + (p + 1) * (q + 1) ≤ u → memA (2 * u) = 0 := fun u hu ↦ by
    rw [hmA_out (2 * u) (fun i hi l hl ↦ by clear * - hu hi hl; nlinarith)
      (by clear * - hu; nlinarith)]
    exact heven_zero u (by omega)
  by_cases ha0 : a = 0
  · subst ha0
    simp only [↓reduceIte]
    rw [hy_out 0 (fun _ _ _ _ ↦ by omega) (by omega),
      hmA_out 0 (fun _ _ _ _ ↦ by omega) (by omega), hh_0, hMp, hMq, hMr]
  · simp only [ha0, ↓reduceIte]
    by_cases ha1' : a = 1
    · subst ha1'
      simp only [↓reduceIte]
      rw [hy_out 2 (fun _ _ _ _ ↦ by omega) (by omega),
        hmA_out 2 (fun _ _ _ _ ↦ by omega) (by omega), hh_2, hMp]
    · simp only [ha1', ↓reduceIte]
      by_cases ha2' : a = 2
      · subst ha2'
        simp only [↓reduceIte]
        rw [hy_out 4 (fun _ _ _ _ ↦ by omega) (by omega),
          hmA_out 4 (fun _ _ _ _ ↦ by omega) (by omega), hh_4, hMq]
      · simp only [ha2', ↓reduceIte]
        by_cases ha3' : a = 3
        · subst ha3'
          simp only [↓reduceIte]
          rw [hy_out 6 (fun _ _ _ _ ↦ by omega) (by omega),
            hmA_out 6 (fun _ _ _ _ ↦ by omega) (by omega), hh_6, hMr]
        · simp only [ha3', ↓reduceIte]
          by_cases hA : 4 ≤ a ∧ a < 4 + M.p * M.q
          · have hqpos : 0 < M.q := by rw [hMq]; omega
            rw [dite_eq_left hA, dite_eq_left hqpos]
            have ha_ltB : a < 4 + (p + 1) * (q + 1) := by simpa [hMp, hMq] using hA.2
            rw [hy_out (2 * a) (fun _ _ _ _ ↦ by omega) (by omega)]
            let ii := (a - 4) / (q + 1); let ll := (a - 4) % (q + 1)
            have hii_le : ii ≤ p := by
              have hlt : ii < p + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              omega
            have hll_le : ll ≤ q := by have hlt : ll < q + 1 := Nat.mod_lt _ (by omega); omega
            have ha_decomp : a = 4 + ii * (q + 1) + ll := by
              have hd := Nat.div_add_mod (a - 4) (q + 1)
              dsimp only [ii, ll] at hd ⊢; rw [Nat.mul_comm] at hd; omega
            have hMatA_def : ∀ h1 h2, M.matA ⟨(a - 4) / M.q, h1⟩ ⟨(a - 4) % M.q, h2⟩ =
                if ii < p ∧ ll < q then
                  quadCrossEdgeInd Φ P a1 a2 ha1 ha2
                    (fun v ↦ memX (oddStart + 2 * (sl.code1 + v)))
                    (fun v ↦ memX (oddStart + 2 * (sl.val1 + v)))
                    (fun v ↦ memX (oddStart + 2 * (sl.code2 + v)))
                    (fun v ↦ memX (oddStart + 2 * (sl.val2 + v)))
                    w12 (child.1 * p + ii) (child.2.1 * q + ll)
                else if ii = p ∧ ll = q then 1 else 0 := fun _ _ ↦ rfl
            rw [hMatA_def]
            by_cases hil : ii < p ∧ ll < q
            · rw [ite_eq_left hil, ha_decomp, hmA_in ii hil.1 ll hil.2]
              have hagree : ∀ s : ℕ, memH (oddStart + 2 * s) = memX (oddStart + 2 * s) :=
                fun s ↦ by
                  have := hh_odd ((oddStart + 2 * s) / 2)
                  rwa [show 2 * ((oddStart + 2 * s) / 2) + 1 = oddStart + 2 * s from by omega] at
                    this
              simp only [hagree]; rfl
            · rw [ite_eq_right hil]
              by_cases hsent : ii = p ∧ ll = q
              · rw [ite_eq_left hsent, ha_decomp, hsent.1, hsent.2, hmA_sent]
              · rw [ite_eq_right hsent, hmA_out (2 * a) (fun i' hi' l' hl' e ↦ ?_) (fun e ↦ ?_)]
                · exact heven_zero a (by omega)
                · have hEq : ii * (q + 1) + ll = i' * (q + 1) + l' := by omega
                  have hq1 : i' = ii := by
                    have h1 : (i' * (q + 1) + l') / (q + 1) = i' := by
                      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
                        add_zero]
                    have h2 : (ii * (q + 1) + ll) / (q + 1) = ii := by
                      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
                        add_zero]
                    rw [← h1, ← hEq, h2]
                  have hr1 : l' = ll := by rw [hq1] at hEq; omega
                  exact hil ⟨hq1 ▸ hi', hr1 ▸ hl'⟩
                · have hEq : ii * (q + 1) + ll = p * (q + 1) + q := by omega
                  have h1 : (p * (q + 1) + q) / (q + 1) = p := by
                    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
                      add_zero]
                  have h2 : (ii * (q + 1) + ll) / (q + 1) = ii := by
                    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
                      add_zero]
                  have hpi : ii = p := by rw [← h2, hEq, h1]
                  exact hsent ⟨hpi, by rw [hpi] at hEq; omega⟩
          · rw [dite_eq_right hA]
            by_cases hB : 4 + M.p * M.q ≤ a ∧ a < 4 + M.p * M.q + M.q * M.r
            · have hrpos : 0 < M.r := by rw [hMr]; omega
              rw [dite_eq_left hB, dite_eq_left hrpos]
              have hB' : 4 + (p + 1) * (q + 1) ≤ a ∧
                a < 4 + (p + 1) * (q + 1) + (q + 1) * (r + 1) :=
                by simpa [hMp, hMq, hMr] using hB
              let ll := (a - (4 + (p + 1) * (q + 1))) / (r + 1)
              let jj := (a - (4 + (p + 1) * (q + 1))) % (r + 1)
              have hll_le : ll ≤ q := by
                have hlt : ll < q + 1 :=
                  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (r + 1) (q + 1)]; omega)
                omega
              have hjj_le : jj ≤ r := by have hlt : jj < r + 1 := Nat.mod_lt _ (by omega); omega
              have ha_decomp : a = 4 + (p + 1) * (q + 1) + ll * (r + 1) + jj := by
                have hd := Nat.div_add_mod (a - (4 + (p + 1) * (q + 1))) (r + 1)
                dsimp only [ll, jj] at hd ⊢; rw [Nat.mul_comm] at hd; omega
              have hMatB_def : ∀ h1 h2, M.matB ⟨(a - (4 + M.p * M.q)) / M.r, h1⟩
                  ⟨(a - (4 + M.p * M.q)) % M.r, h2⟩ =
                  if ll < q ∧ jj < r then
                    quadCrossEdgeInd Φ P a2 a3 ha2 ha3
                      (fun v ↦ memX (oddStart + 2 * (sl.code2 + v)))
                      (fun v ↦ memX (oddStart + 2 * (sl.val2 + v)))
                      (fun v ↦ memX (oddStart + 2 * (sl.code3 + v)))
                      (fun v ↦ memX (oddStart + 2 * (sl.val3 + v)))
                      w23 (child.2.1 * q + ll) (child.2.2 * r + jj)
                  else if ll = q ∧ jj = r then 1 else 0 := fun _ _ ↦ rfl
              rw [hMatB_def]
              by_cases hlj : ll < q ∧ jj < r
              · rw [ite_eq_left hlj, ha_decomp, hy_in ll hlj.1 jj hlj.2]
                have hagree : ∀ s : ℕ, memA (oddStart + 2 * s) = memX (oddStart + 2 * s) :=
                  fun s ↦ by
                    have := hmA_odd ((oddStart + 2 * s) / 2)
                    rwa [show 2 * ((oddStart + 2 * s) / 2) + 1 = oddStart + 2 * s from by omega] at
                      this
                simp only [hagree]; rfl
              · rw [ite_eq_right hlj]
                by_cases hsent : ll = q ∧ jj = r
                · rw [ite_eq_left hsent, ha_decomp, hsent.1, hsent.2, hy_sent]
                · rw [ite_eq_right hsent, hy_out (2 * a) (fun l' hl' j' hj' e ↦ ?_) (fun e ↦ ?_)]
                  · exact hmA_even_geB a hB'.1
                  · have hEq : ll * (r + 1) + jj = l' * (r + 1) + j' := by omega
                    have h1 : (l' * (r + 1) + j') / (r + 1) = l' := by
                      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
                        add_zero]
                    have h2 : (ll * (r + 1) + jj) / (r + 1) = ll := by
                      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
                        add_zero]
                    have hql : l' = ll := by rw [← h1, ← hEq, h2]
                    have hrj : j' = jj := by rw [hql] at hEq; omega
                    exact hlj ⟨hql ▸ hl', hrj ▸ hj'⟩
                  · have hEq : ll * (r + 1) + jj = q * (r + 1) + r := by omega
                    have h1 : (q * (r + 1) + r) / (r + 1) = q := by
                      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
                        add_zero]
                    have h2 : (ll * (r + 1) + jj) / (r + 1) = ll := by
                      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
                        add_zero]
                    have hql : ll = q := by rw [← h2, hEq, h1]
                    exact hsent ⟨hql, by rw [hql] at hEq; omega⟩
            · rw [dite_eq_right hB]
              have ha_hi : 4 + (p + 1) * (q + 1) + (q + 1) * (r + 1) ≤ a := by
                simp only [hMp, hMq, hMr] at hA hB; omega
              rw [hy_out (2 * a) (fun l' hl' j' hj' ↦ by clear * - ha_hi hl' hj'; nlinarith)
                (by clear * - ha_hi; nlinarith)]
              exact hmA_even_geB a (by omega)

/-- Execution certificate for `quadPrepCall0`: given clean even memory and populated
`QuadStaticTables`, populates even memory `2 * a` with `Data.init (encodeRectMatMul M)` for the
sentinel-padded child matrix `M = quadChildMat ...`, preserves all odd memory and registers `0..25`,
and leaves `(child.1, child.2.1, child.2.2, sNext^{a1}, sNext^{a2}, sNext^{a3})` in registers
`35..40`. -/
theorem exec_quadPrepCall0 {F : ConstraintFamily} {k w D P oddStart r_mm : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2)
    (Φ : CSPInstance F) (x : Data (quadBankSize F k))
    (hstat : QuadStaticTables Φ D P k oddStart x.mem)
    (hstatic_fits : ∀ s < (mkQuadSlots Φ.n Φ.constraints.length P k).prev1,
      Fits w (x.mem (oddStart + 2 * s)))
    (heven_zero : ∀ a : ℕ, x.mem (2 * a) = 0)
    (sNext bIdx cIdx w12 w23 : ℕ) (parent : Box3)
    (hsNext : 1 ≤ sNext) (hsNext_le : 2 * sNext ≤ P)
    (hbIdx_lt : bIdx < P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
      P ^ quadA1 k * P ^ quadA2 k)
    (hcIdx_lt : cIdx < 2 ^ k)
    (hp_bd : (parent.1 + 1) * (2 * sNext) ^ quadA1 k ≤ P ^ quadA1 k ∧
      (parent.2.1 + 1) * (2 * sNext) ^ quadA2 k ≤ P ^ quadA2 k ∧
      (parent.2.2 + 1) * (2 * sNext) ^ quadA3 k ≤ P ^ quadA3 k)
    (hr_n : x.regs (qR 4) = Φ.n) (hr_os : x.regs (qR 6) = oddStart)
    (hr_p : x.regs (qR 11) = P) (hr_sn : x.regs (qR 12) = sNext)
    (hr_w12 : x.regs (qR 13) = w12) (hr_w23 : x.regs (qR 14) = w23)
    (hr_bi : x.regs (qR 17) = bIdx) (hr_ci : x.regs (qR 18) = cIdx)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hprev1 : x.mem (oddStart + 2 * ((mkQuadSlots Φ.n Φ.constraints.length P k).prev1 + bIdx)) =
      parent.1)
    (hprev2 : x.mem (oddStart + 2 * ((mkQuadSlots Φ.n Φ.constraints.length P k).prev2 + bIdx)) =
      parent.2.1)
    (hprev3 : x.mem (oddStart + 2 * ((mkQuadSlots Φ.n Φ.constraints.length P k).prev3 + bIdx)) =
      parent.2.2)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      4 * (Φ.n + 1) ^ 2 + 32 * k * k * F.length + 16 * k * k * Φ.constraints.length +
      10 * P ^ k + 2 ^ k + 100)) :
    let R := quadBankSize F k
    let child := quadChildBoxOf k parent cIdx
    let p := sNext ^ quadA1 k; let q := sNext ^ quadA2 k; let r := sNext ^ quadA3 k
    let M := quadChildMat Φ P k oddStart hk x.mem child sNext w12 w23
    ∃ y : Data R,
      ExecWithin w (quadPrepCall0 F k hk) x y
        ((12 * k * k + 2 * k + 90) * ((p + 1) * (q + 1) + (q + 1) * (r + 1)) + 2 * k + 120) ∧
      (∀ a : ℕ, y.mem (2 * a) = (Data.init (encodeRectMatMul M) : Data r_mm).mem a) ∧
      (∀ b : ℕ, y.mem (2 * b + 1) = x.mem (2 * b + 1)) ∧
      y.regs (qR 35) = child.1 ∧ y.regs (qR 36) = child.2.1 ∧
      y.regs (qR 37) = child.2.2 ∧
      y.regs (qR 38) = p ∧ y.regs (qR 39) = q ∧ y.regs (qR 40) = r ∧
      (child.1 + 1) * p ≤ P ^ quadA1 k ∧ (child.2.1 + 1) * q ≤ P ^ quadA2 k ∧
      (child.2.2 + 1) * r ≤ P ^ quadA3 k ∧
      ∀ reg : Fin R, reg.val < 26 → y.regs reg = x.regs reg := by
  intro R child p q r M
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  obtain ⟨ha1, ha2, ha3, hasum⟩ := quadA_pos_and_sum hk
  have hodd : oddStart % 2 = 1 := hstat.oddStart_odd
  have hP_pos : 0 < P := by rw [hstat.dyadic_bounds.2.1]; exact Nat.two_pow_pos D
  have hsn_le_P : sNext ≤ P := by omega
  have hPa_le : ∀ e ≤ k, P ^ e ≤ P ^ k := fun e he ↦ Nat.pow_le_pow_right hP_pos he
  have hsn_succ_le : ∀ a, 1 ≤ a → sNext ^ a + 1 ≤ P ^ a := fun a ha ↦ by
    have h1 : 1 ≤ sNext ^ a := Nat.one_le_pow _ _ hsNext
    have h2 : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
    calc sNext ^ a + 1 ≤ 2 * sNext ^ a := by omega
      _ ≤ 2 ^ a * sNext ^ a := Nat.mul_le_mul_right _ h2
      _ = (2 * sNext) ^ a := (Nat.mul_pow 2 sNext a).symm
      _ ≤ P ^ a := Nat.pow_le_pow_left hsNext_le a
  have hPQ_le : (p + 1) * (q + 1) ≤ P ^ k :=
    calc (p + 1) * (q + 1)
        ≤ P ^ a1 * P ^ a2 := Nat.mul_le_mul (hsn_succ_le a1 ha1) (hsn_succ_le a2 ha2)
      _ = P ^ (a1 + a2) := (Nat.pow_add P a1 a2).symm
      _ ≤ P ^ k := hPa_le (a1 + a2) (by omega)
  have hQR_le : (q + 1) * (r + 1) ≤ P ^ k :=
    calc (q + 1) * (r + 1)
        ≤ P ^ a2 * P ^ a3 := Nat.mul_le_mul (hsn_succ_le a2 ha2) (hsn_succ_le a3 ha3)
      _ = P ^ (a2 + a3) := (Nat.pow_add P a2 a3).symm
      _ ≤ P ^ k := hPa_le (a2 + a3) (by omega)
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + 4 * (Φ.n + 1) ^ 2 + 32 * k * k * F.length +
      16 * k * k * Φ.constraints.length + 10 * P ^ k + 2 ^ k + 100, Fits w u :=
    fun _ hu ↦ hfit.of_le hu
  let rW12 : Fin R := (qR 13); let rW23 : Fin R := (qR 14)
  let rOne : Fin R := (qR 24); let rZero : Fin R := (qR 25)
  let rP1 : Fin R := (qR 26); let rQ1 : Fin R := (qR 27)
  let rR1 : Fin R := (qR 28); let rPQ : Fin R := (qR 29)
  let rQR : Fin R := (qR 30); let rTot : Fin R := (qR 31)
  let rAddr : Fin R := (qR 32)
  let rI1 : Fin R := (qR 35); let rI2 : Fin R := (qR 36)
  let rI3 : Fin R := (qR 37); let rDimP : Fin R := (qR 38)
  let rDimQ : Fin R := (qR 39); let rDimR : Fin R := (qR 40)
  let rVBase : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
  obtain ⟨d0, ed0, hd0_m, hd0_i1, hd0_i2, hd0_i3, hd0_p, hd0_q, hd0_r, hcb1, hcb2, hcb3, hd0_f⟩ :=
    exec_quadDecodeChildBoxCode (w := w) hk Φ x sNext bIdx cIdx parent hstat.dyadic_bounds.2.1
      hsNext hsNext_le hbIdx_lt hcIdx_lt hp_bd hr_n hr_os hr_sn hr_bi hr_ci hr_n1 hr_n2 hr_n3
      hr_dc hr_1 hprev1 hprev2 hprev3 (hb _ (by dsimp only [sl]; omega))
  -- Header writes `[len, p+1, q+1, r+1]` at even addresses `0, 2, 4, 6`:
  have hp1_le : p + 1 ≤ (p + 1) * (q + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hq1_le : q + 1 ≤ (p + 1) * (q + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hr1_le : r + 1 ≤ (q + 1) * (r + 1) := Nat.le_mul_of_pos_left _ (by omega)
  let h1 := d0.set rP1 (p + 1); let h2 := h1.set rQ1 (q + 1); let h3 := h2.set rR1 (r + 1)
  let h4 := h3.set rPQ ((p + 1) * (q + 1)); let h5 := h4.set rQR ((q + 1) * (r + 1))
  let h6 := h5.set rTot 3; let h7 := h6.set rTot (3 + (p + 1) * (q + 1))
  let h8 := h7.set rTot (3 + (p + 1) * (q + 1) + (q + 1) * (r + 1))
  let h9 := h8.write 0 (3 + (p + 1) * (q + 1) + (q + 1) * (r + 1))
  let h10 := h9.set rAddr 2; let h11 := h10.write 2 (p + 1)
  let h12 := h11.set rAddr 4; let h13 := h12.write 4 (q + 1)
  let h14 := h13.set rAddr 6; let h15 := h14.write 6 (r + 1)
  let h16 := h15.set rVBase 4
  have eh1 : ExecWithin w (.op (.bin .add rP1 rDimP rOne)) d0 h1 1 :=
    exec_bin_p .add rP1 rDimP rOne d0 (p + 1)
      (by rw [BinOp.eval, hd0_p, hd0_f rOne qd, hr_1]) (hb _ (by omega))
  have eh2 : ExecWithin w (.op (.bin .add rQ1 rDimQ rOne)) h1 h2 1 :=
    exec_bin_p .add rQ1 rDimQ rOne h1 (q + 1)
      (by simp [h1, rDimQ, rOne, rP1, Fin.ext_iff, hd0_q, hd0_f rOne qd, hr_1,
            BinOp.eval, q]) (hb _ (by omega))
  have eh3 : ExecWithin w (.op (.bin .add rR1 rDimR rOne)) h2 h3 1 :=
    exec_bin_p .add rR1 rDimR rOne h2 (r + 1)
      (by simp [h2, h1, rDimR, rOne, rQ1, rP1, Fin.ext_iff, hd0_r, hd0_f rOne qd, hr_1,
            BinOp.eval, r]) (hb _ (by omega))
  have eh4 : ExecWithin w (.op (.bin .mul rPQ rP1 rQ1)) h3 h4 1 :=
    exec_bin_p .mul rPQ rP1 rQ1 h3 ((p + 1) * (q + 1))
      (by simp [h3, h2, h1, rP1, rQ1, rR1, Fin.ext_iff, BinOp.eval]) (hb _ (by omega))
  have eh5 : ExecWithin w (.op (.bin .mul rQR rQ1 rR1)) h4 h5 1 :=
    exec_bin_p .mul rQR rQ1 rR1 h4 ((q + 1) * (r + 1))
      (by simp [h4, h3, h2, rQ1, rR1, rPQ, Fin.ext_iff, BinOp.eval]) (hb _ (by omega))
  have eh6 : ExecWithin (B := .standard) w (.op (.const rTot 3)) h5 h6 1 :=
    ExecWithin.const (hb 3 (by omega))
  have eh7 : ExecWithin w (.op (.bin .add rTot rTot rPQ)) h6 h7 1 :=
    exec_bin_p .add rTot rTot rPQ h6 (3 + (p + 1) * (q + 1))
      (by simp [h6, h5, h4, rTot, rPQ, rQR, Fin.ext_iff, BinOp.eval]) (hb _ (by omega))
  have eh8 : ExecWithin w (.op (.bin .add rTot rTot rQR)) h7 h8 1 :=
    exec_bin_p .add rTot rTot rQR h7 (3 + (p + 1) * (q + 1) + (q + 1) * (r + 1))
      (by simp [h7, h6, h5, rTot, rQR, Fin.ext_iff, BinOp.eval]) (hb _ (by omega))
  have eh9 : ExecWithin (B := .standard) w (.op (.store rZero rTot)) h8 h9 1 := by
    have ha0 : h8.regs rZero = 0 := by
      simp [h8, h7, h6, h5, h4, h3, h2, h1, rZero, rTot, rQR, rPQ, rR1, rQ1, rP1, Fin.ext_iff,
        hd0_f rZero qd, hr_0]
    have hv0 : h8.regs rTot = 3 + (p + 1) * (q + 1) + (q + 1) * (r + 1) := by simp [h8]
    rw [show h9 = h8.write (h8.regs rZero) (h8.regs rTot) by rw [ha0, hv0]]; exact ExecWithin.store
  have eh10 : ExecWithin (B := .standard) w (.op (.const rAddr 2)) h9 h10 1 :=
    ExecWithin.const (hb 2 (by omega))
  have eh11 : ExecWithin (B := .standard) w (.op (.store rAddr rP1)) h10 h11 1 := by
    have hv : h10.regs rP1 = p + 1 := by
      simp [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, rP1, rAddr, rTot, rQR, rPQ, rR1, rQ1,
        Fin.ext_iff]
    rw [show h11 = h10.write (h10.regs rAddr) (h10.regs rP1) by
      dsimp only [h11]; rw [hv]; simp [h10]]
    exact ExecWithin.store
  have eh12 : ExecWithin (B := .standard) w (.op (.const rAddr 4)) h11 h12 1 :=
    ExecWithin.const (hb 4 (by omega))
  have eh13 : ExecWithin (B := .standard) w (.op (.store rAddr rQ1)) h12 h13 1 := by
    have hv : h12.regs rQ1 = q + 1 := by
      simp [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, rQ1, rAddr, rTot, rQR, rPQ, rR1,
        Fin.ext_iff]
    rw [show h13 = h12.write (h12.regs rAddr) (h12.regs rQ1) by
      dsimp only [h13]; rw [hv]; simp [h12]]
    exact ExecWithin.store
  have eh14 : ExecWithin (B := .standard) w (.op (.const rAddr 6)) h13 h14 1 :=
    ExecWithin.const (hb 6 (by omega))
  have eh15 : ExecWithin (B := .standard) w (.op (.store rAddr rR1)) h14 h15 1 := by
    have hv : h14.regs rR1 = r + 1 := by
      simp [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, rR1, rAddr, rTot, rQR, rPQ,
        Fin.ext_iff]
    rw [show h15 = h14.write (h14.regs rAddr) (h14.regs rR1) by
      dsimp only [h15]; rw [hv]; simp [h14]]
    exact ExecWithin.store
  have eh16 : ExecWithin (B := .standard) w (.op (.const rVBase 4)) h15 h16 1 :=
    ExecWithin.const (hb 4 (by omega))
  have hh16_keep : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ) →
      h16.regs reg = d0.regs reg := fun reg hreg ↦ by
    have hne : reg.val ≠ 43 + 2 * k ∧ reg.val ≠ 32 ∧ reg.val ≠ 31 ∧ reg.val ≠ 30 ∧ reg.val ≠ 29 ∧
        reg.val ≠ 28 ∧ reg.val ≠ 27 ∧ reg.val ≠ 26 := by
      rcases hreg with hlt | hm
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    simp only [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1,
      Data.set_regs, Data.write_regs, Function.update_apply, Fin.ext_iff, rVBase, rAddr, rTot,
      rQR, rPQ, rR1, rQ1, rP1, hne, ↓reduceIte]
  have hh16_odd : ∀ b : ℕ, h16.mem (2 * b + 1) = x.mem (2 * b + 1) := fun b ↦ by
    simp only [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1,
      Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), hd0_m]
  have hh16_stat : QuadStaticTables Φ D P k oddStart h16.mem :=
    hstat.of_mem_agree (fun s _ ↦ by
      have := hh16_odd ((oddStart + 2 * s) / 2)
      rwa [show 2 * ((oddStart + 2 * s) / 2) + 1 = oddStart + 2 * s from by omega] at this)
  have h16_sfit : ∀ s < sl.prev1, Fits w (h16.mem (oddStart + 2 * s)) := fun s hs ↦ by
    have := hh16_odd ((oddStart + 2 * s) / 2)
    rw [show 2 * ((oddStart + 2 * s) / 2) + 1 = oddStart + 2 * s from by omega] at this
    rw [this]; exact hstatic_fits s hs
  -- Fill Matrix A (`h16 → mA`):
  have hcs12 : quadCrossShift F a1 a2 ≤ 32 * k * k * F.length := by
    rw [quadCrossShift_eq]
    have h1 : a1 * a2 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    clear * - h1; nlinarith
  have hcs23 : quadCrossShift F a2 a3 ≤ 32 * k * k * F.length := by
    rw [quadCrossShift_eq]
    have h1 : a2 * a3 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    clear * - h1; nlinarith
  have h16_a12 : 16 * a1 * a2 * Φ.constraints.length ≤ 16 * k * k * Φ.constraints.length := by
    have h1 : a1 * a2 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    clear * - h1; nlinarith
  have h16_a23 : 16 * a2 * a3 * Φ.constraints.length ≤ 16 * k * k * Φ.constraints.length := by
    have h1 : a2 * a3 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    clear * - h1; nlinarith
  obtain ⟨mA, emA, hmA_in, hmA_sent, hmA_out, hmA_f⟩ :=
    exec_quadFillMatCode (w := w) har ha1 ha2 (by omega) (by omega) 0 1 rfl rfl
      rW12 rI1 rI2 rDimP rDimQ qd ⟨qd, qd, qd, qd⟩
      Φ h16 hh16_stat h16_sfit 4 child.1 child.2.1 p q w12 hcb1 hcb2
      ((hh16_keep (qR 4) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_n))
      ((hh16_keep (qR 6) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_os))
      ((hh16_keep (qR 11) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_p))
      ((hh16_keep rW12 (Or.inl qd)).trans ((hd0_f rW12 qd).trans hr_w12))
      ((hh16_keep (qR 20) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_n1))
      ((hh16_keep (qR 21) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_n2))
      ((hh16_keep (qR 22) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_n3))
      ((hh16_keep (qR 24) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_1))
      ((hh16_keep rI1 (Or.inr qd)).trans hd0_i1)
      ((hh16_keep rI2 (Or.inr qd)).trans hd0_i2)
      ((hh16_keep rDimP (Or.inr qd)).trans hd0_p)
      ((hh16_keep rDimQ (Or.inr qd)).trans hd0_q)
      (by simp [h16, rVBase])
      (hb _ (by have := hPa_le 1 (by omega); rw [pow_one] at this
                dsimp only [sl, a1, a2] at hcs12 h16_a12 ⊢; omega))
  -- Advance `rVBase := 4 + (p + 1) * (q + 1)` (`mA → g5`):
  let g1 := mA.set rP1 (p + 1); let g2 := g1.set rQ1 (q + 1)
  let g3 := g2.set rPQ ((p + 1) * (q + 1)); let g4 := g3.set rVBase 4
  let g5 := g4.set rVBase (4 + (p + 1) * (q + 1))
  have hmA_d0 : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ) →
      mA.regs reg = d0.regs reg := fun reg hreg ↦
    (hmA_f reg (hreg.elim Or.inl (Or.inr ∘ Or.inl))).trans (hh16_keep reg hreg)
  have eg1 : ExecWithin w (.op (.bin .add rP1 rDimP rOne)) mA g1 1 :=
    exec_bin_p .add rP1 rDimP rOne mA (p + 1)
      (by rw [BinOp.eval, hmA_d0 rDimP (Or.inr qd), hd0_p,
            hmA_d0 rOne (Or.inl qd), hd0_f rOne qd, hr_1])
      (hb _ (by omega))
  have eg2 : ExecWithin w (.op (.bin .add rQ1 rDimQ rOne)) g1 g2 1 :=
    exec_bin_p .add rQ1 rDimQ rOne g1 (q + 1)
      (by simp [g1, rDimQ, rOne, rP1, Fin.ext_iff, hmA_d0 rDimQ (Or.inr qd), hd0_q,
            hmA_d0 rOne (Or.inl qd), hd0_f rOne qd, hr_1, BinOp.eval, q])
      (hb _ (by omega))
  have eg3 : ExecWithin w (.op (.bin .mul rPQ rP1 rQ1)) g2 g3 1 :=
    exec_bin_p .mul rPQ rP1 rQ1 g2 ((p + 1) * (q + 1))
      (by simp [g2, g1, rP1, rQ1, Fin.ext_iff, BinOp.eval]) (hb _ (by omega))
  have eg4 : ExecWithin (B := .standard) w (.op (.const rVBase 4)) g3 g4 1 :=
    ExecWithin.const (hb 4 (by omega))
  have eg5 : ExecWithin w (.op (.bin .add rVBase rVBase rPQ)) g4 g5 1 :=
    exec_bin_p .add rVBase rVBase rPQ g4 (4 + (p + 1) * (q + 1))
      (by rw [BinOp.eval]
          simp only [g4, g3, Data.set_regs, Function.update_self,
            Function.update_of_ne (finR_ne (by simp [rPQ, rVBase]; omega) : rPQ ≠ rVBase)])
      (hb _ (by omega))
  have hg5_d0 : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ) →
      g5.regs reg = d0.regs reg := fun reg hreg ↦ by
    have hne : reg.val ≠ 43 + 2 * k ∧ reg.val ≠ 29 ∧ reg.val ≠ 27 ∧ reg.val ≠ 26 := by
      rcases hreg with hlt | hm
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    simp only [g5, g4, g3, g2, g1, Data.set_regs, Function.update_apply, Fin.ext_iff, rVBase,
      rPQ, rQ1, rP1, hne, ↓reduceIte]
    exact hmA_d0 reg hreg
  have hg5_odd : ∀ b : ℕ, g5.mem (2 * b + 1) = x.mem (2 * b + 1) := fun b ↦
    (hmA_out (2 * b + 1) (fun _ _ _ _ ↦ by omega) (by omega)).trans (hh16_odd b)
  have hg5_stat : QuadStaticTables Φ D P k oddStart g5.mem :=
    hstat.of_mem_agree (fun s _ ↦ by
      have := hg5_odd ((oddStart + 2 * s) / 2)
      rwa [show 2 * ((oddStart + 2 * s) / 2) + 1 = oddStart + 2 * s from by omega] at this)
  have hg5_sfit : ∀ s < sl.prev1, Fits w (g5.mem (oddStart + 2 * s)) := fun s hs ↦ by
    have := hg5_odd ((oddStart + 2 * s) / 2)
    rw [show 2 * ((oddStart + 2 * s) / 2) + 1 = oddStart + 2 * s from by omega] at this
    rw [this]; exact hstatic_fits s hs
  -- Fill Matrix B (`g5 → y`):
  obtain ⟨y, emB, hy_in, hy_sent, hy_out, hy_f⟩ :=
    exec_quadFillMatCode (w := w) har ha2 ha3 (by omega) (by omega) 1 2 rfl rfl
      rW23 rI2 rI3 rDimQ rDimR qd ⟨qd, qd, qd, qd⟩
      Φ g5 hg5_stat hg5_sfit (4 + (p + 1) * (q + 1)) child.2.1 child.2.2 q r w23 hcb2 hcb3
      ((hg5_d0 (qR 4) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_n))
      ((hg5_d0 (qR 6) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_os))
      ((hg5_d0 (qR 11) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_p))
      ((hg5_d0 rW23 (Or.inl qd)).trans ((hd0_f rW23 qd).trans hr_w23))
      ((hg5_d0 (qR 20) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_n1))
      ((hg5_d0 (qR 21) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_n2))
      ((hg5_d0 (qR 22) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_n3))
      ((hg5_d0 (qR 24) (Or.inl qd)).trans ((hd0_f _ qd).trans hr_1))
      ((hg5_d0 rI2 (Or.inr qd)).trans hd0_i2)
      ((hg5_d0 rI3 (Or.inr qd)).trans hd0_i3)
      ((hg5_d0 rDimQ (Or.inr qd)).trans hd0_q)
      ((hg5_d0 rDimR (Or.inr qd)).trans hd0_r)
      (by simp [g5, rVBase])
      (hb _ (by have := hPa_le 1 (by omega); rw [pow_one] at this
                dsimp only [sl, a2, a3] at hcs23 h16_a23 ⊢; omega))
  have eAll : ExecWithin w (quadPrepCall0 F k hk) x y _ :=
    ed0.seq (eh1.seq (eh2.seq (eh3.seq (eh4.seq (eh5.seq (eh6.seq (eh7.seq (eh8.seq
      (eh9.seq (eh10.seq (eh11.seq (eh12.seq (eh13.seq (eh14.seq (eh15.seq (eh16.seq (emA.seq
        (eg1.seq (eg2.seq (eg3.seq (eg4.seq (eg5.seq emB))))))))))))))))))))))
  have htime_le :
      (k + 45) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
        ((p * (q * (12 * (a1 * a2) + 2 * a2 + 58) + 2 * a1 + 30) + 12) +
          (1 + (1 + (1 + (1 + (1 + (q * (r * (12 * (a2 * a3) + 2 * a3 + 58) + 2 * a2 + 30) +
            12))))))))))))))))))))))) ≤
      (12 * k * k + 2 * k + 90) * ((p + 1) * (q + 1) + (q + 1) * (r + 1)) + 2 * k + 120 := by
    have ha1_k : a1 ≤ k := by omega
    have ha2_k : a2 ≤ k := by omega
    have ha3_k : a3 ≤ k := by omega
    have ha12 : a1 * a2 ≤ k * k := Nat.mul_le_mul ha1_k ha2_k
    have ha23 : a2 * a3 ≤ k * k := Nat.mul_le_mul ha2_k ha3_k
    have h1 : p * (q * (12 * (a1 * a2) + 2 * a2 + 58) + 2 * a1 + 30) ≤
        (12 * k * k + 2 * k + 90) * ((p + 1) * (q + 1)) := by
      have h12 : 12 * (a1 * a2) ≤ 12 * k * k := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 12 ha12
      have hA : 12 * (a1 * a2) + 2 * a2 + 58 ≤ 12 * k * k + 2 * k + 90 := by omega
      have hB : 2 * a1 + 30 ≤ 12 * k * k + 2 * k + 90 := by omega
      calc p * (q * (12 * (a1 * a2) + 2 * a2 + 58) + 2 * a1 + 30)
          = p * (q * (12 * (a1 * a2) + 2 * a2 + 58) + (2 * a1 + 30)) := by ring
        _ ≤ p * (q * (12 * k * k + 2 * k + 90) + (12 * k * k + 2 * k + 90)) :=
            Nat.mul_le_mul_left p (Nat.add_le_add (Nat.mul_le_mul_left q hA) hB)
        _ = (12 * k * k + 2 * k + 90) * (p * (q + 1)) := by ring
        _ ≤ (12 * k * k + 2 * k + 90) * ((p + 1) * (q + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ p))
    have h2 : q * (r * (12 * (a2 * a3) + 2 * a3 + 58) + 2 * a2 + 30) ≤
        (12 * k * k + 2 * k + 90) * ((q + 1) * (r + 1)) := by
      have h12 : 12 * (a2 * a3) ≤ 12 * k * k := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 12 ha23
      have hA : 12 * (a2 * a3) + 2 * a3 + 58 ≤ 12 * k * k + 2 * k + 90 := by omega
      have hB : 2 * a2 + 30 ≤ 12 * k * k + 2 * k + 90 := by omega
      calc q * (r * (12 * (a2 * a3) + 2 * a3 + 58) + 2 * a2 + 30)
          = q * (r * (12 * (a2 * a3) + 2 * a3 + 58) + (2 * a2 + 30)) := by ring
        _ ≤ q * (r * (12 * k * k + 2 * k + 90) + (12 * k * k + 2 * k + 90)) :=
            Nat.mul_le_mul_left q (Nat.add_le_add (Nat.mul_le_mul_left r hA) hB)
        _ = (12 * k * k + 2 * k + 90) * (q * (r + 1)) := by ring
        _ ≤ (12 * k * k + 2 * k + 90) * ((q + 1) * (r + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ q))
    clear * - h1 h2; nlinarith
  have hy_d0 : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ) →
      y.regs reg = d0.regs reg := fun reg hreg ↦
    (hy_f reg (hreg.elim Or.inl (Or.inr ∘ Or.inl))).trans (hg5_d0 reg hreg)
  have hh16_even_gt3 : ∀ u, 4 ≤ u → h16.mem (2 * u) = 0 := fun u hu ↦ by
    simp only [h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1,
      Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by clear * - hu; omega),
      Function.update_of_ne (by clear * - hu; omega),
      Function.update_of_ne (by clear * - hu; omega),
      Function.update_of_ne (by clear * - hu; omega), hd0_m, heven_zero u]
  have hh16_0 : h16.mem 0 = 3 + (p + 1) * (q + 1) + (q + 1) * (r + 1) := by
    simp [h16, h15, h14, h13, h12, h11, h10, h9]
  have hh16_2 : h16.mem 2 = p + 1 := by simp [h16, h15, h14, h13, h12, h11]
  have hh16_4 : h16.mem 4 = q + 1 := by simp [h16, h15, h14, h13]
  have hh16_6 : h16.mem 6 = r + 1 := by simp [h16, h15]
  exact ⟨y, eAll.mono htime_le,
    fun a ↦ quadPrepCall0_mem_eq (P := P) (oddStart := oddStart) (r_mm := r_mm)
      hk Φ sNext w12 w23 child x.mem h16.mem mA.mem y.mem hodd hh16_even_gt3
      hh16_0 hh16_2 hh16_4 hh16_6 hh16_odd hg5_odd hmA_in hmA_sent hmA_out hy_in hy_sent hy_out a,
    fun b ↦ (hy_out (2 * b + 1) (fun _ _ _ _ ↦ by clear * -; omega)
      (by clear * -; omega)).trans (hg5_odd b),
    (hy_d0 rI1 (Or.inr qd)).trans hd0_i1,
    (hy_d0 rI2 (Or.inr qd)).trans hd0_i2,
    (hy_d0 rI3 (Or.inr qd)).trans hd0_i3,
    (hy_d0 rDimP (Or.inr qd)).trans hd0_p,
    (hy_d0 rDimQ (Or.inr qd)).trans hd0_q,
    (hy_d0 rDimR (Or.inr qd)).trans hd0_r,
    hcb1, hcb2, hcb3, fun reg hlt ↦ (hy_d0 reg (Or.inl hlt)).trans (hd0_f reg hlt)⟩

end Papers.arxiv_2505_17314

end
