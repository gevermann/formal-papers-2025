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

public import Papers.arxiv_2501_01599.AlgorithmsDivProofs
import Mathlib.Tactic.Ring

/-!
# Verification of `mulConst` Micro-Instruction

This module verifies `exec_mulConst_correct` for `execMicroSubStmt`, proving that nonzero
constant multiplication computes `a * c` in register `r` within
`≤ 2 * as.length + 2 * Nat.log2 c + 5` steps and `≤ auxSpaceS S₀ + Nat.log2 c + 1` auxiliary
space.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

section MulProofs

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

private lemma length_le_flushCarryBits (rem : ℕ) (acc : List Bool) :
    acc.length + (if 0 < rem then 1 else 0) ≤ (flushCarryBits rem acc).length := by
  induction rem using Nat.strong_induction_on generalizing acc with
  | ind rem ih =>
    rcases eq_or_ne rem 0 with rfl | hrem
    · simp [flushCarryBits_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
      rw [flushCarryBits_succ]
      have h := ih ((k + 1) / 2) (Nat.div_lt_self (by omega) (by decide))
        (decide ((k + 1) % 2 = 1) :: acc)
      simp only [List.length_cons] at h
      have hpos : 0 < k + 1 := by omega
      simp [hpos]; omega

omit [Fintype α] in
private lemma length_encodeBinaryNat_mul_le (a c : ℕ) (hc : 0 < c) :
    (encodeBinaryNat (a * c)).length ≤ (encodeBinaryNat a).length + Nat.log2 c + 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hltA : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
    have hltC : c < 2 ^ (Nat.log2 c + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have hmul : a * c < 2 ^ (Nat.log2 a + Nat.log2 c + 2) := by
      calc a * c < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 c + 1) :=
            Nat.mul_lt_mul'' hltA hltC
        _ = 2 ^ (Nat.log2 a + Nat.log2 c + 2) := by rw [← pow_add]; ring_nf
    have hlogAC : Nat.log2 (a * c) ≤ Nat.log2 a + Nat.log2 c + 1 := by
      rcases eq_or_ne (a * c) 0 with h0 | hne
      · simp [h0]
      · exact Nat.le_of_lt_succ ((Nat.log2_lt hne).mpr hmul)
    have hlenA : Nat.log2 a + 1 ≤ (encodeBinaryNat a).length := by
      have hpow : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha).mp le_rfl
      have hltEnc := natOfBits_lt_two_pow (encodeBinaryNat a)
      rw [natOfBits_encodeBinaryNat] at hltEnc
      have hPowLt : 2 ^ Nat.log2 a < 2 ^ (encodeBinaryNat a).length := hpow.trans_lt hltEnc
      exact (Nat.pow_lt_pow_iff_right (by decide)).mp hPowLt
    have hlenAC := length_encodeBinaryNat_le (a * c)
    omega

private lemma mulConst_phase0_correct (pc : Fin spec.prog.length) (r : Fin numRegs)
    (c : ℕ) (hc : 0 < c) (hcLe : c ≤ spec.maxRem)
    (hInstr : spec.prog.get pc = .mulConst r c hcLe)
    (v₀ : SVar spec) (hRem : v₀.rem.val = 0) (S₀ : SStk α numRegs) (a : ℕ)
    (hReg : S₀ (.reg r) = encodeBinaryNat a) (hC0 : S₀ .carry = []) :
    let as := encodeBinaryNat a
    ∃ k ≤ as.length + 1, ∃ v₁ cy0,
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) =
        some ⟨some (.execSub pc ⟨1, by decide⟩), v₁,
          Function.update (Function.update S₀ (.reg r) []) .carry cy0⟩ ∧
      v₁.st = v₀.st ∧ v₁.rem.val < c ∧ cy0.length = as.length ∧
      flushCarryBits v₁.rem.val cy0 = mulLsbAux c as 0 [] ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀) := by
  intro as
  have hneRC : (StreamStack.reg r : StreamStack numRegs) ≠ .carry := by intro h; cases h
  let P : SCfg spec → Prop := fun ccfg ↦
    ccfg.l = some (.execSub pc ⟨0, by decide⟩) ∧
    ccfg.var.st = v₀.st ∧ ccfg.var.rem.val < c ∧
    mulLsbAux c (ccfg.stk (.reg r)) ccfg.var.rem.val (ccfg.stk .carry) = mulLsbAux c as 0 [] ∧
    (ccfg.stk (.reg r)).length + (ccfg.stk .carry).length = as.length ∧
    (∀ k ≠ .reg r, k ≠ .carry → ccfg.stk k = S₀ k) ∧
    auxSpaceS ccfg.stk ≤ auxSpaceS S₀
  let Q : SCfg spec → Prop := fun ccfg ↦
    ccfg.l = some (.execSub pc ⟨1, by decide⟩) ∧
    ccfg.var.st = v₀.st ∧ ccfg.var.rem.val < c ∧
    (ccfg.stk .carry).length = as.length ∧
    flushCarryBits ccfg.var.rem.val (ccfg.stk .carry) = mulLsbAux c as 0 [] ∧
    ccfg.stk = Function.update (Function.update S₀ (.reg r) []) .carry (ccfg.stk .carry)
  let meas : SCfg spec → ℕ := fun ccfg ↦ (ccfg.stk (.reg r)).length
  have hSpaceP : ∀ ccfg, P ccfg → auxSpaceS ccfg.stk ≤ auxSpaceS S₀ := fun _ h ↦ h.2.2.2.2.2.2
  have hSpaceQ : ∀ ccfg, Q ccfg → auxSpaceS ccfg.stk ≤ auxSpaceS S₀ := by
    intro ccfg ⟨_, _, _, hCLen, _, hS⟩
    have hDiff := auxSpaceS_diff_1C ccfg.stk S₀ r fun k hkR hkC ↦ by
      rw [hS, Function.update_of_ne hkC, Function.update_of_ne hkR]
    have hR0 : ccfg.stk (.reg r) = [] := by
      rw [hS, Function.update_of_ne hneRC, Function.update_self]
    dsimp only [as] at hCLen
    rw [hR0, hCLen, hReg, hC0, List.length_nil] at hDiff; omega
  have hStep : ∀ ccfg, P ccfg →
      (∃ c', streamStep spec ccfg = some c' ∧ P c' ∧ meas c' < meas ccfg) ∨
      (∃ c', streamStep spec ccfg = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hvrem, hMul, hLen, hOther, hSp⟩
    dsimp only at hl hvst hvrem hMul hLen hOther hSp; subst hl
    cases hR : S (.reg r) with
    | nil =>
      right
      have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨1, by decide⟩), { v with optA := none }, S⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
        rw [execMicroSubStmt_mulConst _ hInstr]
        have hSR : Function.update S (.reg r) [] = S := by rw [← hR, Function.update_eq_self]
        simp [TM2.stepAux, hR, hSR]
      refine ⟨_, hst, rfl, hvst, hvrem, by simpa [hR] using hLen,
        by simpa [hR, mulLsbAux_nil] using hMul, ?_⟩
      funext k; cases k with
      | input => simp [hOther .input (by intro h; cases h) (by intro h; cases h)]
      | output => simp [hOther .output (by intro h; cases h) (by intro h; cases h)]
      | tmpA => simp [hOther .tmpA (by intro h; cases h) (by intro h; cases h)]
      | tmpB => simp [hOther .tmpB (by intro h; cases h) (by intro h; cases h)]
      | carry => simp
      | reg r' =>
        by_cases hr : r' = r
        · subst hr; simp [hR, hneRC]
        · simp [hr, hOther (.reg r') (fun h ↦ hr (StreamStack.reg.inj h)) (by intro h; cases h)]
    | cons b bs =>
      left
      let prod := c * (if b then 1 else 0) + v.rem.val
      have hqLt : prod / 2 < c := by cases b <;> simp [prod] <;> omega
      have hq : prod / 2 < 2 * spec.maxRem + 1 := hqLt.trans_le (hcLe.trans (by omega))
      let S' := Function.update (Function.update S (.reg r) bs) .carry
        (decide (prod % 2 = 1) :: S .carry)
      let vNext : SVar spec :=
        { v with optA := some b, rem := ⟨prod / 2, hq⟩, optB := some (decide (prod % 2 = 1)) }
      have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨0, by decide⟩), vNext, S'⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
        rw [execMicroSubStmt_mulConst _ hInstr]
        simp [TM2.stepAux, hR, prod, vNext, S']
      refine ⟨_, hst, ⟨rfl, hvst, hqLt, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [S', hR, hneRC, mulLsbAux_cons, prod, vNext] using hMul
      · simp [S', hR, hneRC] at hLen ⊢; omega
      · intro k hkR hkC; simp [S', hkR, hkC, hOther k hkR hkC]
      · dsimp only
        have h1 := auxSpaceS_update S (.reg r) (by intro h; cases h) bs
        have h2 := auxSpaceS_update (Function.update S (.reg r) bs) .carry
          (by intro h; cases h) (decide (prod % 2 = 1) :: S .carry)
        rw [hR, List.length_cons] at h1
        rw [Function.update_of_ne hneRC.symm] at h2
        simp only [List.length_cons] at h2; dsimp only [S']; omega
      · dsimp only [meas, S']
        rw [Function.update_of_ne hneRC, Function.update_self, hR]; simp
  obtain ⟨k, hk, c', hev, ⟨hl', hvst', hvrem', hCLen', hFl', hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep
      ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩
      ⟨rfl, rfl, by dsimp only; omega, by dsimp only [as]; rw [hReg, hC0, hRem],
        by dsimp only [as]; rw [hReg, hC0]; simp, fun _ _ _ ↦ rfl, le_rfl⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hvst' hvrem' hCLen' hFl' hS'; subst hl'
  rw [hS'] at hev
  exact ⟨k, by simpa [meas, hReg] using hk, v', S' .carry, hev, hvst', hvrem', hCLen', hFl', hsp⟩

private lemma mulConst_phase1_correct (pc : Fin spec.prog.length) (r : Fin numRegs)
    (c : ℕ) (hc : 0 < c) (hcLe : c ≤ spec.maxRem)
    (hInstr : spec.prog.get pc = .mulConst r c hcLe)
    (v₀ : SVar spec) (S₀ : SStk α numRegs) (a : ℕ) (cy0 : List Bool)
    (_hRemLt : v₀.rem.val < c) (_hR0 : S₀ (.reg r) = []) (hC0 : S₀ .carry = cy0)
    (hCyLen : cy0.length = (encodeBinaryNat a).length)
    (hFl : flushCarryBits v₀.rem.val cy0 = mulLsbAux c (encodeBinaryNat a) 0 []) :
    let outBits := (encodeBinaryNat (a * c)).reverse
    ∃ k ≤ Nat.log2 c + 2, ∃ v₁,
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨1, by decide⟩), v₀, S₀⟩) =
        some ⟨some (.execSub pc ⟨2, by decide⟩), v₁,
          Function.update S₀ .carry outBits⟩ ∧
      v₁.st = v₀.st ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨1, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀ + Nat.log2 c + 1) := by
  intro outBits
  let as := encodeBinaryNat a
  have hOutRev : mulLsbAux c as 0 [] = outBits := by
    dsimp [outBits]; rw [← mulLsbAux_encodeBinaryNat c a hc, List.reverse_reverse]
  have hOutLen : outBits.length ≤ as.length + Nat.log2 c + 1 := by
    simpa [outBits, as] using length_encodeBinaryNat_mul_le a c hc
  let P : SCfg spec → Prop := fun ccfg ↦
    ccfg.l = some (.execSub pc ⟨1, by decide⟩) ∧
    ccfg.var.st = v₀.st ∧
    flushCarryBits ccfg.var.rem.val (ccfg.stk .carry) = outBits ∧
    (ccfg.stk .carry).length ≤ outBits.length ∧
    (∀ k ≠ .carry, ccfg.stk k = S₀ k)
  let Q : SCfg spec → Prop := fun ccfg ↦
    ccfg.l = some (.execSub pc ⟨2, by decide⟩) ∧
    ccfg.var.st = v₀.st ∧ ccfg.stk = Function.update S₀ .carry outBits
  let meas : SCfg spec → ℕ := fun ccfg ↦ outBits.length - (ccfg.stk .carry).length
  have hSpaceP : ∀ ccfg, P ccfg → auxSpaceS ccfg.stk ≤ auxSpaceS S₀ + Nat.log2 c + 1 := by
    intro ccfg ⟨_, _, _, hLen, hOther⟩
    have hDiff := auxSpaceS_diff_1C ccfg.stk S₀ r fun k _ hkC ↦ hOther k hkC
    dsimp only [as] at hOutLen
    rw [hOther (.reg r) (by intro h; cases h), hC0, hCyLen] at hDiff
    omega
  have hSpaceQ : ∀ ccfg, Q ccfg → auxSpaceS ccfg.stk ≤ auxSpaceS S₀ + Nat.log2 c + 1 := by
    intro ccfg ⟨_, _, hS⟩
    have h1 := auxSpaceS_update S₀ .carry (by intro h; cases h) outBits
    dsimp only [as] at hOutLen
    rw [← hS] at h1; rw [hC0, hCyLen] at h1
    omega
  have hStep : ∀ ccfg, P ccfg →
      (∃ c', streamStep spec ccfg = some c' ∧ P c' ∧ meas c' < meas ccfg) ∨
      (∃ c', streamStep spec ccfg = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hFlEq, hLen, hOther⟩
    dsimp only at hl hvst hFlEq hLen hOther; subst hl
    by_cases hPos : 0 < v.rem.val
    · left
      have hq : v.rem.val / 2 < 2 * spec.maxRem + 1 := by
        have hvlt := v.rem.isLt; omega
      have hRemNe : v.rem ≠ 0 := Fin.pos_iff_ne_zero.mp hPos
      let bit := decide (v.rem.val % 2 = 1)
      let S' := Function.update S .carry (bit :: S .carry)
      have hst : streamStep spec ⟨some (.execSub pc ⟨1, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨1, by decide⟩),
            { v with rem := ⟨v.rem.val / 2, hq⟩, optB := some bit }, S'⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨1, by decide⟩) v S) = _
        rw [execMicroSubStmt_mulConst _ hInstr]
        simp [TM2.stepAux, hRemNe, bit, S']
      have hFlStep : flushCarryBits (v.rem.val / 2) (bit :: S .carry) = outBits := by
        obtain ⟨k, hk⟩ : ∃ k, v.rem.val = k + 1 := ⟨v.rem.val - 1, by omega⟩
        dsimp only [bit]; rw [← hFlEq, hk, flushCarryBits_succ]
      have hLenStep : (S' .carry).length ≤ outBits.length := by
        have hFlLen := length_le_flushCarryBits v.rem.val (S .carry)
        rw [hFlEq] at hFlLen
        simp only [hPos, ↓reduceIte] at hFlLen
        simpa [S'] using hFlLen
      refine ⟨_, hst, ⟨rfl, hvst, ?_, hLenStep, ?_⟩, ?_⟩
      · simpa [S'] using hFlStep
      · intro k hk; simp [S', hk, hOther k hk]
      · dsimp only [meas, S']
        rw [Function.update_self, List.length_cons]
        have hFlLen := length_le_flushCarryBits v.rem.val (S .carry)
        rw [hFlEq] at hFlLen
        simp only [hPos, ↓reduceIte] at hFlLen
        omega
    · right
      have h0 : v.rem.val = 0 := by omega
      have hRemEq0 : v.rem = 0 := Fin.ext h0
      have hEq : S .carry = outBits := by simpa [h0, flushCarryBits_zero] using hFlEq
      have hst : streamStep spec ⟨some (.execSub pc ⟨1, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨2, by decide⟩), v, S⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨1, by decide⟩) v S) = _
        rw [execMicroSubStmt_mulConst _ hInstr]
        simp [TM2.stepAux, hRemEq0]
      refine ⟨_, hst, rfl, hvst, ?_⟩
      funext k; by_cases hk : k = .carry
      · subst hk; simp [hEq]
      · simp [hk, hOther k hk]
  have hInitLen : cy0.length ≤ outBits.length := by
    have h := length_le_flushCarryBits v₀.rem.val cy0
    rw [hFl, hOutRev] at h; omega
  obtain ⟨k, hk, c', hev, ⟨hl', hvst', hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep
      ⟨some (.execSub pc ⟨1, by decide⟩), v₀, S₀⟩
      ⟨rfl, rfl, by dsimp only; rw [hC0]; exact hFl.trans hOutRev, by simpa [hC0] using hInitLen,
        fun _ _ ↦ rfl⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hvst' hS'; subst hl' hS'
  have hkLe : k ≤ Nat.log2 c + 2 := by
    have hmeas0 : meas ⟨some (.execSub pc ⟨1, by decide⟩), v₀, S₀⟩ ≤ Nat.log2 c + 1 := by
      dsimp only [meas, as] at hOutLen ⊢; rw [hC0, hCyLen]; omega
    omega
  exact ⟨k, hkLe, v', hev, hvst', hsp⟩

/-- Verification of `MicroInstr.mulConst` for `0 < c`: computes `a * c` in `r`, preserves all
other registers, and uses `≤ 2 * as.length + 2 * Nat.log2 c + 5` steps and
`≤ auxSpaceS S₀ + Nat.log2 c + 1` auxiliary space. -/
lemma exec_mulConst_correct (pc : Fin spec.prog.length) (r : Fin numRegs)
    (c : ℕ) (hc : 0 < c) (hcLe : c ≤ spec.maxRem)
    (hInstr : spec.prog.get pc = .mulConst r c hcLe)
    (v₀ : SVar spec) (hRem : v₀.rem.val = 0) (S₀ : SStk α numRegs) (a : ℕ)
    (hReg : S₀ (.reg r) = encodeBinaryNat a) (hC0 : S₀ .carry = []) :
    let as := encodeBinaryNat a
    let S_out := Function.update S₀ (.reg r) (encodeBinaryNat (a * c))
    ∃ k ≤ 2 * as.length + 2 * Nat.log2 c + 5, ∃ v',
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) =
        some ⟨some (nextPC spec pc), v', S_out⟩ ∧
      v'.st = v₀.st ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀ + Nat.log2 c + 1) := by
  intro as S_out
  obtain ⟨k0, hk0, v1, cy0, hev0, hv1st, hv1rem, hCyLen, hFl, hsp0⟩ :=
    mulConst_phase0_correct spec pc r c hc hcLe hInstr v₀ hRem S₀ a hReg hC0
  have hneRC : (StreamStack.reg r : StreamStack numRegs) ≠ .carry := by intro h; cases h
  let S₁ := Function.update (Function.update S₀ (.reg r) []) .carry cy0
  have h1R : S₁ (.reg r) = [] := by simp [S₁, hneRC]
  have h1C : S₁ .carry = cy0 := by simp [S₁]
  obtain ⟨k1, hk1, v2, hev1, hv2st, hsp1⟩ :=
    mulConst_phase1_correct spec pc r c hc hcLe hInstr v1 S₁ a cy0 hv1rem h1R h1C hCyLen hFl
  let outBits := (encodeBinaryNat (a * c)).reverse
  let S₂ := Function.update S₁ .carry outBits
  have hS1Le : auxSpaceS S₁ ≤ auxSpaceS S₀ := hsp0 k0 le_rfl _ hev0
  have hS2Le : auxSpaceS S₂ ≤ auxSpaceS S₀ + Nat.log2 c + 1 := by
    have h := hsp1 k1 le_rfl _ hev1
    dsimp only at h; dsimp only [S₂, outBits]; omega
  let P2 : SCfg spec → Prop := fun ccfg ↦
    ccfg.l = some (.execSub pc ⟨2, by decide⟩) ∧
    ccfg.var.st = v2.st ∧
    (ccfg.stk .carry).reverse ++ ccfg.stk (.reg r) = encodeBinaryNat (a * c) ∧
    (∀ k ≠ .carry, k ≠ .reg r → ccfg.stk k = S₂ k) ∧
    auxSpaceS ccfg.stk ≤ auxSpaceS S₀ + Nat.log2 c + 1
  let Q2 : SCfg spec → Prop := fun ccfg ↦
    ccfg.l = some (nextPC spec pc) ∧ ccfg.var.st = v2.st ∧ ccfg.stk = S_out
  let meas2 : SCfg spec → ℕ := fun ccfg ↦ (ccfg.stk .carry).length
  have hSpaceP2 : ∀ ccfg, P2 ccfg → auxSpaceS ccfg.stk ≤ auxSpaceS S₀ + Nat.log2 c + 1 :=
    fun _ h ↦ h.2.2.2.2
  have hSpaceQ2 : ∀ ccfg, Q2 ccfg → auxSpaceS ccfg.stk ≤ auxSpaceS S₀ + Nat.log2 c + 1 := by
    intro ccfg ⟨_, _, hS⟩
    have h1 := auxSpaceS_update S₀ (.reg r) (by intro h; cases h) (encodeBinaryNat (a * c))
    have hLen := length_encodeBinaryNat_mul_le a c hc
    dsimp only [S_out] at hS
    rw [← hS, hReg] at h1
    omega
  have hStep2 : ∀ ccfg, P2 ccfg →
      (∃ c', streamStep spec ccfg = some c' ∧ P2 c' ∧ meas2 c' < meas2 ccfg) ∨
      (∃ c', streamStep spec ccfg = some c' ∧ Q2 c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hCat, hOther, hSp⟩
    dsimp only at hl hvst hCat hOther hSp; subst hl
    cases hC : S .carry with
    | nil =>
      right
      have hst : streamStep spec ⟨some (.execSub pc ⟨2, by decide⟩), v, S⟩ =
          some ⟨some (nextPC spec pc), { v with optA := none }, S⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨2, by decide⟩) v S) = _
        rw [execMicroSubStmt_mulConst _ hInstr]
        have hSc : Function.update S .carry [] = S := by rw [← hC, Function.update_eq_self]
        simp [TM2.stepAux, hC, hSc]
      refine ⟨_, hst, rfl, hvst, ?_⟩
      funext k; cases k with
      | input => simp [S_out, S₂, S₁, hOther .input (by intro h; cases h) (by intro h; cases h)]
      | output => simp [S_out, S₂, S₁, hOther .output (by intro h; cases h) (by intro h; cases h)]
      | tmpA => simp [S_out, S₂, S₁, hOther .tmpA (by intro h; cases h) (by intro h; cases h)]
      | tmpB => simp [S_out, S₂, S₁, hOther .tmpB (by intro h; cases h) (by intro h; cases h)]
      | carry =>
        have hS2C : S .carry = [] := hC
        simp [S_out, hS2C, hC0]
      | reg r' =>
        by_cases hr : r' = r
        · subst hr; simpa [S_out, hC] using hCat
        · simp [S_out, S₂, S₁, hr,
            hOther (.reg r') (by intro h; cases h) (fun h ↦ hr (StreamStack.reg.inj h))]
    | cons b bs =>
      left
      let S' := Function.update (Function.update S .carry bs) (.reg r) (b :: S (.reg r))
      have hst : streamStep spec ⟨some (.execSub pc ⟨2, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨2, by decide⟩), { v with optA := some b }, S'⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨2, by decide⟩) v S) = _
        rw [execMicroSubStmt_mulConst _ hInstr]
        simp [TM2.stepAux, hC, S']
      refine ⟨_, hst, ⟨rfl, hvst, ?_, ?_, ?_⟩, ?_⟩
      · simpa [S', hC, hneRC, List.reverse_cons, List.append_assoc] using hCat
      · intro k hkC hkR; simp [S', hkC, hkR, hOther k hkC hkR]
      · dsimp only
        have h1 := auxSpaceS_update S .carry (by intro h; cases h) bs
        have h2 := auxSpaceS_update (Function.update S .carry bs) (.reg r)
          (by intro h; cases h) (b :: S (.reg r))
        rw [hC, List.length_cons] at h1
        rw [Function.update_of_ne hneRC] at h2
        simp only [List.length_cons] at h2; dsimp only [S']; omega
      · dsimp only [meas2, S']
        rw [Function.update_of_ne hneRC.symm, Function.update_self, hC]; simp
  have h2InitR : S₂ (.reg r) = [] := by simp [S₂, h1R]
  have h2InitC : S₂ .carry = outBits := by simp [S₂]
  obtain ⟨k2, hk2, c2, hev2, ⟨hl2, hv2'st, hS2'⟩, hsp2⟩ :=
    iterate_stream_while spec hSpaceP2 hSpaceQ2 hStep2
      ⟨some (.execSub pc ⟨2, by decide⟩), v2, S₂⟩
      ⟨rfl, rfl, by simp [h2InitC, h2InitR, outBits], fun _ _ _ ↦ rfl, hS2Le⟩
  rcases c2 with ⟨l2, v3, S3⟩; dsimp only at hl2 hv2'st hS2'; subst hl2 hS2'
  have hsp0' : ∀ t ≤ k0, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t]
        (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
      auxSpaceS c_t.stk ≤ auxSpaceS S₀ + Nat.log2 c + 1 := fun t ht c_t hct ↦
    (hsp0 t ht c_t hct).trans (by omega)
  have hsp1' : ∀ t ≤ k1, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t]
        (some ⟨some (.execSub pc ⟨1, by decide⟩), v1, S₁⟩) = some c_t →
      auxSpaceS c_t.stk ≤ auxSpaceS S₀ + Nat.log2 c + 1 := fun t ht c_t hct ↦
    (hsp1 t ht c_t hct).trans (by omega)
  obtain ⟨hev01, hsp01⟩ := iterate_stream_seq spec hev0 hsp0' hev1 hsp1'
  obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev01 hsp01 hev2 hsp2
  have hk2Le : k2 ≤ as.length + Nat.log2 c + 2 := by
    have hLen := length_encodeBinaryNat_mul_le a c hc
    have hmeas : meas2 ⟨some (.execSub pc ⟨2, by decide⟩), v2, S₂⟩ =
        (encodeBinaryNat (a * c)).length := by
      simp [meas2, h2InitC, outBits]
    rw [hmeas] at hk2
    dsimp only [as] at hk2 hLen ⊢; omega
  refine ⟨k0 + k1 + k2, by dsimp only [as] at hk0 hk2Le ⊢; omega, v3, hev,
    by rw [hv2'st, hv2st, hv1st], fun t ht c_t hct ↦ ?_⟩
  have hmax := hsp t ht c_t hct; omega

end MulProofs

end Papers.arxiv_2501_01599
