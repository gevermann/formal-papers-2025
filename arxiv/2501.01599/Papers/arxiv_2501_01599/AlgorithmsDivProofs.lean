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

public import Papers.arxiv_2501_01599.AlgorithmsSubAbsProofs

/-!
# Verification of `divConst` Micro-Instruction

This module verifies `exec_divConst_correct` for `execMicroSubStmt`, proving that constant
division computes `a / d` in register `r` and updates `st` with `a % d` within `≤ 2 * as.length + 2`
steps and `≤ auxSpaceS S₀` auxiliary space.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

section DivProofs

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

omit [Fintype α] in
lemma auxSpaceS_diff_1C (S S₀ : SStk α numRegs) (r : Fin numRegs)
    (hOther : ∀ k, k ≠ .reg r → k ≠ .carry → S k = S₀ k) :
    auxSpaceS S + (S₀ (.reg r)).length + (S₀ .carry).length =
      auxSpaceS S₀ + (S (.reg r)).length + (S .carry).length := by
  have hS : ∑ r' : Fin numRegs, (S (.reg r')).length =
      (S (.reg r)).length + (Finset.univ.erase r).sum (fun r' ↦ (S (.reg r')).length) := by
    rw [← Finset.add_sum_erase Finset.univ (fun r' ↦ (S (.reg r')).length) (Finset.mem_univ r)]
  have hS0 : ∑ r' : Fin numRegs, (S₀ (.reg r')).length =
      (S₀ (.reg r)).length + (Finset.univ.erase r).sum (fun r' ↦ (S₀ (.reg r')).length) := by
    rw [← Finset.add_sum_erase Finset.univ (fun r' ↦ (S₀ (.reg r')).length) (Finset.mem_univ r)]
  have hSumEq : (Finset.univ.erase r).sum (fun r' ↦ (S (.reg r')).length) =
      (Finset.univ.erase r).sum (fun r' ↦ (S₀ (.reg r')).length) := by
    refine Finset.sum_congr rfl fun r' hr ↦ ?_
    have hrne : r' ≠ r := (Finset.mem_erase.mp hr).1
    rw [hOther (.reg r') (fun h ↦ hrne (StreamStack.reg.inj h)) (by intro h; cases h)]
  have hOut : S .output = S₀ .output :=
    hOther .output (by intro h; cases h) (by intro h; cases h)
  have hTmpA : S .tmpA = S₀ .tmpA :=
    hOther .tmpA (by intro h; cases h) (by intro h; cases h)
  have hTmpB : S .tmpB = S₀ .tmpB :=
    hOther .tmpB (by intro h; cases h) (by intro h; cases h)
  simp only [auxSpaceS_def, hOut, hTmpA, hTmpB, hS, hS0, hSumEq]
  omega

private lemma divConst_phase0_correct (pc : Fin spec.prog.length) (r : Fin numRegs)
    (d : ℕ) (hd : 0 < d) (hdLe : d ≤ spec.maxRem) (upd : spec.S → ℕ → spec.S)
    (hInstr : spec.prog.get pc = .divConst r d hd hdLe upd)
    (v₀ : SVar spec) (S₀ : SStk α numRegs) (a : ℕ)
    (hReg : S₀ (.reg r) = encodeBinaryNat a) (hC0 : S₀ .carry = []) :
    let as := encodeBinaryNat a
    let S₁ := Function.update (Function.update S₀ (.reg r) []) .carry as.reverse
    ∃ k ≤ as.length + 1, ∃ v₁,
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) =
        some ⟨some (.execSub pc ⟨1, by decide⟩), v₁, S₁⟩ ∧
      v₁.st = v₀.st ∧ v₁.rem.val = 0 ∧ v₁.seenOne = false ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀) := by
  intro as S₁
  have hneRC : (StreamStack.reg r : StreamStack numRegs) ≠ .carry := by intro h; cases h
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨0, by decide⟩) ∧
    c.var.st = v₀.st ∧
    (c.stk (.reg r)).reverse ++ c.stk .carry = as.reverse ∧
    (∀ k ≠ .reg r, k ≠ .carry → c.stk k = S₀ k) ∧
    auxSpaceS c.stk ≤ auxSpaceS S₀
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨1, by decide⟩) ∧
    c.var.st = v₀.st ∧ c.var.rem.val = 0 ∧ c.var.seenOne = false ∧ c.stk = S₁
  let meas : SCfg spec → ℕ := fun c ↦ (c.stk (.reg r)).length
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ auxSpaceS S₀ := fun _ h ↦ h.2.2.2.2
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ auxSpaceS S₀ := by
    intro c ⟨_, _, _, _, hS⟩
    rw [hS]; dsimp only [S₁]
    have h1 := auxSpaceS_update S₀ (.reg r) (by intro h; cases h) []
    have h2 := auxSpaceS_update (Function.update S₀ (.reg r) []) .carry
      (by intro h; cases h) as.reverse
    rw [hReg, List.length_nil] at h1
    rw [Function.update_of_ne hneRC.symm, hC0, List.length_nil, List.length_reverse] at h2
    dsimp only [as] at h1 h2 ⊢; omega
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hCat, hOther, hSp⟩
    dsimp only at hl hvst hCat hOther hSp; subst hl
    cases hR : S (.reg r) with
    | nil =>
      right
      have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨1, by decide⟩),
            { v with optA := none, rem := ⟨0, Nat.zero_lt_succ _⟩, seenOne := false }, S⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
        rw [execMicroSubStmt_divConst _ hInstr]
        have hSR : Function.update S (.reg r) [] = S := by rw [← hR, Function.update_eq_self]
        simp [TM2.stepAux, hR, hSR]
      refine ⟨_, hst, rfl, hvst, rfl, rfl, ?_⟩
      funext k; cases k with
      | input => simp [S₁, hOther .input (by intro h; cases h) (by intro h; cases h)]
      | output => simp [S₁, hOther .output (by intro h; cases h) (by intro h; cases h)]
      | tmpA => simp [S₁, hOther .tmpA (by intro h; cases h) (by intro h; cases h)]
      | tmpB => simp [S₁, hOther .tmpB (by intro h; cases h) (by intro h; cases h)]
      | carry => simpa [S₁, hR] using hCat
      | reg r' =>
        by_cases hr : r' = r
        · subst hr; simp [S₁, hR, hneRC]
        · simp [S₁, hr, hOther (.reg r') (fun h ↦ hr (StreamStack.reg.inj h)) (by intro h; cases h)]
    | cons b bs =>
      left
      let S' := Function.update (Function.update S (.reg r) bs) .carry (b :: S .carry)
      have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨0, by decide⟩), { v with optA := some b }, S'⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
        rw [execMicroSubStmt_divConst _ hInstr]
        simp [TM2.stepAux, hR, S']
      refine ⟨_, hst, ⟨rfl, hvst, ?_, ?_, ?_⟩, ?_⟩
      · simpa [S', hR, hneRC, List.reverse_cons, List.append_assoc] using hCat
      · intro k hkR hkC; simp [S', hkR, hkC, hOther k hkR hkC]
      · dsimp only
        have h1 := auxSpaceS_update S (.reg r) (by intro h; cases h) bs
        have h2 := auxSpaceS_update (Function.update S (.reg r) bs) .carry
          (by intro h; cases h) (b :: S .carry)
        rw [hR, List.length_cons] at h1
        rw [Function.update_of_ne hneRC.symm, List.length_cons] at h2
        change auxSpaceS S' ≤ auxSpaceS S₀; dsimp only [S']; omega
      · dsimp only [meas, S']
        rw [Function.update_of_ne hneRC, Function.update_self, hR]; simp
  obtain ⟨k, hk, c', hev, ⟨hl', hvst', hrem', hseen', hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep
      ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩
      ⟨rfl, rfl, by dsimp only [as]; simp [hReg, hC0], fun _ _ _ ↦ rfl, le_rfl⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hvst' hrem' hseen' hS'; subst hl' hS'
  exact ⟨k, by simpa [meas, hReg] using hk, v', hev, hvst', hrem', hseen', hsp⟩

private lemma divConst_phase1_correct (pc : Fin spec.prog.length) (r : Fin numRegs)
    (d : ℕ) (hd : 0 < d) (hdLe : d ≤ spec.maxRem) (upd : spec.S → ℕ → spec.S)
    (hInstr : spec.prog.get pc = .divConst r d hd hdLe upd)
    (v₀ : SVar spec) (S₀ : SStk α numRegs) (a : ℕ)
    (hRem : v₀.rem.val = 0) (hSeen : v₀.seenOne = false)
    (hReg : S₀ (.reg r) = []) (hC0 : S₀ .carry = (encodeBinaryNat a).reverse) :
    let S₁ := Function.update (Function.update S₀ .carry []) (.reg r) (encodeBinaryNat (a / d))
    ∃ k ≤ (encodeBinaryNat a).length + 1, ∃ v₁,
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨1, by decide⟩), v₀, S₀⟩) =
        some ⟨some (nextPC spec pc), v₁, S₁⟩ ∧
      v₁.st = upd v₀.st (a % d) ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨1, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀) := by
  intro S₁
  let as := encodeBinaryNat a
  let resFin := divMsbAux d as.reverse 0 []
  have hSpec := divMsbAux_spec d hd as.reverse 0 hd [] rfl
  dsimp only at hSpec
  have hResNat : natOfBits resFin.2 * d + resFin.1 = a := by
    have hEq := hSpec.2.2
    rw [natOfBits_nil, zero_mul, add_zero, zero_mul, zero_add, List.reverse_reverse,
      natOfBits_encodeBinaryNat] at hEq
    exact hEq
  have hMod : resFin.1 = a % d := by
    have h := congrArg (· % d) hResNat
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hSpec.1] at h
    exact h
  have hDiv : resFin.2 = encodeBinaryNat (a / d) := by
    have hq : natOfBits resFin.2 = a / d := by
      have h := congrArg (· / d) hResNat
      rw [mul_comm (natOfBits resFin.2) d, Nat.mul_add_div hd, Nat.div_eq_of_lt hSpec.1,
        add_zero] at h
      exact h
    rw [← hSpec.2.1, stripTrailingFalse_eq_encodeBinaryNat, hq]
  have hneCR : (StreamStack.carry : StreamStack numRegs) ≠ .reg r := by intro h; cases h
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨1, by decide⟩) ∧
    c.var.st = v₀.st ∧
    c.var.rem.val < d ∧
    c.var.seenOne = !(c.stk (.reg r)).isEmpty ∧
    divMsbAux d (c.stk .carry) c.var.rem.val (c.stk (.reg r)) = resFin ∧
    (c.stk .carry).length + (c.stk (.reg r)).length ≤ as.length ∧
    (∀ k ≠ .carry, k ≠ .reg r → c.stk k = S₀ k)
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some (nextPC spec pc) ∧ c.var.st = upd v₀.st (a % d) ∧ c.stk = S₁
  let meas : SCfg spec → ℕ := fun c ↦ (c.stk .carry).length
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ auxSpaceS S₀ := by
    intro c ⟨_, _, _, _, _, hLen, hOther⟩
    have hDiff := auxSpaceS_diff_1C c.stk S₀ r fun k hkR hkC ↦ hOther k hkC hkR
    rw [hReg, hC0, List.length_nil, List.length_reverse] at hDiff
    dsimp only [as] at hLen; omega
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ auxSpaceS S₀ := by
    intro c ⟨_, _, hS⟩
    have hDiff := auxSpaceS_diff_1C c.stk S₀ r fun k hkR hkC ↦ by
      rw [hS]; simp [S₁, hkR, hkC]
    have hLenDivAux : ∀ (bs : List Bool) (rem : ℕ) (acc : List Bool),
        (divMsbAux d bs rem acc).2.length ≤ bs.length + acc.length := by
      intro bs; induction bs with
      | nil => intro rem acc; simp [divMsbAux_nil]
      | cons b bs ih =>
        intro rem acc; rw [divMsbAux_cons]; dsimp only
        by_cases hcond : decide (d ≤ 2 * rem + (if b then 1 else 0)) || !acc.isEmpty
        · simp only [hcond, ↓reduceIte]; exact (ih _ _).trans (by simp; omega)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact (ih _ _).trans (by simp; omega)
    have hLenDiv : (encodeBinaryNat (a / d)).length ≤ as.length := by
      rw [← hDiv]; simpa [resFin] using hLenDivAux as.reverse 0 []
    rw [hS] at hDiff
    simp only [S₁, Function.update_self, Function.update_of_ne hneCR,
      hReg, hC0, List.length_nil, List.length_reverse] at hDiff
    rw [hS]; dsimp only [S₁]
    dsimp only [as] at hLenDiv; omega
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hvrem, hvseen, hDivEq, hLen, hOther⟩
    dsimp only at hl hvst hvrem hvseen hDivEq hLen hOther; subst hl
    cases hC : S .carry with
    | nil =>
      right
      have hResEq : (v.rem.val, S (.reg r)) = resFin := by
        simpa [hC, divMsbAux_nil] using hDivEq
      have hRemEq : v.rem.val = a % d := (congrArg Prod.fst hResEq).trans hMod
      have hRegEq : S (.reg r) = encodeBinaryNat (a / d) :=
        (congrArg Prod.snd hResEq).trans hDiv
      have hst : streamStep spec ⟨some (.execSub pc ⟨1, by decide⟩), v, S⟩ =
          some ⟨some (nextPC spec pc), { v with optA := none, st := upd v.st v.rem.val }, S⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨1, by decide⟩) v S) = _
        rw [execMicroSubStmt_divConst _ hInstr]
        have hSc : Function.update S .carry [] = S := by rw [← hC, Function.update_eq_self]
        simp [TM2.stepAux, hC, hSc]
      refine ⟨_, hst, rfl, by simp [hvst, hRemEq], ?_⟩
      funext k; by_cases hkC : k = .carry
      · subst hkC; simp [S₁, hC]
      · by_cases hkR : k = .reg r
        · subst hkR; simp [S₁, hRegEq]
        · simp [S₁, hkC, hkR, hOther k hkC hkR]
    | cons b bs =>
      left
      let val := 2 * v.rem.val + (if b then 1 else 0)
      let qBit := decide (d ≤ val)
      have hr' : val % d < 2 * spec.maxRem + 1 := (Nat.mod_lt val hd).trans_le (by omega)
      let seen' := v.seenOne || qBit
      let S' := if seen' then
          Function.update (Function.update S .carry bs) (.reg r) (qBit :: S (.reg r))
        else Function.update S .carry bs
      let vNext : SVar spec :=
        { v with optA := some b, rem := ⟨val % d, hr'⟩, optB := some qBit, seenOne := seen' }
      have hst : streamStep spec ⟨some (.execSub pc ⟨1, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨1, by decide⟩), vNext, S'⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨1, by decide⟩) v S) = _
        rw [execMicroSubStmt_divConst _ hInstr]
        dsimp only [S', vNext]
        by_cases hsn : seen'
        · simp [TM2.stepAux, hC, val, qBit, seen', hsn]
        · simp [TM2.stepAux, hC, val, qBit, seen', hsn]
      refine ⟨_, hst, ⟨rfl, hvst, Nat.mod_lt val hd, ?_, ?_, ?_, ?_⟩, ?_⟩
      · dsimp only [vNext, S']; split_ifs with h
        · simp [h]
        · rw [Function.update_of_ne hneCR.symm]
          dsimp only [seen'] at h; rw [hvseen] at h
          cases hR : S (.reg r) <;> simp_all [seen']
      · have hS'C : S' .carry = bs := by dsimp [S']; split_ifs <;> simp [hneCR]
        have hS'R : S' (.reg r) =
            if qBit || !(S (.reg r)).isEmpty then qBit :: S (.reg r) else [] := by
          have hcond : seen' = (qBit || !(S (.reg r)).isEmpty) := by
            rw [← hvseen, Bool.or_comm]
          dsimp [S']; rw [hcond]
          split_ifs with h
          · simp
          · rw [Function.update_of_ne hneCR.symm]
            have hEmpty : (S (.reg r)).isEmpty = true := by
              have : (!((S (.reg r)).isEmpty)) = false := by
                cases hc : (S (.reg r)).isEmpty <;> simp_all
              simpa using this
            cases hRegE : S (.reg r) with
            | nil => rfl
            | cons _ _ => simp [hRegE] at hEmpty
        dsimp only [vNext]; rw [hS'C, hS'R]
        simpa [hC, divMsbAux_cons, val, qBit] using hDivEq
      · dsimp only [S']
        by_cases hsn : seen' <;> simp [hsn, hneCR, hneCR.symm] <;>
          simp only [hC, List.length_cons] at hLen <;> omega
      · intro k hkC hkR; dsimp [S']; split_ifs <;> simp [hkC, hkR, hOther k hkC hkR]
      · change (S' .carry).length < (S .carry).length
        dsimp [S']; split_ifs <;> simp [hC, hneCR]
  obtain ⟨k, hk, c', hev, ⟨hl', hvst', hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep
      ⟨some (.execSub pc ⟨1, by decide⟩), v₀, S₀⟩
      ⟨rfl, rfl, by rw [hRem]; exact hd, by simp [hSeen, hReg],
        by simp [hRem, hReg, hC0, resFin, as], by dsimp only [as]; simp [hReg, hC0],
        fun _ _ _ ↦ rfl⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hvst' hS'; subst hl' hS'
  exact ⟨k, by simpa [meas, hC0, as] using hk, v', hev, hvst', hsp⟩

/-- Verification of `MicroInstr.divConst`: computes `a / d` in `r`, updates `st` with
`upd v₀.st (a % d)`, and uses `≤ 2 * as.length + 2` steps and `≤ auxSpaceS S₀` auxiliary space. -/
lemma exec_divConst_correct (pc : Fin spec.prog.length) (r : Fin numRegs)
    (d : ℕ) (hd : 0 < d) (hdLe : d ≤ spec.maxRem) (upd : spec.S → ℕ → spec.S)
    (hInstr : spec.prog.get pc = .divConst r d hd hdLe upd)
    (v₀ : SVar spec) (S₀ : SStk α numRegs) (a : ℕ)
    (hReg : S₀ (.reg r) = encodeBinaryNat a) (hC0 : S₀ .carry = []) :
    let as := encodeBinaryNat a
    let S_out := Function.update S₀ (.reg r) (encodeBinaryNat (a / d))
    ∃ k ≤ 2 * as.length + 2, ∃ v',
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) =
        some ⟨some (nextPC spec pc), v', S_out⟩ ∧
      v'.st = upd v₀.st (a % d) ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀) := by
  intro as S_out
  obtain ⟨k0, hk0, v1, hev0, hv1st, hv1rem, hv1seen, hsp0⟩ :=
    divConst_phase0_correct spec pc r d hd hdLe upd hInstr v₀ S₀ a hReg hC0
  have hneRC : (StreamStack.reg r : StreamStack numRegs) ≠ .carry := by intro h; cases h
  let S₁ := Function.update (Function.update S₀ (.reg r) []) .carry as.reverse
  have h1R : S₁ (.reg r) = [] := by simp [S₁, hneRC]
  have h1C : S₁ .carry = as.reverse := by simp [S₁]
  obtain ⟨k1, hk1, v2, hev1, hv2st, hsp1⟩ :=
    divConst_phase1_correct spec pc r d hd hdLe upd hInstr v1 S₁ a hv1rem hv1seen h1R h1C
  have hEq : Function.update (Function.update S₁ .carry []) (.reg r) (encodeBinaryNat (a / d)) =
      S_out := by
    funext k; cases k with
    | input | output | tmpA | tmpB => simp [S₁, S_out]
    | carry => simp [S₁, S_out, hC0]
    | reg r' =>
      by_cases hr : r' = r
      · subst hr; simp [S_out]
      · simp [S₁, S_out, hr]
  rw [hEq] at hev1
  have hsp1' : ∀ t ≤ k1, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t]
        (some ⟨some (.execSub pc ⟨1, by decide⟩), v1, S₁⟩) = some c_t →
      auxSpaceS c_t.stk ≤ auxSpaceS S₀ := fun t ht c_t hct ↦
    (hsp1 t ht c_t hct).trans (hsp0 k0 le_rfl _ hev0)
  obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev0 hsp0 hev1 hsp1'
  refine ⟨k0 + k1, by dsimp only [as] at hk0 ⊢; omega, v2, hev, by rw [hv2st, hv1st],
    fun t ht c_t hct ↦ ?_⟩
  have hmax := hsp t ht c_t hct; rwa [max_self] at hmax

end DivProofs

end Papers.arxiv_2501_01599
