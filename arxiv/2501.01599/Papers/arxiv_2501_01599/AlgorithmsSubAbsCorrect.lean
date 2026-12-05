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

public import Papers.arxiv_2501_01599.AlgorithmsSubAbsPhase0

/-!
# Verification of `subAbs` Micro-Instruction

This module verifies `exec_subAbs_correct`, proving that the 6-phase `subAbs` microcode in
`execMicroSubStmt` computes `max a b - min a b` in register `r₁`, preserves `r₂` and all other
registers, updates `st` with `(compare a b, compare (max a b - min a b) 1)`, and respects the
logarithmic auxiliary space bound.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

section SubAbsCorrect

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

private lemma subAbs_phase3_correct (pc : Fin spec.prog.length) (r₁ r₂ : Fin numRegs)
    (hne : r₁ ≠ r₂) (upd : spec.S → Ordering → Ordering → spec.S)
    (hInstr : spec.prog.get pc = .subAbs r₁ r₂ hne upd)
    (v₀ : SVar spec) (S₀ : SStk α numRegs) (a b : ℕ)
    (hCmp : v₀.cmp = compare a b) (hBr : v₀.borrow = false)
    (hR1 : S₀ (.reg r₁) = encodeBinaryNat a) (hR2 : S₀ (.reg r₂) = encodeBinaryNat b)
    (hC0 : S₀ .carry = []) (hB0 : S₀ .tmpB = []) :
    let as := encodeBinaryNat a
    let bs := encodeBinaryNat b
    let lt := decide (compare a b == .lt)
    let cyFinal := (subDirBits lt as bs false).reverse
    let S₁ := Function.update (Function.update (Function.update (Function.update S₀
      (.reg r₁) []) (.reg r₂) []) .carry cyFinal) .tmpB bs.reverse
    ∃ k ≤ as.length + bs.length + 1, ∃ v₁,
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨3, by decide⟩), v₀, S₀⟩) =
        some ⟨some (.execSub pc ⟨4, by decide⟩), v₁, S₁⟩ ∧
      v₁.st = v₀.st ∧ v₁.cmp = compare a b ∧ v₁.seenOne = false ∧ v₁.lenCap = ⟨0, by decide⟩ ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨3, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀ + max as.length bs.length) := by
  intro as bs lt cyFinal S₁
  have hCyLen : cyFinal.length ≤ max as.length bs.length := by
    dsimp [cyFinal]; rw [subDirBits_def]
    split_ifs
    · simpa [max_comm] using length_subBitsAux_le bs as false
    · simpa using length_subBitsAux_le as bs false
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨3, by decide⟩) ∧
    c.var.st = v₀.st ∧ c.var.cmp = compare a b ∧
    (subDirBits lt (c.stk (.reg r₁)) (c.stk (.reg r₂)) c.var.borrow).reverse ++ c.stk .carry =
      cyFinal ∧
    (c.stk (.reg r₂)).reverse ++ c.stk .tmpB = bs.reverse ∧
    (c.stk (.reg r₁)).length ≤ as.length ∧
    (∀ k, k ≠ .reg r₁ → k ≠ .reg r₂ → k ≠ .carry → k ≠ .tmpB → c.stk k = S₀ k)
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨4, by decide⟩) ∧
    c.var.st = v₀.st ∧ c.var.cmp = compare a b ∧
    c.var.seenOne = false ∧ c.var.lenCap = ⟨0, by decide⟩ ∧ c.stk = S₁
  let meas : SCfg spec → ℕ := fun c ↦ (c.stk (.reg r₁)).length + (c.stk (.reg r₂)).length
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ auxSpaceS S₀ + max as.length bs.length := by
    intro c ⟨_, _, _, hCy, hTB, hLen1, hOther⟩
    have hDiff := auxSpaceS_diff_12CB c.stk S₀ r₁ r₂ hne hOther
    have hLenTB : (c.stk (.reg r₂)).length + (c.stk .tmpB).length = bs.length := by
      simpa using congrArg List.length hTB
    have hLenC : (c.stk .carry).length ≤ cyFinal.length := by
      have := congrArg List.length hCy
      simp only [List.length_append] at this; omega
    dsimp only [as, bs] at hLen1 hLenTB hCyLen ⊢
    rw [hR1, hR2, hC0, hB0, List.length_nil] at hDiff; omega
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ auxSpaceS S₀ + max as.length bs.length := by
    intro c ⟨_, _, _, _, _, hS⟩
    have hOther : ∀ k, k ≠ .reg r₁ → k ≠ .reg r₂ → k ≠ .carry → k ≠ .tmpB → c.stk k = S₀ k :=
      fun k h1 h2 hC hB ↦ by rw [hS]; simp [S₁, h1, h2, hC, hB]
    have hDiff := auxSpaceS_diff_12CB c.stk S₀ r₁ r₂ hne hOther
    have hne12 : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .reg r₂ :=
      fun h ↦ hne (StreamStack.reg.inj h)
    have hne1C : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .carry := by intro h; cases h
    have hne1B : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    have hne2C : (StreamStack.reg r₂ : StreamStack numRegs) ≠ .carry := by intro h; cases h
    have hne2B : (StreamStack.reg r₂ : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    have hneCB : (StreamStack.carry : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    rw [hS] at hDiff
    simp only [S₁, Function.update_self, Function.update_of_ne hne12,
      Function.update_of_ne hne1C, Function.update_of_ne hne1B,
      Function.update_of_ne hne2C, Function.update_of_ne hne2B,
      Function.update_of_ne hneCB, hR1, hR2, hC0, hB0, List.length_nil,
      List.length_reverse] at hDiff
    rw [hS]; dsimp only [S₁] at hDiff ⊢
    dsimp only [as, bs] at hDiff hCyLen ⊢; omega
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hvcmp, hCy, hTB, hLen1, hOther⟩
    dsimp only at hl hvst hvcmp hCy hTB hLen1 hOther; subst hl
    have hne12 : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .reg r₂ :=
      fun h ↦ hne (StreamStack.reg.inj h)
    have hne1C : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .carry := by intro h; cases h
    have hne1B : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    have hne2C : (StreamStack.reg r₂ : StreamStack numRegs) ≠ .carry := by intro h; cases h
    have hne2B : (StreamStack.reg r₂ : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    have hDecLt : decide (v.cmp = .lt) = lt := by
      dsimp only [lt]; rw [hvcmp]; cases compare a b <;> rfl
    have hCmpLt : (v.cmp = .lt) ↔ lt = true := by
      dsimp only [lt]; rw [hvcmp]; cases compare a b <;> simp
    have hneCB : (StreamStack.carry : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    by_cases hBothNil : S (.reg r₁) = [] ∧ S (.reg r₂) = []
    · rcases hBothNil with ⟨hr1, hr2⟩
      right
      have hst : streamStep spec ⟨some (.execSub pc ⟨3, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨4, by decide⟩),
            { v with optA := none, optB := none, seenOne := false, lenCap := ⟨0, by decide⟩ },
            S⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨3, by decide⟩) v S) = _
        rw [execMicroSubStmt_subAbs _ hInstr]
        have hS1 : Function.update S (.reg r₁) [] = S := by rw [← hr1, Function.update_eq_self]
        have hS2 : Function.update S (.reg r₂) [] = S := by rw [← hr2, Function.update_eq_self]
        simp [TM2.stepAux, hr1, hr2, hS1, hS2]
      refine ⟨_, hst, rfl, hvst, hvcmp, rfl, rfl, ?_⟩
      funext k; cases k with
      | input => simp [S₁, hOther .input (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h)]
      | output => simp [S₁, hOther .output (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h)]
      | tmpA => simp [S₁, hOther .tmpA (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h)]
      | carry =>
        simpa [S₁, hr1, hr2, subDirBits_def, subBitsAux_nil_nil, hneCB.symm] using hCy
      | tmpB => simpa [S₁, hr2] using hTB
      | reg r =>
        by_cases h1 : r = r₁
        · subst h1; simp [S₁, hr1, hne12]
        · by_cases h2 : r = r₂
          · subst h2; simp [S₁, hr2]
          · simp [S₁, h1, h2, hOther (.reg r) (fun h ↦ h1 (StreamStack.reg.inj h))
              (fun h ↦ h2 (StreamStack.reg.inj h)) (by intro h; cases h) (by intro h; cases h)]
    · left
      have hneList : S (.reg r₁) ≠ [] ∨ S (.reg r₂) ≠ [] := by
        by_contra hcon; push Not at hcon; exact hBothNil hcon
      have hStepSub := subDirBits_step lt (S (.reg r₁)) (S (.reg r₂)) v.borrow hneList
      dsimp only at hStepSub
      let a0 := (S (.reg r₁)).head?.getD false
      let b0 := (S (.reg r₂)).head?.getD false
      let hi := if lt then b0 else a0
      let lo := if lt then a0 else b0
      let bit := xor hi (xor lo v.borrow)
      let br' := (!hi && (lo || v.borrow)) || (hi && lo && v.borrow)
      let S_next := if (S (.reg r₂)).head?.isSome then
          Function.update (Function.update (Function.update (Function.update S
            (.reg r₁) (S (.reg r₁)).tail) (.reg r₂) (S (.reg r₂)).tail)
            .carry (bit :: S .carry)) .tmpB ((S (.reg r₂)).head?.getD false :: S .tmpB)
        else
          Function.update (Function.update (Function.update S
            (.reg r₁) (S (.reg r₁)).tail) (.reg r₂) (S (.reg r₂)).tail)
            .carry (bit :: S .carry)
      have hst : streamStep spec ⟨some (.execSub pc ⟨3, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨3, by decide⟩),
            { v with optA := some bit, optB := (S (.reg r₂)).head?, borrow := br' }, S_next⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨3, by decide⟩) v S) = _
        rw [execMicroSubStmt_subAbs _ hInstr]
        cases hr1 : S (.reg r₁) <;> cases hr2 : S (.reg r₂)
        · exact absurd ⟨hr1, hr2⟩ hBothNil
        · dsimp only [a0, b0, hi, lo, bit, br', S_next]
          simp [TM2.stepAux, hr1, hr2, hne12.symm, hDecLt]
        · dsimp only [a0, b0, hi, lo, bit, br', S_next]
          simp [TM2.stepAux, hr1, hr2, hne12.symm, hDecLt]
        · dsimp only [a0, b0, hi, lo, bit, br', S_next]
          simp [TM2.stepAux, hr1, hr2, hne12.symm, hCmpLt]
      refine ⟨_, hst, ⟨rfl, hvst, hvcmp, ?_, ?_, ?_, ?_⟩, ?_⟩
      · have hStepEq : (subDirBits lt (S_next (.reg r₁)) (S_next (.reg r₂)) br').reverse ++
            S_next .carry =
            (subDirBits lt (S (.reg r₁)) (S (.reg r₂)) v.borrow).reverse ++ S .carry := by
          rw [hStepSub]
          cases hr2 : S (.reg r₂) with
          | nil =>
            simp only [S_next, hr2, List.head?_nil, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte, Function.update_self, Function.update_of_ne hne12,
              Function.update_of_ne hne1C, Function.update_of_ne hne2C]
            simp [a0, b0, hi, lo, bit, br', hr2]
          | cons y ys =>
            simp only [S_next, hr2, List.head?_cons, Option.isSome_some, ↓reduceIte,
              Function.update_of_ne hne1B, Function.update_of_ne hne2B,
              Function.update_of_ne hneCB, Function.update_self, Function.update_of_ne hne12,
              Function.update_of_ne hne1C, Function.update_of_ne hne2C]
            simp [a0, b0, hi, lo, bit, br', hr2]
        exact hStepEq.trans hCy
      · cases hr2 : S (.reg r₂) with
        | nil =>
          simpa [S_next, hr2, hne2C] using hTB
        | cons y ys =>
          simpa [S_next, hr2, hne2B, hneCB, List.reverse_cons, List.append_assoc] using hTB
      · cases hr1 : S (.reg r₁) <;> cases hr2 : S (.reg r₂) <;>
          simp [S_next, hr1, hr2, hne12, hne1C, hne1B] <;>
          simp only [hr1, List.length_cons] at hLen1 <;> omega
      · intro k hk1 hk2 hkC hkB
        cases hr2 : S (.reg r₂) <;>
          simp [S_next, hr2, hk1, hk2, hkC, hkB, hOther k hk1 hk2 hkC hkB]
      · dsimp only [meas]
        cases hr1 : S (.reg r₁) <;> cases hr2 : S (.reg r₂)
        · exact absurd ⟨hr1, hr2⟩ hBothNil
        · simp [S_next, hr1, hr2, hne12, hne1C, hne1B, hne2C, hne2B]
        · simp [S_next, hr1, hr2, hne12, hne1C, hne2C]
        · simp [S_next, hr1, hr2, hne12, hne1C, hne1B, hne2C, hne2B]; omega
  obtain ⟨k, hk, c', hev, ⟨hl', hvst', hcmp', hseen', hcap', hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep
      ⟨some (.execSub pc ⟨3, by decide⟩), v₀, S₀⟩
      ⟨rfl, rfl, hCmp, by dsimp only [cyFinal, lt, as, bs]; rw [hR1, hR2, hBr, hC0]; simp,
        by dsimp only [bs]; simp [hR2, hB0], by dsimp only [as]; simp [hR1],
        fun _ _ _ _ _ ↦ rfl⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hvst' hcmp' hseen' hcap' hS'; subst hl' hS'
  exact ⟨k, by simpa [meas, hR1, hR2] using hk, v', hev, hvst', hcmp', hseen', hcap', hsp⟩

private lemma subAbs_phase4_correct (pc : Fin spec.prog.length) (r₁ r₂ : Fin numRegs)
    (hne : r₁ ≠ r₂) (upd : spec.S → Ordering → Ordering → spec.S)
    (hInstr : spec.prog.get pc = .subAbs r₁ r₂ hne upd)
    (v₀ : SVar spec) (S₀ : SStk α numRegs) (a b : ℕ)
    (hCmp : v₀.cmp = compare a b) (hSeen : v₀.seenOne = false)
    (hCap : v₀.lenCap = ⟨0, by decide⟩)
    (hR1 : S₀ (.reg r₁) = []) (hC0 : S₀ .carry = (subDirBits (decide (compare a b == .lt))
      (encodeBinaryNat a) (encodeBinaryNat b) false).reverse) :
    let diff := max a b - min a b
    let S₁ := Function.update (Function.update S₀ .carry []) (.reg r₁) (encodeBinaryNat diff)
    ∃ k ≤ (S₀ .carry).length + 1, ∃ v₁,
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨4, by decide⟩), v₀, S₀⟩) =
        some ⟨some (.execSub pc ⟨5, by decide⟩), v₁, S₁⟩ ∧
      v₁.st = upd v₀.st (compare a b) (compare diff 1) ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨4, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀) := by
  intro diff S₁
  let lt := decide (compare a b == .lt)
  let raw := subDirBits lt (encodeBinaryNat a) (encodeBinaryNat b) false
  have hNatRaw : natOfBits raw = diff := by
    dsimp [raw, lt, diff]; rw [subDirBits_def]
    by_cases hab : a < b
    · have hcmp : compare a b = .lt := Nat.compare_eq_lt.mpr hab
      simp only [hcmp, beq_self_eq_true, decide_true, ↓reduceIte]
      rw [natOfBits_subBitsAux (encodeBinaryNat b) (encodeBinaryNat a) false
        (by simp; omega)]
      simp; omega
    · have hcmp : (compare a b == .lt) = false := by
        cases hc : compare a b
        · exact absurd (Nat.compare_eq_lt.mp hc) hab
        · rfl
        · rfl
      simp only [hcmp, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [natOfBits_subBitsAux (encodeBinaryNat a) (encodeBinaryNat b) false
        (by simp; omega)]
      simp; omega
  have hSpec := phase4Acc_spec raw
  rw [hNatRaw] at hSpec
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨4, by decide⟩) ∧
    c.var.st = v₀.st ∧ c.var.cmp = compare a b ∧
    phase4Acc c.var.seenOne c.var.lenCap (c.stk .carry) (c.stk (.reg r₁)) =
      phase4Acc false ⟨0, by decide⟩ raw.reverse [] ∧
    (c.stk .carry).length + (c.stk (.reg r₁)).length ≤ (S₀ .carry).length ∧
    (∀ k ≠ .carry, k ≠ .reg r₁ → c.stk k = S₀ k)
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨5, by decide⟩) ∧
    c.var.st = upd v₀.st (compare a b) (compare diff 1) ∧ c.stk = S₁
  let meas : SCfg spec → ℕ := fun c ↦ (c.stk .carry).length
  have hneCR : (StreamStack.carry : StreamStack numRegs) ≠ .reg r₁ := by intro h; cases h
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ auxSpaceS S₀ := by
    intro c ⟨_, _, _, _, hLen, hOther⟩
    have hDiff := auxSpaceS_diff_12CB c.stk S₀ r₁ r₂ hne fun k h1 _ hC _ ↦ hOther k hC h1
    simp only [hOther (.reg r₂) (by intro h; cases h) (fun h ↦ hne (StreamStack.reg.inj h).symm),
      hOther .tmpB (by intro h; cases h) (by intro h; cases h), hR1, List.length_nil] at hDiff
    omega
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ auxSpaceS S₀ := by
    intro c ⟨_, _, hS⟩
    rw [hS]
    have h1 := auxSpaceS_update S₀ .carry (by intro h; cases h) []
    have h2 := auxSpaceS_update (Function.update S₀ .carry []) (.reg r₁)
      (by intro h; cases h) (encodeBinaryNat diff)
    rw [Function.update_of_ne hneCR.symm, hR1, List.length_nil] at h2
    have hLenDiff : (encodeBinaryNat diff).length ≤ (S₀ .carry).length := by
      have := hSpec.2
      rw [← this]
      have hLenP : ∀ seen cap cy reg1,
          (phase4Acc seen cap cy reg1).2.length ≤ cy.length + reg1.length := by
        intro seen cap cy; induction cy generalizing seen cap with
        | nil => intro reg1; simp [phase4Acc_nil]
        | cons x xs ih =>
          intro reg1; rw [phase4Acc_cons]; dsimp only
          by_cases hsn : seen || x
          · simp only [hsn, ↓reduceIte]
            exact (ih _ _ _).trans (by simp only [List.length_cons]; omega)
          · simp only [hsn, Bool.false_eq_true, ↓reduceIte]
            exact (ih _ _ _).trans (by simp only [List.length_cons]; omega)
      have hp := hLenP false ⟨0, by decide⟩ raw.reverse []
      rw [List.length_reverse, List.length_nil, add_zero] at hp
      have hC0' : (S₀ .carry).length = raw.length := by
        rw [hC0, List.length_reverse]
      omega
    rw [List.length_nil] at h1; dsimp only [S₁]; omega
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hvcmp, hAcc, hLen, hOther⟩
    dsimp only at hl hvst hvcmp hAcc hLen hOther; subst hl
    cases hC : S .carry with
    | nil =>
      right
      have hResEq : (v.lenCap, S (.reg r₁)) = phase4Acc false ⟨0, by decide⟩ raw.reverse [] := by
        simpa [hC, phase4Acc_nil] using hAcc
      have hCapEq : v.lenCap = (phase4Acc false ⟨0, by decide⟩ raw.reverse []).1 :=
        congrArg Prod.fst hResEq
      have hR1Eq : S (.reg r₁) = (phase4Acc false ⟨0, by decide⟩ raw.reverse []).2 :=
        congrArg Prod.snd hResEq
      have hDiffCmp : (if v.lenCap.val == 0 then Ordering.lt else
          if v.lenCap.val == 1 then .eq else .gt) = compare diff 1 := by
        rw [hCapEq]; exact hSpec.1
      let vNext : SVar spec :=
        { v with
          optA := none
          st := upd v.st v.cmp (if v.lenCap.val == 0 then .lt else
            if v.lenCap.val == 1 then .eq else .gt) }
      have hst : streamStep spec ⟨some (.execSub pc ⟨4, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨5, by decide⟩), vNext, S⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨4, by decide⟩) v S) = _
        rw [execMicroSubStmt_subAbs _ hInstr]
        have hSc : Function.update S .carry [] = S := by rw [← hC, Function.update_eq_self]
        simp [TM2.stepAux, hC, hSc, vNext]
      refine ⟨_, hst, rfl, by dsimp only [vNext]; rw [hvst, hvcmp, hDiffCmp], ?_⟩
      funext k; by_cases hkC : k = .carry
      · subst hkC; simp [S₁, hC]
      · by_cases hkR : k = .reg r₁
        · subst hkR; simp only [S₁, Function.update_self, hR1Eq]; exact hSpec.2
        · simp [S₁, hkC, hkR, hOther k hkC hkR]
    | cons b bs =>
      left
      let seen' := v.seenOne || b
      let cap' : Fin 3 :=
        if b then if v.lenCap.val == 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        else if v.seenOne then ⟨2, by decide⟩ else v.lenCap
      let S' := if seen' then
          Function.update (Function.update S .carry bs) (.reg r₁) (b :: S (.reg r₁))
        else Function.update S .carry bs
      have hst : streamStep spec ⟨some (.execSub pc ⟨4, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨4, by decide⟩),
            { v with optA := some b, seenOne := seen', lenCap := cap' }, S'⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨4, by decide⟩) v S) = _
        rw [execMicroSubStmt_subAbs _ hInstr]
        dsimp only [S', seen', cap']
        simp only [TM2.stepAux, hC, List.head?_cons, Option.getD_some, Option.isSome_some,
          Bool.cond_true]
        by_cases hsn : v.seenOne || b <;> simp [hsn]
      refine ⟨_, hst, ⟨rfl, hvst, hvcmp, ?_, ?_, ?_⟩, ?_⟩
      · have hS'C : S' .carry = bs := by
          dsimp [S']; split_ifs <;> simp [hneCR]
        have hS'R : S' (.reg r₁) = if seen' then b :: S (.reg r₁) else S (.reg r₁) := by
          dsimp [S']; split_ifs <;> simp [hneCR.symm]
        dsimp only; rw [hS'C, hS'R]
        simpa [hC, phase4Acc_cons, seen', cap'] using hAcc
      · dsimp [S']; split_ifs <;> simp [hC, hneCR, hneCR.symm] at hLen ⊢ <;> omega
      · intro k hkC hkR; dsimp [S']; split_ifs <;> simp [hkC, hkR, hOther k hkC hkR]
      · change (S' .carry).length < (S .carry).length
        dsimp [S']; split_ifs <;> simp [hC, hneCR]
  obtain ⟨k, hk, c', hev, ⟨hl', hvst', hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep
      ⟨some (.execSub pc ⟨4, by decide⟩), v₀, S₀⟩
      ⟨rfl, rfl, hCmp, by dsimp only [raw, lt]; simp [hSeen, hCap, hR1, hC0], by simp [hR1],
        fun _ _ _ ↦ rfl⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hvst' hS'; subst hl' hS'
  exact ⟨k, by simpa [meas] using hk, v', hev, hvst', hsp⟩

/-- Verification of `MicroInstr.subAbs`: computes `max a b - min a b` in `r₁`, preserves `r₂`,
updates `st` with `upd v₀.st (compare a b) (compare (max a b - min a b) 1)`, and uses
`≤ 4 * as.length + 5 * bs.length + 6` steps and `≤ auxSpaceS S₀ + max as.length bs.length`
auxiliary space. -/
lemma exec_subAbs_correct (pc : Fin spec.prog.length) (r₁ r₂ : Fin numRegs)
    (hne : r₁ ≠ r₂) (upd : spec.S → Ordering → Ordering → spec.S)
    (hInstr : spec.prog.get pc = .subAbs r₁ r₂ hne upd)
    (v₀ : SVar spec) (hCmp0 : v₀.cmp = .eq) (S₀ : SStk α numRegs) (a b : ℕ)
    (hR1 : S₀ (.reg r₁) = encodeBinaryNat a) (hR2 : S₀ (.reg r₂) = encodeBinaryNat b)
    (hC0 : S₀ .carry = []) (hA0 : S₀ .tmpA = []) (hB0 : S₀ .tmpB = []) :
    let as := encodeBinaryNat a
    let bs := encodeBinaryNat b
    let diff := max a b - min a b
    let S_out := Function.update S₀ (.reg r₁) (encodeBinaryNat diff)
    ∃ k ≤ 4 * as.length + 5 * bs.length + 6, ∃ v',
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) =
        some ⟨some (nextPC spec pc), v', S_out⟩ ∧
      v'.st = upd v₀.st (compare a b) (compare diff 1) ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀ + max as.length bs.length) := by
  intro as bs diff S_out
  obtain ⟨k0, hk0, v1, hev0, hv1st, hv1cmp, hv1br, hsp0⟩ :=
    subAbs_phase0_correct spec pc r₁ r₂ hne upd hInstr v₀ hCmp0 S₀ a b hR1 hR2 hA0 hB0
  have h1Some : ∀ (v : SVar spec) (S : SStk α numRegs) (x : Bool) (xs : List Bool),
      S .tmpA = x :: xs →
      streamStep spec ⟨some (.execSub pc ⟨1, by decide⟩), v, S⟩ =
        some ⟨some (.execSub pc ⟨1, by decide⟩), { v with optA := some x },
          Function.update (Function.update S .tmpA xs) (.reg r₁) (x :: S (.reg r₁))⟩ := by
    intro v S x xs hA
    rw [stream_step_eq]
    change some (TM2.stepAux (execMicroSubStmt spec pc ⟨1, by decide⟩) v S) = _
    rw [execMicroSubStmt_subAbs _ hInstr]
    simp [TM2.stepAux, hA]
  have h1Nil : ∀ (v : SVar spec) (S : SStk α numRegs), S .tmpA = [] →
      streamStep spec ⟨some (.execSub pc ⟨1, by decide⟩), v, S⟩ =
        some ⟨some (.execSub pc ⟨2, by decide⟩), { v with optA := none }, S⟩ := by
    intro v S hA
    rw [stream_step_eq]
    change some (TM2.stepAux (execMicroSubStmt spec pc ⟨1, by decide⟩) v S) = _
    rw [execMicroSubStmt_subAbs _ hInstr]
    have hSA : Function.update S .tmpA [] = S := by rw [← hA, Function.update_eq_self]
    simp [TM2.stepAux, hA, hSA]
  have h2Some : ∀ (v : SVar spec) (S : SStk α numRegs) (x : Bool) (xs : List Bool),
      S .tmpB = x :: xs →
      streamStep spec ⟨some (.execSub pc ⟨2, by decide⟩), v, S⟩ =
        some ⟨some (.execSub pc ⟨2, by decide⟩), { v with optA := some x },
          Function.update (Function.update S .tmpB xs) (.reg r₂) (x :: S (.reg r₂))⟩ := by
    intro v S x xs hB
    rw [stream_step_eq]
    change some (TM2.stepAux (execMicroSubStmt spec pc ⟨2, by decide⟩) v S) = _
    rw [execMicroSubStmt_subAbs _ hInstr]
    simp [TM2.stepAux, hB]
  have h2Nil : ∀ (v : SVar spec) (S : SStk α numRegs), S .tmpB = [] →
      streamStep spec ⟨some (.execSub pc ⟨2, by decide⟩), v, S⟩ =
        some ⟨some (.execSub pc ⟨3, by decide⟩), { v with optA := none }, S⟩ := by
    intro v S hB
    rw [stream_step_eq]
    change some (TM2.stepAux (execMicroSubStmt spec pc ⟨2, by decide⟩) v S) = _
    rw [execMicroSubStmt_subAbs _ hInstr]
    have hSB : Function.update S .tmpB [] = S := by rw [← hB, Function.update_eq_self]
    simp [TM2.stepAux, hB, hSB]
  have h5Some : ∀ (v : SVar spec) (S : SStk α numRegs) (x : Bool) (xs : List Bool),
      S .tmpB = x :: xs →
      streamStep spec ⟨some (.execSub pc ⟨5, by decide⟩), v, S⟩ =
        some ⟨some (.execSub pc ⟨5, by decide⟩), { v with optA := some x },
          Function.update (Function.update S .tmpB xs) (.reg r₂) (x :: S (.reg r₂))⟩ := by
    intro v S x xs hB
    rw [stream_step_eq]
    change some (TM2.stepAux (execMicroSubStmt spec pc ⟨5, by decide⟩) v S) = _
    rw [execMicroSubStmt_subAbs _ hInstr]
    simp [TM2.stepAux, hB]
  have h5Nil : ∀ (v : SVar spec) (S : SStk α numRegs), S .tmpB = [] →
      streamStep spec ⟨some (.execSub pc ⟨5, by decide⟩), v, S⟩ =
        some ⟨some (nextPC spec pc), { v with optA := none }, S⟩ := by
    intro v S hB
    rw [stream_step_eq]
    change some (TM2.stepAux (execMicroSubStmt spec pc ⟨5, by decide⟩) v S) = _
    rw [execMicroSubStmt_subAbs _ hInstr]
    have hSB : Function.update S .tmpB [] = S := by rw [← hB, Function.update_eq_self]
    simp [TM2.stepAux, hB, hSB]
  let S_p0 := Function.update (Function.update (Function.update (Function.update S₀
    (.reg r₁) []) (.reg r₂) []) .tmpA (encodeBinaryNat a).reverse)
    .tmpB (encodeBinaryNat b).reverse
  obtain ⟨k1, hk1, opt1, hev1, hsp1⟩ := popTmpAToReg_correct spec pc ⟨1, by decide⟩
    (.execSub pc ⟨2, by decide⟩) r₁ h1Some h1Nil v1 S_p0 as.reverse []
    (by dsimp only [S_p0, as]; simp)
    (by have h12 : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .reg r₂ :=
          fun h ↦ hne (StreamStack.reg.inj h)
        dsimp only [S_p0]; simp [h12])
  let S_p1 := Function.update (Function.update S₀ (.reg r₂) []) .tmpB bs.reverse
  have h1Eq : Function.update (Function.update S_p0 .tmpA []) (.reg r₁)
      (as.reverse.reverse ++ []) = S_p1 := by
    dsimp only [S_p0, S_p1, as, bs]
    funext k; cases k with
    | input | output | carry => simp
    | tmpA => simp [hA0]
    | tmpB => simp
    | reg r =>
      by_cases h1 : r = r₁
      · subst h1; simp [hne, hR1]
      · by_cases h2 : r = r₂
        · subst h2; simp [h1]
        · simp [h1, h2]
  rw [h1Eq] at hev1
  let v2 : SVar spec := { v1 with optA := opt1 }
  have hB1 : auxSpaceS S_p0 ≤ auxSpaceS S₀ := hsp0 k0 le_rfl _ hev0
  have hB2 : auxSpaceS S_p1 ≤ auxSpaceS S₀ := (hsp1 k1 le_rfl _ hev1).trans hB1
  obtain ⟨k2, hk2, opt2, hev2, hsp2⟩ := popTmpBToReg_correct spec pc ⟨2, by decide⟩
    (.execSub pc ⟨3, by decide⟩) r₂ h2Some h2Nil v2 S_p1 bs.reverse []
    (by dsimp only [S_p1]; simp) (by dsimp only [S_p1]; simp)
  have h2Eq : Function.update (Function.update S_p1 .tmpB []) (.reg r₂)
      (bs.reverse.reverse ++ []) = S₀ := by
    dsimp only [S_p1, bs]
    funext k; cases k with
    | input | output | carry | tmpA => simp
    | tmpB => simp [hB0]
    | reg r =>
      by_cases h2 : r = r₂
      · subst h2; simp [hR2]
      · simp [h2]
  rw [h2Eq] at hev2
  let v3 : SVar spec := { v2 with optA := opt2 }
  obtain ⟨k3, hk3, v4, hev3, hv4st, hv4cmp, hv4seen, hv4cap, hsp3⟩ :=
    subAbs_phase3_correct spec pc r₁ r₂ hne upd hInstr v3 S₀ a b
      (by simpa [v3, v2] using hv1cmp) (by simpa [v3, v2] using hv1br) hR1 hR2 hC0 hB0
  let lt := decide (compare a b == .lt)
  let cyFinal := (subDirBits lt as bs false).reverse
  have hCyLen : cyFinal.length ≤ max as.length bs.length := by
    dsimp [cyFinal]; rw [subDirBits_def]
    split_ifs
    · simpa [max_comm] using length_subBitsAux_le bs as false
    · simpa using length_subBitsAux_le as bs false
  let S_p3 := Function.update (Function.update (Function.update (Function.update S₀
    (.reg r₁) []) (.reg r₂) []) .carry cyFinal) .tmpB bs.reverse
  have hB4 : auxSpaceS S_p3 ≤ auxSpaceS S₀ + max as.length bs.length := by
    have hsp3' := hsp3 k3 le_rfl _ hev3
    dsimp only [S_p3, cyFinal, lt, as, bs] at hsp3' ⊢
    exact hsp3'
  have h4R1 : S_p3 (.reg r₁) = [] := by
    have h12 : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .reg r₂ :=
      fun h ↦ hne (StreamStack.reg.inj h)
    dsimp only [S_p3]; simp [h12]
  have h4C : S_p3 .carry = (subDirBits (decide (compare a b == .lt))
      (encodeBinaryNat a) (encodeBinaryNat b) false).reverse := by
    dsimp only [S_p3, cyFinal, lt, as, bs]; simp
  obtain ⟨k4, hk4, v5, hev4, hv5st, hsp4⟩ := subAbs_phase4_correct spec pc r₁ r₂ hne upd hInstr
    v4 S_p3 a b hv4cmp hv4seen hv4cap h4R1 h4C
  have h4Len : (S_p3 .carry).length = cyFinal.length := by dsimp only [S_p3]; simp
  rw [h4Len] at hk4
  let S_p4 := Function.update (Function.update S_out (.reg r₂) []) .tmpB bs.reverse
  have h4Eq : Function.update (Function.update S_p3 .carry []) (.reg r₁)
      (encodeBinaryNat diff) = S_p4 := by
    dsimp only [S_p3, S_p4]
    funext k; cases k with
    | input | output | tmpA => simp [S_out]
    | carry => simp [S_out, hC0]
    | tmpB => simp [S_out]
    | reg r =>
      by_cases h1 : r = r₁
      · subst h1; simp [S_out, hne]
      · by_cases h2 : r = r₂
        · subst h2; simp [S_out, h1]
        · simp [S_out, h1, h2]
  rw [h4Eq] at hev4
  have hB5 : auxSpaceS S_p4 ≤ auxSpaceS S₀ + max as.length bs.length :=
    (hsp4 k4 le_rfl _ hev4).trans hB4
  obtain ⟨k5, hk5, opt5, hev5, hsp5⟩ := popTmpBToReg_correct spec pc ⟨5, by decide⟩
    (nextPC spec pc) r₂ h5Some h5Nil v5 S_p4 bs.reverse []
    (by dsimp only [S_p4]; simp)
    (by dsimp only [S_p4]; simp)
  have h5Eq : Function.update (Function.update S_p4 .tmpB []) (.reg r₂)
      (bs.reverse.reverse ++ []) = S_out := by
    dsimp only [S_p4, bs]
    funext k; cases k with
    | input | output | carry | tmpA => simp
    | tmpB => simp [S_out, hB0]
    | reg r =>
      by_cases h2 : r = r₂
      · subst h2; simp [S_out, hne.symm, hR2]
      · simp [h2]
  rw [h5Eq] at hev5
  obtain ⟨hev01, hsp01⟩ := iterate_stream_seq spec hev0 hsp0 hev1
    fun t ht c_t hct ↦ (hsp1 t ht c_t hct).trans hB1
  obtain ⟨hev02, hsp02⟩ := iterate_stream_seq spec hev01 hsp01 hev2
    fun t ht c_t hct ↦ (hsp2 t ht c_t hct).trans hB2
  obtain ⟨hev03, hsp03⟩ := iterate_stream_seq spec hev02 hsp02 hev3 hsp3
  obtain ⟨hev04, hsp04⟩ := iterate_stream_seq spec hev03 hsp03 hev4
    fun t ht c_t hct ↦ (hsp4 t ht c_t hct).trans hB4
  obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev04 hsp04 hev5
    fun t ht c_t hct ↦ (hsp5 t ht c_t hct).trans hB5
  refine ⟨k0 + k1 + k2 + k3 + k4 + k5, ?_, { v5 with optA := opt5 }, hev, ?_,
    fun t ht c_t hct ↦ ?_⟩
  · have hCyB : cyFinal.length ≤ as.length + bs.length :=
      hCyLen.trans (max_le (le_add_right le_rfl) (le_add_left le_rfl))
    simp only [List.length_reverse] at hk1 hk2 hk5
    dsimp only [as, bs] at hk0 hk1 hk2 hk3 hk4 hk5 h4Len hCyB ⊢; omega
  · rw [hv5st, hv4st]; dsimp only [v3, v2]; rw [hv1st]
  · have hmax := hsp t ht c_t hct; dsimp only [as, bs] at hmax ⊢; omega

end SubAbsCorrect

end Papers.arxiv_2501_01599
