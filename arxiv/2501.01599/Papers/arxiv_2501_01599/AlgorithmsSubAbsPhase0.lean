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
# Verification of `subAbs` Phase 0 and Stack-Difference Helper

This module proves `subAbs_phase0_correct` (MSB-first comparison with reversal into `tmpA` /
`tmpB`) and `auxSpaceS_diff_12CB` for `AlgorithmsSubAbsCorrect`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

section SubAbsPhase0

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

lemma subAbs_phase0_correct (pc : Fin spec.prog.length) (r₁ r₂ : Fin numRegs)
    (hne : r₁ ≠ r₂) (upd : spec.S → Ordering → Ordering → spec.S)
    (hInstr : spec.prog.get pc = .subAbs r₁ r₂ hne upd)
    (v₀ : SVar spec) (hCmp0 : v₀.cmp = .eq) (S₀ : SStk α numRegs) (a b : ℕ)
    (hR1 : S₀ (.reg r₁) = encodeBinaryNat a) (hR2 : S₀ (.reg r₂) = encodeBinaryNat b)
    (hA0 : S₀ .tmpA = []) (hB0 : S₀ .tmpB = []) :
    let as := encodeBinaryNat a
    let bs := encodeBinaryNat b
    let S₁ := Function.update (Function.update (Function.update (Function.update S₀
      (.reg r₁) []) (.reg r₂) []) .tmpA as.reverse) .tmpB bs.reverse
    ∃ k ≤ as.length + bs.length + 1, ∃ v₁,
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) =
        some ⟨some (.execSub pc ⟨1, by decide⟩), v₁, S₁⟩ ∧
      v₁.st = v₀.st ∧ v₁.cmp = compare a b ∧ v₁.borrow = false ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀) := by
  intro as bs S₁
  have hCmpEq : cmpBitsAux as bs .eq = compare a b := by
    rw [cmpBitsAux_encodeBinaryNat]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨0, by decide⟩) ∧
    c.var.st = v₀.st ∧
    cmpBitsAux (c.stk (.reg r₁)) (c.stk (.reg r₂)) c.var.cmp = compare a b ∧
    (c.stk (.reg r₁)).reverse ++ c.stk .tmpA = as.reverse ∧
    (c.stk (.reg r₂)).reverse ++ c.stk .tmpB = bs.reverse ∧
    (∀ k, k ≠ .reg r₁ → k ≠ .reg r₂ → k ≠ .tmpA → k ≠ .tmpB → c.stk k = S₀ k) ∧
    auxSpaceS c.stk ≤ auxSpaceS S₀
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨1, by decide⟩) ∧
    c.var.st = v₀.st ∧ c.var.cmp = compare a b ∧ c.var.borrow = false ∧ c.stk = S₁
  let meas : SCfg spec → ℕ := fun c ↦ (c.stk (.reg r₁)).length + (c.stk (.reg r₂)).length
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ auxSpaceS S₀ := fun _ h ↦ h.2.2.2.2.2.2
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ auxSpaceS S₀ := by
    intro c ⟨_, _, _, _, hS⟩
    rw [hS]; dsimp only [S₁]
    have h1 := auxSpaceS_update S₀ (.reg r₁) (by intro h; cases h) []
    have h2 := auxSpaceS_update (Function.update S₀ (.reg r₁) []) (.reg r₂)
      (by intro h; cases h) []
    have h3 := auxSpaceS_update (Function.update (Function.update S₀ (.reg r₁) [])
      (.reg r₂) []) .tmpA (by intro h; cases h) as.reverse
    have h4 := auxSpaceS_update (Function.update (Function.update (Function.update S₀
      (.reg r₁) []) (.reg r₂) []) .tmpA as.reverse) .tmpB (by intro h; cases h) bs.reverse
    have hne12 : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .reg r₂ :=
      fun h ↦ hne (StreamStack.reg.inj h)
    have hne1A : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .tmpA := by intro h; cases h
    have hne1B : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    have hne2A : (StreamStack.reg r₂ : StreamStack numRegs) ≠ .tmpA := by intro h; cases h
    have hne2B : (StreamStack.reg r₂ : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    have hneAB : (StreamStack.tmpA : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    rw [Function.update_of_ne hne12.symm] at h2
    rw [Function.update_of_ne hne2A.symm, Function.update_of_ne hne1A.symm] at h3
    rw [Function.update_of_ne hneAB.symm, Function.update_of_ne hne2B.symm,
      Function.update_of_ne hne1B.symm] at h4
    dsimp only [as, bs] at h1 h2 h3 h4 ⊢
    simp only [hR1, hR2, hA0, hB0, List.length_nil, List.length_reverse] at h1 h2 h3 h4
    omega
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hCmp, hCat1, hCat2, hOther, hSp⟩
    dsimp only at hl hvst hCmp hCat1 hCat2 hOther hSp; subst hl
    have hne12 : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .reg r₂ :=
      fun h ↦ hne (StreamStack.reg.inj h)
    have hne1A : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .tmpA := by intro h; cases h
    have hne1B : (StreamStack.reg r₁ : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    have hne2A : (StreamStack.reg r₂ : StreamStack numRegs) ≠ .tmpA := by intro h; cases h
    have hne2B : (StreamStack.reg r₂ : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    have hneAB : (StreamStack.tmpA : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
    cases hr1 : S (.reg r₁) with
    | nil =>
      cases hr2 : S (.reg r₂) with
      | nil =>
        right
        have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
            some ⟨some (.execSub pc ⟨1, by decide⟩),
              { v with optA := none, optB := none, borrow := false }, S⟩ := by
          rw [stream_step_eq]
          change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
          rw [execMicroSubStmt_subAbs _ hInstr]
          have hS1 : Function.update S (.reg r₁) [] = S := by rw [← hr1, Function.update_eq_self]
          have hS2 : Function.update S (.reg r₂) [] = S := by rw [← hr2, Function.update_eq_self]
          simp [TM2.stepAux, hr1, hr2, hS1, hS2]
        refine ⟨_, hst, rfl, hvst, ?_, rfl, ?_⟩
        · simpa [hr1, hr2, cmpBitsAux_nil_nil] using hCmp
        · funext k; cases k with
          | input => simp [S₁, hOther .input (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h) (by intro h; cases h)]
          | output => simp [S₁, hOther .output (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h) (by intro h; cases h)]
          | carry => simp [S₁, hOther .carry (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h) (by intro h; cases h)]
          | reg r =>
            by_cases h1 : r = r₁
            · subst h1; simp [S₁, hr1, hne12]
            · by_cases h2 : r = r₂
              · subst h2; simp [S₁, hr2]
              · simp [S₁, h1, h2, hOther (.reg r) (fun h ↦ h1 (StreamStack.reg.inj h))
                  (fun h ↦ h2 (StreamStack.reg.inj h)) (by intro h; cases h) (by intro h; cases h)]
          | tmpA => simpa [S₁, hr1, hne2A.symm, hne1A.symm] using hCat1
          | tmpB => simpa [S₁, hr2] using hCat2
      | cons y ys =>
        left
        have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
            some ⟨some (.execSub pc ⟨0, by decide⟩),
              { v with optA := none, optB := some y, cmp := .lt },
              Function.update (Function.update S (.reg r₂) ys) .tmpB (y :: S .tmpB)⟩ := by
          rw [stream_step_eq]
          change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
          rw [execMicroSubStmt_subAbs _ hInstr]
          have hS1 : Function.update S (.reg r₁) [] = S := by rw [← hr1, Function.update_eq_self]
          simp [TM2.stepAux, hr1, hr2, hS1]
        refine ⟨_, hst, ⟨rfl, hvst, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simpa [hr1, hr2, hne12, hne1B.symm, hne2B.symm, cmpBitsAux_nil_cons] using hCmp
        · simpa [hr1, hne12, hne1B] using hCat1
        · simpa [hr2, List.reverse_cons, List.append_assoc, hne2B] using hCat2
        · intro k hk1 hk2 hkA hkB; simp [hk2, hkB, hOther k hk1 hk2 hkA hkB]
        · dsimp only
          have h1 := auxSpaceS_update S (.reg r₂) (by intro h; cases h) ys
          have h2 := auxSpaceS_update (Function.update S (.reg r₂) ys) .tmpB (by intro h; cases h)
            (y :: S .tmpB)
          rw [hr2, List.length_cons] at h1
          rw [Function.update_of_ne hne2B.symm, List.length_cons] at h2
          omega
        · dsimp only [meas]
          simp [hr1, hr2, hne12, hne1B, hne2B]
    | cons x xs =>
      cases hr2 : S (.reg r₂) with
      | nil =>
        left
        have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
            some ⟨some (.execSub pc ⟨0, by decide⟩),
              { v with optA := some x, optB := none, cmp := .gt },
              Function.update (Function.update S (.reg r₁) xs) .tmpA (x :: S .tmpA)⟩ := by
          rw [stream_step_eq]
          change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
          rw [execMicroSubStmt_subAbs _ hInstr]
          have hS2' : Function.update S (.reg r₁) xs (.reg r₂) = [] := by
            rw [Function.update_of_ne hne12.symm, hr2]
          have hS2 : Function.update (Function.update S (.reg r₁) xs) (.reg r₂) [] =
              Function.update S (.reg r₁) xs := by
            rw [← hS2', Function.update_eq_self]
          simp [TM2.stepAux, hr1, hr2, Function.update_of_ne hne12.symm, hS2]
        refine ⟨_, hst, ⟨rfl, hvst, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simpa [hr1, hr2, hne1A.symm, hne2A.symm, hne12.symm, cmpBitsAux_cons_nil] using hCmp
        · simpa [hr1, List.reverse_cons, List.append_assoc, hne1A] using hCat1
        · simpa [hr2, hne12.symm, hne2A.symm] using hCat2
        · intro k hk1 hk2 hkA hkB; simp [hk1, hkA, hOther k hk1 hk2 hkA hkB]
        · dsimp only
          have h1 := auxSpaceS_update S (.reg r₁) (by intro h; cases h) xs
          have h2 := auxSpaceS_update (Function.update S (.reg r₁) xs) .tmpA (by intro h; cases h)
            (x :: S .tmpA)
          rw [hr1, List.length_cons] at h1
          rw [Function.update_of_ne hne1A.symm, List.length_cons] at h2
          omega
        · dsimp only [meas]
          simp [hr1, hr2, hne12.symm, hne1A]
      | cons y ys =>
        left
        let cmp' := if x == y then v.cmp else if x then .gt else .lt
        have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
            some ⟨some (.execSub pc ⟨0, by decide⟩),
              { v with optA := some x, optB := some y, cmp := cmp' },
              Function.update (Function.update (Function.update (Function.update S
                (.reg r₁) xs) (.reg r₂) ys) .tmpA (x :: S .tmpA)) .tmpB (y :: S .tmpB)⟩ := by
          rw [stream_step_eq]
          change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
          rw [execMicroSubStmt_subAbs _ hInstr]
          simp [TM2.stepAux, hr1, hr2, cmp', hne12.symm, hne1A.symm, hne2A.symm,
            hne1B.symm, hne2B.symm, hneAB.symm]
        refine ⟨_, hst, ⟨rfl, hvst, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simpa [hr1, hr2, hne12, cmpBitsAux_cons_cons, cmp'] using hCmp
        · simpa [hr1, List.reverse_cons, List.append_assoc, hne12, hne1A, hne1B] using hCat1
        · simpa [hr2, List.reverse_cons, List.append_assoc, hne2A, hne2B] using hCat2
        · intro k hk1 hk2 hkA hkB; simp [hk1, hk2, hkA, hkB, hOther k hk1 hk2 hkA hkB]
        · dsimp only
          have h1 := auxSpaceS_update S (.reg r₁) (by intro h; cases h) xs
          have h2 := auxSpaceS_update (Function.update S (.reg r₁) xs) (.reg r₂)
            (by intro h; cases h) ys
          have h3 := auxSpaceS_update (Function.update (Function.update S (.reg r₁) xs)
            (.reg r₂) ys) .tmpA (by intro h; cases h) (x :: S .tmpA)
          have h4 := auxSpaceS_update (Function.update (Function.update (Function.update S
            (.reg r₁) xs) (.reg r₂) ys) .tmpA (x :: S .tmpA)) .tmpB (by intro h; cases h)
            (y :: S .tmpB)
          rw [hr1, List.length_cons] at h1
          rw [Function.update_of_ne hne12.symm, hr2, List.length_cons] at h2
          rw [Function.update_of_ne hne2A.symm, Function.update_of_ne hne1A.symm,
            List.length_cons] at h3
          rw [Function.update_of_ne hneAB.symm, Function.update_of_ne hne2B.symm,
            Function.update_of_ne hne1B.symm, List.length_cons] at h4
          omega
        · change (Function.update (Function.update (Function.update (Function.update S
              (.reg r₁) xs) (.reg r₂) ys) .tmpA (x :: S .tmpA)) .tmpB (y :: S .tmpB)
              (.reg r₁)).length +
            (Function.update (Function.update (Function.update (Function.update S
              (.reg r₁) xs) (.reg r₂) ys) .tmpA (x :: S .tmpA)) .tmpB (y :: S .tmpB)
              (.reg r₂)).length <
              (S (.reg r₁)).length + (S (.reg r₂)).length
          simp [hr1, hr2, hne12, hne1A, hne1B, hne2B]; omega
  have hCmpInit : cmpBitsAux (S₀ (.reg r₁)) (S₀ (.reg r₂)) v₀.cmp = compare a b := by
    rw [hR1, hR2, hCmp0]; exact hCmpEq
  obtain ⟨k, hk, c', hev, ⟨hl', hvst', hcmp', hbr', hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep
      ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩
      ⟨rfl, rfl, hCmpInit, by dsimp only [as]; simp [hR1, hA0],
        by dsimp only [bs]; simp [hR2, hB0], fun _ _ _ _ _ ↦ rfl, le_rfl⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hvst' hcmp' hbr' hS'; subst hl' hS'
  exact ⟨k, by simpa [meas, hR1, hR2] using hk, v', hev, hvst', hcmp', hbr', hsp⟩

omit [Fintype α] in
lemma auxSpaceS_diff_12CB (S S₀ : SStk α numRegs) (r₁ r₂ : Fin numRegs) (hne : r₁ ≠ r₂)
    (hOther : ∀ k, k ≠ .reg r₁ → k ≠ .reg r₂ → k ≠ .carry → k ≠ .tmpB → S k = S₀ k) :
    auxSpaceS S + (S₀ (.reg r₁)).length + (S₀ (.reg r₂)).length + (S₀ .carry).length +
        (S₀ .tmpB).length =
      auxSpaceS S₀ + (S (.reg r₁)).length + (S (.reg r₂)).length + (S .carry).length +
        (S .tmpB).length := by
  have hS : ∑ r : Fin numRegs, (S (.reg r)).length =
      (S (.reg r₁)).length + (S (.reg r₂)).length +
        ((Finset.univ.erase r₁).erase r₂).sum (fun r ↦ (S (.reg r)).length) := by
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (S (.reg r)).length) (Finset.mem_univ r₁),
      ← Finset.add_sum_erase (Finset.univ.erase r₁) (fun r ↦ (S (.reg r)).length)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩)]
    omega
  have hS0 : ∑ r : Fin numRegs, (S₀ (.reg r)).length =
      (S₀ (.reg r₁)).length + (S₀ (.reg r₂)).length +
        ((Finset.univ.erase r₁).erase r₂).sum (fun r ↦ (S₀ (.reg r)).length) := by
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (S₀ (.reg r)).length) (Finset.mem_univ r₁),
      ← Finset.add_sum_erase (Finset.univ.erase r₁) (fun r ↦ (S₀ (.reg r)).length)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩)]
    omega
  have hSumEq : ((Finset.univ.erase r₁).erase r₂).sum (fun r ↦ (S (.reg r)).length) =
      ((Finset.univ.erase r₁).erase r₂).sum (fun r ↦ (S₀ (.reg r)).length) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr2 : r ≠ r₂ := (Finset.mem_erase.mp hr).1
    have hr1 : r ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [hOther (.reg r) (fun h ↦ hr1 (StreamStack.reg.inj h))
      (fun h ↦ hr2 (StreamStack.reg.inj h)) (by intro h; cases h) (by intro h; cases h)]
  have hOut : S .output = S₀ .output :=
    hOther .output (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h)
  have hTmpA : S .tmpA = S₀ .tmpA :=
    hOther .tmpA (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h)
  simp only [auxSpaceS_def, hOut, hTmpA, hS, hS0, hSumEq]
  omega

end SubAbsPhase0

end Papers.arxiv_2501_01599
