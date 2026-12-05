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
# Verification of `copyToOut` and `emitOut` Micro-Instructions

This module defines `evalSpec` and verifies `exec_copyToOut_correct` and `exec_emitOut_correct`
for `execMicroSubStmt` on `StreamSpec.toFinTM2`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

/-- Pure mathematical output bit-list computed by `spec : StreamSpec α numRegs` on input `L`. -/
def evalSpec {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)
    (L : List α) : List Bool :=
  let scanRes := evalScan spec L spec.initS (fun _ ↦ 0)
  (evalProg spec.prog ⟨scanRes.1, scanRes.2, []⟩).out

theorem evalSpec_def {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)
    (L : List α) :
    evalSpec spec L =
      (evalProg spec.prog ⟨(evalScan spec L spec.initS (fun _ ↦ 0)).1,
        (evalScan spec L spec.initS (fun _ ↦ 0)).2, []⟩).out := rfl

section CopyEmitProofs

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

lemma exec_copyToOut_correct (pc : Fin spec.prog.length) (r : Fin numRegs)
    (hInstr : spec.prog.get pc = .copyToOut r)
    (v₀ : SVar spec) (S₀ : SStk α numRegs) (a : ℕ)
    (hReg : S₀ (.reg r) = encodeBinaryNat a) (hA0 : S₀ .tmpA = []) :
    let as := encodeBinaryNat a
    let S_out := Function.update S₀ .output (as ++ S₀ .output)
    ∃ k ≤ 2 * as.length + 2, ∃ v',
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) =
        some ⟨some (nextPC spec pc), v', S_out⟩ ∧
      v'.st = v₀.st ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀ + as.length) := by
  intro as S_out
  have hneRA : (StreamStack.reg r : StreamStack numRegs) ≠ .tmpA := by intro h; cases h
  have hneAO : (StreamStack.tmpA : StreamStack numRegs) ≠ .output := by intro h; cases h
  have hneRO : (StreamStack.reg r : StreamStack numRegs) ≠ .output := by intro h; cases h
  let S₁ := Function.update (Function.update S₀ (.reg r) []) .tmpA as.reverse
  let P0 : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨0, by decide⟩) ∧
    c.var.st = v₀.st ∧
    (c.stk (.reg r)).reverse ++ c.stk .tmpA = as.reverse ∧
    (∀ k ≠ .reg r, k ≠ .tmpA → c.stk k = S₀ k) ∧
    auxSpaceS c.stk ≤ auxSpaceS S₀
  let Q0 : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨1, by decide⟩) ∧ c.var.st = v₀.st ∧ c.stk = S₁
  let meas0 : SCfg spec → ℕ := fun c ↦ (c.stk (.reg r)).length
  have hSpaceP0 : ∀ c, P0 c → auxSpaceS c.stk ≤ auxSpaceS S₀ := fun _ h ↦ h.2.2.2.2
  have hSpaceQ0 : ∀ c, Q0 c → auxSpaceS c.stk ≤ auxSpaceS S₀ := by
    intro c ⟨_, _, hS⟩
    rw [hS]; dsimp only [S₁]
    have h1 := auxSpaceS_update S₀ (.reg r) (by intro h; cases h) []
    have h2 := auxSpaceS_update (Function.update S₀ (.reg r) []) .tmpA
      (by intro h; cases h) as.reverse
    rw [hReg, List.length_nil] at h1
    rw [Function.update_of_ne hneRA.symm, hA0, List.length_nil, List.length_reverse] at h2
    dsimp only [as] at h1 h2 ⊢; omega
  have hStep0 : ∀ c, P0 c →
      (∃ c', streamStep spec c = some c' ∧ P0 c' ∧ meas0 c' < meas0 c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q0 c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hCat, hOther, hSp⟩
    dsimp only at hl hvst hCat hOther hSp; subst hl
    cases hR : S (.reg r) with
    | nil =>
      right
      have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨1, by decide⟩), { v with optA := none }, S⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
        rw [execMicroSubStmt_copyToOut _ hInstr]
        have hSR : Function.update S (.reg r) [] = S := by rw [← hR, Function.update_eq_self]
        simp [TM2.stepAux, hR, hSR]
      refine ⟨_, hst, rfl, hvst, ?_⟩
      funext k; cases k with
      | input => simp [S₁, hOther .input (by intro h; cases h) (by intro h; cases h)]
      | output => simp [S₁, hOther .output (by intro h; cases h) (by intro h; cases h)]
      | carry => simp [S₁, hOther .carry (by intro h; cases h) (by intro h; cases h)]
      | tmpB => simp [S₁, hOther .tmpB (by intro h; cases h) (by intro h; cases h)]
      | tmpA => simpa [S₁, hR] using hCat
      | reg r' =>
        by_cases hr : r' = r
        · subst hr; simp [S₁, hR, hneRA]
        · simp [S₁, hr, hOther (.reg r') (fun h ↦ hr (StreamStack.reg.inj h)) (by intro h; cases h)]
    | cons b bs =>
      left
      let S' := Function.update (Function.update S (.reg r) bs) .tmpA (b :: S .tmpA)
      have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨0, by decide⟩), { v with optA := some b }, S'⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
        rw [execMicroSubStmt_copyToOut _ hInstr]
        simp [TM2.stepAux, hR, S']
      refine ⟨_, hst, ⟨rfl, hvst, ?_, ?_, ?_⟩, ?_⟩
      · simpa [S', hR, hneRA, List.reverse_cons, List.append_assoc] using hCat
      · intro k hkR hkA; simp [S', hkR, hkA, hOther k hkR hkA]
      · dsimp only
        have h1 := auxSpaceS_update S (.reg r) (by intro h; cases h) bs
        have h2 := auxSpaceS_update (Function.update S (.reg r) bs) .tmpA
          (by intro h; cases h) (b :: S .tmpA)
        rw [hR, List.length_cons] at h1
        rw [Function.update_of_ne hneRA.symm, List.length_cons] at h2
        change auxSpaceS S' ≤ auxSpaceS S₀; dsimp only [S']; omega
      · dsimp only [meas0, S']
        rw [Function.update_of_ne hneRA, Function.update_self, hR]; simp
  obtain ⟨k0, hk0, c0, hev0, ⟨hl0, hv0st, hS0⟩, hsp0⟩ :=
    iterate_stream_while spec hSpaceP0 hSpaceQ0 hStep0
      ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩
      ⟨rfl, rfl, by dsimp only [as]; simp [hReg, hA0], fun _ _ _ ↦ rfl, le_rfl⟩
  rcases c0 with ⟨l0, v1, S1⟩; dsimp only at hl0 hv0st hS0; subst hl0 hS0
  have hS1Le : auxSpaceS S₁ ≤ auxSpaceS S₀ := hsp0 k0 le_rfl _ hev0
  let P1 : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨1, by decide⟩) ∧
    c.var.st = v1.st ∧
    (c.stk .tmpA).reverse ++ c.stk (.reg r) = as ∧
    (c.stk .tmpA).reverse ++ c.stk .output = as ++ S₀ .output ∧
    (∀ k, k ≠ .tmpA → k ≠ .reg r → k ≠ .output → c.stk k = S₁ k) ∧
    auxSpaceS c.stk + (c.stk .tmpA).length ≤ auxSpaceS S₀ + as.length
  let Q1 : SCfg spec → Prop := fun c ↦
    c.l = some (nextPC spec pc) ∧ c.var.st = v1.st ∧ c.stk = S_out
  let meas1 : SCfg spec → ℕ := fun c ↦ (c.stk .tmpA).length
  have hSpaceP1 : ∀ c, P1 c → auxSpaceS c.stk ≤ auxSpaceS S₀ + as.length := by
    intro c h; have := h.2.2.2.2.2; omega
  have hSpaceQ1 : ∀ c, Q1 c → auxSpaceS c.stk ≤ auxSpaceS S₀ + as.length := by
    intro c ⟨_, _, hS⟩
    have h1 := auxSpaceS_update S₀ .output (by intro h; cases h) (as ++ S₀ .output)
    dsimp only [S_out] at hS
    rw [← hS, List.length_append] at h1; omega
  have hStep1 : ∀ c, P1 c →
      (∃ c', streamStep spec c = some c' ∧ P1 c' ∧ meas1 c' < meas1 c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q1 c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hCatR, hCatO, hOther, hSp⟩
    dsimp only at hl hvst hCatR hCatO hOther hSp; subst hl
    cases hA : S .tmpA with
    | nil =>
      right
      have hst : streamStep spec ⟨some (.execSub pc ⟨1, by decide⟩), v, S⟩ =
          some ⟨some (nextPC spec pc), { v with optA := none }, S⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨1, by decide⟩) v S) = _
        rw [execMicroSubStmt_copyToOut _ hInstr]
        have hSA : Function.update S .tmpA [] = S := by rw [← hA, Function.update_eq_self]
        simp [TM2.stepAux, hA, hSA]
      refine ⟨_, hst, rfl, hvst, ?_⟩
      funext k; cases k with
      | input => simp [S_out, S₁, hOther .input (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h)]
      | carry => simp [S_out, S₁, hOther .carry (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h)]
      | tmpB => simp [S_out, S₁, hOther .tmpB (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h)]
      | tmpA => simp [S_out, hA, hA0]
      | output => simpa [S_out, hA] using hCatO
      | reg r' =>
        by_cases hr : r' = r
        · subst hr; simpa [S_out, hA, hReg] using hCatR
        · simp [S_out, S₁, hr, hOther (.reg r') (by intro h; cases h)
            (fun h ↦ hr (StreamStack.reg.inj h)) (by intro h; cases h)]
    | cons b bs =>
      left
      let S' := Function.update (Function.update (Function.update S .tmpA bs)
        .output (b :: S .output)) (.reg r) (b :: S (.reg r))
      have hst : streamStep spec ⟨some (.execSub pc ⟨1, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨1, by decide⟩), { v with optA := some b }, S'⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨1, by decide⟩) v S) = _
        rw [execMicroSubStmt_copyToOut _ hInstr]
        simp [TM2.stepAux, hA, S']
      refine ⟨_, hst, ⟨rfl, hvst, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [S', hA, hneRA.symm, List.reverse_cons, List.append_assoc] using hCatR
      · simpa [S', hA, hneRO.symm, hneAO.symm, List.reverse_cons, List.append_assoc] using hCatO
      · intro k hkA hkR hkO; simp [S', hkA, hkR, hkO, hOther k hkA hkR hkO]
      · dsimp only
        have h1 := auxSpaceS_update S .tmpA (by intro h; cases h) bs
        have h2 := auxSpaceS_update (Function.update S .tmpA bs) .output
          (by intro h; cases h) (b :: S .output)
        have h3 := auxSpaceS_update (Function.update (Function.update S .tmpA bs) .output
          (b :: S .output)) (.reg r) (by intro h; cases h) (b :: S (.reg r))
        rw [hA, List.length_cons] at h1 hSp
        rw [Function.update_of_ne hneAO.symm, List.length_cons] at h2
        rw [Function.update_of_ne hneRO, Function.update_of_ne hneRA, List.length_cons] at h3
        have hSA : S' .tmpA = bs := by simp [S', hneRA.symm, hneAO]
        change auxSpaceS S' + (S' .tmpA).length ≤ auxSpaceS S₀ + as.length
        rw [hSA]; dsimp only [S']; omega
      · dsimp only [meas1, S']
        rw [Function.update_of_ne hneRA.symm, Function.update_of_ne hneAO, Function.update_self, hA]
        simp
  have hS1R : S₁ (.reg r) = [] := by simp [S₁, hneRA]
  have hS1O : S₁ .output = S₀ .output := by simp [S₁]
  have hS1A : S₁ .tmpA = as.reverse := by simp [S₁]
  obtain ⟨k1, hk1, c1, hev1, ⟨hl1, hv1st, hS1'⟩, hsp1⟩ :=
    iterate_stream_while spec hSpaceP1 hSpaceQ1 hStep1
      ⟨some (.execSub pc ⟨1, by decide⟩), v1, S₁⟩
      ⟨rfl, rfl, by simp [hS1A, hS1R], by simp [hS1A, hS1O], fun _ _ _ _ ↦ rfl, by
        dsimp only; rw [hS1A, List.length_reverse]; omega⟩
  rcases c1 with ⟨l1, v2, S2⟩; dsimp only at hl1 hv1st hS1'; subst hl1 hS1'
  have hsp0' : ∀ t ≤ k0, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t]
        (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
      auxSpaceS c_t.stk ≤ auxSpaceS S₀ + as.length := fun t ht c_t hct ↦
    (hsp0 t ht c_t hct).trans (Nat.le_add_right _ _)
  obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev0 hsp0' hev1 hsp1
  have hk0' : k0 ≤ as.length + 1 := by simpa [meas0, hReg] using hk0
  have hk1' : k1 ≤ as.length + 1 := by simpa [meas1, hS1A] using hk1
  refine ⟨k0 + k1, by omega, v2, hev, hv1st.trans hv0st, fun t ht c_t hct ↦ ?_⟩
  have hmax := hsp t ht c_t hct; rwa [max_self] at hmax

lemma exec_emitOut_correct (pc : Fin spec.prog.length)
    (bits : spec.S → List Bool) (hLen : ∀ s, (bits s).length ≤ spec.maxOut)
    (hInstr : spec.prog.get pc = .emitOut bits hLen)
    (v₀ : SVar spec) (hIdx0 : v₀.outIdx.val = 0) (S₀ : SStk α numRegs) :
    let L := bits v₀.st
    let S_out := Function.update S₀ .output (L ++ S₀ .output)
    ∃ k ≤ spec.maxOut + 1, ∃ v',
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) =
        some ⟨some (nextPC spec pc), v', S_out⟩ ∧
      v'.st = v₀.st ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀ + spec.maxOut) := by
  intro L S_out
  have hLen0 : L.length ≤ spec.maxOut := hLen v₀.st
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨0, by decide⟩) ∧
    c.var.st = v₀.st ∧ c.var.outIdx.val ≤ L.length ∧
    c.stk .output = L.drop (L.length - c.var.outIdx.val) ++ S₀ .output ∧
    (∀ k ≠ .output, c.stk k = S₀ k) ∧
    auxSpaceS c.stk ≤ auxSpaceS S₀ + c.var.outIdx.val
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some (nextPC spec pc) ∧ c.var.st = v₀.st ∧ c.stk = S_out
  let meas : SCfg spec → ℕ := fun c ↦ L.length - c.var.outIdx.val
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ auxSpaceS S₀ + spec.maxOut := by
    intro c ⟨_, _, hle, _, _, hsp⟩; omega
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ auxSpaceS S₀ + spec.maxOut := by
    intro c ⟨_, _, hS⟩
    have h1 := auxSpaceS_update S₀ .output (by intro h; cases h) (L ++ S₀ .output)
    dsimp only [S_out] at hS
    rw [← hS, List.length_append] at h1; omega
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, hvst, hle, hOut, hOther, hSp⟩
    dsimp only at hl hvst hle hOut hOther hSp; subst hl
    by_cases hlt : v.outIdx.val < L.length
    · left
      let b := L.getD (L.length - 1 - v.outIdx.val) false
      let outIdx' : Fin (spec.maxOut + 1) :=
        ⟨min (v.outIdx.val + 1) spec.maxOut, Nat.lt_succ_of_le (min_le_right _ _)⟩
      have hMin : outIdx'.val = v.outIdx.val + 1 := by
        dsimp [outIdx']; omega
      let S' := Function.update S .output (b :: S .output)
      have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
          some ⟨some (.execSub pc ⟨0, by decide⟩), { v with outIdx := outIdx' }, S'⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
        rw [execMicroSubStmt_emitOut _ hInstr]
        simp [TM2.stepAux, hvst, L, hlt, b, outIdx', S']
      have hDropStep : b :: L.drop (L.length - v.outIdx.val) =
          L.drop (L.length - (v.outIdx.val + 1)) := by
        have hj : L.length - (v.outIdx.val + 1) < L.length := by omega
        have hb : b = L[L.length - (v.outIdx.val + 1)] := by
          dsimp [b]
          rw [show L.length - 1 - v.outIdx.val = L.length - (v.outIdx.val + 1) by omega,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        rw [hb, show L.length - v.outIdx.val = L.length - (v.outIdx.val + 1) + 1 by omega,
          ← List.drop_eq_getElem_cons hj]
      refine ⟨_, hst, ⟨rfl, hvst, by rw [hMin]; omega, ?_, ?_, ?_⟩, ?_⟩
      · have hSO : S' .output = b :: S .output := by simp [S']
        dsimp only; rw [hMin, hSO, hOut, ← List.cons_append, hDropStep]
      · intro k hk; simp [S', hk, hOther k hk]
      · dsimp only
        have h1 := auxSpaceS_update S .output (by intro h; cases h) (b :: S .output)
        simp only [List.length_cons] at h1
        rw [hMin]; dsimp only [S']; omega
      · dsimp only [meas]; rw [hMin]; omega
    · right
      have hEq : v.outIdx.val = L.length := by omega
      have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), v, S⟩ =
          some ⟨some (nextPC spec pc), v, S⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) v S) = _
        rw [execMicroSubStmt_emitOut _ hInstr]
        simp [TM2.stepAux, hvst, L, hlt]
      refine ⟨_, hst, rfl, hvst, ?_⟩
      funext k; by_cases hk : k = .output
      · subst hk; simp [S_out, hOut, hEq]
      · simp [S_out, hk, hOther k hk]
  obtain ⟨k, hk, c', hev, ⟨hl', hvst', hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep
      ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩
      ⟨rfl, rfl, by rw [hIdx0]; exact Nat.zero_le _, by simp [hIdx0], fun _ _ ↦ rfl,
        by rw [hIdx0]; exact Nat.le_add_right _ _⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hvst' hS'; subst hl' hS'
  exact ⟨k, by dsimp only [meas] at hk; omega, v', hev, hvst', hsp⟩

end CopyEmitProofs

end Papers.arxiv_2501_01599
