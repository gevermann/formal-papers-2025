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

public import Papers.arxiv_2501_01599.AlgorithmsScanProofs
import Mathlib.Tactic.Ring

/-!
# Verification of `loadConst` and `subAbs` Micro-Instructions

This module verifies `exec_loadConst_correct` and `exec_subAbs_correct` for
`execMicroSubStmt`, along with stack-update space helpers `auxSpaceS_update` and
`popTmpAToReg_correct` / `popTmpBToReg_correct`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

section SubAbsProofs

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

omit [Fintype α] in
lemma auxSpaceS_update (S : SStk α numRegs) (k : StreamStack numRegs) (hk : k ≠ .input)
    (xs : List (streamΓ α numRegs k)) :
    auxSpaceS (Function.update S k xs) + (S k).length = auxSpaceS S + xs.length := by
  cases k with
  | input => exact absurd rfl hk
  | output =>
    have hsum : ∑ r : Fin numRegs, (Function.update S .output xs (.reg r)).length =
        ∑ r : Fin numRegs, (S (.reg r)).length :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Function.update_of_ne (by intro h; cases h)]
    rw [auxSpaceS_def, auxSpaceS_def, Function.update_self,
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h), hsum]
    omega
  | carry =>
    have hsum : ∑ r : Fin numRegs, (Function.update S .carry xs (.reg r)).length =
        ∑ r : Fin numRegs, (S (.reg r)).length :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Function.update_of_ne (by intro h; cases h)]
    rw [auxSpaceS_def, auxSpaceS_def, Function.update_self,
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h), hsum]
    omega
  | tmpA =>
    have hsum : ∑ r : Fin numRegs, (Function.update S .tmpA xs (.reg r)).length =
        ∑ r : Fin numRegs, (S (.reg r)).length :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Function.update_of_ne (by intro h; cases h)]
    rw [auxSpaceS_def, auxSpaceS_def, Function.update_self,
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h), hsum]
    omega
  | tmpB =>
    have hsum : ∑ r : Fin numRegs, (Function.update S .tmpB xs (.reg r)).length =
        ∑ r : Fin numRegs, (S (.reg r)).length :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Function.update_of_ne (by intro h; cases h)]
    rw [auxSpaceS_def, auxSpaceS_def, Function.update_self,
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h), hsum]
    omega
  | reg r₀ =>
    have hsum : ∑ r : Fin numRegs, (Function.update S (.reg r₀) xs (.reg r)).length +
        (S (.reg r₀)).length =
        (∑ r : Fin numRegs, (S (.reg r)).length) + xs.length := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
        ← Finset.add_sum_erase Finset.univ (fun r ↦ (S (.reg r)).length) (Finset.mem_univ r₀)]
      simp only [Function.update_self]
      have hcongr : (Finset.univ.erase r₀).sum
          (fun r ↦ (Function.update S (.reg r₀) xs (.reg r)).length) =
          (Finset.univ.erase r₀).sum (fun r ↦ (S (.reg r)).length) :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [Function.update_of_ne (fun h ↦ Finset.ne_of_mem_erase hr (StreamStack.reg.inj h))]
      rw [hcongr]; omega
    rw [auxSpaceS_def, auxSpaceS_def,
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h),
      Function.update_of_ne (by intro h; cases h)]
    omega

/-- Generic reversal loop popping `tmpA` into `reg r` and jumping to `nextLbl`. -/
lemma popTmpAToReg_correct (pc : Fin spec.prog.length) (ph : Fin 8)
    (nextLbl : SLabel spec) (r : Fin numRegs)
    (hStepSome : ∀ (v : SVar spec) (S : SStk α numRegs) (b : Bool) (bs : List Bool),
      S .tmpA = b :: bs →
      streamStep spec ⟨some (.execSub pc ph), v, S⟩ =
        some ⟨some (.execSub pc ph), { v with optA := some b },
          Function.update (Function.update S .tmpA bs) (.reg r) (b :: S (.reg r))⟩)
    (hStepNil : ∀ (v : SVar spec) (S : SStk α numRegs),
      S .tmpA = [] →
      streamStep spec ⟨some (.execSub pc ph), v, S⟩ =
        some ⟨some nextLbl, { v with optA := none }, S⟩)
    (v₀ : SVar spec) (S₀ : SStk α numRegs) (xs ys₀ : List Bool)
    (hSrc : S₀ .tmpA = xs) (hDst : S₀ (.reg r) = ys₀) :
    ∃ k ≤ xs.length + 1, ∃ opt,
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ph), v₀, S₀⟩) =
        some ⟨some nextLbl, { v₀ with optA := opt },
          Function.update (Function.update S₀ .tmpA []) (.reg r) (xs.reverse ++ ys₀)⟩ ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t] (some ⟨some (.execSub pc ph), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀) := by
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ph) ∧ (∃ opt, c.var = { v₀ with optA := opt }) ∧
    (∀ k ≠ .tmpA, k ≠ .reg r → c.stk k = S₀ k) ∧
    (c.stk .tmpA).reverse ++ c.stk (.reg r) = xs.reverse ++ ys₀ ∧
    auxSpaceS c.stk ≤ auxSpaceS S₀
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some nextLbl ∧ (∃ opt, c.var = { v₀ with optA := opt }) ∧
    c.stk = Function.update (Function.update S₀ .tmpA []) (.reg r) (xs.reverse ++ ys₀) ∧
    auxSpaceS c.stk ≤ auxSpaceS S₀
  let meas : SCfg spec → ℕ := fun c ↦ (c.stk .tmpA).length
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ auxSpaceS S₀ := fun _ h ↦ h.2.2.2.2
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ auxSpaceS S₀ := fun _ h ↦ h.2.2.2
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, ⟨opt, hv⟩, hOther, hCat, hSp⟩
    dsimp only at hl hv hOther hCat hSp; subst hl hv
    cases hA : S .tmpA with
    | nil =>
      right
      have hEq : S =
          Function.update (Function.update S₀ .tmpA []) (.reg r) (xs.reverse ++ ys₀) := by
        funext k; cases k with
        | input => simp [hOther .input (by intro h; cases h) (by intro h; cases h)]
        | output => simp [hOther .output (by intro h; cases h) (by intro h; cases h)]
        | carry => simp [hOther .carry (by intro h; cases h) (by intro h; cases h)]
        | tmpB => simp [hOther .tmpB (by intro h; cases h) (by intro h; cases h)]
        | tmpA => simp [hA]
        | reg r' =>
          by_cases hr : r' = r
          · subst hr; simpa [hA] using hCat
          · simp [hr, hOther (.reg r') (by intro h; cases h) (by intro h; cases h; exact hr rfl)]
      refine ⟨_, hStepNil _ S hA, rfl, ⟨none, rfl⟩, hEq, hEq ▸ hSp⟩
    | cons b bs =>
      left
      refine ⟨_, hStepSome _ S b bs hA, ?_, ?_⟩
      · refine ⟨rfl, ⟨some b, rfl⟩, ?_, ?_, ?_⟩
        · intro k hk1 hk2; simp [hk1, hk2, hOther k hk1 hk2]
        · dsimp only
          have hne : (StreamStack.tmpA : StreamStack numRegs) ≠ .reg r := by intro h; cases h
          rw [Function.update_self, Function.update_of_ne hne, Function.update_self]
          simpa [hA, List.reverse_cons, List.append_assoc] using hCat
        · dsimp only
          have h1 := auxSpaceS_update S .tmpA (by intro h; cases h) bs
          have h2 := auxSpaceS_update (Function.update S .tmpA bs) (.reg r)
            (by intro h; cases h) (b :: S (.reg r))
          have hne : (StreamStack.reg r : StreamStack numRegs) ≠ .tmpA := by intro h; cases h
          rw [Function.update_of_ne hne] at h2
          rw [hA, List.length_cons] at h1
          simp only [List.length_cons] at h2
          omega
      · dsimp only [meas]
        have hne : (StreamStack.tmpA : StreamStack numRegs) ≠ .reg r := by intro h; cases h
        rw [Function.update_of_ne hne, Function.update_self, hA]; simp
  obtain ⟨k, hk, c', hev, ⟨hl', ⟨opt, hv'⟩, hS', _⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep ⟨some (.execSub pc ph), v₀, S₀⟩
      ⟨rfl, ⟨v₀.optA, by cases v₀; rfl⟩, fun _ _ _ ↦ rfl, by simp [hSrc, hDst], le_rfl⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hv' hS'; subst hl' hv' hS'
  exact ⟨k, by simpa [meas, hSrc] using hk, opt, hev, hsp⟩

/-- Generic reversal loop popping `tmpB` into `reg r` and jumping to `nextLbl`. -/
lemma popTmpBToReg_correct (pc : Fin spec.prog.length) (ph : Fin 8)
    (nextLbl : SLabel spec) (r : Fin numRegs)
    (hStepSome : ∀ (v : SVar spec) (S : SStk α numRegs) (b : Bool) (bs : List Bool),
      S .tmpB = b :: bs →
      streamStep spec ⟨some (.execSub pc ph), v, S⟩ =
        some ⟨some (.execSub pc ph), { v with optA := some b },
          Function.update (Function.update S .tmpB bs) (.reg r) (b :: S (.reg r))⟩)
    (hStepNil : ∀ (v : SVar spec) (S : SStk α numRegs),
      S .tmpB = [] →
      streamStep spec ⟨some (.execSub pc ph), v, S⟩ =
        some ⟨some nextLbl, { v with optA := none }, S⟩)
    (v₀ : SVar spec) (S₀ : SStk α numRegs) (xs ys₀ : List Bool)
    (hSrc : S₀ .tmpB = xs) (hDst : S₀ (.reg r) = ys₀) :
    ∃ k ≤ xs.length + 1, ∃ opt,
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ph), v₀, S₀⟩) =
        some ⟨some nextLbl, { v₀ with optA := opt },
          Function.update (Function.update S₀ .tmpB []) (.reg r) (xs.reverse ++ ys₀)⟩ ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t] (some ⟨some (.execSub pc ph), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀) := by
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ph) ∧ (∃ opt, c.var = { v₀ with optA := opt }) ∧
    (∀ k ≠ .tmpB, k ≠ .reg r → c.stk k = S₀ k) ∧
    (c.stk .tmpB).reverse ++ c.stk (.reg r) = xs.reverse ++ ys₀ ∧
    auxSpaceS c.stk ≤ auxSpaceS S₀
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some nextLbl ∧ (∃ opt, c.var = { v₀ with optA := opt }) ∧
    c.stk = Function.update (Function.update S₀ .tmpB []) (.reg r) (xs.reverse ++ ys₀) ∧
    auxSpaceS c.stk ≤ auxSpaceS S₀
  let meas : SCfg spec → ℕ := fun c ↦ (c.stk .tmpB).length
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ auxSpaceS S₀ := fun _ h ↦ h.2.2.2.2
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ auxSpaceS S₀ := fun _ h ↦ h.2.2.2
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, ⟨opt, hv⟩, hOther, hCat, hSp⟩
    dsimp only at hl hv hOther hCat hSp; subst hl hv
    cases hB : S .tmpB with
    | nil =>
      right
      have hEq : S =
          Function.update (Function.update S₀ .tmpB []) (.reg r) (xs.reverse ++ ys₀) := by
        funext k; cases k with
        | input => simp [hOther .input (by intro h; cases h) (by intro h; cases h)]
        | output => simp [hOther .output (by intro h; cases h) (by intro h; cases h)]
        | carry => simp [hOther .carry (by intro h; cases h) (by intro h; cases h)]
        | tmpA => simp [hOther .tmpA (by intro h; cases h) (by intro h; cases h)]
        | tmpB => simp [hB]
        | reg r' =>
          by_cases hr : r' = r
          · subst hr; simpa [hB] using hCat
          · simp [hr, hOther (.reg r') (by intro h; cases h) (by intro h; cases h; exact hr rfl)]
      refine ⟨_, hStepNil _ S hB, rfl, ⟨none, rfl⟩, hEq, hEq ▸ hSp⟩
    | cons b bs =>
      left
      refine ⟨_, hStepSome _ S b bs hB, ?_, ?_⟩
      · refine ⟨rfl, ⟨some b, rfl⟩, ?_, ?_, ?_⟩
        · intro k hk1 hk2; simp [hk1, hk2, hOther k hk1 hk2]
        · dsimp only
          have hne : (StreamStack.tmpB : StreamStack numRegs) ≠ .reg r := by intro h; cases h
          rw [Function.update_self, Function.update_of_ne hne, Function.update_self]
          simpa [hB, List.reverse_cons, List.append_assoc] using hCat
        · dsimp only
          have h1 := auxSpaceS_update S .tmpB (by intro h; cases h) bs
          have h2 := auxSpaceS_update (Function.update S .tmpB bs) (.reg r)
            (by intro h; cases h) (b :: S (.reg r))
          have hne : (StreamStack.reg r : StreamStack numRegs) ≠ .tmpB := by intro h; cases h
          rw [Function.update_of_ne hne] at h2
          rw [hB, List.length_cons] at h1
          simp only [List.length_cons] at h2
          omega
      · dsimp only [meas]
        have hne : (StreamStack.tmpB : StreamStack numRegs) ≠ .reg r := by intro h; cases h
        rw [Function.update_of_ne hne, Function.update_self, hB]; simp
  obtain ⟨k, hk, c', hev, ⟨hl', ⟨opt, hv'⟩, hS', _⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep ⟨some (.execSub pc ph), v₀, S₀⟩
      ⟨rfl, ⟨v₀.optA, by cases v₀; rfl⟩, fun _ _ _ ↦ rfl, by simp [hSrc, hDst], le_rfl⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hv' hS'; subst hl' hv' hS'
  exact ⟨k, by simpa [meas, hSrc] using hk, opt, hev, hsp⟩

/-- Verification of `MicroInstr.loadConst`: empties `reg r`, pushes `bits`, reaches `nextPC`. -/
lemma exec_loadConst_correct (pc : Fin spec.prog.length) (r : Fin numRegs)
    (bits : List Bool) (hCanon : stripTrailingFalse bits = bits)
    (hInstr : spec.prog.get pc = .loadConst r bits hCanon)
    (v₀ : SVar spec) (S₀ : SStk α numRegs) (a : ℕ)
    (hReg : S₀ (.reg r) = encodeBinaryNat a) :
    let S₁ := Function.update S₀ (.reg r) (encodeBinaryNat (natOfBits bits))
    ∃ k ≤ (encodeBinaryNat a).length + 1, ∃ v',
      (flip bind (streamStep spec))^[k] (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) =
        some ⟨some (nextPC spec pc), v', S₁⟩ ∧
      v'.st = v₀.st ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀ + bits.length) := by
  intro S₁
  have hBitsEq : bits = encodeBinaryNat (natOfBits bits) :=
    hCanon.symm.trans (stripTrailingFalse_eq_encodeBinaryNat bits)
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.execSub pc ⟨0, by decide⟩) ∧
    (∃ opt, c.var = { v₀ with optA := opt }) ∧
    (∀ k ≠ .reg r, c.stk k = S₀ k) ∧
    auxSpaceS c.stk ≤ auxSpaceS S₀
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some (nextPC spec pc) ∧
    (∃ opt, c.var = { v₀ with optA := opt }) ∧
    c.stk = S₁
  let meas : SCfg spec → ℕ := fun c ↦ (c.stk (.reg r)).length
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ auxSpaceS S₀ + bits.length :=
    fun c h ↦ h.2.2.2.trans (Nat.le_add_right _ _)
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ auxSpaceS S₀ + bits.length := by
    intro c ⟨_, _, hS⟩
    rw [hS]
    have h1 := auxSpaceS_update S₀ (.reg r) (by intro h; cases h)
      (encodeBinaryNat (natOfBits bits))
    have hlen : (encodeBinaryNat (natOfBits bits)).length = bits.length := by rw [← hBitsEq]
    dsimp only [S₁]
    omega
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, ⟨opt, hv⟩, hOther, hSp⟩
    dsimp only at hl hv hOther hSp; subst hl hv
    cases hR : S (.reg r) with
    | nil =>
      right
      have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), { v₀ with optA := opt }, S⟩ =
          some ⟨some (nextPC spec pc), { v₀ with optA := none },
            Function.update S (.reg r) bits⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) _ S) = _
        rw [execMicroSubStmt_loadConst _ hInstr]
        simp [TM2.stepAux, hR, stepAux_pushListStmt, Function.update_idem]
      refine ⟨_, hst, rfl, ⟨none, rfl⟩, ?_⟩
      funext k; by_cases hk : k = .reg r
      · subst hk; simp [S₁, ← hBitsEq]
      · simp [S₁, hk, hOther k hk]
    | cons b bs =>
      left
      have hst : streamStep spec ⟨some (.execSub pc ⟨0, by decide⟩), { v₀ with optA := opt }, S⟩ =
          some ⟨some (.execSub pc ⟨0, by decide⟩), { v₀ with optA := some b },
            Function.update S (.reg r) bs⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execMicroSubStmt spec pc ⟨0, by decide⟩) _ S) = _
        rw [execMicroSubStmt_loadConst _ hInstr]
        simp [TM2.stepAux, hR]
      refine ⟨_, hst, ⟨rfl, ⟨some b, rfl⟩, fun k hk ↦ by simp [hk, hOther k hk], ?_⟩, ?_⟩
      · dsimp only
        have h1 := auxSpaceS_update S (.reg r) (by intro h; cases h) bs
        rw [hR, List.length_cons] at h1; omega
      · dsimp only [meas]; rw [Function.update_self, hR]; simp
  obtain ⟨k, hk, c', hev, ⟨hl', ⟨opt, hv'⟩, hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep
      ⟨some (.execSub pc ⟨0, by decide⟩), v₀, S₀⟩
      ⟨rfl, ⟨v₀.optA, by cases v₀; rfl⟩, fun _ _ ↦ rfl, le_rfl⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hv' hS'; subst hl' hv' hS'
  exact ⟨k, by simpa [meas, hReg] using hk, { v₀ with optA := opt }, hev, rfl, hsp⟩

/-- Directional bit-list difference `|as - bs|` chosen by comparison flag `lt`. -/
def subDirBits (lt : Bool) (as bs : List Bool) (br : Bool) : List Bool :=
  if lt then subBitsAux bs as br else subBitsAux as bs br

theorem subDirBits_def (lt : Bool) (as bs : List Bool) (br : Bool) :
    subDirBits lt as bs br = if lt then subBitsAux bs as br else subBitsAux as bs br := rfl

lemma subDirBits_step (lt : Bool) (as bs : List Bool) (br : Bool)
    (hne : as ≠ [] ∨ bs ≠ []) :
    let a := as.head?.getD false
    let b := bs.head?.getD false
    let hi := if lt then b else a
    let lo := if lt then a else b
    let bit := xor hi (xor lo br)
    let br' := (!hi && (lo || br)) || (hi && lo && br)
    subDirBits lt as bs br = bit :: subDirBits lt as.tail bs.tail br' := by
  cases lt <;> cases as <;> cases bs <;>
    simp_all [subDirBits, subBitsAux_cons_nil, subBitsAux_nil_cons, subBitsAux_cons_cons]

/-- Pure accumulator tracking `lenCap` and trimmed MSB-zero prefix during `subAbs` phase 4. -/
def phase4Acc : Bool → Fin 3 → List Bool → List Bool → Fin 3 × List Bool
  | _, cap, [], reg1 => (cap, reg1)
  | seen, cap, b :: cy, reg1 =>
    let seen' := seen || b
    let cap' : Fin 3 :=
      if b then if cap.val == 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
      else if seen then ⟨2, by decide⟩ else cap
    let reg1' := if seen' then b :: reg1 else reg1
    phase4Acc seen' cap' cy reg1'

theorem phase4Acc_nil (seen : Bool) (cap : Fin 3) (reg1 : List Bool) :
    phase4Acc seen cap [] reg1 = (cap, reg1) := rfl

theorem phase4Acc_cons (seen : Bool) (cap : Fin 3) (b : Bool) (cy reg1 : List Bool) :
    phase4Acc seen cap (b :: cy) reg1 =
      let seen' := seen || b
      let cap' : Fin 3 :=
        if b then if cap.val == 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        else if seen then ⟨2, by decide⟩ else cap
      let reg1' := if seen' then b :: reg1 else reg1
      phase4Acc seen' cap' cy reg1' := rfl

private lemma phase4Acc_true (cap : Fin 3) (hcap : cap.val = 1 ∨ cap.val = 2)
    (cy reg1 : List Bool) :
    phase4Acc true cap cy reg1 =
      (if cy = [] then cap else ⟨2, by decide⟩, cy.reverse ++ reg1) := by
  induction cy generalizing cap reg1 with
  | nil => simp [phase4Acc]
  | cons b bs ih =>
    simp only [phase4Acc, Bool.true_or, ↓reduceIte]
    have hcap' : (if b then if cap.val == 0 then (⟨1, by decide⟩ : Fin 3) else ⟨2, by decide⟩
        else ⟨2, by decide⟩) = ⟨2, by decide⟩ := by
      cases b <;> rcases hcap with h | h <;> simp [h]
    rw [hcap', ih ⟨2, by decide⟩ (Or.inr rfl) (b :: reg1)]
    cases bs <;> simp [List.reverse_cons, List.append_assoc]

lemma phase4Acc_spec (cy : List Bool) :
    let res := phase4Acc false ⟨0, by decide⟩ cy.reverse []
    (if res.1.val == 0 then Ordering.lt else if res.1.val == 1 then .eq else .gt) =
      compare (natOfBits cy) 1 ∧
    res.2 = encodeBinaryNat (natOfBits cy) := by
  suffices h : ∀ (msb : List Bool),
      let res := phase4Acc false ⟨0, by decide⟩ msb []
      (if res.1.val == 0 then Ordering.lt else if res.1.val == 1 then .eq else .gt) =
        compare (natOfBits msb.reverse) 1 ∧
      res.2 = encodeBinaryNat (natOfBits msb.reverse) by
    simpa using h cy.reverse
  intro msb
  induction msb with
  | nil => simp [phase4Acc]; rfl
  | cons b bs ih =>
    cases b
    · simp only [phase4Acc, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      simpa [List.reverse_cons, natOfBits_append] using ih
    · have h00 : ((⟨0, by decide⟩ : Fin 3).val == 0) = true := rfl
      simp only [phase4Acc, Bool.false_or, h00, ↓reduceIte]
      rw [phase4Acc_true ⟨1, by decide⟩ (Or.inl rfl) bs [true]]
      rw [List.reverse_cons, natOfBits_append, List.length_reverse]
      have hbit : natOfBits [true] = 1 := by simp
      rw [hbit, mul_one]
      cases bs with
      | nil =>
        have h1 : encodeBinaryNat 1 = [true] := by
          rw [← incBits_encodeBinaryNat 0, encodeBinaryNat_zero, incBits_nil]
        simp [h1]
      | cons b' bs' =>
        have hpow : 2 ≤ 2 ^ (b' :: bs').length := by
          simp only [List.length_cons, pow_succ]
          exact Nat.le_mul_of_pos_left 2 (Nat.pos_of_ne_zero (by positivity))
        have hge2 : 2 ≤ natOfBits (b' :: bs').reverse + 2 ^ (b' :: bs').length := by omega
        have hcmp : compare (natOfBits (b' :: bs').reverse + 2 ^ (b' :: bs').length) 1 = .gt :=
          Nat.compare_eq_gt.mpr hge2
        have hstr : stripTrailingFalse ((b' :: bs').reverse ++ [true]) =
            (b' :: bs').reverse ++ [true] := stripTrailingFalse_append_true _
        have henc := stripTrailingFalse_eq_encodeBinaryNat ((b' :: bs').reverse ++ [true])
        rw [hstr, natOfBits_append, List.length_reverse, hbit, mul_one] at henc
        rw [hcmp, ← henc]
        simp

end SubAbsProofs

end Papers.arxiv_2501_01599
