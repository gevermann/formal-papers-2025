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
# Verification of `StreamSpec.toFinTM2` Cleanup Phase

This module verifies `cleanup_phase_correct`, proving that clearing all registers after program
termination reaches `streamHaltCfg spec outFin` in `≤ numRegs * R + numRegs + 2` steps and
`≤ auxSpaceS S₀` auxiliary space.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

section CleanupProofs

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

lemma cleanup_phase_correct (v₀ : SVar spec) (S₀ : SStk α numRegs)
    (outFin : List Bool) (R : ℕ)
    (hIn : S₀ .input = []) (hC : S₀ .carry = []) (hA : S₀ .tmpA = []) (hB : S₀ .tmpB = [])
    (hOut : S₀ .output = outFin) (hRegs : ∀ r, (S₀ (.reg r)).length ≤ R) :
    ∃ k ≤ numRegs * R + numRegs + 2,
      (flip bind (streamStep spec))^[k]
          (some ⟨some (.exec ⟨spec.prog.length, Nat.lt_succ_self _⟩), v₀, S₀⟩) =
        some (streamHaltCfg spec outFin) ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.exec ⟨spec.prog.length, Nat.lt_succ_self _⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ auxSpaceS S₀) := by
  let v1 : SVar spec := { v₀ with regIdx := ⟨0, Nat.zero_lt_succ numRegs⟩ }
  have hInit : streamStep spec
      ⟨some (.exec ⟨spec.prog.length, Nat.lt_succ_self _⟩), v₀, S₀⟩ =
      some ⟨some .cleanup, v1, S₀⟩ := by
    rw [stream_step_eq]
    change some (TM2.stepAux (execInitStmt spec ⟨spec.prog.length, Nat.lt_succ_self _⟩) v₀ S₀) = _
    rw [execInitStmt_of_end]; simp [TM2.stepAux, v1]
  obtain ⟨hev1, hsp1⟩ := iterate_stream_one spec hInit le_rfl le_rfl
  by_cases hnr : 0 < numRegs
  · let P : SCfg spec → Prop := fun c ↦
      c.l = some .cleanup ∧ c.var.regIdx.val ≤ numRegs ∧
      (∀ r : Fin numRegs, r.val < c.var.regIdx.val → c.stk (.reg r) = []) ∧
      c.stk .input = [] ∧ c.stk .carry = [] ∧ c.stk .tmpA = [] ∧ c.stk .tmpB = [] ∧
      c.stk .output = outFin ∧ auxSpaceS c.stk ≤ auxSpaceS S₀
    let Q : SCfg spec → Prop := fun c ↦ c = streamHaltCfg spec outFin
    let meas : SCfg spec → ℕ := fun c ↦
      (numRegs - c.var.regIdx.val) + ∑ r : Fin numRegs, (c.stk (.reg r)).length
    have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ auxSpaceS S₀ := fun _ h ↦ h.2.2.2.2.2.2.2.2
    have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ auxSpaceS S₀ := by
      intro c hc; rw [hc]
      have hHaltEq : auxSpaceS (streamHaltCfg spec outFin).stk = outFin.length := by
        simp [streamHaltCfg_def, auxSpaceS_def]
      rw [hHaltEq]
      have h0 : outFin.length ≤ auxSpaceS S₀ := by rw [← hOut, auxSpaceS_def]; omega
      omega
    have hStep : ∀ c, P c →
        (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
        (∃ c', streamStep spec c = some c' ∧ Q c') := by
      rintro ⟨l, v, S⟩ ⟨hl, hvle, hDone, hI, hCv, hAv, hBv, hOv, hSp⟩
      dsimp only at hl hvle hDone hI hCv hAv hBv hOv hSp; subst hl
      by_cases hlt : v.regIdx.val < numRegs
      · left
        let r₀ : Fin numRegs := ⟨v.regIdx.val, hlt⟩
        have hmod : (⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩ : Fin numRegs) = r₀ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        cases hR : S (.reg r₀) with
        | cons b bs =>
          let S' := Function.update S (.reg r₀) bs
          have hst : streamStep spec ⟨some .cleanup, v, S⟩ =
              some ⟨some .cleanup, { v with optA := some b }, S'⟩ := by
            rw [stream_step_eq]; change some (TM2.stepAux (cleanupStmt spec) v S) = _
            rw [cleanupStmt_of_pos spec hnr]
            simp only [TM2.stepAux, decide_eq_true hlt, Bool.cond_true, stepAux_branchFin]
            rw [hmod]; simp [hR, S']
          refine ⟨_, hst, ⟨rfl, hvle, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · intro r hr
            have hne : (StreamStack.reg r : StreamStack numRegs) ≠ .reg r₀ :=
              fun h ↦ absurd (StreamStack.reg.inj h)
                (Fin.ne_of_val_ne (by dsimp [r₀]; exact Nat.ne_of_lt hr))
            simp [S', hne, hDone r hr]
          · simp [S', hI]
          · simp [S', hCv]
          · simp [S', hAv]
          · simp [S', hBv]
          · simp [S', hOv]
          · dsimp only
            have h1 := auxSpaceS_update S (.reg r₀) (by intro h; cases h) bs
            rw [hR, List.length_cons] at h1
            change auxSpaceS S' ≤ auxSpaceS S₀; dsimp only [S']; omega
          · have hsum : ∑ r : Fin numRegs, (S' (.reg r)).length + 1 =
                ∑ r : Fin numRegs, (S (.reg r)).length := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
                ← Finset.add_sum_erase Finset.univ (fun r ↦ (S (.reg r)).length)
                  (Finset.mem_univ r₀)]
              have hcongr : (Finset.univ.erase r₀).sum (fun r ↦ (S' (.reg r)).length) =
                  (Finset.univ.erase r₀).sum (fun r ↦ (S (.reg r)).length) :=
                Finset.sum_congr rfl fun r hr ↦ by
                  have hne : (StreamStack.reg r : StreamStack numRegs) ≠ .reg r₀ :=
                    fun h ↦ absurd (StreamStack.reg.inj h) (Finset.ne_of_mem_erase hr)
                  simp [S', hne]
              simp only [S', Function.update_self, hR, List.length_cons, hcongr]; omega
            dsimp only [meas]; omega
        | nil =>
          have hst : streamStep spec ⟨some .cleanup, v, S⟩ =
              some ⟨some .cleanup, incRegIdx spec { v with optA := none }, S⟩ := by
            rw [stream_step_eq]; change some (TM2.stepAux (cleanupStmt spec) v S) = _
            rw [cleanupStmt_of_pos spec hnr]
            simp only [TM2.stepAux, decide_eq_true hlt, Bool.cond_true, stepAux_branchFin]
            rw [hmod]
            have hSR : Function.update S (.reg r₀) [] = S := by rw [← hR, Function.update_eq_self]
            simp [hR, hSR]
          have hidx1 : (incRegIdx spec { v with optA := none }).regIdx.val = v.regIdx.val + 1 := by
            simp [incRegIdx_def]; omega
          refine ⟨_, hst, ⟨rfl, by omega, ?_, hI, hCv, hAv, hBv, hOv, hSp⟩, ?_⟩
          · intro r hr
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by rw [hidx1] at hr; exact hr)) with
              hrlt | hreq
            · exact hDone r hrlt
            · have : r = r₀ := Fin.ext hreq; subst this; exact hR
          · dsimp only [meas]; rw [hidx1]; omega
      · right
        have hst : streamStep spec ⟨some .cleanup, v, S⟩ =
            some ⟨none, spec.initVar, S⟩ := by
          rw [stream_step_eq]; change some (TM2.stepAux (cleanupStmt spec) v S) = _
          rw [cleanupStmt_of_pos spec hnr]; simp [TM2.stepAux, hlt]
        refine ⟨_, hst, ?_⟩
        refine congrArg (TM2.Cfg.mk none spec.initVar) ?_
        funext k; cases k with
        | input => exact hI
        | output => exact hOv
        | carry => exact hCv
        | tmpA => exact hAv
        | tmpB => exact hBv
        | reg r => exact hDone r (by omega)
    obtain ⟨k2, hk2, c2, hev2, hQ2, hsp2⟩ :=
      iterate_stream_while spec hSpaceP hSpaceQ hStep
        ⟨some .cleanup, v1, S₀⟩
        ⟨rfl, by simp [v1], fun _ h ↦ by simp [v1] at h, hIn, hC, hA, hB, hOut, le_rfl⟩
    rw [hQ2] at hev2
    obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev1 hsp1 hev2 hsp2
    have hMeas0 : meas ⟨some .cleanup, v1, S₀⟩ ≤ numRegs + numRegs * R := by
      have hSum : ∑ r : Fin numRegs, (S₀ (.reg r)).length ≤ numRegs * R := by
        calc ∑ r : Fin numRegs, (S₀ (.reg r)).length
          _ ≤ ∑ _r : Fin numRegs, R := Finset.sum_le_sum fun r _ ↦ hRegs r
          _ = numRegs * R := by simp
      dsimp only [meas, v1]; omega
    refine ⟨1 + k2, by omega, hev, fun t ht c_t hct ↦ ?_⟩
    have hmax := hsp t ht c_t hct; rwa [max_self] at hmax
  · have hnr0 : numRegs = 0 := by omega
    have hst : streamStep spec ⟨some .cleanup, v1, S₀⟩ = some ⟨none, spec.initVar, S₀⟩ := by
      rw [stream_step_eq]; change some (TM2.stepAux (cleanupStmt spec) v1 S₀) = _
      rw [cleanupStmt_of_zero spec hnr]; simp [TM2.stepAux]
    have hHalt : (⟨none, spec.initVar, S₀⟩ : SCfg spec) = streamHaltCfg spec outFin := by
      refine congrArg (TM2.Cfg.mk none spec.initVar) ?_
      funext k; cases k with
      | input => exact hIn
      | output => exact hOut
      | carry => exact hC
      | tmpA => exact hA
      | tmpB => exact hB
      | reg r => exact absurd r.isLt (by omega)
    rw [hHalt] at hst
    have hHaltSp : auxSpaceS (streamHaltCfg spec outFin).stk ≤ auxSpaceS S₀ := by
      have hHaltEq : auxSpaceS (streamHaltCfg spec outFin).stk = outFin.length := by
        simp [streamHaltCfg_def, auxSpaceS_def]
      rw [hHaltEq]
      have h0 : outFin.length ≤ auxSpaceS S₀ := by rw [← hOut, auxSpaceS_def]; omega
      omega
    obtain ⟨hev2, hsp2⟩ := iterate_stream_one spec hst le_rfl hHaltSp
    obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev1 hsp1 hev2 hsp2
    refine ⟨2, by omega, hev, fun t ht c_t hct ↦ ?_⟩
    have hmax := hsp t ht c_t hct; rwa [max_self] at hmax

end CleanupProofs

end Papers.arxiv_2501_01599
