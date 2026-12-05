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

public import Papers.arxiv_2501_01599.AlgorithmsExecPhase
import Mathlib.Tactic.Ring

/-!
# Full Execution & `O(m)`-Time / `O(log m)`-Space Theorem for `StreamSpec`

This module combines `scan_phase_correct`, `exec_phase_correct`, and `cleanup_phase_correct`
to prove `streamSpec_outputsInTimeAndAuxSpace`, giving uniform `O(m)` step count and
`O(log m)` auxiliary stack space for any `StreamSpec`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

private lemma evalScan_nil_eq {α : Type} [Fintype α] {numRegs : ℕ}
    (spec : StreamSpec α numRegs) (st : spec.S) (regs : Fin numRegs → ℕ) :
    evalScan spec [] st regs =
      let res := spec.onEOF st
      (res.1, fun r ↦ if res.2 r then regs r + 1 else regs r) := rfl

private lemma evalProg_nil_proof {S : Type} {numRegs maxRem maxOut : ℕ}
    (es : ExecState S numRegs) :
    evalProg ([] : List (MicroInstr S numRegs maxRem maxOut)) es = es := rfl

private lemma evalProg_cons_proof {S : Type} {numRegs maxRem maxOut : ℕ}
    (i : MicroInstr S numRegs maxRem maxOut) (is : List (MicroInstr S numRegs maxRem maxOut))
    (es : ExecState S numRegs) :
    evalProg (i :: is) es = evalProg is (evalMicroInstr i es) := rfl

private lemma evalMicroInstr_out_le {S : Type} {numRegs maxRem maxOut : ℕ}
    (i : MicroInstr S numRegs maxRem maxOut) (es : ExecState S numRegs) (B' : ℕ)
    (hB' : ∀ r, (encodeBinaryNat (es.regs r)).length ≤ B') :
    (evalMicroInstr i es).out.length ≤ es.out.length + (B' + instrBitDelta i + maxOut) := by
  cases i with
  | loadConst _ _ _ | subAbs _ _ _ _ | divConst _ _ _ _ _ | mulConst _ _ _ =>
    change es.out.length ≤ _; omega
  | copyToOut r =>
    change (encodeBinaryNat (es.regs r) ++ es.out).length ≤ _
    rw [List.length_append]
    have := hB' r; rw [instrBitDelta_copyToOut_def]; omega
  | emitOut bits hLen =>
    change (bits es.st ++ es.out).length ≤ _
    rw [List.length_append]
    have := hLen es.st; rw [instrBitDelta_emitOut_def]; omega

private lemma evalProg_regs_length_le {S : Type} {numRegs maxRem maxOut : ℕ}
    (prog' : List (MicroInstr S numRegs maxRem maxOut))
    (es : ExecState S numRegs) (B' : ℕ)
    (hm : ∀ i ∈ prog', ∀ r' c hc, i = .mulConst r' c hc → 0 < c)
    (hB' : ∀ r', (encodeBinaryNat (es.regs r')).length ≤ B') :
    ∀ r', (encodeBinaryNat ((evalProg prog' es).regs r')).length ≤ B' + progBitDelta prog' := by
  induction prog' generalizing es B' with
  | nil =>
    intro r'
    rw [evalProg_nil_proof, progBitDelta_nil_def, add_zero]
    exact hB' r'
  | cons i is ih =>
    intro r'
    rw [evalProg_cons_proof]
    have h1 := ih (evalMicroInstr i es) (B' + instrBitDelta i)
      (fun x hx ↦ hm x (List.mem_cons_of_mem _ hx))
      (length_evalMicroInstr_reg i es B' hB' (hm i List.mem_cons_self)) r'
    rw [progBitDelta_cons_def]
    omega

private lemma evalProg_out_length_le {S : Type} {numRegs maxRem maxOut : ℕ}
    (prog' : List (MicroInstr S numRegs maxRem maxOut))
    (es : ExecState S numRegs) (B' : ℕ)
    (hm : ∀ i ∈ prog', ∀ r' c hc, i = .mulConst r' c hc → 0 < c)
    (hB' : ∀ r', (encodeBinaryNat (es.regs r')).length ≤ B') :
    (evalProg prog' es).out.length ≤
      es.out.length + prog'.length * (B' + progBitDelta prog' + maxOut) := by
  induction prog' generalizing es B' with
  | nil => simp [evalProg_nil_proof]
  | cons i is ih =>
    rw [evalProg_cons_proof]; simp only [List.length_cons]
    have h1 := ih (evalMicroInstr i es) (B' + instrBitDelta i)
      (fun x hx ↦ hm x (List.mem_cons_of_mem _ hx))
      (length_evalMicroInstr_reg i es B' hB' (hm i List.mem_cons_self))
    have hDelta : progBitDelta (i :: is) = instrBitDelta i + progBitDelta is :=
      progBitDelta_cons_def i is
    have hOut1 := evalMicroInstr_out_le i es B' hB'
    have hmul : (is.length + 1) * (B' + (instrBitDelta i + progBitDelta is) + maxOut) =
        is.length * (B' + instrBitDelta i + progBitDelta is + maxOut) +
          (B' + instrBitDelta i + progBitDelta is + maxOut) := by ring
    rw [hDelta, hmul]
    omega

private lemma space_bound_scan_arith (R P D M O L Lm1 : ℕ) (hL : Lm1 ≤ L + 1) :
    R * (Lm1 + 1) + 1 ≤
      (R + P + 1) * (L + 1) + (R * (1 + D) + P * (1 + D + O) + 1 + D + M + O + 1) := by
  have h1 : R * (Lm1 + 1) ≤ R * (L + 2) := Nat.mul_le_mul_left R (by omega)
  have h2 : R * (L + 2) = R * (L + 1) + R := by ring
  have h3 : R ≤ R * (1 + D) := Nat.le_mul_of_pos_right R (by omega)
  have h4 : (R + P + 1) * (L + 1) = R * (L + 1) + P * (L + 1) + (L + 1) := by ring
  omega

private lemma space_bound_exec_arith (R P D M O L B : ℕ) (hB : B ≤ (L + 1) + (1 + D)) :
    R * B + P * (B + O) + B + M + O + 1 ≤
      (R + P + 1) * (L + 1) + (R * (1 + D) + P * (1 + D + O) + 1 + D + M + O + 1) := by
  have hm1 : R * B ≤ R * ((L + 1) + (1 + D)) := Nat.mul_le_mul_left R hB
  have hm2 : P * (B + O) ≤ P * ((L + 1) + (1 + D + O)) := Nat.mul_le_mul_left P (by omega)
  have h1 : R * ((L + 1) + (1 + D)) = R * (L + 1) + R * (1 + D) := by ring
  have h2 : P * ((L + 1) + (1 + D + O)) = P * (L + 1) + P * (1 + D + O) := by ring
  have h3 : (R + P + 1) * (L + 1) = R * (L + 1) + P * (L + 1) + (L + 1) := by ring
  omega

private lemma time_bound_total_arith (R P D M O m B k1 k2 k3 : ℕ)
    (hB : B ≤ m + (2 + D))
    (hk1 : k1 ≤ (5 * R + 2) * (m + 1))
    (hk2 : k2 ≤ P * (9 * B + 2 * M + O + 9) + 1)
    (hk3 : k3 ≤ R * B + R + 2) :
    k1 + k2 + k3 ≤
      (6 * R + 9 * P + 2) * m +
        ((5 * R + 2) + (P * (9 * (2 + D) + 2 * M + O + 9) + 1) +
          (R * (2 + D) + R + 2)) := by
  have hk2' : P * (9 * B + 2 * M + O + 9) ≤ P * (9 * (m + (2 + D)) + 2 * M + O + 9) :=
    Nat.mul_le_mul_left P (by omega)
  have hk3' : R * B ≤ R * (m + (2 + D)) := Nat.mul_le_mul_left R hB
  have hid : (5 * R + 2) * (m + 1) + (P * (9 * (m + (2 + D)) + 2 * M + O + 9) + 1) +
      (R * (m + (2 + D)) + R + 2) =
      (6 * R + 9 * P + 2) * m +
        ((5 * R + 2) + (P * (9 * (2 + D) + 2 * M + O + 9) + 1) +
          (R * (2 + D) + R + 2)) := by ring
  omega

/-- Master compiler correctness & complexity theorem for `StreamSpec`: any `spec : StreamSpec`
whose `mulConst` steps multiply by positive constants computes `evalSpec spec L` in `O(m)` steps
and `O(log m)` auxiliary stack space (`m = L.length`). -/
theorem streamSpec_outputsInTimeAndAuxSpace {α : Type} [Fintype α] {numRegs : ℕ}
    (spec : StreamSpec α numRegs)
    (hMulPos : ∀ instr ∈ spec.prog, ∀ r c hc, instr = .mulConst r c hc → 0 < c) :
    ∃ Ct Dt Cs Ds : ℕ, ∀ L : List α,
      TM2OutputsInTimeAndAuxSpace spec.toFinTM2 L (some (evalSpec spec L))
        (Ct * L.length + Dt) (Cs * (Nat.log2 L.length + 1) + Ds) := by
  let D := progBitDelta spec.prog
  let Ct := 6 * numRegs + 9 * spec.prog.length + 2
  let Dt := (5 * numRegs + 2) + (spec.prog.length * (9 * (2 + D) + 2 * Nat.log2 spec.maxRem +
    spec.maxOut + 9) + 1) + (numRegs * (2 + D) + numRegs + 2)
  let Cs := numRegs + spec.prog.length + 1
  let Ds := numRegs * (1 + D) + spec.prog.length * (1 + D + spec.maxOut) +
    1 + D + Nat.log2 spec.maxRem + spec.maxOut + 1
  refine ⟨Ct, Dt, Cs, Ds, fun L ↦ ?_⟩
  let m := L.length
  let scanRes := evalScan spec L spec.initS (fun _ ↦ 0)
  have hScanLe : ∀ r : Fin numRegs, scanRes.2 r ≤ m + 1 := by
    intro r
    have hApp := evalScanPrefix_append spec (xs := L) (ys := []) (st := spec.initS)
      (regs := fun _ ↦ 0)
    rw [List.append_nil, evalScan_nil_eq] at hApp
    have hpre := evalScanPrefix_le spec (xs := L) (st := spec.initS) (regs := fun _ ↦ 0) r
    change scanRes.2 r ≤ L.length + 1
    dsimp only [scanRes]; rw [hApp]; dsimp only
    split_ifs <;> omega
  have hB0 : ∀ r : Fin numRegs, (encodeBinaryNat (scanRes.2 r)).length ≤ Nat.log2 (m + 1) + 1 :=
    fun r ↦ length_encodeBinaryNat_le_of_le (hScanLe r)
  obtain ⟨k1, hk1, v1, hev1, hv1st, hsp1⟩ := scan_phase_correct spec L
  let B0 := Nat.log2 (m + 1) + 1
  let B := B0 + D
  let esFin := evalProg spec.prog ⟨scanRes.1, scanRes.2, []⟩
  let S_fin : SStk α numRegs := fun s ↦ match s with
    | .reg r => encodeBinaryNat (esFin.regs r)
    | .output => esFin.out
    | _ => []
  obtain ⟨k2, hk2, v2, hev2, hsp2⟩ := exec_phase_correct spec hMulPos v1 scanRes.1 scanRes.2
    hv1st _ rfl B0 hB0
  have hFinRegs : ∀ r : Fin numRegs, (S_fin (.reg r)).length ≤ B := fun r ↦
    evalProg_regs_length_le spec.prog ⟨scanRes.1, scanRes.2, []⟩ B0 hMulPos hB0 r
  obtain ⟨k3, hk3, hev3, hsp3⟩ := cleanup_phase_correct spec v2 S_fin esFin.out B
    rfl rfl rfl rfl rfl hFinRegs
  have hLogLe : Nat.log2 (m + 1) ≤ Nat.log2 m + 1 := log2_succ_le m
  have hLogSelf : Nat.log2 m ≤ m := log2_le_self m
  have hBLog : B ≤ (Nat.log2 m + 1) + (1 + D) := by dsimp only [B, B0]; omega
  have hS1 : numRegs * (Nat.log2 (m + 1) + 1) + 1 ≤ Cs * (Nat.log2 m + 1) + Ds :=
    space_bound_scan_arith numRegs spec.prog.length D (Nat.log2 spec.maxRem) spec.maxOut
      (Nat.log2 m) (Nat.log2 (m + 1)) hLogLe
  have hS2 : numRegs * B + spec.prog.length * (B + spec.maxOut) +
      B + Nat.log2 spec.maxRem + spec.maxOut + 1 ≤ Cs * (Nat.log2 m + 1) + Ds :=
    space_bound_exec_arith numRegs spec.prog.length D (Nat.log2 spec.maxRem) spec.maxOut
      (Nat.log2 m) B hBLog
  have hS3 : auxSpaceS S_fin ≤ Cs * (Nat.log2 m + 1) + Ds := by
    have hSum : auxSpaceS S_fin ≤ esFin.out.length + numRegs * B := by
      simp only [auxSpaceS_def, S_fin, List.length_nil, add_zero]
      have hsr : ∑ r : Fin numRegs, (encodeBinaryNat (esFin.regs r)).length ≤ numRegs * B :=
        (Finset.sum_le_sum fun r _ ↦ hFinRegs r).trans (by simp)
      omega
    have hOut : esFin.out.length ≤ spec.prog.length * (B + spec.maxOut) := by
      simpa [B] using
        evalProg_out_length_le spec.prog ⟨scanRes.1, scanRes.2, []⟩ B0 hMulPos hB0
    have hLe : esFin.out.length + numRegs * B ≤
        numRegs * B + spec.prog.length * (B + spec.maxOut) +
          B + Nat.log2 spec.maxRem + spec.maxOut + 1 := by omega
    exact hSum.trans (hLe.trans hS2)
  have hsp1' : ∀ t ≤ k1, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t] (some (streamInitCfg spec L)) = some c_t →
      auxSpaceS c_t.stk ≤ Cs * (Nat.log2 m + 1) + Ds := fun t ht c_t hct ↦
    (hsp1 t ht c_t hct).trans hS1
  have hsp2' : ∀ t ≤ k2, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t]
        (some ⟨some (.exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩), v1, _⟩) = some c_t →
      auxSpaceS c_t.stk ≤ Cs * (Nat.log2 m + 1) + Ds := fun t ht c_t hct ↦
    (hsp2 t ht c_t hct).trans hS2
  have hsp3' : ∀ t ≤ k3, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t]
        (some ⟨some (.exec ⟨spec.prog.length, Nat.lt_succ_self _⟩), v2, S_fin⟩) = some c_t →
      auxSpaceS c_t.stk ≤ Cs * (Nat.log2 m + 1) + Ds := fun t ht c_t hct ↦
    (hsp3 t ht c_t hct).trans hS3
  obtain ⟨hev12, hsp12⟩ := iterate_stream_seq spec hev1 hsp1' hev2 hsp2'
  obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev12 hsp12 hev3 hsp3'
  have hTotalT : k1 + k2 + k3 ≤ Ct * m + Dt :=
    time_bound_total_arith numRegs spec.prog.length D (Nat.log2 spec.maxRem) spec.maxOut m B
      k1 k2 k3 (by dsimp only [B, B0]; omega) hk1 hk2 hk3
  refine stream_outputsInTimeAndAuxSpace spec hTotalT hev fun t ht c_t hct ↦ ?_
  have hmax := hsp t ht c_t hct; simp only [max_self] at hmax; exact hmax

end Papers.arxiv_2501_01599
