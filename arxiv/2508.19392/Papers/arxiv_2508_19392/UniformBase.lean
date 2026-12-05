module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.UniformCRNDef
import Mathlib.Tactic.Ring

/-!
# Basic Clote `𝒜₀` Functions in `LinearFAC0`

Constructs explicit linear-time direct-connection constant-depth polynomial-size circuit families
(`LinearFAC0`) for the simple base functions of Clote's algebra `𝒜₀`: constant `0`, binary
successors `s₀` and `s₁`, binary length `ℓ`, and `BIT`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM

/-! ### Part 1: Simple `CloteA0` Base Functions in `LinearFAC0` -/

/-- Constant `0` (0-ary) belongs to `LinearFAC0 0`. -/
theorem zero_mem_LinearFAC0 : (fun _ : Fin 0 → ℕ => 0) ∈ LinearFAC0 0 := by
  let C : ∀ n, Circuit Unbounded.signature (0 * n) 0 := fun _ => ⟨.empty, Fin.elim0⟩
  refine ⟨0, 2, fun _ => 0, C, ?_, fun n _ _ => by simp [C, decodeBitsNat_eq_sum]⟩
  exact
    { depth_le := fun _ => by simp [C]
      size_le := fun n => by
        simp only [C, zero_mul, zero_add]
        have h2 : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
        change 0 + 3 ≤ (n + 2) ^ 2
        omega
      outLen_le := fun _ => Nat.zero_le _
      arity_le := fun _ g => Fin.elim0 g
      cid_size := (ComputableInDegree.const (encIn := encNat) (encMid := encNat) 0).mono
      cid_outLen := (ComputableInDegree.const (encIn := encNat) (encMid := encNat) 0).mono
      cid_gateKind := ((ComputableInDegree.const (encIn := encPair encNat encNat)
          (encMid := encNat) 0).mono).of_enc_eq fun _ => by simp [circGateKind_eq_dite, C]
      cid_gateArity := ((ComputableInDegree.const (encIn := encPair encNat encNat)
          (encMid := encNat) 0).mono).of_enc_eq fun _ => by simp [circGateArity_eq_dite, C]
      cid_gateWire := ((ComputableInDegree.const
          (encIn := encPair (encPair encNat encNat) encNat)
          (encMid := encNat) 0).mono).of_enc_eq fun _ => by simp [circGateWire_eq_dite, C]
      cid_outWire := ((ComputableInDegree.const (encIn := encPair encNat encNat)
          (encMid := encNat) 0).mono).of_enc_eq fun _ => by simp [circOutWire_eq_dite] }

/-- Binary successor `s₀(x) = 2 * x` belongs to `LinearFAC0 1`. -/
theorem binSucc0_mem_LinearFAC0 :
    (fun v : Fin 1 → ℕ => binSucc0 (v 0)) ∈ LinearFAC0 1 := by
  let linesF : ∀ n (g : Fin 1), Line Unbounded.signature (1 * n) g.val :=
    fun _ _ => ⟨.or 0, Fin.elim0⟩
  let outsF : ∀ n, Fin (n + 1) → Wire (1 * n) 1 := fun n j =>
    if h : j.val = 0 then .gate ⟨0, Nat.zero_lt_one⟩
    else .input ⟨j.val - 1, by omega⟩
  let C : ∀ n, Circuit Unbounded.signature (1 * n) (n + 1) :=
    fun n => ⟨mkProgram 1 (linesF n), outsF n⟩
  refine ⟨1, 3, fun n => n + 1, C, ?_, fun n v hv => ?_⟩
  · refine
      { depth_le := fun n => by
          refine circuit_depth_le_of_forall (C n) 1 fun j => ?_
          dsimp only [C, circuit_outputDepths_apply, Function.comp_apply, outsF]
          split_ifs
          · exact depths_mkProgram_le 1 (linesF n) (fun _ => 1)
              (fun _ => ⟨Nat.zero_lt_one, fun a => Fin.elim0 a⟩) ⟨0, Nat.zero_lt_one⟩
          · exact Nat.zero_le 1
        size_le := fun n => by
          have h3 : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 8 := by ring
          change 1 * n + 1 + 3 ≤ (n + 2) ^ 3
          omega
        outLen_le := fun n => by
          have h3 : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 8 := by ring
          omega
        arity_le := fun n g => by
          change ((mkProgram 1 (linesF n)).lines g).op.arity ≤ (n + 2) ^ 3
          rw [lines_mkProgram, Line.mapWires_op]
          exact Nat.zero_le _
        cid_size := (ComputableInDegree.const (encIn := encNat) (encMid := encNat) 1).mono
        cid_outLen := (ComputableInDegree.natAdd.comp
          (ComputableInDegree.id'.prod (ComputableInDegree.const 1))).mono
        cid_gateKind := ?_
        cid_gateArity := ((ComputableInDegree.const (encIn := encPair encNat encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun ⟨g, n⟩ => by
          congr 1; rw [circGateArity_mkProgram]; split_ifs <;> rfl
        cid_gateWire := ((ComputableInDegree.const
            (encIn := encPair (encPair encNat encNat) encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun ⟨⟨g, a⟩, n⟩ => by
          congr 1; rw [circGateWire_mkProgram]; split_ifs with h1 h2
          · exact absurd h2 (Nat.not_lt_zero _)
          · rfl
          · rfl
        cid_outWire := ?_ }
    · have hlt := (cid_natLt.comp ((ComputableInDegree.fst encNat encNat).prod
        (ComputableInDegree.const 1))).mono (d' := 1) (e' := 1)
      exact (cid_ite hlt (ComputableInDegree.const (encMid := encNat) 2)
        (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨g, n⟩ => by
          congr 1; dsimp only [Function.comp_apply]; rw [circGateKind_mkProgram]
          by_cases hg : g < 1 <;> simp [hg, linesF]
    · have hj : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have hlt := (cid_natLt.comp (hj.prod
        (ComputableInDegree.natAdd.comp (hn.prod (ComputableInDegree.const 1))))).mono (d' :=
          1) (e' := 1)
      have h0 := (cid_natEq.comp (hj.prod (ComputableInDegree.const 0))).mono (d' := 1) (e' := 1)
      have hsub := (cid_natSub.comp (hj.prod (ComputableInDegree.const 1))).mono (d' := 1) (e' := 1)
      exact (cid_ite hlt (cid_ite h0 hn hsub) (ComputableInDegree.const 0)).mono.of_enc_eq
        fun ⟨j, n⟩ => by
          congr 1; dsimp only [Function.comp_apply]; rw [circOutWire_mkProgram]
          by_cases hjn : j < n + 1
          · rw [dite_eq_left hjn, ite_eq_left (decide_eq_true hjn)]
            dsimp only [outsF]
            by_cases hj0 : j = 0 <;> simp [hj0]
          · rw [dite_eq_right hjn, ite_eq_right (by simp [hjn])]
  · have hx : ell (v 0) ≤ n := (ell_le_inputMaxEll v 0).trans hv
    have heval : (C n).eval Unbounded.interpretation (encodeTupleBits n v) =
        fun j : Fin (n + 1) => (binSucc0 (v 0)).testBit j.val := by
      funext j
      dsimp only [C, circuit_eval_apply, Function.comp_apply, outsF]
      by_cases hj0 : j.val = 0
      · rw [dite_eq_left hj0, hj0]
        change (mkProgram 1 (linesF n)).eval Unbounded.interpretation (encodeTupleBits n v)
          ⟨0, Nat.zero_lt_one⟩ = (2 * v 0).testBit 0
        rw [← Program.lines_eval, lines_mkProgram, Line.eval]
        simp [linesF, Nat.testBit]
      · rw [dite_eq_right hj0]
        have hjlt : j.val < n + 1 := j.isLt
        have hbit := encodeTupleBits_mul_add v 0 (⟨j.val - 1, by omega⟩ : Fin n)
        simp only [Fin.val_zero, zero_mul, zero_add] at hbit
        change encodeTupleBits n v ⟨j.val - 1, by omega⟩ = (2 * v 0).testBit j.val
        rw [hbit]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        simp [hk, Nat.testBit_succ, show 2 * v 0 / 2 = v 0 by omega]
    rw [heval]
    have hell : ell (binSucc0 (v 0)) ≤ n + 1 := by
      dsimp only [binSucc0]
      rcases Nat.eq_zero_or_pos (v 0) with h0 | hpos
      · simp [h0]
      · rw [ell_two_mul hpos.ne']; omega
    exact decodeBitsNat_testBit_eq hell

/-- Binary successor `s₁(x) = 2 * x + 1` belongs to `LinearFAC0 1`. -/
theorem binSucc1_mem_LinearFAC0 :
    (fun v : Fin 1 → ℕ => binSucc1 (v 0)) ∈ LinearFAC0 1 := by
  let linesF : ∀ n (g : Fin 1), Line Unbounded.signature (1 * n) g.val :=
    fun _ _ => ⟨.and 0, Fin.elim0⟩
  let outsF : ∀ n, Fin (n + 1) → Wire (1 * n) 1 := fun n j =>
    if h : j.val = 0 then .gate ⟨0, Nat.zero_lt_one⟩
    else .input ⟨j.val - 1, by omega⟩
  let C : ∀ n, Circuit Unbounded.signature (1 * n) (n + 1) :=
    fun n => ⟨mkProgram 1 (linesF n), outsF n⟩
  refine ⟨1, 3, fun n => n + 1, C, ?_, fun n v hv => ?_⟩
  · refine
      { depth_le := fun n => by
          refine circuit_depth_le_of_forall (C n) 1 fun j => ?_
          dsimp only [C, circuit_outputDepths_apply, Function.comp_apply, outsF]
          split_ifs
          · exact depths_mkProgram_le 1 (linesF n) (fun _ => 1)
              (fun _ => ⟨Nat.zero_lt_one, fun a => Fin.elim0 a⟩) ⟨0, Nat.zero_lt_one⟩
          · exact Nat.zero_le 1
        size_le := fun n => by
          have h3 : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 8 := by ring
          change 1 * n + 1 + 3 ≤ (n + 2) ^ 3
          omega
        outLen_le := fun n => by
          have h3 : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 8 := by ring
          omega
        arity_le := fun n g => by
          change ((mkProgram 1 (linesF n)).lines g).op.arity ≤ (n + 2) ^ 3
          rw [lines_mkProgram, Line.mapWires_op]
          exact Nat.zero_le _
        cid_size := (ComputableInDegree.const (encIn := encNat) (encMid := encNat) 1).mono
        cid_outLen := (ComputableInDegree.natAdd.comp
          (ComputableInDegree.id'.prod (ComputableInDegree.const 1))).mono
        cid_gateKind := ?_
        cid_gateArity := ((ComputableInDegree.const (encIn := encPair encNat encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun ⟨g, n⟩ => by
          congr 1; rw [circGateArity_mkProgram]; split_ifs <;> rfl
        cid_gateWire := ((ComputableInDegree.const
            (encIn := encPair (encPair encNat encNat) encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun ⟨⟨g, a⟩, n⟩ => by
          congr 1; rw [circGateWire_mkProgram]; split_ifs with h1 h2
          · exact absurd h2 (Nat.not_lt_zero _)
          · rfl
          · rfl
        cid_outWire := ?_ }
    · have hlt := (cid_natLt.comp ((ComputableInDegree.fst encNat encNat).prod
        (ComputableInDegree.const 1))).mono (d' := 1) (e' := 1)
      exact (cid_ite hlt (ComputableInDegree.const (encMid := encNat) 1)
        (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨g, n⟩ => by
          congr 1; dsimp only [Function.comp_apply]; rw [circGateKind_mkProgram]
          by_cases hg : g < 1 <;> simp [hg, linesF]
    · have hj : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have hlt := (cid_natLt.comp (hj.prod
        (ComputableInDegree.natAdd.comp (hn.prod (ComputableInDegree.const 1))))).mono (d' :=
          1) (e' := 1)
      have h0 := (cid_natEq.comp (hj.prod (ComputableInDegree.const 0))).mono (d' := 1) (e' := 1)
      have hsub := (cid_natSub.comp (hj.prod (ComputableInDegree.const 1))).mono (d' := 1) (e' := 1)
      exact (cid_ite hlt (cid_ite h0 hn hsub) (ComputableInDegree.const 0)).mono.of_enc_eq
        fun ⟨j, n⟩ => by
          congr 1; dsimp only [Function.comp_apply]; rw [circOutWire_mkProgram]
          by_cases hjn : j < n + 1
          · rw [dite_eq_left hjn, ite_eq_left (decide_eq_true hjn)]
            dsimp only [outsF]
            by_cases hj0 : j = 0 <;> simp [hj0]
          · rw [dite_eq_right hjn, ite_eq_right (by simp [hjn])]
  · have hx : ell (v 0) ≤ n := (ell_le_inputMaxEll v 0).trans hv
    have heval : (C n).eval Unbounded.interpretation (encodeTupleBits n v) =
        fun j : Fin (n + 1) => (binSucc1 (v 0)).testBit j.val := by
      funext j
      dsimp only [C, circuit_eval_apply, Function.comp_apply, outsF]
      by_cases hj0 : j.val = 0
      · rw [dite_eq_left hj0, hj0]
        change (mkProgram 1 (linesF n)).eval Unbounded.interpretation (encodeTupleBits n v)
          ⟨0, Nat.zero_lt_one⟩ = (2 * v 0 + 1).testBit 0
        rw [← Program.lines_eval, lines_mkProgram, Line.eval]
        simp [linesF, Nat.testBit]
      · rw [dite_eq_right hj0]
        have hjlt : j.val < n + 1 := j.isLt
        have hbit := encodeTupleBits_mul_add v 0 (⟨j.val - 1, by omega⟩ : Fin n)
        simp only [Fin.val_zero, zero_mul, zero_add] at hbit
        change encodeTupleBits n v ⟨j.val - 1, by omega⟩ = (2 * v 0 + 1).testBit j.val
        rw [hbit]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        simp [hk, Nat.testBit_succ, show (2 * v 0 + 1) / 2 = v 0 by omega]
    rw [heval]
    have hell : ell (binSucc1 (v 0)) ≤ n + 1 := by
      dsimp only [binSucc1]; rw [ell_two_mul_add_one]; omega
    exact decodeBitsNat_testBit_eq hell

/-- Binary length `x ↦ ℓ(x)` belongs to `LinearFAC0 1`. -/
theorem ell_mem_LinearFAC0 : (fun v : Fin 1 → ℕ => ell (v 0)) ∈ LinearFAC0 1 := by
  let outLen : ℕ → ℕ := fun n => ell n + 1
  let b2 : ℕ → ℕ := fun n => 1 + n
  let b3 : ℕ → ℕ := fun n => 2 + 2 * n
  let S : ℕ → ℕ := fun n => b3 n + outLen n
  let linesF : ∀ n (g : Fin (S n)), Line Unbounded.signature (1 * n) g.val := fun n g =>
    if hg0 : g.val = 0 then ⟨.or 0, Fin.elim0⟩
    else if hg1 : g.val < b2 n then ⟨.not, fun _ => .input ⟨g.val - 1, by dsimp [b2] at hg1; omega⟩⟩
    else if hg2 : g.val < b3 n then
      let L := g.val - b2 n
      if hL0 : L = 0 then
        ⟨.and n, fun a => .gate ⟨1 + a.val, by
          have ha : a.val < n := a.isLt; dsimp [b2] at hg1 L hL0; omega⟩⟩
      else
        let k := L - 1
        ⟨.and (n - k), fun a =>
          if a.val = 0 then
            .input ⟨k, by dsimp [b2, b3, L, k] at hg1 hg2 hL0 ⊢; omega⟩
          else
            .gate ⟨1 + (k + a.val), by
              have ha : a.val < n - k := a.isLt
              dsimp [b2, b3, L, k] at hg1 hg2 hL0 ha ⊢; omega⟩⟩
    else
      let j := g.val - b3 n
      ⟨.or (n + 1), fun L =>
        if L.val.testBit j then
          .gate ⟨b2 n + L.val, by
            have hL : L.val < n + 1 := L.isLt; dsimp [b2, b3] at hg2 ⊢; omega⟩
        else .gate ⟨0, by dsimp [b3] at hg2; omega⟩⟩
  let outsF : ∀ n, Fin (outLen n) → Wire (1 * n) (S n) := fun n j =>
    .gate ⟨b3 n + j.val, by dsimp [S]; omega⟩
  let C : ∀ n, Circuit Unbounded.signature (1 * n) (outLen n) :=
    fun n => ⟨mkProgram (S n) (linesF n), outsF n⟩
  have cid_out : ComputableInDegree outLen encNat encNat 1 1 :=
    (ComputableInDegree.natAdd.comp (cid_natBitLen.prod (ComputableInDegree.const 1))).mono
  have cid_b2 : ComputableInDegree b2 encNat encNat 1 1 :=
    (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod ComputableInDegree.id')).mono
  have cid_b3 : ComputableInDegree b3 encNat encNat 1 1 :=
    (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 2).prod (cid_constMul 2))).mono
  have cid_S : ComputableInDegree S encNat encNat 1 1 :=
    (ComputableInDegree.natAdd.comp (cid_b3.prod cid_out)).mono
  refine ⟨3, 4, outLen, C, ?_, fun n v hv => ?_⟩
  · refine
      { depth_le := fun n => by
          have hd := depths_mkProgram_le (S n) (linesF n)
            (fun g => if g.val < b2 n then 1 else if g.val < b3 n then 2 else 3)
            (fun g => by
              dsimp only [linesF]
              by_cases hg0 : g.val = 0
              · rw [dite_eq_left hg0, ite_eq_left (by dsimp [b2]; omega)]
                exact ⟨by omega, fun a => Fin.elim0 a⟩
              · rw [dite_eq_right hg0]
                by_cases hg1 : g.val < b2 n
                · rw [dite_eq_left hg1, ite_eq_left hg1]
                  exact ⟨by omega, fun _ => by simp⟩
                · rw [dite_eq_right hg1, ite_eq_right hg1]
                  by_cases hg2 : g.val < b3 n
                  · rw [dite_eq_left hg2, ite_eq_left hg2]
                    by_cases hL0 : g.val - b2 n = 0
                    · rw [dite_eq_left hL0]
                      refine ⟨by omega, fun a => ?_⟩
                      dsimp only [Wire.elim_gate]
                      have ha : a.val < n := a.isLt
                      rw [ite_eq_left (by dsimp [b2]; omega)]; omega
                    · rw [dite_eq_right hL0]
                      refine ⟨by omega, fun a => ?_⟩
                      dsimp only
                      split_ifs
                      · simp
                      · simp only [Wire.elim_gate]
                        have ha : a.val < n - (g.val - b2 n - 1) := a.isLt
                        rw [ite_eq_left (by dsimp [b2, b3] at hg1 hg2 hL0 ha ⊢; omega)]; omega
                  · rw [dite_eq_right hg2, ite_eq_right hg2]
                    refine ⟨by omega, fun a => ?_⟩
                    dsimp only
                    split_ifs <;> simp only [Wire.elim_gate]
                    · have ha : a.val < n + 1 := a.isLt
                      rw [ite_eq_right (by dsimp [b2]; omega),
                        ite_eq_left (by dsimp [b2, b3]; omega)]
                      omega
                    · rw [ite_eq_left (by dsimp [b2]; omega)]; omega)
          refine circuit_depth_le_of_forall (C n) 3 fun j => ?_
          have h := hd ⟨b3 n + j.val, by dsimp [S]; omega⟩
          change (mkProgram (S n) (linesF n)).depths ⟨b3 n + j.val, _⟩ ≤ 3
          dsimp only at h
          have : (if b3 n + j.val < b2 n then 1 else if b3 n + j.val < b3 n then 2 else 3) ≤ 3 := by
            split_ifs <;> omega
          omega
        size_le := fun n => by
          have hl : ell n ≤ n := ell_le_iff.mpr Nat.lt_two_pow_self
          have h4 : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
          change 1 * n + (2 + 2 * n + (ell n + 1)) + 3 ≤ (n + 2) ^ 4
          omega
        outLen_le := fun n => by
          have hl : ell n ≤ n := ell_le_iff.mpr Nat.lt_two_pow_self
          have h4 : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
          dsimp [outLen]; omega
        arity_le := fun n g => by
          have h4 : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
          change ((mkProgram (S n) (linesF n)).lines g).op.arity ≤ (n + 2) ^ 4
          rw [lines_mkProgram, Line.mapWires_op]
          dsimp only [linesF]
          split_ifs <;> simp only [Unbounded.Op.arity] <;> omega
        cid_size := cid_S
        cid_outLen := cid_out
        cid_gateKind := ?_
        cid_gateArity := ?_
        cid_gateWire := ?_
        cid_outWire := ?_ }
    · have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have hfn := cid_ite (cid_natLt.comp (hg.prod (cid_S.comp hn)))
        (cid_ite (cid_natEq.comp (hg.prod (ComputableInDegree.const 0)))
          (ComputableInDegree.const (encMid := encNat) 2)
          (cid_ite (cid_natLt.comp (hg.prod (cid_b2.comp hn))) (ComputableInDegree.const 0)
            (cid_ite (cid_natLt.comp (hg.prod (cid_b3.comp hn))) (ComputableInDegree.const 1)
              (ComputableInDegree.const 2))))
        (ComputableInDegree.const 0)
      refine hfn.mono.of_enc_eq fun ⟨g, n⟩ => ?_
      congr 1; dsimp only [Function.comp_apply]; rw [circGateKind_mkProgram]
      by_cases hgS : g < S n
      · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
        dsimp only [linesF]
        by_cases h0 : g = 0
        · simp [h0]
        · rw [dite_eq_right h0, ite_eq_right (by simp [h0])]
          by_cases h1 : g < b2 n
          · simp [h1]
          · rw [dite_eq_right h1, ite_eq_right (by simp [h1])]
            by_cases h2 : g < b3 n
            · rw [dite_eq_left h2, ite_eq_left (decide_eq_true h2)]
              split_ifs <;> rfl
            · simp [h2]
      · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
    · have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have hL := (cid_natSub.comp (hg.prod (cid_b2.comp hn))).mono (d' := 1) (e' := 1)
      have h2A := (cid_ite (cid_natEq.comp (hL.prod (ComputableInDegree.const 0))) hn
        (cid_natSub.comp (hn.prod (cid_natSub.comp (hL.prod (ComputableInDegree.const 1)))))).mono
          (d' := 1) (e' := 1)
      have hn1 := (ComputableInDegree.natAdd.comp (hn.prod (ComputableInDegree.const 1))).mono
        (d' := 1) (e' := 1)
      have hfn := cid_ite (cid_natLt.comp (hg.prod (cid_S.comp hn)))
        (cid_ite (cid_natEq.comp (hg.prod (ComputableInDegree.const 0)))
          (ComputableInDegree.const 0)
          (cid_ite (cid_natLt.comp (hg.prod (cid_b2.comp hn))) (ComputableInDegree.const 1)
            (cid_ite (cid_natLt.comp (hg.prod (cid_b3.comp hn))) h2A hn1)))
        (ComputableInDegree.const 0)
      refine hfn.mono.of_enc_eq fun ⟨g, n⟩ => ?_
      congr 1; dsimp only [Function.comp_apply]; rw [circGateArity_mkProgram]
      by_cases hgS : g < S n
      · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
        dsimp only [linesF]
        by_cases h0 : g = 0
        · simp [h0]
        · rw [dite_eq_right h0, ite_eq_right (by simp [h0])]
          by_cases h1 : g < b2 n
          · simp [h1]
          · rw [dite_eq_right h1, ite_eq_right (by simp [h1])]
            by_cases h2 : g < b3 n
            · rw [dite_eq_left h2, ite_eq_left (decide_eq_true h2)]
              by_cases hL0 : g - b2 n = 0 <;> simp [hL0]
            · simp [h2]
      · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
    · let enc2 := encPair encNat encNat
      let enc3 := encPair enc2 encNat
      have hg : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.1) enc3 encNat 1 1 :=
        ((ComputableInDegree.fst encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
      have ha : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.2) enc3 encNat 1 1 :=
        ((ComputableInDegree.snd encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
      have hn : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.2) enc3 encNat 1 1 :=
        ComputableInDegree.snd enc2 encNat
      have hbr1 := (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 1)))
        (cid_natSub.comp (hg.prod (ComputableInDegree.const 1)))
          (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
      have hL2 := (cid_natSub.comp (hg.prod (cid_b2.comp hn))).mono (d' := 1) (e' := 1)
      have hk2 := (cid_natSub.comp (hL2.prod (ComputableInDegree.const 1))).mono (d' := 1) (e' := 1)
      have hbr2 := (cid_ite (cid_natEq.comp (hL2.prod (ComputableInDegree.const 0)))
        (cid_ite (cid_natLt.comp (ha.prod hn))
          (ComputableInDegree.natAdd.comp (hn.prod
            (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod ha))))
          (ComputableInDegree.const 0))
        (cid_ite (cid_natLt.comp (ha.prod (cid_natSub.comp (hn.prod hk2))))
          (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0))) hk2
            (ComputableInDegree.natAdd.comp (hn.prod
              (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod
                (ComputableInDegree.natAdd.comp (hk2.prod ha)))))))
          (ComputableInDegree.const 0))).mono (d' := 1) (e' := 1)
      have hj3 := (cid_natSub.comp (hg.prod (cid_b3.comp hn))).mono (d' := 1) (e' := 1)
      have htb := (cid_natTestBit.comp (ha.prod hj3)).mono (d' := 1) (e' := 1)
      have hbr3 := (cid_ite (cid_natLt.comp (ha.prod
          (ComputableInDegree.natAdd.comp (hn.prod (ComputableInDegree.const 1)))))
        (cid_ite htb
          (ComputableInDegree.natAdd.comp (hn.prod
            (ComputableInDegree.natAdd.comp ((cid_b2.comp hn).prod ha))))
          hn)
        (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
      have hfn := cid_ite (cid_natLt.comp (hg.prod (cid_S.comp hn)))
        (cid_ite (cid_natEq.comp (hg.prod (ComputableInDegree.const 0)))
          (ComputableInDegree.const 0)
          (cid_ite (cid_natLt.comp (hg.prod (cid_b2.comp hn))) hbr1
            (cid_ite (cid_natLt.comp (hg.prod (cid_b3.comp hn))) hbr2 hbr3)))
        (ComputableInDegree.const 0)
      refine hfn.mono.of_enc_eq fun ⟨⟨g, a⟩, n⟩ => ?_
      congr 1; dsimp only [Function.comp_apply]; rw [circGateWire_mkProgram]
      by_cases hgS : g < S n
      · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
        generalize hl : linesF n ⟨g, hgS⟩ = l
        dsimp only [linesF] at hl
        by_cases h0 : g = 0
        · rw [dite_eq_left h0] at hl; subst l; simp [h0]
        · rw [dite_eq_right h0] at hl; rw [ite_eq_right (by simp [h0])]
          by_cases h1 : g < b2 n
          · rw [dite_eq_left h1] at hl; subst l; rw [ite_eq_left (decide_eq_true h1)]
            by_cases ha1 : a < 1 <;> simp [ha1]
          · rw [dite_eq_right h1] at hl; rw [ite_eq_right (by simp [h1])]
            by_cases h2 : g < b3 n
            · rw [dite_eq_left h2] at hl; rw [ite_eq_left (decide_eq_true h2)]
              by_cases hL0 : g - b2 n = 0
              · rw [dite_eq_left hL0] at hl; subst l; rw [ite_eq_left (decide_eq_true hL0)]
                by_cases han : a < n <;> simp [han]
              · rw [dite_eq_right hL0] at hl; subst l; rw [ite_eq_right (by simp [hL0])]
                by_cases han : a < n - (g - b2 n - 1)
                · rw [dite_eq_left han, ite_eq_left (decide_eq_true han)]
                  by_cases ha0 : a = 0 <;> simp [ha0]
                · simp [han]
            · rw [dite_eq_right h2] at hl; subst l; rw [ite_eq_right (by simp [h2])]
              by_cases han : a < n + 1
              · rw [dite_eq_left han, ite_eq_left (decide_eq_true han)]
                by_cases htb : a.testBit (g - b3 n) = true <;> simp [htb]
              · simp [han]
      · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
    · have hj : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have hval := (ComputableInDegree.natAdd.comp
        (hn.prod (ComputableInDegree.natAdd.comp ((cid_b3.comp hn).prod hj)))).mono (d' := 1) (e' :=
          1)
      exact (cid_ite (cid_natLt.comp (hj.prod (cid_out.comp hn))) hval
        (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨j, n⟩ => by
          congr 1; rw [circOutWire_mkProgram]
          by_cases hjn : j < outLen n <;> simp [hjn, outsF]
  · let x := v 0
    have hx : ell x ≤ n := (ell_le_inputMaxEll v 0).trans hv
    let inp : BitString (1 * n) := encodeTupleBits n v
    have hG0 : (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
        (.gate ⟨0, by dsimp [S, b3]; omega⟩) = false := by
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨0, _⟩ = false
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]; simp [linesF]
    have hG1 : ∀ i (hi : i < n),
        (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨1 + i, by dsimp [S, b3]; omega⟩) = !x.testBit i := by
      intro i hi
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨1 + i, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by omega), dite_eq_left (show 1 + i < b2 n by dsimp [b2]; omega)]
      rw [Unbounded.interpretation_not]
      have hbit := encodeTupleBits_mul_add v 0 ⟨i, hi⟩
      simpa [inp, x, Wire.elim, Nat.add_sub_cancel_left] using congrArg (!·) hbit
    have hG2 : ∀ L (hL : L ≤ n),
        (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨b2 n + L, by dsimp [S, b3, b2]; omega⟩) = decide (ell x = L) := by
      intro L hL
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨b2 n + L, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b2]; omega), dite_eq_right (by omega),
        dite_eq_left (by dsimp [b2, b3]; omega)]
      cases L with
      | zero =>
        rw [dite_eq_left (Nat.add_sub_cancel_left _ _), Unbounded.interpretation_and]
        congr 1; apply propext; rw [ell_eq_iff_bits hx hL]
        constructor
        · intro hall i
          have h1 := hall i
          change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
            (.gate ⟨1 + i.val, _⟩) = true at h1
          rw [hG1 i.val i.isLt] at h1; simpa using h1
        · intro hall a
          change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
            (.gate ⟨1 + a.val, _⟩) = true
          rw [hG1 a.val a.isLt, hall a]; rfl
      | succ k =>
        have hksub : b2 n + (k + 1) - b2 n - 1 = k := by omega
        have hne : ¬(b2 n + (k + 1) - b2 n = 0) := by omega
        rw [dite_eq_right hne, Unbounded.interpretation_and]
        congr 1; apply propext; rw [ell_eq_iff_bits hx hL]
        constructor
        · intro hall
          refine ⟨?_, fun i => ?_⟩
          · have h0 := hall ⟨0, by omega⟩
            simp only [Function.comp_apply, ↓reduceIte, hksub] at h0
            have hbit := encodeTupleBits_mul_add v 0 (⟨k, by omega⟩ : Fin n)
            simp only [Fin.val_zero, zero_mul, zero_add] at hbit
            simpa [Program.trace, inp, x, Wire.elim, hbit] using h0
          · have hi := hall ⟨i.val + 1, by omega⟩
            simp only [Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte, hksub] at hi
            change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
              (.gate ⟨1 + (k + (i.val + 1)), _⟩) = true at hi
            rw [hG1 (k + (i.val + 1)) (by omega)] at hi
            simpa [show k + 1 + i.val = k + (i.val + 1) by omega] using hi
        · rintro ⟨hk, hhi⟩ a
          by_cases ha0 : a.val = 0
          · simp only [Function.comp_apply, ha0, ↓reduceIte, hksub]
            have hbit := encodeTupleBits_mul_add v 0 (⟨k, by omega⟩ : Fin n)
            simp only [Fin.val_zero, zero_mul, zero_add] at hbit
            simpa [Program.trace, inp, x, Wire.elim, hbit] using hk
          · simp only [Function.comp_apply, ha0, ↓reduceIte, hksub]
            change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
              (.gate ⟨1 + (k + a.val), _⟩) = true
            rw [hG1 (k + a.val) (by omega)]
            have h' := hhi ⟨a.val - 1, by omega⟩
            simp only [show k + 1 + (a.val - 1) = k + a.val by omega] at h'
            rw [h']; rfl
    have heval : (C n).eval Unbounded.interpretation inp =
        fun j : Fin (outLen n) => (ell x).testBit j.val := by
      funext j
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp
        ⟨b3 n + j.val, _⟩ = (ell x).testBit j.val
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b3]; omega), dite_eq_right (by dsimp [b2, b3]; omega),
        dite_eq_right (by omega)]
      rw [Unbounded.interpretation_or]
      simp only [Function.comp_apply, Nat.add_sub_cancel_left]
      have hiff : (∃ L : Fin (n + 1),
          (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
            (wireCastLE (Nat.le_of_lt (show b3 n + j.val < S n by
              have := j.isLt; dsimp [S]; omega))
              (if L.val.testBit j.val then
                (.gate ⟨b2 n + L.val, by have := L.isLt; dsimp [b3, b2]; omega⟩ :
                  Wire (1 * n) (b3 n + j.val))
              else
                (.gate ⟨0, by dsimp [b3, b2]; omega⟩ : Wire (1 * n) (b3 n + j.val)))) =
            true) ↔ (ell x).testBit j.val = true := by
        constructor
        · rintro ⟨L, hL⟩
          cases htb : L.val.testBit j.val
          · simp only [htb, Bool.false_eq_true, ↓reduceIte, wireCastLE_gate] at hL
            rw [hG0] at hL; simp at hL
          · simp only [htb, ↓reduceIte, wireCastLE_gate] at hL
            rw [hG2 L.val (Nat.le_of_lt_succ L.isLt), decide_eq_true_eq] at hL
            rwa [hL]
        · intro htb
          refine ⟨⟨ell x, Nat.lt_succ_of_le hx⟩, ?_⟩
          simp only [htb, ↓reduceIte, wireCastLE_gate]
          rw [hG2 (ell x) hx]; simp
      cases hb : (ell x).testBit j.val
      · exact decide_eq_false fun h => by
          have h1 : (ell x).testBit j.val = true := hiff.mp h
          rw [h1] at hb; simp at hb
      · exact decide_eq_true (hiff.mpr hb)
    rw [heval]
    have hell2 : ell (ell x) ≤ outLen n := by
      dsimp [outLen]; exact (ell_mono hx).trans (Nat.le_succ _)
    exact decodeBitsNat_testBit_eq hell2

/-- `bitFun x y = (x.testBit y).toNat` belongs to `LinearFAC0 2`. -/
theorem bitFun_mem_LinearFAC0 :
    (fun v : Fin 2 → ℕ => bitFun (v 0) (v 1)) ∈ LinearFAC0 2 := by
  let S : ℕ → ℕ := fun n => 2 * n + 1
  let linesF : ∀ n (g : Fin (S n)), Line Unbounded.signature (2 * n) g.val := fun n g =>
    if hg0 : g.val < n then ⟨.not, fun _ => .input ⟨n + g.val, by omega⟩⟩
    else if hg1 : g.val < 2 * n then
      let j := g.val - n
      ⟨.and (n + 1), fun a =>
        if ha : a.val < n then
          if j.testBit a.val then .input ⟨n + a.val, by omega⟩
          else .gate ⟨a.val, by omega⟩
        else .input ⟨j, by omega⟩⟩
    else ⟨.or n, fun j => .gate ⟨n + j.val, by
      have hj : j.val < n := j.isLt; have hg : g.val < 2 * n + 1 := g.isLt; omega⟩⟩
  let outsF : ∀ n, Fin 1 → Wire (2 * n) (S n) := fun n _ => .gate ⟨2 * n, by dsimp [S]; omega⟩
  let C : ∀ n, Circuit Unbounded.signature (2 * n) 1 :=
    fun n => ⟨mkProgram (S n) (linesF n), outsF n⟩
  have cid_S : ComputableInDegree S encNat encNat 1 1 :=
    (ComputableInDegree.natAdd.comp ((cid_constMul 2).prod (ComputableInDegree.const 1))).mono
  refine ⟨3, 4, fun _ => 1, C, ?_, fun n v hv => ?_⟩
  · refine
      { depth_le := fun n => by
          have hd := depths_mkProgram_le (S n) (linesF n)
            (fun g => if g.val < n then 1 else if g.val < 2 * n then 2 else 3)
            (fun g => by
              dsimp only [linesF]
              by_cases hg0 : g.val < n
              · rw [dite_eq_left hg0, ite_eq_left hg0]
                exact ⟨by omega, fun _ => by simp⟩
              · rw [dite_eq_right hg0, ite_eq_right hg0]
                by_cases hg1 : g.val < 2 * n
                · rw [dite_eq_left hg1, ite_eq_left hg1]
                  refine ⟨by omega, fun a => ?_⟩
                  dsimp only
                  split_ifs with h1 h2
                  · simp
                  · simp [h1]
                  · simp
                · rw [dite_eq_right hg1, ite_eq_right hg1]
                  refine ⟨by omega, fun j => ?_⟩
                  have hj : j.val < n := j.isLt
                  simp only [Wire.elim_gate]
                  rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega)
          refine circuit_depth_le_of_forall (C n) 3 fun j => ?_
          have h := hd ⟨2 * n, by dsimp [S]; omega⟩
          change (mkProgram (S n) (linesF n)).depths ⟨2 * n, _⟩ ≤ 3
          dsimp only at h
          have : (if 2 * n < n then 1 else if 2 * n < 2 * n then 2 else 3) ≤ 3 := by
            split_ifs <;> omega
          omega
        size_le := fun n => by
          have h4 : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
          change 2 * n + (2 * n + 1) + 3 ≤ (n + 2) ^ 4
          omega
        outLen_le := fun n => by
          have h4 : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
          omega
        arity_le := fun n g => by
          have h4 : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
          change ((mkProgram (S n) (linesF n)).lines g).op.arity ≤ (n + 2) ^ 4
          rw [lines_mkProgram, Line.mapWires_op]
          dsimp only [linesF]; split_ifs <;> simp only [Unbounded.Op.arity] <;> omega
        cid_size := cid_S
        cid_outLen := (ComputableInDegree.const (encIn := encNat) (encMid := encNat) 1).mono
        cid_gateKind := ?_
        cid_gateArity := ?_
        cid_gateWire := ?_
        cid_outWire := ?_ }
    · have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have hfn := cid_ite (cid_natLt.comp (hg.prod (cid_S.comp hn)))
        (cid_ite (cid_natLt.comp (hg.prod hn)) (ComputableInDegree.const (encMid := encNat) 0)
          (cid_ite (cid_natLt.comp (hg.prod ((cid_constMul 2).comp hn)))
            (ComputableInDegree.const 1)
            (ComputableInDegree.const 2)))
        (ComputableInDegree.const 0)
      refine hfn.mono.of_enc_eq fun ⟨g, n⟩ => ?_
      congr 1; dsimp only [Function.comp_apply]; rw [circGateKind_mkProgram]
      by_cases hgS : g < S n
      · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
        dsimp only [linesF]
        by_cases h0 : g < n
        · simp [h0]
        · rw [dite_eq_right h0, ite_eq_right (by simp [h0])]
          by_cases h1 : g < 2 * n <;> simp [h1]
      · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
    · have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have hn1 := (ComputableInDegree.natAdd.comp (hn.prod (ComputableInDegree.const 1))).mono
        (d' := 1) (e' := 1)
      have hfn := cid_ite (cid_natLt.comp (hg.prod (cid_S.comp hn)))
        (cid_ite (cid_natLt.comp (hg.prod hn)) (ComputableInDegree.const 1)
          (cid_ite (cid_natLt.comp (hg.prod ((cid_constMul 2).comp hn))) hn1 hn))
        (ComputableInDegree.const 0)
      refine hfn.mono.of_enc_eq fun ⟨g, n⟩ => ?_
      congr 1; dsimp only [Function.comp_apply]; rw [circGateArity_mkProgram]
      by_cases hgS : g < S n
      · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
        dsimp only [linesF]
        by_cases h0 : g < n
        · simp [h0]
        · rw [dite_eq_right h0, ite_eq_right (by simp [h0])]
          by_cases h1 : g < 2 * n <;> simp [h1]
      · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
    · let enc2 := encPair encNat encNat
      let enc3 := encPair enc2 encNat
      have hg : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.1) enc3 encNat 1 1 :=
        ((ComputableInDegree.fst encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
      have ha : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.2) enc3 encNat 1 1 :=
        ((ComputableInDegree.snd encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
      have hn : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.2) enc3 encNat 1 1 :=
        ComputableInDegree.snd enc2 encNat
      have h2n := ((cid_constMul 2).comp hn).mono (d' := 1) (e' := 1)
      have hbr0 := (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 1)))
        (ComputableInDegree.natAdd.comp (hn.prod hg)) (ComputableInDegree.const 0)).mono (d' :=
          1) (e' := 1)
      have hj1 := (cid_natSub.comp (hg.prod hn)).mono (d' := 1) (e' := 1)
      have hbr1 := (cid_ite (cid_natLt.comp (ha.prod
          (ComputableInDegree.natAdd.comp (hn.prod (ComputableInDegree.const 1)))))
        (cid_ite (cid_natLt.comp (ha.prod hn))
          (cid_ite (cid_natTestBit.comp (hj1.prod ha))
            (ComputableInDegree.natAdd.comp (hn.prod ha))
            (ComputableInDegree.natAdd.comp (h2n.prod ha)))
          hj1)
        (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
      have hbr2 := (cid_ite (cid_natLt.comp (ha.prod hn))
        (ComputableInDegree.natAdd.comp (h2n.prod (ComputableInDegree.natAdd.comp (hn.prod ha))))
        (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
      have hfn := cid_ite (cid_natLt.comp (hg.prod (cid_S.comp hn)))
        (cid_ite (cid_natLt.comp (hg.prod hn)) hbr0
          (cid_ite (cid_natLt.comp (hg.prod h2n)) hbr1 hbr2))
        (ComputableInDegree.const 0)
      refine hfn.mono.of_enc_eq fun ⟨⟨g, a⟩, n⟩ => ?_
      congr 1; dsimp only [Function.comp_apply]; rw [circGateWire_mkProgram]
      by_cases hgS : g < S n
      · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
        generalize hl : linesF n ⟨g, hgS⟩ = l
        dsimp only [linesF] at hl
        by_cases h0 : g < n
        · rw [dite_eq_left h0] at hl; subst l; rw [ite_eq_left (decide_eq_true h0)]
          by_cases ha1 : a < 1 <;> simp [ha1]
        · rw [dite_eq_right h0] at hl; rw [ite_eq_right (by simp [h0])]
          by_cases h1 : g < 2 * n
          · rw [dite_eq_left h1] at hl; subst l; rw [ite_eq_left (decide_eq_true h1)]
            by_cases ha1 : a < n + 1
            · rw [dite_eq_left ha1, ite_eq_left (decide_eq_true ha1)]; dsimp only
              by_cases han : a < n
              · rw [dite_eq_left han, ite_eq_left (decide_eq_true han)]
                by_cases htb : (g - n).testBit a = true <;> simp [htb]
              · rw [dite_eq_right han, ite_eq_right (by simp [han])]; rfl
            · simp [ha1]
          · rw [dite_eq_right h1] at hl; subst l; rw [ite_eq_right (by simp [h1])]
            by_cases han : a < n <;> simp [han]
      · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
    · have hj : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      exact (cid_ite (cid_natLt.comp (hj.prod (ComputableInDegree.const 1)))
        ((cid_constMul 4).comp hn) (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨j, n⟩ => by
          congr 1; dsimp only [Function.comp_apply]; rw [circOutWire_mkProgram]
          by_cases hj1 : j < 1
          · simp [hj1, outsF]; omega
          · simp [hj1]
  · let x := v 0
    let y := v 1
    have hx : ell x ≤ n := (ell_le_inputMaxEll v 0).trans hv
    have hy : ell y ≤ n := (ell_le_inputMaxEll v 1).trans hv
    let inp : BitString (2 * n) := encodeTupleBits n v
    have hG0 : ∀ r (hr : r < n),
        (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨r, by dsimp [S]; omega⟩) = !y.testBit r := by
      intro r hr
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨r, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_left hr, Unbounded.interpretation_not]
      have hbit := encodeTupleBits_mul_add v 1 ⟨r, hr⟩
      simp only [Fin.val_one, one_mul] at hbit
      simpa [inp, y, Wire.elim] using congrArg (!·) hbit
    have hG1 : ∀ j (hj : j < n),
        (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨n + j, by dsimp [S]; omega⟩) = decide (y = j ∧ x.testBit j = true) := by
      intro j hj
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨n + j, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by omega), dite_eq_left (by omega), Unbounded.interpretation_and]
      simp only [Function.comp_apply, Nat.add_sub_cancel_left]
      have hyeq : (∀ r : Fin n, y.testBit r.val = j.testBit r.val) ↔ y = j := by
        constructor
        · intro hall
          refine Nat.eq_of_testBit_eq fun r => ?_
          by_cases hr : r < n
          · exact hall ⟨r, hr⟩
          · have h1 := Nat.testBit_lt_two_pow ((lt_two_pow_ell y).trans_le
              (Nat.pow_le_pow_right (by decide) (show ell y ≤ r by omega)))
            have h2 := Nat.testBit_lt_two_pow ((hj.trans (Nat.lt_two_pow_self (n := n))).trans_le
              (Nat.pow_le_pow_right (by decide) (show n ≤ r by omega)))
            rw [h1, h2]
        · rintro rfl _; rfl
      congr 1; apply propext
      rw [← hyeq]
      constructor
      · intro hall
        refine ⟨fun r => ?_, ?_⟩
        · have h := hall ⟨r.val, by omega⟩
          simp only [r.isLt, ↓reduceDIte] at h
          cases hjb : j.testBit r.val
          · simp only [hjb, Bool.false_eq_true, ↓reduceIte, wireCastLE_gate] at h
            change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
              (.gate ⟨r.val, _⟩) = true at h
            rw [hG0 r.val r.isLt] at h; simpa using h
          · simp only [hjb, ↓reduceIte, wireCastLE_input] at h
            have hbit := encodeTupleBits_mul_add v 1 r
            simp only [Fin.val_one, one_mul] at hbit
            simpa [Program.trace, inp, y, hbit] using h
        · have h := hall ⟨n, by omega⟩
          simp only [lt_irrefl, ↓reduceDIte, wireCastLE_input] at h
          have hbit := encodeTupleBits_mul_add v 0 ⟨j, hj⟩
          simp only [Fin.val_zero, zero_mul, zero_add] at hbit
          simpa [Program.trace, inp, x, hbit] using h
      · rintro ⟨hall, hxj⟩ a
        by_cases ha : a.val < n
        · simp only [ha, ↓reduceDIte]
          cases hjb : j.testBit a.val
          · simp only [Bool.false_eq_true, ↓reduceIte, wireCastLE_gate]
            change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
              (.gate ⟨a.val, _⟩) = true
            rw [hG0 a.val ha, hall ⟨a.val, ha⟩, hjb]; rfl
          · simp only [↓reduceIte, wireCastLE_input]
            have hbit := encodeTupleBits_mul_add v 1 ⟨a.val, ha⟩
            simp only [Fin.val_one, one_mul] at hbit
            have hyb : y.testBit a.val = true := (hall ⟨a.val, ha⟩).trans hjb
            simpa [Program.trace, inp, y, hbit] using hyb
        · simp only [ha, ↓reduceDIte, wireCastLE_input]
          have hbit := encodeTupleBits_mul_add v 0 ⟨j, hj⟩
          simp only [Fin.val_zero, zero_mul, zero_add] at hbit
          simpa [Program.trace, inp, x, hbit] using hxj
    have hout0 : (C n).eval Unbounded.interpretation inp 0 = x.testBit y := by
      change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp
        ⟨2 * n, _⟩ = x.testBit y
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), Unbounded.interpretation_or]
      simp only [Function.comp_apply]
      have hiff : (∃ j : Fin n,
          (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
            (.gate ⟨n + j.val, by dsimp [S]; omega⟩) = true) ↔ x.testBit y = true := by
        constructor
        · rintro ⟨j, hj⟩
          rw [hG1 j.val j.isLt, decide_eq_true_eq] at hj
          rw [hj.1]; exact hj.2
        · intro hxy
          have hylt : y < n := by
            by_contra hge
            have hf := Nat.testBit_lt_two_pow ((lt_two_pow_ell x).trans_le
              (Nat.pow_le_pow_right (by decide) (show ell x ≤ y by omega)))
            rw [hf] at hxy; exact Bool.false_ne_true hxy
          refine ⟨⟨y, hylt⟩, ?_⟩
          rw [hG1 y hylt, decide_eq_true_eq]
          exact ⟨rfl, hxy⟩
      cases hb : x.testBit y
      · exact decide_eq_false fun h => by rw [hiff.mp h] at hb; simp at hb
      · exact decide_eq_true (hiff.mpr hb)
    change decodeBitsNat ((C n).eval Unbounded.interpretation inp) = bitFun x y
    simp only [decodeBitsNat_eq_sum, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, hout0,
      bitFun_eq_testBit]


end Papers.arxiv_2508_19392
