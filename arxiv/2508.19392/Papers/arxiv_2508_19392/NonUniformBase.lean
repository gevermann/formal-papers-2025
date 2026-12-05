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

public import Papers.arxiv_2508_19392.Circuits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Uniform `FAC⁰` and Closure under Composition

Defines non-uniform polynomial-size constant-depth unbounded fan-in Boolean circuit families
(`NonUniformFAC0`), proves that `FAC0` and `LinearFAC0` embed into `NonUniformFAC0`, and proves
closure of `NonUniformFAC0` under multi-ary composition (`comp_mem_NonUniformFAC0`).
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Non-uniform polynomial-size constant-depth unbounded fan-in Boolean circuit function class
(`FAC⁰` without uniformity restrictions). -/
@[expose] def NonUniformFAC0 : FuncClass :=
  fun p => {f | ∃ (d K : ℕ) (outLen : ℕ → ℕ)
    (C : ∀ n, Circuit Unbounded.signature (p * n) (outLen n)),
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, p * n + (C n).size + 3 ≤ (n + 2) ^ K) ∧
    (∀ n, outLen n ≤ (n + 2) ^ K) ∧
    CircuitFamilyComputes Unbounded.interpretation C f}

/-- Every `DLOGTIME`-uniform `FAC⁰` function belongs to `NonUniformFAC0`. -/
theorem fac0_subset_NonUniformFAC0 : FuncClassSub FAC0 NonUniformFAC0 := by
  intro p f hf
  rw [mem_FAC0_iff] at hf
  rcases hf with ⟨d, K, outLen, C, hU, hComp⟩
  exact ⟨d, K, outLen, C, hU.depth_le, hU.size_le, hU.outLen_le, hComp⟩

/-- Every `LinearFAC0` function belongs to `NonUniformFAC0`. -/
theorem linearFAC0_subset_NonUniformFAC0 : FuncClassSub LinearFAC0 NonUniformFAC0 :=
  fun p _ hf => fac0_subset_NonUniformFAC0 p (linearFAC0_subset_FAC0 p hf)

/-- Helper: decoding a bitstring of length `m` has bit-length at most `m`. -/
theorem ell_decodeBitsNat_le {m : ℕ} (w : BitString m) : ell (decodeBitsNat w) ≤ m := by
  rw [ell_le_iff, decodeBitsNat_eq_range]
  have haux : ∀ k, (∑ i ∈ range k,
      (if hi : i < m then (w ⟨i, hi⟩).toNat else 0) * 2 ^ i) < 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hle1 : (if hi : k < m then (w ⟨k, hi⟩).toNat else 0) ≤ 1 := by
        split_ifs with hi
        · cases w ⟨k, hi⟩ <;> decide
        · omega
      have hmul : (if hi : k < m then (w ⟨k, hi⟩).toNat else 0) * 2 ^ k ≤ 1 * 2 ^ k :=
        Nat.mul_le_mul_right _ hle1
      omega
  exact haux m

/-- `NonUniformFAC0` is closed under multi-ary composition. -/
theorem comp_mem_NonUniformFAC0 {p q : ℕ} {f : (Fin q → ℕ) → ℕ}
    {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : f ∈ NonUniformFAC0 q) (hgs : ∀ j, gs j ∈ NonUniformFAC0 p) :
    (fun x : Fin p → ℕ => f (fun j => gs j x)) ∈ NonUniformFAC0 p := by
  classical
  rcases hf with ⟨df, Kf, outF, Cf, hdf, hsf, hof, hcf⟩
  choose dg Kg outG Cg hdg hsg hog hcg using hgs
  let Dg : ℕ := Finset.univ.sup dg
  let Kmax : ℕ := Finset.univ.sup Kg
  let M : ℕ → ℕ := fun n => (n + 2) ^ Kmax + 1
  let Sg : ℕ → ℕ := fun n => (n + 2) ^ Kmax + 1
  let bF : ℕ → ℕ := fun n => 1 + q * Sg n
  let S : ℕ → ℕ := fun n => bF n + (Cf (M n)).size
  have hCg_le : ∀ j n, (Cg j n).size < Sg n := fun j n => by
    have h1 := hsg j n
    have h2 : (n + 2) ^ Kg j ≤ (n + 2) ^ Kmax :=
      Nat.pow_le_pow_right (by omega) (Finset.le_sup (f := Kg) (Finset.mem_univ j))
    dsimp [Sg]; omega
  have houtG_le : ∀ j n, outG j n ≤ M n := fun j n => by
    have h1 := hog j n
    have h2 : (n + 2) ^ Kg j ≤ (n + 2) ^ Kmax :=
      Nat.pow_le_pow_right (by omega) (Finset.le_sup (f := Kg) (Finset.mem_univ j))
    dsimp [M]; omega
  have hM_pos : ∀ n, 0 < M n := fun n => by dsimp [M]; omega
  have hSg_pos : ∀ n, 0 < Sg n := fun n => by dsimp [Sg]; omega
  let inMapF (n : ℕ) (idx : Fin (q * M n)) : Wire (p * n) (bF n) :=
    let j := idx.val / M n
    let r := idx.val % M n
    have hj : j < q := (Nat.div_lt_iff_lt_mul (hM_pos n)).mpr idx.isLt
    if hr : r < outG ⟨j, hj⟩ n then
      match (Cg ⟨j, hj⟩ n).outputs ⟨r, hr⟩ with
      | .input i => .input i
      | .gate m => .gate ⟨1 + j * Sg n + m.val, by
          have hm : m.val < Sg n := lt_trans m.isLt (hCg_le ⟨j, hj⟩ n)
          have hmul : (j + 1) * Sg n ≤ q * Sg n := Nat.mul_le_mul_right _ hj
          rw [Nat.succ_mul] at hmul; dsimp [bF]; omega⟩
    else .gate ⟨0, by dsimp [bF]; omega⟩
  let linesF (n : ℕ) (g : Fin (S n)) : Line Unbounded.signature (p * n) g.val :=
    if hg0 : g.val = 0 then ⟨.or 0, Fin.elim0⟩
    else if hg1 : g.val < bF n then
      let j := (g.val - 1) / Sg n
      let r := (g.val - 1) % Sg n
      have hj : j < q := (Nat.div_lt_iff_lt_mul (hSg_pos n)).mpr (by dsimp [bF] at hg1; omega)
      if hr : r < (Cg ⟨j, hj⟩ n).size then
        let line := (Cg ⟨j, hj⟩ n).program.lines ⟨r, hr⟩
        ⟨line.op, fun a =>
          match hw : line.wires a with
          | .input i => .input i
          | .gate m => .gate ⟨1 + j * Sg n + m.val, by
              have hlt := program_lines_wire_lt (Cg ⟨j, hj⟩ n).program ⟨r, hr⟩ a m hw
              dsimp only at hlt
              have hdm : (g.val - 1) = j * Sg n + r := by
                have := Nat.div_add_mod (g.val - 1) (Sg n)
                dsimp [j, r]; rw [mul_comm]; omega
              omega⟩⟩
      else ⟨.or 0, Fin.elim0⟩
    else
      let r : Fin (Cf (M n)).size := ⟨g.val - bF n, by have := g.isLt; dsimp [S] at this; omega⟩
      let line := (Cf (M n)).program.lines r
      ⟨line.op, fun a =>
        match hw : line.wires a with
        | .input idx => wireCastLE (by omega) (inMapF n idx)
        | .gate m => .gate ⟨bF n + m.val, by
            have hlt := program_lines_wire_lt (Cf (M n)).program r a m hw
            dsimp [r] at hlt; omega⟩⟩
  let outsF (n : ℕ) (k : Fin (outF (M n))) : Wire (p * n) (S n) :=
    match (Cf (M n)).outputs k with
    | .input idx => wireCastLE (by dsimp [S]; omega) (inMapF n idx)
    | .gate m => .gate ⟨bF n + m.val, by dsimp [S]; omega⟩
  let C : ∀ n, Circuit Unbounded.signature (p * n) (outF (M n)) :=
    fun n => ⟨mkProgram (S n) (linesF n), outsF n⟩
  have hG0 : ∀ n inp,
      (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
        (.gate ⟨0, by dsimp [S, bF]; omega⟩) = false ∧
      (mkProgram (S n) (linesF n)).depths ⟨0, by dsimp [S, bF]; omega⟩ ≤ 1 := by
    intro n inp
    constructor
    · change (mkProgram (S n) (linesF n)).eval Unbounded.interpretation inp ⟨0, _⟩ = false
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      simp [Line.mapWires, linesF]
    · rw [program_depths_eq, lines_mkProgram]
      simp only [Line.depth, Line.mapWires, linesF, ↓reduceDIte, Unbounded.Op.arity]
      exact Nat.add_le_add_right (foldl_max_le _ 0 0 le_rfl fun c => Fin.elim0 c) 1
  have hSubG : ∀ n inp (j : Fin q),
      (∀ r : Fin (Cg j n).size,
        (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨1 + j.val * Sg n + r.val, by
            have hr : r.val < Sg n := lt_trans r.isLt (hCg_le j n)
            have hmul : (j.val + 1) * Sg n ≤ q * Sg n := Nat.mul_le_mul_right _ j.isLt
            rw [Nat.succ_mul] at hmul; dsimp [S, bF]; omega⟩) =
        (Cg j n).program.trace Unbounded.interpretation inp (.gate r)) ∧
      (∀ r : Fin (Cg j n).size,
        (mkProgram (S n) (linesF n)).depths
          ⟨1 + j.val * Sg n + r.val, by
            have hr : r.val < Sg n := lt_trans r.isLt (hCg_le j n)
            have hmul : (j.val + 1) * Sg n ≤ q * Sg n := Nat.mul_le_mul_right _ j.isLt
            rw [Nat.succ_mul] at hmul; dsimp [S, bF]; omega⟩ ≤
        0 + (Cg j n).program.depths r) := by
    intro n inp j
    let baseJ := 1 + j.val * Sg n
    have hbaseJ_le : baseJ + (Cg j n).size ≤ S n := by
      have h1 := hCg_le j n
      have hmul : (j.val + 1) * Sg n ≤ q * Sg n := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.succ_mul] at hmul; dsimp [baseJ, S, bF]; omega
    have hm : ∀ r : Fin (Cg j n).size,
        linesF n ⟨baseJ + r.val, by omega⟩ =
          ⟨((Cg j n).program.lines r).op, fun a =>
            match hw : ((Cg j n).program.lines r).wires a with
            | .input i => .input i
            | .gate m => .gate ⟨baseJ + m.val,
                Nat.add_lt_add_left (program_lines_wire_lt (Cg j n).program r a m hw) _⟩⟩ := by
      intro r
      have hrS : r.val < Sg n := lt_trans r.isLt (hCg_le j n)
      have hdiv : (baseJ + r.val - 1) / Sg n = j.val := by
        dsimp [baseJ]; rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
          Nat.mul_add_div (hSg_pos n), Nat.div_eq_of_lt hrS, add_zero]
      have hmod : (baseJ + r.val - 1) % Sg n = r.val := by
        dsimp [baseJ]; rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hrS]
      dsimp only [linesF]
      rw [dite_eq_right (by dsimp [baseJ]; omega),
        dite_eq_left (by
          have hmul : (j.val + 1) * Sg n ≤ q * Sg n := Nat.mul_le_mul_right _ j.isLt
          rw [Nat.succ_mul] at hmul; dsimp [baseJ, bF]; omega)]
      have hstep : ∀ (jv rv : ℕ) (hjv : jv < q) (hrv : rv < (Cg ⟨jv, hjv⟩ n).size)
          (hjeq : jv = j.val) (hreq : rv = r.val),
          (⟨((Cg ⟨jv, hjv⟩ n).program.lines ⟨rv, hrv⟩).op, fun a =>
            match hw : ((Cg ⟨jv, hjv⟩ n).program.lines ⟨rv, hrv⟩).wires a with
            | .input i => .input i
            | .gate m => .gate ⟨1 + jv * Sg n + m.val, by
                have hlt := program_lines_wire_lt (Cg ⟨jv, hjv⟩ n).program ⟨rv, hrv⟩ a m hw
                dsimp only at hlt
                have h1 : 1 + jv * Sg n = baseJ := by dsimp [baseJ]; rw [hjeq]
                omega⟩⟩ :
            Line Unbounded.signature (p * n) (baseJ + r.val)) =
          ⟨((Cg j n).program.lines r).op, fun a =>
            match hw : ((Cg j n).program.lines r).wires a with
            | .input i => .input i
            | .gate m => .gate ⟨baseJ + m.val,
                Nat.add_lt_add_left (program_lines_wire_lt (Cg j n).program r a m hw) _⟩⟩ := by
        intro jv rv hjv hrv hjeq hreq
        rcases j with ⟨j0, hj0⟩; rcases r with ⟨r0, hr0⟩
        dsimp only at hjeq hreq; subst hjeq hreq
        refine Line.ext rfl (funext fun a => ?_)
        dsimp only; split
        · rename_i i h1; split
          · rename_i i' h2; rw [h1] at h2; cases h2; rfl
          · rename_i m' h2; rw [h1] at h2; cases h2
        · rename_i m h1; split
          · rename_i i' h2; rw [h1] at h2; cases h2
          · rename_i m' h2; rw [h1] at h2; cases h2; rfl
      have hrv : (baseJ + r.val - 1) % Sg n <
          (Cg ⟨(baseJ + r.val - 1) / Sg n, by rw [hdiv]; exact j.isLt⟩ n).size := by
        have hjeq : (⟨(baseJ + r.val - 1) / Sg n, by rw [hdiv]; exact j.isLt⟩ : Fin q) = j :=
          Fin.ext hdiv
        rw [hjeq, hmod]; exact r.isLt
      rw [dite_eq_left hrv]
      exact hstep _ _ _ hrv hdiv hmod
    have hop : ∀ r : Fin (Cg j n).size,
        (linesF n ⟨baseJ + r.val, by omega⟩).op = ((Cg j n).program.lines r).op :=
      fun r => congrArg Line.op (hm r)
    have hIn : ∀ (r : Fin (Cg j n).size)
        (a : Fin (linesF n ⟨baseJ + r.val, by omega⟩).op.arity) (i : Fin (p * n)),
        ((Cg j n).program.lines r).wires (Fin.cast (congrArg Unbounded.Op.arity (hop r)) a) =
          .input i →
        (linesF n ⟨baseJ + r.val, by omega⟩).wires a =
          wireCastLE (Nat.le_add_right baseJ r.val) (.input i) := fun r a i hw => by
      have h := line_wires_of_eq (hm r) a; dsimp only at h
      split at h
      · rename_i i' hw'; rw [hw] at hw'; cases hw'; exact h
      · rename_i m' hw'; rw [hw] at hw'; cases hw'
    have hGt : ∀ (r : Fin (Cg j n).size)
        (a : Fin (linesF n ⟨baseJ + r.val, by omega⟩).op.arity) (m : Fin (Cg j n).size),
        ((Cg j n).program.lines r).wires (Fin.cast (congrArg Unbounded.Op.arity (hop r)) a) =
          .gate m →
        ∃ hlt : baseJ + m.val < baseJ + r.val,
          (linesF n ⟨baseJ + r.val, by omega⟩).wires a = .gate ⟨baseJ + m.val, hlt⟩ :=
      fun r a m hw => by
        have h := line_wires_of_eq (hm r) a; dsimp only at h
        split at h
        · rename_i i' hw'; rw [hw] at hw'; cases hw'
        · rename_i m' hw'; rw [hw] at hw'; cases hw'; exact ⟨_, h⟩
    exact ⟨trace_mkProgram_subblock Unbounded.interpretation inp (linesF n) (Cg j n).program
        baseJ hbaseJ_le Wire.input inp (fun _ => rfl) hop hIn hGt,
      depths_mkProgram_subblock_le (linesF n) (Cg j n).program baseJ 0 hbaseJ_le Wire.input
        (fun _ => le_rfl) hop hIn hGt⟩
  have hInMap_dep : ∀ n (idx : Fin (q * M n)),
      (mkProgram (S n) (linesF n)).wireDepths
        (wireCastLE (by dsimp [S]; omega) (inMapF n idx)) ≤ max Dg 1 := by
    intro n idx
    dsimp only [inMapF]
    split_ifs with hr
    · cases ho : (Cg ⟨idx.val / M n, _⟩ n).outputs ⟨idx.val % M n, hr⟩ with
      | input i => exact Nat.zero_le _
      | gate m =>
        have hd := (hSubG n (fun _ => false) ⟨idx.val / M n, _⟩).2 m
        have hout := circuit_outputDepth_le_depth (Cg ⟨idx.val / M n, _⟩ n) ⟨idx.val % M n, hr⟩
        simp only [ho, Program.wireDepths, Wire.elim] at hout
        have hd1 : (Cg ⟨idx.val / M n, _⟩ n).program.depths m ≤ Dg :=
          hout.trans ((hdg ⟨idx.val / M n, _⟩ n).trans
            (Finset.le_sup (f := dg) (Finset.mem_univ _)))
        change (mkProgram (S n) (linesF n)).depths _ ≤ max Dg 1
        dsimp only at hd ⊢
        omega
    · exact (hG0 n (fun _ => false)).2.trans (le_max_right _ _)
  have hSubF : ∀ n (v : Fin p → ℕ), inputMaxEll v ≤ n →
      (∀ r : Fin (Cf (M n)).size,
        (mkProgram (S n) (linesF n)).trace Unbounded.interpretation (encodeTupleBits n v)
          (.gate ⟨bF n + r.val, by dsimp [S]; omega⟩) =
        (Cf (M n)).program.trace Unbounded.interpretation
          (encodeTupleBits (M n) (fun j => gs j v)) (.gate r)) ∧
      (∀ r : Fin (Cf (M n)).size,
        (mkProgram (S n) (linesF n)).depths ⟨bF n + r.val, by dsimp [S]; omega⟩ ≤
        max Dg 1 + (Cf (M n)).program.depths r) := by
    intro n v hv
    let inp := encodeTupleBits n v
    let midInp := encodeTupleBits (M n) (fun j => gs j v)
    have hInMap_val : ∀ idx : Fin (q * M n),
        (mkProgram (S n) (linesF n)).trace Unbounded.interpretation inp
          (wireCastLE (by dsimp [S]; omega) (inMapF n idx)) = midInp idx := by
      intro idx
      set j : Fin q := ⟨idx.val / M n, (Nat.div_lt_iff_lt_mul (hM_pos n)).mpr idx.isLt⟩
      set r : ℕ := idx.val % M n
      have hmid : midInp idx = (gs j v).testBit r := by
        dsimp only [midInp]; rw [encodeTupleBits_eq_dite]
        rw [dite_eq_right (hM_pos n).ne']
      rw [hmid, ← hcg j n v hv, decodeBitsNat_testBit]
      dsimp only [inMapF]
      by_cases hr : r < outG j n
      · rw [dite_eq_left hr, dite_eq_left hr]
        dsimp only [circuit_eval_apply, Function.comp_apply]
        cases ho : (Cg j n).outputs ⟨r, hr⟩ with
        | input i => rfl
        | gate m => exact (hSubG n inp j).1 m
      · rw [dite_eq_right hr, dite_eq_right hr]
        exact (hG0 n inp).1
    have hm : ∀ r : Fin (Cf (M n)).size,
        linesF n ⟨bF n + r.val, by dsimp [S]; omega⟩ =
          ⟨((Cf (M n)).program.lines r).op, fun a =>
            match hw : ((Cf (M n)).program.lines r).wires a with
            | .input idx => wireCastLE (Nat.le_add_right (bF n) r.val) (inMapF n idx)
            | .gate m => .gate ⟨bF n + m.val,
                Nat.add_lt_add_left (program_lines_wire_lt (Cf (M n)).program r a m hw) _⟩⟩ := by
      intro r
      dsimp only [linesF]
      rw [dite_eq_right (by dsimp [bF]; omega), dite_eq_right (by omega)]
      have hstep : ∀ (r' : Fin (Cf (M n)).size) (hr' : r' = r),
          (⟨((Cf (M n)).program.lines r').op, fun a =>
            match hw : ((Cf (M n)).program.lines r').wires a with
            | .input idx => wireCastLE (Nat.le_add_right (bF n) r.val) (inMapF n idx)
            | .gate m => .gate ⟨bF n + m.val, by
                have hlt := program_lines_wire_lt (Cf (M n)).program r' a m hw
                rw [hr'] at hlt; exact Nat.add_lt_add_left hlt _⟩⟩ :
            Line Unbounded.signature (p * n) (bF n + r.val)) =
          ⟨((Cf (M n)).program.lines r).op, fun a =>
            match hw : ((Cf (M n)).program.lines r).wires a with
            | .input idx => wireCastLE (Nat.le_add_right (bF n) r.val) (inMapF n idx)
            | .gate m => .gate ⟨bF n + m.val,
                Nat.add_lt_add_left (program_lines_wire_lt (Cf (M n)).program r a m hw) _⟩⟩ := by
        intro r' hr'; subst hr'; rfl
      exact hstep ⟨bF n + r.val - bF n, by rw [Nat.add_sub_cancel_left]; exact r.isLt⟩
        (Fin.ext (by simp))
    have hop : ∀ r : Fin (Cf (M n)).size,
        (linesF n ⟨bF n + r.val, by dsimp [S]; omega⟩).op = ((Cf (M n)).program.lines r).op :=
      fun r => congrArg Line.op (hm r)
    have hIn : ∀ (r : Fin (Cf (M n)).size)
        (a : Fin (linesF n ⟨bF n + r.val, by dsimp [S]; omega⟩).op.arity) (idx : Fin (q * M n)),
        ((Cf (M n)).program.lines r).wires (Fin.cast (congrArg Unbounded.Op.arity (hop r)) a) =
          .input idx →
        (linesF n ⟨bF n + r.val, by dsimp [S]; omega⟩).wires a =
          wireCastLE (Nat.le_add_right (bF n) r.val) (inMapF n idx) := fun r a idx hw => by
      have h := line_wires_of_eq (hm r) a; dsimp only at h
      split at h
      · rename_i idx' hw'; rw [hw] at hw'; cases hw'; exact h
      · rename_i m' hw'; rw [hw] at hw'; cases hw'
    have hGt : ∀ (r : Fin (Cf (M n)).size)
        (a : Fin (linesF n ⟨bF n + r.val, by dsimp [S]; omega⟩).op.arity)
        (m : Fin (Cf (M n)).size),
        ((Cf (M n)).program.lines r).wires (Fin.cast (congrArg Unbounded.Op.arity (hop r)) a) =
          .gate m →
        ∃ hlt : bF n + m.val < bF n + r.val,
          (linesF n ⟨bF n + r.val, by dsimp [S]; omega⟩).wires a = .gate ⟨bF n + m.val, hlt⟩ :=
      fun r a m hw => by
        have h := line_wires_of_eq (hm r) a; dsimp only at h
        split at h
        · rename_i idx' hw'; rw [hw] at hw'; cases hw'
        · rename_i m' hw'; rw [hw] at hw'; cases hw'; exact ⟨_, h⟩
    exact ⟨trace_mkProgram_subblock Unbounded.interpretation inp (linesF n) (Cf (M n)).program
        (bF n) (by dsimp [S]; omega) (inMapF n) midInp hInMap_val hop hIn hGt,
      depths_mkProgram_subblock_le (linesF n) (Cf (M n)).program (bF n) (max Dg 1)
        (by dsimp [S]; omega) (inMapF n) (hInMap_dep n) hop hIn hGt⟩
  -- Polynomial size & output-length bound exponent.
  let E : ℕ := (Kmax + 2) * Kf + Kmax + 1
  let K' : ℕ := E + p + q + 6
  have hM_le : ∀ n, M n + 2 ≤ (n + 2) ^ (Kmax + 2) := fun n => by
    have h1 : 1 ≤ (n + 2) ^ Kmax := Nat.one_le_pow _ _ (by omega)
    have h2 : (n + 2) ^ (Kmax + 2) = (n + 2) * (n + 2) * (n + 2) ^ Kmax := by ring
    have h3 : 4 ≤ (n + 2) * (n + 2) := by nlinarith
    dsimp [M]; nlinarith
  have hMKf : ∀ n, (M n + 2) ^ Kf ≤ (n + 2) ^ ((Kmax + 2) * Kf) := fun n => by
    rw [pow_mul]; exact Nat.pow_le_pow_left (hM_le n) Kf
  refine ⟨max Dg 1 + df, K', fun n => outF (M n), C, ?_, ?_, ?_, ?_⟩
  · intro n
    refine circuit_depth_le_of_forall (C n) (max Dg 1 + df) fun k => ?_
    dsimp only [C, circuit_outputDepths_apply, outsF, Function.comp_apply]
    cases ho : (Cf (M n)).outputs k with
    | input idx => exact (hInMap_dep n idx).trans (Nat.le_add_right _ _)
    | gate m =>
      have hd := (hSubF n (fun _ => 0) (by simp [inputMaxEll_eq_sup])).2 m
      have hout := circuit_outputDepth_le_depth (Cf (M n)) k
      simp only [ho, Program.wireDepths, Wire.elim] at hout
      have hd1 : (Cf (M n)).program.depths m ≤ df := hout.trans (hdf (M n))
      change (mkProgram (S n) (linesF n)).depths ⟨bF n + m.val, _⟩ ≤ max Dg 1 + df
      omega
  · intro n
    have h1 := hsf (M n)
    have h2 := hMKf n
    have hB : 1 ≤ (n + 2) ^ E := Nat.one_le_pow _ _ (by omega)
    have hA1 : (Cf (M n)).size ≤ (n + 2) ^ E :=
      (by omega : (Cf (M n)).size ≤ (M n + 2) ^ Kf).trans
        (h2.trans (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega)))
    have hA2 : Sg n ≤ 2 * (n + 2) ^ E := by
      have hle : (n + 2) ^ Kmax ≤ (n + 2) ^ E :=
        Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega)
      dsimp [Sg]; omega
    have hA3 : n ≤ (n + 2) ^ E :=
      (show n ≤ (n + 2) ^ 1 by simp).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega))
    have hpm : p * n ≤ p * (n + 2) ^ E := Nat.mul_le_mul_left _ hA3
    have hqm : q * Sg n ≤ (2 * q) * (n + 2) ^ E := by
      have := Nat.mul_le_mul_left q hA2; linarith
    have hsum : p * n + (C n).size + 3 ≤ (p + 2 * q + 6) * (n + 2) ^ E := by
      change p * n + S n + 3 ≤ _
      dsimp only [S, bF]; linarith
    have hc : p + 2 * q + 6 ≤ (n + 2) ^ (p + q + 6) := by
      have h1 : p + 2 * q + 6 ≤ 2 ^ (p + q + 6) := by
        have hpq : ∀ m, m + 6 ≤ 2 ^ (m + 3) := fun m => by
          induction m with
          | zero => decide
          | succ k ih => rw [pow_succ']; omega
        have h2 : p + 2 * q + 6 ≤ 2 * (p + q + 6) := by omega
        have h3 : 2 * 2 ^ (p + q + 3) ≤ 2 ^ (p + q + 6) := by
          have h8 : (2 : ℕ) ^ 3 = 8 := by decide
          rw [show p + q + 6 = (p + q + 3) + 3 by omega, pow_add 2 (p + q + 3) 3, h8]; omega
        have := hpq (p + q); omega
      exact h1.trans (Nat.pow_le_pow_left (by omega) _)
    calc p * n + (C n).size + 3
        ≤ (p + 2 * q + 6) * (n + 2) ^ E := hsum
      _ ≤ (n + 2) ^ (p + q + 6) * (n + 2) ^ E := Nat.mul_le_mul_right _ hc
      _ = (n + 2) ^ K' := by rw [← pow_add]; congr 1; dsimp [K']; omega
  · intro n
    exact (hof (M n)).trans
      ((hMKf n).trans (Nat.pow_le_pow_right (by omega) (by dsimp [K', E]; omega)))
  · intro n v hv
    have hmaxM : inputMaxEll (fun j => gs j v) ≤ M n := by
      rw [inputMaxEll_eq_sup]
      refine Finset.sup_le fun j _ => ?_
      rw [← hcg j n v hv]
      exact (ell_decodeBitsNat_le _).trans (houtG_le j n)
    have hfeq : (C n).eval Unbounded.interpretation (encodeTupleBits n v) =
        (Cf (M n)).eval Unbounded.interpretation (encodeTupleBits (M n) (fun j => gs j v)) := by
      funext k
      dsimp only [C, outsF, circuit_eval_apply, Function.comp_apply]
      cases ho : (Cf (M n)).outputs k with
      | input idx =>
        set j : Fin q := ⟨idx.val / M n, (Nat.div_lt_iff_lt_mul (hM_pos n)).mpr idx.isLt⟩
        set r : ℕ := idx.val % M n
        have hmid : encodeTupleBits (M n) (fun j => gs j v) idx = (gs j v).testBit r := by
          rw [encodeTupleBits_eq_dite]; rw [dite_eq_right (hM_pos n).ne']
        change (mkProgram (S n) (linesF n)).trace Unbounded.interpretation (encodeTupleBits n v)
          (wireCastLE _ (inMapF n idx)) = encodeTupleBits (M n) (fun j => gs j v) idx
        rw [hmid, ← hcg j n v hv, decodeBitsNat_testBit]
        dsimp only [inMapF]
        by_cases hr : r < outG j n
        · rw [dite_eq_left hr, dite_eq_left hr]
          dsimp only [circuit_eval_apply, Function.comp_apply]
          cases ho' : (Cg j n).outputs ⟨r, hr⟩ with
          | input i => rfl
          | gate m => exact (hSubG n (encodeTupleBits n v) j).1 m
        · rw [dite_eq_right hr, dite_eq_right hr]
          exact (hG0 n (encodeTupleBits n v)).1
      | gate m => exact (hSubF n v hv).1 m
    rw [hfeq]
    exact hcf (M n) (fun j => gs j v) hmaxM


end Papers.arxiv_2508_19392
