module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgQuadSort

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `initCode` Preprocessing Phase for Theorem 4.3(2)

Implements and certifies `quadInitCode0` (`exec_quadInitCode0_lt` and `exec_quadInitCode0_ge`),
the one-shot preprocessing routine for Theorem 4.3(2) (`article.tex:174, 480, 895–943`) on
`quadBankSize F k` registers under standard Lean axioms:

1. If `Φ.n < k`, zeroes `[0, inpLen + 1)` so all memory is `0`, sets `rOddBase = 1`, `rCont = 0`,
   and `rBest = 0`.
2. If `k ≤ Φ.n` (`3 ≤ k`), runs Pass 1 (`quadPass1Code F`), copies `posCell` and `negCell` into odd
   memory slots `[0, 2 * (n + 1)^2)`, zeroes `[0, endDirty)` so all even memory is `0`, computes
   `D ≥ 2` and `P = 2^D` (`2^{D - 1} < n ≤ P`), runs `quadBucketSortCode` on all three balanced
   exponents `(quadA1 k, quadA2 k, quadA3 k)`, zeroes the active-box / diagonal odd-slot workspace
   `[slots.prev1, slots.sortScratch)`, and initializes the persistent outer-loop registers `0..25`.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma finR_ne {R : ℕ} {a b : Fin R}
    (h : a.val ≠ b.val := by (try dsimp +zetaDelta only [qR]); decide) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private lemma qd {p : Prop} (h : p := by (try dsimp +zetaDelta only [qR]); decide) : p := h

private lemma exec_bin_q {R w : ℕ} (op : BinOp) (d a b : Fin R) (x : Data R) (v : ℕ)
    (hv : op.eval (x.regs a) (x.regs b) = v) (hf : Fits w v) :
    ExecWithin w (.op (.bin op d a b)) x (x.set d v) 1 := by
  have hf' : Fits w (op.eval (x.regs a) (x.regs b)) := by rw [hv]; exact hf
  simpa only [hv] using (ExecWithin.bin hf' : ExecWithin w (.op (.bin op d a b)) x _ 1)

private lemma exec_load_q {R w : ℕ} (d a : Fin R) (x : Data R) (v : ℕ)
    (hv : x.mem (x.regs a) = v) :
    ExecWithin (B := .standard) w (.op (.load d a)) x (x.set d v) 1 := by
  simpa only [hv] using (ExecWithin.load : ExecWithin (B := .standard) w (.op (.load d a)) x _ 1)

/-! ### 1. Standalone Arity-`≤ 2` Pass-1 Table Builder (`quadPass1Code`) -/

/-- Standalone Pass-1 `Code .standard` builder populating `brutePosCell 2 Φ.constraints` and
`bruteNegCell 2 Φ.constraints` at `basePos = inpLen + 1` and `baseNeg = basePos + (n + 1)^2`. -/
def quadPass1Code (F : ConstraintFamily) :
    Code .standard (20 + max (familyMaxArity F) 2) :=
  let R0 := 20 + max (familyMaxArity F) 2
  let rN : Fin R0 := ⟨0, by omega⟩; let rM : Fin R0 := ⟨1, by omega⟩
  let rQ : Fin R0 := ⟨2, by omega⟩; let rPtr : Fin R0 := ⟨3, by omega⟩
  let rB : Fin R0 := ⟨4, by omega⟩; let rBasePos : Fin R0 := ⟨5, by omega⟩
  let rBaseNeg : Fin R0 := ⟨6, by omega⟩; let rP : Fin R0 := ⟨7, by omega⟩
  let rAr : Fin R0 := ⟨8, by omega⟩; let rCode : Fin R0 := ⟨11, by omega⟩
  let rTmp : Fin R0 := ⟨15, by omega⟩; let rOne : Fin R0 := ⟨16, by omega⟩
  let pass1Body : Code .standard R0 :=
    .seq (.op (.load rP rPtr)) <|
    .seq (brutePredDispatchCode F 2 F.length le_rfl) <|
    .seq (finLookupCode rP rAr rTmp (deg1ArityFn F) F.length) <|
    .seq (.op (.bin .add rPtr rPtr rOne)) <|
    .seq (.op (.bin .add rPtr rPtr rAr)) <|
    .op (.bin .add rQ rQ rOne)
  .seq (.op (.const rOne 1)) <|
  .seq (.op (.load rN rOne)) <|
  .seq (.op (.const rTmp 2)) <|
  .seq (.op (.load rM rTmp)) <|
  .seq (.op (.bin .add rB rN rOne)) <|
  .seq (.op (.const rTmp 0)) <|
  .seq (.op (.load rBasePos rTmp)) <|
  .seq (.op (.bin .add rBasePos rBasePos rOne)) <|
  .seq (.op (.bin .mul rCode rB rB)) <|
  .seq (.op (.bin .add rBaseNeg rBasePos rCode)) <|
  .seq (.op (.const rQ 0)) <|
  .seq (.op (.const rPtr 3)) <|
  .loop (.lt rQ rM) pass1Body

private lemma exec_quadPass1Code {F : ConstraintFamily} {w : ℕ} (Φ : CSPInstance F)
    (x0 : Data (20 + max (familyMaxArity F) 2))
    (hx0_mem : x0.mem =
      (Data.init (encodeCSPInstance Φ) : Data (20 + max (familyMaxArity F) 2)).mem)
    (hfit : Fits w ((4 ^ familyMaxArity F + familyMaxArity F + F.length + 20) * 4 *
      (Φ.scale + 3) ^ 2)) :
    let W := max (familyMaxArity F) 2
    let R0 := 20 + W
    let inp := encodeCSPInstance Φ
    let basePos := inp.length + 1
    let baseNeg := basePos + (Φ.n + 1) ^ 2
    let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 24
    let C_p1 := 2 ^ familyMaxArity F * T_sub + 12 * F.length + 30
    ∃ y : Data R0,
      ExecWithin w (quadPass1Code F) x0 y (C_p1 * (Φ.constraints.length + 1) + 25) ∧
      (∀ a < basePos, y.mem a = (Data.init inp : Data R0).mem a) ∧
      (∀ addr < (Φ.n + 1) ^ 2, y.mem (basePos + addr) = brutePosCell 2 Φ.constraints addr) ∧
      (∀ addr < (Φ.n + 1) ^ 2, y.mem (baseNeg + addr) = bruteNegCell 2 Φ.constraints addr) ∧
      (∀ a, baseNeg + (Φ.n + 1) ^ 2 ≤ a → y.mem a = 0) := by
  intro W R0 inp basePos baseNeg T_sub C_p1
  let n := Φ.n; let m := Φ.constraints.length; let R_max := familyMaxArity F
  let B_top := (4 ^ R_max + R_max + F.length + 20) * 4 * (Φ.scale + 3) ^ 2
  have hb_fits : ∀ v ≤ B_top, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hsc_ge : n + m + F.length + R_max + 3 ≤ Φ.scale := le_rfl
  have hpow_ge1 : Φ.scale + 3 ≤ (Φ.scale + 3) ^ 2 := by nlinarith
  have hsc2_pos : 1 ≤ (Φ.scale + 3) ^ 2 := by nlinarith
  have h4R_pos : 1 ≤ 4 ^ R_max := Nat.one_le_pow _ _ (by decide)
  have hlen_le : inp.length ≤ 2 + (R_max + 1) * m := length_encodeCSPInstance_le Φ
  have hbn_end_le : baseNeg + (n + 1) ^ 2 ≤ (R_max + 4) * (Φ.scale + 3) ^ 2 := by
    dsimp only [baseNeg, basePos]
    have hinp_le : inp.length + 1 ≤ (R_max + 2) * (Φ.scale + 3) := by nlinarith
    have hinp_pow : inp.length + 1 ≤ (R_max + 2) * (Φ.scale + 3) ^ 2 :=
      hinp_le.trans (Nat.mul_le_mul_left _ hpow_ge1)
    have hn1_le : (n + 1) ^ 2 ≤ (Φ.scale + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hB_ge : (R_max + 4) * (Φ.scale + 3) ^ 2 + 4 ^ R_max * (Φ.scale + 3) ^ 2 +
      4 ^ R_max + F.length + R_max + 20 ≤ B_top := by
    dsimp only [B_top]
    have h1 : (4 ^ R_max + R_max + F.length + 20) * 1 ≤
        (4 ^ R_max + R_max + F.length + 20) * (Φ.scale + 3) ^ 2 :=
      Nat.mul_le_mul_left _ hsc2_pos
    have h2 : (R_max + 4 + 4 ^ R_max) * (Φ.scale + 3) ^ 2 +
        (4 ^ R_max + R_max + F.length + 20) * (Φ.scale + 3) ^ 2 ≤
        (4 ^ R_max + R_max + F.length + 20) * 4 * (Φ.scale + 3) ^ 2 := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at h2
    omega
  let rN : Fin R0 := ⟨0, by omega⟩; let rM : Fin R0 := ⟨1, by omega⟩
  let rQ : Fin R0 := ⟨2, by omega⟩; let rPtr : Fin R0 := ⟨3, by omega⟩
  let rB : Fin R0 := ⟨4, by omega⟩; let rBasePos : Fin R0 := ⟨5, by omega⟩
  let rBaseNeg : Fin R0 := ⟨6, by omega⟩; let rP : Fin R0 := ⟨7, by omega⟩
  let rAr : Fin R0 := ⟨8, by omega⟩; let rCode : Fin R0 := ⟨11, by omega⟩
  let rTmp : Fin R0 := ⟨15, by omega⟩; let rOne : Fin R0 := ⟨16, by omega⟩
  have hx0_m0 : x0.mem 0 = inp.length := by rw [hx0_mem]; exact Data.init_mem_zero inp
  have hx0_m1 : x0.mem 1 = n := by rw [hx0_mem]; exact init_mem_encodeCSPInstance_one Φ
  have hx0_m2 : x0.mem 2 = m := by rw [hx0_mem]; exact init_mem_encodeCSPInstance_two Φ
  let u1 := x0.set rOne 1; let u2 := u1.set rN n; let u3 := u2.set rTmp 2; let u4 := u3.set rM m
  let u5 := u4.set rB (n + 1); let u6 := u5.set rTmp 0; let u7 := u6.set rBasePos inp.length
  let u8 := u7.set rBasePos basePos; let u9 := u8.set rCode ((n + 1) ^ 2)
  let u10 := u9.set rBaseNeg baseNeg; let u11 := u10.set rQ 0; let s0 := u11.set rPtr 3
  have hbasePos_le_B : basePos ≤ B_top := by dsimp [baseNeg, n] at hbn_end_le ⊢; omega
  have hbaseNeg_le_B : baseNeg ≤ B_top := by dsimp [n] at hbn_end_le ⊢; omega
  have hn1_sq_le_B : (n + 1) ^ 2 ≤ B_top := by dsimp [n] at hbn_end_le ⊢; omega
  have eu1 : ExecWithin (B := .standard) w (.op (.const rOne 1)) x0 u1 1 :=
    ExecWithin.const (hb_fits 1 (by omega))
  have eu2 : ExecWithin (B := .standard) w (.op (.load rN rOne)) u1 u2 1 :=
    exec_load_q rN rOne u1 n (by simp [u1, hx0_m1])
  have eu3 : ExecWithin (B := .standard) w (.op (.const rTmp 2)) u2 u3 1 :=
    ExecWithin.const (hb_fits 2 (by omega))
  have eu4 : ExecWithin (B := .standard) w (.op (.load rM rTmp)) u3 u4 1 :=
    exec_load_q rM rTmp u3 m (by simp [u3, u2, u1, hx0_m2])
  have eu5 : ExecWithin w (.op (.bin .add rB rN rOne)) u4 u5 1 :=
    exec_bin_q .add rB rN rOne u4 (n + 1)
      (by simp [u4, u3, u2, u1, rN, rM, rTmp, rOne, Fin.ext_iff, BinOp.eval])
      (hb_fits _ (by
        have : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
        omega))
  have eu6 : ExecWithin (B := .standard) w (.op (.const rTmp 0)) u5 u6 1 :=
    ExecWithin.const (fits_zero w)
  have eu7 : ExecWithin (B := .standard) w (.op (.load rBasePos rTmp)) u6 u7 1 :=
    exec_load_q rBasePos rTmp u6 inp.length (by simp [u6, u5, u4, u3, u2, u1, hx0_m0])
  have eu8 : ExecWithin w (.op (.bin .add rBasePos rBasePos rOne)) u7 u8 1 :=
    exec_bin_q .add rBasePos rBasePos rOne u7 basePos
      (by simp [u7, u6, u5, u4, u3, u2, u1, rBasePos, rTmp, rB, rM, rN, rOne,
            Fin.ext_iff, basePos, BinOp.eval])
      (hb_fits _ hbasePos_le_B)
  have eu9 : ExecWithin w (.op (.bin .mul rCode rB rB)) u8 u9 1 :=
    exec_bin_q .mul rCode rB rB u8 ((n + 1) ^ 2)
      (by simp [u8, u7, u6, u5, rB, rBasePos, rTmp, Fin.ext_iff, BinOp.eval, sq])
      (hb_fits _ hn1_sq_le_B)
  have eu10 : ExecWithin w (.op (.bin .add rBaseNeg rBasePos rCode)) u9 u10 1 :=
    exec_bin_q .add rBaseNeg rBasePos rCode u9 baseNeg
      (by simp [u9, u8, rBasePos, rCode, Fin.ext_iff, baseNeg, n, BinOp.eval])
      (hb_fits _ hbaseNeg_le_B)
  have eu11 : ExecWithin (B := .standard) w (.op (.const rQ 0)) u10 u11 1 :=
    ExecWithin.const (fits_zero w)
  have es0 : ExecWithin (B := .standard) w (.op (.const rPtr 3)) u11 s0 1 :=
    ExecWithin.const (hb_fits 3 (by omega))
  have hzero_ge_bp : ∀ a, basePos ≤ a → x0.mem a = 0 := fun a ha ↦ by
    rw [hx0_mem]
    cases a with
    | zero => omega
    | succ idx =>
      have hge : (encodeCSPInstance Φ).length ≤ idx := by dsimp [basePos, inp] at ha; omega
      simp [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  let P1 (s : Data R0) : Prop :=
    let q := s.regs rQ
    q ≤ m ∧
    (∀ a < basePos, s.mem a = (Data.init inp : Data R0).mem a) ∧
    (∀ addr < (n + 1) ^ 2, s.mem (basePos + addr) = brutePosCell 2 (Φ.constraints.take q) addr) ∧
    (∀ addr < (n + 1) ^ 2, s.mem (baseNeg + addr) = bruteNegCell 2 (Φ.constraints.take q) addr) ∧
    (∀ a, baseNeg + (n + 1) ^ 2 ≤ a → s.mem a = 0) ∧
    s.regs rN = n ∧ s.regs rM = m ∧ s.regs rPtr = constraintPtr Φ q ∧
    s.regs rB = n + 1 ∧ s.regs rBasePos = basePos ∧ s.regs rBaseNeg = baseNeg ∧ s.regs rOne = 1
  have hs0_q0 : s0.regs rQ = 0 := by simp [s0, u11, rQ, rPtr, Fin.ext_iff]
  have hP1_init : P1 s0 :=
    ⟨Nat.zero_le m, fun a _ ↦ congrFun hx0_mem a,
      fun addr _ ↦ by
        rw [show s0.mem = x0.mem from rfl, hzero_ge_bp _ (by omega), hs0_q0]; simp,
      fun addr _ ↦ by
        rw [show s0.mem = x0.mem from rfl, hzero_ge_bp _ (by dsimp [baseNeg]; omega), hs0_q0]
        simp,
      fun a ha ↦ hzero_ge_bp a (by dsimp [baseNeg] at ha; omega),
      by simp [s0, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2,
           rN, rM, rQ, rPtr, rB, rBasePos, rBaseNeg, rCode, rTmp, Fin.ext_iff],
      by simp [s0, u11, u10, u9, u8, u7, u6, u5, u4,
           rM, rQ, rPtr, rB, rBasePos, rBaseNeg, rCode, rTmp, Fin.ext_iff],
      by simp [s0, hs0_q0],
      by simp [s0, u11, u10, u9, u8, u7, u6, u5,
           rB, rQ, rPtr, rBasePos, rBaseNeg, rCode, rTmp, Fin.ext_iff],
      by simp [s0, u11, u10, u9, u8, rBasePos, rQ, rPtr, rBaseNeg, rCode, Fin.ext_iff],
      by simp [s0, u11, u10, rBaseNeg, rQ, rPtr, Fin.ext_iff],
      by simp [s0, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1,
           rOne, rN, rM, rQ, rPtr, rB, rBasePos, rBaseNeg, rCode, rTmp, Fin.ext_iff]⟩
  let pass1Body : Code .standard R0 :=
    .seq (.op (.load rP rPtr)) <|
    .seq (brutePredDispatchCode F 2 F.length le_rfl) <|
    .seq (finLookupCode rP rAr rTmp (deg1ArityFn F) F.length) <|
    .seq (.op (.bin .add rPtr rPtr rOne)) <|
    .seq (.op (.bin .add rPtr rPtr rAr)) <|
    .op (.bin .add rQ rQ rOne)
  have hP1_step : ∀ s, P1 s → s.regs rQ < s.regs rM →
      ∃ t, ExecWithin w pass1Body s t (C_p1 - 2) ∧ P1 t ∧ t.regs rQ = s.regs rQ + 1 := by
    intro s ⟨_, hs_in, hs_pos, hs_neg, hs_hi, hs_n, hs_m, hs_ptr, hs_b, hs_bp, hs_bn, hs_one⟩ hlt_q
    let q := s.regs rQ
    change s.regs rPtr = constraintPtr Φ q at hs_ptr
    have hq : q < m := by rwa [hs_m] at hlt_q
    let c := Φ.constraints[q]'hq
    have hptr_end : constraintPtr Φ q + 1 + (F[c.predIdx]).arity ≤ basePos := by
      rw [← constraintPtr_succ Φ hq]; exact constraintPtr_le_length Φ (Nat.succ_le_of_lt hq)
    let a1 := s.set rP c.predIdx.val
    have ea1 : ExecWithin (B := .standard) w (.op (.load rP rPtr)) s a1 1 :=
      exec_load_q rP rPtr s c.predIdx.val (by
        rw [hs_ptr, hs_in _ (by omega)]; exact (init_mem_constraintPtr Φ hq).1)
    have hfit_disp : Fits w (baseNeg + (n + 1) ^ 2 + 4 ^ R_max * m + 2 ^ R_max + W +
        F.length + 10) := by
      refine hb_fits _ ?_
      have hm_pow : m ≤ (Φ.scale + 3) ^ 2 := (by omega : m ≤ Φ.scale + 3).trans hpow_ge1
      have h4m : 4 ^ R_max * m ≤ 4 ^ R_max * (Φ.scale + 3) ^ 2 := Nat.mul_le_mul_left _ hm_pow
      have hW_le : W ≤ R_max + 2 := by dsimp [W]; omega
      have h2R_le : 2 ^ R_max ≤ 4 ^ R_max := Nat.pow_le_pow_left (by decide) R_max
      omega
    obtain ⟨a2, ea2, ha2_pos, ha2_neg, ha2_out, ha2_f⟩ :=
      exec_brutePredDispatchCode (k := 2) c basePos baseNeg (4 ^ R_max * m) le_rfl
        F.length le_rfl c.predIdx.isLt a1
        (by
          simp only [a1, Data.set_regs, Function.update_of_ne (finR_ne : (⟨3, _⟩ : Fin R0) ≠ rP)]
          change s.regs rPtr + 1 + (F[c.predIdx]).arity ≤ basePos; rw [hs_ptr]; exact hptr_end)
        hfit_disp
        (by
          simp only [a1, Data.set_regs, Function.update_of_ne (finR_ne : (⟨0, _⟩ : Fin R0) ≠ rP)]
          exact hs_n)
        (by
          simp only [a1, Data.set_regs, Function.update_of_ne (finR_ne : (⟨4, _⟩ : Fin R0) ≠ rP)]
          exact hs_b)
        (by
          simp only [a1, Data.set_regs, Function.update_of_ne (finR_ne : (⟨5, _⟩ : Fin R0) ≠ rP)]
          exact hs_bp)
        (by
          simp only [a1, Data.set_regs, Function.update_of_ne (finR_ne : (⟨6, _⟩ : Fin R0) ≠ rP)]
          exact hs_bn)
        (by simp [a1, rP])
        (fun j ↦ by
          simp only [a1, Data.set_mem, Data.set_regs,
            Function.update_of_ne (finR_ne : (⟨3, _⟩ : Fin R0) ≠ rP)]
          change s.mem (s.regs rPtr + 1 + j.val) = (c.vars j).val
          rw [hs_ptr, hs_in _ (by have := j.isLt; omega)]; exact (init_mem_constraintPtr Φ hq).2 j)
        (fun addr ha ↦ by
          simp only [a1, Data.set_mem, hs_pos addr ha]
          have hle := (brutePosNegCell_le 2 (Φ.constraints.take q) addr).1
          rw [List.length_take, Nat.min_eq_left hq.le] at hle
          have hmul : 4 ^ R_max * q + 4 ^ R_max ≤ 4 ^ R_max * m := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hq)
          exact le_trans (Nat.add_le_add_right hle _) hmul)
        (fun addr ha ↦ by
          simp only [a1, Data.set_mem, hs_neg addr ha]
          have hle := (brutePosNegCell_le 2 (Φ.constraints.take q) addr).2
          rw [List.length_take, Nat.min_eq_left hq.le] at hle
          have hmul : 4 ^ R_max * q + 4 ^ R_max ≤ 4 ^ R_max * m := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hq)
          exact le_trans (Nat.add_le_add_right hle _) hmul)
    have ha2_p : a2.regs rP = c.predIdx.val :=
      (ha2_f rP (by dsimp [rP]; omega) (by simp [rP])).trans (by simp [a1])
    obtain ⟨a3, ea3, ha3_mem, ha3_ar, ha3_f⟩ :=
      exec_finLookupCode (w := w) rP rAr rTmp (deg1ArityFn F) F.length a2
        (finR_ne) (finR_ne) (finR_ne)
        (by rw [ha2_p]; exact c.predIdx.isLt)
        (hb_fits F.length (by omega))
        (fun j _ ↦ by
          have : deg1ArityFn F j ≤ R_max := deg1ArityFn_le F j
          exact hb_fits _ (by omega))
    have har_eq : deg1ArityFn F c.predIdx.val = (F[c.predIdx]).arity :=
      deg1ArityFn_of_lt F c.predIdx.isLt
    rw [ha2_p, har_eq] at ha3_ar
    have ha3_low : ∀ reg : Fin R0, reg.val < 18 →
        reg.val ∉ ({7, 8, 11, 12, 13, 14, 15} : Finset ℕ) → a3.regs reg = s.regs reg :=
      fun reg hlt hnot ↦ by
        rw [ha3_f reg (fun e ↦ hnot (by rw [e]; simp [rAr]))
          (fun e ↦ hnot (by rw [e]; simp [rTmp])),
          ha2_f reg (by omega)
            (fun hm ↦ hnot (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega))]
        have hne7 : reg ≠ rP := fun e ↦ hnot (by rw [e]; simp [rP])
        simp [a1, Function.update_of_ne hne7]
    let a4 := a3.set rPtr (constraintPtr Φ q + 1)
    let a5 := a4.set rPtr (constraintPtr Φ (q + 1))
    let t := a5.set rQ (q + 1)
    have ea4 : ExecWithin w (.op (.bin .add rPtr rPtr rOne)) a3 a4 1 :=
      exec_bin_q .add rPtr rPtr rOne a3 (constraintPtr Φ q + 1)
        (by rw [BinOp.eval, ha3_low rPtr (by simp [rPtr]) (by simp [rPtr]),
              ha3_low rOne (by simp [rOne]) (by simp [rOne]), hs_ptr, hs_one])
        (hb_fits _ (by omega))
    have ea5 : ExecWithin w (.op (.bin .add rPtr rPtr rAr)) a4 a5 1 :=
      exec_bin_q .add rPtr rPtr rAr a4 (constraintPtr Φ (q + 1))
        (by simp [a4, Function.update_of_ne (finR_ne : rAr ≠ rPtr), ha3_ar,
              constraintPtr_succ Φ hq, c, BinOp.eval])
        (hb_fits _ (by dsimp only [c] at hptr_end; rw [constraintPtr_succ Φ hq]; omega))
    have he_le_B : (Φ.scale + 3) ^ 2 ≤ B_top := by
      have : 1 * (Φ.scale + 3) ^ 2 ≤ (R_max + 4) * (Φ.scale + 3) ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have et : ExecWithin w (.op (.bin .add rQ rQ rOne)) a5 t 1 :=
      exec_bin_q .add rQ rQ rOne a5 (q + 1)
        (by simp only [a5, a4, Data.set_regs,
              Function.update_of_ne (finR_ne : rQ ≠ rPtr),
              Function.update_of_ne (finR_ne : rOne ≠ rPtr), BinOp.eval]
            rw [ha3_low rQ (by simp [rQ]) (by simp [rQ]),
              ha3_low rOne (by simp [rOne]) (by simp [rOne]), hs_one])
        (hb_fits _ (by have : m ≤ (Φ.scale + 3) ^ 2 :=
          (by omega : m ≤ Φ.scale + 3).trans hpow_ge1; omega))
    have htake_succ : Φ.constraints.take (q + 1) = Φ.constraints.take q ++ [c] :=
      List.take_succ_eq_append_getElem hq
    refine ⟨t,
      (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq et))))).mono (by
        dsimp [C_p1, T_sub, W]; rw [Nat.add_assoc _ (2 * 2) 20]; omega),
      ⟨Nat.succ_le_of_lt hq,
        fun a ha ↦ by
          simp only [t, a5, a4, Data.set_mem, ha3_mem]
          rw [ha2_out a (by omega) (by dsimp [baseNeg]; omega)]; exact hs_in a ha,
        fun addr ha ↦ by
          simp only [t, a5, a4, Data.set_mem, ha3_mem, ha2_pos addr ha, a1, hs_pos addr ha]
          change _ = brutePosCell 2 (Φ.constraints.take (q + 1)) addr
          rw [htake_succ, brutePosCell_append, brutePosCell_cons, brutePosCell_nil]
          exact congrArg (brutePosCell 2 (Φ.constraints.take q) addr + ·) (Nat.add_zero _).symm,
        fun addr ha ↦ by
          simp only [t, a5, a4, Data.set_mem, ha3_mem, ha2_neg addr ha, a1, hs_neg addr ha]
          change _ = bruteNegCell 2 (Φ.constraints.take (q + 1)) addr
          rw [htake_succ, bruteNegCell_append, bruteNegCell_cons, bruteNegCell_nil]
          exact congrArg (bruteNegCell 2 (Φ.constraints.take q) addr + ·) (Nat.add_zero _).symm,
        fun a ha ↦ by
          simp only [t, a5, a4, Data.set_mem, ha3_mem]
          rw [ha2_out a (by dsimp [baseNeg, n] at ha ⊢; omega) (by dsimp [n] at ha ⊢; omega)]
          exact hs_hi a ha,
        by
          simp only [t, a5, a4, Data.set_regs, Function.update_of_ne (finR_ne : rN ≠ rQ),
            Function.update_of_ne (finR_ne : rN ≠ rPtr)]
          exact (ha3_low rN (by simp [rN]) (by simp [rN])).trans hs_n,
        by simp [t, a5, a4, rM, rQ, rPtr, Fin.ext_iff,
             ha3_low rM (by simp [rM]) (by simp [rM]), hs_m],
        by simp [t, a5, rPtr, rQ, Fin.ext_iff],
        by simp [t, a5, a4, rB, rQ, rPtr, Fin.ext_iff,
             ha3_low rB (by simp [rB]) (by simp [rB]), hs_b],
        by simp [t, a5, a4, rBasePos, rQ, rPtr, Fin.ext_iff,
             ha3_low rBasePos (by simp [rBasePos]) (by simp [rBasePos]), hs_bp],
        by simp [t, a5, a4, rBaseNeg, rQ, rPtr, Fin.ext_iff,
             ha3_low rBaseNeg (by simp [rBaseNeg]) (by simp [rBaseNeg]), hs_bn],
        by simp [t, a5, a4, rOne, rQ, rPtr, Fin.ext_iff,
             ha3_low rOne (by simp [rOne]) (by simp [rOne]), hs_one]⟩,
      by simp [t, q]⟩
  obtain ⟨y, ep1, hy_P1, hy_ge⟩ :=
    alg_loop_count1 (index := rQ) (limit := rM) (N := m) (T := C_p1 - 2)
      P1 (fun s hs ↦ hs.2.2.2.2.2.2.1) hP1_step hP1_init.1 hP1_init
  have hy_q : y.regs rQ = m := le_antisymm hy_P1.1 (by rwa [hy_P1.2.2.2.2.2.2.1] at hy_ge)
  obtain ⟨_, hy_in, hy_pos, hy_neg, hy_hi, _⟩ := hy_P1
  rw [hy_q, List.take_of_length_le le_rfl] at hy_pos hy_neg
  have eAll := eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq (eu7.seq (eu8.seq
    (eu9.seq (eu10.seq (eu11.seq (es0.seq ep1)))))))))))
  exact ⟨y, eAll.mono (by
      have hCp1 : C_p1 - 2 + 2 = C_p1 := by dsimp [C_p1]; omega
      rw [hs0_q0, Nat.sub_zero, hCp1, Nat.mul_comm m C_p1, Nat.mul_succ]; dsimp [m]; omega),
    hy_in, hy_pos, hy_neg, hy_hi⟩

/-! ### 2. Odd-Slot Zeroing Helper and Static Sorted-Table Bundle (`QuadStaticTables`) -/

/-- Zero `regs rLen` consecutive odd slots starting at `regs rBaseSlot` (`oddStart = regs 6`). -/
def zeroOddSlotsCode {R : ℕ} (rOddStart rBaseSlot rLen rZero rOne rIdx rSlot rTmp : Fin R) :
    Code .standard R :=
  .seq (.op (.const rIdx 0)) <|
  .loop (.lt rIdx rLen)
    (.seq (.op (.bin .add rSlot rBaseSlot rIdx)) <|
     .seq (oddWriteCode rOddStart rSlot rZero rTmp) <|
     .op (.bin .add rIdx rIdx rOne))

/-- Execution certificate for `zeroOddSlotsCode`. -/
theorem exec_zeroOddSlotsCode {F : ConstraintFamily} {k w : ℕ}
    (oddStart baseSlot len : ℕ) (x : Data (quadBankSize F k))
    (hr_os : x.regs (qR 6) = oddStart) (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hr_bs : x.regs (qR 27) = baseSlot) (hr_len : x.regs (qR 28) = len)
    (hfit : Fits w (oddStart + 2 * (baseSlot + len) + 10)) :
    let R := quadBankSize F k
    ∃ y : Data R,
      ExecWithin w (zeroOddSlotsCode (qR 6) (qR 27) (qR 28) (qR 25) (qR 24) (qR 26) (qR 32) (qR 34))
        x y (7 * len + 4) ∧
      (∀ i < len, y.mem (oddStart + 2 * (baseSlot + i)) = 0) ∧
      (∀ a_m, (∀ i < len, a_m ≠ oddStart + 2 * (baseSlot + i)) → y.mem a_m = x.mem a_m) ∧
      ∀ reg : Fin R, reg.val < 26 → y.regs reg = x.regs reg := by
  intro R
  have hb_fits : ∀ v ≤ oddStart + 2 * (baseSlot + len) + 10, Fits w v := fun _ hv ↦ hfit.of_le hv
  let rOddStart : Fin R := qR 6; let rOne : Fin R := qR 24; let rZero : Fin R := qR 25
  let rIdx : Fin R := qR 26; let rBase : Fin R := qR 27; let rLen : Fin R := qR 28
  let rSlot : Fin R := qR 32; let rTmp : Fin R := qR 34
  let s0 := x.set rIdx 0
  have es0 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) x s0 1 :=
    ExecWithin.const (fits_zero w)
  have hs0_idx0 : s0.regs rIdx = 0 := by simp [s0]
  let Inv (s : Data R) : Prop :=
    let idx := s.regs rIdx
    idx ≤ len ∧ s.regs rOddStart = oddStart ∧ s.regs rOne = 1 ∧ s.regs rZero = 0 ∧
    s.regs rBase = baseSlot ∧ s.regs rLen = len ∧
    (∀ i < idx, s.mem (oddStart + 2 * (baseSlot + i)) = 0) ∧
    (∀ a_m, (∀ i < len, a_m ≠ oddStart + 2 * (baseSlot + i)) → s.mem a_m = x.mem a_m) ∧
    ∀ reg : Fin R, reg.val < 26 → s.regs reg = x.regs reg
  have hInv0 : Inv s0 :=
    ⟨Nat.zero_le _, by simp [s0, rOddStart, rIdx, Fin.ext_iff, hr_os],
      by simp [s0, rOne, rIdx, Fin.ext_iff, hr_1], by simp [s0, rZero, rIdx, Fin.ext_iff, hr_0],
      by simp [s0, rBase, rIdx, Fin.ext_iff, hr_bs], by simp [s0, rLen, rIdx, Fin.ext_iff, hr_len],
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ ↦ rfl,
      fun reg hlt ↦ by
        have hne : reg ≠ rIdx := fun e ↦ by subst e; dsimp [rIdx] at hlt; omega
        simp [s0, Function.update_of_ne hne]⟩
  obtain ⟨y, eLoop, hy_inv, hy_ge⟩ :=
    alg_loop_count1 (index := rIdx) (limit := rLen) (N := len) (T := 5)
      Inv (fun s hs ↦ hs.2.2.2.2.2.1)
      (fun s ⟨_, hs_os, hs_1, hs_0, hs_bs, hs_ln, hs_z, hs_out, hs_reg⟩ hlt ↦ by
        let idx := s.regs rIdx
        have hidx_lt : idx < len := by rwa [hs_ln] at hlt
        let u1 := s.set rSlot (baseSlot + idx)
        have eu1 : ExecWithin w (.op (.bin .add rSlot rBase rIdx)) s u1 1 :=
          exec_bin_q .add rSlot rBase rIdx s (baseSlot + idx) (by rw [BinOp.eval, hs_bs])
            (hb_fits _ (by omega))
        have hu1_os : u1.regs rOddStart = oddStart := by
          simp [u1, rOddStart, rSlot, Fin.ext_iff, hs_os]
        obtain ⟨u2, eu2, hu2_mem, hu2_f⟩ :=
          exec_oddWriteCode (w := w) rOddStart rSlot rZero rTmp finR_ne finR_ne u1
            (hb_fits _ (by rw [hu1_os]; simp [u1]; omega))
        let t := u2.set rIdx (idx + 1)
        have et : ExecWithin w (.op (.bin .add rIdx rIdx rOne)) u2 t 1 :=
          exec_bin_q .add rIdx rIdx rOne u2 (idx + 1)
            (by rw [BinOp.eval, hu2_f rIdx finR_ne, hu2_f rOne finR_ne]
                simp [u1, rIdx, rOne, rSlot, Fin.ext_iff, hs_1, idx])
            (hb_fits _ (by omega))
        have ht_keep : ∀ reg : Fin R, reg ≠ rIdx → reg ≠ rSlot → reg ≠ rTmp →
            t.regs reg = s.regs reg := fun reg h26 h32 h34 ↦ by
          simp [t, Function.update_of_ne h26, hu2_f reg h34, u1, Function.update_of_ne h32]
        have hu1_0 : u1.regs rZero = 0 := by simp [u1, rZero, rSlot, Fin.ext_iff, hs_0]
        refine ⟨t, (eu1.seq (eu2.seq et)).mono (by decide),
          ⟨Nat.succ_le_of_lt hidx_lt, (ht_keep rOddStart finR_ne finR_ne finR_ne).trans hs_os,
            (ht_keep rOne finR_ne finR_ne finR_ne).trans hs_1,
            (ht_keep rZero finR_ne finR_ne finR_ne).trans hs_0,
            (ht_keep rBase finR_ne finR_ne finR_ne).trans hs_bs,
            (ht_keep rLen finR_ne finR_ne finR_ne).trans hs_ln, fun i hi ↦ ?_, fun a_m hna ↦ ?_,
            fun reg hlt26 ↦ (ht_keep reg
              (fun e ↦ by subst e; dsimp [rIdx] at hlt26; omega)
              (fun e ↦ by subst e; dsimp [rSlot] at hlt26; omega)
              (fun e ↦ by subst e; dsimp [rTmp] at hlt26; omega)).trans (hs_reg reg hlt26)⟩,
          by simp [t, idx]⟩
        · simp only [t, Data.set_regs, Function.update_self] at hi
          simp only [t, Data.set_mem, hu2_mem, hu1_os, hu1_0]
          have hu1_sl : u1.regs rSlot = baseSlot + idx := by simp [u1]
          rw [hu1_sl]
          by_cases hii : i = idx
          · subst hii; simp
          · rw [Function.update_of_ne (by omega)]; exact hs_z i (by omega)
        · simp only [t, Data.set_mem, hu2_mem, hu1_os, hu1_0]
          have hu1_sl : u1.regs rSlot = baseSlot + idx := by simp [u1]
          rw [hu1_sl, Function.update_of_ne (hna idx hidx_lt)]; exact hs_out a_m hna)
      hInv0.1 hInv0
  have hy_idx : y.regs rIdx = len :=
    le_antisymm hy_inv.1 (by rwa [hy_inv.2.2.2.2.2.1] at hy_ge)
  obtain ⟨_, _, _, _, _, _, hy_z, hy_out, hy_reg⟩ := hy_inv
  rw [hy_idx] at hy_z
  exact ⟨y, (es0.seq eLoop).mono (by rw [hs0_idx0, Nat.sub_zero, Nat.mul_comm len 7]; omega),
    hy_z, hy_out, hy_reg⟩

/-- Read-only odd-memory tables (`posCell`, `negCell`, and sorted tuple arrays for `r = 1, 2, 3`)
built once by `quadInitCode0` in odd slots `< (mkQuadSlots Φ.n Φ.constraints.length P k).prev1`
and preserved untouched across every dynamic subroutine call. -/
structure QuadStaticTables {F : ConstraintFamily} (Φ : CSPInstance F) (D P k oddStart : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- `2 ≤ D`, `P = 2 ^ D`, `Φ.n ≤ P`, and `2 ^ (D - 1) < Φ.n`. -/
  dyadic_bounds : 2 ≤ D ∧ P = 2 ^ D ∧ Φ.n ≤ P ∧ 2 ^ (D - 1) < Φ.n
  /-- `oddStart` is odd. -/
  oddStart_odd : oddStart % 2 = 1
  /-- Odd slot `0 .. (n + 1)^2 - 1` holds `brutePosCell 2 Φ.constraints`. -/
  posCell_eq : ∀ addr < (Φ.n + 1) ^ 2,
    mem (oddStart + 2 * addr) = brutePosCell 2 Φ.constraints addr
  /-- Odd slot `(n + 1)^2 .. 2 * (n + 1)^2 - 1` holds `bruteNegCell 2 Φ.constraints`. -/
  negCell_eq : ∀ addr < (Φ.n + 1) ^ 2,
    mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr
  /-- Sorted part-1 tuple table (`quadA1 k`). -/
  sorted1 :
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    QuadSortedPart Φ P (quadA1 k)
      (fun v ↦ mem (oddStart + 2 * (sl.code1 + v)))
      (fun v ↦ mem (oddStart + 2 * (sl.val1 + v)))
      (fun v ↦ mem (oddStart + 2 * (sl.nw1 + v)))
  /-- Sorted part-2 tuple table (`quadA2 k`). -/
  sorted2 :
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    QuadSortedPart Φ P (quadA2 k)
      (fun v ↦ mem (oddStart + 2 * (sl.code2 + v)))
      (fun v ↦ mem (oddStart + 2 * (sl.val2 + v)))
      (fun v ↦ mem (oddStart + 2 * (sl.nw2 + v)))
  /-- Sorted part-3 tuple table (`quadA3 k`). -/
  sorted3 :
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    QuadSortedPart Φ P (quadA3 k)
      (fun v ↦ mem (oddStart + 2 * (sl.code3 + v)))
      (fun v ↦ mem (oddStart + 2 * (sl.val3 + v)))
      (fun v ↦ mem (oddStart + 2 * (sl.nw3 + v)))

/-- Modifying memory only at addresses `≥ oddStart + 2 * sl.prev1` (or at even addresses) preserves
`QuadStaticTables`. -/
theorem QuadStaticTables.of_mem_agree {F : ConstraintFamily} {Φ : CSPInstance F}
    {D P k oddStart : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : QuadStaticTables Φ D P k oddStart mem₁)
    (hagree : ∀ s < (mkQuadSlots Φ.n Φ.constraints.length P k).prev1,
      mem₂ (oddStart + 2 * s) = mem₁ (oddStart + 2 * s)) :
    QuadStaticTables Φ D P k oddStart mem₂ := by
  have hp1_ge : 2 * (Φ.n + 1) ^ 2 + 3 * P ^ quadA1 k + 3 * P ^ quadA2 k + 3 * P ^ quadA3 k =
      (mkQuadSlots Φ.n Φ.constraints.length P k).prev1 := rfl
  have hpart : ∀ {a baseC baseV baseW : ℕ},
      baseC + P ^ a ≤ (mkQuadSlots Φ.n Φ.constraints.length P k).prev1 →
      baseV + P ^ a ≤ (mkQuadSlots Φ.n Φ.constraints.length P k).prev1 →
      baseW + P ^ a ≤ (mkQuadSlots Φ.n Φ.constraints.length P k).prev1 →
      QuadSortedPart Φ P a
        (fun v ↦ mem₁ (oddStart + 2 * (baseC + v)))
        (fun v ↦ mem₁ (oddStart + 2 * (baseV + v)))
        (fun v ↦ mem₁ (oddStart + 2 * (baseW + v))) →
      QuadSortedPart Φ P a
        (fun v ↦ mem₂ (oddStart + 2 * (baseC + v)))
        (fun v ↦ mem₂ (oddStart + 2 * (baseV + v)))
        (fun v ↦ mem₂ (oddStart + 2 * (baseW + v))) := by
    intro a bC bV bW hC hV hW ⟨hb, hs, hz, hant, hc⟩
    refine ⟨fun v hv ↦ ?_, fun v hv hv1 ↦ ?_, fun v hv hv0 ↦ ?_,
      fun {u v} huv hv ↦ ?_, fun hnP t ht ↦ ?_⟩
    · rw [hagree (bV + v) (by omega), hagree (bW + v) (by omega)]; exact hb v hv
    · rw [hagree (bV + v) (by omega)] at hv1
      rw [hagree (bC + v) (by omega), hagree (bW + v) (by omega)]; exact hs v hv hv1
    · rw [hagree (bV + v) (by omega)] at hv0
      rw [hagree (bW + v) (by omega)]; exact hz v hv hv0
    · rw [hagree (bW + v) (by omega), hagree (bW + u) (by omega)]; exact hant huv hv
    · obtain ⟨v, hv, h1, h2, h3⟩ := hc hnP t ht
      exact ⟨v, hv, by rwa [hagree (bV + v) (by omega)], by rwa [hagree (bC + v) (by omega)],
        by rwa [hagree (bW + v) (by omega)]⟩
  exact ⟨h.dyadic_bounds, h.oddStart_odd,
    fun addr ha ↦ (hagree addr (by omega)).trans (h.posCell_eq addr ha),
    fun addr ha ↦ (hagree ((Φ.n + 1) ^ 2 + addr) (by omega)).trans (h.negCell_eq addr ha),
    hpart (by simp; omega) (by simp; omega) (by simp; omega) h.sorted1,
    hpart (by simp; omega) (by simp; omega) (by simp; omega) h.sorted2,
    hpart (by simp; omega) (by simp; omega) (by simp; omega) h.sorted3⟩


/-- Phase A of `quadInitCode0` (`k ≤ Φ.n`): runs Pass 1, moves `posCell`/`negCell` into odd slots,
loads `rPosEmpty`/`rNegShift`, zeroes `[0, endDirty)`, computes `(D, P, sNext, N1, N2, N3, D_cap)`.
-/
def quadInitPhaseACode (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  have hcast : 20 + max (familyMaxArity F) 2 ≤ R := by
    dsimp [R]; rw [quadBankSize_eq_add]; omega
  let rN : Fin R := qR 4; let rM : Fin R := qR 5; let rOddStart : Fin R := qR 6
  let rPosEmpty : Fin R := qR 7; let rNegShift : Fin R := qR 8; let rD : Fin R := qR 9
  let rP : Fin R := qR 11; let rSNext : Fin R := qR 12; let rN1 : Fin R := qR 20
  let rN2 : Fin R := qR 21; let rN3 : Fin R := qR 22; let rDCap : Fin R := qR 23
  let rOne : Fin R := qR 24; let rZero : Fin R := qR 25; let rIdx : Fin R := qR 26
  let rBase : Fin R := qR 27; let rLen : Fin R := qR 28; let rCurCode : Fin R := qR 29
  let rCurScr : Fin R := qR 30; let rSlot : Fin R := qR 32; let rVal : Fin R := qR 33
  let rTmp : Fin R := qR 34
  let C_node := ((a1 + a1 * a1) + (a2 + a2 * a2) + (a3 + a3 * a3)) * 16
  let C_cross := quadCrossShift F a1 a2 + quadCrossShift F a2 a3 + quadCrossShift F a1 a3
  let _ := hk
  let copyCellsBody : Code .standard R :=
    .seq (.op (.bin .add rSlot rBase rIdx)) <|
    .seq (.op (.load rVal rSlot)) <|
    .seq (oddWriteCode rOddStart rIdx rVal rTmp) <|
    .seq (.op (.bin .add rSlot rCurCode rIdx)) <|
    .seq (.op (.load rVal rSlot)) <|
    .seq (.op (.bin .add rSlot rLen rIdx)) <|
    .seq (oddWriteCode rOddStart rSlot rVal rTmp) <|
    .op (.bin .add rIdx rIdx rOne)
  .seq ((quadPass1Code F).rename (Fin.castLE hcast)) <|
  .seq (.op (.const rOne 1)) <| .seq (.op (.const rZero 0)) <|
  .seq (.op (.load rN rOne)) <| .seq (.op (.const rTmp 2)) <|
  .seq (.op (.load rM rTmp)) <| .seq (.op (.load rBase rZero)) <|
  .seq (.op (.bin .add rBase rBase rOne)) <| .seq (.op (.bin .add rLen rN rOne)) <|
  .seq (.op (.bin .mul rLen rLen rLen)) <| .seq (.op (.bin .add rCurCode rBase rLen)) <|
  .seq (.op (.bin .add rCurScr rCurCode rLen)) <|
  .seq (.op (.bin .add rOddStart rCurScr rCurScr)) <|
  .seq (.op (.bin .add rOddStart rOddStart rOne)) <| .seq (.op (.const rIdx 0)) <|
  .seq (.loop (.lt rIdx rLen) copyCellsBody) <|
  .seq (.op (.bin .add rSlot rN rOne)) <| .seq (.op (.bin .mul rSlot rSlot rN)) <|
  .seq (.op (.bin .add rSlot rN rSlot)) <| .seq (oddReadCode rPosEmpty rOddStart rSlot rTmp) <|
  .seq (.op (.bin .add rSlot rLen rSlot)) <| .seq (oddReadCode rNegShift rOddStart rSlot rTmp) <|
  .seq (.op (.const rVal C_node)) <| .seq (.op (.bin .mul rVal rVal rM)) <|
  .seq (.op (.bin .add rNegShift rNegShift rVal)) <| .seq (.op (.const rVal C_cross)) <|
  .seq (.op (.bin .add rNegShift rNegShift rVal)) <| .seq (.op (.const rIdx 0)) <|
  .seq (zeroFill rIdx rCurScr rZero rOne) <|
  .seq (.op (.const rD 0)) <| .seq (.op (.const rP 1)) <|
  .seq (.loop (.lt rP rN) (.seq (.op (.bin .add rP rP rP)) (.op (.bin .add rD rD rOne)))) <|
  .seq (.op (.bin .add rTmp rOne rOne)) <| .seq (.op (.bin .div rSNext rP rTmp)) <|
  .seq (powRegCode rN1 rP a1) <| .seq (powRegCode rN2 rP a2) <| .seq (powRegCode rN3 rP a3) <|
  .seq (.op (.bin .mul rDCap rN2 rN3)) <| .seq (.op (.bin .mul rVal rN1 rN3)) <|
  .seq (.op (.bin .add rDCap rDCap rVal)) <| .seq (.op (.bin .mul rVal rN1 rN2)) <|
  .op (.bin .add rDCap rDCap rVal)


private lemma quadInit_Cnode_le {a1 a2 a3 k : ℕ} (hs : a1 + a2 + a3 = k) :
    ((a1 + a1 * a1) + (a2 + a2 * a2) + (a3 + a3 * a3)) * 16 ≤ 32 * (k + 1) ^ 2 := by
  have h1 : a1 + a1 * a1 + (a2 + a2 * a2) + (a3 + a3 * a3) ≤ 2 * (k + 1) ^ 2 := by nlinarith
  omega

private lemma quadInit_Ccross_le (F : ConstraintFamily) {a1 a2 a3 k : ℕ} (hs : a1 + a2 + a3 = k) :
    quadCrossShift F a1 a2 + quadCrossShift F a2 a3 + quadCrossShift F a1 a3 ≤
      32 * F.length * (k + 1) ^ 2 := by
  rw [quadCrossShift_eq, quadCrossShift_eq, quadCrossShift_eq]
  have h1 : a1 * a2 + a2 * a3 + a1 * a3 ≤ (k + 1) ^ 2 := by nlinarith
  have h2 : a1 * a2 * (32 * F.length) + a2 * a3 * (32 * F.length) +
      a1 * a3 * (32 * F.length) = (a1 * a2 + a2 * a3 + a1 * a3) * (32 * F.length) := by ring
  rw [h2, mul_comm (32 * F.length)]
  exact Nat.mul_le_mul_right _ h1

private lemma exec_quadInitPhaseA_pow {F : ConstraintFamily} {k w : ℕ} (hk : 3 ≤ k)
    (Φ : CSPInstance F) (hkn : k ≤ Φ.n) (y5 : Data (quadBankSize F k))
    (hy5_n : y5.regs (qR 4) = Φ.n) (hy5_1 : y5.regs (qR 24) = 1)
    (hb_sc2 : Fits w (2 * (Φ.scale + 3) ^ 2))
    (hb_pk : Fits w (3 * 2 ^ k * (Φ.scale + 3) ^ k)) :
    let R := quadBankSize F k
    let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
    let rN : Fin R := qR 4; let rD : Fin R := qR 9; let rP : Fin R := qR 11
    let rSNext : Fin R := qR 12; let rN1 : Fin R := qR 20; let rN2 : Fin R := qR 21
    let rN3 : Fin R := qR 22; let rDCap : Fin R := qR 23; let rOne : Fin R := qR 24
    let rVal : Fin R := qR 33; let rTmp : Fin R := qR 34
    let code : Code .standard R :=
      .seq (.op (.const rD 0)) <| .seq (.op (.const rP 1)) <|
      .seq (.loop (.lt rP rN) (.seq (.op (.bin .add rP rP rP)) (.op (.bin .add rD rD rOne)))) <|
      .seq (.op (.bin .add rTmp rOne rOne)) <| .seq (.op (.bin .div rSNext rP rTmp)) <|
      .seq (powRegCode rN1 rP a1) <| .seq (powRegCode rN2 rP a2) <| .seq (powRegCode rN3 rP a3) <|
      .seq (.op (.bin .mul rDCap rN2 rN3)) <| .seq (.op (.bin .mul rVal rN1 rN3)) <|
      .seq (.op (.bin .add rDCap rDCap rVal)) <| .seq (.op (.bin .mul rVal rN1 rN2)) <|
      .op (.bin .add rDCap rDCap rVal)
    ∃ (D P : ℕ) (y : Data R),
      2 ≤ D ∧ P = 2 ^ D ∧ Φ.n ≤ P ∧ 2 ^ (D - 1) < Φ.n ∧
      ExecWithin w code y5 y (8 * Φ.n + 2 * k + 18) ∧
      y.mem = y5.mem ∧
      (∀ reg : Fin R, reg.val ∈ ({4, 5, 6, 7, 8, 24, 25} : Finset ℕ) → y.regs reg = y5.regs reg) ∧
      y.regs rD = D ∧ y.regs rP = P ∧ y.regs rSNext = P / 2 ∧
      y.regs rN1 = P ^ a1 ∧ y.regs rN2 = P ^ a2 ∧ y.regs rN3 = P ^ a3 ∧
      y.regs rDCap = P ^ a2 * P ^ a3 + P ^ a1 * P ^ a3 + P ^ a1 * P ^ a2 := by
  intro R a1 a2 a3 rN rD rP rSNext rN1 rN2 rN3 rDCap rOne rVal rTmp _
  let n := Φ.n
  obtain ⟨ha1, ha2, ha3, hasum⟩ := quadA_pos_and_sum hk
  have hsc_ge : n + 3 ≤ Φ.scale := by
    have : n + Φ.constraints.length + F.length + familyMaxArity F + 3 ≤ Φ.scale := le_rfl; omega
  have hpow1_le_2 : Φ.scale + 3 ≤ (Φ.scale + 3) ^ 2 := by nlinarith
  let d1 := y5.set rD 0; let d2 := d1.set rP 1
  have ed1 : ExecWithin (B := .standard) w (.op (.const rD 0)) y5 d1 1 :=
    ExecWithin.const (fits_zero w)
  have ed2 : ExecWithin (B := .standard) w (.op (.const rP 1)) d1 d2 1 :=
    ExecWithin.const (hb_sc2.of_le (by nlinarith))
  let InvPow (s : Data R) : Prop :=
    ∃ d : ℕ, s.regs rD = d ∧ s.regs rP = 2 ^ d ∧ (0 < d → 2 ^ (d - 1) < n) ∧
      2 ^ d ≤ 2 * n ∧ s.mem = y5.mem ∧
      ∀ reg : Fin R, reg ≠ rD → reg ≠ rP → s.regs reg = y5.regs reg
  have hPow0 : InvPow d2 :=
    ⟨0, by simp [d2, d1, rD, rP, Fin.ext_iff], by simp [d2],
      fun h ↦ absurd h (lt_irrefl 0), by omega, rfl,
      fun reg h9 h11 ↦ by simp [d2, d1, Function.update_of_ne h11, Function.update_of_ne h9]⟩
  obtain ⟨y6, ey6_raw, ⟨D, hy6_d, hy6_p, hD_prev, hP_le2n, hy6_m, hy6_f⟩, hstop_pow⟩ :=
    ExecWithin.loop_invariant (cond := .lt rP rN)
      (body := .seq (.op (.bin .add rP rP rP)) (.op (.bin .add rD rD rOne))) (T := 2)
      InvPow (fun s ↦ 2 * n - s.regs rP)
      (fun s ⟨d, hsd, hsp, _, _, hsm, hsf⟩ hc ↦ by
        have hsn : s.regs rN = n := (hsf rN (finR_ne) (finR_ne)).trans hy5_n
        have hs1 : s.regs rOne = 1 := (hsf rOne (finR_ne) (finR_ne)).trans hy5_1
        have hlt_n : 2 ^ d < n := by rwa [Cond.holds_lt, hsp, hsn] at hc
        have hd_lt_n : d < n := lt_of_lt_of_le (Nat.lt_two_pow_self (n := d)) hlt_n.le
        let t1 := s.set rP (2 ^ (d + 1)); let t2 := t1.set rD (d + 1)
        have et1 : ExecWithin w (.op (.bin .add rP rP rP)) s t1 1 :=
          exec_bin_q .add rP rP rP s (2 ^ (d + 1)) (by rw [BinOp.eval, hsp, pow_succ]; ring)
            (hb_sc2.of_le (by rw [pow_succ]; nlinarith))
        have et2 : ExecWithin w (.op (.bin .add rD rD rOne)) t1 t2 1 :=
          exec_bin_q .add rD rD rOne t1 (d + 1)
            (by simp [t1, rD, rOne, rP, Fin.ext_iff, hsd, hs1, BinOp.eval])
            (hb_sc2.of_le (by nlinarith))
        refine ⟨t2, et1.seq et2,
          ⟨d + 1, by simp [t2], by simp [t2, t1, rP, rD, Fin.ext_iff],
            fun _ ↦ by simpa using hlt_n, by rw [pow_succ]; omega, hsm,
            fun reg h9 h11 ↦ by
              simp [t2, t1, Function.update_of_ne h9, Function.update_of_ne h11, hsf reg h9 h11]⟩,
          by
            have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
            simp [t2, t1, rP, rD, Fin.ext_iff, hsp, pow_succ]; omega⟩)
      hPow0
  have hd2_rank : 2 * n - d2.regs rP ≤ 2 * n := by simp [d2]
  have ey6 : ExecWithin w (.loop (.lt rP rN)
      (.seq (.op (.bin .add rP rP rP)) (.op (.bin .add rD rD rOne)))) d2 y6 (8 * n + 2) :=
    ey6_raw.mono (by omega)
  let P := 2 ^ D
  have hy6_n : y6.regs rN = n := (hy6_f rN (finR_ne) (finR_ne)).trans hy5_n
  have hP_ge_n : n ≤ P := by simp only [Cond.holds_lt, hy6_p, hy6_n] at hstop_pow; omega
  have hD_ge2 : 2 ≤ D := by
    by_contra hlt2
    have hP_le2 : P ≤ 2 := (Nat.pow_le_pow_right (by decide) (by omega : D ≤ 1)).trans (by decide)
    omega
  have hD_prev' : 2 ^ (D - 1) < n := hD_prev (by omega)
  have hP_pow_le : ∀ e ≤ k, P ^ e ≤ 2 ^ k * (Φ.scale + 3) ^ k := fun e he ↦ by
    calc P ^ e ≤ (2 * (Φ.scale + 3)) ^ e := Nat.pow_le_pow_left (by omega) e
      _ ≤ (2 * (Φ.scale + 3)) ^ k := Nat.pow_le_pow_right (by omega) he
      _ = 2 ^ k * (Φ.scale + 3) ^ k := Nat.mul_pow 2 (Φ.scale + 3) k
  have hfit_Pk : ∀ e ≤ k, Fits w (P ^ e) := fun e he ↦
    hb_pk.of_le ((hP_pow_le e he).trans (by
      have := Nat.mul_le_mul_right (2 ^ k * (Φ.scale + 3) ^ k) (by decide : 1 ≤ 3); nlinarith))
  have hfit_dc : Fits w (P ^ a2 * P ^ a3 + P ^ a1 * P ^ a3 + P ^ a1 * P ^ a2) := by
    have h1 : P ^ a2 * P ^ a3 ≤ 2 ^ k * (Φ.scale + 3) ^ k := by
      rw [← Nat.pow_add]; exact hP_pow_le _ (by omega)
    have h2 : P ^ a1 * P ^ a3 ≤ 2 ^ k * (Φ.scale + 3) ^ k := by
      rw [← Nat.pow_add]; exact hP_pow_le _ (by omega)
    have h3 : P ^ a1 * P ^ a2 ≤ 2 ^ k * (Φ.scale + 3) ^ k := by
      rw [← Nat.pow_add]; exact hP_pow_le _ (by omega)
    exact hb_pk.of_le (by
      calc _ ≤ 3 * (2 ^ k * (Φ.scale + 3) ^ k) := by omega
        _ = 3 * 2 ^ k * (Φ.scale + 3) ^ k := by ring)
  let f1 := y6.set rTmp 2; let f2 := f1.set rSNext (P / 2)
  have ef1 : ExecWithin w (.op (.bin .add rTmp rOne rOne)) y6 f1 1 :=
    exec_bin_q .add rTmp rOne rOne y6 2 (by rw [BinOp.eval, hy6_f rOne finR_ne finR_ne, hy5_1])
      (hb_sc2.of_le (by nlinarith))
  have ef2 : ExecWithin w (.op (.bin .div rSNext rP rTmp)) f1 f2 1 :=
    exec_bin_q .div rSNext rP rTmp f1 (P / 2)
      (by simp [f1, rP, rTmp, Fin.ext_iff, hy6_p, BinOp.eval, P])
      (hfit_dc.of_le (by
        have hP_le : P ≤ P ^ a1 * P ^ a2 := by
          calc P = P ^ 1 := (pow_one P).symm
            _ ≤ P ^ (a1 + a2) := Nat.pow_le_pow_right (by omega) (by omega)
            _ = P ^ a1 * P ^ a2 := Nat.pow_add P a1 a2
        exact (Nat.div_le_self P 2).trans (hP_le.trans (by omega))))
  have hf2_p : f2.regs rP = P := by simp [f2, f1, rP, rSNext, rTmp, Fin.ext_iff, hy6_p, P]
  obtain ⟨f3, ef3, hf3_m, hf3_n1, hf3_f⟩ := exec_powRegCode (w := w) rN1 rP a1 f2 finR_ne
    (hfit_Pk 0 (Nat.zero_le k)) (by rw [hf2_p]; exact hfit_Pk a1 (by omega))
  rw [hf2_p] at hf3_n1; have hf3_p : f3.regs rP = P := (hf3_f rP finR_ne).trans hf2_p
  obtain ⟨f4, ef4, hf4_m, hf4_n2, hf4_f⟩ := exec_powRegCode (w := w) rN2 rP a2 f3 finR_ne
    (hfit_Pk 0 (Nat.zero_le k)) (by rw [hf3_p]; exact hfit_Pk a2 (by omega))
  rw [hf3_p] at hf4_n2; have hf4_p : f4.regs rP = P := (hf4_f rP finR_ne).trans hf3_p
  obtain ⟨f5, ef5, hf5_m, hf5_n3, hf5_f⟩ := exec_powRegCode (w := w) rN3 rP a3 f4 finR_ne
    (hfit_Pk 0 (Nat.zero_le k)) (by rw [hf4_p]; exact hfit_Pk a3 (by omega))
  rw [hf4_p] at hf5_n3
  have hf5_keep : ∀ reg : Fin R, reg ≠ rSNext → reg ≠ rN1 → reg ≠ rN2 → reg ≠ rN3 →
      reg ≠ rTmp → f5.regs reg = y6.regs reg := fun reg h12 h20 h21 h22 h34 ↦ by
    rw [hf5_f reg h22, hf4_f reg h21, hf3_f reg h20]
    simp [f2, f1, Function.update_of_ne h12, Function.update_of_ne h34]
  have hf5_n1 : f5.regs rN1 = P ^ a1 := (hf5_f rN1 finR_ne).trans ((hf4_f rN1 finR_ne).trans hf3_n1)
  have hf5_n2 : f5.regs rN2 = P ^ a2 := (hf5_f rN2 finR_ne).trans hf4_n2
  let g1 := f5.set rDCap (P ^ a2 * P ^ a3); let g2 := g1.set rVal (P ^ a1 * P ^ a3)
  let g3 := g2.set rDCap (P ^ a2 * P ^ a3 + P ^ a1 * P ^ a3)
  let g4 := g3.set rVal (P ^ a1 * P ^ a2)
  let y := g4.set rDCap (P ^ a2 * P ^ a3 + P ^ a1 * P ^ a3 + P ^ a1 * P ^ a2)
  have eg1 : ExecWithin w (.op (.bin .mul rDCap rN2 rN3)) f5 g1 1 := exec_bin_q .mul rDCap rN2 rN3
    f5 (P ^ a2 * P ^ a3) (by rw [BinOp.eval, hf5_n2, hf5_n3]) (hfit_dc.of_le (by omega))
  have eg2 : ExecWithin w (.op (.bin .mul rVal rN1 rN3)) g1 g2 1 := exec_bin_q .mul rVal rN1 rN3 g1
    (P ^ a1 * P ^ a3) (by simp [g1, rN1, rN3, rDCap, Fin.ext_iff, hf5_n1, hf5_n3, BinOp.eval])
    (hfit_dc.of_le (by omega))
  have eg3 : ExecWithin w (.op (.bin .add rDCap rDCap rVal)) g2 g3 1 := exec_bin_q .add rDCap rDCap
    rVal g2 (P ^ a2 * P ^ a3 + P ^ a1 * P ^ a3)
    (by simp [g2, g1, rDCap, rVal, Fin.ext_iff, BinOp.eval]) (hfit_dc.of_le (by omega))
  have eg4 : ExecWithin w (.op (.bin .mul rVal rN1 rN2)) g3 g4 1 := exec_bin_q .mul rVal rN1 rN2 g3
    (P ^ a1 * P ^ a2) (by simp [g3, g2, g1, rN1, rN2, rDCap, rVal, Fin.ext_iff, hf5_n1, hf5_n2,
      BinOp.eval]) (hfit_dc.of_le (by omega))
  have eg5 : ExecWithin w (.op (.bin .add rDCap rDCap rVal)) g4 y 1 := exec_bin_q .add rDCap rDCap
    rVal g4 (P ^ a2 * P ^ a3 + P ^ a1 * P ^ a3 + P ^ a1 * P ^ a2)
    (by simp [g4, g3, rDCap, rVal, Fin.ext_iff, BinOp.eval]) hfit_dc
  have ePow := ed1.seq (ed2.seq (ey6.seq (ef1.seq (ef2.seq (ef3.seq
    (ef4.seq (ef5.seq (eg1.seq (eg2.seq (eg3.seq (eg4.seq eg5)))))))))))
  have hy_keep : ∀ reg : Fin R, reg.val ∈ ({4, 5, 6, 7, 8, 9, 11, 24, 25} : Finset ℕ) →
      y.regs reg = y6.regs reg := fun reg hmem ↦ by
    have hne : reg ≠ rDCap ∧ reg ≠ rVal ∧ reg ≠ rSNext ∧ reg ≠ rN1 ∧ reg ≠ rN2 ∧ reg ≠ rN3 ∧
        reg ≠ rTmp := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro e; subst e; dsimp [rDCap, rVal, rSNext, rN1, rN2, rN3, rTmp] at hmem; omega)
    simp only [y, g4, g3, g2, g1, Data.set_regs, Function.update_of_ne hne.1,
      Function.update_of_ne hne.2.1]
    exact hf5_keep reg hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2
  refine ⟨D, P, y, hD_ge2, rfl, hP_ge_n, hD_prev', ePow.mono (by omega),
    by simp [y, g4, g3, g2, g1, hf5_m, hf4_m, hf3_m, f2, f1, hy6_m],
    fun reg hmem ↦ by
      have hne : reg ≠ rD ∧ reg ≠ rP := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        refine ⟨?_, ?_⟩ <;> (intro e; subst e; dsimp [rD, rP] at hmem; omega)
      have hmem' : reg.val ∈ ({4, 5, 6, 7, 8, 9, 11, 24, 25} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; omega
      exact (hy_keep reg hmem').trans (hy6_f reg hne.1 hne.2),
    (hy_keep rD qd).trans hy6_d,
    (hy_keep rP qd).trans hy6_p,
    by simp [y, g4, g3, g2, g1, rSNext, rDCap, rVal, Fin.ext_iff,
         hf5_f rSNext (finR_ne), hf4_f rSNext (finR_ne), hf3_f rSNext (finR_ne), f2],
    by simp [y, g4, g3, g2, g1, rN1, rDCap, rVal, Fin.ext_iff, hf5_n1],
    by simp [y, g4, g3, g2, g1, rN2, rDCap, rVal, Fin.ext_iff, hf5_n2],
    by simp [y, g4, g3, g2, g1, rN3, rDCap, rVal, Fin.ext_iff, hf5_n3],
    by simp [y]⟩

private lemma exec_quadInitPhaseA_shifts {F : ConstraintFamily} {k w oddStart endDirty : ℕ}
    (Φ : CSPInstance F) (y3 : Data (quadBankSize F k))
    (hy3_n : y3.regs (qR 4) = Φ.n) (hy3_m : y3.regs (qR 5) = Φ.constraints.length)
    (hy3_os : y3.regs (qR 6) = oddStart) (hy3_1 : y3.regs (qR 24) = 1)
    (hy3_0 : y3.regs (qR 25) = 0) (hy3_len : y3.regs (qR 28) = (Φ.n + 1) ^ 2)
    (hy3_ed : y3.regs (qR 30) = endDirty)
    (hy3_pos : ∀ addr < (Φ.n + 1) ^ 2, y3.mem (oddStart + 2 * addr) =
      brutePosCell 2 Φ.constraints addr)
    (hy3_neg : ∀ addr < (Φ.n + 1) ^ 2,
      y3.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr)
    (hfit_sh : Fits w (oddStart + 4 * (Φ.n + 1) ^ 2 +
      bruteNegCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) +
      quadTotalShift F k Φ.constraints.length +
      ((quadA1 k + quadA1 k * quadA1 k) + (quadA2 k + quadA2 k * quadA2 k) +
        (quadA3 k + quadA3 k * quadA3 k)) * 16 +
      (quadCrossShift F (quadA1 k) (quadA2 k) + quadCrossShift F (quadA2 k) (quadA3 k) +
        quadCrossShift F (quadA1 k) (quadA3 k)) + 10)) :
    let R := quadBankSize F k
    let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
    let C_node := ((a1 + a1 * a1) + (a2 + a2 * a2) + (a3 + a3 * a3)) * 16
    let C_cross := quadCrossShift F a1 a2 + quadCrossShift F a2 a3 + quadCrossShift F a1 a3
    let rN : Fin R := qR 4; let rM : Fin R := qR 5; let rOddStart : Fin R := qR 6
    let rPosEmpty : Fin R := qR 7; let rNegShift : Fin R := qR 8
    let rOne : Fin R := qR 24; let rZero : Fin R := qR 25
    let rLen : Fin R := qR 28; let rCurScr : Fin R := qR 30
    let rSlot : Fin R := qR 32; let rVal : Fin R := qR 33; let rTmp : Fin R := qR 34
    let emptyAddr := Φ.n + (Φ.n + 1) * Φ.n
    ∃ y4 : Data R,
      (∀ {tail : Code .standard R} {z : Data R} {tm : ℕ},
        ExecWithin w tail y4 z tm →
        ExecWithin w
          (.seq (.op (.bin .add rSlot rN rOne)) <| .seq (.op (.bin .mul rSlot rSlot rN)) <|
           .seq (.op (.bin .add rSlot rN rSlot)) <|
           .seq (oddReadCode rPosEmpty rOddStart rSlot rTmp) <|
           .seq (.op (.bin .add rSlot rLen rSlot)) <|
           .seq (oddReadCode rNegShift rOddStart rSlot rTmp) <|
           .seq (.op (.const rVal C_node)) <| .seq (.op (.bin .mul rVal rVal rM)) <|
           .seq (.op (.bin .add rNegShift rNegShift rVal)) <|
           .seq (.op (.const rVal C_cross)) <| .seq (.op (.bin .add rNegShift rNegShift rVal)) <|
           tail) y3 z (15 + tm)) ∧
      y4.mem = y3.mem ∧ y4.regs rN = Φ.n ∧ y4.regs rM = Φ.constraints.length ∧
      y4.regs rOddStart = oddStart ∧ y4.regs rPosEmpty = brutePosCell 2 Φ.constraints emptyAddr ∧
      y4.regs rNegShift = bruteNegCell 2 Φ.constraints emptyAddr +
        quadTotalShift F k Φ.constraints.length ∧
      y4.regs rOne = 1 ∧ y4.regs rZero = 0 ∧ y4.regs rCurScr = endDirty := by
  intro R a1 a2 a3 C_node C_cross rN rM rOddStart rPosEmpty rNegShift rOne rZero rLen rCurScr rSlot
    rVal rTmp emptyAddr
  let n := Φ.n; let m := Φ.constraints.length
  have hempty_lt : emptyAddr < (n + 1) ^ 2 := by dsimp [emptyAddr, n]; nlinarith
  have hCshift_eq : C_node * m + C_cross = quadTotalShift F k m := by
    dsimp only [C_node, C_cross]
    rw [quadTotalShift_eq, quadNodeShift_eq, quadNodeShift_eq, quadNodeShift_eq]; ring
  let q1 := y3.set rSlot (n + 1); let q2 := q1.set rSlot ((n + 1) * n)
  let q3 := q2.set rSlot emptyAddr
  have eq1 : ExecWithin w (.op (.bin .add rSlot rN rOne)) y3 q1 1 :=
    exec_bin_q .add rSlot rN rOne y3 (n + 1) (by rw [BinOp.eval, hy3_n, hy3_1])
      (hfit_sh.of_le (by dsimp [n]; nlinarith))
  have eq2 : ExecWithin w (.op (.bin .mul rSlot rSlot rN)) q1 q2 1 :=
    exec_bin_q .mul rSlot rSlot rN q1 ((n + 1) * n)
      (by simp [q1, rSlot, rN, Fin.ext_iff, hy3_n, BinOp.eval, n])
      (hfit_sh.of_le (by dsimp [n]; nlinarith))
  have eq3 : ExecWithin w (.op (.bin .add rSlot rN rSlot)) q2 q3 1 :=
    exec_bin_q .add rSlot rN rSlot q2 emptyAddr
      (by simp [q2, q1, rSlot, rN, Fin.ext_iff, hy3_n, BinOp.eval, emptyAddr, n])
      (hfit_sh.of_le (by dsimp [n] at hempty_lt ⊢; omega))
  have hq3_os : q3.regs rOddStart = oddStart := by
    simp [q3, q2, q1, rOddStart, rSlot, Fin.ext_iff, hy3_os]
  obtain ⟨q4, eq4, hq4_m, hq4_pe, hq4_f⟩ :=
    exec_oddReadCode (w := w) rPosEmpty rOddStart rSlot rTmp (finR_ne) q3
      (hfit_sh.of_le (by rw [hq3_os]; simp [q3]; dsimp [n] at hempty_lt ⊢; omega))
  rw [hq3_os] at hq4_pe
  have hq4_pe' : q4.regs rPosEmpty = brutePosCell 2 Φ.constraints emptyAddr := by
    rw [hq4_pe]; simp [q3, q2, q1, hy3_pos emptyAddr hempty_lt]
  have hq4_keep : ∀ reg : Fin R, reg ≠ rPosEmpty → reg ≠ rSlot → reg ≠ rTmp →
      q4.regs reg = y3.regs reg := fun reg h7 h32 h34 ↦ by
    rw [hq4_f reg h7 h34]; simp [q3, q2, q1, Function.update_of_ne h32]
  let q5 := q4.set rSlot ((n + 1) ^ 2 + emptyAddr)
  have eq5 : ExecWithin w (.op (.bin .add rSlot rLen rSlot)) q4 q5 1 :=
    exec_bin_q .add rSlot rLen rSlot q4 ((n + 1) ^ 2 + emptyAddr)
      (by rw [BinOp.eval, hq4_keep rLen finR_ne finR_ne finR_ne, hy3_len,
            hq4_f rSlot finR_ne finR_ne]; simp [q3, n])
      (hfit_sh.of_le (by dsimp [n] at hempty_lt ⊢; omega))
  have hq5_os : q5.regs rOddStart = oddStart := by
    simp [q5, rOddStart, rSlot, Fin.ext_iff, hq4_keep rOddStart finR_ne finR_ne finR_ne, hy3_os]
  obtain ⟨q6, eq6, hq6_m, hq6_ns, hq6_f⟩ :=
    exec_oddReadCode (w := w) rNegShift rOddStart rSlot rTmp (finR_ne) q5
      (hfit_sh.of_le (by rw [hq5_os]; simp [q5]; dsimp [n] at hempty_lt ⊢; omega))
  rw [hq5_os] at hq6_ns
  have hq6_ns' : q6.regs rNegShift = bruteNegCell 2 Φ.constraints emptyAddr := by
    rw [hq6_ns]; simp [q5, hq4_m, q3, q2, q1, n, hy3_neg emptyAddr hempty_lt]
  have hq6_keep : ∀ reg : Fin R, reg ≠ rPosEmpty → reg ≠ rNegShift → reg ≠ rSlot → reg ≠ rTmp →
      q6.regs reg = y3.regs reg := fun reg h7 h8 h32 h34 ↦ by
    rw [hq6_f reg h8 h34]; simp [q5, Function.update_of_ne h32, hq4_keep reg h7 h32 h34]
  let q7 := q6.set rVal C_node; let q8 := q7.set rVal (C_node * m)
  let q9 := q8.set rNegShift (bruteNegCell 2 Φ.constraints emptyAddr + C_node * m)
  let q10 := q9.set rVal C_cross
  let q11 := q10.set rNegShift (bruteNegCell 2 Φ.constraints emptyAddr + quadTotalShift F k m)
  have eq7 : ExecWithin (B := .standard) w (.op (.const rVal C_node)) q6 q7 1 :=
    ExecWithin.const (hfit_sh.of_le (by dsimp [C_node, C_cross, a1, a2, a3]; omega))
  have eq8 : ExecWithin w (.op (.bin .mul rVal rVal rM)) q7 q8 1 :=
    exec_bin_q .mul rVal rVal rM q7 (C_node * m)
      (by simp [q7, rVal, rM, Fin.ext_iff,
            hq6_keep rM finR_ne finR_ne finR_ne finR_ne, hy3_m, BinOp.eval, m])
      (hfit_sh.of_le (by dsimp [m] at hCshift_eq ⊢; omega))
  have eq9 : ExecWithin w (.op (.bin .add rNegShift rNegShift rVal)) q8 q9 1 :=
    exec_bin_q .add rNegShift rNegShift rVal q8 (bruteNegCell 2 Φ.constraints emptyAddr +
      C_node * m)
      (by simp [q8, q7, rNegShift, rVal, Fin.ext_iff, hq6_ns', BinOp.eval])
      (hfit_sh.of_le (by dsimp [emptyAddr, m] at hCshift_eq ⊢; omega))
  have eq10 : ExecWithin (B := .standard) w (.op (.const rVal C_cross)) q9 q10 1 :=
    ExecWithin.const (hfit_sh.of_le (by dsimp [C_cross, a1, a2, a3]; omega))
  have eq11 : ExecWithin w (.op (.bin .add rNegShift rNegShift rVal)) q10 q11 1 :=
    exec_bin_q .add rNegShift rNegShift rVal q10
      (bruteNegCell 2 Φ.constraints emptyAddr + quadTotalShift F k m)
      (by simp [q10, q9, rNegShift, rVal, Fin.ext_iff, BinOp.eval, ← hCshift_eq]; omega)
      (hfit_sh.of_le (by dsimp [emptyAddr, m]; omega))
  have hq11_keep : ∀ reg : Fin R, reg ≠ rPosEmpty → reg ≠ rNegShift → reg ≠ rSlot →
      reg ≠ rVal → reg ≠ rTmp → q11.regs reg = y3.regs reg :=
    fun reg h7 h8 h32 h33 h34 ↦ by
      simp [q11, q10, q9, q8, q7, Function.update_of_ne h8, Function.update_of_ne h33,
        hq6_keep reg h7 h8 h32 h34]
  refine ⟨q11, fun htail ↦ (eq1.seq (eq2.seq (eq3.seq (eq4.seq (eq5.seq (eq6.seq (eq7.seq
      (eq8.seq (eq9.seq (eq10.seq (eq11.seq htail))))))))))).mono (by omega),
    by simp [q11, q10, q9, q8, q7, hq6_m, q5, hq4_m, q3, q2, q1],
    (hq11_keep rN finR_ne finR_ne finR_ne finR_ne finR_ne).trans hy3_n,
    (hq11_keep rM finR_ne finR_ne finR_ne finR_ne finR_ne).trans hy3_m,
    (hq11_keep rOddStart finR_ne finR_ne finR_ne finR_ne finR_ne).trans hy3_os,
    by simp [q11, q10, q9, q8, q7, rPosEmpty, rNegShift, rVal, Fin.ext_iff,
         hq6_f rPosEmpty finR_ne finR_ne, q5, rSlot, hq4_pe'],
    by simp [q11, m],
    (hq11_keep rOne finR_ne finR_ne finR_ne finR_ne finR_ne).trans hy3_1,
    (hq11_keep rZero finR_ne finR_ne finR_ne finR_ne finR_ne).trans hy3_0,
    (hq11_keep rCurScr finR_ne finR_ne finR_ne finR_ne finR_ne).trans hy3_ed⟩

private lemma exec_quadInitPhaseA_copy {F : ConstraintFamily} {k w : ℕ}
    (n m L basePos baseNeg endDirty oddStart : ℕ) (posVal negVal : ℕ → ℕ)
    (hbp_os : basePos + L ≤ oddStart) (hbn_os : baseNeg + L ≤ oddStart)
    (y1 y2 : Data (quadBankSize F k))
    (hy1_pos : ∀ addr < L, y1.mem (basePos + addr) = posVal addr)
    (hy1_neg : ∀ addr < L, y1.mem (baseNeg + addr) = negVal addr)
    (hy2_m : y2.mem = y1.mem) (hy2_n : y2.regs (qR 4) = n) (hy2_m' : y2.regs (qR 5) = m)
    (hy2_os : y2.regs (qR 6) = oddStart) (hy2_1 : y2.regs (qR 24) = 1)
    (hy2_0 : y2.regs (qR 25) = 0) (hy2_idx : y2.regs (qR 26) = 0)
    (hy2_bp : y2.regs (qR 27) = basePos) (hy2_len : y2.regs (qR 28) = L)
    (hy2_bn : y2.regs (qR 29) = baseNeg) (hy2_ed : y2.regs (qR 30) = endDirty)
    (hfit_odd : Fits w (oddStart + 2 * (2 * L))) :
    let R := quadBankSize F k
    let rOddStart : Fin R := qR 6; let rOne : Fin R := qR 24; let rIdx : Fin R := qR 26
    let rBase : Fin R := qR 27; let rLen : Fin R := qR 28; let rCurCode : Fin R := qR 29
    let rSlot : Fin R := qR 32; let rVal : Fin R := qR 33; let rTmp : Fin R := qR 34
    let body : Code .standard R :=
      .seq (.op (.bin .add rSlot rBase rIdx)) <| .seq (.op (.load rVal rSlot)) <|
      .seq (oddWriteCode rOddStart rIdx rVal rTmp) <| .seq (.op (.bin .add rSlot rCurCode rIdx)) <|
      .seq (.op (.load rVal rSlot)) <| .seq (.op (.bin .add rSlot rLen rIdx)) <|
      .seq (oddWriteCode rOddStart rSlot rVal rTmp) <| .op (.bin .add rIdx rIdx rOne)
    ∃ y3 : Data R,
      ExecWithin w (.loop (.lt rIdx rLen) body) y2 y3 (15 * L + 2) ∧
      y3.regs (qR 4) = n ∧ y3.regs (qR 5) = m ∧ y3.regs rOddStart = oddStart ∧
      y3.regs rOne = 1 ∧ y3.regs (qR 25) = 0 ∧ y3.regs rLen = L ∧
      y3.regs (qR 30) = endDirty ∧
      (∀ addr < L, y3.mem (oddStart + 2 * addr) = posVal addr) ∧
      (∀ addr < L, y3.mem (oddStart + 2 * (L + addr)) = negVal addr) ∧
      (∀ a_m, (∀ i < L, a_m ≠ oddStart + 2 * i ∧ a_m ≠ oddStart + 2 * (L + i)) →
        y3.mem a_m = y1.mem a_m) := by
  intro R rOddStart rOne rIdx rBase rLen rCurCode rSlot rVal rTmp body
  let rN : Fin R := qR 4; let rM : Fin R := qR 5; let rZero : Fin R := qR 25
  let rCurScr : Fin R := qR 30
  let InvCopy (s : Data R) : Prop :=
    let idx := s.regs rIdx
    idx ≤ L ∧ s.regs rN = n ∧ s.regs rM = m ∧ s.regs rOddStart = oddStart ∧ s.regs rOne = 1 ∧
    s.regs rZero = 0 ∧ s.regs rBase = basePos ∧ s.regs rLen = L ∧ s.regs rCurCode = baseNeg ∧
    s.regs rCurScr = endDirty ∧ (∀ i < idx, s.mem (oddStart + 2 * i) = posVal i) ∧
    (∀ i < idx, s.mem (oddStart + 2 * (L + i)) = negVal i) ∧
    (∀ a_m, (∀ i < L, a_m ≠ oddStart + 2 * i ∧ a_m ≠ oddStart + 2 * (L + i)) →
      s.mem a_m = y1.mem a_m)
  have hCopy0 : InvCopy y2 :=
    ⟨by rw [hy2_idx]; exact Nat.zero_le _, hy2_n, hy2_m', hy2_os, hy2_1, hy2_0, hy2_bp, hy2_len,
      hy2_bn, hy2_ed, fun _ h ↦ by rw [hy2_idx] at h; omega,
      fun _ h ↦ by rw [hy2_idx] at h; omega, fun a_m _ ↦ congrFun hy2_m a_m⟩
  have hne_lt32 : ∀ reg : Fin R, reg.val < 32 → reg ≠ rSlot ∧ reg ≠ rVal ∧ reg ≠ rTmp :=
    fun reg h ↦ ⟨fun e ↦ by subst e; exact absurd h (by simp [rSlot]),
      fun e ↦ by subst e; exact absurd h (by simp [rVal]),
      fun e ↦ by subst e; exact absurd h (by simp [rTmp])⟩
  have hStep : ∀ s, InvCopy s → s.regs rIdx < s.regs rLen →
      ∃ t, ExecWithin w body s t 13 ∧ InvCopy t ∧ t.regs rIdx = s.regs rIdx + 1 := by
    rintro s ⟨_, hs_n, hs_m, hs_os, hs_1, hs_0, hs_bp, hs_len, hs_bn, hs_ed, hs_p, hs_ng,
      hs_out⟩ hlt
    let idx := s.regs rIdx
    have hidx_lt : idx < L := by rwa [hs_len] at hlt
    have hbp_lt_os : basePos + idx < oddStart := by omega
    have hbn_lt_os : baseNeg + idx < oddStart := by omega
    let p1 := s.set rSlot (basePos + idx); let p2 := p1.set rVal (posVal idx)
    have ep1 : ExecWithin w (.op (.bin .add rSlot rBase rIdx)) s p1 1 :=
      exec_bin_q .add rSlot rBase rIdx s (basePos + idx) (by rw [BinOp.eval, hs_bp])
        (hfit_odd.of_le (by omega))
    have ep2 : ExecWithin (B := .standard) w (.op (.load rVal rSlot)) p1 p2 1 :=
      exec_load_q rVal rSlot p1 (posVal idx)
        (by simp only [p1, Data.set_mem, Data.set_regs, Function.update_self]
            rw [hs_out (basePos + idx) (fun _ _ ↦ ⟨by omega, by omega⟩)]; exact hy1_pos idx hidx_lt)
    have hp2_keep : ∀ reg : Fin R, reg.val < 32 → p2.regs reg = s.regs reg := fun reg h ↦ by
      obtain ⟨h32, h33, _⟩ := hne_lt32 reg h
      simp only [p2, p1, Data.set_regs, Function.update_of_ne h33, Function.update_of_ne h32]
    have hp2_os : p2.regs rOddStart = oddStart := (hp2_keep rOddStart qd).trans hs_os
    have hp2_idx : p2.regs rIdx = idx := hp2_keep rIdx qd
    obtain ⟨p3, ep3, hp3_mem, hp3_f⟩ :=
      exec_oddWriteCode (w := w) rOddStart rIdx rVal rTmp finR_ne finR_ne p2
        (hfit_odd.of_le (by rw [hp2_os, hp2_idx]; omega))
    have hp3_keep : ∀ reg : Fin R, reg.val < 32 → p3.regs reg = s.regs reg := fun reg h ↦
      (hp3_f reg (hne_lt32 reg h).2.2).trans (hp2_keep reg h)
    let p4 := p3.set rSlot (baseNeg + idx); let p5 := p4.set rVal (negVal idx)
    let p6 := p5.set rSlot (L + idx)
    have ep4 : ExecWithin w (.op (.bin .add rSlot rCurCode rIdx)) p3 p4 1 :=
      exec_bin_q .add rSlot rCurCode rIdx p3 (baseNeg + idx)
        (by rw [BinOp.eval, hp3_keep rCurCode qd, hp3_keep rIdx qd, hs_bn])
        (hfit_odd.of_le (by omega))
    have ep5 : ExecWithin (B := .standard) w (.op (.load rVal rSlot)) p4 p5 1 :=
      exec_load_q rVal rSlot p4 (negVal idx)
        (by simp only [p4, Data.set_mem, Data.set_regs, Function.update_self, hp3_mem, hp2_os,
              hp2_idx]
            rw [Function.update_of_ne (by omega)]
            change s.mem (baseNeg + idx) = _
            rw [hs_out (baseNeg + idx) (fun _ _ ↦ ⟨by omega, by omega⟩)]; exact hy1_neg idx hidx_lt)
    have hp5_keep : ∀ reg : Fin R, reg.val < 32 → p5.regs reg = s.regs reg := fun reg h ↦ by
      obtain ⟨h32, h33, _⟩ := hne_lt32 reg h
      simp only [p5, p4, Data.set_regs, Function.update_of_ne h33, Function.update_of_ne h32]
      exact hp3_keep reg h
    have ep6 : ExecWithin w (.op (.bin .add rSlot rLen rIdx)) p5 p6 1 :=
      exec_bin_q .add rSlot rLen rIdx p5 (L + idx)
        (by rw [BinOp.eval, hp5_keep rLen qd, hp5_keep rIdx qd, hs_len])
        (hfit_odd.of_le (by omega))
    have hp6_keep : ∀ reg : Fin R, reg.val < 32 → p6.regs reg = s.regs reg := fun reg h ↦ by
      simp only [p6, Data.set_regs, Function.update_of_ne (hne_lt32 reg h).1]; exact hp5_keep reg h
    have hp6_os : p6.regs rOddStart = oddStart := (hp6_keep rOddStart qd).trans hs_os
    have hp6_sl : p6.regs rSlot = L + idx := by simp only [p6, Data.set_regs, Function.update_self]
    have hp6_val : p6.regs rVal = negVal idx := by
      simp only [p6, p5, Data.set_regs, Function.update_of_ne (finR_ne : rVal ≠ rSlot),
        Function.update_self]
    obtain ⟨p7, ep7, hp7_mem, hp7_f⟩ :=
      exec_oddWriteCode (w := w) rOddStart rSlot rVal rTmp finR_ne finR_ne p6
        (hfit_odd.of_le (by rw [hp6_os, hp6_sl]; omega))
    have hp7_keep : ∀ reg : Fin R, reg.val < 32 → p7.regs reg = s.regs reg := fun reg h ↦
      (hp7_f reg (hne_lt32 reg h).2.2).trans (hp6_keep reg h)
    let t := p7.set rIdx (idx + 1)
    have et : ExecWithin w (.op (.bin .add rIdx rIdx rOne)) p7 t 1 :=
      exec_bin_q .add rIdx rIdx rOne p7 (idx + 1)
        (by rw [BinOp.eval, hp7_keep rIdx qd, hp7_keep rOne qd, hs_1]) (hfit_odd.of_le (by omega))
    have ht_keep : ∀ reg : Fin R, reg.val < 32 → reg ≠ rIdx → t.regs reg = s.regs reg :=
      fun reg h h26 ↦ by simp only [t, Data.set_regs,
        Function.update_of_ne h26]; exact hp7_keep reg h
    refine ⟨t, (ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq (ep6.seq (ep7.seq et))))))).mono
        (by decide),
      ⟨by simp only [t, Data.set_regs, Function.update_self]; exact Nat.succ_le_of_lt hidx_lt,
        (ht_keep rN qd finR_ne).trans hs_n, (ht_keep rM qd finR_ne).trans hs_m,
        (ht_keep rOddStart qd finR_ne).trans hs_os, (ht_keep rOne qd finR_ne).trans hs_1,
        (ht_keep rZero qd finR_ne).trans hs_0, (ht_keep rBase qd finR_ne).trans hs_bp,
        (ht_keep rLen qd finR_ne).trans hs_len, (ht_keep rCurCode qd finR_ne).trans hs_bn,
        (ht_keep rCurScr qd finR_ne).trans hs_ed, fun i hi ↦ ?_, fun i hi ↦ ?_, fun a_m hna ↦ ?_⟩,
      by simp only [t, Data.set_regs, Function.update_self, idx]⟩
    · simp only [t, Data.set_regs, Function.update_self] at hi
      simp only [t, Data.set_mem, hp7_mem, hp6_os, hp6_sl, hp6_val, p6, p5, p4, hp3_mem, hp2_os,
        hp2_idx]
      rw [Function.update_of_ne (by omega)]
      by_cases hii : i = idx
      · subst hii; simp only [Function.update_self, p2, Data.set_regs]
      · rw [Function.update_of_ne (by omega)]; exact hs_p i (by omega)
    · simp only [t, Data.set_regs, Function.update_self] at hi
      simp only [t, Data.set_mem, hp7_mem, hp6_os, hp6_sl, hp6_val, p6, p5, p4, hp3_mem, hp2_os,
        hp2_idx]
      by_cases hii : i = idx
      · subst hii; simp only [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hs_ng i (by omega)
    · simp only [t, Data.set_mem, hp7_mem, hp6_os, hp6_sl, hp6_val, p6, p5, p4, hp3_mem, hp2_os,
        hp2_idx]
      rw [Function.update_of_ne (hna idx hidx_lt).2, Function.update_of_ne (hna idx hidx_lt).1]
      exact hs_out a_m hna
  obtain ⟨y3, ey3, hy3_inv, hy3_ge⟩ :=
    alg_loop_count1 (index := rIdx) (limit := rLen) (N := L) (T := 13) (body := body)
      InvCopy (fun s hs ↦ hs.2.2.2.2.2.2.2.1) hStep hCopy0.1 hCopy0
  have hy3_idx : y3.regs rIdx = L :=
    le_antisymm hy3_inv.1 (by rwa [hy3_inv.2.2.2.2.2.2.2.1] at hy3_ge)
  obtain ⟨_, hy3_n, hy3_m, hy3_os, hy3_1, hy3_0, _, hy3_len, _, hy3_ed, hy3_pos, hy3_neg,
    hy3_out⟩ := hy3_inv
  rw [hy3_idx] at hy3_pos hy3_neg
  exact ⟨y3, ey3.mono (by rw [hy2_idx, Nat.sub_zero, Nat.mul_comm L 15]),
    hy3_n, hy3_m, hy3_os, hy3_1, hy3_0, hy3_len, hy3_ed, hy3_pos, hy3_neg, hy3_out⟩

private lemma exec_quadInitPhaseA_setup {F : ConstraintFamily} {k w : ℕ} (Φ : CSPInstance F)
    (y1 : Data (quadBankSize F k))
    (hy1_m0 : y1.mem 0 = (encodeCSPInstance Φ).length)
    (hy1_m1 : y1.mem 1 = Φ.n) (hy1_m2 : y1.mem 2 = Φ.constraints.length)
    (hfit_os : Fits w (2 * ((encodeCSPInstance Φ).length + 1 + 2 * (Φ.n + 1) ^ 2) + 1)) :
    let R := quadBankSize F k
    let basePos := (encodeCSPInstance Φ).length + 1
    let baseNeg := basePos + (Φ.n + 1) ^ 2
    let endDirty := basePos + 2 * (Φ.n + 1) ^ 2
    let oddStart := 2 * endDirty + 1
    let rN : Fin R := qR 4; let rM : Fin R := qR 5; let rOddStart : Fin R := qR 6
    let rOne : Fin R := qR 24; let rZero : Fin R := qR 25; let rIdx : Fin R := qR 26
    let rBase : Fin R := qR 27; let rLen : Fin R := qR 28; let rCurCode : Fin R := qR 29
    let rCurScr : Fin R := qR 30; let rTmp : Fin R := qR 34
    ∃ y2 : Data R,
      (∀ {tail : Code .standard R} {z : Data R} {tm : ℕ},
        ExecWithin w tail y2 z tm →
        ExecWithin w
          (.seq (.op (.const rOne 1)) <| .seq (.op (.const rZero 0)) <|
           .seq (.op (.load rN rOne)) <| .seq (.op (.const rTmp 2)) <|
           .seq (.op (.load rM rTmp)) <| .seq (.op (.load rBase rZero)) <|
           .seq (.op (.bin .add rBase rBase rOne)) <| .seq (.op (.bin .add rLen rN rOne)) <|
           .seq (.op (.bin .mul rLen rLen rLen)) <| .seq (.op (.bin .add rCurCode rBase rLen)) <|
           .seq (.op (.bin .add rCurScr rCurCode rLen)) <|
           .seq (.op (.bin .add rOddStart rCurScr rCurScr)) <|
           .seq (.op (.bin .add rOddStart rOddStart rOne)) <|
           .seq (.op (.const rIdx 0)) tail) y1 z (14 + tm)) ∧
      y2.mem = y1.mem ∧ y2.regs rN = Φ.n ∧ y2.regs rM = Φ.constraints.length ∧
      y2.regs rOddStart = oddStart ∧ y2.regs rOne = 1 ∧ y2.regs rZero = 0 ∧ y2.regs rIdx = 0 ∧
      y2.regs rBase = basePos ∧ y2.regs rLen = (Φ.n + 1) ^ 2 ∧ y2.regs rCurCode = baseNeg ∧
      y2.regs rCurScr = endDirty := by
  intro R basePos baseNeg endDirty oddStart rN rM rOddStart rOne rZero rIdx rBase rLen rCurCode
    rCurScr rTmp
  let n := Φ.n; let m := Φ.constraints.length; let inp := encodeCSPInstance Φ
  have hn1_le : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  have h1_le : 1 ≤ (n + 1) ^ 2 := by nlinarith
  let s1 := y1.set rOne 1; let s2 := s1.set rZero 0; let s3 := s2.set rN n
  let s4 := s3.set rTmp 2; let s5 := s4.set rM m; let s6 := s5.set rBase inp.length
  let s7 := s6.set rBase basePos; let s8 := s7.set rLen (n + 1)
  let s9 := s8.set rLen ((n + 1) ^ 2); let s10 := s9.set rCurCode baseNeg
  let s11 := s10.set rCurScr endDirty; let s12 := s11.set rOddStart (2 * endDirty)
  let s13 := s12.set rOddStart oddStart; let s14 := s13.set rIdx 0
  have hst {a d : Fin R} {s : Data R} {v : ℕ} (h : a ≠ d) : (s.set d v).regs a = s.regs a := by
    simp [Data.set, Function.update_of_ne h]
  have hss {d : Fin R} {s : Data R} {v : ℕ} : (s.set d v).regs d = v := by simp [Data.set]
  have hs1_1 : s1.regs rOne = 1 := hss
  have hs2_1 : s2.regs rOne = 1 := (hst finR_ne).trans hs1_1
  have hs2_0 : s2.regs rZero = 0 := hss
  have hs3_n : s3.regs rN = n := hss
  have hs5_0 : s5.regs rZero = 0 :=
    (hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans hs2_0))
  have hs6_1 : s6.regs rOne = 1 :=
    (hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans hs2_1)))
  have hs7_n : s7.regs rN = n :=
    (hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans hs3_n)))
  have hs7_1 : s7.regs rOne = 1 := (hst finR_ne).trans hs6_1
  have hs9_b : s9.regs rBase = basePos := (hst finR_ne).trans ((hst finR_ne).trans hss)
  have hs10_l : s10.regs rLen = (n + 1) ^ 2 := (hst finR_ne).trans hss
  have hs12_1 : s12.regs rOne = 1 := (hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans
    ((hst finR_ne).trans ((hst finR_ne).trans hs7_1))))
  have c1 : ExecWithin (B := .standard) w (.op (.const rOne 1)) y1 s1 1 :=
    ExecWithin.const (hfit_os.of_le (by omega))
  have c2 : ExecWithin (B := .standard) w (.op (.const rZero 0)) s1 s2 1 :=
    ExecWithin.const (fits_zero w)
  have c3 : ExecWithin (B := .standard) w (.op (.load rN rOne)) s2 s3 1 :=
    exec_load_q rN rOne s2 n (by rw [hs2_1]; exact hy1_m1)
  have c4 : ExecWithin (B := .standard) w (.op (.const rTmp 2)) s3 s4 1 :=
    ExecWithin.const (hfit_os.of_le (by omega))
  have c5 : ExecWithin (B := .standard) w (.op (.load rM rTmp)) s4 s5 1 :=
    exec_load_q rM rTmp s4 m (by simp only [s4, Data.set_regs, Function.update_self]; exact hy1_m2)
  have c6 : ExecWithin (B := .standard) w (.op (.load rBase rZero)) s5 s6 1 :=
    exec_load_q rBase rZero s5 inp.length (by rw [hs5_0]; exact hy1_m0)
  have c7 : ExecWithin w (.op (.bin .add rBase rBase rOne)) s6 s7 1 := exec_bin_q .add rBase rBase
    rOne s6 basePos (by rw [BinOp.eval, hs6_1]; simp [s6, basePos, inp])
    (hfit_os.of_le (by dsimp only [oddStart, endDirty, basePos]; omega))
  have c8 : ExecWithin w (.op (.bin .add rLen rN rOne)) s7 s8 1 := exec_bin_q .add rLen rN rOne s7
    (n + 1) (by rw [BinOp.eval, hs7_n, hs7_1])
    (hfit_os.of_le (by dsimp only [oddStart, endDirty, basePos, n] at hn1_le ⊢; omega))
  have c9 : ExecWithin w (.op (.bin .mul rLen rLen rLen)) s8 s9 1 := exec_bin_q .mul rLen rLen rLen
    s8 ((n + 1) ^ 2) (by simp [s8, BinOp.eval, sq])
    (hfit_os.of_le (by dsimp only [oddStart, endDirty, basePos, n]; omega))
  have c10 : ExecWithin w (.op (.bin .add rCurCode rBase rLen)) s9 s10 1 := exec_bin_q .add rCurCode
    rBase rLen s9 baseNeg (by rw [BinOp.eval, hs9_b]; simp [s9, baseNeg, n])
    (hfit_os.of_le (by dsimp only [oddStart, endDirty, baseNeg, basePos, n]; omega))
  have c11 : ExecWithin w (.op (.bin .add rCurScr rCurCode rLen)) s10 s11 1 := exec_bin_q .add
    rCurScr rCurCode rLen s10 endDirty
    (by rw [BinOp.eval, hs10_l]; simp [s10, endDirty, baseNeg, basePos, n]; omega)
    (hfit_os.of_le (by dsimp only [oddStart, endDirty, basePos]; omega))
  have c12 : ExecWithin w (.op (.bin .add rOddStart rCurScr rCurScr)) s11 s12 1 := exec_bin_q .add
    rOddStart rCurScr rCurScr s11 (2 * endDirty) (by simp [s11, BinOp.eval]; omega)
    (hfit_os.of_le (by dsimp only [oddStart, endDirty, basePos]; omega))
  have c13 : ExecWithin w (.op (.bin .add rOddStart rOddStart rOne)) s12 s13 1 := exec_bin_q .add
    rOddStart rOddStart rOne s12 oddStart (by rw [BinOp.eval, hs12_1]; simp [s12, oddStart]) hfit_os
  have c14 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) s13 s14 1 :=
    ExecWithin.const (fits_zero w)
  have h14_7 : ∀ r : Fin R, r ≠ rIdx → r ≠ rOddStart → r ≠ rCurScr → r ≠ rCurCode → r ≠ rLen →
      s14.regs r = s7.regs r := fun r h1 h2 h3 h4 h5 ↦
    (hst h1).trans ((hst h2).trans ((hst h2).trans ((hst h3).trans ((hst h4).trans
      ((hst h5).trans (hst h5))))))
  refine ⟨s14, fun htail ↦ (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq
    (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14.seq htail)))))))))))))).mono (by omega),
    rfl, (h14_7 rN finR_ne finR_ne finR_ne finR_ne finR_ne).trans hs7_n,
    (h14_7 rM finR_ne finR_ne finR_ne finR_ne finR_ne).trans
      ((hst finR_ne).trans ((hst finR_ne).trans hss)),
    (hst finR_ne).trans hss,
    (h14_7 rOne finR_ne finR_ne finR_ne finR_ne finR_ne).trans hs7_1,
    (h14_7 rZero finR_ne finR_ne finR_ne finR_ne finR_ne).trans
      ((hst finR_ne).trans ((hst finR_ne).trans hs5_0)),
    hss, (h14_7 rBase finR_ne finR_ne finR_ne finR_ne finR_ne).trans hss,
    (hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans hs10_l))),
    (hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans hss))),
    (hst finR_ne).trans ((hst finR_ne).trans ((hst finR_ne).trans hss))⟩

private lemma quadInit_hfit_sh {F : ConstraintFamily} {k : ℕ} (hk : 3 ≤ k) (Φ : CSPInstance F)
    {oddStart : ℕ} (hodd : oddStart ≤ (2 * familyMaxArity F + 10) * (Φ.scale + 3) ^ 2) :
    let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
    let R_max := familyMaxArity F; let m := Φ.constraints.length
    oddStart + 4 * (Φ.n + 1) ^ 2 + bruteNegCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) +
      quadTotalShift F k m + ((a1 + a1 * a1) + (a2 + a2 * a2) + (a3 + a3 * a3)) * 16 +
      (quadCrossShift F a1 a2 + quadCrossShift F a2 a3 + quadCrossShift F a1 a3) + 10 ≤
    (4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k * (Φ.scale + 3) ^ k := by
  intro a1 a2 a3 R_max m
  obtain ⟨_, _, _, hasum⟩ := quadA_pos_and_sum hk
  have hsc_ge : Φ.n + m + F.length + R_max + 3 ≤ Φ.scale := le_rfl
  have hk2_pos : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h4R_pos : 1 ≤ 4 ^ R_max := Nat.one_le_pow _ _ (by decide)
  have hpow1_le_2 : Φ.scale + 3 ≤ (Φ.scale + 3) ^ 2 := by nlinarith
  have hsc2_pos : 1 ≤ (Φ.scale + 3) ^ 2 := by nlinarith
  have hpow2_le_k : (Φ.scale + 3) ^ 2 ≤ (Φ.scale + 3) ^ k :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hcSz_le : (Φ.n + 1) ^ 2 ≤ (Φ.scale + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hCnode_le := quadInit_Cnode_le hasum
  have hCcross_le := quadInit_Ccross_le F hasum
  have hnegEmpty_le : bruteNegCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) ≤ 4 ^ R_max * m :=
    (brutePosNegCell_le 2 Φ.constraints _).2
  have hCshift_eq : ((a1 + a1 * a1) + (a2 + a2 * a2) + (a3 + a3 * a3)) * 16 * m +
      (quadCrossShift F a1 a2 + quadCrossShift F a2 a3 + quadCrossShift F a1 a3) =
      quadTotalShift F k m := by
    rw [quadTotalShift_eq, quadNodeShift_eq, quadNodeShift_eq, quadNodeShift_eq]; ring
  have htotShift_le : quadTotalShift F k m ≤ (32 * m + 32 * F.length) * (k + 1) ^ 2 := by
    rw [← hCshift_eq]
    have hcm := Nat.mul_le_mul_right m hCnode_le
    calc _ ≤ 32 * (k + 1) ^ 2 * m + 32 * F.length * (k + 1) ^ 2 := Nat.add_le_add hcm hCcross_le
      _ = (32 * m + 32 * F.length) * (k + 1) ^ 2 := by ring
  have h4m : 4 ^ R_max * m ≤ 4 ^ R_max * (Φ.scale + 3) ^ 2 :=
    Nat.mul_le_mul_left _ ((by omega : m ≤ Φ.scale + 3).trans hpow1_le_2)
  have hmF : m + F.length ≤ (F.length + 1) * (Φ.scale + 3) ^ 2 := by
    have hF : F.length ≤ F.length * (Φ.scale + 3) ^ 2 := Nat.le_mul_of_pos_right _ hsc2_pos
    have hm : m ≤ (Φ.scale + 3) ^ 2 := (by omega : m ≤ Φ.scale + 3).trans hpow1_le_2
    calc m + F.length ≤ (Φ.scale + 3) ^ 2 + F.length * (Φ.scale + 3) ^ 2 := Nat.add_le_add hm hF
      _ = (F.length + 1) * (Φ.scale + 3) ^ 2 := by ring
  have h32 : quadTotalShift F k m ≤ 32 * (F.length + 1) * (k + 1) ^ 2 * (Φ.scale + 3) ^ 2 := by
    refine htotShift_le.trans ?_
    calc (32 * m + 32 * F.length) * (k + 1) ^ 2
        = 32 * (m + F.length) * (k + 1) ^ 2 := by ring
      _ ≤ 32 * ((F.length + 1) * (Φ.scale + 3) ^ 2) * (k + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmF)
      _ = 32 * (F.length + 1) * (k + 1) ^ 2 * (Φ.scale + 3) ^ 2 := by ring
  have hpart1 : oddStart + 4 * (Φ.n + 1) ^ 2 +
      bruteNegCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) + 10 ≤
      (4 ^ R_max + 2 * R_max + 24) * (k + 1) ^ 2 * (Φ.scale + 3) ^ 2 := by
    change oddStart ≤ (2 * R_max + 10) * (Φ.scale + 3) ^ 2 at hodd
    have h10 : 10 ≤ 10 * (Φ.scale + 3) ^ 2 := Nat.le_mul_of_pos_right _ hsc2_pos
    have h0 : oddStart + 4 * (Φ.n + 1) ^ 2 +
        bruteNegCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) + 10 ≤
        (4 ^ R_max + 2 * R_max + 24) * (Φ.scale + 3) ^ 2 :=
      (by omega : _ ≤ (2 * R_max + 10) * (Φ.scale + 3) ^ 2 + 4 * (Φ.scale + 3) ^ 2 +
        4 ^ R_max * (Φ.scale + 3) ^ 2 + 10 * (Φ.scale + 3) ^ 2).trans_eq (by ring)
    exact h0.trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk2_pos))
  have hpart2 : ((a1 + a1 * a1) + (a2 + a2 * a2) + (a3 + a3 * a3)) * 16 +
      (quadCrossShift F a1 a2 + quadCrossShift F a2 a3 + quadCrossShift F a1 a3) ≤
      (32 * F.length + 32) * (k + 1) ^ 2 * (Φ.scale + 3) ^ 2 :=
    ((Nat.add_le_add hCnode_le hCcross_le).trans_eq (by ring)).trans
      (Nat.le_mul_of_pos_right _ hsc2_pos)
  have hsum : oddStart + 4 * (Φ.n + 1) ^ 2 + bruteNegCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) +
      quadTotalShift F k m + ((a1 + a1 * a1) + (a2 + a2 * a2) + (a3 + a3 * a3)) * 16 +
      (quadCrossShift F a1 a2 + quadCrossShift F a2 a3 + quadCrossShift F a1 a3) + 10 ≤
      (4 ^ R_max + 2 * R_max + 64 * F.length + 100) * (k + 1) ^ 2 * (Φ.scale + 3) ^ 2 := by
    calc _ ≤ (4 ^ R_max + 2 * R_max + 24) * (k + 1) ^ 2 * (Φ.scale + 3) ^ 2 +
            32 * (F.length + 1) * (k + 1) ^ 2 * (Φ.scale + 3) ^ 2 +
            (32 * F.length + 32) * (k + 1) ^ 2 * (Φ.scale + 3) ^ 2 := by omega
      _ = (4 ^ R_max + 2 * R_max + 64 * F.length + 88) * (k + 1) ^ 2 * (Φ.scale + 3) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine hsum.trans ((Nat.mul_le_mul_right _ ?_).trans (Nat.mul_le_mul_left _ hpow2_le_k))
  calc (4 ^ R_max + 2 * R_max + 64 * F.length + 100) * (k + 1) ^ 2
      = (4 ^ R_max + 2 * R_max + 64 * F.length + 100) * (k + 1) ^ 2 * 1 := by ring
    _ ≤ ((4 ^ R_max + R_max + F.length + 200) * 64) * (k + 1) ^ 2 * 2 ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h2k_pos

/-- Execution certificate for `quadInitPhaseACode` (`3 ≤ k ≤ Φ.n`). -/
theorem exec_quadInitPhaseA {F : ConstraintFamily} {k w : ℕ} (hk : 3 ≤ k)
    (Φ : CSPInstance F) (hkn : k ≤ Φ.n) (xStart : Data (quadBankSize F k))
    (hx_mem : xStart.mem = (Data.init (encodeCSPInstance Φ) : Data (quadBankSize F k)).mem)
    (hfit : Fits w ((4 ^ familyMaxArity F + familyMaxArity F + F.length + 200) * 64 *
      (k + 1) ^ 2 * 2 ^ k * (Φ.scale + 3) ^ k)) :
    let W := max (familyMaxArity F) 2; let R := quadBankSize F k
    let inp := encodeCSPInstance Φ; let endDirty := inp.length + 1 + 2 * (Φ.n + 1) ^ 2
    let oddStart := 2 * endDirty + 1; let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 24
    let C_p1 := 2 ^ familyMaxArity F * T_sub + 12 * F.length + 30
    ∃ (D P : ℕ) (y : Data R),
      2 ≤ D ∧ P = 2 ^ D ∧ Φ.n ≤ P ∧ 2 ^ (D - 1) < Φ.n ∧
      ExecWithin w (quadInitPhaseACode F k hk) xStart y
        (C_p1 * (Φ.constraints.length + 1) + 18 * (Φ.n + 1) ^ 2 + 4 * endDirty + 12 * Φ.n +
          2 * k + 90) ∧
      (∀ addr < (Φ.n + 1) ^ 2, y.mem (oddStart + 2 * addr) = brutePosCell 2 Φ.constraints addr) ∧
      (∀ addr < (Φ.n + 1) ^ 2,
        y.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr) ∧
      (∀ a, y.mem (2 * a) = 0) ∧
      (∀ s, 2 * (Φ.n + 1) ^ 2 ≤ s → y.mem (oddStart + 2 * s) = 0) ∧
      y.regs (qR 4) = Φ.n ∧ y.regs (qR 5) = Φ.constraints.length ∧ y.regs (qR 6) = oddStart ∧
      y.regs (qR 7) = brutePosCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) ∧
      y.regs (qR 8) = bruteNegCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) +
        quadTotalShift F k Φ.constraints.length ∧
      y.regs (qR 9) = D ∧ y.regs (qR 11) = P ∧ y.regs (qR 12) = P / 2 ∧
      y.regs (qR 20) = P ^ quadA1 k ∧ y.regs (qR 21) = P ^ quadA2 k ∧
      y.regs (qR 22) = P ^ quadA3 k ∧
      y.regs (qR 23) =
        P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k ∧
      y.regs (qR 24) = 1 ∧ y.regs (qR 25) = 0 := by
  intro W R inp endDirty oddStart T_sub C_p1
  let n := Φ.n; let m := Φ.constraints.length; let R_max := familyMaxArity F
  let B_top := (4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k * (Φ.scale + 3) ^ k
  have hb : ∀ v ≤ B_top, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hsc_ge : n + m + F.length + R_max + 3 ≤ Φ.scale := le_rfl
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk2_pos : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
  have hpow2_le_k : (Φ.scale + 3) ^ 2 ≤ (Φ.scale + 3) ^ k :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow1_le_2 : Φ.scale + 3 ≤ (Φ.scale + 3) ^ 2 := by nlinarith
  have hlen_le : inp.length ≤ 2 + (R_max + 1) * m := length_encodeCSPInstance_le Φ
  have hbasePos_le : inp.length + 1 ≤ (R_max + 2) * (Φ.scale + 3) ^ 2 :=
    (by nlinarith : inp.length + 1 ≤ (R_max + 2) * (Φ.scale + 3)).trans
      (Nat.mul_le_mul_left _ hpow1_le_2)
  have hcSz_le : (n + 1) ^ 2 ≤ (Φ.scale + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hendDirty_le : endDirty ≤ (R_max + 4) * (Φ.scale + 3) ^ 2 := by
    dsimp only [endDirty]; nlinarith
  have hoddStart_le : oddStart ≤ (2 * R_max + 10) * (Φ.scale + 3) ^ 2 := by
    dsimp only [oddStart]; nlinarith
  have hcast : 20 + W ≤ R := by dsimp [R, W]; rw [quadBankSize_eq_add]; omega
  let rN : Fin R := qR 4; let rM : Fin R := qR 5; let rOddStart : Fin R := qR 6
  let rPosEmpty : Fin R := qR 7; let rNegShift : Fin R := qR 8
  let rOne : Fin R := qR 24; let rZero : Fin R := qR 25; let rIdx : Fin R := qR 26
  let rCurScr : Fin R := qR 30
  let basePos := inp.length + 1; let baseNeg := basePos + (n + 1) ^ 2
  have h4R_pos : 1 ≤ 4 ^ R_max := Nat.one_le_pow _ _ (by decide)
  have hcoeff_le : ∀ A ≤ (4 ^ R_max + R_max + F.length + 200) * 64,
      A * (Φ.scale + 3) ^ 2 ≤ B_top := fun A hA ↦
    (Nat.mul_le_mul_right _ (by
      calc A ≤ (4 ^ R_max + R_max + F.length + 200) * 64 := hA
        _ = (4 ^ R_max + R_max + F.length + 200) * 64 * 1 * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hk2_pos) h2k_pos)).trans
      (Nat.mul_le_mul_left _ hpow2_le_k)
  -- Steps 1–4: Pass 1, scalar setup, odd-slot copy, and empty/shift reads.
  obtain ⟨y1_0, ey1_0, hy1_in, hy1_pos, hy1_neg, hy1_hi⟩ :=
    exec_quadPass1Code (w := w) Φ (xStart.comap (Fin.castLE hcast)) hx_mem
      (hb _ (hcoeff_le _ (by dsimp only [R_max]; omega)))
  let y1 := y1_0.extend (Fin.castLE hcast) xStart
  have ey1 : ExecWithin w ((quadPass1Code F).rename (Fin.castLE hcast)) xStart y1
      (C_p1 * (m + 1) + 25) := ey1_0.rename (Fin.castLE_injective hcast)
  have hy1_m0 : y1.mem 0 = inp.length := (hy1_in 0 (by omega)).trans (Data.init_mem_zero inp)
  have hy1_m1 : y1.mem 1 = n :=
    (hy1_in 1 (by rw [encodeCSPInstance_eq]; simp)).trans (init_mem_encodeCSPInstance_one Φ)
  have hy1_m2 : y1.mem 2 = m :=
    (hy1_in 2 (by rw [encodeCSPInstance_eq]; simp)).trans (init_mem_encodeCSPInstance_two Φ)
  obtain ⟨y2, ey2, hy2_m, hy2_n, hy2_m', hy2_os, hy2_1, hy2_0, hy2_idx, hy2_bp, hy2_len, hy2_bn,
      hy2_ed⟩ :=
    exec_quadInitPhaseA_setup Φ y1 hy1_m0 hy1_m1 hy1_m2
      (hb _ (hoddStart_le.trans (hcoeff_le (2 * R_max + 10) (by omega))))
  have hfit_odd : Fits w (oddStart + 2 * (2 * (n + 1) ^ 2)) :=
    hb _ ((by nlinarith : oddStart + 2 * (2 * (n + 1) ^ 2) ≤
      (2 * R_max + 14) * (Φ.scale + 3) ^ 2).trans (hcoeff_le (2 * R_max + 14) (by omega)))
  obtain ⟨y3, ey3, hy3_n, hy3_m, hy3_os, hy3_1, hy3_0, hy3_len, hy3_ed, hy3_pos, hy3_neg,
      hy3_out⟩ :=
    exec_quadInitPhaseA_copy n m ((n + 1) ^ 2) basePos baseNeg endDirty oddStart
      (brutePosCell 2 Φ.constraints) (bruteNegCell 2 Φ.constraints)
      (by dsimp only [oddStart, endDirty, basePos, n]; omega)
      (by dsimp only [oddStart, endDirty, baseNeg, basePos, n]; omega)
      y1 y2 hy1_pos hy1_neg hy2_m hy2_n hy2_m' hy2_os hy2_1 hy2_0 hy2_idx hy2_bp hy2_len hy2_bn
      hy2_ed hfit_odd
  obtain ⟨y4, ey4, hy4_m, hy4_n, hy4_m', hy4_os, hy4_pe, hy4_ns, hy4_1, hy4_0, hy4_ed⟩ :=
    exec_quadInitPhaseA_shifts Φ y3 hy3_n hy3_m hy3_os hy3_1 hy3_0 hy3_len hy3_ed hy3_pos hy3_neg
      (hb _ (quadInit_hfit_sh hk Φ hoddStart_le))
  -- Step 5: Zero `[0, endDirty)` via `zeroFill`.
  let z0 := y4.set rIdx 0
  have ez0 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) y4 z0 1 :=
    ExecWithin.const (fits_zero w)
  have hz0_idx : z0.regs rIdx = 0 := by simp [z0]
  have hz0_ed : z0.regs rCurScr = endDirty := by
    simp [z0, rCurScr, rIdx, Fin.ext_iff, hy4_ed]
  have ezf := (zeroFill_exec (w := w) (cur := rIdx) (stop := rCurScr) (zero := rZero) (one := rOne)
    (x := z0) finR_ne finR_ne finR_ne (by simp [z0, rZero, rIdx, Fin.ext_iff, hy4_0])
    (by simp [z0, rOne, rIdx, Fin.ext_iff, hy4_1]) (by rw [hz0_idx, hz0_ed]; exact Nat.zero_le _)
    (hb _ (by rw [hz0_ed]; exact hendDirty_le.trans (hcoeff_le (R_max + 4) (by omega))))).within
  let y5 : Data R :=
    ⟨Function.update z0.regs rIdx (z0.regs rCurScr),
     clear z0.mem (z0.regs rIdx) (z0.regs rCurScr - z0.regs rIdx)⟩
  change ExecWithin w (zeroFill rIdx rCurScr rZero rOne) z0 y5 _ at ezf
  have hy5_keep : ∀ reg : Fin R, reg ≠ rIdx → y5.regs reg = y4.regs reg := fun reg h26 ↦ by
    simp [y5, z0, Function.update_of_ne h26]
  have hy5_pos : ∀ addr < (n + 1) ^ 2,
      y5.mem (oddStart + 2 * addr) = brutePosCell 2 Φ.constraints addr := fun addr ha ↦ by
    simp only [y5, hz0_idx, hz0_ed, Nat.sub_zero, Nat.zero_add, clear, Nat.zero_le, true_and]
    rw [ite_eq_right (by dsimp only [oddStart]; omega)]
    exact (congrFun hy4_m _).trans (hy3_pos addr ha)
  have hy5_neg : ∀ addr < (n + 1) ^ 2,
      y5.mem (oddStart + 2 * ((n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr :=
    fun addr ha ↦ by
      simp only [y5, hz0_idx, hz0_ed, Nat.sub_zero, Nat.zero_add, clear, Nat.zero_le, true_and]
      rw [ite_eq_right (by dsimp only [oddStart]; omega)]
      exact (congrFun hy4_m _).trans (hy3_neg addr ha)
  have hy5_even : ∀ a, y5.mem (2 * a) = 0 := fun a ↦ by
    simp only [y5, hz0_idx, hz0_ed, Nat.sub_zero, Nat.zero_add, clear, Nat.zero_le, true_and]
    by_cases hlt : 2 * a < endDirty
    · simp [hlt]
    · rw [ite_eq_right hlt]
      refine (congrFun hy4_m _).trans ((hy3_out (2 * a) fun i _ ↦ ⟨by omega, by omega⟩).trans ?_)
      exact hy1_hi (2 * a) (by dsimp only [endDirty, inp] at hlt; omega)
  have hy5_odd_hi : ∀ s, 2 * (n + 1) ^ 2 ≤ s → y5.mem (oddStart + 2 * s) = 0 := fun s hs ↦ by
    simp only [y5, hz0_idx, hz0_ed, Nat.sub_zero, Nat.zero_add, clear, Nat.zero_le, true_and]
    rw [ite_eq_right (by dsimp only [oddStart]; omega)]
    refine (congrFun hy4_m _).trans ((hy3_out (oddStart + 2 * s) fun i hi ↦
      ⟨by omega, by omega⟩).trans ?_)
    exact hy1_hi _ (by dsimp only [oddStart, endDirty, inp]; omega)
  -- Steps 6–7: Delegate doubling loop + `sNext/N1/N2/N3/DCap` to `exec_quadInitPhaseA_pow`.
  have hfit_pk3 : Fits w (3 * 2 ^ k * (Φ.scale + 3) ^ k) :=
    hb _ (by
      have h3le : 3 ≤ (4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 :=
        (by decide : 3 ≤ 200 * 64 * 1).trans
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hk2_pos)
      dsimp only [B_top]
      calc 3 * 2 ^ k * (Φ.scale + 3) ^ k = 3 * (2 ^ k * (Φ.scale + 3) ^ k) := by ring
        _ ≤ ((4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2) *
              (2 ^ k * (Φ.scale + 3) ^ k) := Nat.mul_le_mul_right _ h3le
        _ = _ := by ring)
  obtain ⟨D, P, y, hD_ge2, hP_eq, hP_ge_n, hD_prev', ePow, hy_mem_y5, hy_keep,
      hy_d, hy_p, hy_sn, hy_n1, hy_n2, hy_n3, hy_dc⟩ :=
    exec_quadInitPhaseA_pow hk Φ hkn y5
      ((hy5_keep rN finR_ne).trans hy4_n) ((hy5_keep rOne finR_ne).trans hy4_1)
      (hb _ (hcoeff_le 2 (by omega))) hfit_pk3
  have eAll := ey1.seq (ey2 (ey3.seq (ey4 (ez0.seq (ezf.seq ePow)))))
  refine ⟨D, P, y, hD_ge2, hP_eq, hP_ge_n, hD_prev',
    eAll.mono (by rw [hz0_idx, hz0_ed, Nat.sub_zero]; dsimp only [m, n]; omega),
    fun addr ha ↦ (congrFun hy_mem_y5 _).trans (hy5_pos addr ha),
    fun addr ha ↦ (congrFun hy_mem_y5 _).trans (hy5_neg addr ha),
    fun a ↦ (congrFun hy_mem_y5 _).trans (hy5_even a),
    fun s hs ↦ (congrFun hy_mem_y5 _).trans (hy5_odd_hi s hs),
    (hy_keep rN qd).trans ((hy5_keep rN finR_ne).trans hy4_n),
    (hy_keep rM qd).trans ((hy5_keep rM finR_ne).trans hy4_m'),
    (hy_keep rOddStart qd).trans ((hy5_keep rOddStart finR_ne).trans hy4_os),
    (hy_keep rPosEmpty qd).trans ((hy5_keep rPosEmpty finR_ne).trans hy4_pe),
    (hy_keep rNegShift qd).trans ((hy5_keep rNegShift finR_ne).trans hy4_ns),
    hy_d, hy_p, hy_sn, hy_n1, hy_n2, hy_n3, hy_dc,
    (hy_keep rOne qd).trans ((hy5_keep rOne finR_ne).trans hy4_1),
    (hy_keep rZero qd).trans ((hy5_keep rZero finR_ne).trans hy4_0)⟩
end Papers.arxiv_2505_17314
end
