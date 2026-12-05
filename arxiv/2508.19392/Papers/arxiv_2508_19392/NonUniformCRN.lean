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

public import Papers.arxiv_2508_19392.NonUniformBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closure of Non-Uniform `FAC⁰` under `CRN` and Relativized `𝔸ℂ𝔻𝕃`

Proves that `NonUniformFAC0` is closed under concatenation recursion on notation
(`crn_mem_NonUniformFAC0`) and hence that `ACDLRel O ⊆ NonUniformFAC0` for every oracle class
`O ⊆ NonUniformFAC0` (`acdlRel_subset_NonUniformFAC0`).
-/


namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean


structure NonUnifCRN (p : ℕ) where
  dg : ℕ
  Kg : ℕ
  outG : ℕ → ℕ
  Cg : ∀ n, Circuit Unbounded.signature (p * n) (outG n)
  hdg : ∀ n, (Cg n).depth ≤ dg
  hsg : ∀ n, p * n + (Cg n).size + 3 ≤ (n + 2) ^ Kg
  hog : ∀ n, outG n ≤ (n + 2) ^ Kg
  d0 : ℕ
  K0 : ℕ
  out0 : ℕ → ℕ
  C0 : ∀ n, Circuit Unbounded.signature ((p + 1) * n) (out0 n)
  hd0 : ∀ n, (C0 n).depth ≤ d0
  hs0 : ∀ n, (p + 1) * n + (C0 n).size + 3 ≤ (n + 2) ^ K0
  ho0 : ∀ n, out0 n ≤ (n + 2) ^ K0
  d1 : ℕ
  K1 : ℕ
  out1 : ℕ → ℕ
  C1 : ∀ n, Circuit Unbounded.signature ((p + 1) * n) (out1 n)
  hd1 : ∀ n, (C1 n).depth ≤ d1
  hs1 : ∀ n, (p + 1) * n + (C1 n).size + 3 ≤ (n + 2) ^ K1
  ho1 : ∀ n, out1 n ≤ (n + 2) ^ K1

namespace NonUnifCRN

variable {p : ℕ} (D : NonUnifCRN p)

def outLen (n : ℕ) : ℕ := n + D.outG n
def b2 (_D : NonUnifCRN p) (n : ℕ) : ℕ := 1 + n
def b3 (_D : NonUnifCRN p) (n : ℕ) : ℕ := 2 + 2 * n
def b4 (n : ℕ) : ℕ := D.b3 n + (D.Cg n).size
def b5 (n : ℕ) : ℕ := D.b4 n + n * (D.C0 n).size
def b6 (n : ℕ) : ℕ := D.b5 n + n * (D.C1 n).size
def b7 (n : ℕ) : ℕ := D.b6 n + 3 * n
def b8 (n : ℕ) : ℕ := D.b7 n + D.outLen n * (n + 1)
def S (n : ℕ) : ℕ := D.b8 n + D.outLen n
def D0 : ℕ := max 2 (max D.dg (max (1 + D.d0) (1 + D.d1)))
def K' : ℕ := D.Kg + D.K0 + D.K1 + p + 12

def shiftIn (_D : NonUnifCRN p) (n k : ℕ) (idx : Fin ((p + 1) * n)) : Wire ((p + 1) * n) 1 :=
  if idx.val < n then
    if hk : idx.val + k + 1 < n then
      .input ⟨idx.val + k + 1, by
        have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩
    else .gate ⟨0, Nat.zero_lt_one⟩
  else .input idx

def outGW (n r : ℕ) (hr : r < D.outG n) : Wire ((p + 1) * n) (D.b4 n) :=
  match (D.Cg n).outputs ⟨r, hr⟩ with
  | .input i => .input ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩
  | .gate m => .gate ⟨D.b3 n + m.val, by dsimp [b4]; omega⟩

def out0W (n k : ℕ) (hk : k < n) : Wire ((p + 1) * n) (D.b5 n) :=
  if ho : 0 < D.out0 n then
    match (D.C0 n).outputs ⟨0, ho⟩ with
    | .input idx => wireCastLE (by dsimp [b5, b4, b3]; omega)
        (D.shiftIn n k idx)
    | .gate m => .gate ⟨D.b4 n + k * (D.C0 n).size + m.val, by
        have hmul : (k + 1) * (D.C0 n).size ≤ n * (D.C0 n).size := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul; dsimp [b5]; omega⟩
  else .gate ⟨0, by dsimp [b5, b4, b3]; omega⟩

def out1W (n k : ℕ) (hk : k < n) : Wire ((p + 1) * n) (D.b6 n) :=
  if ho : 0 < D.out1 n then
    match (D.C1 n).outputs ⟨0, ho⟩ with
    | .input idx => wireCastLE
        (by dsimp [b6, b5, b4, b3]; omega)
        (D.shiftIn n k idx)
    | .gate m => .gate ⟨D.b5 n + k * (D.C1 n).size + m.val, by
        have hmul : (k + 1) * (D.C1 n).size ≤ n * (D.C1 n).size := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul; dsimp [b6]; omega⟩
  else .gate ⟨0, by dsimp [b6, b5, b4, b3]; omega⟩

def linesF (n : ℕ) (g : Fin (D.S n)) : Line Unbounded.signature ((p + 1) * n) g.val :=
  if hg0 : g.val = 0 then ⟨.or 0, Fin.elim0⟩
  else if hg1 : g.val < D.b2 n then
    ⟨.not, fun _ => .input ⟨g.val - 1, by
      have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p)
      dsimp [b2] at hg1; omega⟩⟩
  else if hg2 : g.val < D.b3 n then
    let L := g.val - D.b2 n
    if hL0 : L = 0 then ⟨.and n, fun i => .gate ⟨1 + i.val, by
      have hi : i.val < n := i.isLt; dsimp [b2] at hg1 L hL0; omega⟩⟩
    else
      let k := L - 1
      ⟨.and (n - k), fun i =>
        if i.val = 0 then .input ⟨k, by
          have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p)
          dsimp [k, L, b2, b3] at hg1 hg2 hL0 ⊢; omega⟩
        else .gate ⟨1 + (k + i.val), by
          have hi : i.val < n - k := i.isLt
          dsimp [k, L, b2, b3] at hg1 hg2 hL0 hi ⊢; omega⟩⟩
  else if hg3 : g.val < D.b4 n then
    let r : Fin (D.Cg n).size := ⟨g.val - D.b3 n, by dsimp [b4] at hg3; omega⟩
    let line := (D.Cg n).program.lines r
    ⟨line.op, fun a =>
      match hw : line.wires a with
      | .input i => .input ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩
      | .gate m => .gate ⟨D.b3 n + m.val, by
          have hlt := program_lines_wire_lt (D.Cg n).program r a m hw
          dsimp [r] at hlt; omega⟩⟩
  else if hg4 : g.val < D.b5 n then
    let s0 := (D.C0 n).size
    have hs0pos : 0 < s0 := by
      by_contra h0; push Not at h0
      have : s0 = 0 := Nat.le_zero.mp h0
      dsimp [b5, s0] at hg4 this; rw [this, mul_zero, add_zero] at hg4; omega
    let k := (g.val - D.b4 n) / s0
    let r : Fin (D.C0 n).size := ⟨(g.val - D.b4 n) % s0, Nat.mod_lt _ hs0pos⟩
    let line := (D.C0 n).program.lines r
    ⟨line.op, fun a =>
      match hw : line.wires a with
      | .input idx => wireCastLE (by dsimp [b4, b3] at hg3 ⊢; omega) (D.shiftIn n k idx)
      | .gate m => .gate ⟨D.b4 n + k * s0 + m.val, by
          have hlt := program_lines_wire_lt (D.C0 n).program r a m hw
          have hdm : g.val - D.b4 n = k * s0 + r.val := by
            have := Nat.div_add_mod (g.val - D.b4 n) s0
            dsimp [k, r]; rw [mul_comm]; omega
          omega⟩⟩
  else if hg5 : g.val < D.b6 n then
    let s1 := (D.C1 n).size
    have hs1pos : 0 < s1 := by
      by_contra h0; push Not at h0
      have : s1 = 0 := Nat.le_zero.mp h0
      dsimp [b6, s1] at hg5 this; rw [this, mul_zero, add_zero] at hg5; omega
    let k := (g.val - D.b5 n) / s1
    let r : Fin (D.C1 n).size := ⟨(g.val - D.b5 n) % s1, Nat.mod_lt _ hs1pos⟩
    let line := (D.C1 n).program.lines r
    ⟨line.op, fun a =>
      match hw : line.wires a with
      | .input idx => wireCastLE (by dsimp [b5, b4, b3] at hg4 ⊢; omega) (D.shiftIn n k idx)
      | .gate m => .gate ⟨D.b5 n + k * s1 + m.val, by
          have hlt := program_lines_wire_lt (D.C1 n).program r a m hw
          have hdm : g.val - D.b5 n = k * s1 + r.val := by
            have := Nat.div_add_mod (g.val - D.b5 n) s1
            dsimp [k, r]; rw [mul_comm]; omega
          omega⟩⟩
  else if hg6 : g.val < D.b7 n then
    let j := (g.val - D.b6 n) / 3
    let r := (g.val - D.b6 n) % 3
    have hj : j < n := by dsimp [j, b7] at hg6 ⊢; omega
    if hr0 : r = 0 then
      ⟨.and 2, fun i =>
        if i.val = 0 then .input ⟨j, by
          have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩
        else wireCastLE (by omega) (D.out1W n j hj)⟩
    else if hr1 : r = 1 then
      ⟨.and 2, fun i =>
        if i.val = 0 then .gate ⟨1 + j, by dsimp [b6, b5, b4, b3] at hg5 ⊢; omega⟩
        else wireCastLE (by dsimp [b6] at hg5 ⊢; omega) (D.out0W n j hj)⟩
    else
      ⟨.or 2, fun i =>
        if i.val = 0 then .gate ⟨D.b6 n + 3 * j, by dsimp [j, r] at hr0 hr1 ⊢; omega⟩
        else .gate ⟨D.b6 n + 3 * j + 1, by dsimp [j, r] at hr0 hr1 ⊢; omega⟩⟩
  else if hg7 : g.val < D.b8 n then
    let j := (g.val - D.b7 n) / (n + 1)
    let L := (g.val - D.b7 n) % (n + 1)
    ⟨.and 2, fun i =>
      if i.val = 0 then .gate ⟨D.b2 n + L, by
        have hL : L ≤ n := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos n))
        dsimp [b7, b6, b5, b4, b3, b2] at hg6 ⊢; omega⟩
      else if hjl : j < L then
        .gate ⟨D.b6 n + 3 * j + 2, by
          have hL : L ≤ n := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos n))
          dsimp [b7] at hg6 ⊢; omega⟩
      else if hgl : j - L < D.outG n then
        wireCastLE (by dsimp [b7, b6, b5] at hg6 ⊢; omega) (D.outGW n (j - L) hgl)
      else .gate ⟨0, by dsimp [b7, b6, b5, b4, b3] at hg6 ⊢; omega⟩⟩
  else
    let j := g.val - D.b8 n
    ⟨.or (n + 1), fun L =>
      .gate ⟨D.b7 n + j * (n + 1) + L.val, by
        have hj : j < D.outLen n := by have := g.isLt; dsimp [S] at this; dsimp [j]; omega
        have hL : L.val < n + 1 := L.isLt
        have hmul : (j + 1) * (n + 1) ≤ D.outLen n * (n + 1) := Nat.mul_le_mul_right _ hj
        rw [Nat.succ_mul] at hmul; dsimp [b8] at hg7; omega⟩⟩

def outsF (n : ℕ) (j : Fin (D.outLen n)) : Wire ((p + 1) * n) (D.S n) :=
  .gate ⟨D.b8 n + j.val, by dsimp [S]; omega⟩

def C (n : ℕ) : Circuit Unbounded.signature ((p + 1) * n) (D.outLen n) :=
  ⟨mkProgram (D.S n) (D.linesF n), D.outsF n⟩

theorem hG0 : ∀ n inp,
    (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
      (.gate ⟨0, by dsimp [S, b8, b7, b6, b5, b4, b3]; omega⟩) = false ∧
    (mkProgram (D.S n) (D.linesF n)).depths
      ⟨0, by dsimp [S, b8, b7, b6, b5, b4, b3]; omega⟩ ≤ 1 := by
  intro n inp
  constructor
  · change (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp ⟨0, _⟩ = false
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    simp [Line.mapWires, linesF]
  · rw [program_depths_eq, lines_mkProgram]
    simp only [Line.depth, Line.mapWires, linesF, ↓reduceDIte, Unbounded.Op.arity]
    exact Nat.add_le_add_right (foldl_max_le _ 0 0 le_rfl fun c => Fin.elim0 c) 1

theorem hG1 : ∀ n inp (i : ℕ) (hi : i < n),
    (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
      (.gate ⟨1 + i, by dsimp [S, b8, b7, b6, b5, b4, b3]; omega⟩) =
      !inp ⟨i, by have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩ ∧
    (mkProgram (D.S n) (D.linesF n)).depths
      ⟨1 + i, by dsimp [S, b8, b7, b6, b5, b4, b3]; omega⟩ ≤ 1 := by
  intro n inp i hi
  constructor
  · change (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp ⟨1 + i, _⟩ = _
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    dsimp only [Line.mapWires, linesF]
    rw [dite_eq_right (by omega), dite_eq_left (by dsimp [b2]; omega)]
    dsimp only; rw [Unbounded.interpretation_not]
    simp only [Function.comp_apply, wireCastLE_input, Wire.elim,
      Nat.add_sub_cancel_left]
  · rw [program_depths_eq, lines_mkProgram]
    dsimp only [Line.depth, Line.mapWires, linesF]
    rw [dite_eq_right (by omega), dite_eq_left (by dsimp [b2]; omega)]
    dsimp only
    exact Nat.add_le_add_right (foldl_max_le _ 0 0 le_rfl fun _ => le_rfl) 1

theorem hShift_dep : ∀ n k (idx : Fin ((p + 1) * n)),
    (mkProgram (D.S n) (D.linesF n)).wireDepths
      (wireCastLE (by dsimp [S, b8, b7, b6, b5, b4, b3]; omega) (D.shiftIn n k idx)) ≤ 1 := by
  intro n k idx
  dsimp only [shiftIn]
  split_ifs
  · exact Nat.zero_le 1
  · exact (D.hG0 n (fun _ => false)).2
  · exact Nat.zero_le 1

theorem hShift_val : ∀ n k x (y : Fin p → ℕ) (idx : Fin ((p + 1) * n)), ell x ≤ n →
    (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation
      (encodeTupleBits n (Fin.cons x y))
      (wireCastLE (by dsimp [S, b8, b7, b6, b5, b4, b3]; omega) (D.shiftIn n k idx)) =
    encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y) idx := by
  intro n k x y idx hx
  have hn0 : n ≠ 0 := by intro h0; rw [h0, mul_zero] at idx; exact Fin.elim0 idx
  dsimp only [shiftIn]
  by_cases hlt : idx.val < n
  · rw [ite_eq_left hlt]
    by_cases hk : idx.val + k + 1 < n
    · rw [dite_eq_left hk]
      change encodeTupleBits n (Fin.cons x y) ⟨idx.val + k + 1, _⟩ =
        encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y) idx
      have h1 := encodeTupleBits_mul_add (Fin.cons x y) 0 ⟨idx.val + k + 1, hk⟩
      have h2 := encodeTupleBits_mul_add (Fin.cons (x / 2 ^ (k + 1)) y) 0 ⟨idx.val, hlt⟩
      simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at h1 h2
      rw [h1, show idx = ⟨idx.val, idx.isLt⟩ from rfl,
        show idx.val + k + 1 = idx.val + (k + 1) by omega]
      rw [Nat.testBit_div_two_pow] at h2; exact h2.symm
    · rw [dite_eq_right hk]
      have htr := (D.hG0 n (encodeTupleBits n (Fin.cons x y))).1
      have h2 := encodeTupleBits_mul_add (Fin.cons (x / 2 ^ (k + 1)) y) 0 ⟨idx.val, hlt⟩
      simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at h2
      have h0 : (x / 2 ^ (k + 1)).testBit idx.val = false := by
        rw [Nat.testBit_div_two_pow]
        exact Nat.testBit_lt_two_pow ((lt_two_pow_ell x).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h0] at h2; simpa [h2] using htr
  · rw [ite_eq_right hlt]
    change encodeTupleBits n (Fin.cons x y) idx =
      encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y) idx
    rw [encodeTupleBits_eq_dite, encodeTupleBits_eq_dite]
    rw [dite_eq_right hn0, dite_eq_right hn0]
    have hdiv : 1 ≤ idx.val / n :=
      (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn0)).mpr (by omega)
    have hne : (⟨idx.val / n, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn0)).mpr idx.isLt⟩ :
        Fin (p + 1)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this; omega
    rcases Fin.exists_succ_eq.mpr hne with ⟨j, hj⟩
    rw [← hj]; simp

theorem hSubG : ∀ n (inp : BitString ((p + 1) * n)),
    (∀ r : Fin (D.Cg n).size,
      (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
        (.gate ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩) =
      (D.Cg n).program.trace Unbounded.interpretation
        (fun i : Fin (p * n) => inp ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩)
        (.gate r)) ∧
    (∀ r : Fin (D.Cg n).size,
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩ ≤
      0 + (D.Cg n).program.depths r) := by
  intro n inp
  let inMapG : Fin (p * n) → Wire ((p + 1) * n) (D.b3 n) :=
    fun i => .input ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩
  have hm : ∀ r : Fin (D.Cg n).size,
      D.linesF n ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩ =
        ⟨((D.Cg n).program.lines r).op, fun a =>
          match hw : ((D.Cg n).program.lines r).wires a with
          | .input i => wireCastLE (Nat.le_add_right (D.b3 n) r.val) (inMapG i)
          | .gate m => .gate ⟨D.b3 n + m.val,
              Nat.add_lt_add_left (program_lines_wire_lt (D.Cg n).program r a m hw) _⟩⟩ := by
    intro r
    dsimp only [linesF]
    rw [dite_eq_right (by dsimp [b3]; omega), dite_eq_right (by dsimp [b2, b3]; omega),
      dite_eq_right (by omega), dite_eq_left (by dsimp [b4]; omega)]
    have hstep : ∀ (r' : Fin (D.Cg n).size) (hr' : r' = r),
        (⟨((D.Cg n).program.lines r').op, fun a =>
          match hw : ((D.Cg n).program.lines r').wires a with
          | .input i => .input ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩
          | .gate m => .gate ⟨D.b3 n + m.val, by
              have hlt := program_lines_wire_lt (D.Cg n).program r' a m hw
              rw [hr'] at hlt; exact Nat.add_lt_add_left hlt _⟩⟩ :
          Line Unbounded.signature ((p + 1) * n) (D.b3 n + r.val)) =
        ⟨((D.Cg n).program.lines r).op, fun a =>
          match hw : ((D.Cg n).program.lines r).wires a with
          | .input i => wireCastLE (Nat.le_add_right (D.b3 n) r.val) (inMapG i)
          | .gate m => .gate ⟨D.b3 n + m.val,
              Nat.add_lt_add_left (program_lines_wire_lt (D.Cg n).program r a m hw) _⟩⟩ := by
      intro r' hr'; subst hr'; rfl
    exact hstep ⟨D.b3 n + r.val - D.b3 n, by rw [Nat.add_sub_cancel_left]; exact r.isLt⟩
      (Fin.ext (by simp))
  have hop : ∀ r : Fin (D.Cg n).size,
      (D.linesF n ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩).op =
        ((D.Cg n).program.lines r).op := fun r => congrArg Line.op (hm r)
  have hIn : ∀ (r : Fin (D.Cg n).size)
      (a : Fin (D.linesF n ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩).op.arity)
      (i : Fin (p * n)),
      ((D.Cg n).program.lines r).wires (Fin.cast (congrArg Unbounded.Op.arity (hop r)) a) =
        .input i →
      (D.linesF n ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩).wires a =
        wireCastLE (Nat.le_add_right (D.b3 n) r.val) (inMapG i) := fun r a i hw => by
    have h := line_wires_of_eq (hm r) a; dsimp only at h
    split at h
    · rename_i i' hw'; rw [hw] at hw'; cases hw'; exact h
    · rename_i m' hw'; rw [hw] at hw'; cases hw'
  have hGt : ∀ (r : Fin (D.Cg n).size)
      (a : Fin (D.linesF n ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩).op.arity)
      (m : Fin (D.Cg n).size),
      ((D.Cg n).program.lines r).wires (Fin.cast (congrArg Unbounded.Op.arity (hop r)) a) =
        .gate m →
      ∃ hlt : D.b3 n + m.val < D.b3 n + r.val,
        (D.linesF n ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩).wires a =
          .gate ⟨D.b3 n + m.val, hlt⟩ := fun r a m hw => by
    have h := line_wires_of_eq (hm r) a; dsimp only at h
    split at h
    · rename_i i' hw'; rw [hw] at hw'; cases hw'
    · rename_i m' hw'; rw [hw] at hw'; cases hw'; exact ⟨_, h⟩
  exact ⟨trace_mkProgram_subblock Unbounded.interpretation inp (D.linesF n) (D.Cg n).program
      (D.b3 n) (by dsimp [S, b8, b7, b6, b5, b4]; omega) inMapG _ (fun _ => rfl) hop hIn hGt,
    depths_mkProgram_subblock_le (D.linesF n) (D.Cg n).program (D.b3 n) 0
      (by dsimp [S, b8, b7, b6, b5, b4]; omega) inMapG (fun _ => le_rfl) hop hIn hGt⟩

theorem hSub0 : ∀ n k (hk : k < n) x (y : Fin p → ℕ), ell x ≤ n →
    (∀ r : Fin (D.C0 n).size,
      (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation
        (encodeTupleBits n (Fin.cons x y))
        (.gate ⟨D.b4 n + k * (D.C0 n).size + r.val, by
          have hmul : (k + 1) * (D.C0 n).size ≤ n * (D.C0 n).size := Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at hmul; dsimp [S, b8, b7, b6, b5]; omega⟩) =
      (D.C0 n).program.trace Unbounded.interpretation
        (encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y)) (.gate r)) ∧
    (∀ r : Fin (D.C0 n).size,
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b4 n + k * (D.C0 n).size + r.val, by
          have hmul : (k + 1) * (D.C0 n).size ≤ n * (D.C0 n).size := Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at hmul; dsimp [S, b8, b7, b6, b5]; omega⟩ ≤
      1 + (D.C0 n).program.depths r) := by
  intro n k hk x y hx
  let baseK := D.b4 n + k * (D.C0 n).size
  have hbaseK_le : baseK + (D.C0 n).size ≤ D.S n := by
    have hmul : (k + 1) * (D.C0 n).size ≤ n * (D.C0 n).size := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at hmul; dsimp [baseK, S, b8, b7, b6, b5]; omega
  let inMapK : Fin ((p + 1) * n) → Wire ((p + 1) * n) baseK :=
    fun idx => wireCastLE (by dsimp [baseK, b4, b3]; omega) (D.shiftIn n k idx)
  have hm : ∀ r : Fin (D.C0 n).size,
      D.linesF n ⟨baseK + r.val, by omega⟩ =
        ⟨((D.C0 n).program.lines r).op, fun a =>
          match hw : ((D.C0 n).program.lines r).wires a with
          | .input idx => wireCastLE (Nat.le_add_right baseK r.val) (inMapK idx)
          | .gate m => .gate ⟨baseK + m.val,
              Nat.add_lt_add_left (program_lines_wire_lt (D.C0 n).program r a m hw) _⟩⟩ := by
    intro r
    have hs0pos : 0 < (D.C0 n).size := Nat.pos_of_ne_zero fun h => by
      rw [h] at r; exact Fin.elim0 r
    have hdiv : (baseK + r.val - D.b4 n) / (D.C0 n).size = k := by
      dsimp [baseK]; rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
        Nat.mul_add_div hs0pos, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (baseK + r.val - D.b4 n) % (D.C0 n).size = r.val := by
      dsimp [baseK]; rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
        Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    dsimp only [linesF]
    rw [dite_eq_right (by dsimp [baseK, b4, b3]; omega),
      dite_eq_right (by dsimp [baseK, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [baseK, b4]; omega),
      dite_eq_right (by dsimp [baseK]; omega),
      dite_eq_left (by
        have hmul : (k + 1) * (D.C0 n).size ≤ n * (D.C0 n).size := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul; dsimp [baseK, b5]; omega)]
    have hstep : ∀ (kv : ℕ) (r' : Fin (D.C0 n).size) (hkeq : kv = k) (hreq : r' = r),
        (⟨((D.C0 n).program.lines r').op, fun a =>
          match hw : ((D.C0 n).program.lines r').wires a with
          | .input idx => wireCastLE (by dsimp [baseK, b4, b3]; omega) (D.shiftIn n kv idx)
          | .gate m => .gate ⟨D.b4 n + kv * (D.C0 n).size + m.val, by
              have hlt := program_lines_wire_lt (D.C0 n).program r' a m hw
              dsimp [baseK]; rw [hkeq]; rw [hreq] at hlt; exact Nat.add_lt_add_left hlt _⟩⟩ :
          Line Unbounded.signature ((p + 1) * n) (baseK + r.val)) =
        ⟨((D.C0 n).program.lines r).op, fun a =>
          match hw : ((D.C0 n).program.lines r).wires a with
          | .input idx => wireCastLE (Nat.le_add_right baseK r.val) (inMapK idx)
          | .gate m => .gate ⟨baseK + m.val,
              Nat.add_lt_add_left (program_lines_wire_lt (D.C0 n).program r a m hw) _⟩⟩ := by
      intro kv r' hkeq hreq; subst hkeq hreq
      refine Line.ext rfl (funext fun a => ?_)
      dsimp only; split
      · simp only [inMapK, wireCastLE_comp]
      · rfl
    exact hstep _ ⟨(baseK + r.val - D.b4 n) % (D.C0 n).size, Nat.mod_lt _ hs0pos⟩
      hdiv (Fin.ext hmod)
  have hop : ∀ r : Fin (D.C0 n).size,
      (D.linesF n ⟨baseK + r.val, by omega⟩).op = ((D.C0 n).program.lines r).op :=
    fun r => congrArg Line.op (hm r)
  have hIn : ∀ (r : Fin (D.C0 n).size)
      (a : Fin (D.linesF n ⟨baseK + r.val, by omega⟩).op.arity) (idx : Fin ((p + 1) * n)),
      ((D.C0 n).program.lines r).wires (Fin.cast (congrArg Unbounded.Op.arity (hop r)) a) =
        .input idx →
      (D.linesF n ⟨baseK + r.val, by omega⟩).wires a =
        wireCastLE (Nat.le_add_right baseK r.val) (inMapK idx) := fun r a idx hw => by
    have h := line_wires_of_eq (hm r) a; dsimp only at h
    split at h
    · rename_i idx' hw'; rw [hw] at hw'; cases hw'; exact h
    · rename_i m' hw'; rw [hw] at hw'; cases hw'
  have hGt : ∀ (r : Fin (D.C0 n).size)
      (a : Fin (D.linesF n ⟨baseK + r.val, by omega⟩).op.arity) (m : Fin (D.C0 n).size),
      ((D.C0 n).program.lines r).wires (Fin.cast (congrArg Unbounded.Op.arity (hop r)) a) =
        .gate m →
      ∃ hlt : baseK + m.val < baseK + r.val,
        (D.linesF n ⟨baseK + r.val, by omega⟩).wires a = .gate ⟨baseK + m.val, hlt⟩ :=
    fun r a m hw => by
      have h := line_wires_of_eq (hm r) a; dsimp only at h
      split at h
      · rename_i idx' hw'; rw [hw] at hw'; cases hw'
      · rename_i m' hw'; rw [hw] at hw'; cases hw'; exact ⟨_, h⟩
  exact ⟨trace_mkProgram_subblock Unbounded.interpretation (encodeTupleBits n (Fin.cons x y))
      (D.linesF n) (D.C0 n).program baseK hbaseK_le inMapK _
      (fun idx => by simpa only [inMapK, wireCastLE_comp] using D.hShift_val n k x y idx hx)
      hop hIn hGt,
    depths_mkProgram_subblock_le (D.linesF n) (D.C0 n).program baseK 1 hbaseK_le inMapK
      (fun idx => by simpa only [inMapK, wireCastLE_comp] using D.hShift_dep n k idx) hop hIn hGt⟩

theorem hSub1 : ∀ n k (hk : k < n) x (y : Fin p → ℕ), ell x ≤ n →
    (∀ r : Fin (D.C1 n).size,
      (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation
        (encodeTupleBits n (Fin.cons x y))
        (.gate ⟨D.b5 n + k * (D.C1 n).size + r.val, by
          have hmul : (k + 1) * (D.C1 n).size ≤ n * (D.C1 n).size := Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at hmul; dsimp [S, b8, b7, b6]; omega⟩) =
      (D.C1 n).program.trace Unbounded.interpretation
        (encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y)) (.gate r)) ∧
    (∀ r : Fin (D.C1 n).size,
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b5 n + k * (D.C1 n).size + r.val, by
          have hmul : (k + 1) * (D.C1 n).size ≤ n * (D.C1 n).size := Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at hmul; dsimp [S, b8, b7, b6]; omega⟩ ≤
      1 + (D.C1 n).program.depths r) := by
  intro n k hk x y hx
  let baseK := D.b5 n + k * (D.C1 n).size
  have hbaseK_le : baseK + (D.C1 n).size ≤ D.S n := by
    have hmul : (k + 1) * (D.C1 n).size ≤ n * (D.C1 n).size := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at hmul; dsimp [baseK, S, b8, b7, b6]; omega
  let inMapK : Fin ((p + 1) * n) → Wire ((p + 1) * n) baseK :=
    fun idx => wireCastLE (by dsimp [baseK, b5, b4, b3]; omega) (D.shiftIn n k idx)
  have hm : ∀ r : Fin (D.C1 n).size,
      D.linesF n ⟨baseK + r.val, by omega⟩ =
        ⟨((D.C1 n).program.lines r).op, fun a =>
          match hw : ((D.C1 n).program.lines r).wires a with
          | .input idx => wireCastLE (Nat.le_add_right baseK r.val) (inMapK idx)
          | .gate m => .gate ⟨baseK + m.val,
              Nat.add_lt_add_left (program_lines_wire_lt (D.C1 n).program r a m hw) _⟩⟩ := by
    intro r
    have hs1pos : 0 < (D.C1 n).size := Nat.pos_of_ne_zero fun h => by
      rw [h] at r; exact Fin.elim0 r
    have hdiv : (baseK + r.val - D.b5 n) / (D.C1 n).size = k := by
      dsimp [baseK]; rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
        Nat.mul_add_div hs1pos, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (baseK + r.val - D.b5 n) % (D.C1 n).size = r.val := by
      dsimp [baseK]; rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
        Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    dsimp only [linesF]
    rw [dite_eq_right (by dsimp [baseK, b5, b4, b3]; omega),
      dite_eq_right (by dsimp [baseK, b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [baseK, b5, b4]; omega),
      dite_eq_right (by dsimp [baseK, b5]; omega),
      dite_eq_right (by dsimp [baseK]; omega),
      dite_eq_left (by
        have hmul : (k + 1) * (D.C1 n).size ≤ n * (D.C1 n).size := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul; dsimp [baseK, b6]; omega)]
    have hstep : ∀ (kv : ℕ) (r' : Fin (D.C1 n).size) (hkeq : kv = k) (hreq : r' = r),
        (⟨((D.C1 n).program.lines r').op, fun a =>
          match hw : ((D.C1 n).program.lines r').wires a with
          | .input idx => wireCastLE (by dsimp [baseK, b5, b4, b3]; omega) (D.shiftIn n kv idx)
          | .gate m => .gate ⟨D.b5 n + kv * (D.C1 n).size + m.val, by
              have hlt := program_lines_wire_lt (D.C1 n).program r' a m hw
              dsimp [baseK]; rw [hkeq]; rw [hreq] at hlt; exact Nat.add_lt_add_left hlt _⟩⟩ :
          Line Unbounded.signature ((p + 1) * n) (baseK + r.val)) =
        ⟨((D.C1 n).program.lines r).op, fun a =>
          match hw : ((D.C1 n).program.lines r).wires a with
          | .input idx => wireCastLE (Nat.le_add_right baseK r.val) (inMapK idx)
          | .gate m => .gate ⟨baseK + m.val,
              Nat.add_lt_add_left (program_lines_wire_lt (D.C1 n).program r a m hw) _⟩⟩ := by
      intro kv r' hkeq hreq; subst hkeq hreq
      refine Line.ext rfl (funext fun a => ?_)
      dsimp only; split
      · simp only [inMapK, wireCastLE_comp]
      · rfl
    exact hstep _ ⟨(baseK + r.val - D.b5 n) % (D.C1 n).size, Nat.mod_lt _ hs1pos⟩
      hdiv (Fin.ext hmod)
  have hop : ∀ r : Fin (D.C1 n).size,
      (D.linesF n ⟨baseK + r.val, by omega⟩).op = ((D.C1 n).program.lines r).op :=
    fun r => congrArg Line.op (hm r)
  have hIn : ∀ (r : Fin (D.C1 n).size)
      (a : Fin (D.linesF n ⟨baseK + r.val, by omega⟩).op.arity) (idx : Fin ((p + 1) * n)),
      ((D.C1 n).program.lines r).wires (Fin.cast (congrArg Unbounded.Op.arity (hop r)) a) =
        .input idx →
      (D.linesF n ⟨baseK + r.val, by omega⟩).wires a =
        wireCastLE (Nat.le_add_right baseK r.val) (inMapK idx) := fun r a idx hw => by
    have h := line_wires_of_eq (hm r) a; dsimp only at h
    split at h
    · rename_i idx' hw'; rw [hw] at hw'; cases hw'; exact h
    · rename_i m' hw'; rw [hw] at hw'; cases hw'
  have hGt : ∀ (r : Fin (D.C1 n).size)
      (a : Fin (D.linesF n ⟨baseK + r.val, by omega⟩).op.arity) (m : Fin (D.C1 n).size),
      ((D.C1 n).program.lines r).wires (Fin.cast (congrArg Unbounded.Op.arity (hop r)) a) =
        .gate m →
      ∃ hlt : baseK + m.val < baseK + r.val,
        (D.linesF n ⟨baseK + r.val, by omega⟩).wires a = .gate ⟨baseK + m.val, hlt⟩ :=
    fun r a m hw => by
      have h := line_wires_of_eq (hm r) a; dsimp only at h
      split at h
      · rename_i idx' hw'; rw [hw] at hw'; cases hw'
      · rename_i m' hw'; rw [hw] at hw'; cases hw'; exact ⟨_, h⟩
  exact ⟨trace_mkProgram_subblock Unbounded.interpretation (encodeTupleBits n (Fin.cons x y))
      (D.linesF n) (D.C1 n).program baseK hbaseK_le inMapK _
      (fun idx => by simpa only [inMapK, wireCastLE_comp] using D.hShift_val n k x y idx hx)
      hop hIn hGt,
    depths_mkProgram_subblock_le (D.linesF n) (D.C1 n).program baseK 1 hbaseK_le inMapK
      (fun idx => by simpa only [inMapK, wireCastLE_comp] using D.hShift_dep n k idx) hop hIn hGt⟩

theorem depth_le : ∀ n, (D.C n).depth ≤ D.D0 + 4 := by
  intro n
  have hDepAt := program_depths_eq (mkProgram (D.S n) (D.linesF n))
  have hG2_dep : ∀ L (hL : L ≤ n),
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b2 n + L, by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩ ≤ 2 := by
    intro L hL
    rw [hDepAt, lines_mkProgram]; dsimp only [Line.depth, Line.mapWires, linesF]
    rw [dite_eq_right (by dsimp [b2]; omega), dite_eq_right (by omega),
      dite_eq_left (by dsimp [b2, b3]; omega)]
    by_cases hL0 : L = 0
    · rw [dite_eq_left (by omega)]; dsimp only
      exact Nat.add_le_add_right (foldl_max_le _ 0 1 (by omega) fun i => by
        have hi : i.val < n := i.isLt
        simpa [Program.wireDepths, Function.comp_apply, Wire.elim] using
          (D.hG1 n (fun _ => false) i.val hi).2) 1
    · rw [dite_eq_right (by omega)]; dsimp only
      exact Nat.add_le_add_right (foldl_max_le _ 0 1 (by omega) fun i => by
        have hi : i.val < n - (D.b2 n + L - D.b2 n - 1) := i.isLt
        dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Function.comp_apply,
          Wire.elim]
        split_ifs
        · exact Nat.zero_le 1
        · simpa [Program.wireDepths, Function.comp_apply, Wire.elim] using
            (D.hG1 n (fun _ => false) (D.b2 n + L - D.b2 n - 1 + i.val) (by omega)).2) 1
  have houtG_dep : ∀ r (hr : r < D.outG n),
      (mkProgram (D.S n) (D.linesF n)).wireDepths
        (wireCastLE (by dsimp [S, b8, b7, b6, b5]; omega) (D.outGW n r hr)) ≤ D.D0 := by
    intro r hr; dsimp only [outGW]
    cases ho : (D.Cg n).outputs ⟨r, hr⟩ with
    | input i => exact Nat.zero_le _
    | gate m =>
      have h1 := (D.hSubG n (fun _ => false)).2 m
      have hout := circuit_outputDepth_le_depth (D.Cg n) ⟨r, hr⟩
      simp only [ho, Program.wireDepths, Wire.elim] at hout
      have h2 := hout.trans (D.hdg n)
      change (mkProgram (D.S n) (D.linesF n)).depths _ ≤ D.D0; dsimp [D0]; omega
  have hout0_dep : ∀ k (hk : k < n),
      (mkProgram (D.S n) (D.linesF n)).wireDepths
        (wireCastLE (by dsimp [S, b8, b7, b6]; omega) (D.out0W n k hk)) ≤ D.D0 := by
    intro k hk; dsimp only [out0W]
    split_ifs with ho
    · cases h' : (D.C0 n).outputs ⟨0, ho⟩ with
      | input idx =>
        rw [wireCastLE_comp]; exact (D.hShift_dep n k idx).trans (by dsimp [D0]; omega)
      | gate m =>
        have h1 := (D.hSub0 n k hk 0 (fun _ => 0) (by simp)).2 m
        have hout := circuit_outputDepth_le_depth (D.C0 n) ⟨0, ho⟩
        simp only [h', Program.wireDepths, Wire.elim] at hout
        have h2 := hout.trans (D.hd0 n)
        change (mkProgram (D.S n) (D.linesF n)).depths _ ≤ D.D0; dsimp [D0]; omega
    · exact (D.hG0 n (fun _ => false)).2.trans (by dsimp [D0]; omega)
  have hout1_dep : ∀ k (hk : k < n),
      (mkProgram (D.S n) (D.linesF n)).wireDepths
        (wireCastLE (by dsimp [S, b8, b7]; omega) (D.out1W n k hk)) ≤ D.D0 := by
    intro k hk; dsimp only [out1W]
    split_ifs with ho
    · cases h' : (D.C1 n).outputs ⟨0, ho⟩ with
      | input idx =>
        rw [wireCastLE_comp]; exact (D.hShift_dep n k idx).trans (by dsimp [D0]; omega)
      | gate m =>
        have h1 := (D.hSub1 n k hk 0 (fun _ => 0) (by simp)).2 m
        have hout := circuit_outputDepth_le_depth (D.C1 n) ⟨0, ho⟩
        simp only [h', Program.wireDepths, Wire.elim] at hout
        have h2 := hout.trans (D.hd1 n)
        change (mkProgram (D.S n) (D.linesF n)).depths _ ≤ D.D0; dsimp [D0]; omega
    · exact (D.hG0 n (fun _ => false)).2.trans (by dsimp [D0]; omega)
  have hBlk6_dep : ∀ j (hj : j < n),
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b6 n + 3 * j + 2, by dsimp [S, b8, b7]; omega⟩ ≤ D.D0 + 2 := by
    intro j hj
    have hd0j : (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b6 n + 3 * j, by dsimp [S, b8, b7]; omega⟩ ≤ D.D0 + 1 := by
      rw [hDepAt, lines_mkProgram]; dsimp only [Line.depth, Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b6, b5, b4, b3]; omega),
        dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
        dite_eq_right (by dsimp [b6, b5, b4]; omega),
        dite_eq_right (by dsimp [b6, b5]; omega),
        dite_eq_right (by dsimp [b6]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by dsimp [b7]; omega),
        dite_eq_left (show (D.b6 n + 3 * j - D.b6 n) % 3 = 0 by omega)]
      dsimp only
      exact Nat.add_le_add_right (foldl_max_le _ 0 D.D0 (Nat.zero_le _) fun c => by
        dsimp only [Function.comp_apply]
        by_cases hc0 : c.val = 0
        · rw [ite_eq_left hc0]; exact Nat.zero_le _
        · rw [ite_eq_right hc0, wireCastLE_comp]
          exact hout1_dep ((D.b6 n + 3 * j - D.b6 n) / 3) (by omega)) 1
    have hd1j : (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b6 n + 3 * j + 1, by dsimp [S, b8, b7]; omega⟩ ≤ D.D0 + 1 := by
      rw [hDepAt, lines_mkProgram]; dsimp only [Line.depth, Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b6, b5, b4, b3]; omega),
        dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
        dite_eq_right (by dsimp [b6, b5, b4]; omega),
        dite_eq_right (by dsimp [b6, b5]; omega),
        dite_eq_right (by dsimp [b6]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by dsimp [b7]; omega),
        dite_eq_right (show ¬((D.b6 n + 3 * j + 1 - D.b6 n) % 3 = 0) by omega),
        dite_eq_left (show (D.b6 n + 3 * j + 1 - D.b6 n) % 3 = 1 by omega)]
      dsimp only
      exact Nat.add_le_add_right (foldl_max_le _ 0 D.D0 (Nat.zero_le _) fun c => by
        dsimp only [Function.comp_apply]
        by_cases hc0 : c.val = 0
        · rw [ite_eq_left hc0]
          dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Wire.elim]
          exact ((D.hG1 n (fun _ => false) _ (by omega)).2).trans (by dsimp [D0]; omega)
        · rw [ite_eq_right hc0, wireCastLE_comp]
          exact hout0_dep ((D.b6 n + 3 * j + 1 - D.b6 n) / 3) (by omega)) 1
    rw [hDepAt, lines_mkProgram]; dsimp only [Line.depth, Line.mapWires, linesF]
    rw [dite_eq_right (by dsimp [b6, b5, b4, b3]; omega),
      dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [b6, b5, b4]; omega),
      dite_eq_right (by dsimp [b6, b5]; omega),
      dite_eq_right (by dsimp [b6]; omega),
      dite_eq_right (by omega),
      dite_eq_left (by dsimp [b7]; omega),
      dite_eq_right (show ¬((D.b6 n + 3 * j + 2 - D.b6 n) % 3 = 0) by omega),
      dite_eq_right (show ¬((D.b6 n + 3 * j + 2 - D.b6 n) % 3 = 1) by omega)]
    dsimp only
    have hdiv2 : (D.b6 n + 3 * j + 2 - D.b6 n) / 3 = j := by omega
    exact Nat.add_le_add_right (foldl_max_le _ 0 (D.D0 + 1) (Nat.zero_le _) fun c => by
      dsimp only [Function.comp_apply]
      by_cases hc0 : c.val = 0
      · rw [ite_eq_left hc0]
        dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Wire.elim]
        have hEq : ∀ {a b : ℕ} {ha : a < D.S n} {hb : b < D.S n}, a = b →
            (mkProgram (D.S n) (D.linesF n)).depths ⟨a, ha⟩ =
            (mkProgram (D.S n) (D.linesF n)).depths ⟨b, hb⟩ := fun h => by subst h; rfl
        rw [hEq (show D.b6 n + 3 * ((D.b6 n + 3 * j + 2 - D.b6 n) / 3) = D.b6 n + 3 * j by
          rw [hdiv2])]
        exact hd0j
      · rw [ite_eq_right hc0]
        dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Wire.elim]
        have hEq : ∀ {a b : ℕ} {ha : a < D.S n} {hb : b < D.S n}, a = b →
            (mkProgram (D.S n) (D.linesF n)).depths ⟨a, ha⟩ =
            (mkProgram (D.S n) (D.linesF n)).depths ⟨b, hb⟩ := fun h => by subst h; rfl
        rw [hEq (show D.b6 n + 3 * ((D.b6 n + 3 * j + 2 - D.b6 n) / 3) + 1 = D.b6 n + 3 * j + 1 by
          rw [hdiv2])]
        exact hd1j) 1
  have hBlk7_dep : ∀ (j : Fin (D.outLen n)) (L : Fin (n + 1)),
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b7 n + j.val * (n + 1) + L.val, by
          have hmul : (j.val + 1) * (n + 1) ≤ D.outLen n * (n + 1) :=
        Nat.mul_le_mul_right _ j.isLt
          rw [Nat.succ_mul] at hmul; dsimp [S, b8]; omega⟩ ≤ D.D0 + 3 := by
    intro j L
    rw [hDepAt, lines_mkProgram]; dsimp only [Line.depth, Line.mapWires, linesF]
    rw [dite_eq_right (by dsimp [b7, b6, b5, b4, b3]; omega),
      dite_eq_right (by dsimp [b7, b6, b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [b7, b6, b5, b4]; omega),
      dite_eq_right (by dsimp [b7, b6, b5]; omega),
      dite_eq_right (by dsimp [b7, b6]; omega),
      dite_eq_right (by dsimp [b7]; omega),
      dite_eq_right (by omega),
      dite_eq_left (by
        have hmul : (j.val + 1) * (n + 1) ≤ D.outLen n * (n + 1) :=
        Nat.mul_le_mul_right _ j.isLt
        rw [Nat.succ_mul] at hmul; dsimp [b8]; omega)]
    dsimp only
    exact Nat.add_le_add_right (foldl_max_le _ 0 (D.D0 + 2) (Nat.zero_le _) fun c => by
      dsimp only [Function.comp_apply]
      by_cases hc0 : c.val = 0
      · rw [ite_eq_left hc0]
        dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Wire.elim]
        exact (hG2_dep _ (Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos n)))).trans
          (by dsimp [D0]; omega)
      · rw [ite_eq_right hc0]
        split_ifs with hjl hgl
        · dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Wire.elim]
          exact hBlk6_dep _ (by
            have hL : (D.b7 n + j.val * (n + 1) + L.val - D.b7 n) % (n + 1) ≤ n :=
              Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos n))
            omega)
        · rw [wireCastLE_comp]
          exact (houtG_dep _ hgl).trans (by omega)
        · dsimp only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Wire.elim]
          exact (D.hG0 n (fun _ => false)).2.trans (by dsimp [D0]; omega)) 1
  refine circuit_depth_le_of_forall (D.C n) (D.D0 + 4) fun j => ?_
  change (mkProgram (D.S n) (D.linesF n)).depths ⟨D.b8 n + j.val, _⟩ ≤ D.D0 + 4
  rw [hDepAt, lines_mkProgram]; dsimp only [Line.depth, Line.mapWires, linesF]
  rw [dite_eq_right (by dsimp [b8, b7, b6, b5, b4, b3]; omega),
    dite_eq_right (by dsimp [b8, b7, b6, b5, b4, b3, b2]; omega),
    dite_eq_right (by dsimp [b8, b7, b6, b5, b4]; omega),
    dite_eq_right (by dsimp [b8, b7, b6, b5]; omega),
    dite_eq_right (by dsimp [b8, b7, b6]; omega),
    dite_eq_right (by dsimp [b8, b7]; omega),
    dite_eq_right (by dsimp [b8]; omega),
    dite_eq_right (by omega)]
  dsimp only
  exact Nat.add_le_add_right (foldl_max_le _ 0 (D.D0 + 3) (Nat.zero_le _) fun L => by
    have h := hBlk7_dep j L
    simpa only [Program.wireDepths, wireCastLE_input, wireCastLE_gate, Function.comp_apply,
      Wire.elim,
      Nat.add_sub_cancel_left] using h) 1

theorem size_le : ∀ n, (p + 1) * n + (D.C n).size + 3 ≤ (n + 2) ^ D.K' := by
  intro n
  have h1 := D.hsg n; have h2 := D.hs0 n; have h3 := D.hs1 n; have h4 := D.hog n
  set E := D.Kg + D.K0 + D.K1 + 2
  have hBase : 1 ≤ (n + 2) ^ E := Nat.one_le_pow _ _ (by omega)
  have ha1 : (D.Cg n).size ≤ (n + 2) ^ E :=
    (by omega : (D.Cg n).size ≤ (n + 2) ^ D.Kg).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha2 : n * (D.C0 n).size ≤ (n + 2) ^ E := by
    have hm : n * (D.C0 n).size ≤ (n + 2) ^ 1 * (n + 2) ^ D.K0 :=
      Nat.mul_le_mul (by simp) (by omega)
    rw [← pow_add] at hm; exact hm.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha3 : n * (D.C1 n).size ≤ (n + 2) ^ E := by
    have hm : n * (D.C1 n).size ≤ (n + 2) ^ 1 * (n + 2) ^ D.K1 :=
      Nat.mul_le_mul (by simp) (by omega)
    rw [← pow_add] at hm; exact hm.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha4 : D.outLen n ≤ 2 * (n + 2) ^ E := by
    have hle : n ≤ (n + 2) ^ E :=
      (show n ≤ (n + 2) ^ 1 by simp).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have ho : D.outG n ≤ (n + 2) ^ E := h4.trans (Nat.pow_le_pow_right (by omega) (by omega))
    dsimp [outLen]; omega
  have ha5 : D.outLen n * (n + 1) ≤ 2 * (n + 2) ^ E := by
    have hle1 : n * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
    have hle2 : D.outG n * (n + 1) ≤ (n + 2) ^ D.Kg * (n + 2) ^ 1 :=
      Nat.mul_le_mul h4 (by simp)
    rw [← pow_add] at hle2
    have hle1' : n * (n + 1) ≤ (n + 2) ^ E :=
      hle1.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hle2' : D.outG n * (n + 1) ≤ (n + 2) ^ E :=
      hle2.trans (Nat.pow_le_pow_right (by omega) (by omega))
    dsimp [outLen]; rw [add_mul]; omega
  have ha6 : n ≤ (n + 2) ^ E :=
    (show n ≤ (n + 2) ^ 1 by simp).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hpm : (p + 1) * n ≤ (p + 1) * (n + 2) ^ E := Nat.mul_le_mul_left _ ha6
  have hsum : (p + 1) * n + (D.C n).size + 3 ≤ (p + 18) * (n + 2) ^ E := by
    change (p + 1) * n + D.S n + 3 ≤ _
    dsimp only [S, b8, b7, b6, b5, b4, b3]; linarith
  have hp18 : p + 18 ≤ (n + 2) ^ (p + 10) := by
    have hq : ∀ r, r + 18 ≤ 2 ^ (r + 10) := fun r => by
      induction r with
      | zero => decide
      | succ m ih => rw [pow_succ']; omega
    exact (hq p).trans (Nat.pow_le_pow_left (by omega) _)
  calc (p + 1) * n + (D.C n).size + 3
      ≤ (p + 18) * (n + 2) ^ E := hsum
    _ ≤ (n + 2) ^ (p + 10) * (n + 2) ^ E := Nat.mul_le_mul_right _ hp18
    _ = (n + 2) ^ D.K' := by rw [← pow_add]; congr 1; dsimp [K', E]; omega

theorem outLen_le : ∀ n, D.outLen n ≤ (n + 2) ^ D.K' := by
  intro n
  have h4 := D.hog n
  have h1 : n ≤ (n + 2) ^ (D.K' - 1) :=
    (show n ≤ (n + 2) ^ 1 by simp).trans (Nat.pow_le_pow_right (by omega) (by dsimp [K']; omega))
  have h2 : D.outG n ≤ (n + 2) ^ (D.K' - 1) :=
    h4.trans (Nat.pow_le_pow_right (by omega) (by dsimp [K']; omega))
  have h3 : 2 * (n + 2) ^ (D.K' - 1) ≤ (n + 2) ^ D.K' := by
    have hK : D.K' = (D.K' - 1) + 1 := rfl
    conv_rhs => rw [hK, pow_succ']
    nlinarith
  dsimp [outLen]; omega

theorem g2_val (n x : ℕ) (y : Fin p → ℕ) (hx_le : ell x ≤ n) : ∀ L (hL : L ≤ n),
    (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation
      (encodeTupleBits n (Fin.cons x y))
      (.gate ⟨D.b2 n + L, by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩) =
      decide (ell x = L) := by
  let inp : BitString ((p + 1) * n) := encodeTupleBits n (Fin.cons x y)
  intro L hL
  change (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp ⟨D.b2 n + L, _⟩ = _
  rw [← Program.lines_eval, lines_mkProgram, Line.eval]
  dsimp only [Line.mapWires, linesF]
  rw [dite_eq_right (by dsimp [b2]; omega), dite_eq_right (by omega),
    dite_eq_left (by dsimp [b2, b3]; omega)]
  cases L with
  | zero =>
    rw [dite_eq_left (Nat.add_sub_cancel_left _ _)]; dsimp only
    rw [Unbounded.interpretation_and]; congr 1; apply propext; rw [ell_eq_iff_bits hx_le hL]
    constructor
    · intro hall i
      have h1 := hall i
      change (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
        (.gate ⟨1 + i.val, _⟩) = true at h1
      rw [(D.hG1 n inp i.val i.isLt).1] at h1
      have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0 i
      simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
      rw [show inp ⟨i.val, _⟩ = x.testBit i.val from hbit] at h1; simpa using h1
    · intro hall i
      change (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
        (.gate ⟨1 + i.val, _⟩) = true
      rw [(D.hG1 n inp i.val i.isLt).1]
      have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0 i
      simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
      rw [show inp ⟨i.val, _⟩ = x.testBit i.val from hbit, hall i]; rfl
  | succ k =>
    have hksub : D.b2 n + (k + 1) - D.b2 n - 1 = k := by omega
    rw [dite_eq_right (show ¬(D.b2 n + (k + 1) - D.b2 n = 0) by omega)]; dsimp only
    rw [Unbounded.interpretation_and]; congr 1; apply propext; rw [ell_eq_iff_bits hx_le hL]
    constructor
    · intro hall
      refine ⟨?_, fun i => ?_⟩
      · have h0 := hall ⟨0, by omega⟩
        simp only [Function.comp_apply, ↓reduceIte, hksub] at h0
        have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0 (⟨k, by omega⟩ : Fin n)
        simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
        simpa [Program.trace, inp, Wire.elim, hbit] using h0
      · have hi := hall ⟨i.val + 1, by omega⟩
        simp only [Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte, hksub] at hi
        change (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨1 + (k + (i.val + 1)), _⟩) = true at hi
        rw [(D.hG1 n inp (k + (i.val + 1)) (by omega)).1] at hi
        have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0
          (⟨k + (i.val + 1), by omega⟩ : Fin n)
        simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
        rw [show inp ⟨k + (i.val + 1), _⟩ = x.testBit (k + (i.val + 1)) from hbit] at hi
        simpa [show k + 1 + i.val = k + (i.val + 1) by omega] using hi
    · rintro ⟨hk, hhi⟩ i
      by_cases hi0 : i.val = 0
      · simp only [Function.comp_apply, hi0, ↓reduceIte, hksub]
        have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0 (⟨k, by omega⟩ : Fin n)
        simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
        simpa [Program.trace, inp, Wire.elim, hbit] using hk
      · simp only [Function.comp_apply, hi0, ↓reduceIte, hksub]
        change (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨1 + (k + i.val), _⟩) = true
        rw [(D.hG1 n inp (k + i.val) (by omega)).1]
        have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0 (⟨k + i.val, by omega⟩ : Fin n)
        simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
        rw [show inp ⟨k + i.val, _⟩ = x.testBit (k + i.val) from hbit]
        have h' := hhi ⟨i.val - 1, by omega⟩
        simp only [show k + 1 + (i.val - 1) = k + i.val by omega] at h'
        rw [h']; rfl

theorem outG_val {g : (Fin p → ℕ) → ℕ}
    (hcg : CircuitFamilyComputes Unbounded.interpretation D.Cg g)
    (n x : ℕ) (y : Fin p → ℕ) (hy_le : inputMaxEll y ≤ n) : ∀ r (hr : r < D.outG n),
    (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation
      (encodeTupleBits n (Fin.cons x y))
      (wireCastLE (by dsimp [S, b8, b7, b6, b5]; omega) (D.outGW n r hr)) = (g y).testBit r := by
  let inp : BitString ((p + 1) * n) := encodeTupleBits n (Fin.cons x y)
  intro r hr
  have hg_eq := (hcg n y hy_le).symm
  have hinpY : (fun i : Fin (p * n) => inp ⟨n + i.val, by
      have := i.isLt; rw [Nat.succ_mul]; omega⟩) = encodeTupleBits n y := by
    funext i
    have hn0 : n ≠ 0 := by intro h0; rw [h0, mul_zero] at i; exact Fin.elim0 i
    dsimp only [inp]; rw [encodeTupleBits_eq_dite, encodeTupleBits_eq_dite]
    rw [dite_eq_right hn0, dite_eq_right hn0]
    have hdiv : (n + i.val) / n = i.val / n + 1 := by
      rw [add_comm, Nat.add_div_right _ (Nat.pos_of_ne_zero hn0)]
    have hmod : (n + i.val) % n = i.val % n := by rw [add_comm, Nat.add_mod_right]
    simp only [hdiv, hmod]; rfl
  rw [hg_eq, decodeBitsNat_testBit, dite_eq_left hr]
  dsimp only [outGW, circuit_eval_apply, Function.comp_apply]
  cases ho : (D.Cg n).outputs ⟨r, hr⟩ with
  | input i => exact congrFun hinpY i
  | gate m => have htr := (D.hSubG n inp).1 m; rwa [hinpY] at htr

theorem out0_val {h₀ : (Fin (p + 1) → ℕ) → ℕ}
    (hc0 : CircuitFamilyComputes Unbounded.interpretation D.C0 h₀)
    (n x : ℕ) (y : Fin p → ℕ) (hx_le : ell x ≤ n) (hy_le : inputMaxEll y ≤ n) : ∀ k (hk : k < n),
    (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation
      (encodeTupleBits n (Fin.cons x y))
      (wireCastLE (by dsimp [S, b8, b7, b6]; omega) (D.out0W n k hk)) =
      (h₀ (Fin.cons (x / 2 ^ (k + 1)) y)).testBit 0 := by
  let inp : BitString ((p + 1) * n) := encodeTupleBits n (Fin.cons x y)
  intro k hk
  have hmax_sh : inputMaxEll (Fin.cons (x / 2 ^ (k + 1)) y) ≤ n := by
    rw [inputMaxEll_eq_sup]; refine Finset.sup_le fun i _ => ?_
    cases i using Fin.cases with
    | zero => exact (ell_mono (Nat.div_le_self x _)).trans hx_le
    | succ j => exact (ell_le_inputMaxEll y j).trans hy_le
  rw [(hc0 n (Fin.cons (x / 2 ^ (k + 1)) y) hmax_sh).symm, decodeBitsNat_testBit]
  dsimp only [out0W]
  by_cases ho0 : 0 < D.out0 n
  · rw [dite_eq_left ho0, dite_eq_left ho0]; dsimp only [circuit_eval_apply, Function.comp_apply]
    cases ho : (D.C0 n).outputs ⟨0, ho0⟩ with
    | input idx =>
      simpa only [inp, wireCastLE_comp, Program.trace, Wire.elim] using
        D.hShift_val n k x y idx hx_le
    | gate m => exact (D.hSub0 n k hk x y hx_le).1 m
  · rw [dite_eq_right ho0, dite_eq_right ho0]; exact (D.hG0 n inp).1

theorem out1_val {h₁ : (Fin (p + 1) → ℕ) → ℕ}
    (hc1 : CircuitFamilyComputes Unbounded.interpretation D.C1 h₁)
    (n x : ℕ) (y : Fin p → ℕ) (hx_le : ell x ≤ n) (hy_le : inputMaxEll y ≤ n) : ∀ k (hk : k < n),
    (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation
      (encodeTupleBits n (Fin.cons x y))
      (wireCastLE (by dsimp [S, b8, b7]; omega) (D.out1W n k hk)) =
      (h₁ (Fin.cons (x / 2 ^ (k + 1)) y)).testBit 0 := by
  let inp : BitString ((p + 1) * n) := encodeTupleBits n (Fin.cons x y)
  intro k hk
  have hmax_sh : inputMaxEll (Fin.cons (x / 2 ^ (k + 1)) y) ≤ n := by
    rw [inputMaxEll_eq_sup]; refine Finset.sup_le fun i _ => ?_
    cases i using Fin.cases with
    | zero => exact (ell_mono (Nat.div_le_self x _)).trans hx_le
    | succ j => exact (ell_le_inputMaxEll y j).trans hy_le
  rw [(hc1 n (Fin.cons (x / 2 ^ (k + 1)) y) hmax_sh).symm, decodeBitsNat_testBit]
  dsimp only [out1W]
  by_cases ho1 : 0 < D.out1 n
  · rw [dite_eq_left ho1, dite_eq_left ho1]; dsimp only [circuit_eval_apply, Function.comp_apply]
    cases ho : (D.C1 n).outputs ⟨0, ho1⟩ with
    | input idx =>
      simpa only [inp, wireCastLE_comp, Program.trace, Wire.elim] using
        D.hShift_val n k x y idx hx_le
    | gate m => exact (D.hSub1 n k hk x y hx_le).1 m
  · rw [dite_eq_right ho1, dite_eq_right ho1]; exact (D.hG0 n inp).1

theorem blk6_val {h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ}
    (hc0 : CircuitFamilyComputes Unbounded.interpretation D.C0 h₀)
    (hc1 : CircuitFamilyComputes Unbounded.interpretation D.C1 h₁)
    (n x : ℕ) (y : Fin p → ℕ) (hx_le : ell x ≤ n) (hy_le : inputMaxEll y ≤ n) : ∀ j (hj : j < n),
    (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation
      (encodeTupleBits n (Fin.cons x y))
      (.gate ⟨D.b6 n + 3 * j + 2, by dsimp [S, b8, b7]; omega⟩) =
      if x.testBit j then (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0
      else (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 := by
  let inp : BitString ((p + 1) * n) := encodeTupleBits n (Fin.cons x y)
  have hEvalEq : ∀ {a b : ℕ} {ha : a < D.S n} {hb : b < D.S n}, a = b →
      (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp ⟨a, ha⟩ =
      (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp ⟨b, hb⟩ :=
    fun h => by subst h; rfl
  intro j hj
  have hxj : inp ⟨j, by
      have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩ =
      x.testBit j := by
    simpa [inp] using encodeTupleBits_mul_add (Fin.cons x y) 0 ⟨j, hj⟩
  have hv0 : (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
      (.gate ⟨D.b6 n + 3 * j, by dsimp [S, b8, b7]; omega⟩) =
      (x.testBit j && (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0) := by
    change (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp
      ⟨D.b6 n + 3 * j, _⟩ = _
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    dsimp only [Line.mapWires, linesF]
    rw [dite_eq_right (by dsimp [b6, b5, b4, b3]; omega),
      dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [b6, b5, b4]; omega),
      dite_eq_right (by dsimp [b6, b5]; omega),
      dite_eq_right (by dsimp [b6]; omega),
      dite_eq_right (by omega),
      dite_eq_left (by dsimp [b7]; omega),
      dite_eq_left (show (D.b6 n + 3 * j - D.b6 n) % 3 = 0 by omega)]
    dsimp only; rw [Unbounded.interpretation_and]
    have hdiv0 : (D.b6 n + 3 * j - D.b6 n) / 3 = j := by omega
    have hstep : ∀ (kv : ℕ) (hkv : kv < n), kv = j →
        (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
          (wireCastLE (by dsimp [S, b8, b7]; omega) (D.out1W n kv hkv)) =
          (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 := by
      intro kv hkv h; subst h; exact D.out1_val hc1 n x y hx_le hy_le kv hkv
    have h0' : inp ⟨(D.b6 n + 3 * j - D.b6 n) / 3, by
        have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩ =
        x.testBit j := by rw [← hxj]; exact congrArg inp (Fin.ext hdiv0)
    simp only [Fin.forall_fin_two, Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one,
      Nat.one_ne_zero]
    rw [wireCastLE_comp]
    change decide (inp ⟨(D.b6 n + 3 * j - D.b6 n) / 3, _⟩ = true ∧
      (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
        (wireCastLE _ (D.out1W n ((D.b6 n + 3 * j - D.b6 n) / 3) _)) = true) = _
    rw [h0', hstep _ _ hdiv0]
    cases x.testBit j <;> cases (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 <;> rfl
  have hv1 : (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
      (.gate ⟨D.b6 n + 3 * j + 1, by dsimp [S, b8, b7]; omega⟩) =
      (!x.testBit j && (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0) := by
    change (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp
      ⟨D.b6 n + 3 * j + 1, _⟩ = _
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    dsimp only [Line.mapWires, linesF]
    rw [dite_eq_right (by dsimp [b6, b5, b4, b3]; omega),
      dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [b6, b5, b4]; omega),
      dite_eq_right (by dsimp [b6, b5]; omega),
      dite_eq_right (by dsimp [b6]; omega),
      dite_eq_right (by omega),
      dite_eq_left (by dsimp [b7]; omega),
      dite_eq_right (show ¬((D.b6 n + 3 * j + 1 - D.b6 n) % 3 = 0) by omega),
      dite_eq_left (show (D.b6 n + 3 * j + 1 - D.b6 n) % 3 = 1 by omega)]
    dsimp only; rw [Unbounded.interpretation_and]
    have hdiv1 : (D.b6 n + 3 * j + 1 - D.b6 n) / 3 = j := by omega
    have hstep : ∀ (kv : ℕ) (hkv : kv < n), kv = j →
        (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
          (wireCastLE (by dsimp [S, b8, b7, b6]; omega) (D.out0W n kv hkv)) =
          (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 := by
      intro kv hkv h; subst h; exact D.out0_val hc0 n x y hx_le hy_le kv hkv
    have h1' : (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp
        ⟨1 + (D.b6 n + 3 * j + 1 - D.b6 n) / 3, by
          dsimp [S, b8, b7, b6, b5, b4, b3]; omega⟩ = !x.testBit j := by
      rw [hEvalEq (show 1 + (D.b6 n + 3 * j + 1 - D.b6 n) / 3 = 1 + j by rw [hdiv1])]
      exact ((D.hG1 n inp j hj).1).trans (congrArg (!·) hxj)
    simp only [Fin.forall_fin_two, Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one,
      Nat.one_ne_zero]
    rw [wireCastLE_comp]
    change decide ((mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp
        ⟨1 + (D.b6 n + 3 * j + 1 - D.b6 n) / 3, _⟩ = true ∧
      (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
        (wireCastLE _ (D.out0W n ((D.b6 n + 3 * j + 1 - D.b6 n) / 3) _)) = true) = _
    rw [h1', hstep _ _ hdiv1]
    cases x.testBit j <;> cases (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 <;> rfl
  change (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp
    ⟨D.b6 n + 3 * j + 2, _⟩ = _
  rw [← Program.lines_eval, lines_mkProgram, Line.eval]
  dsimp only [Line.mapWires, linesF]
  rw [dite_eq_right (by dsimp [b6, b5, b4, b3]; omega),
    dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
    dite_eq_right (by dsimp [b6, b5, b4]; omega),
    dite_eq_right (by dsimp [b6, b5]; omega),
    dite_eq_right (by dsimp [b6]; omega),
    dite_eq_right (by omega),
    dite_eq_left (by dsimp [b7]; omega),
    dite_eq_right (show ¬((D.b6 n + 3 * j + 2 - D.b6 n) % 3 = 0) by omega),
    dite_eq_right (show ¬((D.b6 n + 3 * j + 2 - D.b6 n) % 3 = 1) by omega)]
  dsimp only; rw [Unbounded.interpretation_or]
  have hdiv2 : (D.b6 n + 3 * j + 2 - D.b6 n) / 3 = j := by omega
  simp only [Fin.exists_fin_two, Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one,
    Nat.one_ne_zero, wireCastLE_gate, Wire.elim]
  rw [hEvalEq (hb := by dsimp [S, b8, b7]; omega)
      (show D.b6 n + 3 * ((D.b6 n + 3 * j + 2 - D.b6 n) / 3) = D.b6 n + 3 * j by rw [hdiv2]),
    hEvalEq (hb := by dsimp [S, b8, b7]; omega)
      (show D.b6 n + 3 * ((D.b6 n + 3 * j + 2 - D.b6 n) / 3) + 1 = D.b6 n + 3 * j + 1 by
        rw [hdiv2])]
  change decide ((mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
      (.gate ⟨D.b6 n + 3 * j, _⟩) = true ∨
    (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
      (.gate ⟨D.b6 n + 3 * j + 1, _⟩) = true) = _
  rw [hv0, hv1]
  cases x.testBit j <;> cases (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 <;>
    cases (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 <;> rfl

theorem computes {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hcg : CircuitFamilyComputes Unbounded.interpretation D.Cg g)
    (hc0 : CircuitFamilyComputes Unbounded.interpretation D.C0 h₀)
    (hc1 : CircuitFamilyComputes Unbounded.interpretation D.C1 h₁)
    (hcrn : IsCRN g (fun x y => h₀ (Fin.cons x y)) (fun x y => h₁ (Fin.cons x y)) f) :
    CircuitFamilyComputes Unbounded.interpretation D.C (fun v => f (v 0) (Fin.tail v)) := by
  intro n v hv
  let x := v 0
  let y : Fin p → ℕ := Fin.tail v
  have hv_eq : v = Fin.cons x y := (Fin.cons_self_tail v).symm
  have hx_le : ell x ≤ n := (ell_le_inputMaxEll v 0).trans hv
  have hy_le : inputMaxEll y ≤ n := by
    rw [inputMaxEll_eq_sup]
    exact Finset.sup_le fun i _ => (ell_le_inputMaxEll v i.succ).trans hv
  let inp : BitString ((p + 1) * n) := encodeTupleBits n (Fin.cons x y)
  have hEvalEq : ∀ {a b : ℕ} {ha : a < D.S n} {hb : b < D.S n}, a = b →
      (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp ⟨a, ha⟩ =
      (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp ⟨b, hb⟩ :=
    fun h => by subst h; rfl
  have heval : (D.C n).eval Unbounded.interpretation (encodeTupleBits n v) =
      fun j : Fin (D.outLen n) => (f x y).testBit j.val := by
    rw [hv_eq]; funext j
    change (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp ⟨D.b8 n + j.val, _⟩ =
      (f x y).testBit j.val
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    dsimp only [Line.mapWires, linesF]
    rw [dite_eq_right (by dsimp [b8, b7, b6, b5, b4, b3]; omega),
      dite_eq_right (by dsimp [b8, b7, b6, b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [b8, b7, b6, b5, b4]; omega),
      dite_eq_right (by dsimp [b8, b7, b6, b5]; omega),
      dite_eq_right (by dsimp [b8, b7, b6]; omega),
      dite_eq_right (by dsimp [b8, b7]; omega),
      dite_eq_right (by dsimp [b8]; omega),
      dite_eq_right (by omega)]
    dsimp only; rw [Unbounded.interpretation_or]
    simp only [Function.comp_apply, Nat.add_sub_cancel_left]
    have hBlk7 : ∀ L : Fin (n + 1),
        (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨D.b7 n + j.val * (n + 1) + L.val, by
            have hmul : (j.val + 1) * (n + 1) ≤ D.outLen n * (n + 1) :=
              Nat.mul_le_mul_right _ j.isLt
            rw [Nat.succ_mul] at hmul; dsimp [S, b8]; omega⟩) =
          (decide (ell x = L.val) &&
            if j.val < L.val then
              if x.testBit j.val then (h₁ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
              else (h₀ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
            else (g y).testBit (j.val - L.val)) := by
      intro L
      have hdiv : (D.b7 n + j.val * (n + 1) + L.val - D.b7 n) / (n + 1) = j.val := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
          Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt L.isLt, add_zero]
      have hmod : (D.b7 n + j.val * (n + 1) + L.val - D.b7 n) % (n + 1) = L.val := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm,
          Nat.mul_add_mod, Nat.mod_eq_of_lt L.isLt]
      change (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp
        ⟨D.b7 n + j.val * (n + 1) + L.val, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF]
      rw [dite_eq_right (by dsimp [b7, b6, b5, b4, b3]; omega),
        dite_eq_right (by dsimp [b7, b6, b5, b4, b3, b2]; omega),
        dite_eq_right (by dsimp [b7, b6, b5, b4]; omega),
        dite_eq_right (by dsimp [b7, b6, b5]; omega),
        dite_eq_right (by dsimp [b7, b6]; omega),
        dite_eq_right (by dsimp [b7]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by
          have hmul : (j.val + 1) * (n + 1) ≤ D.outLen n * (n + 1) :=
        Nat.mul_le_mul_right _ j.isLt
          rw [Nat.succ_mul] at hmul; dsimp [b8]; omega)]
      dsimp only; rw [Unbounded.interpretation_and]
      have h0_eq : (mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp
          ⟨D.b2 n + (D.b7 n + j.val * (n + 1) + L.val - D.b7 n) % (n + 1), by
            rw [hmod]; dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩ =
          decide (ell x = L.val) := by
        rw [hEvalEq (show D.b2 n + (D.b7 n + j.val * (n + 1) + L.val - D.b7 n) % (n + 1) =
          D.b2 n + L.val by rw [hmod])]
        exact D.g2_val n x y hx_le L.val (Nat.lt_succ_iff.mp L.isLt)
      have h1_eq : Wire.elim inp
          ((mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp)
          (wireCastLE (by
            have hmul : (j.val + 1) * (n + 1) ≤ D.outLen n * (n + 1) :=
              Nat.mul_le_mul_right _ j.isLt
            rw [Nat.succ_mul] at hmul; dsimp [S, b8]; omega)
            (if hjl : (D.b7 n + j.val * (n + 1) + L.val - D.b7 n) / (n + 1) <
                (D.b7 n + j.val * (n + 1) + L.val - D.b7 n) % (n + 1) then
              (.gate ⟨D.b6 n + 3 * ((D.b7 n + j.val * (n + 1) + L.val - D.b7 n) / (n + 1)) + 2, by
                rw [hdiv, hmod] at hjl; rw [hdiv]; dsimp [b7]; omega⟩ :
                Wire ((p + 1) * n) (D.b7 n + j.val * (n + 1) + L.val))
            else if hgl : (D.b7 n + j.val * (n + 1) + L.val - D.b7 n) / (n + 1) -
                (D.b7 n + j.val * (n + 1) + L.val - D.b7 n) % (n + 1) < D.outG n then
              wireCastLE (by dsimp [b7, b6, b5]; omega)
                (D.outGW n ((D.b7 n + j.val * (n + 1) + L.val - D.b7 n) / (n + 1) -
                  (D.b7 n + j.val * (n + 1) + L.val - D.b7 n) % (n + 1)) hgl)
            else .gate ⟨0, by dsimp [b7, b6, b5, b4, b3]; omega⟩)) =
          if j.val < L.val then
            if x.testBit j.val then (h₁ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
            else (h₀ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
          else (g y).testBit (j.val - L.val) := by
        by_cases hjl : j.val < L.val
        · rw [dite_eq_left (by rw [hdiv, hmod]; exact hjl), ite_eq_left hjl]
          simp only [wireCastLE_gate, Wire.elim]
          rw [hEvalEq
            (show D.b6 n + 3 * ((D.b7 n + j.val * (n + 1) + L.val - D.b7 n) / (n + 1)) + 2 =
            D.b6 n + 3 * j.val + 2 by rw [hdiv])]
          exact D.blk6_val hc0 hc1 n x y hx_le hy_le j.val (by have := L.isLt; omega)
        · rw [dite_eq_right (by rw [hdiv, hmod]; exact hjl), ite_eq_right hjl]
          by_cases hgl : j.val - L.val < D.outG n
          · rw [dite_eq_left (by rw [hdiv, hmod]; exact hgl), wireCastLE_comp]
            have hstep : ∀ (rv : ℕ) (hrv : rv < D.outG n), rv = j.val - L.val →
                (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
                  (wireCastLE (by dsimp [S, b8, b7, b6, b5]; omega) (D.outGW n rv hrv)) =
                  (g y).testBit (j.val - L.val) := by
              intro rv hrv h; subst h; exact D.outG_val hcg n x y hy_le (j.val - L.val) hrv
            exact hstep _ _ (by rw [hdiv, hmod])
          · rw [dite_eq_right (by rw [hdiv, hmod]; exact hgl)]
            rw [← hcg n y hy_le, decodeBitsNat_testBit, dite_eq_right hgl]
            exact (D.hG0 n inp).1
      simp only [Fin.forall_fin_two, Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one,
        Nat.one_ne_zero]
      rw [show Wire.elim inp ((mkProgram (D.S n) (D.linesF n)).eval Unbounded.interpretation inp)
          (wireCastLE _ (.gate ⟨D.b2 n + _, _⟩)) = decide (ell x = L.val) from h0_eq, h1_eq]
      cases decide (ell x = L.val) <;>
        cases (if j.val < L.val then
            if x.testBit j.val then (h₁ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
            else (h₀ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
          else (g y).testBit (j.val - L.val)) <;> rfl
    have hiff : (∃ L : Fin (n + 1),
        (mkProgram (D.S n) (D.linesF n)).trace Unbounded.interpretation inp
          (.gate ⟨D.b7 n + j.val * (n + 1) + L.val, by
            have hmul : (j.val + 1) * (n + 1) ≤ D.outLen n * (n + 1) :=
              Nat.mul_le_mul_right _ j.isLt
            rw [Nat.succ_mul] at hmul; dsimp [S, b8]; omega⟩) = true) ↔
        (f x y).testBit j.val = true := by
      constructor
      · rintro ⟨L, hL⟩
        rw [hBlk7 L, Bool.and_eq_true, decide_eq_true_eq] at hL
        rw [isCRN_testBit hcrn, hL.1]; exact hL.2
      · intro htb
        refine ⟨⟨ell x, Nat.lt_succ_of_le hx_le⟩, ?_⟩
        rw [hBlk7 ⟨ell x, _⟩, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨rfl, by rwa [isCRN_testBit hcrn] at htb⟩
    cases hb : (f x y).testBit j.val
    · exact decide_eq_false fun h => by
        have h1 : (f x y).testBit j.val = true := hiff.mp h
        rw [h1] at hb; simp at hb
    · exact decide_eq_true (hiff.mpr hb)
  rw [heval]
  have hell_le : ell (f x y) ≤ D.outLen n := by
    have hgy_le : ell (g y) ≤ D.outG n := by
      rw [← hcg n y hy_le]; exact ell_decodeBitsNat_le _
    have hf_le := ell_crn_le hcrn x y
    dsimp [outLen]; omega
  exact decodeBitsNat_testBit_eq hell_le

end NonUnifCRN

public section

/-- `NonUniformFAC0` is closed under concatenation recursion on notation (`CRN`). -/
theorem crn_mem_NonUniformFAC0 {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ} {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ NonUniformFAC0 p) (hh0 : h₀ ∈ NonUniformFAC0 (p + 1))
    (hh1 : h₁ ∈ NonUniformFAC0 (p + 1))
    (hcrn : IsCRN g (fun x y => h₀ (Fin.cons x y)) (fun x y => h₁ (Fin.cons x y)) f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ NonUniformFAC0 (p + 1) := by
  classical
  rcases hg with ⟨dg, Kg, outG, Cg, hdg, hsg, hog, hcg⟩
  rcases hh0 with ⟨d0, K0, out0, C0, hd0, hs0, ho0, hc0⟩
  rcases hh1 with ⟨d1, K1, out1, C1, hd1, hs1, ho1, hc1⟩
  let D : NonUnifCRN p :=
    ⟨dg, Kg, outG, Cg, hdg, hsg, hog, d0, K0, out0, C0, hd0, hs0, ho0,
      d1, K1, out1, C1, hd1, hs1, ho1⟩
  exact ⟨D.D0 + 4, D.K', D.outLen, D.C, D.depth_le, D.size_le, D.outLen_le,
    D.computes hcg hc0 hc1 hcrn⟩

/-- If every oracle function in `O` lies in `NonUniformFAC0`, then every function in `ACDLRel O`
lies in `NonUniformFAC0`. -/
theorem acdlRel_subset_NonUniformFAC0 {O : FuncClass} (hO : FuncClassSub O NonUniformFAC0) :
    FuncClassSub (ACDLRel O) NonUniformFAC0 := by
  have H_clote : HasCloteA0Core (unionBase cloteA0Base O) { hasCRN := true } :=
    ⟨fun _ => Set.subset_union_left, rfl⟩
  have hsub_acdl := H_clote.acdlFamily_subset
    (S' := { hasODE2 := true, hasODE3 := true })
    (fun p => match p with | 2 => Set.subset_union_left | 0 | 1 | _ + 3 => Set.Subset.rfl)
    rfl rfl rfl
  have hrel_to_clote : ∀ {p} {f : (Fin p → ℕ) → ℕ},
      Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true } f →
      Generated (unionBase cloteA0Base O) { hasCRN := true } f := by
    intro p f hf
    induction hf with
    | @basic p f h =>
      rcases h with h0 | h1
      · exact hsub_acdl p (.basic h0)
      · exact .basic (Or.inr h1)
    | proj i => exact .proj i
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | crn h => simp at h
    | ode1 h => simp at h
    | ode2 _ _ _ _ his ihg ihk ihh => exact H_clote.of_lenODE2 ihg ihk ihh his
    | wkOde2 h => simp at h
    | ode3 _ _ his ihg => exact H_clote.of_lenODE3 ihg his
    | ode4 h => simp at h
    | ode2Star h => simp at h
    | ode1Star h => simp at h
  intro p f hf
  have hcl := hrel_to_clote hf
  clear hf
  induction hcl with
  | @basic p f h =>
    rcases h with h0 | h1
    · exact linearFAC0_subset_NonUniformFAC0 p (cloteA0_subset_LinearFAC0 p (.basic h0))
    · exact hO p h1
  | proj i => exact linearFAC0_subset_NonUniformFAC0 _ (proj_mem_LinearCircClass _ _ _ i)
  | comp _ _ ihf ihg => exact comp_mem_NonUniformFAC0 ihf ihg
  | crn _ _ _ _ his ihg ih0 ih1 => exact crn_mem_NonUniformFAC0 ihg ih0 ih1 his
  | ode1 h => simp at h
  | ode2 h => simp at h
  | wkOde2 h => simp at h
  | ode3 h => simp at h
  | ode4 h => simp at h
  | ode2Star h => simp at h
  | ode1Star h => simp at h


end

end Papers.arxiv_2508_19392
