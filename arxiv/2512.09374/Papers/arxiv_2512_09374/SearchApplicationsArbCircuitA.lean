module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.SearchApplicationsArbDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Logspace-Uniform `TC¹` Circuit for Weighted Spanning Arborescence Decision

Constructs the 8-stage logspace-uniform `LayeredBlock` (`arbCircuitUniform cW`) deciding weighted
spanning in-arborescence queries on polynomially weighted digraphs (`WeightedDigraphInst cW`) via
Tutte's directed matrix-tree theorem and `parBerkUniform`, plus the 1-layer arc-reversing wrapper
`arbOutCircuitUniform cW` for out-arborescences. Semantic evaluation and Corollary `cor:srchalgos`
(Part 3) are proved in `SearchApplicationsArb`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 1. Query-Length Parameter Functions, Offsets, and Polynomial/Log Bounds -/

section ArbCircuitParams

/-- Vertex count recovered from weighted-query bitstring length `L`. -/
@[expose] def arbVL (cW L : ℕ) : ℕ := strictMonoFloor (arbQLen0 cW) L

theorem arbVL_eq (cW L : ℕ) : arbVL cW L = strictMonoFloor (arbQLen0 cW) L := rfl

/-- Input arc-weight bit width recovered from query length `L`. -/
@[expose] def arbBInL (cW L : ℕ) : ℕ := arbInBits cW (arbVL cW L)

theorem arbBInL_eq (cW L : ℕ) : arbBInL cW L = arbInBits cW (arbVL cW L) := rfl

/-- Query weight bit width `srchBFn (V^2) bIn` recovered from query length `L`. -/
@[expose] def arbBWL (cW L : ℕ) : ℕ := srchBFn (arbVL cW L * arbVL cW L) (arbBInL cW L)

theorem arbBWL_eq (cW L : ℕ) : arbBWL cW L = srchBFn (arbVL cW L * arbVL cW L) (arbBInL cW L) := rfl

/-- Weight-value range `B = 2^bW` recovered from query length `L`. -/
@[expose] def arbBL (cW L : ℕ) : ℕ := 2 ^ arbBWL cW L

theorem arbBL_eq (cW L : ℕ) : arbBL cW L = 2 ^ arbBWL cW L := rfl

/-- Chebyshev small-prime bound `arbPrimeBound V` recovered from query length `L`. -/
@[expose] def arbPmaxL (cW L : ℕ) : ℕ := arbPrimeBound (arbVL cW L)

theorem arbPmaxL_eq (cW L : ℕ) : arbPmaxL cW L = arbPrimeBound (arbVL cW L) := rfl

/-- Reduced Laplacian dimension `s = V - 1`. -/
@[expose] def arbSL (cW L : ℕ) : ℕ := arbVL cW L - 1

theorem arbSL_eq (cW L : ℕ) : arbSL cW L = arbVL cW L - 1 := rfl

/-- Polynomial truncation degree `D = B - 1` (so `D + 1 = B`). -/
@[expose] def arbDL (cW L : ℕ) : ℕ := arbBL cW L - 1

theorem arbDL_eq (cW L : ℕ) : arbDL cW L = arbBL cW L - 1 := rfl

/-- Prime-range width `max Pmax 2`. -/
@[expose] def arbP2L (cW L : ℕ) : ℕ := max (arbPmaxL cW L) 2

theorem arbP2L_eq (cW L : ℕ) : arbP2L cW L = max (arbPmaxL cW L) 2 := rfl

/-- Per-prime copy width of `parBerkBlock`. -/
@[expose] def arbCopyWL (cW L : ℕ) : ℕ :=
  parBerkCopyW (arbPmaxL cW L) (arbSL cW L) (arbDL cW L)

theorem arbCopyWL_eq (cW L : ℕ) :
    arbCopyWL cW L = parBerkCopyW (arbPmaxL cW L) (arbSL cW L) (arbDL cW L) := rfl

/-- Total width of `parBerkBlock (B + 1) Pmax s D`. -/
@[expose] def arbPBWL (cW L : ℕ) : ℕ :=
  parBerkWidth (arbBL cW L + 1) (arbPmaxL cW L) (arbSL cW L) (arbDL cW L)

theorem arbPBWL_eq (cW L : ℕ) :
    arbPBWL cW L = parBerkWidth (arbBL cW L + 1) (arbPmaxL cW L) (arbSL cW L) (arbDL cW L) := rfl

/-- Instance prefix length `arbInstLen cW V`. -/
@[expose] def arbNInstL (cW L : ℕ) : ℕ := arbInstLen cW (arbVL cW L)

theorem arbNInstL_eq (cW L : ℕ) : arbNInstL cW L = arbInstLen cW (arbVL cW L) := rfl

/-- Threshold bit offset `nInst + V^2 * bW` inside a weighted query. -/
@[expose] def arbOffTL (cW L : ℕ) : ℕ :=
  arbNInstL cW L + arbVL cW L * arbVL cW L * arbBWL cW L

theorem arbOffTL_eq (cW L : ℕ) :
    arbOffTL cW L = arbNInstL cW L + arbVL cW L * arbVL cW L * arbBWL cW L := rfl

-- Layer 1 offsets: `[0, V^2*B)` arcEq, `[off1T, off1T+B)` thrEq, `[off1R, off1R+V)` rootCopy,
-- `off1RGe` rootGe1, `off1RLe` rootLe1.
/-- Wire-layout offset `arbOff1T` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbOff1T (cW L : ℕ) : ℕ := arbVL cW L * arbVL cW L * arbBL cW L

theorem arbOff1T_eq (cW L : ℕ) : arbOff1T cW L = arbVL cW L * arbVL cW L * arbBL cW L := rfl
/-- Wire-layout offset `arbOff1R` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbOff1R (cW L : ℕ) : ℕ := arbOff1T cW L + arbBL cW L

theorem arbOff1R_eq (cW L : ℕ) : arbOff1R cW L = arbOff1T cW L + arbBL cW L := rfl
/-- Wire-layout offset `arbOff1RGe` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbOff1RGe (cW L : ℕ) : ℕ := arbOff1R cW L + arbVL cW L

theorem arbOff1RGe_eq (cW L : ℕ) : arbOff1RGe cW L = arbOff1R cW L + arbVL cW L := rfl
/-- Wire-layout offset `arbOff1RLe` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbOff1RLe (cW L : ℕ) : ℕ := arbOff1RGe cW L + 1

theorem arbOff1RLe_eq (cW L : ℕ) : arbOff1RLe cW L = arbOff1RGe cW L + 1 := rfl
/-- Wire-layout offset `arbL1End` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbL1End (cW L : ℕ) : ℕ := arbOff1RLe cW L + 1

theorem arbL1End_eq (cW L : ℕ) : arbL1End cW L = arbOff1RLe cW L + 1 := rfl

-- Layer 2 offsets: `[0, B)` thrLe, `B` validRoot, `[off2Ge, off2Le)` degGe,
-- `[off2Le, off2Arc)` degLe, `[off2Arc, off2Root)` arcEq copy, `[off2Root, L2End)` rootCopy.
/-- Wire-layout offset `arbOff2Ge` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbOff2Ge (cW L : ℕ) : ℕ := arbBL cW L + 1

theorem arbOff2Ge_eq (cW L : ℕ) : arbOff2Ge cW L = arbBL cW L + 1 := rfl
/-- Wire-layout offset `arbOff2Le` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbOff2Le (cW L : ℕ) : ℕ := arbOff2Ge cW L + arbVL cW L * arbBL cW L * arbVL cW L

theorem arbOff2Le_eq (cW L : ℕ) :
    arbOff2Le cW L = arbOff2Ge cW L + arbVL cW L * arbBL cW L * arbVL cW L := rfl
/-- Wire-layout offset `arbOff2Arc` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbOff2Arc (cW L : ℕ) : ℕ := arbOff2Le cW L + arbVL cW L * arbBL cW L * arbVL cW L

theorem arbOff2Arc_eq (cW L : ℕ) :
    arbOff2Arc cW L = arbOff2Le cW L + arbVL cW L * arbBL cW L * arbVL cW L := rfl
/-- Wire-layout offset `arbOff2Root` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbOff2Root (cW L : ℕ) : ℕ := arbOff2Arc cW L + arbVL cW L * arbVL cW L * arbBL cW L

theorem arbOff2Root_eq (cW L : ℕ) :
    arbOff2Root cW L = arbOff2Arc cW L + arbVL cW L * arbVL cW L * arbBL cW L := rfl
/-- Wire-layout offset `arbL2End` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbL2End (cW L : ℕ) : ℕ := arbOff2Root cW L + arbVL cW L

theorem arbL2End_eq (cW L : ℕ) : arbL2End cW L = arbOff2Root cW L + arbVL cW L := rfl

-- Layer 3 offsets: `[0, B+1)` carry, `[off3Off, off3Diag)` rOff, `[off3Diag, L3End)` rDiag.
/-- Wire-layout offset `arbOff3Off` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbOff3Off (cW L : ℕ) : ℕ := arbBL cW L + 1

theorem arbOff3Off_eq (cW L : ℕ) : arbOff3Off cW L = arbBL cW L + 1 := rfl
/-- Wire-layout offset `arbOff3Diag` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbOff3Diag (cW L : ℕ) : ℕ :=
  arbOff3Off cW L + arbVL cW L * arbSL cW L * arbSL cW L * arbBL cW L

theorem arbOff3Diag_eq (cW L : ℕ) :
    arbOff3Diag cW L = arbOff3Off cW L + arbVL cW L * arbSL cW L * arbSL cW L * arbBL cW L := rfl
/-- Wire-layout offset `arbL3End` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbL3End (cW L : ℕ) : ℕ :=
  arbOff3Diag cW L + arbVL cW L * arbSL cW L * arbBL cW L * arbVL cW L

theorem arbL3End_eq (cW L : ℕ) :
    arbL3End cW L = arbOff3Diag cW L + arbVL cW L * arbSL cW L * arbBL cW L * arbVL cW L := rfl

-- Layer 6 end: wire `0` carries `validRoot`, wires `1 .. L6End - 1` hold `nzHit[p, d, c]`.
/-- Wire-layout offset `arbL6End` for the directed arborescence `TC^1` circuit. -/
@[expose] def arbL6End (cW L : ℕ) : ℕ :=
  1 + (arbPmaxL cW L + 1) * arbBL cW L * arbP2L cW L

theorem arbL6End_eq (cW L : ℕ) :
    arbL6End cW L = 1 + (arbPmaxL cW L + 1) * arbBL cW L * arbP2L cW L := rfl

/-- Uniform wire width across all layers of `arbCircuitUniform cW`. -/
@[expose] def arbWtot (cW L : ℕ) : ℕ :=
  max (2 * L + 1) (max (arbL1End cW L) (max (arbL2End cW L)
    (max (arbL3End cW L) (max (arbPBWL cW L) (arbL6End cW L)))))

theorem arbWtot_eq (cW L : ℕ) :
    arbWtot cW L =
      max (2 * L + 1) (max (arbL1End cW L) (max (arbL2End cW L)
        (max (arbL3End cW L) (max (arbPBWL cW L) (arbL6End cW L))))) := rfl

theorem arbVL_le (cW L : ℕ) : arbVL cW L ≤ L :=
  strictMonoFloor_le (arbQLen0_strictMono cW) (arbQLen0_zero cW) L

theorem arbBL_pos (cW L : ℕ) : 0 < arbBL cW L := Nat.two_pow_pos _

theorem arbDL_add_one (cW L : ℕ) : arbDL cW L + 1 = arbBL cW L := by
  unfold arbDL; have := arbBL_pos cW L; omega

theorem arbBWL_ge_three (cW L : ℕ) : 3 ≤ arbBWL cW L := by
  unfold arbBWL; dsimp only [srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq]; omega

theorem arbWtot_pos (cW L : ℕ) : 0 < arbWtot cW L := by
  unfold arbWtot; omega

theorem arbPBWL_le_arbWtot (cW L : ℕ) : arbPBWL cW L ≤ arbWtot cW L := by
  unfold arbWtot; omega

theorem arbCopyWL_pos (cW L : ℕ) : 0 < arbCopyWL cW L := by
  unfold arbCopyWL; dsimp only [parBerkCopyW_eq]; dsimp only [berkDetWidth_eq, berkW2_eq,
    immWidth_eq]; omega

theorem arbBWL_le_log2 (cW L : ℕ) :
    arbBWL cW L ≤ (2 * cW + 16) * (Nat.log2 L + 1) := by
  have hV : arbVL cW L ≤ L := arbVL_le cW L
  have hL1 : L + 1 ≤ 2 ^ (Nat.log2 L + 1) := Nat.succ_le_of_lt Nat.lt_log2_self
  have hsq : arbVL cW L * arbVL cW L + 1 < 2 ^ (2 * (Nat.log2 L + 1) + 1) := by
    have h1 : arbVL cW L * arbVL cW L + 1 ≤ (L + 1) ^ 2 := by nlinarith
    have h2 : (L + 1) ^ 2 ≤ (2 ^ (Nat.log2 L + 1)) ^ 2 := Nat.pow_le_pow_left hL1 2
    rw [← pow_mul, mul_comm (Nat.log2 L + 1) 2] at h2
    have h3 : 2 ^ (2 * (Nat.log2 L + 1)) < 2 ^ (2 * (Nat.log2 L + 1) + 1) :=
      Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
    omega
  have hlog_sq : Nat.log2 (arbVL cW L * arbVL cW L + 1) < 2 * (Nat.log2 L + 1) + 1 :=
    (Nat.log2_lt (by omega)).mpr hsq
  have hlog_v : Nat.log2 (arbVL cW L + 1) < Nat.log2 L + 2 := by
    have h1 : arbVL cW L + 1 < 2 ^ (Nat.log2 L + 2) := by
      have hlt : 2 ^ (Nat.log2 L + 1) < 2 ^ (Nat.log2 L + 2) :=
        Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      omega
    exact (Nat.log2_lt (by omega)).mpr h1
  unfold arbBWL arbBInL; dsimp only [arbInBits_eq, srchBFn_eq, srchEHi_eq, srchBShift_eq,
    srchBCat_eq, srchBIdx_eq]
  have hmul : cW * (Nat.log2 (arbVL cW L + 1) + 1) ≤ cW * (2 * (Nat.log2 L + 1)) :=
    Nat.mul_le_mul_left cW (by omega)
  nlinarith

theorem arbBWL_inO_encNat (cW : ℕ) : arbBWL cW ≼ (fun L => (encNat L).length) := by
  refine ⟨2 * cW + 16, fun L => ?_⟩
  have h1 := arbBWL_le_log2 cW L
  have h2 := nat_log2_le_of_le_pow_size L
  nlinarith

theorem arbBerkLog_inO_encNat (cW : ℕ) :
    (fun L => berkLog (arbSL cW L)) ≼ (fun L => (encNat L).length) := by
  refine ⟨4, fun L => ?_⟩
  have hV : arbVL cW L ≤ L := arbVL_le cW L
  have h1 : arbSL cW L + 2 ≤ L + 2 := by unfold arbSL; omega
  have h2 := nat_log2_le_of_le_pow_size (L + 2)
  have h3 : (encNat (L + 2)).length ≤ (encNat L).length + 2 := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    have hlt : L + 2 < 2 ^ (L.size + 2) := by
      have := Nat.lt_size_self L
      have hpow : 1 ≤ 2 ^ L.size := Nat.one_le_two_pow
      rw [pow_add]; nlinarith
    exact Nat.size_le.mpr hlt
  have h4 := ComputableInSpace.nat_log2_mono h1
  dsimp only; dsimp only [berkLog_eq]; omega

theorem arbBL_poly_bound (cW L : ℕ) :
    arbBL cW L ≤ 64 * 2 ^ cW * (L + 1) ^ (cW + 6) := by
  have hV : arbVL cW L ≤ L := arbVL_le cW L
  have h1 := two_pow_srchBFn_le (arbVL cW L * arbVL cW L) (arbBInL cW L)
  have h2 : (arbVL cW L * arbVL cW L + 1) ^ 3 ≤ (L + 1) ^ 6 := by
    have hsq : arbVL cW L * arbVL cW L + 1 ≤ (L + 1) ^ 2 := by nlinarith
    calc (arbVL cW L * arbVL cW L + 1) ^ 3 ≤ ((L + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hsq 3
      _ = (L + 1) ^ 6 := by rw [← pow_mul]
  have h3 : 2 ^ arbBInL cW L ≤ 2 ^ cW * (L + 1) ^ cW := by
    have ha := two_pow_mul_log2_le cW (arbVL cW L)
    have hb : (2 * (arbVL cW L + 1)) ^ cW ≤ (2 * (L + 1)) ^ cW :=
      Nat.pow_le_pow_left (by omega) cW
    calc 2 ^ arbBInL cW L ≤ (2 * (arbVL cW L + 1)) ^ cW := ha
      _ ≤ (2 * (L + 1)) ^ cW := hb
      _ = 2 ^ cW * (L + 1) ^ cW := mul_pow 2 (L + 1) cW
  calc arbBL cW L ≤ 64 * (arbVL cW L * arbVL cW L + 1) ^ 3 * 2 ^ arbBInL cW L := h1
    _ ≤ 64 * (L + 1) ^ 6 * (2 ^ cW * (L + 1) ^ cW) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 64 h2) h3
    _ = 64 * 2 ^ cW * (L + 1) ^ (cW + 6) := by rw [pow_add]; ring

theorem arbPmaxL_poly_bound (cW L : ℕ) :
    arbPmaxL cW L ≤ 2 * (32 * (L + 1) ^ 2) ^ 4 := by
  have hV : arbVL cW L ≤ L := arbVL_le cW L
  have hlog : Nat.log2 (arbVL cW L) ≤ L := (Nat.log2_le_self _).trans hV
  have hbase : arbVL cW L * (Nat.log2 (arbVL cW L) + 1) + 1 + 0 + 30 ≤ 32 * (L + 1) ^ 2 := by
    have h1 : arbVL cW L * (Nat.log2 (arbVL cW L) + 1) ≤ L * (L + 1) :=
      Nat.mul_le_mul hV (by omega)
    nlinarith
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 4)

theorem arbWtot_poly_bound (cW : ℕ) : ∃ pW : Polynomial ℕ, ∀ L, arbWtot cW L ≤ pW.eval L := by
  let dB := cW + 6
  let deg := 3 * dB + 30
  have hM_ex : ∃ M : ℕ, 10 ≤ M ∧ 64 * 2 ^ cW ≤ M ∧ 2097152 + 3 ≤ M :=
    ⟨64 * 2 ^ cW + 2097152 + 10, by omega, by omega, by omega⟩
  obtain ⟨M, hM10, hCB_le, hCP_le⟩ := hM_ex
  refine ⟨Polynomial.C (1000 * M ^ 6) * (Polynomial.X + Polynomial.C 1) ^ deg, fun L => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X]
  set N := L + 1
  have hN1 : 1 ≤ N := Nat.succ_pos L
  have hM1 : 1 ≤ M := by omega
  have hpow_le : ∀ {a b : ℕ}, a ≤ b → N ^ a ≤ N ^ b := fun h => Nat.pow_le_pow_right hN1 h
  have hMpow_le : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => Nat.pow_le_pow_right hM1 h
  have hV : arbVL cW L ≤ N := (arbVL_le cW L).trans (Nat.le_succ L)
  have hS : arbSL cW L ≤ N := by unfold arbSL; omega
  have hB : arbBL cW L ≤ M * N ^ dB :=
    (arbBL_poly_bound cW L).trans (Nat.mul_le_mul_right _ hCB_le)
  have hD1 : arbDL cW L + 1 ≤ M * N ^ dB := by rw [arbDL_add_one]; exact hB
  have hP : arbPmaxL cW L ≤ 2097152 * N ^ 8 := by
    have h1 := arbPmaxL_poly_bound cW L
    have h2 : 2 * (32 * N ^ 2) ^ 4 = 2097152 * N ^ 8 := by
      rw [mul_pow, ← pow_mul, ← mul_assoc]; rfl
    exact h2 ▸ h1
  have hP1 : arbPmaxL cW L + 1 ≤ M * N ^ 8 := by
    have hN8 : 1 ≤ N ^ 8 := Nat.one_le_pow 8 N hN1
    have hmul : (2097152 + 1) * N ^ 8 ≤ M * N ^ 8 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hmul; omega
  have hP2_1 : arbP2L cW L + 1 ≤ M * N ^ 8 := by
    unfold arbP2L
    have hN8 : 1 ≤ N ^ 8 := Nat.one_le_pow 8 N hN1
    have h3 : 3 ≤ M * N ^ 8 := by
      have := Nat.mul_le_mul (show 3 ≤ M by omega) hN8; omega
    rcases le_total (arbPmaxL cW L) 2 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; exact hP1
  set U := M ^ 6 * N ^ deg
  have hUnit : ∀ {a b : ℕ}, a ≤ 6 → b ≤ deg → M ^ a * N ^ b ≤ U := fun ha hb =>
    Nat.mul_le_mul (hMpow_le ha) (hpow_le hb)
  have h1D : 1 ≤ U := Nat.mul_pos (Nat.one_le_pow 6 M hM1) (Nat.one_le_pow deg N hN1)
  have hNle : N ≤ U := by
    calc N = 1 * N ^ 1 := by simp
      _ ≤ M ^ 6 * N ^ deg := Nat.mul_le_mul (Nat.one_le_pow 6 M hM1) (hpow_le (by omega))
  have h2L : 2 * L + 1 ≤ 1000 * U := by omega
  have hV2B : arbVL cW L * arbVL cW L * arbBL cW L ≤ U := by
    calc _ ≤ N * N * (M * N ^ dB) := Nat.mul_le_mul (Nat.mul_le_mul hV hV) hB
      _ = M ^ 1 * N ^ (dB + 2) := by rw [pow_one, pow_add N dB 2]; ring
      _ ≤ U := hUnit (by omega) (by omega)
  have hV3B : arbVL cW L * arbSL cW L * arbSL cW L * arbBL cW L ≤ U := by
    calc _ ≤ N * N * N * (M * N ^ dB) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hV hS) hS) hB
      _ = M ^ 1 * N ^ (dB + 3) := by rw [pow_one, pow_add N dB 3]; ring
      _ ≤ U := hUnit (by omega) (by omega)
  have hV2BV : arbVL cW L * arbBL cW L * arbVL cW L ≤ U := by
    calc _ ≤ N * (M * N ^ dB) * N := Nat.mul_le_mul (Nat.mul_le_mul hV hB) hV
      _ = M ^ 1 * N ^ (dB + 2) := by rw [pow_one, pow_add N dB 2]; ring
      _ ≤ U := hUnit (by omega) (by omega)
  have hVSBV : arbVL cW L * arbSL cW L * arbBL cW L * arbVL cW L ≤ U := by
    calc _ ≤ N * N * (M * N ^ dB) * N :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hV hS) hB) hV
      _ = M ^ 1 * N ^ (dB + 3) := by rw [pow_one, pow_add N dB 3]; ring
      _ ≤ U := hUnit (by omega) (by omega)
  have hBle : arbBL cW L ≤ U :=
    hB.trans (by simpa [pow_one] using hUnit (a := 1) (b := dB) (by omega) (by omega))
  have hVle : arbVL cW L ≤ U := hV.trans hNle
  have hL1 : arbL1End cW L ≤ 1000 * U := by
    unfold arbL1End arbOff1RLe arbOff1RGe arbOff1R arbOff1T; omega
  have hL2 : arbL2End cW L ≤ 1000 * U := by
    unfold arbL2End arbOff2Root arbOff2Arc arbOff2Le arbOff2Ge; omega
  have hL3 : arbL3End cW L ≤ 1000 * U := by
    unfold arbL3End arbOff3Diag arbOff3Off; omega
  have hL6 : arbL6End cW L ≤ 1000 * U := by
    unfold arbL6End
    have hm : (arbPmaxL cW L + 1) * arbBL cW L * arbP2L cW L ≤ M ^ 3 * N ^ (dB + 16) := by
      calc _ ≤ (M * N ^ 8) * (M * N ^ dB) * (M * N ^ 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul hP1 hB) (by omega)
        _ = M ^ 3 * N ^ (dB + 16) := by
            rw [show dB + 16 = 8 + dB + 8 by omega, pow_add N (8 + dB) 8, pow_add N 8 dB]; ring
    have hle := hm.trans (hUnit (by omega) (by omega))
    omega
  have hCopy : arbCopyWL cW L ≤ 651 * (M ^ 5 * N ^ (3 * dB + 22)) := by
    have hbw := berkDetWidth_le (arbP2L cW L) (arbSL cW L) (arbDL cW L)
    set U1 := M * N ^ (dB + 1)
    have hN2 : (arbSL cW L + 1) * (arbDL cW L + 1) + 1 ≤ 3 * U1 := by
      have h1 : (arbSL cW L + 1) * (arbDL cW L + 1) ≤ (2 * N) * (M * N ^ dB) :=
        Nat.mul_le_mul (by omega) hD1
      have h2 : (2 * N) * (M * N ^ dB) = 2 * U1 := by dsimp only [U1]; rw [pow_succ' N dB]; ring
      have h3 : 1 ≤ U1 := Nat.mul_pos hM1 (Nat.one_le_pow _ N hN1)
      omega
    have hN2c : ((arbSL cW L + 1) * (arbDL cW L + 1) + 1) ^ 3 ≤ 27 * M ^ 3 * N ^ (3 * dB + 3) := by
      calc _ ≤ (3 * U1) ^ 3 := Nat.pow_le_pow_left hN2 3
        _ = 27 * M ^ 3 * N ^ (3 * dB + 3) := by
            dsimp only [U1]; rw [mul_pow, mul_pow, ← pow_mul]; ring
    have hP2sq : (arbP2L cW L + 1) ^ 2 ≤ M ^ 2 * N ^ 16 := by
      calc _ ≤ (M * N ^ 8) ^ 2 := Nat.pow_le_pow_left hP2_1 2
        _ = M ^ 2 * N ^ 16 := by rw [mul_pow, ← pow_mul]
    set U5a := M ^ 5 * N ^ (3 * dB + 20)
    have hterm1 : 4 * (arbSL cW L + 2) * ((arbSL cW L + 1) * (arbDL cW L + 1) + 1) ^ 3 *
        (arbP2L cW L + 1) ^ 2 + 1 ≤ 325 * U5a := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega : arbSL cW L + 2 ≤
        3 * N)) hN2c) hP2sq
      have heq : 4 * (3 * N) * (27 * M ^ 3 * N ^ (3 * dB + 3)) * (M ^ 2 * N ^ 16) =
          324 * U5a := by
        dsimp only [U5a]
        rw [show 3 * dB + 20 = 1 + (3 * dB + 3) + 16 by omega,
          pow_add N (1 + (3 * dB + 3)) 16, pow_add N 1 (3 * dB + 3), pow_one]
        ring
      have h1_le : 1 ≤ U5a := Nat.mul_pos (Nat.one_le_pow 5 M hM1) (Nat.one_le_pow _ N hN1)
      omega
    set U5 := M ^ 5 * N ^ (3 * dB + 22)
    have hmulA : (arbSL cW L * arbSL cW L + 1) *
        (4 * (arbSL cW L + 2) * ((arbSL cW L + 1) * (arbDL cW L + 1) + 1) ^ 3 *
          (arbP2L cW L + 1) ^ 2 + 1) ≤ 650 * U5 := by
      have hss : arbSL cW L * arbSL cW L + 1 ≤ 2 * N ^ 2 := by
        have h1 : arbSL cW L * arbSL cW L ≤ N * N := Nat.mul_le_mul hS hS
        have h2 : 1 ≤ N * N := Nat.mul_pos hN1 hN1
        rw [sq]; omega
      have hm := Nat.mul_le_mul hss hterm1
      have heq : 2 * N ^ 2 * (325 * U5a) = 650 * U5 := by
        dsimp only [U5, U5a]
        rw [show 3 * dB + 22 = 2 + (3 * dB + 20) by omega, pow_add N 2 (3 * dB + 20)]; ring
      exact hm.trans heq.le
    have hmulB : arbSL cW L * (arbDL cW L + 1) * arbP2L cW L ≤ U5 := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul hS hD1) (by omega : arbP2L cW L ≤ M * N ^ 8)
      have heq : N * (M * N ^ dB) * (M * N ^ 8) = M ^ 2 * N ^ (dB + 9) := by
        rw [show dB + 9 = 1 + dB + 8 by omega, pow_add N (1 + dB) 8, pow_add N 1 dB, pow_one]; ring
      rw [heq] at hm
      exact hm.trans (Nat.mul_le_mul (hMpow_le (by omega)) (hpow_le (by omega)))
    unfold arbCopyWL; dsimp only [parBerkCopyW_eq]
    change berkDetWidth (arbP2L cW L) (arbSL cW L) (arbDL cW L) ≤ _; omega
  have hPB : arbPBWL cW L ≤ 1000 * U := by
    unfold arbPBWL; dsimp only [parBerkWidth_eq]
    have hm : (arbPmaxL cW L + 1) * arbCopyWL cW L ≤ 651 * U := by
      calc _ ≤ (M * N ^ 8) * (651 * (M ^ 5 * N ^ (3 * dB + 22))) := Nat.mul_le_mul hP1 hCopy
        _ = 651 * U := by
            dsimp only [U]
            rw [show deg = 8 + (3 * dB + 22) by omega, pow_add N 8 (3 * dB + 22)]; ring
    change (arbBL cW L + 1) + (arbPmaxL cW L + 1) * arbCopyWL cW L ≤ 1000 * U; omega
  have hgoal : 1000 * M ^ 6 * N ^ deg = 1000 * U := by dsimp only [U]; ring
  rw [hgoal]; unfold arbWtot; omega

theorem arbFanIn_poly_bound (cW : ℕ) :
    ∃ pF : Polynomial ℕ, ∀ L,
      max (arbWtot cW L) (immStepFanIn (arbP2L cW L) (berkN2 (arbSL cW L) (arbDL cW L))) ≤
        pF.eval L := by
  obtain ⟨pW, hpW⟩ := arbWtot_poly_bound cW
  let dB := cW + 6
  have hM_ex : ∃ M : ℕ, 10 ≤ M ∧ 64 * 2 ^ cW ≤ M ∧ 2097152 + 3 ≤ M :=
    ⟨64 * 2 ^ cW + 2097152 + 10, by omega, by omega, by omega⟩
  obtain ⟨M, hM10, hCB_le, hCP_le⟩ := hM_ex
  refine ⟨pW + Polynomial.C (20 * M ^ 4) * (Polynomial.X + Polynomial.C 1) ^ (dB + 25), fun L => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  set N := L + 1
  have hN1 : 1 ≤ N := Nat.succ_pos L
  have hM1 : 1 ≤ M := by omega
  have hS : arbSL cW L ≤ N := by unfold arbSL; have := arbVL_le cW L; omega
  have hD1 : arbDL cW L + 1 ≤ M * N ^ dB := by
    rw [arbDL_add_one]
    exact (arbBL_poly_bound cW L).trans (Nat.mul_le_mul_right _ hCB_le)
  have hN2 : berkN2 (arbSL cW L) (arbDL cW L) ≤ 2 * M * N ^ (dB + 1) := by
    dsimp only [berkN2_eq]
    calc (arbSL cW L + 1) * (arbDL cW L + 1) ≤ (2 * N) * (M * N ^ dB) :=
          Nat.mul_le_mul (by omega) hD1
      _ = 2 * M * N ^ (dB + 1) := by rw [pow_succ' N dB]; ring
  have hP2 : arbP2L cW L ≤ M * N ^ 8 := by
    unfold arbP2L
    have h1 := arbPmaxL_poly_bound cW L
    have h2 : 2 * (32 * N ^ 2) ^ 4 = 2097152 * N ^ 8 := by
      rw [mul_pow, ← pow_mul, ← mul_assoc]; rfl
    have hP0 : arbPmaxL cW L ≤ 2097152 * N ^ 8 := h2 ▸ h1
    have hN8 : 1 ≤ N ^ 8 := Nat.one_le_pow 8 N hN1
    have h2le : 2 ≤ M * N ^ 8 := by
      have := Nat.mul_le_mul (show 2 ≤ M by omega) hN8; omega
    have hMle : 2097152 * N ^ 8 ≤ M * N ^ 8 := Nat.mul_le_mul_right _ (by omega)
    exact max_le (hP0.trans hMle) h2le
  have hP3 : arbP2L cW L ^ 3 ≤ M ^ 3 * N ^ 24 := by
    calc _ ≤ (M * N ^ 8) ^ 3 := Nat.pow_le_pow_left hP2 3
      _ = M ^ 3 * N ^ 24 := by rw [mul_pow, ← pow_mul]
  set UF := M ^ 4 * N ^ (dB + 25)
  have himm : immStepFanIn (arbP2L cW L) (berkN2 (arbSL cW L) (arbDL cW L)) ≤ 20 * UF := by
    dsimp only [immStepFanIn_eq]
    have h1 : berkN2 (arbSL cW L) (arbDL cW L) * arbP2L cW L ^ 3 ≤ 2 * UF := by
      calc _ ≤ (2 * M * N ^ (dB + 1)) * (M ^ 3 * N ^ 24) := Nat.mul_le_mul hN2 hP3
        _ = 2 * UF := by
            dsimp only [UF]
            rw [show dB + 25 = (dB + 1) + 24 by omega, pow_add N (dB + 1) 24]; ring
    have h2 : berkN2 (arbSL cW L) (arbDL cW L) * arbP2L cW L ≤ 2 * UF := by
      have hm : berkN2 (arbSL cW L) (arbDL cW L) * arbP2L cW L ≤
          (2 * M * N ^ (dB + 1)) * (M * N ^ 8) := Nat.mul_le_mul hN2 hP2
      have heq : (2 * M * N ^ (dB + 1)) * (M * N ^ 8) = 2 * (M ^ 2 * N ^ (dB + 9)) := by
        rw [show dB + 9 = (dB + 1) + 8 by omega, pow_add N (dB + 1) 8]; ring
      have hle : M ^ 2 * N ^ (dB + 9) ≤ UF :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hM1 (by omega)) (Nat.pow_le_pow_right hN1 (by omega))
      omega
    have h3 : 1 ≤ UF := Nat.mul_pos (Nat.one_le_pow 4 M hM1) (Nat.one_le_pow _ N hN1)
    omega
  have hgoal : 20 * M ^ 4 * N ^ (dB + 25) = 20 * UF := by dsimp only [UF]; ring
  rw [hgoal]; have := hpW L; omega

end ArbCircuitParams

/-! ### 2. Logspace Computability of Parameters and Bit-Testing Helper -/

section ArbParamsInSpace

theorem budget_arbVL (cW : ℕ) :
    ComputableInSpace (arbVL cW) encNat encNat (fun L => (encNat L).length) :=
  budget_strictMonoFloor (budget_arbQLen0 cW)

theorem budget_arbBInL (cW : ℕ) :
    ComputableInSpace (arbBInL cW) encNat encNat (fun L => (encNat L).length) :=
  (budget_comp_linear (budget_arbInBits cW) (budget_arbVL cW)).of_enc_eq fun _ => rfl

theorem budget_arbBWL (cW : ℕ) :
    ComputableInSpace (arbBWL cW) encNat encNat (fun L => (encNat L).length) := by
  have hV := budget_arbVL cW
  have hV2 := budget_natMul hV hV
  have hbIdx := budget_natSucc (budget_natLog2 (budget_natSucc hV2))
  have hbCat := budget_natSucc hbIdx
  have hbShift := budget_natSucc (budget_natAdd hbCat hbIdx)
  have heHi := budget_natAdd (budget_natAdd hbIdx (budget_arbBInL cW)) hbShift
  exact (budget_natSucc heHi).of_enc_eq fun _ => rfl

theorem budget_arbBL (cW : ℕ) :
    ComputableInSpace (arbBL cW) encNat encNat (fun L => (encNat L).length) :=
  budget_twoPow (budget_arbBWL cW) (arbBWL_inO_encNat cW)

theorem budget_arbPmaxL (cW : ℕ) :
    ComputableInSpace (arbPmaxL cW) encNat encNat (fun L => (encNat L).length) := by
  have hV := budget_arbVL cW
  have hbase := budget_natAdd
    (budget_natAdd (budget_natSucc (budget_natMul hV (budget_natSucc (budget_natLog2 hV))))
      (budget_const (encB := encNat) 0))
    (budget_const (encB := encNat) 30)
  exact (budget_natMul (budget_const (encB := encNat) 2) (budget_natPow hbase 4)).of_enc_eq
    fun _ => rfl

theorem budget_arbSL (cW : ℕ) :
    ComputableInSpace (arbSL cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natPred (budget_arbVL cW)

theorem budget_arbDL (cW : ℕ) :
    ComputableInSpace (arbDL cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natPred (budget_arbBL cW)

theorem budget_arbP2L (cW : ℕ) :
    ComputableInSpace (arbP2L cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natMax (budget_arbPmaxL cW) (budget_const (encB := encNat) 2)

theorem budget_arbCopyWL (cW : ℕ) :
    ComputableInSpace (arbCopyWL cW) encNat encNat (fun L => (encNat L).length) :=
  (budget_comp_linear (f := fun L => (arbP2L cW L, arbSL cW L, arbDL cW L))
    berkParam_Wtot_inSpace
    (budget_prod (budget_arbP2L cW) (budget_prod (budget_arbSL cW) (budget_arbDL cW)))).of_enc_eq
    fun _ => rfl

theorem budget_arbPBWL (cW : ℕ) :
    ComputableInSpace (arbPBWL cW) encNat encNat (fun L => (encNat L).length) :=
  (budget_natAdd (budget_natSucc (budget_arbBL cW))
    (budget_natMul (budget_natSucc (budget_arbPmaxL cW)) (budget_arbCopyWL cW))).of_enc_eq
    fun _ => rfl

theorem budget_arbNInstL (cW : ℕ) :
    ComputableInSpace (arbNInstL cW) encNat encNat (fun L => (encNat L).length) :=
  (budget_comp_linear (budget_arbInstLen cW) (budget_arbVL cW)).of_enc_eq fun _ => rfl

theorem budget_arbOffTL (cW : ℕ) :
    ComputableInSpace (arbOffTL cW) encNat encNat (fun L => (encNat L).length) :=
  let hV := budget_arbVL cW
  (budget_natAdd (budget_arbNInstL cW)
    (budget_natMul (budget_natMul hV hV) (budget_arbBWL cW))).of_enc_eq fun _ => rfl

theorem budget_arbOff1T (cW : ℕ) :
    ComputableInSpace (arbOff1T cW) encNat encNat (fun L => (encNat L).length) :=
  let hV := budget_arbVL cW
  (budget_natMul (budget_natMul hV hV) (budget_arbBL cW)).of_enc_eq fun _ => rfl

theorem budget_arbOff1R (cW : ℕ) :
    ComputableInSpace (arbOff1R cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_arbOff1T cW) (budget_arbBL cW)

theorem budget_arbOff1RGe (cW : ℕ) :
    ComputableInSpace (arbOff1RGe cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_arbOff1R cW) (budget_arbVL cW)

theorem budget_arbOff1RLe (cW : ℕ) :
    ComputableInSpace (arbOff1RLe cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natSucc (budget_arbOff1RGe cW)

theorem budget_arbL1End (cW : ℕ) :
    ComputableInSpace (arbL1End cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natSucc (budget_arbOff1RLe cW)

theorem budget_arbOff2Ge (cW : ℕ) :
    ComputableInSpace (arbOff2Ge cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natSucc (budget_arbBL cW)

theorem budget_arbOff2Le (cW : ℕ) :
    ComputableInSpace (arbOff2Le cW) encNat encNat (fun L => (encNat L).length) :=
  let hV := budget_arbVL cW
  budget_natAdd (budget_arbOff2Ge cW) (budget_natMul (budget_natMul hV (budget_arbBL cW)) hV)

theorem budget_arbOff2Arc (cW : ℕ) :
    ComputableInSpace (arbOff2Arc cW) encNat encNat (fun L => (encNat L).length) :=
  let hV := budget_arbVL cW
  budget_natAdd (budget_arbOff2Le cW) (budget_natMul (budget_natMul hV (budget_arbBL cW)) hV)

theorem budget_arbOff2Root (cW : ℕ) :
    ComputableInSpace (arbOff2Root cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_arbOff2Arc cW) (budget_arbOff1T cW)

theorem budget_arbL2End (cW : ℕ) :
    ComputableInSpace (arbL2End cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_arbOff2Root cW) (budget_arbVL cW)

theorem budget_arbOff3Off (cW : ℕ) :
    ComputableInSpace (arbOff3Off cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natSucc (budget_arbBL cW)

theorem budget_arbOff3Diag (cW : ℕ) :
    ComputableInSpace (arbOff3Diag cW) encNat encNat (fun L => (encNat L).length) :=
  let hS := budget_arbSL cW
  budget_natAdd (budget_arbOff3Off cW)
    (budget_natMul (budget_natMul (budget_natMul (budget_arbVL cW) hS) hS) (budget_arbBL cW))

theorem budget_arbL3End (cW : ℕ) :
    ComputableInSpace (arbL3End cW) encNat encNat (fun L => (encNat L).length) :=
  let hV := budget_arbVL cW
  budget_natAdd (budget_arbOff3Diag cW)
    (budget_natMul (budget_natMul (budget_natMul hV (budget_arbSL cW)) (budget_arbBL cW)) hV)

theorem budget_arbL6End (cW : ℕ) :
    ComputableInSpace (arbL6End cW) encNat encNat (fun L => (encNat L).length) :=
  budget_natAdd (budget_const (encB := encNat) 1)
    (budget_natMul (budget_natMul (budget_natSucc (budget_arbPmaxL cW)) (budget_arbBL cW))
      (budget_arbP2L cW))

theorem budget_arbWtot (cW : ℕ) :
    ComputableInSpace (arbWtot cW) encNat encNat (fun L => (encNat L).length) := by
  have hid : ComputableInSpace (fun L : ℕ => L) encNat encNat (fun L => (encNat L).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  exact budget_natMax (budget_natSucc (budget_natMul (budget_const (encB := encNat) 2) hid))
    (budget_natMax (budget_arbL1End cW) (budget_natMax (budget_arbL2End cW)
      (budget_natMax (budget_arbL3End cW)
        (budget_natMax (budget_arbPBWL cW) (budget_arbL6End cW)))))

/-- Clamped bit test `decide ((d / 2 ^ min bit bW) % 2 = 1)` matching `Nat.testBit d bit`
for `bit < bW` while keeping the exponent bounded by `bW` for logspace uniformity. -/
@[expose] def testBitClamp (d bit bW : ℕ) : Bool :=
  decide ((d / 2 ^ min bit bW) % 2 = 1)

theorem testBitClamp_eq (d bit bW : ℕ) :
    testBitClamp d bit bW = decide ((d / 2 ^ min bit bW) % 2 = 1) := rfl

theorem testBitClamp_eq_testBit {d bit bW : ℕ} (h : bit < bW) :
    testBitClamp d bit bW = Nat.testBit d bit := by
  unfold testBitClamp
  rw [min_eq_left h.le, ← Nat.testBit_eq_decide_div_mod_eq]

theorem sum_le_width_of_le_one {W : ℕ} {f : ℕ → ℕ} (hf : ∀ s, f s ≤ 1) :
    (∑ src : Fin W, f src.val) ≤ W :=
  (Finset.sum_le_sum fun src _ => hf src.val).trans (by simp)

theorem ww3_L :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => p.1) (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  fst encNat (encPair encNat encNat)

theorem ww3_dst :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => p.2.1) (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  budget_comp_linear (fst encNat encNat) (snd encNat (encPair encNat encNat))

theorem ww3_src :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => p.2.2) (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  budget_comp_linear (snd encNat encNat) (snd encNat (encPair encNat encNat))

theorem th2_L :
    ComputableInSpace (fun p : ℕ × ℕ => p.1) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length) :=
  fst encNat encNat

theorem th2_dst :
    ComputableInSpace (fun p : ℕ × ℕ => p.2) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length) :=
  snd encNat encNat

theorem lift3 {f : ℕ →
    ℕ} (hf : ComputableInSpace f encNat encNat (fun L => (encNat L).length)) :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => f p.1) (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  budget_comp_linear hf ww3_L

theorem lift2 {f : ℕ →
    ℕ} (hf : ComputableInSpace f encNat encNat (fun L => (encNat L).length)) :
    ComputableInSpace (fun p : ℕ × ℕ => f p.1) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length) :=
  budget_comp_linear hf th2_L

theorem const3 (k : ℕ) :
    ComputableInSpace (fun _ : ℕ × ℕ × ℕ => k) (encPair encNat (encPair encNat encNat)) encNat
      (fun p => (encPair encNat (encPair encNat encNat) p).length) :=
  budget_const (encB := encNat) k

theorem const2 (k : ℕ) :
    ComputableInSpace (fun _ : ℕ × ℕ => k) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length) :=
  budget_const (encB := encNat) k

theorem const2B (b : Bool) :
    ComputableInSpace (fun _ : ℕ × ℕ => b) (encPair encNat encNat) encBool
      (fun p => (encPair encNat encNat p).length) :=
  budget_const (encB := encBool) b

end ArbParamsInSpace

end Papers.arxiv_2512_09374
