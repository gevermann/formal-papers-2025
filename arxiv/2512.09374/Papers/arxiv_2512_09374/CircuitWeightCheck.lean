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

public import Papers.arxiv_2512_09374.CircuitWeightCheckBackend
import Papers.arxiv_2512_09374.UnambiguousCompiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Weighted `SAC^1` Circuit `WeightCheck` and `WeightEval` (`lemma:wcheck0`)

Instantiates `circuitDCQM` on `wcBackend` (`CircuitWeightCheckBackend.lean`) and compiles it via
`StackNondetQM.compile_core true` into a single fixed stack-equipped unambiguous `CountingAuxPDA`
to prove `lemma_wcheck0_inst` and `lemma_wcheck0` (`circuit.tex:60-75`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

/-! ### 1. Arithmetic & Fuel Bounds for Explicit `WeightedCircuitInst` -/

section WCheck0Bounds

private theorem succ_le_nodeBudget (d : ℕ) : d + 1 ≤ nodeBudget d := by
  induction d with
  | zero => simp [nodeBudget_zero]
  | succ d ih =>
    rw [nodeBudget_succ]
    split_ifs <;> omega

private theorem nodeBudget_le_six_mul_two_pow (d : ℕ) : nodeBudget d ≤ 6 * 2 ^ d :=
  (nodeBudget_le d).trans
    (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right two_pos (Nat.div_le_self d 2)))

private theorem cdcBodyFuel_le_poly (N d tL wb hdrLen : ℕ) (htL : tL ≤ d)
    (hhdr : hdrLen ≤ 120 * (d + wb + Nat.log2 N + 1)) :
    let Mt := 2 ^ d + wb + N
    let bN := Nat.log2 N + 1
    let bL := Nat.log2 d + 1
    let tG := (bL + 3 + 2 * bN) + 4
    hdrLen + 1 + cdcBodyFuel N bN tL tG 1 wb ≤ 1500 * (Mt + 2) ^ 6 := by
  intro Mt bN bL tG
  set L := d + wb + Nat.log2 N + 1
  have hMt2 : 1 ≤ Mt + 2 := Nat.le_add_left 1 _
  have hd_pow : d < 2 ^ d := Nat.lt_two_pow_self
  have hlogN_le : Nat.log2 N ≤ N := Nat.log2_le_self N
  have hlogd_le : Nat.log2 d ≤ d := Nat.log2_le_self d
  have hL_le : L ≤ Mt + 1 := by dsimp only [L, Mt]; omega
  have hbN_le : bN ≤ Mt + 2 := by dsimp only [bN, Mt]; omega
  have htG_le : tG ≤ 10 * (Mt + 2) := by dsimp only [tG, bL, bN, Mt]; omega
  have hwb_le : wb ≤ Mt + 2 := by dsimp only [Mt]; omega
  have hN_le : N ≤ Mt + 2 := by dsimp only [Mt]; omega
  have hnb_le : nodeBudget tL ≤ 6 * (Mt + 2) :=
    (nodeBudget_mono htL).trans
      ((nodeBudget_le_six_mul_two_pow d).trans (Nat.mul_le_mul_left 6 (by dsimp only [Mt]; omega)))
  have hpow2 : 1 ≤ (Mt + 2) ^ 2 := Nat.one_le_pow _ _ hMt2
  have hpow3 : 1 ≤ (Mt + 2) ^ 3 := Nat.one_le_pow _ _ hMt2
  have hpow4 : 1 ≤ (Mt + 2) ^ 4 := Nat.one_le_pow _ _ hMt2
  have hpow5 : 1 ≤ (Mt + 2) ^ 5 := Nat.one_le_pow _ _ hMt2
  have hpow6 : 1 ≤ (Mt + 2) ^ 6 := Nat.one_le_pow _ _ hMt2
  have hMt_le_pow6 : Mt + 2 ≤ (Mt + 2) ^ 6 := by
    calc Mt + 2 = (Mt + 2) ^ 1 := (pow_one _).symm
      _ ≤ (Mt + 2) ^ 6 := Nat.pow_le_pow_right hMt2 (by decide)
  have hMt2_le_pow6 : (Mt + 2) ^ 2 ≤ (Mt + 2) ^ 6 := Nat.pow_le_pow_right hMt2 (by decide)
  have hdfs : dfsStepUnit bN tG 1 wb ≤ 20 * (Mt + 2) := by
    rw [dfsStepUnit_eq]; omega
  have hchk : chkStepUnit tL bN tG 1 wb ≤ 150 * (Mt + 2) ^ 2 := by
    rw [chkStepUnit_eq]
    have hmul := Nat.mul_le_mul hnb_le hdfs
    have h1 : 6 * (Mt + 2) * (20 * (Mt + 2)) = 120 * (Mt + 2) ^ 2 := by ring
    have h2 : Mt + 2 ≤ (Mt + 2) ^ 2 := by
      calc Mt + 2 = (Mt + 2) ^ 1 := (pow_one _).symm
        _ ≤ (Mt + 2) ^ 2 := Nat.pow_le_pow_right hMt2 (by decide)
    omega
  have hor : orScanStepUnit N tL bN tG 1 wb ≤ 200 * (Mt + 2) ^ 3 := by
    rw [orScanStepUnit_eq]
    have hmul := Nat.mul_le_mul hN_le hchk
    have h1 : (Mt + 2) * (150 * (Mt + 2) ^ 2) = 150 * (Mt + 2) ^ 3 := by ring
    omega
  have hnl : nextLayerStepUnit N tL bN tG 1 wb ≤ 600 * (Mt + 2) ^ 4 := by
    rw [nextLayerStepUnit_eq]
    have hm1 := Nat.mul_le_mul hN_le hor
    have h1 : (Mt + 2) * (200 * (Mt + 2) ^ 3) = 200 * (Mt + 2) ^ 4 := by ring
    have hm2 := Nat.mul_le_mul hN_le hchk
    have h2 : (Mt + 2) * (150 * (Mt + 2) ^ 2) = 150 * (Mt + 2) ^ 3 := by ring
    have h34 : (Mt + 2) ^ 3 ≤ (Mt + 2) ^ 4 := Nat.pow_le_pow_right hMt2 (by decide)
    have h14 : Mt + 2 ≤ (Mt + 2) ^ 4 := by
      calc Mt + 2 = (Mt + 2) ^ 1 := (pow_one _).symm
        _ ≤ (Mt + 2) ^ 4 := Nat.pow_le_pow_right hMt2 (by decide)
    omega
  have hll : layerLoopStepUnit N tL bN tG 1 wb ≤ 800 * (Mt + 2) ^ 5 := by
    rw [layerLoopStepUnit_eq]
    have hm1 := Nat.mul_le_mul hN_le hnl
    have h1 : (Mt + 2) * (600 * (Mt + 2) ^ 4) = 600 * (Mt + 2) ^ 5 := by ring
    have hm2 := Nat.mul_le_mul hN_le hchk
    have h2 : (Mt + 2) * (150 * (Mt + 2) ^ 2) = 150 * (Mt + 2) ^ 3 := by ring
    have h35 : (Mt + 2) ^ 3 ≤ (Mt + 2) ^ 5 := Nat.pow_le_pow_right hMt2 (by decide)
    omega
  have hloop : (tL + 1) * layerLoopStepUnit N tL bN tG 1 wb + 20 ≤ 900 * (Mt + 2) ^ 6 := by
    have htL1 : tL + 1 ≤ Mt + 2 := by dsimp only [Mt]; omega
    have hm := Nat.mul_le_mul htL1 hll
    have h1 : (Mt + 2) * (800 * (Mt + 2) ^ 5) = 800 * (Mt + 2) ^ 6 := by ring
    omega
  have hbase : N * (tG + wb + 10) + 6 ≤ 50 * (Mt + 2) ^ 2 := by
    have hm := Nat.mul_le_mul hN_le (show tG + wb + 10 ≤ 21 * (Mt + 2) by omega)
    have h1 : (Mt + 2) * (21 * (Mt + 2)) = 21 * (Mt + 2) ^ 2 := by ring
    omega
  rw [cdcBodyFuel_eq]
  omega

private theorem log2_valMax_le (N d wb : ℕ) :
    let L := d + wb + Nat.log2 N + 1
    let B := 30 * (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) + 200 * L + 200
    Nat.log2 B + 1 ≤ 14 * L := by
  intro L B
  have hNlt : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
  have hN1 : N + 1 ≤ 2 ^ (Nat.log2 N + 1) := hNlt
  have hNsq : (N + 1) ^ 2 ≤ 2 ^ (2 * Nat.log2 N + 2) := by
    calc (N + 1) ^ 2 ≤ (2 ^ (Nat.log2 N + 1)) ^ 2 := Nat.pow_le_pow_left hN1 2
      _ = 2 ^ (2 * Nat.log2 N + 2) := by rw [← pow_mul]; congr 1; ring
  have hnb : nodeBudget d + 1 ≤ 2 ^ (d + 3) := by
    have h1 := nodeBudget_le_six_mul_two_pow d
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h3 : 2 ^ (d + 3) = 8 * 2 ^ d := by rw [pow_add]; norm_num; ring
    omega
  have hwb : 2 ^ wb + 1 ≤ 2 ^ (wb + 1) := by
    have : 1 ≤ 2 ^ wb := Nat.one_le_two_pow
    rw [pow_succ']; omega
  have hterm1 : 30 * (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) <
      2 ^ (d + wb + 2 * Nat.log2 N + 11) := by
    have h1 : (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) ≤
        2 ^ (2 * Nat.log2 N + 2) * 2 ^ (d + 3) * 2 ^ (wb + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hNsq hnb) hwb
    have h2 : 30 * ((N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1)) <
        32 * (2 ^ (2 * Nat.log2 N + 2) * 2 ^ (d + 3) * 2 ^ (wb + 1)) := by
      have hpos : 0 < 2 ^ (2 * Nat.log2 N + 2) * 2 ^ (d + 3) * 2 ^ (wb + 1) := by positivity
      nlinarith
    have h3 : 32 * (2 ^ (2 * Nat.log2 N + 2) * 2 ^ (d + 3) * 2 ^ (wb + 1)) =
        2 ^ (d + wb + 2 * Nat.log2 N + 11) := by
      have : (32 : ℕ) = 2 ^ 5 := by decide
      rw [this, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h4 : 30 * (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) =
        30 * ((N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1)) := by ring
    omega
  have hterm2 : 200 * L + 200 < 2 ^ (d + wb + 2 * Nat.log2 N + 11) := by
    have hL1 : L + 1 < 2 ^ (d + wb + 2 * Nat.log2 N + 3) := by
      have hd1 : d < 2 ^ (d + 1) :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
      have hw1 : wb < 2 ^ (wb + 1) :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
      have hn1 : Nat.log2 N < 2 ^ (Nat.log2 N + 1) :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
      have ha : 2 ^ (d + 1) ≤ 2 ^ (d + wb + 2 * Nat.log2 N + 1) :=
        Nat.pow_le_pow_right two_pos (by omega)
      have hb : 2 ^ (wb + 1) ≤ 2 ^ (d + wb + 2 * Nat.log2 N + 1) :=
        Nat.pow_le_pow_right two_pos (by omega)
      have hc : 2 ^ (Nat.log2 N + 1) ≤ 2 ^ (d + wb + 2 * Nat.log2 N + 1) :=
        Nat.pow_le_pow_right two_pos (by omega)
      have h2 : 2 ≤ 2 ^ (d + wb + 2 * Nat.log2 N + 1) :=
        (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by omega))
      have h4 : 2 ^ (d + wb + 2 * Nat.log2 N + 3) =
          4 * 2 ^ (d + wb + 2 * Nat.log2 N + 1) := by rw [pow_add]; norm_num; ring
      dsimp only [L]; omega
    have h256 : 256 * 2 ^ (d + wb + 2 * Nat.log2 N + 3) =
        2 ^ (d + wb + 2 * Nat.log2 N + 11) := by
      have : (256 : ℕ) = 2 ^ 8 := by decide
      rw [this, ← pow_add]; congr 1; omega
    omega
  have hBlt : B < 2 ^ (d + wb + 2 * Nat.log2 N + 12) := by
    have : 2 ^ (d + wb + 2 * Nat.log2 N + 12) =
        2 * 2 ^ (d + wb + 2 * Nat.log2 N + 11) := by rw [pow_succ']
    dsimp only [B]; omega
  have hlg : Nat.log2 B ≤ d + wb + 2 * Nat.log2 N + 11 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) hBlt)
  dsimp only [L]; omega

end WCheck0Bounds

/-! ### 2. `Lemma \ref{lemma:wcheck0}` (`circuit.tex:60-75`) -/

section LemmaWCheck0

private theorem wcInst_sizes (I : WeightedCircuitInst)
    (htL : I.targetLayer ≤ I.maxLayer) (hEM : I.evalMode ≤ 2)
    (hTG : I.targetGate ≤ I.numGates) (hTW : I.targetW ≤ nodeBudget I.maxLayer * 2 ^ I.wBits) :
    let N := I.numGates
    let d := I.maxLayer
    let wb := I.wBits
    let Mt := 2 ^ d + wb + N
    let L := d + wb + Nat.log2 N + 1
    let B := 30 * (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) + 200 * L + 200
    I.headerBits.length ≤ 120 * L ∧
    I.encodeBits.length = I.headerBits.length + N * I.gateStride + N * N + N * wb ∧
    I.encodeBits.length ≤ 200 * (Mt + 2) ^ 2 ∧
    I.headerBits.length ≤ B ∧
    I.encodeBits.length ≤ B ∧
    2 ^ I.bitsN ≤ B ∧
    2 ^ I.bitsLay ≤ B ∧
    N * (nodeBudget I.targetLayer * 2 ^ wb) ≤ B ∧
    2 * (I.numGates + I.bitsN + I.maxLayer + I.bitsLay + I.targetLayer +
      I.evalMode + I.targetGate + I.targetW + I.wBits + 1) ≤ B ∧
    2 ^ wb ≤ B := by
  intro N d wb Mt L B
  have hNpos : 1 ≤ N := I.hnumGates
  have hLpos : 1 ≤ L := by dsimp only [L]; omega
  have hd_pow : d < 2 ^ d := Nat.lt_two_pow_self
  have hlogN_le : I.numGates.log2 ≤ N := Nat.log2_le_self N
  have hlogN_le' : N.log2 ≤ N := Nat.log2_le_self N
  have hlogd_le : I.maxLayer.log2 ≤ d := Nat.log2_le_self d
  have hL_le_Mt : L ≤ Mt + 1 := by dsimp only [L, Mt]; omega
  have hEncLe : ∀ x ≤ N + d + wb + 4, (encNat x).length ≤ L + 4 := by
    intro x hx
    refine length_encNat_le_of_lt_pow ?_
    have hNlt : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    have hd1 : d < 2 ^ d := Nat.lt_two_pow_self
    have hw1 : wb < 2 ^ wb := Nat.lt_two_pow_self
    have ha : 2 ^ (Nat.log2 N + 1) ≤ 2 ^ (L + 1) :=
      Nat.pow_le_pow_right two_pos (by dsimp only [L]; omega)
    have hb : 2 ^ d ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right two_pos (by dsimp only [L]; omega)
    have hc : 2 ^ wb ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right two_pos (by dsimp only [L]; omega)
    have h1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
    have h8 : 2 ^ (L + 4) = 8 * 2 ^ (L + 1) := by rw [pow_add]; norm_num; ring
    omega
  have hHlenLe : I.headerBits.length ≤ 120 * L := by
    have h0 := hEncLe I.numGates (by omega)
    have h1 := hEncLe I.bitsN (by rw [WeightedCircuitInst.bitsN_eq]; omega)
    have h2 := hEncLe I.maxLayer (by omega)
    have h3 := hEncLe I.bitsLay (by rw [WeightedCircuitInst.bitsLay_eq]; omega)
    have h4 := hEncLe I.targetLayer (by omega)
    have h5 := hEncLe I.evalMode (by omega)
    have h6 := hEncLe I.targetGate (by omega)
    have h7 : (encNat I.targetW).length ≤ L + 3 := by
      refine length_encNat_le_of_lt_pow ?_
      have hnb := nodeBudget_le_six_mul_two_pow d
      have htw' : I.targetW ≤ 6 * 2 ^ d * 2 ^ wb :=
        hTW.trans (Nat.mul_le_mul_right _ hnb)
      have hpow : 8 * (2 ^ d * 2 ^ wb) = 2 ^ (d + wb + 3) := by
        have : (8 : ℕ) = 2 ^ 3 := by decide
        rw [this, ← pow_add, ← pow_add]; congr 1; omega
      have hle : 2 ^ (d + wb + 3) ≤ 2 ^ (L + 3) :=
        Nat.pow_le_pow_right two_pos (by dsimp only [L]; omega)
      have hpos : 1 ≤ 2 ^ d * 2 ^ wb := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
      nlinarith
    have h8 := hEncLe I.wBits (by omega)
    have h9 := hEncLe 0 (by omega)
    simp only [WeightedCircuitInst.headerBits_eq, List.length_append, length_frame]
    dsimp only [L] at hLpos ⊢; omega
  have hStrideLe : I.gateStride ≤ 3 * L + 3 := by
    rw [WeightedCircuitInst.gateStride_eq, WeightedCircuitInst.bitsLay_eq,
      WeightedCircuitInst.bitsN_eq]
    change I.maxLayer.log2 + 1 + 3 + 2 * (I.numGates.log2 + 1) ≤ 3 * (d + wb + N.log2 + 1) + 3
    have hNlog : I.numGates.log2 = N.log2 := rfl
    omega
  have hInLenEq : I.encodeBits.length =
      I.headerBits.length + N * I.gateStride + N * N + N * wb := by
    simp only [WeightedCircuitInst.encodeBits_eq, List.length_append,
      WeightedCircuitInst.length_gateBits, WeightedCircuitInst.length_orBits,
      WeightedCircuitInst.length_weightBits, N, wb]
  have hInLenLe : I.encodeBits.length ≤ 200 * (Mt + 2) ^ 2 := by
    have h1 : N * I.gateStride ≤ 6 * (Mt + 2) ^ 2 := by
      have hm := Nat.mul_le_mul (show N ≤ Mt + 2 by dsimp only [Mt]; omega)
        (show I.gateStride ≤ 6 * (Mt + 2) by omega)
      have hr : (Mt + 2) * (6 * (Mt + 2)) = 6 * (Mt + 2) ^ 2 := by ring
      omega
    have h2 : N * N ≤ (Mt + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by dsimp only [Mt]; omega) (by dsimp only [Mt]; omega)
    have h3 : N * wb ≤ (Mt + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by dsimp only [Mt]; omega) (by dsimp only [Mt]; omega)
    have h4 : Mt + 2 ≤ (Mt + 2) ^ 2 := by
      calc Mt + 2 = (Mt + 2) ^ 1 := (pow_one _).symm
        _ ≤ (Mt + 2) ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [hInLenEq]; omega
  have hN1_sq : N + 1 ≤ (N + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hnb1 : d + 1 ≤ nodeBudget d := succ_le_nodeBudget d
  have hwb1 : wb + 1 ≤ 2 ^ wb := Nat.lt_two_pow_self
  have hBigProd : ∀ a b c : ℕ, a ≤ (N + 1) ^ 2 → b ≤ nodeBudget d + 1 → c ≤ 2 ^ wb + 1 →
      a * b * c ≤ (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) := fun _ _ _ ha hb hc =>
    Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have hB30 : 30 * (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) =
      30 * ((N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1)) := by ring
  have hB_hlen : I.headerBits.length ≤ B := by dsimp only [B]; omega
  have hB_inLen : I.encodeBits.length ≤ B := by
    have h1 : N * I.gateStride ≤ 5 * ((N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1)) := by
      have hs : I.gateStride ≤ 5 * (N + 1) * (nodeBudget d + 1) := by
        rw [WeightedCircuitInst.gateStride_eq, WeightedCircuitInst.bitsLay_eq,
          WeightedCircuitInst.bitsN_eq]
        have hn : 1 ≤ N + 1 := by omega
        have hd' : 1 ≤ nodeBudget d + 1 := by omega
        nlinarith
      have hN' : N * I.gateStride ≤ 5 * (N + 1) ^ 2 * (nodeBudget d + 1) := by
        calc N * I.gateStride ≤ (N + 1) * (5 * (N + 1) * (nodeBudget d + 1)) :=
              Nat.mul_le_mul (Nat.le_succ N) hs
          _ = 5 * (N + 1) ^ 2 * (nodeBudget d + 1) := by ring
      have hmul := Nat.le_mul_of_pos_right (5 * (N + 1) ^ 2 * (nodeBudget d + 1))
        (by positivity : 0 < 2 ^ wb + 1)
      have hr : 5 * (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) =
          5 * ((N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1)) := by ring
      omega
    have h2 : N * N ≤ (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) :=
      hBigProd (N * N) 1 1 (by rw [sq]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
        (by omega) (by omega) |> fun h => by simpa using h
    have h3 : N * wb ≤ (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) := by
      have h' := hBigProd N 1 (wb + 1) ((Nat.le_succ N).trans hN1_sq) (by omega) (by omega)
      have hnw : N * wb ≤ N * 1 * (wb + 1) := by
        rw [mul_one]; exact Nat.mul_le_mul_left N (Nat.le_succ wb)
      exact hnw.trans h'
    rw [hInLenEq]; dsimp only [B]; omega
  have h1_le_Nsq : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (Nat.succ_pos N)
  have hB_powN : 2 ^ I.bitsN ≤ B := by
    have h2n : 2 ^ I.bitsN ≤ 2 * (N + 1) := by
      rw [WeightedCircuitInst.bitsN_eq, pow_succ']
      have := Nat.log2_self_le (Nat.ne_of_gt I.hnumGates)
      omega
    have h1 := hBigProd (N + 1) 1 1 hN1_sq (by omega) (by omega)
    simp only [mul_one] at h1
    dsimp only [B]; omega
  have hB_powL : 2 ^ I.bitsLay ≤ B := by
    have h2l : 2 ^ I.bitsLay ≤ 2 * (d + 1) := by
      rw [WeightedCircuitInst.bitsLay_eq]
      by_cases hd0 : I.maxLayer = 0
      · simp [hd0]
      · rw [pow_succ']; have := Nat.log2_self_le hd0; omega
    have h1 := hBigProd 1 (nodeBudget d + 1) 1 h1_le_Nsq le_rfl (by omega)
    simp only [one_mul, mul_one] at h1
    dsimp only [B]; omega
  have hB_sum : N * (nodeBudget I.targetLayer * 2 ^ wb) ≤ B := by
    have h1 := hBigProd N (nodeBudget I.targetLayer) (2 ^ wb)
      ((Nat.le_succ N).trans hN1_sq)
      ((nodeBudget_mono htL).trans (Nat.le_succ _)) (Nat.le_succ _)
    have hr : N * (nodeBudget I.targetLayer * 2 ^ wb) =
        N * nodeBudget I.targetLayer * 2 ^ wb := by ring
    dsimp only [B]; omega
  have hB_hdrPow : 2 * (I.numGates + I.bitsN + I.maxLayer + I.bitsLay + I.targetLayer +
      I.evalMode + I.targetGate + I.targetW + I.wBits + 1) ≤ B := by
    have h1 : I.targetW ≤ (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) := by
      have hm := hBigProd 1 (nodeBudget d) (2 ^ wb) h1_le_Nsq (Nat.le_succ _) (Nat.le_succ _)
      simp only [one_mul] at hm
      exact hTW.trans hm
    have h2 : N + 1 ≤ (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) := by
      have hm := hBigProd (N + 1) 1 1 hN1_sq (by omega) (by omega)
      simpa using hm
    have h3 : d + 1 ≤ (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) := by
      have hm := hBigProd 1 (nodeBudget d + 1) 1 h1_le_Nsq le_rfl (by omega)
      simp only [one_mul, mul_one] at hm; omega
    have h4 : wb ≤ (N + 1) ^ 2 * (nodeBudget d + 1) * (2 ^ wb + 1) := by
      have hm := hBigProd 1 1 (2 ^ wb + 1) h1_le_Nsq (by omega) le_rfl
      simp only [one_mul] at hm; omega
    have hbn : I.bitsN ≤ N + 1 := by rw [WeightedCircuitInst.bitsN_eq]; omega
    have hbl : I.bitsLay ≤ d + 1 := by rw [WeightedCircuitInst.bitsLay_eq]; omega
    dsimp only [B]; omega
  have hB_2w : 2 ^ wb ≤ B := by
    have hm := hBigProd 1 1 (2 ^ wb) h1_le_Nsq (by omega) (Nat.le_succ _)
    simp only [one_mul] at hm; dsimp only [B]; omega
  exact ⟨hHlenLe, hInLenEq, hInLenLe, hB_hlen, hB_inLen, hB_powN, hB_powL, hB_sum, hB_hdrPow,
    hB_2w⟩

private theorem wcInst_boundedExec (I : WeightedCircuitInst)
    (htL : I.targetLayer ≤ I.maxLayer) (hEM : I.evalMode ≤ 2)
    (hTG : I.targetGate ≤ I.numGates) (hTW : I.targetW ≤ nodeBudget I.maxLayer * 2 ^ I.wBits) :
    let Mt := 2 ^ I.maxLayer + I.wBits + I.numGates
    let L := I.maxLayer + I.wBits + Nat.log2 I.numGates + 1
    let Smax := 80000 * L
    let PosMax := 200 * (Mt + 2) ^ 2
    let fuel := I.headerBits.length + 1 +
      cdcBodyFuel I.numGates I.bitsN I.targetLayer (I.gateStride + 4) 1 I.wBits
    fuel ≤ 1500 * (Mt + 2) ^ 6 ∧
    I.encodeBits.length ≤ PosMax ∧
    (circuitDCQM wcBackend).BoundedExec
      (encCDCState encWCEnv encWLInitState encWCGateState encWLEdgeState encWordReadState)
      I.encodeBits Smax PosMax true fuel (circuitDCQM wcBackend).init [] ∧
    (circuitDCQM wcBackend).acceptCount I.encodeBits fuel (circuitDCQM wcBackend).init [] =
      @ite _ (cdcAcceptPred I.toCircuit I.weightFn I.targetLayer I.evalMode I.targetGate I.targetW)
        (Classical.propDecidable _) 1 0 := by
  classical
  intro Mt L Smax PosMax fuel
  obtain ⟨hHlenLe, hInLenEq, hInLenLe, hB_hlen, hB_inLen, hB_powN, hB_powL, hB_sum,
    hB_hdrPow, hB_2w⟩ := wcInst_sizes I htL hEM hTG hTW
  let B := 30 * (I.numGates + 1) ^ 2 * (nodeBudget I.maxLayer + 1) * (2 ^ I.wBits + 1) +
    200 * L + 200
  have hLogB : Nat.log2 B + 1 ≤ 14 * L := log2_valMax_le I.numGates I.maxLayer I.wBits
  set M := Nat.log2 B + 1
  have hEncB : ∀ x ≤ B, (encNat x).length ≤ M := fun x hx =>
    (length_encNat_le_of_le hx).trans (length_encNat_le_log2_succ B)
  let envMax := 32 * M + 32
  let subIMax := 48 * M + 48
  let subGMax := 160 * M + 160
  let subOMax := 8 * M + 8
  let subWMax := 16 * M + 16
  have hPos_hlen : I.headerBits.length ≤ PosMax :=
    (by rw [hInLenEq]; omega : I.headerBits.length ≤ I.encodeBits.length).trans hInLenLe
  have hPos_gate : I.headerBits.length + I.numGates * I.gateStride ≤ PosMax :=
    (by rw [hInLenEq]; omega : I.headerBits.length + I.numGates * I.gateStride ≤
      I.encodeBits.length).trans hInLenLe
  have hPos_or : I.headerBits.length + I.numGates * I.gateStride + I.numGates * I.numGates ≤
      PosMax :=
    (by rw [hInLenEq]; omega : I.headerBits.length + I.numGates * I.gateStride +
      I.numGates * I.numGates ≤ I.encodeBits.length).trans hInLenLe
  obtain ⟨sI1, hInitRun, hInitOk, hInitParams⟩ :=
    wcInit_run_valid I subIMax PosMax B le_rfl hPos_hlen hB_hlen (by dsimp only [B]; omega)
      hB_hdrPow
  let env : WCEnv := ((I.numGates, I.bitsN, I.bitsLay, I.wBits),
    (I.headerBits.length, I.headerBits.length + I.numGates * I.gateStride,
      I.headerBits.length + I.numGates * I.gateStride + I.numGates * I.numGates))
  have hEnvLen : (encWCEnv env).length ≤ envMax := by
    have a1 := hEncB I.numGates (by have := hB_hdrPow; omega)
    have a2 := hEncB I.bitsN (by have := hB_hdrPow; omega)
    have a3 := hEncB I.bitsLay (by have := hB_hdrPow; omega)
    have a4 := hEncB I.wBits (by have := hB_hdrPow; omega)
    have a5 := hEncB I.headerBits.length hB_hlen
    have a6 := hEncB (I.headerBits.length + I.numGates * I.gateStride)
      (by rw [hInLenEq] at hB_inLen; omega)
    have a7 := hEncB (I.headerBits.length + I.numGates * I.gateStride + I.numGates * I.numGates)
      (by rw [hInLenEq] at hB_inLen; omega)
    simp only [env, encWCEnv_apply, length_encPair, envMax]; omega
  have hDefEnv : (encWCEnv wcBackend.defaultEnv).length ≤ envMax := by
    have a0 := hEncB 0 (Nat.zero_le B)
    change (encWCEnv ((0, 0, 0, 0), (0, 0, 0))).length ≤ envMax
    simp only [encWCEnv_apply, length_encPair, envMax]; omega
  have hDefGate : (encWCGateState wcBackend.defaultGate).length ≤ subGMax := by
    have a0 := hEncB 0 (Nat.zero_le B)
    have a1 := hEncB 1 (by dsimp only [B]; omega)
    have a4 := hEncB 4 (by dsimp only [B]; omega)
    change (encWCGateState ((4, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0, 1))).length ≤ subGMax
    simp only [encWCGateState_apply, encWordReadState_eq, length_encPair, subGMax]; omega
  have hDefOr : (encWLEdgeState wcBackend.defaultOr).length ≤ subOMax := by
    have a0 := hEncB 0 (Nat.zero_le B)
    change (encWLEdgeState (0, true, false)).length ≤ subOMax
    simp only [encWLEdgeState_apply, length_encPair, encBool_apply, List.length_singleton,
      subOMax]
    omega
  have hDefWeight : (encWordReadState wcBackend.defaultWeight).length ≤ subWMax :=
    length_encWordReadState_le (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
      (by dsimp only [B]; omega)
  have hSmaxEq : 800 * (encNat B).length + 16 * envMax + 16 * subIMax + 16 * subGMax +
      16 * subOMax + 16 * subWMax + 600 ≤ Smax := by
    have hBL := length_encNat_le_log2_succ B
    dsimp only [envMax, subIMax, subGMax, subOMax, subWMax, Smax, M] at hLogB ⊢
    omega
  have hWeightRun : ∀ g : Fin I.numGates,
      ∃ sW1, DetSubRun encWordReadState wcBackend.weightDone wcBackend.actWeight
        wcBackend.nextWeight I.encodeBits subWMax PosMax I.wBits
        (wcBackend.startWeight (env, g.val)) sW1 ∧ wcBackend.weightAns sW1 = I.weightFn g := by
    intro g
    obtain ⟨rest, hdrop⟩ := I.encodeBits_drop_weight g.isLt
    set off := I.headerBits.length + I.numGates * I.gateStride + I.numGates * I.numGates +
      g.val * I.wBits
    have hoff_end : off + I.wBits ≤ I.encodeBits.length := by
      have h1 : (g.val + 1) * I.wBits = g.val * I.wBits + I.wBits := by ring
      have h2 : (g.val + 1) * I.wBits ≤ I.numGates * I.wBits :=
        Nat.mul_le_mul_right I.wBits g.isLt
      rw [hInLenEq]; dsimp only [off]; omega
    exact wordRead_run_encodeHashWord I.encodeBits rest off I.wBits (I.weightFn g) subWMax PosMax
      hdrop (I.weightFn_lt g) (hoff_end.trans hInLenLe) fun bit hbit val hval =>
        length_encWordReadState_le ((Nat.le_add_right off I.wBits).trans (hoff_end.trans hB_inLen))
          (hbit.trans (Nat.lt_two_pow_self.le.trans hB_2w))
          (Nat.lt_two_pow_self.le.trans hB_2w)
          (hval.le.trans ((Nat.pow_le_pow_right two_pos hbit).trans hB_2w))
          ((Nat.pow_le_pow_right two_pos hbit).trans hB_2w)
  let ctx : CDCCtx WCEnv WLInitState WCGateState WLEdgeState WordReadState
      encWCEnv encWLInitState encWCGateState encWLEdgeState encWordReadState
      wcBackend I.encodeBits :=
    { N := I.numGates
      bitsN := I.bitsN
      targetLayer := I.targetLayer
      evalMode := I.evalMode
      targetGate := I.targetGate
      targetW := I.targetW
      env := env
      C := I.toCircuit
      hnorm := I.toCircuit_inNormalForm
      w := I.weightFn
      Wmax := 2 ^ I.wBits
      maxLayer := I.maxLayer
      ValMax := B
      Smax := Smax
      PosMax := PosMax
      envMax := envMax
      subIMax := subIMax
      subGMax := subGMax
      subOMax := subOMax
      subWMax := subWMax
      tGate := I.gateStride + 4
      tOr := 1
      tWeight := I.wBits
      hNpos := I.hnumGates
      hbitsPos := Nat.succ_pos _
      hN_le_pow := I.numGates_lt_pow_bitsN.le
      hw_le := fun g => (I.weightFn_lt g).le
      hlayer_le := I.hlayer
      htargetLayer_le := htL
      hVal32 := by dsimp only [B]; omega
      hValN := by have := hB_hdrPow; omega
      hValPow := hB_powN
      hValLay := by have := hB_hdrPow; omega
      hValEM := by have := hB_hdrPow; omega
      hValTG := by have := hB_hdrPow; omega
      hValTW := by have := hB_hdrPow; omega
      hValW := hB_2w
      hValSum := hB_sum
      hEnvLen := hEnvLen
      hSmax := hSmaxEq
      hGate := wcGate_run_valid I (by rw [hInLenEq] at hB_inLen; omega)
        hB_powN hB_powL (by omega) hPos_gate le_rfl
      hOr := wcOr_run_valid I (by rw [hInLenEq] at hB_inLen; omega)
        hPos_or le_rfl
      hWeight := hWeightRun }
  obtain ⟨hBExec, hAccEq0⟩ := circuitDCQM_valid_spec ctx hInitRun hInitOk hInitParams
    hDefEnv hDefGate hDefOr hDefWeight
  exact ⟨cdcBodyFuel_le_poly I.numGates I.maxLayer I.targetLayer I.wBits I.headerBits.length
      htL hHlenLe,
    hInLenLe, hBExec, hAccEq0⟩

private theorem lemma_wcheck0_inst_body {K : ℕ} {State : Type}
    (P : CountingAuxPDA K Bool Bool State)
    (C dAct dNext : ℕ)
    (hcore : ∀ (input : List Bool) (T Smax PosMax : ℕ),
      (circuitDCQM wcBackend).BoundedExec
        (encCDCState encWCEnv encWLInitState encWCGateState encWLEdgeState encWordReadState)
        input Smax PosMax true T (circuitDCQM wcBackend).init [] →
      let Tphys := C * (T + 1) *
        ((Smax + 1) ^ (max dAct dNext + 1) + (PosMax + 1) * (Smax + 1) + input.length + 1)
      P.toAuxPDA.RunsInSpace input (C * (Smax + 1)) ∧
      P.HaltsWithin Tphys (P.toAuxPDA.initCfg input) ∧
      (circuitDCQM wcBackend).acceptCount input T (circuitDCQM wcBackend).init [] =
        P.acceptCount Tphys (P.toAuxPDA.initCfg input))
    (I : WeightedCircuitInst)
    (htL : I.targetLayer ≤ I.maxLayer) (hEM : I.evalMode ≤ 2)
    (hTG : I.targetGate ≤ I.numGates) (hTW : I.targetW ≤ nodeBudget I.maxLayer * 2 ^ I.wBits) :
    let D := max dAct dNext + 1
    let cSp := 80000
    let pSmax : Polynomial ℕ := Polynomial.C cSp * (Polynomial.X + Polynomial.C 2)
    let pPos : Polynomial ℕ := Polynomial.C 200 * (Polynomial.X + Polynomial.C 2) ^ 2
    let pBody : Polynomial ℕ := Polynomial.C 1500 * (Polynomial.X + Polynomial.C 2) ^ 6
    let pTime : Polynomial ℕ :=
      Polynomial.C C * (pBody + Polynomial.C 1) *
        ((pSmax + Polynomial.C 1) ^ D + (pPos + Polynomial.C 1) * (pSmax + Polynomial.C 1) +
          pPos + Polynomial.C 1)
    let T := pTime.eval (2 ^ I.maxLayer + I.wBits + I.numGates)
    let S := (C * (cSp + 1)) * (I.maxLayer + I.wBits + Nat.log2 I.numGates + 1)
    let encI := encWeightedCircuitInst I
    P.toAuxPDA.RunsInSpace encI S ∧
    P.HaltsWithin T (P.toAuxPDA.initCfg encI) ∧
    P.acceptCount T (P.toAuxPDA.initCfg encI) ≤ 1 ∧
    (P.acceptCount T (P.toAuxPDA.initCfg encI) = 1 ↔
      cdcAcceptPred I.toCircuit I.weightFn I.targetLayer I.evalMode I.targetGate I.targetW) := by
  classical
  intro D cSp pSmax pPos pBody pTime _ _ _
  set N := I.numGates
  set d := I.maxLayer
  set wb := I.wBits
  set Mt := 2 ^ d + wb + N
  set L := d + wb + Nat.log2 N + 1
  set Smax := cSp * L
  set PosMax := 200 * (Mt + 2) ^ 2
  set fuel := I.headerBits.length + 1 +
    cdcBodyFuel N I.bitsN I.targetLayer (I.gateStride + 4) 1 wb
  obtain ⟨hFuel0, hInLenLe, hBExec, hAccEq0⟩ := wcInst_boundedExec I htL hEM hTG hTW
  have hLpos : 1 ≤ L := by dsimp only [L]; omega
  have hL_le_Mt : L ≤ Mt + 1 := by
    have := Nat.lt_two_pow_self (n := d)
    have := Nat.log2_le_self N
    dsimp only [L, Mt]; omega
  have hPosEq : PosMax = pPos.eval Mt := by simp [PosMax, pPos]
  have hFuelLe : fuel ≤ pBody.eval Mt := by simpa [pBody] using hFuel0
  obtain ⟨hSp, hHW, hAccComp⟩ := hcore I.encodeBits fuel Smax PosMax hBExec
  have hS_le : Smax ≤ pSmax.eval Mt := by
    simp only [pSmax, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Smax]
    exact Nat.mul_le_mul_left cSp (by omega)
  have hT_le : C * (fuel + 1) *
      ((Smax + 1) ^ D + (PosMax + 1) * (Smax + 1) + I.encodeBits.length + 1) ≤
      pTime.eval Mt := by
    simp only [pTime, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow]
    refine Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.add_le_add_right hFuelLe 1)) ?_
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hS_le 1) D
    have h2 := Nat.mul_le_mul_left (PosMax + 1) (Nat.add_le_add_right hS_le 1)
    rw [← hPosEq]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 h2) hInLenLe) 1
  have hSp' : P.toAuxPDA.RunsInSpace I.encodeBits (C * (cSp + 1) * L) := by
    refine hSp.mono ?_
    have h1 : Smax + 1 ≤ (cSp + 1) * L := by
      dsimp only [Smax]; rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left hLpos _
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C h1
  have hHW' := hHW.mono hT_le
  have hAcc' : P.acceptCount (pTime.eval Mt) (P.toAuxPDA.initCfg I.encodeBits) =
      if cdcAcceptPred I.toCircuit I.weightFn I.targetLayer I.evalMode I.targetGate I.targetW
      then 1 else 0 := by
    have hbr := hHW.branchCount_eq hT_le (· == [true])
    change P.branchCount (· == [true]) (pTime.eval Mt) (P.toAuxPDA.initCfg I.encodeBits) = _
    rw [hbr]
    change P.acceptCount _ _ = _
    rw [← hAccComp, hAccEq0]
  refine ⟨hSp', hHW', ?_, ?_⟩
  · change P.acceptCount (pTime.eval Mt) (P.toAuxPDA.initCfg I.encodeBits) ≤ 1
    rw [hAcc']; split_ifs <;> omega
  · change P.acceptCount (pTime.eval Mt) (P.toAuxPDA.initCfg I.encodeBits) = 1 ↔ _
    rw [hAcc']; split_ifs with hp <;> simp [hp]

/-- **Explicit `WeightedCircuitInst` stack-equipped `WeightCheck` and `WeightEval`
(`circuit.tex:60-75`)**: There is a single fixed finite-state stack-equipped `CountingAuxPDA`
(compiled from `circuitDCQM wcBackend`), together with a polynomial `pTime` and space constant
`cSpace`, such that on every explicit normal-form weighted circuit instance `I` with
`I.targetLayer ≤ I.maxLayer`, `I.evalMode ≤ 2`, `I.targetGate ≤ I.numGates`, and
`I.targetW ≤ nodeBudget I.maxLayer * 2 ^ I.wBits`:
- It runs in work space `≤ cSpace * (I.maxLayer + I.wBits + Nat.log2 I.numGates + 1)`
  (`O(d + log W + log n)`, stack not counted towards space).
- It halts across all branches in time `≤ pTime.eval (2 ^ I.maxLayer + I.wBits + I.numGates)`
  (`poly(2^d, log W, n)`).
- It is unconditionally unambiguous (`acceptCount ≤ 1`).
- Its acceptance predicate is `cdcAcceptPred I.toCircuit I.weightFn I.targetLayer I.evalMode
  I.targetGate I.targetW`. -/
theorem lemma_wcheck0_inst :
    ∃ (K : ℕ) (State : Type) (_ : Finite State) (P : CountingAuxPDA K Bool Bool State)
      (pTime : Polynomial ℕ) (cSpace : ℕ),
      ∀ (I : WeightedCircuitInst),
        I.targetLayer ≤ I.maxLayer →
        I.evalMode ≤ 2 →
        I.targetGate ≤ I.numGates →
        I.targetW ≤ nodeBudget I.maxLayer * 2 ^ I.wBits →
        let T := pTime.eval (2 ^ I.maxLayer + I.wBits + I.numGates)
        let S := cSpace * (I.maxLayer + I.wBits + Nat.log2 I.numGates + 1)
        let encI := encWeightedCircuitInst I
        P.toAuxPDA.RunsInSpace encI S ∧
        P.HaltsWithin T (P.toAuxPDA.initCfg encI) ∧
        P.acceptCount T (P.toAuxPDA.initCfg encI) ≤ 1 ∧
        (P.acceptCount T (P.toAuxPDA.initCfg encI) = 1 ↔
          cdcAcceptPred I.toCircuit I.weightFn I.targetLayer I.evalMode
            I.targetGate I.targetW) := by
  classical
  obtain ⟨dAct, hAct⟩ := circuitDCQM_action_ptls wcBackend_ptls
  obtain ⟨dNext, hNext0⟩ := circuitDCQM_next_ptls wcBackend_ptls
  let encS := encCDCState encWCEnv encWLInitState encWCGateState encWLEdgeState encWordReadState
  have hPairLen : ∀ p : _ × Option Bool,
      (encPair encS (encOption encBool) p).length + 1 ≤ 4 * ((encS p.1).length + 1) := by
    intro p; simp only [length_encPair]
    cases p.2 <;> simp [encOption, encBool_apply] <;> omega
  have hNext : ComputableInO (circuitDCQM wcBackend).next (encPair encS (encOption encBool)) encS
      (fun p => ((encS p.1).length + 1) ^ dNext) (fun p => (encS p.1).length + 1) :=
    hNext0.mono (4 ^ dNext + 4)
      (fun p => by
        have h1 := Nat.pow_le_pow_left (hPairLen p) dNext
        rw [mul_pow] at h1
        have h2 : 4 ^ dNext * ((encS p.1).length + 1) ^ dNext ≤
            (4 ^ dNext + 4) * ((encS p.1).length + 1) ^ dNext :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ 4)
        exact h1.trans (h2.trans (Nat.le_add_right _ _)))
      (fun p => by
        have h1 := hPairLen p
        have h2 : 4 * ((encS p.1).length + 1) ≤ (4 ^ dNext + 4) * ((encS p.1).length + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_add_left 4 _)
        exact h1.trans (h2.trans (Nat.le_add_right _ _)))
  obtain ⟨K, State, hFin, P, C, -, hcore⟩ :=
    (circuitDCQM wcBackend).compile_core true dAct dNext hAct hNext
  let D := max dAct dNext + 1
  let cSp := 80000
  let pSmax : Polynomial ℕ := Polynomial.C cSp * (Polynomial.X + Polynomial.C 2)
  let pPos : Polynomial ℕ := Polynomial.C 200 * (Polynomial.X + Polynomial.C 2) ^ 2
  let pBody : Polynomial ℕ := Polynomial.C 1500 * (Polynomial.X + Polynomial.C 2) ^ 6
  let pTime : Polynomial ℕ :=
    Polynomial.C C * (pBody + Polynomial.C 1) *
      ((pSmax + Polynomial.C 1) ^ D + (pPos + Polynomial.C 1) * (pSmax + Polynomial.C 1) +
        pPos + Polynomial.C 1)
  exact ⟨K, State, hFin, P, pTime, C * (cSp + 1),
    fun I htL hEM hTG hTW => lemma_wcheck0_inst_body P C dAct dNext hcore I htL hEM hTG hTW⟩

/-- **`Lemma \ref{lemma:wcheck0}` (`circuit.tex:60-75`)**:
There exists a single fixed unambiguous stack-equipped auxiliary pushdown automaton
(`CountingAuxPDA`, where stack height does not count towards the work-space bound) implementing
both `WeightCheck` and `WeightEval`, together with a polynomial `pTime` and work-space constant
`cSpace`, such that for every normal-form layered `SAC^1` circuit `C` on `N > 0` gates of depth `d`,
every gate weight assignment `w : Fin N → ℕ` bounded by `W`, and every gate `g : Fin N`:
- **(i) `WeightCheck(C, w)`**: decides whether `w` is min-isolating for all gates of `C`.
- **(ii) `WeightEval(C, w, g)`**: provided `w` is min-isolating for `C`, decides both proof-tree
  existence (`C.Eval g`, i.e. `w(C, g) < ∞`) and exact minimum proof-tree weight equality
  (`C.Eval g ∧ minTreeWeight C w g = targetW`) for every `targetW ≤ nodeBudget d * W`.
All queries run in simultaneous time `poly(2^d, log W, N)` and work space `O(d + log W + log N)`. -/
theorem lemma_wcheck0 :
    ∃ (K : ℕ) (State : Type) (_ : Finite State) (P : CountingAuxPDA K Bool Bool State)
      (pTime : Polynomial ℕ) (cSpace : ℕ),
      ∀ {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
        (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ u, C.layer u ≤ d)
        (w : Fin N → ℕ) (W : ℕ) (hw : ∀ u, w u ≤ W),
        let wb := Nat.log2 W + 1
        let hw' : ∀ u, w u < 2 ^ wb := fun u => (hw u).trans_lt Nat.lt_log2_self
        let T := pTime.eval (2 ^ d + Nat.log2 W + 1 + N)
        let S := cSpace * (d + Nat.log2 W + Nat.log2 N + 2)
        -- (i) `WeightCheck(C, w)` (mode `0`):
        (let encWC := encWeightedCircuitInst
           (WeightedCircuitInst.ofCircuit C hnorm hN d hlay wb w hw' d 0 0 0)
         P.toAuxPDA.RunsInSpace encWC S ∧
         P.HaltsWithin T (P.toAuxPDA.initCfg encWC) ∧
         P.acceptCount T (P.toAuxPDA.initCfg encWC) ≤ 1 ∧
         (P.acceptCount T (P.toAuxPDA.initCfg encWC) = 1 ↔ C.IsMinIsolating w)) ∧
        -- (ii) `WeightEval(C, w, g)` (modes `1` and `2`):
        (∀ (g : Fin N), C.IsMinIsolating w →
          (let encEx := encWeightedCircuitInst
             (WeightedCircuitInst.ofCircuit C hnorm hN d hlay wb w hw' d 2 g.val 0)
           P.toAuxPDA.RunsInSpace encEx S ∧
           P.HaltsWithin T (P.toAuxPDA.initCfg encEx) ∧
           P.acceptCount T (P.toAuxPDA.initCfg encEx) ≤ 1 ∧
           (P.acceptCount T (P.toAuxPDA.initCfg encEx) = 1 ↔ C.Eval g)) ∧
          (∀ targetW ≤ nodeBudget d * W,
           let encEq := encWeightedCircuitInst
             (WeightedCircuitInst.ofCircuit C hnorm hN d hlay wb w hw' d 1 g.val targetW)
           P.toAuxPDA.RunsInSpace encEq S ∧
           P.HaltsWithin T (P.toAuxPDA.initCfg encEq) ∧
           P.acceptCount T (P.toAuxPDA.initCfg encEq) ≤ 1 ∧
           (P.acceptCount T (P.toAuxPDA.initCfg encEq) = 1 ↔
             C.Eval g ∧ minTreeWeight C w g = targetW))) := by
  obtain ⟨K, State, hFin, P, pTime, cSpace, hInst⟩ := lemma_wcheck0_inst
  refine ⟨K, State, hFin, P, pTime, cSpace, fun {N} C hnorm hN d hlay w W hw => ?_⟩
  set wb := Nat.log2 W + 1
  have hw' : ∀ u, w u < 2 ^ wb := fun u => (hw u).trans_lt Nat.lt_log2_self
  have hWlt : W < 2 ^ wb := Nat.lt_log2_self
  have hIsoIff : IsMinIsolatingLe C w d ↔ C.IsMinIsolating w :=
    ⟨fun h u hu => h u (hlay u) hu, fun h u _ hu => h u hu⟩
  have hEqOf : ∀ mode tg tw,
      let I := WeightedCircuitInst.ofCircuit C hnorm hN d hlay wb w hw' d mode tg tw
      I.toCircuit = C ∧ I.weightFn = w ∧
      2 ^ I.maxLayer + I.wBits + I.numGates = 2 ^ d + Nat.log2 W + 1 + N ∧
      I.maxLayer + I.wBits + Nat.log2 I.numGates + 1 = d + Nat.log2 W + Nat.log2 N + 2 := by
    intro mode tg tw
    refine ⟨WeightedCircuitInst.ofCircuit_toCircuit .., rfl, ?_, ?_⟩ <;>
      · simp only [WeightedCircuitInst.ofCircuit_maxLayer, WeightedCircuitInst.ofCircuit_wBits,
          WeightedCircuitInst.ofCircuit_numGates, wb]; omega
  constructor
  · set I0 := WeightedCircuitInst.ofCircuit C hnorm hN d hlay wb w hw' d 0 0 0
    have h0 := hInst I0 le_rfl (Nat.zero_le 2) (Nat.zero_le _) (Nat.zero_le _)
    obtain ⟨hC, hW, hT, hS⟩ := hEqOf 0 0 0
    dsimp only [I0] at h0 hC hW hT hS
    rw [hT, hS, hC, hW] at h0
    refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.trans ?_⟩
    change cdcAcceptPred C w d 0 0 0 ↔ _
    rw [cdcAcceptPred_iff]
    simp only [↓reduceIte, hIsoIff, and_true]
  · intro g hiso
    have hisoLe : IsMinIsolatingLe C w d := hIsoIff.mpr hiso
    constructor
    · set I2 := WeightedCircuitInst.ofCircuit C hnorm hN d hlay wb w hw' d 2 g.val 0
      have h2 := hInst I2 le_rfl le_rfl g.isLt.le (Nat.zero_le _)
      obtain ⟨hC, hW, hT, hS⟩ := hEqOf 2 g.val 0
      dsimp only [I2] at h2 hC hW hT hS
      rw [hT, hS, hC, hW] at h2
      refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.trans ?_⟩
      change cdcAcceptPred C w d 2 g.val 0 ↔ _
      rw [cdcAcceptPred_iff]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hisoLe, true_and]
      exact ⟨fun ⟨_, _, hev, _⟩ => hev,
        fun hev => ⟨g.isLt, hlay g, hev, fun h => absurd h (by decide)⟩⟩
    · intro targetW htw
      set I1 := WeightedCircuitInst.ofCircuit C hnorm hN d hlay wb w hw' d 1 g.val targetW
      have htw' : targetW ≤ nodeBudget d * 2 ^ wb :=
        htw.trans (Nat.mul_le_mul_left _ hWlt.le)
      have h1 := hInst I1 le_rfl (show (1 : ℕ) ≤ 2 by decide) g.isLt.le htw'
      obtain ⟨hC, hW, hT, hS⟩ := hEqOf 1 g.val targetW
      dsimp only [I1] at h1 hC hW hT hS
      rw [hT, hS, hC, hW] at h1
      refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.trans ?_⟩
      change cdcAcceptPred C w d 1 g.val targetW ↔ _
      rw [cdcAcceptPred_iff]
      simp only [Nat.one_ne_zero, ↓reduceIte, hisoLe, true_and, true_imp_iff]
      exact ⟨fun ⟨_, _, hev, hwEq⟩ => ⟨hev, hwEq⟩, fun ⟨hev, hwEq⟩ => ⟨g.isLt, hlay g, hev, hwEq⟩⟩

end LemmaWCheck0

end Papers.arxiv_2512_09374
