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

public import Papers.arxiv_2512_09374.OracleCatalyticSATDefs
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified `NP` Oracle and Parameter Arithmetic for Two-Round Catalytic SAT

This module defines the `NP` oracle `satOracle` (`satOracle_mem_NP`) and parameter functions used
by both the Unique-SAT Lemma (`oracle.tex:248-254`) and Theorem `thm:fsat` (`oracle.tex:266-275`):

* `SatMeta`, `SatQuery`, `encSatMeta`, `encSatQuery`: exact `sliceQueryList`-compatible framing
  encoding of all 7 query types (`q_1, q_2, q_3, q_4, q_5, q_out_len, q_out_bit`).
* `satOracle`, `satOracle_mem_NP`, and exact characterizations `mem_satOracle_q1` ..
  `mem_satOracle_qOutBit` + `reconstructZeroWeight_cblk`.
* `satM`, `satHLen`, `satB`, `satL`, `satL'`, `satWMax`, `satStride0`, `satStride1`,
  `satIsoCount` together with their arithmetic bounds and `ComputableInSpace` combinators.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Logic.PL

/-! ### 1. Block Parameters and Arithmetic Bounds -/

section SatParams

/-- Number of canonical assignment bits for an encoded CNF formula of length `n`. -/
@[expose] def satM (n : ℕ) : ℕ := n + 1

theorem satM_eq (n : ℕ) : satM n = n + 1 := rfl

/-- Header bit-width storing threshold index `j < satM n`. -/
@[expose] def satHLen (n : ℕ) : ℕ := Nat.size (n + 1) + 1

theorem satHLen_eq (n : ℕ) : satHLen n = Nat.size (n + 1) + 1 := rfl

/-- Weight bit-width per coordinate (`Δ = 1`, `satB = satHLen + 1`). -/
@[expose] def satB (n : ℕ) : ℕ := Nat.size (n + 1) + 2

theorem satB_eq (n : ℕ) : satB n = Nat.size (n + 1) + 2 := rfl

/-- Uncompressed weight-table block length `L = m * B`. -/
@[expose] def satL (n : ℕ) : ℕ := satM n * satB n

theorem satL_eq (n : ℕ) : satL n = satM n * satB n := rfl

/-- Compressed block length `L' = L - 1`. -/
@[expose] def satL' (n : ℕ) : ℕ := satL n - 1

/-- Polynomial upper bound `8 * (n + 1)^2` on `weightSum (satM n) (satB n) W y`. -/
@[expose] def satWMax (n : ℕ) : ℕ := 8 * satM n * satM n

theorem satWMax_eq (n : ℕ) : satWMax n = 8 * satM n * satM n := rfl

/-- Number of Round 0 queries per block (including 2 trailing compression trigger slots). -/
@[expose] def satStride0 (n : ℕ) : ℕ := (satWMax n + 1) * (2 * satM n + 1) + 2

theorem satStride0_eq (n : ℕ) : satStride0 n = (satWMax n + 1) * (2 * satM n + 1) + 2 := rfl

/-- Number of Round 1 restoration queries per block (including 2 trailing restoration triggers). -/
@[expose] def satStride1 (n : ℕ) : ℕ := 2 * (satWMax n + 1) + 2

theorem satStride1_eq (n : ℕ) : satStride1 n = 2 * (satWMax n + 1) + 2 := rfl

/-- Number of Round 1 isolation-emission queries (`modeUnique = true` vs `false`). -/
@[expose] def satIsoCount (modeUnique : Bool) (n : ℕ) : ℕ :=
  if modeUnique then 2 * (3 * n + 1) else satM n

theorem satIsoCount_eq (modeUnique : Bool) (n : ℕ) :
    satIsoCount modeUnique n = if modeUnique then 2 * (3 * n + 1) else satM n := rfl

/-- Polynomial upper-bounding `satL n` for all `n`. -/
@[expose] noncomputable def satPMaxL : Polynomial ℕ :=
  (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 3)

theorem satSize_eq_log_succ (n : ℕ) : Nat.size (n + 1) = Nat.log 2 (n + 1) + 1 := by
  have h1 : Nat.size (n + 1) ≤ Nat.log 2 (n + 1) + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self one_lt_two (n + 1))
  have h2 : Nat.log 2 (n + 1) < Nat.size (n + 1) := by
    by_contra hge
    have hlt : n + 1 < 2 ^ Nat.size (n + 1) := Nat.lt_size_self (n + 1)
    have hle : 2 ^ Nat.size (n + 1) ≤ 2 ^ Nat.log 2 (n + 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    have hlog := Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
    omega
  omega

theorem satM_lt_two_pow_hLen (n : ℕ) : satM n < 2 ^ satHLen n := by
  unfold satM satHLen
  have h := Nat.lt_size_self (n + 1)
  rw [pow_succ]; omega

theorem two_pow_hLen_le (n : ℕ) : 2 ^ satHLen n ≤ 4 * satM n := by
  unfold satHLen satM
  have h := two_pow_size_le_two_mul (by omega : 1 ≤ n + 1)
  rw [pow_succ]; omega

theorem two_pow_satB_le (n : ℕ) : 2 ^ satB n ≤ 8 * satM n := by
  unfold satB satM
  have h := two_pow_size_le_two_mul (by omega : 1 ≤ n + 1)
  rw [show Nat.size (n + 1) + 2 = Nat.size (n + 1) + 1 + 1 by omega, pow_succ, pow_succ]
  omega

theorem satWeightSum_le_satWMax (n : ℕ) (W y : List Bool) :
    weightSum (satM n) (satB n) W y ≤ satWMax n := by
  calc weightSum (satM n) (satB n) W y
      ≤ satM n * 2 ^ satB n := weightSum_le _ _ _ _
    _ ≤ satM n * (8 * satM n) := Nat.mul_le_mul_left _ (two_pow_satB_le n)
    _ = satWMax n := by unfold satWMax; ring

theorem satL_le_pMaxL (n : ℕ) : satL n ≤ satPMaxL.eval n := by
  have hsz : Nat.size (n + 1) ≤ n + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hev : satPMaxL.eval n = (n + 1) * (n + 3) := by simp [satPMaxL]
  rw [hev]
  unfold satL satM satB
  exact Nat.mul_le_mul_left (n + 1) (by omega)

theorem satL_ge_two (n : ℕ) : 2 ≤ satL n := by
  unfold satL satM satB
  have : 1 ≤ n + 1 := Nat.succ_pos n
  have : 2 ≤ Nat.size (n + 1) + 2 := by omega
  nlinarith

theorem satL'_add_one (n : ℕ) : satL' n + 1 = satL n := by
  have := satL_ge_two n; unfold satL'; omega

/-- Reconstructing `zeroBlockWeight B j W` directly from a compressed block
`cblk = encFixed hLen j ++ W.take (j * B) ++ W.drop ((j + 1) * B)`. -/
@[expose] def cblkZeroWeight (hLen B : ℕ) (cblk : List Bool) : List Bool :=
  let j := decFixed (cblk.take hLen)
  let body := cblk.drop hLen
  body.take (j * B) ++ List.replicate B false ++ body.drop (j * B)

theorem cblkHeader_eq {hLen j : ℕ} {body : List Bool} (hj : j < 2 ^ hLen) :
    decFixed ((encFixed hLen j ++ body).take hLen) = j := by
  rw [List.take_append_of_le_length (by rw [length_encFixed]),
    List.take_of_length_le (by rw [length_encFixed])]
  exact decFixed_encFixed hj

theorem reconstructZeroWeight_cblk {hLen B j : ℕ} {W : List Bool}
    (hj : j < 2 ^ hLen) (hW : (j + 1) * B ≤ W.length) :
    cblkZeroWeight hLen B (encFixed hLen j ++ W.take (j * B) ++ W.drop ((j + 1) * B)) =
      zeroBlockWeight B j W := by
  unfold cblkZeroWeight; rw [zeroBlockWeight_eq]
  rw [List.append_assoc]
  have hhdr : decFixed ((encFixed hLen j ++ W.take (j * B) ++ W.drop ((j + 1) * B)).take hLen) =
      j := by rw [List.append_assoc]; exact cblkHeader_eq hj
  have hdrop : (encFixed hLen j ++ W.take (j * B) ++ W.drop ((j + 1) * B)).drop hLen =
      W.take (j * B) ++ W.drop ((j + 1) * B) := by
    rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by rw [length_encFixed]),
      List.nil_append, length_encFixed, Nat.sub_self, List.drop_zero]
  rw [hhdr, hdrop]
  have htlen : (W.take (j * B)).length = j * B := by
    rw [List.length_take]; exact Nat.min_eq_left (by nlinarith)
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append, htlen, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (by omega), List.nil_append]
  simp only [List.append_assoc]

end SatParams

/-! ### 2. Unified `NP` Oracle `satOracle` -/

section SatOracle

/-- Metadata triple `(qKind, p1, p2)` inside each SAT oracle query. -/
abbrev SatMeta : Type := ℕ × ℕ × ℕ

/-- Prefix-free encoding of `SatMeta`. -/
abbrev encSatMeta : SatMeta ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

/-- Decodable structured SAT query `((x, (qKind, p1, p2)), sl)`. -/
abbrev SatQuery : Type := (List Bool × SatMeta) × List Bool

/-- Encoding of `SatQuery` matching `sliceQueryList`'s
`encPair (encPair encBits encBits) encBits ((x, encSatMeta meta), sl)` bit-for-bit. -/
abbrev encSatQuery : SatQuery ↪ List Bool :=
  encPair (encPair encBits encSatMeta) encBits

theorem encSatQuery_eq_sliceQuery (x : List Bool) (metaQ : SatMeta) (sl : List Bool) :
    encSatQuery ((x, metaQ), sl) =
      encPair (encPair encBits encBits) encBits ((x, encSatMeta metaQ), sl) := rfl

/-- Total polynomial-time decoder for `encSatQuery`. -/
def decSatQuery : Decoder encSatQuery :=
  .pair (.pair .bits (.pair .nat (.pair .nat .nat))) .bits

/-- Polynomial-time `NP` verifier for `satOracle` on `(q, y)`. -/
@[expose] def satOracleVerifier (p : SatQuery × List Bool) : Bool :=
  let x := p.1.1.1
  let qKind := p.1.1.2.1
  let p1 := p.1.1.2.2.1
  let p2 := p.1.1.2.2.2
  let sl := p.1.2
  let n := x.length
  let m := satM n
  let hLen := satHLen n
  let B := satB n
  let φ := cnfDecoder.decode x
  let y := p.2.take m
  if !satCanonical m φ y then false
  else if qKind = 0 then
    decide (weightSum m B sl y = p1)
  else if qKind = 1 then
    y.getD p2 false && decide (weightSum m B sl y = p1)
  else if qKind = 2 then
    !(y.getD p2 false) && decide (weightSum m B sl y = p1)
  else if qKind = 3 then
    let j := decFixed (sl.take hLen)
    let Wz := cblkZeroWeight hLen B sl
    y.getD j false && decide (weightSum m B Wz y = p1)
  else if qKind = 4 then
    let j := decFixed (sl.take hLen)
    let Wz := cblkZeroWeight hLen B sl
    !(y.getD j false) && decide (weightSum m B Wz y = p1)
  else if qKind = 5 then
    decide (weightSum m B sl y = p1) && decide (p2 < (encCNF (uniqueExt φ y)).length)
  else if qKind = 6 then
    decide (weightSum m B sl y = p1) && (encCNF (uniqueExt φ y)).getD p2 false
  else false

section PolyTimeOracle

attribute [local irreducible] ComputableInPolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_satOracleVerifier :
    ComputableInPolyTime satOracleVerifier (encPair encSatQuery encBits) encBool := by
  let encD := encPair encSatQuery encBits
  have hx : ComputableInPolyTime (fun p : SatQuery × List Bool => p.1.1.1) encD encBits := by
    fun_prop
  have hqk : ComputableInPolyTime (fun p : SatQuery × List Bool => p.1.1.2.1) encD encNat := by
    fun_prop
  have hp1 : ComputableInPolyTime (fun p : SatQuery × List Bool => p.1.1.2.2.1) encD encNat := by
    fun_prop
  have hp2 : ComputableInPolyTime (fun p : SatQuery × List Bool => p.1.1.2.2.2) encD encNat := by
    fun_prop
  have hsl : ComputableInPolyTime (fun p : SatQuery × List Bool => p.1.2) encD encBits := by
    fun_prop
  have hw : ComputableInPolyTime (fun p : SatQuery × List Bool => p.2) encD encBits := by
    fun_prop
  have hn : ComputableInPolyTime (fun p : SatQuery × List Bool => p.1.1.1.length) encD encUnary :=
    length_bits.comp hx
  have hm : ComputableInPolyTime (fun p : SatQuery × List Bool => satM p.1.1.1.length)
      encD encUnary :=
    unary_add' hn (const 1)
  have hlog : ComputableInPolyTime (fun p : SatQuery × List Bool => Nat.log 2 (p.1.1.1.length + 1))
      encD encUnary :=
    binary_log_two.comp (unary_to_binary.comp hm)
  have hhLen : ComputableInPolyTime (fun p : SatQuery × List Bool => satHLen p.1.1.1.length)
      encD encUnary :=
    (unary_add' hlog (const 2)).of_enc_eq fun p => by
      congr 1; unfold satHLen; rw [satSize_eq_log_succ]
  have hB : ComputableInPolyTime (fun p : SatQuery × List Bool => satB p.1.1.1.length)
      encD encUnary :=
    (unary_add' hlog (const 3)).of_enc_eq fun p => by
      congr 1; unfold satB; rw [satSize_eq_log_succ]
  have binEq : ∀ {f g : SatQuery × List Bool → ℕ},
      ComputableInPolyTime f encD encNat → ComputableInPolyTime g encD encNat →
      ComputableInPolyTime (fun p => decide (f p = g p)) encD encBool := by
    intro f g hf hg
    refine (bool_and.comp ((binary_le' hf hg).prod (binary_le' hg hf))).of_enc_eq fun p => ?_
    congr 1; simp only [Function.comp_apply]
    by_cases h : f p = g p
    · simp [h]
    · simp only [h, decide_false]; symm; rw [Bool.and_eq_false_iff]; simp; omega
  have hφ : ComputableInPolyTime (fun p : SatQuery × List Bool => cnfDecoder.decode p.1.1.1)
      encD encCNF :=
    cnfDecoder.computableInPolyTime.comp hx
  have hy : ComputableInPolyTime (fun p : SatQuery × List Bool => p.2.take (satM p.1.1.1.length))
      encD encBits :=
    bitsTakeWithInput hw hm
  have hcan : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        satCanonical (satM p.1.1.1.length) (cnfDecoder.decode p.1.1.1)
          (p.2.take (satM p.1.1.1.length))) encD encBool :=
    computableInPolyTime_satCanonical hm hφ hy
  have hwt : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        weightSum (satM p.1.1.1.length) (satB p.1.1.1.length) p.1.2
          (p.2.take (satM p.1.1.1.length))) encD encNat :=
    computableInPolyTime_weightSum hm hB hsl hy
  have hwt_eq : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        decide (weightSum (satM p.1.1.1.length) (satB p.1.1.1.length) p.1.2
          (p.2.take (satM p.1.1.1.length)) = p.1.1.2.2.1)) encD encBool :=
    binEq hwt hp1
  -- Capped unary `p2` for bit lookup in `y` (length `≤ m`) and in `encCNF (uniqueExt φ y)`
  -- (length `≤ 3 * n`): cap at `max (satM n) (3 * n + 1) = 3 * n + 1` via `min p2 (3 * n + 2)`.
  have hcapU : ComputableInPolyTime (fun p : SatQuery × List Bool => 3 * p.1.1.1.length + 2)
      encD encUnary :=
    unary_add' (unary_mul' (const 3) hn) (const 2)
  have hcapB : ComputableInPolyTime (fun p : SatQuery × List Bool => 3 * p.1.1.1.length + 2)
      encD encNat := unary_to_binary.comp hcapU
  have hp2_capB : ComputableInPolyTime
      (fun p : SatQuery × List Bool => min p.1.1.2.2.2 (3 * p.1.1.1.length + 2)) encD encNat :=
    (ite' (binary_le' hp2 hcapB) hp2 hcapB).of_enc_eq fun p => by
      by_cases h : p.1.1.2.2.2 ≤ 3 * p.1.1.1.length + 2
      · simp [h]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_ge h)]
  have hp2_capU : ComputableInPolyTime
      (fun p : SatQuery × List Bool => min p.1.1.2.2.2 (3 * p.1.1.1.length + 2)) encD encUnary :=
    binary_to_unary_bounded hp2_capB hcapU fun _ => Nat.min_le_right _ _
  have hyp2 : ComputableInPolyTime
      (fun p : SatQuery × List Bool => (p.2.take (satM p.1.1.1.length)).getD p.1.1.2.2.2 false)
      encD encBool :=
    (bitsGetDWithInput hy hp2_capU false).of_enc_eq fun p => by
      congr 1
      have htk_le : (p.2.take (satM p.1.1.1.length)).length ≤ p.1.1.1.length + 1 :=
        List.length_take_le (satM p.1.1.1.length) p.2
      by_cases h : p.1.1.2.2.2 < (p.2.take (satM p.1.1.1.length)).length
      · rw [Nat.min_eq_left (by omega : p.1.1.2.2.2 ≤ 3 * p.1.1.1.length + 2)]
      · have hge1 : (p.2.take (satM p.1.1.1.length)).length ≤ p.1.1.2.2.2 := by omega
        have hge2 : (p.2.take (satM p.1.1.1.length)).length ≤
            min p.1.1.2.2.2 (3 * p.1.1.1.length + 2) := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  -- Header `j = decFixed (sl.take hLen) < 2 ^ hLen ≤ 4 * m`, converted to unary.
  have hjB : ComputableInPolyTime
      (fun p : SatQuery × List Bool => decFixed (p.1.2.take (satHLen p.1.1.1.length)))
      encD encNat :=
    computableInPolyTime_decFixed (bitsTakeWithInput hsl hhLen)
  have hjU : ComputableInPolyTime
      (fun p : SatQuery × List Bool => decFixed (p.1.2.take (satHLen p.1.1.1.length)))
      encD encUnary := by
    refine binary_to_unary_bounded hjB (unary_mul' (const 4) hm) fun p => ?_
    calc decFixed (p.1.2.take (satHLen p.1.1.1.length))
        ≤ 2 ^ (p.1.2.take (satHLen p.1.1.1.length)).length := (decFixed_lt _).le
      _ ≤ 2 ^ satHLen p.1.1.1.length :=
          Nat.pow_le_pow_right two_pos (List.length_take_le _ _)
      _ ≤ 4 * satM p.1.1.1.length := two_pow_hLen_le _
  have hbody : ComputableInPolyTime
      (fun p : SatQuery × List Bool => p.1.2.drop (satHLen p.1.1.1.length)) encD encBits :=
    bitsDropWithInput hsl hhLen
  have hjBmul : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        decFixed (p.1.2.take (satHLen p.1.1.1.length)) * satB p.1.1.1.length) encD encUnary :=
    unary_mul' hjU hB
  have hWz : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        cblkZeroWeight (satHLen p.1.1.1.length) (satB p.1.1.1.length) p.1.2) encD encBits :=
    bitsAppend
      (bitsAppend (bitsTakeWithInput hbody hjBmul) ((bitsReplicate false).comp hB))
      (bitsDropWithInput hbody hjBmul)
  have hwtZ_eq : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        decide (weightSum (satM p.1.1.1.length) (satB p.1.1.1.length)
          (cblkZeroWeight (satHLen p.1.1.1.length) (satB p.1.1.1.length) p.1.2)
          (p.2.take (satM p.1.1.1.length)) = p.1.1.2.2.1)) encD encBool :=
    binEq (computableInPolyTime_weightSum hm hB hWz hy) hp1
  have hyj : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        (p.2.take (satM p.1.1.1.length)).getD (decFixed (p.1.2.take (satHLen p.1.1.1.length)))
          false) encD encBool :=
    bitsGetDWithInput hy hjU false
  -- Unique-SAT extension `encCNF (uniqueExt φ y)` for `qKind = 5, 6`.
  have hext : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        encCNF (uniqueExt (cnfDecoder.decode p.1.1.1) (p.2.take (satM p.1.1.1.length))))
      encD encBits :=
    encoding_comp (computableInPolyTime_uniqueExt hφ hy)
  have hextLenB : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        (encCNF (uniqueExt (cnfDecoder.decode p.1.1.1) (p.2.take (satM p.1.1.1.length)))).length)
      encD encNat :=
    unary_to_binary.comp (length_bits.comp hext)
  have hq5 : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        decide (weightSum (satM p.1.1.1.length) (satB p.1.1.1.length) p.1.2
          (p.2.take (satM p.1.1.1.length)) = p.1.1.2.2.1) &&
        decide (p.1.1.2.2.2 <
          (encCNF (uniqueExt (cnfDecoder.decode p.1.1.1)
            (p.2.take (satM p.1.1.1.length)))).length)) encD encBool :=
    bool_and.comp (hwt_eq.prod (binary_lt' hp2 hextLenB))
  have hextBit : ComputableInPolyTime
      (fun p : SatQuery × List Bool =>
        (encCNF (uniqueExt (cnfDecoder.decode p.1.1.1)
          (p.2.take (satM p.1.1.1.length)))).getD p.1.1.2.2.2 false) encD encBool := by
    have hlen_ext_u := length_bits.comp hext
    have hlen_ext_b := unary_to_binary.comp hlen_ext_u
    have hminB : ComputableInPolyTime
        (fun p : SatQuery × List Bool =>
          min p.1.1.2.2.2
            (encCNF (uniqueExt (cnfDecoder.decode p.1.1.1)
              (p.2.take (satM p.1.1.1.length)))).length) encD encNat :=
      (ite' (binary_le' hp2 hlen_ext_b) hp2 hlen_ext_b).of_enc_eq fun p => by
        by_cases h : p.1.1.2.2.2 ≤
            (encCNF (uniqueExt (cnfDecoder.decode p.1.1.1)
              (p.2.take (satM p.1.1.1.length)))).length
        · simp [h]
        · simp [h, Nat.min_eq_right (Nat.le_of_not_ge h)]
    have hminU : ComputableInPolyTime
        (fun p : SatQuery × List Bool =>
          min p.1.1.2.2.2
            (encCNF (uniqueExt (cnfDecoder.decode p.1.1.1)
              (p.2.take (satM p.1.1.1.length)))).length) encD encUnary :=
      binary_to_unary_bounded hminB hlen_ext_u fun _ => Nat.min_le_right _ _
    exact (bitsGetDWithInput hext hminU false).of_enc_eq fun p => by
      congr 1
      by_cases h : p.1.1.2.2.2 <
          (encCNF (uniqueExt (cnfDecoder.decode p.1.1.1)
            (p.2.take (satM p.1.1.1.length)))).length
      · rw [Nat.min_eq_left h.le]
      · have hge : (encCNF (uniqueExt (cnfDecoder.decode p.1.1.1)
            (p.2.take (satM p.1.1.1.length)))).length ≤ p.1.1.2.2.2 := by omega
        rw [Nat.min_eq_right hge]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  have hq1 := bool_and.comp (hyp2.prod hwt_eq)
  have hq2 := bool_and.comp ((bool_not.comp hyp2).prod hwt_eq)
  have hq3 := bool_and.comp (hyj.prod hwtZ_eq)
  have hq4 := bool_and.comp ((bool_not.comp hyj).prod hwtZ_eq)
  have hq6 := bool_and.comp (hwt_eq.prod hextBit)
  have hres := ite' (bool_not.comp hcan) (const false)
    (ite' (binEq hqk (const 0)) hwt_eq
    (ite' (binEq hqk (const 1)) hq1
    (ite' (binEq hqk (const 2)) hq2
    (ite' (binEq hqk (const 3)) hq3
    (ite' (binEq hqk (const 4)) hq4
    (ite' (binEq hqk (const 5)) hq5
    (ite' (binEq hqk (const 6)) hq6 (const false))))))))
  exact hres.of_enc_eq fun p => by
    unfold satOracleVerifier
    simp only [decide_eq_true_eq, Function.comp_apply]

end PolyTimeOracle

/-- Raw structured `NP` language for `satOracle` on `SatQuery`. -/
@[expose] def satOracleRaw : Set SatQuery :=
  { q | ∃ y : List Bool, y.length = (Polynomial.X + Polynomial.C 1).eval (encSatQuery q).length ∧
      satOracleVerifier (q, y) = true }

/-- The unified `NP` oracle language on bitstrings (`satOracle ∈ NP encBits`). -/
@[expose] def satOracle : Set (List Bool) :=
  encSatQuery '' satOracleRaw

theorem satOracle_mem_NP : satOracle ∈ NP encBits :=
  mem_NP_image decSatQuery
    ⟨Polynomial.X + Polynomial.C 1, satOracleVerifier, computableInPolyTime_satOracleVerifier,
      fun _ => Iff.rfl⟩

private theorem mem_satOracle_iff_exists_y (q : SatQuery) :
    encSatQuery q ∈ satOracle ↔
      ∃ y : List Bool, y.length = satM q.1.1.length ∧ satOracleVerifier (q, y) = true := by
  have himg : encSatQuery q ∈ satOracle ↔ q ∈ satOracleRaw :=
    ⟨fun ⟨q', hq', heq⟩ => encSatQuery.injective heq ▸ hq', fun hq => ⟨q, hq, rfl⟩⟩
  rw [himg]
  have hm_le : satM q.1.1.length ≤ (Polynomial.X + Polynomial.C 1).eval (encSatQuery q).length := by
    simp only [satM, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      length_encPair, encBits_apply]
    omega
  constructor
  · rintro ⟨w, hw, hv⟩
    have hm_w : satM q.1.1.length ≤ w.length := hw ▸ hm_le
    refine ⟨w.take (satM q.1.1.length), by rw [List.length_take, Nat.min_eq_left hm_w], ?_⟩
    have htk : (w.take (satM q.1.1.length)).take (satM q.1.1.length) =
        w.take (satM q.1.1.length) := List.take_of_length_le (List.length_take_le _ _)
    unfold satOracleVerifier at hv ⊢
    dsimp only at hv ⊢
    rwa [htk]
  · rintro ⟨y, hy, hv⟩
    let pad := List.replicate
      ((Polynomial.X + Polynomial.C 1).eval (encSatQuery q).length - y.length) false
    have hy_le : y.length ≤ (Polynomial.X + Polynomial.C 1).eval (encSatQuery q).length :=
      hy ▸ hm_le
    refine ⟨y ++ pad, by rw [List.length_append, List.length_replicate]; omega, ?_⟩
    have htk : (y ++ pad).take (satM q.1.1.length) = y := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have htk2 : y.take (satM q.1.1.length) = y := List.take_of_length_le (by omega)
    unfold satOracleVerifier at hv ⊢
    dsimp only at hv ⊢
    rw [htk]; rwa [htk2] at hv

theorem mem_satOracle_q1 (φ : CNF ℕ) (w : ℕ) (W : List Bool) :
    let x := encCNF φ
    encSatQuery ((x, (0, w, 0)), W) ∈ satOracle ↔
      ∃ y : List Bool, y.length = satM x.length ∧ satCanonical (satM x.length) φ y = true ∧
        weightSum (satM x.length) (satB x.length) W y = w := by
  intro x
  rw [mem_satOracle_iff_exists_y]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  unfold satOracleVerifier; dsimp only
  rw [cnfDecoder.decode_enc φ, List.take_of_length_le hy.le]
  cases h : satCanonical (satM x.length) φ y <;> simp

private theorem mem_satOracle_of_pred (φ : CNF ℕ) (tag p1 p2 : ℕ) (W : List Bool)
    (P : List Bool → Prop)
    (hP : ∀ y : List Bool, y.length = satM (encCNF φ).length →
      satCanonical (satM (encCNF φ).length) φ y = true →
      (satOracleVerifier (((encCNF φ, (tag, p1, p2)), W), y) = true ↔ P y)) :
    encSatQuery ((encCNF φ, (tag, p1, p2)), W) ∈ satOracle ↔
      ∃ y : List Bool, y.length = satM (encCNF φ).length ∧
        satCanonical (satM (encCNF φ).length) φ y = true ∧ P y := by
  rw [mem_satOracle_iff_exists_y]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  by_cases hc : satCanonical (satM (encCNF φ).length) φ y = true
  · simp [hc, hP y hy hc]
  · unfold satOracleVerifier; dsimp only
    rw [cnfDecoder.decode_enc φ, List.take_of_length_le hy.le]
    have hcf : satCanonical (satM (encCNF φ).length) φ y = false := Bool.eq_false_iff.mpr hc
    simp [hcf]

theorem mem_satOracle_q2 (φ : CNF ℕ) (w j : ℕ) (W : List Bool) :
    let x := encCNF φ
    encSatQuery ((x, (1, w, j)), W) ∈ satOracle ↔
      ∃ y : List Bool, y.length = satM x.length ∧ satCanonical (satM x.length) φ y = true ∧
        y.getD j false = true ∧ weightSum (satM x.length) (satB x.length) W y = w :=
  mem_satOracle_of_pred φ 1 w j W _ fun y hy hc => by
    unfold satOracleVerifier; dsimp only
    rw [cnfDecoder.decode_enc φ, List.take_of_length_le hy.le, hc]; simp [Bool.and_eq_true]

theorem mem_satOracle_q3 (φ : CNF ℕ) (w j : ℕ) (W : List Bool) :
    let x := encCNF φ
    encSatQuery ((x, (2, w, j)), W) ∈ satOracle ↔
      ∃ y : List Bool, y.length = satM x.length ∧ satCanonical (satM x.length) φ y = true ∧
        y.getD j false = false ∧ weightSum (satM x.length) (satB x.length) W y = w :=
  mem_satOracle_of_pred φ 2 w j W _ fun y hy hc => by
    unfold satOracleVerifier; dsimp only
    rw [cnfDecoder.decode_enc φ, List.take_of_length_le hy.le, hc]; simp [Bool.and_eq_true]

theorem mem_satOracle_q4 (φ : CNF ℕ) (w j : ℕ) (W : List Bool)
    (hj : j < 2 ^ satHLen (encCNF φ).length)
    (hW : (j + 1) * satB (encCNF φ).length ≤ W.length) :
    let x := encCNF φ
    let cblk := encFixed (satHLen x.length) j ++ W.take (j * satB x.length) ++
      W.drop ((j + 1) * satB x.length)
    encSatQuery ((x, (3, w, 0)), cblk) ∈ satOracle ↔
      ∃ y : List Bool, y.length = satM x.length ∧ satCanonical (satM x.length) φ y = true ∧
        y.getD j false = true ∧
        weightSum (satM x.length) (satB x.length) (zeroBlockWeight (satB x.length) j W) y = w := by
  intro x cblk
  rw [mem_satOracle_iff_exists_y]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  unfold satOracleVerifier; dsimp only
  rw [cnfDecoder.decode_enc φ, List.take_of_length_le hy.le,
    reconstructZeroWeight_cblk hj hW]
  have hhdr : decFixed (cblk.take (satHLen x.length)) = j := by
    dsimp only [cblk]; rw [List.append_assoc]; exact cblkHeader_eq hj
  rw [hhdr]
  cases h : satCanonical (satM x.length) φ y <;> simp [Bool.and_eq_true, x]

theorem mem_satOracle_q5 (φ : CNF ℕ) (w j : ℕ) (W : List Bool)
    (hj : j < 2 ^ satHLen (encCNF φ).length)
    (hW : (j + 1) * satB (encCNF φ).length ≤ W.length) :
    let x := encCNF φ
    let cblk := encFixed (satHLen x.length) j ++ W.take (j * satB x.length) ++
      W.drop ((j + 1) * satB x.length)
    encSatQuery ((x, (4, w, 0)), cblk) ∈ satOracle ↔
      ∃ y : List Bool, y.length = satM x.length ∧ satCanonical (satM x.length) φ y = true ∧
        y.getD j false = false ∧
        weightSum (satM x.length) (satB x.length) (zeroBlockWeight (satB x.length) j W) y = w := by
  intro x cblk
  rw [mem_satOracle_iff_exists_y]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  unfold satOracleVerifier; dsimp only
  rw [cnfDecoder.decode_enc φ, List.take_of_length_le hy.le,
    reconstructZeroWeight_cblk hj hW]
  have hhdr : decFixed (cblk.take (satHLen x.length)) = j := by
    dsimp only [cblk]; rw [List.append_assoc]; exact cblkHeader_eq hj
  rw [hhdr]
  cases h : satCanonical (satM x.length) φ y <;> simp [Bool.and_eq_true, x]

theorem mem_satOracle_qOutLen (φ : CNF ℕ) (wMin t : ℕ) (W : List Bool) :
    let x := encCNF φ
    encSatQuery ((x, (5, wMin, t)), W) ∈ satOracle ↔
      ∃ y : List Bool, y.length = satM x.length ∧ satCanonical (satM x.length) φ y = true ∧
        weightSum (satM x.length) (satB x.length) W y = wMin ∧
        t < (encCNF (uniqueExt φ y)).length :=
  mem_satOracle_of_pred φ 5 wMin t W _ fun y hy hc => by
    unfold satOracleVerifier; dsimp only
    rw [cnfDecoder.decode_enc φ, List.take_of_length_le hy.le, hc]; simp [Bool.and_eq_true]

theorem mem_satOracle_qOutBit (φ : CNF ℕ) (wMin t : ℕ) (W : List Bool) :
    let x := encCNF φ
    encSatQuery ((x, (6, wMin, t)), W) ∈ satOracle ↔
      ∃ y : List Bool, y.length = satM x.length ∧ satCanonical (satM x.length) φ y = true ∧
        weightSum (satM x.length) (satB x.length) W y = wMin ∧
        (encCNF (uniqueExt φ y)).getD t false = true :=
  mem_satOracle_of_pred φ 6 wMin t W _ fun y hy hc => by
    unfold satOracleVerifier; dsimp only
    rw [cnfDecoder.decode_enc φ, List.take_of_length_le hy.le, hc]; simp [Bool.and_eq_true]

end SatOracle

/-! ### 3. `ComputableInSpace` Combinators for SAT Parameters and `encSatMeta` -/

section SatSpaceCombinators

open _root_.Turing.MultiTapeTM.ComputableInSpace

theorem budget_satM {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satM (n a)) encIn encNat Bs :=
  budget_natSucc hn

theorem budget_satHLen {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satHLen (n a)) encIn encNat Bs :=
  budget_natSucc (budget_natSize (budget_natSucc hn))

theorem budget_satB {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satB (n a)) encIn encNat Bs :=
  budget_natAdd (budget_natSize (budget_natSucc hn)) (budget_const 2)

theorem budget_satL {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satL (n a)) encIn encNat Bs :=
  budget_natMul (budget_satM hn) (budget_satB hn)

theorem budget_satL' {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satL' (n a)) encIn encNat Bs :=
  budget_natSub (budget_satL hn) (budget_const 1)

theorem budget_satWMax {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satWMax (n a)) encIn encNat Bs :=
  budget_natMul (budget_natMul (budget_const 8) (budget_satM hn)) (budget_satM hn)

theorem budget_satStride0 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satStride0 (n a)) encIn encNat Bs :=
  budget_natAdd
    (budget_natMul (budget_natSucc (budget_satWMax hn))
      (budget_natSucc (budget_natMul (budget_const 2) (budget_satM hn))))
    (budget_const 2)

theorem budget_satStride1 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satStride1 (n a)) encIn encNat Bs :=
  budget_natAdd (budget_natMul (budget_const 2) (budget_natSucc (budget_satWMax hn)))
    (budget_const 2)

theorem budget_satIsoCount {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (modeUnique : Bool)
    {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satIsoCount modeUnique (n a)) encIn encNat Bs := by
  cases modeUnique with
  | true =>
    exact budget_natMul (budget_const 2) (budget_natSucc (budget_natMul (budget_const 3) hn))
  | false => exact budget_satM hn

theorem budget_encSatMeta {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {q p1 p2 : α → ℕ}
    (hq : ComputableInSpace q encIn encNat Bs) (hp1 : ComputableInSpace p1 encIn encNat Bs)
    (hp2 : ComputableInSpace p2 encIn encNat Bs) :
    ComputableInSpace (fun a => encSatMeta (q a, p1 a, p2 a)) encIn encBits Bs :=
  (budget_prod hq (budget_prod hp1 hp2)).of_enc_eq fun _ => rfl

end SatSpaceCombinators

end Papers.arxiv_2512_09374
