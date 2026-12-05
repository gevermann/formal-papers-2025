module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03645.DualDecoder
public import Papers.arxiv_2510_03645.QuantumPrimitives

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Quantum Oracle Circuit for Yamakawa–Zhandry Sampling

This module constructs the uniform polynomial-size quantum oracle circuit family
`yzQuantumSampler : Cslib.Quantum.UniformOracleCircuitFamily` implementing the Yamakawa–Zhandry
(YZ) Fourier-duality sampling algorithm for `yzCode n`:

1. **Stage 0 (`clearPrefixCodes`)**: resets the classical input prefix `encPair encUnary encBits
   (n, [])` back to `|0⟩` so the entire register starts in the all-zero state.
2. **Stage 1 (`groverBlockCodes`)**: independently performs one Grover iteration per block `i < n`
   on `(x_i, a_i)` (with `B_n + 1` qubits, marking `O_i(x_i) = false ∧ a_i = false`), making `2 n`
   coherent oracle queries in total and producing the exact product state `ψ₁`.
3. **Stages 2–5 (`postStageCodes`)**: oracle-free unitary consisting of `H_x` (Stage 2), `H_u` and
   reversible dual encoding `|e⟩|u⟩ ↦ |e + yzDualEncode n u⟩|u⟩` (Stage 3), reversible dual
   list-decoding uncomputation `|y⟩|u⟩ ↦ |y⟩|u ⊕ yzDualDecode n y⟩` (Stage 4), and final `H_x`
   followed by swapping `R_x` to the declared output prefix `[0, yzOutBits n)` (Stage 5).

## Main definitions

* `Papers.arxiv_2510_03645.yzQuantumSampler`: the uniform polynomial-size quantum oracle circuit
  family (`Cslib.Quantum.UniformOracleCircuitFamily`).
* `Papers.arxiv_2510_03645.yzSampPack`, `yzSampOutPack`, `yzBlockSlice`, `yzGroverBlockAmp`:
  register-packing maps and exact post-Grover block amplitudes.

## Main results

* `Papers.arxiv_2510_03645.wellFormed_yzSamplerDesc`: every gate code in `yzSamplerDesc n ℓ` is
  well-formed on `yzSampWidth n ℓ` qubits.
* `Papers.arxiv_2510_03645.computableInPolyTime_yzSamplerDesc`: polynomial-time uniformity of
  `yzSamplerDesc`.
* `Papers.arxiv_2510_03645.yzQuantumSampler_queryCount`: `yzQuantumSampler` makes exactly `2 n`
  oracle queries.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.BitString Cslib.Quantum Cslib.Quantum.GateCode Cslib.Quantum.Reversible
open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Chosen uniform encoder and decoder circuits -/

/-- Chosen uniform polynomial-size Boolean encoder circuit for `yzDualEncode`. -/
noncomputable def yzEncCirc (n : ℕ) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (yzDualBits n) (yzOutBits n) :=
  Classical.choose exists_uniformCircuit_yzDualEncode n

/-- Chosen uniform polynomial-size Boolean decoder circuit for `yzDualDecodeBits`. -/
noncomputable def yzDecCirc (n : ℕ) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (yzOutBits n) (yzDualBits n) :=
  Classical.choose exists_uniformCircuit_yzDualDecode n

theorem computableInPolyTime_yzEncCirc :
    ComputableInPolyTime (fun n => (yzEncCirc n).code) encUnary Cslib.Circuits.Boolean.encCode :=
  (Classical.choose_spec exists_uniformCircuit_yzDualEncode).1

theorem yzEncCirc_eval (n : ℕ) (u : BitString (yzDualBits n)) :
    (yzEncCirc n).eval Cslib.Circuits.Boolean.interpretation u = yzDualEncode n u :=
  (Classical.choose_spec exists_uniformCircuit_yzDualEncode).2 n u

theorem computableInPolyTime_yzDecCirc :
    ComputableInPolyTime (fun n => (yzDecCirc n).code) encUnary Cslib.Circuits.Boolean.encCode :=
  (Classical.choose_spec exists_uniformCircuit_yzDualDecode).1

theorem yzDecCirc_eval {n : ℕ} (hn : 1 ≤ n)
    (u : BitString (yzDualBits n)) (e : BitString (yzOutBits n))
    (he : blockHWBits n e ≤ 3 * n / 5)
    (huniq : ∀ v ∈ yzDualCode n, v ≠ 0 → 3 * n / 5 < blockHWBits n (e + v)) :
    (yzDecCirc n).eval Cslib.Circuits.Boolean.interpretation (yzDualEncode n u + e) = u :=
  (Classical.choose_spec exists_uniformCircuit_yzDualDecode).2 n hn u e he huniq

/-! ### 2. Register layout and pure gate-code builders -/

/-- Prefix width covering both the encoded classical input `(n, x)` and the `(query, response)`
registers. -/
def yzSampPrefW (n ℓ : ℕ) : ℕ :=
  max (2 * n + 1 + ℓ) (yzSymBits n + 1)

/-- Starting wire of the `yzOutBits n`-qubit main register `R_x`. -/
def yzSampXStart (n ℓ : ℕ) : ℕ :=
  max (yzSampPrefW n ℓ) (yzOutBits n)

/-- Starting wire of the `n`-qubit Grover ancilla register `R_a`. -/
def yzSampAStart (n ℓ : ℕ) : ℕ :=
  yzSampXStart n ℓ + yzOutBits n

/-- Starting wire of the `yzDualBits n`-qubit dual message register `R_u`. -/
def yzSampUStart (n ℓ : ℕ) : ℕ :=
  yzSampAStart n ℓ + n

/-- Starting wire of the clean scratch ancilla register `R_anc`. -/
def yzSampAncStart (n ℓ : ℕ) : ℕ :=
  yzSampUStart n ℓ + yzDualBits n

/-- Clean ancilla count parameterized by encoder/decoder gate counts. -/
def yzSampAncSizeOf (n encLen decLen : ℕ) : ℕ :=
  max (yzBlockBits n + 1)
    (max (yzDualBits n + encLen + 1) (yzOutBits n + decLen + 1))

/-- Total circuit width parameterized by encoder/decoder gate counts. -/
@[expose] def yzSampWidthOf (n ℓ encLen decLen : ℕ) : ℕ :=
  yzSampAncStart n ℓ + yzSampAncSizeOf n encLen decLen

/-- Clean ancilla count of `yzQuantumSampler` at security parameter `n`. -/
noncomputable def yzSampAncSize (n : ℕ) : ℕ :=
  yzSampAncSizeOf n (yzEncCirc n).code.1.length (yzDecCirc n).code.1.length

/-- Total width of `yzQuantumSampler` at security parameter `n` and auxiliary input length `ℓ`. -/
@[expose] noncomputable def yzSampWidth (n ℓ : ℕ) : ℕ :=
  yzSampWidthOf n ℓ (yzEncCirc n).code.1.length (yzDecCirc n).code.1.length

/-- Stage 0: XOR out the fixed classical input prefix `encPair encUnary encBits (n, [])`. -/
def clearPrefixCodes (n : ℕ) : List GateCode :=
  setBitsCodes 0 (encPair encUnary encBits (n, []))

/-- Phase oracle on block `(bx .. bx + B - 1, a)` marking `O_bool(lowBits w i ++ x_i) = false` and
`a = false` using two coherent XOR queries and clean query/response prefix wires `[0, w + B]`. -/
def groverOraclePhaseCodes (w B bx a i : ℕ) : OracleCircuit :=
  let pre : List GateCode := setBitsCodes 0 (lowBits w i) ++ swapBlockCodes w bx B
  let Qw := w + B
  let phase : List GateCode :=
    [(false, Qw, []), (false, a, [])] ++ czCodes Qw a ++ [(false, a, []), (false, Qw, [])]
  liftCodes pre ++ [.query] ++ liftCodes phase ++ [.query] ++ liftCodes pre.reverse

/-- Grover diffusion operator `I - 2 |+^{B+1}⟩⟨+^{B+1}|` on `(bx .. bx + B - 1, a)`. -/
def groverDiffusionCodes (bx B a anc : ℕ) : List GateCode :=
  let H_blk : List GateCode := hadamardCodes bx B ++ [(true, a, [])]
  let X_blk : List GateCode := xLayerCodes bx B ++ [(false, a, [])]
  H_blk ++ X_blk ++ mczBlockPlusOne bx B a anc ++ X_blk ++ H_blk

/-- One complete Grover iteration on block `i` (`(x_i, a_i)`). -/
def groverBlockCodes (w B xStart aStart ancStart i : ℕ) : OracleCircuit :=
  let bx := xStart + i * B
  let a := aStart + i
  liftCodes (hadamardCodes bx B ++ [(true, a, [])]) ++
    groverOraclePhaseCodes w B bx a i ++
    liftCodes (groverDiffusionCodes bx B a ancStart)

/-- Stage 2–5 oracle-free postprocessing circuit: `H_x`, `H_u + Enc`, `Dec`, `H_x + Swap`. -/
def postStageCodes (n xStart uStart ancStart : ℕ)
    (encCode decCode : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let N := yzOutBits n
  let K := yzDualBits n
  hadamardCodes xStart N ++
    hadamardCodes uStart K ++
    reversibleXorCodes uStart xStart ancStart K encCode ++
    reversibleXorCodes xStart uStart ancStart N decCode ++
    hadamardCodes xStart N ++
    swapBlockCodes 0 xStart N

/-- Full instruction list parameterized by explicit encoder/decoder circuit codes. -/
def yzSamplerInstructionsOf (n ℓ : ℕ)
    (encCode decCode : List (Op × List ℕ) × List ℕ) : OracleCircuit :=
  let w := yzFieldDeg n
  let B := yzBlockBits n
  let xStart := yzSampXStart n ℓ
  let aStart := yzSampAStart n ℓ
  let uStart := yzSampUStart n ℓ
  let ancStart := yzSampAncStart n ℓ
  liftCodes (clearPrefixCodes n) ++
    ((List.range n).flatMap fun i => groverBlockCodes w B xStart aStart ancStart i) ++
    liftCodes (postStageCodes n xStart uStart ancStart encCode decCode)

/-- Full oracle-circuit description parameterized by explicit encoder/decoder circuit codes. -/
@[expose] def yzSamplerDescOf (n ℓ : ℕ)
    (encCode decCode : List (Op × List ℕ) × List ℕ) : OracleCircuitDescription where
  width := yzSampWidthOf n ℓ encCode.1.length decCode.1.length
  queryWidth := yzSymBits n
  responseWidth := 1
  quantumInputWidth := 0
  outputWidth := yzOutBits n
  instructions := yzSamplerInstructionsOf n ℓ encCode decCode

/-- Post-stage gate codes instantiated with the chosen encoder and decoder circuits. -/
noncomputable def yzPostStageCodes (n ℓ : ℕ) : List GateCode :=
  postStageCodes n (yzSampXStart n ℓ) (yzSampUStart n ℓ) (yzSampAncStart n ℓ)
    (yzEncCirc n).code (yzDecCirc n).code

/-- Concrete description of `yzQuantumSampler` at `(n, ℓ)`. -/
@[expose] noncomputable def yzSamplerDesc (n ℓ : ℕ) : OracleCircuitDescription :=
  yzSamplerDescOf n ℓ (yzEncCirc n).code (yzDecCirc n).code

/-! ### 2a. Layout arithmetic and gate-builder semantic API -/

theorem yzSampPrefW_eq (n ℓ : ℕ) :
    yzSampPrefW n ℓ = max (2 * n + 1 + ℓ) (yzSymBits n + 1) := by rfl
theorem yzSampXStart_eq (n ℓ : ℕ) :
    yzSampXStart n ℓ = max (yzSampPrefW n ℓ) (yzOutBits n) := by rfl
theorem yzSampAStart_eq (n ℓ : ℕ) : yzSampAStart n ℓ = yzSampXStart n ℓ + yzOutBits n := by rfl
theorem yzSampUStart_eq (n ℓ : ℕ) : yzSampUStart n ℓ = yzSampAStart n ℓ + n := by rfl
theorem yzSampAncStart_eq (n ℓ : ℕ) : yzSampAncStart n ℓ = yzSampUStart n ℓ + yzDualBits n := by rfl
theorem yzSampAncSize_eq (n : ℕ) :
    yzSampAncSize n = max (yzBlockBits n + 1)
      (max (yzDualBits n + (yzEncCirc n).code.1.length + 1)
        (yzOutBits n + (yzDecCirc n).code.1.length + 1)) := by rfl
theorem yzSampWidth_eq (n ℓ : ℕ) :
    yzSampWidth n ℓ = yzSampAncStart n ℓ + yzSampAncSize n := by rfl
theorem clearPrefixCodes_eq (n : ℕ) :
    clearPrefixCodes n = setBitsCodes 0 (encPair encUnary encBits (n, [])) := by rfl
theorem groverOraclePhaseCodes_eq (w B bx a i : ℕ) :
    groverOraclePhaseCodes w B bx a i =
      let pre : List GateCode := setBitsCodes 0 (lowBits w i) ++ swapBlockCodes w bx B
      let Qw := w + B
      let phase : List GateCode :=
        [(false, Qw, []), (false, a, [])] ++ czCodes Qw a ++ [(false, a, []), (false, Qw, [])]
      liftCodes pre ++ [.query] ++ liftCodes phase ++ [.query] ++ liftCodes pre.reverse := by rfl
theorem groverDiffusionCodes_eq (bx B a anc : ℕ) :
    groverDiffusionCodes bx B a anc =
      let H_blk : List GateCode := hadamardCodes bx B ++ [(true, a, [])]
      let X_blk : List GateCode := xLayerCodes bx B ++ [(false, a, [])]
      H_blk ++ X_blk ++ mczBlockPlusOne bx B a anc ++ X_blk ++ H_blk := by rfl
theorem groverBlockCodes_eq (w B xStart aStart ancStart i : ℕ) :
    groverBlockCodes w B xStart aStart ancStart i =
      let bx := xStart + i * B
      let a := aStart + i
      liftCodes (hadamardCodes bx B ++ [(true, a, [])]) ++
        groverOraclePhaseCodes w B bx a i ++
        liftCodes (groverDiffusionCodes bx B a ancStart) := by rfl
theorem postStageCodes_eq (n xStart uStart ancStart : ℕ)
    (encCode decCode : List (Op × List ℕ) × List ℕ) :
    postStageCodes n xStart uStart ancStart encCode decCode =
      hadamardCodes xStart (yzOutBits n) ++
        hadamardCodes uStart (yzDualBits n) ++
        reversibleXorCodes uStart xStart ancStart (yzDualBits n) encCode ++
        reversibleXorCodes xStart uStart ancStart (yzOutBits n) decCode ++
        hadamardCodes xStart (yzOutBits n) ++
        swapBlockCodes 0 xStart (yzOutBits n) := by rfl
theorem yzPostStageCodes_eq (n ℓ : ℕ) :
    yzPostStageCodes n ℓ =
      postStageCodes n (yzSampXStart n ℓ) (yzSampUStart n ℓ) (yzSampAncStart n ℓ)
        (yzEncCirc n).code (yzDecCirc n).code := by rfl
theorem yzSamplerInstructionsOf_eq (n ℓ : ℕ)
    (encCode decCode : List (Op × List ℕ) × List ℕ) :
    yzSamplerInstructionsOf n ℓ encCode decCode =
      liftCodes (clearPrefixCodes n) ++
        ((List.range n).flatMap fun i =>
          groverBlockCodes (yzFieldDeg n) (yzBlockBits n) (yzSampXStart n ℓ)
            (yzSampAStart n ℓ) (yzSampAncStart n ℓ) i) ++
        liftCodes (postStageCodes n (yzSampXStart n ℓ) (yzSampUStart n ℓ)
          (yzSampAncStart n ℓ) encCode decCode) := by rfl

/-! ### 3. Well-formedness and query-count bounds -/

theorem yzBlockBits_ge_two {n : ℕ} (hn : 1 ≤ n) : 2 ≤ yzBlockBits n := by
  have hw := yzFieldDeg_ge_two n
  rw [yzBlockBits_eq, yzFolding_eq]
  nlinarith

private theorem wellFormed_hadamardCodes {W o p : ℕ} (h : o + p ≤ W) :
    ∀ g ∈ hadamardCodes o p, GateCode.WellFormed W g := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have hj' := List.mem_range.mp hj
  exact ⟨by omega, rfl⟩

theorem wellFormed_groverOraclePhaseCodes {w B W bx a i : ℕ}
    (hbx : w + B ≤ bx) (hbxW : bx + B ≤ W) (ha : w + B < a) (haW : a < W) :
    ∀ g ∈ groverOraclePhaseCodes w B bx a i, g.WellFormed (w + B) 1 W := by
  have hpre : IsClassical W (setBitsCodes 0 (lowBits w i) ++ swapBlockCodes w bx B) :=
    IsClassical.append.mpr
      ⟨isClassical_setBitsCodes (by rw [zero_add, length_lowBits]; omega),
        isClassical_swapBlockCodes hbx hbxW⟩
  have hcz := wellFormed_czCodes (W := W) (c := w + B) (t := a) (by omega) haW (by omega)
  have hphase : ∀ g ∈ ([(false, w + B, []), (false, a, [])] ++ czCodes (w + B) a ++
      [(false, a, []), (false, w + B, [])] : List GateCode), GateCode.WellFormed W g := by
    intro g hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (((rfl | rfl) | hczm) | (rfl | rfl))
    · exact ⟨by simp, by simp, by simp; omega⟩
    · exact ⟨by simp, by simp, by simp; omega⟩
    · exact hcz g hczm
    · exact ⟨by simp, by simp, by simp; omega⟩
    · exact ⟨by simp, by simp, by simp; omega⟩
  intro g hg
  unfold groverOraclePhaseCodes at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with ((((h | rfl) | h) | rfl) | h)
  · exact wellFormed_liftCodes (fun c hc => (hpre c hc).2) g h
  · change w + B + 1 ≤ W; omega
  · exact wellFormed_liftCodes hphase g h
  · change w + B + 1 ≤ W; omega
  · exact wellFormed_liftCodes (fun c hc => (isClassical_reverse hpre c hc).2) g h

theorem wellFormed_groverDiffusionCodes {W bx B a anc : ℕ}
    (hB : 2 ≤ B) (hdisj : bx + B ≤ anc) (ha : a < anc) (hW : anc + (B - 1) ≤ W) :
    ∀ g ∈ groverDiffusionCodes bx B a anc, GateCode.WellFormed W g := by
  have hH1 := wellFormed_hadamardCodes (W := W) (o := bx) (p := B) (by omega)
  have hX1 := isClassical_xLayerCodes (W := W) (offset := bx) (len := B) (by omega)
  have hM := wellFormed_mczBlockPlusOne hB hdisj ha hW
  intro g hg
  unfold groverDiffusionCodes at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (((((h | rfl) | (h | rfl)) | h) | (h | rfl)) | (h | rfl))
  · exact hH1 g h
  · exact ⟨by omega, rfl⟩
  · exact (hX1 g h).2
  · exact ⟨by simp, by simp, by simp; omega⟩
  · exact hM g h
  · exact (hX1 g h).2
  · exact ⟨by simp, by simp, by simp; omega⟩
  · exact hH1 g h
  · exact ⟨by omega, rfl⟩

theorem wellFormed_yzSamplerDesc (n ℓ : ℕ) : (yzSamplerDesc n ℓ).WellFormed ⟨n, ℓ⟩ := by
  let encCode := (yzEncCirc n).code
  let decCode := (yzDecCirc n).code
  let w := yzFieldDeg n
  let B := yzBlockBits n
  let N := yzOutBits n
  let K := yzDualBits n
  let xStart := yzSampXStart n ℓ
  let aStart := yzSampAStart n ℓ
  let uStart := yzSampUStart n ℓ
  let ancStart := yzSampAncStart n ℓ
  let W := yzSampWidth n ℓ
  have hpref1 : 2 * n + 1 + ℓ ≤ yzSampPrefW n ℓ := le_max_left _ _
  have hpref2 : yzSymBits n + 1 ≤ yzSampPrefW n ℓ := le_max_right _ _
  have hx1 : yzSampPrefW n ℓ ≤ xStart := le_max_left _ _
  have hx2 : N ≤ xStart := le_max_right _ _
  have hsym : yzSymBits n = w + B := yzSymBits_eq n
  have hN_eq : N = n * B := yzOutBits_eq n
  have hanc_B : B + 1 ≤ yzSampAncSize n := le_max_left _ _
  have hanc_enc : K + encCode.1.length + 1 ≤ yzSampAncSize n :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hanc_dec : N + decCode.1.length + 1 ≤ yzSampAncSize n :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hW_def : W = ancStart + yzSampAncSize n := rfl
  have hancStart_def : ancStart = uStart + K := rfl
  have huStart_def : uStart = aStart + n := rfl
  have haStart_def : aStart = xStart + N := rfl
  refine ⟨by change 2 * n + 1 + ℓ + 0 ≤ W; omega,
    by change yzSymBits n + 1 ≤ W; omega,
    by change N ≤ W; omega, ?_⟩
  change ∀ g ∈ yzSamplerInstructionsOf n ℓ encCode decCode, g.WellFormed (yzSymBits n) 1 W
  intro g hg
  unfold yzSamplerInstructionsOf at hg
  simp only [List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · refine wellFormed_liftCodes (fun c hc => ?_) g hg
    have hcl := isClassical_setBitsCodes (W := W) (offset := 0)
      (bits := encPair encUnary encBits (n, []))
      (by simp only [zero_add, length_encPair, encUnary_apply, List.length_replicate,
        encBits_apply, List.length_nil]; omega)
    exact (hcl c hc).2
  · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have hi_lt : i < n := List.mem_range.mp hi
    have hn1 : 1 ≤ n := by omega
    have hB2 : 2 ≤ B := yzBlockBits_ge_two hn1
    have hbx_end : xStart + i * B + B ≤ aStart := by
      have hmul : (i + 1) * B ≤ n * B := Nat.mul_le_mul_right B (by omega)
      have h1 : i * B + B = (i + 1) * B := by ring
      omega
    change g ∈ groverBlockCodes w B xStart aStart ancStart i at hg
    unfold groverBlockCodes at hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · refine wellFormed_liftCodes (fun c hc => ?_) g hg
      rcases List.mem_append.mp hc with hc | hc
      · exact wellFormed_hadamardCodes (by omega) c hc
      · rw [List.mem_singleton.mp hc]; exact ⟨by omega, rfl⟩
    · rw [hsym]
      exact wellFormed_groverOraclePhaseCodes (by omega) (by omega) (by omega) (by omega) g hg
    · refine wellFormed_liftCodes (fun c hc => ?_) g hg
      exact wellFormed_groverDiffusionCodes hB2 (by omega) (by omega) (by omega) c hc
  · refine wellFormed_liftCodes (fun c hc => ?_) g hg
    change c ∈ postStageCodes n xStart uStart ancStart encCode decCode at hc
    unfold postStageCodes at hc
    simp only [List.mem_append] at hc
    have henc_out : encCode.2.length = N := by dsimp only [encCode, N]; simp [Circuit.code]
    have hdec_out : decCode.2.length = K := by dsimp only [decCode, K]; simp [Circuit.code]
    rcases hc with (((((h | h) | h) | h) | h) | h)
    · exact wellFormed_hadamardCodes (by omega) c h
    · exact wellFormed_hadamardCodes (by omega) c h
    · exact (isClassical_reversibleXorCodes (by omega) (by omega) (by omega) c h).2
    · exact (isClassical_reversibleXorCodes (by omega) (by omega) (by omega) c h).2
    · exact wellFormed_hadamardCodes (by omega) c h
    · exact (isClassical_swapBlockCodes (by omega) (by omega) c h).2

theorem yzSamplerInstructions_queryCount (n ℓ : ℕ)
    (encCode decCode : List (Op × List ℕ) × List ℕ) :
    OracleCircuit.queryCount (yzSamplerInstructionsOf n ℓ encCode decCode) = 2 * n := by
  have hq1 : OracleCircuit.queryCount ([OracleGateCode.query] : OracleCircuit) = 1 := rfl
  have hblk (i : ℕ) :
      OracleCircuit.queryCount
        (groverBlockCodes (yzFieldDeg n) (yzBlockBits n) (yzSampXStart n ℓ)
          (yzSampAStart n ℓ) (yzSampAncStart n ℓ) i) = 2 := by
    unfold groverBlockCodes groverOraclePhaseCodes
    simp only [OracleCircuit.queryCount_append, queryCount_liftCodes, hq1]
  unfold yzSamplerInstructionsOf
  simp only [OracleCircuit.queryCount_append, queryCount_liftCodes, zero_add, add_zero]
  have hfm : ∀ (l : List ℕ) (f : ℕ → OracleCircuit),
      OracleCircuit.queryCount (l.flatMap f) =
        (l.map fun i => OracleCircuit.queryCount (f i)).sum := by
    intro l f
    induction l with
    | nil => simp [OracleCircuit.queryCount]
    | cons hd tl ih =>
      simp [OracleCircuit.queryCount_append, ih]
  rw [hfm]
  have hmap : ((List.range n).map fun i =>
      OracleCircuit.queryCount (groverBlockCodes (yzFieldDeg n) (yzBlockBits n)
        (yzSampXStart n ℓ) (yzSampAStart n ℓ) (yzSampAncStart n ℓ) i)) =
      List.replicate n 2 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [hblk]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

/-! ### 4. Polynomial-time description generator and `yzQuantumSampler` -/

@[fun_prop]
private theorem computableInPolyTime_hadamardCodes :
    ComputableInPolyTime (fun p : ℕ × ℕ => hadamardCodes p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
  unfold hadamardCodes
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_yzBlockBits' :
    ComputableInPolyTime yzBlockBits encUnary encUnary := by
  have h : ComputableInPolyTime (fun n => yzFolding n * yzFieldDeg n) encUnary encUnary := by
    fun_prop
  exact h.of_enc_eq fun n => by simp only [yzBlockBits_eq]

@[fun_prop]
private theorem computableInPolyTime_yzSymBits' :
    ComputableInPolyTime yzSymBits encUnary encUnary := by
  have h : ComputableInPolyTime (fun n => yzFieldDeg n + yzBlockBits n) encUnary encUnary := by
    fun_prop
  exact h.of_enc_eq fun n => by simp only [yzSymBits_eq]

@[fun_prop]
private theorem computableInPolyTime_clearPrefixCodes :
    ComputableInPolyTime clearPrefixCodes encUnary (encList encGateCode) := by
  have henc_in : ComputableInPolyTime (fun n : ℕ => encPair encUnary encBits (n, []))
      encUnary encBits :=
    (of_eq (f := encPair encUnary encBits) (encIn := encPair encUnary encBits)
      (encOut := encBits) fun _ => rfl).comp (id'.prod (const []))
  exact (computableInPolyTime_setBitsCodes.comp ((const 0).prod henc_in)).of_enc_eq fun n => by
    simp only [Function.comp_def, clearPrefixCodes]

@[fun_prop]
private theorem computableInPolyTime_groverOraclePhaseCodes :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => groverOraclePhaseCodes p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      (encList encOracleGateCode) := by
  let encIn := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1) encIn encUnary := by fun_prop
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) encIn encUnary := by fun_prop
  have hbx : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) encIn encUnary := by
    fun_prop
  have ha : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) encIn encUnary := by
    fun_prop
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) encIn encUnary := by
    fun_prop
  have hpre : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => setBitsCodes 0 (lowBits p.1 p.2.2.2.2) ++
        swapBlockCodes p.1 p.2.2.1 p.2.1) encIn (encList encGateCode) := by
    fun_prop
  have hQw := unary_add' hw hB
  have hphase : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
        ([((false, p.1 + p.2.1, []) : GateCode), (false, p.2.2.2.1, [])] ++
          czCodes (p.1 + p.2.1) p.2.2.2.1 ++
          [(false, p.2.2.2.1, []), (false, p.1 + p.2.1, [])]))
      encIn (encList encGateCode) := by
    fun_prop
  have hq : ComputableInPolyTime
      (fun _ : ℕ × ℕ × ℕ × ℕ × ℕ => ([OracleGateCode.query] : OracleCircuit))
      encIn (encList encOracleGateCode) := const [OracleGateCode.query]
  have h1 := computableInPolyTime_liftCodes.comp hpre
  have h2 := computableInPolyTime_liftCodes.comp hphase
  have h3 := computableInPolyTime_liftCodes.comp (listReverseWithInput hpre)
  exact (listAppend' (listAppend' (listAppend' (listAppend' h1 hq) h2) hq) h3).of_enc_eq fun p => by
    simp only [Function.comp_def, groverOraclePhaseCodes]

@[fun_prop]
private theorem computableInPolyTime_groverDiffusionCodes :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ => groverDiffusionCodes p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encList encGateCode) := by
  let encIn := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  have hH : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ => hadamardCodes p.1 p.2.1 ++ [((true, p.2.2.1, []) : GateCode)])
      encIn (encList encGateCode) := by fun_prop
  have hX : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ => xLayerCodes p.1 p.2.1 ++ [((false, p.2.2.1, []) : GateCode)])
      encIn (encList encGateCode) := by fun_prop
  have hM : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ => mczBlockPlusOne p.1 p.2.1 p.2.2.1 p.2.2.2)
      encIn (encList encGateCode) := computableInPolyTime_mczBlockPlusOne
  exact (listAppend' (listAppend' (listAppend' (listAppend' hH hX) hM) hX) hH).of_enc_eq fun p => by
    simp only [groverDiffusionCodes]

@[fun_prop]
private theorem computableInPolyTime_groverBlockCodes :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
        groverBlockCodes p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary
        (encPair encUnary (encPair encUnary encUnary)))))
      (encList encOracleGateCode) := by
  let encIn := encPair encUnary (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair encUnary encUnary))))
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1) encIn encUnary := by
    fun_prop
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) encIn encUnary := by
    fun_prop
  have hbx : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 + p.2.2.2.2.2 * p.2.1) encIn encUnary := by
    fun_prop
  have ha : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 + p.2.2.2.2.2) encIn encUnary := by
    fun_prop
  have hanc : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1) encIn encUnary :=
    by fun_prop
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2) encIn encUnary :=
    by fun_prop
  have h1 : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
        liftCodes (hadamardCodes (p.2.2.1 + p.2.2.2.2.2 * p.2.1) p.2.1 ++
          [((true, p.2.2.2.1 + p.2.2.2.2.2, []) : GateCode)]))
      encIn (encList encOracleGateCode) := by
    have hH : ComputableInPolyTime
        (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
          hadamardCodes (p.2.2.1 + p.2.2.2.2.2 * p.2.1) p.2.1 ++
            [((true, p.2.2.2.1 + p.2.2.2.2.2, []) : GateCode)])
        encIn (encList encGateCode) := by fun_prop
    exact computableInPolyTime_liftCodes.comp hH
  have h2 := computableInPolyTime_groverOraclePhaseCodes.comp
    (hw.prod (hB.prod (hbx.prod (ha.prod hi))))
  have h3 := computableInPolyTime_liftCodes.comp
    (computableInPolyTime_groverDiffusionCodes.comp (hbx.prod (hB.prod (ha.prod hanc))))
  exact (listAppend' (listAppend' h1 h2) h3).of_enc_eq fun p => by
    simp only [Function.comp_def, groverBlockCodes]

@[fun_prop]
private theorem computableInPolyTime_postStageCodes :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) ×
          ((List (Op × List ℕ) × List ℕ) × (List (Op × List ℕ) × List ℕ)) =>
        postStageCodes p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair Cslib.Circuits.Boolean.encCode Cslib.Circuits.Boolean.encCode))
      (encList encGateCode) := by
  have h1 := fst (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair Cslib.Circuits.Boolean.encCode Cslib.Circuits.Boolean.encCode)
  have h2 := snd (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair Cslib.Circuits.Boolean.encCode Cslib.Circuits.Boolean.encCode)
  have hn := (fst encUnary _).comp h1
  have hx := (fst encUnary _).comp ((snd encUnary _).comp h1)
  have hu := (fst encUnary _).comp ((snd encUnary _).comp ((snd encUnary _).comp h1))
  have hanc := (snd encUnary _).comp ((snd encUnary _).comp ((snd encUnary _).comp h1))
  have henc := (fst Cslib.Circuits.Boolean.encCode _).comp h2
  have hdec := (snd Cslib.Circuits.Boolean.encCode _).comp h2
  have hN := computableInPolyTime_yzOutBits.comp hn
  have hK := computableInPolyTime_yzDualBits.comp hn
  have hHx : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) ×
          ((List (Op × List ℕ) × List ℕ) × (List (Op × List ℕ) × List ℕ)) =>
        hadamardCodes p.1.2.1 (yzOutBits p.1.1))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair Cslib.Circuits.Boolean.encCode Cslib.Circuits.Boolean.encCode))
      (encList encGateCode) := by fun_prop
  have hHu : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) ×
          ((List (Op × List ℕ) × List ℕ) × (List (Op × List ℕ) × List ℕ)) =>
        hadamardCodes p.1.2.2.1 (yzDualBits p.1.1))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair Cslib.Circuits.Boolean.encCode Cslib.Circuits.Boolean.encCode))
      (encList encGateCode) := by fun_prop
  have hEnc := computableInPolyTime_reversibleXorCodes.comp
    ((hu.prod (hx.prod (hanc.prod hK))).prod henc)
  have hDec := computableInPolyTime_reversibleXorCodes.comp
    ((hx.prod (hu.prod (hanc.prod hN))).prod hdec)
  have hSwap := computableInPolyTime_swapBlockCodes.comp ((const 0).prod (hx.prod hN))
  exact (listAppend' (listAppend' (listAppend' (listAppend' (listAppend' hHx hHu) hEnc) hDec) hHx)
    hSwap).of_enc_eq fun p => by
    simp only [Function.comp_def, postStageCodes]

theorem computableInPolyTime_yzSamplerDesc :
    ComputableInPolyTime
      (fun s : OracleInputSize => yzSamplerDesc s.securityParameter s.classicalInputLength)
      encOracleInputSize encOracleCircuitDescription := by
  have hn : ComputableInPolyTime (fun s : OracleInputSize => s.securityParameter)
      encOracleInputSize encUnary := by fun_prop
  have hℓ : ComputableInPolyTime (fun s : OracleInputSize => s.classicalInputLength)
      encOracleInputSize encUnary := by fun_prop
  have henc := computableInPolyTime_yzEncCirc.comp hn
  have hdec := computableInPolyTime_yzDecCirc.comp hn
  have hpref : ComputableInPolyTime
      (fun s : OracleInputSize => yzSampPrefW s.securityParameter s.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold yzSampPrefW; fun_prop
  have hx : ComputableInPolyTime
      (fun s : OracleInputSize => yzSampXStart s.securityParameter s.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold yzSampXStart; fun_prop
  have ha : ComputableInPolyTime
      (fun s : OracleInputSize => yzSampAStart s.securityParameter s.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold yzSampAStart; fun_prop
  have hu : ComputableInPolyTime
      (fun s : OracleInputSize => yzSampUStart s.securityParameter s.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold yzSampUStart; fun_prop
  have hanc : ComputableInPolyTime
      (fun s : OracleInputSize => yzSampAncStart s.securityParameter s.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold yzSampAncStart; fun_prop
  have hencLen : ComputableInPolyTime
      (fun s : OracleInputSize => (yzEncCirc s.securityParameter).code.1.length)
      encOracleInputSize encUnary :=
    (length (enc := Cslib.Circuits.Boolean.encGate)).comp
      ((fst _ _).comp henc)
  have hdecLen : ComputableInPolyTime
      (fun s : OracleInputSize => (yzDecCirc s.securityParameter).code.1.length)
      encOracleInputSize encUnary :=
    (length (enc := Cslib.Circuits.Boolean.encGate)).comp
      ((fst _ _).comp hdec)
  have hancSize : ComputableInPolyTime
      (fun s : OracleInputSize =>
        yzSampAncSizeOf s.securityParameter (yzEncCirc s.securityParameter).code.1.length
          (yzDecCirc s.securityParameter).code.1.length)
      encOracleInputSize encUnary := by
    unfold yzSampAncSizeOf; fun_prop
  have hwidth : ComputableInPolyTime
      (fun s : OracleInputSize => (yzSamplerDesc s.securityParameter s.classicalInputLength).width)
      encOracleInputSize encUnary :=
    (unary_add' hanc hancSize).of_enc_eq fun s => by
      simp only [yzSamplerDesc, yzSamplerDescOf, yzSampWidthOf]
  have hqw : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (yzSamplerDesc s.securityParameter s.classicalInputLength).queryWidth)
      encOracleInputSize encUnary :=
    (computableInPolyTime_yzSymBits'.comp hn).of_enc_eq fun s => by
      simp only [Function.comp_def, yzSamplerDesc, yzSamplerDescOf]
  have hrw : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (yzSamplerDesc s.securityParameter s.classicalInputLength).responseWidth)
      encOracleInputSize encUnary :=
    (const (encOut := encUnary) 1).of_enc_eq fun s => by simp only [yzSamplerDesc, yzSamplerDescOf]
  have hqiw : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (yzSamplerDesc s.securityParameter s.classicalInputLength).quantumInputWidth)
      encOracleInputSize encUnary :=
    (const (encOut := encUnary) 0).of_enc_eq fun s => by simp only [yzSamplerDesc, yzSamplerDescOf]
  have how : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (yzSamplerDesc s.securityParameter s.classicalInputLength).outputWidth)
      encOracleInputSize encUnary :=
    (computableInPolyTime_yzOutBits.comp hn).of_enc_eq fun s => by
      simp only [Function.comp_def, yzSamplerDesc, yzSamplerDescOf]
  have hclear := computableInPolyTime_liftCodes.comp (computableInPolyTime_clearPrefixCodes.comp hn)
  have hw := computableInPolyTime_yzFieldDeg.comp hn
  have hB := computableInPolyTime_yzBlockBits'.comp hn
  have hgrover_body := computableInPolyTime_groverBlockCodes.comp
    (((hw.comp (fst encOracleInputSize encUnary)).prod
      ((hB.comp (fst encOracleInputSize encUnary)).prod
        ((hx.comp (fst encOracleInputSize encUnary)).prod
          ((ha.comp (fst encOracleInputSize encUnary)).prod
            ((hanc.comp (fst encOracleInputSize encUnary)).prod
              (snd encOracleInputSize encUnary)))))))
  have hgrover := flatMapWithInput (encB := encOracleGateCode)
    (f := fun (s : OracleInputSize) (i : ℕ) =>
      groverBlockCodes (yzFieldDeg s.securityParameter) (yzBlockBits s.securityParameter)
        (yzSampXStart s.securityParameter s.classicalInputLength)
        (yzSampAStart s.securityParameter s.classicalInputLength)
        (yzSampAncStart s.securityParameter s.classicalInputLength) i)
    (range.comp hn) hgrover_body
  have hpost := computableInPolyTime_liftCodes.comp
    (computableInPolyTime_postStageCodes.comp ((hn.prod (hx.prod (hu.prod hanc))).prod
      (henc.prod hdec)))
  have hinstr : ComputableInPolyTime
      (fun s : OracleInputSize =>
        (yzSamplerDesc s.securityParameter s.classicalInputLength).instructions)
      encOracleInputSize (encList encOracleGateCode) :=
    (listAppend' (listAppend' hclear hgrover) hpost).of_enc_eq fun s => by
      simp only [Function.comp_def, yzSamplerDesc, yzSamplerDescOf, yzSamplerInstructionsOf]
  exact ((ComputableInPolyTime.of_eq
    (f := fun t : ℕ × ℕ × ℕ × ℕ × ℕ × OracleCircuit =>
      OracleCircuitDescription.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)
    (encIn := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encUnary (encList encOracleGateCode))))))
    (encOut := encOracleCircuitDescription) fun _ => rfl).comp
    (hwidth.prod (hqw.prod (hrw.prod (hqiw.prod (how.prod hinstr)))))).of_enc_eq fun s => by
      simp only [Function.comp_def, encOracleCircuitDescription_apply,
        encOracleCircuitDescriptionFields]

/-- **Uniform polynomial-size quantum oracle circuit family for YZ sampling**. -/
@[expose] noncomputable def yzQuantumSampler : UniformOracleCircuitFamily where
  description := yzSamplerDesc
  computableInPolyTime_description := computableInPolyTime_yzSamplerDesc
  wellFormed := wellFormed_yzSamplerDesc

theorem yzQuantumSampler_queryCount (n ℓ : ℕ) :
    OracleCircuit.queryCount (yzQuantumSampler.description n ℓ).instructions = 2 * n :=
  yzSamplerInstructions_queryCount n ℓ (yzEncCirc n).code (yzDecCirc n).code

/-! ### 5. Exact register packing and basis-state semantics of Stages 0–5 -/

/-- Pack register assignments `(x, a, u)` into the full `yzSampWidth n ℓ`-qubit computational
basis string, with `false` on the prefix and clean ancillas. -/
noncomputable def yzSampPack (n ℓ : ℕ) (x : BitString (yzOutBits n)) (a : Fin n → Bool)
    (u : BitString (yzDualBits n)) : Fin (yzSampWidth n ℓ) → Bool := fun q =>
  let xStart := yzSampXStart n ℓ
  let aStart := yzSampAStart n ℓ
  let uStart := yzSampUStart n ℓ
  let ancStart := yzSampAncStart n ℓ
  if hx : xStart ≤ q.val ∧ q.val < aStart then
    x ⟨q.val - xStart, by change xStart ≤ q.val ∧ q.val < xStart + yzOutBits n at hx; omega⟩
  else if ha : aStart ≤ q.val ∧ q.val < uStart then
    a ⟨q.val - aStart, by change aStart ≤ q.val ∧ q.val < aStart + n at ha; omega⟩
  else if hu : uStart ≤ q.val ∧ q.val < ancStart then
    u ⟨q.val - uStart, by change uStart ≤ q.val ∧ q.val < uStart + yzDualBits n at hu; omega⟩
  else false

/-- Pack a final output bitstring `z : BitString (yzOutBits n)` onto the declared output prefix
`[0, yzOutBits n)` with `false` on all remaining wires. -/
noncomputable def yzSampOutPack (n ℓ : ℕ) (z : BitString (yzOutBits n)) :
    Fin (yzSampWidth n ℓ) → Bool := fun q =>
  if h : q.val < yzOutBits n then z ⟨q.val, h⟩ else false

/-- Extract block `i` (`yzBlockBits n` bits) from a flattened `yzOutBits n`-bit codeword string. -/
noncomputable def yzBlockSlice (n : ℕ) (x : BitString (yzOutBits n)) (i : Fin n) :
    BitString (yzBlockBits n) := fun k =>
  x (yzOutIdxEquiv n (i, k))

/-- Combine `n` per-block bitstrings back into a single `BitString (yzOutBits n)`. -/
noncomputable def yzBlockUnpack (n : ℕ) (xs : Fin n → BitString (yzBlockBits n)) :
    BitString (yzOutBits n) := fun idx =>
  let p := (yzOutIdxEquiv n).symm idx
  xs p.1 p.2

@[simp]
theorem yzBlockSlice_yzBlockUnpack (n : ℕ) (xs : Fin n → BitString (yzBlockBits n)) (i : Fin n) :
    yzBlockSlice n (yzBlockUnpack n xs) i = xs i := by
  funext k; simp [yzBlockSlice, yzBlockUnpack]

@[simp]
theorem yzBlockUnpack_yzBlockSlice (n : ℕ) (x : BitString (yzOutBits n)) :
    yzBlockUnpack n (yzBlockSlice n x) = x := by
  funext idx; simp [yzBlockSlice, yzBlockUnpack]

theorem yzBlockSlice_apply (n : ℕ) (x : BitString (yzOutBits n)) (i : Fin n)
    (k : Fin (yzBlockBits n)) :
    yzBlockSlice n x i k = x (yzOutIdxEquiv n (i, k)) := by rfl

theorem yzBlockUnpack_apply (n : ℕ) (xs : Fin n → BitString (yzBlockBits n))
    (idx : Fin (yzOutBits n)) :
    yzBlockUnpack n xs idx =
      xs ((yzOutIdxEquiv n).symm idx).1 ((yzOutIdxEquiv n).symm idx).2 := by rfl

/-- Exact block-wise oracle evaluation induced by `O_bool : BitString (yzSymBits n) → Bool`. -/
noncomputable def yzBlockOracle (n : ℕ) (O_bool : BitString (yzSymBits n) → Bool)
    (i : Fin n) (xi : BitString (yzBlockBits n)) : Bool :=
  O_bool (yzSymEnc n ⟨i, (yzBlockEquiv n).symm xi⟩)

/-- Fraction of `O_i(xi) = false` inputs in block `i`. -/
noncomputable def yzBlockNullFrac (n : ℕ) (O_bool : BitString (yzSymBits n) → Bool)
    (i : Fin n) : ℝ :=
  ((Finset.univ.filter fun xi : BitString (yzBlockBits n) =>
    yzBlockOracle n O_bool i xi = false).card : ℝ) / (2 : ℝ) ^ (yzBlockBits n)

/-- Exact post-Grover amplitude on block `(xi, ai)` after 1 Grover step on `(B + 1)` qubits. -/
noncomputable def yzGroverBlockAmp (n : ℕ) (O_bool : BitString (yzSymBits n) → Bool)
    (i : Fin n) (xi : BitString (yzBlockBits n)) (ai : Bool) : ℂ :=
  let sB : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzBlockBits n + 1)
  let p : ℂ := (yzBlockNullFrac n O_bool i : ℂ)
  if yzBlockOracle n O_bool i xi = false ∧ ai = false then
    -sB * (3 - 2 * p)
  else
    -sB * (1 - 2 * p)

theorem yzSampPack_x (n ℓ : ℕ) (x : BitString (yzOutBits n)) (a : Fin n → Bool)
    (u : BitString (yzDualBits n)) (q : Fin (yzSampWidth n ℓ))
    (hx : yzSampXStart n ℓ ≤ q.val ∧ q.val < yzSampAStart n ℓ) :
    yzSampPack n ℓ x a u q =
      x ⟨q.val - yzSampXStart n ℓ, by rw [yzSampAStart_eq] at hx; omega⟩ := by
  simp only [yzSampPack, dite_eq_left hx]

theorem yzSampPack_a (n ℓ : ℕ) (x : BitString (yzOutBits n)) (a : Fin n → Bool)
    (u : BitString (yzDualBits n)) (q : Fin (yzSampWidth n ℓ))
    (ha : yzSampAStart n ℓ ≤ q.val ∧ q.val < yzSampUStart n ℓ) :
    yzSampPack n ℓ x a u q =
      a ⟨q.val - yzSampAStart n ℓ, by rw [yzSampUStart_eq] at ha; omega⟩ := by
  have hnx : ¬(yzSampXStart n ℓ ≤ q.val ∧ q.val < yzSampAStart n ℓ) := by omega
  simp only [yzSampPack, dite_eq_right hnx, dite_eq_left ha]

theorem yzSampPack_u (n ℓ : ℕ) (x : BitString (yzOutBits n)) (a : Fin n → Bool)
    (u : BitString (yzDualBits n)) (q : Fin (yzSampWidth n ℓ))
    (hu : yzSampUStart n ℓ ≤ q.val ∧ q.val < yzSampAncStart n ℓ) :
    yzSampPack n ℓ x a u q =
      u ⟨q.val - yzSampUStart n ℓ, by rw [yzSampAncStart_eq] at hu; omega⟩ := by
  have hnx : ¬(yzSampXStart n ℓ ≤ q.val ∧ q.val < yzSampAStart n ℓ) := by
    rw [yzSampUStart_eq] at hu; omega
  have hna : ¬(yzSampAStart n ℓ ≤ q.val ∧ q.val < yzSampUStart n ℓ) := by omega
  simp only [yzSampPack, dite_eq_right hnx, dite_eq_right hna, dite_eq_left hu]

theorem yzSampPack_outside (n ℓ : ℕ) (x : BitString (yzOutBits n)) (a : Fin n → Bool)
    (u : BitString (yzDualBits n)) (q : Fin (yzSampWidth n ℓ))
    (ho : q.val < yzSampXStart n ℓ ∨ yzSampAncStart n ℓ ≤ q.val) :
    yzSampPack n ℓ x a u q = false := by
  have hA := yzSampAStart_eq n ℓ
  have hU := yzSampUStart_eq n ℓ
  have hAnc := yzSampAncStart_eq n ℓ
  have hnx : ¬(yzSampXStart n ℓ ≤ q.val ∧ q.val < yzSampAStart n ℓ) := by omega
  have hna : ¬(yzSampAStart n ℓ ≤ q.val ∧ q.val < yzSampUStart n ℓ) := by omega
  have hnu : ¬(yzSampUStart n ℓ ≤ q.val ∧ q.val < yzSampAncStart n ℓ) := by omega
  simp only [yzSampPack, dite_eq_right hnx, dite_eq_right hna, dite_eq_right hnu]

theorem yzSampOutPack_lt (n ℓ : ℕ) (z : BitString (yzOutBits n)) (q : Fin (yzSampWidth n ℓ))
    (hq : q.val < yzOutBits n) : yzSampOutPack n ℓ z q = z ⟨q.val, hq⟩ := by
  simp only [yzSampOutPack, dite_eq_left hq]

theorem yzSampOutPack_ge (n ℓ : ℕ) (z : BitString (yzOutBits n)) (q : Fin (yzSampWidth n ℓ))
    (hq : yzOutBits n ≤ q.val) : yzSampOutPack n ℓ z q = false := by
  simp only [yzSampOutPack, dite_eq_right (not_lt.mpr hq)]

theorem yzBlockOracle_apply (n : ℕ) (O_bool : BitString (yzSymBits n) → Bool)
    (i : Fin n) (xi : BitString (yzBlockBits n)) :
    yzBlockOracle n O_bool i xi = O_bool (yzSymEnc n ⟨i, (yzBlockEquiv n).symm xi⟩) := by rfl

theorem yzBlockNullFrac_eq (n : ℕ) (O_bool : BitString (yzSymBits n) → Bool) (i : Fin n) :
    yzBlockNullFrac n O_bool i =
      ((Finset.univ.filter fun xi : BitString (yzBlockBits n) =>
        yzBlockOracle n O_bool i xi = false).card : ℝ) / (2 : ℝ) ^ (yzBlockBits n) := by rfl

theorem yzGroverBlockAmp_eq (n : ℕ) (O_bool : BitString (yzSymBits n) → Bool)
    (i : Fin n) (xi : BitString (yzBlockBits n)) (ai : Bool) :
    yzGroverBlockAmp n O_bool i xi ai =
      let sB : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzBlockBits n + 1)
      let p : ℂ := (yzBlockNullFrac n O_bool i : ℂ)
      if yzBlockOracle n O_bool i xi = false ∧ ai = false then -sB * (3 - 2 * p)
      else -sB * (1 - 2 * p) := by rfl

theorem yzSampPack_injective (n ℓ : ℕ) :
    Function.Injective
      fun p : BitString (yzOutBits n) × (Fin n → Bool) × BitString (yzDualBits n) =>
        yzSampPack n ℓ p.1 p.2.1 p.2.2 := by
  rintro ⟨x₁, a₁, u₁⟩ ⟨x₂, a₂, u₂⟩ heq
  dsimp only at heq
  have hA := yzSampAStart_eq n ℓ
  have hU := yzSampUStart_eq n ℓ
  have hAnc := yzSampAncStart_eq n ℓ
  have hW := yzSampWidth_eq n ℓ
  have hx : x₁ = x₂ := funext fun j => by
    have hq : yzSampXStart n ℓ + j.val < yzSampWidth n ℓ := by omega
    have h1 := congrFun heq ⟨yzSampXStart n ℓ + j.val, hq⟩
    rw [yzSampPack_x _ _ _ _ _ _ (by dsimp only; omega),
      yzSampPack_x _ _ _ _ _ _ (by dsimp only; omega)] at h1
    simpa [Nat.add_sub_cancel_left] using h1
  have ha : a₁ = a₂ := funext fun j => by
    have hq : yzSampAStart n ℓ + j.val < yzSampWidth n ℓ := by omega
    have h1 := congrFun heq ⟨yzSampAStart n ℓ + j.val, hq⟩
    rw [yzSampPack_a _ _ _ _ _ _ (by dsimp only; omega),
      yzSampPack_a _ _ _ _ _ _ (by dsimp only; omega)] at h1
    simpa [Nat.add_sub_cancel_left] using h1
  have hu : u₁ = u₂ := funext fun j => by
    have hq : yzSampUStart n ℓ + j.val < yzSampWidth n ℓ := by omega
    have h1 := congrFun heq ⟨yzSampUStart n ℓ + j.val, hq⟩
    rw [yzSampPack_u _ _ _ _ _ _ (by dsimp only; omega),
      yzSampPack_u _ _ _ _ _ _ (by dsimp only; omega)] at h1
    simpa [Nat.add_sub_cancel_left] using h1
  simp [hx, ha, hu]

theorem yzSampOutPack_injective (n ℓ : ℕ) : Function.Injective (yzSampOutPack n ℓ) := by
  intro z₁ z₂ heq
  have hx2 : yzOutBits n ≤ yzSampXStart n ℓ := by rw [yzSampXStart_eq]; exact le_max_right _ _
  have hA := yzSampAStart_eq n ℓ
  have hU := yzSampUStart_eq n ℓ
  have hAnc := yzSampAncStart_eq n ℓ
  have hW := yzSampWidth_eq n ℓ
  funext j
  have hq : j.val < yzSampWidth n ℓ := by omega
  have h1 := congrFun heq ⟨j.val, hq⟩
  rw [yzSampOutPack_lt _ _ _ _ j.isLt, yzSampOutPack_lt _ _ _ _ j.isLt] at h1
  exact h1

/-- Character orthogonality on `BitString m`: `∑_r (-1)^{⟨v, r⟩} = 2^m` if `v = 0` and `0`
otherwise. -/
theorem sum_sign_dotProduct_bool {m : ℕ} (v : BitString m) :
    (∑ r : BitString m, if v ⬝ᵥ r then (-1 : ℂ) else 1) =
      if v = 0 then (2 : ℂ) ^ m else 0 := by
  by_cases hv : v = 0
  · subst hv
    have h0 : ∀ r : BitString m, (0 : BitString m) ⬝ᵥ r = false := fun r => by
      simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]; rfl
    simp only [h0, Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Finset.prod_const, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hv]
    have hex : ∃ j : Fin m, v j = true := by
      by_contra hall; push Not at hall
      exact hv (funext fun j => Bool.eq_false_iff.mpr (hall j))
    obtain ⟨j, hj⟩ := hex
    let flip : BitString m ≃ BitString m :=
      { toFun := fun r => Function.update r j (!r j)
        invFun := fun r => Function.update r j (!r j)
        left_inv := fun r => by ext k; by_cases hk : k = j <;> simp [hk]
        right_inv := fun r => by ext k; by_cases hk : k = j <;> simp [hk] }
    have hneg : ∀ r : BitString m,
        (if v ⬝ᵥ flip r then (-1 : ℂ) else 1) = -(if v ⬝ᵥ r then (-1 : ℂ) else 1) := by
      intro r
      have hdot : v ⬝ᵥ flip r = !(v ⬝ᵥ r) := by
        simp only [dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hrest :
            (∑ k ∈ Finset.univ.erase j, v k * flip r k) =
              ∑ k ∈ Finset.univ.erase j, v k * r k :=
          Finset.sum_congr rfl fun k hk => by
            simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest]
        have hf : flip r j = !r j := Function.update_self j (!r j) r
        rw [hf, hj]
        cases r j <;> cases (∑ k ∈ Finset.univ.erase j, v k * r k) <;> rfl
      rw [hdot]
      cases (v ⬝ᵥ r) <;> simp
    have hsum_eq : (∑ r : BitString m, if v ⬝ᵥ r then (-1 : ℂ) else 1) =
        -(∑ r : BitString m, if v ⬝ᵥ r then (-1 : ℂ) else 1) := by
      conv_lhs => rw [← flip.sum_comp]
      simp_rw [hneg, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * (∑ r : BitString m, if v ⬝ᵥ r then (-1 : ℂ) else 1) = 0 := by
      linear_combination hsum_eq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Action of a single coherent 1-bit XOR query gate `.query` on a computational basis state. -/
theorem eval_query_ket {Qw W : ℕ} (h : Qw + 1 ≤ W) (O_bool : BitString Qw → Bool)
    (X : Fin W → Bool) :
    Circuit.eval (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q) [.query]) (ket X) =
      ket (Function.update X ⟨Qw, by omega⟩
        (X ⟨Qw, by omega⟩ ^^ O_bool (fun k : Fin Qw => X ⟨k.val, by omega⟩))) := by
  have hto : OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q) [.query] =
      [xorQuery (fun q (_ : Fin 1) => O_bool q) (Fin.castLEEmb h)] := by
    simp [OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?, h]
  rw [hto, Circuit.eval_cons, Circuit.eval_nil]
  let A := Fin.castLEEmb h
  obtain ⟨⟨qx, qy, qw⟩, hX⟩ := (queryRegisters A).symm.surjective X
  rw [← hX, xorQuery_eval_ket]
  congr 1
  funext j
  by_cases hj : j = ⟨Qw, by omega⟩
  · subst hj
    have hnat : A (Fin.natAdd Qw ⟨0, by omega⟩) = ⟨Qw, by omega⟩ := by
      apply Fin.ext; simp [A]
    rw [Function.update_self, ← hnat, queryRegisters_symm_response, queryRegisters_symm_response]
    simp only [Pi.add_apply, Bool.add_eq_xor]
    congr 1
    congr 1
    funext k
    have hcast : A (Fin.castAdd 1 k) = ⟨k.val, by omega⟩ := by apply Fin.ext; simp [A]
    rw [← hcast, queryRegisters_symm_query]
  · rw [Function.update_of_ne hj]
    by_cases hlt : j.val < Qw
    · have hcast : A (Fin.castAdd 1 ⟨j.val, hlt⟩) = j := by apply Fin.ext; simp [A]
      rw [← hcast, queryRegisters_symm_query, queryRegisters_symm_query]
    · have hnot : ¬∃ i, A i = j := by
        rintro ⟨i, hi⟩
        have hval : i.val = j.val := congrArg Fin.val hi
        have := i.isLt
        have hne_val : j.val ≠ Qw := fun heq => hj (Fin.ext heq)
        omega
      rw [queryRegisters_symm_workspace A _ _ _ j hnot,
        queryRegisters_symm_workspace A _ _ _ j hnot]


end Papers.arxiv_2510_03645
