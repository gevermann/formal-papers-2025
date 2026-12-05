module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2507_10395.DualRailConcatenation
public import Papers.arxiv_2507_10395.ModifiedSteane
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.SmallCEBounds
public import Papers.arxiv_2507_10395.StabilizerCSSCodes
public import Papers.arxiv_2507_10395.TransversalCNOT

import Mathlib.Tactic.FinCases

/-!
# Concrete Modified Steane Syndrome Extraction Example (`[[4, 1, 2]]`)

Formalization of Appendix A.10 (`Fault-tolerant syndrome extraction example`, `Example 1`): the
concrete Stage-2 modified Steane syndrome extraction calculation on $\ket{+}_L$ of the
`[[4, 1, 2]]` code `ceCSS412`, including the transversal $CX$ step, the $IXIX$ correction step,
exact $1/4$ Born outcome probabilities, $-Z_1 Z_2$ and $-Z_3 Z_4$ syndrome inference at `0101`,
and the `oddBitVec 2` outcome shift when omitting $IXIX$.

## Main declarations

- `ex1_logicalAllPlus_eq`, `ex1_transversalCNOT_step`, `ex1_steaneStage2Circuit_eq`,
  `ex1_steaneStage2_outcome_probs`, `ex1_steaneStage2NoCorr_outcome_probs`,
  `ex1_syndrome_0101_and_omit_shift`: Appendix A.10 Example 1.

## Source correspondence

- `arXiv:2507.10395v2`, Appendix A.10 (`Fault-tolerant syndrome extraction example`, `Example 1`).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

local notation "QS" => QuantumInformation.QubitSpace

section AppendixA10Example1

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private def b0110 : Fin 4 → Bool := ![false, true, true, false]
private def b1001 : Fin 4 → Bool := ![true, false, false, true]
private def b0101 : Fin 4 → Bool := ![false, true, false, true]
private def b1010 : Fin 4 → Bool := ![true, false, true, false]

private def b0000 : Fin 4 → Bool := ![false, false, false, false]
private def b1111 : Fin 4 → Bool := ![true, true, true, true]
private def b0011 : Fin 4 → Bool := ![false, false, true, true]
private def b1100 : Fin 4 → Bool := ![true, true, false, false]

private lemma b0110_ne_b1001 : b0110 ≠ b1001 := fun h ↦ absurd (congrFun h 0) (by decide)
private lemma b0110_ne_b0101 : b0110 ≠ b0101 := fun h ↦ absurd (congrFun h 2) (by decide)
private lemma b0110_ne_b1010 : b0110 ≠ b1010 := fun h ↦ absurd (congrFun h 0) (by decide)
private lemma b1001_ne_b0101 : b1001 ≠ b0101 := fun h ↦ absurd (congrFun h 0) (by decide)
private lemma b1001_ne_b1010 : b1001 ≠ b1010 := fun h ↦ absurd (congrFun h 2) (by decide)
private lemma b0101_ne_b1010 : b0101 ≠ b1010 := fun h ↦ absurd (congrFun h 0) (by decide)

private lemma sum_bSet_eq {α : Type*} [AddCommMonoid α] (f : (Fin 4 → Bool) → α) :
    (∑ u ∈ ({b0110, b1001, b0101, b1010} : Finset (Fin 4 → Bool)), f u) =
      f b0110 + f b1001 + f b0101 + f b1010 := by
  rw [Finset.sum_insert (by simp [b0110_ne_b1001, b0110_ne_b0101, b0110_ne_b1010]),
    Finset.sum_insert (by simp [b1001_ne_b0101, b1001_ne_b1010]),
    Finset.sum_insert (by simp [b0101_ne_b1010]), Finset.sum_singleton, add_assoc, add_assoc]

private lemma ket_bSet_sum_eq :
    (QuantumInformation.ket ![false, true, true, false] +
        QuantumInformation.ket ![true, false, false, true] +
        QuantumInformation.ket ![false, true, false, true] +
        QuantumInformation.ket ![true, false, true, false]) =
      ∑ u ∈ ({b0110, b1001, b0101, b1010} : Finset (Fin 4 → Bool)),
        QuantumInformation.ket u :=
  (sum_bSet_eq QuantumInformation.ket).symm

private lemma card_ceCSS412_C1 : Nat.card ceCSS412.C₁ = 4 := by
  have hf : Module.finrank (ZMod 2) ceCSS412.C₁ = 2 := by
    rw [ceCSS412_def]
    exact (finrank_C1_dualRailCSS bellBaseCSS).trans
      (by rw [bellBaseCSS_C1, finrank_top, Module.finrank_fin_fun])
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, hf]
  norm_num

private lemma inv_sqrt_four_complex : ((Real.sqrt (4 : ℝ) : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs]; norm_num

/-- Explicit expansion of the logical $\ket{+}_L$ state of `ceCSS412`
(Appendix A.10, `Fault-tolerant syndrome extraction example`, Example 1):
$\ket{+}_L = \frac{1}{2}(\ket{0110} + \ket{1001} + \ket{0101} + \ket{1010})$. -/
theorem ex1_logicalAllPlus_eq :
    logicalAllPlus ceCSS412 =
      (1 / 2 : ℂ) •
        (QuantumInformation.ket ![false, true, true, false] +
          QuantumInformation.ket ![true, false, false, true] +
          QuantumInformation.ket ![false, true, false, true] +
          QuantumInformation.ket ![true, false, true, false]) := by
  apply PiLp.ext; intro y
  rw [logicalAllPlus_def, card_ceCSS412_C1]
  simp only [Nat.cast_ofNat, inv_sqrt_four_complex, PiLp.smul_apply, smul_eq_mul,
    PiLp.add_apply, QuantumInformation.ket_apply]
  congr 1
  let v00 : Fin 2 → ZMod 2 := ![0, 0]
  let v01 : Fin 2 → ZMod 2 := ![0, 1]
  let v10 : Fin 2 → ZMod 2 := ![1, 0]
  let v11 : Fin 2 → ZMod 2 := ![1, 1]
  have hmem : ∀ v : Fin 2 → ZMod 2, dupVec v ∈ ceCSS412.C₁ := fun v ↦ by
    rw [ceCSS412_def, dualRailCSS_C1, Submodule.mem_map]
    exact ⟨v, by rw [bellBaseCSS_C1]; exact Submodule.mem_top, rfl⟩
  let x0101 : ceCSS412.C₁ := ⟨dupVec v00, hmem v00⟩
  let x0110 : ceCSS412.C₁ := ⟨dupVec v01, hmem v01⟩
  let x1001 : ceCSS412.C₁ := ⟨dupVec v10, hmem v10⟩
  let x1010 : ceCSS412.C₁ := ⟨dupVec v11, hmem v11⟩
  have hset : (Finset.univ : Finset ceCSS412.C₁) = {x0110, x1001, x0101, x1010} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff]
    rw [ceCSS412_def, dualRailCSS_C1, Submodule.mem_map] at hx
    rcases hx with ⟨v, _, rfl⟩
    rcases zmod2_cases (v 0) with hv0 | hv0 <;> rcases zmod2_cases (v 1) with hv1 | hv1
    · right; right; left; exact congrArg dupVec (by ext i; fin_cases i <;> simp [v00, hv0, hv1])
    · left; exact congrArg dupVec (by ext i; fin_cases i <;> simp [v01, hv0, hv1])
    · right; left; exact congrArg dupVec (by ext i; fin_cases i <;> simp [v10, hv0, hv1])
    · right; right; right; exact congrArg dupVec (by ext i; fin_cases i <;> simp [v11, hv0, hv1])
  have h12 : x0110 ≠ x1001 := by
    intro h; have hc := congrFun (dupVec_injective (congrArg Subtype.val h)) 0
    simp [v01, v10] at hc
  have h13 : x0110 ≠ x0101 := by
    intro h; have hc := congrFun (dupVec_injective (congrArg Subtype.val h)) 1
    simp [v01, v00] at hc
  have h14 : x0110 ≠ x1010 := by
    intro h; have hc := congrFun (dupVec_injective (congrArg Subtype.val h)) 0
    simp [v01, v11] at hc
  have h23 : x1001 ≠ x0101 := by
    intro h; have hc := congrFun (dupVec_injective (congrArg Subtype.val h)) 0
    simp [v10, v00] at hc
  have h24 : x1001 ≠ x1010 := by
    intro h; have hc := congrFun (dupVec_injective (congrArg Subtype.val h)) 1
    simp [v10, v11] at hc
  have h34 : x0101 ≠ x1010 := by
    intro h; have hc := congrFun (dupVec_injective (congrArg Subtype.val h)) 0
    simp [v00, v11] at hc
  have hsh : ceCSS412.shift = oddBitVec 2 := by
    rw [ceCSS412_def]; exact dualRailCSS_shift_eq_oddBitVec bellBaseCSS_shift
  have hdup : ∀ (v : Fin 2 → ZMod 2) (m : Fin 4),
      dupVec v m = v ⟨m.1 / 2, by omega⟩ := fun v m ↦ dupVec_apply v m
  have hz0110 : zmod2ToBool 4 (ceCSS412.shift + x0110.1) = ![false, true, true, false] := by
    ext j; simp only [zmod2ToBool_apply, Pi.add_apply, hsh, oddBitVec_def, x0110, hdup, v01]
    fin_cases j <;> decide
  have hz1001 : zmod2ToBool 4 (ceCSS412.shift + x1001.1) = ![true, false, false, true] := by
    ext j; simp only [zmod2ToBool_apply, Pi.add_apply, hsh, oddBitVec_def, x1001, hdup, v10]
    fin_cases j <;> decide
  have hz0101 : zmod2ToBool 4 (ceCSS412.shift + x0101.1) = ![false, true, false, true] := by
    ext j; simp only [zmod2ToBool_apply, Pi.add_apply, hsh, oddBitVec_def, x0101, hdup, v00]
    fin_cases j <;> decide
  have hz1010 : zmod2ToBool 4 (ceCSS412.shift + x1010.1) = ![true, false, true, false] := by
    ext j; simp only [zmod2ToBool_apply, Pi.add_apply, hsh, oddBitVec_def, x1010, hdup, v11]
    fin_cases j <;> decide
  have hsum_apply :
      (∑ x : ceCSS412.C₁, QuantumInformation.ket (zmod2ToBool 4 (ceCSS412.shift + x.1))).ofLp y =
        ∑ x : ceCSS412.C₁,
          (QuantumInformation.ket (zmod2ToBool 4 (ceCSS412.shift + x.1))).ofLp y := by
    simp [Finset.sum_apply]
  rw [hsum_apply, hset, Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
    Finset.sum_singleton]
  simp only [QuantumInformation.ket_apply, hz0110, hz1001, hz0101, hz1010]
  ring

private lemma ex1_tensor_logicalAllPlus :
    tensorBlocks (logicalAllPlus ceCSS412) (logicalAllPlus ceCSS412) =
      (1 / 4 : ℂ) •
        ∑ u ∈ ({b0110, b1001, b0101, b1010} : Finset (Fin 4 → Bool)),
          ∑ v ∈ ({b0110, b1001, b0101, b1010} : Finset (Fin 4 → Bool)),
            tensorBlocks (QuantumInformation.ket u) (QuantumInformation.ket v) := by
  rw [ex1_logicalAllPlus_eq, map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  have hc : ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = 1 / 4 := by norm_num
  rw [hc, ket_bSet_sum_eq, map_sum]
  simp_rw [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]

/-- First step of Appendix A.10 Example 1: applying bare transversal $CX$ to
$\ket{+}_L \otimes \ket{+}_L$ transforms the second register into
$\frac{1}{2}(\ket{0000} + \ket{1111} + \ket{0011} + \ket{1100})$. -/
theorem ex1_transversalCNOT_step :
    transversalCNOT 4 (tensorBlocks (logicalAllPlus ceCSS412) (logicalAllPlus ceCSS412)) =
      tensorBlocks (logicalAllPlus ceCSS412)
        ((1 / 2 : ℂ) •
          (QuantumInformation.ket ![false, false, false, false] +
            QuantumInformation.ket ![true, true, true, true] +
            QuantumInformation.ket ![false, false, true, true] +
            QuantumInformation.ket ![true, true, false, false])) := by
  rw [ex1_tensor_logicalAllPlus, map_smul, map_sum]
  simp_rw [map_sum, transversalCNOT_tensorBlocks_ket]
  have hrow : ∀ u ∈ ({b0110, b1001, b0101, b1010} : Finset (Fin 4 → Bool)),
      (∑ v ∈ ({b0110, b1001, b0101, b1010} : Finset (Fin 4 → Bool)),
        tensorBlocks (QuantumInformation.ket u)
          (QuantumInformation.ket fun i ↦ xor (u i) (v i))) =
      tensorBlocks (QuantumInformation.ket u)
        (QuantumInformation.ket b0000 + QuantumInformation.ket b1111 +
          QuantumInformation.ket b0011 + QuantumInformation.ket b1100) := by
    intro u hu
    rw [sum_bSet_eq (fun v ↦ tensorBlocks (QuantumInformation.ket u)
        (QuantumInformation.ket fun i ↦ xor (u i) (v i))),
      ← map_add, ← map_add, ← map_add]
    congr 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · have x1 : (fun i ↦ xor (b0110 i) (b0110 i)) = b0000 := by ext j; fin_cases j <;> decide
      have x2 : (fun i ↦ xor (b0110 i) (b1001 i)) = b1111 := by ext j; fin_cases j <;> decide
      have x3 : (fun i ↦ xor (b0110 i) (b0101 i)) = b0011 := by ext j; fin_cases j <;> decide
      have x4 : (fun i ↦ xor (b0110 i) (b1010 i)) = b1100 := by ext j; fin_cases j <;> decide
      rw [x1, x2, x3, x4]
    · have x1 : (fun i ↦ xor (b1001 i) (b0110 i)) = b1111 := by ext j; fin_cases j <;> decide
      have x2 : (fun i ↦ xor (b1001 i) (b1001 i)) = b0000 := by ext j; fin_cases j <;> decide
      have x3 : (fun i ↦ xor (b1001 i) (b0101 i)) = b1100 := by ext j; fin_cases j <;> decide
      have x4 : (fun i ↦ xor (b1001 i) (b1010 i)) = b0011 := by ext j; fin_cases j <;> decide
      rw [x1, x2, x3, x4]; abel
    · have x1 : (fun i ↦ xor (b0101 i) (b0110 i)) = b0011 := by ext j; fin_cases j <;> decide
      have x2 : (fun i ↦ xor (b0101 i) (b1001 i)) = b1100 := by ext j; fin_cases j <;> decide
      have x3 : (fun i ↦ xor (b0101 i) (b0101 i)) = b0000 := by ext j; fin_cases j <;> decide
      have x4 : (fun i ↦ xor (b0101 i) (b1010 i)) = b1111 := by ext j; fin_cases j <;> decide
      rw [x1, x2, x3, x4]; abel
    · have x1 : (fun i ↦ xor (b1010 i) (b0110 i)) = b1100 := by ext j; fin_cases j <;> decide
      have x2 : (fun i ↦ xor (b1010 i) (b1001 i)) = b0011 := by ext j; fin_cases j <;> decide
      have x3 : (fun i ↦ xor (b1010 i) (b0101 i)) = b1111 := by ext j; fin_cases j <;> decide
      have x4 : (fun i ↦ xor (b1010 i) (b1010 i)) = b0000 := by ext j; fin_cases j <;> decide
      rw [x1, x2, x3, x4]; abel
  rw [Finset.sum_congr rfl hrow, ← LinearMap.sum_apply, ← map_sum, ← ket_bSet_sum_eq,
    ex1_logicalAllPlus_eq, map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  norm_num; rfl

/-- Second step of Appendix A.10 Example 1: applying the target correction $IXIX$
(`evenTargetXCorrection 2`) yields $\ket{+}_L \otimes \ket{+}_L$, coinciding with
`steaneStage2Circuit (n := 2) ceCSS412 (logicalAllPlus ceCSS412)`. -/
theorem ex1_steaneStage2Circuit_eq :
    (evenTargetXCorrection 2).toLinearMap
        (transversalCNOT 4 (tensorBlocks (logicalAllPlus ceCSS412) (logicalAllPlus ceCSS412))) =
      tensorBlocks (logicalAllPlus ceCSS412) (logicalAllPlus ceCSS412) ∧
    steaneStage2Circuit (n := 2) ceCSS412 (logicalAllPlus ceCSS412) =
      tensorBlocks (logicalAllPlus ceCSS412) (logicalAllPlus ceCSS412) := by
  have hstep : (evenTargetXCorrection 2).toLinearMap
      (transversalCNOT 4 (tensorBlocks (logicalAllPlus ceCSS412) (logicalAllPlus ceCSS412))) =
      steaneStage2Circuit (n := 2) ceCSS412 (logicalAllPlus ceCSS412) := by
    rw [steaneStage2Circuit_def (n := 2), logicalTransversalCNOT_def, LinearMap.comp_apply]
  have hcorr : (pauliXVec (oddBitVec 2)).toLinearMap
      ((1 / 2 : ℂ) • (QuantumInformation.ket b0000 + QuantumInformation.ket b1111 +
        QuantumInformation.ket b0011 + QuantumInformation.ket b1100)) =
      logicalAllPlus ceCSS412 := by
    rw [map_smul, map_add, map_add, map_add, ex1_logicalAllPlus_eq]
    have hx_ket : ∀ u : Fin 4 → Bool,
        (pauliXVec (oddBitVec 2)).toLinearMap (QuantumInformation.ket u) =
          QuantumInformation.ket (fun j ↦ xor (u j) (zmod2ToBool 4 (oddBitVec 2) j)) := fun u ↦ by
      rw [PauliOp.toLinearMap_ket]
      have hp : (pauliXVec (oddBitVec 2)).phase = 0 := by rfl
      have hz : (pauliXVec (oddBitVec 2)).zVec = fun _ ↦ false := by rfl
      have h0 : (Finset.univ.filter fun j : Fin 4 ↦
          (pauliXVec (oddBitVec 2)).zVec j && u j).card = 0 := by
        rw [hz]; simp
      rw [hp, phaseFactor_zero, h0, pow_zero, one_mul, one_smul]; rfl
    rw [hx_ket b0000, hx_ket b1111, hx_ket b0011, hx_ket b1100]
    have e1 : (fun j ↦ xor (b0000 j) (zmod2ToBool 4 (oddBitVec 2) j)) = b0101 := by
      ext j; simp only [b0000, b0101, zmod2ToBool_apply, oddBitVec_def]; fin_cases j <;> decide
    have e2 : (fun j ↦ xor (b1111 j) (zmod2ToBool 4 (oddBitVec 2) j)) = b1010 := by
      ext j; simp only [b1111, b1010, zmod2ToBool_apply, oddBitVec_def]; fin_cases j <;> decide
    have e3 : (fun j ↦ xor (b0011 j) (zmod2ToBool 4 (oddBitVec 2) j)) = b0110 := by
      ext j; simp only [b0011, b0110, zmod2ToBool_apply, oddBitVec_def]; fin_cases j <;> decide
    have e4 : (fun j ↦ xor (b1100 j) (zmod2ToBool 4 (oddBitVec 2) j)) = b1001 := by
      ext j; simp only [b1100, b1001, zmod2ToBool_apply, oddBitVec_def]; fin_cases j <;> decide
    rw [e1, e2, e3, e4]; congr 1
    change QuantumInformation.ket b0101 + QuantumInformation.ket b1010 +
        QuantumInformation.ket b0110 + QuantumInformation.ket b1001 =
      QuantumInformation.ket b0110 + QuantumInformation.ket b1001 +
        QuantumInformation.ket b0101 + QuantumInformation.ket b1010
    abel
  dsimp only [b0000, b1111, b0011, b1100] at hcorr
  rw [hstep, ← hstep, ex1_transversalCNOT_step, evenTargetXCorrection_def,
    block2Pauli_toLinearMap_tensorBlocks]
  exact ⟨by rw [hcorr], by rw [hcorr]⟩

/-- Born-rule $Z$-basis measurement outcome probabilities in Appendix A.10 Example 1 when the `IXIX`
correction is applied: outcomes `0110`, `1001`, `0101`, `1010` each have probability `1/4` and all
other bitstrings have probability `0`. -/
theorem ex1_steaneStage2_outcome_probs (v : Fin 4 → Bool) :
    ‖block2OutcomeSlice (steaneStage2Circuit (n := 2) ceCSS412 (logicalAllPlus ceCSS412)) v‖ ^ 2 =
      if v = ![false, true, true, false] ∨ v = ![true, false, false, true] ∨
          v = ![false, true, false, true] ∨ v = ![true, false, true, false] then
        (1 / 4 : ℝ) else 0 := by
  rw [ex1_steaneStage2Circuit_eq.2, block2OutcomeSlice_tensorBlocks, norm_smul, mul_pow,
    (QuantumInformation.isNormalizedState_iff _).mp (isNormalizedState_logicalAllPlus ceCSS412),
    one_pow, mul_one, ex1_logicalAllPlus_eq, PiLp.smul_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, QuantumInformation.ket_apply,
    QuantumInformation.ket_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  change ‖(1 / 2 : ℂ) * ((if v = b0110 then 1 else 0) + (if v = b1001 then 1 else 0) +
      (if v = b0101 then 1 else 0) + (if v = b1010 then 1 else 0))‖ ^ 2 =
    if v = b0110 ∨ v = b1001 ∨ v = b0101 ∨ v = b1010 then (1 / 4 : ℝ) else 0
  rcases eq_or_ne v b0110 with rfl | hne1
  · simp [b0110_ne_b1001, b0110_ne_b0101, b0110_ne_b1010]; norm_num
  · rcases eq_or_ne v b1001 with rfl | hne2
    · simp [hne1, b1001_ne_b0101, b1001_ne_b1010]; norm_num
    · rcases eq_or_ne v b0101 with rfl | hne3
      · simp [hne1, hne2, b0101_ne_b1010]; norm_num
      · rcases eq_or_ne v b1010 with rfl | hne4
        · simp [hne1, hne2, hne3]; norm_num
        · simp [hne1, hne2, hne3, hne4]

/-- Born-rule $Z$-basis measurement outcome probabilities in Appendix A.10 Example 1 when the `IXIX`
correction is omitted (`steaneStage2NoCorrCircuit`): outcomes `0000`, `1111`, `0011`, `1100` each
have probability `1/4` and all other bitstrings have probability `0`. -/
theorem ex1_steaneStage2NoCorr_outcome_probs (v : Fin 4 → Bool) :
    ‖block2OutcomeSlice
        (steaneStage2NoCorrCircuit (n := 2) ceCSS412 (logicalAllPlus ceCSS412)) v‖ ^ 2 =
      if v = ![false, false, false, false] ∨ v = ![true, true, true, true] ∨
          v = ![false, false, true, true] ∨ v = ![true, true, false, false] then
        (1 / 4 : ℝ) else 0 := by
  have hnc : steaneStage2NoCorrCircuit (n := 2) ceCSS412 (logicalAllPlus ceCSS412) =
      transversalCNOT 4 (tensorBlocks (logicalAllPlus ceCSS412) (logicalAllPlus ceCSS412)) :=
    steaneStage2NoCorrCircuit_def (n := 2) _ _
  rw [hnc, ex1_transversalCNOT_step, block2OutcomeSlice_tensorBlocks, norm_smul, mul_pow,
    (QuantumInformation.isNormalizedState_iff _).mp (isNormalizedState_logicalAllPlus ceCSS412),
    one_pow, mul_one, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.add_apply,
    PiLp.add_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply,
    QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  have h12 : b0000 ≠ b1111 := fun h ↦ absurd (congrFun h 0) (by decide)
  have h13 : b0000 ≠ b0011 := fun h ↦ absurd (congrFun h 2) (by decide)
  have h14 : b0000 ≠ b1100 := fun h ↦ absurd (congrFun h 0) (by decide)
  have h23 : b1111 ≠ b0011 := fun h ↦ absurd (congrFun h 0) (by decide)
  have h24 : b1111 ≠ b1100 := fun h ↦ absurd (congrFun h 2) (by decide)
  have h34 : b0011 ≠ b1100 := fun h ↦ absurd (congrFun h 0) (by decide)
  change ‖(1 / 2 : ℂ) * ((if v = b0000 then 1 else 0) + (if v = b1111 then 1 else 0) +
      (if v = b0011 then 1 else 0) + (if v = b1100 then 1 else 0))‖ ^ 2 =
    if v = b0000 ∨ v = b1111 ∨ v = b0011 ∨ v = b1100 then (1 / 4 : ℝ) else 0
  rcases eq_or_ne v b0000 with rfl | hne1
  · simp [h12, h13, h14]; norm_num
  · rcases eq_or_ne v b1111 with rfl | hne2
    · simp [hne1, h23, h24]; norm_num
    · rcases eq_or_ne v b0011 with rfl | hne3
      · simp [hne1, hne2, h34]; norm_num
      · rcases eq_or_ne v b1100 with rfl | hne4
        · simp [hne1, hne2, hne3]; norm_num
        · simp [hne1, hne2, hne3, hne4]

/-- Syndrome inference at outcome `0101` in Appendix A.10 (`Fault-tolerant syndrome extraction
example`, Example 1): for `-Z_0 Z_1` (`1100`) and `-Z_2 Z_3` (`0011`), `b ⬝ᵥ ceCSS412.shift = 1`
triggers the `-1`-phase offset in `steaneStage2_syndrome_of_mem`, giving
`1 + b ⬝ᵥ ![0, 1, 0, 1] = 0` (`+1` syndrome), and bitwise addition with
`oddBitVec 2 = ![0, 1, 0, 1]` maps the uncorrected outcomes `{0000, 1111, 0011, 1100}` to
`{0101, 1010, 0110, 1001}` in agreement with `steaneStage2_omit_correction_shift`. -/
theorem ex1_syndrome_0101_and_omit_shift :
    let v0101 : Fin 4 → ZMod 2 := ![0, 1, 0, 1]
    let bZ01 : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
    let bZ23 : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
    bZ01 ∈ Submodule.euclideanDual ceCSS412.C₁ ∧
      bZ23 ∈ Submodule.euclideanDual ceCSS412.C₁ ∧
      bZ01 ⬝ᵥ ceCSS412.shift = 1 ∧ bZ23 ⬝ᵥ ceCSS412.shift = 1 ∧
      (1 + bZ01 ⬝ᵥ v0101 = 0 ∧ 1 + bZ23 ⬝ᵥ v0101 = 0) ∧
      ((![0, 0, 0, 0] + oddBitVec 2 : Fin 4 → ZMod 2) = ![0, 1, 0, 1] ∧
        (![1, 1, 1, 1] + oddBitVec 2 : Fin 4 → ZMod 2) = ![1, 0, 1, 0] ∧
        (![0, 0, 1, 1] + oddBitVec 2 : Fin 4 → ZMod 2) = ![0, 1, 1, 0] ∧
        (![1, 1, 0, 0] + oddBitVec 2 : Fin 4 → ZMod 2) = ![1, 0, 0, 1]) ∧
      (∀ w : Fin 4 → ZMod 2,
        block2OutcomeSlice (steaneStage2NoCorrCircuit (n := 2) ceCSS412 (logicalAllPlus ceCSS412))
          (zmod2ToBool 4 w) =
          block2OutcomeSlice (steaneStage2Circuit (n := 2) ceCSS412 (logicalAllPlus ceCSS412))
            (zmod2ToBool 4 (w + oddBitVec 2))) := by
  have hsh : ceCSS412.shift = oddBitVec 2 := by
    rw [ceCSS412_def]; exact dualRailCSS_shift_eq_oddBitVec bellBaseCSS_shift
  have hdup : ∀ (v : Fin 2 → ZMod 2) (m : Fin 4),
      dupVec v m = v ⟨m.1 / 2, by omega⟩ := fun v m ↦ dupVec_apply v m
  have hz01 : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ∈ Submodule.euclideanDual ceCSS412.C₁ := by
    rw [ceCSS412_def, dualRailCSS_C1, Submodule.mem_euclideanDual]
    rintro x ⟨v, _, rfl⟩
    have hdot : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ⬝ᵥ dupVec v = v 0 + v 0 := by
      simp only [dotProduct, Fin.sum_univ_four, hdup]; simp
    rw [dotProduct_comm, hdot]
    rcases zmod2_cases (v 0) with h | h <;> (rw [h]; decide)
  have hz23 : (![0, 0, 1, 1] : Fin 4 → ZMod 2) ∈ Submodule.euclideanDual ceCSS412.C₁ := by
    rw [ceCSS412_def, dualRailCSS_C1, Submodule.mem_euclideanDual]
    rintro x ⟨v, _, rfl⟩
    have hdot : (![0, 0, 1, 1] : Fin 4 → ZMod 2) ⬝ᵥ dupVec v = v 1 + v 1 := by
      simp only [dotProduct, Fin.sum_univ_four, hdup]; simp
    rw [dotProduct_comm, hdot]
    rcases zmod2_cases (v 1) with h | h <;> (rw [h]; decide)
  have hv_mem : (![0, 1, 0, 1] : Fin 4 → ZMod 2) - ceCSS412.shift - 0 ∈ ceCSS412.C₁ := by
    rw [hsh, sub_zero, show oddBitVec 2 = ![0, 1, 0, 1] by
      ext j; simp only [oddBitVec_apply]; fin_cases j <;> decide, sub_self]
    exact ceCSS412.C₁.zero_mem
  have hs01 := (steaneStage2_syndrome_of_mem (n := 2) ceCSS412 hv_mem hz01).2
  have hs23 := (steaneStage2_syndrome_of_mem (n := 2) ceCSS412 hv_mem hz23).2
  have hd01 : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ⬝ᵥ ceCSS412.shift = 1 := by
    rw [hsh]; simp only [dotProduct, Fin.sum_univ_four, oddBitVec_def]; decide
  have hd23 : (![0, 0, 1, 1] : Fin 4 → ZMod 2) ⬝ᵥ ceCSS412.shift = 1 := by
    rw [hsh]; simp only [dotProduct, Fin.sum_univ_four, oddBitVec_def]; decide
  refine ⟨hz01, hz23, hd01, hd23, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    fun w ↦ steaneStage2_omit_correction_shift (n := 2) ceCSS412 (logicalAllPlus ceCSS412) w⟩
  · simpa using hs01 hd01
  · simpa using hs23 hd23
  · ext j; simp only [Pi.add_apply, oddBitVec_def]; fin_cases j <;> decide
  · ext j; simp only [Pi.add_apply, oddBitVec_def]; fin_cases j <;> decide
  · ext j; simp only [Pi.add_apply, oddBitVec_def]; fin_cases j <;> decide
  · ext j; simp only [Pi.add_apply, oddBitVec_def]; fin_cases j <;> decide

end AppendixA10Example1

end Papers.arxiv_2507_10395
