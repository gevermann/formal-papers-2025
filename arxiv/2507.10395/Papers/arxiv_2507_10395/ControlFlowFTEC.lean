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
public import Papers.arxiv_2507_10395.CircuitGates
public import Papers.arxiv_2507_10395.CoherentNoiseTwirling
public import Papers.arxiv_2507_10395.CoherentPropagation
public import Papers.arxiv_2507_10395.FaultTolerantEC
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.SmallCEConstructions
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.QAOA
import Mathlib.Tactic.FinCases
import Papers.arxiv_2507_10395.DualRailConcatenation

/-!
# Distance-3 CE CSS Control Flow and Weak FTEC

Formalization of the CSS-separated distance-3 control flow and
Weak FTEC Theorem from `arXiv:2507.10395v2`:

1. CSS-separated decoders (`pauliXPart`, `pauliZPart`, `lookupDecodeX`, `lookupDecodeZ`).
2. Printed control flow (`algControlFlowOutcome`) and explicit `[[14, 1, 3]]` counterexample to the
   early-exit `Z`-correction step at line 1137 (`algControlFlow_fails_weakFTEC_ceCSS1413`).
3. Repaired control flow (`repairedControlFlowOutcome`, `repairedControlFlow_satisfies_weakFTEC`),
   interleaved collective-coherent rotation variant (`CERound`, `repairedCEControlFlowOutcome`,
   `repairedCEControlFlow_satisfies_weakFTEC`), and instantiations on `ceCSS1213`, `ceCSS1413`, and
   `ceCSS1433`.

## Main declarations

- `pauliXPart`, `pauliZPart`, `lookupDecodeX`, `lookupDecodeZ`, `algControlFlowOutcome`,
  `ceCSS1413ZGen`, `ceCSS1413XGen`, `closure_range_ceCSS1413_Z_X`,
  `algControlFlow_fails_weakFTEC_ceCSS1413`: CSS decoders, Algorithm `\label{alg:control_flow}`,
  and `[[14, 1, 3]]` counterexample.
- `repairedControlFlowOutcome`, `repairedControlFlow_satisfies_weakFTEC`: repaired CSS control flow
  and Weak FTEC (`t = 1`) theorem for general distance-`3` CSS codes.
- `CERound`, `repairedCEControlFlowOutcome`, `repairedCEControlFlow_satisfies_weakFTEC`:
  interleaved collective-coherent rotation round, repaired CE control flow, and Weak FTEC
  (`t = 1`) theorem.
- `ceCSS1213ZGen`, `ceCSS1213XGen`, `closure_range_ceCSS1213_Z_X`, `ceCSS1433ZGen`,
  `ceCSS1433XGen`, `closure_range_ceCSS1433_Z_X`,
  `ceCSS1213_ceCSS1413_ceCSS1433_weakFTEC_protocols`: Weak FTEC instantiations on `ceCSS1213`,
  `ceCSS1413`, and `ceCSS1433`.

## Source correspondence

- `arXiv:2507.10395v2`, Section V.D and
  Appendix (`Proof of Weak FTEC in Theorem~\ref{thm:weak_FTEC}`).
-/

public section

open scoped BigOperators InnerProductSpace Papers.arxiv_2507_10395

namespace Papers.arxiv_2507_10395

local notation "QS" => QuantumInformation.QubitSpace

section CSSControlFlowFTEC

private lemma negOne_mul_negOne {n : ℕ} : (negOne : PauliOp n) * negOne = 1 := by
  ext <;> simp [negOne_def, (by decide : (2 : ZMod 4) + 2 = 0)]

private lemma mul_toLinearMap_apply {n : ℕ} (A B : PauliOp n) (ψ : QS n) :
    A.toLinearMap (B.toLinearMap ψ) = (A * B).toLinearMap ψ := by
  rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul]

private lemma pauliXVec_phase {n : ℕ} (a : Fin n → ZMod 2) : (pauliXVec a).phase = 0 := rfl
private lemma pauliXVec_xVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).xVec j = zmod2ToBool n a j := rfl
private lemma pauliXVec_zVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).zVec j = false := rfl

private lemma shiftedPauliZVec_zero_phase {n : ℕ} (h : Fin n → ZMod 2) :
    (shiftedPauliZVec 0 h).phase = 0 := by
  have hz : h ⬝ᵥ (0 : Fin n → ZMod 2) = 0 := dotProduct_zero h
  change (if h ⬝ᵥ (0 : Fin n → ZMod 2) = 0 then (0 : ZMod 4) else 2) = 0
  rw [hz]; rfl

private lemma shiftedPauliZVec_xVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).xVec j = false := rfl

private lemma shiftedPauliZVec_zVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).zVec j = zmod2ToBool n h j := rfl

/-- Pure-$X$ part of `E : PauliOp n` with phase `0`. -/
def pauliXPart {n : ℕ} (E : PauliOp n) : PauliOp n := ⟨0, E.xVec, fun _ ↦ false⟩

/-- Pure-$Z$ part of `E : PauliOp n` with phase `0`. -/
def pauliZPart {n : ℕ} (E : PauliOp n) : PauliOp n := ⟨0, fun _ ↦ false, E.zVec⟩

private lemma pauliXPart_weight_le {n : ℕ} (E : PauliOp n) : (pauliXPart E).weight ≤ E.weight := by
  rw [PauliOp.weight_def, PauliOp.weight_def]; refine Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pauliXPart, Bool.or_false] at hi ⊢
    simp [hi]

private lemma pauliZPart_weight_le {n : ℕ} (E : PauliOp n) : (pauliZPart E).weight ≤ E.weight := by
  rw [PauliOp.weight_def, PauliOp.weight_def]; refine Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pauliZPart, Bool.false_or] at hi ⊢
    simp [hi]

private lemma pauliXPart_mul_pauliZPart {n : ℕ} (E : PauliOp n) :
    phasePow E.phase * (pauliXPart E * pauliZPart E) = E := by
  ext j <;> simp [pauliXPart, pauliZPart]

private lemma genSyndrome_pauliXPart {n mZ : ℕ} {genZ : Fin mZ → PauliOp n}
    (hZ : ∀ i j, (genZ i).xVec j = false) (E : PauliOp n) :
    genSyndrome genZ (pauliXPart E) = genSyndrome genZ E := by
  ext i; simp only [genSyndrome_def, decide_eq_decide]; refine not_congr ?_
  change Commute (pauliXPart E) (genZ i) ↔ Commute E (genZ i)
  simp [PauliOp.commute_iff, pauliXPart, hZ i]

private lemma genSyndrome_pauliZPart {n mX : ℕ} {genX : Fin mX → PauliOp n}
    (hX : ∀ i j, (genX i).zVec j = false) (E : PauliOp n) :
    genSyndrome genX (pauliZPart E) = genSyndrome genX E := by
  ext i; simp only [genSyndrome_def, decide_eq_decide]; refine not_congr ?_
  change Commute (pauliZPart E) (genX i) ↔ Commute E (genX i)
  simp [PauliOp.commute_iff, pauliZPart, hX i]

/-- Minimum-weight pure-$X$ syndrome decoder returning `1` on all-zero $Z$-syndrome. -/
noncomputable def lookupDecodeX {n mZ : ℕ} (genZ : Fin mZ → PauliOp n) (synZ : Fin mZ → Bool) :
    PauliOp n :=
  if synZ = fun _ ↦ false then 1
  else minWeightPauli (fun E ↦ (∀ j, E.zVec j = false) ∧ genSyndrome genZ E = synZ)

/-- Minimum-weight pure-$Z$ syndrome decoder returning `1` on all-zero $X$-syndrome. -/
noncomputable def lookupDecodeZ {n mX : ℕ} (genX : Fin mX → PauliOp n) (synX : Fin mX → Bool) :
    PauliOp n :=
  if synX = fun _ ↦ false then 1
  else minWeightPauli (fun E ↦ (∀ j, E.xVec j = false) ∧ genSyndrome genX E = synX)

@[simp] lemma lookupDecodeX_zero {n mZ : ℕ} (genZ : Fin mZ → PauliOp n) :
    lookupDecodeX genZ (fun _ ↦ false) = 1 := by simp [lookupDecodeX]

@[simp] lemma lookupDecodeZ_zero {n mX : ℕ} (genX : Fin mX → PauliOp n) :
    lookupDecodeZ genX (fun _ ↦ false) = 1 := by simp [lookupDecodeZ]

/-- Specification of `lookupDecodeX`: on pure-$Z$ generators `genZ`, it returns a pure-$X$ Pauli
operator reproducing `genSyndrome genZ E` with weight at most `(pauliXPart E).weight`. -/
theorem lookupDecodeX_spec {n mZ : ℕ} (genZ : Fin mZ → PauliOp n)
    (hZ : ∀ i j, (genZ i).xVec j = false) (E : PauliOp n) :
    (∀ j, (lookupDecodeX genZ (genSyndrome genZ E)).zVec j = false) ∧
      genSyndrome genZ (lookupDecodeX genZ (genSyndrome genZ E)) = genSyndrome genZ E ∧
      (lookupDecodeX genZ (genSyndrome genZ E)).weight ≤ (pauliXPart E).weight := by
  rw [lookupDecodeX]; split_ifs with h0
  · exact ⟨fun _ ↦ rfl, (genSyndrome_one genZ).trans h0.symm, by simp⟩
  · have h := minWeightPauli_spec
      (fun G : PauliOp n ↦ (∀ j, G.zVec j = false) ∧ genSyndrome genZ G = genSyndrome genZ E)
      (E := pauliXPart E) ⟨fun _ ↦ rfl, genSyndrome_pauliXPart hZ E⟩
    exact ⟨h.1.1, h.1.2, h.2⟩

/-- Specification of `lookupDecodeZ`: on pure-$X$ generators `genX`, it returns a pure-$Z$ Pauli
operator reproducing `genSyndrome genX E` with weight at most `(pauliZPart E).weight`. -/
theorem lookupDecodeZ_spec {n mX : ℕ} (genX : Fin mX → PauliOp n)
    (hX : ∀ i j, (genX i).zVec j = false) (E : PauliOp n) :
    (∀ j, (lookupDecodeZ genX (genSyndrome genX E)).xVec j = false) ∧
      genSyndrome genX (lookupDecodeZ genX (genSyndrome genX E)) = genSyndrome genX E ∧
      (lookupDecodeZ genX (genSyndrome genX E)).weight ≤ (pauliZPart E).weight := by
  rw [lookupDecodeZ]; split_ifs with h0
  · exact ⟨fun _ ↦ rfl, (genSyndrome_one genX).trans h0.symm, by simp⟩
  · have h := minWeightPauli_spec
      (fun G : PauliOp n ↦ (∀ j, G.xVec j = false) ∧ genSyndrome genX G = genSyndrome genX E)
      (E := pauliZPart E) ⟨fun _ ↦ rfl, genSyndrome_pauliZPart hX E⟩
    exact ⟨h.1.1, h.1.2, h.2⟩

/-- Printed control flow of Algorithm `\label{alg:control_flow}` (`arXiv:2507.10395v2`, lines
1103–1142), including the early-exit line 1137 applying `lookupDecodeZ genX mX1` directly when
`mZ1 = 0`, `mX1 ≠ 0`, and `mZ2 = 0`. -/
def algControlFlowOutcome {n mZ mX : ℕ} (genZ : Fin mZ → PauliOp n) (genX : Fin mX → PauliOp n)
    (faults : ℕ) (ψ_in φ_out : QS n) : Prop :=
  let zeroZ : Fin mZ → Bool := fun _ ↦ false; let zeroX : Fin mX → Bool := fun _ ↦ false
  (∃ fZ1 fZ2 fX1 mZ1 mZ2 mX1 φ1 φ2 φ3, fZ1 + fZ2 + fX1 = faults ∧ mZ1 ≠ zeroZ ∧ mX1 = zeroX ∧
    SingleFaultRound genZ fZ1 ψ_in mZ1 φ1 ∧ SingleFaultRound genZ fZ2 φ1 mZ2 φ2 ∧
    SingleFaultRound genX fX1 ((lookupDecodeX genZ mZ2)⁻¹.toLinearMap φ2) mX1 φ3 ∧ φ_out = φ3) ∨
  (∃ fZ1 fZ2 fX1 fX2 mZ1 mZ2 mX1 mX2 φ1 φ2 φ3 φ4, fZ1 + fZ2 + fX1 + fX2 = faults ∧
    mZ1 ≠ zeroZ ∧ mX1 ≠ zeroX ∧
    SingleFaultRound genZ fZ1 ψ_in mZ1 φ1 ∧ SingleFaultRound genZ fZ2 φ1 mZ2 φ2 ∧
    SingleFaultRound genX fX1 ((lookupDecodeX genZ mZ2)⁻¹.toLinearMap φ2) mX1 φ3 ∧
    SingleFaultRound genX fX2 φ3 mX2 φ4 ∧ φ_out = (lookupDecodeZ genX mX2)⁻¹.toLinearMap φ4) ∨
  (∃ fZ1 fX1 mZ1 mX1 φ1 φ2, fZ1 + fX1 = faults ∧ mZ1 = zeroZ ∧ mX1 = zeroX ∧
    SingleFaultRound genZ fZ1 ψ_in mZ1 φ1 ∧ SingleFaultRound genX fX1 φ1 mX1 φ2 ∧ φ_out = φ2) ∨
  (∃ fZ1 fX1 fZ2 fX2 mZ1 mX1 mZ2 mX2 φ1 φ2 φ3 φ4, fZ1 + fX1 + fZ2 + fX2 = faults ∧
    mZ1 = zeroZ ∧ mX1 ≠ zeroX ∧ mZ2 ≠ zeroZ ∧ SingleFaultRound genZ fZ1 ψ_in mZ1 φ1 ∧
    SingleFaultRound genX fX1 φ1 mX1 φ2 ∧ SingleFaultRound genZ fZ2 φ2 mZ2 φ3 ∧
    SingleFaultRound genX fX2 ((lookupDecodeX genZ mZ2)⁻¹.toLinearMap φ3) mX2 φ4 ∧
    φ_out = (lookupDecodeZ genX mX2)⁻¹.toLinearMap φ4) ∨
  (∃ fZ1 fX1 fZ2 mZ1 mX1 mZ2 φ1 φ2 φ3, fZ1 + fX1 + fZ2 = faults ∧ mZ1 = zeroZ ∧ mX1 ≠ zeroX ∧
    mZ2 = zeroZ ∧ SingleFaultRound genZ fZ1 ψ_in mZ1 φ1 ∧ SingleFaultRound genX fX1 φ1 mX1 φ2 ∧
    SingleFaultRound genZ fZ2 φ2 mZ2 φ3 ∧ φ_out = (lookupDecodeZ genX mX1)⁻¹.toLinearMap φ3)

/-- Explicit `10` $Z$-type stabilizer generators (`g_4, g_5', g_6, g_7, ..., g_{13}`) of the
`[[14, 1, 3]]` CE Steane code `ceCSS1413` from Appendix `\label{app:1413}` (lines 3242–3253). -/
def ceCSS1413ZGen : Fin 10 → PauliOp 14 :=
  ![pauliZ 0 * pauliZ 4 * pauliZ 8 * pauliZ 12,
    pauliZ 2 * pauliZ 5 * pauliZ 10 * pauliZ 13,
    pauliZ 6 * pauliZ 8 * pauliZ 10 * pauliZ 12,
    negOne * (pauliZ 0 * pauliZ 1),
    negOne * (pauliZ 2 * pauliZ 3),
    negOne * (pauliZ 4 * pauliZ 5),
    negOne * (pauliZ 6 * pauliZ 7),
    negOne * (pauliZ 8 * pauliZ 9),
    negOne * (pauliZ 10 * pauliZ 11),
    negOne * (pauliZ 12 * pauliZ 13)]

/-- Explicit `3` $X$-type stabilizer generators (`g_1, g_2, g_3`) of the `[[14, 1, 3]]` CE Steane
code `ceCSS1413` from Appendix `\label{app:1413}` (lines 3256–3261). -/
def ceCSS1413XGen : Fin 3 → PauliOp 14 :=
  ![pauliX 0 * pauliX 1 * pauliX 4 * pauliX 5 * pauliX 8 * pauliX 9 * pauliX 12 * pauliX 13,
    pauliX 2 * pauliX 3 * pauliX 4 * pauliX 5 * pauliX 10 * pauliX 11 * pauliX 12 * pauliX 13,
    pauliX 6 * pauliX 7 * pauliX 8 * pauliX 9 * pauliX 10 * pauliX 11 * pauliX 12 * pauliX 13]

private lemma ceCSS1413ZGen_xVec (i : Fin 10) (j : Fin 14) : (ceCSS1413ZGen i).xVec j = false := by
  fin_cases i <;> simp [ceCSS1413ZGen]

private lemma ceCSS1413XGen_zVec (i : Fin 3) (j : Fin 14) : (ceCSS1413XGen i).zVec j = false := by
  fin_cases i <;> simp [ceCSS1413XGen]

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma mul_phase_of_xVec_false {n : ℕ} {A B : PauliOp n} (hB : ∀ j, B.xVec j = false) :
    (A * B).phase = A.phase + B.phase := by
  have hc : (Finset.univ.filter fun j : Fin n ↦ A.zVec j && B.xVec j).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ by simp [hB j])
  rw [mul_phase, hc]; simp

private lemma ceCSS1413ZGen_zero_two_eq (k : Fin 3) (hk : k = 0 ∨ k = 2) :
    ceCSS1413ZGen ⟨k.1, by omega⟩ = dualRailTau 7 (shiftedPauliZVec 0 (simplex73Gen k)) := by
  ext m
  · rw [dualRailTau_phase, shiftedPauliZVec_zero_phase]; rcases hk with rfl | rfl <;> decide
  · rw [dualRailTau_xVec, shiftedPauliZVec_xVec]; rcases hk with rfl | rfl <;> simp [ceCSS1413ZGen]
  · rw [dualRailTau_zVec, shiftedPauliZVec_zVec, simplex73Gen_def]
    rcases hk with rfl | rfl <;> (dsimp [ceCSS1413ZGen]; revert m; decide)

private lemma ceCSS1413ZGen_one_eq :
    ceCSS1413ZGen 1 =
      dualRailTau 7 (shiftedPauliZVec 0 (simplex73Gen 1)) * dualRailPairZ 2 * dualRailPairZ 6 := by
  ext m
  · rw [mul_phase_of_xVec_false (fun _ ↦ by rw [dualRailPairZ_xVec]),
      mul_phase_of_xVec_false (fun _ ↦ by rw [dualRailPairZ_xVec]), dualRailTau_phase,
      shiftedPauliZVec_zero_phase, dualRailPairZ_phase, dualRailPairZ_phase]
    dsimp [ceCSS1413ZGen]; decide
  · simp only [mul_xVec, dualRailTau_xVec, shiftedPauliZVec_xVec, dualRailPairZ_xVec,
      Bool.xor_false]
    simp [ceCSS1413ZGen]
  · simp only [mul_zVec, dualRailTau_zVec, shiftedPauliZVec_zVec, dualRailPairZ_zVec,
      simplex73Gen_def]; dsimp [ceCSS1413ZGen]; revert m; decide

private lemma ceCSS1413ZGen_pair_eq (j : Fin 7) :
    ceCSS1413ZGen ⟨3 + j.1, by omega⟩ = dualRailPairZ j := by
  fin_cases j <;> dsimp only <;>
    (ext m <;>
      [(rw [dualRailPairZ_phase]; decide);
        (rw [dualRailPairZ_xVec]; simp [ceCSS1413ZGen]);
        (rw [dualRailPairZ_zVec]; dsimp [ceCSS1413ZGen]; revert m; decide)])

private lemma ceCSS1413XGen_eq (i : Fin 3) :
    ceCSS1413XGen i = dualRailTau 7 (pauliXVec (simplex73Gen i)) := by
  fin_cases i <;> dsimp only <;>
    (ext m <;>
      [(rw [dualRailTau_phase, pauliXVec_phase]; decide);
        (rw [dualRailTau_xVec, pauliXVec_xVec, simplex73Gen_def]; dsimp [ceCSS1413XGen]
         revert m; decide);
        (rw [dualRailTau_zVec, pauliXVec_zVec]; simp [ceCSS1413XGen])])

/-- The table generators `ceCSS1413ZGen` and `ceCSS1413XGen` generate the full stabilizer
subgroup of `ceCSS1413`. -/
theorem closure_range_ceCSS1413_Z_X :
    Subgroup.closure (Set.range (Sum.elim ceCSS1413ZGen ceCSS1413XGen)) =
      ceCSS1413.toStabilizerCode.subgroup := by
  rw [ceCSS1413_def, dualRailCSS_toStabilizerCode]
  have hmemZ : ∀ k : Fin 3,
      dualRailTau 7 (shiftedPauliZVec 0 (simplex73Gen k)) ∈
        (dualRailStabilizer steaneBaseCSS713.toStabilizerCode).subgroup := fun k ↦ by
    refine dualRailTau_mem_dualRailStabilizer _ ?_
    rw [CSSCode.mem_toStabilizerCode_iff, steaneBaseCSS713_C1, steaneBaseCSS713_shift,
      Submodule.euclideanDual_euclideanDual, simplex73_def]
    exact ⟨0, steaneBaseCSS713.C₂.zero_mem, simplex73Gen k, Submodule.subset_span ⟨k, rfl⟩,
      by simp⟩
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i | i, rfl⟩
    · by_cases hi : i.1 < 3
      · rcases (by revert hi; fin_cases i <;> dsimp only <;> decide :
          i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · rw [Sum.elim_inl, show (0 : Fin 10) = ⟨(0 : Fin 3).1, by omega⟩ from rfl,
            ceCSS1413ZGen_zero_two_eq 0 (Or.inl rfl)]; exact hmemZ 0
        · rw [Sum.elim_inl, ceCSS1413ZGen_one_eq]
          exact (dualRailStabilizer _).subgroup.mul_mem
            ((dualRailStabilizer _).subgroup.mul_mem (hmemZ 1)
              (dualRailPairZ_mem_dualRailStabilizer _ 2))
            (dualRailPairZ_mem_dualRailStabilizer _ 6)
        · rw [Sum.elim_inl, show (2 : Fin 10) = ⟨(2 : Fin 3).1, by omega⟩ from rfl,
            ceCSS1413ZGen_zero_two_eq 2 (Or.inr rfl)]; exact hmemZ 2
      · let j : Fin 7 := ⟨i.1 - 3, by omega⟩
        rw [Sum.elim_inl, show i = ⟨3 + j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega),
          ceCSS1413ZGen_pair_eq j]
        exact dualRailPairZ_mem_dualRailStabilizer _ j
    · rw [Sum.elim_inr, ceCSS1413XGen_eq]
      refine dualRailTau_mem_dualRailStabilizer _ ?_
      rw [CSSCode.mem_toStabilizerCode_iff, steaneBaseCSS713_C2, steaneBaseCSS713_shift,
        simplex73_def]
      exact ⟨simplex73Gen i, Submodule.subset_span ⟨i, rfl⟩, 0,
        (Submodule.euclideanDual _).zero_mem, by simp⟩
  · intro f hf; rw [mem_dualRailStabilizer_iff] at hf; rcases hf with ⟨g, hg, b, rfl⟩
    rw [CSSCode.mem_toStabilizerCode_iff, steaneBaseCSS713_C1, steaneBaseCSS713_C2,
      steaneBaseCSS713_shift, Submodule.euclideanDual_euclideanDual] at hg
    rcases hg with ⟨a, ha, h, hh, rfl⟩
    set H := Subgroup.closure (Set.range (Sum.elim ceCSS1413ZGen ceCSS1413XGen))
    rw [map_mul]; refine H.mul_mem (H.mul_mem ?_ ?_) ?_
    · rw [simplex73_def] at ha
      induction ha using Submodule.span_induction with
      | mem x hx => rcases hx with ⟨i, rfl⟩; rw [← ceCSS1413XGen_eq i]
                    exact Subgroup.subset_closure ⟨Sum.inr i, rfl⟩
      | zero => simp [H.one_mem]
      | add _ _ _ _ ihx ihy => rw [pauliXVec_add, map_mul]; exact H.mul_mem ihx ihy
      | smul c _ _ ihx =>
        rcases zmod2_cases c with rfl | rfl
        · simp [H.one_mem]
        · simpa using ihx
    · rw [simplex73_def] at hh
      induction hh using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩; fin_cases i <;> dsimp only
        · change dualRailTau 7 (shiftedPauliZVec 0 (simplex73Gen 0)) ∈ H
          rw [← ceCSS1413ZGen_zero_two_eq 0 (Or.inl rfl)]
          exact Subgroup.subset_closure ⟨Sum.inl 0, rfl⟩
        · change dualRailTau 7 (shiftedPauliZVec 0 (simplex73Gen 1)) ∈ H
          have heq : dualRailTau 7 (shiftedPauliZVec 0 (simplex73Gen 1)) =
              ceCSS1413ZGen 1 * ceCSS1413ZGen 5 * ceCSS1413ZGen 9 := by
            rw [ceCSS1413ZGen_one_eq,
              show (5 : Fin 10) = ⟨3 + (2 : Fin 7).1, by omega⟩ from rfl, ceCSS1413ZGen_pair_eq 2,
              show (9 : Fin 10) = ⟨3 + (6 : Fin 7).1, by omega⟩ from rfl, ceCSS1413ZGen_pair_eq 6]
            simp only [mul_assoc]
            rw [← mul_assoc (dualRailPairZ (6 : Fin 7)) (dualRailPairZ 2),
              (commute_dualRailPairZ 6 2).eq,
              mul_assoc (dualRailPairZ (2 : Fin 7)) (dualRailPairZ 6),
              dualRailPairZ_mul_self, mul_one, dualRailPairZ_mul_self, mul_one]
          rw [heq]; exact H.mul_mem (H.mul_mem (Subgroup.subset_closure ⟨Sum.inl 1, rfl⟩)
            (Subgroup.subset_closure ⟨Sum.inl 5, rfl⟩)) (Subgroup.subset_closure ⟨Sum.inl 9, rfl⟩)
        · change dualRailTau 7 (shiftedPauliZVec 0 (simplex73Gen 2)) ∈ H
          rw [← ceCSS1413ZGen_zero_two_eq 2 (Or.inr rfl)]
          exact Subgroup.subset_closure ⟨Sum.inl 2, rfl⟩
      | zero => simp [H.one_mem]
      | add _ _ _ _ ihx ihy => rw [shiftedPauliZVec_add, map_mul]; exact H.mul_mem ihx ihy
      | smul c _ _ ihx =>
        rcases zmod2_cases c with rfl | rfl
        · simp [H.one_mem]
        · simpa using ihx
    · rw [dualRailPairZProd_def]; refine H.list_prod_mem fun x hx ↦ ?_
      rw [List.mem_map] at hx; rcases hx with ⟨j, _, rfl⟩
      split_ifs
      · rw [← ceCSS1413ZGen_pair_eq j]
        exact Subgroup.subset_closure ⟨Sum.inl ⟨3 + j.1, by omega⟩, rfl⟩
      · exact H.one_mem

private def ce1413AllOnes7 : Fin 7 → ZMod 2 := fun _ ↦ 1

private lemma ce1413AllOnes7_mem_C1 : ce1413AllOnes7 ∈ steaneBaseCSS713.C₁ := by
  rw [steaneBaseCSS713_C1, simplex73_def, Submodule.mem_euclideanDual_span]
  rintro _ ⟨i, rfl⟩; fin_cases i <;> dsimp only <;> rw [simplex73Gen_def] <;> decide

private lemma sum_eq_zero_of_mem_simplex73 {x : Fin 7 → ZMod 2} (hx : x ∈ simplex73) :
    ∑ k : Fin 7, x k = 0 := by
  rw [simplex73_def] at hx
  induction hx using Submodule.span_induction with
  | mem v hv => rcases hv with ⟨i, rfl⟩; fin_cases i <;> dsimp only <;> rw [simplex73Gen_def] <;>
                  decide
  | zero => simp
  | add _ _ _ _ ihu ihv => simp only [Pi.add_apply, Finset.sum_add_distrib, ihu, ihv, add_zero]
  | smul _ _ _ ihu => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ihu, mul_zero]

private lemma ce1413AllOnes7_notMem_simplex73 : ce1413AllOnes7 ∉ simplex73 := fun hx ↦ by
  have hsum := sum_eq_zero_of_mem_simplex73 hx; revert hsum; decide

private def ce1413ZBar : PauliOp 14 :=
  pauliZ 0 * pauliZ 2 * pauliZ 4 * pauliZ 6 * pauliZ 8 * pauliZ 10 * pauliZ 12

private lemma ce1413ZBar_ketLogical (v₀ : Fin 7 → ZMod 2) :
    ce1413ZBar.toLinearMap (ceCSS1413.ketLogical (dupVec v₀)) =
      (if ∑ k : Fin 7, v₀ k = 0 then (1 : ℂ) else -1) • ceCSS1413.ketLogical (dupVec v₀) := by
  have hp : ce1413ZBar.phase = 0 := by decide
  have hx : ∀ j, ce1413ZBar.xVec j = false := by simp [ce1413ZBar]
  have hz_odd : ∀ k : Fin 7, ce1413ZBar.zVec (oddIdx k) = false := fun k ↦ by
    fin_cases k <;> dsimp only <;> simp only [oddIdx_def, ce1413ZBar] <;> decide
  have hz_even : ∀ k : Fin 7, ce1413ZBar.zVec (evenIdx k) = true := fun k ↦ by
    fin_cases k <;> dsimp only <;> simp only [evenIdx_def, ce1413ZBar] <;> decide
  have hsh_even : ∀ k : Fin 7, ceCSS1413.shift (evenIdx k) = 0 := fun k ↦ by
    rw [ceCSS1413_def, dualRailCSS_shift, steaneBaseCSS713_shift]; simp [even_evenIdx]
  rw [CSSCode.ketLogical_def, map_smul, map_sum, smul_comm]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc2 : c.1 ∈ (dualRailCSS steaneBaseCSS713).C₂ := ceCSS1413_def ▸ c.2
  rw [dualRailCSS_C2, Submodule.mem_map] at hc2; rcases hc2 with ⟨c₀, hc₀, hce⟩
  have hc0_sum : ∑ k : Fin 7, c₀ k = 0 := sum_eq_zero_of_mem_simplex73 (steaneBaseCSS713_C2 ▸ hc₀)
  rw [PauliOp.toLinearMap_ket, hp, phaseFactor_zero, one_mul]
  have hxo : (fun j : Fin 14 ↦
      xor (zmod2ToBool 14 (ceCSS1413.shift + dupVec v₀ + c.1) j) (ce1413ZBar.xVec j)) =
      zmod2ToBool 14 (ceCSS1413.shift + dupVec v₀ + c.1) := by ext j; simp [hx j]
  have hcard_mod : ((Finset.univ.filter fun j : Fin 14 ↦
      ce1413ZBar.zVec j && zmod2ToBool 14 (ceCSS1413.shift + dupVec v₀ + c.1) j).card : ZMod 2) =
      ∑ k : Fin 7, v₀ k := by
    rw [Finset.card_filter, Nat.cast_sum, sum_fin_two_mul (n := 7)]
    have hsum_k : (∑ k : Fin 7,
        (((if (ce1413ZBar.zVec (evenIdx k) &&
              zmod2ToBool 14 (ceCSS1413.shift + dupVec v₀ + c.1) (evenIdx k)) = true
            then 1 else 0 : ℕ) : ZMod 2) +
          ((if (ce1413ZBar.zVec (oddIdx k) &&
              zmod2ToBool 14 (ceCSS1413.shift + dupVec v₀ + c.1) (oddIdx k)) = true
            then 1 else 0 : ℕ) : ZMod 2))) = ∑ k : Fin 7, (v₀ k + c₀ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hz_even k, hz_odd k, Bool.false_and, Bool.true_and, ← hce]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero, zmod2ToBool_apply,
        Pi.add_apply, hsh_even k, zero_add, dupVec_apply (n := 7), evenIdx_div_two]
      rcases zmod2_cases (v₀ k + c₀ k) with h | h <;> simp [h]
    rw [hsum_k, Finset.sum_add_distrib, hc0_sum, add_zero]
  set card := (Finset.univ.filter fun j : Fin 14 ↦
    ce1413ZBar.zVec j && zmod2ToBool 14 (ceCSS1413.shift + dupVec v₀ + c.1) j).card
  rw [hxo]; rcases Nat.even_or_odd card with hm | hm
  · have h0 : ∑ k : Fin 7, v₀ k = 0 := hcard_mod.symm.trans (ZMod.natCast_eq_zero_iff_even.mpr hm)
    rw [hm.neg_one_pow, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
  · have hne : ∑ k : Fin 7, v₀ k ≠ 0 := by
      rw [← hcard_mod, ne_eq, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]; exact hm
    rw [hm.neg_one_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma pauli_eigen_of_mem_subgroup {n : ℕ} {S : StabilizerCode n}
    {ψ : QS n} (hψ : ψ ∈ S.codespace) {g : PauliOp n} (hg : g ∈ S.subgroup) (E : PauliOp n) :
    g.toLinearMap (E.toLinearMap ψ) =
      (if decide (E * g ≠ g * E) then (-1 : ℂ) else 1) • E.toLinearMap ψ := by
  have hcomm : g * E = (if decide (E * g ≠ g * E) then negOne else 1) * (E * g) := by
    rcases PauliOp.commute_or_anticommute E g with hc | ha
    · simp [hc]
    · have hne : E * g ≠ g * E := fun heq ↦ negOne_ne_one
        (mul_right_cancel ((one_mul (g * E)).trans (heq.symm.trans ha))).symm
      rw [decide_eq_true hne, ite_eq_left rfl, show g * E = negOne * (E * g) by
        rw [ha, ← mul_assoc negOne negOne, negOne_mul_negOne, one_mul]]
  rw [mul_toLinearMap_apply]; nth_rw 1 [hcomm]
  rw [← mul_toLinearMap_apply, ← mul_toLinearMap_apply, hψ g hg]
  by_cases hdec : E * g ≠ g * E
  · simp [hdec, negOne_def, phasePow_toLinearMap, phaseFactor_two]
  · simp [hdec]

private lemma pauli_eigen_gen {n m : ℕ} {S : StabilizerCode n} {gen : Fin m → PauliOp n}
    (hsub : ∀ i, gen i ∈ S.subgroup) {ψ : QS n} (hψ : ψ ∈ S.codespace) (P : PauliOp n) (i : Fin m) :
    (gen i).toLinearMap (P.toLinearMap ψ) =
      (if genSyndrome gen P i then (-1 : ℂ) else 1) • P.toLinearMap ψ := by
  have h := pauli_eigen_of_mem_subgroup hψ (hsub i) P; rw [genSyndrome_def]
  by_cases hc : P * gen i = gen i * P <;> simp [hc, h]

private lemma genSyndrome_pureZ_pureZ {n mZ : ℕ} {genZ : Fin mZ → PauliOp n}
    (hZ : ∀ i j, (genZ i).xVec j = false) {P : PauliOp n} (hP : ∀ j, P.xVec j = false) :
    genSyndrome genZ P = fun _ ↦ false := by
  ext i; rw [genSyndrome_def, decide_eq_false_iff_not, not_not]
  exact ((PauliOp.commute_iff _ _).mpr (Finset.sum_eq_zero fun j _ ↦ by simp [hP j, hZ i j])).eq

private lemma support_singleton_of_weight_le_one {n : ℕ} {E : PauliOp n} (hw : E.weight ≤ 1)
    {j₀ : Fin n} (hj₀ : E.xVec j₀ = true ∨ E.zVec j₀ = true) :
    ∀ j, j ≠ j₀ → E.xVec j = false ∧ E.zVec j = false := by
  intro j hne; by_contra hbad
  have hsub : ({j, j₀} : Finset (Fin n)) ⊆ Finset.univ.filter (fun i ↦ E.xVec i || E.zVec i) := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true]
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · by_contra hnot; apply hbad; exact ⟨by simp_all, by simp_all⟩
    · rw [Finset.mem_singleton] at hk'; subst hk'; exact hj₀
  have hcard := Finset.card_le_card hsub; rw [Finset.card_pair hne, ← PauliOp.weight_def] at hcard
  omega

private lemma weight_le_one_of_support_singleton {n : ℕ} {E : PauliOp n} (j₀ : Fin n)
    (hsupp : ∀ j, j ≠ j₀ → E.xVec j = false ∧ E.zVec j = false) : E.weight ≤ 1 := by
  rw [PauliOp.weight_def]
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_singleton j₀).le
  rw [Finset.mem_singleton]; by_contra hne; have := hsupp j hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [this.1, this.2] at hj

private lemma ceCSS1413_pauliZ_decode_cases {R : PauliOp 14}
    (hRx : ∀ j, R.xVec j = false) (hRw : R.weight ≤ 1)
    (hRsyn : genSyndrome ceCSS1413XGen R = ![false, true, false]) :
    ∃ α : ZMod 4, R = phasePow α * pauliZ 2 ∨ R = phasePow α * pauliZ 3 := by
  have hex : ∃ k : Fin 14, R.zVec k = true := by
    by_contra hno; push Not at hno
    have hR0 : R = phasePow R.phase := by
      ext j <;> [rfl; exact hRx j; exact Bool.eq_false_iff.mpr (hno j)]
    have h0 := congrFun hRsyn 1
    rw [hR0, ← mul_one (phasePow R.phase), genSyndrome_phasePow_mul, genSyndrome_one] at h0
    simp at h0
  obtain ⟨k, hk⟩ := hex
  have huniq := fun j hj ↦ (support_singleton_of_weight_le_one hRw (Or.inr hk) j hj).2
  have hReq : R = phasePow R.phase * pauliZ k := by
    ext j
    · simp
    · simp [hRx j]
    · by_cases hj : j = k
      · subst hj; simp [hk]
      · simp [hj, huniq j hj]
  have hksyn : genSyndrome ceCSS1413XGen (pauliZ k) = ![false, true, false] := by
    rw [← hRsyn, hReq, genSyndrome_phasePow_mul]
  have hk23 : k = 2 ∨ k = 3 := by
    have h0 := congrFun hksyn 0; have h1 := congrFun hksyn 1; have h2 := congrFun hksyn 2
    simp only [genSyndrome_def] at h0 h1 h2; fin_cases k <;> dsimp only <;>
      first | (left; rfl) | (right; rfl) |
        (exfalso; revert h0 h1 h2; dsimp [ceCSS1413XGen]; decide)
  exact ⟨R.phase, hk23.elim (fun h ↦ Or.inl (h ▸ hReq)) (fun h ↦ Or.inr (h ▸ hReq))⟩

/-- Counterexample showing the printed control flow `algControlFlowOutcome` fails Condition **(a)**
of Weak FTEC (`t = 1`) on `ceCSS1413`: for `e₁ = 0`, `e₂ = 1`, normalized codeword `\ket{+}_L`,
and a single `pauliZ 4` fault after `g_1` and before `g_2` during the first $X$-stabilizer round,
`mZ2 = 0` triggers line 1137 applying `pauliZ 2` or `pauliZ 3` instead of re-measuring `m_X^(2)`,
producing a logical $\bar{Z}$ error violating `IsCorrectableByPerfectDecoding`. -/
theorem algControlFlow_fails_weakFTEC_ceCSS1413 :
    ¬ IsWeakFTEC ceCSS1413.toStabilizerCode 1
      (algControlFlowOutcome ceCSS1413ZGen ceCSS1413XGen) := by
  intro ⟨hA, _⟩
  let S := ceCSS1413.toStabilizerCode; let k0 := ceCSS1413.ketLogical 0
  let k1 := ceCSS1413.ketLogical (dupVec ce1413AllOnes7)
  let s2inv : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let ψ_plus : QS 14 := s2inv • (k0 + k1); let ψ_minus : QS 14 := s2inv • (k0 - k1)
  have hk1_mem_C1 : dupVec ce1413AllOnes7 ∈ ceCSS1413.C₁ := by
    rw [ceCSS1413_def, dualRailCSS_C1, Submodule.mem_map]
    exact ⟨ce1413AllOnes7, ce1413AllOnes7_mem_C1, rfl⟩
  have hsub_notMem : (0 : Fin 14 → ZMod 2) - dupVec ce1413AllOnes7 ∉ ceCSS1413.C₂ := by
    rw [zero_sub, Submodule.neg_mem_iff, ceCSS1413_def, dualRailCSS_C2, Submodule.mem_map]
    rintro ⟨v, hv, heq⟩; rw [steaneBaseCSS713_C2] at hv
    exact ce1413AllOnes7_notMem_simplex73 ((dupVec_injective heq) ▸ hv)
  have hk0_codes : k0 ∈ S.codespace := ceCSS1413.ketLogical_mem_codespace ceCSS1413.C₁.zero_mem
  have hk1_codes : k1 ∈ S.codespace := ceCSS1413.ketLogical_mem_codespace hk1_mem_C1
  have hψ_codes : ψ_plus ∈ S.codespace :=
    S.codespace.smul_mem _ (S.codespace.add_mem hk0_codes hk1_codes)
  have hψm_codes : ψ_minus ∈ S.codespace :=
    S.codespace.smul_mem _ (S.codespace.sub_mem hk0_codes hk1_codes)
  have h00 : ⟪k0, k0⟫_ℂ = 1 := ceCSS1413.inner_ketLogical_of_sub_mem (by simp)
  have h11 : ⟪k1, k1⟫_ℂ = 1 := ceCSS1413.inner_ketLogical_of_sub_mem (by simp)
  have h01 : ⟪k0, k1⟫_ℂ = 0 := ceCSS1413.inner_ketLogical_of_sub_notMem hsub_notMem
  have h10 : ⟪k1, k0⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hs2sq : starRingEnd ℂ s2inv * s2inv = (1 / 2 : ℂ) := by
    simp only [s2inv, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hnorm_plus : ⟪ψ_plus, ψ_plus⟫_ℂ = 1 := by
    simp only [ψ_plus, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, h00, h01,
      h10, h11]; linear_combination 2 * hs2sq
  have horth : ⟪ψ_plus, ψ_minus⟫_ℂ = 0 := by
    simp only [ψ_plus, ψ_minus, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      h00, h01, h10, h11]; ring
  have hψ_ne : ψ_plus ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hnorm_plus; exact zero_ne_one hnorm_plus
  have hzBar_plus : ce1413ZBar.toLinearMap ψ_plus = ψ_minus := by
    have hk0z : ce1413ZBar.toLinearMap k0 = k0 := by
      rw [show k0 = ceCSS1413.ketLogical (dupVec (0 : Fin 7 → ZMod 2)) by simp [k0],
        ce1413ZBar_ketLogical]; simp
    have hk1z : ce1413ZBar.toLinearMap k1 = -k1 := by
      dsimp [k1]; rw [ce1413ZBar_ketLogical, ite_eq_right_iff.mpr
        (fun h ↦ absurd h (by decide : ∑ k : Fin 7, ce1413AllOnes7 k ≠ 0)), neg_one_smul]
    simp only [ψ_plus, ψ_minus, map_smul, map_add, hk0z, hk1z, sub_eq_add_neg]
  let mX1 : Fin 3 → Bool := ![false, true, false]; let φ2 : QS 14 := (pauliZ 4).toLinearMap ψ_plus
  let R := lookupDecodeZ ceCSS1413XGen mX1; let φ_out : QS 14 := R⁻¹.toLinearMap φ2
  have hφ2_ne : φ2 ≠ 0 := fun h0 ↦ hψ_ne (norm_eq_zero.mp
    (((pauliZ (4 : Fin 14)).norm_toLinearMap ψ_plus).symm.trans (by
      rw [show (pauliZ (4 : Fin 14)).toLinearMap ψ_plus = φ2 from rfl, h0, norm_zero])))
  have hsubZ : ∀ i, ceCSS1413ZGen i ∈ S.subgroup := fun i ↦
    closure_range_ceCSS1413_Z_X ▸ Subgroup.subset_closure ⟨Sum.inl i, rfl⟩
  have hsubX : ∀ i, ceCSS1413XGen i ∈ S.subgroup := fun i ↦
    closure_range_ceCSS1413_Z_X ▸ Subgroup.subset_closure ⟨Sum.inr i, rfl⟩
  have hr1 : SingleFaultRound ceCSS1413ZGen 0 ψ_plus (fun _ ↦ false) ψ_plus := by
    refine Or.inl ⟨rfl, ?_, hψ_ne⟩
    have heig : ∀ i : Fin 10, (ceCSS1413ZGen i).toLinearMap ψ_plus =
        (if false then (-1 : ℂ) else 1) • ψ_plus := fun i ↦ by simp [hψ_codes _ (hsubZ i)]
    rw [syndromeProjector_def, foldr_eigProj_of_eigen heig]; simp
  have hr2 : SingleFaultRound ceCSS1413XGen 1 ψ_plus mX1 φ2 := by
    refine Or.inr ⟨rfl, (List.finRange 3).take 1, (List.finRange 3).drop 2, 1, true, pauliZ 4,
      by rw [PauliOp.weight_def]; decide, Or.inl ?_, hφ2_ne⟩
    have hpre : eigProj (ceCSS1413XGen 0) false ψ_plus = ψ_plus := by
      rw [eigProj_apply_of_eigen (by simp [hψ_codes _ (hsubX 0)] :
        (ceCSS1413XGen 0).toLinearMap ψ_plus = (if false then (-1 : ℂ) else 1) • ψ_plus)]; simp
    have hstep : ∀ (i : Fin 3) (b : Bool), genSyndrome ceCSS1413XGen (pauliZ 4) i = b →
        eigProj (ceCSS1413XGen i) b φ2 = φ2 := fun i b hb ↦ by
      have hi := pauli_eigen_gen hsubX hψ_codes (pauliZ 4) i; rw [hb] at hi
      rw [eigProj_apply_of_eigen (by simpa using hi), ite_eq_left rfl]
    have hgate := hstep 1 true (by rw [genSyndrome_def]; dsimp [ceCSS1413XGen]; decide)
    have hpost := hstep 2 false (by rw [genSyndrome_def]; dsimp [ceCSS1413XGen]; decide)
    rw [show (List.finRange 3).take 1 = [0] by decide,
      show (List.finRange 3).drop 2 = [2] by decide]
    simp only [List.foldr_cons, List.foldr_nil, LinearMap.comp_apply, LinearMap.id_apply]
    change φ2 = eigProj (ceCSS1413XGen 2) (mX1 2)
      (eigProj (ceCSS1413XGen 1) true ((pauliZ 4).toLinearMap
        (eigProj (ceCSS1413XGen 0) (mX1 0) ψ_plus)))
    rw [show mX1 0 = false from rfl, show mX1 2 = false from rfl, hpre, hgate, hpost]
  have hr3 : SingleFaultRound ceCSS1413ZGen 0 φ2 (fun _ ↦ false) φ2 :=
    Or.inl ⟨rfl, by
      have hz4 : genSyndrome ceCSS1413ZGen (pauliZ 4) = fun _ ↦ false :=
        genSyndrome_pureZ_pureZ ceCSS1413ZGen_xVec (fun j ↦ pauliZ_xVec 4 j)
      rw [syndromeProjector_def, foldr_eigProj_of_eigen fun i ↦ by
        have h := pauli_eigen_gen hsubZ hψ_codes (pauliZ 4) i; rwa [hz4] at h]; simp, hφ2_ne⟩
  have halg : algControlFlowOutcome ceCSS1413ZGen ceCSS1413XGen 1
      ((1 : PauliOp 14).toLinearMap ψ_plus) φ_out :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨0, 1, 0, fun _ ↦ false, mX1, fun _ ↦ false, ψ_plus, φ2, φ2,
      rfl, rfl, fun h ↦ by have h1 := congrFun h 1; simp [mX1] at h1, rfl, by simpa using hr1,
      hr2, hr3, rfl⟩)))
  rcases hA 0 1 (by omega) ψ_plus hψ_codes 1 (by simp) φ_out halg with
    ⟨_, E', hE', c', hc', heq'⟩
  have hmX1_eq : mX1 = genSyndrome ceCSS1413XGen (pauliZ 2) := by
    ext i; fin_cases i <;> dsimp only <;>
      (dsimp [mX1]; rw [genSyndrome_def]; dsimp [ceCSS1413XGen]; decide)
  have hRspec := lookupDecodeZ_spec ceCSS1413XGen ceCSS1413XGen_zVec (pauliZ 2)
  rw [← hmX1_eq] at hRspec
  have hRw : R.weight ≤ 1 := hRspec.2.2.trans ((pauliZPart_weight_le (pauliZ 2)).trans (by
    rw [PauliOp.weight_def]; decide))
  obtain ⟨α, hR23⟩ := ceCSS1413_pauliZ_decode_cases hRspec.1 hRw hRspec.2.1
  have hz24 : pauliZ (2 : Fin 14) * pauliZ 4 = pauliZ 0 * ceCSS1413ZGen 2 * ce1413ZBar := by
    ext m
    · decide
    · revert m; decide
    · revert m; decide
  have hz34 : pauliZ (3 : Fin 14) * pauliZ 4 =
      negOne * (pauliZ 0 * (ceCSS1413ZGen 4 * ceCSS1413ZGen 2) * ce1413ZBar) := by
    ext m
    · decide
    · revert m; decide
    · revert m; decide
  have hinv_z : ∀ (k : Fin 14), (phasePow α * pauliZ k)⁻¹ = phasePow (-α) * pauliZ k := fun k ↦ by
    ext j <;> simp
  have hφ_out_eq : ∃ c : ℂ, ‖c‖ = 1 ∧ φ_out = c • (pauliZ 0).toLinearMap ψ_minus := by
    rcases hR23 with hR2 | hR3
    · refine ⟨phaseFactor (-α), norm_phaseFactor (-α), ?_⟩
      change R⁻¹.toLinearMap ((pauliZ 4).toLinearMap ψ_plus) = _; dsimp only [R]
      rw [mul_toLinearMap_apply, hR2, hinv_z, mul_assoc, hz24, ← mul_assoc, ← mul_assoc,
        ← mul_toLinearMap_apply _ ce1413ZBar ψ_plus, ← mul_toLinearMap_apply _ (ceCSS1413ZGen 2),
        ← mul_toLinearMap_apply (phasePow (-α)) (pauliZ 0), phasePow_toLinearMap,
        LinearMap.smul_apply, LinearMap.id_apply, hzBar_plus, hψm_codes _ (hsubZ 2)]
    · refine ⟨phaseFactor (-α) * (-1), by simp [norm_phaseFactor], ?_⟩
      change R⁻¹.toLinearMap ((pauliZ 4).toLinearMap ψ_plus) = _; dsimp only [R]
      rw [mul_toLinearMap_apply, hR3, hinv_z, mul_assoc, hz34, ← mul_assoc _ negOne,
        ← mul_toLinearMap_apply _ (pauliZ 0 * _ * _),
        ← mul_toLinearMap_apply (phasePow (-α)) negOne, phasePow_toLinearMap, negOne_def,
        phasePow_toLinearMap, phaseFactor_two, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_comm (phaseFactor (-α)) (-1),
        ← mul_toLinearMap_apply _ ce1413ZBar ψ_plus,
        ← mul_toLinearMap_apply (pauliZ 0) (ceCSS1413ZGen 4 * ceCSS1413ZGen 2), hzBar_plus,
        hψm_codes _ (S.subgroup.mul_mem (hsubZ 4) (hsubZ 2))]
  obtain ⟨c, hc, hφc⟩ := hφ_out_eq
  let Q : PauliOp 14 := pauliZ 0 * E'
  have hz0_sq : pauliZ (0 : Fin 14) * pauliZ 0 = 1 := by ext j <;> simp
  have hQ_eq : c • ψ_minus = c' • Q.toLinearMap ψ_plus := by
    have happ := congrArg (pauliZ (0 : Fin 14)).toLinearMap (hφc.symm.trans heq')
    rw [map_smul _ c, map_smul _ c', mul_toLinearMap_apply, hz0_sq, map_one,
      Module.End.one_eq_id, LinearMap.id_apply, mul_toLinearMap_apply] at happ
    exact happ
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc; norm_num at hc
  have hc'0 : c' ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc'; norm_num at hc'
  have hQ_norm : Q ∈ S.normalizer := by
    rw [StabilizerCode.mem_normalizer_iff_commute]; intro s hs
    refine (PauliOp.commute_or_anticommute Q s).resolve_right fun hanti ↦ ?_
    have hsQ : s * Q = negOne * (Q * s) := by
      rw [hanti, ← mul_assoc negOne negOne, negOne_mul_negOne, one_mul]
    have hfix : s.toLinearMap (Q.toLinearMap ψ_plus) = Q.toLinearMap ψ_plus := by
      rw [show Q.toLinearMap ψ_plus = (c'⁻¹ * c) • ψ_minus by
        rw [← smul_smul, hQ_eq, smul_smul, inv_mul_cancel₀ hc'0, one_smul], map_smul,
        hψm_codes s hs]
    have hneg : Q.toLinearMap ψ_plus = -(Q.toLinearMap ψ_plus) := by
      conv_lhs =>
        rw [← hfix, mul_toLinearMap_apply, hsQ, ← mul_toLinearMap_apply, negOne_def,
          phasePow_toLinearMap, phaseFactor_two, LinearMap.smul_apply, LinearMap.id_apply,
          neg_one_smul, ← mul_toLinearMap_apply Q s ψ_plus, hψ_codes s hs]
    have hQ0 := (smul_eq_zero.mp (show (2 : ℂ) • Q.toLinearMap ψ_plus = 0 by
      rw [two_smul, add_eq_zero_iff_eq_neg.mpr hneg])).resolve_left two_ne_zero
    exact hψ_ne (norm_eq_zero.mp ((Q.norm_toLinearMap ψ_plus).symm.trans (by rw [hQ0, norm_zero])))
  have hQwt : Q.weight < S.stabilizerDistance := by
    have := ((StabilizerCode.hasParams_iff 1 3 S).mp
      ((CSSCode.hasParams_def 1 3 _).mp hasParams_ceCSS1413)).2
    have : Q.weight ≤ (pauliZ (0 : Fin 14)).weight + E'.weight := PauliOp.weight_mul_le _ _
    have : (pauliZ (0 : Fin 14)).weight ≤ 1 := by rw [PauliOp.weight_def]; decide
    omega
  obtain ⟨γ, s₀, hs₀, hQ_stab⟩ := PauliOp.eq_phasePow_mul_of_mem_normalizer_lt_dist hQ_norm hQwt
  have hQψ : Q.toLinearMap ψ_plus = phaseFactor γ • ψ_plus := by
    rw [hQ_stab, ← mul_toLinearMap_apply, hψ_codes s₀ hs₀, phasePow_toLinearMap,
      LinearMap.smul_apply, LinearMap.id_apply]
  have hbad : (0 : ℂ) = c⁻¹ * c' * phaseFactor γ := by
    rw [← horth, show ψ_minus = (c⁻¹ * c' * phaseFactor γ) • ψ_plus by
      rw [← one_smul ℂ ψ_minus, ← inv_mul_cancel₀ hc0, mul_smul, hQ_eq, hQψ, smul_smul, smul_smul,
        mul_assoc], inner_smul_right, hnorm_plus, mul_one]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hc0) hc'0) (phaseFactor_ne_zero γ) hbad.symm

private def fiveBranchControlFlow {n mZ mX : ℕ}
    (RZ : ℕ → QS n → (Fin mZ → Bool) → QS n → Prop)
    (RX : ℕ → QS n → (Fin mX → Bool) → QS n → Prop)
    (genZ : Fin mZ → PauliOp n) (genX : Fin mX → PauliOp n)
    (faults : ℕ) (ψ_in φ_out : QS n) : Prop :=
  let zZ : Fin mZ → Bool := fun _ ↦ false; let zX : Fin mX → Bool := fun _ ↦ false
  (∃ fZ1 fZ2 fX1 mZ1 mZ2 mX1 φ1 φ2 φ3, fZ1 + fZ2 + fX1 = faults ∧ mZ1 ≠ zZ ∧ mX1 = zX ∧
    RZ fZ1 ψ_in mZ1 φ1 ∧ RZ fZ2 φ1 mZ2 φ2 ∧
    RX fX1 ((lookupDecodeX genZ mZ2)⁻¹.toLinearMap φ2) mX1 φ3 ∧ φ_out = φ3) ∨
  (∃ fZ1 fZ2 fX1 fX2 mZ1 mZ2 mX1 mX2 φ1 φ2 φ3 φ4, fZ1 + fZ2 + fX1 + fX2 = faults ∧
    mZ1 ≠ zZ ∧ mX1 ≠ zX ∧ RZ fZ1 ψ_in mZ1 φ1 ∧ RZ fZ2 φ1 mZ2 φ2 ∧
    RX fX1 ((lookupDecodeX genZ mZ2)⁻¹.toLinearMap φ2) mX1 φ3 ∧ RX fX2 φ3 mX2 φ4 ∧
    φ_out = (lookupDecodeZ genX mX2)⁻¹.toLinearMap φ4) ∨
  (∃ fZ1 fX1 mZ1 mX1 φ1 φ2, fZ1 + fX1 = faults ∧ mZ1 = zZ ∧ mX1 = zX ∧
    RZ fZ1 ψ_in mZ1 φ1 ∧ RX fX1 φ1 mX1 φ2 ∧ φ_out = φ2) ∨
  (∃ fZ1 fX1 fZ2 fX2 mZ1 mX1 mZ2 mX2 φ1 φ2 φ3 φ4, fZ1 + fX1 + fZ2 + fX2 = faults ∧
    mZ1 = zZ ∧ mX1 ≠ zX ∧ mZ2 ≠ zZ ∧ RZ fZ1 ψ_in mZ1 φ1 ∧ RX fX1 φ1 mX1 φ2 ∧
    RZ fZ2 φ2 mZ2 φ3 ∧ RX fX2 ((lookupDecodeX genZ mZ2)⁻¹.toLinearMap φ3) mX2 φ4 ∧
    φ_out = (lookupDecodeZ genX mX2)⁻¹.toLinearMap φ4) ∨
  (∃ fZ1 fX1 fZ2 fX2 mZ1 mX1 mZ2 mX2 φ1 φ2 φ3 φ4, fZ1 + fX1 + fZ2 + fX2 = faults ∧
    mZ1 = zZ ∧ mX1 ≠ zX ∧ mZ2 = zZ ∧ RZ fZ1 ψ_in mZ1 φ1 ∧ RX fX1 φ1 mX1 φ2 ∧
    RZ fZ2 φ2 mZ2 φ3 ∧ RX fX2 φ3 mX2 φ4 ∧ φ_out = (lookupDecodeZ genX mX2)⁻¹.toLinearMap φ4)

/-- Repaired distance-3 CSS control flow matching the proof of Theorem `\label{thm:weak_FTEC}`
(`arXiv:2507.10395v2`, lines 3197–3201): identical to `algControlFlowOutcome` on the first four
branches, and in the fifth branch (`mZ1 = 0`, `mX1 ≠ 0`, `mZ2 = 0`) performs a second
$X$-stabilizer round `mX2` before applying `(lookupDecodeZ genX mX2)⁻¹`. -/
def repairedControlFlowOutcome {n mZ mX : ℕ} (genZ : Fin mZ → PauliOp n)
    (genX : Fin mX → PauliOp n) (faults : ℕ) (ψ_in φ_out : QS n) : Prop :=
  fiveBranchControlFlow (SingleFaultRound genZ) (SingleFaultRound genX) genZ genX faults ψ_in φ_out

private lemma genSyndrome_mul {n m : ℕ} (gen : Fin m → PauliOp n) (A B : PauliOp n) (i : Fin m) :
    genSyndrome gen (A * B) i = xor (genSyndrome gen A i) (genSyndrome gen B i) := by
  have hiff : Commute (A * B) (gen i) ↔ (Commute A (gen i) ↔ Commute B (gen i)) := by
    rw [PauliOp.commute_iff, PauliOp.commute_iff, PauliOp.commute_iff]
    let g : Bool → ZMod 2 := fun b ↦ if b then 1 else 0
    let f : PauliOp n → ZMod 2 := fun P ↦ ∑ j : Fin n,
      (g (P.xVec j) * g ((gen i).zVec j) + g (P.zVec j) * g ((gen i).xVec j))
    have hsplit : f (A * B) = f A + f B := by
      dsimp [f]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases A.xVec j <;> cases A.zVec j <;> cases B.xVec j <;> cases B.zVec j <;>
        cases (gen i).xVec j <;> cases (gen i).zVec j <;> decide
    change f (A * B) = 0 ↔ (f A = 0 ↔ f B = 0); rw [hsplit]
    rcases zmod2_cases (f A) with ha | ha <;> rcases zmod2_cases (f B) with hb | hb <;>
      (rw [ha, hb]; decide)
  rw [genSyndrome_def, genSyndrome_def, genSyndrome_def]
  cases hA : decide (A * gen i ≠ gen i * A) <;> cases hB : decide (B * gen i ≠ gen i * B) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, not_not] at hA hB
  · exact decide_eq_false (not_not.mpr (hiff.mpr ⟨fun _ ↦ hB, fun _ ↦ hA⟩).eq)
  · exact decide_eq_true fun heq ↦ hB ((hiff.mp heq).mp hA)
  · exact decide_eq_true fun heq ↦ hA ((hiff.mp heq).mpr hB)
  · exact decide_eq_false (not_not.mpr (hiff.mpr ⟨fun h ↦ absurd h hA, fun h ↦ absurd h hB⟩).eq)

private lemma genSyndrome_inv {n m : ℕ} (gen : Fin m → PauliOp n) (A : PauliOp n) :
    genSyndrome gen A⁻¹ = genSyndrome gen A := by
  ext i; rw [genSyndrome_def, genSyndrome_def, decide_eq_decide]; refine not_congr ?_
  change Commute A⁻¹ (gen i) ↔ Commute A (gen i)
  rw [PauliOp.commute_iff, PauliOp.commute_iff]; simp_rw [inv_xVec, inv_zVec]; exact Iff.rfl

private lemma genSyndrome_pureX_pureX {n mX : ℕ} {genX : Fin mX → PauliOp n}
    (hX : ∀ i j, (genX i).zVec j = false) {P : PauliOp n} (hP : ∀ j, P.zVec j = false) :
    genSyndrome genX P = fun _ ↦ false := by
  ext i; rw [genSyndrome_def, decide_eq_false_iff_not, not_not]
  exact ((PauliOp.commute_iff _ _).mpr (Finset.sum_eq_zero fun j _ ↦ by simp [hP j, hX i j])).eq

private lemma eq_phasePow_mul_stab_of_genSyndrome_zero {n mZ mX : ℕ} {C : CSSCode n}
    {genZ : Fin mZ → PauliOp n} {genX : Fin mX → PauliOp n}
    (hgen : Subgroup.closure (Set.range (Sum.elim genZ genX)) = C.toStabilizerCode.subgroup)
    (hd : 3 ≤ C.toStabilizerCode.stabilizerDistance) {G : PauliOp n} (hGw : G.weight ≤ 2)
    (hGZ : genSyndrome genZ G = fun _ ↦ false) (hGX : genSyndrome genX G = fun _ ↦ false) :
    ∃ α : ZMod 4, ∃ s ∈ C.toStabilizerCode.subgroup, G = phasePow α * s := by
  refine PauliOp.eq_phasePow_mul_of_mem_normalizer_lt_dist ?_ (by omega)
  rw [StabilizerCode.mem_normalizer_iff_commute]; intro s hs; rw [← hgen] at hs
  induction hs using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i | i, rfl⟩
    · have h := congrFun hGZ i; rwa [genSyndrome_def, decide_eq_false_iff_not, not_not] at h
    · have h := congrFun hGX i; rwa [genSyndrome_def, decide_eq_false_iff_not, not_not] at h
  | one => exact Commute.one_right G
  | mul _ _ _ _ ihx ihy => exact ihx.mul_right ihy
  | inv _ _ ihx => exact ihx.inv_right

private lemma eq_phasePow_of_weight_zero {n : ℕ} {E : PauliOp n} (hw : E.weight = 0) :
    E = phasePow E.phase := by
  rw [PauliOp.weight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hw
  ext j <;> [rfl; exact Bool.eq_false_iff.mpr fun h ↦ hw (Finset.mem_univ j) (by simp [h]);
    exact Bool.eq_false_iff.mpr fun h ↦ hw (Finset.mem_univ j) (by simp [h])]

private lemma weight_mul_phasePow {n : ℕ} (F : PauliOp n) (α : ZMod 4) :
    (F * phasePow α).weight = F.weight := by
  rw [show F * phasePow α = phasePow α * F by ext <;> simp [add_comm], PauliOp.weight_phasePow_mul]

private lemma lookupDecodeX_corrects_pauliXPart {n mZ mX : ℕ} {C : CSSCode n}
    {genZ : Fin mZ → PauliOp n} {genX : Fin mX → PauliOp n}
    (hZ : ∀ i j, (genZ i).xVec j = false) (hX : ∀ i j, (genX i).zVec j = false)
    (hgen : Subgroup.closure (Set.range (Sum.elim genZ genX)) = C.toStabilizerCode.subgroup)
    (hd : 3 ≤ C.toStabilizerCode.stabilizerDistance)
    {E : PauliOp n} (hEx : (pauliXPart E).weight ≤ 1)
    {ψ : QS n} (hψ : ψ ∈ C.toStabilizerCode.codespace) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (lookupDecodeX genZ (genSyndrome genZ E))⁻¹.toLinearMap (E.toLinearMap ψ) =
        c • (pauliZPart E).toLinearMap ψ := by
  set RX := lookupDecodeX genZ (genSyndrome genZ E); have hspec := lookupDecodeX_spec genZ hZ E
  have hRx_wt : RX.weight ≤ 1 := hspec.2.2.trans hEx
  have hGZ : genSyndrome genZ (RX⁻¹ * pauliXPart E) = fun _ ↦ false := by
    ext i; rw [genSyndrome_mul, genSyndrome_inv, hspec.2.1, genSyndrome_pauliXPart hZ E]; simp
  have hGX : genSyndrome genX (RX⁻¹ * pauliXPart E) = fun _ ↦ false := by
    ext i; rw [genSyndrome_mul, genSyndrome_inv, genSyndrome_pureX_pureX hX hspec.1,
      genSyndrome_pureX_pureX hX (fun _ ↦ rfl)]; rfl
  have hwt : (RX⁻¹ * pauliXPart E).weight ≤ 2 := by
    have h1 := PauliOp.weight_mul_le RX⁻¹ (pauliXPart E); rw [PauliOp.weight_inv] at h1; omega
  obtain ⟨α, s, hs, heq⟩ := eq_phasePow_mul_stab_of_genSyndrome_zero hgen hd hwt hGZ hGX
  have hcommp : RX⁻¹ * phasePow E.phase = phasePow E.phase * RX⁻¹ := by ext <;> simp [add_comm]
  have hdecomp : RX⁻¹ * E = phasePow (E.phase + α) * (s * pauliZPart E) := by
    conv_lhs => rw [← pauliXPart_mul_pauliZPart E]
    rw [← mul_assoc, hcommp, mul_assoc, ← mul_assoc RX⁻¹, heq]; ext <;> simp [add_assoc]
  rw [mul_toLinearMap_apply, hdecomp, ← mul_toLinearMap_apply, phasePow_toLinearMap,
    LinearMap.smul_apply, LinearMap.id_apply, ← mul_toLinearMap_apply,
    pauli_eigen_of_mem_subgroup hψ hs (pauliZPart E), smul_smul]
  exact ⟨_, by rw [norm_mul, norm_phaseFactor, one_mul]; split_ifs <;> norm_num, rfl⟩

private lemma lookupDecodeZ_corrects_pauliZ {n mZ mX : ℕ} {C : CSSCode n}
    {genZ : Fin mZ → PauliOp n} {genX : Fin mX → PauliOp n}
    (hZ : ∀ i j, (genZ i).xVec j = false) (hX : ∀ i j, (genX i).zVec j = false)
    (hgen : Subgroup.closure (Set.range (Sum.elim genZ genX)) = C.toStabilizerCode.subgroup)
    (hd : 3 ≤ C.toStabilizerCode.stabilizerDistance)
    {Z_err : PauliOp n} (hZx : ∀ j, Z_err.xVec j = false) (hZw : Z_err.weight ≤ 1)
    {ψ : QS n} (hψ : ψ ∈ C.toStabilizerCode.codespace) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (lookupDecodeZ genX (genSyndrome genX Z_err))⁻¹.toLinearMap (Z_err.toLinearMap ψ) =
        c • ψ := by
  set RZ := lookupDecodeZ genX (genSyndrome genX Z_err)
  have hspec := lookupDecodeZ_spec genX hX Z_err
  have hRz_wt : RZ.weight ≤ 1 := hspec.2.2.trans ((pauliZPart_weight_le Z_err).trans hZw)
  have hGZ : genSyndrome genZ (RZ⁻¹ * Z_err) = fun _ ↦ false := by
    ext i; rw [genSyndrome_mul, genSyndrome_inv, genSyndrome_pureZ_pureZ hZ hspec.1,
      genSyndrome_pureZ_pureZ hZ hZx]; rfl
  have hGX : genSyndrome genX (RZ⁻¹ * Z_err) = fun _ ↦ false := by
    ext i; rw [genSyndrome_mul, genSyndrome_inv, hspec.2.1]; simp
  have hwt : (RZ⁻¹ * Z_err).weight ≤ 2 := by
    have h1 := PauliOp.weight_mul_le RZ⁻¹ Z_err; rw [PauliOp.weight_inv] at h1; omega
  obtain ⟨α, s, hs, heq⟩ := eq_phasePow_mul_stab_of_genSyndrome_zero hgen hd hwt hGZ hGX
  exact ⟨phaseFactor α, norm_phaseFactor α, by rw [mul_toLinearMap_apply, heq,
    ← mul_toLinearMap_apply, hψ s hs, phasePow_toLinearMap, LinearMap.smul_apply,
    LinearMap.id_apply]⟩

private lemma singleFaultRound_pauli_state {n m : ℕ} {S : StabilizerCode n}
    {gen : Fin m → PauliOp n} (hsub : ∀ i, gen i ∈ S.subgroup)
    {ψ : QS n} (hψ : ψ ∈ S.codespace) (E : PauliOp n) {c : ℂ}
    {faults : ℕ} {syn : Fin m → Bool} {φ' : QS n}
    (hr : SingleFaultRound gen faults (c • E.toLinearMap ψ) syn φ') :
    (faults = 0 ∧ syn = genSyndrome gen E ∧ φ' = c • E.toLinearMap ψ) ∨
      (faults = 1 ∧ ∃ F : PauliOp n, F.weight ≤ 1 ∧ φ' = c • (F * E).toLinearMap ψ) := by
  have heig : ∀ i, (gen i).toLinearMap (c • E.toLinearMap ψ) =
      (if genSyndrome gen E i then (-1 : ℂ) else 1) • (c • E.toLinearMap ψ) := fun i ↦ by
    rw [map_smul, pauli_eigen_gen hsub hψ E i, smul_comm]
  rcases singleFaultRound_eigenstate heig hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, F, hFw, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, F, hFw, by rw [map_smul, mul_toLinearMap_apply]⟩

private lemma gen_mem_subgroup_Z {n mZ mX : ℕ} {S : StabilizerCode n}
    {genZ : Fin mZ → PauliOp n} {genX : Fin mX → PauliOp n}
    (hgen : Subgroup.closure (Set.range (Sum.elim genZ genX)) = S.subgroup) (i : Fin mZ) :
    genZ i ∈ S.subgroup := hgen ▸ Subgroup.subset_closure ⟨Sum.inl i, rfl⟩

private lemma gen_mem_subgroup_X {n mZ mX : ℕ} {S : StabilizerCode n}
    {genZ : Fin mZ → PauliOp n} {genX : Fin mX → PauliOp n}
    (hgen : Subgroup.closure (Set.range (Sum.elim genZ genX)) = S.subgroup) (i : Fin mX) :
    genX i ∈ S.subgroup := hgen ▸ Subgroup.subset_closure ⟨Sum.inr i, rfl⟩

private def PureState {n : ℕ} (ψ : QS n) (E : PauliOp n) (φ : QS n) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • E.toLinearMap ψ

private lemma genericControlFlow_reduces {n mZ mX : ℕ} {C : CSSCode n}
    (hd : 3 ≤ C.toStabilizerCode.stabilizerDistance)
    {genZ : Fin mZ → PauliOp n} {genX : Fin mX → PauliOp n}
    (hZ : ∀ i j, (genZ i).xVec j = false) (hX : ∀ i j, (genX i).zVec j = false)
    (hgen : Subgroup.closure (Set.range (Sum.elim genZ genX)) = C.toStabilizerCode.subgroup)
    {RZ : ℕ → QS n → (Fin mZ → Bool) → QS n → Prop}
    {RX : ℕ → QS n → (Fin mX → Bool) → QS n → Prop}
    {ψ : QS n} (hψ : ψ ∈ C.toStabilizerCode.codespace) (State : PauliOp n → QS n → Prop)
    (h_pure : ∀ {E φ}, PureState ψ E φ → State E φ)
    (h_rz0_wt0 : ∀ {E φ mZ φ'}, E.weight = 0 → PureState ψ E φ → RZ 0 φ mZ φ' →
      mZ = (fun _ ↦ false) ∧ PureState ψ E φ')
    (h_rz1 : ∀ {E φ mZ φ'}, E.weight = 0 → PureState ψ E φ → RZ 1 φ mZ φ' →
      ∃ F : PauliOp n, F.weight ≤ 1 ∧ PureState ψ F φ')
    (h_rz0 : ∀ {E φ mZ φ'}, E.weight ≤ 1 → State E φ → RZ 0 φ mZ φ' →
      mZ = genSyndrome genZ E ∧ State E φ')
    (h_decX : ∀ {E φ mZ}, E.weight ≤ 1 → State E φ → mZ = genSyndrome genZ E →
      ∃ Z_res : PauliOp n, (∀ j, Z_res.xVec j = false) ∧ Z_res.weight ≤ 1 ∧
        State Z_res ((lookupDecodeX genZ mZ)⁻¹.toLinearMap φ))
    (h_rx0_wt0 : ∀ {E φ mX φ'}, E.weight = 0 → PureState ψ E φ → RX 0 φ mX φ' →
      mX = (fun _ ↦ false) ∧ PureState ψ E φ')
    (h_rx1 : ∀ {E φ mX φ'}, E.weight = 0 → PureState ψ E φ → RX 1 φ mX φ' →
      ∃ F : PauliOp n, F.weight ≤ 1 ∧ PureState ψ F φ')
    (h_rx0 : ∀ {E φ mX φ'}, E.weight ≤ 1 → State E φ → RX 0 φ mX φ' →
      ∃ F' : PauliOp n, F'.weight ≤ 1 ∧ (∀ j, E.xVec j = false → F'.xVec j = false) ∧
        genSyndrome genZ F' = genSyndrome genZ E ∧ mX = genSyndrome genX F' ∧ PureState ψ F' φ')
    {e₁ e₂ : ℕ} (hle : e₁ + e₂ ≤ 1) {E₁ : PauliOp n} (hE₁ : E₁.weight ≤ e₁) {φ_out : QS n}
    (hcf : fiveBranchControlFlow RZ RX genZ genX e₂ (E₁.toLinearMap ψ) φ_out) :
    ∃ E' : PauliOp n, E'.weight ≤ e₂ ∧ PureState ψ E' φ_out := by
  have h_stab : ∀ {F φ}, F.weight ≤ 1 → genSyndrome genZ F = (fun _ ↦ false) →
      genSyndrome genX F = (fun _ ↦ false) → PureState ψ F φ → PureState ψ 1 φ := by
    rintro F φ hFw hFZ hFX ⟨c, hc, rfl⟩
    obtain ⟨α, s, hs, hEq⟩ := eq_phasePow_mul_stab_of_genSyndrome_zero hgen hd (by omega) hFZ hFX
    exact ⟨c * phaseFactor α, by rw [norm_mul, hc, norm_phaseFactor, mul_one], by
      rw [hEq, ← mul_toLinearMap_apply, hψ s hs, phasePow_toLinearMap, LinearMap.smul_apply,
        LinearMap.id_apply, smul_smul, map_one, Module.End.one_eq_id, LinearMap.id_apply]⟩
  have h_decZ : ∀ {Z_err φ mX}, (∀ j, Z_err.xVec j = false) → Z_err.weight ≤ 1 →
      PureState ψ Z_err φ → mX = genSyndrome genX Z_err →
      PureState ψ 1 ((lookupDecodeZ genX mX)⁻¹.toLinearMap φ) := by
    rintro Z_err φ mX hZx hZw ⟨c, hc, rfl⟩ hmX
    obtain ⟨c1, hc1, hdec⟩ := lookupDecodeZ_corrects_pauliZ hZ hX hgen hd hZx hZw hψ
    exact ⟨c * c1, by rw [norm_mul, hc, hc1, mul_one], by
      rw [hmX, map_smul, hdec, smul_smul, map_one, Module.End.one_eq_id, LinearMap.id_apply]⟩
  have hE1_pure : PureState ψ E₁ (E₁.toLinearMap ψ) := ⟨1, norm_one, (one_smul ℂ _).symm⟩
  have hnz_branch : ∀ {fZ1 mZ1 φ1}, fZ1 ≤ e₂ → mZ1 ≠ (fun _ ↦ false) →
      RZ fZ1 (E₁.toLinearMap ψ) mZ1 φ1 →
      ∃ E : PauliOp n, E.weight ≤ 1 ∧ State E φ1 ∧ fZ1 = e₂ := by
    intro fZ1 mZ1 φ1 hle1 hmZ1 hr1; rcases (by omega : fZ1 = 0 ∨ fZ1 = 1) with rfl | rfl
    · have : E₁.weight ≠ 0 := fun h0 ↦ hmZ1 (h_rz0_wt0 h0 hE1_pure hr1).1
      exact ⟨E₁, by omega, (h_rz0 (by omega) (h_pure hE1_pure) hr1).2, by omega⟩
    · obtain ⟨F, hFw, hPF⟩ := h_rz1 (by omega) hE1_pure hr1; exact ⟨F, hFw, h_pure hPF, by omega⟩
  have helse_step : ∀ {fZ1 fX1 mZ1 mX1 φ1 φ2}, fZ1 + fX1 ≤ e₂ → mZ1 = (fun _ ↦ false) →
      mX1 ≠ (fun _ ↦ false) → RZ fZ1 (E₁.toLinearMap ψ) mZ1 φ1 → RX fX1 φ1 mX1 φ2 →
      ∃ F : PauliOp n, F.weight ≤ 1 ∧ PureState ψ F φ2 ∧
        ((fZ1 = 0 ∧ fX1 = 0 ∧ e₁ = 1 ∧ e₂ = 0 ∧ genSyndrome genZ F = mZ1) ∨
          (fZ1 + fX1 = 1 ∧ e₂ = 1)) := by
    intro fZ1 fX1 mZ1 mX1 φ1 φ2 hsum hmZ1 hmX1 hr1 hr2
    rcases (by omega : (fZ1 = 0 ∧ fX1 = 0) ∨ (fZ1 = 0 ∧ fX1 = 1) ∨ (fZ1 = 1 ∧ fX1 = 0)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : E₁.weight ≠ 0 := fun h0 ↦ hmX1 (h_rx0_wt0 h0 (h_rz0_wt0 h0 hE1_pure hr1).2 hr2).1
      obtain ⟨hm1, hS1⟩ := h_rz0 (by omega) (h_pure hE1_pure) hr1
      obtain ⟨F, hFw, _, hFZ, _, hPF⟩ := h_rx0 (by omega) hS1 hr2
      exact ⟨F, hFw, hPF, Or.inl ⟨rfl, rfl, by omega, by omega, hFZ.trans hm1.symm⟩⟩
    · obtain ⟨F, hFw, hPF⟩ := h_rx1 (by omega) (h_rz0_wt0 (by omega) hE1_pure hr1).2 hr2
      exact ⟨F, hFw, hPF, Or.inr ⟨rfl, by omega⟩⟩
    · obtain ⟨F, hFw, hPF⟩ := h_rz1 (by omega) hE1_pure hr1
      obtain ⟨F', hF'w, _, _, _, hPF'⟩ := h_rx0 hFw (h_pure hPF) hr2
      exact ⟨F', hF'w, hPF', Or.inr ⟨rfl, by omega⟩⟩
  rcases hcf with
    ⟨fZ1, fZ2, fX1, mZ1, mZ2, mX1, φ1, φ2, φ3, hsum, hmZ1, hmX1, hr1, hr2, hr3, rfl⟩ |
    ⟨fZ1, fZ2, fX1, fX2, mZ1, mZ2, mX1, mX2, φ1, φ2, φ3, φ4, hsum, hmZ1, hmX1,
      hr1, hr2, hr3, hr4, rfl⟩ |
    ⟨fZ1, fX1, mZ1, mX1, φ1, φ2, hsum, hmZ1, hmX1, hr1, hr2, rfl⟩ |
    ⟨fZ1, fX1, fZ2, fX2, mZ1, mX1, mZ2, mX2, φ1, φ2, φ3, φ4, hsum, hmZ1, hmX1, hmZ2,
      hr1, hr2, hr3, hr4, rfl⟩ |
    ⟨fZ1, fX1, fZ2, fX2, mZ1, mX1, mZ2, mX2, φ1, φ2, φ3, φ4, hsum, hmZ1, hmX1, hmZ2,
      hr1, hr2, hr3, hr4, rfl⟩
  · obtain ⟨E, hEw, hS1, hfZ1⟩ := hnz_branch (by omega) hmZ1 hr1
    rcases (by omega : fZ2 = 0 ∧ fX1 = 0) with ⟨rfl, rfl⟩
    obtain ⟨hmZ2, hS2⟩ := h_rz0 hEw hS1 hr2; obtain ⟨Z_res, hZx, hZw, hS_dec⟩ := h_decX hEw hS2 hmZ2
    obtain ⟨F', hF'w, hF'x, _, hmX1_eq, hP3⟩ := h_rx0 hZw hS_dec hr3
    exact ⟨1, by simp, h_stab hF'w (genSyndrome_pureZ_pureZ hZ (fun j ↦ hF'x j (hZx j)))
      (hmX1_eq.symm.trans hmX1) hP3⟩
  · obtain ⟨E, hEw, hS1, hfZ1⟩ := hnz_branch (by omega) hmZ1 hr1
    rcases (by omega : fZ2 = 0 ∧ fX1 = 0 ∧ fX2 = 0) with ⟨rfl, rfl, rfl⟩
    obtain ⟨hmZ2, hS2⟩ := h_rz0 hEw hS1 hr2; obtain ⟨Z_res, hZx, hZw, hS_dec⟩ := h_decX hEw hS2 hmZ2
    obtain ⟨F', hF'w, hF'x, _, _, hP3⟩ := h_rx0 hZw hS_dec hr3
    obtain ⟨F'', hF''w, hF''x, _, hmX2_eq, hP4⟩ := h_rx0 hF'w (h_pure hP3) hr4
    exact ⟨1, by simp, h_decZ (fun j ↦ hF''x j (hF'x j (hZx j))) hF''w hP4 hmX2_eq⟩
  · rcases (by omega : (fZ1 = 0 ∧ fX1 = 0) ∨ (fZ1 = 0 ∧ fX1 = 1) ∨ (fZ1 = 1 ∧ fX1 = 0)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hm1, hS1⟩ := h_rz0 (by omega) (h_pure hE1_pure) hr1
      obtain ⟨F', hF'w, _, hFZ, hm2, hP2⟩ := h_rx0 (by omega) hS1 hr2
      exact ⟨1, by simp, h_stab hF'w (hFZ.trans (hm1.symm.trans hmZ1)) (hm2.symm.trans hmX1) hP2⟩
    · obtain ⟨F, hFw, hPF⟩ := h_rx1 (by omega) (h_rz0_wt0 (by omega) hE1_pure hr1).2 hr2
      exact ⟨F, by omega, hPF⟩
    · obtain ⟨F, hFw, hPF⟩ := h_rz1 (by omega) hE1_pure hr1
      obtain ⟨F', hF'w, _, _, _, hP2⟩ := h_rx0 hFw (h_pure hPF) hr2; exact ⟨F', by omega, hP2⟩
  · obtain ⟨F, hFw, hP2, hcases⟩ := helse_step (by omega) hmZ1 hmX1 hr1 hr2
    rcases (by rcases hcases with ⟨rfl, rfl, _⟩ | ⟨_, _⟩ <;> omega : fZ2 = 0 ∧ fX2 = 0) with
      ⟨rfl, rfl⟩
    obtain ⟨hmZ2_eq, hS3⟩ := h_rz0 hFw (h_pure hP2) hr3
    rcases hcases with ⟨_, _, _, _, hFZ⟩ | ⟨_, _⟩
    · exact absurd (hmZ2_eq.trans (hFZ.trans hmZ1)) hmZ2
    · obtain ⟨Z_res, hZx, hZw, hS_dec⟩ := h_decX hFw hS3 hmZ2_eq
      obtain ⟨F'', hF''w, hF''x, _, hmX2_eq, hP4⟩ := h_rx0 hZw hS_dec hr4
      exact ⟨1, by simp, h_decZ (fun j ↦ hF''x j (hZx j)) hF''w hP4 hmX2_eq⟩
  · obtain ⟨F, hFw, hP2, hcases⟩ := helse_step (by omega) hmZ1 hmX1 hr1 hr2
    rcases (by rcases hcases with ⟨rfl, rfl, _⟩ | ⟨_, _⟩ <;> omega : fZ2 = 0 ∧ fX2 = 0) with
      ⟨rfl, rfl⟩
    obtain ⟨hmZ2_eq, hS3⟩ := h_rz0 hFw (h_pure hP2) hr3
    obtain ⟨Z_res, hZx, hZw, hS_dec⟩ := h_decX hFw hS3 hmZ2_eq
    rw [hmZ2, lookupDecodeX_zero, inv_one, map_one, Module.End.one_eq_id,
      LinearMap.id_apply] at hS_dec
    obtain ⟨F'', hF''w, hF''x, _, hmX2_eq, hP4⟩ := h_rx0 hZw hS_dec hr4
    exact ⟨1, by simp, h_decZ (fun j ↦ hF''x j (hZx j)) hF''w hP4 hmX2_eq⟩

theorem repairedControlFlow_satisfies_weakFTEC {n mZ mX : ℕ} {C : CSSCode n}
    (hd : 3 ≤ C.toStabilizerCode.stabilizerDistance)
    {genZ : Fin mZ → PauliOp n} {genX : Fin mX → PauliOp n}
    (hZ : ∀ i j, (genZ i).xVec j = false) (hX : ∀ i j, (genX i).zVec j = false)
    (hgen : Subgroup.closure (Set.range (Sum.elim genZ genX)) = C.toStabilizerCode.subgroup) :
    IsWeakFTEC C.toStabilizerCode 1 (repairedControlFlowOutcome genZ genX) := by
  have hred : ∀ {e₁ e₂ : ℕ}, e₁ + e₂ ≤ 1 → ∀ {ψ : QS n}, ψ ∈ C.toStabilizerCode.codespace →
      ∀ {E₁ : PauliOp n}, E₁.weight ≤ e₁ → ∀ {φ_out : QS n},
      repairedControlFlowOutcome genZ genX e₂ (E₁.toLinearMap ψ) φ_out →
      ∃ E' : PauliOp n, E'.weight ≤ e₂ ∧ PureState ψ E' φ_out := by
    intro e₁ e₂ hle ψ hψ E₁ hE₁ φ_out hrep
    have h0_wt : ∀ {m} {gen : Fin m → PauliOp n}, (∀ i, gen i ∈ C.toStabilizerCode.subgroup) →
        ∀ {E φ syn φ'}, E.weight = 0 → PureState ψ E φ → SingleFaultRound gen 0 φ syn φ' →
          syn = (fun _ ↦ false) ∧ PureState ψ E φ' := by
      rintro m gen hsub E _ syn φ' h0 ⟨c, hc, rfl⟩ hr
      exact (singleFaultRound_pauli_state hsub hψ E hr).elim
        (fun ⟨_, hsyn, h⟩ ↦ ⟨hsyn.trans (by rw [eq_phasePow_of_weight_zero h0,
          ← mul_one (phasePow _), genSyndrome_phasePow_mul, genSyndrome_one]), c, hc, h⟩)
        (fun h ↦ by cases h.1)
    have h1_wt : ∀ {m} {gen : Fin m → PauliOp n}, (∀ i, gen i ∈ C.toStabilizerCode.subgroup) →
        ∀ {E φ syn φ'}, E.weight = 0 → PureState ψ E φ → SingleFaultRound gen 1 φ syn φ' →
          ∃ F : PauliOp n, F.weight ≤ 1 ∧ PureState ψ F φ' := by
      rintro m gen hsub E _ syn φ' h0 ⟨c, hc, rfl⟩ hr
      exact (singleFaultRound_pauli_state hsub hψ E hr).elim (fun h ↦ by cases h.1)
        fun ⟨_, F, hFw, h⟩ ↦
          ⟨F * E, eq_phasePow_of_weight_zero h0 ▸ weight_mul_phasePow F _ ▸ hFw, c, hc, h⟩
    have hsubZ := gen_mem_subgroup_Z hgen; have hsubX := gen_mem_subgroup_X hgen
    refine genericControlFlow_reduces hd hZ hX hgen hψ (PureState ψ) (fun h ↦ h)
      (h0_wt hsubZ) (h1_wt hsubZ)
      (fun {E φ mZ φ'} _ ⟨c, hc, hφ⟩ hr ↦ (singleFaultRound_pauli_state hsubZ hψ E (hφ ▸ hr)).elim
        (fun ⟨_, h1, h2⟩ ↦ ⟨h1, c, hc, h2⟩) (fun h ↦ by cases h.1))
      (fun {E φ mZ} hEw ⟨c, hc, hφ⟩ hmZ ↦ by
        obtain ⟨c1, hc1, hdec⟩ :=
          lookupDecodeX_corrects_pauliXPart hZ hX hgen hd ((pauliXPart_weight_le E).trans hEw) hψ
        exact ⟨pauliZPart E, fun _ ↦ rfl, (pauliZPart_weight_le E).trans hEw,
          c * c1, by rw [norm_mul, hc, hc1, mul_one], by rw [hφ, hmZ, map_smul, hdec, smul_smul]⟩)
      (h0_wt hsubX) (h1_wt hsubX)
      (fun {E φ mX φ'} hEw ⟨c, hc, hφ⟩ hr ↦ (singleFaultRound_pauli_state hsubX hψ E (hφ ▸ hr)).elim
        (fun ⟨_, h1, h2⟩ ↦ ⟨E, hEw, fun _ h ↦ h, rfl, h1, c, hc, h2⟩) (fun h ↦ by cases h.1))
      hle hE₁ hrep
  refine ⟨fun e₁ e₂ hle ψ hψ E₁ hE₁ φ hrep ↦ ?_, fun e₁ e₂ hle ψ hψ E₁ hE₁ φ hrep ↦ ?_⟩
  · obtain ⟨E', hE', c, hc, rfl⟩ := hred hle hψ hE₁ hrep; exact ⟨hψ, E', by omega, c, hc, rfl⟩
  · obtain ⟨E', hE', c, hc, rfl⟩ := hred hle hψ hE₁ hrep; exact ⟨ψ, hψ, E', hE', c, hc, rfl⟩

/-- Syndrome-measurement round preceded by collective coherent noise `ccErrorOp n θ` and
post-measurement state renormalization (`arXiv:2507.10395v2`, Proof of
Theorem `\label{thm:weak_FTEC}`). -/
@[expose] def CERound {n m : ℕ} (gen : Fin m → PauliOp n) (θ : ℝ) (faults : ℕ)
    (φ : QS n) (syn : Fin m → Bool) (φ' : QS n) : Prop :=
  ∃ v : QS n, SingleFaultRound gen faults (ccErrorOp n θ φ) syn v ∧
    φ' = ((‖ccErrorOp n θ φ‖ / ‖v‖ : ℝ) : ℂ) • v

/-- Repaired distance-3 CE CSS control flow with interleaved collective coherent noise
`ccErrorOp n θ` at each syndrome extraction round (`\label{thm:weak_FTEC}`, lines 3171–3208). -/
def repairedCEControlFlowOutcome {n mZ mX : ℕ} (genZ : Fin mZ → PauliOp n)
    (genX : Fin mX → PauliOp n) (θ : ℝ) (faults : ℕ) (ψ_in φ_out : QS n) : Prop :=
  fiveBranchControlFlow (CERound genZ θ) (CERound genX θ) genZ genX faults ψ_in φ_out

private lemma singleFaultRound_zero_input_false {n m : ℕ} {gen : Fin m → PauliOp n}
    {faults : ℕ} {syn : Fin m → Bool} {v : QS n} (hr : SingleFaultRound gen faults 0 syn v) :
    False := by
  rcases hr with ⟨_, rfl, hne⟩ | ⟨_, _, _, _, _, _, _, hbr, hne⟩
  · exact hne (map_zero _)
  · rcases hbr with rfl | rfl <;> exact hne (by simp only [map_zero])

private lemma norm_ccErrorOp {n : ℕ} (θ : ℝ) (φ : QS n) : ‖ccErrorOp n θ φ‖ = ‖φ‖ := by
  rw [ccErrorOp_eq_foldr_pauliZRot]
  have hfold : ∀ l : List (Fin n),
      ‖(l.foldr (fun j acc ↦ pauliZRot j θ ∘ₗ acc) LinearMap.id) φ‖ = ‖φ‖ := fun l ↦ by
    induction l with
    | nil => rfl
    | cons j t ih =>
      rw [List.foldr_cons, LinearMap.comp_apply, pauliZRot_def, norm_multiZRot]; exact ih
  exact hfold (List.finRange n)

private lemma ceRound_normalize {n : ℕ} {θ : ℝ} {ψ φ v w : QS n} {a : ℂ} (hψ : ψ ≠ 0)
    (hφ_norm : ‖φ‖ = ‖ψ‖) (hw_norm : ‖w‖ = ‖ψ‖) (hv_ne : v ≠ 0) (hv_eq : v = a • w) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ((‖ccErrorOp n θ φ‖ / ‖v‖ : ℝ) : ℂ) • v = c • w := by
  have ha0 : a ≠ 0 := fun h0 ↦ hv_ne (by rw [hv_eq, h0, zero_smul])
  refine ⟨((‖a‖⁻¹ : ℝ) : ℂ) * a, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)]
  · rw [hv_eq, smul_smul, norm_smul, hw_norm, norm_ccErrorOp, hφ_norm,
      div_mul_cancel_right₀ (norm_ne_zero_iff.mpr hψ)]

private lemma pauliZBool_singleMask {n : ℕ} (j₀ : Fin n) :
    pauliZBool (singleMask j₀) = pauliZ j₀ := by
  ext j <;> simp [pauliZBool_phase, pauliZBool_xVec, pauliZBool_zVec, singleMask_apply]

private lemma ccErrorOp_pureZ {n w : ℕ} {S : StabilizerCode n} (hCE : IsCECode w S) (θ : ℝ)
    {ψ : QS n} (hψ : ψ ∈ S.codespace) {Z : PauliOp n} (hZx : ∀ j, Z.xVec j = false) :
    ccErrorOp n θ (Z.toLinearMap ψ) =
      Complex.exp (-Complex.I * θ * ((n : ℤ) - 2 * (w : ℤ))) • Z.toLinearMap ψ := by
  refine ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ ?_
  rw [QuantumInformation.mem_fixedWeightSubspace_iff]; intro x hx; rw [PauliOp.toLinearMap_apply]
  have hxy : (fun j ↦ xor (x j) (Z.xVec j)) = x := by ext j; simp [hZx j]
  rw [hxy, (QuantumInformation.mem_fixedWeightSubspace_iff n w ψ).mp (hCE hψ) x hx, mul_zero]

private lemma ccErrorOp_singleSupport {n w : ℕ} {S : StabilizerCode n} (hCE : IsCECode w S) (θ : ℝ)
    {ψ : QS n} (hψ : ψ ∈ S.codespace) {E : PauliOp n} {j₀ : Fin n}
    (hsupp : ∀ j, j ≠ j₀ → E.xVec j = false ∧ E.zVec j = false) :
    ccErrorOp n θ (E.toLinearMap ψ) =
      Complex.exp (-Complex.I * θ * ((n : ℤ) - 2 * (w : ℤ))) •
        multiZRot (singleMask j₀) (if E.xVec j₀ then -2 * θ else 0) (E.toLinearMap ψ) := by
  by_cases hx : E.xVec j₀
  · rw [ite_eq_left hx]
    have hpx : pauliXPart E = pauliX j₀ := by
      ext j <;> [rfl; (by_cases hj : j = j₀ <;> simp [pauliXPart, hj, hx, fun h ↦ (hsupp j h).1]);
        simp [pauliXPart]]
    have hE : E = phasePow E.phase * (pauliX j₀ * pauliZPart E) := by
      rw [← hpx, pauliXPart_mul_pauliZPart]
    have hpf : ∀ (α : ZMod 4) (x : QS n), phaseFactor α • x = (phasePow α).toLinearMap x :=
      fun α x ↦ by rw [phasePow_toLinearMap, LinearMap.smul_apply, LinearMap.id_apply]
    conv_lhs => rw [hE, ← mul_toLinearMap_apply, ← mul_toLinearMap_apply, ← hpf, map_smul]
    have hcomp :=
      LinearMap.congr_fun (ccErrorOp_comp_pauliX_left j₀ θ) ((pauliZPart E).toLinearMap ψ)
    simp only [LinearMap.comp_apply] at hcomp
    rw [hcomp, ccErrorOp_pureZ hCE θ hψ (fun _ ↦ rfl), map_smul, map_smul, smul_comm,
      ← map_smul, hpf E.phase, mul_toLinearMap_apply, mul_toLinearMap_apply,
      mul_assoc (phasePow E.phase), ← hE]
  · have hx0 : ∀ j, E.xVec j = false := fun j ↦ by
      by_cases hj : j = j₀ <;> [exact hj ▸ Bool.eq_false_iff.mpr hx; exact (hsupp j hj).1]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), multiZRot_zero, LinearMap.id_apply]
    exact ccErrorOp_pureZ hCE θ hψ hx0

private lemma pureX_comp_multiZRot_single {n : ℕ} {P : PauliOp n} (hPz : ∀ j, P.zVec j = false)
    (j₀ : Fin n) (α : ℝ) : P.toLinearMap ∘ₗ multiZRot (singleMask j₀) α =
      multiZRot (singleMask j₀) (if P.xVec j₀ then -α else α) ∘ₗ P.toLinearMap := by
  have hcomm : P * pauliZ j₀ = (if P.xVec j₀ then negOne else 1) * (pauliZ j₀ * P) := by
    by_cases hx : P.xVec j₀
    · rw [ite_eq_left hx]
      refine (PauliOp.commute_or_anticommute P (pauliZ j₀)).resolve_left fun hc ↦ ?_
      have h0 := (PauliOp.commute_iff _ _).mp hc
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj, hPz j])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)] at h0
      simp [hx, hPz j₀] at h0
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), one_mul]
      exact ((PauliOp.commute_iff _ _).mpr (Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j = j₀ <;> simp [hj, Bool.eq_false_iff.mpr hx, hPz j])).eq
  apply LinearMap.ext; intro φ
  simp only [LinearMap.comp_apply, multiZRot_def, pauliZBool_singleMask, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, mul_toLinearMap_apply, hcomm]
  cases P.xVec j₀ <;> simp [Real.cos_neg, Real.sin_neg, negOne_def, phasePow_toLinearMap]

private lemma syndromeProjector_comm_multiZRot_pureZ {n m : ℕ} {genZ : Fin m → PauliOp n}
    (hZ : ∀ i j, (genZ i).xVec j = false) (syn : Fin m → Bool) (j₀ : Fin n) (α : ℝ) :
    syndromeProjector genZ syn ∘ₗ multiZRot (singleMask j₀) α =
      multiZRot (singleMask j₀) α ∘ₗ syndromeProjector genZ syn := by
  have hcomm_eig : ∀ (i : Fin m) (b : Bool), eigProj (genZ i) b ∘ₗ (pauliZ j₀).toLinearMap =
      (pauliZ j₀).toLinearMap ∘ₗ eigProj (genZ i) b := fun i b ↦ by
    have hcz : Commute (genZ i) (pauliZ j₀) :=
      (PauliOp.commute_iff _ _).mpr <| Finset.sum_eq_zero fun j _ ↦ by simp [hZ i j]
    apply LinearMap.ext; intro φ
    simp only [LinearMap.comp_apply, eigProj_apply, map_smul, map_add, mul_toLinearMap_apply,
      hcz.eq]
  have hcomm_proj : ∀ l : List (Fin m),
      l.foldr (fun i acc ↦ eigProj (genZ i) (syn i) ∘ₗ acc) LinearMap.id ∘ₗ
          (pauliZ j₀).toLinearMap =
        (pauliZ j₀).toLinearMap ∘ₗ
          l.foldr (fun i acc ↦ eigProj (genZ i) (syn i) ∘ₗ acc) LinearMap.id := fun l ↦ by
    induction l with
    | nil => rfl
    | cons i t ih =>
      simp only [List.foldr_cons, LinearMap.comp_assoc, ih]
      rw [← LinearMap.comp_assoc, hcomm_eig i (syn i), LinearMap.comp_assoc]
  rw [syndromeProjector_def]; apply LinearMap.ext; intro φ
  have hz := LinearMap.congr_fun (hcomm_proj (List.finRange m)) φ
  simp only [LinearMap.comp_apply, multiZRot_def, pauliZBool_singleMask, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at hz ⊢; rw [hz]

private def CEState {n : ℕ} (ψ : QS n) (E : PauliOp n) (φ : QS n) : Prop :=
  PureState ψ E φ ∨ ∃ (j₀ : Fin n) (α : ℝ) (c : ℂ), ‖c‖ = 1 ∧
    (∀ j ≠ j₀, E.xVec j = false ∧ E.zVec j = false) ∧
    φ = c • multiZRot (singleMask j₀) α (E.toLinearMap ψ)

private lemma ceRound_zero_pureZ {n m w : ℕ} {S : StabilizerCode n} (hCE : IsCECode w S)
    {gen : Fin m → PauliOp n} (hsub : ∀ i, gen i ∈ S.subgroup) (θ : ℝ)
    {ψ : QS n} (hψ_ne : ψ ≠ 0) (hψ : ψ ∈ S.codespace)
    {E : PauliOp n} (hZx : ∀ j, E.xVec j = false) {φ : QS n} (hP : PureState ψ E φ)
    {syn : Fin m → Bool} {φ' : QS n} (hr : CERound gen θ 0 φ syn φ') :
    syn = genSyndrome gen E ∧ PureState ψ E φ' := by
  rcases hP with ⟨c, hc, rfl⟩; rcases hr with ⟨v, hv, rfl⟩
  rw [map_smul, ccErrorOp_pureZ hCE θ hψ hZx, smul_smul] at hv
  rcases singleFaultRound_pauli_state hsub hψ E hv with ⟨_, hsyn, hv_eq⟩ | ⟨_, _⟩
  · exact ⟨hsyn, ceRound_normalize hψ_ne (by rw [norm_smul, hc, one_mul, E.norm_toLinearMap])
      (E.norm_toLinearMap ψ) (by rcases hv with ⟨_, _, hne⟩ | ⟨_, _⟩ <;> [exact hne; omega])
      hv_eq⟩
  · omega

private lemma ceRound_one_wt0 {n m w : ℕ} {S : StabilizerCode n} (hCE : IsCECode w S)
    {gen : Fin m → PauliOp n} (hsub : ∀ i, gen i ∈ S.subgroup) (θ : ℝ)
    {ψ : QS n} (hψ_ne : ψ ≠ 0) (hψ : ψ ∈ S.codespace)
    {E₁ : PauliOp n} (hEw : E₁.weight = 0) {φ : QS n} (hP : PureState ψ E₁ φ)
    {syn : Fin m → Bool} {φ' : QS n} (hr : CERound gen θ 1 φ syn φ') :
    ∃ F : PauliOp n, F.weight ≤ 1 ∧ PureState ψ F φ' := by
  have hZx : ∀ j, E₁.xVec j = false := fun j ↦ by rw [eq_phasePow_of_weight_zero hEw]; rfl
  rcases hP with ⟨c, hc, rfl⟩; rcases hr with ⟨v, hv, rfl⟩
  rw [map_smul, ccErrorOp_pureZ hCE θ hψ hZx, smul_smul] at hv
  rcases singleFaultRound_pauli_state hsub hψ E₁ hv with ⟨_, _⟩ | ⟨_, F, hFw, hv_eq⟩
  · omega
  · refine ⟨F * E₁, eq_phasePow_of_weight_zero hEw ▸ weight_mul_phasePow F _ ▸ hFw,
      ceRound_normalize hψ_ne (by rw [norm_smul, hc, one_mul, E₁.norm_toLinearMap])
      ((F * E₁).norm_toLinearMap ψ)
      (by rcases hv with ⟨_, _⟩ | ⟨_, _, _, _, _, _, _, _, hne⟩ <;> [omega; exact hne]) hv_eq⟩

private lemma syndromeProjector_pauli_apply {n m : ℕ} {S : StabilizerCode n}
    {gen : Fin m → PauliOp n} (hsub : ∀ i, gen i ∈ S.subgroup)
    {ψ : QS n} (hψ : ψ ∈ S.codespace) (syn : Fin m → Bool) (P : PauliOp n) :
    syndromeProjector gen syn (P.toLinearMap ψ) =
      if syn = genSyndrome gen P then P.toLinearMap ψ else 0 := by
  rw [syndromeProjector_def, foldr_eigProj_of_eigen (fun i ↦ pauli_eigen_gen hsub hψ P i)]
  split_ifs with h1 h2 h2 <;> first | rfl |
    exact absurd (funext fun i ↦ h1 i (List.mem_finRange i)) h2 |
    exact absurd (fun i _ ↦ congrFun h2 i) h1

private lemma ceState_expand {n : ℕ} {ψ : QS n} {E : PauliOp n} {φ : QS n}
    (hEw : E.weight ≤ 1) (hS : CEState ψ E φ) :
    ((∀ j, E.xVec j = false) ∧ PureState ψ E φ) ∨ ∃ (j₀ : Fin n) (α : ℝ) (c : ℂ), ‖c‖ = 1 ∧
      (∀ j ≠ j₀, E.xVec j = false ∧ E.zVec j = false) ∧
      φ = c • multiZRot (singleMask j₀) α (E.toLinearMap ψ) := by
  rcases hS with hP | hR
  · by_cases hx : ∃ j₀, E.xVec j₀ = true
    · rcases hx with ⟨j₀, hj₀⟩; rcases hP with ⟨c, hc, rfl⟩
      exact Or.inr ⟨j₀, 0, c, hc, support_singleton_of_weight_le_one hEw (Or.inl hj₀), by simp⟩
    · exact Or.inl ⟨fun j ↦ Bool.eq_false_iff.mpr fun hj ↦ hx ⟨j, hj⟩, hP⟩
  · exact Or.inr hR

private lemma ccErrorOp_ceRot {n w : ℕ} {S : StabilizerCode n} (hCE : IsCECode w S) (θ : ℝ)
    {ψ : QS n} (hψ : ψ ∈ S.codespace) {E : PauliOp n} {j₀ : Fin n} (α : ℝ) (c : ℂ)
    (hsupp : ∀ j, j ≠ j₀ → E.xVec j = false ∧ E.zVec j = false) :
    ccErrorOp n θ (c • multiZRot (singleMask j₀) α (E.toLinearMap ψ)) =
      (c * Complex.exp (-Complex.I * θ * ((n : ℤ) - 2 * (w : ℤ)))) •
        multiZRot (singleMask j₀) (α + if E.xVec j₀ then -2 * θ else 0) (E.toLinearMap ψ) := by
  rw [map_smul, ← LinearMap.comp_apply, ccErrorOp_comp_multiZRot, LinearMap.comp_apply,
    ccErrorOp_singleSupport hCE θ hψ hsupp, map_smul, smul_smul, ← LinearMap.comp_apply,
    ← multiZRot_add]

private lemma ceRound_genZ_zero {n mZ w : ℕ} {S : StabilizerCode n} (hCE : IsCECode w S)
    {genZ : Fin mZ → PauliOp n} (hZ : ∀ i j, (genZ i).xVec j = false)
    (hsubZ : ∀ i, genZ i ∈ S.subgroup) (θ : ℝ) {ψ : QS n} (hψ0 : ψ ≠ 0) (hψ : ψ ∈ S.codespace)
    {E : PauliOp n} (hEw : E.weight ≤ 1) {φ : QS n} (hS : CEState ψ E φ)
    {mZ : Fin mZ → Bool} {φ' : QS n} (hr : CERound genZ θ 0 φ mZ φ') :
    mZ = genSyndrome genZ E ∧ CEState ψ E φ' := by
  rcases ceState_expand hEw hS with ⟨hZx, hP⟩ | ⟨j₀, α, c, hc, hsupp, rfl⟩
  · obtain ⟨hsyn, hP'⟩ := ceRound_zero_pureZ hCE hsubZ θ hψ0 hψ hZx hP hr; exact ⟨hsyn, Or.inl hP'⟩
  · rcases hr with ⟨v, hv, rfl⟩; rcases singleFaultRound_of_zero hv with ⟨hv_eq, hv_ne⟩
    have hnorm_in : ‖c • multiZRot (singleMask j₀) α (E.toLinearMap ψ)‖ = ‖ψ‖ := by
      rw [norm_smul, hc, one_mul, norm_multiZRot, E.norm_toLinearMap]
    rw [ccErrorOp_ceRot hCE θ hψ α c hsupp, map_smul,
      ← LinearMap.comp_apply (f := syndromeProjector genZ mZ),
      syndromeProjector_comm_multiZRot_pureZ hZ mZ j₀ _, LinearMap.comp_apply,
      syndromeProjector_pauli_apply hsubZ hψ mZ E] at hv_eq
    by_cases hm : mZ = genSyndrome genZ E
    · rw [ite_eq_left hm] at hv_eq
      obtain ⟨c', hc', hφ'⟩ :=
        ceRound_normalize hψ0 hnorm_in (by rw [norm_multiZRot, E.norm_toLinearMap]) hv_ne hv_eq
      exact ⟨hm, Or.inr ⟨j₀, _, c', hc', hsupp, hφ'⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), map_zero, smul_zero] at hv_eq
      exact absurd hv_eq hv_ne

private lemma ceRound_genX_zero {n mZ mX w : ℕ} {C : CSSCode n}
    (hCE : IsCECode w C.toStabilizerCode)
    (hd : 3 ≤ C.toStabilizerCode.stabilizerDistance)
    {genZ : Fin mZ → PauliOp n} {genX : Fin mX → PauliOp n}
    (hZ : ∀ i j, (genZ i).xVec j = false)
    (hgen : Subgroup.closure (Set.range (Sum.elim genZ genX)) = C.toStabilizerCode.subgroup)
    (θ : ℝ) {ψ : QS n} (hψ0 : ψ ≠ 0) (hψ : ψ ∈ C.toStabilizerCode.codespace)
    {E : PauliOp n} (hEw : E.weight ≤ 1) {φ : QS n} (hS : CEState ψ E φ)
    {mX : Fin mX → Bool} {φ' : QS n} (hr : CERound genX θ 0 φ mX φ') :
    ∃ F' : PauliOp n, F'.weight ≤ 1 ∧ (∀ j, E.xVec j = false → F'.xVec j = false) ∧
      genSyndrome genZ F' = genSyndrome genZ E ∧ mX = genSyndrome genX F' ∧ PureState ψ F' φ' := by
  have hsubX := gen_mem_subgroup_X hgen
  rcases ceState_expand hEw hS with ⟨hZx, hP⟩ | ⟨j₀, α, c, hc, hsupp, rfl⟩
  · obtain ⟨hsyn, hP'⟩ := ceRound_zero_pureZ hCE hsubX θ hψ0 hψ hZx hP hr
    exact ⟨E, hEw, fun _ h ↦ h, rfl, hsyn, hP'⟩
  · rcases hr with ⟨v, hv, rfl⟩; rcases singleFaultRound_of_zero hv with ⟨hv_eq, hv_ne⟩
    have hnorm_in : ‖c • multiZRot (singleMask j₀) α (E.toLinearMap ψ)‖ = ‖ψ‖ := by
      rw [norm_smul, hc, one_mul, norm_multiZRot, E.norm_toLinearMap]
    rw [ccErrorOp_ceRot hCE θ hψ α c hsupp, map_smul, multiZRot_def, pauliZBool_singleMask,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
      map_smul, map_smul, mul_toLinearMap_apply, syndromeProjector_pauli_apply hsubX hψ mX E,
      syndromeProjector_pauli_apply hsubX hψ mX (pauliZ j₀ * E)] at hv_eq
    by_cases h0 : mX = genSyndrome genX E
    · have hv_E : ∃ a : ℂ, v = a • E.toLinearMap ψ := by
        by_cases h1 : mX = genSyndrome genX (pauliZ j₀ * E)
        · have hgx0 : genSyndrome genX (pauliZ j₀) = fun _ ↦ false := by
            ext i; have hi := congrFun (h0.symm.trans h1) i; rw [genSyndrome_mul] at hi
            revert hi
            cases genSyndrome genX (pauliZ j₀) i <;> cases genSyndrome genX E i <;> decide
          have hzw : (pauliZ j₀).weight ≤ 2 :=
            (weight_le_one_of_support_singleton j₀ (fun _ h ↦ ⟨rfl, by simp [h]⟩)).trans (by omega)
          obtain ⟨γ, s, hs, hzs⟩ := eq_phasePow_mul_stab_of_genSyndrome_zero hgen hd hzw
            (genSyndrome_pureZ_pureZ hZ (fun _ ↦ by rw [pauliZ_xVec])) hgx0
          have hze_eq : (pauliZ j₀ * E).toLinearMap ψ =
              (phaseFactor γ * if decide (E * s ≠ s * E) then (-1 : ℂ) else 1) •
                E.toLinearMap ψ := by
            rw [hzs, mul_assoc, ← mul_toLinearMap_apply, phasePow_toLinearMap,
              LinearMap.smul_apply, LinearMap.id_apply, ← mul_toLinearMap_apply,
              pauli_eigen_of_mem_subgroup hψ hs E, smul_smul]
          rw [ite_eq_left h0, ite_eq_left h1, hze_eq, smul_smul, ← add_smul, smul_smul] at hv_eq
          exact ⟨_, hv_eq⟩
        · rw [ite_eq_left h0, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), smul_zero, add_zero,
            smul_smul] at hv_eq
          exact ⟨_, hv_eq⟩
      obtain ⟨_, hv_eq'⟩ := hv_E
      obtain ⟨c', hc', hφ'⟩ := ceRound_normalize hψ0 hnorm_in (E.norm_toLinearMap ψ) hv_ne hv_eq'
      exact ⟨E, hEw, fun _ h ↦ h, rfl, h0, c', hc', hφ'⟩
    · by_cases h1 : mX = genSyndrome genX (pauliZ j₀ * E)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), smul_zero, zero_add, ite_eq_left h1,
          smul_smul] at hv_eq
        have hsupp' : ∀ j, j ≠ j₀ → (pauliZ j₀ * E).xVec j = false ∧
            (pauliZ j₀ * E).zVec j = false :=
          fun j hne ↦ by simp [(hsupp j hne).1, (hsupp j hne).2, hne]
        have hzsyn : genSyndrome genZ (pauliZ j₀ * E) = genSyndrome genZ E := by
          ext i; rw [genSyndrome_mul, genSyndrome_pureZ_pureZ hZ (fun _ ↦ by rw [pauliZ_xVec])]
          simp
        obtain ⟨c', hc', hφ'⟩ :=
          ceRound_normalize hψ0 hnorm_in ((pauliZ j₀ * E).norm_toLinearMap ψ) hv_ne hv_eq
        exact ⟨pauliZ j₀ * E, weight_le_one_of_support_singleton j₀ hsupp',
          fun j h ↦ by simp [mul_xVec, h], hzsyn, h1, c', hc', hφ'⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1)] at hv_eq
        simp only [smul_zero, add_zero] at hv_eq; exact absurd hv_eq hv_ne

theorem repairedCEControlFlow_satisfies_weakFTEC {n mZ mX w : ℕ} {C : CSSCode n}
    (hCE : IsCECode w C.toStabilizerCode) (hd : 3 ≤ C.toStabilizerCode.stabilizerDistance)
    {genZ : Fin mZ → PauliOp n} {genX : Fin mX → PauliOp n}
    (hZ : ∀ i j, (genZ i).xVec j = false) (hX : ∀ i j, (genX i).zVec j = false)
    (hgen : Subgroup.closure (Set.range (Sum.elim genZ genX)) = C.toStabilizerCode.subgroup)
    (θ : ℝ) : IsWeakFTEC C.toStabilizerCode 1 (repairedCEControlFlowOutcome genZ genX θ) := by
  let S := C.toStabilizerCode
  have hsubZ := gen_mem_subgroup_Z hgen; have hsubX := gen_mem_subgroup_X hgen
  have hzero_in : ∀ {e : ℕ} {φ : QS n}, repairedCEControlFlowOutcome genZ genX θ e 0 φ → False := by
    intro e φ h
    have h0 : ∀ {m : ℕ} {gen : Fin m → PauliOp n} {f syn φ'},
        CERound gen θ f 0 syn φ' → False := fun ⟨v, hv, _⟩ ↦
      singleFaultRound_zero_input_false (map_zero (ccErrorOp n θ) ▸ hv)
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ <;> exact h0 hr
  have hred : ∀ {e₁ e₂ : ℕ}, e₁ + e₂ ≤ 1 → ∀ {ψ : QS n}, ψ ∈ S.codespace →
      ∀ {E₁ : PauliOp n}, E₁.weight ≤ e₁ → ∀ {φ_out : QS n},
      repairedCEControlFlowOutcome genZ genX θ e₂ (E₁.toLinearMap ψ) φ_out →
      ∃ E' : PauliOp n, E'.weight ≤ e₂ ∧ PureState ψ E' φ_out := by
    intro e₁ e₂ hle ψ hψ E₁ hE₁ φ_out hrep
    by_cases hψ0 : ψ = 0
    · subst hψ0; rw [map_zero] at hrep; exact absurd hrep hzero_in
    refine genericControlFlow_reduces hd hZ hX hgen hψ (CEState ψ) (fun h ↦ Or.inl h)
      (fun {E φ mZ φ'} h0 hP hr ↦ by
        have hZx : ∀ j, E.xVec j = false := fun j ↦ by rw [eq_phasePow_of_weight_zero h0]; rfl
        exact ⟨(ceRound_zero_pureZ hCE hsubZ θ hψ0 hψ hZx hP hr).1.trans
          (genSyndrome_pureZ_pureZ hZ hZx), (ceRound_zero_pureZ hCE hsubZ θ hψ0 hψ hZx hP hr).2⟩)
      (fun {E φ mZ φ'} h0 hP hr ↦ ceRound_one_wt0 hCE hsubZ θ hψ0 hψ h0 hP hr)
      (fun {_ _ _ _} hEw hS hr ↦ ceRound_genZ_zero hCE hZ hsubZ θ hψ0 hψ hEw hS hr)
      (fun {E φ mZ} hEw hS hmZ ↦ by
        obtain ⟨c1, hc1, hdec⟩ :=
          lookupDecodeX_corrects_pauliXPart hZ hX hgen hd ((pauliXPart_weight_le E).trans hEw) hψ
        refine ⟨pauliZPart E, fun _ ↦ rfl, (pauliZPart_weight_le E).trans hEw, ?_⟩
        rcases hS with ⟨c, hc, rfl⟩ | ⟨j₀, α, c, hc, hsupp, rfl⟩
        · exact Or.inl ⟨c * c1, by rw [norm_mul, hc, hc1, mul_one],
            by rw [hmZ, map_smul, hdec, smul_smul]⟩
        · have hRXz : ∀ j, (lookupDecodeX genZ mZ)⁻¹.zVec j = false := fun j ↦ by
            rw [inv_zVec, hmZ]; exact (lookupDecodeX_spec genZ hZ E).1 j
          exact Or.inr ⟨j₀, if (lookupDecodeX genZ mZ)⁻¹.xVec j₀ then -α else α,
            c * c1, by rw [norm_mul, hc, hc1, mul_one], fun j hj ↦ ⟨rfl, (hsupp j hj).2⟩,
            by rw [map_smul, ← LinearMap.comp_apply, pureX_comp_multiZRot_single hRXz,
              LinearMap.comp_apply, hmZ, hdec, map_smul, smul_smul]⟩)
      (fun {E φ mX φ'} h0 hP hr ↦ by
        have hZx : ∀ j, E.xVec j = false := fun j ↦ by rw [eq_phasePow_of_weight_zero h0]; rfl
        have hZz : ∀ j, E.zVec j = false := fun j ↦ by rw [eq_phasePow_of_weight_zero h0]; rfl
        exact ⟨(ceRound_zero_pureZ hCE hsubX θ hψ0 hψ hZx hP hr).1.trans
          (genSyndrome_pureX_pureX hX hZz), (ceRound_zero_pureZ hCE hsubX θ hψ0 hψ hZx hP hr).2⟩)
      (fun {E φ mX φ'} h0 hP hr ↦ ceRound_one_wt0 hCE hsubX θ hψ0 hψ h0 hP hr)
      (fun {_ _ _ _} hEw hS hr ↦ ceRound_genX_zero hCE hd hZ hgen θ hψ0 hψ hEw hS hr)
      hle hE₁ hrep
  refine ⟨fun e₁ e₂ hle ψ hψ E₁ hE₁ φ hrep ↦ ?_, fun e₁ e₂ hle ψ hψ E₁ hE₁ φ hrep ↦ ?_⟩
  · obtain ⟨E', hE', c, hc, rfl⟩ := hred hle hψ hE₁ hrep
    exact ⟨hψ, E', hE'.trans (by omega), c, hc, rfl⟩
  · obtain ⟨E', hE', c, hc, rfl⟩ := hred hle hψ hE₁ hrep; exact ⟨ψ, hψ, E', hE', c, hc, rfl⟩

section ConcreteCEWeakFTEC

/-- The $7$ $Z$-type stabilizer generators of `ceCSS1213`. -/
def ceCSS1213ZGen : Fin 7 → PauliOp 12 := fun i ↦ ceCSS1213Gen ⟨4 + i.1, by omega⟩

/-- The $4$ $X$-type stabilizer generators of `ceCSS1213`. -/
def ceCSS1213XGen : Fin 4 → PauliOp 12 := fun i ↦ ceCSS1213Gen ⟨i.1, by omega⟩

private lemma ceCSS1213ZGen_xVec (i : Fin 7) (j : Fin 12) : (ceCSS1213ZGen i).xVec j = false := by
  dsimp only [ceCSS1213ZGen]; rw [ceCSS1213Gen_def]; fin_cases i <;> dsimp only <;> revert j <;>
    decide

private lemma ceCSS1213XGen_zVec (i : Fin 4) (j : Fin 12) : (ceCSS1213XGen i).zVec j = false := by
  dsimp only [ceCSS1213XGen]; rw [ceCSS1213Gen_def]; fin_cases i <;> dsimp only <;> revert j <;>
    decide

/-- `ceCSS1213ZGen` and `ceCSS1213XGen` generate the stabilizer subgroup of `ceCSS1213`. -/
theorem closure_range_ceCSS1213_Z_X :
    Subgroup.closure (Set.range (Sum.elim ceCSS1213ZGen ceCSS1213XGen)) =
      ceCSS1213.toStabilizerCode.subgroup := by
  rw [← closure_range_ceCSS1213Gen]; congr 1; ext g; constructor
  · rintro ⟨i | i, rfl⟩ <;> [exact ⟨⟨4 + i.1, by omega⟩, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩]
  · rintro ⟨k, rfl⟩; by_cases hk : k.1 < 4
    · exact ⟨Sum.inr ⟨k.1, hk⟩, rfl⟩
    · exact ⟨Sum.inl ⟨k.1 - 4, by omega⟩,
        congrArg ceCSS1213Gen (Fin.ext (by dsimp only; omega))⟩

/-- The $8$ $Z$-type stabilizer generators of `ceCSS1433`. -/
def ceCSS1433ZGen : Fin 8 → PauliOp 14 := fun i ↦ ceCSS1433Gen ⟨3 + i.1, by omega⟩

/-- The $3$ $X$-type stabilizer generators of `ceCSS1433`. -/
def ceCSS1433XGen : Fin 3 → PauliOp 14 := fun i ↦ ceCSS1433Gen ⟨i.1, by omega⟩

private lemma ceCSS1433ZGen_xVec (i : Fin 8) (j : Fin 14) : (ceCSS1433ZGen i).xVec j = false := by
  dsimp only [ceCSS1433ZGen]; rw [ceCSS1433Gen_def]; fin_cases i <;> dsimp only <;> revert j <;>
    decide

private lemma ceCSS1433XGen_zVec (i : Fin 3) (j : Fin 14) : (ceCSS1433XGen i).zVec j = false := by
  dsimp only [ceCSS1433XGen]; rw [ceCSS1433Gen_def]; fin_cases i <;> dsimp only <;> revert j <;>
    decide

/-- `ceCSS1433ZGen` and `ceCSS1433XGen` generate the stabilizer subgroup of `ceCSS1433`. -/
theorem closure_range_ceCSS1433_Z_X :
    Subgroup.closure (Set.range (Sum.elim ceCSS1433ZGen ceCSS1433XGen)) =
      ceCSS1433.toStabilizerCode.subgroup := by
  rw [← closure_range_ceCSS1433Gen]; congr 1; ext g; constructor
  · rintro ⟨i | i, rfl⟩ <;> [exact ⟨⟨3 + i.1, by omega⟩, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩]
  · rintro ⟨k, rfl⟩; by_cases hk : k.1 < 3
    · exact ⟨Sum.inr ⟨k.1, hk⟩, rfl⟩
    · exact ⟨Sum.inl ⟨k.1 - 3, by omega⟩,
        congrArg ceCSS1433Gen (Fin.ext (by dsimp only; omega))⟩

/-- Weak FTEC (`t = 1`) instantiation for `ceCSS1213`, `ceCSS1413`, and `ceCSS1433` under both the
repaired Pauli control flow and the collective-coherent rotation control flow (for all `θ : ℝ`),
alongside the counterexample showing the printed Algorithm `\label{alg:control_flow}` fails Weak
FTEC on `ceCSS1413`. -/
theorem ceCSS1213_ceCSS1413_ceCSS1433_weakFTEC_protocols :
    (IsWeakFTEC ceCSS1213.toStabilizerCode 1
        (repairedControlFlowOutcome ceCSS1213ZGen ceCSS1213XGen) ∧
      ∀ θ : ℝ, IsWeakFTEC ceCSS1213.toStabilizerCode 1
        (repairedCEControlFlowOutcome ceCSS1213ZGen ceCSS1213XGen θ)) ∧
    (IsWeakFTEC ceCSS1413.toStabilizerCode 1
        (repairedControlFlowOutcome ceCSS1413ZGen ceCSS1413XGen) ∧
      ∀ θ : ℝ, IsWeakFTEC ceCSS1413.toStabilizerCode 1
        (repairedCEControlFlowOutcome ceCSS1413ZGen ceCSS1413XGen θ)) ∧
    (IsWeakFTEC ceCSS1433.toStabilizerCode 1
        (repairedControlFlowOutcome ceCSS1433ZGen ceCSS1433XGen) ∧
      ∀ θ : ℝ, IsWeakFTEC ceCSS1433.toStabilizerCode 1
        (repairedCEControlFlowOutcome ceCSS1433ZGen ceCSS1433XGen θ)) ∧
    ¬ IsWeakFTEC ceCSS1413.toStabilizerCode 1
      (algControlFlowOutcome ceCSS1413ZGen ceCSS1413XGen) := by
  have hd1413 : 3 ≤ ceCSS1413.toStabilizerCode.stabilizerDistance :=
    ((StabilizerCode.hasParams_iff 1 3 _).mp
      ((CSSCode.hasParams_def 1 3 ceCSS1413).mp hasParams_ceCSS1413)).2.ge
  refine ⟨⟨repairedControlFlow_satisfies_weakFTEC stabilizerDistance_ceCSS1213.ge
      ceCSS1213ZGen_xVec ceCSS1213XGen_zVec closure_range_ceCSS1213_Z_X,
    fun θ ↦ repairedCEControlFlow_satisfies_weakFTEC isCECSSCode_ceCSS1213
      stabilizerDistance_ceCSS1213.ge ceCSS1213ZGen_xVec ceCSS1213XGen_zVec
      closure_range_ceCSS1213_Z_X θ⟩,
    ⟨repairedControlFlow_satisfies_weakFTEC hd1413 ceCSS1413ZGen_xVec ceCSS1413XGen_zVec
      closure_range_ceCSS1413_Z_X,
    fun θ ↦ repairedCEControlFlow_satisfies_weakFTEC isCECSSCode_ceCSS1413 hd1413
      ceCSS1413ZGen_xVec ceCSS1413XGen_zVec closure_range_ceCSS1413_Z_X θ⟩,
    ⟨repairedControlFlow_satisfies_weakFTEC stabilizerDistance_ceCSS1433.ge
      ceCSS1433ZGen_xVec ceCSS1433XGen_zVec closure_range_ceCSS1433_Z_X,
    fun θ ↦ repairedCEControlFlow_satisfies_weakFTEC isCECSSCode_ceCSS1433
      stabilizerDistance_ceCSS1433.ge ceCSS1433ZGen_xVec ceCSS1433XGen_zVec
      closure_range_ceCSS1433_Z_X θ⟩,
    algControlFlow_fails_weakFTEC_ceCSS1413⟩

end ConcreteCEWeakFTEC

end CSSControlFlowFTEC

end Papers.arxiv_2507_10395
