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
public import Papers.arxiv_2507_10395.CoherentNoiseTwirling
public import Papers.arxiv_2507_10395.DualRailConcatenation
public import Papers.arxiv_2507_10395.FaultTolerantEC
public import Papers.arxiv_2507_10395.ModifiedShor
public import Papers.arxiv_2507_10395.ModifiedShorCircuit
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.SmallCEConstructions
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import Mathlib.Tactic.FinCases

/-!
# Concrete Extraction Circuit for the `[[12, 1, 3]]` CE CSS Code

Formalization of Section IV / Appendix A.6 (`ceCSS1213`): the
4-slot modified Shor syndrome extraction schedule for the `[[12, 1, 3]]` `6`-CE CSS code
`ceCSS1213`, pairwise data-support disjointness within multi-ancilla time slots (Slots 2, 3, and
4), exact projective soundness, collective coherent noise immunity (`ccErrorOp`), and single-error
syndrome uniqueness / pair-degeneracy equivalence on `ceCSS1213Gen`.

(The `[[14, 1, 3]]` circuit `fig3_ceCSS1413_circuit_sound` lives in `CircuitInstances1413.lean`,
and Appendix A.10 Example 1 lives in `SteaneExample.lean`.)

## Main declarations

- `ce1213Slot1Z6Emb`, `ce1213PairZEmb`, `ce1213Slot3X4aEmb`, `ce1213Slot3X4bEmb`,
  `ce1213Slot4X4aEmb`, `ce1213Slot4X4bEmb`: embeddings realizing all 11 generators of
  `ceCSS1213Gen`.
- `ce1213PairZEmb_disjoint`, `ce1213Slot3_disjoint`, `ce1213Slot4_disjoint`: parallel slot
  data-support disjointness for Slots 2, 3, and 4 of the 4-slot `ceCSS1213` schedule.
- `ceCSS1213_circuit_sound`: CE membership in `QuantumInformation.fixedWeightSubspace 12 6`,
  `ccErrorOp 12 θ ψ = ψ`, probability-1 zero-syndrome extraction, and `ccErrorOp` invariance on
  all 11 generators across Slots 1–4 of the `ceCSS1213` schedule.
- `ce1213_singleX_syndrome_injective`, `ce1213_singleZ_syndrome_pair`,
  `ce1213_singleY_syndrome_injective`, `ce1213_singleError_syndrome_eq_iff`: single-error
  syndrome uniqueness and pair-degeneracy equivalence on `ceCSS1213Gen`.

## Source correspondence

- `arXiv:2507.10395v2`, Section IV and Appendix A.6 (`ceCSS1213`
  4-slot extraction). Section V.D (`Fig. 4`, `Fig3.pdf`) / Appendix A.13
  moved to `CircuitInstances1413.lean`, and Appendix A.10 (`Example 1`) moved to
  `SteaneExample.lean`.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

local notation "QS" => QuantumInformation.QubitSpace

section TwelveOneThreeCircuit

/-- Slot 1 support embedding `(0, 2, 4, 6, 8, 10)` in `Fin 12` for `ceCSS1213Gen 4`. -/
def ce1213Slot1Z6Emb : Fin (2 * 3) ↪ Fin 12 where
  toFun k := ⟨2 * k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Slot 2 support embedding `(2j, 2j+1)` in `Fin 12` for pair stabilizer
`ceCSS1213Gen ⟨5 + j.1, _⟩` (`j : Fin 6`). -/
def ce1213PairZEmb (j : Fin 6) : Fin (2 * 1) ↪ Fin 12 where
  toFun k := ⟨2 * j.1 + k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Slot 3a support embedding `(0, 1, 2, 3)` in `Fin 12` for `ceCSS1213Gen 0`. -/
def ce1213Slot3X4aEmb : Fin (2 * 2) ↪ Fin 12 where
  toFun k := ⟨k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv

/-- Slot 3b support embedding `(6, 7, 8, 9)` in `Fin 12` for `ceCSS1213Gen 2`. -/
def ce1213Slot3X4bEmb : Fin (2 * 2) ↪ Fin 12 where
  toFun k := ⟨6 + k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Slot 4a support embedding `(2, 3, 4, 5)` in `Fin 12` for `ceCSS1213Gen 1`. -/
def ce1213Slot4X4aEmb : Fin (2 * 2) ↪ Fin 12 where
  toFun k := ⟨2 + k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Slot 4b support embedding `(8, 9, 10, 11)` in `Fin 12` for `ceCSS1213Gen 3`. -/
def ce1213Slot4X4bEmb : Fin (2 * 2) ↪ Fin 12 where
  toFun k := ⟨8 + k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

@[simp] lemma ce1213Slot1Z6Emb_apply (k : Fin (2 * 3)) :
    ce1213Slot1Z6Emb k = ⟨2 * k.1, by omega⟩ := by rfl

@[simp] lemma ce1213PairZEmb_apply (j : Fin 6) (k : Fin (2 * 1)) :
    ce1213PairZEmb j k = ⟨2 * j.1 + k.1, by omega⟩ := by rfl

@[simp] lemma ce1213Slot3X4aEmb_apply (k : Fin (2 * 2)) :
    ce1213Slot3X4aEmb k = ⟨k.1, by omega⟩ := by rfl

@[simp] lemma ce1213Slot3X4bEmb_apply (k : Fin (2 * 2)) :
    ce1213Slot3X4bEmb k = ⟨6 + k.1, by omega⟩ := by rfl

@[simp] lemma ce1213Slot4X4aEmb_apply (k : Fin (2 * 2)) :
    ce1213Slot4X4aEmb k = ⟨2 + k.1, by omega⟩ := by rfl

@[simp] lemma ce1213Slot4X4bEmb_apply (k : Fin (2 * 2)) :
    ce1213Slot4X4bEmb k = ⟨8 + k.1, by omega⟩ := by rfl

/-- In Slot 2 of the 4-slot modified Shor schedule for `ceCSS1213`, the six pair stabilizers
act on pairwise disjoint data-qubit pairs. -/
theorem ce1213PairZEmb_disjoint {i j : Fin 6} (hij : i ≠ j) (a b : Fin (2 * 1)) :
    ce1213PairZEmb i a ≠ ce1213PairZEmb j b := by
  intro h
  have hv : 2 * i.1 + a.1 = 2 * j.1 + b.1 := congrArg Fin.val h
  apply hij
  exact Fin.ext (by omega)

/-- In Slot 3 of the 4-slot modified Shor schedule for `ceCSS1213`, the two weight-4 $X$ stabilizers
`{0,1,2,3}` and `{6,7,8,9}` are disjoint. -/
theorem ce1213Slot3_disjoint (a b : Fin (2 * 2)) :
    ce1213Slot3X4aEmb a ≠ ce1213Slot3X4bEmb b := by
  intro h
  have hv : a.1 = 6 + b.1 := congrArg Fin.val h
  omega

/-- In Slot 4 of the 4-slot modified Shor schedule for `ceCSS1213`, the two weight-4 $X$ stabilizers
`{2,3,4,5}` and `{8,9,10,11}` are disjoint. -/
theorem ce1213Slot4_disjoint (a b : Fin (2 * 2)) :
    ce1213Slot4X4aEmb a ≠ ce1213Slot4X4bEmb b := by
  intro h
  have hv : 2 + a.1 = 8 + b.1 := congrArg Fin.val h
  omega

lemma signedSupportPauli_ce1213Slot1Z6 :
    signedSupportPauli ce1213Slot1Z6Emb (fun _ ↦ false) (fun _ ↦ true) false =
      ceCSS1213Gen 4 := by
  rw [signedSupportPauli_def, supportPauliProd_def, ceCSS1213Gen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ,
    pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_false_true, ce1213Slot1Z6Emb_apply, Fin.val_zero, Fin.val_succ]
  exact PauliOp.ext (by decide)
    (funext fun m ↦ by fin_cases m <;> decide)
    (funext fun m ↦ by fin_cases m <;> decide)

lemma signedSupportPauli_ce1213PairZ (j : Fin 6) :
    signedSupportPauli (ce1213PairZEmb j) (fun _ ↦ false) (fun _ ↦ true) true =
      ceCSS1213Gen ⟨5 + j.1, by omega⟩ := by
  rw [signedSupportPauli_def, supportPauliProd_def, ceCSS1213Gen_def]
  simp only [↓reduceIte]
  change negOne * (singleSitePauli (ce1213PairZEmb j 0) false true *
    (singleSitePauli (ce1213PairZEmb j 1) false true * 1)) = _
  have h0 : ce1213PairZEmb j 0 = ⟨2 * j.1, by omega⟩ := by
    rw [ce1213PairZEmb_apply]; simp
  have h1 : ce1213PairZEmb j 1 = ⟨2 * j.1 + 1, by omega⟩ := by
    rw [ce1213PairZEmb_apply]; simp
  simp only [singleSitePauli_false_true, h0, h1]
  fin_cases j <;> exact PauliOp.ext (by decide)
    (funext fun m ↦ by fin_cases m <;> decide)
    (funext fun m ↦ by fin_cases m <;> decide)

lemma signedSupportPauli_ce1213Slot3X4a :
    signedSupportPauli ce1213Slot3X4aEmb (fun _ ↦ true) (fun _ ↦ false) false =
      ceCSS1213Gen 0 := by
  rw [signedSupportPauli_def, supportPauliProd_def, ceCSS1213Gen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_true_false, ce1213Slot3X4aEmb_apply, Fin.val_zero, Fin.val_succ]
  exact PauliOp.ext (by decide)
    (funext fun m ↦ by fin_cases m <;> decide)
    (funext fun m ↦ by fin_cases m <;> decide)

lemma signedSupportPauli_ce1213Slot3X4b :
    signedSupportPauli ce1213Slot3X4bEmb (fun _ ↦ true) (fun _ ↦ false) false =
      ceCSS1213Gen 2 := by
  rw [signedSupportPauli_def, supportPauliProd_def, ceCSS1213Gen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_true_false, ce1213Slot3X4bEmb_apply, Fin.val_zero, Fin.val_succ]
  exact PauliOp.ext (by decide)
    (funext fun m ↦ by fin_cases m <;> decide)
    (funext fun m ↦ by fin_cases m <;> decide)

lemma signedSupportPauli_ce1213Slot4X4a :
    signedSupportPauli ce1213Slot4X4aEmb (fun _ ↦ true) (fun _ ↦ false) false =
      ceCSS1213Gen 1 := by
  rw [signedSupportPauli_def, supportPauliProd_def, ceCSS1213Gen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_true_false, ce1213Slot4X4aEmb_apply, Fin.val_zero, Fin.val_succ]
  exact PauliOp.ext (by decide)
    (funext fun m ↦ by fin_cases m <;> decide)
    (funext fun m ↦ by fin_cases m <;> decide)

lemma signedSupportPauli_ce1213Slot4X4b :
    signedSupportPauli ce1213Slot4X4bEmb (fun _ ↦ true) (fun _ ↦ false) false =
      ceCSS1213Gen 3 := by
  rw [signedSupportPauli_def, supportPauliProd_def, ceCSS1213Gen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_true_false, ce1213Slot4X4bEmb_apply, Fin.val_zero, Fin.val_succ]
  exact PauliOp.ext (by decide)
    (funext fun m ↦ by fin_cases m <;> decide)
    (funext fun m ↦ by fin_cases m <;> decide)

private lemma ceCSS1213_gen_fix {ψ : QS 12} (hψ : ψ ∈ ceCSS1213.toStabilizerCode.codespace)
    (i : Fin 11) : (ceCSS1213Gen i).toLinearMap ψ = ψ :=
  hψ _ (closure_range_ceCSS1213Gen ▸ Subgroup.subset_closure ⟨i, rfl⟩)

/-- Complete 4-slot modified Shor extraction circuit soundness and collective coherent noise
immunity for all 4 time slots and all 11 generators of `ceCSS1213` (`arXiv:2507.10395v2`,
Section IV and Appendix A.6 `\label{app:constructions}`): every codeword
`ψ ∈ ceCSS1213.toStabilizerCode.codespace` lies in `QuantumInformation.fixedWeightSubspace 12 6`
and satisfies `ccErrorOp 12 θ ψ = ψ`, all 11 generator circuits across Slots 1–4 return syndrome
`0` (`false`) with probability `1`, and `ccErrorOp (12 + 2 * w) θ` acts as the exact identity
(`exp 0 = 1`) on every generator's post-extraction joint state (`18` qubits in Slot 1, `14` qubits
per pair in Slot 2, and `16` qubits per weight-4 generator in Slots 3 and 4). -/
theorem ceCSS1213_circuit_sound (θ : ℝ) {ψ : QS 12}
    (hψ : ψ ∈ ceCSS1213.toStabilizerCode.codespace)
    (hnorm : QuantumInformation.IsNormalizedState ψ) :
    ψ ∈ QuantumInformation.fixedWeightSubspace 12 6 ∧
      ccErrorOp 12 θ ψ = ψ ∧
      (syndromeProb ce1213Slot1Z6Emb (fun _ ↦ false) (fun _ ↦ true) false ψ false = 1 ∧
        ccErrorOp 18 θ (fig3ExtractionLayer ce1213Slot1Z6Emb (fun _ ↦ false) (fun _ ↦ true)
          (tensorDataAnc ψ (ceCatState 3))) =
          fig3ExtractionLayer ce1213Slot1Z6Emb (fun _ ↦ false) (fun _ ↦ true)
            (tensorDataAnc ψ (ceCatState 3))) ∧
      (∀ j : Fin 6,
        syndromeProb (ce1213PairZEmb j) (fun _ ↦ false) (fun _ ↦ true) true ψ false = 1 ∧
        ccErrorOp 14 θ (fig3ExtractionLayer (ce1213PairZEmb j) (fun _ ↦ false) (fun _ ↦ true)
          (tensorDataAnc ψ (ceCatState 1))) =
          fig3ExtractionLayer (ce1213PairZEmb j) (fun _ ↦ false) (fun _ ↦ true)
            (tensorDataAnc ψ (ceCatState 1))) ∧
      ((syndromeProb ce1213Slot3X4aEmb (fun _ ↦ true) (fun _ ↦ false) false ψ false = 1 ∧
        syndromeProb ce1213Slot3X4bEmb (fun _ ↦ true) (fun _ ↦ false) false ψ false = 1) ∧
        ccErrorOp 16 θ (fig3ExtractionLayer ce1213Slot3X4aEmb (fun _ ↦ true) (fun _ ↦ false)
          (tensorDataAnc ψ (ceCatState 2))) =
          fig3ExtractionLayer ce1213Slot3X4aEmb (fun _ ↦ true) (fun _ ↦ false)
            (tensorDataAnc ψ (ceCatState 2)) ∧
        ccErrorOp 16 θ (fig3ExtractionLayer ce1213Slot3X4bEmb (fun _ ↦ true) (fun _ ↦ false)
          (tensorDataAnc ψ (ceCatState 2))) =
          fig3ExtractionLayer ce1213Slot3X4bEmb (fun _ ↦ true) (fun _ ↦ false)
            (tensorDataAnc ψ (ceCatState 2))) ∧
      ((syndromeProb ce1213Slot4X4aEmb (fun _ ↦ true) (fun _ ↦ false) false ψ false = 1 ∧
        syndromeProb ce1213Slot4X4bEmb (fun _ ↦ true) (fun _ ↦ false) false ψ false = 1) ∧
        ccErrorOp 16 θ (fig3ExtractionLayer ce1213Slot4X4aEmb (fun _ ↦ true) (fun _ ↦ false)
          (tensorDataAnc ψ (ceCatState 2))) =
          fig3ExtractionLayer ce1213Slot4X4aEmb (fun _ ↦ true) (fun _ ↦ false)
            (tensorDataAnc ψ (ceCatState 2)) ∧
        ccErrorOp 16 θ (fig3ExtractionLayer ce1213Slot4X4bEmb (fun _ ↦ true) (fun _ ↦ false)
          (tensorDataAnc ψ (ceCatState 2))) =
          fig3ExtractionLayer ce1213Slot4X4bEmb (fun _ ↦ true) (fun _ ↦ false)
            (tensorDataAnc ψ (ceCatState 2))) := by
  have hce : ψ ∈ QuantumInformation.fixedWeightSubspace 12 6 := isCECSSCode_ceCSS1213 hψ
  have hcc12 : ccErrorOp 12 θ ψ = ψ := by
    have h := ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ hce
    have h0 : (((12 : ℕ) : ℤ) - 2 * ((6 : ℕ) : ℤ) : ℂ) = 0 := by norm_num
    rw [h0, mul_zero, Complex.exp_zero, one_smul] at h; exact h
  have h1 : (signedSupportPauli ce1213Slot1Z6Emb (fun _ ↦ false) (fun _ ↦ true) false).toLinearMap
      ψ = ψ := by rw [signedSupportPauli_ce1213Slot1Z6]; exact ceCSS1213_gen_fix hψ 4
  have h2 : ∀ j : Fin 6, (signedSupportPauli (ce1213PairZEmb j)
      (fun _ ↦ false) (fun _ ↦ true) true).toLinearMap ψ = ψ := fun j ↦ by
    rw [signedSupportPauli_ce1213PairZ]; exact ceCSS1213_gen_fix hψ ⟨5 + j.1, by omega⟩
  have h3a : (signedSupportPauli ce1213Slot3X4aEmb (fun _ ↦ true) (fun _ ↦ false)
      false).toLinearMap ψ = ψ := by
    rw [signedSupportPauli_ce1213Slot3X4a]; exact ceCSS1213_gen_fix hψ 0
  have h3b : (signedSupportPauli ce1213Slot3X4bEmb (fun _ ↦ true) (fun _ ↦ false)
      false).toLinearMap ψ = ψ := by
    rw [signedSupportPauli_ce1213Slot3X4b]; exact ceCSS1213_gen_fix hψ 2
  have h4a : (signedSupportPauli ce1213Slot4X4aEmb (fun _ ↦ true) (fun _ ↦ false)
      false).toLinearMap ψ = ψ := by
    rw [signedSupportPauli_ce1213Slot4X4a]; exact ceCSS1213_gen_fix hψ 1
  have h4b : (signedSupportPauli ce1213Slot4X4bEmb (fun _ ↦ true) (fun _ ↦ false)
      false).toLinearMap ψ = ψ := by
    rw [signedSupportPauli_ce1213Slot4X4b]; exact ceCSS1213_gen_fix hψ 3
  have hcc1 := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1213Slot1Z6Emb
    (fun _ ↦ false) (fun _ ↦ true) false hce (h1.symm ▸ hce)
  have hcc3a := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1213Slot3X4aEmb
    (fun _ ↦ true) (fun _ ↦ false) false hce (h3a.symm ▸ hce)
  have hcc3b := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1213Slot3X4bEmb
    (fun _ ↦ true) (fun _ ↦ false) false hce (h3b.symm ▸ hce)
  have hcc4a := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1213Slot4X4aEmb
    (fun _ ↦ true) (fun _ ↦ false) false hce (h4a.symm ▸ hce)
  have hcc4b := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1213Slot4X4bEmb
    (fun _ ↦ true) (fun _ ↦ false) false hce (h4b.symm ▸ hce)
  simp only [show (((12 + 2 * 3 : ℕ) : ℤ) - 2 * ((6 + 3 : ℕ) : ℤ) : ℂ) = 0 by norm_num,
    show (((12 + 2 * 2 : ℕ) : ℤ) - 2 * ((6 + 2 : ℕ) : ℤ) : ℂ) = 0 by norm_num,
    mul_zero, Complex.exp_zero, one_smul] at hcc1 hcc3a hcc3b hcc4a hcc4b
  refine ⟨hce, hcc12, ⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ h1 hnorm).1, hcc1⟩,
    fun j ↦ ?_, ⟨⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ h3a hnorm).1,
      (syndromeProb_false_of_fix (by decide) _ _ _ _ h3b hnorm).1⟩, hcc3a, hcc3b⟩,
    ⟨⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ h4a hnorm).1,
      (syndromeProb_false_of_fix (by decide) _ _ _ _ h4b hnorm).1⟩, hcc4a, hcc4b⟩⟩
  have hcc2 := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ (ce1213PairZEmb j)
    (fun _ ↦ false) (fun _ ↦ true) true hce ((h2 j).symm ▸ hce)
  simp only [show (((12 + 2 * 1 : ℕ) : ℤ) - 2 * ((6 + 1 : ℕ) : ℤ) : ℂ) = 0 by norm_num,
    mul_zero, Complex.exp_zero, one_smul] at hcc2
  exact ⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ (h2 j) hnorm).1, hcc2⟩

private lemma genSyndrome_pauliX_eq {n m : ℕ} (gen : Fin m → PauliOp n) (i : Fin n) (k : Fin m) :
    genSyndrome gen (pauliX i) k = (gen k).zVec i := by
  rw [genSyndrome_def, Bool.eq_iff_iff, decide_eq_true_iff]
  change ¬ Commute (pauliX i) (gen k) ↔ (gen k).zVec i = true
  rw [PauliOp.commute_iff]
  have hsum : (∑ j : Fin n,
      ((if (pauliX i).xVec j then (1 : ZMod 2) else 0) * (if (gen k).zVec j then 1 else 0) +
        (if (pauliX i).zVec j then 1 else 0) * (if (gen k).xVec j then 1 else 0))) =
      if (gen k).zVec i then (1 : ZMod 2) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [pauliX_xVec, pauliX_zVec]
    · intro j _ hji; simp [pauliX_xVec, pauliX_zVec, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]; cases (gen k).zVec i <;> decide

private lemma genSyndrome_pauliZ_eq {n m : ℕ} (gen : Fin m → PauliOp n) (i : Fin n) (k : Fin m) :
    genSyndrome gen (pauliZ i) k = (gen k).xVec i := by
  rw [genSyndrome_def, Bool.eq_iff_iff, decide_eq_true_iff]
  change ¬ Commute (pauliZ i) (gen k) ↔ (gen k).xVec i = true
  rw [PauliOp.commute_iff]
  have hsum : (∑ j : Fin n,
      ((if (pauliZ i).xVec j then (1 : ZMod 2) else 0) * (if (gen k).zVec j then 1 else 0) +
        (if (pauliZ i).zVec j then 1 else 0) * (if (gen k).xVec j then 1 else 0))) =
      if (gen k).xVec i then (1 : ZMod 2) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [pauliZ_xVec, pauliZ_zVec]
    · intro j _ hji; simp [pauliZ_xVec, pauliZ_zVec, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]; cases (gen k).xVec i <;> decide

private lemma genSyndrome_pauliY_eq {n m : ℕ} (gen : Fin m → PauliOp n) (i : Fin n) (k : Fin m) :
    genSyndrome gen (pauliY i) k = xor ((gen k).xVec i) ((gen k).zVec i) := by
  rw [genSyndrome_def, Bool.eq_iff_iff, decide_eq_true_iff]
  change ¬ Commute (pauliY i) (gen k) ↔ xor ((gen k).xVec i) ((gen k).zVec i) = true
  rw [PauliOp.commute_iff]
  have hsum : (∑ j : Fin n,
      ((if (pauliY i).xVec j then (1 : ZMod 2) else 0) * (if (gen k).zVec j then 1 else 0) +
        (if (pauliY i).zVec j then 1 else 0) * (if (gen k).xVec j then 1 else 0))) =
      (if (gen k).zVec i then (1 : ZMod 2) else 0) +
        (if (gen k).xVec i then (1 : ZMod 2) else 0) := by
    rw [Finset.sum_eq_single i]
    · simp [pauliY_xVec, pauliY_zVec]
    · intro j _ hji; simp [pauliY_xVec, pauliY_zVec, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]; cases (gen k).xVec i <;> cases (gen k).zVec i <;> decide

/-- All 12 single-qubit $X$ errors on `ceCSS1213` yield pairwise distinct 11-bit syndromes under
`ceCSS1213Gen`. -/
theorem ce1213_singleX_syndrome_injective :
    Function.Injective (fun j : Fin 12 ↦ genSyndrome ceCSS1213Gen (pauliX j)) := by
  intro i j hij
  have hij' : ∀ k : Fin 11, (ceCSS1213Gen k).zVec i = (ceCSS1213Gen k).zVec j := fun k ↦ by
    have hk : genSyndrome ceCSS1213Gen (pauliX i) k =
        genSyndrome ceCSS1213Gen (pauliX j) k := congrFun hij k
    rwa [genSyndrome_pauliX_eq, genSyndrome_pauliX_eq] at hk
  clear hij
  simp only [ceCSS1213Gen_def] at hij'
  revert i j hij'; decide

/-- On `ceCSS1213`, `pauliZ (evenIdx j)` and `pauliZ (oddIdx j)` share the same 11-bit syndrome
(differing by `-ceCSS1213Gen ⟨5 + j.1, _⟩`), while distinct pairs `i ≠ j` have distinct
syndromes. -/
theorem ce1213_singleZ_syndrome_pair :
    (∀ j : Fin 6,
      genSyndrome ceCSS1213Gen (pauliZ (evenIdx j)) =
        genSyndrome ceCSS1213Gen (pauliZ (oddIdx j)) ∧
      pauliZ (evenIdx j) * pauliZ (oddIdx j) = negOne * ceCSS1213Gen ⟨5 + j.1, by omega⟩) ∧
    Function.Injective (fun j : Fin 6 ↦ genSyndrome ceCSS1213Gen (pauliZ (evenIdx j))) := by
  refine ⟨fun j ↦ ⟨funext fun k ↦ ?_, ?_⟩, fun i j hij ↦ ?_⟩
  · simp only [genSyndrome_pauliZ_eq, evenIdx_def, oddIdx_def, ceCSS1213Gen_def]
    revert j k; decide
  · rw [evenIdx_def, oddIdx_def, ceCSS1213Gen_def]
    refine PauliOp.ext ?_ (funext fun m ↦ ?_) (funext fun m ↦ ?_)
    · revert j; decide
    · revert j m; decide
    · revert j m; decide
  · have hij' : ∀ k : Fin 11,
        (ceCSS1213Gen k).xVec (evenIdx i) = (ceCSS1213Gen k).xVec (evenIdx j) := fun k ↦ by
      have hk : genSyndrome ceCSS1213Gen (pauliZ (evenIdx i)) k =
          genSyndrome ceCSS1213Gen (pauliZ (evenIdx j)) k := congrFun hij k
      rwa [genSyndrome_pauliZ_eq, genSyndrome_pauliZ_eq] at hk
    clear hij
    simp only [evenIdx_def, ceCSS1213Gen_def] at hij'
    revert i j hij'; decide

/-- All 12 single-qubit $Y$ errors on `ceCSS1213` yield pairwise distinct 11-bit syndromes under
`ceCSS1213Gen`. -/
theorem ce1213_singleY_syndrome_injective :
    Function.Injective (fun j : Fin 12 ↦ genSyndrome ceCSS1213Gen (pauliY j)) := by
  intro i j hij
  have hij' : ∀ k : Fin 11,
      xor ((ceCSS1213Gen k).xVec i) ((ceCSS1213Gen k).zVec i) =
        xor ((ceCSS1213Gen k).xVec j) ((ceCSS1213Gen k).zVec j) := fun k ↦ by
    have hk : genSyndrome ceCSS1213Gen (pauliY i) k =
        genSyndrome ceCSS1213Gen (pauliY j) k := congrFun hij k
    rwa [genSyndrome_pauliY_eq, genSyndrome_pauliY_eq] at hk
  clear hij
  simp only [ceCSS1213Gen_def] at hij'
  revert i j hij'; decide

/-- Complete weight-`≤ 1` syndrome uniqueness modulo stabilizer degeneracy on `ceCSS1213`: two
weight-`≤ 1` Pauli errors produce the same 11-bit `ceCSS1213Gen` syndrome if and only if they
differ by a stabilizer in `ceCSS1213.toStabilizerCode.subgroup` up to scalar phase. -/
theorem ce1213_singleError_syndrome_eq_iff {E₁ E₂ : PauliOp 12}
    (hE₁ : E₁.weight ≤ 1) (hE₂ : E₂.weight ≤ 1) :
    genSyndrome ceCSS1213Gen E₁ = genSyndrome ceCSS1213Gen E₂ ↔
      ∃ α : ZMod 4, phasePow α * (E₁⁻¹ * E₂) ∈ ceCSS1213.toStabilizerCode.subgroup := by
  constructor
  · intro hsyn
    have hnorm : E₁⁻¹ * E₂ ∈ ceCSS1213.toStabilizerCode.normalizer := by
      rw [← pauliSyndrome_eq_iff_mul_inv_mem_normalizer,
        ← genSyndrome_eq_iff_pauliSyndrome_eq closure_range_ceCSS1213Gen]
      exact hsyn
    have hwt : (E₁⁻¹ * E₂).weight < ceCSS1213.toStabilizerCode.stabilizerDistance := by
      rw [stabilizerDistance_ceCSS1213]
      have htri := PauliOp.weight_mul_le E₁⁻¹ E₂
      rw [PauliOp.weight_inv] at htri
      omega
    obtain ⟨α, s, hs, heq⟩ := PauliOp.eq_phasePow_mul_of_mem_normalizer_lt_dist hnorm hwt
    refine ⟨-α, ?_⟩
    have hs_eq : phasePow (-α) * (E₁⁻¹ * E₂) = s := by
      rw [heq]; ext j <;> simp
    rwa [hs_eq]
  · rintro ⟨α, hs⟩
    rw [genSyndrome_eq_iff_pauliSyndrome_eq closure_range_ceCSS1213Gen,
      pauliSyndrome_eq_iff_mul_inv_mem_normalizer, StabilizerCode.mem_normalizer_iff_commute]
    intro t ht
    have hcomm_prod : Commute t (phasePow α * (E₁⁻¹ * E₂)) :=
      ceCSS1213.toStabilizerCode.comm t ht _ hs
    exact ((PauliOp.commute_phasePow_mul_left t α (E₁⁻¹ * E₂)).mp hcomm_prod).symm

end TwelveOneThreeCircuit

end Papers.arxiv_2507_10395
