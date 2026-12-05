module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tsirulev, "Computation of
   operator exponentials using the Dunford-Cauchy integral", arXiv:2509.08600 (v1),
   https://arxiv.org/abs/2509.08600v1, DOI: https://doi.org/10.1134/S1063779625700078. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08600.Algorithm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 4: First Illustrative Example ($\hat{H}_1$)

This module formalizes Section 4 Example 1 (`\hat{H}_1 = a\hat{\sigma}_{123} +
b\hat{\sigma}_{231} + c\hat{\sigma}_{312}`) from Alexander Tsirulev, *Computation of operator
exponentials using the Dunford-Cauchy integral* (`arXiv:2509.08600v1`), over canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms. The isometric qutrit
and five-qutrit embeddings from Section 4 are formalized in
`Papers/arxiv_2509_08600/QutritEmbedding.lean`.

## Main declarations

1. **Example 1 keys, support, multiplication table, and Hamiltonian:**
   `key123`, `key231`, `key312`, `exampleOneSupport`, `isPauliComposeClosed_exampleOneSupport`,
   `pauliOp_key123_mul_key312`, `pauliOp_key231_mul_key123`, `pauliOp_key312_mul_key231`,
   `pairwise_anticomm_exampleOneSupport`, `exampleOneKeyEquiv`, `exampleOneCoeff`,
   `exampleOneHamiltonian`, `card_filter_exampleOneHamiltonian_ne_zero`.
2. **Explicit `4 × 4` linear system and determinant:**
   `exampleOneSystemMatrix`, `sub_pauliAlgoMatrix_exampleOne`,
   `exampleOneSystemMatrix_mulVec_iff`, `exampleOneSystemMatrix_det`.
3. **Spectrum and explicit resolvent:**
   `exampleOneNorm`, `pauliCoeffNorm_exampleOneCoeff`, `mem_spectrum_exampleOneHamiltonian_iff`,
   `spectrumFinset_exampleOneHamiltonian`, `exampleOneSystemMatrix_mulVec_resolvent`,
   `resolvent_pauliAlgoMatrix_exampleOne_col_zero`, `resolvent_exampleOneHamiltonian_eq`.
4. **Residue computation, matrix exponential, and unitary dynamics:**
   `exp_exampleOneHamiltonian_via_residue`, `unitaryDynamicsMat_exampleOneHamiltonian`,
   `exp_neg_I_exampleOneHamiltonian_timeDep`, `exp_exampleOneHamiltonian_eq_anticomm_formula`.
-/

@[expose] public section

namespace Papers.arxiv_2509_08600

open QuantumInformation Filter Topology
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Example 1 Keys, Support, Multiplication Table, and Hamiltonian -/

section ExampleOneHamiltonian

/-- Three-qubit Pauli string `123` (`X ⊗ Y ⊗ Z`). -/
def key123 : PauliKey 3 := ![1, 2, 3]

/-- Definitional equation for `key123`. -/
theorem key123_def : key123 = ![1, 2, 3] := rfl

/-- Three-qubit Pauli string `231` (`Y ⊗ Z ⊗ X`). -/
def key231 : PauliKey 3 := ![2, 3, 1]

/-- Definitional equation for `key231`. -/
theorem key231_def : key231 = ![2, 3, 1] := rfl

/-- Three-qubit Pauli string `312` (`Z ⊗ X ⊗ Y`). -/
def key312 : PauliKey 3 := ![3, 1, 2]

/-- Definitional equation for `key312`. -/
theorem key312_def : key312 = ![3, 1, 2] := rfl

private lemma zero_ne_key123 : (0 : PauliKey 3) ≠ key123 := by decide
private lemma zero_ne_key231 : (0 : PauliKey 3) ≠ key231 := by decide
private lemma zero_ne_key312 : (0 : PauliKey 3) ≠ key312 := by decide
private lemma key231_ne_key123 : key231 ≠ key123 := by decide
private lemma key312_ne_key123 : key312 ≠ key123 := by decide
private lemma key312_ne_key231 : key312 ≠ key231 := by decide

/-- Support $\mathcal{T} = \{123, 231, 312\}$ of the three-qubit Hamiltonian $\hat{H}_1$. -/
def exampleOneSupport : Finset (PauliKey 3) := {key123, key231, key312}

/-- Definitional equation for `exampleOneSupport`. -/
theorem exampleOneSupport_def : exampleOneSupport = {key123, key231, key312} := rfl

/-- Membership characterization for `exampleOneSupport`. -/
@[simp]
theorem mem_exampleOneSupport_iff (K : PauliKey 3) :
    K ∈ exampleOneSupport ↔ K = key123 ∨ K = key231 ∨ K = key312 := by
  simp [exampleOneSupport_def]

/-- The support of $\hat{H}_1$ has cardinality $\tau = 3$. -/
theorem exampleOneSupport_card : exampleOneSupport.card = 3 := by decide

/-- The identity key `0` does not belong to `exampleOneSupport`. -/
theorem zero_notMem_exampleOneSupport : (0 : PauliKey 3) ∉ exampleOneSupport := by decide

/-- Pauli composition `key123 * key312 = key231`. -/
@[simp] theorem pauliCompose_key123_key312 : pauliCompose key123 key312 = key231 := by decide

/-- Pauli composition `key312 * key123 = key231`. -/
@[simp] theorem pauliCompose_key312_key123 : pauliCompose key312 key123 = key231 := by decide

/-- Pauli composition `key231 * key123 = key312`. -/
@[simp] theorem pauliCompose_key231_key123 : pauliCompose key231 key123 = key312 := by decide

/-- Pauli composition `key123 * key231 = key312`. -/
@[simp] theorem pauliCompose_key123_key231 : pauliCompose key123 key231 = key312 := by decide

/-- Pauli composition `key312 * key231 = key123`. -/
@[simp] theorem pauliCompose_key312_key231 : pauliCompose key312 key231 = key123 := by decide

/-- Pauli composition `key231 * key312 = key123`. -/
@[simp] theorem pauliCompose_key231_key312 : pauliCompose key231 key312 = key123 := by decide

/-- `exampleOneSupport` is closed under Pauli string composition. -/
theorem isPauliComposeClosed_exampleOneSupport : IsPauliComposeClosed exampleOneSupport := by
  intro K hK L hL
  rw [mem_exampleOneSupport_iff] at hK hL
  rcases hK with rfl | rfl | rfl <;> rcases hL with rfl | rfl | rfl <;> simp

private lemma pauliMulPhaseKey_key123_key312 : pauliMulPhaseKey key123 key312 = 1 := by decide
private lemma pauliMulPhaseKey_key231_key123 : pauliMulPhaseKey key231 key123 = 1 := by decide
private lemma pauliMulPhaseKey_key312_key231 : pauliMulPhaseKey key312 key231 = 1 := by decide
private lemma pauliMulPhaseKey_key312_key123 : pauliMulPhaseKey key312 key123 = 3 := by decide
private lemma pauliMulPhaseKey_key123_key231 : pauliMulPhaseKey key123 key231 = 3 := by decide
private lemma pauliMulPhaseKey_key231_key312 : pauliMulPhaseKey key231 key312 = 3 := by decide

/-- Phase coefficient $S(123, 312) = i$. -/
@[simp] theorem pauliPhaseCoeff_key123_key312 : pauliPhaseCoeff key123 key312 = Complex.I := by
  rw [pauliPhaseCoeff_def, pauliMulPhaseKey_key123_key312, pauliPhase_one]

/-- Phase coefficient $S(231, 123) = i$. -/
@[simp] theorem pauliPhaseCoeff_key231_key123 : pauliPhaseCoeff key231 key123 = Complex.I := by
  rw [pauliPhaseCoeff_def, pauliMulPhaseKey_key231_key123, pauliPhase_one]

/-- Phase coefficient $S(312, 231) = i$. -/
@[simp] theorem pauliPhaseCoeff_key312_key231 : pauliPhaseCoeff key312 key231 = Complex.I := by
  rw [pauliPhaseCoeff_def, pauliMulPhaseKey_key312_key231, pauliPhase_one]

/-- Phase coefficient $S(312, 123) = -i$. -/
@[simp] theorem pauliPhaseCoeff_key312_key123 : pauliPhaseCoeff key312 key123 = -Complex.I := by
  rw [pauliPhaseCoeff_def, pauliMulPhaseKey_key312_key123, pauliPhase_three]

/-- Phase coefficient $S(123, 231) = -i$. -/
@[simp] theorem pauliPhaseCoeff_key123_key231 : pauliPhaseCoeff key123 key231 = -Complex.I := by
  rw [pauliPhaseCoeff_def, pauliMulPhaseKey_key123_key231, pauliPhase_three]

/-- Phase coefficient $S(231, 312) = -i$. -/
@[simp] theorem pauliPhaseCoeff_key231_key312 : pauliPhaseCoeff key231 key312 = -Complex.I := by
  rw [pauliPhaseCoeff_def, pauliMulPhaseKey_key231_key312, pauliPhase_three]

/-- Exact Pauli multiplication identity $\hat{\sigma}_{123}\hat{\sigma}_{312} =
i\hat{\sigma}_{231}$. -/
theorem pauliOp_key123_mul_key312 :
    pauliOp key123 * pauliOp key312 = Complex.I • pauliOp key231 := by
  rw [pauliOp_mul, pauliPhaseCoeff_key123_key312, pauliCompose_key123_key312]

/-- Exact Pauli multiplication identity $\hat{\sigma}_{231}\hat{\sigma}_{123} =
i\hat{\sigma}_{312}$. -/
theorem pauliOp_key231_mul_key123 :
    pauliOp key231 * pauliOp key123 = Complex.I • pauliOp key312 := by
  rw [pauliOp_mul, pauliPhaseCoeff_key231_key123, pauliCompose_key231_key123]

/-- Exact Pauli multiplication identity $\hat{\sigma}_{312}\hat{\sigma}_{231} =
i\hat{\sigma}_{123}$. -/
theorem pauliOp_key312_mul_key231 :
    pauliOp key312 * pauliOp key231 = Complex.I • pauliOp key123 := by
  rw [pauliOp_mul, pauliPhaseCoeff_key312_key231, pauliCompose_key312_key231]

/-- Distinct Pauli operators in `exampleOneSupport` pairwise anticommute. -/
theorem pairwise_anticomm_exampleOneSupport :
    ∀ K ∈ exampleOneSupport, ∀ L ∈ exampleOneSupport, K ≠ L →
      pauliOp K * pauliOp L + pauliOp L * pauliOp K = 0 := by
  intro K hK L hL hKL
  rw [mem_exampleOneSupport_iff] at hK hL
  rcases hK with rfl | rfl | rfl <;> rcases hL with rfl | rfl | rfl <;>
    first | exact absurd rfl hKL | simp [pauliOp_mul, neg_smul]

/-- Ordered enumeration $\mathcal{T} = \{123, 231, 312\}$ of `exampleOneSupport`. -/
def exampleOneKeyEquiv : Fin 3 ≃ { K : PauliKey 3 // K ∈ exampleOneSupport } where
  toFun i := match i with
    | ⟨0, _⟩ => ⟨key123, by simp⟩
    | ⟨1, _⟩ => ⟨key231, by simp⟩
    | ⟨2, _⟩ => ⟨key312, by simp⟩
  invFun K :=
    if K.1 = key123 then 0 else if K.1 = key231 then 1 else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv K := by
    rcases K with ⟨K, hK⟩
    rw [mem_exampleOneSupport_iff] at hK
    rcases hK with rfl | rfl | rfl <;>
      simp [key231_ne_key123, key312_ne_key123, key312_ne_key231]

/-- First enumerated key of `exampleOneKeyEquiv` is `key123`. -/
@[simp] theorem exampleOneKeyEquiv_zero : (exampleOneKeyEquiv 0).1 = key123 := rfl

/-- Second enumerated key of `exampleOneKeyEquiv` is `key231`. -/
@[simp] theorem exampleOneKeyEquiv_one : (exampleOneKeyEquiv 1).1 = key231 := rfl

/-- Third enumerated key of `exampleOneKeyEquiv` is `key312`. -/
@[simp] theorem exampleOneKeyEquiv_two : (exampleOneKeyEquiv 2).1 = key312 := rfl

/-- Coefficient map $K \mapsto h_K$ for $\hat{H}_1 = a\hat{\sigma}_{123} + b\hat{\sigma}_{231}
+ c\hat{\sigma}_{312}$. -/
def exampleOneCoeff (a b c : ℝ) (K : PauliKey 3) : ℝ :=
  if K = key123 then a else if K = key231 then b else if K = key312 then c else 0

/-- Definitional equation for `exampleOneCoeff`. -/
theorem exampleOneCoeff_def (a b c : ℝ) (K : PauliKey 3) :
    exampleOneCoeff a b c K =
      if K = key123 then a else if K = key231 then b else if K = key312 then c else 0 := rfl

/-- Value of `exampleOneCoeff` at `key123`. -/
@[simp] theorem exampleOneCoeff_key123 (a b c : ℝ) : exampleOneCoeff a b c key123 = a := by
  simp [exampleOneCoeff_def]

/-- Value of `exampleOneCoeff` at `key231`. -/
@[simp] theorem exampleOneCoeff_key231 (a b c : ℝ) : exampleOneCoeff a b c key231 = b := by
  simp [exampleOneCoeff_def, key231_ne_key123]

/-- Value of `exampleOneCoeff` at `key312`. -/
@[simp] theorem exampleOneCoeff_key312 (a b c : ℝ) : exampleOneCoeff a b c key312 = c := by
  simp [exampleOneCoeff_def, key312_ne_key123, key312_ne_key231]

/-- Value of `exampleOneCoeff` at `0`. -/
@[simp] theorem exampleOneCoeff_zero (a b c : ℝ) : exampleOneCoeff a b c 0 = 0 := by
  simp [exampleOneCoeff_def, zero_ne_key123, zero_ne_key231, zero_ne_key312]

/-- The three-qubit Hamiltonian $\hat{H}_1 = a\hat{\sigma}_{123} + b\hat{\sigma}_{231} +
c\hat{\sigma}_{312}$. -/
noncomputable def exampleOneHamiltonian (a b c : ℝ) :
    Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  pauliHamiltonian exampleOneSupport (exampleOneCoeff a b c)

/-- Definitional equation for `exampleOneHamiltonian`. -/
theorem exampleOneHamiltonian_def (a b c : ℝ) :
    exampleOneHamiltonian a b c =
      pauliHamiltonian exampleOneSupport (exampleOneCoeff a b c) := rfl

/-- Explicit Pauli expansion $\hat{H}_1 = a\hat{\sigma}_{123} + b\hat{\sigma}_{231} +
c\hat{\sigma}_{312}$. -/
theorem exampleOneHamiltonian_eq (a b c : ℝ) :
    exampleOneHamiltonian a b c =
      (a : ℂ) • pauliOp key123 + (b : ℂ) • pauliOp key231 + (c : ℂ) • pauliOp key312 := by
  rw [exampleOneHamiltonian_def, pauliHamiltonian_def, exampleOneSupport_def]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [add_assoc]

/-- The Hamiltonian $\hat{H}_1$ is Hermitian. -/
theorem exampleOneHamiltonian_isHermitian (a b c : ℝ) :
    (exampleOneHamiltonian a b c).IsHermitian :=
  pauliHamiltonian_isHermitian exampleOneSupport (exampleOneCoeff a b c)

/-- The Hamiltonian $\hat{H}_1$ is traceless. -/
theorem exampleOneHamiltonian_trace (a b c : ℝ) :
    (exampleOneHamiltonian a b c).trace = 0 :=
  pauliHamiltonian_trace_eq_zero zero_notMem_exampleOneSupport (exampleOneCoeff a b c)

private def flip01 (r : Fin 3 → Bool) : Fin 3 → Bool := ![!r 0, !r 1, r 2]
private def flip02 (r : Fin 3 → Bool) : Fin 3 → Bool := ![!r 0, r 1, !r 2]
private def flip12 (r : Fin 3 → Bool) : Fin 3 → Bool := ![r 0, !r 1, !r 2]

private lemma pauliSingle1_ne_zero_iff (u v : Bool) :
    pauliSingleMat 1 (finTwoEquiv.symm u) (finTwoEquiv.symm v) ≠ 0 ↔ v = !u := by
  cases u <;> cases v <;> simp [finTwoEquiv]

private lemma pauliSingle2_ne_zero_iff (u v : Bool) :
    pauliSingleMat 2 (finTwoEquiv.symm u) (finTwoEquiv.symm v) ≠ 0 ↔ v = !u := by
  cases u <;> cases v <;> simp [finTwoEquiv]

private lemma pauliSingle3_ne_zero_iff (u v : Bool) :
    pauliSingleMat 3 (finTwoEquiv.symm u) (finTwoEquiv.symm v) ≠ 0 ↔ v = u := by
  cases u <;> cases v <;> simp [finTwoEquiv]

private lemma pauliOp_key123_ne_zero_iff (r s : Fin 3 → Bool) :
    pauliOp key123 r s ≠ 0 ↔ s = flip01 r := by
  rw [pauliOp_entry, Fin.prod_univ_three]
  simp only [key123_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_ne_zero_iff, mul_ne_zero_iff, pauliSingle1_ne_zero_iff, pauliSingle2_ne_zero_iff,
    pauliSingle3_ne_zero_iff]
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [flip01, h0, h1, h2],
    fun hs ↦ by subst hs; simp [flip01]⟩

private lemma pauliOp_key231_ne_zero_iff (r s : Fin 3 → Bool) :
    pauliOp key231 r s ≠ 0 ↔ s = flip02 r := by
  rw [pauliOp_entry, Fin.prod_univ_three]
  simp only [key231_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_ne_zero_iff, mul_ne_zero_iff, pauliSingle2_ne_zero_iff, pauliSingle3_ne_zero_iff,
    pauliSingle1_ne_zero_iff]
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [flip02, h0, h1, h2],
    fun hs ↦ by subst hs; simp [flip02]⟩

private lemma pauliOp_key312_ne_zero_iff (r s : Fin 3 → Bool) :
    pauliOp key312 r s ≠ 0 ↔ s = flip12 r := by
  rw [pauliOp_entry, Fin.prod_univ_three]
  simp only [key312_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_ne_zero_iff, mul_ne_zero_iff, pauliSingle3_ne_zero_iff, pauliSingle1_ne_zero_iff,
    pauliSingle2_ne_zero_iff]
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [flip12, h0, h1, h2],
    fun hs ↦ by subst hs; simp [flip12]⟩

private lemma flip01_ne_flip02 (r : Fin 3 → Bool) : flip01 r ≠ flip02 r := fun h ↦
  Bool.not_ne_self (r 1) (by simpa [flip01, flip02] using congrFun h 1)

private lemma flip01_ne_flip12 (r : Fin 3 → Bool) : flip01 r ≠ flip12 r := fun h ↦
  Bool.not_ne_self (r 0) (by simpa [flip01, flip12] using congrFun h 0)

private lemma flip02_ne_flip12 (r : Fin 3 → Bool) : flip02 r ≠ flip12 r := fun h ↦
  Bool.not_ne_self (r 0) (by simpa [flip02, flip12] using congrFun h 0)

private lemma card_graph_flip (f : (Fin 3 → Bool) → (Fin 3 → Bool)) :
    (Finset.univ.image fun r : Fin 3 → Bool ↦ (r, f r)).card = 8 := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- Computational-basis sparsity: when `a ≠ 0`, `b ≠ 0`, and `c ≠ 0`, $\hat{H}_1$ has exactly
24 nonzero entries in the computational basis $\{\ket{ijk}\bra{pqr}\}$. -/
theorem card_filter_exampleOneHamiltonian_ne_zero (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (Finset.univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦
      exampleOneHamiltonian a b c p.1 p.2 ≠ 0).card = 24 := by
  classical
  let S1 : Finset ((Fin 3 → Bool) × (Fin 3 → Bool)) := Finset.univ.image fun r ↦ (r, flip01 r)
  let S2 : Finset ((Fin 3 → Bool) × (Fin 3 → Bool)) := Finset.univ.image fun r ↦ (r, flip02 r)
  let S3 : Finset ((Fin 3 → Bool) × (Fin 3 → Bool)) := Finset.univ.image fun r ↦ (r, flip12 r)
  have hmem : ∀ p : (Fin 3 → Bool) × (Fin 3 → Bool),
      exampleOneHamiltonian a b c p.1 p.2 ≠ 0 ↔ p ∈ S1 ∪ S2 ∪ S3 := by
    rintro ⟨r, s⟩
    rw [exampleOneHamiltonian_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, S1, S2, S3]
    constructor
    · intro hne
      by_cases h1 : s = flip01 r
      · exact Or.inl (Or.inl ⟨r, rfl, h1.symm⟩)
      · by_cases h2 : s = flip02 r
        · exact Or.inl (Or.inr ⟨r, rfl, h2.symm⟩)
        · by_cases h3 : s = flip12 r
          · exact Or.inr ⟨r, rfl, h3.symm⟩
          · have h1z : pauliOp key123 r s = 0 :=
              not_not.mp ((pauliOp_key123_ne_zero_iff r s).not.mpr h1)
            have h2z : pauliOp key231 r s = 0 :=
              not_not.mp ((pauliOp_key231_ne_zero_iff r s).not.mpr h2)
            have h3z : pauliOp key312 r s = 0 :=
              not_not.mp ((pauliOp_key312_ne_zero_iff r s).not.mpr h3)
            simp [h1z, h2z, h3z] at hne
    · rintro ((⟨r', rfl, hs⟩ | ⟨r', rfl, hs⟩) | ⟨r', rfl, hs⟩) <;> subst hs
      · simp [(pauliOp_key123_ne_zero_iff r' _).mpr rfl,
          not_not.mp ((pauliOp_key231_ne_zero_iff r' _).not.mpr (flip01_ne_flip02 r')),
          not_not.mp ((pauliOp_key312_ne_zero_iff r' _).not.mpr (flip01_ne_flip12 r')), ha]
      · simp [not_not.mp ((pauliOp_key123_ne_zero_iff r' _).not.mpr (flip01_ne_flip02 r').symm),
          (pauliOp_key231_ne_zero_iff r' _).mpr rfl,
          not_not.mp ((pauliOp_key312_ne_zero_iff r' _).not.mpr (flip02_ne_flip12 r')), hb]
      · simp [not_not.mp ((pauliOp_key123_ne_zero_iff r' _).not.mpr (flip01_ne_flip12 r').symm),
          not_not.mp ((pauliOp_key231_ne_zero_iff r' _).not.mpr (flip02_ne_flip12 r').symm),
          (pauliOp_key312_ne_zero_iff r' _).mpr rfl, hc]
  have hset : (Finset.univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦
      exampleOneHamiltonian a b c p.1 p.2 ≠ 0) = S1 ∪ S2 ∪ S3 := by
    ext p; simp [hmem p]
  have hdisj : ∀ f g : (Fin 3 → Bool) → (Fin 3 → Bool), (∀ r, f r ≠ g r) →
      Disjoint (Finset.univ.image fun r ↦ (r, f r))
        (Finset.univ.image fun r ↦ (r, g r)) := fun f g hfg ↦
    Finset.disjoint_left.mpr fun p hpf hpg ↦ by
      obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hpf
      obtain ⟨r2, _, h⟩ := Finset.mem_image.mp hpg
      rcases Prod.mk.inj h with ⟨hr, hs⟩
      exact hfg r2 (hr.symm ▸ hs.symm)
  have hd12 : Disjoint S1 S2 := hdisj flip01 flip02 flip01_ne_flip02
  have hd13 : Disjoint S1 S3 := hdisj flip01 flip12 flip01_ne_flip12
  have hd23 : Disjoint S2 S3 := hdisj flip02 flip12 flip02_ne_flip12
  rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12, card_graph_flip flip01, card_graph_flip flip02,
    card_graph_flip flip12]

end ExampleOneHamiltonian

/-! ### 2. Explicit `4 × 4` Linear System and Determinant -/

section LinearSystem

/-- The explicit $4 \times 4$ matrix $zI - A$ for $\hat{H}_1$. -/
def exampleOneSystemMatrix (z : ℂ) (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦ match i, j with
    | 0, 0 => z
    | 0, 1 => -(a : ℂ)
    | 0, 2 => -(b : ℂ)
    | 0, 3 => -(c : ℂ)
    | 1, 0 => -(a : ℂ)
    | 1, 1 => z
    | 1, 2 => Complex.I * (c : ℂ)
    | 1, 3 => -Complex.I * (b : ℂ)
    | 2, 0 => -(b : ℂ)
    | 2, 1 => -Complex.I * (c : ℂ)
    | 2, 2 => z
    | 2, 3 => Complex.I * (a : ℂ)
    | 3, 0 => -(c : ℂ)
    | 3, 1 => Complex.I * (b : ℂ)
    | 3, 2 => -Complex.I * (a : ℂ)
    | 3, 3 => z

/-- Definitional equation for `exampleOneSystemMatrix`. -/
theorem exampleOneSystemMatrix_def (z : ℂ) (a b c : ℝ) (i j : Fin 4) :
    exampleOneSystemMatrix z a b c i j = match i, j with
      | 0, 0 => z
      | 0, 1 => -(a : ℂ)
      | 0, 2 => -(b : ℂ)
      | 0, 3 => -(c : ℂ)
      | 1, 0 => -(a : ℂ)
      | 1, 1 => z
      | 1, 2 => Complex.I * (c : ℂ)
      | 1, 3 => -Complex.I * (b : ℂ)
      | 2, 0 => -(b : ℂ)
      | 2, 1 => -Complex.I * (c : ℂ)
      | 2, 2 => z
      | 2, 3 => Complex.I * (a : ℂ)
      | 3, 0 => -(c : ℂ)
      | 3, 1 => Complex.I * (b : ℂ)
      | 3, 2 => -Complex.I * (a : ℂ)
      | 3, 3 => z := rfl

/-- Identification of $zI - A$ from `pauliAlgoMatrix` with `exampleOneSystemMatrix`. -/
theorem sub_pauliAlgoMatrix_exampleOne (z : ℂ) (a b c : ℝ) :
    z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv =
      exampleOneSystemMatrix z a b c := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    pauliAlgoMatrix_apply]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      rw [pauliAlgoKey_zero, pauliAlgoCoeff_self zero_notMem_exampleOneSupport]
      simp [exampleOneSystemMatrix_def]
    | succ j =>
      rw [pauliAlgoKey_zero, pauliAlgoKey_succ,
        pauliAlgoCoeff_zero_right _ (exampleOneKeyEquiv j).2]
      fin_cases j <;> simp [exampleOneSystemMatrix_def]
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [pauliAlgoKey_zero, pauliAlgoKey_succ,
        pauliAlgoCoeff_zero_left _ (exampleOneKeyEquiv i).2]
      fin_cases i <;> simp [exampleOneSystemMatrix_def]
    | succ j =>
      by_cases hij : i = j
      · subst hij
        rw [pauliAlgoCoeff_self zero_notMem_exampleOneSupport]
        fin_cases i <;> simp [exampleOneSystemMatrix_def]
      · have hne : (exampleOneKeyEquiv j).1 ≠ (exampleOneKeyEquiv i).1 :=
          fun h ↦ hij (exampleOneKeyEquiv.injective (Subtype.ext h)).symm
        rw [pauliAlgoKey_succ, pauliAlgoKey_succ,
          pauliAlgoCoeff_eq_single isPauliComposeClosed_exampleOneSupport _
            (exampleOneKeyEquiv j).2 (exampleOneKeyEquiv i).2 hne]
        fin_cases i <;> fin_cases j
        all_goals
          first
          | exact absurd rfl hij
          | (simp [exampleOneSystemMatrix_def]; ring)

/-- The explicit four scalar linear equations for $(zI - A)(\chi, \alpha, \beta', \gamma)^\top =
(1, 0, 0, 0)^\top$. -/
theorem exampleOneSystemMatrix_mulVec_iff (z : ℂ) (a b c : ℝ) (χ α β' γ : ℂ) :
    exampleOneSystemMatrix z a b c *ᵥ ![χ, α, β', γ] = ![1, 0, 0, 0] ↔
      z * χ - (a : ℂ) * α - (b : ℂ) * β' - (c : ℂ) * γ = 1 ∧
      -(a : ℂ) * χ + z * α + Complex.I * (c : ℂ) * β' - Complex.I * (b : ℂ) * γ = 0 ∧
      -(b : ℂ) * χ - Complex.I * (c : ℂ) * α + z * β' + Complex.I * (a : ℂ) * γ = 0 ∧
      -(c : ℂ) * χ + Complex.I * (b : ℂ) * α - Complex.I * (a : ℂ) * β' + z * γ = 0 := by
  have hrow : ∀ i : Fin 4, (exampleOneSystemMatrix z a b c *ᵥ ![χ, α, β', γ]) i =
      match i with
      | 0 => z * χ - (a : ℂ) * α - (b : ℂ) * β' - (c : ℂ) * γ
      | 1 => -(a : ℂ) * χ + z * α + Complex.I * (c : ℂ) * β' - Complex.I * (b : ℂ) * γ
      | 2 => -(b : ℂ) * χ - Complex.I * (c : ℂ) * α + z * β' + Complex.I * (a : ℂ) * γ
      | 3 => -(c : ℂ) * χ + Complex.I * (b : ℂ) * α - Complex.I * (a : ℂ) * β' + z * γ := by
    intro i; match i with
    | 0 | 1 | 2 | 3 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, exampleOneSystemMatrix_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
  rw [funext_iff]
  constructor
  · intro h
    exact ⟨by simpa [hrow 0] using h 0, by simpa [hrow 1] using h 1,
      by simpa [hrow 2] using h 2, by simpa [hrow 3] using h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    match i with
    | 0 => simpa [hrow 0] using h0
    | 1 => simpa [hrow 1] using h1
    | 2 => simpa [hrow 2] using h2
    | 3 => simpa [hrow 3] using h3

/-- Determinant of the $4 \times 4$ linear system matrix:
$\det(zI - A) = (z^2 - (a^2 + b^2 + c^2))^2$. -/
theorem exampleOneSystemMatrix_det (z : ℂ) (a b c : ℝ) :
    (exampleOneSystemMatrix z a b c).det =
      (z ^ 2 - ((a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2)) ^ 2 := by
  have hsa : (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧
      (0 : Fin 4).succAbove 2 = 3 ∧ (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧
      (1 : Fin 4).succAbove 2 = 3 ∧ (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧
      (2 : Fin 4).succAbove 2 = 3 ∧ (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
      (3 : Fin 4).succAbove 2 = 2 ∧ (Fin.succ (2 : Fin 3) : Fin 4) = 3 ∧
      ((0 : Fin 4) : ℕ) = 0 ∧ ((1 : Fin 4) : ℕ) = 1 ∧ ((2 : Fin 4) : ℕ) = 2 ∧
      ((3 : Fin 4) : ℕ) = 3 := by decide
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, exampleOneSystemMatrix_def,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsa]
  ring_nf
  simp only [Complex.I_sq]
  ring

end LinearSystem

/-! ### 3. Spectrum and Explicit Resolvent of $\hat{H}_1$ -/

section SpectrumAndResolvent

/-- The Euclidean coefficient norm $p = \sqrt{a^2 + b^2 + c^2}$ for $\hat{H}_1$. -/
noncomputable def exampleOneNorm (a b c : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)

/-- Definitional equation for `exampleOneNorm`. -/
theorem exampleOneNorm_def (a b c : ℝ) :
    exampleOneNorm a b c = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := rfl

/-- `exampleOneNorm a b c` is nonnegative. -/
theorem exampleOneNorm_nonneg (a b c : ℝ) : 0 ≤ exampleOneNorm a b c :=
  Real.sqrt_nonneg _

/-- Squared norm identity $p^2 = a^2 + b^2 + c^2$ in $\mathbb{R}$. -/
theorem exampleOneNorm_sq (a b c : ℝ) :
    exampleOneNorm a b c ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Squared norm identity $p^2 = a^2 + b^2 + c^2$ in $\mathbb{C}$. -/
theorem exampleOneNorm_cast_sq (a b c : ℝ) :
    (exampleOneNorm a b c : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2 := by
  exact_mod_cast exampleOneNorm_sq a b c

/-- Coincidence with `pauliCoeffNorm` on `exampleOneSupport`. -/
theorem pauliCoeffNorm_exampleOneCoeff (a b c : ℝ) :
    pauliCoeffNorm exampleOneSupport (exampleOneCoeff a b c) = exampleOneNorm a b c := by
  have h1 : 0 ≤ pauliCoeffNorm exampleOneSupport (exampleOneCoeff a b c) := Real.sqrt_nonneg _
  have hsq : pauliCoeffNorm exampleOneSupport (exampleOneCoeff a b c) ^ 2 =
      exampleOneNorm a b c ^ 2 := by
    rw [pauliCoeffNorm_sq, exampleOneNorm_sq, exampleOneSupport_def,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [add_assoc]
  exact (sq_eq_sq₀ h1 (exampleOneNorm_nonneg a b c)).mp hsq

/-- Spectrum of $\hat{H}_1$: $z \in \mathrm{Sp}(\hat{H}_1) \iff z^2 = p^2$. -/
theorem mem_spectrum_exampleOneHamiltonian_iff (a b c : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (exampleOneHamiltonian a b c) ↔ z ^ 2 = (exampleOneNorm a b c : ℂ) ^ 2 := by
  rw [exampleOneHamiltonian_def,
    mem_spectrum_pauliHamiltonian_iff_det_eq_zero zero_notMem_exampleOneSupport
      isPauliComposeClosed_exampleOneSupport (exampleOneCoeff a b c) exampleOneKeyEquiv z,
    sub_pauliAlgoMatrix_exampleOne, exampleOneSystemMatrix_det,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0), sub_eq_zero, exampleOneNorm_cast_sq]

/-- Resolvent set of $\hat{H}_1$: $z \in \rho(\hat{H}_1) \iff z^2 \ne p^2$. -/
theorem mem_resolventSet_exampleOneHamiltonian_iff (a b c : ℝ) (z : ℂ) :
    z ∈ _root_.resolventSet ℂ (exampleOneHamiltonian a b c) ↔
      z ^ 2 ≠ (exampleOneNorm a b c : ℂ) ^ 2 := by
  rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff,
    mem_spectrum_exampleOneHamiltonian_iff]

/-- Exact spectral finset of $\hat{H}_1$: `{0}` if $p = 0$, and `{(p : ℂ), -(p : ℂ)}` if
$p \ne 0$. -/
theorem spectrumFinset_exampleOneHamiltonian (a b c : ℝ) :
    spectrumFinset (exampleOneHamiltonian a b c) =
      if exampleOneNorm a b c = 0 then {0}
      else {(exampleOneNorm a b c : ℂ), -(exampleOneNorm a b c : ℂ)} := by
  ext z
  rw [mem_spectrumFinset_iff, mem_spectrum_exampleOneHamiltonian_iff]
  split_ifs with hp
  · simp [hp]
  · simp [sq_eq_sq_iff_eq_or_eq_neg]

/-- Explicit solution vector of the $4 \times 4$ linear system outside the spectrum. -/
theorem exampleOneSystemMatrix_mulVec_resolvent (a b c : ℝ) {z : ℂ}
    (hz : z ^ 2 ≠ (exampleOneNorm a b c : ℂ) ^ 2) :
    let d := z ^ 2 - (exampleOneNorm a b c : ℂ) ^ 2
    exampleOneSystemMatrix z a b c *ᵥ ![z / d, (a : ℂ) / d, (b : ℂ) / d, (c : ℂ) / d] =
      Pi.single 0 1 := by
  intro d
  have hd : d ≠ 0 := sub_ne_zero.mpr hz
  have hp1 : (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) = ![1, 0, 0, 0] := by
    ext i; fin_cases i <;> simp
  rw [hp1, exampleOneSystemMatrix_mulVec_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hd]
    calc z ^ 2 - (a : ℂ) ^ 2 - (b : ℂ) ^ 2 - (c : ℂ) ^ 2
        = z ^ 2 - ((a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2) := by ring
      _ = d := by rw [← exampleOneNorm_cast_sq a b c]
  · field_simp [hd]; ring
  · field_simp [hd]; ring
  · field_simp [hd]; ring

/-- Explicit first column of `_root_.resolvent (pauliAlgoMatrix ...)` for all `z : ℂ`. -/
theorem resolvent_pauliAlgoMatrix_exampleOne_col_zero (a b c : ℝ) (z : ℂ) :
    let d := z ^ 2 - (exampleOneNorm a b c : ℂ) ^ 2
    _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z 0 0 =
        z / d ∧
      _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z 1 0 =
        (a : ℂ) / d ∧
      _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z 2 0 =
        (b : ℂ) / d ∧
      _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z 3 0 =
        (c : ℂ) / d := by
  intro d
  by_cases hz : z ^ 2 = (exampleOneNorm a b c : ℂ) ^ 2
  · have hd0 : d = 0 := sub_eq_zero.mpr hz
    have hdet : (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv).det = 0 := by
      rw [sub_pauliAlgoMatrix_exampleOne, exampleOneSystemMatrix_det,
        ← exampleOneNorm_cast_sq a b c, show z ^ 2 - (exampleOneNorm a b c : ℂ) ^ 2 = d from rfl,
        hd0, zero_pow (by norm_num)]
    simp only [resolvent_pauliAlgoMatrix_apply_zero, hdet, div_zero, hd0, and_self]
  · have hmul : (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) *ᵥ
        ![z / d, (a : ℂ) / d, (b : ℂ) / d, (c : ℂ) / d] = Pi.single 0 1 := by
      rw [sub_pauliAlgoMatrix_exampleOne]
      exact exampleOneSystemMatrix_mulVec_resolvent a b c hz
    have hres := (resolvent_pauliHamiltonian_eq_of_mulVec zero_notMem_exampleOneSupport
      isPauliComposeClosed_exampleOneSupport (exampleOneCoeff a b c) exampleOneKeyEquiv hmul).2.2
    refine ⟨(hres 0).symm, (hres 1).symm, (hres 2).symm, (hres 3).symm⟩

/-- Explicit Pauli expansion of the resolvent $(z\hat{\sigma}_{000} - \hat{H}_1)^{-1}$ for all
`z : ℂ`. -/
theorem resolvent_exampleOneHamiltonian_eq (a b c : ℝ) (z : ℂ) :
    let d := z ^ 2 - (exampleOneNorm a b c : ℂ) ^ 2
    _root_.resolvent (exampleOneHamiltonian a b c) z =
      (z / d) • pauliOp 0 + ((a : ℂ) / d) • pauliOp key123 +
        ((b : ℂ) / d) • pauliOp key231 + ((c : ℂ) / d) • pauliOp key312 := by
  intro d
  by_cases hz : z ^ 2 = (exampleOneNorm a b c : ℂ) ^ 2
  · have hd0 : d = 0 := sub_eq_zero.mpr hz
    have hdet : (z • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) -
        exampleOneHamiltonian a b c).det = 0 :=
      (mem_spectrum_iff_det_eq_zero (exampleOneHamiltonian a b c) z).mp
        ((mem_spectrum_exampleOneHamiltonian_iff a b c z).mpr hz)
    rw [resolvent_eq_det_inv_smul_adjugate, hdet, inv_zero, zero_smul]
    simp [hd0]
  · have hmul : (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) *ᵥ
        ![z / d, (a : ℂ) / d, (b : ℂ) / d, (c : ℂ) / d] = Pi.single 0 1 := by
      rw [sub_pauliAlgoMatrix_exampleOne]
      exact exampleOneSystemMatrix_mulVec_resolvent a b c hz
    have hres := (resolvent_pauliHamiltonian_eq_of_mulVec zero_notMem_exampleOneSupport
      isPauliComposeClosed_exampleOneSupport (exampleOneCoeff a b c) exampleOneKeyEquiv hmul).2.1
    rw [exampleOneHamiltonian_def, hres, Fin.sum_univ_four, pauliAlgoKey_zero]
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
      show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
      pauliAlgoKey_succ, pauliAlgoKey_succ, pauliAlgoKey_succ,
      exampleOneKeyEquiv_zero, exampleOneKeyEquiv_one, exampleOneKeyEquiv_two]
    simp [add_assoc]

end SpectrumAndResolvent

/-! ### 4. Residue Computation, Matrix Exponential, and Unitary Dynamics -/

section ResidueAndExponential

private lemma hasDerivAt_sq_sub_const (c s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ z ^ 2 - c) (2 * s) s := by
  simpa using (hasDerivAt_pow 2 s).sub_const c

private lemma residue_exp_mul_div_sq_sub_sum (a b c : ℝ) (hp : exampleOneNorm a b c ≠ 0)
    (β : ℂ) (f : ℂ → ℂ) (hf : ∀ z : ℂ, AnalyticAt ℂ f z) :
    ∑ s ∈ ({(exampleOneNorm a b c : ℂ), -(exampleOneNorm a b c : ℂ)} : Finset ℂ),
        TauCeti.Contour.residue
          (fun z ↦ Complex.exp (-β * z) * (f z / (z ^ 2 - (exampleOneNorm a b c : ℂ) ^ 2))) s =
      (Complex.exp (-β * (exampleOneNorm a b c : ℂ)) * f (exampleOneNorm a b c : ℂ) -
          Complex.exp (β * (exampleOneNorm a b c : ℂ)) * f (-(exampleOneNorm a b c : ℂ))) /
        (2 * (exampleOneNorm a b c : ℂ)) := by
  set P : ℂ := (exampleOneNorm a b c : ℂ)
  have hP0 : P ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hne : P ≠ -P := by
    intro h; apply hP0
    have : 2 * P = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  let q : ℂ → ℂ := fun z ↦ z ^ 2 - P ^ 2
  have hq_an : ∀ s, AnalyticAt ℂ q s := fun s ↦ by fun_prop
  have hq_pos : q P = 0 := by simp [q]
  have hq_neg : q (-P) = 0 := by simp [q]
  have hd_pos : deriv q P = 2 * P := (hasDerivAt_sq_sub_const (P ^ 2) P).deriv
  have hd_neg : deriv q (-P) = -(2 * P) := by
    rw [(hasDerivAt_sq_sub_const (P ^ 2) (-P)).deriv]; ring
  have hφ : ∀ s, AnalyticAt ℂ (fun z ↦ Complex.exp (-β * z)) s := fun s ↦ by fun_prop
  have hr_pos : TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * (f z / q z)) P =
      Complex.exp (-β * P) * f P / (2 * P) := by
    rw [residue_mul_div_of_zero_deriv_ne_zero (hφ P) (hf P) (hq_an P) hq_pos
      (hd_pos ▸ mul_ne_zero two_ne_zero hP0), hd_pos]
  have hr_neg : TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * (f z / q z)) (-P) =
      Complex.exp (-β * (-P)) * f (-P) / (-(2 * P)) := by
    rw [residue_mul_div_of_zero_deriv_ne_zero (hφ (-P)) (hf (-P)) (hq_an (-P)) hq_neg
      (hd_neg ▸ neg_ne_zero.mpr (mul_ne_zero two_ne_zero hP0)), hd_neg]
  rw [Finset.sum_pair hne]
  change TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * (f z / q z)) P +
      TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * (f z / q z)) (-P) = _
  rw [hr_pos, hr_neg, div_neg, neg_mul β (-P), mul_neg β P, neg_neg]
  ring

private lemma residue_exp_mul_const_div_sq_sub (a b c : ℝ) (hp : exampleOneNorm a b c ≠ 0)
    (β r : ℂ) :
    ∑ s ∈ spectrumFinset (exampleOneHamiltonian a b c), TauCeti.Contour.residue
        (fun z ↦ Complex.exp (-β * z) * (r / (z ^ 2 - (exampleOneNorm a b c : ℂ) ^ 2))) s =
      -(Complex.sinh ((exampleOneNorm a b c : ℂ) * β) / (exampleOneNorm a b c : ℂ)) * r := by
  set P : ℂ := (exampleOneNorm a b c : ℂ)
  have hP0 : P ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hspec : spectrumFinset (exampleOneHamiltonian a b c) = {P, -P} := by
    rw [spectrumFinset_exampleOneHamiltonian, ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
  rw [hspec, residue_exp_mul_div_sq_sub_sum a b c hp β (fun _ ↦ r) (fun _ ↦ analyticAt_const)]
  have htwo : 2 * Complex.sinh (P * β) = Complex.exp (P * β) - Complex.exp (-(P * β)) :=
    Complex.two_sinh (P * β)
  have hmul : -β * P = -(P * β) := by ring
  have hmul' : β * P = P * β := by ring
  rw [hmul, hmul']
  calc (Complex.exp (-(P * β)) * r - Complex.exp (P * β) * r) / (2 * P)
      = -(Complex.exp (P * β) - Complex.exp (-(P * β))) / (2 * P) * r := by ring
    _ = -(2 * Complex.sinh (P * β)) / (2 * P) * r := by rw [htwo]
    _ = -(Complex.sinh (P * β) / P) * r := by field_simp [hP0]

private lemma residue_sum_exampleOne_col_zero (a b c : ℝ) (hp : exampleOneNorm a b c ≠ 0)
    (β : ℂ) :
    let P : ℂ := (exampleOneNorm a b c : ℂ)
    (∑ s ∈ spectrumFinset (exampleOneHamiltonian a b c), TauCeti.Contour.residue
        (fun z ↦ Complex.exp (-β * z) *
          _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z 0 0) s =
        Complex.cosh (P * β)) ∧
      (∑ s ∈ spectrumFinset (exampleOneHamiltonian a b c), TauCeti.Contour.residue
        (fun z ↦ Complex.exp (-β * z) *
          _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z
            (Fin.succ 0) 0) s =
        -(Complex.sinh (P * β) / P) * (a : ℂ)) ∧
      (∑ s ∈ spectrumFinset (exampleOneHamiltonian a b c), TauCeti.Contour.residue
        (fun z ↦ Complex.exp (-β * z) *
          _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z
            (Fin.succ 1) 0) s =
        -(Complex.sinh (P * β) / P) * (b : ℂ)) ∧
      (∑ s ∈ spectrumFinset (exampleOneHamiltonian a b c), TauCeti.Contour.residue
        (fun z ↦ Complex.exp (-β * z) *
          _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z
            (Fin.succ 2) 0) s =
        -(Complex.sinh (P * β) / P) * (c : ℂ)) := by
  intro P
  have hP0 : P ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hspec : spectrumFinset (exampleOneHamiltonian a b c) = {P, -P} := by
    rw [spectrumFinset_exampleOneHamiltonian, ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
  have hcol : ∀ z : ℂ,
      _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z 0 0 =
        z / (z ^ 2 - P ^ 2) ∧
      _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z 1 0 =
        (a : ℂ) / (z ^ 2 - P ^ 2) ∧
      _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z 2 0 =
        (b : ℂ) / (z ^ 2 - P ^ 2) ∧
      _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z 3 0 =
        (c : ℂ) / (z ^ 2 - P ^ 2) :=
    fun z ↦ resolvent_pauliAlgoMatrix_exampleOne_col_zero a b c z
  have h0_eq : (fun z ↦ Complex.exp (-β * z) *
      _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv) z 0 0) =
      fun z ↦ Complex.exp (-β * z) * (id z / (z ^ 2 - P ^ 2)) := by
    ext z; rw [(hcol z).1]; rfl
  have hfn : ∀ (idx : Fin 4) (r : ℂ),
      (∀ z : ℂ, _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv)
        z idx 0 = r / (z ^ 2 - P ^ 2)) →
      ∑ s ∈ spectrumFinset (exampleOneHamiltonian a b c), TauCeti.Contour.residue
          (fun z ↦ Complex.exp (-β * z) *
            _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv)
              z idx 0) s =
        -(Complex.sinh (P * β) / P) * r := fun idx r h ↦ by
    rw [show (fun z ↦ Complex.exp (-β * z) *
        _root_.resolvent (pauliAlgoMatrix (exampleOneCoeff a b c) exampleOneKeyEquiv)
          z idx 0) = fun z ↦ Complex.exp (-β * z) * (r / (z ^ 2 - P ^ 2)) from
      funext fun z ↦ by rw [h z]]
    exact residue_exp_mul_const_div_sq_sub a b c hp β r
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hspec, h0_eq, residue_exp_mul_div_sq_sub_sum a b c hp β id (fun _ ↦ analyticAt_id)]
    simp only [id_eq]
    have htwo : 2 * Complex.cosh (P * β) = Complex.exp (P * β) + Complex.exp (-(P * β)) :=
      Complex.two_cosh (P * β)
    have hmul : -β * P = -(P * β) := by ring
    have hmul' : β * P = P * β := by ring
    rw [hmul, hmul']
    calc (Complex.exp (-(P * β)) * P - Complex.exp (P * β) * (-P)) / (2 * P)
        = (Complex.exp (P * β) + Complex.exp (-(P * β))) * P / (2 * P) := by ring
      _ = (2 * Complex.cosh (P * β)) * P / (2 * P) := by rw [← htwo]
      _ = Complex.cosh (P * β) := by field_simp [hP0]
  · exact hfn (Fin.succ 0) (a : ℂ) fun z ↦ (hcol z).2.1
  · exact hfn (Fin.succ 1) (b : ℂ) fun z ↦ (hcol z).2.2.1
  · exact hfn (Fin.succ 2) (c : ℂ) fun z ↦ (hcol z).2.2.2

/-- Algorithmic residue evaluation of $\mathrm{e}^{-\beta \hat{H}_1}$ for $p \ne 0$:
$\mathrm{e}^{-\beta \hat{H}_1} = \cosh(p\beta)\,\hat{\sigma}_{000} -
\frac{\sinh(p\beta)}{p}\hat{H}_1$. -/
theorem exp_exampleOneHamiltonian_via_residue (a b c : ℝ) (hp : exampleOneNorm a b c ≠ 0)
    (β : ℂ) :
    NormedSpace.exp ((-β) • exampleOneHamiltonian a b c) =
      Complex.cosh ((exampleOneNorm a b c : ℂ) * β) • pauliOp 0 -
        (Complex.sinh ((exampleOneNorm a b c : ℂ) * β) / (exampleOneNorm a b c : ℂ)) •
          exampleOneHamiltonian a b c := by
  have hr := residue_sum_exampleOne_col_zero a b c hp β
  rw [exampleOneHamiltonian_def,
    exp_pauliHamiltonian_eq_add_sum_residue_algo zero_notMem_exampleOneSupport
      isPauliComposeClosed_exampleOneSupport (exampleOneCoeff a b c) exampleOneKeyEquiv β,
    Fin.sum_univ_three]
  simp only [← exampleOneHamiltonian_def]
  rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  simp only [exampleOneKeyEquiv_zero, exampleOneKeyEquiv_one, exampleOneKeyEquiv_two,
    exampleOneHamiltonian_eq, smul_add, smul_smul, sub_eq_add_neg, neg_add, neg_mul, neg_smul,
    add_assoc]

/-- Degenerate case $p = 0$ ($a = b = c = 0$) of
$\mathrm{e}^{-\beta \hat{H}_1} = \hat{\sigma}_{000}$. -/
theorem exp_exampleOneHamiltonian_of_norm_eq_zero (a b c : ℝ) (hp : exampleOneNorm a b c = 0)
    (β : ℂ) :
    NormedSpace.exp ((-β) • exampleOneHamiltonian a b c) = pauliOp 0 := by
  rw [exampleOneHamiltonian_def]
  exact exp_pauliHamiltonian_of_pauliCoeffNorm_eq_zero exampleOneSupport (exampleOneCoeff a b c) β
    ((pauliCoeffNorm_exampleOneCoeff a b c).trans hp)

/-- Unitary time evolution of $\hat{H}_1$ derived via residue summation (`p ≠ 0`):
$\mathrm{e}^{-i t \hat{H}_1} = \cos(p t)\,\hat{\sigma}_{000} -
i\frac{\sin(p t)}{p}\hat{H}_1$. -/
theorem unitaryDynamicsMat_exampleOneHamiltonian (a b c : ℝ) (hp : exampleOneNorm a b c ≠ 0)
    (t : ℝ) :
    unitaryDynamicsMat (exampleOneHamiltonian a b c) t =
      (Real.cos (exampleOneNorm a b c * t) : ℂ) • pauliOp 0 -
        (Complex.I * (Real.sin (exampleOneNorm a b c * t) / exampleOneNorm a b c : ℝ)) •
          exampleOneHamiltonian a b c := by
  have hr := residue_sum_exampleOne_col_zero a b c hp (Complex.I * (t : ℂ))
  rw [exampleOneHamiltonian_def,
    unitaryDynamicsMat_pauliHamiltonian_eq_sum_residue_algo zero_notMem_exampleOneSupport
      isPauliComposeClosed_exampleOneSupport (exampleOneCoeff a b c) exampleOneKeyEquiv t,
    Fin.sum_univ_succ, Fin.sum_univ_three]
  simp only [pauliAlgoKey_zero, pauliAlgoKey_succ, exampleOneKeyEquiv_zero,
    exampleOneKeyEquiv_one, exampleOneKeyEquiv_two, ← exampleOneHamiltonian_def]
  rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, exampleOneHamiltonian_eq]
  have harg : (exampleOneNorm a b c : ℂ) * (Complex.I * (t : ℂ)) =
      ((exampleOneNorm a b c * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.ofReal_div]
  have hs : ∀ x : ℂ, (Real.sin (exampleOneNorm a b c * t) : ℂ) * Complex.I /
      (exampleOneNorm a b c : ℂ) * x =
      Complex.I * ((Real.sin (exampleOneNorm a b c * t) : ℂ) /
        (exampleOneNorm a b c : ℂ)) * x := fun x ↦ by ring
  simp only [smul_add, smul_smul, sub_eq_add_neg, neg_add, neg_mul, neg_smul, hs, add_assoc]

/-- Degenerate unitary dynamics when $p = 0$: $\mathrm{e}^{-i t \hat{H}_1} = 1$. -/
theorem unitaryDynamicsMat_exampleOneHamiltonian_of_norm_eq_zero (a b c : ℝ)
    (hp : exampleOneNorm a b c = 0) (t : ℝ) :
    unitaryDynamicsMat (exampleOneHamiltonian a b c) t = 1 := by
  rw [unitaryDynamicsMat_def, exp_exampleOneHamiltonian_of_norm_eq_zero a b c hp, pauliOp_zero]

/-- Pointwise time-dependent corollary ($\beta = i$ with $a(t), b(t), c(t)$) for
$\hat{H}_1(t)$. -/
theorem exp_neg_I_exampleOneHamiltonian_timeDep (a b c : ℝ → ℝ) (t : ℝ)
    (hp : exampleOneNorm (a t) (b t) (c t) ≠ 0) :
    NormedSpace.exp ((-Complex.I) • exampleOneHamiltonian (a t) (b t) (c t)) =
      (Real.cos (exampleOneNorm (a t) (b t) (c t)) : ℂ) • pauliOp 0 -
        (Complex.I * (Real.sin (exampleOneNorm (a t) (b t) (c t)) /
          exampleOneNorm (a t) (b t) (c t) : ℝ)) • exampleOneHamiltonian (a t) (b t) (c t) := by
  simpa [unitaryDynamicsMat_def, mul_one] using
    unitaryDynamicsMat_exampleOneHamiltonian (a t) (b t) (c t) hp 1

/-- Consistency check: the general pairwise-anticommuting exponential formula applies directly to
`exampleOneHamiltonian` and yields the exact same unitary dynamics. -/
theorem unitaryDynamicsMat_exampleOneHamiltonian_eq_anticomm_formula (a b c : ℝ)
    (hp : exampleOneNorm a b c ≠ 0) (t : ℝ) :
    unitaryDynamicsMat (exampleOneHamiltonian a b c) t =
      (Real.cos (pauliCoeffNorm exampleOneSupport (exampleOneCoeff a b c) * t) : ℂ) • pauliOp 0 -
        (Complex.I * Real.sin (pauliCoeffNorm exampleOneSupport (exampleOneCoeff a b c) * t) /
          (pauliCoeffNorm exampleOneSupport (exampleOneCoeff a b c) : ℂ)) •
          exampleOneHamiltonian a b c := by
  rw [exampleOneHamiltonian_def]
  exact exp_pauliHamiltonian_of_pairwise_anticomm_unitary exampleOneSupport (exampleOneCoeff a b c)
    t pairwise_anticomm_exampleOneSupport ((pauliCoeffNorm_exampleOneCoeff a b c).symm ▸ hp)

/-- Explicit equality showing the residue-derived and anticommuting unitary formulas coincide. -/
theorem exp_exampleOneHamiltonian_eq_anticomm_formula (a b c : ℝ) (hp : exampleOneNorm a b c ≠ 0)
    (t : ℝ) :
    (Real.cos (exampleOneNorm a b c * t) : ℂ) • pauliOp 0 -
        (Complex.I * (Real.sin (exampleOneNorm a b c * t) / exampleOneNorm a b c : ℝ)) •
          exampleOneHamiltonian a b c =
      (Real.cos (pauliCoeffNorm exampleOneSupport (exampleOneCoeff a b c) * t) : ℂ) • pauliOp 0 -
        (Complex.I * Real.sin (pauliCoeffNorm exampleOneSupport (exampleOneCoeff a b c) * t) /
          (pauliCoeffNorm exampleOneSupport (exampleOneCoeff a b c) : ℂ)) •
          exampleOneHamiltonian a b c := by
  rw [← unitaryDynamicsMat_exampleOneHamiltonian a b c hp t,
    ← unitaryDynamicsMat_exampleOneHamiltonian_eq_anticomm_formula a b c hp t]

end ResidueAndExponential

end Papers.arxiv_2509_08600
