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

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Section 4, Example 2: Four-Qubit Sparse Hamiltonian and Resolvent Rational Structure

This module formalizes the four-qubit sparse Hamiltonian $\hat{H}_2$, its $8 \times 8$ linear
system, block similarity factorization, and reduced rational resolvent structure from Section 4
of Alexander Tsirulev, *Computation of operator exponentials using the
Dunford-Cauchy integral* (`arXiv:2509.08600v1`), over canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms. Spectral multiplicities, residues, and the
partition function are formalized in `Papers/arxiv_2509_08600/ExampleTwoSpectrum.lean`.

## Main declarations

1. **Four-qubit sparse Hamiltonian $\hat{H}_2$ and sparsity:** `exampleTwoKey`,
   `exampleTwoSupport`, `exampleTwoKeyEquiv`, `exampleTwoCoeff`, `exampleTwoHamiltonian`,
   `exampleTwoHamiltonian_nonzero_card_le`, `exampleTwoHamiltonian_nonzero_card_eq_64_iff`.
2. **Explicit $8 \times 8$ linear system (`z I - A` vs. displayed `z I - Aᵀ`):**
   `exampleTwoAlgoMatrix`, `exampleTwoSystemMatrix`, `exampleTwoDisplayedSystemMatrix`,
   `exampleTwoDisplayedSystemMatrix_eq_transpose`,
   `exampleTwo_displayed_matrix_ne_algoMatrix_counterexample`.
3. **Block similarity of $\det(z I - A)$ (`\ref{det}`), $\mathrm{Ad}^{(00)}$ (`\ref{cofactor}`),
   and $r_0(z)$ (`\ref{r0}`):** `exampleTwoMu`, `exampleTwoNu`, `quatBlock`, `exampleTwoP`,
   `exampleTwoPInv`, `exampleTwo_block_similarity`, `exampleTwo_det`,
   `exampleTwo_resolvent_00_partial`, `exampleTwo_resolvent_00`, `exampleTwo_adjugate_00`,
   `exampleTwoPole1Pos`, `exampleTwoPole1Neg`, `exampleTwoPole2Pos`, `exampleTwoPole2Neg`.
4. **Polynomial non-coprimality and reduced lowest terms of $r_0(z)$:** `exampleTwoDetPoly`,
   `exampleTwoAdj00Poly`, `exampleTwoR0NumPoly`, `exampleTwoR0DenPoly`,
   `exampleTwoR0DenPoly_dvd_detPoly`, `exampleTwoR0DenPoly_dvd_adj00Poly`,
   `exampleTwo_det_adj00_not_coprime`, `exampleTwo_r0_coprime_of_distinct_poles`.
-/

@[expose] public section

namespace Papers.arxiv_2509_08600

open Complex Filter Topology
open scoped Matrix ComplexOrder

/-! ### 1. Four-Qubit Sparse Hamiltonian $\hat{H}_2$ and Sparsity -/

section SparseHamiltonian

/-- The seven non-identity 4-qubit Pauli keys supporting $\hat{H}_2$:
`0123`, `0213`, `0330`, `1023`, `1100`, `1230`, `1313`. -/
def exampleTwoKey : Fin 7 → PauliKey 4
  | 0 => ![0, 1, 2, 3] | 1 => ![0, 2, 1, 3] | 2 => ![0, 3, 3, 0]
  | 3 => ![1, 0, 2, 3] | 4 => ![1, 1, 0, 0] | 5 => ![1, 2, 3, 0] | 6 => ![1, 3, 1, 3]

/-- Unfolding lemma for `exampleTwoKey`. -/
theorem exampleTwoKey_def (i : Fin 7) : exampleTwoKey i = match i with
    | 0 => ![0, 1, 2, 3] | 1 => ![0, 2, 1, 3] | 2 => ![0, 3, 3, 0] | 3 => ![1, 0, 2, 3]
    | 4 => ![1, 1, 0, 0] | 5 => ![1, 2, 3, 0] | 6 => ![1, 3, 1, 3] := by
  fin_cases i <;> rfl

/-- Injectivity of the 7-key enumeration `exampleTwoKey`. -/
theorem exampleTwoKey_injective : Function.Injective exampleTwoKey := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- The 7-element Pauli support $\mathcal{T}_2$ of $\hat{H}_2$. -/
def exampleTwoSupport : Finset (PauliKey 4) := Finset.univ.image exampleTwoKey

/-- Unfolding lemma for `exampleTwoSupport`. -/
theorem exampleTwoSupport_def : exampleTwoSupport = Finset.univ.image exampleTwoKey := rfl

/-- Every key `exampleTwoKey i` belongs to `exampleTwoSupport`. -/
@[simp]
theorem exampleTwoKey_mem_exampleTwoSupport (i : Fin 7) :
    exampleTwoKey i ∈ exampleTwoSupport := Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The support `exampleTwoSupport` has cardinality `7`. -/
theorem card_exampleTwoSupport : exampleTwoSupport.card = 7 := by
  rw [exampleTwoSupport_def, Finset.card_image_of_injective _ exampleTwoKey_injective,
    Finset.card_fin]

/-- The identity Pauli key `0` is not in `exampleTwoSupport`. -/
theorem zero_notMem_exampleTwoSupport : (0 : PauliKey 4) ∉ exampleTwoSupport := by
  rw [exampleTwoSupport_def, Finset.mem_image]
  rintro ⟨i, _, hi⟩; fin_cases i <;> exact absurd hi (by decide)

private def exampleTwoCompIdx : Fin 7 → Fin 7 → Fin 7
  | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 4 | 0, 4 => 3 | 0, 5 => 6 | 0, 6 => 5
  | 1, 0 => 2 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 6 | 1, 5 => 3 | 1, 6 => 4
  | 2, 0 => 1 | 2, 1 => 0 | 2, 3 => 6 | 2, 4 => 5 | 2, 5 => 4 | 2, 6 => 3
  | 3, 0 => 4 | 3, 1 => 5 | 3, 2 => 6 | 3, 4 => 0 | 3, 5 => 1 | 3, 6 => 2
  | 4, 0 => 3 | 4, 1 => 6 | 4, 2 => 5 | 4, 3 => 0 | 4, 5 => 2 | 4, 6 => 1
  | 5, 0 => 6 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 6 => 0
  | 6, 0 => 5 | 6, 1 => 4 | 6, 2 => 3 | 6, 3 => 2 | 6, 4 => 1 | 6, 5 => 0
  | _, _ => 0

private lemma exampleTwoCompose_table :
    ∀ p : Fin 7 × Fin 7, p.1 ≠ p.2 →
      pauliCompose (exampleTwoKey p.1) (exampleTwoKey p.2) =
        exampleTwoKey (exampleTwoCompIdx p.1 p.2) := by decide

/-- The support `exampleTwoSupport` is closed under Pauli composition. -/
theorem isPauliComposeClosed_exampleTwoSupport :
    IsPauliComposeClosed exampleTwoSupport := by
  intro K hK L hL
  rw [exampleTwoSupport_def, Finset.mem_image] at hK hL
  rcases hK with ⟨i, _, rfl⟩; rcases hL with ⟨j, _, rfl⟩
  by_cases hij : i = j
  · subst hij; rw [pauliCompose_self]; exact Finset.mem_insert_self 0 _
  · rw [exampleTwoCompose_table (i, j) hij]
    exact Finset.mem_insert_of_mem (exampleTwoKey_mem_exampleTwoSupport _)

/-- Explicit bijection `Fin 7 ≃ { K : PauliKey 4 // K ∈ exampleTwoSupport }`. -/
def exampleTwoKeyEquiv : Fin 7 ≃ { K : PauliKey 4 // K ∈ exampleTwoSupport } where
  toFun i := ⟨exampleTwoKey i, exampleTwoKey_mem_exampleTwoSupport i⟩
  invFun K :=
    if K.1 = exampleTwoKey 0 then 0 else if K.1 = exampleTwoKey 1 then 1
    else if K.1 = exampleTwoKey 2 then 2 else if K.1 = exampleTwoKey 3 then 3
    else if K.1 = exampleTwoKey 4 then 4 else if K.1 = exampleTwoKey 5 then 5 else 6
  left_inv i := by fin_cases i <;> decide
  right_inv K := by
    rcases K with ⟨K, hK⟩; rw [exampleTwoSupport_def, Finset.mem_image] at hK
    rcases hK with ⟨i, _, rfl⟩; apply Subtype.ext
    fin_cases i <;> simp [exampleTwoKey_injective.eq_iff]

/-- Underlying `PauliKey 4` of `exampleTwoKeyEquiv i` is `exampleTwoKey i`. -/
@[simp]
theorem exampleTwoKeyEquiv_apply (i : Fin 7) :
    (exampleTwoKeyEquiv i : PauliKey 4) = exampleTwoKey i := rfl

/-- Real coefficient map on `PauliKey 4` induced by `h : Fin 7 → ℝ`. -/
def exampleTwoCoeff (h : Fin 7 → ℝ) (K : PauliKey 4) : ℝ :=
  if hK : K ∈ exampleTwoSupport then h (exampleTwoKeyEquiv.symm ⟨K, hK⟩) else 0

/-- Unfolding lemma for `exampleTwoCoeff`. -/
theorem exampleTwoCoeff_def (h : Fin 7 → ℝ) (K : PauliKey 4) : exampleTwoCoeff h K =
    if hK : K ∈ exampleTwoSupport then h (exampleTwoKeyEquiv.symm ⟨K, hK⟩) else 0 := rfl

/-- On the enumerated support keys, `exampleTwoCoeff h (exampleTwoKey i) = h i`. -/
@[simp]
theorem exampleTwoCoeff_exampleTwoKey (h : Fin 7 → ℝ) (i : Fin 7) :
    exampleTwoCoeff h (exampleTwoKey i) = h i := by
  rw [exampleTwoCoeff_def]; split_ifs with hK
  · exact congrArg h (Equiv.symm_apply_apply exampleTwoKeyEquiv i)
  · exact absurd (exampleTwoKey_mem_exampleTwoSupport i) hK

/-- Outside `exampleTwoSupport`, `exampleTwoCoeff h` vanishes. -/
theorem exampleTwoCoeff_of_notMem (h : Fin 7 → ℝ) {K : PauliKey 4}
    (hK : K ∉ exampleTwoSupport) : exampleTwoCoeff h K = 0 := by
  rw [exampleTwoCoeff_def, dite_eq_right_iff.mpr fun hm ↦ absurd hm hK]

/-- The 4-qubit sparse Hamiltonian $\hat{H}_2(h) = \sum_{j=0}^6 h_j \hat{\sigma}_{K_j}$. -/
noncomputable def exampleTwoHamiltonian (h : Fin 7 → ℝ) :
    Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ :=
  pauliHamiltonian exampleTwoSupport (exampleTwoCoeff h)

/-- Unfolding lemma for `exampleTwoHamiltonian`. -/
theorem exampleTwoHamiltonian_def (h : Fin 7 → ℝ) :
    exampleTwoHamiltonian h = pauliHamiltonian exampleTwoSupport (exampleTwoCoeff h) := rfl

/-- Explicit 7-term expansion of `exampleTwoHamiltonian h`. -/
theorem exampleTwoHamiltonian_eq_sum (h : Fin 7 → ℝ) :
    exampleTwoHamiltonian h = ∑ i : Fin 7, (h i : ℂ) • pauliOp (exampleTwoKey i) := by
  rw [exampleTwoHamiltonian_def, pauliHamiltonian_def]
  refine (Finset.sum_bij (fun i _ ↦ exampleTwoKey i)
    (fun i _ ↦ exampleTwoKey_mem_exampleTwoSupport i)
    (fun _ _ _ _ hij ↦ exampleTwoKey_injective hij)
    (fun K hK ↦ by rw [exampleTwoSupport_def, Finset.mem_image] at hK
                   rcases hK with ⟨i, _, rfl⟩; exact ⟨i, Finset.mem_univ i, rfl⟩)
    (fun i _ ↦ by simp)).symm

/-- `exampleTwoHamiltonian h` is Hermitian for every `h : Fin 7 → ℝ`. -/
theorem exampleTwoHamiltonian_isHermitian (h : Fin 7 → ℝ) :
    (exampleTwoHamiltonian h).IsHermitian :=
  pauliHamiltonian_isHermitian exampleTwoSupport (exampleTwoCoeff h)

/-- `exampleTwoHamiltonian h` is traceless for every `h : Fin 7 → ℝ`. -/
theorem exampleTwoHamiltonian_trace_eq_zero (h : Fin 7 → ℝ) :
    (exampleTwoHamiltonian h).trace = 0 :=
  pauliHamiltonian_trace_eq_zero zero_notMem_exampleTwoSupport (exampleTwoCoeff h)

private def exampleTwoXShift : Fin 4 → (Fin 4 → Bool)
  | 0 => ![false, false, false, false] | 1 => ![false, true, true, false]
  | 2 => ![true, false, true, false]   | 3 => ![true, true, false, false]

private def exampleTwoKeyShift : Fin 7 → Fin 4
  | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 2

private lemma exampleTwoXShift_injective : Function.Injective exampleTwoXShift := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

private lemma pauliKeyX_exampleTwoKey (k : Fin 7) :
    pauliKeyX (exampleTwoKey k) = exampleTwoXShift (exampleTwoKeyShift k) := by
  fin_cases k <;> decide

private lemma bool_xor_cancel {a b c : Bool} (h : xor a b = xor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma finTwoEquiv_symm_vals :
    finTwoEquiv.symm false = (0 : Fin 2) ∧ finTwoEquiv.symm true = (1 : Fin 2) := ⟨rfl, rfl⟩

private lemma pauliSingleMat_entry_eq_zero_of_ne (d : PauliDigit) (a b : Bool)
    (h : b ≠ xor a (pauliDigitX d)) :
    pauliSingleMat d (finTwoEquiv.symm a) (finTwoEquiv.symm b) = 0 := by
  have h0 : pauliDigitX 0 = false := pauliDigitX_pauliDigitOfBools false false
  have h1 : pauliDigitX 1 = true := pauliDigitX_pauliDigitOfBools true false
  have h2 : pauliDigitX 2 = true := pauliDigitX_pauliDigitOfBools true true
  have h3 : pauliDigitX 3 = false := pauliDigitX_pauliDigitOfBools false true
  have ⟨hf, ht⟩ := finTwoEquiv_symm_vals; fin_cases d <;> cases a <;> cases b <;> simp_all

private lemma pauliOp_entry_eq_zero_of_ne {n : ℕ} (K : PauliKey n) (a b : Fin n → Bool)
    (h : b ≠ fun i ↦ xor (a i) (pauliKeyX K i)) : pauliOp K a b = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h; rw [pauliOp_entry]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (pauliSingleMat_entry_eq_zero_of_ne (K i) (a i) (b i) hi)

private lemma pauliOp_exampleTwoKey_shift_ne_eq_zero {k : Fin 7} {s : Fin 4}
    (hks : exampleTwoKeyShift k ≠ s) (a : Fin 4 → Bool) :
    pauliOp (exampleTwoKey k) a (fun i ↦ xor (a i) (exampleTwoXShift s i)) = 0 := by
  refine pauliOp_entry_eq_zero_of_ne _ a _ fun heq ↦ hks (exampleTwoXShift_injective (funext ?_))
  exact fun i ↦ (bool_xor_cancel ((congrFun heq i).trans (by rw [pauliKeyX_exampleTwoKey]))).symm

private def exampleTwoCosetSupport : Finset ((Fin 4 → Bool) × (Fin 4 → Bool)) :=
  (Finset.univ ×ˢ Finset.univ).image fun p : (Fin 4 → Bool) × Fin 4 ↦
    (p.1, fun i ↦ xor (p.1 i) (exampleTwoXShift p.2 i))

private lemma card_exampleTwoCosetSupport : exampleTwoCosetSupport.card = 64 := by
  rw [exampleTwoCosetSupport, Finset.card_image_of_injective]
  · simp
  · rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hxor⟩
    exact Prod.ext rfl
      (exampleTwoXShift_injective (funext fun i ↦ bool_xor_cancel (congrFun hxor i)))

private lemma exampleTwoHamiltonian_eq_zero_of_notMem_coset (h : Fin 7 → ℝ)
    {a b : Fin 4 → Bool} (hab : (a, b) ∉ exampleTwoCosetSupport) :
    exampleTwoHamiltonian h a b = 0 := by
  rw [exampleTwoHamiltonian_eq_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [Matrix.smul_apply, smul_eq_mul]
  have hne : b ≠ fun i ↦ xor (a i) (pauliKeyX (exampleTwoKey k) i) := fun heq ↦ hab <| by
    rw [exampleTwoCosetSupport, Finset.mem_image]
    exact ⟨(a, exampleTwoKeyShift k), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, Prod.ext rfl (by simp only [heq, pauliKeyX_exampleTwoKey])⟩
  rw [pauliOp_entry_eq_zero_of_ne (exampleTwoKey k) a b hne, mul_zero]

private lemma pauliSingleMat_zero_same (u : Bool) :
    pauliSingleMat 0 (finTwoEquiv.symm u) (finTwoEquiv.symm u) = 1 := by
  cases u <;> simp [finTwoEquiv_symm_vals]

private lemma pauliSingleMat_one_flip (u : Bool) :
    pauliSingleMat 1 (finTwoEquiv.symm u) (finTwoEquiv.symm (!u)) = 1 := by
  cases u <;> simp [finTwoEquiv_symm_vals]

private lemma pauliSingleMat_two_flip (u : Bool) :
    pauliSingleMat 2 (finTwoEquiv.symm u) (finTwoEquiv.symm (!u)) =
      (if u then 1 else -1) * I := by cases u <;> simp [finTwoEquiv_symm_vals]

private lemma pauliSingleMat_three_same (u : Bool) :
    pauliSingleMat 3 (finTwoEquiv.symm u) (finTwoEquiv.symm u) = if u then -1 else 1 := by
  cases u <;> simp [finTwoEquiv_symm_vals]

private lemma exampleTwoHamiltonian_coset_eq (h : Fin 7 → ℝ) (a : Fin 4 → Bool) (s : Fin 4) :
    exampleTwoHamiltonian h a (fun i ↦ xor (a i) (exampleTwoXShift s i)) =
      ∑ k : Fin 7, if exampleTwoKeyShift k = s then
        (h k : ℂ) * pauliOp (exampleTwoKey k) a (fun i ↦ xor (a i) (exampleTwoXShift s i))
      else 0 := by
  rw [exampleTwoHamiltonian_eq_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hks
  · rw [Matrix.smul_apply, smul_eq_mul]
  · rw [Matrix.smul_apply, smul_eq_mul, pauliOp_exampleTwoKey_shift_ne_eq_zero hks, mul_zero]

private lemma exampleTwoHamiltonian_coset0 (h : Fin 7 → ℝ) (a : Fin 4 → Bool) :
    exampleTwoHamiltonian h a (fun i ↦ xor (a i) (exampleTwoXShift 0 i)) =
      (if a 1 then -1 else 1) * (if a 2 then -1 else 1) * (h 2 : ℂ) := by
  rw [exampleTwoHamiltonian_coset_eq, Fin.sum_univ_seven]
  simp [exampleTwoKeyShift, pauliOp_entry, Fin.prod_univ_four, exampleTwoKey, exampleTwoXShift,
    pauliSingleMat_zero_same, pauliSingleMat_three_same]

private lemma exampleTwoHamiltonian_coset1 (h : Fin 7 → ℝ) (a : Fin 4 → Bool) :
    exampleTwoHamiltonian h a (fun i ↦ xor (a i) (exampleTwoXShift 1 i)) =
      I * (if a 3 then -1 else 1) *
        ((if a 2 then 1 else -1) * (h 0 : ℂ) + (if a 1 then 1 else -1) * (h 1 : ℂ)) := by
  rw [exampleTwoHamiltonian_coset_eq, Fin.sum_univ_seven]
  simp [exampleTwoKeyShift, pauliOp_entry, Fin.prod_univ_four, exampleTwoKey, exampleTwoXShift,
    pauliSingleMat_zero_same, pauliSingleMat_one_flip, pauliSingleMat_two_flip,
    pauliSingleMat_three_same]
  split_ifs <;> ring

private lemma exampleTwoHamiltonian_coset2 (h : Fin 7 → ℝ) (a : Fin 4 → Bool) :
    exampleTwoHamiltonian h a (fun i ↦ xor (a i) (exampleTwoXShift 2 i)) =
      (if a 1 then -1 else 1) * (if a 3 then -1 else 1) * (h 6 : ℂ) +
        I * ((if a 2 then 1 else -1) * (if a 3 then -1 else 1) * (h 3 : ℂ)) := by
  rw [exampleTwoHamiltonian_coset_eq, Fin.sum_univ_seven]
  simp [exampleTwoKeyShift, pauliOp_entry, Fin.prod_univ_four, exampleTwoKey, exampleTwoXShift,
    pauliSingleMat_one_flip, pauliSingleMat_zero_same, pauliSingleMat_two_flip,
    pauliSingleMat_three_same]
  split_ifs <;> ring

private lemma exampleTwoHamiltonian_coset3 (h : Fin 7 → ℝ) (a : Fin 4 → Bool) :
    exampleTwoHamiltonian h a (fun i ↦ xor (a i) (exampleTwoXShift 3 i)) =
      (h 4 : ℂ) + I * ((if a 1 then 1 else -1) * (if a 2 then -1 else 1) * (h 5 : ℂ)) := by
  rw [exampleTwoHamiltonian_coset_eq, Fin.sum_univ_seven]
  simp [exampleTwoKeyShift, pauliOp_entry, Fin.prod_univ_four, exampleTwoKey, exampleTwoXShift,
    pauliSingleMat_one_flip, pauliSingleMat_two_flip, pauliSingleMat_three_same,
    pauliSingleMat_zero_same]
  split_ifs <;> ring

private lemma exampleTwoHamiltonian_nonzero_subset (h : Fin 7 → ℝ) :
    (Finset.univ.filter fun p : (Fin 4 → Bool) × (Fin 4 → Bool) ↦
      exampleTwoHamiltonian h p.1 p.2 ≠ 0) ⊆ exampleTwoCosetSupport := fun _ hp ↦ by
  by_contra hnot
  exact (Finset.mem_filter.mp hp).2 (exampleTwoHamiltonian_eq_zero_of_notMem_coset h hnot)

/-- Computational-basis sparsity: `exampleTwoHamiltonian h` has at most `64` nonzero entries
(out of `256`) for all `h : Fin 7 → ℝ`. -/
theorem exampleTwoHamiltonian_nonzero_card_le (h : Fin 7 → ℝ) :
    (Finset.univ.filter fun p : (Fin 4 → Bool) × (Fin 4 → Bool) ↦
      exampleTwoHamiltonian h p.1 p.2 ≠ 0).card ≤ 64 := by
  classical
  exact (Finset.card_le_card (exampleTwoHamiltonian_nonzero_subset h)).trans_eq
    card_exampleTwoCosetSupport

/-- Exact nonvanishing characterization for `exampleTwoHamiltonian h` having all `64`
computational-basis entries nonzero across its 4 Pauli-$X$ cosets. -/
theorem exampleTwoHamiltonian_nonzero_card_eq_64_iff (h : Fin 7 → ℝ) :
    (Finset.univ.filter fun p : (Fin 4 → Bool) × (Fin 4 → Bool) ↦
      exampleTwoHamiltonian h p.1 p.2 ≠ 0).card = 64 ↔
      h 2 ≠ 0 ∧ h 0 + h 1 ≠ 0 ∧ h 0 - h 1 ≠ 0 ∧ (h 3 ≠ 0 ∨ h 6 ≠ 0) ∧ (h 4 ≠ 0 ∨ h 5 ≠ 0) := by
  classical
  let nz := Finset.univ.filter fun p : (Fin 4 → Bool) × (Fin 4 → Bool) ↦
    exampleTwoHamiltonian h p.1 p.2 ≠ 0
  have hsub := exampleTwoHamiltonian_nonzero_subset h
  have hiff : nz.card = 64 ↔ ∀ (a : Fin 4 → Bool) (s : Fin 4),
      exampleTwoHamiltonian h a (fun i ↦ xor (a i) (exampleTwoXShift s i)) ≠ 0 := by
    refine ⟨fun hc a s ↦ ?_, fun hall ↦ ?_⟩
    · have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, card_exampleTwoCosetSupport])
      have hmem : (a, fun i ↦ xor (a i) (exampleTwoXShift s i)) ∈ nz := by
        dsimp only [nz]; rw [heq]; exact Finset.mem_image.mpr
          ⟨(a, s), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
      exact (Finset.mem_filter.mp hmem).2
    · have heq : nz = exampleTwoCosetSupport := Finset.Subset.antisymm hsub fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨⟨a, s⟩, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall a s⟩
      rw [heq, card_exampleTwoCosetSupport]
  rw [hiff]; constructor
  · intro H
    have h0 := H (fun _ ↦ false) 0; have h1a := H (fun _ ↦ false) 1
    have h1b := H ![false, false, true, false] 1; have h2 := H (fun _ ↦ false) 2
    have h3 := H (fun _ ↦ false) 3
    rw [exampleTwoHamiltonian_coset0] at h0; rw [exampleTwoHamiltonian_coset1] at h1a h1b
    rw [exampleTwoHamiltonian_coset2] at h2; rw [exampleTwoHamiltonian_coset3] at h3
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, neg_mul, one_mul, mul_one] at h0 h1a h1b h2 h3
    refine ⟨by simpa [Complex.ofReal_eq_zero] using h0, fun hs ↦ h1a ?_, fun hd ↦ h1b ?_,
      or_iff_not_and_not.mpr fun ⟨hn3, hn6⟩ ↦ h2 (by rw [not_not] at hn3 hn6; simp [hn3, hn6]),
      or_iff_not_and_not.mpr fun ⟨hn4, hn5⟩ ↦ h3 (by rw [not_not] at hn4 hn5; simp [hn4, hn5])⟩
    · have : (h 0 : ℂ) + (h 1 : ℂ) = 0 := by exact_mod_cast hs
      linear_combination -I * this
    · have : (h 0 : ℂ) - (h 1 : ℂ) = 0 := by exact_mod_cast hd
      linear_combination I * this
  · rintro ⟨hc2, hc01p, hc01m, hc36, hc45⟩ a s
    have hc01pC : (h 0 : ℂ) + (h 1 : ℂ) ≠ 0 := by exact_mod_cast hc01p
    have hc01mC : (h 0 : ℂ) - (h 1 : ℂ) ≠ 0 := by exact_mod_cast hc01m
    fin_cases s <;> dsimp
    · rw [exampleTwoHamiltonian_coset0]
      exact mul_ne_zero (mul_ne_zero (by cases a 1 <;> norm_num) (by cases a 2 <;> norm_num))
        (Complex.ofReal_ne_zero.mpr hc2)
    · rw [exampleTwoHamiltonian_coset1]
      refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by cases a 3 <;> norm_num)) ?_
      cases a 1 <;> cases a 2 <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
      · exact fun heq ↦ hc01pC (by linear_combination -heq)
      · exact fun heq ↦ hc01mC (by linear_combination heq)
      · exact fun heq ↦ hc01mC (by linear_combination -heq)
      · exact hc01pC
    · rw [exampleTwoHamiltonian_coset2]
      rcases hc36 with hc | hc <;> cases a 1 <;> cases a 2 <;> cases a 3 <;>
        simp [Complex.ext_iff, hc]
    · rw [exampleTwoHamiltonian_coset3]
      rcases hc45 with hc | hc <;> cases a 1 <;> cases a 2 <;> simp [Complex.ext_iff, hc]

/-- Generic witness attaining the full 64 nonzero entries in the computational basis. -/
theorem exampleTwoHamiltonian_nonzero_card_generic :
    (Finset.univ.filter fun p : (Fin 4 → Bool) × (Fin 4 → Bool) ↦
      exampleTwoHamiltonian (fun i ↦ (i : ℝ) + 1) p.1 p.2 ≠ 0).card = 64 := by
  rw [exampleTwoHamiltonian_nonzero_card_eq_64_iff]; norm_num

end SparseHamiltonian

/-! ### 2. Explicit $8 \times 8$ Matrices: `z I - A` vs. Displayed `z I - Aᵀ` -/

section ExplicitMatrices

/-- The $8 \times 8$ algorithmic matrix `A` for `exampleTwoHamiltonian h`. -/
noncomputable def exampleTwoAlgoMatrix (h : Fin 7 → ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  pauliAlgoMatrix (exampleTwoCoeff h) exampleTwoKeyEquiv

/-- Unfolding lemma for `exampleTwoAlgoMatrix`. -/
theorem exampleTwoAlgoMatrix_def (h : Fin 7 → ℝ) :
    exampleTwoAlgoMatrix h = pauliAlgoMatrix (exampleTwoCoeff h) exampleTwoKeyEquiv := rfl

/-- `exampleTwoAlgoMatrix h` is Hermitian. -/
theorem exampleTwoAlgoMatrix_isHermitian (h : Fin 7 → ℝ) :
    (exampleTwoAlgoMatrix h).IsHermitian :=
  pauliAlgoMatrix_isHermitian (exampleTwoCoeff h) exampleTwoKeyEquiv

/-- The explicit $8 \times 8$ transposed linear-system matrix $zI - A^{\top}$. -/
def exampleTwoDisplayedSystemMatrix (z : ℂ) (h : Fin 7 → ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j : Fin 8 ↦
    if i = j then z
    else if i = 0 then if j = 1 then -↑(h 0) else if j = 2 then -↑(h 1)
      else if j = 3 then -↑(h 2) else if j = 4 then -↑(h 3) else if j = 5 then -↑(h 4)
      else if j = 6 then -↑(h 5) else -↑(h 6)
    else if i = 1 then if j = 0 then -↑(h 0) else if j = 2 then -↑(h 2)
      else if j = 3 then -↑(h 1) else if j = 4 then -↑(h 4) else if j = 5 then -↑(h 3)
      else if j = 6 then ↑(h 6) else ↑(h 5)
    else if i = 2 then if j = 0 then -↑(h 1) else if j = 1 then -↑(h 2)
      else if j = 3 then -↑(h 0) else if j = 4 then I * ↑(h 5) else if j = 5 then -I * ↑(h 6)
      else if j = 6 then -I * ↑(h 3) else I * ↑(h 4)
    else if i = 3 then if j = 0 then -↑(h 2) else if j = 1 then -↑(h 1)
      else if j = 2 then -↑(h 0) else if j = 4 then -I * ↑(h 6) else if j = 5 then I * ↑(h 5)
      else if j = 6 then -I * ↑(h 4) else I * ↑(h 3)
    else if i = 4 then if j = 0 then -↑(h 3) else if j = 1 then -↑(h 4)
      else if j = 2 then -I * ↑(h 5) else if j = 3 then I * ↑(h 6) else if j = 5 then -↑(h 0)
      else if j = 6 then I * ↑(h 1) else -I * ↑(h 2)
    else if i = 5 then if j = 0 then -↑(h 4) else if j = 1 then -↑(h 3)
      else if j = 2 then I * ↑(h 6) else if j = 3 then -I * ↑(h 5) else if j = 4 then -↑(h 0)
      else if j = 6 then I * ↑(h 2) else -I * ↑(h 1)
    else if i = 6 then if j = 0 then -↑(h 5) else if j = 1 then ↑(h 6)
      else if j = 2 then I * ↑(h 3) else if j = 3 then I * ↑(h 4) else if j = 4 then -I * ↑(h 1)
      else if j = 5 then -I * ↑(h 2) else ↑(h 0)
    else if j = 0 then -↑(h 6) else if j = 1 then ↑(h 5) else if j = 2 then -I * ↑(h 4)
      else if j = 3 then -I * ↑(h 3) else if j = 4 then I * ↑(h 2) else if j = 5 then I * ↑(h 1)
      else ↑(h 0)

/-- Unfolding lemma for `exampleTwoDisplayedSystemMatrix`. -/
theorem exampleTwoDisplayedSystemMatrix_def (z : ℂ) (h : Fin 7 → ℝ) :
    exampleTwoDisplayedSystemMatrix z h = Matrix.of fun i j : Fin 8 ↦
      if i = j then z
      else if i = 0 then if j = 1 then -↑(h 0) else if j = 2 then -↑(h 1)
        else if j = 3 then -↑(h 2) else if j = 4 then -↑(h 3) else if j = 5 then -↑(h 4)
        else if j = 6 then -↑(h 5) else -↑(h 6)
      else if i = 1 then if j = 0 then -↑(h 0) else if j = 2 then -↑(h 2)
        else if j = 3 then -↑(h 1) else if j = 4 then -↑(h 4) else if j = 5 then -↑(h 3)
        else if j = 6 then ↑(h 6) else ↑(h 5)
      else if i = 2 then if j = 0 then -↑(h 1) else if j = 1 then -↑(h 2)
        else if j = 3 then -↑(h 0) else if j = 4 then I * ↑(h 5) else if j = 5 then -I * ↑(h 6)
        else if j = 6 then -I * ↑(h 3) else I * ↑(h 4)
      else if i = 3 then if j = 0 then -↑(h 2) else if j = 1 then -↑(h 1)
        else if j = 2 then -↑(h 0) else if j = 4 then -I * ↑(h 6) else if j = 5 then I * ↑(h 5)
        else if j = 6 then -I * ↑(h 4) else I * ↑(h 3)
      else if i = 4 then if j = 0 then -↑(h 3) else if j = 1 then -↑(h 4)
        else if j = 2 then -I * ↑(h 5) else if j = 3 then I * ↑(h 6) else if j = 5 then -↑(h 0)
        else if j = 6 then I * ↑(h 1) else -I * ↑(h 2)
      else if i = 5 then if j = 0 then -↑(h 4) else if j = 1 then -↑(h 3)
        else if j = 2 then I * ↑(h 6) else if j = 3 then -I * ↑(h 5) else if j = 4 then -↑(h 0)
        else if j = 6 then I * ↑(h 2) else -I * ↑(h 1)
      else if i = 6 then if j = 0 then -↑(h 5) else if j = 1 then ↑(h 6)
        else if j = 2 then I * ↑(h 3) else if j = 3 then I * ↑(h 4) else if j = 4 then -I * ↑(h 1)
        else if j = 5 then -I * ↑(h 2) else ↑(h 0)
      else if j = 0 then -↑(h 6) else if j = 1 then ↑(h 5) else if j = 2 then -I * ↑(h 4)
        else if j = 3 then -I * ↑(h 3) else if j = 4 then I * ↑(h 2) else if j = 5 then I * ↑(h 1)
        else ↑(h 0) := rfl

/-- Explicit $8 \times 8$ system matrix `z I - A` corresponding to right-multiplication
`R (z I - H₂) = I`. -/
def exampleTwoSystemMatrix (z : ℂ) (h : Fin 7 → ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (exampleTwoDisplayedSystemMatrix z h)ᵀ

/-- Unfolding lemma for `exampleTwoSystemMatrix`. -/
theorem exampleTwoSystemMatrix_def (z : ℂ) (h : Fin 7 → ℝ) :
    exampleTwoSystemMatrix z h = (exampleTwoDisplayedSystemMatrix z h)ᵀ := rfl

private def exampleTwoPhaseIdx (i j : Fin 7) : ZMod 4 :=
  if i = 0 then if j = 5 ∨ j = 6 then 2 else 0
  else if i = 1 then if j = 3 ∨ j = 6 then 3 else if j = 4 ∨ j = 5 then 1 else 0
  else if i = 2 then if j = 3 ∨ j = 5 then 1 else if j = 4 ∨ j = 6 then 3 else 0
  else if i = 3 then if j = 1 ∨ j = 6 then 1 else if j = 2 ∨ j = 5 then 3 else 0
  else if i = 4 then if j = 1 ∨ j = 5 then 3 else if j = 2 ∨ j = 6 then 1 else 0
  else if i = 5 then
    if j = 0 ∨ j = 6 then 2 else if j = 1 ∨ j = 2 then 3 else if j = 3 ∨ j = 4 then 1 else 0
  else if j = 0 ∨ j = 5 then 2 else if j = 1 ∨ j = 2 then 1 else if j = 3 ∨ j = 4 then 3 else 0

private lemma exampleTwoPhase_table :
    ∀ p : Fin 7 × Fin 7, p.1 ≠ p.2 →
      pauliMulPhaseKey (exampleTwoKey p.1)
          (pauliCompose (exampleTwoKey p.1) (exampleTwoKey p.2)) =
        exampleTwoPhaseIdx p.1 p.2 := by decide

private lemma exampleTwoAlgoMatrix_succ_succ_eval (h : Fin 7 → ℝ) (i j : Fin 7) (hij : i ≠ j) :
    exampleTwoAlgoMatrix h i.succ j.succ =
      QuantumInformation.pauliPhase (exampleTwoPhaseIdx j i) *
        (h (exampleTwoCompIdx j i) : ℂ) := by
  rw [exampleTwoAlgoMatrix_def,
    pauliAlgoMatrix_succ_succ_of_ne isPauliComposeClosed_exampleTwoSupport _ _ hij]
  simp only [exampleTwoKeyEquiv_apply]
  rw [pauliPhaseCoeff_def, exampleTwoPhase_table (j, i) hij.symm,
    exampleTwoCompose_table (j, i) hij.symm, exampleTwoCoeff_exampleTwoKey, mul_comm]

/-- Explicit computation of all 64 entries of `z • 1 - exampleTwoAlgoMatrix h`. -/
theorem exampleTwoSystemMatrix_eq (z : ℂ) (h : Fin 7 → ℝ) :
    z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h = exampleTwoSystemMatrix z h := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, exampleTwoSystemMatrix_def,
    Matrix.transpose_apply]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rw [Matrix.one_apply_eq, mul_one, exampleTwoAlgoMatrix_def,
      pauliAlgoMatrix_zero_zero zero_notMem_exampleTwoSupport, sub_zero]
    simp [exampleTwoDisplayedSystemMatrix]
  · rw [Matrix.one_apply_ne (Fin.succ_ne_zero j').symm, mul_zero, zero_sub,
      exampleTwoAlgoMatrix_def, pauliAlgoMatrix_zero_succ, exampleTwoKeyEquiv_apply,
      exampleTwoCoeff_exampleTwoKey]; fin_cases j' <;> simp [exampleTwoDisplayedSystemMatrix]
  · rw [Matrix.one_apply_ne (Fin.succ_ne_zero i'), mul_zero, zero_sub,
      exampleTwoAlgoMatrix_def, pauliAlgoMatrix_succ_zero, exampleTwoKeyEquiv_apply,
      exampleTwoCoeff_exampleTwoKey]; fin_cases i' <;> simp [exampleTwoDisplayedSystemMatrix]
  · by_cases hij : i' = j'
    · subst hij; rw [Matrix.one_apply_eq, mul_one, exampleTwoAlgoMatrix_def,
        pauliAlgoMatrix_succ_succ_diag zero_notMem_exampleTwoSupport, sub_zero]
      fin_cases i' <;> simp [exampleTwoDisplayedSystemMatrix]
    · rw [Matrix.one_apply_ne (Fin.succ_injective _ |>.ne hij), mul_zero, zero_sub,
        exampleTwoAlgoMatrix_succ_succ_eval h i' j' hij]
      fin_cases i' <;> fin_cases j' <;> first
        | exact absurd rfl hij
        | simp [exampleTwoCompIdx, exampleTwoPhaseIdx, exampleTwoDisplayedSystemMatrix]

/-- The displayed matrix `exampleTwoDisplayedSystemMatrix z h` equals
`z • 1 - (exampleTwoAlgoMatrix h)ᵀ`. -/
theorem exampleTwoDisplayedSystemMatrix_eq_transpose (z : ℂ) (h : Fin 7 → ℝ) :
    exampleTwoDisplayedSystemMatrix z h =
      z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - (exampleTwoAlgoMatrix h)ᵀ := by
  have hsys := congrArg Matrix.transpose (exampleTwoSystemMatrix_eq z h)
  rw [exampleTwoSystemMatrix_def, Matrix.transpose_transpose, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one] at hsys; exact hsys.symm

/-- Transpose identity relating `exampleTwoDisplayedSystemMatrix z h` to
`z • 1 - exampleTwoAlgoMatrix h`. -/
theorem exampleTwoDisplayedSystemMatrix_eq_sub_transpose (z : ℂ) (h : Fin 7 → ℝ) :
    exampleTwoDisplayedSystemMatrix z h =
      (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h)ᵀ := by
  rw [exampleTwoDisplayedSystemMatrix_eq_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one]

private lemma exampleTwoAlgoMatrix_det_eq_zero_iff (h : Fin 7 → ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).det = 0 ↔
      z ∉ _root_.resolventSet ℂ (exampleTwoHamiltonian h) := by
  rw [exampleTwoAlgoMatrix_def, ← mem_spectrum_iff_det_eq_zero,
    ← spectrum_pauliHamiltonian_eq_spectrum_pauliAlgoMatrix zero_notMem_exampleTwoSupport
      isPauliComposeClosed_exampleTwoSupport, ← exampleTwoHamiltonian_def,
    _root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff, not_not]

/-- Both `z • 1 - A` and `z • 1 - Aᵀ` share the same determinant, `(0, 0)`-adjugate
entry, and first column of the inverse for all `h : Fin 7 → ℝ` and `z : ℂ`. -/
theorem exampleTwoDisplayedSystemMatrix_invariants (z : ℂ) (h : Fin 7 → ℝ) :
    (exampleTwoDisplayedSystemMatrix z h).det =
        (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).det ∧
      (exampleTwoDisplayedSystemMatrix z h).adjugate 0 0 =
        (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).adjugate 0 0 ∧
      ∀ i : Fin 8,
        (exampleTwoDisplayedSystemMatrix z h)⁻¹ i 0 =
          (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h)⁻¹ i 0 := by
  rw [exampleTwoDisplayedSystemMatrix_eq_sub_transpose]
  refine ⟨Matrix.det_transpose _, by rw [← Matrix.adjugate_transpose]; rfl, fun i ↦ ?_⟩
  by_cases hz : z ∈ _root_.resolventSet ℂ (exampleTwoHamiltonian h)
  · have hunitT :
        IsUnit ((z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h)ᵀ).det := by
      have hzA := hz
      rw [exampleTwoHamiltonian_def, resolventSet_pauliHamiltonian_eq
        zero_notMem_exampleTwoSupport isPauliComposeClosed_exampleTwoSupport,
        ← exampleTwoAlgoMatrix_def] at hzA
      rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det, ← Algebra.algebraMap_eq_smul_one]
      exact _root_.spectrum.mem_resolventSet_iff.mp hzA
    have hmul := (resolvent_pauliAlgoMatrix_mulVec zero_notMem_exampleTwoSupport
      isPauliComposeClosed_exampleTwoSupport (exampleTwoCoeff h) exampleTwoKeyEquiv hz).2
    rw [← exampleTwoAlgoMatrix_def, ← Matrix.transpose_one, ← Matrix.transpose_smul,
      ← Matrix.transpose_sub] at hmul
    have hi := congrFun (congrArg
      (((z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h)ᵀ)⁻¹ *ᵥ ·) hmul) i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunitT, Matrix.one_mulVec, Matrix.mulVec,
      dotProduct, Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj])
        (fun h0 ↦ absurd (Finset.mem_univ 0) h0)] at hi
    simp only [Pi.single_eq_same, mul_one] at hi
    rw [← resolvent_eq_smul_one_sub_inv]; exact hi.symm
  · have hdet0 := (exampleTwoAlgoMatrix_det_eq_zero_iff h z).mpr hz
    rw [Matrix.inv_def, Matrix.inv_def, hdet0, Matrix.det_transpose, hdet0, Ring.inverse_zero,
      zero_smul, zero_smul]

/-- Explicit counterexample on `h = fun _ ↦ 1`: `exampleTwoDisplayedSystemMatrix z h` differs from
`z • 1 - exampleTwoAlgoMatrix h` at entry `(2, 4)` (`I ≠ -I`), while determinant,
`(0, 0)`-adjugate, and the first column of the inverse coincide identically for all `z : ℂ`. -/
theorem exampleTwo_displayed_matrix_ne_algoMatrix_counterexample (z : ℂ) :
    let h : Fin 7 → ℝ := fun _ ↦ 1
    exampleTwoDisplayedSystemMatrix z h ≠
        z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h ∧
      (exampleTwoDisplayedSystemMatrix z h) 2 4 = Complex.I ∧
      (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h) 2 4 = -Complex.I ∧
      (exampleTwoDisplayedSystemMatrix z h).det =
        (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).det ∧
      (exampleTwoDisplayedSystemMatrix z h).adjugate 0 0 =
        (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).adjugate 0 0 ∧
      ∀ i : Fin 8,
        (exampleTwoDisplayedSystemMatrix z h)⁻¹ i 0 =
          (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h)⁻¹ i 0 := by
  intro h
  have hd24 : (exampleTwoDisplayedSystemMatrix z h) 2 4 = I := by
    simp [exampleTwoDisplayedSystemMatrix, h]
  have hs24 : (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h) 2 4 = -I := by
    rw [exampleTwoSystemMatrix_eq, exampleTwoSystemMatrix_def, Matrix.transpose_apply]
    simp [exampleTwoDisplayedSystemMatrix, h]
  have hne : exampleTwoDisplayedSystemMatrix z h ≠
      z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h := fun heq ↦ by
    have h24 := congrFun (congrFun heq 2) 4
    rw [hd24, hs24] at h24; exact absurd (congrArg Complex.im h24) (by norm_num)
  exact ⟨hne, hd24, hs24, exampleTwoDisplayedSystemMatrix_invariants z h⟩

end ExplicitMatrices

/-! ### 3. Block Similarity of $\det(z I - A)$, $\mathrm{Ad}^{(00)}$, and $r_0(z)$ -/

section BlockSimilarityAndDeterminant

/-- Quadratic coupling parameter $\mu = h_2^2 + h_3^2 + h_4^2 + h_5^2 + h_6^2 + h_7^2$
(in 0-based `Fin 7`: `h 1 ^ 2 + ... + h 6 ^ 2`). -/
def exampleTwoMu (h : Fin 7 → ℝ) : ℝ :=
  h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2 + h 4 ^ 2 + h 5 ^ 2 + h 6 ^ 2

/-- Unfolding lemma for `exampleTwoMu`. -/
theorem exampleTwoMu_def (h : Fin 7 → ℝ) :
    exampleTwoMu h = h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2 + h 4 ^ 2 + h 5 ^ 2 + h 6 ^ 2 := rfl

/-- Cross coupling parameter $\nu = 2 h_2 h_3 + 2 h_4 h_5 - 2 h_6 h_7$
(in 0-based `Fin 7`: `2 * h 1 * h 2 + 2 * h 3 * h 4 - 2 * h 5 * h 6`). -/
def exampleTwoNu (h : Fin 7 → ℝ) : ℝ := 2 * h 1 * h 2 + 2 * h 3 * h 4 - 2 * h 5 * h 6

/-- Unfolding lemma for `exampleTwoNu`. -/
theorem exampleTwoNu_def (h : Fin 7 → ℝ) :
    exampleTwoNu h = 2 * h 1 * h 2 + 2 * h 3 * h 4 - 2 * h 5 * h 6 := rfl

/-- Sum-of-squares identity `μ + ν = (h 1 + h 2)^2 + (h 3 + h 4)^2 + (h 5 - h 6)^2`. -/
theorem exampleTwoMu_add_nu_eq (h : Fin 7 → ℝ) :
    exampleTwoMu h + exampleTwoNu h = (h 1 + h 2) ^ 2 + (h 3 + h 4) ^ 2 + (h 5 - h 6) ^ 2 := by
  rw [exampleTwoMu_def, exampleTwoNu_def]; ring

/-- Sum-of-squares identity `μ - ν = (h 1 - h 2)^2 + (h 3 - h 4)^2 + (h 5 + h 6)^2`. -/
theorem exampleTwoMu_sub_nu_eq (h : Fin 7 → ℝ) :
    exampleTwoMu h - exampleTwoNu h = (h 1 - h 2) ^ 2 + (h 3 - h 4) ^ 2 + (h 5 + h 6) ^ 2 := by
  rw [exampleTwoMu_def, exampleTwoNu_def]; ring

/-- Nonnegativity `0 ≤ μ + ν`. -/
theorem exampleTwoMu_add_nu_nonneg (h : Fin 7 → ℝ) : 0 ≤ exampleTwoMu h + exampleTwoNu h := by
  rw [exampleTwoMu_add_nu_eq]; positivity

/-- Nonnegativity `0 ≤ μ - ν`. -/
theorem exampleTwoMu_sub_nu_nonneg (h : Fin 7 → ℝ) : 0 ≤ exampleTwoMu h - exampleTwoNu h := by
  rw [exampleTwoMu_sub_nu_eq]; positivity

/-- The $4 \times 4$ quaternion-type matrix `w • 1 - Q(a, b, c)` appearing in both diagonal
blocks after change of basis. -/
def quatBlock (w a b c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = j then w else if i = 0 then if j = 1 then -a else if j = 2 then -b else -c
    else if j = 0 then if i = 1 then -a else if i = 2 then -b else -c
    else if i = 1 then if j = 2 then -I * c else I * b
    else if i = 2 then if j = 1 then I * c else -I * a else if j = 1 then -I * b else I * a

/-- Unfolding lemma for `quatBlock`. -/
theorem quatBlock_def (w a b c : ℂ) :
    quatBlock w a b c = Matrix.of fun i j : Fin 4 ↦
      if i = j then w else if i = 0 then if j = 1 then -a else if j = 2 then -b else -c
      else if j = 0 then if i = 1 then -a else if i = 2 then -b else -c
      else if i = 1 then if j = 2 then -I * c else I * b
      else if i = 2 then if j = 1 then I * c else -I * a
      else if j = 1 then -I * b else I * a := rfl

/-- The `(0, 0)` entry of `quatBlock w a b c` is `w`. -/
@[simp] theorem quatBlock_zero_zero (w a b c : ℂ) : quatBlock w a b c 0 0 = w := by
  simp [quatBlock_def]

/-- Quaternion-block conjugation identity:
`quatBlock w a b c * quatBlock w (-a) (-b) (-c) = (w^2 - (a^2 + b^2 + c^2)) • 1`. -/
theorem quatBlock_mul_conj (w a b c : ℂ) :
    quatBlock w a b c * quatBlock w (-a) (-b) (-c) =
      (w ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quatBlock_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Commuted quaternion-block conjugation identity:
`quatBlock w (-a) (-b) (-c) * quatBlock w a b c = (w^2 - (a^2 + b^2 + c^2)) • 1`. -/
theorem quatBlock_conj_mul (w a b c : ℂ) :
    quatBlock w (-a) (-b) (-c) * quatBlock w a b c =
      (w ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simpa using quatBlock_mul_conj w (-a) (-b) (-c)

/-- Determinant of `quatBlock w a b c` equals `(w^2 - (a^2 + b^2 + c^2))^2`. -/
theorem quatBlock_det (w a b c : ℂ) :
    (quatBlock w a b c).det = (w ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := by
  rw [Matrix.det_fin_four, quatBlock_def]; simp; ring_nf; simp only [Complex.I_sq]; ring

/-- Explicit inverse of `quatBlock w a b c` when `w^2 ≠ a^2 + b^2 + c^2`. -/
theorem quatBlock_inv (w a b c : ℂ) (hw : w ^ 2 ≠ a ^ 2 + b ^ 2 + c ^ 2) :
    (quatBlock w a b c)⁻¹ = (w ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2))⁻¹ • quatBlock w (-a) (-b) (-c) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, quatBlock_conj_mul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hw),
    one_smul]

/-- Explicit `(0, 0)` entry of `(quatBlock w a b c)⁻¹` when `w^2 ≠ a^2 + b^2 + c^2`. -/
theorem quatBlock_inv_zero_zero (w a b c : ℂ) (hw : w ^ 2 ≠ a ^ 2 + b ^ 2 + c ^ 2) :
    (quatBlock w a b c)⁻¹ 0 0 = w / (w ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) := by
  rw [quatBlock_inv _ _ _ _ hw, Matrix.smul_apply, smul_eq_mul, quatBlock_zero_zero]
  exact (div_eq_inv_mul w _).symm

/-- Canonical equivalence `Fin 8 ≃ Fin 4 ⊕ Fin 4` splitting indices `0..3` and `4..7`. -/
def finFourSumEquiv : Fin 8 ≃ Fin 4 ⊕ Fin 4 :=
  (Fin.castOrderIso (by norm_num : 8 = 4 + 4)).toEquiv.trans finSumFinEquiv.symm

private lemma finFourSumEquiv_apply (i : Fin 8) :
    finFourSumEquiv i =
      if hi : i.val < 4 then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - 4, by omega⟩ := by
  fin_cases i <;> decide

private lemma reindex_fromBlocks_diag (B₁ B₂ : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 8) :
    Matrix.reindex finFourSumEquiv.symm finFourSumEquiv.symm
        (Matrix.fromBlocks B₁ 0 0 B₂) i j =
      if hi : i.val < 4 then
        if hj : j.val < 4 then B₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < 4 then 0 else B₂ ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩ := by
  rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, finFourSumEquiv_apply i,
    finFourSumEquiv_apply j]; split_ifs <;> rfl

/-- Constant orthogonal-like basis-change matrix `P` pairing `(e₀ ± e₁, e₂ ± e₃, e₄ ± e₅,
e₆ ∓ e₇)`. -/
def exampleTwoP : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j : Fin 8 ↦
    if i = 0 then if j = 0 ∨ j = 4 then 1 else 0
    else if i = 1 then if j = 0 then 1 else if j = 4 then -1 else 0
    else if i = 2 then if j = 1 ∨ j = 5 then 1 else 0
    else if i = 3 then if j = 1 then 1 else if j = 5 then -1 else 0
    else if i = 4 then if j = 2 ∨ j = 6 then 1 else 0
    else if i = 5 then if j = 2 then 1 else if j = 6 then -1 else 0
    else if i = 6 then if j = 3 ∨ j = 7 then 1 else 0
    else if j = 7 then 1 else if j = 3 then -1 else 0

/-- Unfolding lemma for `exampleTwoP`. -/
theorem exampleTwoP_def :
    exampleTwoP = Matrix.of fun i j : Fin 8 ↦
      if i = 0 then if j = 0 ∨ j = 4 then 1 else 0
      else if i = 1 then if j = 0 then 1 else if j = 4 then -1 else 0
      else if i = 2 then if j = 1 ∨ j = 5 then 1 else 0
      else if i = 3 then if j = 1 then 1 else if j = 5 then -1 else 0
      else if i = 4 then if j = 2 ∨ j = 6 then 1 else 0
      else if i = 5 then if j = 2 then 1 else if j = 6 then -1 else 0
      else if i = 6 then if j = 3 ∨ j = 7 then 1 else 0
      else if j = 7 then 1 else if j = 3 then -1 else 0 := rfl

/-- Inverse change-of-basis matrix `P⁻¹ = (1/2) • Pᵀ`. -/
noncomputable def exampleTwoPInv : Matrix (Fin 8) (Fin 8) ℂ := (1 / 2 : ℂ) • exampleTwoPᵀ

/-- Unfolding lemma for `exampleTwoPInv`. -/
theorem exampleTwoPInv_def : exampleTwoPInv = (1 / 2 : ℂ) • exampleTwoPᵀ := rfl

/-- `exampleTwoP * exampleTwoPInv = 1`. -/
theorem exampleTwoP_mul_exampleTwoPInv : exampleTwoP * exampleTwoPInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleTwoPInv_def, exampleTwoP_def, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

/-- `exampleTwoPInv * exampleTwoP = 1`. -/
theorem exampleTwoPInv_mul_exampleTwoP : exampleTwoPInv * exampleTwoP = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleTwoPInv_def, exampleTwoP_def, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

/-- `exampleTwoP` has unit determinant (`IsUnit exampleTwoP.det`). -/
theorem isUnit_det_exampleTwoP : IsUnit exampleTwoP.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact ⟨⟨exampleTwoP, exampleTwoPInv, exampleTwoP_mul_exampleTwoPInv,
    exampleTwoPInv_mul_exampleTwoP⟩, rfl⟩

private def exampleTwoBlockDiag (z : ℂ) (h : Fin 7 → ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.reindex finFourSumEquiv.symm finFourSumEquiv.symm
    (Matrix.fromBlocks
      (quatBlock (z - (h 0 : ℂ)) ((h 1 : ℂ) + (h 2 : ℂ)) ((h 3 : ℂ) + (h 4 : ℂ))
        ((h 5 : ℂ) - (h 6 : ℂ))) 0 0
      (quatBlock (z + (h 0 : ℂ)) ((h 1 : ℂ) - (h 2 : ℂ)) ((h 3 : ℂ) - (h 4 : ℂ))
        ((h 5 : ℂ) + (h 6 : ℂ))))

private lemma exampleTwoSystemMatrix_mul_P_aux (z : ℂ) (h : Fin 7 → ℝ) (i j : Fin 8)
    (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) :
    (exampleTwoSystemMatrix z h * exampleTwoP) i j =
      (exampleTwoP * exampleTwoBlockDiag z h) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_eight,
    exampleTwoSystemMatrix_def, exampleTwoBlockDiag]
  rcases hi with rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, exampleTwoP_def, reindex_fromBlocks_diag,
      Matrix.of_apply, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceLT, Nat.reduceSub, ↓reduceIte, ↓reduceDIte, or_self, or_true, true_or, mul_zero,
      zero_mul, add_zero, zero_add, one_mul, neg_mul] <;>
    simp [exampleTwoDisplayedSystemMatrix_def, quatBlock_def] <;> ring

private lemma exampleTwoSystemMatrix_mul_P_aux' (z : ℂ) (h : Fin 7 → ℝ) (i j : Fin 8)
    (hi : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) :
    (exampleTwoSystemMatrix z h * exampleTwoP) i j =
      (exampleTwoP * exampleTwoBlockDiag z h) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_eight,
    exampleTwoSystemMatrix_def, exampleTwoBlockDiag]
  rcases hi with rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, exampleTwoP_def, reindex_fromBlocks_diag,
      Matrix.of_apply, Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceLT, Nat.reduceSub, ↓reduceIte, ↓reduceDIte, or_self, or_true, true_or, mul_zero,
      zero_mul, add_zero, zero_add, one_mul, neg_mul] <;>
    simp [exampleTwoDisplayedSystemMatrix_def, quatBlock_def] <;> ring

private lemma exampleTwoSystemMatrix_mul_P (z : ℂ) (h : Fin 7 → ℝ) :
    exampleTwoSystemMatrix z h * exampleTwoP = exampleTwoP * exampleTwoBlockDiag z h := by
  ext i j; fin_cases i <;> first
    | exact exampleTwoSystemMatrix_mul_P_aux z h _ j (by decide)
    | exact exampleTwoSystemMatrix_mul_P_aux' z h _ j (by decide)

/-- Block similarity factorization: conjugating `z • 1 - exampleTwoAlgoMatrix h` by `exampleTwoP`
splits it into two $4 \times 4$ `quatBlock` blocks. -/
theorem exampleTwo_block_similarity (z : ℂ) (h : Fin 7 → ℝ) :
    exampleTwoPInv * (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h) *
        exampleTwoP =
      Matrix.reindex finFourSumEquiv.symm finFourSumEquiv.symm
        (Matrix.fromBlocks
          (quatBlock (z - (h 0 : ℂ)) ((h 1 : ℂ) + (h 2 : ℂ)) ((h 3 : ℂ) + (h 4 : ℂ))
            ((h 5 : ℂ) - (h 6 : ℂ))) 0 0
          (quatBlock (z + (h 0 : ℂ)) ((h 1 : ℂ) - (h 2 : ℂ)) ((h 3 : ℂ) - (h 4 : ℂ))
            ((h 5 : ℂ) + (h 6 : ℂ)))) := by
  rw [exampleTwoSystemMatrix_eq, mul_assoc, exampleTwoSystemMatrix_mul_P, ← mul_assoc,
    exampleTwoPInv_mul_exampleTwoP, one_mul, exampleTwoBlockDiag]

/-- Exact determinant factorization for all `z : ℂ`:
$\det(zI - A) = [(z + h_1)^2 - \mu + \nu]^2 [(z - h_1)^2 - \mu - \nu]^2$. -/
theorem exampleTwo_det (z : ℂ) (h : Fin 7 → ℝ) :
    (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).det =
      ((z + (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ)) ^ 2 *
        ((z - (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ)) ^ 2 := by
  have hsim := congrArg Matrix.det (exampleTwo_block_similarity z h)
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    exampleTwoPInv_mul_exampleTwoP, Matrix.det_one, one_mul, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁, quatBlock_det, quatBlock_det] at hsim
  rw [hsim, show ((h 1 : ℂ) + (h 2 : ℂ)) ^ 2 + ((h 3 : ℂ) + (h 4 : ℂ)) ^ 2 +
      ((h 5 : ℂ) - (h 6 : ℂ)) ^ 2 = (exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ) by
      exact_mod_cast (exampleTwoMu_add_nu_eq h).symm,
    show ((h 1 : ℂ) - (h 2 : ℂ)) ^ 2 + ((h 3 : ℂ) - (h 4 : ℂ)) ^ 2 +
      ((h 5 : ℂ) + (h 6 : ℂ)) ^ 2 = (exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ) by
      exact_mod_cast (exampleTwoMu_sub_nu_eq h).symm]
  ring

private lemma exampleTwo_block_factors_ne_zero (h : Fin 7 → ℝ) {z : ℂ}
    (hz : z ∈ _root_.resolventSet ℂ (exampleTwoHamiltonian h)) :
    ((z + (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ) ≠ 0) ∧
      ((z - (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ) ≠ 0) := by
  have hdet_ne : (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).det ≠ 0 :=
    (exampleTwoAlgoMatrix_det_eq_zero_iff h z).not.mpr (not_not.mpr hz)
  rw [exampleTwo_det] at hdet_ne
  exact ⟨fun h1 ↦ hdet_ne (by simp [h1]), fun h2 ↦ hdet_ne (by simp [h2])⟩

private lemma quatBlock_inv_mul (w a b c : ℂ) (hw : w ^ 2 ≠ a ^ 2 + b ^ 2 + c ^ 2) :
    (quatBlock w a b c)⁻¹ * quatBlock w a b c = 1 := by
  rw [quatBlock_inv _ _ _ _ hw, Matrix.smul_mul, quatBlock_conj_mul, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr hw), one_smul]

/-- Partial-fraction formula for `_root_.resolvent (exampleTwoAlgoMatrix h) z 0 0` on
`_root_.resolventSet ℂ (exampleTwoHamiltonian h)`. -/
theorem exampleTwo_resolvent_00_partial (h : Fin 7 → ℝ) {z : ℂ}
    (hz : z ∈ _root_.resolventSet ℂ (exampleTwoHamiltonian h)) :
    _root_.resolvent (exampleTwoAlgoMatrix h) z 0 0 =
      (1 / 2 : ℂ) *
        ((z + (h 0 : ℂ)) /
            ((z + (h 0 : ℂ)) ^ 2 - ((exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ))) +
          (z - (h 0 : ℂ)) /
            ((z - (h 0 : ℂ)) ^ 2 - ((exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ)))) := by
  obtain ⟨hne2, hne1⟩ := exampleTwo_block_factors_ne_zero h hz
  let a1 : ℂ := h 1 + h 2; let b1 : ℂ := h 3 + h 4; let c1 : ℂ := h 5 - h 6
  let a2 : ℂ := h 1 - h 2; let b2 : ℂ := h 3 - h 4; let c2 : ℂ := h 5 + h 6
  have hp : a1 ^ 2 + b1 ^ 2 + c1 ^ 2 = (exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ) := by
    dsimp only [a1, b1, c1]; exact_mod_cast (exampleTwoMu_add_nu_eq h).symm
  have hm : a2 ^ 2 + b2 ^ 2 + c2 ^ 2 = (exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ) := by
    dsimp only [a2, b2, c2]; exact_mod_cast (exampleTwoMu_sub_nu_eq h).symm
  have hsq1 : (z - (h 0 : ℂ)) ^ 2 ≠ a1 ^ 2 + b1 ^ 2 + c1 ^ 2 := by
    rw [hp]; exact sub_ne_zero.mp (by convert hne1 using 1; ring)
  have hsq2 : (z + (h 0 : ℂ)) ^ 2 ≠ a2 ^ 2 + b2 ^ 2 + c2 ^ 2 := by
    rw [hm]; exact sub_ne_zero.mp (by convert hne2 using 1; ring)
  let B1 := quatBlock (z - (h 0 : ℂ)) a1 b1 c1; let B2 := quatBlock (z + (h 0 : ℂ)) a2 b2 c2
  let Dinv : Matrix (Fin 8) (Fin 8) ℂ :=
    Matrix.reindex finFourSumEquiv.symm finFourSumEquiv.symm (Matrix.fromBlocks B1⁻¹ 0 0 B2⁻¹)
  have hD : Dinv * (exampleTwoPInv * (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) -
      exampleTwoAlgoMatrix h) * exampleTwoP) = 1 := by
    rw [exampleTwo_block_similarity z h]
    change (Matrix.reindexAlgEquiv ℂ ℂ finFourSumEquiv.symm) (Matrix.fromBlocks B1⁻¹ 0 0 B2⁻¹) *
        (Matrix.reindexAlgEquiv ℂ ℂ finFourSumEquiv.symm) (Matrix.fromBlocks B1 0 0 B2) = 1
    rw [← map_mul, Matrix.fromBlocks_multiply, quatBlock_inv_mul _ _ _ _ hsq1,
      quatBlock_inv_mul _ _ _ _ hsq2]; simp
  have hMinv : (exampleTwoP * Dinv * exampleTwoPInv) *
      (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h) = 1 := by
    rw [show (exampleTwoP * Dinv * exampleTwoPInv) * (z • 1 - exampleTwoAlgoMatrix h) =
        exampleTwoP * (Dinv * (exampleTwoPInv * (z • 1 - exampleTwoAlgoMatrix h) *
          exampleTwoP)) * exampleTwoPInv by
        simp only [mul_assoc, exampleTwoP_mul_exampleTwoPInv, mul_one],
      hD, mul_one, exampleTwoP_mul_exampleTwoPInv]
  rw [resolvent_eq_smul_one_sub_inv, Matrix.inv_eq_left_inv hMinv]
  have hP0 : ∀ k : Fin 8, exampleTwoP 0 k = if k = 0 ∨ k = 4 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [exampleTwoP_def]
  have hPInv0 : ∀ k : Fin 8, exampleTwoPInv k 0 = if k = 0 ∨ k = 4 then (1 / 2 : ℂ) else 0 :=
    fun k ↦ by fin_cases k <;> simp [exampleTwoPInv_def, exampleTwoP_def]
  have hD0 : Dinv 0 4 = 0 ∧ Dinv 4 0 = 0 ∧ Dinv 0 0 = B1⁻¹ 0 0 ∧ Dinv 4 4 = B2⁻¹ 0 0 := by
    dsimp only [Dinv]; simp [reindex_fromBlocks_diag]
  have h00 : (exampleTwoP * Dinv * exampleTwoPInv) 0 0 = (1 / 2 : ℂ) * (B2⁻¹ 0 0 + B1⁻¹ 0 0) := by
    rw [Matrix.mul_apply, Fin.sum_univ_eight]
    simp only [Matrix.mul_apply, Fin.sum_univ_eight, hP0, hPInv0, Fin.isValue, true_or, or_true,
      ↓reduceIte, Fin.reduceEq, or_self, mul_zero, zero_mul, add_zero, zero_add, hD0]
    ring
  rw [h00, quatBlock_inv_zero_zero _ _ _ _ hsq1, quatBlock_inv_zero_zero _ _ _ _ hsq2, hp, hm]

/-- Combined rational formula for `_root_.resolvent (exampleTwoAlgoMatrix h) z 0 0`,
valid unconditionally for all `z : ℂ`. -/
theorem exampleTwo_resolvent_00 (h : Fin 7 → ℝ) (z : ℂ) :
    _root_.resolvent (exampleTwoAlgoMatrix h) z 0 0 =
      (z ^ 3 - ((h 0 : ℂ) ^ 2 + (exampleTwoMu h : ℂ)) * z - (h 0 : ℂ) * (exampleTwoNu h : ℂ)) /
        (((z + (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ)) *
          ((z - (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ))) := by
  by_cases hz : z ∈ _root_.resolventSet ℂ (exampleTwoHamiltonian h)
  · obtain ⟨hne2, hne1⟩ := exampleTwo_block_factors_ne_zero h hz
    rw [exampleTwo_resolvent_00_partial h hz, ← sub_add, ← sub_sub]
    field_simp [hne2, hne1]; ring
  · have hdet0 := (exampleTwoAlgoMatrix_det_eq_zero_iff h z).mpr hz
    have hden0 : ((z + (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ)) *
        ((z - (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ)) = 0 := by
      rw [exampleTwo_det, ← mul_pow] at hdet0; exact eq_zero_of_pow_eq_zero hdet0
    rw [exampleTwoAlgoMatrix_def, resolvent_pauliAlgoMatrix_apply_zero,
      ← exampleTwoAlgoMatrix_def, hdet0, div_zero, hden0, div_zero]

private lemma continuous_adjugate_smul_one_sub_zero_zero (M : Matrix (Fin 8) (Fin 8) ℂ) :
    Continuous (fun z : ℂ ↦ (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - M).adjugate 0 0) := by
  simp_rw [Matrix.adjugate_apply, Matrix.det_apply']
  refine Differentiable.continuous (Differentiable.fun_sum fun σ _ ↦
    Differentiable.const_mul (Differentiable.fun_finsetProd fun k _ ↦ ?_) _)
  by_cases hk : σ k = 0
  · simp [hk, Matrix.updateRow_apply]
  · simp only [Matrix.updateRow_apply, hk, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    exact (differentiable_id.mul_const _).sub_const _

/-- Exact `(0, 0)`-cofactor identity for all `z : ℂ`:
$\mathrm{Ad}^{(00)}_{zI-A} = [(z+h_1)^2-\mu+\nu][(z-h_1)^2-\mu-\nu][z^3-(h_1^2+\mu)z-h_1\nu]$.
-/
theorem exampleTwo_adjugate_00 (h : Fin 7 → ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).adjugate 0 0 =
      ((z + (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ)) *
        ((z - (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ)) *
        (z ^ 3 - ((h 0 : ℂ) ^ 2 + (exampleTwoMu h : ℂ)) * z -
          (h 0 : ℂ) * (exampleTwoNu h : ℂ)) := by
  let g : ℂ → ℂ := fun w ↦
    ((w + (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ)) *
      ((w - (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ)) *
      (w ^ 3 - ((h 0 : ℂ) ^ 2 + (exampleTwoMu h : ℂ)) * w - (h 0 : ℂ) * (exampleTwoNu h : ℂ))
  have hev :
      (fun w ↦ (w • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).adjugate 0 0)
        =ᶠ[𝓝[≠] z] g := by
    have hfin : (spectrum ℂ (exampleTwoHamiltonian h) \ {z}).Finite :=
      (Matrix.finite_spectrum _).subset Set.sdiff_subset
    filter_upwards [nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds (fun hw ↦ hw.2 rfl)),
      self_mem_nhdsWithin] with w hw1 hw2
    have hwR : w ∈ _root_.resolventSet ℂ (exampleTwoHamiltonian h) :=
      _root_.spectrum.mem_resolventSet_iff.mpr <|
        _root_.spectrum.notMem_iff.mp fun hwS ↦ hw1 ⟨hwS, hw2⟩
    obtain ⟨hd2, hd1⟩ := exampleTwo_block_factors_ne_zero h hwR
    have hres := exampleTwo_resolvent_00 h w
    rw [exampleTwoAlgoMatrix_def, resolvent_pauliAlgoMatrix_apply_zero,
      ← exampleTwoAlgoMatrix_def, exampleTwo_det] at hres
    exact mul_right_cancel₀ (mul_ne_zero hd2 hd1) (by
      dsimp only [g]
      rw [(div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hd2) (pow_ne_zero 2 hd1))
        (mul_ne_zero hd2 hd1)).mp hres]; ring)
  exact tendsto_nhds_unique
    (((continuous_adjugate_smul_one_sub_zero_zero _).tendsto z).mono_left nhdsWithin_le_nhds)
    (((by fun_prop : Continuous g).tendsto z).mono_left nhdsWithin_le_nhds |>.congr' hev.symm)

/-- Spectral pole $z_1^+ = -h_1 + \sqrt{\mu - \nu}$. -/
noncomputable def exampleTwoPole1Pos (h : Fin 7 → ℝ) : ℝ :=
  -h 0 + Real.sqrt (exampleTwoMu h - exampleTwoNu h)

/-- Unfolding lemma for `exampleTwoPole1Pos`. -/
theorem exampleTwoPole1Pos_def (h : Fin 7 → ℝ) :
    exampleTwoPole1Pos h = -h 0 + Real.sqrt (exampleTwoMu h - exampleTwoNu h) := rfl

/-- Spectral pole $z_1^- = -h_1 - \sqrt{\mu - \nu}$. -/
noncomputable def exampleTwoPole1Neg (h : Fin 7 → ℝ) : ℝ :=
  -h 0 - Real.sqrt (exampleTwoMu h - exampleTwoNu h)

/-- Unfolding lemma for `exampleTwoPole1Neg`. -/
theorem exampleTwoPole1Neg_def (h : Fin 7 → ℝ) :
    exampleTwoPole1Neg h = -h 0 - Real.sqrt (exampleTwoMu h - exampleTwoNu h) := rfl

/-- Spectral pole $z_2^+ = h_1 + \sqrt{\mu + \nu}$. -/
noncomputable def exampleTwoPole2Pos (h : Fin 7 → ℝ) : ℝ :=
  h 0 + Real.sqrt (exampleTwoMu h + exampleTwoNu h)

/-- Unfolding lemma for `exampleTwoPole2Pos`. -/
theorem exampleTwoPole2Pos_def (h : Fin 7 → ℝ) :
    exampleTwoPole2Pos h = h 0 + Real.sqrt (exampleTwoMu h + exampleTwoNu h) := rfl

/-- Spectral pole $z_2^- = h_1 - \sqrt{\mu + \nu}$. -/
noncomputable def exampleTwoPole2Neg (h : Fin 7 → ℝ) : ℝ :=
  h 0 - Real.sqrt (exampleTwoMu h + exampleTwoNu h)

/-- Unfolding lemma for `exampleTwoPole2Neg`. -/
theorem exampleTwoPole2Neg_def (h : Fin 7 → ℝ) :
    exampleTwoPole2Neg h = h 0 - Real.sqrt (exampleTwoMu h + exampleTwoNu h) := rfl

/-- Linear factorization of the first quadratic spectral factor. -/
theorem exampleTwo_factor1_eq (h : Fin 7 → ℝ) (z : ℂ) :
    (z + (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ) =
      (z - (exampleTwoPole1Pos h : ℂ)) * (z - (exampleTwoPole1Neg h : ℂ)) := by
  have hsq : (Real.sqrt (exampleTwoMu h - exampleTwoNu h) : ℂ) ^ 2 =
      (exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ) := by
    exact_mod_cast Real.sq_sqrt (exampleTwoMu_sub_nu_nonneg h)
  rw [exampleTwoPole1Pos_def, exampleTwoPole1Neg_def]; push_cast; linear_combination hsq

/-- Linear factorization of the second quadratic spectral factor. -/
theorem exampleTwo_factor2_eq (h : Fin 7 → ℝ) (z : ℂ) :
    (z - (h 0 : ℂ)) ^ 2 - (exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ) =
      (z - (exampleTwoPole2Pos h : ℂ)) * (z - (exampleTwoPole2Neg h : ℂ)) := by
  have hsq : (Real.sqrt (exampleTwoMu h + exampleTwoNu h) : ℂ) ^ 2 =
      (exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ) := by
    exact_mod_cast Real.sq_sqrt (exampleTwoMu_add_nu_nonneg h)
  rw [exampleTwoPole2Pos_def, exampleTwoPole2Neg_def]; push_cast; linear_combination hsq

/-- Pairwise distinctness of the four spectral poles under positive discriminant and disjointness
conditions. -/
theorem exampleTwo_poles_pairwise_ne (h : Fin 7 → ℝ)
    (h1 : 0 < exampleTwoMu h - exampleTwoNu h) (h2 : 0 < exampleTwoMu h + exampleTwoNu h)
    (hdisj : Disjoint
      ({(exampleTwoPole1Pos h : ℂ), (exampleTwoPole1Neg h : ℂ)} : Set ℂ)
      ({(exampleTwoPole2Pos h : ℂ), (exampleTwoPole2Neg h : ℂ)} : Set ℂ)) :
    let p₁ : ℂ := exampleTwoPole1Pos h; let p₂ : ℂ := exampleTwoPole1Neg h
    let p₃ : ℂ := exampleTwoPole2Pos h; let p₄ : ℂ := exampleTwoPole2Neg h
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ := by
  intro p₁ p₂ p₃ p₄
  have h12 : p₁ ≠ p₂ := fun heq ↦ by
    dsimp only [p₁, p₂] at heq; have hr := Complex.ofReal_injective heq
    rw [exampleTwoPole1Pos_def, exampleTwoPole1Neg_def] at hr; linarith [Real.sqrt_pos.mpr h1]
  have h34 : p₃ ≠ p₄ := fun heq ↦ by
    dsimp only [p₃, p₄] at heq; have hr := Complex.ofReal_injective heq
    rw [exampleTwoPole2Pos_def, exampleTwoPole2Neg_def] at hr; linarith [Real.sqrt_pos.mpr h2]
  rw [Set.disjoint_left] at hdisj
  exact ⟨h12, fun e ↦ hdisj (Or.inl rfl) (by dsimp only [p₁] at e; rw [e]; exact Or.inl rfl),
    fun e ↦ hdisj (Or.inl rfl) (by dsimp only [p₁] at e; rw [e]; exact Or.inr rfl),
    fun e ↦ hdisj (Or.inr rfl) (by dsimp only [p₂] at e; rw [e]; exact Or.inl rfl),
    fun e ↦ hdisj (Or.inr rfl) (by dsimp only [p₂] at e; rw [e]; exact Or.inr rfl), h34⟩

end BlockSimilarityAndDeterminant

/-! ### 4. Polynomial Non-Coprimality and Reduced Lowest Terms for `r₀` -/

section PolynomialCoprimality

open Polynomial

/-- Characteristic polynomial $\det(zI - A)$ as a degree-$8$ polynomial in `ℂ[X]`. -/
noncomputable def exampleTwoDetPoly (h : Fin 7 → ℝ) : Polynomial ℂ :=
  ((X + C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) + C (exampleTwoNu h : ℂ)) ^ 2 *
    ((X - C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) - C (exampleTwoNu h : ℂ)) ^ 2

/-- Unfolding lemma for `exampleTwoDetPoly`. -/
theorem exampleTwoDetPoly_def (h : Fin 7 → ℝ) : exampleTwoDetPoly h =
    ((X + C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) + C (exampleTwoNu h : ℂ)) ^ 2 *
      ((X - C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) - C (exampleTwoNu h : ℂ)) ^ 2 := rfl

/-- Evaluation of `exampleTwoDetPoly h` at `z` equals `(z • 1 - exampleTwoAlgoMatrix h).det`. -/
theorem exampleTwoDetPoly_eval (h : Fin 7 → ℝ) (z : ℂ) : (exampleTwoDetPoly h).eval z =
    (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).det := by
  simp only [exampleTwoDetPoly_def, eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_C]
  exact (exampleTwo_det z h).symm

/-- `exampleTwoDetPoly h` equals `(exampleTwoAlgoMatrix h).charpoly` in `Polynomial ℂ`. -/
theorem exampleTwoDetPoly_eq_charpoly (h : Fin 7 → ℝ) :
    exampleTwoDetPoly h = (exampleTwoAlgoMatrix h).charpoly := by
  refine Polynomial.funext fun z ↦ ?_
  rw [exampleTwoDetPoly_eval, Matrix.eval_charpoly, show Matrix.scalar (Fin 8) z =
      z • (1 : Matrix (Fin 8) (Fin 8) ℂ) by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]]

/-- The `(0, 0)`-adjugate polynomial $\mathrm{Ad}^{(00)}_{zI - A}$ in `Polynomial ℂ`. -/
noncomputable def exampleTwoAdj00Poly (h : Fin 7 → ℝ) : Polynomial ℂ :=
  ((X + C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) + C (exampleTwoNu h : ℂ)) *
    ((X - C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) - C (exampleTwoNu h : ℂ)) *
    (X ^ 3 - C ((h 0 : ℂ) ^ 2 + (exampleTwoMu h : ℂ)) * X - C ((h 0 : ℂ) * (exampleTwoNu h : ℂ)))

/-- Unfolding lemma for `exampleTwoAdj00Poly`. -/
theorem exampleTwoAdj00Poly_def (h : Fin 7 → ℝ) : exampleTwoAdj00Poly h =
    ((X + C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) + C (exampleTwoNu h : ℂ)) *
      ((X - C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) - C (exampleTwoNu h : ℂ)) *
      (X ^ 3 - C ((h 0 : ℂ) ^ 2 + (exampleTwoMu h : ℂ)) * X -
        C ((h 0 : ℂ) * (exampleTwoNu h : ℂ))) := rfl

/-- Evaluation of `exampleTwoAdj00Poly h` at `z` equals
`(z • 1 - exampleTwoAlgoMatrix h).adjugate 0 0`. -/
theorem exampleTwoAdj00Poly_eval (h : Fin 7 → ℝ) (z : ℂ) : (exampleTwoAdj00Poly h).eval z =
    (z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h).adjugate 0 0 := by
  simp only [exampleTwoAdj00Poly_def, eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_C]
  exact (exampleTwo_adjugate_00 h z).symm

/-- `exampleTwoAdj00Poly h` equals `(Matrix.charmatrix (exampleTwoAlgoMatrix h)).adjugate 0 0`.
-/
theorem exampleTwoAdj00Poly_eq_charmatrix_adjugate (h : Fin 7 → ℝ) :
    exampleTwoAdj00Poly h = (Matrix.charmatrix (exampleTwoAlgoMatrix h)).adjugate 0 0 := by
  refine Polynomial.funext fun z ↦ ?_
  have hmap : (Polynomial.evalRingHom z).mapMatrix (Matrix.charmatrix (exampleTwoAlgoMatrix h)) =
      z • (1 : Matrix (Fin 8) (Fin 8) ℂ) - exampleTwoAlgoMatrix h := by
    ext i j; by_cases hij : i = j <;>
      simp [hij, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Matrix.one_apply_ne]
  change _ = ((Polynomial.evalRingHom z).mapMatrix
    (Matrix.charmatrix (exampleTwoAlgoMatrix h)).adjugate) 0 0
  rw [RingHom.map_adjugate, hmap, exampleTwoAdj00Poly_eval]

/-- Reduced cubic numerator polynomial of $r_0(z)$. -/
noncomputable def exampleTwoR0NumPoly (h : Fin 7 → ℝ) : Polynomial ℂ :=
  X ^ 3 - C ((h 0 : ℂ) ^ 2 + (exampleTwoMu h : ℂ)) * X - C ((h 0 : ℂ) * (exampleTwoNu h : ℂ))

/-- Unfolding lemma for `exampleTwoR0NumPoly`. -/
theorem exampleTwoR0NumPoly_def (h : Fin 7 → ℝ) : exampleTwoR0NumPoly h =
    X ^ 3 - C ((h 0 : ℂ) ^ 2 + (exampleTwoMu h : ℂ)) * X -
      C ((h 0 : ℂ) * (exampleTwoNu h : ℂ)) := rfl

/-- Reduced quartic denominator polynomial of $r_0(z)$. -/
noncomputable def exampleTwoR0DenPoly (h : Fin 7 → ℝ) : Polynomial ℂ :=
  ((X + C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) + C (exampleTwoNu h : ℂ)) *
    ((X - C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) - C (exampleTwoNu h : ℂ))

/-- Unfolding lemma for `exampleTwoR0DenPoly`. -/
theorem exampleTwoR0DenPoly_def (h : Fin 7 → ℝ) : exampleTwoR0DenPoly h =
    ((X + C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) + C (exampleTwoNu h : ℂ)) *
      ((X - C (h 0 : ℂ)) ^ 2 - C (exampleTwoMu h : ℂ) - C (exampleTwoNu h : ℂ)) := rfl

/-- Linear factorization of `exampleTwoR0DenPoly h` into the four spectral poles. -/
theorem exampleTwoR0DenPoly_eq_prod_poles (h : Fin 7 → ℝ) :
    exampleTwoR0DenPoly h =
      (X - C (exampleTwoPole1Pos h : ℂ)) * (X - C (exampleTwoPole1Neg h : ℂ)) *
        (X - C (exampleTwoPole2Pos h : ℂ)) * (X - C (exampleTwoPole2Neg h : ℂ)) := by
  refine Polynomial.funext fun z ↦ ?_
  simp only [exampleTwoR0DenPoly_def, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C]
  rw [exampleTwo_factor1_eq, exampleTwo_factor2_eq]; ring

/-- `exampleTwoDetPoly h` equals `exampleTwoR0DenPoly h ^ 2`. -/
theorem exampleTwoDetPoly_eq_r0DenPoly_sq (h : Fin 7 → ℝ) :
    exampleTwoDetPoly h = exampleTwoR0DenPoly h ^ 2 := by
  rw [exampleTwoDetPoly_def, exampleTwoR0DenPoly_def]; ring

/-- `exampleTwoAdj00Poly h` equals `exampleTwoR0DenPoly h * exampleTwoR0NumPoly h`. -/
theorem exampleTwoAdj00Poly_eq_r0DenPoly_mul_r0NumPoly (h : Fin 7 → ℝ) :
    exampleTwoAdj00Poly h = exampleTwoR0DenPoly h * exampleTwoR0NumPoly h := rfl

/-- `exampleTwoR0DenPoly h` divides `exampleTwoDetPoly h` for all `h : Fin 7 → ℝ`. -/
theorem exampleTwoR0DenPoly_dvd_detPoly (h : Fin 7 → ℝ) :
    exampleTwoR0DenPoly h ∣ exampleTwoDetPoly h := by
  rw [exampleTwoDetPoly_eq_r0DenPoly_sq, sq]; exact dvd_mul_right _ _

/-- `exampleTwoR0DenPoly h` divides `exampleTwoAdj00Poly h` for all `h : Fin 7 → ℝ`. -/
theorem exampleTwoR0DenPoly_dvd_adj00Poly (h : Fin 7 → ℝ) :
    exampleTwoR0DenPoly h ∣ exampleTwoAdj00Poly h := ⟨exampleTwoR0NumPoly h, rfl⟩

/-- Unconditional non-coprimality: `exampleTwoDetPoly h` and `exampleTwoAdj00Poly h` are never
coprime for any `h : Fin 7 → ℝ`. -/
theorem exampleTwo_det_adj00_not_coprime (h : Fin 7 → ℝ) :
    ¬ IsCoprime (exampleTwoDetPoly h) (exampleTwoAdj00Poly h) := by
  rintro ⟨a, b, hab⟩
  have h1 := congrArg (Polynomial.eval (exampleTwoPole1Pos h : ℂ)) hab
  rw [exampleTwoDetPoly_eq_r0DenPoly_sq, exampleTwoAdj00Poly_eq_r0DenPoly_mul_r0NumPoly] at h1
  simp [show (exampleTwoR0DenPoly h).eval (exampleTwoPole1Pos h : ℂ) = 0 by
    simp [exampleTwoR0DenPoly_eq_prod_poles]] at h1

/-- Polynomial partial-fraction numerator identity: `4 * exampleTwoR0NumPoly h` equals the sum of
the four triple products of linear pole factors. -/
theorem four_mul_exampleTwoR0NumPoly_eq (h : Fin 7 → ℝ) :
    let p₁ : ℂ := exampleTwoPole1Pos h; let p₂ : ℂ := exampleTwoPole1Neg h
    let p₃ : ℂ := exampleTwoPole2Pos h; let p₄ : ℂ := exampleTwoPole2Neg h
    C (4 : ℂ) * exampleTwoR0NumPoly h =
      (X - C p₂) * (X - C p₃) * (X - C p₄) + (X - C p₁) * (X - C p₃) * (X - C p₄) +
        (X - C p₁) * (X - C p₂) * (X - C p₄) + (X - C p₁) * (X - C p₂) * (X - C p₃) := by
  intro p₁ p₂ p₃ p₄; refine Polynomial.funext fun z ↦ ?_
  simp only [exampleTwoR0NumPoly_def, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
  have hs1 : (z - p₂) + (z - p₁) = 2 * (z + (h 0 : ℂ)) := by
    simp only [p₁, p₂, exampleTwoPole1Pos_def, exampleTwoPole1Neg_def]; push_cast; ring
  have hs2 : (z - p₄) + (z - p₃) = 2 * (z - (h 0 : ℂ)) := by
    simp only [p₃, p₄, exampleTwoPole2Pos_def, exampleTwoPole2Neg_def]; push_cast; ring
  rw [show (z - p₂) * (z - p₃) * (z - p₄) + (z - p₁) * (z - p₃) * (z - p₄) +
        (z - p₁) * (z - p₂) * (z - p₄) + (z - p₁) * (z - p₂) * (z - p₃) =
        ((z - p₂) + (z - p₁)) * ((z - p₃) * (z - p₄)) +
          ((z - p₁) * (z - p₂)) * ((z - p₄) + (z - p₃)) by ring,
    hs1, hs2, ← exampleTwo_factor1_eq, ← exampleTwo_factor2_eq]; ring

private lemma isCoprime_of_eval_ne_zero {p : Polynomial ℂ} {a : ℂ} (ha : p.eval a ≠ 0) :
    IsCoprime p (X - C a) := by
  obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  refine ⟨C (p.eval a)⁻¹, -C (p.eval a)⁻¹ * q, ?_⟩
  rw [show C (p.eval a)⁻¹ * p + (-C (p.eval a)⁻¹ * q) * (X - C a) =
      C (p.eval a)⁻¹ * (p - (X - C a) * q) by ring,
    show p - (X - C a) * q = C (p.eval a) by linear_combination hq, ← C_mul,
    inv_mul_cancel₀ ha, C_1]

/-- Reduced lowest terms for $r_0(z)$: when the four spectral poles are distinct,
`exampleTwoR0NumPoly h` and `exampleTwoR0DenPoly h` are coprime in `Polynomial ℂ`. -/
theorem exampleTwo_r0_coprime_of_distinct_poles (h : Fin 7 → ℝ)
    (h1 : 0 < exampleTwoMu h - exampleTwoNu h) (h2 : 0 < exampleTwoMu h + exampleTwoNu h)
    (hdisj : Disjoint
      ({(exampleTwoPole1Pos h : ℂ), (exampleTwoPole1Neg h : ℂ)} : Set ℂ)
      ({(exampleTwoPole2Pos h : ℂ), (exampleTwoPole2Neg h : ℂ)} : Set ℂ)) :
    IsCoprime (exampleTwoR0NumPoly h) (exampleTwoR0DenPoly h) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := exampleTwo_poles_pairwise_ne h h1 h2 hdisj
  let p₁ : ℂ := exampleTwoPole1Pos h; let p₂ : ℂ := exampleTwoPole1Neg h
  let p₃ : ℂ := exampleTwoPole2Pos h; let p₄ : ℂ := exampleTwoPole2Neg h
  have he (p a b c : ℂ) (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c)
      (heq : (C (4 : ℂ) * exampleTwoR0NumPoly h).eval p = (p - a) * (p - b) * (p - c)) :
      IsCoprime (exampleTwoR0NumPoly h) (X - C p) := isCoprime_of_eval_ne_zero fun hz ↦ by
    simp only [eval_mul, hz, mul_zero] at heq
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))
      (sub_ne_zero.mpr hc) heq.symm
  have hw (w : ℂ) := congrArg (Polynomial.eval w) (four_mul_exampleTwoR0NumPoly_eq h)
  rw [exampleTwoR0DenPoly_eq_prod_poles]
  exact (((he p₁ p₂ p₃ p₄ h12 h13 h14 (by simpa [p₁, p₂, p₃, p₄] using hw p₁)).mul_right
    (he p₂ p₁ p₃ p₄ h12.symm h23 h24 (by simpa [p₁, p₂, p₃, p₄] using hw p₂))).mul_right
    (he p₃ p₁ p₂ p₄ h13.symm h23.symm h34
      (by simpa [p₁, p₂, p₃, p₄] using hw p₃))).mul_right
    (he p₄ p₁ p₂ p₃ h14.symm h24.symm h34.symm (by simpa [p₁, p₂, p₃, p₄] using hw p₄))

end PolynomialCoprimality

end Papers.arxiv_2509_08600
