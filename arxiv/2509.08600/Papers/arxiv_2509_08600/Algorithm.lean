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

public import Papers.arxiv_2509_08600.PauliBasis
public import Papers.arxiv_2509_08600.DunfordCauchy

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Pauli-Resolvent Algorithm and Residue Formula for Matrix Exponentials

This module formalizes the Pauli-basis resolvent algorithm from Alexander Tsirulev, *Computation
of operator exponentials using the Dunford-Cauchy integral* (`arXiv:2509.08600v1`), over canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms. The complex-operator
and holomorphic-calculus extension, together with determinant–adjugate coprimality, is formalized
in `Papers/arxiv_2509_08600/AlgorithmExtension.lean`.

## Main declarations

1. **Pauli phase identities and structure matrix entries:**
   `star_pauliPhaseCoeff`, `pauliPhaseCoeff_compose_right`, `pauliPhaseCoeff_compose_left`,
   `pauliCompose_eq_iff`, `pauliAlgoCoeff`, `pauliAlgoCoeff_conj_symm`.
2. **Ordered enumeration and `(1 + τ) × (1 + τ)` system matrix `A`:**
   `pauliAlgoKey`, `pauliAlgoEquiv`, `pauliAlgoMatrix`, `pauliAlgoMatrix_isHermitian`,
   `pauliAlgoMatrix_transpose_eq_map_star`.
3. **Multiplication action and linear system:**
   `pauliOp_mul_pauliHamiltonian`, `pauliHamiltonian_mul_pauliOp`,
   `pauliLinearCombo_mul_sub_hamiltonian`, `pauli_right_mul_expanded`,
   `sub_hamiltonian_mul_pauliLinearCombo`, `pauliLinearCombo_mul_sub_hamiltonian_eq_one_iff`,
   `sub_hamiltonian_mul_pauliLinearCombo_eq_one_iff`.
4. **Subalgebra closure, spectrum coincidence, and resolvent formula:**
   `pauliSpanSubspace`, `mem_spectrum_pauliHamiltonian_iff_det_eq_zero`,
   `spectrum_pauliHamiltonian_eq_spectrum_pauliAlgoMatrix`, `resolvent_pauliHamiltonian_eq_sum`,
   `pauliCoeff_resolvent_pauliHamiltonian`.
5. **Algorithmic exponential, partition function, and Hermitian reduction:**
   `exp_pauliHamiltonian_eq_sum_residue_algo`, `gibbsPartitionFn_pauliHamiltonian_eq_sum_residue`,
   `finrank_pauliSpanLieSubalgebra`, `exp_hermitian_eq_smul_pauliHamiltonian`.
-/

@[expose] public section

namespace Papers.arxiv_2509_08600

open Filter Topology
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

/-! ### 1. Pauli Phase Identities and Structure Matrix Entries -/

section PauliPhaseAndAlgoCoeff

private lemma pauliOp_ne_zero {n : ℕ} (K : PauliKey n) : pauliOp K ≠ 0 :=
  (linearIndependent_pauliOp n).ne_zero K

/-- Conjugating a Pauli phase coefficient swaps its factors:
$\overline{S(K, L)} = S(L, K)$. -/
@[simp]
theorem star_pauliPhaseCoeff {n : ℕ} (K L : PauliKey n) :
    star (pauliPhaseCoeff K L) = pauliPhaseCoeff L K := by
  have h1 : (pauliOp K * pauliOp L)ᴴ = pauliOp L * pauliOp K := by
    rw [Matrix.conjTranspose_mul, (pauliOp_isHermitian K).eq, (pauliOp_isHermitian L).eq]
  rw [pauliOp_mul, pauliOp_mul, Matrix.conjTranspose_smul, (pauliOp_isHermitian _).eq,
    pauliCompose_comm K L] at h1
  have h2 : (star (pauliPhaseCoeff K L) - pauliPhaseCoeff L K) •
      pauliOp (pauliCompose L K) = 0 := by rw [sub_smul, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (pauliOp_ne_zero _))

/-- Every Pauli phase coefficient satisfies $S(K, L) \overline{S(K, L)} = 1$. -/
theorem mul_star_pauliPhaseCoeff {n : ℕ} (K L : PauliKey n) :
    pauliPhaseCoeff K L * star (pauliPhaseCoeff K L) = 1 := by
  rcases pauliPhaseCoeff_mem K L with h | h | h | h <;> rw [h] <;> simp

/-- Left involution cancellation for Pauli key composition: `K * (K * L) = L`. -/
@[simp]
theorem pauliCompose_cancel_left {n : ℕ} (K L : PauliKey n) :
    pauliCompose K (pauliCompose K L) = L := by
  rw [← pauliCompose_assoc, pauliCompose_self, pauliCompose_zero_left]

/-- Right involution cancellation for Pauli key composition: `(K * L) * L = K`. -/
@[simp]
theorem pauliCompose_cancel_right {n : ℕ} (K L : PauliKey n) :
    pauliCompose (pauliCompose K L) L = K := by
  rw [pauliCompose_assoc, pauliCompose_self, pauliCompose_zero_right]

/-- Group-involution cancellation: $K * L = M \iff K * M = L$. -/
theorem pauliCompose_eq_iff {n : ℕ} (K L M : PauliKey n) :
    pauliCompose K L = M ↔ pauliCompose K M = L :=
  ⟨fun h ↦ by subst h; exact pauliCompose_cancel_left K L,
   fun h ↦ by subst h; exact pauliCompose_cancel_left K M⟩

/-- Right-hand involution cancellation: $K * L = M \iff M * L = K$. -/
theorem pauliCompose_eq_iff_right {n : ℕ} (K L M : PauliKey n) :
    pauliCompose K L = M ↔ pauliCompose M L = K := by
  rw [pauliCompose_comm K L, pauliCompose_eq_iff, pauliCompose_comm]

/-- Right composition phase identity: $S(K * L, L) = \overline{S(K, L)}$. -/
theorem pauliPhaseCoeff_compose_right {n : ℕ} (K L : PauliKey n) :
    pauliPhaseCoeff (pauliCompose K L) L = star (pauliPhaseCoeff K L) := by
  have h1 : (pauliOp K * pauliOp L) * pauliOp L = pauliOp K := by
    rw [mul_assoc, pauliOp_mul_self, pauliOp_zero, mul_one]
  rw [pauliOp_mul, Algebra.smul_mul_assoc, pauliOp_mul, smul_smul,
    pauliCompose_cancel_right] at h1
  have h2 : (pauliPhaseCoeff K L * pauliPhaseCoeff (pauliCompose K L) L - 1) • pauliOp K = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  have hmul : pauliPhaseCoeff K L * pauliPhaseCoeff (pauliCompose K L) L = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (pauliOp_ne_zero K))
  exact mul_left_cancel₀ (pauliPhaseCoeff_ne_zero K L)
    (hmul.trans (mul_star_pauliPhaseCoeff K L).symm)

/-- Left composition phase identity: $S(K, K * L) = \overline{S(K, L)}$. -/
theorem pauliPhaseCoeff_compose_left {n : ℕ} (K L : PauliKey n) :
    pauliPhaseCoeff K (pauliCompose K L) = star (pauliPhaseCoeff K L) := by
  calc pauliPhaseCoeff K (pauliCompose K L)
      = star (pauliPhaseCoeff (pauliCompose K L) K) := (star_pauliPhaseCoeff _ _).symm
    _ = star (pauliPhaseCoeff (pauliCompose L K) K) := by rw [pauliCompose_comm]
    _ = star (star (pauliPhaseCoeff L K)) := by rw [pauliPhaseCoeff_compose_right]
    _ = pauliPhaseCoeff L K := star_star _
    _ = star (pauliPhaseCoeff K L) := (star_pauliPhaseCoeff K L).symm

/-- Unified entry formula $a_{MK} = \sum_{L \in \mathcal{T},\, K * L = M} h_L S(K, L)$ for the
$(1 + \tau) \times (1 + \tau)$ system matrix `A` on $\mathcal{T} \cup \{0\}$. -/
noncomputable def pauliAlgoCoeff {n : ℕ} (T : Finset (PauliKey n)) (hCoeff : PauliKey n → ℝ)
    (M K : PauliKey n) : ℂ :=
  ∑ L ∈ T with pauliCompose K L = M, (hCoeff L : ℂ) * pauliPhaseCoeff K L

/-- Unfolding lemma for `pauliAlgoCoeff`. -/
theorem pauliAlgoCoeff_def {n : ℕ} (T : Finset (PauliKey n)) (hCoeff : PauliKey n → ℝ)
    (M K : PauliKey n) :
    pauliAlgoCoeff T hCoeff M K =
      ∑ L ∈ T with pauliCompose K L = M, (hCoeff L : ℂ) * pauliPhaseCoeff K L :=
  rfl

/-- Diagonal entries vanish when `0 ∉ T`: $a_{MM} = 0$. -/
@[simp]
theorem pauliAlgoCoeff_self {n : ℕ} {T : Finset (PauliKey n)} (h0 : (0 : PauliKey n) ∉ T)
    (hCoeff : PauliKey n → ℝ) (M : PauliKey n) :
    pauliAlgoCoeff T hCoeff M M = 0 := by
  refine Finset.sum_eq_zero fun L hL ↦ ?_
  have hmem := Finset.mem_filter.mp hL
  rw [pauliCompose_eq_iff, pauliCompose_self] at hmem
  exact absurd (hmem.2.symm ▸ hmem.1) h0

/-- First column entries when `M ∈ T`: $a_{M, 0} = h_M$. -/
theorem pauliAlgoCoeff_zero_left {n : ℕ} {T : Finset (PauliKey n)} (hCoeff : PauliKey n → ℝ)
    {M : PauliKey n} (hM : M ∈ T) :
    pauliAlgoCoeff T hCoeff M 0 = (hCoeff M : ℂ) := by
  rw [pauliAlgoCoeff_def, Finset.sum_eq_single_of_mem M
      (s := T.filter fun L ↦ pauliCompose 0 L = M)
      (Finset.mem_filter.mpr ⟨hM, pauliCompose_zero_left M⟩) (fun L hL hne ↦ absurd
        ((pauliCompose_zero_left L).symm.trans (Finset.mem_filter.mp hL).2) hne),
    pauliPhaseCoeff_zero_left, mul_one]

/-- First row entries when `K ∈ T`: $a_{0, K} = h_K$. -/
theorem pauliAlgoCoeff_zero_right {n : ℕ} {T : Finset (PauliKey n)} (hCoeff : PauliKey n → ℝ)
    {K : PauliKey n} (hK : K ∈ T) :
    pauliAlgoCoeff T hCoeff 0 K = (hCoeff K : ℂ) := by
  rw [pauliAlgoCoeff_def, Finset.sum_eq_single_of_mem K
      (Finset.mem_filter.mpr ⟨hK, pauliCompose_self K⟩) (fun L hL hne ↦ absurd
        ((pauliCompose_eq_zero_iff K L).mp (Finset.mem_filter.mp hL).2).symm hne),
    pauliPhaseCoeff_self, mul_one]

/-- Off-diagonal structure constant for closed `T`: when `K ≠ M`,
$a_{MK} = h_{K * M} S(K, K * M)$. -/
theorem pauliAlgoCoeff_eq_single {n : ℕ} {T : Finset (PauliKey n)}
    (hcl : IsPauliComposeClosed T) (hCoeff : PauliKey n → ℝ)
    {K M : PauliKey n} (hK : K ∈ T) (hM : M ∈ T) (hKM : K ≠ M) :
    pauliAlgoCoeff T hCoeff M K =
      (hCoeff (pauliCompose K M) : ℂ) * pauliPhaseCoeff K (pauliCompose K M) := by
  have hcomp_mem : pauliCompose K M ∈ T := (Finset.mem_insert.mp (hcl K hK M hM)).resolve_left
    (mt (pauliCompose_eq_zero_iff K M).mp hKM)
  refine Finset.sum_eq_single_of_mem (pauliCompose K M)
    (Finset.mem_filter.mpr ⟨hcomp_mem, pauliCompose_cancel_left K M⟩) fun L hL hne ↦ ?_
  exact absurd ((pauliCompose_eq_iff K L M).mp (Finset.mem_filter.mp hL).2).symm hne

/-- Conjugate symmetry of the structure matrix coefficients: $a_{MK} = \overline{a_{KM}}$. -/
theorem pauliAlgoCoeff_conj_symm {n : ℕ} (T : Finset (PauliKey n)) (hCoeff : PauliKey n → ℝ)
    (M K : PauliKey n) :
    pauliAlgoCoeff T hCoeff M K = star (pauliAlgoCoeff T hCoeff K M) := by
  rw [pauliAlgoCoeff_def, pauliAlgoCoeff_def, star_sum]
  refine Finset.sum_congr (by ext L; simp only [Finset.mem_filter, pauliCompose_eq_iff_right])
    fun L hL ↦ ?_
  have hKL : pauliCompose K L = M :=
    (pauliCompose_eq_iff_right K L M).mpr (Finset.mem_filter.mp hL).2
  rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    ← hKL, pauliPhaseCoeff_compose_right, star_star]

end PauliPhaseAndAlgoCoeff

/-! ### 2. Ordered Enumeration and `(1 + τ) × (1 + τ)` Matrix `A` -/

section AlgoMatrix

/-- Ordered key map on `Fin (τ + 1)` placing `0` at index `0` and `(κ j).1` at `j.succ`. -/
def pauliAlgoKey {n τ : ℕ} {T : Finset (PauliKey n)}
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i : Fin (τ + 1)) : PauliKey n :=
  Fin.cases 0 (fun j ↦ (κ j).1) i

/-- Unfolding lemma for `pauliAlgoKey`. -/
theorem pauliAlgoKey_def {n τ : ℕ} {T : Finset (PauliKey n)}
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i : Fin (τ + 1)) :
    pauliAlgoKey κ i = Fin.cases 0 (fun j ↦ (κ j).1) i := rfl

/-- Index `0` of `pauliAlgoKey` is the identity Pauli key `0`. -/
@[simp]
theorem pauliAlgoKey_zero {n τ : ℕ} {T : Finset (PauliKey n)}
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) : pauliAlgoKey κ 0 = 0 := rfl

/-- Successor index `j.succ` of `pauliAlgoKey` is `(κ j).1`. -/
@[simp]
theorem pauliAlgoKey_succ {n τ : ℕ} {T : Finset (PauliKey n)}
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (j : Fin τ) : pauliAlgoKey κ j.succ = (κ j).1 := rfl

/-- Every key enumerated by `pauliAlgoKey` lies in `insert 0 T`. -/
theorem pauliAlgoKey_mem_insert {n τ : ℕ} {T : Finset (PauliKey n)}
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i : Fin (τ + 1)) :
    pauliAlgoKey κ i ∈ insert (0 : PauliKey n) T :=
  Fin.cases (Finset.mem_insert_self 0 T) (fun j ↦ Finset.mem_insert_of_mem (κ j).2) i

/-- `pauliAlgoKey κ` is injective whenever `0 ∉ T`. -/
theorem pauliAlgoKey_injective {n τ : ℕ} {T : Finset (PauliKey n)} (h0 : (0 : PauliKey n) ∉ T)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) : Function.Injective (pauliAlgoKey κ) := by
  intro i j hij
  refine Fin.cases (fun j' h ↦ ?_) (fun i' j' h ↦ ?_) i j hij
  · refine Fin.cases (fun _ ↦ rfl) (fun j'' h' ↦ ?_) j' h
    rw [pauliAlgoKey_zero, pauliAlgoKey_succ] at h'
    exact absurd (h'.symm ▸ (κ j'').2) h0
  · refine Fin.cases (fun h' ↦ ?_) (fun j'' h' ↦ ?_) j' h
    · rw [pauliAlgoKey_succ, pauliAlgoKey_zero] at h'
      exact absurd (h' ▸ (κ i').2) h0
    · rw [pauliAlgoKey_succ, pauliAlgoKey_succ] at h'
      exact congrArg Fin.succ (κ.injective (Subtype.ext h'))

/-- Equivalence between `Fin (τ + 1)` and `{ K : PauliKey n // K ∈ insert 0 T }`. -/
def pauliAlgoEquiv {n τ : ℕ} {T : Finset (PauliKey n)} (h0 : (0 : PauliKey n) ∉ T)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    Fin (τ + 1) ≃ { K : PauliKey n // K ∈ insert (0 : PauliKey n) T } where
  toFun i := ⟨pauliAlgoKey κ i, pauliAlgoKey_mem_insert κ i⟩
  invFun K :=
    if hK : K.1 = 0 then 0
    else (κ.symm ⟨K.1, (Finset.mem_insert.mp K.2).resolve_left hK⟩).succ
  left_inv i := Fin.cases (by simp) (fun j ↦ by
    have hne : (κ j).1 ≠ 0 := fun h ↦ h0 (h ▸ (κ j).2)
    simp [hne]) i
  right_inv K := by
    rcases K with ⟨K, hK⟩
    by_cases hK0 : K = 0
    · subst hK0; simp
    · simp [hK0]

/-- Underlying `PauliKey` of `pauliAlgoEquiv h0 κ i` is `pauliAlgoKey κ i`. -/
@[simp]
theorem pauliAlgoEquiv_apply {n τ : ℕ} {T : Finset (PauliKey n)} (h0 : (0 : PauliKey n) ∉ T)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i : Fin (τ + 1)) :
    (pauliAlgoEquiv h0 κ i : PauliKey n) = pauliAlgoKey κ i := rfl

/-- Cardinality of `T` equals `τ` when `κ : Fin τ ≃ { K // K ∈ T }`. -/
theorem card_eq_of_pauliAlgoEquiv {n τ : ℕ} {T : Finset (PauliKey n)}
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) : T.card = τ := by
  rw [← Fintype.card_coe, ← Fintype.card_congr κ, Fintype.card_fin]

/-- The `(1 + τ) × (1 + τ)` Hermitian matrix `A` of the linear system `z I - A`. -/
noncomputable def pauliAlgoMatrix {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ :=
  Matrix.of fun i j ↦ pauliAlgoCoeff T hCoeff (pauliAlgoKey κ i) (pauliAlgoKey κ j)

/-- Unfolding lemma for `pauliAlgoMatrix`. -/
theorem pauliAlgoMatrix_def {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    pauliAlgoMatrix hCoeff κ =
      Matrix.of fun i j ↦ pauliAlgoCoeff T hCoeff (pauliAlgoKey κ i) (pauliAlgoKey κ j) := rfl

/-- Entry formula for `pauliAlgoMatrix`. -/
@[simp]
theorem pauliAlgoMatrix_apply {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i j : Fin (τ + 1)) :
    pauliAlgoMatrix hCoeff κ i j =
      pauliAlgoCoeff T hCoeff (pauliAlgoKey κ i) (pauliAlgoKey κ j) := rfl

/-- Top-left diagonal entry of `pauliAlgoMatrix` is `0` when `0 ∉ T`. -/
theorem pauliAlgoMatrix_zero_zero {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hCoeff : PauliKey n → ℝ)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) : pauliAlgoMatrix hCoeff κ 0 0 = 0 := by
  simp [pauliAlgoCoeff_self h0]

/-- First row off-diagonal entries of `pauliAlgoMatrix` equal `hCoeff (κ j).1`. -/
theorem pauliAlgoMatrix_zero_succ {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (j : Fin τ) :
    pauliAlgoMatrix hCoeff κ 0 j.succ = (hCoeff (κ j).1 : ℂ) := by
  simp [pauliAlgoCoeff_zero_right hCoeff (κ j).2]

/-- First column off-diagonal entries of `pauliAlgoMatrix` equal `hCoeff (κ i).1`. -/
theorem pauliAlgoMatrix_succ_zero {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i : Fin τ) :
    pauliAlgoMatrix hCoeff κ i.succ 0 = (hCoeff (κ i).1 : ℂ) := by
  simp [pauliAlgoCoeff_zero_left hCoeff (κ i).2]

/-- Successor diagonal entries of `pauliAlgoMatrix` vanish when `0 ∉ T`. -/
theorem pauliAlgoMatrix_succ_succ_diag {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hCoeff : PauliKey n → ℝ)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i : Fin τ) :
    pauliAlgoMatrix hCoeff κ i.succ i.succ = 0 := by simp [pauliAlgoCoeff_self h0]

/-- All diagonal entries of `pauliAlgoMatrix` vanish when `0 ∉ T`. -/
theorem pauliAlgoMatrix_diag {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hCoeff : PauliKey n → ℝ)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i : Fin (τ + 1)) :
    pauliAlgoMatrix hCoeff κ i i = 0 := by simp [pauliAlgoCoeff_self h0]

/-- Off-diagonal entries in the `Fin τ` block of `pauliAlgoMatrix` for closed `T`. -/
theorem pauliAlgoMatrix_succ_succ_of_ne {n τ : ℕ} {T : Finset (PauliKey n)}
    (hcl : IsPauliComposeClosed T) (hCoeff : PauliKey n → ℝ)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) {i j : Fin τ} (hij : i ≠ j) :
    pauliAlgoMatrix hCoeff κ i.succ j.succ =
      (hCoeff (pauliCompose (κ j).1 (κ i).1) : ℂ) *
        pauliPhaseCoeff (κ j).1 (pauliCompose (κ j).1 (κ i).1) := by
  have hne : (κ j).1 ≠ (κ i).1 := fun h ↦ hij (κ.injective (Subtype.ext h)).symm
  simpa only [pauliAlgoMatrix_apply, pauliAlgoKey_succ] using
    pauliAlgoCoeff_eq_single hcl hCoeff (κ j).2 (κ i).2 hne

/-- The `(1 + τ) × (1 + τ)` system matrix `A` is Hermitian. -/
theorem pauliAlgoMatrix_isHermitian {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    (pauliAlgoMatrix hCoeff κ).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, pauliAlgoMatrix_apply, pauliAlgoMatrix_apply,
    pauliAlgoCoeff_conj_symm]
  exact star_star _

/-- Transpose of `A` equals its entrywise complex conjugate. -/
theorem pauliAlgoMatrix_transpose_eq_map_star {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    (pauliAlgoMatrix hCoeff κ)ᵀ = (pauliAlgoMatrix hCoeff κ).map star := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.map_apply, pauliAlgoMatrix_apply, pauliAlgoMatrix_apply]
  exact pauliAlgoCoeff_conj_symm T hCoeff _ _

end AlgoMatrix

/-! ### 3. Multiplication Action and the `(1 + τ) × (1 + τ)` Linear System -/

section MultiplicationAndLinearSystem

/-- Right multiplication of `pauliOp (pauliAlgoKey κ j)` by a complex Pauli linear combination
supported on a subset `S ⊆ insert 0 T` of a compose-closed set `T`. -/
theorem pauliOp_mul_sum_subset {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {S : Finset (PauliKey n)} (hS : S ⊆ insert (0 : PauliKey n) T)
    (c : PauliKey n → ℂ) (j : Fin (τ + 1)) :
    pauliOp (pauliAlgoKey κ j) * (∑ L ∈ S, c L • pauliOp L) =
      ∑ i : Fin (τ + 1),
        (∑ L ∈ S with pauliCompose (pauliAlgoKey κ j) L = pauliAlgoKey κ i,
          c L * pauliPhaseCoeff (pauliAlgoKey κ j) L) • pauliOp (pauliAlgoKey κ i) := by
  rw [Finset.mul_sum]
  simp_rw [Algebra.mul_smul_comm, pauliOp_mul, smul_smul]
  calc ∑ L ∈ S, (c L * pauliPhaseCoeff (pauliAlgoKey κ j) L) •
        pauliOp (pauliCompose (pauliAlgoKey κ j) L)
      = ∑ L ∈ S, ∑ i : Fin (τ + 1),
          (if pauliCompose (pauliAlgoKey κ j) L = pauliAlgoKey κ i then
            (c L * pauliPhaseCoeff (pauliAlgoKey κ j) L) • pauliOp (pauliAlgoKey κ i)
          else 0) := by
        refine Finset.sum_congr rfl fun L hL ↦ ?_
        have hmem : pauliCompose (pauliAlgoKey κ j) L ∈ insert (0 : PauliKey n) T :=
          (isPauliComposeClosed_iff_insert_zero T).mp hcl _ (pauliAlgoKey_mem_insert κ j) L
            (hS hL)
        let i₀ : Fin (τ + 1) := (pauliAlgoEquiv h0 κ).symm ⟨_, hmem⟩
        have hi₀ : pauliCompose (pauliAlgoKey κ j) L = pauliAlgoKey κ i₀ :=
          (congrArg Subtype.val ((pauliAlgoEquiv h0 κ).apply_symm_apply ⟨_, hmem⟩)).symm
        symm
        rw [Finset.sum_eq_single i₀]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi₀ h, hi₀]
        · intro i _ hne
          exact ite_eq_right_iff.mpr fun h ↦
            absurd (pauliAlgoKey_injective h0 κ (hi₀.symm.trans h)).symm hne
        · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
    _ = ∑ i : Fin (τ + 1), ∑ L ∈ S,
          (if pauliCompose (pauliAlgoKey κ j) L = pauliAlgoKey κ i then
            (c L * pauliPhaseCoeff (pauliAlgoKey κ j) L) • pauliOp (pauliAlgoKey κ i)
          else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Finset.sum_filter, Finset.sum_smul, ite_smul, zero_smul]

/-- Right multiplication of a Pauli linear combination by `z • 1 - M` expressed via the basis
right-action matrix `A`. -/
theorem pauliLinearCombo_mul_sub_of_basis_mul {n τ : ℕ} {T : Finset (PauliKey n)}
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {A : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ}
    (hmul : ∀ j : Fin (τ + 1),
      pauliOp (pauliAlgoKey κ j) * M = ∑ i : Fin (τ + 1), A i j • pauliOp (pauliAlgoKey κ i))
    (z : ℂ) (r : Fin (τ + 1) → ℂ) :
    (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) *
        (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - M) =
      ∑ i : Fin (τ + 1),
        ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A) *ᵥ r) i •
          pauliOp (pauliAlgoKey κ i) := by
  rw [Finset.sum_mul]
  simp_rw [Algebra.smul_mul_assoc, mul_sub, Algebra.mul_smul_comm, mul_one, hmul, smul_sub,
    Finset.smul_sum, smul_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_smul, ← sub_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, mul_comm (r i) z]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Right multiplication of a basis Pauli operator by a closed Pauli Hamiltonian `H`. -/
theorem pauliOp_mul_pauliHamiltonian {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (j : Fin (τ + 1)) :
    pauliOp (pauliAlgoKey κ j) * pauliHamiltonian T hCoeff =
      ∑ i : Fin (τ + 1), pauliAlgoMatrix hCoeff κ i j • pauliOp (pauliAlgoKey κ i) := by
  rw [pauliHamiltonian_def]
  exact pauliOp_mul_sum_subset h0 hcl κ (Finset.subset_insert 0 T) (fun L ↦ (hCoeff L : ℂ)) j

/-- Left multiplication of a basis Pauli operator by a closed Pauli Hamiltonian `H`. -/
theorem pauliHamiltonian_mul_pauliOp {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (j : Fin (τ + 1)) :
    pauliHamiltonian T hCoeff * pauliOp (pauliAlgoKey κ j) =
      ∑ i : Fin (τ + 1), (pauliAlgoMatrix hCoeff κ)ᵀ i j • pauliOp (pauliAlgoKey κ i) := by
  have h1 : pauliHamiltonian T hCoeff * pauliOp (pauliAlgoKey κ j) =
      (pauliOp (pauliAlgoKey κ j) * pauliHamiltonian T hCoeff)ᴴ := by
    rw [Matrix.conjTranspose_mul, (pauliHamiltonian_isHermitian T hCoeff).eq,
      (pauliOp_isHermitian _).eq]
  rw [h1, pauliOp_mul_pauliHamiltonian h0 hcl hCoeff κ j, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (pauliOp_isHermitian _).eq,
    pauliAlgoMatrix_transpose_eq_map_star hCoeff κ, Matrix.map_apply]

/-- Right multiplication of any Pauli expansion by `z • pauliOp 0 - H` applies `z • 1 - A`
to the coefficient vector. -/
theorem pauliLinearCombo_mul_sub_hamiltonian {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (z : ℂ) (r : Fin (τ + 1) → ℂ) :
    (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) *
        (z • pauliOp 0 - pauliHamiltonian T hCoeff) =
      ∑ i : Fin (τ + 1),
        ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) -
          pauliAlgoMatrix hCoeff κ) *ᵥ r) i • pauliOp (pauliAlgoKey κ i) := by
  rw [pauliOp_zero]
  exact pauliLinearCombo_mul_sub_of_basis_mul κ (pauliOp_mul_pauliHamiltonian h0 hcl hCoeff κ) z r

/-- Expanded form of `R * (z • pauliOp 0 - H)` split over index `0` and `Fin τ`. -/
theorem pauli_right_mul_expanded {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (z : ℂ) (r : Fin (τ + 1) → ℂ) :
    (r 0 • pauliOp 0 + ∑ j : Fin τ, r j.succ • pauliOp (κ j).1) *
        (z • pauliOp 0 - pauliHamiltonian T hCoeff) =
      (z * r 0) • pauliOp 0 -
        ∑ j : Fin τ, ((hCoeff (κ j).1 : ℂ) * r 0) • pauliOp (κ j).1 +
        ∑ j : Fin τ, (z * r j.succ) • pauliOp (κ j).1 -
        (∑ j : Fin τ, (hCoeff (κ j).1 : ℂ) * r j.succ) • pauliOp 0 -
        ∑ i : Fin τ,
          (∑ j ∈ Finset.univ.erase i,
            pauliAlgoMatrix hCoeff κ i.succ j.succ * r j.succ) • pauliOp (κ i).1 := by
  have hlin : r 0 • pauliOp 0 + ∑ j : Fin τ, r j.succ • pauliOp (κ j).1 =
      ∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j) := by
    rw [Fin.sum_univ_succ]; rfl
  have hmv : ∀ k : Fin (τ + 1),
      ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - pauliAlgoMatrix hCoeff κ) *ᵥ r) k =
        z * r k - ∑ j : Fin (τ + 1), pauliAlgoMatrix hCoeff κ k j * r j := fun k ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [hlin, pauliLinearCombo_mul_sub_hamiltonian h0 hcl hCoeff κ z r, Fin.sum_univ_succ]
  simp_rw [hmv, pauliAlgoKey_zero, pauliAlgoKey_succ, Fin.sum_univ_succ,
    pauliAlgoMatrix_zero_zero h0, zero_mul, zero_add, pauliAlgoMatrix_zero_succ,
    pauliAlgoMatrix_succ_zero]
  have hsucc : ∀ i : Fin τ,
      (z * r i.succ - ((hCoeff (κ i).1 : ℂ) * r 0 +
          ∑ j : Fin τ, pauliAlgoMatrix hCoeff κ i.succ j.succ * r j.succ)) • pauliOp (κ i).1 =
        (z * r i.succ) • pauliOp (κ i).1 - ((hCoeff (κ i).1 : ℂ) * r 0) • pauliOp (κ i).1 -
          (∑ j ∈ Finset.univ.erase i,
            pauliAlgoMatrix hCoeff κ i.succ j.succ * r j.succ) • pauliOp (κ i).1 := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      pauliAlgoMatrix_succ_succ_diag h0, zero_mul, zero_add, sub_add_eq_sub_sub, sub_smul,
      sub_smul]
  rw [sub_smul]; simp_rw [hsucc, Finset.sum_sub_distrib]; abel

/-- Ordering-independent `Finset` expansion of `R * (z • pauliOp 0 - H)` directly over `T`. -/
theorem pauli_right_mul_expanded_finset {n : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (z r0 : ℂ) (r : PauliKey n → ℂ) :
    (r0 • pauliOp 0 + ∑ K ∈ T, r K • pauliOp K) *
        (z • pauliOp 0 - pauliHamiltonian T hCoeff) =
      (z * r0) • pauliOp 0 -
        ∑ L ∈ T, ((hCoeff L : ℂ) * r0) • pauliOp L +
        ∑ K ∈ T, (z * r K) • pauliOp K -
        (∑ K ∈ T, (hCoeff K : ℂ) * r K) • pauliOp 0 -
        ∑ M ∈ T, (∑ K ∈ T.erase M, pauliAlgoCoeff T hCoeff M K * r K) • pauliOp M := by
  let κ := (Fintype.equivFin { K : PauliKey n // K ∈ T }).symm
  let rv : Fin (Fintype.card { K : PauliKey n // K ∈ T } + 1) → ℂ :=
    Fin.cases r0 (fun j ↦ r (κ j).1)
  have hbij : ∀ {α : Type} [AddCommMonoid α] (f : PauliKey n → α),
      ∑ j : Fin (Fintype.card { K : PauliKey n // K ∈ T }), f (κ j).1 = ∑ K ∈ T, f K := fun f ↦
    Finset.sum_bij (fun j _ ↦ (κ j).1) (fun j _ ↦ (κ j).2)
      (fun _ _ _ _ h ↦ κ.injective (Subtype.ext h))
      (fun K hK ↦ ⟨κ.symm ⟨K, hK⟩, Finset.mem_univ _,
        congrArg Subtype.val (κ.apply_symm_apply _)⟩) (fun _ _ ↦ rfl)
  have hexp := pauli_right_mul_expanded h0 hcl hCoeff κ z rv
  have hrv0 : rv 0 = r0 := rfl
  have hrvs : ∀ j, rv j.succ = r (κ j).1 := fun _ ↦ rfl
  simp only [hrv0, hrvs] at hexp
  rw [← hbij (fun K ↦ r K • pauliOp K), hexp, hbij (fun L ↦ ((hCoeff L : ℂ) * r0) • pauliOp L),
    hbij (fun K ↦ (z * r K) • pauliOp K), hbij (fun K ↦ (hCoeff K : ℂ) * r K),
    ← hbij (fun M ↦ (∑ K ∈ T.erase M, pauliAlgoCoeff T hCoeff M K * r K) • pauliOp M)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  refine Finset.sum_bij (fun j _ ↦ (κ j).1)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.notMem_erase i _ (κ.injective (Subtype.ext h) ▸ hj), (κ j).2⟩)
    (fun _ _ _ _ h ↦ κ.injective (Subtype.ext h)) (fun K hK ↦ ?_) (fun _ _ ↦ rfl)
  have hKT := Finset.mem_erase.mp hK
  refine ⟨κ.symm ⟨K, hKT.2⟩, Finset.mem_erase.mpr ⟨fun h ↦ hKT.1 ?_, Finset.mem_univ _⟩,
    congrArg Subtype.val (κ.apply_symm_apply _)⟩
  simpa using congrArg (fun x ↦ (κ x).1) h

/-- Left multiplication of any Pauli expansion by `z • pauliOp 0 - H` applies `z • 1 - Aᵀ`
to the coefficient vector. -/
theorem sub_hamiltonian_mul_pauliLinearCombo {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (z : ℂ) (r : Fin (τ + 1) → ℂ) :
    (z • pauliOp 0 - pauliHamiltonian T hCoeff) *
        (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) =
      ∑ i : Fin (τ + 1),
        ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) -
          (pauliAlgoMatrix hCoeff κ)ᵀ) *ᵥ r) i • pauliOp (pauliAlgoKey κ i) := by
  rw [Finset.mul_sum]
  simp_rw [Algebra.mul_smul_comm, sub_mul, Algebra.smul_mul_assoc, pauliOp_zero, one_mul,
    pauliHamiltonian_mul_pauliOp h0 hcl hCoeff κ, smul_sub, Finset.smul_sum, smul_smul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_smul, ← sub_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, mul_comm (r i) z]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma linearIndependent_pauliAlgoKey {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    LinearIndependent ℂ (fun i : Fin (τ + 1) ↦ pauliOp (pauliAlgoKey κ i)) :=
  (linearIndependent_pauliOp n).comp (pauliAlgoKey κ) (pauliAlgoKey_injective h0 κ)

private lemma sum_pauliAlgoKey_eq_one_iff {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (v : Fin (τ + 1) → ℂ) :
    (∑ i : Fin (τ + 1), v i • pauliOp (pauliAlgoKey κ i)) = 1 ↔ v = Pi.single 0 1 := by
  let e₀ : Fin (τ + 1) → ℂ := Pi.single 0 1
  have h1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ∑ i : Fin (τ + 1), e₀ i • pauliOp (pauliAlgoKey κ i) := by
    rw [Finset.sum_eq_single 0]
    · simp [e₀]
    · intro i _ hi; simp [e₀, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ h1.symm⟩
  have hdiff : ∑ i : Fin (τ + 1), (v i - e₀ i) • pauliOp (pauliAlgoKey κ i) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hv, ← h1, sub_self]
  exact funext fun i ↦ sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (linearIndependent_pauliAlgoKey h0 κ) _ hdiff i)

/-- Equivalence between `R * (z • 1 - H) = 1` and `(z • 1 - A) *ᵥ r = e₀`. -/
theorem pauliLinearCombo_mul_sub_hamiltonian_eq_one_iff {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (z : ℂ) (r : Fin (τ + 1) → ℂ) :
    (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) *
        (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - pauliHamiltonian T hCoeff) = 1 ↔
      (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - pauliAlgoMatrix hCoeff κ) *ᵥ r =
        Pi.single 0 1 := by
  nth_rw 1 [← pauliOp_zero]
  rw [pauliLinearCombo_mul_sub_hamiltonian h0 hcl hCoeff κ z r, sum_pauliAlgoKey_eq_one_iff h0 κ]

/-- Equivalence between `(z • 1 - H) * R = 1` and `(z • 1 - Aᵀ) *ᵥ r = e₀`. -/
theorem sub_hamiltonian_mul_pauliLinearCombo_eq_one_iff {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (z : ℂ) (r : Fin (τ + 1) → ℂ) :
    (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - pauliHamiltonian T hCoeff) *
        (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) = 1 ↔
      (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - (pauliAlgoMatrix hCoeff κ)ᵀ) *ᵥ r =
        Pi.single 0 1 := by
  nth_rw 1 [← pauliOp_zero]
  rw [sub_hamiltonian_mul_pauliLinearCombo h0 hcl hCoeff κ z r, sum_pauliAlgoKey_eq_one_iff h0 κ]

end MultiplicationAndLinearSystem

/-! ### 4. Subalgebra Closure, Spectrum Coincidence, and Resolvent Formula -/

section SubalgebraAndResolvent

/-- The complex subspace spanned by $\{\hat{\sigma}_K : K \in \mathcal{T} \cup \{0\}\}$. -/
noncomputable def pauliSpanSubspace {n : ℕ} (T : Finset (PauliKey n)) :
    Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Submodule.span ℂ ((pauliOp (n := n)) '' ↑(insert (0 : PauliKey n) T))

/-- Unfolding lemma for `pauliSpanSubspace`. -/
theorem pauliSpanSubspace_def {n : ℕ} (T : Finset (PauliKey n)) :
    pauliSpanSubspace T =
      Submodule.span ℂ ((pauliOp (n := n)) '' ↑(insert (0 : PauliKey n) T)) := rfl

/-- Any Pauli basis operator indexed in `insert 0 T` lies in `pauliSpanSubspace T`. -/
theorem pauliOp_mem_pauliSpanSubspace {n : ℕ} {T : Finset (PauliKey n)} {K : PauliKey n}
    (hK : K ∈ insert (0 : PauliKey n) T) : pauliOp K ∈ pauliSpanSubspace T :=
  Submodule.subset_span ⟨K, hK, rfl⟩

/-- The identity matrix lies in `pauliSpanSubspace T`. -/
theorem one_mem_pauliSpanSubspace {n : ℕ} (T : Finset (PauliKey n)) :
    (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈ pauliSpanSubspace T := by
  rw [← pauliOp_zero]; exact pauliOp_mem_pauliSpanSubspace (Finset.mem_insert_self 0 T)

/-- Every Pauli Hamiltonian supported on `T` lies in `pauliSpanSubspace T`. -/
theorem pauliHamiltonian_mem_pauliSpanSubspace {n : ℕ} (T : Finset (PauliKey n))
    (hCoeff : PauliKey n → ℝ) : pauliHamiltonian T hCoeff ∈ pauliSpanSubspace T := by
  rw [pauliHamiltonian_def]
  exact Submodule.sum_mem _ fun K hK ↦
    Submodule.smul_mem _ _ (pauliOp_mem_pauliSpanSubspace (Finset.mem_insert_of_mem hK))

/-- When `T` is closed under Pauli composition, `pauliSpanSubspace T` is closed under `*`. -/
theorem pauliSpanSubspace_mul_mem {n : ℕ} {T : Finset (PauliKey n)}
    (hcl : IsPauliComposeClosed T) {X Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hX : X ∈ pauliSpanSubspace T) (hY : Y ∈ pauliSpanSubspace T) :
    X * Y ∈ pauliSpanSubspace T := by
  refine Submodule.span_induction (p := fun A _ ↦ A * Y ∈ pauliSpanSubspace T) ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hX
  rintro _ ⟨K, hK, rfl⟩
  refine Submodule.span_induction (p := fun B _ ↦ pauliOp K * B ∈ pauliSpanSubspace T) ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hx) hY
  rintro _ ⟨L, hL, rfl⟩
  rw [pauliOp_mul]
  exact Submodule.smul_mem _ _
    (pauliOp_mem_pauliSpanSubspace ((isPauliComposeClosed_iff_insert_zero T).mp hcl K hK L hL))

private lemma isUnit_sub_of_mem_resolventSet {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ M) :
    IsUnit (z • (1 : Matrix m m ℂ) - M) := by
  have hz' := _root_.spectrum.mem_resolventSet_iff.mp hz
  rwa [Algebra.algebraMap_eq_smul_one] at hz'

/-- Spectrum coincidence `z ∈ spectrum ℂ M ↔ det (z • 1 - A) = 0` for any operator `M` satisfying a
right-action relation on `{pauliOp (pauliAlgoKey κ i)}`. -/
theorem spectrum_iff_det_eq_zero_of_right_action {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (A : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ)
    (hact : ∀ (z : ℂ) (r : Fin (τ + 1) → ℂ),
      (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) *
          (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - M) =
        ∑ i : Fin (τ + 1),
          ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A) *ᵥ r) i •
            pauliOp (pauliAlgoKey κ i))
    (z : ℂ) :
    z ∈ spectrum ℂ M ↔ (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A).det = 0 := by
  constructor
  · intro hz; by_contra hdet
    have hunitA : IsUnit (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    let r : Fin (τ + 1) → ℂ := (z • 1 - A)⁻¹ *ᵥ Pi.single 0 1
    have hr : (z • 1 - A) *ᵥ r = Pi.single 0 1 := by
      dsimp only [r]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitA), Matrix.one_mulVec]
    have hR : (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) * (z • 1 - M) = 1 := by
      rw [hact z r, hr]; exact (sum_pauliAlgoKey_eq_one_iff h0 κ (Pi.single 0 1)).mpr rfl
    have hdetmul :
        (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)).det * (z • 1 - M).det = 1 := by
      rw [← Matrix.det_mul, hR, Matrix.det_one]
    exact (mem_spectrum_iff_det_eq_zero M z).not.mpr (right_ne_zero_of_mul_eq_one hdetmul) hz
  · intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := z • 1 - A)).mpr hdet
    let R : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      ∑ j : Fin (τ + 1), v j • pauliOp (pauliAlgoKey κ j)
    have hR_ne : R ≠ 0 := fun hR0 ↦ hv_ne (funext
      (Fintype.linearIndependent_iff.mp (linearIndependent_pauliAlgoKey h0 κ) v hR0))
    have hRM : R * (z • 1 - M) = 0 := by dsimp only [R]; rw [hact z v, hv0]; simp
    by_contra hz
    have hunitM := isUnit_sub_of_mem_resolventSet
      (_root_.spectrum.mem_resolventSet_iff.mpr (_root_.spectrum.notMem_iff.mp hz))
    have hR0 : R = 0 := by
      calc R = R * ((z • 1 - M) * (z • 1 - M)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitM), mul_one]
        _ = (R * (z • 1 - M)) * (z • 1 - M)⁻¹ := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hRM, zero_mul]
    exact hR_ne hR0

private lemma mem_resolventSet_right_of_right_action {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (A : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ)
    (hact : ∀ (z : ℂ) (r : Fin (τ + 1) → ℂ),
      (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) *
          (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - M) =
        ∑ i : Fin (τ + 1),
          ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A) *ᵥ r) i •
            pauliOp (pauliAlgoKey κ i))
    {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ M) : z ∈ _root_.resolventSet ℂ A := by
  rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff,
    mem_spectrum_iff_det_eq_zero, ← spectrum_iff_det_eq_zero_of_right_action h0 κ M A hact z,
    _root_.spectrum.notMem_iff, ← _root_.spectrum.mem_resolventSet_iff]
  exact hz

private lemma resolvent_eq_of_mulVec_of_right_action {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (A : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ)
    (hact : ∀ (z : ℂ) (r : Fin (τ + 1) → ℂ),
      (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) *
          (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - M) =
        ∑ i : Fin (τ + 1),
          ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A) *ᵥ r) i •
            pauliOp (pauliAlgoKey κ i))
    {z : ℂ} {r : Fin (τ + 1) → ℂ}
    (hr : (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A) *ᵥ r = Pi.single 0 1) :
    z ∈ _root_.resolventSet ℂ M ∧
      _root_.resolvent M z = ∑ i : Fin (τ + 1), r i • pauliOp (pauliAlgoKey κ i) ∧
      ∀ i : Fin (τ + 1), r i = _root_.resolvent A z i 0 := by
  let R : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    ∑ i : Fin (τ + 1), r i • pauliOp (pauliAlgoKey κ i)
  have hR : R * (z • 1 - M) = 1 := by
    dsimp only [R]; rw [hact z r, hr]
    exact (sum_pauliAlgoKey_eq_one_iff h0 κ (Pi.single 0 1)).mpr rfl
  have hdetM : (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - M).det ≠ 0 := by
    refine right_ne_zero_of_mul_eq_one (a := R.det) ?_
    rw [← Matrix.det_mul, hR, Matrix.det_one]
  have hzM : z ∈ _root_.resolventSet ℂ M := by
    rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff,
      mem_spectrum_iff_det_eq_zero]
    exact hdetM
  have hunitM := isUnit_sub_of_mem_resolventSet hzM
  have hresM : _root_.resolvent M z = R := by
    rw [resolvent_eq_smul_one_sub_inv]
    calc (z • 1 - M)⁻¹ = (R * (z • 1 - M)) * (z • 1 - M)⁻¹ := by rw [hR, one_mul]
      _ = R * ((z • 1 - M) * (z • 1 - M)⁻¹) := mul_assoc _ _ _
      _ = R := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitM), mul_one]
  have hunitA := isUnit_sub_of_mem_resolventSet
    (mem_resolventSet_right_of_right_action h0 κ M A hact hzM)
  have hr_eq : ∀ i : Fin (τ + 1), r i = _root_.resolvent A z i 0 := by
    have hmul := congrArg ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A)⁻¹ *ᵥ ·) hr
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitA),
      Matrix.one_mulVec] at hmul
    intro i; have hi := congrFun hmul i; rw [← resolvent_eq_smul_one_sub_inv] at hi
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  exact ⟨hzM, hresM, hr_eq⟩

/-- Resolvent basis expansion on `_root_.resolventSet ℂ M` from a right-action relation on
`{pauliOp (pauliAlgoKey κ i)}`. -/
theorem resolvent_eq_sum_of_right_action {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (A : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ)
    (hact : ∀ (z : ℂ) (r : Fin (τ + 1) → ℂ),
      (∑ j : Fin (τ + 1), r j • pauliOp (pauliAlgoKey κ j)) *
          (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - M) =
        ∑ i : Fin (τ + 1),
          ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A) *ᵥ r) i •
            pauliOp (pauliAlgoKey κ i))
    {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ M) :
    _root_.resolvent M z =
      ∑ i : Fin (τ + 1), _root_.resolvent A z i 0 • pauliOp (pauliAlgoKey κ i) := by
  have hunitA := isUnit_sub_of_mem_resolventSet
    (mem_resolventSet_right_of_right_action h0 κ M A hact hz)
  have hmul : (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A) *ᵥ
      (fun i ↦ _root_.resolvent A z i 0) = Pi.single 0 1 := by
    have heq : (fun i ↦ _root_.resolvent A z i 0) =
        (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - A)⁻¹ *ᵥ Pi.single 0 1 := by
      ext i; rw [← resolvent_eq_smul_one_sub_inv]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitA), Matrix.one_mulVec]
  exact (resolvent_eq_of_mulVec_of_right_action h0 κ M A hact hmul).2.1

/-- Spectrum coincidence: $z \in \mathrm{Sp}(\hat{H}) \iff \det(zI - A) = 0$. -/
theorem mem_spectrum_pauliHamiltonian_iff_det_eq_zero {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (z : ℂ) :
    z ∈ spectrum ℂ (pauliHamiltonian T hCoeff) ↔
      (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - pauliAlgoMatrix hCoeff κ).det = 0 :=
  spectrum_iff_det_eq_zero_of_right_action h0 κ _ _ (fun w r ↦ by
    rw [← pauliOp_zero]; exact pauliLinearCombo_mul_sub_hamiltonian h0 hcl hCoeff κ w r) z

/-- `spectrum ℂ (pauliHamiltonian T hCoeff) = spectrum ℂ (pauliAlgoMatrix hCoeff κ)`. -/
theorem spectrum_pauliHamiltonian_eq_spectrum_pauliAlgoMatrix {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    spectrum ℂ (pauliHamiltonian T hCoeff) = spectrum ℂ (pauliAlgoMatrix hCoeff κ) := by
  ext z; rw [mem_spectrum_pauliHamiltonian_iff_det_eq_zero h0 hcl hCoeff κ z,
    mem_spectrum_iff_det_eq_zero]

/-- Spectral finsets of `pauliHamiltonian T hCoeff` and `pauliAlgoMatrix hCoeff κ` coincide. -/
theorem spectrumFinset_pauliHamiltonian_eq {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    spectrumFinset (pauliHamiltonian T hCoeff) = spectrumFinset (pauliAlgoMatrix hCoeff κ) := by
  ext z; rw [mem_spectrumFinset_iff, mem_spectrumFinset_iff,
    spectrum_pauliHamiltonian_eq_spectrum_pauliAlgoMatrix h0 hcl hCoeff κ]

/-- Resolvent sets of `pauliHamiltonian T hCoeff` and `pauliAlgoMatrix hCoeff κ` coincide. -/
theorem resolventSet_pauliHamiltonian_eq {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    _root_.resolventSet ℂ (pauliHamiltonian T hCoeff) =
      _root_.resolventSet ℂ (pauliAlgoMatrix hCoeff κ) := by
  ext z; rw [_root_.spectrum.mem_resolventSet_iff, _root_.spectrum.mem_resolventSet_iff,
    ← _root_.spectrum.notMem_iff, ← _root_.spectrum.notMem_iff,
    spectrum_pauliHamiltonian_eq_spectrum_pauliAlgoMatrix h0 hcl hCoeff κ]

/-- The transpose `(pauliAlgoMatrix hCoeff κ)ᵀ` has the same spectrum as `pauliAlgoMatrix`. -/
theorem spectrum_pauliAlgoMatrix_transpose_eq {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) :
    spectrum ℂ (pauliAlgoMatrix hCoeff κ)ᵀ = spectrum ℂ (pauliAlgoMatrix hCoeff κ) := by
  ext z; rw [mem_spectrum_iff_det_eq_zero, mem_spectrum_iff_det_eq_zero]
  nth_rw 2 [← Matrix.det_transpose]
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]

/-- Solving `(z • 1 - A) *ᵥ r = e₀` certifies `z ∈ resolventSet ℂ H`, solves `_root_.resolvent H z`,
and identifies `r` with the first column of `_root_.resolvent A z`. -/
theorem resolvent_pauliHamiltonian_eq_of_mulVec {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {z : ℂ} {r : Fin (τ + 1) → ℂ}
    (hr : (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - pauliAlgoMatrix hCoeff κ) *ᵥ r =
      Pi.single 0 1) :
    z ∈ _root_.resolventSet ℂ (pauliHamiltonian T hCoeff) ∧
      _root_.resolvent (pauliHamiltonian T hCoeff) z =
        ∑ i : Fin (τ + 1), r i • pauliOp (pauliAlgoKey κ i) ∧
      ∀ i : Fin (τ + 1), r i = _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0 :=
  resolvent_eq_of_mulVec_of_right_action h0 κ _ _ (fun w v ↦ by
    rw [← pauliOp_zero]; exact pauliLinearCombo_mul_sub_hamiltonian h0 hcl hCoeff κ w v) hr

/-- Resolvent expansion formula: on `_root_.resolventSet ℂ H`,
`(z I - H)⁻¹ = ∑ i, _root_.resolvent A z i 0 • pauliOp (pauliAlgoKey κ i)`. -/
theorem resolvent_pauliHamiltonian_eq_sum {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ (pauliHamiltonian T hCoeff)) :
    _root_.resolvent (pauliHamiltonian T hCoeff) z =
      ∑ i : Fin (τ + 1),
        _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0 • pauliOp (pauliAlgoKey κ i) :=
  resolvent_eq_sum_of_right_action h0 κ _ _ (fun w v ↦ by
    rw [← pauliOp_zero]; exact pauliLinearCombo_mul_sub_hamiltonian h0 hcl hCoeff κ w v) hz

/-- Separated `0` and `Fin τ` form of the resolvent expansion. -/
theorem resolvent_pauliHamiltonian_eq_add_sum {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ (pauliHamiltonian T hCoeff)) :
    _root_.resolvent (pauliHamiltonian T hCoeff) z =
      _root_.resolvent (pauliAlgoMatrix hCoeff κ) z 0 0 • pauliOp 0 +
        ∑ i : Fin τ,
          _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i.succ 0 • pauliOp (κ i).1 := by
  rw [resolvent_pauliHamiltonian_eq_sum h0 hcl hCoeff κ hz, Fin.sum_univ_succ]; rfl

/-- Solving `(z • 1 - Aᵀ) *ᵥ r = e₀` also certifies `z ∈ resolventSet ℂ H`, solves
`_root_.resolvent H z`, and identifies `r` with `_root_.resolvent A z · 0`. -/
theorem resolvent_pauliHamiltonian_eq_of_transpose_mulVec {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {z : ℂ} {r : Fin (τ + 1) → ℂ}
    (hr : (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) -
        (pauliAlgoMatrix hCoeff κ)ᵀ) *ᵥ r = Pi.single 0 1) :
    z ∈ _root_.resolventSet ℂ (pauliHamiltonian T hCoeff) ∧
      _root_.resolvent (pauliHamiltonian T hCoeff) z =
        ∑ i : Fin (τ + 1), r i • pauliOp (pauliAlgoKey κ i) ∧
      ∀ i : Fin (τ + 1), r i = _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0 := by
  have hR := (sub_hamiltonian_mul_pauliLinearCombo_eq_one_iff h0 hcl hCoeff κ z r).mpr hr
  have hdet : IsUnit (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
      pauliHamiltonian T hCoeff).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (b :=
      (∑ i : Fin (τ + 1), r i • pauliOp (pauliAlgoKey κ i)).det)
      (by rw [← Matrix.det_mul, hR, Matrix.det_one]))
  have hL : (∑ i : Fin (τ + 1), r i • pauliOp (pauliAlgoKey κ i)) *
      (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - pauliHamiltonian T hCoeff) = 1 := by
    rw [← Matrix.inv_eq_right_inv hR]; exact Matrix.nonsing_inv_mul _ hdet
  exact resolvent_pauliHamiltonian_eq_of_mulVec h0 hcl hCoeff κ
    ((pauliLinearCombo_mul_sub_hamiltonian_eq_one_iff h0 hcl hCoeff κ z r).mp hL)

/-- On `_root_.resolventSet ℂ H`, the `0`-th column of `_root_.resolvent A z` satisfies both
`(z • 1 - A) *ᵥ r = e₀` and `(z • 1 - Aᵀ) *ᵥ r = e₀`. -/
theorem resolvent_pauliAlgoMatrix_mulVec {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ (pauliHamiltonian T hCoeff)) :
    (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - pauliAlgoMatrix hCoeff κ) *ᵥ
        (fun i ↦ _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0) = Pi.single 0 1 ∧
      (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - (pauliAlgoMatrix hCoeff κ)ᵀ) *ᵥ
        (fun i ↦ _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0) = Pi.single 0 1 := by
  have hunitH := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sub_of_mem_resolventSet hz)
  have hres := resolvent_pauliHamiltonian_eq_sum h0 hcl hCoeff κ hz
  have hleft : (∑ i : Fin (τ + 1),
      _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0 • pauliOp (pauliAlgoKey κ i)) *
        (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - pauliHamiltonian T hCoeff) = 1 := by
    rw [← hres, resolvent_eq_smul_one_sub_inv]; exact Matrix.nonsing_inv_mul _ hunitH
  have hright : (z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - pauliHamiltonian T hCoeff) *
      (∑ i : Fin (τ + 1),
        _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0 • pauliOp (pauliAlgoKey κ i)) = 1 := by
    rw [← hres, resolvent_eq_smul_one_sub_inv]; exact Matrix.mul_nonsing_inv _ hunitH
  exact ⟨(pauliLinearCombo_mul_sub_hamiltonian_eq_one_iff h0 hcl hCoeff κ z _).mp hleft,
    (sub_hamiltonian_mul_pauliLinearCombo_eq_one_iff h0 hcl hCoeff κ z _).mp hright⟩

/-- The resolvent of a closed Pauli Hamiltonian stays in `pauliSpanSubspace T`. -/
theorem resolvent_pauliHamiltonian_mem_pauliSpanSubspace {n : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) {z : ℂ}
    (hz : z ∈ _root_.resolventSet ℂ (pauliHamiltonian T hCoeff)) :
    _root_.resolvent (pauliHamiltonian T hCoeff) z ∈ pauliSpanSubspace T := by
  let κ := (Fintype.equivFin { K : PauliKey n // K ∈ T }).symm
  rw [resolvent_pauliHamiltonian_eq_sum h0 hcl hCoeff κ hz]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (pauliOp_mem_pauliSpanSubspace (pauliAlgoKey_mem_insert κ i))

/-- Entry `(i, 0)` of `_root_.resolvent A z` equals `adjugate (z • 1 - A) i 0 / det (z • 1 - A)`.
-/
theorem resolvent_pauliAlgoMatrix_apply_zero {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (z : ℂ) (i : Fin (τ + 1)) :
    _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0 =
      (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - pauliAlgoMatrix hCoeff κ).adjugate i 0 /
        (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) - pauliAlgoMatrix hCoeff κ).det := by
  rw [resolvent_eq_det_inv_smul_adjugate, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Adjugate-determinant form of the Pauli-basis resolvent expansion. -/
theorem resolvent_pauliHamiltonian_eq_sum_adjugate {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ (pauliHamiltonian T hCoeff)) :
    _root_.resolvent (pauliHamiltonian T hCoeff) z =
      ∑ i : Fin (τ + 1),
        ((z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) -
            pauliAlgoMatrix hCoeff κ).adjugate i 0 /
          (z • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) -
            pauliAlgoMatrix hCoeff κ).det) • pauliOp (pauliAlgoKey κ i) := by
  rw [resolvent_pauliHamiltonian_eq_sum h0 hcl hCoeff κ hz]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [resolvent_pauliAlgoMatrix_apply_zero]

/-- Each entry of `_root_.resolvent (pauliAlgoMatrix hCoeff κ)` is meromorphic on `ℂ`. -/
theorem meromorphicOn_resolvent_pauliAlgoMatrix_apply {n τ : ℕ} {T : Finset (PauliKey n)}
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i j : Fin (τ + 1)) :
    MeromorphicOn (fun z : ℂ ↦ _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i j) Set.univ :=
  meromorphicOn_resolvent_apply (pauliAlgoMatrix hCoeff κ) i j

/-- Each entry of `_root_.resolvent (pauliAlgoMatrix hCoeff κ)` is analytic on
`_root_.resolventSet ℂ (pauliHamiltonian T hCoeff)`. -/
theorem analyticOnNhd_resolvent_pauliAlgoMatrix_apply {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i j : Fin (τ + 1)) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i j)
      (_root_.resolventSet ℂ (pauliHamiltonian T hCoeff)) := by
  rw [resolventSet_pauliHamiltonian_eq h0 hcl hCoeff κ]
  exact analyticOnNhd_resolvent_apply (pauliAlgoMatrix hCoeff κ) i j

/-- Each entry of `_root_.resolvent A` is analytic at points outside `spectrum ℂ H`. -/
theorem analyticAt_resolvent_pauliAlgoMatrix_apply_of_notMem_spectrum {n τ : ℕ}
    {T : Finset (PauliKey n)} (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    (i j : Fin (τ + 1)) {s : ℂ} (hs : s ∉ spectrum ℂ (pauliHamiltonian T hCoeff)) :
    AnalyticAt ℂ (fun z : ℂ ↦ _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i j) s := by
  refine analyticOnNhd_resolvent_pauliAlgoMatrix_apply h0 hcl hCoeff κ i j s ?_
  rwa [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff]

private noncomputable def algoMatrixEntryCLM {m : Type*} [Fintype m] (i j : m) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Every entry of `_root_.resolvent A z` has at worst a simple pole (`-1 ≤ meromorphicOrderAt`).
-/
theorem neg_one_le_meromorphicOrderAt_resolvent_pauliAlgoMatrix_apply {n τ : ℕ}
    {T : Finset (PauliKey n)} (hCoeff : PauliKey n → ℝ)
    (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (i j : Fin (τ + 1)) (s : ℂ) :
    (-1 : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ ↦ _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i j) s := by
  set A := pauliAlgoMatrix hCoeff κ
  by_cases hs : s ∈ spectrum ℂ A
  · have hord :=
      meromorphicOrderAt_resolvent_of_isHermitian (pauliAlgoMatrix_isHermitian hCoeff κ) hs
    obtain ⟨g, hg, _, hfg⟩ := (meromorphicOrderAt_eq_int_iff (meromorphicAt_resolvent A s)).mp hord
    have hev : (fun z ↦ (z - s) * _root_.resolvent A z i j) =ᶠ[𝓝[≠] s] fun z ↦ g z i j := by
      filter_upwards [hfg, self_mem_nhdsWithin] with z hz hzne
      rw [hz, Matrix.smul_apply, smul_eq_mul, zpow_neg_one, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hzne), one_mul]
    have hnonneg : 0 ≤ meromorphicOrderAt ((fun z : ℂ ↦ z - s) *
        (fun z ↦ _root_.resolvent A z i j)) s := by
      change 0 ≤ meromorphicOrderAt (fun z ↦ (z - s) * _root_.resolvent A z i j) s
      rw [meromorphicOrderAt_congr hev]
      exact (((algoMatrixEntryCLM i j).analyticAt _).comp hg).meromorphicOrderAt_nonneg
    have hsub_mero : MeromorphicAt (fun z : ℂ ↦ z - s) s :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt
    have hres_mero : MeromorphicAt (fun z ↦ _root_.resolvent A z i j) s :=
      meromorphicOn_resolvent_apply A i j s (Set.mem_univ s)
    have hsub_ord : meromorphicOrderAt (fun z : ℂ ↦ z - s) s = (1 : ℤ) :=
      (meromorphicOrderAt_eq_int_iff hsub_mero).mpr
        ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall fun z ↦ by simp⟩
    rw [meromorphicOrderAt_mul hsub_mero hres_mero, hsub_ord] at hnonneg
    cases h : meromorphicOrderAt (fun z ↦ _root_.resolvent A z i j) s with
    | top => simp
    | coe k =>
      rw [h, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at hnonneg
      have hk : (-1 : ℤ) ≤ k := by omega
      exact (WithTop.coe_le_coe.mpr hk : ((-1 : ℤ) : WithTop ℤ) ≤ (k : WithTop ℤ))
  · have hsR : s ∈ _root_.resolventSet ℂ A := by
      rwa [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff]
    exact le_trans (WithTop.coe_le_coe.mpr (by norm_num : (-1 : ℤ) ≤ 0))
      (analyticOnNhd_resolvent_apply A i j s hsR).meromorphicOrderAt_nonneg

/-- Every spectral point of `pauliHamiltonian T hCoeff` is a simple pole of its resolvent. -/
theorem meromorphicOrderAt_resolvent_pauliHamiltonian_of_mem_spectrum {n : ℕ}
    {T : Finset (PauliKey n)} (hCoeff : PauliKey n → ℝ)
    {s : ℂ} (hs : s ∈ spectrum ℂ (pauliHamiltonian T hCoeff)) :
    meromorphicOrderAt (_root_.resolvent (pauliHamiltonian T hCoeff)) s = (-1 : ℤ) :=
  meromorphicOrderAt_resolvent_of_isHermitian (pauliHamiltonian_isHermitian T hCoeff) hs

/-- Pauli coordinate of a basis Pauli operator `pauliOp K` at key `L`. -/
@[simp]
theorem pauliCoeff_pauliOp {n : ℕ} (K L : PauliKey n) :
    pauliCoeff (pauliOp K) L = if K = L then 1 else 0 := by
  rw [pauliCoeff_def, trace_pauliOp_mul]
  by_cases h : K = L
  · simp [h, qubitHilbertDim_def]
  · simp [h, Ne.symm h]

/-- On `_root_.resolventSet ℂ H`, the Pauli coordinate of `(z I - H)⁻¹` at key `pauliAlgoKey κ i`
equals `_root_.resolvent A z i 0`. -/
theorem pauliCoeff_resolvent_pauliHamiltonian {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {z : ℂ} (hz : z ∈ _root_.resolventSet ℂ (pauliHamiltonian T hCoeff)) (i : Fin (τ + 1)) :
    pauliCoeff (_root_.resolvent (pauliHamiltonian T hCoeff) z) (pauliAlgoKey κ i) =
      _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0 := by
  rw [resolvent_pauliHamiltonian_eq_sum h0 hcl hCoeff κ hz, pauliCoeff_def, Finset.mul_sum]
  simp_rw [Algebra.mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    trace_pauliOp_mul]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, qubitHilbertDim_def, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm (_root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0), ← mul_assoc,
      inv_mul_cancel₀ (by positivity : ((2 : ℂ) ^ n) ≠ 0), one_mul]
  · intro j _ hji
    have hneq : pauliAlgoKey κ i ≠ pauliAlgoKey κ j :=
      fun h ↦ hji (pauliAlgoKey_injective h0 κ h).symm
    simp [hneq]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Outside `insert 0 T`, the Pauli coordinates of `(z I - H)⁻¹` vanish identically. -/
theorem pauliCoeff_resolvent_pauliHamiltonian_eq_zero {n : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) {z : ℂ}
    (hz : z ∈ _root_.resolventSet ℂ (pauliHamiltonian T hCoeff))
    {K : PauliKey n} (hK : K ∉ insert (0 : PauliKey n) T) :
    pauliCoeff (_root_.resolvent (pauliHamiltonian T hCoeff) z) K = 0 := by
  let κ := (Fintype.equivFin { K : PauliKey n // K ∈ T }).symm
  rw [resolvent_pauliHamiltonian_eq_sum h0 hcl hCoeff κ hz, pauliCoeff_def, Finset.mul_sum]
  simp_rw [Algebra.mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    trace_pauliOp_mul]
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  have hneq : K ≠ pauliAlgoKey κ i := fun h ↦ hK (h ▸ pauliAlgoKey_mem_insert κ i)
  simp [hneq]

end SubalgebraAndResolvent

/-! ### 5. Algorithmic Exponential, Partition Function, and Complex Extension -/

section AlgorithmicExponentialAndGeneralization

/-- `S`-superset form of the algorithmic exponential residue formula. -/
theorem exp_pauliHamiltonian_eq_sum_residue_algo_of_subset {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {S : Finset ℂ} (hMS : spectrum ℂ (pauliHamiltonian T hCoeff) ⊆ (S : Set ℂ)) (β : ℂ) :
    NormedSpace.exp ((-β) • pauliHamiltonian T hCoeff) =
      ∑ i : Fin (τ + 1),
        (∑ s ∈ S, TauCeti.Contour.residue
          (fun z ↦ Complex.exp (-β * z) * _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0) s) •
          pauliOp (pauliAlgoKey κ i) :=
  exp_neg_smul_eq_sum_residue_basis β hMS
    (fun i _ s _ ↦ meromorphicOn_resolvent_apply (pauliAlgoMatrix hCoeff κ) i 0 s (Set.mem_univ s))
    (fun _ hz ↦ resolvent_pauliHamiltonian_eq_sum h0 hcl hCoeff κ hz)

/-- Main algorithmic formula: for a closed traceless sparse Hamiltonian `H`,
$\mathrm{e}^{-\beta \hat{H}}$ expands in $\{\hat{\sigma}_K : K \in \mathcal{T} \cup \{0\}\}$
via residues of $\mathrm{e}^{-\beta z} ((zI - A)^{-1})_{i, 0}$. -/
theorem exp_pauliHamiltonian_eq_sum_residue_algo {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (β : ℂ) :
    NormedSpace.exp ((-β) • pauliHamiltonian T hCoeff) =
      ∑ i : Fin (τ + 1),
        (∑ s ∈ spectrumFinset (pauliHamiltonian T hCoeff), TauCeti.Contour.residue
          (fun z ↦ Complex.exp (-β * z) * _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0) s) •
          pauliOp (pauliAlgoKey κ i) :=
  exp_pauliHamiltonian_eq_sum_residue_algo_of_subset h0 hcl hCoeff κ
    (coe_spectrumFinset _).symm.subset β

/-- Separated `0` and `Fin τ` form of the algorithmic exponential formula. -/
theorem exp_pauliHamiltonian_eq_add_sum_residue_algo {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (β : ℂ) :
    NormedSpace.exp ((-β) • pauliHamiltonian T hCoeff) =
      (∑ s ∈ spectrumFinset (pauliHamiltonian T hCoeff), TauCeti.Contour.residue
          (fun z ↦ Complex.exp (-β * z) * _root_.resolvent (pauliAlgoMatrix hCoeff κ) z 0 0) s) •
        pauliOp 0 +
      ∑ i : Fin τ,
        (∑ s ∈ spectrumFinset (pauliHamiltonian T hCoeff), TauCeti.Contour.residue
          (fun z ↦ Complex.exp (-β * z) * _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i.succ 0)
            s) • pauliOp (κ i).1 := by
  rw [exp_pauliHamiltonian_eq_sum_residue_algo h0 hcl hCoeff κ β, Fin.sum_univ_succ]; rfl

/-- Algorithmic unitary time-evolution formula $\mathrm{e}^{-i t \hat{H}}$. -/
theorem unitaryDynamicsMat_pauliHamiltonian_eq_sum_residue_algo {n τ : ℕ}
    {T : Finset (PauliKey n)} (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (t : ℝ) :
    unitaryDynamicsMat (pauliHamiltonian T hCoeff) t =
      ∑ i : Fin (τ + 1),
        (∑ s ∈ spectrumFinset (pauliHamiltonian T hCoeff),
          TauCeti.Contour.residue
            (fun z ↦ Complex.exp (-(Complex.I * (t : ℂ)) * z) *
              _root_.resolvent (pauliAlgoMatrix hCoeff κ) z i 0) s) •
          pauliOp (pauliAlgoKey κ i) := by
  rw [unitaryDynamicsMat_def]
  exact exp_pauliHamiltonian_eq_sum_residue_algo h0 hcl hCoeff κ (Complex.I * (t : ℂ))

/-- Ordering-independent (`pauliCoeff`) form of the algorithmic exponential formula over
`insert 0 T`. -/
theorem exp_pauliHamiltonian_eq_sum_residue_insert_zero {n : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (β : ℂ) :
    NormedSpace.exp ((-β) • pauliHamiltonian T hCoeff) =
      ∑ K ∈ insert (0 : PauliKey n) T,
        (∑ s ∈ spectrumFinset (pauliHamiltonian T hCoeff),
          TauCeti.Contour.residue
            (fun z ↦ Complex.exp (-β * z) *
              pauliCoeff (_root_.resolvent (pauliHamiltonian T hCoeff) z) K) s) • pauliOp K := by
  let κ := (Fintype.equivFin { K : PauliKey n // K ∈ T }).symm
  rw [exp_pauliHamiltonian_eq_sum_residue_algo h0 hcl hCoeff κ β]
  refine Finset.sum_bij (fun i _ ↦ pauliAlgoKey κ i)
    (fun i _ ↦ pauliAlgoKey_mem_insert κ i) (fun _ _ _ _ h ↦ pauliAlgoKey_injective h0 κ h)
    (fun K hK ↦ ⟨(pauliAlgoEquiv h0 κ).symm ⟨K, hK⟩, Finset.mem_univ _,
      congrArg Subtype.val ((pauliAlgoEquiv h0 κ).apply_symm_apply ⟨K, hK⟩)⟩)
    (fun i _ ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ TauCeti.Contour.residue_congr_nhdsNE ?_
  have hmem : ∀ᶠ z in 𝓝[≠] s, z ∈ _root_.resolventSet ℂ (pauliHamiltonian T hCoeff) := by
    have hfin : (spectrum ℂ (pauliHamiltonian T hCoeff) \ {s}).Finite :=
      (Matrix.finite_spectrum _).subset Set.sdiff_subset
    filter_upwards [nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)),
      self_mem_nhdsWithin] with z hz1 hz2
    rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff]
    exact fun hzs ↦ hz1 ⟨hzs, hz2⟩
  filter_upwards [hmem] with z hz
  rw [pauliCoeff_resolvent_pauliHamiltonian h0 hcl hCoeff κ hz i]

/-- `S`-superset form of the algorithmic partition function formula. -/
theorem gibbsPartitionFn_pauliHamiltonian_eq_sum_residue_of_subset {n τ : ℕ}
    {T : Finset (PauliKey n)} (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T })
    {S : Finset ℂ} (hMS : spectrum ℂ (pauliHamiltonian T hCoeff) ⊆ (S : Set ℂ)) (β : ℂ) :
    gibbsPartitionFn (pauliHamiltonian T hCoeff) β =
      (qubitHilbertDim n : ℂ) * ∑ s ∈ S, TauCeti.Contour.residue
        (fun z ↦ Complex.exp (-β * z) * _root_.resolvent (pauliAlgoMatrix hCoeff κ) z 0 0) s := by
  change (NormedSpace.exp ((-β) • pauliHamiltonian T hCoeff)).trace = _
  rw [← trace_pauliOp_zero n]
  refine trace_exp_neg_smul_of_traceless_basis (k₀ := (0 : Fin (τ + 1))) β (Finset.mem_univ 0)
    (fun i _ hi ↦ ?_) hMS
    (fun i _ s _ ↦ meromorphicOn_resolvent_apply (pauliAlgoMatrix hCoeff κ) i 0 s (Set.mem_univ s))
    (fun _ hz ↦ resolvent_pauliHamiltonian_eq_sum h0 hcl hCoeff κ hz)
  exact trace_pauliOp_ne_zero fun h ↦
    hi (pauliAlgoKey_injective h0 κ (h.trans (pauliAlgoKey_zero κ).symm))

/-- Algorithmic partition function formula:
$\mathcal{Z} = 2^n \sum_{s \in \mathrm{Sp}(\hat{H})}
\mathrm{res}\big[\mathrm{e}^{-\beta z} ((zI - A)^{-1})_{0,0}\big]$. -/
theorem gibbsPartitionFn_pauliHamiltonian_eq_sum_residue {n τ : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T)
    (hCoeff : PauliKey n → ℝ) (κ : Fin τ ≃ { K : PauliKey n // K ∈ T }) (β : ℂ) :
    gibbsPartitionFn (pauliHamiltonian T hCoeff) β =
      (qubitHilbertDim n : ℂ) *
        ∑ s ∈ spectrumFinset (pauliHamiltonian T hCoeff), TauCeti.Contour.residue
          (fun z ↦ Complex.exp (-β * z) * _root_.resolvent (pauliAlgoMatrix hCoeff κ) z 0 0) s :=
  gibbsPartitionFn_pauliHamiltonian_eq_sum_residue_of_subset h0 hcl hCoeff κ
    (coe_spectrumFinset _).symm.subset β

/-- Real dimension of the Lie subalgebra spanned by $\{i\hat{\sigma}_K : K \in \mathcal{T}\}$
in $\mathfrak{su}(2^n)$ equals $\tau = |\mathcal{T}|$. -/
theorem finrank_pauliSpanLieSubalgebra {n : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T) :
    Module.finrank ℝ (pauliSpanLieSubalgebra h0 hcl) = T.card := by
  let gen : { K : PauliKey n // K ∈ T } → specialUnitaryLieAlgebra n := fun K ↦
    ⟨skewPauliOp K.1, skewPauliOp_mem_specialUnitaryLieAlgebra (fun h ↦ h0 (h ▸ K.2))⟩
  have hgen_mem : ∀ K, gen K ∈ pauliSpanLieSubalgebra h0 hcl := fun K ↦
    Submodule.subset_span ⟨K, rfl⟩
  let b : Module.Basis { K : PauliKey n // K ∈ T } ℝ (pauliSpanLieSubalgebra h0 hcl) :=
    Module.Basis.mk (v := fun K ↦ ⟨gen K, hgen_mem K⟩)
      (by
        rw [Fintype.linearIndependent_iff]; intro c hc K
        have hmat : ∑ L : { K : PauliKey n // K ∈ T },
            ((c L : ℂ) * Complex.I) • pauliOp L.1 = 0 := by
          simpa [gen, skewPauliOp_def, ← smul_assoc, Complex.real_smul] using
            congrArg (fun x : pauliSpanLieSubalgebra h0 hcl ↦ (x.1.1 : Matrix _ _ ℂ)) hc
        have hlin : LinearIndependent ℂ (fun L : { K : PauliKey n // K ∈ T } ↦ pauliOp L.1) :=
          (linearIndependent_pauliOp n).comp Subtype.val Subtype.val_injective
        exact Complex.ofReal_eq_zero.mp
          ((mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin _ hmat K)).resolve_right
            Complex.I_ne_zero))
      (by
        intro ⟨x, hx⟩ _
        have hx' : x ∈ Submodule.span ℝ (Set.range gen) := hx
        refine Submodule.span_induction
          (p := fun y (hy : y ∈ Submodule.span ℝ (Set.range gen)) ↦
            (⟨y, hy⟩ : pauliSpanLieSubalgebra h0 hcl) ∈ Submodule.span ℝ
              (Set.range fun K ↦ (⟨gen K, hgen_mem K⟩ : pauliSpanLieSubalgebra h0 hcl)))
          ?_ (zero_mem _) (fun _ _ _ _ hma hmb ↦ add_mem hma hmb)
          (fun r _ _ hma ↦ Submodule.smul_mem _ r hma) hx'
        rintro _ ⟨K, rfl⟩; exact Submodule.subset_span ⟨K, rfl⟩)
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe]

/-- Sparse-support reduction of a Hermitian matrix supported on `insert 0 T` (`0 ∉ T`) to a
traceless `pauliHamiltonian T hCoeff` plus a scalar phase factor. -/
theorem exp_hermitian_eq_smul_pauliHamiltonian_of_support {n : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M.IsHermitian) (hsupp : ∀ K ∉ insert (0 : PauliKey n) T, pauliCoeff M K = 0)
    (β : ℂ) :
    let c : ℂ := (qubitHilbertDim n : ℂ)⁻¹ * M.trace
    let hCoeff : PauliKey n → ℝ := fun K ↦ (pauliCoeff M K).re
    M = c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + pauliHamiltonian T hCoeff ∧
      NormedSpace.exp ((-β) • M) =
        Complex.exp (-β * c) • NormedSpace.exp ((-β) • pauliHamiltonian T hCoeff) := by
  intro c hCoeff
  have hc_eq : c = pauliCoeff M 0 := by rw [pauliCoeff_def, pauliOp_zero, one_mul]
  have hM_exp : M = c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
      pauliHamiltonian T hCoeff := by
    conv_lhs => rw [eq_sum_pauliCoeff M]
    rw [← Finset.sum_subset (Finset.subset_univ (insert (0 : PauliKey n) T))
      (fun K _ hK ↦ by rw [hsupp K hK, zero_smul]),
      Finset.sum_insert h0, pauliOp_zero, hc_eq, pauliHamiltonian_def]
    congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_; congr 1
    exact Complex.ext rfl
      (by rw [Complex.ofReal_im]; exact pauliCoeff_im_eq_zero_of_isHermitian hM K)
  have hdiff : M - c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      pauliHamiltonian T hCoeff := by rw [hM_exp, add_sub_cancel_left]
  refine ⟨hM_exp, ?_⟩
  rw [← hdiff]; exact (exp_sub_trace_smul_one M β).2

/-- Reduction of any Hermitian matrix `M` to a traceless Pauli Hamiltonian plus a scalar phase
factor. -/
theorem exp_hermitian_eq_smul_pauliHamiltonian {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.IsHermitian) (β : ℂ) :
    let c : ℂ := (qubitHilbertDim n : ℂ)⁻¹ * M.trace
    let hCoeff : PauliKey n → ℝ := fun K ↦ (pauliCoeff M K).re
    M = c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        pauliHamiltonian (Finset.univ.erase 0) hCoeff ∧
      NormedSpace.exp ((-β) • M) =
        Complex.exp (-β * c) •
          NormedSpace.exp ((-β) • pauliHamiltonian (Finset.univ.erase 0) hCoeff) :=
  exp_hermitian_eq_smul_pauliHamiltonian_of_support
    (Finset.notMem_erase (0 : PauliKey n) Finset.univ) hM
    (fun K hK ↦ by
      exfalso; apply hK
      by_cases hK0 : K = 0
      · exact hK0 ▸ Finset.mem_insert_self 0 (Finset.univ.erase (0 : PauliKey n))
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hK0, Finset.mem_univ K⟩)) β

end AlgorithmicExponentialAndGeneralization

end Papers.arxiv_2509_08600
