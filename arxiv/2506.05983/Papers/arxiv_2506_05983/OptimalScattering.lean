module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Capacity of
   MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)", arXiv:2506.05983 (v1),
   https://arxiv.org/abs/2506.05983v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05983.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Optimal Scattering Matrices and Channel Diagonalization

Formalizes Sections V-A and V-B of Matteo Nerini and Bruno Clerckx,
*Capacity of MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)*
(`arXiv:2506.05983v1`), under standard Lean axioms.

## Main declarations

- `txLeftSingularBlock`, `txNullSingularBlock`, `rxLeftSingularBlock`, `rxNullSingularBlock`:
  partitions $\bar{\mathbf{V}}, \tilde{\mathbf{V}}$ and $\bar{\mathbf{U}}, \tilde{\mathbf{U}}$
  of the right and left singular vector matrices into the first $N_S$ and remaining $N_T - N_S$
  (or $N_R - N_S$) columns, together with their orthonormality and completeness identities.
- `isLosslessReciprocalScattering_fromBlocks_zero_left`,
  `isLosslessReciprocalScattering_generalTxCompletion`,
  `isLosslessReciprocalScattering_posTxScattering`:
  block characterization and general symmetric unitary completion family for the transmitter
  MiLAC scattering matrix.
- `optimalTxScattering`, `optimalRxScattering`,
  `isLosslessReciprocalScattering_optimalTxScattering`,
  `isLosslessReciprocalScattering_optimalRxScattering`,
  `isFeasibleScatteringDesign_optimalScattering`:
  closed-form symmetric unitary scattering matrices $\boldsymbol{\Theta}_F^\star$ and
  $\boldsymbol{\Theta}_G^\star$ and joint scattering feasibility.
- `txPrecoderOfScattering_optimalTxScattering`, `rxCombinerOfScattering_optimalRxScattering`,
  `optimal_channel_diagonalization`, `achievableRate_optimalScattering`:
  induced precoder $\mathbf{F}^\star = \bar{\mathbf{V}}/2$, combiner
  $\mathbf{G}^\star = \bar{\mathbf{U}}^H/2$, exact channel diagonalization
  $\mathbf{G}^\star \mathbf{H} \mathbf{F}^\star = [\mathbf{\Sigma}]_{1:N_S, 1:N_S}/4$, and
  closed-form achievable sum rate $R$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.05983v1`):
- Section IV-C, Eq. (50): `txLeftSingularBlock`, `txNullSingularBlock`,
  `rxLeftSingularBlock`, `rxNullSingularBlock`.
- Section V-A, Eqs. (53)–(67):
  `isLosslessReciprocalScattering_fromBlocks_zero_left`,
  `isLosslessReciprocalScattering_generalTxCompletion`,
  `isLosslessReciprocalScattering_posTxScattering`,
  `optimalTxScattering`, `isLosslessReciprocalScattering_optimalTxScattering`.
- Section V-B, Eqs. (68)–(69):
  `optimalRxScattering`, `isLosslessReciprocalScattering_optimalRxScattering`,
  `isFeasibleScatteringDesign_optimalScattering`,
  `txPrecoderOfScattering_optimalTxScattering`, `rxCombinerOfScattering_optimalRxScattering`,
  `optimal_channel_diagonalization`, `achievableRate_optimalScattering`.

## References

- Matteo Nerini and Bruno Clerckx, *Capacity of MIMO Systems Aided by Microwave Linear Analog
  Computers (MiLACs)*, `arXiv:2506.05983v1` (2025).
-/

public section

open scoped BigOperators Matrix ComplexConjugate

namespace Papers.arxiv_2506_05983

/-! ### Private Helpers for Column Partitions and Conjugate-Transpose Blocks -/

section Helpers

private lemma leftCols_conjTranspose_mul_self {N_S N : ℕ} (hSN : N_S ≤ N)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (Matrix.of fun i (s : Fin N_S) ↦ W i ⟨s.1, lt_of_lt_of_le s.2 hSN⟩)ᴴ *
      (Matrix.of fun i (s : Fin N_S) ↦ W i ⟨s.1, lt_of_lt_of_le s.2 hSN⟩) = 1 := by
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  ext s s'
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] using
    congr_fun (congr_fun hWW ⟨s.1, lt_of_lt_of_le s.2 hSN⟩) ⟨s'.1, lt_of_lt_of_le s'.2 hSN⟩

private lemma nullCols_conjTranspose_mul_self {N_S N : ℕ} (hSN : N_S ≤ N)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (Matrix.of fun i (k : Fin (N - N_S)) ↦ W i ⟨N_S + k.1, by omega⟩)ᴴ *
      (Matrix.of fun i (k : Fin (N - N_S)) ↦ W i ⟨N_S + k.1, by omega⟩) = 1 := by
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  ext k k'
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Nat.add_left_cancel_iff,
    Fin.ext_iff] using
    congr_fun (congr_fun hWW ⟨N_S + k.1, by omega⟩) ⟨N_S + k'.1, by omega⟩

private lemma leftCols_conjTranspose_mul_null {N_S N : ℕ} (hSN : N_S ≤ N)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (Matrix.of fun i (s : Fin N_S) ↦ W i ⟨s.1, lt_of_lt_of_le s.2 hSN⟩)ᴴ *
      (Matrix.of fun i (k : Fin (N - N_S)) ↦ W i ⟨N_S + k.1, by omega⟩) = 0 := by
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  ext s k
  have hne : s.1 ≠ N_S + k.1 := by omega
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.ext_iff, hne] using
    congr_fun (congr_fun hWW ⟨s.1, lt_of_lt_of_le s.2 hSN⟩) ⟨N_S + k.1, by omega⟩

private lemma sum_fin_split {N_S N : ℕ} (hSN : N_S ≤ N) (f : Fin N → ℂ) :
    ∑ a : Fin N, f a =
      (∑ s : Fin N_S, f ⟨s.1, lt_of_lt_of_le s.2 hSN⟩) +
        (∑ k : Fin (N - N_S), f ⟨N_S + k.1, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hSN)) f, Fin.sum_univ_add]
  congr 1

private lemma leftCols_mul_conjTranspose_add_null {N_S N : ℕ} (hSN : N_S ≤ N)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (Matrix.of fun i (s : Fin N_S) ↦ W i ⟨s.1, lt_of_lt_of_le s.2 hSN⟩) *
        (Matrix.of fun i (s : Fin N_S) ↦ W i ⟨s.1, lt_of_lt_of_le s.2 hSN⟩)ᴴ +
      (Matrix.of fun i (k : Fin (N - N_S)) ↦ W i ⟨N_S + k.1, by omega⟩) *
        (Matrix.of fun i (k : Fin (N - N_S)) ↦ W i ⟨N_S + k.1, by omega⟩)ᴴ = 1 := by
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  ext i j
  have hent := congr_fun (congr_fun hWW i) j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply] at hent ⊢
  rw [← sum_fin_split hSN (fun a ↦ W i a * star (W j a))]
  exact hent

private lemma leftCols_mul_transpose_add_null {N_S N : ℕ} (hSN : N_S ≤ N)
    (W : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.of fun i (s : Fin N_S) ↦ W i ⟨s.1, lt_of_lt_of_le s.2 hSN⟩) *
        (Matrix.of fun i (s : Fin N_S) ↦ W i ⟨s.1, lt_of_lt_of_le s.2 hSN⟩)ᵀ +
      (Matrix.of fun i (k : Fin (N - N_S)) ↦ W i ⟨N_S + k.1, by omega⟩) *
        (Matrix.of fun i (k : Fin (N - N_S)) ↦ W i ⟨N_S + k.1, by omega⟩)ᵀ = W * Wᵀ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [← sum_fin_split hSN (fun a ↦ W i a * W j a)]

private lemma map_star_mul_transpose_add_eq_one {N M : ℕ}
    {B : Matrix (Fin N) (Fin M) ℂ} {A : Matrix (Fin N) (Fin (N - M)) ℂ}
    (h : B * Bᴴ + A * Aᴴ = 1) :
    B.map star * Bᵀ + A.map star * Aᵀ = 1 := by
  ext i j
  simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.one_apply, star_add, star_sum, star_mul', apply_ite star] using
    congr_arg star (congr_fun (congr_fun h i) j)

private lemma transpose_conjTranspose_eq_map_star {m n : Type*} (M : Matrix m n ℂ) :
    (Mᵀ)ᴴ = M.map star := by
  ext i j; simp [Matrix.conjTranspose_apply]

private lemma map_star_conjTranspose_eq_transpose {m n : Type*} (M : Matrix m n ℂ) :
    (M.map star)ᴴ = Mᵀ := by
  ext i j; simp [Matrix.conjTranspose_apply]

end Helpers

/-! ### Singular Vector Column Partitions -/

section SingularPartitions

/-- First `N_S` columns `Vbar ∈ ℂ^{N_T × N_S}` of a right singular vector matrix `V`. -/
@[expose] def txLeftSingularBlock {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) : Matrix (Fin N_T) (Fin N_S) ℂ :=
  Matrix.of fun i s ↦ V i ⟨s.1, lt_of_lt_of_le s.2 hST⟩

lemma txLeftSingularBlock_def {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) :
    txLeftSingularBlock hST V = Matrix.of fun i s ↦ V i ⟨s.1, lt_of_lt_of_le s.2 hST⟩ := rfl

@[simp]
lemma txLeftSingularBlock_apply {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) (i : Fin N_T) (s : Fin N_S) :
    txLeftSingularBlock hST V i s = V i ⟨s.1, lt_of_lt_of_le s.2 hST⟩ := rfl

/-- Trailing `N_T - N_S` columns `Vtilde ∈ ℂ^{N_T × (N_T - N_S)}` of `V`. -/
@[expose] def txNullSingularBlock {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) : Matrix (Fin N_T) (Fin (N_T - N_S)) ℂ :=
  Matrix.of fun i k ↦ V i ⟨N_S + k.1, by omega⟩

lemma txNullSingularBlock_def {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) :
    txNullSingularBlock hST V = Matrix.of fun i k ↦ V i ⟨N_S + k.1, by omega⟩ := rfl

@[simp]
lemma txNullSingularBlock_apply {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) (i : Fin N_T) (k : Fin (N_T - N_S)) :
    txNullSingularBlock hST V i k = V i ⟨N_S + k.1, by omega⟩ := rfl

/-- First `N_S` columns `Ubar ∈ ℂ^{N_R × N_S}` of a left singular vector matrix `U`. -/
@[expose] def rxLeftSingularBlock {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) : Matrix (Fin N_R) (Fin N_S) ℂ :=
  Matrix.of fun r s ↦ U r ⟨s.1, lt_of_lt_of_le s.2 hSR⟩

lemma rxLeftSingularBlock_def {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) :
    rxLeftSingularBlock hSR U = Matrix.of fun r s ↦ U r ⟨s.1, lt_of_lt_of_le s.2 hSR⟩ := rfl

@[simp]
lemma rxLeftSingularBlock_apply {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) (r : Fin N_R) (s : Fin N_S) :
    rxLeftSingularBlock hSR U r s = U r ⟨s.1, lt_of_lt_of_le s.2 hSR⟩ := rfl

/-- Trailing `N_R - N_S` columns `Utilde ∈ ℂ^{N_R × (N_R - N_S)}` of `U`. -/
@[expose] def rxNullSingularBlock {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) : Matrix (Fin N_R) (Fin (N_R - N_S)) ℂ :=
  Matrix.of fun r k ↦ U r ⟨N_S + k.1, by omega⟩

lemma rxNullSingularBlock_def {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) :
    rxNullSingularBlock hSR U = Matrix.of fun r k ↦ U r ⟨N_S + k.1, by omega⟩ := rfl

@[simp]
lemma rxNullSingularBlock_apply {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) (r : Fin N_R) (k : Fin (N_R - N_S)) :
    rxNullSingularBlock hSR U r k = U r ⟨N_S + k.1, by omega⟩ := rfl

/-- Orthonormality `Vbarᴴ * Vbar = 1` of the leading `N_S` columns of unitary `V`. -/
theorem txLeftSingularBlock_conjTranspose_mul_self {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) :
    (txLeftSingularBlock hST V)ᴴ * txLeftSingularBlock hST V = 1 :=
  leftCols_conjTranspose_mul_self hST hV

/-- Orthonormality `Vtildeᴴ * Vtilde = 1` of the trailing `N_T - N_S` columns of unitary `V`. -/
theorem txNullSingularBlock_conjTranspose_mul_self {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) :
    (txNullSingularBlock hST V)ᴴ * txNullSingularBlock hST V = 1 :=
  nullCols_conjTranspose_mul_self hST hV

/-- Mutual orthogonality `Vbarᴴ * Vtilde = 0` for unitary `V`. -/
theorem txLeftSingularBlock_conjTranspose_mul_null {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) :
    (txLeftSingularBlock hST V)ᴴ * txNullSingularBlock hST V = 0 :=
  leftCols_conjTranspose_mul_null hST hV

/-- Mutual orthogonality `Vtildeᴴ * Vbar = 0` for unitary `V`. -/
theorem txNullSingularBlock_conjTranspose_mul_left {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) :
    (txNullSingularBlock hST V)ᴴ * txLeftSingularBlock hST V = 0 := by
  simpa using congr_arg Matrix.conjTranspose (txLeftSingularBlock_conjTranspose_mul_null hST hV)

/-- Completeness `Vbar * Vbarᴴ + Vtilde * Vtildeᴴ = 1` for unitary `V`. -/
theorem txLeftSingularBlock_mul_conjTranspose_add_null {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) :
    txLeftSingularBlock hST V * (txLeftSingularBlock hST V)ᴴ +
      txNullSingularBlock hST V * (txNullSingularBlock hST V)ᴴ = 1 :=
  leftCols_mul_conjTranspose_add_null hST hV

/-- Symmetric partition identity `Vbar * Vbarᵀ + Vtilde * Vtildeᵀ = V * Vᵀ`. -/
theorem txLeftSingularBlock_mul_transpose_add_null {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) :
    txLeftSingularBlock hST V * (txLeftSingularBlock hST V)ᵀ +
      txNullSingularBlock hST V * (txNullSingularBlock hST V)ᵀ = V * Vᵀ :=
  leftCols_mul_transpose_add_null hST V

/-- Orthonormality `Ubarᴴ * Ubar = 1` of the leading `N_S` columns of unitary `U`. -/
theorem rxLeftSingularBlock_conjTranspose_mul_self {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) :
    (rxLeftSingularBlock hSR U)ᴴ * rxLeftSingularBlock hSR U = 1 :=
  leftCols_conjTranspose_mul_self hSR hU

/-- Orthonormality `Utildeᴴ * Utilde = 1` of the trailing `N_R - N_S` columns of unitary `U`. -/
theorem rxNullSingularBlock_conjTranspose_mul_self {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) :
    (rxNullSingularBlock hSR U)ᴴ * rxNullSingularBlock hSR U = 1 :=
  nullCols_conjTranspose_mul_self hSR hU

/-- Mutual orthogonality `Ubarᴴ * Utilde = 0` for unitary `U`. -/
theorem rxLeftSingularBlock_conjTranspose_mul_null {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) :
    (rxLeftSingularBlock hSR U)ᴴ * rxNullSingularBlock hSR U = 0 :=
  leftCols_conjTranspose_mul_null hSR hU

/-- Mutual orthogonality `Utildeᴴ * Ubar = 0` for unitary `U`. -/
theorem rxNullSingularBlock_conjTranspose_mul_left {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) :
    (rxNullSingularBlock hSR U)ᴴ * rxLeftSingularBlock hSR U = 0 := by
  simpa using congr_arg Matrix.conjTranspose (rxLeftSingularBlock_conjTranspose_mul_null hSR hU)

/-- Completeness `Ubar * Ubarᴴ + Utilde * Utildeᴴ = 1` for unitary `U`. -/
theorem rxLeftSingularBlock_mul_conjTranspose_add_null {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) :
    rxLeftSingularBlock hSR U * (rxLeftSingularBlock hSR U)ᴴ +
      rxNullSingularBlock hSR U * (rxNullSingularBlock hSR U)ᴴ = 1 :=
  leftCols_mul_conjTranspose_add_null hSR hU

/-- Symmetric partition identity `Ubar * Ubarᵀ + Utilde * Utildeᵀ = U * Uᵀ`. -/
theorem rxLeftSingularBlock_mul_transpose_add_null {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) :
    rxLeftSingularBlock hSR U * (rxLeftSingularBlock hSR U)ᵀ +
      rxNullSingularBlock hSR U * (rxNullSingularBlock hSR U)ᵀ = U * Uᵀ :=
  leftCols_mul_transpose_add_null hSR U

end SingularPartitions

/-! ### Closed-Form Symmetric Unitary Scattering Matrices (Sections V-A and V-B) -/

section OptimalScatteringMatrices

/-- Closed-form optimal transmitter scattering matrix
`Θ_F⋆ = [0, Vbarᵀ; Vbar, -(Vtilde Vtildeᵀ)]`. -/
@[expose] def optimalTxScattering {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) :
    Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ :=
  Matrix.fromBlocks 0 (txLeftSingularBlock hST V)ᵀ (txLeftSingularBlock hST V)
    (-(txNullSingularBlock hST V * (txNullSingularBlock hST V)ᵀ))

lemma optimalTxScattering_def {N_S N_T : ℕ} (hST : N_S ≤ N_T) (V : Matrix (Fin N_T) (Fin N_T) ℂ) :
    optimalTxScattering hST V =
      Matrix.fromBlocks 0 (txLeftSingularBlock hST V)ᵀ (txLeftSingularBlock hST V)
        (-(txNullSingularBlock hST V * (txNullSingularBlock hST V)ᵀ)) := rfl

/-- Closed-form optimal receiver scattering matrix
`Θ_G⋆ = [-(Utilde* Utildeᴴ), Ubar*; Ubarᴴ, 0]`. -/
@[expose] def optimalRxScattering {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) :
    Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ :=
  Matrix.fromBlocks (-(rxNullSingularBlock hSR U).map star * (rxNullSingularBlock hSR U)ᴴ)
    ((rxLeftSingularBlock hSR U).map star) (rxLeftSingularBlock hSR U)ᴴ 0

lemma optimalRxScattering_def {N_S N_R : ℕ} (hSR : N_S ≤ N_R) (U : Matrix (Fin N_R) (Fin N_R) ℂ) :
    optimalRxScattering hSR U =
      Matrix.fromBlocks (-(rxNullSingularBlock hSR U).map star * (rxNullSingularBlock hSR U)ᴴ)
        ((rxLeftSingularBlock hSR U).map star) (rxLeftSingularBlock hSR U)ᴴ 0 := rfl

/-- Block-matrix characterization of symmetric unitary scattering completion with zero upper-left
block (Eqs. (57)–(64)). -/
theorem isLosslessReciprocalScattering_fromBlocks_zero_left {N_S N_T : ℕ}
    (B : Matrix (Fin N_T) (Fin N_S) ℂ) (X₂ : Matrix (Fin N_T) (Fin N_T) ℂ) :
    isLosslessReciprocalScattering (Matrix.fromBlocks 0 Bᵀ B X₂) ↔
      Bᴴ * B = 1 ∧ Bᴴ * X₂ = 0 ∧ B.map star * Bᵀ + X₂ᴴ * X₂ = 1 ∧ X₂.IsSymm := by
  rw [isLosslessReciprocalScattering_iff, Matrix.IsSymm, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj, transpose_conjTranspose_eq_map_star]
  simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    Matrix.transpose_zero, Matrix.transpose_transpose, true_and, and_assoc]
  refine ⟨fun ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩, fun ⟨h1, h2, h4, h5⟩ ↦ ⟨h1, h2, ?_, h4, h5⟩⟩
  simpa using congr_arg Matrix.conjTranspose h2

/-- General symmetric unitary completion family (Section V-A, line 608; Eqs. (65)–(66)):
for any `A ∈ ℂ^{N_T × (N_T - N_S)}` with orthonormal columns (`Aᴴ * A = 1`) orthogonal to `Vbar`
(`Vbarᴴ * A = 0`), setting `X₂ = A * Aᵀ` produces a lossless and reciprocal transmitter
scattering matrix. -/
theorem isLosslessReciprocalScattering_generalTxCompletion {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    {A : Matrix (Fin N_T) (Fin (N_T - N_S)) ℂ}
    (hA : Aᴴ * A = 1) (hVA : (txLeftSingularBlock hST V)ᴴ * A = 0) :
    isLosslessReciprocalScattering
      (Matrix.fromBlocks 0 (txLeftSingularBlock hST V)ᵀ (txLeftSingularBlock hST V) (A * Aᵀ)) := by
  set Vbar := txLeftSingularBlock hST V
  rw [isLosslessReciprocalScattering_fromBlocks_zero_left]
  refine ⟨txLeftSingularBlock_conjTranspose_mul_self hST hV, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hVA, Matrix.zero_mul]
  · let e : Fin N_S ⊕ Fin (N_T - N_S) ≃ Fin N_T :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hST))
    let W : Matrix (Fin N_T) (Fin N_T) ℂ :=
      Matrix.of fun i j ↦ Sum.elim (Vbar i) (A i) (e.symm j)
    have hWHW : Wᴴ * W = 1 := by
      ext a b
      have hab : e (e.symm a) = a := e.apply_symm_apply a
      have hbb : e (e.symm b) = b := e.apply_symm_apply b
      rcases ha : e.symm a with s | k <;> rcases hb : e.symm b with s' | k'
      · have heq : (a = b) ↔ (s = s') := by
          rw [← hab, ← hbb, ha, hb, e.injective.eq_iff, Sum.inl.injEq]
        simpa [W, Vbar, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, ha, hb, heq] using
          congr_fun (congr_fun (txLeftSingularBlock_conjTranspose_mul_self hST hV) s) s'
      · have hne : a ≠ b := fun h ↦ by
          rw [← hab, ← hbb, ha, hb] at h; exact Sum.inl_ne_inr (e.injective h)
        simpa [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
          ha, hb, hne] using congr_fun (congr_fun hVA s) k'
      · have hAV : Aᴴ * Vbar = 0 := by simpa using congr_arg Matrix.conjTranspose hVA
        have hne : a ≠ b := fun h ↦ by
          rw [← hab, ← hbb, ha, hb] at h; exact Sum.inr_ne_inl (e.injective h)
        simpa [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
          ha, hb, hne] using congr_fun (congr_fun hAV k) s'
      · have heq : (a = b) ↔ (k = k') := by
          rw [← hab, ← hbb, ha, hb, e.injective.eq_iff, Sum.inr.injEq]
        simpa [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
          ha, hb, heq] using congr_fun (congr_fun hA k) k'
    have hWWH : W * Wᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hWHW)
    have hcomp : Vbar * Vbarᴴ + A * Aᴴ = 1 := by
      ext i j
      have hent := congr_fun (congr_fun hWWH i) j
      simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply] at hent
      have hsum := Equiv.sum_comp e.symm (fun x ↦ (Vbar i ⊕ᵥ A i) x * star ((Vbar j ⊕ᵥ A j) x))
      rw [hsum] at hent
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using hent
    rw [Matrix.conjTranspose_mul, transpose_conjTranspose_eq_map_star, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul]
    exact map_star_mul_transpose_add_eq_one hcomp
  · ext t t'; simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]

/-- The positive-sign completion `X₂ = Vtilde * Vtildeᵀ` also yields a lossless and reciprocal
transmitter scattering matrix (Footnote 2, line 607). -/
theorem isLosslessReciprocalScattering_posTxScattering {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) :
    isLosslessReciprocalScattering
      (Matrix.fromBlocks 0 (txLeftSingularBlock hST V)ᵀ (txLeftSingularBlock hST V)
        (txNullSingularBlock hST V * (txNullSingularBlock hST V)ᵀ)) :=
  isLosslessReciprocalScattering_generalTxCompletion hST hV
    (txNullSingularBlock_conjTranspose_mul_self hST hV)
    (txLeftSingularBlock_conjTranspose_mul_null hST hV)

/-- The closed-form transmitter scattering matrix `optimalTxScattering hST V` is lossless and
reciprocal whenever `V` is unitary (Eq. (67)). -/
theorem isLosslessReciprocalScattering_optimalTxScattering {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) :
    isLosslessReciprocalScattering (optimalTxScattering hST V) := by
  set Vtilde := txNullSingularBlock hST V
  have hA : (Complex.I • Vtilde)ᴴ * (Complex.I • Vtilde) = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : star Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [hI, one_smul]
    exact txNullSingularBlock_conjTranspose_mul_self hST hV
  have hVA : (txLeftSingularBlock hST V)ᴴ * (Complex.I • Vtilde) = 0 := by
    rw [Matrix.mul_smul, txLeftSingularBlock_conjTranspose_mul_null hST hV, smul_zero]
  have hprod : (Complex.I • Vtilde) * (Complex.I • Vtilde)ᵀ = -(Vtilde * Vtildeᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
      neg_one_smul]
  have hcomp := isLosslessReciprocalScattering_generalTxCompletion hST hV hA hVA
  rwa [hprod] at hcomp

/-- The closed-form receiver scattering matrix `optimalRxScattering hSR U` is lossless and
reciprocal whenever `U` is unitary (Eq. (68)). -/
theorem isLosslessReciprocalScattering_optimalRxScattering {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) :
    isLosslessReciprocalScattering (optimalRxScattering hSR U) := by
  set Ubar := rxLeftSingularBlock hSR U
  set Utilde := rxNullSingularBlock hSR U
  have hUU : Ubarᴴ * Ubar = 1 := rxLeftSingularBlock_conjTranspose_mul_self hSR hU
  have hUtUt : Utildeᴴ * Utilde = 1 := rxNullSingularBlock_conjTranspose_mul_self hSR hU
  have hUtU : Utildeᴴ * Ubar = 0 := rxNullSingularBlock_conjTranspose_mul_left hSR hU
  have hcomp : Ubar * Ubarᴴ + Utilde * Utildeᴴ = 1 :=
    rxLeftSingularBlock_mul_conjTranspose_add_null hSR hU
  have hconj : (-(Utilde.map star) * Utildeᴴ)ᴴ = -(Utilde * Utildeᵀ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, map_star_conjTranspose_eq_transpose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_neg]
  have hmid1 : Utildeᵀ * Utilde.map star = 1 := by
    ext k k'
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      star_sum, star_mul', star_star, apply_ite star, star_one, star_zero, mul_comm] using
      congr_arg star (congr_fun (congr_fun hUtUt k) k')
  have hmid0 : Utildeᵀ * Ubar.map star = 0 := by
    ext k s
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, star_sum,
      star_mul', star_star, mul_comm] using congr_arg star (congr_fun (congr_fun hUtU k) s)
  have h11 : (-(Utilde.map star) * Utildeᴴ)ᴴ * (-(Utilde.map star) * Utildeᴴ) +
      Ubar * Ubarᴴ = 1 := by
    rw [hconj, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      ← Matrix.mul_assoc Utildeᵀ, hmid1, Matrix.one_mul, add_comm]
    exact hcomp
  have h12 : (-(Utilde.map star) * Utildeᴴ)ᴴ * Ubar.map star = 0 := by
    rw [hconj, Matrix.neg_mul, Matrix.mul_assoc, hmid0, Matrix.mul_zero, neg_zero]
  have h21 : Ubarᵀ * (-(Utilde.map star) * Utildeᴴ) = 0 := by
    rw [← map_star_conjTranspose_eq_transpose]
    simpa using congr_arg Matrix.conjTranspose h12
  have h22 : Ubarᵀ * Ubar.map star = 1 := by
    ext s s'
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      star_sum, star_mul', star_star, apply_ite star, star_one, star_zero, mul_comm] using
      congr_arg star (congr_fun (congr_fun hUU s) s')
  rw [isLosslessReciprocalScattering_iff, optimalRxScattering_def, Matrix.IsSymm,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj, Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj,
    Matrix.conjTranspose_conjTranspose, map_star_conjTranspose_eq_transpose]
  simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    Matrix.transpose_zero]
  refine ⟨⟨h11, h12, h21, h22⟩, ?_, ?_, ?_, trivial⟩
  · ext r r'; simp [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  · ext r s; simp [Matrix.conjTranspose_apply]
  · ext s r; simp [Matrix.conjTranspose_apply]

/-- Joint scattering-domain feasibility of
`(optimalTxScattering hST V, optimalRxScattering hSR U, p)`. -/
theorem isFeasibleScatteringDesign_optimalScattering {N_R N_T N_S : ℕ}
    (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} {V : Matrix (Fin N_T) (Fin N_T) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    {p : Fin N_S → ℝ} (hp : IsPowerAllocation p) :
    IsFeasibleScatteringDesign (optimalTxScattering hST V) (optimalRxScattering hSR U) p :=
  ⟨isLosslessReciprocalScattering_optimalTxScattering hST hV,
    isLosslessReciprocalScattering_optimalRxScattering hSR hU, hp⟩

/-- The optimal transmitter scattering matrix induces the precoder `F⋆ = (1 / 2) • Vbar`. -/
theorem txPrecoderOfScattering_optimalTxScattering {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) :
    txPrecoderOfScattering (optimalTxScattering hST V) =
      ((1 / 2 : ℂ)) • txLeftSingularBlock hST V := by
  change ((1 / 2 : ℂ)) • (optimalTxScattering hST V).toBlocks₂₁ = _
  rw [optimalTxScattering_def, Matrix.toBlocks_fromBlocks₂₁]

/-- The optimal receiver scattering matrix induces the combiner `G⋆ = (1 / 2) • Ubarᴴ`. -/
theorem rxCombinerOfScattering_optimalRxScattering {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    (U : Matrix (Fin N_R) (Fin N_R) ℂ) :
    rxCombinerOfScattering (optimalRxScattering hSR U) =
      ((1 / 2 : ℂ)) • (rxLeftSingularBlock hSR U)ᴴ := by
  change ((1 / 2 : ℂ)) • (optimalRxScattering hSR U).toBlocks₂₁ = _
  rw [optimalRxScattering_def, Matrix.toBlocks_fromBlocks₂₁]

end OptimalScatteringMatrices

/-! ### Channel Diagonalization and Achievable Sum Rate (Section V-B) -/

section ChannelDiagonalization

/-- Left multiplication of unitary `U` by `Ubarᴴ` selects the first `N_S` rows of `I_{N_R}`. -/
theorem rxLeftSingularBlock_conjTranspose_mul_full {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) :
    (rxLeftSingularBlock hSR U)ᴴ * U =
      Matrix.of fun s r ↦ if (⟨s.1, lt_of_lt_of_le s.2 hSR⟩ : Fin N_R) = r then 1 else 0 := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  ext s r
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply] using
    congr_fun (congr_fun hUU ⟨s.1, lt_of_lt_of_le s.2 hSR⟩) r

/-- Right multiplication of unitary `Vᴴ` by `Vbar` selects the first `N_S` columns of `I_{N_T}`. -/
theorem conjTranspose_mul_txLeftSingularBlock {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ) :
    Vᴴ * txLeftSingularBlock hST V =
      Matrix.of fun t s ↦ if t = ⟨s.1, lt_of_lt_of_le s.2 hST⟩ then 1 else 0 := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  ext t s
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply] using
    congr_fun (congr_fun hVV t) ⟨s.1, lt_of_lt_of_le s.2 hST⟩

/-- Exact channel diagonalization `G⋆ * H * F⋆ = (1 / 4) diag(σ_0, …, σ_{N_S - 1})` for a channel
`H = U * Σ * Vᴴ` with unitary `U, V` (Section V-B, line 640). -/
theorem optimal_channel_diagonalization {N_R N_T N_S : ℕ}
    (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T)
    {H : Matrix (Fin N_R) (Fin N_T) ℂ}
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} {V : Matrix (Fin N_T) (Fin N_T) ℂ}
    {σ : Fin (min N_R N_T) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hSVD : H = U * rectDiagSigma σ * Vᴴ) :
    rxCombinerOfScattering (optimalRxScattering hSR U) * H *
        txPrecoderOfScattering (optimalTxScattering hST V) =
      Matrix.diagonal fun s : Fin N_S ↦
        ((1 / 4 : ℂ) *
          (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩ : ℂ)) := by
  rw [rxCombinerOfScattering_optimalRxScattering, txPrecoderOfScattering_optimalTxScattering, hSVD]
  have hscalar : (((1 / 2 : ℂ)) • (rxLeftSingularBlock hSR U)ᴴ) * (U * rectDiagSigma σ * Vᴴ) *
      (((1 / 2 : ℂ)) • txLeftSingularBlock hST V) =
      ((1 / 4 : ℂ)) •
        (((rxLeftSingularBlock hSR U)ᴴ * U) * rectDiagSigma σ *
          (Vᴴ * txLeftSingularBlock hST V)) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num [Matrix.mul_assoc]
  rw [hscalar, rxLeftSingularBlock_conjTranspose_mul_full hSR hU,
    conjTranspose_mul_txLeftSingularBlock hST hV]
  ext s s'
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, rectDiagSigma_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨s'.1, lt_of_lt_of_le s'.2 hST⟩]
  · rw [Finset.sum_eq_single ⟨s.1, lt_of_lt_of_le s.2 hSR⟩]
    · by_cases hss : s = s'
      · subst hss; simp
      · have hne : s.1 ≠ s'.1 := fun h ↦ hss (Fin.ext h)
        simp [hss, hne]
    · intro r _ hr; simp [Ne.symm hr]
    · intro hs; exact absurd (Finset.mem_univ _) hs
  · intro t _ ht; simp [ht]
  · intro hs'; exact absurd (Finset.mem_univ _) hs'

/-- Each combiner row `g_s⋆` of `rxCombinerOfScattering (optimalRxScattering hSR U)` has squared
Euclidean norm `1 / 4` (Section V-B, line 645). -/
theorem optimal_rxCombiner_row_normSq {N_S N_R : ℕ} (hSR : N_S ≤ N_R)
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) (s : Fin N_S) :
    ∑ r : Fin N_R,
      Complex.normSq (rxCombinerOfScattering (optimalRxScattering hSR U) s r) = 1 / 4 := by
  have hUU : (rxLeftSingularBlock hSR U)ᴴ * rxLeftSingularBlock hSR U = 1 :=
    rxLeftSingularBlock_conjTranspose_mul_self hSR hU
  have hent := congr_arg Complex.re (congr_fun (congr_fun hUU s) s)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
    Complex.one_re, Complex.re_sum] at hent
  have hnorm : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z ↦ by simp [Complex.normSq_apply]
  simp_rw [hnorm] at hent
  have hrow : ∀ r : Fin N_R,
      Complex.normSq (rxCombinerOfScattering (optimalRxScattering hSR U) s r) =
        (1 / 4 : ℝ) * Complex.normSq (rxLeftSingularBlock hSR U r s) := by
    intro r; rw [rxCombinerOfScattering_optimalRxScattering]
    simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, Complex.normSq_mul,
      Complex.star_def, Complex.normSq_conj]
    have hquarter : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by norm_num [Complex.normSq_apply]
    rw [hquarter]
  simp_rw [hrow, ← Finset.mul_sum, hent, mul_one]

/-- Under the closed-form optimal scattering matrices `optimalTxScattering hST V` and
`optimalRxScattering hSR U`, the achievable sum rate simplifies to the parallel eigenchannel rate
`∑ s, log₂(1 + P_T p_s σ_s² / (4 σ²))` (Eq. (69)). -/
theorem achievableRate_optimalScattering {N_R N_T N_S : ℕ}
    (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T)
    {H : Matrix (Fin N_R) (Fin N_T) ℂ}
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} {V : Matrix (Fin N_T) (Fin N_T) ℂ}
    {σ : Fin (min N_R N_T) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hSVD : H = U * rectDiagSigma σ * Vᴴ)
    {p : Fin N_S → ℝ} {P_T σsq : ℝ}
    (hPT : 0 ≤ P_T) (hσsq : 0 < σsq) (hp : ∀ s : Fin N_S, 0 ≤ p s) :
    achievableRate H
        (txPrecoderOfScattering (optimalTxScattering hST V))
        (rxCombinerOfScattering (optimalRxScattering hSR U)) p P_T σsq =
      ∑ s : Fin N_S, Real.logb 2 (1 +
        P_T * p s *
          (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2 /
          (4 * σsq)) := by
  have hdiag := optimal_channel_diagonalization hSR hST hU hV hSVD
  set Fopt := txPrecoderOfScattering (optimalTxScattering hST V)
  set Gopt := rxCombinerOfScattering (optimalRxScattering hSR U)
  change ∑ s : Fin N_S, Real.logb 2 (1 +
    (P_T * p s * Complex.normSq ((Gopt * H * Fopt) s s)) /
      (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((Gopt * H * Fopt) s t)) +
        (∑ r : Fin N_R, Complex.normSq (Gopt s r)) * σsq)) = _
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set σs : ℝ := σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩
  have hss : Complex.normSq ((Gopt * H * Fopt) s s) = (1 / 16 : ℝ) * σs ^ 2 := by
    rw [hdiag]; simp only [Matrix.diagonal_apply_eq, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    have h16 : Complex.normSq (1 / 4 : ℂ) = 1 / 16 := by norm_num [Complex.normSq_apply]
    rw [h16]
  have hintf : ∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((Gopt * H * Fopt) s t) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hne : s ≠ t := (Finset.ne_of_mem_erase ht).symm
    rw [hdiag]; simp [hne]
  have hrow : ∑ r : Fin N_R, Complex.normSq (Gopt s r) = 1 / 4 :=
    optimal_rxCombiner_row_normSq hSR hU s
  have hsnr_eq :
      (P_T * p s * Complex.normSq ((Gopt * H * Fopt) s s)) /
        (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((Gopt * H * Fopt) s t)) +
          (∑ r : Fin N_R, Complex.normSq (Gopt s r)) * σsq) =
      P_T * p s * σs ^ 2 / (4 * σsq) := by
    rw [hss, hintf, hrow]; have hσne : σsq ≠ 0 := hσsq.ne'; field_simp [hσne]; ring
  have hpos_rhs : 0 < 1 + P_T * p s * σs ^ 2 / (4 * σsq) := by
    have hps := hp s; have hterm : 0 ≤ P_T * p s * σs ^ 2 / (4 * σsq) := by positivity
    linarith
  have hpos_lhs : 0 < 1 + (P_T * p s * Complex.normSq ((Gopt * H * Fopt) s s)) /
      (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((Gopt * H * Fopt) s t)) +
        (∑ r : Fin N_R, Complex.normSq (Gopt s r)) * σsq) := by
    rw [hsnr_eq]; exact hpos_rhs
  rw [Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) hpos_lhs,
    Real.rpow_logb (by norm_num) (by norm_num) hpos_rhs, hsnr_eq]

end ChannelDiagonalization

end Papers.arxiv_2506_05983
