module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2503_07965.Basic
public import TauCeti.Algebra.Lie.Symplectic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Matrix.Polar.Symplectic
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Lie.Exponential.Matrix.Symplectic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Unitary

/-!
# Quadratic Hamiltonians, Symplectic Flows, and Affine Symplectomorphisms

This module formalizes Section 4.4 (`\subsection{Quadratic Hamiltonian and Linear Maps}\label{Ham}`)
of Updike, Bohlsen, Qin, and Fisch (`arXiv:2503.07965v1`, *On Minimizing Phase Space Energies*).
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_07965.phaseSpaceGrad` and
  `Papers.arxiv_2503_07965.hamiltonianVecField`: Euclidean phase-space gradient `∇ℋ` and
  canonical Hamiltonian vector field `z ↦ J ∇ℋ(z)` on `PhaseSpace n`.
* `Papers.arxiv_2503_07965.quadraticHamiltonian` and
  `Papers.arxiv_2503_07965.quadraticHamiltonianFlow`: homogeneous quadratic Hamiltonian
  `ℋ(z) = (1 / 2) zᵀ ℍ z`, linear Hamiltonian vector field `z ↦ J ℍ z` for symmetric `ℍ`, Lie
  algebra characterization `J ℍ ∈ sp(2n, ℝ) ↔ ℍ.IsSymm`, and matrix-exponential flow
  `ϕ_t(z₀) = exp(t J ℍ) z₀` in `Sp(2n, ℝ)` with global ODE existence and uniqueness.
* `Papers.arxiv_2503_07965.exists_mem_symplecticGroup_not_mem_range_exp`: for `n ≥ 1`, single
  autonomous quadratic Hamiltonian exponentials `exp(J ℍ)` do not exhaust `Sp(2n, ℝ)`.
* `Papers.arxiv_2503_07965.timeDependentQuadraticFlow_mem_symplecticGroup`,
  `Papers.arxiv_2503_07965.exists_mul_exp_symplecticJ_mul_eq`, and
  `Papers.arxiv_2503_07965.mem_symplecticGroup_iff_exists_timeDependentQuadraticFlow`:
  symplectic invariance of time-dependent quadratic Hamiltonian fundamental matrices, Wüstner's
  two-exponential factorization `S = exp(J ℍ₁) exp(J ℍ₂)` in `Sp(2n, ℝ)` via symplectic polar
  decomposition, and exact characterization of `Sp(2n, ℝ)` as time-`1` fundamental matrices of
  smooth time-dependent quadratic Hamiltonians.
* `Papers.arxiv_2503_07965.linearHamiltonian`, `Papers.arxiv_2503_07965.linearHamiltonianFlow`,
  and `Papers.arxiv_2503_07965.IsAffineSymplectomorphism`: linear Hamiltonians `ℋ(z) = -J b · z`
  generating constant-velocity translation flows `ϕ_t(z₀) = z₀ + t b`, together with generation of
  all affine symplectomorphisms `z ↦ A z + b` (`A ∈ Sp(2n, ℝ)`) by composing linear and quadratic
  Hamiltonian flows and by smooth inhomogeneous quadratic polynomial Hamiltonians.

## Source correspondence

* Section 4.4 (`2nd_draft.tex`, lines 340–342): `phaseSpaceGrad`, `dotProduct_phaseSpaceGrad`, and
  `hamiltonianVecField`.
* Section 4.4 (`2nd_draft.tex`, lines 343–347, Eq. `\ref{Ham flow}`): `quadraticHamiltonian`,
  `phaseSpaceGrad_quadraticHamiltonian`, `hamiltonianVecField_quadraticHamiltonian`,
  `symplecticJ_mul_mem_sp_iff_isSymm`, `quadraticHamiltonianFlow`,
  `hasDerivAt_quadraticHamiltonianFlow`, `eq_quadraticHamiltonianFlow_of_hasDerivAt`, and
  `exp_smul_symplecticJ_mul_mem_symplecticGroup`.
* Section 4.4 (`2nd_draft.tex`, line 347): `exists_mem_symplecticGroup_not_mem_range_exp`.
* Section 4.4 (`2nd_draft.tex`, lines 347–348): `timeDependentQuadraticFlow_mem_symplecticGroup`,
  `exists_mul_exp_symplecticJ_mul_eq`, and
  `mem_symplecticGroup_iff_exists_timeDependentQuadraticFlow`.
* Section 4.4 (`2nd_draft.tex`, lines 349–353): `linearHamiltonian`,
  `hamiltonianVecField_linearHamiltonian`, `linearHamiltonianFlow`, `IsAffineSymplectomorphism`,
  `isAffineSymplectomorphism_iff_exists_flow_comp`, and
  `isAffineSymplectomorphism_iff_exists_inhomogeneousQuadraticFlow`.

## Formalization Notes

None.
-/

public section

open Matrix NormedSpace
open scoped BigOperators ContDiff Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_07965

/-! ### 1. Euclidean Gradient and Hamilton's Equations on Phase Space -/

/-- Euclidean gradient `∇ℋ(z)` of a phase-space Hamiltonian `ℋ : PhaseSpace n → ℝ`, defined
coordinatewise via the Fréchet derivative along standard basis vectors. -/
noncomputable def phaseSpaceGrad {n : ℕ} (ℋ : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    PhaseSpace n :=
  fun i ↦ fderiv ℝ ℋ z (Pi.single i 1)

lemma phaseSpaceGrad_def {n : ℕ} (ℋ : PhaseSpace n → ℝ) :
    phaseSpaceGrad ℋ = fun z i ↦ fderiv ℝ ℋ z (Pi.single i 1) := by rfl

@[simp]
lemma phaseSpaceGrad_apply {n : ℕ} (ℋ : PhaseSpace n → ℝ) (z : PhaseSpace n)
    (i : Fin n ⊕ Fin n) :
    phaseSpaceGrad ℋ z i = fderiv ℝ ℋ z (Pi.single i 1) := by rfl

/-- The Euclidean dot product with `phaseSpaceGrad ℋ z` represents `fderiv ℝ ℋ z`. -/
theorem dotProduct_phaseSpaceGrad {n : ℕ} (ℋ : PhaseSpace n → ℝ) (z v : PhaseSpace n) :
    dotProduct (phaseSpaceGrad ℋ z) v = fderiv ℝ ℋ z v := by
  have hv : v = ∑ i : Fin n ⊕ Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [phaseSpaceGrad_apply, dotProduct, ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]

/-- Uniqueness characterization of `phaseSpaceGrad` from a Fréchet derivative represented by inner
product with `g`. -/
theorem phaseSpaceGrad_eq_of_hasFDerivAt {n : ℕ} {ℋ : PhaseSpace n → ℝ} {z g : PhaseSpace n}
    {L : PhaseSpace n →L[ℝ] ℝ} (hℋ : HasFDerivAt ℋ L z) (hg : ∀ v, dotProduct g v = L v) :
    phaseSpaceGrad ℋ z = g := by
  ext i
  rw [phaseSpaceGrad_apply, hℋ.fderiv, ← hg (Pi.single i 1), dotProduct_single, mul_one]

/-- Linearity of `phaseSpaceGrad` under addition of differentiable Hamiltonians. -/
theorem phaseSpaceGrad_add {n : ℕ} {ℋ₁ ℋ₂ : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (h₁ : DifferentiableAt ℝ ℋ₁ z) (h₂ : DifferentiableAt ℝ ℋ₂ z) :
    phaseSpaceGrad (fun w ↦ ℋ₁ w + ℋ₂ w) z = phaseSpaceGrad ℋ₁ z + phaseSpaceGrad ℋ₂ z := by
  ext i
  rw [phaseSpaceGrad_apply, (h₁.hasFDerivAt.fun_add h₂.hasFDerivAt).fderiv]
  rfl

/-- Canonical Hamiltonian vector field `J ∇ℋ(z)` on `PhaseSpace n`. -/
noncomputable def hamiltonianVecField {n : ℕ} (ℋ : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    PhaseSpace n :=
  Matrix.symplecticJ n *ᵥ phaseSpaceGrad ℋ z

lemma hamiltonianVecField_def {n : ℕ} (ℋ : PhaseSpace n → ℝ) :
    hamiltonianVecField ℋ = fun z ↦ Matrix.symplecticJ n *ᵥ phaseSpaceGrad ℋ z := by rfl

@[simp]
lemma hamiltonianVecField_apply {n : ℕ} (ℋ : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    hamiltonianVecField ℋ z = Matrix.symplecticJ n *ᵥ phaseSpaceGrad ℋ z := by rfl

/-- Additivity of `hamiltonianVecField` for differentiable Hamiltonians. -/
theorem hamiltonianVecField_add {n : ℕ} {ℋ₁ ℋ₂ : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (h₁ : DifferentiableAt ℝ ℋ₁ z) (h₂ : DifferentiableAt ℝ ℋ₂ z) :
    hamiltonianVecField (fun w ↦ ℋ₁ w + ℋ₂ w) z =
      hamiltonianVecField ℋ₁ z + hamiltonianVecField ℋ₂ z := by
  rw [hamiltonianVecField_apply, phaseSpaceGrad_add h₁ h₂, mulVec_add]
  rfl

/-! ### 2. Autonomous Quadratic Hamiltonians and Symplectic Exponential Flows -/

/-- Homogeneous quadratic Hamiltonian `ℋ(z) = (1 / 2) zᵀ ℍ z` on `PhaseSpace n`. -/
noncomputable def quadraticHamiltonian {n : ℕ} (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (z : PhaseSpace n) : ℝ :=
  (1 / 2 : ℝ) * dotProduct z (ℍ *ᵥ z)

lemma quadraticHamiltonian_def {n : ℕ} (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    quadraticHamiltonian ℍ = fun z ↦ (1 / 2 : ℝ) * dotProduct z (ℍ *ᵥ z) := by rfl

@[simp]
lemma quadraticHamiltonian_apply {n : ℕ} (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (z : PhaseSpace n) :
    quadraticHamiltonian ℍ z = (1 / 2 : ℝ) * dotProduct z (ℍ *ᵥ z) := by rfl

private lemma hasFDerivAt_quadraticHamiltonian {n : ℕ}
    (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (z : PhaseSpace n) :
    let proj (k : Fin n ⊕ Fin n) : PhaseSpace n →L[ℝ] ℝ := ContinuousLinearMap.proj k
    HasFDerivAt (quadraticHamiltonian ℍ)
      ((1 / 2 : ℝ) • ∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n,
        ℍ i j • (z j • proj i + z i • proj j)) z := by
  intro proj
  have heq : quadraticHamiltonian ℍ = fun w : PhaseSpace n ↦
      (1 / 2 : ℝ) * ∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, ℍ i j * (w i * w j) := by
    ext w
    simp only [quadraticHamiltonian_apply, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  refine HasFDerivAt.const_mul ?_ (1 / 2 : ℝ)
  refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hmul := (((proj i).hasFDerivAt (x := z)).mul
    ((proj j).hasFDerivAt (x := z))).const_mul (ℍ i j)
  have hfn : (fun w : PhaseSpace n ↦ ℍ i j * (w i * w j)) =
      fun w ↦ ℍ i j * (⇑(proj i) * ⇑(proj j)) w := rfl
  have hfd : z j • proj i + z i • proj j = (proj i) z • proj j + (proj j) z • proj i :=
    add_comm _ _
  rw [hfn, hfd]
  exact hmul

/-- Every homogeneous quadratic Hamiltonian is differentiable on `PhaseSpace n`. -/
theorem differentiableAt_quadraticHamiltonian {n : ℕ}
    (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (z : PhaseSpace n) :
    DifferentiableAt ℝ (quadraticHamiltonian ℍ) z :=
  (hasFDerivAt_quadraticHamiltonian ℍ z).differentiableAt

/-- For symmetric `ℍ`, the Euclidean gradient of `(1 / 2) zᵀ ℍ z` is `ℍ z`. -/
@[simp]
theorem phaseSpaceGrad_quadraticHamiltonian {n : ℕ}
    {ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hℍ : ℍ.IsSymm) (z : PhaseSpace n) :
    phaseSpaceGrad (quadraticHamiltonian ℍ) z = ℍ *ᵥ z := by
  refine phaseSpaceGrad_eq_of_hasFDerivAt (hasFDerivAt_quadraticHamiltonian ℍ z) fun v ↦ ?_
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h1 : (∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, ℍ i j * (z j * v i + z i * v j)) =
      (∑ i, ∑ j, ℍ i j * z j * v i) + ∑ i, ∑ j, ℍ i j * z i * v j := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc]
  have h2 : (∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, ℍ i j * z i * v j) =
      ∑ j, ∑ i, ℍ j i * z i * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : ℍ i j = ℍ j i := by simpa [transpose_apply] using congr_fun (congr_fun hℍ.eq j) i
    rw [hij]
  have h3 : (∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, ℍ i j * z j * v i) =
      dotProduct (ℍ *ᵥ z) v := by
    simp only [dotProduct, mulVec, Finset.sum_mul]
  rw [h1, h2, h3]
  linarith

/-- For symmetric `ℍ`, the Hamiltonian vector field of `(1 / 2) zᵀ ℍ z` is `z ↦ (J ℍ) z`. -/
theorem hamiltonianVecField_quadraticHamiltonian {n : ℕ}
    {ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hℍ : ℍ.IsSymm) (z : PhaseSpace n) :
    hamiltonianVecField (quadraticHamiltonian ℍ) z = (Matrix.symplecticJ n * ℍ) *ᵥ z := by
  rw [hamiltonianVecField_apply, phaseSpaceGrad_quadraticHamiltonian hℍ, mulVec_mulVec]

/-- `J ℍ` belongs to `sp(2n, ℝ)` if and only if `ℍ` is symmetric. -/
theorem symplecticJ_mul_mem_sp_iff_isSymm {n : ℕ}
    (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix.symplecticJ n * ℍ ∈ LieAlgebra.Symplectic.sp (Fin n) ℝ ↔ ℍ.IsSymm := by
  have hJ : Matrix.J (Fin n) ℝ = -Matrix.symplecticJ n := by
    rw [Matrix.symplecticJ_eq_neg_J, neg_neg]
  rw [LieAlgebra.Symplectic.mem_sp, hJ, transpose_mul, Matrix.symplecticJ_transpose, Matrix.IsSymm]
  have hL : ℍᵀ * -Matrix.symplecticJ n * -Matrix.symplecticJ n = -ℍᵀ := by
    rw [mul_assoc, neg_mul_neg, Matrix.symplecticJ_mul_symplecticJ, mul_neg, mul_one]
  have hR : -(-Matrix.symplecticJ n * (Matrix.symplecticJ n * ℍ)) = -ℍ := by
    rw [← mul_assoc, neg_mul, Matrix.symplecticJ_mul_symplecticJ, neg_neg, one_mul]
  rw [hL, hR, neg_inj]

/-- Every element `X ∈ sp(2n, ℝ)` has the form `J ℍ` for a symmetric matrix `ℍ`. -/
theorem mem_sp_iff_exists_isSymm {n : ℕ}
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    X ∈ LieAlgebra.Symplectic.sp (Fin n) ℝ ↔
      ∃ ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        ℍ.IsSymm ∧ Matrix.symplecticJ n * ℍ = X := by
  constructor
  · intro hX
    have hmul : Matrix.symplecticJ n * -(Matrix.symplecticJ n * X) = X := by
      rw [mul_neg, ← mul_assoc, Matrix.symplecticJ_mul_symplecticJ, neg_one_mul, neg_neg]
    exact ⟨-(Matrix.symplecticJ n * X),
      (symplecticJ_mul_mem_sp_iff_isSymm _).mp (hmul.symm ▸ hX), hmul⟩
  · rintro ⟨ℍ, hℍ, rfl⟩
    exact (symplecticJ_mul_mem_sp_iff_isSymm ℍ).mpr hℍ

/-- Flow map `ϕ_t(z₀) = exp(t J ℍ) z₀` of an autonomous homogeneous quadratic Hamiltonian. -/
noncomputable def quadraticHamiltonianFlow {n : ℕ}
    (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ) (z₀ : PhaseSpace n) :
    PhaseSpace n :=
  NormedSpace.exp (t • (Matrix.symplecticJ n * ℍ)) *ᵥ z₀

lemma quadraticHamiltonianFlow_def {n : ℕ} (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    quadraticHamiltonianFlow ℍ =
      fun t z₀ ↦ NormedSpace.exp (t • (Matrix.symplecticJ n * ℍ)) *ᵥ z₀ := by rfl

@[simp]
lemma quadraticHamiltonianFlow_apply {n : ℕ} (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (t : ℝ) (z₀ : PhaseSpace n) :
    quadraticHamiltonianFlow ℍ t z₀ =
      NormedSpace.exp (t • (Matrix.symplecticJ n * ℍ)) *ᵥ z₀ := by rfl

/-- At `t = 0`, the quadratic Hamiltonian flow is the identity map. -/
theorem quadraticHamiltonianFlow_zero {n : ℕ} (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (z₀ : PhaseSpace n) :
    quadraticHamiltonianFlow ℍ 0 z₀ = z₀ := by
  simp [quadraticHamiltonianFlow_apply]

/-- For symmetric `ℍ`, the flow matrix `exp(t J ℍ)` lies in `Sp(2n, ℝ)` for all `t : ℝ`. -/
theorem exp_smul_symplecticJ_mul_mem_symplecticGroup {n : ℕ}
    {ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hℍ : ℍ.IsSymm) (t : ℝ) :
    NormedSpace.exp (t • (Matrix.symplecticJ n * ℍ)) ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  (Matrix.forall_exp_smul_mem_symplecticGroup_iff_mem_sp _).mpr
    ((symplecticJ_mul_mem_sp_iff_isSymm ℍ).mpr hℍ) t

/-- For symmetric `ℍ`, the matrix exponential `exp(J ℍ)` lies in `Sp(2n, ℝ)`. -/
theorem exp_symplecticJ_mul_mem_symplecticGroup {n : ℕ}
    {ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hℍ : ℍ.IsSymm) :
    NormedSpace.exp (Matrix.symplecticJ n * ℍ) ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  simpa using exp_smul_symplecticJ_mul_mem_symplecticGroup hℍ 1

private def matrixEntryCLM {n : ℕ} (i j : Fin n ⊕ Fin n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →L[ℝ] ℝ where
  toLinearMap := Matrix.entryLinearMap ℝ ℝ i j
  cont := continuous_id.matrix_elem i j

private lemma hasDerivAt_matrix_entry {n : ℕ}
    {M : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (i j : Fin n ⊕ Fin n) :
    HasDerivAt (fun s ↦ M s i j) (M' i j) t :=
  (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t hM

private lemma hasDerivAt_of_matrix_entry {n : ℕ}
    {M : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) :
    HasDerivAt M M' t := by
  have heq : M = fun s ↦ ∑ i, ∑ j, M s i j • Matrix.single i j (1 : ℝ) := by
    ext s p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single p _ (by simp), Finset.sum_eq_single q _ (by simp)]
    · simp
    · intro j _ hj; simp [hj]
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  have heq' : M' = ∑ i, ∑ j, M' i j • Matrix.single i j (1 : ℝ) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single p _ (by simp), Finset.sum_eq_single q _ (by simp)]
    · simp
    · intro j _ hj; simp [hj]
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  rw [heq, heq']
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _

private lemma hasDerivAt_matrix_mulVec {n : ℕ}
    {M : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {v : ℝ → PhaseSpace n}
    {v' : PhaseSpace n} {t : ℝ} (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  rw [hasDerivAt_pi]
  intro i
  have hsum : HasDerivAt (fun s ↦ ∑ j, M s i j * v s j)
      (∑ j, (M' i j * v t j + M t i j * v' j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_matrix_entry hM i j).mul (hasDerivAt_pi.mp hv j)
  exact hsum.congr_deriv (by simp [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib])

private lemma hasDerivAt_exp_smul_mulVec {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (z₀ : PhaseSpace n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ z₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ z₀)) t := by
  refine (hasDerivAt_matrix_mulVec (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
    (hasDerivAt_const t z₀)).congr_deriv ?_
  rw [mulVec_zero, add_zero, mulVec_mulVec]

private lemma eq_exp_smul_mulVec_of_hasDerivAt {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) {γ : ℝ → PhaseSpace n} {z₀ : PhaseSpace n}
    (hγ₀ : γ 0 = z₀) (hγ : ∀ t, HasDerivAt γ (A *ᵥ γ t) t) (t : ℝ) :
    γ t = NormedSpace.exp (t • A) *ᵥ z₀ := by
  let g : ℝ → PhaseSpace n := fun s ↦ NormedSpace.exp (s • (-A)) *ᵥ γ s
  have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦
    (hasDerivAt_matrix_mulVec (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s) (hγ s)).congr_deriv
      (by rw [mul_neg, neg_mulVec, mulVec_mulVec, neg_add_cancel])
  have hg_eq : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hcancel : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
    rw [smul_neg, ← Matrix.exp_add_of_commute _ _ ((Commute.refl (t • A)).neg_right),
      add_neg_cancel, NormedSpace.exp_zero]
  calc
    γ t = (NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A))) *ᵥ γ t := by
      rw [hcancel, one_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ g t := by rw [← mulVec_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ z₀ := by simpa [g, hγ₀] using congrArg (exp (t • A) *ᵥ ·) hg_eq

/-- For symmetric `ℍ`, the curve `t ↦ quadraticHamiltonianFlow ℍ t z₀` solves Hamilton's equations
`ż = J ∇ℋ(z) = J ℍ z`. -/
theorem hasDerivAt_quadraticHamiltonianFlow {n : ℕ}
    {ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hℍ : ℍ.IsSymm) (z₀ : PhaseSpace n)
    (t : ℝ) :
    HasDerivAt (fun s ↦ quadraticHamiltonianFlow ℍ s z₀)
      (hamiltonianVecField (quadraticHamiltonian ℍ) (quadraticHamiltonianFlow ℍ t z₀)) t := by
  rw [hamiltonianVecField_quadraticHamiltonian hℍ]
  exact hasDerivAt_exp_smul_mulVec (Matrix.symplecticJ n * ℍ) z₀ t

/-- Global ODE uniqueness for autonomous quadratic Hamiltonians: any differentiable phase-space
curve `γ` satisfying `γ 0 = z₀` and Hamilton's equations `γ' = J ∇ℋ(γ)` coincides with
`quadraticHamiltonianFlow ℍ · z₀`. -/
theorem eq_quadraticHamiltonianFlow_of_hasDerivAt {n : ℕ}
    {ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hℍ : ℍ.IsSymm) {γ : ℝ → PhaseSpace n}
    {z₀ : PhaseSpace n} (hγ₀ : γ 0 = z₀)
    (hγ : ∀ t, HasDerivAt γ (hamiltonianVecField (quadraticHamiltonian ℍ) (γ t)) t) (t : ℝ) :
    γ t = quadraticHamiltonianFlow ℍ t z₀ := by
  refine eq_exp_smul_mulVec_of_hasDerivAt (Matrix.symplecticJ n * ℍ) hγ₀ (fun s ↦ ?_) t
  have hs := hγ s
  rwa [hamiltonianVecField_quadraticHamiltonian hℍ] at hs

/-! ### 3. Single Symplectic Exponentials Do Not Exhaust `Sp(2n, ℝ)` -/

private noncomputable def hyperbolicWitnessDiag (n : ℕ) [NeZero n] : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i ↦ if i = 0 then (-2 : ℝ) else 1)
    (fun i ↦ if i = 0 then (-1 / 2 : ℝ) else 1)

private lemma hyperbolicWitness_mem_symplecticGroup (n : ℕ) [NeZero n] :
    Matrix.diagonal (hyperbolicWitnessDiag n) ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul, Matrix.diagonal_transpose]
  let d₁ : Fin n → ℝ := fun i ↦ if i = 0 then (-2 : ℝ) else 1
  let d₂ : Fin n → ℝ := fun i ↦ if i = 0 then (-1 / 2 : ℝ) else 1
  have hdiag : Matrix.diagonal (hyperbolicWitnessDiag n) =
      Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) := by
    ext (i | i) (j | j) <;> simp [hyperbolicWitnessDiag, d₁, d₂, Matrix.diagonal_apply]
  have hd12 : Matrix.diagonal d₁ * Matrix.diagonal d₂ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin n) (α := ℝ) with i
    dsimp [d₁, d₂]; split_ifs <;> norm_num
  have hd21 : Matrix.diagonal d₂ * Matrix.diagonal d₁ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin n) (α := ℝ) with i
    dsimp [d₁, d₂]; split_ifs <;> norm_num
  rw [hdiag, Matrix.symplecticJ_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_mul,
    neg_zero, hd12, hd21]

private lemma not_exists_exp_eq_hyperbolicWitness (n : ℕ) [NeZero n]
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    NormedSpace.exp A ≠ Matrix.diagonal (hyperbolicWitnessDiag n) := by
  intro hA
  let S := Matrix.diagonal (hyperbolicWitnessDiag n)
  let k₀ : Fin n ⊕ Fin n := Sum.inl 0
  let v₀ : PhaseSpace n := Pi.single k₀ 1
  have hcomm : S * A = A * S := by
    simpa only [one_smul, hA] using
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) A 1).unique (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A 1)
  have hSv₀ : S *ᵥ v₀ = (-2 : ℝ) • v₀ := by
    ext k
    simp only [S, v₀, k₀, Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hk
    · subst hk; simp [hyperbolicWitnessDiag]
    · simp
  have hSAv₀ : S *ᵥ (A *ᵥ v₀) = (-2 : ℝ) • (A *ᵥ v₀) := by
    rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hSv₀, mulVec_smul]
  let μ : ℝ := (A *ᵥ v₀) k₀
  have hAv₀ : A *ᵥ v₀ = μ • v₀ := by
    ext k
    by_cases hk : k = k₀
    · subst hk; simp [v₀, μ]
    · have hentry := congr_fun hSAv₀ k
      simp only [S, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hentry
      have hne : hyperbolicWitnessDiag n k + 2 ≠ 0 := by
        rcases k with i | i
        · have hi : i ≠ 0 := fun h ↦ hk (congrArg Sum.inl h)
          simp [hyperbolicWitnessDiag, hi]
          norm_num
        · dsimp [hyperbolicWitnessDiag]; split_ifs <;> norm_num
      have hzero : (A *ᵥ v₀) k = 0 :=
        (mul_eq_zero.mp (by linarith : (hyperbolicWitnessDiag n k + 2) * (A *ᵥ v₀) k = 0))
          |>.resolve_left hne
      simp [v₀, hk, hzero]
  have hexp_v₀ : Real.exp μ • v₀ = S *ᵥ v₀ := by
    have hode := eq_exp_smul_mulVec_of_hasDerivAt A (γ := fun t : ℝ ↦ Real.exp (t * μ) • v₀)
      (z₀ := v₀) (by simp)
      (fun t ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (s * μ)) (Real.exp (t * μ) * μ) t := by
          simpa using ((hasDerivAt_id t).mul_const μ).exp
        refine (hd.smul_const v₀).congr_deriv ?_
        rw [mul_comm, mul_smul, smul_comm, ← hAv₀, ← mulVec_smul]) 1
    simpa [one_mul, one_smul, hA] using hode
  have hk₀_eq := congr_fun (hexp_v₀.trans hSv₀) k₀
  simp only [v₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hk₀_eq
  linarith [Real.exp_pos μ]

/-- For `n ≥ 1`, matrices of the single-exponential form `exp(J ℍ)` (with `ℍ` symmetric) do not
exhaust the symplectic group `Sp(2n, ℝ)`. -/
theorem exists_mem_symplecticGroup_not_mem_range_exp {n : ℕ} [NeZero n] :
    ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ,
      ¬ ∃ ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        ℍ.IsSymm ∧ NormedSpace.exp (Matrix.symplecticJ n * ℍ) = S := by
  refine ⟨Matrix.diagonal (hyperbolicWitnessDiag n), hyperbolicWitness_mem_symplecticGroup n, ?_⟩
  rintro ⟨ℍ, -, hℍ⟩
  exact not_exists_exp_eq_hyperbolicWitness n (Matrix.symplecticJ n * ℍ) hℍ

/-- Equivalently, for any `t : ℝ` and `n ≥ 1`, time-`t` autonomous quadratic flow matrices
`exp(t J ℍ)` do not exhaust `Sp(2n, ℝ)`. -/
theorem exists_mem_symplecticGroup_not_mem_range_exp_smul {n : ℕ} [NeZero n] (t : ℝ) :
    ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ,
      ¬ ∃ ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        ℍ.IsSymm ∧ NormedSpace.exp (t • (Matrix.symplecticJ n * ℍ)) = S := by
  refine ⟨Matrix.diagonal (hyperbolicWitnessDiag n), hyperbolicWitness_mem_symplecticGroup n, ?_⟩
  rintro ⟨ℍ, -, hℍ⟩
  exact not_exists_exp_eq_hyperbolicWitness n (t • (Matrix.symplecticJ n * ℍ)) hℍ

/-! ### 4. Time-Dependent Quadratic Flows and Wüstner's Two-Exponential Factorization -/

private lemma hasDerivAt_matrix_transpose {n : ℕ}
    {M : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s)ᵀ) M'ᵀ t :=
  hasDerivAt_of_matrix_entry fun i j ↦ hasDerivAt_matrix_entry hM j i

private lemma hasDerivAt_matrix_mul {n : ℕ}
    {A B : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {A' B' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  refine hasDerivAt_of_matrix_entry fun i j ↦ ?_
  have hsum : HasDerivAt (fun s ↦ ∑ k, A s i k * B s k j)
      (∑ k, (A' i k * B t k j + A t i k * B' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrix_entry hA i k).mul (hasDerivAt_matrix_entry hB k j)
  exact hsum.congr_deriv (by simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib])

/-- Any fundamental matrix curve `Φ` solving `Φ(0) = 1` and `Φ'(t) = J ℍ(t) Φ(t)` for a
time-dependent symmetric matrix `ℍ(t)` stays in `Sp(2n, ℝ)` for all `t : ℝ`. -/
theorem timeDependentQuadraticFlow_mem_symplecticGroup {n : ℕ}
    {ℍ Φ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hℍ : ∀ t, (ℍ t).IsSymm)
    (hΦ₀ : Φ 0 = 1)
    (hΦ : ∀ t, HasDerivAt Φ (Matrix.symplecticJ n * ℍ t * Φ t) t) (t : ℝ) :
    Φ t ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul]
  let F : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fun s ↦ (Φ s)ᵀ * Matrix.symplecticJ n * Φ s
  have hF_deriv : ∀ s, HasDerivAt F 0 s := by
    intro s
    have h1 := hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose (hΦ s))
      (hasDerivAt_const s (Matrix.symplecticJ n))
    refine (hasDerivAt_matrix_mul h1 (hΦ s)).congr_deriv ?_
    simp only [mul_zero, add_zero, transpose_mul, (hℍ s).eq, Matrix.symplecticJ_transpose,
      mul_assoc]
    rw [← mul_assoc (-Matrix.symplecticJ n), neg_mul, Matrix.symplecticJ_mul_symplecticJ,
      neg_neg, one_mul, ← mul_assoc (Matrix.symplecticJ n), Matrix.symplecticJ_mul_symplecticJ,
      neg_one_mul, mul_neg, add_neg_cancel]
  have hF_eq : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
      (fun s ↦ (hF_deriv s).deriv) t 0
  simpa [F, hΦ₀] using hF_eq

/-- Applying a fundamental matrix curve `Φ` of `Φ'(t) = J ℍ(t) Φ(t)` to an initial state `z₀`
solves the non-autonomous quadratic Hamiltonian equations `ż(t) = J ∇ℋ_t(z(t))`. -/
theorem hasDerivAt_timeDependentQuadraticFlow_mulVec {n : ℕ}
    {ℍ Φ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hℍ : ∀ t, (ℍ t).IsSymm)
    (hΦ : ∀ t, HasDerivAt Φ (Matrix.symplecticJ n * ℍ t * Φ t) t) (z₀ : PhaseSpace n) (t : ℝ) :
    HasDerivAt (fun s ↦ Φ s *ᵥ z₀)
      (hamiltonianVecField (quadraticHamiltonian (ℍ t)) (Φ t *ᵥ z₀)) t := by
  refine (hasDerivAt_matrix_mulVec (hΦ t) (hasDerivAt_const t z₀)).congr_deriv ?_
  rw [mulVec_zero, add_zero, hamiltonianVecField_quadraticHamiltonian (hℍ t), mulVec_mulVec,
    mul_assoc]

open scoped MatrixOrder in
private lemma exp_smul_cfc_log_eq_rpow {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hP : P.PosDef) (t : ℝ) :
    NormedSpace.exp (t • CFC.log P) = P ^ t := by
  have hstrict : IsStrictlyPositive P := isStrictlyPositive_iff_posDef.2 hP
  have hsa : IsSelfAdjoint P := hP.isHermitian.isSelfAdjoint
  have hlog_sa : IsSelfAdjoint (t • CFC.log P) := (IsSelfAdjoint.all t).smul IsSelfAdjoint.log
  have hpos : ∀ x ∈ spectrum ℝ P, 0 < x := fun x hx ↦ hstrict.spectrum_pos hx
  have hcont_log : ContinuousOn Real.log (spectrum ℝ P) :=
    ContinuousOn.log continuousOn_id fun x hx ↦ (hpos x hx).ne'
  have hcont_tlog : ContinuousOn (fun x : ℝ ↦ t * Real.log x) (spectrum ℝ P) :=
    continuousOn_const.mul hcont_log
  rw [← CFC.real_exp_eq_normedSpace_exp hlog_sa, CFC.log,
    ← cfc_const_mul t Real.log P hcont_log,
    ← cfc_comp' Real.exp (fun x : ℝ ↦ t * Real.log x) P Real.continuous_exp.continuousOn hcont_tlog
      hsa,
    CFC.rpow_eq_cfc_real hP.posSemidef.nonneg]
  refine cfc_congr fun x hx ↦ ?_
  rw [mul_comm, ← Real.rpow_def_of_pos (hpos x hx) t]

/-- **Wüstner's Two-Exponential Theorem for `Sp(2n, ℝ)`**: every symplectic matrix `S ∈ Sp(2n, ℝ)`
factors as `exp(J ℍ₁) * exp(J ℍ₂)` for symmetric `2n × 2n` real matrices `ℍ₁` and `ℍ₂`. -/
theorem exists_mul_exp_symplecticJ_mul_eq {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    ∃ ℍ₁ ℍ₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      ℍ₁.IsSymm ∧ ℍ₂.IsSymm ∧
        NormedSpace.exp (Matrix.symplecticJ n * ℍ₁) *
          NormedSpace.exp (Matrix.symplecticJ n * ℍ₂) = S := by
  open scoped MatrixOrder in
  obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det S).2 (SymplecticGroup.symplectic_det hS)
  let P := CFC.sqrt ((u : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
    star (u : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))
  let K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Units.polarUnitary u
  have hPK : P * K = (u : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
    Units.sqrt_mul_star_mul_polarUnitary u
  have hP_pos : P.PosDef := Matrix.GeneralLinearGroup.posDef_sqrt_mul_star u
  have hP_sp : P ∈ Matrix.symplecticGroup (Fin n) ℝ := SymplecticGroup.sqrt_mul_star_mem hS
  let L₁ := CFC.log P
  have hL₁_exp : NormedSpace.exp L₁ = P :=
    CFC.exp_log P (isStrictlyPositive_iff_posDef.2 hP_pos)
  have hL₁_sp : L₁ ∈ LieAlgebra.Symplectic.sp (Fin n) ℝ := by
    rw [← Matrix.forall_exp_smul_mem_symplecticGroup_iff_mem_sp]
    intro t
    rw [exp_smul_cfc_log_eq_rpow hP_pos t]
    exact SymplecticGroup.rpow_mem hP_pos.posSemidef hP_sp t
  obtain ⟨ℍ₁, hℍ₁, hJℍ₁⟩ := (mem_sp_iff_exists_isSymm L₁).mp hL₁_sp
  have hK_mem : K ∈ (Matrix.symplecticGroup (Fin n) ℝ ⊓
      Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ :
        Submonoid (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :=
    ⟨SymplecticGroup.polarUnitary_mem hS, (Units.polarUnitary u).2⟩
  rw [Matrix.symplecticGroup_inf_orthogonalGroup] at hK_mem
  obtain ⟨U, hU_mem, hU_realify⟩ := Submonoid.mem_map.mp hK_mem
  obtain ⟨G, hG⟩ := Matrix.UnitaryGroup.exists_expUnitary_eq ⟨U, hU_mem⟩
  let L₂ := (Complex.I • (G : Matrix (Fin n) (Fin n) ℂ)).realify
  have hcont_realify : Continuous (Matrix.realifyAlgHom (Fin n) ℂ) :=
    (Matrix.realifyAlgHom (Fin n) ℂ).toLinearMap.continuous_of_finiteDimensional
  have hL₂_exp : NormedSpace.exp L₂ = K := by
    dsimp [L₂]
    rw [← Matrix.realifyAlgHom_apply,
      ← NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (Matrix.realifyAlgHom (Fin n) ℂ)
        hcont_realify _ (by simp [NormedSpace.expSeries_radius_eq_top])]
    have hexpG : NormedSpace.exp (Complex.I • (G : Matrix (Fin n) (Fin n) ℂ)) = U := by
      simpa only [selfAdjoint.expUnitary_coe] using congrArg Subtype.val hG
    rw [hexpG, hU_realify]
  have hL₂_sp : L₂ ∈ LieAlgebra.Symplectic.sp (Fin n) ℝ := by
    rw [LieAlgebra.Symplectic.mem_sp]
    have hskew : L₂ᵀ = -L₂ := by
      dsimp [L₂]
      rw [← Matrix.realify_conjTranspose, conjTranspose_smul, Complex.star_def,
        Complex.conj_I, ← Matrix.star_eq_conjTranspose, G.2.star_eq, neg_smul,
        Matrix.realify_neg]
    rw [hskew, neg_mul, (Matrix.commute_J_realify (Complex.I • (G : Matrix (Fin n) (Fin n) ℂ))).eq]
  obtain ⟨ℍ₂, hℍ₂, hJℍ₂⟩ := (mem_sp_iff_exists_isSymm L₂).mp hL₂_sp
  refine ⟨ℍ₁, ℍ₂, hℍ₁, hℍ₂, ?_⟩
  rw [hJℍ₁, hJℍ₂, hL₁_exp, hL₂_exp, hPK]

private lemma deriv_smoothTransition_two_mul_eq_zero_of_gt {t : ℝ} (ht : 1 / 2 < t) :
    deriv (fun s : ℝ ↦ Real.smoothTransition (2 * s)) t = 0 := by
  have hev : (fun s : ℝ ↦ Real.smoothTransition (2 * s)) =ᶠ[nhds t] fun _ ↦ 1 := by
    have hopen : IsOpen {s : ℝ | 1 < 2 * s} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id)
    exact Filter.eventually_of_mem (hopen.mem_nhds (show (1 : ℝ) < 2 * t by linarith)) fun s hs ↦
      Real.smoothTransition.one_of_one_le (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

/-- Every symplectic matrix `S ∈ Sp(2n, ℝ)` is the time-`1` fundamental matrix of a smooth
(`C^∞`) time-dependent symmetric quadratic Hamiltonian `ℍ(t)`. -/
theorem exists_smooth_timeDependentQuadraticFlow_eq {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    ∃ (ℍ Φ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      ContDiff ℝ ∞ ℍ ∧ (∀ t, (ℍ t).IsSymm) ∧ Φ 0 = 1 ∧
        (∀ t, HasDerivAt Φ (Matrix.symplecticJ n * ℍ t * Φ t) t) ∧ Φ 1 = S := by
  obtain ⟨ℍ₁, ℍ₂, hℍ₁, hℍ₂, hS_eq⟩ := exists_mul_exp_symplecticJ_mul_eq hS
  let α : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t)
  let β : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t - 1)
  have hα_smooth : ContDiff ℝ ∞ α :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hβ_smooth : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hα'_smooth : ContDiff ℝ ∞ (deriv α) := (contDiff_infty_iff_deriv.mp hα_smooth).2
  have hβ'_smooth : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.mp hβ_smooth).2
  let ℍ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fun t ↦ deriv β t • ℍ₁ + deriv α t • ℍ₂
  let Φ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fun t ↦ NormedSpace.exp (β t • (Matrix.symplecticJ n * ℍ₁)) *
      NormedSpace.exp (α t • (Matrix.symplecticJ n * ℍ₂))
  refine ⟨ℍ, Φ, (hβ'_smooth.smul contDiff_const).add (hα'_smooth.smul contDiff_const),
    fun t ↦ (hℍ₁.smul (deriv β t)).add (hℍ₂.smul (deriv α t)), ?_, ?_, ?_⟩
  · simp [Φ, α, β, Real.smoothTransition.zero_of_nonpos]
  · intro t
    have hα_d : HasDerivAt α (deriv α t) t :=
      (hα_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hβ_d : HasDerivAt β (deriv β t) t :=
      (hβ_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd1 :=
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Matrix.symplecticJ n * ℍ₁) (β t)).scomp t hβ_d
    have hd2 :=
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Matrix.symplecticJ n * ℍ₂) (α t)).scomp t hα_d
    refine (hasDerivAt_matrix_mul hd1 hd2).congr_deriv ?_
    dsimp [Φ, ℍ]
    rcases le_or_gt t (1 / 2 : ℝ) with ht | ht
    · have hβt : β t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [hβt, mul_add, add_mul, mul_assoc]
    · have hαt : deriv α t = 0 := deriv_smoothTransition_two_mul_eq_zero_of_gt ht
      simp [hαt, mul_assoc]
  · have hα1 : α 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hβ1 : β 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simpa [Φ, hα1, hβ1] using hS_eq

/-- Time-`1` fundamental matrices of smooth time-dependent symmetric quadratic Hamiltonians are
precisely the symplectic matrices `Sp(2n, ℝ)`. -/
theorem mem_symplecticGroup_iff_exists_timeDependentQuadraticFlow {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    S ∈ Matrix.symplecticGroup (Fin n) ℝ ↔
      ∃ (ℍ Φ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        ContDiff ℝ ∞ ℍ ∧ (∀ t, (ℍ t).IsSymm) ∧ Φ 0 = 1 ∧
          (∀ t, HasDerivAt Φ (Matrix.symplecticJ n * ℍ t * Φ t) t) ∧ Φ 1 = S := by
  constructor
  · exact exists_smooth_timeDependentQuadraticFlow_eq
  · rintro ⟨ℍ, Φ, -, hℍ, hΦ₀, hΦ, rfl⟩
    exact timeDependentQuadraticFlow_mem_symplecticGroup hℍ hΦ₀ hΦ 1

/-! ### 5. Linear Hamiltonians and Affine Symplectomorphisms -/

/-- Homogeneous linear Hamiltonian `ℋ(z) = (-J b) · z` generating constant phase-space velocity
`b`. -/
def linearHamiltonian {n : ℕ} (b : PhaseSpace n) (z : PhaseSpace n) : ℝ :=
  dotProduct (-(Matrix.symplecticJ n *ᵥ b)) z

lemma linearHamiltonian_def {n : ℕ} (b : PhaseSpace n) :
    linearHamiltonian b = fun z ↦ dotProduct (-(Matrix.symplecticJ n *ᵥ b)) z := by rfl

@[simp]
lemma linearHamiltonian_apply {n : ℕ} (b z : PhaseSpace n) :
    linearHamiltonian b z = dotProduct (-(Matrix.symplecticJ n *ᵥ b)) z := by rfl

private lemma hasFDerivAt_linearHamiltonian {n : ℕ} (b z : PhaseSpace n) :
    let proj (k : Fin n ⊕ Fin n) : PhaseSpace n →L[ℝ] ℝ := ContinuousLinearMap.proj k
    HasFDerivAt (linearHamiltonian b)
      (∑ i : Fin n ⊕ Fin n, (-(Matrix.symplecticJ n *ᵥ b)) i • proj i) z := by
  intro proj
  have heq : linearHamiltonian b = fun w : PhaseSpace n ↦
      ∑ i : Fin n ⊕ Fin n, (-(Matrix.symplecticJ n *ᵥ b)) i * w i := by
    ext w; simp [linearHamiltonian_apply, dotProduct]
  rw [heq]
  exact HasFDerivAt.fun_sum fun i _ ↦
    ((proj i).hasFDerivAt (x := z)).const_mul ((-(Matrix.symplecticJ n *ᵥ b)) i)

/-- Every linear Hamiltonian is differentiable on `PhaseSpace n`. -/
theorem differentiableAt_linearHamiltonian {n : ℕ} (b z : PhaseSpace n) :
    DifferentiableAt ℝ (linearHamiltonian b) z :=
  (hasFDerivAt_linearHamiltonian b z).differentiableAt

/-- The Euclidean gradient of `linearHamiltonian b` is `-J b`. -/
@[simp]
theorem phaseSpaceGrad_linearHamiltonian {n : ℕ} (b z : PhaseSpace n) :
    phaseSpaceGrad (linearHamiltonian b) z = -(Matrix.symplecticJ n *ᵥ b) := by
  refine phaseSpaceGrad_eq_of_hasFDerivAt (hasFDerivAt_linearHamiltonian b z) fun v ↦ ?_
  simp [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, dotProduct]

/-- For `ℋ(z) = -J b · z`, Hamilton's equations read `ż = J ∇ℋ(z) = b`. -/
theorem hamiltonianVecField_linearHamiltonian {n : ℕ} (b z : PhaseSpace n) :
    hamiltonianVecField (linearHamiltonian b) z = b := by
  rw [hamiltonianVecField_apply, phaseSpaceGrad_linearHamiltonian, mulVec_neg, mulVec_mulVec,
    Matrix.symplecticJ_mul_symplecticJ, neg_mulVec, one_mulVec, neg_neg]

/-- Translation flow `ϕ_t(z₀) = z₀ + t b` of `linearHamiltonian b`. -/
def linearHamiltonianFlow {n : ℕ} (b : PhaseSpace n) (t : ℝ) (z₀ : PhaseSpace n) :
    PhaseSpace n :=
  z₀ + t • b

lemma linearHamiltonianFlow_def {n : ℕ} (b : PhaseSpace n) :
    linearHamiltonianFlow b = fun t z₀ ↦ z₀ + t • b := by rfl

@[simp]
lemma linearHamiltonianFlow_apply {n : ℕ} (b : PhaseSpace n) (t : ℝ) (z₀ : PhaseSpace n) :
    linearHamiltonianFlow b t z₀ = z₀ + t • b := by rfl

/-- At `t = 0`, the linear Hamiltonian flow is the identity map. -/
theorem linearHamiltonianFlow_zero {n : ℕ} (b z₀ : PhaseSpace n) :
    linearHamiltonianFlow b 0 z₀ = z₀ := by
  simp [linearHamiltonianFlow_apply]

/-- `linearHamiltonianFlow b · z₀` solves Hamilton's equations `ż = b` for `linearHamiltonian b`. -/
theorem hasDerivAt_linearHamiltonianFlow {n : ℕ} (b z₀ : PhaseSpace n) (t : ℝ) :
    HasDerivAt (fun s ↦ linearHamiltonianFlow b s z₀)
      (hamiltonianVecField (linearHamiltonian b) (linearHamiltonianFlow b t z₀)) t := by
  rw [hamiltonianVecField_linearHamiltonian]
  simpa using (hasDerivAt_const t z₀).fun_add ((hasDerivAt_id t).smul_const b)

/-- Global ODE uniqueness for `linearHamiltonian b`: any curve `γ` with `γ 0 = z₀` and
`γ' = J ∇ℋ(γ) = b` equals `linearHamiltonianFlow b · z₀`. -/
theorem eq_linearHamiltonianFlow_of_hasDerivAt {n : ℕ} {b z₀ : PhaseSpace n}
    {γ : ℝ → PhaseSpace n} (hγ₀ : γ 0 = z₀)
    (hγ : ∀ t, HasDerivAt γ (hamiltonianVecField (linearHamiltonian b) (γ t)) t) (t : ℝ) :
    γ t = linearHamiltonianFlow b t z₀ := by
  let g : ℝ → PhaseSpace n := fun s ↦ γ s - s • b
  have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hs := hγ s
    rw [hamiltonianVecField_linearHamiltonian] at hs
    exact (hs.fun_sub ((hasDerivAt_id s).smul_const b)).congr_deriv (by simp)
  have hg_eq : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hsub : γ t - t • b = z₀ := by simpa [g, hγ₀] using hg_eq
  rw [linearHamiltonianFlow_apply, ← hsub, sub_add_cancel]

/-- An affine symplectomorphism of `PhaseSpace n` is a map `z ↦ A z + b` with `A ∈ Sp(2n, ℝ)` and
`b ∈ ℝ^{2n}`. -/
def IsAffineSymplectomorphism {n : ℕ} (φ : PhaseSpace n → PhaseSpace n) : Prop :=
  ∃ A ∈ Matrix.symplecticGroup (Fin n) ℝ, ∃ b : PhaseSpace n, ∀ z, φ z = A *ᵥ z + b

lemma isAffineSymplectomorphism_def {n : ℕ} (φ : PhaseSpace n → PhaseSpace n) :
    IsAffineSymplectomorphism φ =
      (∃ A ∈ Matrix.symplecticGroup (Fin n) ℝ, ∃ b : PhaseSpace n, ∀ z, φ z = A *ᵥ z + b) := by
  rfl

@[simp]
theorem isAffineSymplectomorphism_iff {n : ℕ} (φ : PhaseSpace n → PhaseSpace n) :
    IsAffineSymplectomorphism φ ↔
      ∃ A ∈ Matrix.symplecticGroup (Fin n) ℝ, ∃ b : PhaseSpace n, ∀ z, φ z = A *ᵥ z + b :=
  Iff.rfl

/-- Affine symplectomorphisms are closed under composition. -/
theorem IsAffineSymplectomorphism.comp {n : ℕ} {φ₁ φ₂ : PhaseSpace n → PhaseSpace n}
    (h₁ : IsAffineSymplectomorphism φ₁) (h₂ : IsAffineSymplectomorphism φ₂) :
    IsAffineSymplectomorphism (φ₁ ∘ φ₂) := by
  obtain ⟨A₁, hA₁, b₁, hφ₁⟩ := h₁
  obtain ⟨A₂, hA₂, b₂, hφ₂⟩ := h₂
  refine ⟨A₁ * A₂, (Matrix.symplecticGroup (Fin n) ℝ).mul_mem hA₁ hA₂, A₁ *ᵥ b₂ + b₁, fun z ↦ ?_⟩
  simp [Function.comp_apply, hφ₁, hφ₂, mulVec_add, mulVec_mulVec, add_assoc]

/-- Composing a linear translation flow with two autonomous quadratic Hamiltonian flows generates
precisely the affine symplectomorphisms on `PhaseSpace n`. -/
theorem isAffineSymplectomorphism_iff_exists_flow_comp {n : ℕ}
    (φ : PhaseSpace n → PhaseSpace n) :
    IsAffineSymplectomorphism φ ↔
      ∃ (ℍ₁ ℍ₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n),
        ℍ₁.IsSymm ∧ ℍ₂.IsSymm ∧
          φ = linearHamiltonianFlow b 1 ∘ quadraticHamiltonianFlow ℍ₁ 1 ∘
            quadraticHamiltonianFlow ℍ₂ 1 := by
  constructor
  · rintro ⟨A, hA, b, hφ⟩
    obtain ⟨ℍ₁, ℍ₂, hℍ₁, hℍ₂, hA_eq⟩ := exists_mul_exp_symplecticJ_mul_eq hA
    refine ⟨ℍ₁, ℍ₂, b, hℍ₁, hℍ₂, ?_⟩
    ext z i
    simp only [Function.comp_apply, linearHamiltonianFlow_apply, quadraticHamiltonianFlow_apply,
      one_smul, hφ, mulVec_mulVec, hA_eq]
  · rintro ⟨ℍ₁, ℍ₂, b, hℍ₁, hℍ₂, rfl⟩
    refine ⟨NormedSpace.exp (Matrix.symplecticJ n * ℍ₁) *
        NormedSpace.exp (Matrix.symplecticJ n * ℍ₂),
      (Matrix.symplecticGroup (Fin n) ℝ).mul_mem
        (exp_symplecticJ_mul_mem_symplecticGroup hℍ₁)
        (exp_symplecticJ_mul_mem_symplecticGroup hℍ₂),
      b, fun z ↦ ?_⟩
    simp [Function.comp_apply, linearHamiltonianFlow_apply, quadraticHamiltonianFlow_apply,
      mulVec_mulVec]

/-- Inhomogeneous quadratic polynomial Hamiltonian
`ℋ(z) = (1 / 2) zᵀ ℍ z - J b · z = quadraticHamiltonian ℍ z + linearHamiltonian b z`. -/
noncomputable def inhomogeneousQuadraticHamiltonian {n : ℕ}
    (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b z : PhaseSpace n) : ℝ :=
  quadraticHamiltonian ℍ z + linearHamiltonian b z

lemma inhomogeneousQuadraticHamiltonian_def {n : ℕ}
    (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n) :
    inhomogeneousQuadraticHamiltonian ℍ b =
      fun z ↦ quadraticHamiltonian ℍ z + linearHamiltonian b z := by rfl

@[simp]
lemma inhomogeneousQuadraticHamiltonian_apply {n : ℕ}
    (ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b z : PhaseSpace n) :
    inhomogeneousQuadraticHamiltonian ℍ b z =
      quadraticHamiltonian ℍ z + linearHamiltonian b z := by rfl

/-- For symmetric `ℍ`, the Hamiltonian vector field of `(1 / 2) zᵀ ℍ z - J b · z` is the affine
field `z ↦ (J ℍ) z + b`. -/
theorem hamiltonianVecField_inhomogeneousQuadraticHamiltonian {n : ℕ}
    {ℍ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hℍ : ℍ.IsSymm) (b z : PhaseSpace n) :
    hamiltonianVecField (inhomogeneousQuadraticHamiltonian ℍ b) z =
      (Matrix.symplecticJ n * ℍ) *ᵥ z + b := by
  rw [inhomogeneousQuadraticHamiltonian_def,
    hamiltonianVecField_add (differentiableAt_quadraticHamiltonian ℍ z)
      (differentiableAt_linearHamiltonian b z),
    hamiltonianVecField_quadraticHamiltonian hℍ, hamiltonianVecField_linearHamiltonian]

private lemma eq_zero_of_hasDerivAt_symplecticFlow {n : ℕ}
    {ℍ Φ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hℍ : ∀ t, (ℍ t).IsSymm)
    (hΦ₀ : Φ 0 = 1) (hΦ : ∀ t, HasDerivAt Φ (Matrix.symplecticJ n * ℍ t * Φ t) t)
    {w : ℝ → PhaseSpace n} (hw₀ : w 0 = 0)
    (hw : ∀ t, HasDerivAt w ((Matrix.symplecticJ n * ℍ t) *ᵥ w t) t) (t : ℝ) :
    w t = 0 := by
  have hSp : ∀ s, Φ s ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    timeDependentQuadraticFlow_mem_symplecticGroup hℍ hΦ₀ hΦ
  let Φinv : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fun s ↦ -Matrix.symplecticJ n * (Φ s)ᵀ * Matrix.symplecticJ n
  have hΦinv_mul : ∀ s, Φinv s * Φ s = 1 := fun s ↦ by
    have hmem := (Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul).mp (hSp s)
    calc
      (-Matrix.symplecticJ n * (Φ s)ᵀ * Matrix.symplecticJ n) * Φ s
          = -Matrix.symplecticJ n * ((Φ s)ᵀ * Matrix.symplecticJ n * Φ s) := by simp [mul_assoc]
      _ = 1 := by rw [hmem, neg_mul, Matrix.symplecticJ_mul_symplecticJ, neg_neg]
  have hΦinv_d : ∀ s, HasDerivAt Φinv (-Φinv s * (Matrix.symplecticJ n * ℍ s)) s := fun s ↦ by
    have h1 := hasDerivAt_matrix_mul (hasDerivAt_const s (-Matrix.symplecticJ n))
      (hasDerivAt_matrix_transpose (hΦ s))
    refine (hasDerivAt_matrix_mul h1 (hasDerivAt_const s (Matrix.symplecticJ n))).congr_deriv ?_
    simp only [zero_mul, zero_add, mul_zero, add_zero, transpose_mul, (hℍ s).eq,
      Matrix.symplecticJ_transpose, Φinv, mul_neg, neg_mul, mul_assoc]
    rw [Matrix.symplecticJ_mul_symplecticJ, mul_neg, mul_one, neg_neg]
    conv_lhs => rw [← mul_one (Φ s)ᵀ, ← neg_neg (1 : Matrix _ _ ℝ),
      ← Matrix.symplecticJ_mul_symplecticJ n]
    simp only [mul_neg, neg_mul, mul_assoc]
  let u : ℝ → PhaseSpace n := fun s ↦ Φinv s *ᵥ w s
  have hu_d : ∀ s, HasDerivAt u 0 s := fun s ↦
    (hasDerivAt_matrix_mulVec (hΦinv_d s) (hw s)).congr_deriv
      (by rw [neg_mul, neg_mulVec, mulVec_mulVec, neg_add_cancel])
  have hu_eq : u t = u 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hu_d s).differentiableAt)
      (fun s ↦ (hu_d s).deriv) t 0
  calc
    w t = (Φ t * Φinv t) *ᵥ w t := by rw [mul_eq_one_comm.mpr (hΦinv_mul t), one_mulVec]
    _ = Φ t *ᵥ u t := by rw [← mulVec_mulVec]
    _ = 0 := by simp [hu_eq, u, hw₀]

/-- Affine symplectomorphisms are precisely the time-`1` flow maps of smooth time-dependent
inhomogeneous quadratic polynomial Hamiltonians `ℋ_t(z) = (1 / 2) zᵀ ℍ(t) z - J c(t) · z`. -/
theorem isAffineSymplectomorphism_iff_exists_inhomogeneousQuadraticFlow {n : ℕ}
    (φ : PhaseSpace n → PhaseSpace n) :
    IsAffineSymplectomorphism φ ↔
      ∃ (ℍ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (c : ℝ → PhaseSpace n)
        (ψ : ℝ → PhaseSpace n → PhaseSpace n),
        ContDiff ℝ ∞ ℍ ∧ ContDiff ℝ ∞ c ∧ (∀ t, (ℍ t).IsSymm) ∧ (∀ z₀, ψ 0 z₀ = z₀) ∧
          (∀ t z₀, HasDerivAt (fun s ↦ ψ s z₀)
            (hamiltonianVecField (inhomogeneousQuadraticHamiltonian (ℍ t) (c t)) (ψ t z₀)) t) ∧
          ψ 1 = φ := by
  constructor
  · rintro ⟨S, hS, b, hφ⟩
    obtain ⟨ℍ₀, Φ₀, hℍ₀_smooth, hℍ₀_symm, hΦ₀_zero, hΦ₀_deriv, hΦ₀_one⟩ :=
      exists_smooth_timeDependentQuadraticFlow_eq hS
    let τ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t)
    let δ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t - 1)
    have hτ_smooth : ContDiff ℝ ∞ τ :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hδ_smooth : ContDiff ℝ ∞ δ :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have hτ'_smooth : ContDiff ℝ ∞ (deriv τ) := (contDiff_infty_iff_deriv.mp hτ_smooth).2
    have hδ'_smooth : ContDiff ℝ ∞ (deriv δ) := (contDiff_infty_iff_deriv.mp hδ_smooth).2
    let ℍ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun t ↦ deriv τ t • ℍ₀ (τ t)
    let c : ℝ → PhaseSpace n := fun t ↦ deriv δ t • b
    let ψ : ℝ → PhaseSpace n → PhaseSpace n := fun t z₀ ↦ Φ₀ (τ t) *ᵥ z₀ + δ t • b
    refine ⟨ℍ, c, ψ, hτ'_smooth.smul (hℍ₀_smooth.comp hτ_smooth),
      hδ'_smooth.smul contDiff_const, fun t ↦ (hℍ₀_symm (τ t)).smul (deriv τ t), ?_, ?_, ?_⟩
    · intro z₀; simp [ψ, τ, δ, Real.smoothTransition.zero_of_nonpos, hΦ₀_zero]
    · intro t z₀
      have hτ_d : HasDerivAt τ (deriv τ t) t :=
        (hτ_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      have hδ_d : HasDerivAt δ (deriv δ t) t :=
        (hδ_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      have hΦτ := (hΦ₀_deriv (τ t)).scomp t hτ_d
      refine ((hasDerivAt_matrix_mulVec hΦτ (hasDerivAt_const t z₀)).fun_add
        (hδ_d.smul_const b)).congr_deriv ?_
      rw [mulVec_zero, add_zero,
        hamiltonianVecField_inhomogeneousQuadraticHamiltonian ((hℍ₀_symm (τ t)).smul (deriv τ t))]
      dsimp [ψ, ℍ, c]
      rcases le_or_gt t (1 / 2 : ℝ) with ht | ht
      · have hδt : δ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [hδt, mul_assoc]
      · have hτt : deriv τ t = 0 := deriv_smoothTransition_two_mul_eq_zero_of_gt ht
        simp [hτt]
    · ext z₀ i
      have hτ1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      have hδ1 : δ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      simp [ψ, hτ1, hδ1, hΦ₀_one, hφ]
  · rintro ⟨ℍ, c, ψ, -, -, hℍ, hψ₀, hψ_deriv, rfl⟩
    let Φ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fun t ↦ Matrix.of fun i j ↦ (ψ t (Pi.single j 1) - ψ t 0) i
    have hψ_diff : ∀ t z₀, HasDerivAt (fun s ↦ ψ s z₀ - ψ s 0)
        ((Matrix.symplecticJ n * ℍ t) *ᵥ (ψ t z₀ - ψ t 0)) t := fun t z₀ ↦
      ((hψ_deriv t z₀).fun_sub (hψ_deriv t 0)).congr_deriv (by
        rw [hamiltonianVecField_inhomogeneousQuadraticHamiltonian (hℍ t),
          hamiltonianVecField_inhomogeneousQuadraticHamiltonian (hℍ t),
          add_sub_add_right_eq_sub, ← mulVec_sub])
    have hΦ_d : ∀ s, HasDerivAt Φ (Matrix.symplecticJ n * ℍ s * Φ s) s := fun s ↦
      hasDerivAt_of_matrix_entry fun i j ↦
        (hasDerivAt_pi.mp (hψ_diff s (Pi.single j 1)) i).congr_deriv
          (by simp [Φ, mulVec, dotProduct, Matrix.mul_apply])
    have hΦ₀ : Φ 0 = 1 := by ext i j; simp [Φ, hψ₀, Matrix.one_apply, Pi.single_apply]
    refine ⟨Φ 1, timeDependentQuadraticFlow_mem_symplecticGroup hℍ hΦ₀ hΦ_d 1, ψ 1 0, fun z₀ ↦ ?_⟩
    have hw_zero := eq_zero_of_hasDerivAt_symplecticFlow hℍ hΦ₀ hΦ_d
      (w := fun s ↦ ψ s z₀ - ψ s 0 - Φ s *ᵥ z₀) (by simp [hψ₀, hΦ₀])
      (fun s ↦ ((hψ_diff s z₀).fun_sub
        (hasDerivAt_matrix_mulVec (hΦ_d s) (hasDerivAt_const s z₀))).congr_deriv (by
          rw [mulVec_zero, add_zero, ← mulVec_mulVec _ (Matrix.symplecticJ n * ℍ s) (Φ s),
            ← mulVec_sub])) 1
    rw [← sub_eq_zero.mp hw_zero, add_comm, add_sub_cancel]

/-- Every affine symplectomorphism `φ(z) = A z + b` (`A ∈ Sp(2n, ℝ)`) has two-sided inverse
`φ⁻¹(z) = A⁻¹ (z - b)`, whose distribution pullback `f₀ ∘ φ⁻¹` coincides with
`linearTransformDist A (-A⁻¹ b) f₀`. -/
theorem affineSymplectomorphism_inv_and_linearTransformDist {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (b : PhaseSpace n) (f₀ : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    A *ᵥ (A⁻¹ *ᵥ (z - b)) + b = z ∧
      A⁻¹ *ᵥ ((A *ᵥ z + b) - b) = z ∧
      f₀ (A⁻¹ *ᵥ (z - b)) = linearTransformDist A (-(A⁻¹ *ᵥ b)) f₀ z := by
  have hdet : IsUnit A.det := SymplecticGroup.symplectic_det hA
  refine ⟨?_, ?_, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, sub_add_cancel]
  · rw [add_sub_cancel_right, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  · rw [linearTransformDist_apply, mulVec_sub, sub_eq_add_neg]

end Papers.arxiv_2503_07965

end
