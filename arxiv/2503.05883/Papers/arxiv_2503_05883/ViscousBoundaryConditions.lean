module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Open Boundary Conditions
   for Nonlinear Initial Boundary Value Problems", arXiv:2503.05883v1,
   https://arxiv.org/abs/2503.05883v1, DOI: https://doi.org/10.1016/j.jcp.2025.113909. Original
   paper copyright (c) 2025 Jan Nordström (retained under CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2503_05883.NonlinearBoundaryConditions

import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Viscous Surface Flux Reformulation, Inertia, and IBVP Energy Stability

Formalizes the viscous extension of the nonlinear characteristic open boundary condition procedure,
canonical congruence diagonalization and exact $(n, n, 0)$ Sylvester inertia of the doubled viscous
boundary matrix, dissipative first-derivative viscous fluxes, continuous viscous ($\varepsilon \ge
0$) IBVP energy-rate and time-integrated energy bounds on bounded Lipschitz domains, and a concrete
2D unit-ball witness from Jan Nordström, *Open Boundary Conditions for Nonlinear Initial Boundary
Value Problems* (`arXiv:2503.05883`), under standard Lean axioms.

## Main declarations

* `PDE.halfNormalViscousFlux`, `PDE.halfNormalViscousFlux_def`, `PDE.halfNormalViscousFlux_apply`,
  `PDE.halfNormalViscousFlux_zero_left`, `PDE.halfNormalViscousFlux_zero_right`,
  `PDE.two_smul_halfNormalViscousFlux`, `Matrix.viscousBoundaryMatrix`,
  `Matrix.viscousBoundaryMatrix_def`, `Matrix.viscousBoundaryMatrix_inl_inl`,
  `Matrix.viscousBoundaryMatrix_inl_inr`, `Matrix.viscousBoundaryMatrix_inr_inl`,
  `Matrix.viscousBoundaryMatrix_inr_inr`, `Matrix.viscousBoundaryState`,
  `Matrix.viscousBoundaryState_def`, `Matrix.viscousBoundaryState_inl`,
  `Matrix.viscousBoundaryState_inr`, `Matrix.viscousBoundaryState_comp_inl`,
  `Matrix.viscousBoundaryState_comp_inr`, `Matrix.isSymm_viscousBoundaryMatrix_iff`,
  `Matrix.IsSymm.isSymm_viscousBoundaryMatrix`, `Matrix.isSymm_viscousBoundaryMatrix_symmetrize`,
  `Matrix.dotProduct_viscousBoundaryMatrix_mulVec`,
  `Matrix.dotProduct_viscousBoundaryMatrix_viscousBoundaryState`,
  `PDE.viscous_surface_flux_eq_symmetrize_sub_halfNormalViscousFlux`,
  `PDE.viscous_surface_flux_eq_viscousBoundaryMatrix`.
* `Matrix.viscousCongruenceMatrix`, `Matrix.viscousCongruenceMatrix_def`,
  `Matrix.viscousCongruenceInv`, `Matrix.viscousCongruenceInv_def`, `Matrix.viscousCanonicalDiag`,
  `Matrix.viscousCanonicalDiag_def`, `Matrix.viscousCanonicalDiag_inl`,
  `Matrix.viscousCanonicalDiag_inr`, `Matrix.viscousCongruenceMatrix_mul_viscousCongruenceInv`,
  `Matrix.viscousCongruenceInv_mul_viscousCongruenceMatrix`,
  `Matrix.isUnit_viscousCongruenceMatrix`, `Matrix.inv_viscousCongruenceMatrix`,
  `Matrix.transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix`,
  `Matrix.sigPos_viscousBoundaryMatrix`, `Matrix.sigNeg_viscousBoundaryMatrix`,
  `Matrix.IsSymm.card_pos_eigenvalues_viscousBoundaryMatrix`,
  `Matrix.IsSymm.card_neg_eigenvalues_viscousBoundaryMatrix`,
  `Matrix.IsSymm.card_zero_eigenvalues_viscousBoundaryMatrix`,
  `Matrix.card_posIndex_viscousBoundaryMatrix_congrDiag`,
  `Matrix.card_negIndex_viscousBoundaryMatrix_congrDiag`.
* `PDE.gradientViscousFlux`, `PDE.gradientViscousFlux_def`, `PDE.gradientViscousFlux_apply`,
  `PDE.gradientViscousFlux_zero_left`, `PDE.gradientViscousFlux_dissipative`,
  `PDE.viscous_strong_homog_boundary_nonneg`, `PDE.viscous_strong_inhomog_boundary_ge_neg`,
  `PDE.viscous_weak_homog_boundary_nonneg`, `PDE.viscous_weak_inhomog_boundary_ge_neg`,
  `PDE.viscous_strong_homog_energy_rate_nonpos`, `PDE.viscous_strong_inhomog_energy_rate_le_data`,
  `PDE.viscous_lifted_energy_rate_of_add_transpose_eq_zero`,
  `PDE.viscous_weak_homog_energy_rate_nonpos`, `PDE.viscous_weak_inhomog_energy_rate_le_data`,
  `PDE.viscous_weak_homog_canonical_energy_rate_nonpos`,
  `PDE.viscous_weak_inhomog_canonical_energy_rate_le_data`,
  `PDE.energyNormSq_le_initial_of_half_deriv_nonpos`,
  `PDE.energyNormSq_le_initial_add_data_of_half_deriv_le`,
  `PDE.exists_viscous_inhomog_ibvp_witness_ball_fin_two`.

## Source correspondence

Corresponds to `Note_BC_CFD_V6.tex`:
* Section 2 (`\label{sec:theory}`, lines 131–143) and Remark 2.3 (line 180):
  `PDE.gradientViscousFlux`, `PDE.gradientViscousFlux_dissipative`,
  `PDE.energyNormSq_le_initial_of_half_deriv_nonpos`,
  `PDE.energyNormSq_le_initial_add_data_of_half_deriv_le`.
* Subsection 2.2 (Remark 2.5 `\label{Sylvester}`, lines 210–223) and Subsection 3.1
  (`\label{nonlinear_BC_visc}`, Equation (3.9) `\label{newflux_form_1}`, lines 368–389):
  `PDE.halfNormalViscousFlux`, `Matrix.viscousBoundaryMatrix`, `Matrix.viscousBoundaryState`,
  `PDE.viscous_surface_flux_eq_symmetrize_sub_halfNormalViscousFlux`,
  `PDE.viscous_surface_flux_eq_viscousBoundaryMatrix`, `Matrix.viscousCongruenceMatrix`,
  `Matrix.viscousCongruenceInv`, `Matrix.viscousCanonicalDiag`,
  `Matrix.transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix`,
  `Matrix.sigPos_viscousBoundaryMatrix`, `Matrix.sigNeg_viscousBoundaryMatrix`,
  `Matrix.IsSymm.card_pos_eigenvalues_viscousBoundaryMatrix`,
  `Matrix.IsSymm.card_neg_eigenvalues_viscousBoundaryMatrix`,
  `Matrix.IsSymm.card_zero_eigenvalues_viscousBoundaryMatrix`,
  `Matrix.card_posIndex_viscousBoundaryMatrix_congrDiag`,
  `Matrix.card_negIndex_viscousBoundaryMatrix_congrDiag`,
  `PDE.viscous_strong_homog_boundary_nonneg`, `PDE.viscous_strong_inhomog_boundary_ge_neg`,
  `PDE.viscous_weak_homog_boundary_nonneg`, `PDE.viscous_weak_inhomog_boundary_ge_neg`,
  `PDE.viscous_strong_homog_energy_rate_nonpos`, `PDE.viscous_strong_inhomog_energy_rate_le_data`,
  `PDE.viscous_weak_homog_energy_rate_nonpos`, `PDE.viscous_weak_inhomog_energy_rate_le_data`,
  `PDE.viscous_weak_homog_canonical_energy_rate_nonpos`,
  `PDE.viscous_weak_inhomog_canonical_energy_rate_le_data`,
  `PDE.exists_viscous_inhomog_ibvp_witness_ball_fin_two`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module QuadraticMap Set TauCeti TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2503_05883

/-! ### 1. Viscous Surface Flux Reformulation and Block Quadratic Form -/

namespace PDE
section HalfNormal
variable {k : ℕ} {ι : Type*}

/-- Half normal viscous flux vector $\tilde{F} = \frac{1}{2} \sum_{i=1}^k n_i d_i$. -/
def halfNormalViscousFlux (n : EuclideanSpace ℝ (Fin k)) (d : Fin k → (ι → ℝ)) : ι → ℝ :=
  (1 / 2 : ℝ) • normalViscousFlux n d

theorem halfNormalViscousFlux_def (n : EuclideanSpace ℝ (Fin k)) (d : Fin k → (ι → ℝ)) :
    halfNormalViscousFlux n d = (1 / 2 : ℝ) • normalViscousFlux n d := by rfl
@[simp, grind =] theorem halfNormalViscousFlux_apply (n : EuclideanSpace ℝ (Fin k))
    (d : Fin k → (ι → ℝ)) (a : ι) : halfNormalViscousFlux n d a = 2⁻¹ * ∑ i : Fin k, n i * d i a :=
  by simp [halfNormalViscousFlux_def]
@[simp, grind =] theorem halfNormalViscousFlux_zero_left (d : Fin k → (ι → ℝ)) :
    halfNormalViscousFlux (0 : EuclideanSpace ℝ (Fin k)) d = 0 := by
  rw [halfNormalViscousFlux_def, normalViscousFlux_zero_left, smul_zero]
@[simp, grind =] theorem halfNormalViscousFlux_zero_right (n : EuclideanSpace ℝ (Fin k)) :
    halfNormalViscousFlux n (0 : Fin k → (ι → ℝ)) = 0 := by
  rw [halfNormalViscousFlux_def, normalViscousFlux_zero_right, smul_zero]

/-- Doubling `PDE.halfNormalViscousFlux` recovers `PDE.normalViscousFlux`. -/
@[simp] theorem two_smul_halfNormalViscousFlux (n : EuclideanSpace ℝ (Fin k))
    (d : Fin k → (ι → ℝ)) : (2 : ℝ) • halfNormalViscousFlux n d = normalViscousFlux n d := by
  rw [halfNormalViscousFlux_def, smul_smul]; norm_num
end HalfNormal
end PDE

section
open Matrix
section ViscousBlock
variable {ι : Type*}

/-- Doubled viscous boundary state vector $(u, \varepsilon \tilde{F})^{\mathrm{T}}$ on
$\iota \oplus \iota$. -/
def viscousBoundaryState (ε : ℝ) (u F_tilde : ι → ℝ) : ι ⊕ ι → ℝ := u ⊕ᵥ (ε • F_tilde)

theorem viscousBoundaryState_def (ε : ℝ) (u F_tilde : ι → ℝ) :
    viscousBoundaryState ε u F_tilde = u ⊕ᵥ (ε • F_tilde) := by rfl
@[simp, grind =] theorem viscousBoundaryState_inl (ε : ℝ) (u F_tilde : ι → ℝ) (i : ι) :
    viscousBoundaryState ε u F_tilde (Sum.inl i) = u i := by simp [viscousBoundaryState_def]
@[simp, grind =] theorem viscousBoundaryState_inr (ε : ℝ) (u F_tilde : ι → ℝ) (i : ι) :
    viscousBoundaryState ε u F_tilde (Sum.inr i) = ε * F_tilde i := by
  simp [viscousBoundaryState_def]
@[simp] theorem viscousBoundaryState_comp_inl (ε : ℝ) (u F_tilde : ι → ℝ) :
    viscousBoundaryState ε u F_tilde ∘ Sum.inl = u := by simp [viscousBoundaryState_def]
@[simp] theorem viscousBoundaryState_comp_inr (ε : ℝ) (u F_tilde : ι → ℝ) :
    viscousBoundaryState ε u F_tilde ∘ Sum.inr = ε • F_tilde := by simp [viscousBoundaryState_def]

variable [DecidableEq ι]

/-- Doubled $(\iota \oplus \iota) \times (\iota \oplus \iota)$ viscous boundary block matrix
$\begin{bmatrix} \tilde{A} & -I \\ -I & 0 \end{bmatrix}$. -/
def viscousBoundaryMatrix (A_tilde : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks A_tilde (-1) (-1) 0

theorem viscousBoundaryMatrix_def (A_tilde : Matrix ι ι ℝ) :
    viscousBoundaryMatrix A_tilde = Matrix.fromBlocks A_tilde (-1) (-1) 0 := by rfl
@[simp, grind =] theorem viscousBoundaryMatrix_inl_inl (A_tilde : Matrix ι ι ℝ) (i j : ι) :
    viscousBoundaryMatrix A_tilde (Sum.inl i) (Sum.inl j) = A_tilde i j := by
  simp [viscousBoundaryMatrix_def]
@[simp, grind =] theorem viscousBoundaryMatrix_inl_inr (A_tilde : Matrix ι ι ℝ) (i j : ι) :
    viscousBoundaryMatrix A_tilde (Sum.inl i) (Sum.inr j) = if i = j then -1 else 0 := by
  by_cases hij : i = j <;> simp [viscousBoundaryMatrix_def, hij]
@[simp, grind =] theorem viscousBoundaryMatrix_inr_inl (A_tilde : Matrix ι ι ℝ) (i j : ι) :
    viscousBoundaryMatrix A_tilde (Sum.inr i) (Sum.inl j) = if i = j then -1 else 0 := by
  by_cases hij : i = j <;> simp [viscousBoundaryMatrix_def, hij]
@[simp, grind =] theorem viscousBoundaryMatrix_inr_inr (A_tilde : Matrix ι ι ℝ) (i j : ι) :
    viscousBoundaryMatrix A_tilde (Sum.inr i) (Sum.inr j) = 0 := by simp [viscousBoundaryMatrix_def]

/-- `viscousBoundaryMatrix A_tilde` is symmetric if and only if `A_tilde` is symmetric. -/
theorem isSymm_viscousBoundaryMatrix_iff (A_tilde : Matrix ι ι ℝ) :
    (viscousBoundaryMatrix A_tilde).IsSymm ↔ A_tilde.IsSymm := by
  rw [viscousBoundaryMatrix_def, Matrix.IsSymm, Matrix.IsSymm, fromBlocks_transpose, transpose_neg,
    transpose_one, transpose_zero, fromBlocks_inj]; simp

/-- Symmetry of `A_tilde` lifts to symmetry of `Matrix.viscousBoundaryMatrix A_tilde`. -/
theorem IsSymm.isSymm_viscousBoundaryMatrix {A_tilde : Matrix ι ι ℝ} (hA : A_tilde.IsSymm) :
    (viscousBoundaryMatrix A_tilde).IsSymm := (isSymm_viscousBoundaryMatrix_iff A_tilde).mpr hA

/-- `Matrix.viscousBoundaryMatrix` applied to any symmetrized matrix is symmetric. -/
@[simp] theorem isSymm_viscousBoundaryMatrix_symmetrize (M : Matrix ι ι ℝ) :
    (viscousBoundaryMatrix (symmetrize M)).IsSymm :=
  IsSymm.isSymm_viscousBoundaryMatrix (isSymm_symmetrize M)

/-- Quadratic-form expansion of `Matrix.viscousBoundaryMatrix A_tilde` on $(u \oplus w)$. -/
theorem dotProduct_viscousBoundaryMatrix_mulVec [Fintype ι] (A_tilde : Matrix ι ι ℝ)
    (u w : ι → ℝ) : (u ⊕ᵥ w) ⬝ᵥ (viscousBoundaryMatrix A_tilde *ᵥ (u ⊕ᵥ w)) =
      u ⬝ᵥ (A_tilde *ᵥ u) - u ⬝ᵥ w - w ⬝ᵥ u := by
  rw [viscousBoundaryMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hs : ∀ a c b d : ι → ℝ, (a ⊕ᵥ b) ⬝ᵥ (c ⊕ᵥ d) = a ⬝ᵥ c + b ⬝ᵥ d := fun _ _ _ _ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hs]
  simp only [neg_mulVec, one_mulVec, zero_mulVec, add_zero, dotProduct_add, dotProduct_neg]; ring

/-- Quadratic-form expansion of `Matrix.viscousBoundaryMatrix` on `Matrix.viscousBoundaryState`. -/
theorem dotProduct_viscousBoundaryMatrix_viscousBoundaryState [Fintype ι] (A_tilde : Matrix ι ι ℝ)
    (ε : ℝ) (u F_tilde : ι → ℝ) : viscousBoundaryState ε u F_tilde ⬝ᵥ
      (viscousBoundaryMatrix A_tilde *ᵥ viscousBoundaryState ε u F_tilde) =
      u ⬝ᵥ (A_tilde *ᵥ u) - ε * (u ⬝ᵥ F_tilde) - ε * (F_tilde ⬝ᵥ u) := by
  rw [viscousBoundaryState_def, dotProduct_viscousBoundaryMatrix_mulVec, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]
end ViscousBlock
end

namespace PDE

/-- **First equality of the viscous surface-flux reformulation.** -/
theorem viscous_surface_flux_eq_symmetrize_sub_halfNormalViscousFlux {k : ℕ} {ι : Type*} [Fintype ι]
    (n : EuclideanSpace ℝ (Fin k)) (A : Fin k → Matrix ι ι ℝ) (ε : ℝ) (d : Fin k → (ι → ℝ))
    (u : ι → ℝ) : u ⬝ᵥ (normalFluxMatrix n A *ᵥ u) - ε * (u ⬝ᵥ normalViscousFlux n d) =
      u ⬝ᵥ (symmetrize (normalFluxMatrix n A) *ᵥ u) -
        ε * (u ⬝ᵥ halfNormalViscousFlux n d) - ε * (halfNormalViscousFlux n d ⬝ᵥ u) := by
  rw [dotProduct_symmetrize_mulVec, dotProduct_comm (halfNormalViscousFlux n d) u,
    halfNormalViscousFlux_def, dotProduct_smul, smul_eq_mul]; ring

/-- **Block quadratic-form identity for the viscous surface flux.** -/
theorem viscous_surface_flux_eq_viscousBoundaryMatrix {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : EuclideanSpace ℝ (Fin k)) (A : Fin k → Matrix ι ι ℝ) (ε : ℝ)
    (d : Fin k → (ι → ℝ)) (u : ι → ℝ) :
    u ⬝ᵥ (normalFluxMatrix n A *ᵥ u) - ε * (u ⬝ᵥ normalViscousFlux n d) =
      viscousBoundaryState ε u (halfNormalViscousFlux n d) ⬝ᵥ
        (viscousBoundaryMatrix (symmetrize (normalFluxMatrix n A)) *ᵥ
          viscousBoundaryState ε u (halfNormalViscousFlux n d)) := by
  rw [viscous_surface_flux_eq_symmetrize_sub_halfNormalViscousFlux,
    dotProduct_viscousBoundaryMatrix_viscousBoundaryState]

end PDE

/-! ### 2. Canonical Congruence Diagonalization and Exact Sylvester Inertia -/

section
open Matrix

/-- Explicit invertible congruence matrix diagonalizing `Matrix.viscousBoundaryMatrix A_tilde` to
$\mathrm{diag}(I, -I)$. -/
def viscousCongruenceMatrix {ι : Type*} [DecidableEq ι] (A_tilde : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 1 1 ((1 / 2 : ℝ) • (A_tilde - 1)) ((1 / 2 : ℝ) • (A_tilde + 1))

theorem viscousCongruenceMatrix_def {ι : Type*} [DecidableEq ι] (A_tilde : Matrix ι ι ℝ) :
    viscousCongruenceMatrix A_tilde =
      Matrix.fromBlocks 1 1 ((1 / 2 : ℝ) • (A_tilde - 1)) ((1 / 2 : ℝ) • (A_tilde + 1)) := by rfl

/-- Explicit polynomial inverse of `Matrix.viscousCongruenceMatrix A_tilde`. -/
def viscousCongruenceInv {ι : Type*} [DecidableEq ι] (A_tilde : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks ((1 / 2 : ℝ) • (1 + A_tilde)) (-1) ((1 / 2 : ℝ) • (1 - A_tilde)) 1

theorem viscousCongruenceInv_def {ι : Type*} [DecidableEq ι] (A_tilde : Matrix ι ι ℝ) :
    viscousCongruenceInv A_tilde =
      Matrix.fromBlocks ((1 / 2 : ℝ) • (1 + A_tilde)) (-1) ((1 / 2 : ℝ) • (1 - A_tilde)) 1 := by
  rfl

/-- Canonical viscous signature vector `Sum.elim 1 (-1)` on $\iota \oplus \iota$. -/
def viscousCanonicalDiag (ι : Type*) : ι ⊕ ι → ℝ := Sum.elim 1 (-1)

theorem viscousCanonicalDiag_def (ι : Type*) :
    viscousCanonicalDiag ι = Sum.elim (1 : ι → ℝ) (-1 : ι → ℝ) := by rfl
@[simp, grind =] theorem viscousCanonicalDiag_inl (ι : Type*) (i : ι) :
    viscousCanonicalDiag ι (Sum.inl i) = 1 := by simp [viscousCanonicalDiag_def]
@[simp, grind =] theorem viscousCanonicalDiag_inr (ι : Type*) (i : ι) :
    viscousCanonicalDiag ι (Sum.inr i) = -1 := by simp [viscousCanonicalDiag_def]

private def strictPosViscousEquiv (ι : Type*) :
    {x : ι ⊕ ι // 0 < viscousCanonicalDiag ι x} ≃ ι where
  toFun | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr _, h⟩ => False.elim (by simp at h; linarith)
  invFun i := ⟨Sum.inl i, by simp⟩
  left_inv := fun ⟨x, h⟩ ↦ by
    cases x with | inl => rfl | inr => exact False.elim (by simp at h; linarith)
  right_inv _ := rfl

private def posIndexViscousEquiv (ι : Type*) : PosIndex (viscousCanonicalDiag ι) ≃ ι where
  toFun | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr _, h⟩ => False.elim (by simp at h; linarith)
  invFun i := ⟨Sum.inl i, by simp⟩
  left_inv := fun ⟨x, h⟩ ↦ by
    cases x with | inl => rfl | inr => exact False.elim (by simp at h; linarith)
  right_inv _ := rfl

private def negIndexViscousEquiv (ι : Type*) : NegIndex (viscousCanonicalDiag ι) ≃ ι where
  toFun | ⟨Sum.inl _, h⟩ => False.elim (by simp at h; linarith) | ⟨Sum.inr i, _⟩ => i
  invFun i := ⟨Sum.inr i, by simp⟩
  left_inv := fun ⟨x, h⟩ ↦ by
    cases x with | inl => exact False.elim (by simp at h; linarith) | inr => rfl
  right_inv _ := rfl

section CongruenceFintype
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Right-inverse identity `viscousCongruenceMatrix A_tilde * viscousCongruenceInv A_tilde = 1`. -/
theorem viscousCongruenceMatrix_mul_viscousCongruenceInv (A_tilde : Matrix ι ι ℝ) :
    viscousCongruenceMatrix A_tilde * viscousCongruenceInv A_tilde = 1 := by
  rw [viscousCongruenceMatrix_def, viscousCongruenceInv_def, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · ext i j; simp; ring
  · simp
  · simp only [smul_mul_assoc, mul_smul_comm, sub_mul, add_mul, mul_add, mul_sub, Matrix.mul_one,
      Matrix.one_mul]; ext i j; simp; ring
  · ext i j; simp; ring

/-- Left-inverse identity `viscousCongruenceInv A_tilde * viscousCongruenceMatrix A_tilde = 1`. -/
theorem viscousCongruenceInv_mul_viscousCongruenceMatrix (A_tilde : Matrix ι ι ℝ) :
    viscousCongruenceInv A_tilde * viscousCongruenceMatrix A_tilde = 1 := by
  rw [viscousCongruenceInv_def, viscousCongruenceMatrix_def, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> (ext i j; simp; ring)

/-- `Matrix.viscousCongruenceMatrix A_tilde` is invertible for every square matrix `A_tilde`. -/
theorem isUnit_viscousCongruenceMatrix (A_tilde : Matrix ι ι ℝ) :
    IsUnit (viscousCongruenceMatrix A_tilde) :=
  isUnit_iff_exists.mpr ⟨viscousCongruenceInv A_tilde,
    viscousCongruenceMatrix_mul_viscousCongruenceInv A_tilde,
    viscousCongruenceInv_mul_viscousCongruenceMatrix A_tilde⟩

/-- Nonsingular inverse `(viscousCongruenceMatrix A_tilde)⁻¹ = viscousCongruenceInv A_tilde`. -/
@[simp] theorem inv_viscousCongruenceMatrix (A_tilde : Matrix ι ι ℝ) :
    (viscousCongruenceMatrix A_tilde)⁻¹ = viscousCongruenceInv A_tilde :=
  inv_eq_left_inv (viscousCongruenceInv_mul_viscousCongruenceMatrix A_tilde)

/-- **Canonical congruence diagonalization of `Matrix.viscousBoundaryMatrix`.** -/
theorem transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix {A_tilde : Matrix ι ι ℝ}
    (hA : A_tilde.IsSymm) : (viscousCongruenceMatrix A_tilde)ᵀ * viscousBoundaryMatrix A_tilde *
      viscousCongruenceMatrix A_tilde = diagonal (viscousCanonicalDiag ι) := by
  have hAT : A_tildeᵀ = A_tilde := hA
  rw [viscousCongruenceMatrix_def, viscousBoundaryMatrix_def, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_one, transpose_smul, transpose_sub, transpose_add, hAT]
  ext (i | i) (j | j) <;> (by_cases hij : i = j <;> simp [hij] <;> ring)

/-- **Positive Sylvester index of `Matrix.viscousBoundaryMatrix`.** -/
theorem sigPos_viscousBoundaryMatrix {A_tilde : Matrix ι ι ℝ} (hA : A_tilde.IsSymm) :
    sigPos (viscousBoundaryMatrix A_tilde).toQuadraticForm' = Fintype.card ι := by
  rw [← card_pos_congrDiag_eq_sigPos (isUnit_viscousCongruenceMatrix A_tilde)
      (transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix hA)]
  exact Fintype.card_congr (strictPosViscousEquiv ι)

/-- **Negative Sylvester index of `Matrix.viscousBoundaryMatrix`.** -/
theorem sigNeg_viscousBoundaryMatrix {A_tilde : Matrix ι ι ℝ} (hA : A_tilde.IsSymm) :
    sigNeg (viscousBoundaryMatrix A_tilde).toQuadraticForm' = Fintype.card ι := by
  rw [← card_neg_congrDiag_eq_sigNeg (isUnit_viscousCongruenceMatrix A_tilde)
      (transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix hA)]
  exact Fintype.card_congr (negIndexViscousEquiv ι)

/-- `viscousBoundaryMatrix A_tilde` has `Fintype.card ι` strictly positive eigenvalues. -/
theorem IsSymm.card_pos_eigenvalues_viscousBoundaryMatrix {A_tilde : Matrix ι ι ℝ}
    (hA : A_tilde.IsSymm) :
    Fintype.card {x : ι ⊕ ι //
      0 < IsSymm.eigenvalues (IsSymm.isSymm_viscousBoundaryMatrix hA) x} =
      Fintype.card ι := by
  rw [IsSymm.card_pos_eigenvalues_eq_sigPos (IsSymm.isSymm_viscousBoundaryMatrix hA),
    sigPos_viscousBoundaryMatrix hA]

/-- `viscousBoundaryMatrix A_tilde` has `Fintype.card ι` strictly negative eigenvalues. -/
theorem IsSymm.card_neg_eigenvalues_viscousBoundaryMatrix {A_tilde : Matrix ι ι ℝ}
    (hA : A_tilde.IsSymm) :
    Fintype.card {x : ι ⊕ ι //
      IsSymm.eigenvalues (IsSymm.isSymm_viscousBoundaryMatrix hA) x < 0} =
      Fintype.card ι := by
  rw [IsSymm.card_neg_eigenvalues_eq_sigNeg (IsSymm.isSymm_viscousBoundaryMatrix hA),
    sigNeg_viscousBoundaryMatrix hA]

/-- `viscousBoundaryMatrix A_tilde` has zero vanishing eigenvalues. -/
theorem IsSymm.card_zero_eigenvalues_viscousBoundaryMatrix {A_tilde : Matrix ι ι ℝ}
    (hA : A_tilde.IsSymm) :
    Fintype.card {x : ι ⊕ ι //
      IsSymm.eigenvalues (IsSymm.isSymm_viscousBoundaryMatrix hA) x = 0} = 0 := by
  rw [← card_zero_congrDiag_eq_card_zero_eigenvalues (IsSymm.isSymm_viscousBoundaryMatrix hA)
      (isUnit_viscousCongruenceMatrix A_tilde)
      (transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix hA), Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ by rcases x with i | i <;> simp at hx⟩

/-- Across every invertible congruence diagonalization of `viscousBoundaryMatrix A_tilde`,
`PosIndex d` has cardinality `Fintype.card ι`. -/
theorem card_posIndex_viscousBoundaryMatrix_congrDiag {A_tilde : Matrix ι ι ℝ}
    {T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} {d : ι ⊕ ι → ℝ} (hA : A_tilde.IsSymm) (hT : IsUnit T)
    (hdiag : Tᵀ * viscousBoundaryMatrix A_tilde * T = diagonal d) :
    Fintype.card (PosIndex d) = Fintype.card ι := by
  rw [card_posIndex_congrDiag_eq_card_nonneg_eigenvalues
      (IsSymm.isSymm_viscousBoundaryMatrix hA) hT hdiag,
    ← card_posIndex_congrDiag_eq_card_nonneg_eigenvalues
      (IsSymm.isSymm_viscousBoundaryMatrix hA)
      (isUnit_viscousCongruenceMatrix A_tilde)
      (transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix hA)]
  exact Fintype.card_congr (posIndexViscousEquiv ι)

/-- Across every invertible congruence diagonalization of `viscousBoundaryMatrix A_tilde`,
`NegIndex d` has cardinality `Fintype.card ι`. -/
theorem card_negIndex_viscousBoundaryMatrix_congrDiag {A_tilde : Matrix ι ι ℝ}
    {T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} {d : ι ⊕ ι → ℝ} (hA : A_tilde.IsSymm) (hT : IsUnit T)
    (hdiag : Tᵀ * viscousBoundaryMatrix A_tilde * T = diagonal d) :
    Fintype.card (NegIndex d) = Fintype.card ι := by
  change Fintype.card {x : ι ⊕ ι // d x < 0} = Fintype.card ι
  rw [card_neg_congrDiag_eq_sigNeg hT hdiag, sigNeg_viscousBoundaryMatrix hA]
end CongruenceFintype
end

/-! ### 3. Gradient Viscous Fluxes, Viscous IBVP Energy Rates, and Time-Integrated Stability -/

namespace PDE

/-- First-derivative viscous flux $D_i(x, t) = K_i(U(x, t)) U_{x_i}(x, t)$. -/
def gradientViscousFlux {k : ℕ} {ι : Type*} [Fintype ι] (K : Fin k → (ι → ℝ) → Matrix ι ι ℝ)
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)) (i : Fin k)
    (p : EuclideanSpace ℝ (Fin k) × ℝ) : ι → ℝ :=
  K i (U p) *ᵥ partialSpace (fun y ↦ U (y, p.2)) i p.1

theorem gradientViscousFlux_def {k : ℕ} {ι : Type*} [Fintype ι] (K : Fin k → (ι → ℝ) → Matrix ι ι ℝ)
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)) (i : Fin k) (p : EuclideanSpace ℝ (Fin k) × ℝ) :
    gradientViscousFlux K U i p = K i (U p) *ᵥ partialSpace (fun y ↦ U (y, p.2)) i p.1 := by rfl
@[simp, grind =] theorem gradientViscousFlux_apply {k : ℕ} {ι : Type*} [Fintype ι]
    (K : Fin k → (ι → ℝ) → Matrix ι ι ℝ) (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (i : Fin k) (p : EuclideanSpace ℝ (Fin k) × ℝ) (a : ι) :
    gradientViscousFlux K U i p a = (K i (U p) *ᵥ partialSpace (fun y ↦ U (y, p.2)) i p.1) a := by
  rfl
@[simp, grind =] theorem gradientViscousFlux_zero_left {k : ℕ} {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)) (i : Fin k) (p : EuclideanSpace ℝ (Fin k) × ℝ) :
    gradientViscousFlux (0 : Fin k → (ι → ℝ) → Matrix ι ι ℝ) U i p = 0 := by
  simp [gradientViscousFlux_def]

/-- **Pointwise dissipativity of `PDE.gradientViscousFlux`.** -/
theorem gradientViscousFlux_dissipative {k : ℕ} {ι : Type*} [Fintype ι]
    {K : Fin k → (ι → ℝ) → Matrix ι ι ℝ} (U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ))
    (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) (hK : ∀ i : Fin k, (K i (U (x, t))).PosSemidef) :
    0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ gradientViscousFlux K U i (x, t) :=
  Finset.sum_nonneg fun i _ ↦ by
    rw [gradientViscousFlux_def]
    simpa using (hK i).dotProduct_mulVec_nonneg (partialSpace (fun y ↦ U (y, t)) i x)

section PointwiseViscousBoundary
open Matrix
variable {k : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n : EuclideanSpace ℝ (Fin k)} {A : Fin k → Matrix ι ι ℝ}
  {T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} {d : ι ⊕ ι → ℝ} {R : Matrix (NegIndex d) (PosIndex d) ℝ}

/-- **1. Pointwise strong homogeneous viscous boundary nonnegativity.** -/
theorem viscous_strong_homog_boundary_nonneg {ε : ℝ} {flux : Fin k → (ι → ℝ)}
    {S : Matrix (NegIndex d) κ ℝ} {u : ι → ℝ} (hT : IsUnit T)
    (hdiag : Tᵀ * viscousBoundaryMatrix (symmetrize (normalFluxMatrix n A)) * T = diagonal d)
    (hR : (1 - Rᵀ * R).PosSemidef) (hbc : charBoundaryResidual (reducedPosCharFactor d T)
      (reducedNegCharFactor d T) R S (viscousBoundaryState ε u (halfNormalViscousFlux n flux)) 0 =
        0) : 0 ≤ u ⬝ᵥ (normalFluxMatrix n A *ᵥ u) - ε * (u ⬝ᵥ normalViscousFlux n flux) := by
  rw [viscous_surface_flux_eq_viscousBoundaryMatrix]
  exact strong_homog_reducedCongrDiag_nonneg hT hdiag hR hbc

/-- **3. Pointwise weak homogeneous viscous boundary nonnegativity.** -/
theorem viscous_weak_homog_boundary_nonneg (ε : ℝ) (flux : Fin k → (ι → ℝ))
    (S : Matrix (NegIndex d) κ ℝ) (hT : IsUnit T)
    (hdiag : Tᵀ * viscousBoundaryMatrix (symmetrize (normalFluxMatrix n A)) * T = diagonal d)
    (hR : (1 - Rᵀ * R).PosSemidef) (u : ι → ℝ) :
    0 ≤ u ⬝ᵥ (normalFluxMatrix n A *ᵥ u) - ε * (u ⬝ᵥ normalViscousFlux n flux) +
      viscousBoundaryState ε u (halfNormalViscousFlux n flux) ⬝ᵥ charPenaltyVector
        (reducedPosCharFactor d T) (reducedNegCharFactor d T) R S
        (viscousBoundaryState ε u (halfNormalViscousFlux n flux)) 0 := by
  rw [viscous_surface_flux_eq_viscousBoundaryMatrix]
  exact weak_homog_reducedCongrDiag_nonneg S hT hdiag hR _

/-- **2. Pointwise strong inhomogeneous viscous boundary lower bound.** -/
theorem viscous_strong_inhomog_boundary_ge_neg [DecidableEq κ] {ε : ℝ} {flux : Fin k → (ι → ℝ)}
    {S : Matrix (NegIndex d) κ ℝ} {u : ι → ℝ} {g : κ → ℝ} (hT : IsUnit T)
    (hdiag : Tᵀ * viscousBoundaryMatrix (symmetrize (normalFluxMatrix n A)) * T = diagonal d)
    (hR : (1 - Rᵀ * R).PosDef) (hS : (inhomogSchurComplement R S).PosSemidef)
    (hbc : charBoundaryResidual (reducedPosCharFactor d T) (reducedNegCharFactor d T) R S
      (viscousBoundaryState ε u (halfNormalViscousFlux n flux)) g = 0) :
    -(g ⬝ᵥ g) ≤ u ⬝ᵥ (normalFluxMatrix n A *ᵥ u) - ε * (u ⬝ᵥ normalViscousFlux n flux) := by
  rw [viscous_surface_flux_eq_viscousBoundaryMatrix]
  exact strong_inhomog_reducedCongrDiag_ge_neg hT hdiag hR hS hbc

/-- **4. Pointwise weak inhomogeneous viscous boundary lower bound.** -/
theorem viscous_weak_inhomog_boundary_ge_neg [DecidableEq κ] (ε : ℝ) (flux : Fin k → (ι → ℝ))
    {S : Matrix (NegIndex d) κ ℝ} (hT : IsUnit T)
    (hdiag : Tᵀ * viscousBoundaryMatrix (symmetrize (normalFluxMatrix n A)) * T = diagonal d)
    (hR : (1 - Rᵀ * R).PosDef) (hS : (inhomogSchurComplement R S).PosSemidef)
    (u : ι → ℝ) (g : κ → ℝ) :
    -(g ⬝ᵥ g) ≤ u ⬝ᵥ (normalFluxMatrix n A *ᵥ u) - ε * (u ⬝ᵥ normalViscousFlux n flux) +
      viscousBoundaryState ε u (halfNormalViscousFlux n flux) ⬝ᵥ charPenaltyVector
        (reducedPosCharFactor d T) (reducedNegCharFactor d T) R S
        (viscousBoundaryState ε u (halfNormalViscousFlux n flux)) g := by
  rw [viscous_surface_flux_eq_viscousBoundaryMatrix]
  exact weak_inhomog_reducedCongrDiag_ge_neg hT hdiag hR hS _ g
end PointwiseViscousBoundary

section ContinuousViscousHelpers

private def matrixApplyCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by change ‖M i j‖ ≤ 1 * ‖M‖; simpa only [one_mul] using Matrix.norm_apply_le_norm M

private lemma cont_mulVec_entry {X m n : Type*} [TopologicalSpace X] [Fintype n]
    {M : X → Matrix m n ℝ} {v : X → n → ℝ} (hM : ∀ i j, Continuous (fun x ↦ M x i j))
    (hv : ∀ j, Continuous (fun x ↦ v x j)) (i : m) : Continuous (fun x ↦ (M x *ᵥ v x) i) := by
  simp_rw [Matrix.mulVec, dotProduct]; exact continuous_finsetSum _ fun j _ ↦ (hM i j).mul (hv j)

private lemma rb_measure_lt_top {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsBoundedLipschitzDomain Ω) :
    μHE[k - 1] (reducedBoundary volume ⊤ Ω) < ⊤ := by
  have hper := hΩ.hasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary
  rw [finrank_euclideanSpace_fin] at hper; exact hper ▸ hΩ.perimeter_lt_top

private lemma integrableOn_rb_of_continuous_normal {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsBoundedLipschitzDomain Ω)
    {F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ} (hF : Continuous F) :
    IntegrableOn (fun y ↦ F (outerNormal volume ⊤ Ω y, y)) (reducedBoundary volume ⊤ Ω)
      μHE[k - 1] := by
  rw [integrableOn_congr_fun (g := fun y ↦
      F (outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y, y))
    (fun y hy ↦ by dsimp only; rw [outerNormalBorel_of_mem hy])
    measurableSet_reducedBoundary_measurability]
  have hb : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ closure Ω) :=
    (isCompact_closedBall 0 1).prod (isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hm : Measurable
      (fun y ↦ F (outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y, y)) :=
    hF.measurable.comp (measurable_outerNormalBorel.prodMk measurable_id)
  refine Measure.integrableOn_of_bounded (rb_measure_lt_top hΩ).ne hm.aestronglyMeasurable
    (M := M) ?_
  filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
  rw [outerNormalBorel_of_mem hy]
  exact hM _ ⟨by rw [mem_closedBall_zero_iff, norm_outerNormal hy],
    frontier_subset_closure (reducedBoundary_subset_frontier hy)⟩

private lemma integrableOn_rb_viscous_flux {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsBoundedLipschitzDomain Ω)
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} (hA : ∀ i, ContDiff ℝ 1 (A i)) (ε : ℝ)
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} (hD : ∀ i, ContDiff ℝ 1 (D i))
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} (hU : ContDiff ℝ 1 U) (t : ℝ) :
    IntegrableOn (fun y ↦ U (y, t) ⬝ᵥ
      (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
      ε * (U (y, t) ⬝ᵥ normalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))))
      (reducedBoundary volume ⊤ Ω) μHE[k - 1] := by
  refine integrableOn_rb_of_continuous_normal hΩ
    (F := fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      U (q.2, t) ⬝ᵥ (normalFluxMatrix q.1 (fun i ↦ A i (U (q.2, t))) *ᵥ U (q.2, t)) -
        ε * (U (q.2, t) ⬝ᵥ normalViscousFlux q.1 (fun i ↦ D i (q.2, t)))) ?_
  have hs : Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ (q.2, t)) :=
    continuous_snd.prodMk continuous_const
  have hUc : Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      U (q.2, t)) := hU.continuous.comp hs
  have hnc : ∀ i, Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      q.1 i) := fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
  have hnA : ∀ a b, Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      normalFluxMatrix q.1 (fun i ↦ A i (U (q.2, t))) a b) := fun a b ↦ by
    simp_rw [normalFluxMatrix_apply]; exact continuous_finsetSum _ fun i _ ↦ (hnc i).mul
      ((matrixApplyCLM a b).continuous.comp ((hA i).continuous.comp hUc))
  simp_rw [dotProduct, normalViscousFlux_apply]
  exact (continuous_finsetSum _ fun a _ ↦ ((continuous_apply a).comp hUc).mul
    (cont_mulVec_entry hnA (fun b ↦ (continuous_apply b).comp hUc) a)).sub
    (continuous_const.mul (continuous_finsetSum _ fun a _ ↦ ((continuous_apply a).comp hUc).mul
      (continuous_finsetSum _ fun i _ ↦ (hnc i).mul
        ((continuous_apply a).comp ((hD i).continuous.comp hs)))))

private lemma integrableOn_rb_data_sq {k : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsBoundedLipschitzDomain Ω)
    {G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ)} (hG : Continuous G) (t : ℝ) :
    IntegrableOn (fun y ↦ G (y, t) ⬝ᵥ G (y, t)) (reducedBoundary volume ⊤ Ω) μHE[k - 1] :=
  integrableOn_rb_of_continuous_normal hΩ
    (F := fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ G (q.2, t) ⬝ᵥ G (q.2, t)) <|
      by simp_rw [dotProduct]; fun_prop

private lemma integrableOn_rb_canonical_viscous_penalty {k : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {Ω : Set (EuclideanSpace ℝ (Fin k))}
    (hΩ : IsBoundedLipschitzDomain Ω) {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (ε : ℝ) {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    (hD : ∀ i, ContDiff ℝ 1 (D i)) {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    (hU : ContDiff ℝ 1 U) {G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ)} (hG : Continuous G)
    {R : EuclideanSpace ℝ (Fin k) → Matrix (NegIndex (viscousCanonicalDiag ι))
      (PosIndex (viscousCanonicalDiag ι)) ℝ} (hR : Continuous R)
    {S : EuclideanSpace ℝ (Fin k) → Matrix (NegIndex (viscousCanonicalDiag ι)) κ ℝ}
    (hS : Continuous S) {Ψ : EuclideanSpace ℝ (Fin k) → (ι ⊕ ι → ℝ)} (t : ℝ)
    (hΨ_eq : ∀ y ∈ reducedBoundary volume ⊤ Ω, Ψ y = charPenaltyVector
      (reducedPosCharFactor (viscousCanonicalDiag ι) (viscousCongruenceMatrix
        (symmetrize (normalFluxMatrix (outerNormal volume ⊤ Ω y)
          (fun i ↦ A i (U (y, t)))))))
      (reducedNegCharFactor (viscousCanonicalDiag ι) (viscousCongruenceMatrix
        (symmetrize (normalFluxMatrix (outerNormal volume ⊤ Ω y)
          (fun i ↦ A i (U (y, t)))))))
      (R y) (S y) (viscousBoundaryState ε (U (y, t))
        (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t)))) (G (y, t))) :
    IntegrableOn (fun y ↦ viscousBoundaryState ε (U (y, t))
      (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y)
      (reducedBoundary volume ⊤ Ω) μHE[k - 1] := by
  let d₀ := viscousCanonicalDiag ι
  let At (q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
    symmetrize (normalFluxMatrix q.1 (fun i ↦ A i (U (q.2, t))))
  let Z (q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
    viscousBoundaryState ε (U (q.2, t)) (halfNormalViscousFlux q.1 (fun i ↦ D i (q.2, t)))
  let F (q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) : ℝ :=
    Z q ⬝ᵥ charPenaltyVector
      (reducedPosCharFactor d₀ (viscousCongruenceMatrix (At q)))
      (reducedNegCharFactor d₀ (viscousCongruenceMatrix (At q)))
      (R q.2) (S q.2) (Z q) (G (q.2, t))
  rw [integrableOn_congr_fun (g := fun y ↦ F (outerNormal volume ⊤ Ω y, y))
    (fun y hy ↦ by dsimp only [F, Z, At]; rw [hΨ_eq y hy])
    measurableSet_reducedBoundary_measurability]
  refine integrableOn_rb_of_continuous_normal hΩ ?_
  have hs : Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ (q.2, t)) :=
    continuous_snd.prodMk continuous_const
  have hUc : Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      U (q.2, t)) := hU.continuous.comp hs
  have hGc : Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      G (q.2, t)) := hG.comp hs
  have hnc : ∀ i, Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      q.1 i) := fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
  have hAt : ∀ a b, Continuous (fun q ↦ At q a b) := fun a b ↦ by
    simp_rw [At, symmetrize_apply, normalFluxMatrix_apply]
    exact continuous_const.mul ((continuous_finsetSum _ fun i _ ↦ (hnc i).mul
      ((matrixApplyCLM a b).continuous.comp ((hA i).continuous.comp hUc))).add
      (continuous_finsetSum _ fun i _ ↦ (hnc i).mul
        ((matrixApplyCLM b a).continuous.comp ((hA i).continuous.comp hUc))))
  have hTi : ∀ r s : ι ⊕ ι,
      Continuous (fun q ↦ (viscousCongruenceMatrix (At q))⁻¹ r s) := fun r s ↦ by
    simp_rw [inv_viscousCongruenceMatrix, viscousCongruenceInv_def]
    rcases r with a | a <;> rcases s with b | b
    · exact continuous_const.mul (continuous_const.add (hAt a b))
    · exact continuous_const
    · exact continuous_const.mul (continuous_const.sub (hAt a b))
    · exact continuous_const
  have hZc : ∀ r : ι ⊕ ι, Continuous (fun q ↦ Z q r) := fun r ↦ by
    rcases r with a | a
    · exact (continuous_apply a).comp hUc
    · simp_rw [Z, viscousBoundaryState_inr, halfNormalViscousFlux_apply]
      exact continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (hnc i).mul ((continuous_apply a).comp ((hD i).continuous.comp hs))))
  have hAp : ∀ i r, Continuous (fun q ↦
      reducedPosCharFactor d₀ (viscousCongruenceMatrix (At q)) i r) := fun i r ↦ by
    simp_rw [reducedPosCharFactor_def, Matrix.mul_apply]
    exact continuous_finsetSum _ fun s _ ↦ continuous_const.mul (hTi s r)
  have hAn : ∀ j r, Continuous (fun q ↦
      reducedNegCharFactor d₀ (viscousCongruenceMatrix (At q)) j r) := fun j r ↦ by
    simp_rw [reducedNegCharFactor_def, Matrix.mul_apply]
    exact continuous_finsetSum _ fun s _ ↦ continuous_const.mul (hTi s r)
  have hrc : ∀ j, Continuous (fun q ↦ charBoundaryResidual
      (reducedPosCharFactor d₀ (viscousCongruenceMatrix (At q)))
      (reducedNegCharFactor d₀ (viscousCongruenceMatrix (At q)))
      (R q.2) (S q.2) (Z q) (G (q.2, t)) j) := fun j ↦ by
    simp_rw [charBoundaryResidual_eq_sub, Pi.sub_apply]
    exact ((cont_mulVec_entry hAn hZc j).sub
      (cont_mulVec_entry (fun j i ↦ (matrixApplyCLM j i).continuous.comp (hR.comp continuous_snd))
        (cont_mulVec_entry hAp hZc) j)).sub
      (cont_mulVec_entry (fun j b ↦ (matrixApplyCLM j b).continuous.comp (hS.comp continuous_snd))
        (fun b ↦ (continuous_apply b).comp hGc) j)
  simp_rw [F, dotProduct, charPenaltyVector_apply]
  exact continuous_finsetSum _ fun r _ ↦ (hZc r).mul (continuous_const.mul
    (cont_mulVec_entry (fun r j ↦ hAn j r) hrc r))
end ContinuousViscousHelpers

section ContinuousViscousTheorems
open Matrix
variable {k : ℕ} {ι κ : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ (Fin k))}
  {P : Matrix ι ι ℝ} {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
  {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
  {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}

/-- **Weakly lifted viscous IBVP energy-rate identity on bounded Lipschitz domains.** -/
theorem viscous_lifted_energy_rate_of_add_transpose_eq_zero
    {L : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {Ψ : EuclideanSpace ℝ (Fin k) → (ι ⊕ ι → ℝ)} {t : ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hP : P.IsSymm) (hA : ∀ i, ContDiff ℝ 1 (A i))
    (hC : Continuous C) (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = ∫ y in reducedBoundary volume ⊤ Ω, viscousBoundaryState ε
      (U (y, t)) (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y
      ∂μHE[k - 1])
    (hΨ_int : IntegrableOn (fun y ↦ viscousBoundaryState ε (U (y, t))
      (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y)
      (reducedBoundary volume ⊤ Ω) μHE[k - 1])
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t +
      ε * (∫ x in Ω, ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t)) +
      ∫ y in reducedBoundary volume ⊤ Ω, (U (y, t) ⬝ᵥ (normalFluxMatrix (outerNormal volume ⊤ Ω y)
        (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) - ε * (U (y, t) ⬝ᵥ normalViscousFlux
          (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) + viscousBoundaryState ε (U (y, t))
            (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y)
        ∂μHE[k - 1] = 0 := by
  have hres : ∫ x in Ω, U (x, t) ⬝ᵥ ibvpResidual P A C ε D U x t =
      -(∫ x in Ω, U (x, t) ⬝ᵥ L x) := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ eq_neg_of_add_eq_zero_left
      (by rw [← dotProduct_add, hpde x hx, dotProduct_zero]), integral_neg]
  have hvol : ∫ x in Ω, ((∑ i : Fin k, (partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ
      (A i (U (x, t)) *ᵥ U (x, t)) - U (x, t) ⬝ᵥ
        ((A i (U (x, t)))ᵀ *ᵥ partialSpace (fun y ↦ U (y, t)) i x))) -
      U (x, t) ⬝ᵥ (C (U (x, t)) *ᵥ U (x, t))) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp only [dotProduct_mulVec_sub_transpose_mulVec, Finset.sum_const_zero,
        dotProduct_mulVec_eq_zero_of_add_transpose_eq_zero (hC_skew x hx), sub_zero]
  have hbal := integral_dotProduct_ibvpResidual ε hΩ hP hA hC hD hU t
  rw [hres, hL, hvol, sub_zero] at hbal
  rw [integral_add (integrableOn_rb_viscous_flux hΩ hA ε hD hU t) hΨ_int]; linarith

variable [DecidableEq ι] [Fintype κ]

/-- **1. Continuous viscous strong homogeneous nonlinear IBVP energy decay.** -/
theorem viscous_strong_homog_energy_rate_nonpos {d : EuclideanSpace ℝ (Fin k) → (ι ⊕ ι → ℝ)}
    {T : EuclideanSpace ℝ (Fin k) → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {R : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) (PosIndex (d y)) ℝ}
    {S : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) κ ℝ} {t : ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hP : P.IsSymm) (hA : ∀ i, ContDiff ℝ 1 (A i))
    (hC : Continuous C) (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t = 0)
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t))
    (hT : ∀ y ∈ reducedBoundary volume ⊤ Ω, IsUnit (T y))
    (hdiag : ∀ y ∈ reducedBoundary volume ⊤ Ω, (T y)ᵀ * viscousBoundaryMatrix
      (symmetrize (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t))))) * T y =
        diagonal (d y)) (hR : ∀ y ∈ reducedBoundary volume ⊤ Ω, (1 - (R y)ᵀ * R y).PosSemidef)
    (hbc : ∀ y ∈ reducedBoundary volume ⊤ Ω, charBoundaryResidual
      (reducedPosCharFactor (d y) (T y)) (reducedNegCharFactor (d y) (T y)) (R y) (S y)
      (viscousBoundaryState ε (U (y, t))
        (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t)))) 0 = 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤ 0 :=
  half_deriv_energyNormSq_nonpos_of_boundary_nonneg hΩ hP hA hC hD hU hpde hC_skew hε hD_diss
    fun y hy ↦ viscous_strong_homog_boundary_nonneg (hT y hy) (hdiag y hy) (hR y hy) (hbc y hy)

/-- **3. Continuous viscous weak homogeneous nonlinear IBVP energy decay.** -/
theorem viscous_weak_homog_energy_rate_nonpos
    {L : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {Ψ : EuclideanSpace ℝ (Fin k) → (ι ⊕ ι → ℝ)}
    {d : EuclideanSpace ℝ (Fin k) → (ι ⊕ ι → ℝ)}
    {T : EuclideanSpace ℝ (Fin k) → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {R : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) (PosIndex (d y)) ℝ}
    {S : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) κ ℝ} {t : ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hP : P.IsSymm) (hA : ∀ i, ContDiff ℝ 1 (A i))
    (hC : Continuous C) (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = ∫ y in reducedBoundary volume ⊤ Ω, viscousBoundaryState ε
      (U (y, t)) (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y
      ∂μHE[k - 1])
    (hΨ_int : IntegrableOn (fun y ↦ viscousBoundaryState ε (U (y, t))
      (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y)
      (reducedBoundary volume ⊤ Ω) μHE[k - 1])
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t))
    (hT : ∀ y ∈ reducedBoundary volume ⊤ Ω, IsUnit (T y))
    (hdiag : ∀ y ∈ reducedBoundary volume ⊤ Ω, (T y)ᵀ * viscousBoundaryMatrix
      (symmetrize (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t))))) * T y =
        diagonal (d y)) (hR : ∀ y ∈ reducedBoundary volume ⊤ Ω, (1 - (R y)ᵀ * R y).PosSemidef)
    (hΨ_eq : ∀ y ∈ reducedBoundary volume ⊤ Ω, Ψ y = charPenaltyVector
      (reducedPosCharFactor (d y) (T y)) (reducedNegCharFactor (d y) (T y)) (R y) (S y)
      (viscousBoundaryState ε (U (y, t))
        (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t)))) 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤ 0 := by
  have hbal := viscous_lifted_energy_rate_of_add_transpose_eq_zero
    hΩ hP hA hC hD hU hpde hL hΨ_int hC_skew
  have hdiss := mul_nonneg hε (setIntegral_nonneg (μ := volume) hΩ.isOpen.measurableSet hD_diss)
  have hbdy := setIntegral_nonneg (μ := μHE[k - 1])
    measurableSet_reducedBoundary_measurability fun y hy ↦
    (hΨ_eq y hy).symm ▸ viscous_weak_homog_boundary_nonneg ε _ (S y) (hT y hy) (hdiag y hy)
      (hR y hy) (U (y, t))
  linarith

/-- **Canonical `Matrix.viscousCongruenceMatrix` weak homogeneous viscous energy decay.** -/
theorem viscous_weak_homog_canonical_energy_rate_nonpos
    {L : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {Ψ : EuclideanSpace ℝ (Fin k) → (ι ⊕ ι → ℝ)}
    {R : EuclideanSpace ℝ (Fin k) → Matrix (NegIndex (viscousCanonicalDiag ι))
      (PosIndex (viscousCanonicalDiag ι)) ℝ}
    {S : EuclideanSpace ℝ (Fin k) → Matrix (NegIndex (viscousCanonicalDiag ι)) κ ℝ} {t : ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hP : P.IsSymm) (hA : ∀ i, ContDiff ℝ 1 (A i))
    (hC : Continuous C) (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U)
    (hR_cont : Continuous R) (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = ∫ y in reducedBoundary volume ⊤ Ω, viscousBoundaryState ε
      (U (y, t)) (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y
      ∂μHE[k - 1])
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t))
    (hR : ∀ y ∈ reducedBoundary volume ⊤ Ω, (1 - (R y)ᵀ * R y).PosSemidef)
    (hΨ_eq : ∀ y ∈ reducedBoundary volume ⊤ Ω, Ψ y = charPenaltyVector
      (reducedPosCharFactor (viscousCanonicalDiag ι) (viscousCongruenceMatrix (symmetrize
        (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t)))))))
      (reducedNegCharFactor (viscousCanonicalDiag ι) (viscousCongruenceMatrix (symmetrize
        (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t)))))))
      (R y) (S y) (viscousBoundaryState ε (U (y, t))
        (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t)))) 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤ 0 :=
  viscous_weak_homog_energy_rate_nonpos (d := fun _ ↦ viscousCanonicalDiag ι)
    (T := fun y ↦ viscousCongruenceMatrix (symmetrize
      (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t))))))
    hΩ hP hA hC hD hU hpde hL
    (integrableOn_rb_canonical_viscous_penalty
      (G := (0 : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ)))
      (S := (0 : EuclideanSpace ℝ (Fin k) → Matrix _ κ ℝ))
      hΩ hA ε hD hU continuous_const hR_cont continuous_const t fun y hy ↦ by
        rw [hΨ_eq y hy, charPenaltyVector_zero_right]; simp)
    hC_skew hε hD_diss (fun _ _ ↦ isUnit_viscousCongruenceMatrix _)
    (fun _ _ ↦ transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix (isSymm_symmetrize _))
    hR hΨ_eq

variable [DecidableEq κ] {G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ)}

/-- **2. Continuous viscous strong inhomogeneous nonlinear IBVP energy-rate bound.** -/
theorem viscous_strong_inhomog_energy_rate_le_data {d : EuclideanSpace ℝ (Fin k) → (ι ⊕ ι → ℝ)}
    {T : EuclideanSpace ℝ (Fin k) → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {R : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) (PosIndex (d y)) ℝ}
    {S : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) κ ℝ} {t : ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hP : P.IsSymm) (hA : ∀ i, ContDiff ℝ 1 (A i))
    (hC : Continuous C) (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U) (hG : Continuous G)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t = 0)
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t))
    (hT : ∀ y ∈ reducedBoundary volume ⊤ Ω, IsUnit (T y))
    (hdiag : ∀ y ∈ reducedBoundary volume ⊤ Ω, (T y)ᵀ * viscousBoundaryMatrix
      (symmetrize (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t))))) * T y =
        diagonal (d y)) (hR : ∀ y ∈ reducedBoundary volume ⊤ Ω, (1 - (R y)ᵀ * R y).PosDef)
    (hS : ∀ y ∈ reducedBoundary volume ⊤ Ω, (inhomogSchurComplement (R y) (S y)).PosSemidef)
    (hbc : ∀ y ∈ reducedBoundary volume ⊤ Ω, charBoundaryResidual
      (reducedPosCharFactor (d y) (T y)) (reducedNegCharFactor (d y) (T y)) (R y) (S y)
      (viscousBoundaryState ε (U (y, t))
        (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t)))) (G (y, t)) = 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤
      ∫ y in reducedBoundary volume ⊤ Ω, G (y, t) ⬝ᵥ G (y, t) ∂μHE[k - 1] :=
  half_deriv_energyNormSq_le_boundary_data_of_ge_neg hΩ hP hA hC hD hU hpde hC_skew hε hD_diss
    (integrableOn_rb_data_sq hΩ hG t) fun y hy ↦
      viscous_strong_inhomog_boundary_ge_neg (hT y hy) (hdiag y hy) (hR y hy) (hS y hy) (hbc y hy)

/-- **4. Continuous viscous weak inhomogeneous nonlinear IBVP energy-rate bound.** -/
theorem viscous_weak_inhomog_energy_rate_le_data
    {L : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {Ψ : EuclideanSpace ℝ (Fin k) → (ι ⊕ ι → ℝ)}
    {d : EuclideanSpace ℝ (Fin k) → (ι ⊕ ι → ℝ)}
    {T : EuclideanSpace ℝ (Fin k) → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {R : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) (PosIndex (d y)) ℝ}
    {S : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) κ ℝ} {t : ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hP : P.IsSymm) (hA : ∀ i, ContDiff ℝ 1 (A i))
    (hC : Continuous C) (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U) (hG : Continuous G)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = ∫ y in reducedBoundary volume ⊤ Ω, viscousBoundaryState ε
      (U (y, t)) (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y
      ∂μHE[k - 1])
    (hΨ_int : IntegrableOn (fun y ↦ viscousBoundaryState ε (U (y, t))
      (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y)
      (reducedBoundary volume ⊤ Ω) μHE[k - 1])
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t))
    (hT : ∀ y ∈ reducedBoundary volume ⊤ Ω, IsUnit (T y))
    (hdiag : ∀ y ∈ reducedBoundary volume ⊤ Ω, (T y)ᵀ * viscousBoundaryMatrix
      (symmetrize (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t))))) * T y =
        diagonal (d y)) (hR : ∀ y ∈ reducedBoundary volume ⊤ Ω, (1 - (R y)ᵀ * R y).PosDef)
    (hS : ∀ y ∈ reducedBoundary volume ⊤ Ω, (inhomogSchurComplement (R y) (S y)).PosSemidef)
    (hΨ_eq : ∀ y ∈ reducedBoundary volume ⊤ Ω, Ψ y = charPenaltyVector
      (reducedPosCharFactor (d y) (T y)) (reducedNegCharFactor (d y) (T y)) (R y) (S y)
      (viscousBoundaryState ε (U (y, t))
        (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t)))) (G (y, t))) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤
      ∫ y in reducedBoundary volume ⊤ Ω, G (y, t) ⬝ᵥ G (y, t) ∂μHE[k - 1] := by
  have hbal := viscous_lifted_energy_rate_of_add_transpose_eq_zero
    hΩ hP hA hC hD hU hpde hL hΨ_int hC_skew
  have hdiss := mul_nonneg hε (setIntegral_nonneg (μ := volume) hΩ.isOpen.measurableSet hD_diss)
  have hmono : ∫ y in reducedBoundary volume ⊤ Ω, -(G (y, t) ⬝ᵥ G (y, t)) ∂μHE[k - 1] ≤
      ∫ y in reducedBoundary volume ⊤ Ω, (U (y, t) ⬝ᵥ (normalFluxMatrix (outerNormal volume ⊤ Ω y)
        (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) - ε * (U (y, t) ⬝ᵥ normalViscousFlux
          (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) + viscousBoundaryState ε (U (y, t))
            (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y)
        ∂μHE[k - 1] :=
    setIntegral_mono_on (integrableOn_rb_data_sq hΩ hG t).neg
      ((integrableOn_rb_viscous_flux hΩ hA ε hD hU t).add hΨ_int)
      measurableSet_reducedBoundary_measurability
      fun y hy ↦ by
        change -(G (y, t) ⬝ᵥ G (y, t)) ≤ _ + _ ⬝ᵥ Ψ y; rw [hΨ_eq y hy]
        exact viscous_weak_inhomog_boundary_ge_neg ε _ (hT y hy) (hdiag y hy) (hR y hy) (hS y hy)
          (U (y, t)) (G (y, t))
  rw [integral_neg] at hmono; linarith

/-- **Canonical `Matrix.viscousCongruenceMatrix` weak inhomogeneous viscous energy-rate bound.** -/
theorem viscous_weak_inhomog_canonical_energy_rate_le_data
    {L : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {Ψ : EuclideanSpace ℝ (Fin k) → (ι ⊕ ι → ℝ)}
    {R : EuclideanSpace ℝ (Fin k) → Matrix (NegIndex (viscousCanonicalDiag ι))
      (PosIndex (viscousCanonicalDiag ι)) ℝ}
    {S : EuclideanSpace ℝ (Fin k) → Matrix (NegIndex (viscousCanonicalDiag ι)) κ ℝ} {t : ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hP : P.IsSymm) (hA : ∀ i, ContDiff ℝ 1 (A i))
    (hC : Continuous C) (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U)
    (hG : Continuous G) (hR_cont : Continuous R) (hS_cont : Continuous S)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = ∫ y in reducedBoundary volume ⊤ Ω, viscousBoundaryState ε
      (U (y, t)) (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t))) ⬝ᵥ Ψ y
      ∂μHE[k - 1])
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t))
    (hR : ∀ y ∈ reducedBoundary volume ⊤ Ω, (1 - (R y)ᵀ * R y).PosDef)
    (hS : ∀ y ∈ reducedBoundary volume ⊤ Ω, (inhomogSchurComplement (R y) (S y)).PosSemidef)
    (hΨ_eq : ∀ y ∈ reducedBoundary volume ⊤ Ω, Ψ y = charPenaltyVector
      (reducedPosCharFactor (viscousCanonicalDiag ι) (viscousCongruenceMatrix (symmetrize
        (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t)))))))
      (reducedNegCharFactor (viscousCanonicalDiag ι) (viscousCongruenceMatrix (symmetrize
        (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t)))))))
      (R y) (S y) (viscousBoundaryState ε (U (y, t))
        (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, t)))) (G (y, t))) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤
      ∫ y in reducedBoundary volume ⊤ Ω, G (y, t) ⬝ᵥ G (y, t) ∂μHE[k - 1] :=
  viscous_weak_inhomog_energy_rate_le_data (d := fun _ ↦ viscousCanonicalDiag ι)
    (T := fun y ↦ viscousCongruenceMatrix (symmetrize
      (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ A i (U (y, t))))))
    hΩ hP hA hC hD hU hG hpde hL
    (integrableOn_rb_canonical_viscous_penalty hΩ hA ε hD hU hG hR_cont hS_cont t hΨ_eq)
    hC_skew hε hD_diss (fun _ _ ↦ isUnit_viscousCongruenceMatrix _)
    (fun _ _ ↦ transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix (isSymm_symmetrize _))
    hR hS hΨ_eq
end ContinuousViscousTheorems

section TimeIntegratedStability

private lemma continuous_rb_data_integral {k : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsBoundedLipschitzDomain Ω)
    {G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ)} (hG : Continuous G) :
    Continuous (fun t : ℝ ↦
      ∫ y in reducedBoundary volume ⊤ Ω, G (y, t) ⬝ᵥ G (y, t) ∂μHE[k - 1]) := by
  rw [continuous_iff_continuousAt]; intro t₀
  let μ := μHE[k - 1].restrict (reducedBoundary volume ⊤ Ω)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact rb_measure_lt_top hΩ⟩
  have hb : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hK : IsCompact (closure Ω ×ˢ closedBall t₀ 1) :=
    (isCompact_of_isClosed_isBounded isClosed_closure hb.closure).prod (isCompact_closedBall t₀ 1)
  have hf_c : Continuous (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ G p ⬝ᵥ G p) := by
    simp_rw [dotProduct]; fun_prop
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf_c.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ ↦ M)
    (Eventually.of_forall fun _ ↦
      (hf_c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) ?_
    (integrable_const M) (Eventually.of_forall fun _ ↦
      (hf_c.comp (continuous_const.prodMk continuous_id)).continuousAt)
  filter_upwards [closedBall_mem_nhds t₀ one_pos] with t ht
  filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
  exact hM (y, t) ⟨frontier_subset_closure (reducedBoundary_subset_frontier hy), ht⟩

/-- **Time-integrated homogeneous IBVP energy stability on $[0, T]$.** -/
theorem energyNormSq_le_initial_of_half_deriv_nonpos {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {F : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {T : ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hP : P.IsSymm) (hU : ContDiff ℝ 1 U) (hT : 0 ≤ T)
    (hinit : ∀ x ∈ Ω, U (x, 0) = F x)
    (hrate : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤ 0) :
    energyNormSq P Ω (fun x ↦ U (x, T)) ≤ energyNormSq P Ω F := by
  let E : ℝ → ℝ := fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))
  have hdiff : Differentiable ℝ E := fun s ↦ (hasDerivAt_energyNormSq hΩ hP hU s).differentiableAt
  have h0 : E 0 = energyNormSq P Ω F := by
    simp only [E, energyNormSq_def]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by rw [hinit x hx]
  exact h0 ▸ (antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun t ht ↦ by linarith [hrate t (interior_subset ht)])
    ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT

/-- **Time-integrated inhomogeneous IBVP energy stability on $[0, T]$.** -/
theorem energyNormSq_le_initial_add_data_of_half_deriv_le {k : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {F : EuclideanSpace ℝ (Fin k) → (ι → ℝ)}
    {G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ)} {T : ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hP : P.IsSymm) (hU : ContDiff ℝ 1 U) (hG : Continuous G)
    (hT : 0 ≤ T) (hinit : ∀ x ∈ Ω, U (x, 0) = F x)
    (hrate : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤
      ∫ y in reducedBoundary volume ⊤ Ω, G (y, t) ⬝ᵥ G (y, t) ∂μHE[k - 1]) :
    energyNormSq P Ω (fun x ↦ U (x, T)) ≤ energyNormSq P Ω F +
      2 * ∫ t in Icc 0 T, ∫ y in reducedBoundary volume ⊤ Ω, G (y, t) ⬝ᵥ G (y, t) ∂μHE[k - 1] := by
  let E : ℝ → ℝ := fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))
  let q : ℝ → ℝ := fun t ↦ ∫ y in reducedBoundary volume ⊤ Ω, G (y, t) ⬝ᵥ G (y, t) ∂μHE[k - 1]
  have hqc : Continuous q := continuous_rb_data_integral hΩ hG
  let Φ : ℝ → ℝ := fun s ↦ E s - 2 * ∫ t in (0 : ℝ)..s, q t
  have hΦd : ∀ s : ℝ, HasDerivAt Φ (deriv E s - 2 * q s) s := fun s ↦
    (hasDerivAt_energyNormSq hΩ hP hU s).differentiableAt.hasDerivAt.sub
      ((hqc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul 2)
  have hΦ : Differentiable ℝ Φ := fun s ↦ (hΦd s).differentiableAt
  have hle : Φ T ≤ Φ 0 := (antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hΦ.continuous.continuousOn
    hΦ.differentiableOn fun t ht ↦ by rw [(hΦd t).deriv]; linarith [hrate t (interior_subset ht)])
    ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hE0 : E 0 = energyNormSq P Ω F := by
    simp only [E, energyNormSq_def]
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by rw [hinit x hx]
  dsimp only [Φ] at hle
  rw [intervalIntegral.integral_same, mul_zero, sub_zero, hE0, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc] at hle
  linarith
end TimeIntegratedStability

/-! ### 4. Concrete Two-Dimensional Unit-Ball Viscous Nonlinear IBVP Witness -/

section UnitBallViscousWitness
open Matrix

private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma contDiff_fin3_matrix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X → Matrix (Fin 3) (Fin 3) ℝ} (hM : ∀ a b, ContDiff ℝ 1 (fun x ↦ M x a b)) :
    ContDiff ℝ 1 M := by
  have heq : M = fun x ↦ ∑ a : Fin 3, ∑ b : Fin 3, M x a b • single a b (1 : ℝ) := by
    ext x a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, Matrix.single]
  rw [heq]; exact ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ (hM a b).smul contDiff_const

private lemma continuous_fin3_matrix {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin 3) (Fin 3) ℝ} (hM : ∀ a b, Continuous (fun x ↦ M x a b)) :
    Continuous M := by
  have heq : M = fun x ↦ ∑ a : Fin 3, ∑ b : Fin 3, M x a b • single a b (1 : ℝ) := by
    ext x a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, Matrix.single]
  rw [heq]; fun_prop

private lemma partialSpace_witnessU (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    partialSpace (fun y : EuclideanSpace ℝ (Fin 2) ↦ (![y 0, y 1, 0] : Fin 3 → ℝ)) i x =
      if i = 0 then ![1, 0, 0] else ![0, 1, 0] := by
  ext a; rw [partialSpace_apply]
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vec3_0, vec3_1, vec3_2]
  · change (fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x) _ = _
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv]; fin_cases i <;> simp
  · change (fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x) _ = _
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.fderiv]; fin_cases i <;> simp
  · fin_cases i <;> simp

private abbrev wDiag : Fin 3 ⊕ Fin 3 → ℝ := viscousCanonicalDiag (Fin 3)
private def wEquiv : NegIndex wDiag ≃ PosIndex wDiag :=
  (negIndexViscousEquiv (Fin 3)).trans (posIndexViscousEquiv (Fin 3)).symm
private def wMatR : Matrix (NegIndex wDiag) (PosIndex wDiag) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (PosIndex wDiag) (PosIndex wDiag) ℝ).submatrix wEquiv id
private def wMatS : Matrix (NegIndex wDiag) (NegIndex wDiag) ℝ := (1 / 2 : ℝ) • 1
private def wFluxA : Fin 2 → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun i u ↦
  if i = 0 then Matrix.of ![![1, u 1, 0], ![-u 1, -1, 0], ![0, 0, 0]]
  else Matrix.of ![![0, -1 - u 0, 0], ![-1 + u 0, 0, 0], ![0, 0, 0]]
private def wCouplingC : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦
  Matrix.of ![![0, -u 2, u 1], ![u 2, 0, -u 0], ![-u 1, u 0, 0]]
private def wStateU : EuclideanSpace ℝ (Fin 2) × ℝ → (Fin 3 → ℝ) := fun p ↦ ![p.1 0, p.1 1, 0]
private def wDataG : EuclideanSpace ℝ (Fin 2) × ℝ → (NegIndex wDiag → ℝ) := fun p j ↦
  (![2 * p.1 0 - (3 / 2 : ℝ) * (p.1 0 ^ 2 - p.1 1 ^ 2),
    2 * p.1 1 + 3 * p.1 0 * p.1 1, 0] : Fin 3 → ℝ) (negIndexViscousEquiv (Fin 3) j)

private lemma witness_contraction_schur :
    wMatR ≠ 0 ∧ IsUnit wMatS ∧ (1 - wMatRᵀ * wMatR).PosDef ∧
      (inhomogSchurComplement wMatR wMatS).PosSemidef := by
  have hR_ne : wMatR ≠ 0 := fun h ↦ by
    let j₀ := (negIndexViscousEquiv (Fin 3)).symm 0
    have h0 : wMatR j₀ (wEquiv j₀) = 0 := congrFun (congrFun h j₀) (wEquiv j₀)
    dsimp only [wMatR] at h0
    rw [Matrix.smul_apply, Matrix.submatrix_apply, show id (wEquiv j₀) = wEquiv j₀ from rfl,
      Matrix.one_apply_eq] at h0; norm_num at h0
  have hS_unit : IsUnit wMatS :=
    isUnit_iff_exists.mpr ⟨(2 : ℝ) • 1, by ext i j; simp [wMatS], by ext i j; simp [wMatS]⟩
  have hRTR : wMatRᵀ * wMatR = (1 / 4 : ℝ) • 1 := by
    have hm : ((1 : Matrix (PosIndex wDiag) (PosIndex wDiag) ℝ).submatrix id wEquiv) *
        ((1 : Matrix (PosIndex wDiag) (PosIndex wDiag) ℝ).submatrix wEquiv id) = 1 := by simp
    dsimp only [wMatR]; rw [transpose_smul, transpose_submatrix, transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, hm, smul_smul]; norm_num
  have hRRT : wMatR * wMatRᵀ = (1 / 4 : ℝ) • 1 := by
    have hm : ((1 : Matrix (PosIndex wDiag) (PosIndex wDiag) ℝ).submatrix wEquiv id) *
        ((1 : Matrix (PosIndex wDiag) (PosIndex wDiag) ℝ).submatrix id wEquiv) = 1 := by
      simpa [submatrix_one_equiv] using
        submatrix_mul_equiv (1 : Matrix (PosIndex wDiag) (PosIndex wDiag) ℝ) 1 wEquiv (.refl _)
          wEquiv
    dsimp only [wMatR]; rw [transpose_smul, transpose_submatrix, transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, hm, smul_smul]; norm_num
  have h1R : 1 - wMatRᵀ * wMatR = diagonal (fun _ ↦ (3 / 4 : ℝ)) := by
    rw [hRTR]; ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
  have h1R_inv : (1 - wMatRᵀ * wMatR)⁻¹ = (4 / 3 : ℝ) • 1 := by
    rw [h1R]; refine inv_eq_right_inv ?_; ext i j; by_cases hij : i = j
    · subst hij; simp [one_apply_eq]
    · simp [hij]
  have hschur : inhomogSchurComplement wMatR wMatS = diagonal (fun _ ↦ (2 / 3 : ℝ)) := by
    rw [inhomogSchurComplement_def, h1R_inv]
    have hRS : wMatRᵀ * wMatS = (1 / 2 : ℝ) • wMatRᵀ := by simp [wMatS, Matrix.mul_smul]
    have hterm : (wMatRᵀ * wMatS)ᵀ *
        ((4 / 3 : ℝ) • (1 : Matrix (PosIndex wDiag) (PosIndex wDiag) ℝ)) * (wMatRᵀ * wMatS) =
          (1 / 12 : ℝ) • 1 := by
      rw [hRS, transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, hRRT, smul_smul,
        smul_smul, smul_smul]; norm_num
    rw [hterm]; ext i j; by_cases hij : i = j <;> simp [wMatS, hij]; norm_num
  exact ⟨hR_ne, hS_unit, h1R ▸ PosDef.diagonal fun _ ↦ by norm_num,
    hschur ▸ PosSemidef.diagonal fun _ ↦ by norm_num⟩

private lemma witness_ibvp_residual (x : EuclideanSpace ℝ (Fin 2)) :
    ibvpResidual 1 wFluxA wCouplingC 1 (gradientViscousFlux (fun _ _ ↦ 1) wStateU) wStateU x 0 =
      0 := by
  have hD_eq : ∀ i p, gradientViscousFlux (fun _ _ ↦ 1) wStateU i p =
      if i = 0 then ![1, 0, 0] else ![0, 1, 0] := fun i p ↦ by
    rw [gradientViscousFlux_def, one_mulVec]; exact partialSpace_witnessU i p.1
  ext a; rw [ibvpResidual_apply]
  have hpt : partialTime wStateU x 0 = 0 := by
    ext b; rw [partialTime_apply, Pi.zero_apply]; exact deriv_const (0 : ℝ) (wStateU (x, 0) b)
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hdiv0 : partialSpace (fun y ↦ wFluxA 0 (wStateU (y, 0)) *ᵥ wStateU (y, 0)) 0 x =
      ![1, -x 1, 0] := by
    have hf : (fun y : EuclideanSpace ℝ (Fin 2) ↦ wFluxA 0 (wStateU (y, 0)) *ᵥ wStateU (y, 0)) =
        fun y ↦ ![y 0 + y 1 * y 1, -(y 0 * y 1) - y 1, 0] := by
      ext y b; fin_cases b <;> simp [wFluxA, wStateU, mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hf]; ext b; rw [partialSpace_apply]
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vec3_0, vec3_1, vec3_2]
    · rw [(hd0.fun_add (hd1.fun_mul hd1)).fderiv]; simp
    · rw [((hd0.fun_mul hd1).fun_neg.fun_sub hd1).fderiv]; simp
    · simp
  have hdiv1 : partialSpace (fun y ↦ wFluxA 1 (wStateU (y, 0)) *ᵥ wStateU (y, 0)) 1 x =
      ![-1 - x 0, 0, 0] := by
    have hf : (fun y : EuclideanSpace ℝ (Fin 2) ↦ wFluxA 1 (wStateU (y, 0)) *ᵥ wStateU (y, 0)) =
        fun y ↦ ![-y 1 - y 0 * y 1, -y 0 + y 0 * y 0, 0] := by
      ext y b; fin_cases b <;> simp [wFluxA, wStateU, mulVec, dotProduct, Fin.sum_univ_three] <;>
        ring
    rw [hf]; ext b; rw [partialSpace_apply]
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vec3_0, vec3_1, vec3_2]
    · rw [(hd1.fun_neg.fun_sub (hd0.fun_mul hd1)).fderiv]; simp
    · rw [(hd0.fun_neg.fun_add (hd0.fun_mul hd0)).fderiv]; simp
    · simp
  have hDdiv : ∀ i : Fin 2,
      partialSpace (fun y ↦ gradientViscousFlux (fun _ _ ↦ 1) wStateU i (y, 0)) i x = 0 :=
    fun i ↦ by
      rw [(funext fun y ↦ hD_eq i (y, 0) :
        (fun y ↦ gradientViscousFlux (fun _ _ ↦ 1) wStateU i (y, 0)) = fun _ ↦ _),
        partialSpace_const]
  rw [hpt, mulVec_zero, Fin.sum_univ_two, hdiv0, hdiv1, Fin.sum_univ_two,
    show (fun y ↦ wStateU (y, 0)) = fun y : EuclideanSpace ℝ (Fin 2) ↦ ![y 0, y 1, 0] from rfl,
    partialSpace_witnessU 0 x, partialSpace_witnessU 1 x, Fin.sum_univ_two, hDdiv 0, hDdiv 1]
  fin_cases a <;> simp [wFluxA, wCouplingC, wStateU, mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

private lemma witness_boundary_residual {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ reducedBoundary volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    let ν := outerNormal volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) y
    let T_y := viscousCongruenceMatrix
      (symmetrize (normalFluxMatrix ν (fun i ↦ wFluxA i (wStateU (y, 0)))))
    charBoundaryResidual (reducedPosCharFactor wDiag T_y) (reducedNegCharFactor wDiag T_y)
      wMatR wMatS (viscousBoundaryState 1 (wStateU (y, 0))
        (halfNormalViscousFlux ν (fun i ↦ gradientViscousFlux (fun _ _ ↦ 1) wStateU i (y, 0))))
      (wDataG (y, 0)) = 0 := by
  intro ν T_y
  have h1_dim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; decide
  have hny : ν = y := by
    rw [show ν = outerNormal volume ⊤ (ball 0 1) y from rfl,
      outerNormal_ball_eq_of_mem_sphere h1_dim zero_lt_one
        (reducedBoundary_ball h1_dim 0 zero_lt_one ▸ hy), inv_one, sub_zero, one_smul]
  let At := symmetrize (normalFluxMatrix y (fun i ↦ wFluxA i (wStateU (y, 0))))
  have hAtU : At *ᵥ wStateU (y, 0) = ![y 0 ^ 2 - y 1 ^ 2, -(2 * y 0 * y 1), 0] := by
    have hAt : At = Matrix.of ![![y 0, -y 1, 0], ![-y 1, -y 0, 0], ![0, 0, 0]] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [At, symmetrize_apply, normalFluxMatrix_apply, Fin.sum_univ_two, wFluxA, wStateU] <;>
        ring
    ext a; rw [hAt]; fin_cases a <;> simp [wStateU, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hF : halfNormalViscousFlux y (fun i ↦ gradientViscousFlux (fun _ _ ↦ 1) wStateU i (y, 0)) =
      ![2⁻¹ * y 0, 2⁻¹ * y 1, 0] := by
    ext a; rw [halfNormalViscousFlux_apply, Fin.sum_univ_two]
    simp only [gradientViscousFlux_def, one_mulVec,
      show (fun z ↦ wStateU (z, 0)) = fun z : EuclideanSpace ℝ (Fin 2) ↦ ![z 0, z 1, 0] from rfl,
      partialSpace_witnessU]
    fin_cases a <;> simp
  let Z := viscousBoundaryState 1 (wStateU (y, 0)) ![2⁻¹ * y 0, 2⁻¹ * y 1, 0]
  have hTinv : (viscousCongruenceMatrix At)⁻¹ *ᵥ Z =
      (![2⁻¹ * (y 0 ^ 2 - y 1 ^ 2), -(y 0 * y 1), 0] : Fin 3 → ℝ) ⊕ᵥ
        (![y 0 - 2⁻¹ * (y 0 ^ 2 - y 1 ^ 2), y 1 + y 0 * y 1, 0] : Fin 3 → ℝ) := by
    rw [inv_viscousCongruenceMatrix, viscousCongruenceInv_def]
    simp only [Z, viscousBoundaryState_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      smul_mulVec, add_mulVec, sub_mulVec, neg_mulVec, one_mulVec, one_smul, hAtU]
    ext (a | a) <;> fin_cases a <;>
      simp only [Sum.elim_inl, Sum.elim_inr, wStateU, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vec3_0, vec3_1,
        vec3_2] <;> ring
  have hAp : ∀ i : PosIndex wDiag,
      (reducedPosCharFactor wDiag (viscousCongruenceMatrix At) *ᵥ Z) i =
        (![2⁻¹ * (y 0 ^ 2 - y 1 ^ 2), -(y 0 * y 1), 0] : Fin 3 → ℝ)
          (posIndexViscousEquiv (Fin 3) i) := fun i ↦ by
    rw [reducedPosCharFactor_mulVec_apply]
    have hi : (i : Fin 3 ⊕ Fin 3) = Sum.inl (posIndexViscousEquiv (Fin 3) i) := by
      rcases i with ⟨a | a, ha⟩
      · rfl
      · exact False.elim (by simp [wDiag] at ha; linarith)
    rw [hi, show wDiag (Sum.inl _) = 1 from viscousCanonicalDiag_inl _ _, Real.sqrt_one, one_mul,
      hTinv, Sum.elim_inl]
  have hAn : ∀ j : NegIndex wDiag,
      (reducedNegCharFactor wDiag (viscousCongruenceMatrix At) *ᵥ Z) j =
        (![y 0 - 2⁻¹ * (y 0 ^ 2 - y 1 ^ 2), y 1 + y 0 * y 1, 0] : Fin 3 → ℝ)
          (negIndexViscousEquiv (Fin 3) j) := fun j ↦ by
    rw [reducedNegCharFactor_mulVec_apply]
    have hj : (j : Fin 3 ⊕ Fin 3) = Sum.inr (negIndexViscousEquiv (Fin 3) j) := by
      rcases j with ⟨a | a, ha⟩
      · exact False.elim (by simp [wDiag] at ha; linarith)
      · rfl
    rw [hj, show wDiag (Sum.inr _) = -1 from viscousCanonicalDiag_inr _ _, neg_neg, Real.sqrt_one,
      one_mul, hTinv, Sum.elim_inr]
  have hTy : T_y = viscousCongruenceMatrix At := by dsimp only [T_y, At]; rw [hny]
  rw [hTy, hny, hF, charBoundaryResidual_eq_sub]
  ext j; simp only [Pi.sub_apply, Pi.zero_apply]; rw [hAn j]
  have hRAp : (wMatR *ᵥ (reducedPosCharFactor wDiag (viscousCongruenceMatrix At) *ᵥ Z)) j =
      (1 / 2 : ℝ) * (![2⁻¹ * (y 0 ^ 2 - y 1 ^ 2), -(y 0 * y 1), 0] : Fin 3 → ℝ)
        (negIndexViscousEquiv (Fin 3) j) := by
    have hm := submatrix_mulVec_equiv (1 : Matrix (PosIndex wDiag) (PosIndex wDiag) ℝ)
      (reducedPosCharFactor wDiag (viscousCongruenceMatrix At) *ᵥ Z) wEquiv (Equiv.refl _)
    simp only [wMatR, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [show id = ⇑(Equiv.refl (PosIndex wDiag)) from rfl, hm]; simp [wEquiv, hAp]
  have hSG : (wMatS *ᵥ wDataG (y, 0)) j = (1 / 2 : ℝ) * wDataG (y, 0) j := by
    simp [wMatS, smul_mulVec]
  rw [hRAp, hSG]; dsimp only [wDataG]; generalize negIndexViscousEquiv (Fin 3) j = a
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vec3_0, vec3_1, vec3_2] <;> ring

/-- **Concrete intended-domain joint non-vacuity witness on $\mathrm{ball}(0, 1) \subset
\mathbb{R}^2$.** -/
theorem exists_viscous_inhomog_ibvp_witness_ball_fin_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let d₀ : Fin 3 ⊕ Fin 3 → ℝ := viscousCanonicalDiag (Fin 3)
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (A : Fin 2 → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
      (C : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ)
      (D : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ → (Fin 3 → ℝ))
      (U : EuclideanSpace ℝ (Fin 2) × ℝ → (Fin 3 → ℝ))
      (G : EuclideanSpace ℝ (Fin 2) × ℝ → (NegIndex d₀ → ℝ))
      (T : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
      (R : Matrix (NegIndex d₀) (PosIndex d₀) ℝ) (S : Matrix (NegIndex d₀) (NegIndex d₀) ℝ),
      IsBoundedLipschitzDomain Ω ∧ P.IsSymm ∧ P.PosDef ∧
      (∀ i, ContDiff ℝ 1 (A i)) ∧ (∃ u, ¬ (A 0 u).IsSymm) ∧
      Continuous C ∧ (∀ x ∈ Ω, C (U (x, 0)) + (C (U (x, 0)))ᵀ = 0) ∧
      (∃ x ∈ Ω, C (U (x, 0)) ≠ 0) ∧ 0 < ε ∧
      (∀ i, ContDiff ℝ 1 (D i)) ∧ D = gradientViscousFlux (fun _ _ ↦ 1) U ∧
      (∀ x ∈ Ω, 0 < ∑ i : Fin 2, partialSpace (fun y ↦ U (y, 0)) i x ⬝ᵥ D i (x, 0)) ∧
      ContDiff ℝ 1 U ∧ 0 < energyNormSq P Ω (fun x ↦ U (x, 0)) ∧
      Continuous G ∧ (∃ y ∈ reducedBoundary volume ⊤ Ω, G (y, 0) ≠ 0) ∧
      (∀ x ∈ Ω, ibvpResidual P A C ε D U x 0 = 0) ∧
      (∀ y ∈ reducedBoundary volume ⊤ Ω, IsUnit (T y)) ∧
      (∀ y ∈ reducedBoundary volume ⊤ Ω, (T y)ᵀ * viscousBoundaryMatrix
        (symmetrize (normalFluxMatrix (outerNormal volume ⊤ Ω y)
          (fun i ↦ A i (U (y, 0))))) * T y = diagonal d₀) ∧
      R ≠ 0 ∧ IsUnit S ∧ (1 - Rᵀ * R).PosDef ∧ (inhomogSchurComplement R S).PosSemidef ∧
      (∀ y ∈ reducedBoundary volume ⊤ Ω, charBoundaryResidual
        (reducedPosCharFactor d₀ (T y)) (reducedNegCharFactor d₀ (T y)) R S
        (viscousBoundaryState ε (U (y, 0))
          (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, 0))))
        (G (y, 0)) = 0) ∧
      (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) 0 ≤
        ∫ y in reducedBoundary volume ⊤ Ω, G (y, 0) ⬝ᵥ G (y, 0) ∂μHE[2 - 1] := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let D := gradientViscousFlux (fun _ _ ↦ 1) wStateU
  let T : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := fun y ↦
    viscousCongruenceMatrix (symmetrize
      (normalFluxMatrix (outerNormal volume ⊤ Ω y) (fun i ↦ wFluxA i (wStateU (y, 0)))))
  have hΩ := isBoundedLipschitzDomain_ball_fin_two
  have hA_cd : ∀ i, ContDiff ℝ 1 (wFluxA i) := fun i ↦ contDiff_fin3_matrix fun a b ↦ by
    have hu : ∀ c : Fin 3, ContDiff ℝ 1 (fun u : Fin 3 → ℝ ↦ u c) := fun c ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).contDiff
    dsimp only [wFluxA]; fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, one_ne_zero, ↓reduceIte,
        of_apply, vec3_0, vec3_1, vec3_2] <;> fun_prop
  have hC_cont : Continuous wCouplingC := continuous_fin3_matrix fun a b ↦ by
    dsimp only [wCouplingC]; fin_cases a <;> fin_cases b <;>
      simp only [of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vec3_0, vec3_1,
        vec3_2] <;> fun_prop
  have hU_cd : ContDiff ℝ 1 wStateU := contDiff_pi.mpr fun a ↦ by
    fin_cases a
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    · exact contDiff_const
  have hD_eq : ∀ i p, D i p = if i = 0 then ![1, 0, 0] else ![0, 1, 0] := fun i p ↦ by
    rw [show D = gradientViscousFlux (fun _ _ ↦ 1) wStateU from rfl, gradientViscousFlux_def,
      one_mulVec]; exact partialSpace_witnessU i p.1
  have hD_cd : ∀ i, ContDiff ℝ 1 (D i) := fun i ↦
    (funext (hD_eq i) : D i = fun _ ↦ _) ▸ contDiff_const
  have hD_pos : ∀ x ∈ Ω, 0 < ∑ i : Fin 2, partialSpace (fun y ↦ wStateU (y, 0)) i x ⬝ᵥ D i (x, 0) :=
    fun x _ ↦ by
      rw [Fin.sum_univ_two,
        show (fun y ↦ wStateU (y, 0)) = fun y : EuclideanSpace ℝ (Fin 2) ↦ ![y 0, y 1, 0] from rfl,
        partialSpace_witnessU 0 x, partialSpace_witnessU 1 x, hD_eq 0 (x, 0), hD_eq 1 (x, 0)]
      simp [dotProduct, Fin.sum_univ_three]
  have hx₀_mem : EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ∈ Ω := by
    rw [mem_ball_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp; norm_num
  have hE_pos : 0 < energyNormSq 1 Ω (fun x ↦ wStateU (x, 0)) :=
    energyNormSq_pos_of_continuousOn_closure isOpen_ball isBounded_ball PosDef.one
      (hU_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), hx₀_mem, fun h ↦ by
        have h0 := congrFun h 0; norm_num [wStateU] at h0⟩
  have hG_cont : Continuous wDataG := continuous_pi fun j ↦ by
    have hp0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst
    have hp1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst
    change Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (![2 * p.1 0 - (3 / 2 : ℝ) * (p.1 0 ^ 2 - p.1 1 ^ 2),
        2 * p.1 1 + 3 * p.1 0 * p.1 1, 0] : Fin 3 → ℝ) (negIndexViscousEquiv (Fin 3) j))
    generalize negIndexViscousEquiv (Fin 3) j = a; fin_cases a
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        2 * p.1 0 - (3 / 2 : ℝ) * (p.1 0 ^ 2 - p.1 1 ^ 2)); fun_prop
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        2 * p.1 1 + 3 * p.1 0 * p.1 1); fun_prop
    · exact continuous_const
  have h1_dim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; decide
  have hG_ne : ∃ y ∈ reducedBoundary volume ⊤ Ω, wDataG (y, 0) ≠ 0 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by
      rw [reducedBoundary_ball h1_dim 0 zero_lt_one, mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2,
        Fin.sum_univ_two]; simp,
      fun h ↦ by
        have hj := congrFun h ((negIndexViscousEquiv (Fin 3)).symm 0)
        simp only [wDataG, Equiv.apply_symm_apply, cons_val_zero] at hj; norm_num at hj⟩
  obtain ⟨hR_ne, hS_unit, hR_pd, hS_psd⟩ := witness_contraction_schur
  have hT_unit : ∀ y ∈ reducedBoundary volume ⊤ Ω, IsUnit (T y) :=
    fun _ _ ↦ isUnit_viscousCongruenceMatrix _
  have hdiag : ∀ y ∈ reducedBoundary volume ⊤ Ω, (T y)ᵀ * viscousBoundaryMatrix
      (symmetrize (normalFluxMatrix (outerNormal volume ⊤ Ω y)
        (fun i ↦ wFluxA i (wStateU (y, 0))))) * T y = diagonal wDiag :=
    fun _ _ ↦ transpose_viscousCongruenceMatrix_mul_viscousBoundaryMatrix (isSymm_symmetrize _)
  have hC_skew : ∀ x ∈ Ω, wCouplingC (wStateU (x, 0)) + (wCouplingC (wStateU (x, 0)))ᵀ = 0 :=
    fun _ _ ↦ by ext a b; fin_cases a <;> fin_cases b <;> simp [wCouplingC]
  have hpde : ∀ x ∈ Ω, ibvpResidual 1 wFluxA wCouplingC 1 D wStateU x 0 = 0 :=
    fun x _ ↦ witness_ibvp_residual x
  have hbc : ∀ y ∈ reducedBoundary volume ⊤ Ω, charBoundaryResidual
      (reducedPosCharFactor wDiag (T y)) (reducedNegCharFactor wDiag (T y)) wMatR wMatS
      (viscousBoundaryState 1 (wStateU (y, 0))
        (halfNormalViscousFlux (outerNormal volume ⊤ Ω y) (fun i ↦ D i (y, 0)))) (wDataG (y, 0)) =
        0 := fun _ hy ↦ witness_boundary_residual hy
  exact ⟨1, wFluxA, wCouplingC, 1, D, wStateU, wDataG, T, wMatR, wMatS, hΩ, isSymm_one, PosDef.one,
    hA_cd, ⟨![0, 1, 0], fun h ↦ by have h01 := congrFun (congrFun h 0) 1; norm_num [wFluxA] at h01⟩,
    hC_cont, hC_skew,
    ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), hx₀_mem, fun h ↦ by
      have h21 := congrFun (congrFun h 2) 1; norm_num [wCouplingC, wStateU] at h21⟩,
    zero_lt_one, hD_cd, rfl, hD_pos, hU_cd, hE_pos, hG_cont, hG_ne, hpde, hT_unit, hdiag,
    hR_ne, hS_unit, hR_pd, hS_psd, hbc,
    viscous_strong_inhomog_energy_rate_le_data (d := fun _ ↦ wDiag) (R := fun _ ↦ wMatR)
      (S := fun _ ↦ wMatS) hΩ isSymm_one hA_cd hC_cont hD_cd hU_cd hG_cont hpde hC_skew zero_le_one
      (fun x hx ↦ (hD_pos x hx).le) hT_unit hdiag (fun _ _ ↦ hR_pd) (fun _ _ ↦ hS_psd) hbc⟩

end UnitBallViscousWitness
end PDE

end Papers.arxiv_2503_05883
