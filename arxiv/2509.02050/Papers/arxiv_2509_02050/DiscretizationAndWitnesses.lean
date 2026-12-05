/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugur G. Abdulla, Jose H. Rodrigues, "Cancer
   Detection via Electrical Impedance Tomography and Optimal Control of Elliptic PDEs",
   arXiv:2509.02050, https://arxiv.org/abs/2509.02050. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import Papers.arxiv_2509_02050.ForwardAndAdjoint

import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace

/-!
# Finite Element Galerkin Discretization, Spherical Tumor Model, and 2D Disk Witnesses

Formalizes the finite element Galerkin discretization of the forward and adjoint CEM Robin PDEs,
Galerkin orthogonality, Céa's quasi-optimality lemma, discrete charge conservation, the piecewise-
constant spherical tumor conductivity model, and concrete intended-domain non-vacuity witnesses on
the 2D disk `Q = B(0, 0.1) ⊂ ℝ²` from Section 3 of `arXiv:2509.02050`.

## Main declarations

* `Papers.arxiv_2509_02050.femStiffnessMatrix`, `Papers.arxiv_2509_02050.femForwardLoad`,
  `Papers.arxiv_2509_02050.femAdjointLoad`, `Papers.arxiv_2509_02050.femReconstruct`:
  Galerkin stiffness matrix, forward and adjoint load vectors, and finite element basis
  reconstruction in `W^{1,2}(Q)`.
* `Papers.arxiv_2509_02050.isSymm_femStiffnessMatrix`,
  `Papers.arxiv_2509_02050.femStiffnessMatrix_posDef`,
  `Papers.arxiv_2509_02050.galerkin_orthogonality`, `Papers.arxiv_2509_02050.cea_lemma`,
  `Papers.arxiv_2509_02050.sum_elecCurrentFlux_femReconstruct_eq_zero`: symmetry and positive
  definiteness of the stiffness matrix, Galerkin orthogonality, Céa's best-approximation estimate,
  and discrete charge conservation.
* `Papers.arxiv_2509_02050.sphericalTumorFun`, `Papers.arxiv_2509_02050.sphericalTumorLp`:
  spherical tumor conductivity model and its `L^∞(Q)` embedding with a.e. upper and lower bounds.
* `Papers.arxiv_2509_02050.model2DDisk`, `Papers.arxiv_2509_02050.model2DElectrodeDomain`,
  `Papers.arxiv_2509_02050.model2DTumorConductivity`,
  `Papers.arxiv_2509_02050.model2DInitialConductivity`,
  `Papers.arxiv_2509_02050.model2DInitialVoltage`,
  `Papers.arxiv_2509_02050.existsUnique_minimizer_model2D`: concrete 2D disk witness instantiating
  `ElectrodeDomain 2 2`, `MemWsp 2 0.5`, and `existsUnique_minimizer_costFunctionalI`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2509_02050

/-! ### 1. Finite Element Galerkin Discretization and Céa's Lemma -/

section GalerkinDiscretization

/-- Finite element reconstruction `u_fem = ∑ i, c_i • φ_i ∈ W^{1,2}(Ω)`. -/
def femReconstruct {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Nd : ℕ} (φ : Fin Nd → W1p volume Ω 2) (c : Fin Nd → ℝ) :
    W1p volume Ω 2 :=
  ∑ i : Fin Nd, c i • φ i

/-- Definitional unfolding of `femReconstruct`. -/
theorem femReconstruct_def {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Nd : ℕ} (φ : Fin Nd → W1p volume Ω 2) (c : Fin Nd → ℝ) :
    femReconstruct φ c = ∑ i : Fin Nd, c i • φ i := by rfl

/-- Linearity of `femReconstruct` with respect to subtraction of coefficient vectors. -/
theorem femReconstruct_sub {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Nd : ℕ} (φ : Fin Nd → W1p volume Ω 2) (c₁ c₂ : Fin Nd → ℝ) :
    femReconstruct φ (c₁ - c₂) = femReconstruct φ c₁ - femReconstruct φ c₂ := by
  simp only [femReconstruct_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

variable {n m : ℕ} (D : ElectrodeDomain n m)

/-- Finite element Galerkin stiffness matrix
`K_{ji} = B_σ[φ_i, φ_j] = ∫_Q σ ⟪∇φ_i, ∇φ_j⟫ dx + ∑ l, Z_l⁻¹ ∫_{E_l} φ_i φ_j ds`. -/
def femStiffnessMatrix
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) : Matrix (Fin Nd) (Fin Nd) ℝ :=
  Matrix.of fun j i ↦ cemBilinForm D σ (φ i) (φ j)

/-- Definitional unfolding of `femStiffnessMatrix`. -/
theorem femStiffnessMatrix_def
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) :
    femStiffnessMatrix D σ φ = Matrix.of fun j i ↦ cemBilinForm D σ (φ i) (φ j) := by rfl

/-- Entry evaluation of `femStiffnessMatrix`. -/
@[simp, grind =]
theorem femStiffnessMatrix_apply
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) (j i : Fin Nd) :
    femStiffnessMatrix D σ φ j i = cemBilinForm D σ (φ i) (φ j) := by rfl

/-- Finite element forward right-hand side load vector `j ↦ ∑ l, (U_l / Z_l) ∫_{E_l} φ_j ds`. -/
def femForwardLoad (U : EuclideanSpace ℝ (Fin m))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) : Fin Nd → ℝ :=
  fun j ↦ forwardRhsL D U (φ j)

/-- Definitional unfolding of `femForwardLoad`. -/
theorem femForwardLoad_def (U : EuclideanSpace ℝ (Fin m))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) :
    femForwardLoad D U φ = fun j ↦ forwardRhsL D U (φ j) := by rfl

/-- Coordinate evaluation of `femForwardLoad`. -/
@[simp, grind =]
theorem femForwardLoad_apply (U : EuclideanSpace ℝ (Fin m))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) (j : Fin Nd) :
    femForwardLoad D U φ j = forwardRhsL D U (φ j) := by rfl

/-- Finite element adjoint right-hand side load vector
`j ↦ ∑ l, (2 / Z_l) * (I_l - elecCurrentFlux D U u_fem l) * ∫_{E_l} φ_j ds`. -/
def femAdjointLoad (U : EuclideanSpace ℝ (Fin m)) (u_fem : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) : Fin Nd → ℝ :=
  fun j ↦ adjointRhs D U u_fem I (φ j)

/-- Definitional unfolding of `femAdjointLoad`. -/
theorem femAdjointLoad_def (U : EuclideanSpace ℝ (Fin m)) (u_fem : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) :
    femAdjointLoad D U u_fem I φ = fun j ↦ adjointRhs D U u_fem I (φ j) := by rfl

/-- Coordinate evaluation of `femAdjointLoad`. -/
@[simp, grind =]
theorem femAdjointLoad_apply (U : EuclideanSpace ℝ (Fin m)) (u_fem : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) (j : Fin Nd) :
    femAdjointLoad D U u_fem I φ j = adjointRhs D U u_fem I (φ j) := by rfl

/-- Symmetry of the Galerkin stiffness matrix `femStiffnessMatrix D σ φ`. -/
theorem isSymm_femStiffnessMatrix
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) :
    (femStiffnessMatrix D σ φ).IsSymm :=
  Matrix.IsSymm.ext fun j i ↦ cemBilinForm_symm D σ (φ j) (φ i)

/-- Matrix-vector action of `femStiffnessMatrix D σ φ` equals testing `cemBilinForm` on
`femReconstruct φ c` against `φ j`. -/
theorem femStiffnessMatrix_mulVec_eq
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) (c : Fin Nd → ℝ) (j : Fin Nd) :
    Matrix.mulVec (femStiffnessMatrix D σ φ) c j =
      cemBilinForm D σ (femReconstruct φ c) (φ j) := by
  have hlin : cemBilinForm D σ (femReconstruct φ c) (φ j) =
      ∑ i : Fin Nd, c i * cemBilinForm D σ (φ i) (φ j) := by
    rw [femReconstruct_def]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [femStiffnessMatrix_apply, mul_comm]

/-- Equivalence between the discrete forward linear system `K c = F` and the Galerkin
variational equations `B_σ[u_fem, φ_j] = forwardRhsL D U (φ_j)` for all `j`. -/
theorem femStiffnessMatrix_mulVec_eq_femForwardLoad_iff
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (U : EuclideanSpace ℝ (Fin m))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) (c : Fin Nd → ℝ) :
    Matrix.mulVec (femStiffnessMatrix D σ φ) c = femForwardLoad D U φ ↔
      ∀ j : Fin Nd, cemBilinForm D σ (femReconstruct φ c) (φ j) = forwardRhsL D U (φ j) := by
  constructor
  · intro h j
    rw [← femStiffnessMatrix_mulVec_eq D σ φ c j]
    exact congrFun h j
  · intro h
    ext j
    rw [femStiffnessMatrix_mulVec_eq D σ φ c j, femForwardLoad_apply]
    exact h j

/-- Equivalence between the discrete adjoint linear system `K ψ_c = F_adj` and the Galerkin
adjoint variational equations `B_σ[ψ_fem, φ_j] = adjointRhs D U u_fem I (φ_j)` for all `j`. -/
theorem femStiffnessMatrix_mulVec_eq_femAdjointLoad_iff
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (U : EuclideanSpace ℝ (Fin m)) (u_fem : W1p volume D.domain 2)
    (I : EuclideanSpace ℝ (Fin m))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) (c : Fin Nd → ℝ) :
    Matrix.mulVec (femStiffnessMatrix D σ φ) c = femAdjointLoad D U u_fem I φ ↔
      ∀ j : Fin Nd, cemBilinForm D σ (femReconstruct φ c) (φ j) = adjointRhs D U u_fem I (φ j) := by
  constructor
  · intro h j
    rw [← femStiffnessMatrix_mulVec_eq D σ φ c j]
    exact congrFun h j
  · intro h
    ext j
    rw [femStiffnessMatrix_mulVec_eq D σ φ c j, femAdjointLoad_apply]
    exact h j

/-- Quadratic form identity for `femStiffnessMatrix`:
`∑ j, ∑ i, c_j K_{ji} c_i = B_σ[femReconstruct φ c, femReconstruct φ c]`. -/
theorem femStiffnessMatrix_quadForm_eq
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    {Nd : ℕ} (φ : Fin Nd → W1p volume D.domain 2) (c : Fin Nd → ℝ) :
    (∑ j : Fin Nd, ∑ i : Fin Nd, c j * femStiffnessMatrix D σ φ j i * c i) =
      cemBilinForm D σ (femReconstruct φ c) (femReconstruct φ c) := by
  have h1 : cemBilinForm D σ (femReconstruct φ c) (femReconstruct φ c) =
      ∑ i : Fin Nd, c i * ∑ j : Fin Nd, c j * cemBilinForm D σ (φ j) (φ i) := by
    rw [femReconstruct_def]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [femStiffnessMatrix_apply, cemBilinForm_symm D σ (φ j) (φ i)]
  ring

/-- Positive definiteness of the Galerkin stiffness matrix when `σ ≥ μ > 0` a.e. and the basis
`φ` is linearly independent. -/
theorem femStiffnessMatrix_posDef
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {Nd : ℕ} {φ : Fin Nd → W1p volume D.domain 2} (hli : LinearIndependent ℝ φ)
    {c : Fin Nd → ℝ} (hc : c ≠ 0) :
    0 < ∑ j : Fin Nd, ∑ i : Fin Nd, c j * femStiffnessMatrix D σ φ j i * c i := by
  rw [femStiffnessMatrix_quadForm_eq]
  have hne : femReconstruct φ c ≠ 0 := by
    intro hzero
    apply hc
    ext i
    exact Fintype.linearIndependent_iff.mp hli c hzero i
  have hnorm_pos : 0 < ‖femReconstruct φ c‖ := norm_pos_iff.mpr hne
  have hcoer := cemCoercivityConst_mul_norm_sq_le D hμ hσ (femReconstruct φ c)
  have hpos : 0 < cemCoercivityConst D μ * ‖femReconstruct φ c‖ ^ 2 :=
    mul_pos (cemCoercivityConst_pos D hμ) (sq_pos_of_pos hnorm_pos)
  linarith

/-- **Galerkin Orthogonality**: the discretization error `u - u_fem` is `B_σ`-orthogonal to the
finite element trial space `span {φ_i}`. -/
theorem galerkin_orthogonality
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {U : EuclideanSpace ℝ (Fin m)} {Nd : ℕ} {φ : Fin Nd → W1p volume D.domain 2}
    {u_fem : W1p volume D.domain 2}
    (hgal : ∀ j : Fin Nd, cemBilinForm D σ u_fem (φ j) = forwardRhsL D U (φ j))
    (c : Fin Nd → ℝ) :
    cemBilinForm D σ (cemForwardSol D hμ hσ U - u_fem) (femReconstruct φ c) = 0 := by
  have hbasis : ∀ j : Fin Nd,
      cemBilinForm D σ (cemForwardSol D hμ hσ U - u_fem) (φ j) = 0 := fun j ↦ by
    have hsub : cemBilinForm D σ (cemForwardSol D hμ hσ U - u_fem) (φ j) =
        cemBilinForm D σ (cemForwardSol D hμ hσ U) (φ j) - cemBilinForm D σ u_fem (φ j) :=
      congrArg (fun f : W1p volume D.domain 2 →L[ℝ] ℝ ↦ f (φ j))
        ((cemBilinForm D σ).map_sub (cemForwardSol D hμ hσ U) u_fem)
    rw [hsub, cemBilinForm_cemForwardSol_eq D hμ hσ U (φ j), hgal j, sub_self]
  rw [femReconstruct_def, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, smul_eq_mul, hbasis j, mul_zero]

private lemma cea_norm_bound_aux
    (B : W1p volume D.domain 2 →L[ℝ] W1p volume D.domain 2 →L[ℝ] ℝ)
    {α : ℝ} (hα : 0 < α) (e1 e2 : W1p volume D.domain 2)
    (hbilin_eq : B e1 e1 = B e1 e2)
    (hcoer : α * ‖e1‖ ^ 2 ≤ B e1 e1) :
    ‖e1‖ ≤ (‖B‖ / α) * ‖e2‖ := by
  rcases eq_or_lt_of_le (norm_nonneg e1) with he0 | he_pos
  · rw [← he0]
    exact mul_nonneg (div_nonneg (norm_nonneg _) hα.le) (norm_nonneg _)
  · have ha : B e1 e2 ≤ ‖B e1‖ * ‖e2‖ := (le_abs_self _).trans ((B e1).le_opNorm e2)
    have hb : ‖B e1‖ ≤ ‖B‖ * ‖e1‖ := B.le_opNorm e1
    have h1 : α * ‖e1‖ * ‖e1‖ ≤ B e1 e2 := by
      calc α * ‖e1‖ * ‖e1‖ = α * ‖e1‖ ^ 2 := by ring
        _ ≤ B e1 e1 := hcoer
        _ = B e1 e2 := hbilin_eq
    have h2 : B e1 e2 ≤ (‖B‖ * ‖e2‖) * ‖e1‖ := by
      calc B e1 e2 ≤ ‖B e1‖ * ‖e2‖ := ha
        _ ≤ (‖B‖ * ‖e1‖) * ‖e2‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
        _ = (‖B‖ * ‖e2‖) * ‖e1‖ := by ring
    have hdiv : α * ‖e1‖ ≤ ‖B‖ * ‖e2‖ := (mul_le_mul_iff_left₀ he_pos).mp (h1.trans h2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm]
    exact hdiv

private lemma cea_norm_bound
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (u u_h v_h : W1p volume D.domain 2)
    (horth : cemBilinForm D σ (u - u_h) (v_h - u_h) = 0) :
    ‖u - u_h‖ ≤ (‖cemBilinForm D σ‖ / cemCoercivityConst D μ) * ‖u - v_h‖ := by
  have hsplit_vec : u - u_h = (u - v_h) + (v_h - u_h) := by abel
  have hbilin_eq : cemBilinForm D σ (u - u_h) (u - u_h) = cemBilinForm D σ (u - u_h) (u - v_h) := by
    calc cemBilinForm D σ (u - u_h) (u - u_h)
        = cemBilinForm D σ (u - u_h) ((u - v_h) + (v_h - u_h)) :=
            congrArg (cemBilinForm D σ (u - u_h)) hsplit_vec
      _ = cemBilinForm D σ (u - u_h) (u - v_h) + cemBilinForm D σ (u - u_h) (v_h - u_h) :=
          (cemBilinForm D σ (u - u_h)).map_add (u - v_h) (v_h - u_h)
      _ = cemBilinForm D σ (u - u_h) (u - v_h) := by rw [horth, add_zero]
  exact cea_norm_bound_aux D (cemBilinForm D σ) (cemCoercivityConst_pos D hμ) (u - u_h) (u - v_h)
    hbilin_eq (cemCoercivityConst_mul_norm_sq_le D hμ hσ (u - u_h))

/-- **Céa's Lemma**: the finite element Galerkin approximation `u_fem = ∑ c_{0,i} φ_i` satisfies
the quasi-optimal `H¹(Q)` error estimate
`‖u - u_fem‖ ≤ (‖B_σ‖ / α_μ) * ‖u - ∑ c_i φ_i‖` for every `c : Fin Nd → ℝ`. -/
theorem cea_lemma
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    {U : EuclideanSpace ℝ (Fin m)} {Nd : ℕ} {φ : Fin Nd → W1p volume D.domain 2}
    {u_fem : W1p volume D.domain 2} (hu_span : ∃ c₀ : Fin Nd → ℝ, u_fem = femReconstruct φ c₀)
    (hgal : ∀ j : Fin Nd, cemBilinForm D σ u_fem (φ j) = forwardRhsL D U (φ j))
    (c : Fin Nd → ℝ) :
    ‖cemForwardSol D hμ hσ U - u_fem‖ ≤
      (‖cemBilinForm D σ‖ / cemCoercivityConst D μ) *
        ‖cemForwardSol D hμ hσ U - femReconstruct φ c‖ := by
  obtain ⟨c₀, rfl⟩ := hu_span
  have horth : cemBilinForm D σ (cemForwardSol D hμ hσ U - femReconstruct φ c₀)
      (femReconstruct φ c - femReconstruct φ c₀) = 0 := by
    have hdiff : femReconstruct φ c - femReconstruct φ c₀ = femReconstruct φ (c - c₀) :=
      (femReconstruct_sub φ c c₀).symm
    rw [hdiff]
    exact galerkin_orthogonality D hμ hσ hgal (c - c₀)
  exact cea_norm_bound D hμ hσ (cemForwardSol D hμ hσ U)
    (femReconstruct φ c₀) (femReconstruct φ c) horth

/-- **Discrete Charge Conservation**: whenever the constant function `1` lies in the finite
element space `span {φ_i}`, any Galerkin solution `u_fem` satisfies `∑ l, I_l(U, u_fem) = 0`. -/
theorem sum_elecCurrentFlux_femReconstruct_eq_zero
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {U : EuclideanSpace ℝ (Fin m)} {Nd : ℕ} {φ : Fin Nd → W1p volume D.domain 2}
    (hone : D.constW1p 1 ∈ Submodule.span ℝ (Set.range φ))
    {u_fem : W1p volume D.domain 2}
    (hgal : ∀ j : Fin Nd, cemBilinForm D σ u_fem (φ j) = forwardRhsL D U (φ j)) :
    ∑ l : Fin m, elecCurrentFlux D U u_fem l = 0 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hone
  have hsum_c : ∑ j : Fin Nd, c j • φ j = D.constW1p 1 :=
    (Finsupp.sum_fintype c (fun i a ↦ a • φ i) (fun _ ↦ zero_smul ℝ _)).symm.trans hc
  have htest_term : ∀ j : Fin Nd,
      cemBilinForm D σ u_fem (c j • φ j) = forwardRhsL D U (c j • φ j) := fun j ↦
    ((cemBilinForm D σ u_fem).map_smul (c j) (φ j)).trans
      ((congrArg (c j • ·) (hgal j)).trans ((forwardRhsL D U).map_smul (c j) (φ j)).symm)
  have htest : cemBilinForm D σ u_fem (D.constW1p 1) = forwardRhsL D U (D.constW1p 1) :=
    (congrArg (cemBilinForm D σ u_fem) hsum_c.symm).trans
      ((map_sum (cemBilinForm D σ u_fem) _ _).trans
        ((Finset.sum_congr rfl fun j _ ↦ htest_term j).trans
          ((map_sum (forwardRhsL D U) _ _).symm.trans
            (congrArg (forwardRhsL D U) hsum_c))))
  have hlhs : cemBilinForm D σ u_fem (D.constW1p 1) =
      ∑ l : Fin m, (D.impedances l)⁻¹ * elecIntegralL D l u_fem :=
    ((cemBilinForm_apply_split D σ u_fem (D.constW1p 1)).trans
      (congrArg₂ (· + ·) (cemGradFormCLM_constW1p_right D σ u_fem 1)
        (elecRobinFormL_constW1p_one_right D u_fem))).trans (zero_add _)
  have htest' : ∑ l : Fin m, (D.impedances l)⁻¹ * elecIntegralL D l u_fem =
      ∑ l : Fin m, (U l / D.impedances l) * elecIntegralL D l (D.constW1p 1) :=
    hlhs.symm.trans (htest.trans (forwardRhsL_apply D U (D.constW1p 1)))
  have hdiff : ∑ l : Fin m,
      ((U l / D.impedances l) * elecIntegralL D l (D.constW1p 1) -
        (D.impedances l)⁻¹ * elecIntegralL D l u_fem) = 0 :=
    (Finset.sum_sub_distrib
      (f := fun l : Fin m ↦ (U l / D.impedances l) * elecIntegralL D l (D.constW1p 1))
      (g := fun l : Fin m ↦ (D.impedances l)⁻¹ * elecIntegralL D l u_fem)).trans
      (by rw [htest', sub_self])
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).symm.trans hdiff
  rw [elecIntegralL_constW1p, mul_one, elecCurrentFlux_apply, div_eq_mul_inv]
  ring

end GalerkinDiscretization

/-! ### 2. Spherical Tumor Conductivity Model (`\eqref{sigma_true}`) -/

section SphericalTumorModel

/-- Piecewise-constant spherical tumor conductivity function (`\eqref{sigma_true}`):
equals `σ_tumor` on the closed ball `closedBall center radius` and `σ_healthy` outside. -/
def sphericalTumorFun {n : ℕ} (center : EuclideanSpace ℝ (Fin n)) (radius σ_healthy σ_tumor : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if dist x center ≤ radius then σ_tumor else σ_healthy

/-- Definitional unfolding of `sphericalTumorFun`. -/
theorem sphericalTumorFun_def {n : ℕ} (center : EuclideanSpace ℝ (Fin n))
    (radius σ_healthy σ_tumor : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalTumorFun center radius σ_healthy σ_tumor x =
      if dist x center ≤ radius then σ_tumor else σ_healthy := by rfl

/-- Measurability of `sphericalTumorFun`. -/
theorem measurable_sphericalTumorFun {n : ℕ} (center : EuclideanSpace ℝ (Fin n))
    (radius σ_healthy σ_tumor : ℝ) :
    Measurable (sphericalTumorFun center radius σ_healthy σ_tumor) :=
  Measurable.ite isClosed_closedBall.measurableSet measurable_const measurable_const

/-- Pointwise norm bound `‖sphericalTumorFun ... x‖ ≤ max |σ_healthy| |σ_tumor|`. -/
theorem norm_sphericalTumorFun_le {n : ℕ} (center : EuclideanSpace ℝ (Fin n))
    (radius σ_healthy σ_tumor : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖sphericalTumorFun center radius σ_healthy σ_tumor x‖ ≤ max |σ_healthy| |σ_tumor| := by
  rw [sphericalTumorFun_def, Real.norm_eq_abs]
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- Essential boundedness (`MemLp · ⊤`) of `sphericalTumorFun` on any CEM domain `D.domain`. -/
theorem memLp_sphericalTumorFun_top {n m : ℕ} (D : ElectrodeDomain n m)
    (center : EuclideanSpace ℝ (Fin n)) (radius σ_healthy σ_tumor : ℝ) :
    MemLp (sphericalTumorFun center radius σ_healthy σ_tumor) ⊤
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
  memLp_top_of_bound
    (measurable_sphericalTumorFun center radius σ_healthy σ_tumor).aestronglyMeasurable
    (max |σ_healthy| |σ_tumor|)
    (Filter.Eventually.of_forall (norm_sphericalTumorFun_le center radius σ_healthy σ_tumor))

/-- `L^∞(Q)` element representing the spherical tumor conductivity `sphericalTumorFun`. -/
def sphericalTumorLp {n m : ℕ} (D : ElectrodeDomain n m)
    (center : EuclideanSpace ℝ (Fin n)) (radius σ_healthy σ_tumor : ℝ) :
    Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
  (memLp_sphericalTumorFun_top D center radius σ_healthy σ_tumor).toLp _

/-- Definitional unfolding of `sphericalTumorLp`. -/
theorem sphericalTumorLp_def {n m : ℕ} (D : ElectrodeDomain n m)
    (center : EuclideanSpace ℝ (Fin n)) (radius σ_healthy σ_tumor : ℝ) :
    sphericalTumorLp D center radius σ_healthy σ_tumor =
      (memLp_sphericalTumorFun_top D center radius σ_healthy σ_tumor).toLp _ := by rfl

/-- Almost-everywhere pointwise agreement of `sphericalTumorLp` with `sphericalTumorFun`. -/
theorem sphericalTumorLp_ae {n m : ℕ} (D : ElectrodeDomain n m)
    (center : EuclideanSpace ℝ (Fin n)) (radius σ_healthy σ_tumor : ℝ) :
    (sphericalTumorLp D center radius σ_healthy σ_tumor : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))]
      sphericalTumorFun center radius σ_healthy σ_tumor :=
  MemLp.coeFn_toLp _

/-- Almost-everywhere lower bound `min σ_healthy σ_tumor ≤ sphericalTumorLp ... x` on `D.domain`. -/
theorem sphericalTumorLp_ae_ge {n m : ℕ} (D : ElectrodeDomain n m)
    (center : EuclideanSpace ℝ (Fin n)) (radius σ_healthy σ_tumor : ℝ) :
    ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))),
      min σ_healthy σ_tumor ≤ sphericalTumorLp D center radius σ_healthy σ_tumor x := by
  filter_upwards [sphericalTumorLp_ae D center radius σ_healthy σ_tumor] with x hx
  rw [hx, sphericalTumorFun_def]
  split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- Almost-everywhere upper bound `sphericalTumorLp ... x ≤ max σ_healthy σ_tumor` on `D.domain`. -/
theorem sphericalTumorLp_ae_le {n m : ℕ} (D : ElectrodeDomain n m)
    (center : EuclideanSpace ℝ (Fin n)) (radius σ_healthy σ_tumor : ℝ) :
    ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))),
      sphericalTumorLp D center radius σ_healthy σ_tumor x ≤ max σ_healthy σ_tumor := by
  filter_upwards [sphericalTumorLp_ae D center radius σ_healthy σ_tumor] with x hx
  rw [hx, sphericalTumorFun_def]
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

end SphericalTumorModel

/-! ### 3. Intended-Domain Non-Vacuity Witnesses on the 2D Disk `Q = B(0, 0.1)` -/

section Model2DWitnesses

/-- Open 2D disk `Q = B(0, 0.1) ⊂ ℝ²` from Section 3.1 of `arXiv:2509.02050`. -/
def model2DDisk : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 (0.1 : ℝ), Metric.isOpen_ball⟩

/-- Underlying set of `model2DDisk`. -/
@[simp, grind =]
theorem coe_model2DDisk :
    (model2DDisk : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 (0.1 : ℝ) := by rfl

/-- Boundary point `z_0 = (0.1, 0) ∈ ∂B(0, 0.1)`. -/
def model2DElectrodeCenter0 : EuclideanSpace ℝ (Fin 2) :=
  (0.1 : ℝ) • EuclideanSpace.single 0 1

/-- Boundary point `z_1 = (-0.1, 0) ∈ ∂B(0, 0.1)`. -/
def model2DElectrodeCenter1 : EuclideanSpace ℝ (Fin 2) :=
  (-0.1 : ℝ) • EuclideanSpace.single 0 1

private lemma model2DElectrodeCenter0_mem_frontier :
    model2DElectrodeCenter0 ∈ frontier (model2DDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_model2DDisk, frontier_ball 0 (by norm_num : (0.1 : ℝ) ≠ 0), mem_sphere, dist_zero_right]
  simp only [model2DElectrodeCenter0, norm_smul, PiLp.norm_single, Real.norm_eq_abs]
  norm_num

private lemma model2DElectrodeCenter1_mem_frontier :
    model2DElectrodeCenter1 ∈ frontier (model2DDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_model2DDisk, frontier_ball 0 (by norm_num : (0.1 : ℝ) ≠ 0), mem_sphere, dist_zero_right]
  simp only [model2DElectrodeCenter1, norm_smul, PiLp.norm_single, Real.norm_eq_abs]
  norm_num

private lemma dist_model2DElectrodeCenters :
    dist model2DElectrodeCenter0 model2DElectrodeCenter1 = 0.2 := by
  rw [dist_eq_norm]
  have hsub : model2DElectrodeCenter0 - model2DElectrodeCenter1 =
      (0.2 : ℝ) • EuclideanSpace.single 0 1 := by
    simp only [model2DElectrodeCenter0, model2DElectrodeCenter1, ← sub_smul]
    norm_num
  rw [hsub, norm_smul, PiLp.norm_single, Real.norm_eq_abs]
  norm_num

/-- Two disjoint boundary electrode arcs on `∂B(0, 0.1)` of radius `0.05` around `z_0, z_1`. -/
def model2DElectrode (l : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (if l = 0 then model2DElectrodeCenter0 else model2DElectrodeCenter1) (0.05 : ℝ) ∩
    frontier (model2DDisk : Set (EuclideanSpace ℝ (Fin 2)))

private lemma model2DDisk_isBoundedLipschitz :
    IsBoundedLipschitzDomain (model2DDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isBoundedCkHolderDomain_ball (by omega : 2 ≤ 2) (le_rfl : 1 ≤ 1) le_rfl zero_le_one
    (by norm_num : (0 : ℝ) < 0.1) 0).isBoundedLipschitzDomain

/-- Concrete `ElectrodeDomain 2 2` witness on the 2D disk `Q = B(0, 0.1)` with two boundary
electrodes and uniform contact impedances `Z_l = 0.1`. -/
def model2DElectrodeDomain : ElectrodeDomain 2 2 where
  domain := model2DDisk
  dim_pos := by omega
  elec_pos := by omega
  isBoundedLipschitz := model2DDisk_isBoundedLipschitz
  isPreconnected := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) (0.1 : ℝ)).isPreconnected
  electrodes := model2DElectrode
  measurableSet_electrodes _ :=
    Metric.isOpen_ball.measurableSet.inter isClosed_frontier.measurableSet
  electrodes_subset_frontier _ := Set.inter_subset_right
  pairwise_disjoint := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hbi : dist x (if i = 0 then model2DElectrodeCenter0 else model2DElectrodeCenter1) <
        (0.05 : ℝ) := mem_ball.mp hxi.1
    have hbj : dist x (if j = 0 then model2DElectrodeCenter0 else model2DElectrodeCenter1) <
        (0.05 : ℝ) := mem_ball.mp hxj.1
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · split_ifs at hbi hbj <;> try contradiction
      rw [dist_comm] at hbi
      have htri := dist_triangle model2DElectrodeCenter0 x model2DElectrodeCenter1
      rw [dist_model2DElectrodeCenters] at htri
      linarith
    · split_ifs at hbi hbj <;> try contradiction
      rw [dist_comm] at hbj
      have htri := dist_triangle model2DElectrodeCenter0 x model2DElectrodeCenter1
      rw [dist_model2DElectrodeCenters] at htri
      linarith
    · exact hij rfl
  surfaceMeasure_pos l := by
    let z := if l = 0 then model2DElectrodeCenter0 else model2DElectrodeCenter1
    have hz : z ∈ frontier (model2DDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
      fin_cases l
      · exact model2DElectrodeCenter0_mem_frontier
      · exact model2DElectrodeCenter1_mem_frontier
    have hpos :=
      PaperLib.Analysis.Sobolev.euclideanSurfaceMeasure_ball_pos_of_mem_frontier
        model2DDisk_isBoundedLipschitz hz (by norm_num : (0 : ℝ) < 0.05)
    rw [euclideanSurfaceMeasure_apply (model2DDisk : Set (EuclideanSpace ℝ (Fin 2)))
      isOpen_ball.measurableSet] at hpos
    have hm : MeasurableSet (model2DElectrode l) :=
      Metric.isOpen_ball.measurableSet.inter isClosed_frontier.measurableSet
    rw [euclideanSurfaceMeasure_apply (model2DDisk : Set (EuclideanSpace ℝ (Fin 2))) hm]
    have heq : model2DElectrode l ∩ frontier (model2DDisk : Set (EuclideanSpace ℝ (Fin 2))) =
        Metric.ball z (0.05 : ℝ) ∩ frontier (model2DDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
      simp only [model2DElectrode, z, Set.inter_assoc, Set.inter_self]
    rwa [heq]
  impedances _ := 0.1
  impedances_pos _ := by norm_num

/-- 2D single-tumor center `c = (0, -0.05)` from Section 3.1.1 of `arXiv:2509.02050`. -/
def model2DTumorCenter : EuclideanSpace ℝ (Fin 2) :=
  (-0.05 : ℝ) • EuclideanSpace.single 1 1

/-- True conductivity `σ_true` on `model2DElectrodeDomain` (`0.4` inside `B(c, 0.03)` and `0.2`
outside). -/
def model2DTumorConductivity :
    Lp ℝ ⊤ (volume.restrict (model2DElectrodeDomain.domain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  sphericalTumorLp model2DElectrodeDomain model2DTumorCenter 0.03 0.2 0.4

/-- Uniform positive lower bound `0.2 ≤ model2DTumorConductivity x` a.e. on `Q`. -/
theorem model2DTumorConductivity_ae_ge :
    ∀ᵐ x ∂volume.restrict (model2DElectrodeDomain.domain : Set (EuclideanSpace ℝ (Fin 2))),
      (0.2 : ℝ) ≤ model2DTumorConductivity x := by
  have h := sphericalTumorLp_ae_ge model2DElectrodeDomain model2DTumorCenter 0.03 0.2 0.4
  have hmin : min (0.2 : ℝ) 0.4 = 0.2 := by norm_num
  rwa [hmin] at h

/-- Initial homogeneous conductivity `σ_ini = 0.3` on `model2DElectrodeDomain`. -/
def model2DInitialConductivity :
    Lp ℝ ⊤ (volume.restrict (model2DElectrodeDomain.domain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  sphericalTumorLp model2DElectrodeDomain model2DTumorCenter 0.03 0.3 0.3

/-- Fractional Sobolev regularity `MemWsp 2 0.5` of the constant initial conductivity `0.3` on
`model2DElectrodeDomain.domain`. -/
theorem memWsp_model2DInitialConductivity :
    MemWsp 2 0.5 (model2DElectrodeDomain.domain : Set (EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ (0.3 : ℝ)) :=
  memWsp_const_of_measure_lt_top (by norm_num : (0 : ℝ) < 2) 0.5
    model2DElectrodeDomain.measure_lt_top 0.3

/-- Initial grounded electrode voltage `U^{ini} = (1, -1) ∈ groundedSubspace 2`. -/
def model2DInitialVoltage : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1

/-- `model2DInitialVoltage` is nonzero. -/
theorem model2DInitialVoltage_ne_zero : model2DInitialVoltage ≠ 0 := by
  intro h
  have h0 : model2DInitialVoltage 0 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp [model2DInitialVoltage] at h0

/-- `model2DInitialVoltage` satisfies the grounding condition `∑ l, U_l = 0`. -/
theorem mem_groundedSubspace_model2DInitialVoltage :
    model2DInitialVoltage ∈ groundedSubspace 2 := by
  rw [mem_groundedSubspace_iff, Fin.sum_univ_two]
  simp [model2DInitialVoltage]

/-- Existence and uniqueness of the global minimizer of Forward Problem `ℐ` on the concrete 2D
disk witness `model2DElectrodeDomain` with tumor conductivity `model2DTumorConductivity` and
nonzero grounded current pattern `I = model2DInitialVoltage`. -/
theorem existsUnique_minimizer_model2D :
    ∃! U : EuclideanSpace ℝ (Fin 2),
      U ∈ groundedSubspace 2 ∧
        costFunctionalI model2DElectrodeDomain (by norm_num : (0 : ℝ) < 0.2)
          model2DTumorConductivity_ae_ge model2DInitialVoltage U = 0 ∧
        ∀ V ∈ groundedSubspace 2,
          costFunctionalI model2DElectrodeDomain (by norm_num : (0 : ℝ) < 0.2)
            model2DTumorConductivity_ae_ge model2DInitialVoltage U ≤
            costFunctionalI model2DElectrodeDomain (by norm_num : (0 : ℝ) < 0.2)
              model2DTumorConductivity_ae_ge model2DInitialVoltage V :=
  existsUnique_minimizer_costFunctionalI model2DElectrodeDomain (by norm_num : (0 : ℝ) < 0.2)
    model2DTumorConductivity_ae_ge mem_groundedSubspace_model2DInitialVoltage

end Model2DWitnesses

end Papers.arxiv_2509_02050
