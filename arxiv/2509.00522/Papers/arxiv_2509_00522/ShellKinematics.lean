module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Guarino, Yannis Voet, Pablo
   Antolin, Annalisa Buffa, "Stabilization techniques for immersogeometric analysis of plate and
   shell problems in explicit dynamics", arXiv:2509.00522 (v1),
   https://arxiv.org/abs/2509.00522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Papers.arxiv_2509_00522.ShellGeometry

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Reissner–Mindlin Shell Kinematics and Curvilinear Strain Pullback

Formalizes Section 2.2 (`\eqref{eq: disp_field}`–`\eqref{eq: strains_def}`) and Appendix A of
Guarino–Voet–Antolin–Buffa (`arXiv:2509.00522v1`):

1. Appendix A curvilinear strain pullback: for a regular 3D chart `G`, pulling back the
   Cartesian linearized strain `ε̂ = Matrix.infinitesimalStrain (Matrix.deformationMatrix û x)`
   along the volume covariant basis `g_i` yields
   `ε_{ij} = g_i · ε̂ g_j = (1/2) (g_i · u_{,j} + g_j · u_{,i})`.
2. Reissner–Mindlin kinematic field `u(ξ₁, ξ₂, ξ₃) = ū(ξ₁, ξ₂) + ξ₃ θ(ξ₁, ξ₂)` with
   `a₃ · θ = 0`, covariant rotation components `θ_α = a_α · θ` (`θ = ∑ θ_α a^α`), and its
   coordinate derivatives `u_{,α} = ū_{,α} + ξ₃ θ_{,α}`, `u_{,3} = θ`.
3. Exact decomposition of the covariant strain tensor into membrane `ε̄_{αβ}`, bending `κ_{αβ}`,
   quadratic curvature `χ_{αβ}`, and transverse shear `γ_α` strains, with `ε_{33} = 0`.

## Source correspondence

* Section 2.2 (`Article.tex:217-285`, `\eqref{eq: disp_field}`, `\eqref{eq: covariant_comp}`,
  `\eqref{eq: disp_derivatives}`, `\eqref{eq: linearized_strains}`, `\eqref{eq: strains_def}`)
* Appendix A (`Article.tex:1042-1070`)

## Formalization Notes

None in Section 2.2 or Appendix A.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00522

open Matrix ParametricSurface WithLp
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

/-! ### Appendix A curvilinear strain pullback and Section 2.2 Reissner–Mindlin kinematics -/

section StrainKinematics

/-- Directional derivative `v_{,i}` in `EuclideanSpace ℝ (Fin 3)`. -/
def vecPartialDeriv (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ v ξ (EuclideanSpace.single i 1)

theorem vecPartialDeriv_def (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    vecPartialDeriv v ξ i = fderiv ℝ v ξ (EuclideanSpace.single i 1) := by rfl

/-- **Appendix A (`\label{app: covariant_comp_strain}`, `\eqref{eq: covariant_comp}`):**
pullback of the Cartesian linearized strain tensor `Matrix.infinitesimalStrain (∇û)` along a
regular chart `G` gives `ε_{ij} = g_i · ε̂(G(ξ)) g_j = (1/2) (g_i · u_{,j} + g_j · u_{,i})`. -/
theorem covariantStrain_eq_half_inner_add
    {G uhat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {ξ : EuclideanSpace ℝ (Fin 3)}
    (hG : DifferentiableAt ℝ G ξ) (hu : DifferentiableAt ℝ uhat (G ξ))
    (hunit : IsUnit (Matrix.deformationMatrix G ξ)) (i j : Fin 3) :
    ofLp (vecPartialDeriv G ξ i) ⬝ᵥ
        (Matrix.infinitesimalStrain (Matrix.deformationMatrix uhat (G ξ)) *ᵥ
          ofLp (vecPartialDeriv G ξ j)) =
      (1 / 2 : ℝ) *
        (⟪vecPartialDeriv G ξ i, vecPartialDeriv (uhat ∘ G) ξ j⟫_ℝ +
          ⟪vecPartialDeriv G ξ j, vecPartialDeriv (uhat ∘ G) ξ i⟫_ℝ) := by
  have hcol : ∀ (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (ζ : EuclideanSpace ℝ (Fin 3)) (k : Fin 3),
      Matrix.deformationMatrix v ζ *ᵥ Pi.single k (1 : ℝ) =
        ofLp (vecPartialDeriv v ζ k) := fun v ζ k ↦ by
    have h1 := congrArg WithLp.ofLp
      (Matrix.deformationMatrix_mulVec v ζ (EuclideanSpace.single k (1 : ℝ)))
    rw [Matrix.toLpLin_apply] at h1
    simpa [vecPartialDeriv_def, EuclideanSpace.single] using h1
  have hchain :
      Matrix.deformationMatrix (uhat ∘ G) ξ =
        Matrix.deformationMatrix uhat (G ξ) * Matrix.deformationMatrix G ξ :=
    Matrix.deformationMatrix_comp hu hG
  have hinv :
      Matrix.deformationMatrix uhat (G ξ) =
        Matrix.deformationMatrix (uhat ∘ G) ξ * (Matrix.deformationMatrix G ξ)⁻¹ := by
    calc
      Matrix.deformationMatrix uhat (G ξ)
        = Matrix.deformationMatrix uhat (G ξ) *
            (Matrix.deformationMatrix G ξ * (Matrix.deformationMatrix G ξ)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
              Matrix.mul_one]
      _ = (Matrix.deformationMatrix uhat (G ξ) * Matrix.deformationMatrix G ξ) *
            (Matrix.deformationMatrix G ξ)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = Matrix.deformationMatrix (uhat ∘ G) ξ * (Matrix.deformationMatrix G ξ)⁻¹ := by
            rw [← hchain]
  have hmul_col : ∀ k : Fin 3,
      Matrix.deformationMatrix uhat (G ξ) *ᵥ ofLp (vecPartialDeriv G ξ k) =
        ofLp (vecPartialDeriv (uhat ∘ G) ξ k) := fun k ↦ by
    rw [hinv, ← Matrix.mulVec_mulVec]
    have hcancel :
        (Matrix.deformationMatrix G ξ)⁻¹ *ᵥ ofLp (vecPartialDeriv G ξ k) =
          Pi.single k (1 : ℝ) := by
      rw [← hcol G ξ k, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    rw [hcancel, hcol (uhat ∘ G) ξ k]
  rw [Matrix.infinitesimalStrain_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul, hmul_col j]
  have hT : ofLp (vecPartialDeriv G ξ i) ⬝ᵥ
      ((Matrix.deformationMatrix uhat (G ξ))ᵀ *ᵥ ofLp (vecPartialDeriv G ξ j)) =
      ⟪vecPartialDeriv G ξ j, vecPartialDeriv (uhat ∘ G) ξ i⟫_ℝ := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hmul_col i]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hT]
  have hdot1 : ofLp (vecPartialDeriv G ξ i) ⬝ᵥ ofLp (vecPartialDeriv (uhat ∘ G) ξ j) =
      ⟪vecPartialDeriv G ξ i, vecPartialDeriv (uhat ∘ G) ξ j⟫_ℝ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hdot1]

/-- Covariant strain component `(1/2) (g_i · u_{,j} + g_j · u_{,i})` from basis vectors `g` and
displacement derivatives `du`. -/
def covariantStrainCoeff (g du : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (⟪g i, du j⟫_ℝ + ⟪g j, du i⟫_ℝ)

theorem covariantStrainCoeff_def (g du : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    covariantStrainCoeff g du i j =
      (1 / 2 : ℝ) * (⟪g i, du j⟫_ℝ + ⟪g j, du i⟫_ℝ) := by rfl

theorem covariantStrainCoeff_comm (g du : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    covariantStrainCoeff g du i j = covariantStrainCoeff g du j i := by
  simp only [covariantStrainCoeff_def, add_comm]

/-- Contravariant volume metric tensor `[g^{ij}] = (∇Gᵀ ∇G)⁻¹` (`Article.tex:1164`). -/
def volumeContravariantMetric (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((volumeJacobian F ξ)ᵀ * volumeJacobian F ξ)⁻¹

theorem volumeContravariantMetric_def
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (ξ : EuclideanSpace ℝ (Fin 3)) :
    volumeContravariantMetric F ξ = ((volumeJacobian F ξ)ᵀ * volumeJacobian F ξ)⁻¹ := by rfl

/-- Symmetry of the volume contravariant metric `[g^{ij}]`. -/
theorem isSymm_volumeContravariantMetric
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (volumeContravariantMetric F ξ).IsSymm := by
  rw [volumeContravariantMetric_def]
  have hsym : ((volumeJacobian F ξ)ᵀ * volumeJacobian F ξ).IsSymm := by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  simpa only [Matrix.IsSymm] using hsym.inv

/-- Reissner–Mindlin displacement field `u(ξ₁, ξ₂, ξ₃) = ū(ξ₁, ξ₂) + ξ₃ θ(ξ₁, ξ₂)`
(`\eqref{eq: disp_field}`, `Article.tex:232`). -/
def rmDisplacement (u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  u (surfCoordCLM ξ) + ξ 2 • θ (surfCoordCLM ξ)

theorem rmDisplacement_def (u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    rmDisplacement u θ ξ = u (surfCoordCLM ξ) + ξ 2 • θ (surfCoordCLM ξ) := by rfl

/-- Covariant rotation component `θ_α = a_α · θ` (`Article.tex:236-239`). -/
def covariantRotationComponent (F θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) : ℝ :=
  ⟪paramTangent F p α, θ p⟫_ℝ

theorem covariantRotationComponent_def
    (F θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    covariantRotationComponent F θ p α = ⟪paramTangent F p α, θ p⟫_ℝ := by rfl

/-- Expansion `θ = ∑ θ_α a^α` of a tangent-plane rotation vector (`Article.tex:236`). -/
theorem rmRotation_eq_sum_covariant_smul_contravariantBasis
    {F θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 2)} (hnc : normalCross F p ≠ 0)
    (horth : ⟪unitNormal F p, θ p⟫_ℝ = 0) :
    θ p = ∑ α : Fin 2, covariantRotationComponent F θ p α • contravariantBasis F p α :=
  tangent_eq_sum_inner_paramTangent_smul_contravariantBasis hnc horth

/-- Surface partial derivative `v_{,α}` for `v : ℝ² → ℝ³`. -/
def surfPartialDeriv (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ v p (EuclideanSpace.single α 1)

theorem surfPartialDeriv_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    surfPartialDeriv v p α = fderiv ℝ v p (EuclideanSpace.single α 1) := by rfl

/-- Derivatives of the Reissner–Mindlin displacement field (`\eqref{eq: disp_derivatives}`):
`u_{,α} = ū_{,α} + ξ₃ θ_{,α}` and `u_{,3} = θ`. -/
theorem vecPartialDeriv_rmDisplacement
    {u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {ξ : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u (surfCoordCLM ξ)) (hθ : DifferentiableAt ℝ θ (surfCoordCLM ξ)) :
    (∀ α : Fin 2, vecPartialDeriv (rmDisplacement u θ) ξ ⟨α.1, Nat.lt_succ_of_lt α.2⟩ =
      surfPartialDeriv u (surfCoordCLM ξ) α +
        ξ 2 • surfPartialDeriv θ (surfCoordCLM ξ) α) ∧
    vecPartialDeriv (rmDisplacement u θ) ξ 2 = θ (surfCoordCLM ξ) := by
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have h1 : DifferentiableAt ℝ (fun ζ ↦ u (surfCoordCLM ζ)) ξ :=
    hu.comp ξ surfCoordCLM.differentiableAt
  have h2 : DifferentiableAt ℝ (fun ζ ↦ p2 ζ • θ (surfCoordCLM ζ)) ξ :=
    p2.differentiableAt.fun_smul (hθ.comp ξ surfCoordCLM.differentiableAt)
  have hf1 : fderiv ℝ (fun ζ ↦ u (surfCoordCLM ζ)) ξ =
      (fderiv ℝ u (surfCoordCLM ξ)).comp surfCoordCLM :=
    (hu.hasFDerivAt.comp ξ surfCoordCLM.hasFDerivAt).fderiv
  have hf2 : fderiv ℝ (fun ζ ↦ p2 ζ • θ (surfCoordCLM ζ)) ξ =
      p2 ξ • ((fderiv ℝ θ (surfCoordCLM ξ)).comp surfCoordCLM) +
        p2.smulRight (θ (surfCoordCLM ξ)) := by
    have hcomp : HasFDerivAt (fun ζ ↦ θ (surfCoordCLM ζ))
        ((fderiv ℝ θ (surfCoordCLM ξ)).comp surfCoordCLM) ξ :=
      hθ.hasFDerivAt.comp ξ surfCoordCLM.hasFDerivAt
    exact (p2.hasFDerivAt.smul hcomp).fderiv
  have hmain : ∀ k : Fin 3, vecPartialDeriv (rmDisplacement u θ) ξ k =
      fderiv ℝ u (surfCoordCLM ξ) (surfCoordCLM (EuclideanSpace.single k 1)) +
        (ξ 2 • fderiv ℝ θ (surfCoordCLM ξ) (surfCoordCLM (EuclideanSpace.single k 1)) +
          p2 (EuclideanSpace.single k 1) • θ (surfCoordCLM ξ)) := fun k ↦ by
    rw [vecPartialDeriv_def]
    change fderiv ℝ (fun ζ ↦ u (surfCoordCLM ζ) + p2 ζ • θ (surfCoordCLM ζ)) ξ
      (EuclideanSpace.single k 1) = _
    rw [fderiv_fun_add h1 h2, add_apply, hf1, hf2]
    simp [p2]
  refine ⟨fun α ↦ ?_, ?_⟩
  · fin_cases α
    · simpa [p2, EuclideanSpace.single, surfPartialDeriv_def] using hmain 0
    · simpa [p2, EuclideanSpace.single, surfPartialDeriv_def] using hmain 1
  · simpa [p2, EuclideanSpace.single] using hmain 2

/-- Membrane strain `ε̄_{αβ} = (1/2) (a_α · ū_{,β} + a_β · ū_{,α})`
(`\eqref{eq: strains_def}`). -/
def rmMembraneStrain (F u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (⟪paramTangent F p α, surfPartialDeriv u p β⟫_ℝ +
    ⟪paramTangent F p β, surfPartialDeriv u p α⟫_ℝ)

theorem rmMembraneStrain_def (F u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    rmMembraneStrain F u p α β =
      (1 / 2 : ℝ) * (⟪paramTangent F p α, surfPartialDeriv u p β⟫_ℝ +
        ⟪paramTangent F p β, surfPartialDeriv u p α⟫_ℝ) := by rfl

theorem rmMembraneStrain_comm (F u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    rmMembraneStrain F u p α β = rmMembraneStrain F u p β α := by
  simp only [rmMembraneStrain_def, add_comm]

/-- Bending strain `κ_{αβ}` (`\eqref{eq: strains_def}`, `Article.tex:272-273`). -/
def rmBendingStrain (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) : ℝ :=
  (1 / 2 : ℝ) *
    ((fderiv ℝ (fun q ↦ ⟪paramTangent F q α, θ q⟫_ℝ) p (EuclideanSpace.single β 1) +
        fderiv ℝ (fun q ↦ ⟪paramTangent F q β, θ q⟫_ℝ) p (EuclideanSpace.single α 1)) -
      (⟪paramSecondDeriv F p β α, θ p⟫_ℝ + ⟪paramSecondDeriv F p α β, θ p⟫_ℝ) +
      (⟪unitNormalDeriv F p α, surfPartialDeriv u p β⟫_ℝ +
        ⟪unitNormalDeriv F p β, surfPartialDeriv u p α⟫_ℝ))

theorem rmBendingStrain_def (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    rmBendingStrain F u θ p α β =
      (1 / 2 : ℝ) *
        ((fderiv ℝ (fun q ↦ ⟪paramTangent F q α, θ q⟫_ℝ) p (EuclideanSpace.single β 1) +
            fderiv ℝ (fun q ↦ ⟪paramTangent F q β, θ q⟫_ℝ) p (EuclideanSpace.single α 1)) -
          (⟪paramSecondDeriv F p β α, θ p⟫_ℝ + ⟪paramSecondDeriv F p α β, θ p⟫_ℝ) +
          (⟪unitNormalDeriv F p α, surfPartialDeriv u p β⟫_ℝ +
            ⟪unitNormalDeriv F p β, surfPartialDeriv u p α⟫_ℝ)) := by rfl

theorem rmBendingStrain_comm (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    rmBendingStrain F u θ p α β = rmBendingStrain F u θ p β α := by
  simp only [rmBendingStrain_def]; ring

/-- Quadratic curvature strain `χ_{αβ} = (1/2) (a_{3,α} · θ_{,β} + a_{3,β} · θ_{,α})`
(`\eqref{eq: strains_def}`). -/
def rmQuadStrain (F θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (⟪unitNormalDeriv F p α, surfPartialDeriv θ p β⟫_ℝ +
    ⟪unitNormalDeriv F p β, surfPartialDeriv θ p α⟫_ℝ)

theorem rmQuadStrain_def (F θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    rmQuadStrain F θ p α β =
      (1 / 2 : ℝ) * (⟪unitNormalDeriv F p α, surfPartialDeriv θ p β⟫_ℝ +
        ⟪unitNormalDeriv F p β, surfPartialDeriv θ p α⟫_ℝ) := by rfl

theorem rmQuadStrain_comm (F θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    rmQuadStrain F θ p α β = rmQuadStrain F θ p β α := by
  simp only [rmQuadStrain_def, add_comm]

/-- Linearized first-order in-plane strain `ε̄_{αβ} + ξ₃ κ_{αβ}` (dropping `ξ₃² χ_{αβ}`). -/
def rmLinearMembraneStrain (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) (α β : Fin 2) : ℝ :=
  rmMembraneStrain F u (surfCoordCLM ξ) α β + ξ 2 * rmBendingStrain F u θ (surfCoordCLM ξ) α β

theorem rmLinearMembraneStrain_def (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) (α β : Fin 2) :
    rmLinearMembraneStrain F u θ ξ α β =
      rmMembraneStrain F u (surfCoordCLM ξ) α β +
        ξ 2 * rmBendingStrain F u θ (surfCoordCLM ξ) α β := by rfl

/-- Transverse shear strain `γ_α = a₃ · ū_{,α} + θ_α` (`\eqref{eq: strains_def}`). -/
def rmShearStrain (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) : ℝ :=
  ⟪unitNormal F p, surfPartialDeriv u p α⟫_ℝ + ⟪paramTangent F p α, θ p⟫_ℝ

theorem rmShearStrain_def (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    rmShearStrain F u θ p α =
      ⟪unitNormal F p, surfPartialDeriv u p α⟫_ℝ + ⟪paramTangent F p α, θ p⟫_ℝ := by rfl

private lemma fderiv_inner_eq_add
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q ↦ ⟪f q, g q⟫_ℝ) p v =
      ⟪fderiv ℝ f p v, g p⟫_ℝ + ⟪f p, fderiv ℝ g p v⟫_ℝ := by
  have hd := (hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv
  have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L v) hd
  simpa [fderivInnerCLM_apply, add_comm] using hv

/-- **Reissner–Mindlin covariant strain reduction (`\eqref{eq: linearized_strains}`,
`Article.tex:259-283`):** under the kinematic orthogonality condition `a₃ · θ = 0` near `p`,
the covariant strain tensor decomposes as `ε_{αβ} = ε̄_{αβ} + ξ₃ κ_{αβ} + ξ₃² χ_{αβ}`,
`ε_{3α} = γ_α / 2`, and `ε_{33} = 0`. -/
theorem rmCovariantStrain_reduction
    {F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {ξ : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (surfCoordCLM ξ)) (hnc : normalCross F (surfCoordCLM ξ) ≠ 0)
    (hu : DifferentiableAt ℝ u (surfCoordCLM ξ)) (hθ : DifferentiableAt ℝ θ (surfCoordCLM ξ))
    (horth : ∀ᶠ q in 𝓝 (surfCoordCLM ξ), ⟪unitNormal F q, θ q⟫_ℝ = 0) :
    let p := surfCoordCLM ξ
    let g := volumeCovariantBasis F ξ
    let du := vecPartialDeriv (rmDisplacement u θ) ξ
    (∀ α β : Fin 2,
      covariantStrainCoeff g du ⟨α.1, Nat.lt_succ_of_lt α.2⟩ ⟨β.1, Nat.lt_succ_of_lt β.2⟩ =
        rmMembraneStrain F u p α β + ξ 2 * rmBendingStrain F u θ p α β +
          (ξ 2) ^ 2 * rmQuadStrain F θ p α β) ∧
    (∀ α : Fin 2,
      covariantStrainCoeff g du 2 ⟨α.1, Nat.lt_succ_of_lt α.2⟩ =
        rmShearStrain F u θ p α / 2) ∧
    covariantStrainCoeff g du 2 2 = 0 := by
  intro p g du
  have hdu := vecPartialDeriv_rmDisplacement (u := u) (θ := θ) (ξ := ξ) hu hθ
  have hN_diff : DifferentiableAt ℝ (unitNormal F) p := differentiableAt_unitNormal hF hnc
  have hT_diff : ∀ α : Fin 2, DifferentiableAt ℝ (fun q ↦ paramTangent F q α) p := fun α ↦ by
    simpa only [paramTangent_def] using
      (hF.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single α 1)).differentiableAt
  have hθ_deriv : ∀ α β : Fin 2,
      ⟪paramTangent F p α, surfPartialDeriv θ p β⟫_ℝ =
        fderiv ℝ (fun q ↦ ⟪paramTangent F q α, θ q⟫_ℝ) p (EuclideanSpace.single β 1) -
          ⟪paramSecondDeriv F p β α, θ p⟫_ℝ := fun α β ↦ by
    have heq := fderiv_inner_eq_add (hT_diff α) hθ (EuclideanSpace.single β 1)
    change fderiv ℝ (fun q ↦ ⟪paramTangent F q α, θ q⟫_ℝ) p (EuclideanSpace.single β 1) =
      ⟪paramSecondDeriv F p β α, θ p⟫_ℝ + ⟪paramTangent F p α, surfPartialDeriv θ p β⟫_ℝ at heq
    linarith
  have hN_orth_deriv : ∀ α : Fin 2,
      ⟪unitNormalDeriv F p α, θ p⟫_ℝ + ⟪unitNormal F p, surfPartialDeriv θ p α⟫_ℝ = 0 :=
    fun α ↦ by
      have horth_eq : (fun q ↦ ⟪unitNormal F q, θ q⟫_ℝ) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := horth
      have hconst : fderiv ℝ (fun q ↦ ⟪unitNormal F q, θ q⟫_ℝ) p = 0 := by
        rw [horth_eq.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single α 1)) hconst
      rw [fderiv_inner_eq_add hN_diff hθ (EuclideanSpace.single α 1),
        zero_apply] at h0
      simpa [unitNormalDeriv_def, surfPartialDeriv_def] using h0
  have h0_orth : ⟪unitNormal F p, θ p⟫_ℝ = 0 := horth.self_of_nhds
  have hg2 : g 2 = unitNormal F p := volumeCovariantBasis_two F ξ
  refine ⟨fun α β ↦ ?_, fun α ↦ ?_, ?_⟩
  · have hα := hdu.1 α
    have hβ := hdu.1 β
    have hgα : g ⟨α.1, Nat.lt_succ_of_lt α.2⟩ =
        paramTangent F p α + ξ 2 • unitNormalDeriv F p α := by
      fin_cases α <;> simp [g, p]
    have hgβ : g ⟨β.1, Nat.lt_succ_of_lt β.2⟩ =
        paramTangent F p β + ξ 2 • unitNormalDeriv F p β := by
      fin_cases β <;> simp [g, p]
    rw [covariantStrainCoeff_def, hgα, hgβ]
    dsimp only [du]
    rw [hα, hβ]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      rmMembraneStrain_def, rmBendingStrain_def, rmQuadStrain_def]
    rw [hθ_deriv α β, hθ_deriv β α]
    ring
  · have hα := hdu.1 α
    have hgα : g ⟨α.1, Nat.lt_succ_of_lt α.2⟩ =
        paramTangent F p α + ξ 2 • unitNormalDeriv F p α := by
      fin_cases α <;> simp [g, p]
    rw [covariantStrainCoeff_def, hg2, hgα]
    dsimp only [du]
    rw [hα, hdu.2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      rmShearStrain_def]
    have hzero := hN_orth_deriv α
    dsimp only [p] at hzero ⊢
    linear_combination (ξ 2 / 2) * hzero
  · rw [covariantStrainCoeff_def, hg2]
    dsimp only [du]
    rw [hdu.2]
    rw [h0_orth]; ring

end StrainKinematics

end Papers.arxiv_2509_00522
