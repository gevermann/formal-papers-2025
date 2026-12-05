module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, S. M.
   Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
   strain-limiting material", arXiv:2508.07175, https://arxiv.org/abs/2508.07175. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, and
S. M. Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
strain-limiting material", arXiv:2508.07175 (v1), https://arxiv.org/abs/2508.07175. Original paper
copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2508_07175/README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Continuum Kinematics, Saint-Venant Compatibility, and Symmetric Tensor Space

This module formalizes the continuum-mechanical kinematics, two-dimensional Saint-Venant strain
compatibility, the Frobenius Hilbert space of symmetric second-order tensors, the Kelvin–Mandel
isometric coordinate equivalence, rank-one structural fiber tensors, and orthogonal tensor
conjugation for `arXiv:2508.07175v1`.

## Main declarations

- **Kinematics and small-strain linearization**:
  `Papers.arxiv_2508_07175.deformedPosition`,
  `Papers.arxiv_2508_07175.displacement_deformedPosition`,
  `Papers.arxiv_2508_07175.deformationMatrix_deformedPosition`,
  `Papers.arxiv_2508_07175.linearizedStrainField`,
  `Papers.arxiv_2508_07175.norm_greenStVenant_one_add_sub_infinitesimalStrain_le`,
  `Papers.arxiv_2508_07175.norm_greenStVenant_deformedPosition_sub_linearizedStrainField_le`.
- **Planar Saint-Venant compatibility**:
  `Papers.arxiv_2508_07175.planarPartial`,
  `Papers.arxiv_2508_07175.planarSaintVenantCompat`,
  `Papers.arxiv_2508_07175.planarSaintVenantCompat_linearizedStrainField_eq_zero`,
  `Papers.arxiv_2508_07175.incompatibleStrainWitness`,
  `Papers.arxiv_2508_07175.planarSaintVenantCompat_incompatibleStrainWitness`,
  `Papers.arxiv_2508_07175.not_exists_contDiff_two_linearizedStrainField_eq_incompatible`.
- **Symmetric tensor Hilbert space and structural fiber tensors**:
  `Papers.arxiv_2508_07175.symmSubmodule`, `Papers.arxiv_2508_07175.SymmTensor`,
  `Papers.arxiv_2508_07175.Sym2Tensor`, `Papers.arxiv_2508_07175.mkSymm`,
  `Papers.arxiv_2508_07175.symmTrace`, `Papers.arxiv_2508_07175.symmTraceL`,
  `Papers.arxiv_2508_07175.oneSymm`, `Papers.arxiv_2508_07175.strainToSymm`,
  `Papers.arxiv_2508_07175.inner_symmTensor_eq_sum`,
  `Papers.arxiv_2508_07175.norm_symmTensor_eq_sqrt_inner`,
  `Papers.arxiv_2508_07175.mandelEquiv2D`, `Papers.arxiv_2508_07175.finrank_sym2Tensor`,
  `Papers.arxiv_2508_07175.fiberTensor1`, `Papers.arxiv_2508_07175.fiberTensor2`,
  `Papers.arxiv_2508_07175.conjSymm`, `Papers.arxiv_2508_07175.rot90Orthogonal`,
  `Papers.arxiv_2508_07175.conjSymm_rot90Orthogonal_fiberTensor1`.

## Source correspondence

- `compression_draft.tex` (`arXiv:2508.07175v1`):
  - Section 2 (`\label{math_formulation}`, lines 205–221): deformed configuration
    `x(X) = X + u(X)`, deformation gradient `F = I + ∇u`, linearized strain tensor
    `ε = (1/2)(∇u + ∇uᵀ)`, small-strain quadratic remainder bound, and the Frobenius inner product
    `⟨A, B⟩ = ∑_{i,j} A_{ij} B_{ij}` and norm `‖A‖ = √⟨A, A⟩` on `Sym(ℝ^{2×2})`.
  - Section 2.1 (line 242): planar Saint-Venant compatibility condition `curl curl ε = 0`.
  - Sections 5.2–5.3 (lines 584–586, 632–634): structural rank-one fiber orientation tensors
    `M₁ = e₁ ⊗ e₁` (`fiberTensor1`) and `M₂ = e₂ ⊗ e₂` (`fiberTensor2`).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2508_07175

/-! ### Continuum Kinematics and Small-Strain Linearization -/

section Kinematics

/-- Deformed configuration `X ↦ X + u X` associated with a displacement field `u : E → E`. -/
def deformedPosition {E : Type*} [Add E] (u : E → E) (X : E) : E := X + u X

theorem deformedPosition_def {E : Type*} [Add E] (u : E → E) :
    deformedPosition u = fun X ↦ X + u X := by rfl

@[simp, grind =] theorem deformedPosition_apply {E : Type*} [Add E] (u : E → E) (X : E) :
    deformedPosition u X = X + u X := by rfl

@[simp, grind =] theorem displacement_deformedPosition_eq {E : Type*} [AddCommGroup E] (u : E → E) :
    Continuum.displacement (deformedPosition u) = u := by
  ext X; rw [Continuum.displacement_apply, deformedPosition_apply, add_sub_cancel_left]

/-- Pointwise identity `Continuum.displacement (deformedPosition u) X = u X`. -/
theorem displacement_deformedPosition {E : Type*} [AddCommGroup E] (u : E → E) (X : E) :
    Continuum.displacement (deformedPosition u) X = u X := by simp

section EuclideanKinematics

variable {d : ℕ}

@[simp, grind =] theorem displacementMatrix_deformedPosition
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) :
    Matrix.displacementMatrix (deformedPosition u) X = Matrix.deformationMatrix u X := by
  rw [Matrix.displacementMatrix_def, displacement_deformedPosition_eq]

/-- For `u` differentiable at `X`, the deformation gradient of `deformedPosition u` satisfies
`F = I + ∇u`. -/
theorem deformationMatrix_deformedPosition
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {X : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u X) :
    Matrix.deformationMatrix (deformedPosition u) X =
      1 + Matrix.displacementMatrix (deformedPosition u) X :=
  Matrix.deformationMatrix_eq_add_one (differentiableAt_id.add hu)

/-- Entry `(i, j)` of `Matrix.deformationMatrix u X` equals the `i`-th coordinate of
`fderiv ℝ u X (EuclideanSpace.single j 1)`. -/
theorem deformationMatrix_apply_eq_fderiv
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Matrix.deformationMatrix u X i j = (fderiv ℝ u X (EuclideanSpace.single j (1 : ℝ))) i := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
    (Matrix.deformationMatrix_mulVec u X (EuclideanSpace.single j (1 : ℝ)))
  have hlhs := congrFun (Matrix.ofLp_toLpLin 2 2 (Matrix.deformationMatrix u X)
    (EuclideanSpace.single j (1 : ℝ))) i
  rw [← h, hlhs, Matrix.toLin'_apply]; simp [Matrix.mulVec, dotProduct]

/-- Linearized symmetric strain field `ε(u)(X) = (1/2)(∇u(X) + ∇u(X)ᵀ)` on `ℝᵈ`. -/
noncomputable def linearizedStrainField
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.infinitesimalStrain (Matrix.displacementMatrix (deformedPosition u) X)

theorem linearizedStrainField_def
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) :
    linearizedStrainField u X =
      Matrix.infinitesimalStrain (Matrix.displacementMatrix (deformedPosition u) X) := by rfl

/-- Symmetry `(linearizedStrainField u X).IsSymm` of the linearized strain field. -/
theorem isSymm_linearizedStrainField
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) :
    (linearizedStrainField u X).IsSymm := Matrix.isSymm_infinitesimalStrain _

/-- Agreement of `linearizedStrainField u X` with `(1/2) • (J + Jᵀ)` for Euclidean Jacobian `J`. -/
theorem linearizedStrainField_eq_half_add_transpose
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) :
    linearizedStrainField u X =
      (1 / 2 : ℝ) • (Matrix.deformationMatrix u X + (Matrix.deformationMatrix u X)ᵀ) := by
  rw [linearizedStrainField_def, displacementMatrix_deformedPosition,
    Matrix.infinitesimalStrain_def]

/-- If `u` has Euclidean Jacobian `J` at `X`, `linearizedStrainField u X = (1/2) • (J + Jᵀ)`. -/
theorem linearizedStrainField_of_hasFDerivAt
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : Matrix (Fin d) (Fin d) ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hu : HasFDerivAt u (Matrix.toEuclideanCLM (𝕜 := ℝ) J) X) :
    linearizedStrainField u X = (1 / 2 : ℝ) • (J + Jᵀ) := by
  rw [linearizedStrainField_eq_half_add_transpose, Matrix.deformationMatrix_eq_of_hasFDerivAt hu]

@[simp, grind =] theorem linearizedStrainField_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    linearizedStrainField u X i j =
      (1 / 2 : ℝ) * ((fderiv ℝ u X (EuclideanSpace.single j (1 : ℝ))) i +
        (fderiv ℝ u X (EuclideanSpace.single i (1 : ℝ))) j) := by
  rw [linearizedStrainField_def, displacementMatrix_deformedPosition,
    Matrix.infinitesimalStrain_apply, deformationMatrix_apply_eq_fderiv,
    deformationMatrix_apply_eq_fderiv]

/-- Frobenius-norm quadratic small-strain bound `‖greenStVenant (1 + J) - infinitesimalStrain J‖ ≤
(1 / 2) * ‖J‖²`. -/
theorem norm_greenStVenant_one_add_sub_infinitesimalStrain_le (J : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.greenStVenant (1 + J) - Matrix.infinitesimalStrain J‖ ≤ (1 / 2 : ℝ) * ‖J‖ ^ 2 :=
  Matrix.frobenius_norm_greenStVenant_sub_infinitesimalStrain_le J

/-- Pointwise quadratic small-strain bound between the Green–St. Venant strain of
`deformedPosition u` and `linearizedStrainField u`. -/
theorem norm_greenStVenant_deformedPosition_sub_linearizedStrainField_le
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {X : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u X) :
    ‖Matrix.greenStVenant (Matrix.deformationMatrix (deformedPosition u) X) -
        linearizedStrainField u X‖ ≤
      (1 / 2 : ℝ) * ‖Matrix.displacementMatrix (deformedPosition u) X‖ ^ 2 := by
  rw [deformationMatrix_deformedPosition hu, linearizedStrainField_def]
  exact Matrix.frobenius_norm_greenStVenant_sub_infinitesimalStrain_le _

end EuclideanKinematics
end Kinematics

/-! ### Planar Saint-Venant Strain Compatibility -/

section PlanarSaintVenant

/-- Directional partial derivative `∂_i f(X)` along `EuclideanSpace.single i 1` on `ℝ²`. -/
noncomputable def planarPartial (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) : ℝ := fderiv ℝ f X (EuclideanSpace.single i (1 : ℝ))

theorem planarPartial_def (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarPartial i f = fun X ↦ fderiv ℝ f X (EuclideanSpace.single i (1 : ℝ)) := by rfl

@[simp, grind =] theorem planarPartial_apply (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) :
    planarPartial i f X = fderiv ℝ f X (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Two-dimensional Saint-Venant scalar compatibility operator `curl curl ε` at `X ∈ ℝ²`,
given by `∂₁∂₁ ε₀₀ + ∂₀∂₀ ε₁₁ - 2 ∂₀∂₁ ε₀₁`. -/
noncomputable def planarSaintVenantCompat
    (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarPartial 1 (planarPartial 1 (fun Y ↦ ε Y 0 0)) X +
    planarPartial 0 (planarPartial 0 (fun Y ↦ ε Y 1 1)) X -
    2 * planarPartial 0 (planarPartial 1 (fun Y ↦ ε Y 0 1)) X

theorem planarSaintVenantCompat_def
    (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    planarSaintVenantCompat ε X =
      planarPartial 1 (planarPartial 1 (fun Y ↦ ε Y 0 0)) X +
        planarPartial 0 (planarPartial 0 (fun Y ↦ ε Y 1 1)) X -
        2 * planarPartial 0 (planarPartial 1 (fun Y ↦ ε Y 0 1)) X := by rfl

@[simp, grind =] theorem planarSaintVenantCompat_apply
    (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    planarSaintVenantCompat ε X =
      planarPartial 1 (planarPartial 1 (fun Y ↦ ε Y 0 0)) X +
        planarPartial 0 (planarPartial 0 (fun Y ↦ ε Y 1 1)) X -
        2 * planarPartial 0 (planarPartial 1 (fun Y ↦ ε Y 0 1)) X := by rfl

private lemma fderiv_eval_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → E →L[ℝ] F} {X v w : E}
    (hg : DifferentiableAt ℝ g X) : fderiv ℝ (fun Y ↦ g Y w) X v = fderiv ℝ g X v w := by
  let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F w
  have hcomp : HasFDerivAt (fun Y ↦ g Y w) (ev.comp (fderiv ℝ g X)) X :=
    ev.hasFDerivAt.comp X hg.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] F ↦ L v) hcomp.fderiv

private lemma third_fderiv_comm_12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {X v₁ v₂ v₃ : E} (hf : ContDiffAt ℝ 3 f X) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) X v₁ v₂ v₃ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) X v₂ v₁ v₃ := by
  have hf' : ContDiffAt ℝ 2 (fderiv ℝ f) X := hf.fderiv_right (m := 2) (by norm_num)
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v₃) ((hf'.isSymmSndFDerivAt (by simp)).eq v₁ v₂)

private lemma third_fderiv_comm_23 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {X v₁ v₂ v₃ : E} (hf : ContDiffAt ℝ 3 f X) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) X v₁ v₂ v₃ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) X v₁ v₃ v₂ := by
  have hf' : ContDiffAt ℝ 2 (fderiv ℝ f) X := hf.fderiv_right (m := 2) (by norm_num)
  have hf'' : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) X :=
    (hf'.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_ev : (fun Y ↦ fderiv ℝ (fderiv ℝ f) Y v₂ v₃) =ᶠ[nhds X]
      (fun Y ↦ fderiv ℝ (fderiv ℝ f) Y v₃ v₂) := by
    filter_upwards [hf.eventually (by simp)] with Y hY
    exact ((hY.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp)).eq v₂ v₃
  have heval (a b : E) : fderiv ℝ (fun Y ↦ fderiv ℝ (fderiv ℝ f) Y a b) X v₁ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) X v₁ a b := by
    let eva : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ _ a
    have h1 : DifferentiableAt ℝ (fun Y ↦ fderiv ℝ (fderiv ℝ f) Y a) X :=
      (eva.hasFDerivAt.comp X hf''.hasFDerivAt).differentiableAt
    rw [fderiv_eval_eq h1]; exact congrArg (fun L : E →L[ℝ] ℝ ↦ L b) (fderiv_eval_eq hf'')
  rw [← heval v₂ v₃, ← heval v₃ v₂, Filter.EventuallyEq.fderiv_eq h_ev]

private lemma planarPartial_two_eq_third_fderiv
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {X : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 3 f X) (i j k : Fin 2) :
    planarPartial i (planarPartial j (fun Y ↦ fderiv ℝ f Y (EuclideanSpace.single k 1))) X =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) X (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
  let ek := EuclideanSpace.single k (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  have hf' : ContDiffAt ℝ 2 (fderiv ℝ f) X := hf.fderiv_right (m := 2) (by norm_num)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) X :=
    (hf'.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1_ev : planarPartial j (fun Y ↦ fderiv ℝ f Y ek) =ᶠ[nhds X]
      fun Y ↦ fderiv ℝ (fderiv ℝ f) Y ej ek := by
    filter_upwards [hf'.eventually (by simp)] with Y hY
    rw [planarPartial_apply]; exact fderiv_eval_eq (hY.differentiableAt two_ne_zero)
  let evj : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ _ ej
  have hdiff_ej : DifferentiableAt ℝ (fun Y ↦ fderiv ℝ (fderiv ℝ f) Y ej) X :=
    (evj.hasFDerivAt.comp X hdiff2.hasFDerivAt).differentiableAt
  rw [planarPartial_apply, Filter.EventuallyEq.fderiv_eq h1_ev, fderiv_eval_eq hdiff_ej]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L ek) (fderiv_eval_eq hdiff2)

private lemma coord_fderiv_eq {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X v : EuclideanSpace ℝ (Fin d)) (i : Fin d) (hu : DifferentiableAt ℝ u X) :
    (fderiv ℝ u X v) i = fderiv ℝ (fun Y ↦ u Y i) X v := by
  let pi_i := EuclideanSpace.proj (𝕜 := ℝ) i
  have hcomp : HasFDerivAt (fun Y ↦ u Y i) (pi_i.comp (fderiv ℝ u X)) X :=
    pi_i.hasFDerivAt.comp X hu.hasFDerivAt
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) hcomp.fderiv).symm

private lemma planarPartial_congr_nhds (i : Fin 2) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {X : EuclideanSpace ℝ (Fin 2)} (h : f =ᶠ[nhds X] g) :
    planarPartial i f =ᶠ[nhds X] planarPartial i g := by
  filter_upwards [h.eventually_nhds] with Y hY
  rw [planarPartial_apply, planarPartial_apply, Filter.EventuallyEq.fderiv_eq hY]

private lemma planarPartial_half_add (i : Fin 2) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {X : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f X)
    (hg : DifferentiableAt ℝ g X) :
    planarPartial i (fun Y ↦ (1 / 2 : ℝ) * (f Y + g Y)) X =
      (1 / 2 : ℝ) * (planarPartial i f X + planarPartial i g X) := by
  have h : HasFDerivAt (fun Y ↦ (1 / 2 : ℝ) * (f Y + g Y))
      ((1 / 2 : ℝ) • (fderiv ℝ f X + fderiv ℝ g X)) X :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).const_mul (1 / 2 : ℝ)
  rw [planarPartial_apply, h.fderiv]; simp [planarPartial_apply]; ring

/-- Every `C³` planar displacement field `u` at `X` satisfies the Saint-Venant strain compatibility
identity `planarSaintVenantCompat (linearizedStrainField u) X = 0` via symmetry of higher Fréchet
derivatives. -/
theorem planarSaintVenantCompat_linearizedStrainField_eq_zero
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {X : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 3 u X) :
    planarSaintVenantCompat (linearizedStrainField u) X = 0 := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun Y ↦ u Y 0
  let u₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun Y ↦ u Y 1
  have hu₀ : ContDiffAt ℝ 3 u₀ X :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp X hu
  have hu₁ : ContDiffAt ℝ 3 u₁ X :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp X hu
  have hev_diff : ∀ᶠ Y in nhds X, DifferentiableAt ℝ u Y := by
    filter_upwards [hu.eventually (by simp)] with Y hY; exact hY.differentiableAt (by norm_num)
  have hε00 : (fun Y ↦ linearizedStrainField u Y 0 0) =ᶠ[nhds X]
      fun Y ↦ fderiv ℝ u₀ Y (EuclideanSpace.single 0 1) := by
    filter_upwards [hev_diff] with Y hY
    rw [linearizedStrainField_apply, coord_fderiv_eq u Y _ 0 hY]; ring
  have hε11 : (fun Y ↦ linearizedStrainField u Y 1 1) =ᶠ[nhds X]
      fun Y ↦ fderiv ℝ u₁ Y (EuclideanSpace.single 1 1) := by
    filter_upwards [hev_diff] with Y hY
    rw [linearizedStrainField_apply, coord_fderiv_eq u Y _ 1 hY]; ring
  have hε01 : (fun Y ↦ linearizedStrainField u Y 0 1) =ᶠ[nhds X]
      fun Y ↦ (1 / 2 : ℝ) * (fderiv ℝ u₀ Y (EuclideanSpace.single 1 1) +
        fderiv ℝ u₁ Y (EuclideanSpace.single 0 1)) := by
    filter_upwards [hev_diff] with Y hY
    rw [linearizedStrainField_apply, coord_fderiv_eq u Y _ 0 hY, coord_fderiv_eq u Y _ 1 hY]
  have ht1 : planarPartial 1 (planarPartial 1 (fun Y ↦ linearizedStrainField u Y 0 0)) X =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u₀)) X (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
    rw [(planarPartial_congr_nhds 1 (planarPartial_congr_nhds 1 hε00)).eq_of_nhds]
    exact planarPartial_two_eq_third_fderiv hu₀ 1 1 0
  have ht2 : planarPartial 0 (planarPartial 0 (fun Y ↦ linearizedStrainField u Y 1 1)) X =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) X (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    rw [(planarPartial_congr_nhds 0 (planarPartial_congr_nhds 0 hε11)).eq_of_nhds]
    exact planarPartial_two_eq_third_fderiv hu₁ 0 0 1
  let ev0 : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)
  let ev1 : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)
  have hp1_01 : planarPartial 1 (fun Y ↦ linearizedStrainField u Y 0 1) =ᶠ[nhds X]
      fun Y ↦ (1 / 2 : ℝ) *
        (planarPartial 1 (fun Z ↦ fderiv ℝ u₀ Z (EuclideanSpace.single 1 1)) Y +
          planarPartial 1 (fun Z ↦ fderiv ℝ u₁ Z (EuclideanSpace.single 0 1)) Y) := by
    filter_upwards [planarPartial_congr_nhds 1 hε01, hu₀.eventually (by simp),
      hu₁.eventually (by simp)] with Y hY hY0 hY1
    have hd0 : DifferentiableAt ℝ (fun Z ↦ fderiv ℝ u₀ Z (EuclideanSpace.single 1 1)) Y :=
      (ev0.hasFDerivAt.comp Y ((hY0.fderiv_right (m := 2) (by norm_num)).differentiableAt
        two_ne_zero).hasFDerivAt).differentiableAt
    have hd1 : DifferentiableAt ℝ (fun Z ↦ fderiv ℝ u₁ Z (EuclideanSpace.single 0 1)) Y :=
      (ev1.hasFDerivAt.comp Y ((hY1.fderiv_right (m := 2) (by norm_num)).differentiableAt
        two_ne_zero).hasFDerivAt).differentiableAt
    rw [hY, planarPartial_half_add 1 hd0 hd1]
  have ht3 : planarPartial 0 (planarPartial 1 (fun Y ↦ linearizedStrainField u Y 0 1)) X =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u₀)) X (EuclideanSpace.single 0 1)
            (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
          fderiv ℝ (fderiv ℝ (fderiv ℝ u₁)) X (EuclideanSpace.single 0 1)
            (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)) := by
    have hc0 : ContDiffAt ℝ 2 (fun Z ↦ fderiv ℝ u₀ Z (EuclideanSpace.single 1 1)) X :=
      ev0.contDiff.contDiffAt.comp X (hu₀.fderiv_right (m := 2) (by norm_num))
    have hc1 : ContDiffAt ℝ 2 (fun Z ↦ fderiv ℝ u₁ Z (EuclideanSpace.single 0 1)) X :=
      ev1.contDiff.contDiffAt.comp X (hu₁.fderiv_right (m := 2) (by norm_num))
    have hd0 : DifferentiableAt ℝ
        (planarPartial 1 (fun Z ↦ fderiv ℝ u₀ Z (EuclideanSpace.single 1 1))) X :=
      (ev0.contDiff.contDiffAt.comp X (hc0.fderiv_right (m := 1) (by norm_num))).differentiableAt
        one_ne_zero
    have hd1 : DifferentiableAt ℝ
        (planarPartial 1 (fun Z ↦ fderiv ℝ u₁ Z (EuclideanSpace.single 0 1))) X :=
      (ev0.contDiff.contDiffAt.comp X (hc1.fderiv_right (m := 1) (by norm_num))).differentiableAt
        one_ne_zero
    rw [(planarPartial_congr_nhds 0 hp1_01).eq_of_nhds, planarPartial_half_add 0 hd0 hd1,
      planarPartial_two_eq_third_fderiv hu₀ 0 1 1, planarPartial_two_eq_third_fderiv hu₁ 0 1 0]
  have hc0 : fderiv ℝ (fderiv ℝ (fderiv ℝ u₀)) X (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u₀)) X (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
    rw [third_fderiv_comm_12 hu₀, third_fderiv_comm_23 hu₀]
  have hc1 := third_fderiv_comm_23 hu₁ (v₁ := EuclideanSpace.single 0 1)
    (v₂ := EuclideanSpace.single 1 1) (v₃ := EuclideanSpace.single 0 1)
  rw [planarSaintVenantCompat_apply, ht1, ht2, ht3, hc0, hc1]; ring

/-- Global Saint-Venant compatibility for `C³` planar displacement fields. -/
theorem planarSaintVenantCompat_linearizedStrainField_of_contDiff
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiff ℝ 3 u) (X : EuclideanSpace ℝ (Fin 2)) :
    planarSaintVenantCompat (linearizedStrainField u) X = 0 :=
  planarSaintVenantCompat_linearizedStrainField_eq_zero hu.contDiffAt

/-- Smooth symmetric planar tensor field `X ↦ diag(X₁², 0)` violating Saint-Venant compatibility.
-/
def incompatibleStrainWitness (X : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![X 1 ^ 2, 0], ![0, 0]]

theorem incompatibleStrainWitness_def (X : EuclideanSpace ℝ (Fin 2)) :
    incompatibleStrainWitness X = Matrix.of ![![X 1 ^ 2, 0], ![0, 0]] := by rfl

@[simp, grind =] theorem incompatibleStrainWitness_apply (X : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) : incompatibleStrainWitness X i j = Matrix.of ![![X 1 ^ 2, 0], ![0, 0]] i j := by
  rfl

/-- `incompatibleStrainWitness X` is symmetric at every point `X ∈ ℝ²`. -/
theorem isSymm_incompatibleStrainWitness (X : EuclideanSpace ℝ (Fin 2)) :
    (incompatibleStrainWitness X).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `incompatibleStrainWitness` has constant Saint-Venant incompatibility `2 ≠ 0` everywhere. -/
@[grind =] theorem planarSaintVenantCompat_incompatibleStrainWitness
    (X : EuclideanSpace ℝ (Fin 2)) : planarSaintVenantCompat incompatibleStrainWitness X = 2 := by
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hp1_e1 : p₁ (EuclideanSpace.single 1 (1 : ℝ)) = 1 := by simp [p₁]
  have hd1 (Y : EuclideanSpace ℝ (Fin 2)) :
      planarPartial 1 (fun Z : EuclideanSpace ℝ (Fin 2) ↦ Z 1 ^ 2) Y = 2 * Y 1 := by
    have hsq : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 2) ↦ (p₁ Z) ^ 2)
        ((2 * p₁ Y) • p₁) Y := by simpa using (p₁.hasFDerivAt (x := Y)).pow 2
    rw [planarPartial_apply]
    change fderiv ℝ (fun Z : EuclideanSpace ℝ (Fin 2) ↦ (p₁ Z) ^ 2) Y
        (EuclideanSpace.single 1 1) = 2 * p₁ Y
    rw [hsq.fderiv]; simp [hp1_e1]
  have hd2 : planarPartial 1 (fun Y : EuclideanSpace ℝ (Fin 2) ↦ 2 * Y 1) X = 2 := by
    have hlin : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) * p₁ Y)
        ((2 : ℝ) • p₁) X := (p₁.hasFDerivAt (x := X)).const_mul 2
    rw [planarPartial_apply]
    change fderiv ℝ (fun Y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) * p₁ Y) X
        (EuclideanSpace.single 1 1) = 2
    rw [hlin.fderiv]; simp [hp1_e1]
  have hzero (i : Fin 2) :
      planarPartial i (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    ext Y; simp [planarPartial_apply]
  simp only [planarSaintVenantCompat_apply, incompatibleStrainWitness_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [funext hd1, hd2, hzero 0, hzero 0, hzero 1, hzero 0]; ring

/-- No `C²` planar displacement field on `ℝ²` realizes `incompatibleStrainWitness`. -/
theorem not_exists_contDiff_two_linearizedStrainField_eq_incompatible :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 2 u ∧ linearizedStrainField u = incompatibleStrainWitness := by
  rintro ⟨u, hu, hε⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun Y ↦ u Y 0
  let u₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun Y ↦ u Y 1
  have hu₀ : ContDiff ℝ 2 u₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hu
  have hu₁ : ContDiff ℝ 2 u₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hu
  have hdiff (Y : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ u Y :=
    hu.contDiffAt.differentiableAt two_ne_zero
  have h00 (Y : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ u₀ Y e₀ = Y 1 ^ 2 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (congrFun hε Y)
    rw [linearizedStrainField_apply, coord_fderiv_eq u Y e₀ 0 (hdiff Y)] at h
    simp only [incompatibleStrainWitness_apply, Matrix.of_apply, Matrix.cons_val_zero] at h
    linarith
  have h11 (Y : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ u₁ Y e₁ = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) (congrFun hε Y)
    rw [linearizedStrainField_apply, coord_fderiv_eq u Y e₁ 1 (hdiff Y)] at h
    simp only [incompatibleStrainWitness_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    linarith
  have h01 (Y : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ u₁ Y e₀ = -fderiv ℝ u₀ Y e₁ := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (congrFun hε Y)
    rw [linearizedStrainField_apply, coord_fderiv_eq u Y e₁ 0 (hdiff Y),
      coord_fderiv_eq u Y e₀ 1 (hdiff Y)] at h
    simp only [incompatibleStrainWitness_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    linarith
  have hd_u1_y (Y : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (fun Z ↦ fderiv ℝ u₁ Z e₀) Y e₁ = 0 := by
    have hdiff1 : DifferentiableAt ℝ (fderiv ℝ u₁) Y :=
      (hu₁.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [fderiv_eval_eq hdiff1, (hu₁.contDiffAt.isSymmSndFDerivAt (by simp)).eq e₁ e₀,
      ← fderiv_eval_eq hdiff1, funext h11]; simp
  have hd_u1_x (Y : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun Z ↦ fderiv ℝ u₁ Z e₀) Y e₀ = -2 * Y 1 := by
    have hdiff0 : DifferentiableAt ℝ (fderiv ℝ u₀) Y :=
      (hu₀.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e₁
    have hd_e1 : DifferentiableAt ℝ (fun Z ↦ fderiv ℝ u₀ Z e₁) Y :=
      (ev.hasFDerivAt.comp Y hdiff0.hasFDerivAt).differentiableAt
    have hneg : fderiv ℝ (fun Z ↦ -fderiv ℝ u₀ Z e₁) Y e₀ =
        -(fderiv ℝ (fun Z ↦ fderiv ℝ u₀ Z e₁) Y e₀) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L e₀) hd_e1.hasFDerivAt.neg.fderiv
    rw [funext h01, hneg, fderiv_eval_eq hdiff0,
      (hu₀.contDiffAt.isSymmSndFDerivAt (by simp)).eq e₀ e₁, ← fderiv_eval_eq hdiff0, funext h00]
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
    have hsq : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 2) ↦ (p₁ Z) ^ 2)
        ((2 * p₁ Y) • p₁) Y := by simpa using (p₁.hasFDerivAt (x := Y)).pow 2
    change -(fderiv ℝ (fun Z : EuclideanSpace ℝ (Fin 2) ↦ (p₁ Z) ^ 2) Y e₁) = -2 * p₁ Y
    rw [hsq.fderiv]; simp [p₁, e₁]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun Z ↦ fderiv ℝ u₁ Z e₀
  have hg_diff : Differentiable ℝ g := by
    let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e₀
    exact (ev.contDiff.comp (hu₁.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  let insY (x t : ℝ) : EuclideanSpace ℝ (Fin 2) := x • e₀ + t • e₁
  have hinsY (x t : ℝ) : HasDerivAt (fun s ↦ insY x s) e₁ t := by
    have h := (hasDerivAt_const t (x • e₀)).add ((hasDerivAt_id t).smul_const e₁)
    rwa [zero_add, one_smul] at h
  have hconst_y (x y : ℝ) : g (insY x y) = g (insY x 0) :=
    is_const_of_deriv_eq_zero
      (fun t ↦ ((hg_diff (insY x t)).hasFDerivAt.comp_hasDerivAt t (hinsY x t)).differentiableAt)
      (fun t ↦ by
        rw [((hg_diff (insY x t)).hasFDerivAt.comp_hasDerivAt t (hinsY x t)).deriv]
        exact hd_u1_y (insY x t)) y 0
  have hderiv_x (y : ℝ) : HasDerivAt (fun x ↦ g (insY x y)) (-2 * y) 0 := by
    have hx0 : HasDerivAt (fun x ↦ insY x y) e₀ 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const e₀).add (hasDerivAt_const (0 : ℝ) (y • e₁))
      rwa [one_smul, add_zero] at h
    have hcomp := (hg_diff (insY 0 y)).hasFDerivAt.comp_hasDerivAt 0 hx0
    have hval : (fderiv ℝ g (insY 0 y)) e₀ = -2 * y := by
      rw [hd_u1_x (insY 0 y)]; simp [insY, e₀, e₁]
    rwa [hval] at hcomp
  have h1 := hderiv_x 1
  rw [funext fun x ↦ hconst_y x 1] at h1
  have h_eq : (-2 * (1 : ℝ)) = (-2 * (0 : ℝ)) := h1.unique (hderiv_x 0)
  norm_num at h_eq

end PlanarSaintVenant

/-! ### Symmetric Tensor Hilbert Space, Kelvin–Mandel Isometry, and Fiber Tensors -/

section SymmTensorSpace

/-- Real submodule of symmetric `d × d` matrices `{A | A.IsSymm}`. -/
def symmSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | A.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ hA := hA.smul c

theorem symmSubmodule_def (d : ℕ) :
    (symmSubmodule d : Set (Matrix (Fin d) (Fin d) ℝ)) = {A | A.IsSymm} := by rfl

@[simp, grind =] theorem mem_symmSubmodule_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ symmSubmodule d ↔ A.IsSymm := by rfl

/-- Space `Sym(ℝ^{d×d})` of symmetric `d × d` real second-order tensors. -/
abbrev SymmTensor (d : ℕ) : Type := symmSubmodule d

/-- Space `Sym(ℝ^{2×2})` of planar symmetric second-order tensors. -/
abbrev Sym2Tensor : Type := SymmTensor 2

/-- Normed additive commutative group structure on `SymmTensor d`. -/
noncomputable instance instNormedAddCommGroupSymmTensor (d : ℕ) :
    NormedAddCommGroup (SymmTensor d) :=
  inferInstance

/-- Induced Frobenius real inner-product space structure on `SymmTensor d`. -/
noncomputable instance instInnerProductSpaceSymmTensor (d : ℕ) :
    InnerProductSpace ℝ (SymmTensor d) :=
  fast_instance%
  { __ := (inferInstance : NormedSpace ℝ (SymmTensor d))
    inner A B := ⟪(A : Matrix (Fin d) (Fin d) ℝ), (B : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ
    norm_sq_eq_re_inner A := by
      change ‖(A : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 =
        RCLike.re ⟪(A : Matrix (Fin d) (Fin d) ℝ), (A : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ
      rw [real_inner_self_eq_norm_sq, RCLike.re_to_real]
    conj_inner_symm A B := by
      change starRingEnd ℝ ⟪(B : Matrix (Fin d) (Fin d) ℝ), (A : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ =
        ⟪(A : Matrix (Fin d) (Fin d) ℝ), (B : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ
      rw [RCLike.conj_to_real, real_inner_comm]
    add_left A B C := inner_add_left (𝕜 := ℝ) (A : Matrix (Fin d) (Fin d) ℝ) B.1 C.1
    smul_left A B r := Matrix.frobenius_inner_smul_left r A.1 B.1 }

/-- Operator norm instance on `SymmTensor d →L[ℝ] SymmTensor d` aligned with the product-subtype
topology of `SymmTensor d`. -/
noncomputable instance instNormCLMSymmTensor (d : ℕ) :
    Norm (SymmTensor d →L[ℝ] SymmTensor d) :=
  ContinuousLinearMap.hasOpNorm

/-- Constructor packaging a symmetric matrix `A : Matrix (Fin d) (Fin d) ℝ` into `SymmTensor d`. -/
def mkSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) : SymmTensor d :=
  ⟨A, mem_symmSubmodule_iff.mpr hA⟩

theorem mkSymm_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    mkSymm hA = ⟨A, mem_symmSubmodule_iff.mpr hA⟩ := by rfl

@[simp, grind =] theorem coe_mkSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    (mkSymm hA : Matrix (Fin d) (Fin d) ℝ) = A := by rfl

@[simp, grind =] theorem mkSymm_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (i j : Fin d) : (mkSymm hA : Matrix (Fin d) (Fin d) ℝ) i j = A i j := by rfl

/-- Symmetry of any `2 × 2` matrix of the form `![![a, c], ![c, b]]`. -/
theorem isSymm_of_fin2 (a b c : ℝ) : (Matrix.of ![![a, c], ![c, b]]).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Symmetry of the underlying matrix of any `A : SymmTensor d`. -/
theorem isSymm_coe {d : ℕ} (A : SymmTensor d) : (A : Matrix (Fin d) (Fin d) ℝ).IsSymm :=
  mem_symmSubmodule_iff.mp A.2

/-- Symmetry of entries `(A : Matrix (Fin d) (Fin d) ℝ) i j = A j i` for `A : SymmTensor d`. -/
theorem symmTensor_coe_comm {d : ℕ} (A : SymmTensor d) (i j : Fin d) :
    (A : Matrix (Fin d) (Fin d) ℝ) i j = (A : Matrix (Fin d) (Fin d) ℝ) j i :=
  (isSymm_coe A).apply j i

/-- Trace `tr(A)` of a symmetric tensor `A : SymmTensor d`. -/
def symmTrace {d : ℕ} (A : SymmTensor d) : ℝ := (A : Matrix (Fin d) (Fin d) ℝ).trace

theorem symmTrace_def {d : ℕ} (A : SymmTensor d) :
    symmTrace A = (A : Matrix (Fin d) (Fin d) ℝ).trace := by rfl

@[simp, grind =] theorem symmTrace_mkSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    symmTrace (mkSymm hA) = A.trace := by rfl

@[simp, grind =] theorem symmTrace_zero (d : ℕ) : symmTrace (0 : SymmTensor d) = 0 := by
  simp [symmTrace_def]

@[simp, grind =] theorem symmTrace_add {d : ℕ} (A B : SymmTensor d) :
    symmTrace (A + B) = symmTrace A + symmTrace B := by simp [symmTrace_def]

@[simp, grind =] theorem symmTrace_sub {d : ℕ} (A B : SymmTensor d) :
    symmTrace (A - B) = symmTrace A - symmTrace B := by simp [symmTrace_def]

@[simp, grind =] theorem symmTrace_smul {d : ℕ} (c : ℝ) (A : SymmTensor d) :
    symmTrace (c • A) = c * symmTrace A := by simp [symmTrace_def]

/-- Linear map packaging `symmTrace : SymmTensor d →ₗ[ℝ] ℝ`. -/
def symmTraceL (d : ℕ) : SymmTensor d →ₗ[ℝ] ℝ where
  toFun := symmTrace
  map_add' := symmTrace_add
  map_smul' _ _ := by simp

theorem symmTraceL_def (d : ℕ) : ⇑(symmTraceL d) = symmTrace := by rfl

@[simp, grind =] theorem symmTraceL_apply {d : ℕ} (A : SymmTensor d) :
    symmTraceL d A = symmTrace A := by rfl

/-- Second-order identity tensor `I ∈ SymmTensor d`. -/
def oneSymm (d : ℕ) : SymmTensor d := mkSymm Matrix.isSymm_one

theorem oneSymm_def (d : ℕ) : oneSymm d = mkSymm Matrix.isSymm_one := by rfl

@[simp, grind =] theorem coe_oneSymm (d : ℕ) : (oneSymm d : Matrix (Fin d) (Fin d) ℝ) = 1 := by rfl

@[simp, grind =] theorem symmTrace_oneSymm (d : ℕ) : symmTrace (oneSymm d) = (d : ℝ) := by
  simp [symmTrace_def]

/-- Symmetric projection `J ↦ (1/2)(J + Jᵀ)` into `SymmTensor d`. -/
noncomputable def strainToSymm {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) : SymmTensor d :=
  mkSymm (Matrix.isSymm_infinitesimalStrain J)

theorem strainToSymm_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    strainToSymm J = mkSymm (Matrix.isSymm_infinitesimalStrain J) := by rfl

@[simp, grind =] theorem coe_strainToSymm {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    (strainToSymm J : Matrix (Fin d) (Fin d) ℝ) = Matrix.infinitesimalStrain J := by rfl

@[simp, grind =] theorem symmTrace_strainToSymm {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    symmTrace (strainToSymm J) = J.trace := by simp [symmTrace_def]

/-- Frobenius inner product formula `⟨A, B⟩ = ∑_{i,j} A_{ij} B_{ij}` on `SymmTensor d`. -/
theorem inner_symmTensor_eq_sum {d : ℕ} (A B : SymmTensor d) :
    ⟪A, B⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d,
      (A : Matrix (Fin d) (Fin d) ℝ) i j * (B : Matrix (Fin d) (Fin d) ℝ) i j :=
  Matrix.frobenius_real_inner_eq_sum_mul A.1 B.1

/-- Squared Frobenius norm formula `‖A‖² = ∑_{i,j} A_{ij}²` on `SymmTensor d`. -/
theorem norm_sq_symmTensor_eq_sum {d : ℕ} (A : SymmTensor d) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A : Matrix (Fin d) (Fin d) ℝ) i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_symmTensor_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-- Frobenius norm formula `‖A‖ = √⟨A, A⟩` on `SymmTensor d`. -/
theorem norm_symmTensor_eq_sqrt_inner {d : ℕ} (A : SymmTensor d) : ‖A‖ = Real.sqrt ⟪A, A⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg A)]

@[simp, grind =] theorem inner_oneSymm_right {d : ℕ} (A : SymmTensor d) :
    ⟪A, oneSymm d⟫_ℝ = symmTrace A := by
  rw [inner_symmTensor_eq_sum, coe_oneSymm, symmTrace_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.one_apply]

@[simp, grind =] theorem inner_oneSymm_left {d : ℕ} (A : SymmTensor d) :
    ⟪oneSymm d, A⟫_ℝ = symmTrace A := by rw [real_inner_comm, inner_oneSymm_right]

@[simp, grind =] theorem norm_sq_oneSymm (d : ℕ) : ‖oneSymm d‖ ^ 2 = (d : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_oneSymm_right, symmTrace_oneSymm]

/-- Positive finite rank of `SymmTensor d` whenever `0 < d`. -/
theorem finrank_symmTensor_pos {d : ℕ} (hd : 0 < d) : 0 < Module.finrank ℝ (SymmTensor d) := by
  have hne : (oneSymm d : SymmTensor d) ≠ 0 := fun h ↦ by
    simpa using congrFun (congrFun (congrArg Subtype.val h) ⟨0, hd⟩) ⟨0, hd⟩
  have : Nontrivial (SymmTensor d) := ⟨⟨oneSymm d, 0, hne⟩⟩
  exact Module.finrank_pos

private noncomputable def mandelInvFun (v : EuclideanSpace ℝ (Fin 3)) : Sym2Tensor :=
  mkSymm (isSymm_of_fin2 (v 0) (v 1) (v 2 / Real.sqrt 2))

private lemma mandel_left_inv (A : Sym2Tensor) :
    mandelInvFun (WithLp.toLp 2
      ![(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1,
        Real.sqrt 2 * (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1]) = A := by
  have hsymm := symmTensor_coe_comm A 1 0
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [mandelInvFun, hsymm, mul_div_cancel_left₀ _ hsqrt]

private lemma mandel_right_inv (v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ![(mandelInvFun v : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
      (mandelInvFun v : Matrix (Fin 2) (Fin 2) ℝ) 1 1,
      Real.sqrt 2 * (mandelInvFun v : Matrix (Fin 2) (Fin 2) ℝ) 0 1] = v := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext k; fin_cases k
  · simp [mandelInvFun]
  · simp [mandelInvFun]
  · simp [mandelInvFun, mul_div_cancel₀ _ hsqrt]

private lemma mandel_norm_map (A : Sym2Tensor) :
    ‖(WithLp.toLp 2 ![(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1,
      Real.sqrt 2 * (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1] : EuclideanSpace ℝ (Fin 3))‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, norm_sq_symmTensor_eq_sum,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsymm := symmTensor_coe_comm A 1 0
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 +
      (Real.sqrt 2 * (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 =
    ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) +
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)
  rw [hsymm, mul_pow, h2]; ring

/-- Kelvin–Mandel linear isometry equivalence `Sym2Tensor ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)` sending
`A` to `(A₀₀, A₁₁, √2 A₀₁)`. -/
noncomputable def mandelEquiv2D : Sym2Tensor ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun A := WithLp.toLp 2 ![(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
    (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1, Real.sqrt 2 * (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1]
  map_add' _ _ := by ext k; fin_cases k <;> simp [mul_add]
  map_smul' _ _ := by ext k; fin_cases k <;> simp [mul_left_comm]
  invFun := mandelInvFun
  left_inv := mandel_left_inv
  right_inv := mandel_right_inv
  norm_map' := mandel_norm_map

@[simp, grind =] theorem mandelEquiv2D_apply (A : Sym2Tensor) :
    mandelEquiv2D A = WithLp.toLp 2 ![(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1, Real.sqrt 2 * (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1] := by
  rfl

@[simp, grind =] theorem coe_mandelEquiv2D_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    (mandelEquiv2D.symm v : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![v 0, v 2 / Real.sqrt 2], ![v 2 / Real.sqrt 2, v 1]] := by rfl

/-- The space `Sym2Tensor` of planar symmetric tensors has real dimension `3`. -/
@[simp] theorem finrank_sym2Tensor : Module.finrank ℝ Sym2Tensor = 3 := by
  rw [mandelEquiv2D.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Horizontal structural fiber tensor `M₁ = e₁ ⊗ e₁ = diag(1, 0) ∈ Sym2Tensor`. -/
def fiberTensor1 : Sym2Tensor := mkSymm (isSymm_of_fin2 1 0 0)

theorem fiberTensor1_def :
    (fiberTensor1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![0, 0]] := by rfl

@[simp, grind =] theorem coe_fiberTensor1 :
    (fiberTensor1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![0, 0]] := by rfl

/-- Vertical structural fiber tensor `M₂ = e₂ ⊗ e₂ = diag(0, 1) ∈ Sym2Tensor`. -/
def fiberTensor2 : Sym2Tensor := mkSymm (isSymm_of_fin2 0 1 0)

theorem fiberTensor2_def :
    (fiberTensor2 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 0], ![0, 1]] := by rfl

@[simp, grind =] theorem coe_fiberTensor2 :
    (fiberTensor2 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 0], ![0, 1]] := by rfl

@[simp, grind =] theorem inner_fiberTensor1_right (A : Sym2Tensor) :
    ⟪A, fiberTensor1⟫_ℝ = (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
  rw [inner_symmTensor_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp

@[simp, grind =] theorem inner_fiberTensor1_left (A : Sym2Tensor) :
    ⟪fiberTensor1, A⟫_ℝ = (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
  rw [real_inner_comm, inner_fiberTensor1_right]

@[simp, grind =] theorem inner_fiberTensor2_right (A : Sym2Tensor) :
    ⟪A, fiberTensor2⟫_ℝ = (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  rw [inner_symmTensor_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp

@[simp, grind =] theorem inner_fiberTensor2_left (A : Sym2Tensor) :
    ⟪fiberTensor2, A⟫_ℝ = (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  rw [real_inner_comm, inner_fiberTensor2_right]

@[simp, grind =] theorem norm_fiberTensor1 : ‖fiberTensor1‖ = 1 := by
  rw [norm_symmTensor_eq_sqrt_inner, inner_fiberTensor1_right]; simp

@[simp, grind =] theorem norm_fiberTensor2 : ‖fiberTensor2‖ = 1 := by
  rw [norm_symmTensor_eq_sqrt_inner, inner_fiberTensor2_right]; simp

@[simp, grind =] theorem symmTrace_fiberTensor1 : symmTrace fiberTensor1 = 1 := by
  simp [symmTrace_def, Matrix.trace, Fin.sum_univ_two]

@[simp, grind =] theorem symmTrace_fiberTensor2 : symmTrace fiberTensor2 = 1 := by
  simp [symmTrace_def, Matrix.trace, Fin.sum_univ_two]

/-- Orthogonality of the two planar coordinate fiber tensors `fiberTensor1` and `fiberTensor2`. -/
@[grind =] theorem inner_fiberTensor1_fiberTensor2 : ⟪fiberTensor1, fiberTensor2⟫_ℝ = 0 := by
  simp

/-- Resolution of the planar identity tensor `fiberTensor1 + fiberTensor2 = oneSymm 2`. -/
theorem fiberTensor1_add_fiberTensor2 : fiberTensor1 + fiberTensor2 = oneSymm 2 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isSymm_conj {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (A : SymmTensor d) :
    (P * A.1 * Pᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_coe A).eq, Matrix.mul_assoc]

private lemma orthogonal_mul_transpose {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    Q.1 * Q.1ᵀ = 1 ∧ Q.1ᵀ * Q.1 = 1 :=
  ⟨by simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp Q.2,
    by simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp Q.2⟩

/-- Orthogonal conjugation `A ↦ Q A Qᵀ` as a linear isometry equivalence on `SymmTensor d`. -/
noncomputable def conjSymm {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    SymmTensor d ≃ₗᵢ[ℝ] SymmTensor d where
  toFun A := mkSymm (isSymm_conj Q.1 A)
  map_add' _ _ := by apply Subtype.ext; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by apply Subtype.ext; simp
  invFun A := mkSymm (by simpa using isSymm_conj Q.1ᵀ A)
  left_inv A := by
    have hQtQ := (orthogonal_mul_transpose Q).2
    apply Subtype.ext; change Q.1ᵀ * (Q.1 * A.1 * Q.1ᵀ) * Q.1 = A.1
    rw [← Matrix.mul_assoc Q.1ᵀ, ← Matrix.mul_assoc Q.1ᵀ, hQtQ, Matrix.one_mul,
      Matrix.mul_assoc, hQtQ, Matrix.mul_one]
  right_inv A := by
    have hQQt := (orthogonal_mul_transpose Q).1
    apply Subtype.ext; change Q.1 * (Q.1ᵀ * A.1 * Q.1) * Q.1ᵀ = A.1
    rw [← Matrix.mul_assoc Q.1, ← Matrix.mul_assoc Q.1, hQQt, Matrix.one_mul,
      Matrix.mul_assoc, hQQt, Matrix.mul_one]
  norm_map' A := by
    have hQtQ := (orthogonal_mul_transpose Q).2
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖Q.1 * A.1 * Q.1ᵀ‖ ^ 2 = ‖A.1‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    have hmid : Q.1 * (A.1ᵀ * Q.1ᵀ) * (Q.1 * A.1 * Q.1ᵀ) = Q.1 * (A.1ᵀ * A.1) * Q.1ᵀ := by
      calc Q.1 * (A.1ᵀ * Q.1ᵀ) * (Q.1 * A.1 * Q.1ᵀ)
          = Q.1 * (A.1ᵀ * ((Q.1ᵀ * Q.1) * A.1)) * Q.1ᵀ := by simp only [Matrix.mul_assoc]
        _ = Q.1 * (A.1ᵀ * A.1) * Q.1ᵀ := by rw [hQtQ, Matrix.one_mul]
    rw [hmid, Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul]

@[simp, grind =] theorem coe_conjSymm_apply {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (A : SymmTensor d) : (conjSymm Q A : Matrix (Fin d) (Fin d) ℝ) = Q.1 * A.1 * Q.1ᵀ := by rfl

@[simp, grind =] theorem coe_conjSymm_symm_apply {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (A : SymmTensor d) : ((conjSymm Q).symm A : Matrix (Fin d) (Fin d) ℝ) = Q.1ᵀ * A.1 * Q.1 := by
  rfl

@[simp, grind =] theorem conjSymm_oneSymm {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    conjSymm Q (oneSymm d) = oneSymm d := by
  apply Subtype.ext; simp [(orthogonal_mul_transpose Q).1]

@[simp, grind =] theorem symmTrace_conjSymm {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (A : SymmTensor d) : symmTrace (conjSymm Q A) = symmTrace A := by
  rw [← inner_oneSymm_right, ← conjSymm_oneSymm Q, (conjSymm Q).inner_map_map, inner_oneSymm_right]

/-- Counterclockwise quarter-turn rotation matrix `[[0, -1], [1, 0]]` in `O(2)`. -/
def rot90Orthogonal : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem rot90Orthogonal_def : rot90Orthogonal.1 = Matrix.of ![![0, -1], ![1, 0]] := by rfl

@[simp, grind =] theorem coe_rot90Orthogonal :
    rot90Orthogonal.1 = Matrix.of ![![0, -1], ![1, 0]] := by rfl

/-- Quarter-turn orthogonal conjugation maps `fiberTensor1` to `fiberTensor2`. -/
@[simp, grind =] theorem conjSymm_rot90Orthogonal_fiberTensor1 :
    conjSymm rot90Orthogonal fiberTensor1 = fiberTensor2 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Quarter-turn orthogonal conjugation maps `fiberTensor2` to `fiberTensor1`. -/
@[simp, grind =] theorem conjSymm_rot90Orthogonal_fiberTensor2 :
    conjSymm rot90Orthogonal fiberTensor2 = fiberTensor1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end SymmTensorSpace

end Papers.arxiv_2508_07175
