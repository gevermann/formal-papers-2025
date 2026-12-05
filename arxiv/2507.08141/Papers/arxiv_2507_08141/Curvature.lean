module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Riemannian curvature of gaussian distribution in dual
   coordinate system", arXiv:2507.08141v1, https://arxiv.org/abs/2507.08141. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_08141/README.md.
-/

public import Papers.arxiv_2507_08141.Torsion

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic

/-!
# Riemann and Scalar Curvature of the Gaussian Manifold in Dual Coordinates

This module formalizes Section 2.4 (Equations `(e7)`--`(def1)`) and Section 4 (the dual curvature
and scalar-curvature analysis of `Manuscript.tex` lines 986--1315) of `arXiv:2507.08141` for both
Amari's exponential (`α = 1`) connection `dualAlphaOneConnection` and the Fisher Levi-Civita
(`α = 0`) connection `dualLeviCivitaConnection` on `dualDomain`.

## Main declarations

- `Papers.arxiv_2507_08141.curvatureTensor_dualAlphaOneConnection_eq_zero`,
  `Papers.arxiv_2507_08141.dualAlphaOneCurvatureComponent`,
  `Papers.arxiv_2507_08141.dualAlphaOneCurvatureComponent_eq_zero`,
  `Papers.arxiv_2507_08141.scalarCurvature_dualAlphaOneConnection_eq_zero`,
  `Papers.arxiv_2507_08141.dualAlphaOneNormalizedScalarCurvature_eq_zero`: dually flat vanishing
  of the Riemann curvature tensor, all 16 covariant components, and scalar curvature of
  `dualAlphaOneConnection` (`∇^{(1)}`).
- `Papers.arxiv_2507_08141.scalarCurvature_scaledPoincareMetric`,
  `Papers.arxiv_2507_08141.scalarCurvature_thetaFisherRiemannianMetric`,
  `Papers.arxiv_2507_08141.scalarCurvature_dualFisherRiemannianMetric`: constant scalar curvature
  `-1` across `(poincareRightHalfPlane, scaledPoincareMetric)`, `(thetaDomain, g)`, and
  `(dualDomain, G_d)`.
- `Papers.arxiv_2507_08141.dualLeviCivitaConnection`,
  `Papers.arxiv_2507_08141.dualLeviCivitaConnection_covariantComponent_eq`,
  `Papers.arxiv_2507_08141.dualLeviCivitaChristoffel`,
  `Papers.arxiv_2507_08141.dualLeviCivitaCurvatureComponent`,
  `Papers.arxiv_2507_08141.dualLeviCivitaCurvatureComponent_eq`,
  `Papers.arxiv_2507_08141.dualLeviCivitaNormalizedScalarCurvature_eq`: the Levi-Civita
  connection of `G_d`, its exact Christoffel symbols, all 16 covariant Riemann curvature components
  (`± 1 / (4 σ⁶)` on off-diagonal alternating indices and `0` on the remaining 12), and constant
  normalized Gaussian/scalar curvature `-1 / 2`.
- `Papers.arxiv_2507_08141.not_literal_theorem5_alphaOne_R1212`,
  `Papers.arxiv_2507_08141.not_literal_theorem5_alphaOne_scalarCurvature`,
  `Papers.arxiv_2507_08141.not_literal_theorem5_leviCivita_R1212`,
  `Papers.arxiv_2507_08141.not_literal_theorem5_leviCivita_scalarCurvature`: compiled refutations
  of the literal rational curvature and scalar-curvature formulas printed in `Manuscript.tex` lines
  992--1007.

## Source correspondence

- `Manuscript.tex`, Eqs. (8)--(11) (lines 630--650) and Section 4 Theorem 5 curvature statement
  and derivation (lines 986--1315) of `arXiv:2507.08141v1`.
-/

public section

noncomputable section

open Bundle FiberBundle Set TauCeti.Manifold TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Real Topology

namespace Papers.arxiv_2507_08141

/-! ### Dually flat vanishing curvature of `dualAlphaOneConnection` (`∇^{(1)}`) -/

/-- The Riemann curvature tensor of Amari's `α = 1` connection `dualAlphaOneConnection` vanishes
identically on `dualDomain` by dual curvature orthogonality with the flat mixture connection
`dualMixtureConnection`. -/
@[simp]
theorem curvatureTensor_dualAlphaOneConnection_eq_zero (ξ : dualDomain) :
    dualAlphaOneConnection.curvatureTensor ξ = 0 := by
  have hconj :
      dualFisherNondegenerateMetric.AreConjugateConnections
        dualMixtureConnection dualAlphaOneConnection := by
    rw [dualAlphaOneConnection_def]
    exact dualFisherNondegenerateMetric.areConjugateConnections_conjugateConnection
      dualMixtureConnection
  exact (hconj.forall_curvatureTensor_eq_zero_iff.mp
    curvatureTensor_dualMixtureConnection_eq_zero) ξ

/-- Covariant Riemann curvature component `R^{(1)}_{αβγη}(ξ) = G_d(R^{(1)}(∂_α, ∂_β) ∂_γ, ∂_η)` of
`dualAlphaOneConnection` corresponding to Equation `(e7)` (`Manuscript.tex` line 631). -/
def dualAlphaOneCurvatureComponent (ξ : dualDomain) (α β γ η : Fin 2) : ℝ :=
  dualFisherNondegenerateMetric ξ
    (dualAlphaOneConnection.curvatureTensor ξ
      (dualCoordBasisVec ξ α) (dualCoordBasisVec ξ β) (dualCoordBasisVec ξ γ))
    (dualCoordBasisVec ξ η)

/-- Identical vanishing of all 16 covariant curvature components `R^{(1)}_{αβγη}(ξ) = 0` of
`dualAlphaOneConnection` on `dualDomain`. -/
@[simp]
theorem dualAlphaOneCurvatureComponent_eq_zero (ξ : dualDomain) (α β γ η : Fin 2) :
    dualAlphaOneCurvatureComponent ξ α β γ η = 0 := by
  simp [dualAlphaOneCurvatureComponent]

/-- Vanishing of the trace scalar curvature of `dualAlphaOneConnection` with respect to
`dualFisherRiemannianMetric` on `dualDomain`. -/
theorem scalarCurvature_dualAlphaOneConnection_eq_zero (ξ : dualDomain) :
    (let _ : RiemannianBundle (fun y : dualDomain ↦ TangentSpace (𝓡 2) y) :=
      ⟨dualFisherRiemannianMetric.toRiemannianMetric⟩;
    dualAlphaOneConnection.scalarCurvature ξ) = 0 := by
  let _ : RiemannianBundle (fun y : dualDomain ↦ TangentSpace (𝓡 2) y) :=
    ⟨dualFisherRiemannianMetric.toRiemannianMetric⟩
  exact CovariantDerivative.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero
    dualAlphaOneConnection ξ (curvatureTensor_dualAlphaOneConnection_eq_zero ξ)

/-- Normalized scalar curvature `𝒦^{(1)}(ξ) = (1 / 2) ∑ R^{(1)}_{αβγη} g^{αη} g^{βγ}` of
`dualAlphaOneConnection` defined by Equation `(def1)` (`Manuscript.tex` line 649). -/
def dualAlphaOneNormalizedScalarCurvature (ξ : dualDomain) : ℝ :=
  (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ η : Fin 2,
    dualAlphaOneCurvatureComponent ξ α β γ η *
      (dualFisherMatrix ξ)⁻¹ α η * (dualFisherMatrix ξ)⁻¹ β γ

/-- Identical vanishing `𝒦^{(1)}(ξ) = 0` of the normalized scalar curvature of
`dualAlphaOneConnection` on `dualDomain`. -/
@[simp]
theorem dualAlphaOneNormalizedScalarCurvature_eq_zero (ξ : dualDomain) :
    dualAlphaOneNormalizedScalarCurvature ξ = 0 := by
  simp [dualAlphaOneNormalizedScalarCurvature]

/-! ### Constant scalar curvature `-1` of the Fisher Riemannian metric in both charts -/

/-- The scaled Poincaré half-plane metric `2 z₀⁻² (dz₀² + dz₁²)` has constant scalar curvature
`-1` at every `z ∈ poincareRightHalfPlane`. -/
@[simp]
theorem scalarCurvature_scaledPoincareMetric (z : poincareRightHalfPlane) :
    scaledPoincareMetric.scalarCurvature z = -1 := by
  rw [scaledPoincareMetric_def]
  set gP := isothermalMetric poincareRightHalfPlane (fun w ↦ 2 * (w 0 ^ 2)⁻¹)
    (contDiffOn_const.mul contDiffOn_poincareHalfPlane_factor)
    (fun _ hw ↦ mul_pos two_pos (poincareHalfPlane_factor_pos hw))
  rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
  let _ : RiemannianBundle (fun y : poincareRightHalfPlane ↦ TangentSpace (𝓡 2) y) :=
    ⟨gP.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : poincareRightHalfPlane ↦ TangentSpace (𝓡 2) y) :=
    Bundle.instIsContMDiffRiemannianBundle gP
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 2 (EuclideanSpace ℝ (Fin 2))
      (fun y : poincareRightHalfPlane ↦ TangentSpace (𝓡 2) y) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hsec :
      (CovariantDerivative.leviCivitaConnection (𝓡 2)
          poincareRightHalfPlane).HasSectionalCurvatureAt
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 2)) z (-1 / 2) := by
    rw [CovariantDerivative.hasSectionalCurvatureAt_iff]
    intro u v huv
    have hmul := sectionalCurvature_isothermalMetric_const_mul poincareRightHalfPlane
      (fun w ↦ (w 0 ^ 2)⁻¹) contDiffOn_poincareHalfPlane_factor
      (fun _ hw ↦ poincareHalfPlane_factor_pos hw) two_pos
      (contDiffOn_const.mul contDiffOn_poincareHalfPlane_factor)
      (fun _ hw ↦ mul_pos two_pos (poincareHalfPlane_factor_pos hw)) z u v huv
    rw [sectionalCurvature_isothermalMetric_poincareHalfPlane z u v huv] at hmul
    dsimp only at hmul
    rw [hmul]
    norm_num
  rw [hsec.scalarCurvature_eq, TauCeti.finrank_tangentSpace]
  simp only [finrank_euclideanSpace_fin]
  norm_num

/-- Constant scalar curvature `Scal(g) = -1` of `thetaFisherRiemannianMetric` on `thetaDomain`. -/
@[simp]
theorem scalarCurvature_thetaFisherRiemannianMetric (θ : thetaDomain) :
    thetaFisherRiemannianMetric.scalarCurvature θ = -1 := by
  rw [thetaFisherRiemannianMetric_def,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_pullback scaledPoincareMetric
      thetaPoincareDiffeomorph (by simpa using thetaPoincareDiffeomorph.contMDiff)
      (fun y ↦ (thetaPoincareDiffeomorph.isInvertible_mfderiv (by simp) (x := y)).injective) θ,
    scalarCurvature_scaledPoincareMetric]

/-- Constant scalar curvature `Scal(G_d) = -1` of `dualFisherRiemannianMetric` on `dualDomain`. -/
@[simp]
theorem scalarCurvature_dualFisherRiemannianMetric (ξ : dualDomain) :
    dualFisherRiemannianMetric.scalarCurvature ξ = -1 := by
  rw [dualFisherRiemannianMetric_def,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_pullback thetaFisherRiemannianMetric
      dualCoordDiffeomorph.symm (by simpa using dualCoordDiffeomorph.symm.contMDiff)
      (fun y ↦ (dualCoordDiffeomorph.symm.isInvertible_mfderiv (by simp) (x := y)).injective) ξ,
    scalarCurvature_thetaFisherRiemannianMetric]

/-! ### Levi-Civita connection `dualLeviCivitaConnection`, Christoffel symbols, and curvature -/

/-- Levi-Civita connection `∇^{(0)}` of `dualFisherRiemannianMetric` (`G_d`) on `dualDomain`. -/
def dualLeviCivitaConnection :
    CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
  let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    ⟨dualFisherRiemannianMetric.toRiemannianMetric⟩
  CovariantDerivative.leviCivitaConnection (𝓡 2) dualDomain

/-- Smoothness (`C^∞`) of `dualLeviCivitaConnection` on `dualDomain`. -/
instance instContMDiffCovariantDerivativeDualLeviCivitaConnection :
    dualLeviCivitaConnection.ContMDiffCovariantDerivative ∞ := by
  unfold dualLeviCivitaConnection
  let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    ⟨dualFisherRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    Bundle.instIsContMDiffRiemannianBundle dualFisherRiemannianMetric
  infer_instance

/-- `dualLeviCivitaConnection` is a Levi-Civita connection for `dualFisherNondegenerateMetric`. -/
theorem isLeviCivitaConnection_dualLeviCivitaConnection :
    dualFisherNondegenerateMetric.IsLeviCivitaConnection dualLeviCivitaConnection := by
  unfold dualLeviCivitaConnection
  let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    ⟨dualFisherRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    Bundle.instIsContMDiffRiemannianBundle dualFisherRiemannianMetric
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  refine (dualFisherNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner ?_).mpr
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2))
  intro ξ v w
  rw [dualFisherNondegenerateMetric_apply, dualFisherRiemannianMetric.inner_riemannianBundle]

/-- On smooth coordinate vector fields `dualCoordVecField β`, `dualLeviCivitaConnection` coincides
with the midpoint `(1 / 2) ∇^{(1)}` (`alphaConnection 0`), giving covariant Christoffel symbols
`Γ^{(0)}_{αβγ}(ξ) = (1 / 2) Γ^{(1)}_{αβγ}(ξ)`. -/
theorem dualLeviCivitaConnection_covariantComponent_eq (ξ : dualDomain) (α β γ : Fin 2) :
    dualFisherNondegenerateMetric ξ
        (dualLeviCivitaConnection (dualCoordVecField β) ξ (dualCoordBasisVec ξ α))
        (dualCoordBasisVec ξ γ) =
      (1 / 2 : ℝ) * dualAlphaOneChristoffelFirstKind ξ α β γ := by
  have hvf := dualCoordVecField_def β
  have hY : MDiffAt (T% (dualCoordVecField β)) ξ := by
    rw [hvf]
    exact (contMDiff_dualConstVecField (EuclideanSpace.single β (1 : ℝ))).mdifferentiable
      (by simp) ξ
  have hLC0 :=
    isStatisticalConnection_dualMixtureConnection.isLeviCivitaConnection_alphaConnection_zero
  have hunique := isLeviCivitaConnection_dualLeviCivitaConnection.uniqueness hLC0 hY
    (dualCoordBasisVec ξ α)
  rw [hunique, ContMDiffNondegenerateMetric.alphaConnection_apply,
     ← dualAlphaOneConnection_def]
  rw [hvf, dualMixtureConnection_dualConstVecField]
  rw [← hvf]
  norm_num [map_smul, smul_eq_mul]
  rw [← dualFisherNondegenerateMetric_apply, dualAlphaOneConnection_covariantComponent_eq]

/-- Contravariant Levi-Civita Christoffel symbol
`Γ^{(0)γ}_{αβ}(ξ) = (1 / 2) ∑_δ (∂_α g_{βδ} + ∂_β g_{αδ} - ∂_δ g_{αβ}) g^{δγ}`. -/
def dualLeviCivitaChristoffel (ξ : dualDomain) (α β γ : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ δ : Fin 2,
    (dualAlphaOneChristoffelFirstKind ξ α β δ +
      dualAlphaOneChristoffelFirstKind ξ β α δ -
      dualAlphaOneChristoffelFirstKind ξ δ α β) * (dualFisherMatrix ξ)⁻¹ δ γ

/-- By total symmetry of `∂_α g_{βδ} = Γ^{(1)}_{αβδ}(ξ)` on the Hessian domain `dualDomain`,
`dualLeviCivitaChristoffel ξ α β γ = (1 / 2) * dualAlphaOneChristoffel ξ α β γ`. -/
theorem dualLeviCivitaChristoffel_eq_half_alphaOne (ξ : dualDomain) (α β γ : Fin 2) :
    dualLeviCivitaChristoffel ξ α β γ = (1 / 2 : ℝ) * dualAlphaOneChristoffel ξ α β γ := by
  rw [dualLeviCivitaChristoffel, dualAlphaOneChristoffel_def]
  congr 1
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have h1 := dualAlphaOneChristoffelFirstKind_symm_first_two ξ β α δ
  have h2 := dualAlphaOneChristoffelFirstKind_symm_first_two ξ δ α β
  have h3 := dualAlphaOneChristoffelFirstKind_symm_last_two ξ α δ β
  rw [h1, h2, h3]
  ring

/-- Levi-Civita Christoffel component `Γ^{(0)0}_{00}(ξ) = 2 μ / σ²`. -/
@[simp]
theorem dualLeviCivitaChristoffel_zero_zero_zero (θ : thetaDomain) :
    dualLeviCivitaChristoffel (dualCoordDiffeomorph θ) 0 0 0 = 2 * (θ.1 0) / (θ.1 1) ^ 2 := by
  rw [dualLeviCivitaChristoffel_eq_half_alphaOne, dualAlphaOneChristoffel_zero_zero_zero]
  ring

/-- Levi-Civita Christoffel component `Γ^{(0)1}_{00}(ξ) = -1`. -/
@[simp]
theorem dualLeviCivitaChristoffel_zero_zero_one (θ : thetaDomain) :
    dualLeviCivitaChristoffel (dualCoordDiffeomorph θ) 0 0 1 = -1 := by
  rw [dualLeviCivitaChristoffel_eq_half_alphaOne, dualAlphaOneChristoffel_zero_zero_one]
  ring

/-- Levi-Civita Christoffel component `Γ^{(0)0}_{01}(ξ) = -1 / (2 σ²)`. -/
@[simp]
theorem dualLeviCivitaChristoffel_zero_one_zero (θ : thetaDomain) :
    dualLeviCivitaChristoffel (dualCoordDiffeomorph θ) 0 1 0 = -1 / (2 * (θ.1 1) ^ 2) := by
  rw [dualLeviCivitaChristoffel_eq_half_alphaOne, dualAlphaOneChristoffel_zero_one_zero]
  ring

/-- Levi-Civita Christoffel component `Γ^{(0)0}_{10}(ξ) = -1 / (2 σ²)`. -/
@[simp]
theorem dualLeviCivitaChristoffel_one_zero_zero (θ : thetaDomain) :
    dualLeviCivitaChristoffel (dualCoordDiffeomorph θ) 1 0 0 = -1 / (2 * (θ.1 1) ^ 2) := by
  rw [dualLeviCivitaChristoffel_eq_half_alphaOne, dualAlphaOneChristoffel_one_zero_zero]
  ring

/-- Levi-Civita Christoffel component `Γ^{(0)1}_{01}(ξ) = μ / σ²`. -/
@[simp]
theorem dualLeviCivitaChristoffel_zero_one_one (θ : thetaDomain) :
    dualLeviCivitaChristoffel (dualCoordDiffeomorph θ) 0 1 1 = (θ.1 0) / (θ.1 1) ^ 2 := by
  rw [dualLeviCivitaChristoffel_eq_half_alphaOne, dualAlphaOneChristoffel_zero_one_one]
  ring

/-- Levi-Civita Christoffel component `Γ^{(0)1}_{10}(ξ) = μ / σ²`. -/
@[simp]
theorem dualLeviCivitaChristoffel_one_zero_one (θ : thetaDomain) :
    dualLeviCivitaChristoffel (dualCoordDiffeomorph θ) 1 0 1 = (θ.1 0) / (θ.1 1) ^ 2 := by
  rw [dualLeviCivitaChristoffel_eq_half_alphaOne, dualAlphaOneChristoffel_one_zero_one]
  ring

/-- Levi-Civita Christoffel component `Γ^{(0)0}_{11}(ξ) = 0`. -/
@[simp]
theorem dualLeviCivitaChristoffel_one_one_zero (θ : thetaDomain) :
    dualLeviCivitaChristoffel (dualCoordDiffeomorph θ) 1 1 0 = 0 := by
  rw [dualLeviCivitaChristoffel_eq_half_alphaOne, dualAlphaOneChristoffel_one_one_zero]
  ring

/-- Levi-Civita Christoffel component `Γ^{(0)1}_{11}(ξ) = -1 / σ²`. -/
@[simp]
theorem dualLeviCivitaChristoffel_one_one_one (θ : thetaDomain) :
    dualLeviCivitaChristoffel (dualCoordDiffeomorph θ) 1 1 1 = -1 / (θ.1 1) ^ 2 := by
  rw [dualLeviCivitaChristoffel_eq_half_alphaOne, dualAlphaOneChristoffel_one_one_one]
  ring

/-- Covariant Riemann curvature component `R^{(0)}_{αβγη}(ξ) = G_d(R^{(0)}(∂_α, ∂_β) ∂_γ, ∂_η)` of
the Levi-Civita connection `dualLeviCivitaConnection` on `dualDomain`. -/
def dualLeviCivitaCurvatureComponent (ξ : dualDomain) (α β γ η : Fin 2) : ℝ :=
  dualFisherRiemannianMetric.inner ξ
    (dualLeviCivitaConnection.curvatureTensor ξ
      (dualCoordBasisVec ξ α) (dualCoordBasisVec ξ β) (dualCoordBasisVec ξ γ))
    (dualCoordBasisVec ξ η)

private theorem dualFisherRiemannianMetric_inner_coordBasis (ξ : dualDomain) (α β : Fin 2) :
    dualFisherRiemannianMetric.inner ξ (dualCoordBasisVec ξ α) (dualCoordBasisVec ξ β) =
      dualFisherMatrix ξ α β := by
  set θ := dualCoordDiffeomorph.symm ξ
  have hξ : ξ = dualCoordDiffeomorph θ := (dualCoordDiffeomorph.apply_symm_apply ξ).symm
  conv_lhs => rw [hξ]
  rw [dualFisherRiemannianMetric_inner θ, ← hξ]
  simp only [tangentSpaceCastModel_dualCoordBasisVec, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply]
  fin_cases α
  · fin_cases β
    · simp
    · simp
  · fin_cases β
    · simp
    · simp

/-- Exact closed-form Kulkarni--Nomizu formula for every covariant Riemann curvature component of
`dualLeviCivitaConnection`:
`R^{(0)}_{αβγη}(ξ) = (-1 / 2) * (g_{βγ}(ξ) g_{αη}(ξ) - g_{αγ}(ξ) g_{βη}(ξ))`. -/
theorem dualLeviCivitaCurvatureComponent_eq (ξ : dualDomain) (α β γ η : Fin 2) :
    dualLeviCivitaCurvatureComponent ξ α β γ η =
      (-1 / 2 : ℝ) *
        (dualFisherMatrix ξ β γ * dualFisherMatrix ξ α η -
          dualFisherMatrix ξ α γ * dualFisherMatrix ξ β η) := by
  rw [dualLeviCivitaCurvatureComponent]
  unfold dualLeviCivitaConnection
  let _ : RiemannianBundle (fun y : dualDomain ↦ TangentSpace (𝓡 2) y) :=
    ⟨dualFisherRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : dualDomain ↦ TangentSpace (𝓡 2) y) :=
    Bundle.instIsContMDiffRiemannianBundle dualFisherRiemannianMetric
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) ξ) = 2 := by
    rw [TauCeti.finrank_tangentSpace]
    simp
  have hscal : (CovariantDerivative.leviCivitaConnection (𝓡 2) dualDomain).scalarCurvature ξ =
      -1 := by
    rw [← Bundle.ContMDiffRiemannianMetric.scalarCurvature_def,
      scalarCurvature_dualFisherRiemannianMetric]
  rw [CovariantDerivative.curvatureTensor_eq_scalarCurvature_div_two_smul
    (CovariantDerivative.leviCivitaConnection (𝓡 2) dualDomain)
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 2)) hdim,
    hscal]
  simp only [map_smul, map_sub, smul_apply, sub_apply,
    smul_eq_mul, dualFisherRiemannianMetric.inner_riemannianBundle,
    dualFisherRiemannianMetric_inner_coordBasis]

/-- Vanishing of `R^{(0)}_{ααγη}(ξ) = 0` whenever the first two indices coincide (`8` components).
-/
@[simp]
theorem dualLeviCivitaCurvatureComponent_self_left (ξ : dualDomain) (α γ η : Fin 2) :
    dualLeviCivitaCurvatureComponent ξ α α γ η = 0 := by
  rw [dualLeviCivitaCurvatureComponent_eq]
  ring

/-- Vanishing of `R^{(0)}_{αβγγ}(ξ) = 0` whenever the last two indices coincide (`8` components). -/
@[simp]
theorem dualLeviCivitaCurvatureComponent_self_right (ξ : dualDomain) (α β γ : Fin 2) :
    dualLeviCivitaCurvatureComponent ξ α β γ γ = 0 := by
  rw [dualLeviCivitaCurvatureComponent_eq]
  ring

private theorem half_det_dualFisherMatrix (θ : thetaDomain) :
    (1 / 2 : ℝ) *
        (dualFisherMatrix (dualCoordDiffeomorph θ) 0 0 *
            dualFisherMatrix (dualCoordDiffeomorph θ) 1 1 -
          dualFisherMatrix (dualCoordDiffeomorph θ) 0 1 *
            dualFisherMatrix (dualCoordDiffeomorph θ) 1 0) =
      1 / (4 * (θ.1 1) ^ 6) := by
  have hdet := det_dualFisherMatrix θ
  rw [Matrix.det_fin_two] at hdet
  rw [hdet]
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  field_simp [hne]
  ring

/-- Non-zero Levi-Civita Riemann curvature component `R^{(0)}_{0101}(ξ) = 1 / (4 σ⁶)`. -/
@[simp]
theorem dualLeviCivitaCurvatureComponent_zero_one_zero_one (θ : thetaDomain) :
    dualLeviCivitaCurvatureComponent (dualCoordDiffeomorph θ) 0 1 0 1 =
      1 / (4 * (θ.1 1) ^ 6) := by
  rw [dualLeviCivitaCurvatureComponent_eq]
  linear_combination half_det_dualFisherMatrix θ

/-- Non-zero Levi-Civita Riemann curvature component `R^{(0)}_{1010}(ξ) = 1 / (4 σ⁶)`. -/
@[simp]
theorem dualLeviCivitaCurvatureComponent_one_zero_one_zero (θ : thetaDomain) :
    dualLeviCivitaCurvatureComponent (dualCoordDiffeomorph θ) 1 0 1 0 =
      1 / (4 * (θ.1 1) ^ 6) := by
  rw [dualLeviCivitaCurvatureComponent_eq]
  linear_combination half_det_dualFisherMatrix θ

/-- Non-zero Levi-Civita Riemann curvature component `R^{(0)}_{0110}(ξ) = -1 / (4 σ⁶)`. -/
@[simp]
theorem dualLeviCivitaCurvatureComponent_zero_one_one_zero (θ : thetaDomain) :
    dualLeviCivitaCurvatureComponent (dualCoordDiffeomorph θ) 0 1 1 0 =
      -1 / (4 * (θ.1 1) ^ 6) := by
  rw [dualLeviCivitaCurvatureComponent_eq]
  linear_combination -half_det_dualFisherMatrix θ

/-- Non-zero Levi-Civita Riemann curvature component `R^{(0)}_{1001}(ξ) = -1 / (4 σ⁶)`. -/
@[simp]
theorem dualLeviCivitaCurvatureComponent_one_zero_zero_one (θ : thetaDomain) :
    dualLeviCivitaCurvatureComponent (dualCoordDiffeomorph θ) 1 0 0 1 =
      -1 / (4 * (θ.1 1) ^ 6) := by
  rw [dualLeviCivitaCurvatureComponent_eq]
  linear_combination -half_det_dualFisherMatrix θ

/-- Normalized Gaussian/scalar curvature `𝒦^{(0)}(ξ) = (1 / 2) ∑ R^{(0)}_{αβγη} g^{αη} g^{βγ}` of
`dualLeviCivitaConnection` defined by Equation `(def1)` (`Manuscript.tex` line 649). -/
def dualLeviCivitaNormalizedScalarCurvature (ξ : dualDomain) : ℝ :=
  (1 / 2 : ℝ) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ η : Fin 2,
    dualLeviCivitaCurvatureComponent ξ α β γ η *
      (dualFisherMatrix ξ)⁻¹ α η * (dualFisherMatrix ξ)⁻¹ β γ

/-- Exact constant normalized Gaussian/scalar curvature `𝒦^{(0)}(ξ) = -1 / 2` of
`(dualDomain, G_d)` at every point `ξ ∈ dualDomain`. -/
@[simp]
theorem dualLeviCivitaNormalizedScalarCurvature_eq (ξ : dualDomain) :
    dualLeviCivitaNormalizedScalarCurvature ξ = -1 / 2 := by
  set θ := dualCoordDiffeomorph.symm ξ
  have hξ : ξ = dualCoordDiffeomorph θ := (dualCoordDiffeomorph.apply_symm_apply ξ).symm
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [hξ, dualLeviCivitaNormalizedScalarCurvature]
  simp only [Fin.sum_univ_two, dualLeviCivitaCurvatureComponent_self_left,
    dualLeviCivitaCurvatureComponent_self_right,
    dualLeviCivitaCurvatureComponent_zero_one_zero_one,
    dualLeviCivitaCurvatureComponent_one_zero_one_zero,
    dualLeviCivitaCurvatureComponent_zero_one_one_zero,
    dualLeviCivitaCurvatureComponent_one_zero_zero_one,
    inv_dualFisherMatrix, dualInvFisherMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add]
  field_simp [hne]
  ring

/-! ### Compiled refutations of the literal curvature formulas in `Manuscript.tex` -/

/-- Refutation of the literal printed component `R_{1212}(ξ) = 1 / (2 σ⁶)` (`Manuscript.tex` line
998) for Amari's `α = 1` connection `dualAlphaOneConnection` (`0 ≠ 1 / 2` at `(μ, σ) = (1, 1)`). -/
theorem not_literal_theorem5_alphaOne_R1212 :
    ¬ ∀ θ : thetaDomain,
      dualAlphaOneCurvatureComponent (dualCoordDiffeomorph θ) 0 1 0 1 =
        1 / (2 * (θ.1 1) ^ 6) := by
  intro h
  have hspec := h shiftedGaussianTheta
  rw [dualAlphaOneCurvatureComponent_eq_zero, shiftedGaussianTheta_coe, vec2_one] at hspec
  norm_num at hspec

/-- Refutation of the literal printed scalar curvature formula `𝒦` (`Manuscript.tex` lines
1005--1007) for Amari's `α = 1` connection `dualAlphaOneConnection` (`0 ≠ 211 / 4` at
`(μ, σ) = (1, 1)`). -/
theorem not_literal_theorem5_alphaOne_scalarCurvature :
    ¬ ∀ θ : thetaDomain,
      dualAlphaOneNormalizedScalarCurvature (dualCoordDiffeomorph θ) =
        (16 * (θ.1 0) ^ 2 * (θ.1 1) ^ 8 + 12 * (θ.1 0) ^ 4 + 6 * (θ.1 1) ^ 10 -
            (θ.1 0) * (θ.1 1) ^ 8 - 2 * (θ.1 0) ^ 2 * (θ.1 1) ^ 2 +
            10 * (θ.1 0) ^ 3 * (θ.1 1) ^ 6 + 92 * (θ.1 0) ^ 3 * (θ.1 1) ^ 8 +
            48 * (θ.1 0) ^ 5 * (θ.1 1) ^ 6) / (4 * (θ.1 1) ^ 10) +
          (12 * (θ.1 0) * (θ.1 1) ^ 10 + 24 * (θ.1 0) ^ 5 - 6 * (θ.1 0) ^ 3) /
            (4 * (θ.1 1) ^ 10) := by
  intro h
  have hspec := h shiftedGaussianTheta
  rw [dualAlphaOneNormalizedScalarCurvature_eq_zero, shiftedGaussianTheta_coe, vec2_zero,
    vec2_one] at hspec
  norm_num at hspec

/-- Refutation of the literal printed component `R_{1212}(ξ) = 1 / (2 σ⁶)` (`Manuscript.tex` line
998) for the Levi-Civita connection `dualLeviCivitaConnection` (`1 / 4 ≠ 1 / 2` at
`(μ, σ) = (1, 1)`). -/
theorem not_literal_theorem5_leviCivita_R1212 :
    ¬ ∀ θ : thetaDomain,
      dualLeviCivitaCurvatureComponent (dualCoordDiffeomorph θ) 0 1 0 1 =
        1 / (2 * (θ.1 1) ^ 6) := by
  intro h
  have hspec := h shiftedGaussianTheta
  rw [dualLeviCivitaCurvatureComponent_zero_one_zero_one, shiftedGaussianTheta_coe,
    vec2_one] at hspec
  norm_num at hspec

/-- Refutation of the literal printed scalar curvature formula `𝒦` (`Manuscript.tex` lines
1005--1007) for the Levi-Civita connection `dualLeviCivitaConnection` (`-1 / 2 ≠ 211 / 4` at
`(μ, σ) = (1, 1)`). -/
theorem not_literal_theorem5_leviCivita_scalarCurvature :
    ¬ ∀ θ : thetaDomain,
      dualLeviCivitaNormalizedScalarCurvature (dualCoordDiffeomorph θ) =
        (16 * (θ.1 0) ^ 2 * (θ.1 1) ^ 8 + 12 * (θ.1 0) ^ 4 + 6 * (θ.1 1) ^ 10 -
            (θ.1 0) * (θ.1 1) ^ 8 - 2 * (θ.1 0) ^ 2 * (θ.1 1) ^ 2 +
            10 * (θ.1 0) ^ 3 * (θ.1 1) ^ 6 + 92 * (θ.1 0) ^ 3 * (θ.1 1) ^ 8 +
            48 * (θ.1 0) ^ 5 * (θ.1 1) ^ 6) / (4 * (θ.1 1) ^ 10) +
          (12 * (θ.1 0) * (θ.1 1) ^ 10 + 24 * (θ.1 0) ^ 5 - 6 * (θ.1 0) ^ 3) /
            (4 * (θ.1 1) ^ 10) := by
  intro h
  have hspec := h shiftedGaussianTheta
  rw [dualLeviCivitaNormalizedScalarCurvature_eq, shiftedGaussianTheta_coe, vec2_zero,
    vec2_one] at hspec
  norm_num at hspec

end Papers.arxiv_2507_08141
