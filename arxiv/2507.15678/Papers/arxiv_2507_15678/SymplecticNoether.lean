module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Mohamed Aboussalah, Abdessalam
   Ed-dib, "GeoHNNs: Geometric Hamiltonian Neural Networks", arXiv:2507.15678 (v1),
   https://arxiv.org/abs/2507.15678. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15678.Defs
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hyperregular
public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Topology.FiberBundle.Countable
public import TauCeti.Topology.FiberBundle.Separation

import Papers.arxiv_2507_15678.LagrangianHamiltonian
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Regular Lagrangians, Fiber-Hessian IVPs, Liouville's Theorem, and Noether's Theorem

This module formalizes in Lean with standard Lean axioms the general regular and hyperregular
Lagrangian Legendre theory, the Example A.21 coordinate fiber-Hessian IVP reduction and an
anharmonic quartic-velocity witness, Liouville's volume-preservation theorem, and Lagrangian and
symplectic moment-map Noether conservation laws for Aboussalah and Ed-dib, *GeoHNNs: Geometric
Hamiltonian Neural Networks* (`arXiv:2507.15678v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_15678`:
* `isRegularLagrangian_iff_fiberHessian`, `hamiltonian_of_isHyperregular_legendreMap`,
  `isLocalDiffeomorphAt_legendreMap_iff`, `isLocalDiffeomorph_legendreMap_iff_isRegular`,
  `isHyperregularLagrangian_iff_exists_legendreDiffeomorph`,
  `legendreDiffeomorph_of_isHyperregular`, `coe_legendreDiffeomorph_of_isHyperregular`,
  `hamiltonian_of_isHyperregular_eq_comp_symm`, `contMDiff_hamiltonian_of_isHyperregular`,
  `mpullback_legendreMap_symplecticForm_eq_cartanTwoForm`,
  `isRegularLagrangian_isSymplectic_cartanTwoForm`,
  `mfderiv_legendreMap_hamiltonianVectorField_of_isHyperregular`,
  `isMIntegralCurve_legendreMap_comp_iff_of_isHyperregular`: general regular and hyperregular
  Lagrangians, Legendre diffeomorphisms, Cartan symplectic 2-form, and flow equivalence.
* `lagrangianVectorField`, `isHamiltonianVectorField_lagrangianVectorField`,
  `lagrangianEnergy_conserved_along_ivp`, `lagrangianLift`, `fiberHessian_lagrangianLift`,
  `isRegularLagrangian_lagrangianLift_iff`, `eulerLagrangeAcceleration`,
  `eulerLagrange_iff_eq_eulerLagrangeAcceleration`, `hasDerivAt_eulerLagrangeIVP_iff`,
  `anharmonicLagrangian`, `contMDiff_anharmonicLagrangian`, `legendreMap_anharmonicLagrangian_snd`,
  `fiberHessian_anharmonicLagrangian`, `anharmonicLagrangian_isRegular`,
  `anharmonicLagrangian_isHyperregular`: Lagrangian IVP on $TQ$, fiber-Hessian acceleration
  reduction, and quartic-velocity non-quadratic witness.
* `liouvilleMeasure_preserves_globalFlow`, `finrank_cotangentModel_eq_two_mul`,
  `liouvilleMeasure_cotangentBundle_preserves_globalFlow`,
  `liouvilleMeasure_constSmooth_eq_addHaar`, `liouvilleMeasure_stdSymplecticForm_eq_volume`,
  `sphere_hamiltonianVectorField_isComplete`, `sphere_liouvilleMeasure_preserves_globalFlow`,
  `oscillatorEvolution_preserves_liouvilleMeasure`: Liouville's phase-space volume preservation
  on symplectic manifolds, $T^*Q$, $S^2$, and oscillators.
* `noetherCharge_conserved_of_eulerLagrange`, `noether_linear_momentum_conserved`,
  `noether_galilean_boost_conserved`, `noether_rotational_momentum_conserved`,
  `momentMap_apply_conserved_along_hamiltonianIVP`, `momentMap_conserved_along_hamiltonianIVP`,
  `translationMomentMap_conserved_along_hamiltonianIVP`,
  `linearMomentMap_conserved_along_hamiltonianIVP`,
  `sphereRotationMomentMap_conserved_along_hamiltonianIVP`: Lagrangian and symplectic moment-map
  Noether conservation laws (linear momentum, Galilean boost, rotational and $\mathrm{SO}(3)$
  symmetries).

## Source correspondence

* `Project/Sections/background.tex:105--112`, `mathematical_formalism.tex:225--238`:
  `isRegularLagrangian_iff_fiberHessian`, `hamiltonian_of_isHyperregular_legendreMap`,
  `isLocalDiffeomorphAt_legendreMap_iff`, `isLocalDiffeomorph_legendreMap_iff_isRegular`,
  `isHyperregularLagrangian_iff_exists_legendreDiffeomorph`,
  `legendreDiffeomorph_of_isHyperregular`, `hamiltonian_of_isHyperregular_eq_comp_symm`,
  `contMDiff_hamiltonian_of_isHyperregular`,
  `mpullback_legendreMap_symplecticForm_eq_cartanTwoForm`,
  `isRegularLagrangian_isSymplectic_cartanTwoForm`,
  `mfderiv_legendreMap_hamiltonianVectorField_of_isHyperregular`,
  `isMIntegralCurve_legendreMap_comp_iff_of_isHyperregular`.
* `Project/Sections/mathematical_formalism.tex:180--200` (Example A.21):
  `lagrangianVectorField`, `isHamiltonianVectorField_lagrangianVectorField`,
  `lagrangianEnergy_conserved_along_ivp`, `lagrangianLift`, `fiberHessian_lagrangianLift`,
  `isRegularLagrangian_lagrangianLift_iff`, `eulerLagrangeAcceleration`,
  `eulerLagrange_iff_eq_eulerLagrangeAcceleration`, `hasDerivAt_eulerLagrangeIVP_iff`,
  `anharmonicLagrangian`, `anharmonicLagrangian_isRegular`, `anharmonicLagrangian_isHyperregular`.
* `Project/Sections/introduction.tex:3, 5`, `background.tex:130`:
  `liouvilleMeasure_preserves_globalFlow`, `liouvilleMeasure_cotangentBundle_preserves_globalFlow`,
  `liouvilleMeasure_stdSymplecticForm_eq_volume`, `sphere_liouvilleMeasure_preserves_globalFlow`,
  `oscillatorEvolution_preserves_liouvilleMeasure`, `noetherCharge_conserved_of_eulerLagrange`,
  `noether_linear_momentum_conserved`, `noether_galilean_boost_conserved`,
  `noether_rotational_momentum_conserved`, `momentMap_apply_conserved_along_hamiltonianIVP`,
  `momentMap_conserved_along_hamiltonianIVP`, `translationMomentMap_conserved_along_hamiltonianIVP`,
  `linearMomentMap_conserved_along_hamiltonianIVP`,
  `sphereRotationMomentMap_conserved_along_hamiltonianIVP`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_15678

open Bundle Set MeasureTheory
open scoped ContDiff Manifold Topology RealInnerProductSpace

/-! ### 1. General Regular and Hyperregular Lagrangians -/

section RegularAndHyperregular
section GeneralField
variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
/-- A Lagrangian is regular iff its fiber Hessian is invertible at every tangent vector. -/
theorem isRegularLagrangian_iff_fiberHessian (L : TangentBundle I M → 𝕜) :
    TauCeti.IsRegularLagrangian L ↔
      ∀ v : TangentBundle I M, (TauCeti.fiberHessian L v).IsInvertible :=
  TauCeti.isRegularLagrangian_iff
/-- The Hamiltonian `H = E_L ∘ FL⁻¹` of a hyperregular Lagrangian satisfies `H(FL(v)) = E_L(v)`. -/
theorem hamiltonian_of_isHyperregular_legendreMap {L : TangentBundle I M → 𝕜}
    (h : TauCeti.IsHyperregularLagrangian L) (v : TangentBundle I M) :
    h.hamiltonian (TauCeti.legendreMap L v) = TauCeti.lagrangianEnergy L v :=
  h.hamiltonian_legendreMap v
end GeneralField

section LocalDiffeo
variable {𝕜 E H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {L : TangentBundle I M → 𝕜} {m n : WithTop ℕ∞}
  [IsManifold I.tangent m (TangentBundle I M)]
  [IsManifold (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) m (TauCeti.CotangentBundle I M)]
/-- `FL` of a `C^n` Lagrangian is a `C^m` local diffeo at interior `v` iff `fiberHessian` is
invertible. -/
theorem isLocalDiffeomorphAt_legendreMap_iff (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L)
    (hmn : m + 1 ≤ n) (hm : 1 ≤ m) {v : TangentBundle I M} (hv : I.tangent.IsInteriorPoint v) :
    IsLocalDiffeomorphAt I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) m (TauCeti.legendreMap L) v ↔
      (TauCeti.fiberHessian L v).IsInvertible :=
  TauCeti.isLocalDiffeomorphAt_legendreMap_iff hL hmn hm hv
/-- On a boundaryless manifold, `FL` of a `C^n` Lagrangian is a `C^m` local diffeo iff `L` is
regular. -/
theorem isLocalDiffeomorph_legendreMap_iff_isRegular
    [BoundarylessManifold I.tangent (TangentBundle I M)]
    (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) n L) (hmn : m + 1 ≤ n) (hm : 1 ≤ m) :
    IsLocalDiffeomorph I.tangent (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) m (TauCeti.legendreMap L) ↔
      TauCeti.IsRegularLagrangian L :=
  TauCeti.isLocalDiffeomorph_legendreMap_iff hL hmn hm
end LocalDiffeo

section HyperregularDiffeo
variable {𝕜 E H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I.tangent (TangentBundle I M)]
  {L : TangentBundle I M → 𝕜}
/-- A smooth Lagrangian on a boundaryless manifold is hyperregular iff `FL : TM ≃ T*M` is a
global smooth diffeomorphism. -/
theorem isHyperregularLagrangian_iff_exists_legendreDiffeomorph
    (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) ∞ L) :
    TauCeti.IsHyperregularLagrangian L ↔
      ∃ Φ : TangentBundle I M ≃ₘ⟮I.tangent, I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)⟯ TauCeti.CotangentBundle I M,
        ⇑Φ = TauCeti.legendreMap L :=
  TauCeti.isHyperregularLagrangian_iff_exists_diffeomorph hL
/-- Global Legendre diffeomorphism `FL : TM ≃ T*M` of a smooth hyperregular Lagrangian. -/
noncomputable def legendreDiffeomorph_of_isHyperregular
    (h : TauCeti.IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) ∞ L) :
    TangentBundle I M ≃ₘ⟮I.tangent, I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)⟯ TauCeti.CotangentBundle I M :=
  h.legendreDiffeomorph hL
/-- Underlying map of `legendreDiffeomorph_of_isHyperregular` is `TauCeti.legendreMap L`. -/
@[simp] theorem coe_legendreDiffeomorph_of_isHyperregular
    (h : TauCeti.IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) ∞ L) :
    ⇑(legendreDiffeomorph_of_isHyperregular h hL) = TauCeti.legendreMap L :=
  h.coe_legendreDiffeomorph hL
/-- Hamiltonian `H = E_L ∘ FL⁻¹` of a smooth hyperregular Lagrangian. -/
theorem hamiltonian_of_isHyperregular_eq_comp_symm
    (h : TauCeti.IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) ∞ L) :
    h.hamiltonian =
      TauCeti.lagrangianEnergy L ∘ (legendreDiffeomorph_of_isHyperregular h hL).symm :=
  h.hamiltonian_eq_comp_symm hL
/-- Hamiltonian `H = E_L ∘ FL⁻¹` of a smooth hyperregular Lagrangian is smooth. -/
theorem contMDiff_hamiltonian_of_isHyperregular
    (h : TauCeti.IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) ∞ L) :
    ContMDiff (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝓘(𝕜, 𝕜) ∞ h.hamiltonian :=
  h.contMDiff_hamiltonian hL
end HyperregularDiffeo

section RealCartan
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {L : TangentBundle I M → ℝ}
/-- The Legendre map pulls back the canonical symplectic form of `T*M` to `ω_L = -dθ_L`. -/
theorem mpullback_legendreMap_symplecticForm_eq_cartanTwoForm
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    TauCeti.SmoothForm.mpullback (TauCeti.legendreMap L) (TauCeti.contMDiff_legendreMap hL le_rfl)
        (TauCeti.CotangentBundle.symplecticForm I M) =
      TauCeti.cartanTwoForm L hL :=
  TauCeti.mpullback_legendreMap_symplecticForm hL
/-- The Cartan 2-form `ω_L` of a smooth regular real Lagrangian is symplectic. -/
theorem isRegularLagrangian_isSymplectic_cartanTwoForm [CompleteSpace E]
    [BoundarylessManifold I.tangent (TangentBundle I M)]
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : TauCeti.IsRegularLagrangian L) :
    (TauCeti.cartanTwoForm L hL).IsSymplectic :=
  hreg.isSymplectic_cartanTwoForm hL
/-- For a finite-dimensional hyperregular Lagrangian, `d(FL)` pushes `X_{E_L}` to `X_H`. -/
theorem mfderiv_legendreMap_hamiltonianVectorField_of_isHyperregular [FiniteDimensional ℝ E]
    [BoundarylessManifold I.tangent (TangentBundle I M)]
    (h : TauCeti.IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    (v : TangentBundle I M) :
    mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.legendreMap L) v
        ((TauCeti.cartanTwoForm L hL).hamiltonianVectorField (TauCeti.lagrangianEnergy L) v) =
      (TauCeti.CotangentBundle.symplecticForm I M).hamiltonianVectorField h.hamiltonian
        (TauCeti.legendreMap L v) :=
  h.mfderiv_legendreMap_hamiltonianVectorField hL v
/-- A curve `γ` in `TM` is an integral curve of `X_{E_L}` iff `FL ∘ γ` is one of `X_H`. -/
theorem isMIntegralCurve_legendreMap_comp_iff_of_isHyperregular [FiniteDimensional ℝ E]
    [BoundarylessManifold I.tangent (TangentBundle I M)]
    (h : TauCeti.IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    {γ : ℝ → TangentBundle I M} :
    IsMIntegralCurve (TauCeti.legendreMap L ∘ γ)
        ((TauCeti.CotangentBundle.symplecticForm I M).hamiltonianVectorField h.hamiltonian) ↔
      IsMIntegralCurve γ
        ((TauCeti.cartanTwoForm L hL).hamiltonianVectorField (TauCeti.lagrangianEnergy L)) :=
  h.isMIntegralCurve_legendreMap_comp_iff hL
end RealCartan
end RegularAndHyperregular

/-! ### 2. Example A.21: Lagrangian First-Order IVP & Fiber-Hessian Acceleration -/

section ExampleA21
section ManifoldLagrangianIVP
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
/-- Lagrangian vector field `X_L` on `TM`, the Hamiltonian vector field of `E_L` for `ω_L`. -/
noncomputable def lagrangianVectorField (L : TangentBundle I M → ℝ)
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (v : TangentBundle I M) :
    TangentSpace I.tangent v :=
  (TauCeti.cartanTwoForm L hL).hamiltonianVectorField (TauCeti.lagrangianEnergy L) v
theorem lagrangianVectorField_def (L : TangentBundle I M → ℝ)
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    lagrangianVectorField L hL =
      (TauCeti.cartanTwoForm L hL).hamiltonianVectorField (TauCeti.lagrangianEnergy L) := by
  rfl
@[simp] theorem lagrangianVectorField_apply (L : TangentBundle I M → ℝ)
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (v : TangentBundle I M) :
    lagrangianVectorField L hL v =
      (TauCeti.cartanTwoForm L hL).hamiltonianVectorField (TauCeti.lagrangianEnergy L) v := by
  rfl
/-- For a smooth regular Lagrangian, `lagrangianVectorField L hL` is Hamiltonian for `E_L`. -/
theorem isHamiltonianVectorField_lagrangianVectorField [FiniteDimensional ℝ E]
    [BoundarylessManifold I.tangent (TangentBundle I M)] {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : TauCeti.IsRegularLagrangian L) :
    (TauCeti.cartanTwoForm L hL).IsHamiltonianVectorField (TauCeti.lagrangianEnergy L)
      (lagrangianVectorField L hL) := by
  have hω := (hreg.isSymplectic_cartanTwoForm hL).isNondegenerate
  exact hω.isHamiltonianVectorField_hamiltonianVectorField (TauCeti.lagrangianEnergy L)
/-- Conservation of Lagrangian energy `E_L` along solutions of `γ' = X_L(γ)` on `calI`. -/
theorem lagrangianEnergy_conserved_along_ivp [FiniteDimensional ℝ E]
    [BoundarylessManifold I.tangent (TangentBundle I M)] {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : TauCeti.IsRegularLagrangian L)
    {calI : Set ℝ} {t₀ : ℝ} {v₀ : TangentBundle I M} {γ : ℝ → TangentBundle I M}
    (hconn : IsPreconnected calI) (ht₀ : t₀ ∈ calI)
    (hsol : IsManifoldIVPSolution I.tangent (lagrangianVectorField L hL) calI t₀ v₀ γ)
    {t : ℝ} (ht : t ∈ calI) :
    TauCeti.lagrangianEnergy L (γ t) = TauCeti.lagrangianEnergy L v₀ :=
  hamiltonian_conserved_along_ivp (hreg.isSymplectic_cartanTwoForm hL) hconn ht₀ hsol
    (fun s _ ↦ (TauCeti.contMDiff_lagrangianEnergy (m := ∞) hL le_rfl _).mdifferentiableAt
      (by simp)) ht
end ManifoldLagrangianIVP

section CoordinateAcceleration
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Lift of an autonomous coordinate Lagrangian `L_aut : E × E → ℝ` to `TE`. -/
def lagrangianLift (L_aut : E × E → ℝ) (z : TangentBundle 𝓘(ℝ, E) E) : ℝ :=
  L_aut (z.proj, z.2)
theorem lagrangianLift_def (L_aut : E × E → ℝ) :
    lagrangianLift E L_aut = fun z ↦ L_aut (z.proj, z.2) := by rfl
@[simp] theorem lagrangianLift_apply (L_aut : E × E → ℝ) (z : TangentBundle 𝓘(ℝ, E) E) :
    lagrangianLift E L_aut z = L_aut (z.proj, z.2) := by rfl
/-- The fiber Hessian of `lagrangianLift E L_aut` is the second velocity derivative of `L_aut`.
-/
theorem fiberHessian_lagrangianLift (L_aut : E × E → ℝ) (z : TangentBundle 𝓘(ℝ, E) E) :
    TauCeti.fiberHessian (lagrangianLift E L_aut) z =
      fderiv ℝ (fderiv ℝ (fun w : E ↦ L_aut (z.proj, w))) z.2 := by
  rw [TauCeti.fiberHessian_def]; simp_rw [lagrangianLift_apply]; rfl
/-- `lagrangianLift E L_aut` is regular iff the second velocity derivative is everywhere
invertible. -/
theorem isRegularLagrangian_lagrangianLift_iff (L_aut : E × E → ℝ) :
    TauCeti.IsRegularLagrangian (lagrangianLift E L_aut) ↔
      ∀ q v : E, (fderiv ℝ (fderiv ℝ (fun w : E ↦ L_aut (q, w))) v).IsInvertible := by
  rw [TauCeti.isRegularLagrangian_iff]; simp_rw [fiberHessian_lagrangianLift]
  exact ⟨fun h q v ↦ h (TotalSpace.mk' E q v), fun h z ↦ h z.proj z.2⟩
/-- Explicit Euler--Lagrange acceleration `(∂²L/∂v²)⁻¹ (∂L/∂q - ∂²L/(∂q ∂v) v)`. -/
noncomputable def eulerLagrangeAcceleration (L_aut : E × E → ℝ) (z : E × E) : E :=
  (TauCeti.fiberHessian (lagrangianLift E L_aut) (TotalSpace.mk' E z.1 z.2)).inverse
    (fderiv ℝ (fun y ↦ L_aut (y, z.2)) z.1 -
      fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ L_aut (y, u)) z.2) z.1 z.2)
theorem eulerLagrangeAcceleration_def (L_aut : E × E → ℝ) :
    eulerLagrangeAcceleration E L_aut = fun z ↦
      (TauCeti.fiberHessian (lagrangianLift E L_aut) (TotalSpace.mk' E z.1 z.2)).inverse
        (fderiv ℝ (fun y ↦ L_aut (y, z.2)) z.1 -
          fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ L_aut (y, u)) z.2) z.1 z.2) := by rfl
@[simp] theorem eulerLagrangeAcceleration_apply (L_aut : E × E → ℝ) (q v : E) :
    eulerLagrangeAcceleration E L_aut (q, v) =
      (TauCeti.fiberHessian (lagrangianLift E L_aut) (TotalSpace.mk' E q v)).inverse
        (fderiv ℝ (fun y ↦ L_aut (y, v)) q -
          fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ L_aut (y, u)) v) q v) := by rfl
variable {E}
/-- Expanding `d/dt (∂_v L(q, v))` shows Euler--Lagrange holds iff
`v'(t) = eulerLagrangeAcceleration E L_aut (q t, v t)`. -/
theorem eulerLagrange_iff_eq_eulerLagrangeAcceleration
    {L_aut : E × E → ℝ} {q v : ℝ → E} {t : ℝ} {a : E}
    (hL : ContDiffAt ℝ 2 L_aut (q t, v t))
    (hreg : (TauCeti.fiberHessian (lagrangianLift E L_aut)
      (TotalSpace.mk' E (q t) (v t))).IsInvertible)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L_aut (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ L_aut (y, v t)) (q t)) t ↔
      a = eulerLagrangeAcceleration E L_aut (q t, v t) := by
  let F : E × E → (E →L[ℝ] ℝ) := fun p ↦ fderiv ℝ (fun u ↦ L_aut (p.1, u)) p.2
  let Φ : (E × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E)
  have hF_ev : F =ᶠ[nhds (q t, v t)] fun p ↦ Φ (fderiv ℝ L_aut p) :=
    (hL.eventually_differentiableAt (by decide)).mono fun p hp ↦ TauCeti.fderiv_slice_right hp
  have hDf : DifferentiableAt ℝ (fderiv ℝ L_aut) (q t, v t) :=
    (hL.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hF_diff : DifferentiableAt ℝ F (q t, v t) :=
    (Φ.differentiableAt.comp (q t, v t) hDf).congr_of_eventuallyEq hF_ev
  have hcurve : HasDerivAt (F ∘ fun s ↦ (q s, v s)) (fderiv ℝ F (q t, v t) (v t, a)) t :=
    hF_diff.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)
  have hsplit : fderiv ℝ F (q t, v t) (v t, a) =
      fderiv ℝ F (q t, v t) (v t, 0) + fderiv ℝ F (q t, v t) (0, a) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hsl : fderiv ℝ F (q t, v t) (v t, 0) = fderiv ℝ (fun y ↦ F (y, v t)) (q t) (v t) := by
    rw [TauCeti.fderiv_slice_left hF_diff]; rfl
  have hsr : fderiv ℝ F (q t, v t) (0, a) = fderiv ℝ (fun u ↦ F (q t, u)) (v t) a := by
    rw [TauCeti.fderiv_slice_right hF_diff]; rfl
  rw [hsplit, hsl, hsr] at hcurve
  change HasDerivAt (fun s ↦ F (q s, v s))
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ L_aut (y, u)) (v t)) (q t) (v t) +
        fderiv ℝ (fderiv ℝ (fun w : E ↦ L_aut (q t, w))) (v t) a) t at hcurve
  have hreg' : (fderiv ℝ (fderiv ℝ (fun w : E ↦ L_aut (q t, w))) (v t)).IsInvertible := by
    rw [← fiberHessian_lagrangianLift E L_aut (TotalSpace.mk' E (q t) (v t))]
    exact hreg
  have ha_eq : eulerLagrangeAcceleration E L_aut (q t, v t) =
      (fderiv ℝ (fderiv ℝ (fun w : E ↦ L_aut (q t, w))) (v t)).inverse
        (fderiv ℝ (fun y ↦ L_aut (y, v t)) (q t) -
          fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ L_aut (y, u)) (v t)) (q t) (v t)) := by
    rw [eulerLagrangeAcceleration_apply, fiberHessian_lagrangianLift]; rfl
  constructor
  · intro hEL
    apply hreg'.injective
    rw [eq_sub_of_add_eq' (hcurve.unique hEL), ha_eq, hreg'.self_apply_inverse]
  · intro ha
    rw [ha, ha_eq, hreg'.self_apply_inverse, add_sub_cancel] at hcurve
    exact hcurve
/-- First-order IVP `(q, v)' = (v, a_EL(q, v))` iff `q' = v` and Euler--Lagrange holds. -/
theorem hasDerivAt_eulerLagrangeIVP_iff
    {L_aut : E × E → ℝ} {q v : ℝ → E} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L_aut (q t, v t))
    (hreg : (TauCeti.fiberHessian (lagrangianLift E L_aut)
      (TotalSpace.mk' E (q t) (v t))).IsInvertible)
    (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun s ↦ (q s, v s)) (v t, eulerLagrangeAcceleration E L_aut (q t, v t)) t ↔
      HasDerivAt q (v t) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L_aut (q s, u)) (v s))
          (fderiv ℝ (fun y ↦ L_aut (y, v t)) (q t)) t := by
  constructor
  · intro h
    exact ⟨h.fst, (eulerLagrange_iff_eq_eulerLagrangeAcceleration hL hreg h.fst h.snd).2 rfl⟩
  · rintro ⟨hq, hEL⟩
    exact hq.prodMk
      ((eulerLagrange_iff_eq_eulerLagrangeAcceleration hL hreg hq hv.hasDerivAt).1 hEL ▸
        hv.hasDerivAt)
end CoordinateAcceleration

section AnharmonicWitness
/-- Non-quadratic, quartic-velocity regular and hyperregular Lagrangian on `ℝ`:
`L(q, v) = ½ v² + ¼ v⁴ - ½ q²`. -/
noncomputable def anharmonicLagrangian (z : TangentBundle 𝓘(ℝ, ℝ) ℝ) : ℝ :=
  lagrangianLift ℝ (fun p : ℝ × ℝ ↦ 2⁻¹ * p.2 ^ 2 + 4⁻¹ * p.2 ^ 4 - 2⁻¹ * p.1 ^ 2) z
theorem anharmonicLagrangian_def : anharmonicLagrangian =
    lagrangianLift ℝ (fun p : ℝ × ℝ ↦ 2⁻¹ * p.2 ^ 2 + 4⁻¹ * p.2 ^ 4 - 2⁻¹ * p.1 ^ 2) := by
  rfl
@[simp] theorem anharmonicLagrangian_apply (q v : ℝ) :
    anharmonicLagrangian (TotalSpace.mk' ℝ q v) = 2⁻¹ * v ^ 2 + 4⁻¹ * v ^ 4 - 2⁻¹ * q ^ 2 := by
  rfl
/-- The anharmonic quartic-velocity Lagrangian is smooth on `Tℝ`. -/
theorem contMDiff_anharmonicLagrangian :
    ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞ anharmonicLagrangian := by
  let f : ℝ × ℝ → ℝ := fun p ↦ 2⁻¹ * p.2 ^ 2 + 4⁻¹ * p.2 ^ 4 - 2⁻¹ * p.1 ^ 2
  have hf : ContDiff ℝ ∞ f :=
    ((contDiff_const.mul (contDiff_snd.pow 2)).add
      (contDiff_const.mul (contDiff_snd.pow 4))).sub (contDiff_const.mul (contDiff_fst.pow 2))
  have hcomp : anharmonicLagrangian = f ∘ (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)) := by
    ext z
    rw [anharmonicLagrangian_def, lagrangianLift_apply, Function.comp_apply,
      tangentBundleModelSpaceHomeomorph_coe]
    rfl
  rw [hcomp]
  exact hf.contMDiff.comp contMDiff_tangentBundleModelSpaceHomeomorph
/-- Conjugate momentum of `anharmonicLagrangian`: `FL(q, v) = (q, (v + v³) dx)`. -/
theorem legendreMap_anharmonicLagrangian_snd (z : TangentBundle 𝓘(ℝ, ℝ) ℝ) (w : ℝ) :
    (TauCeti.legendreMap anharmonicLagrangian z).2 w =
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) z).2 +
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) z).2 ^ 3) * w := by
  rw [TauCeti.legendreMap_snd]
  let v : ℝ := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) z).2
  have hf : HasDerivAt (fun u : ℝ ↦ 2⁻¹ * u ^ 2 + 4⁻¹ * u ^ 4 - 2⁻¹ * z.proj ^ 2)
      (v + v ^ 3) v :=
    ((((hasDerivAt_pow 2 v).const_mul (2⁻¹ : ℝ)).add
      ((hasDerivAt_pow 4 v).const_mul (4⁻¹ : ℝ))).sub_const (2⁻¹ * z.proj ^ 2)).congr_deriv
      (by ring)
  have hfn : (fun u : ℝ ↦ anharmonicLagrangian (TotalSpace.mk' ℝ z.proj u)) =
      fun u : ℝ ↦ 2⁻¹ * u ^ 2 + 4⁻¹ * u ^ 4 - 2⁻¹ * z.proj ^ 2 := by
    funext u; rfl
  change fderiv ℝ (fun u : ℝ ↦ anharmonicLagrangian (TotalSpace.mk' ℝ z.proj u)) v w = _
  rw [hfn, hf.hasFDerivAt.fderiv]
  simp [mul_comm, v]
private lemma fderiv_fderiv_anharmonic (q v u w : ℝ) :
    (fderiv ℝ (fderiv ℝ fun t : ℝ ↦ 2⁻¹ * t ^ 2 + 4⁻¹ * t ^ 4 - 2⁻¹ * q ^ 2) v u) w =
      (1 + 3 * v ^ 2) * u * w := by
  have hfn : fderiv ℝ (fun t : ℝ ↦ 2⁻¹ * t ^ 2 + 4⁻¹ * t ^ 4 - 2⁻¹ * q ^ 2) =
      fun t : ℝ ↦ (t + t ^ 3) • ContinuousLinearMap.id ℝ ℝ := by
    funext t
    have hd : HasDerivAt (fun s : ℝ ↦ 2⁻¹ * s ^ 2 + 4⁻¹ * s ^ 4 - 2⁻¹ * q ^ 2) (t + t ^ 3) t :=
      (((hasDerivAt_pow 2 t).const_mul (2⁻¹ : ℝ)).add
        ((hasDerivAt_pow 4 t).const_mul (4⁻¹ : ℝ)) |>.sub_const _).congr_deriv (by ring)
    apply ContinuousLinearMap.ext; intro x
    rw [hd.hasFDerivAt.fderiv]
    simp [smul_eq_mul, mul_comm]
  have hd : HasDerivAt (fun t : ℝ ↦ (t + t ^ 3) • ContinuousLinearMap.id ℝ ℝ)
      ((1 + 3 * v ^ 2) • ContinuousLinearMap.id ℝ ℝ) v := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ t + t ^ 3) (1 + 3 * v ^ 2) v := by
      simpa using (hasDerivAt_id v).fun_add (hasDerivAt_pow 3 v)
    simpa using hpoly.smul_const (ContinuousLinearMap.id ℝ ℝ)
  rw [hfn, hd.hasFDerivAt.fderiv]
  simp [smul_eq_mul]
  ring
/-- Fiber Hessian of `anharmonicLagrangian`: `∂²L/∂v²(q, v)(u, w) = (1 + 3 v²) u w`. -/
theorem fiberHessian_anharmonicLagrangian (q v u w : ℝ) :
    TauCeti.fiberHessian anharmonicLagrangian (TotalSpace.mk' ℝ q v) u w =
      (1 + 3 * v ^ 2) * u * w := by
  rw [anharmonicLagrangian_def, fiberHessian_lagrangianLift]
  exact fderiv_fderiv_anharmonic q v u w
/-- `anharmonicLagrangian` is regular everywhere since `1 + 3 v² ≥ 1 > 0`. -/
theorem anharmonicLagrangian_isRegular : TauCeti.IsRegularLagrangian anharmonicLagrangian := by
  rw [anharmonicLagrangian_def, isRegularLagrangian_lagrangianLift_iff]
  intro q v
  have hpos : 0 < 1 + 3 * v ^ 2 := by positivity
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ((1 + 3 * v ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ).comp
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))) ?_ ?_
  · apply ContinuousLinearMap.ext; intro f
    apply ContinuousLinearMap.ext; intro w
    have hfw : f w = w * f (1 : ℝ) := by simpa [smul_eq_mul] using f.map_smul w (1 : ℝ)
    change (fderiv ℝ (fderiv ℝ fun t : ℝ ↦ 2⁻¹ * t ^ 2 + 4⁻¹ * t ^ 4 - 2⁻¹ * q ^ 2) v)
      ((1 + 3 * v ^ 2)⁻¹ * f 1) w = f w
    erw [fderiv_fderiv_anharmonic q v ((1 + 3 * v ^ 2)⁻¹ * f 1) w, hfw]
    field_simp [hpos.ne']
  · apply ContinuousLinearMap.ext; intro u
    change (1 + 3 * v ^ 2)⁻¹ * (fderiv ℝ (fderiv ℝ
      fun t : ℝ ↦ 2⁻¹ * t ^ 2 + 4⁻¹ * t ^ 4 - 2⁻¹ * q ^ 2) v u) 1 = u
    erw [fderiv_fderiv_anharmonic q v u 1, mul_one]
    field_simp [hpos.ne']
private lemma anharmonic_cubic_bijective : Function.Bijective (fun t : ℝ ↦ t + t ^ 3) := by
  refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
  · have hdiff : (a - b) * (1 + a ^ 2 + a * b + b ^ 2) = 0 := by nlinarith
    have hpos : 0 < 1 + a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
  · let R : ℝ := |c| + 1
    have hR : 0 ≤ R := by positivity
    have hc1 : -R ≤ c := by dsimp [R]; linarith [neg_abs_le c]
    have hc2 : c ≤ R := by dsimp [R]; linarith [le_abs_self c]
    have hlo : (-R) + (-R) ^ 3 ≤ c := by
      have : (-R) ^ 3 ≤ 0 := by nlinarith [sq_nonneg R, hR]
      nlinarith [sq_nonneg R, hR]
    have hhi : c ≤ R + R ^ 3 := by nlinarith [pow_nonneg hR 3]
    obtain ⟨v, _, hv⟩ := intermediate_value_Icc (by linarith)
      (continuous_id.add (continuous_id.pow 3)).continuousOn ⟨hlo, hhi⟩
    exact ⟨v, hv⟩
/-- `anharmonicLagrangian` is hyperregular: its Legendre map is a global bijection `Tℝ → T*ℝ`. -/
theorem anharmonicLagrangian_isHyperregular :
    TauCeti.IsHyperregularLagrangian anharmonicLagrangian := by
  refine ⟨anharmonicLagrangian_isRegular, fun z₁ z₂ hz ↦ ?_, fun p ↦ ?_⟩
  · have hproj : z₁.proj = z₂.proj := by
      simpa [TauCeti.proj_legendreMap] using
        congrArg (fun p : TauCeti.CotangentBundle 𝓘(ℝ, ℝ) ℝ ↦ p.proj) hz
    have hsnd : (TauCeti.legendreMap anharmonicLagrangian z₁).2 (1 : ℝ) =
        (TauCeti.legendreMap anharmonicLagrangian z₂).2 (1 : ℝ) :=
      congrArg (fun p : TauCeti.CotangentBundle 𝓘(ℝ, ℝ) ℝ ↦ p.2 (1 : ℝ)) hz
    rw [legendreMap_anharmonicLagrangian_snd, legendreMap_anharmonicLagrangian_snd,
      mul_one, mul_one] at hsnd
    have hv := anharmonic_cubic_bijective.1 hsnd
    have hq : (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) z₁).1 =
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) z₂).1 := hproj
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).injective (Prod.ext hq hv)
  · obtain ⟨v, hv⟩ := anharmonic_cubic_bijective.2 (p.2 (1 : ℝ))
    refine ⟨TotalSpace.mk' ℝ p.proj v,
      TauCeti.CotangentBundle.ext (TauCeti.proj_legendreMap _ _) fun w ↦ ?_⟩
    let wR : ℝ := w
    let q0 : ℝ →L[ℝ] ℝ := p.2
    have hv2 : (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ) (TotalSpace.mk' ℝ p.proj v)).2 = v :=
      rfl
    have hpw : p.2 w = wR * q0 (1 : ℝ) := by
      change q0 wR = wR * q0 (1 : ℝ)
      simpa [smul_eq_mul] using q0.map_smul wR (1 : ℝ)
    calc (TauCeti.legendreMap anharmonicLagrangian (TotalSpace.mk' ℝ p.proj v)).2 w
        = ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)
            (TotalSpace.mk' ℝ p.proj v)).2 +
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)
            (TotalSpace.mk' ℝ p.proj v)).2 ^ 3) * wR :=
          legendreMap_anharmonicLagrangian_snd _ wR
      _ = q0 (1 : ℝ) * wR := by rw [hv2]; exact congrArg (· * wR) hv
      _ = p.2 w := by rw [hpw, mul_comm]
end AnharmonicWitness
end ExampleA21

/-! ### 3. Liouville's Theorem on Symplectic Manifolds and Phase Spaces -/

section LiouvilleTheorem
/-- **Liouville's theorem.** Every time-`t` map of a complete smooth Hamiltonian flow on a
`(2 * n)`-dimensional symplectic manifold preserves the Liouville measure `|σⁿ / n!|`. -/
theorem liouvilleMeasure_preserves_globalFlow
    {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
    [ChartedSpace H_mod M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] {n : ℕ} [Fact (Module.finrank ℝ E = 2 * n)] [T2Space M] [I.Boundaryless]
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsSymplectic) {H_func : M → ℝ}
    (hH : ContMDiff I 𝓘(ℝ) ∞ H_func)
    (hc : TauCeti.IsCompleteVectorField (σ.hamiltonianVectorField H_func)) (t : ℝ) :
    MeasurePreserving (TauCeti.globalFlowDiffeomorph hc le_top
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl (by simpa using hH)) t)
      (σ.liouvilleMeasure n) (σ.liouvilleMeasure n) :=
  hσ.measurePreserving_globalFlowDiffeomorph_liouvilleMeasure hH hc t
/-- Real dimension of the cotangent model space `E × E*` equals `2 * finrank ℝ E`. -/
theorem finrank_cotangentModel_eq_two_mul (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 2 * Module.finrank ℝ E := by
  rw [Module.finrank_prod, ← LinearMap.toContinuousLinearMap.finrank_eq, Subspace.dual_finrank_eq,
    two_mul]
/-- **Liouville's theorem on `T*Q`.** Every time-`t` map of a complete Hamiltonian flow on `T*Q`
preserves the canonical Liouville measure. -/
theorem liouvilleMeasure_cotangentBundle_preserves_globalFlow
    {E H_mod Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace Q]
    [ChartedSpace H_mod Q] [IsManifold I ∞ Q] [T2Space Q] [SecondCountableTopology Q]
    [I.Boundaryless] {H_func : TauCeti.CotangentBundle I Q → ℝ}
    (hH : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ H_func)
    (hc : TauCeti.IsCompleteVectorField
      ((TauCeti.CotangentBundle.symplecticForm I Q).hamiltonianVectorField H_func)) (t : ℝ) :
    let _ : MeasurableSpace (TauCeti.CotangentBundle I Q) := borel (TauCeti.CotangentBundle I Q)
    let _ : BorelSpace (TauCeti.CotangentBundle I Q) := ⟨rfl⟩
    MeasurePreserving (TauCeti.globalFlowDiffeomorph hc le_top
      ((TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := I) (M := Q)).isNondegenerate.contMDiff_hamiltonianVectorField
        le_rfl (by simpa using hH)) t)
      ((TauCeti.CotangentBundle.symplecticForm I Q).liouvilleMeasure
        (hn := ⟨finrank_cotangentModel_eq_two_mul E⟩) (Module.finrank ℝ E))
      ((TauCeti.CotangentBundle.symplecticForm I Q).liouvilleMeasure
        (hn := ⟨finrank_cotangentModel_eq_two_mul E⟩) (Module.finrank ℝ E)) := by
  let _ : MeasurableSpace (TauCeti.CotangentBundle I Q) := borel (TauCeti.CotangentBundle I Q)
  let _ : BorelSpace (TauCeti.CotangentBundle I Q) := ⟨rfl⟩
  let _ : Fact (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 2 * Module.finrank ℝ E) :=
    ⟨finrank_cotangentModel_eq_two_mul E⟩
  exact liouvilleMeasure_preserves_globalFlow TauCeti.CotangentBundle.isSymplectic_symplecticForm
    hH hc t
/-- On `(V, σ)`, the Liouville measure equals the Haar measure normalized by any Darboux basis. -/
theorem liouvilleMeasure_constSmooth_eq_addHaar
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ} [Fact (Module.finrank ℝ V = 2 * m)]
    (σ : TauCeti.SymplecticForm V) {b : Module.Basis (Fin m × Fin 2) ℝ V}
    (hb : σ.IsDarbouxBasis b) :
    σ.constSmooth.liouvilleMeasure m = b.addHaar :=
  σ.liouvilleMeasure_constSmooth hb
/-- On `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`, the Liouville measure of `stdSymplecticForm`
equals Lebesgue measure `volume`. -/
theorem liouvilleMeasure_stdSymplecticForm_eq_volume {ι : Type*} [Fintype ι] :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).constSmooth.liouvilleMeasure
      (Fintype.card ι) = volume :=
  TauCeti.SymplecticForm.liouvilleMeasure_constSmooth_stdSymplecticForm
/-- Every smooth Hamiltonian vector field on the compact symplectic 2-sphere `S²` is complete. -/
theorem sphere_hamiltonianVectorField_isComplete
    {H_func : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hH : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ H_func) :
    TauCeti.IsCompleteVectorField (TauCeti.sphereAreaForm.hamiltonianVectorField H_func) :=
  TauCeti.isCompleteVectorField_of_compactSpace
    ((TauCeti.isSymplectic_sphereAreaForm.isNondegenerate.contMDiff_hamiltonianVectorField
      le_rfl (by simpa using hH)).of_le (by simp))
/-- On the compact 2-sphere `S²`, every smooth Hamiltonian flow preserves the area measure. -/
theorem sphere_liouvilleMeasure_preserves_globalFlow
    {H_func : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hH : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ H_func) (t : ℝ) :
    MeasurePreserving (TauCeti.globalFlowDiffeomorph (sphere_hamiltonianVectorField_isComplete hH)
      le_top (TauCeti.isSymplectic_sphereAreaForm.isNondegenerate.contMDiff_hamiltonianVectorField
        le_rfl (by simpa using hH)) t)
      (TauCeti.sphereAreaForm.liouvilleMeasure (hn := ⟨by simp⟩) 1)
      (TauCeti.sphereAreaForm.liouvilleMeasure (hn := ⟨by simp⟩) 1) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 * 1) := ⟨by simp⟩
  liouvilleMeasure_preserves_globalFlow TauCeti.isSymplectic_sphereAreaForm hH
    (sphere_hamiltonianVectorField_isComplete hH) t
/-- Harmonic oscillator evolution on `ℝ × ℝ` is a global flow preserving Liouville measure. -/
theorem oscillatorEvolution_preserves_liouvilleMeasure (t : ℝ) :
    MeasurePreserving (TauCeti.oscillatorEvolution t)
      ((TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.liouvilleMeasure (hn := ⟨by simp⟩) 1)
      ((TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.liouvilleMeasure (hn := ⟨by simp⟩) 1) := by
  let _ : Fact (Module.finrank ℝ (ℝ × ℝ) = 2 * 1) := ⟨by simp⟩
  let H_osc : ℝ × ℝ → ℝ := fun y ↦ (y.1 ^ 2 + y.2 ^ 2) / 2
  have hH_sm : ContDiff ℝ ∞ H_osc :=
    (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const 2)
  have hvf : (TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField H_osc =
      fun x : ℝ × ℝ ↦ (x.2, -x.1) := by
    rw [TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth]
    exact funext TauCeti.stdSymplecticForm_hamiltonianVectorField_oscillator
  have hint : ∀ x : ℝ × ℝ, IsMIntegralCurve (fun s ↦ TauCeti.oscillatorEvolution s x)
      ((TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField H_osc) := by
    intro x; rw [hvf]
    exact fun s ↦ (TauCeti.hasDerivAt_oscillatorEvolution s x).hasFDerivAt.hasMFDerivAt
  have hc : TauCeti.IsCompleteVectorField
      ((TauCeti.stdSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField H_osc) :=
    TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve
      fun x ↦ ⟨fun s ↦ TauCeti.oscillatorEvolution s x, TauCeti.oscillatorEvolution_zero x, hint x⟩
  have hnd := (TauCeti.stdSymplecticForm (V := ℝ)).isSymplectic_constSmooth.isNondegenerate
  have hvf_sm := hnd.contMDiff_hamiltonianVectorField le_rfl (by simpa using hH_sm.contMDiff)
  have hmp := liouvilleMeasure_preserves_globalFlow (n := 1)
    (TauCeti.stdSymplecticForm (V := ℝ)).isSymplectic_constSmooth hH_sm.contMDiff hc t
  have hflow : ⇑(TauCeti.globalFlowDiffeomorph hc le_top hvf_sm t) =
      TauCeti.oscillatorEvolution t := by
    funext x
    rw [TauCeti.coe_globalFlowDiffeomorph]
    simpa [TauCeti.oscillatorEvolution_zero] using
      TauCeti.globalFlow_eq_of_isMIntegralCurve (hvf_sm.of_le (by simp)) hc (hint x) t
  exact hflow ▸ hmp
end LiouvilleTheorem

/-! ### 4. Noether's Theorem: Lagrangian and Symplectic Moment-Map Conservation -/

section NoetherTheorem
section LagrangianNoether
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Lagrangian Noether theorem.** Infinitesimal symmetry `δL = dB/dt` yields conservation of
the Noether charge `∂_v L(ξ) - B` along Euler--Lagrange trajectories on `s`. -/
theorem noetherCharge_conserved_of_eulerLagrange
    {L : ℝ → E × E → ℝ} {ξ : ℝ × E → E} {B : ℝ × E → ℝ} {q v : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (L t) (q t, v t))
    (hξ : ∀ t ∈ s, DifferentiableAt ℝ ξ (t, q t))
    (hB : ∀ t ∈ s, DifferentiableAt ℝ B (t, q t))
    (hsym : ∀ t ∈ s, TauCeti.lagrangianVariation L ξ t (q t, v t) = fderiv ℝ B (t, q t) (1, v t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    TauCeti.noetherCharge L ξ B t₀ (q t₀, v t₀) =
      TauCeti.noetherCharge L ξ B t₁ (q t₁, v t₁) :=
  TauCeti.noetherCharge_eq_of_eulerLagrange hs hs' hq hEL hL hξ hB hsym h₀ h₁
/-- **Conservation of linear momentum** under translational invariance of `L`. -/
theorem noether_linear_momentum_conserved
    {L : ℝ → E × E → ℝ} {e : E} {q v : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (L t) (q t, v t))
    (hinv : ∀ t ∈ s, ∀ᶠ r in nhds (0 : ℝ), L t (q t + r • e, v t) = L t (q t, v t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    fderiv ℝ (fun u ↦ L t₀ (q t₀, u)) (v t₀) e =
      fderiv ℝ (fun u ↦ L t₁ (q t₁, u)) (v t₁) e := by
  have key := noetherCharge_conserved_of_eulerLagrange hs hs' hq hEL hL
    (fun t _ ↦ differentiableAt_const e) (fun t _ ↦ differentiableAt_const (0 : ℝ))
    (fun t ht ↦ by
      rw [TauCeti.lagrangianVariation_const_eq_zero (hL t ht) (hinv t ht)]; simp) h₀ h₁
  simpa [TauCeti.noetherCharge_apply] using key
/-- **Galilean boost conservation** for a particle in a translationally invariant potential. -/
theorem noether_galilean_boost_conserved
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℝ} (hm : m ≠ 0)
    {U : V → ℝ} {e : V} {q v : ℝ → V} {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hU : ∀ t ∈ s, DifferentiableAt ℝ U (q t)) (hUe : ∀ t ∈ s, fderiv ℝ U (q t) e = 0)
    (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ m / 2 * ‖u‖ ^ 2 - U (q s)) (v s))
      (fderiv ℝ (fun y ↦ m / 2 * ‖v t‖ ^ 2 - U y) (q t)) t)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    t₀ * ⟪v t₀, e⟫ - ⟪q t₀, e⟫ = t₁ * ⟪v t₁, e⟫ - ⟪q t₁, e⟫ :=
  TauCeti.mul_inner_sub_inner_eq_of_eulerLagrange hm hs hs' hU hUe hq hEL h₀ h₁
/-- **Conservation of rotational / linear-group momentum** under 1-parameter symmetry `g r`. -/
theorem noether_rotational_momentum_conserved
    {L : ℝ → E × E → ℝ} {g : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E} {q v : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hg₀ : g 0 = 1) (hg : HasDerivAt g A 0)
    (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (L t) (q t, v t))
    (hinv : ∀ t ∈ s, ∀ᶠ r in nhds (0 : ℝ), L t (g r (q t), g r (v t)) = L t (q t, v t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    TauCeti.cotangentMomentMap (q t₀, fderiv ℝ (fun u ↦ L t₀ (q t₀, u)) (v t₀)) (A : E →ₗ[ℝ] E) =
      TauCeti.cotangentMomentMap (q t₁, fderiv ℝ (fun u ↦ L t₁ (q t₁, u)) (v t₁))
        (A : E →ₗ[ℝ] E) := by
  have key := noetherCharge_conserved_of_eulerLagrange (B := (0 : ℝ × E → ℝ)) hs hs' hq hEL hL
    (fun t _ ↦ A.differentiableAt.comp (t, q t) differentiableAt_snd)
    (fun t _ ↦ differentiableAt_const (0 : ℝ))
    (fun t ht ↦ by
      rw [TauCeti.lagrangianVariation_comp_snd_eq_zero hg₀ hg (hL t ht) (hinv t ht)]; simp) h₀ h₁
  rwa [TauCeti.noetherCharge_eq_cotangentMomentMap,
    TauCeti.noetherCharge_eq_cotangentMomentMap] at key
end LagrangianNoether

section MomentMapNoether
variable {E H_mod M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M]
  [ChartedSpace H_mod M] [IsManifold I ∞ M] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
/-- **Componentwise Symplectic Moment-Map Noether Theorem.** `dH(a Z) = 0` implies `μ(γ t) Z` is
constant along Hamiltonian IVP solutions `γ` on preconnected `calI`. -/
theorem momentMap_apply_conserved_along_hamiltonianIVP
    {σ : TauCeti.SmoothTwoForm I M} {a : TauCeti.InfinitesimalAction 𝔤 I M}
    {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate)
    {H_func : M → ℝ} {Z : 𝔤} (hsym : ∀ x : M, mvfderiv I H_func x (a Z x) = 0)
    {calI : Set ℝ} {t₀ : ℝ} {z₀ : M} {γ : ℝ → M}
    (hconn : IsPreconnected calI) (ht₀ : t₀ ∈ calI)
    (hsol : IsManifoldIVPSolution I (σ.hamiltonianVectorField H_func) calI t₀ z₀ γ)
    {t : ℝ} (ht : t ∈ calI) :
    μ (γ t) Z = μ z₀ Z := by
  rw [isManifoldIVPSolution_iff] at hsol; rw [← hsol.2]
  have hX := hσ.isHamiltonianVectorField_hamiltonianVectorField H_func
  refine IsMIntegralCurveOn.apply_eq_of_mvfderiv_apply_eq_zero hsol.1 hconn
    (fun s _ ↦ hμ.mdifferentiableAt Z (γ s)) (fun s _ ↦ ?_) ht₀ ht
  have hdiff := hμ.differential_apply_of_isHamiltonianVectorField hX (γ s) Z
  rwa [hμ.differential_apply, hsym (γ s), neg_zero] at hdiff
/-- **Full Symplectic Moment-Map Noether Theorem.** `∀ Z, dH(a Z) = 0` implies `μ(γ t)` is
constant along Hamiltonian IVP solutions on preconnected `calI`. -/
theorem momentMap_conserved_along_hamiltonianIVP
    {σ : TauCeti.SmoothTwoForm I M} {a : TauCeti.InfinitesimalAction 𝔤 I M}
    {μ : M → Module.Dual ℝ 𝔤} (hμ : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate)
    {H_func : M → ℝ} (hsym : ∀ x : M, ∀ Z : 𝔤, mvfderiv I H_func x (a Z x) = 0)
    {calI : Set ℝ} {t₀ : ℝ} {z₀ : M} {γ : ℝ → M}
    (hconn : IsPreconnected calI) (ht₀ : t₀ ∈ calI)
    (hsol : IsManifoldIVPSolution I (σ.hamiltonianVectorField H_func) calI t₀ z₀ γ)
    {t : ℝ} (ht : t ∈ calI) :
    μ (γ t) = μ z₀ := by
  have hX := hσ.isHamiltonianVectorField_hamiltonianVectorField H_func
  have hker : ∀ x : M, σ.hamiltonianVectorField H_func x ∈ LinearMap.ker (hμ.differential x) :=
    fun x ↦ (hμ.mem_ker_differential_iff_of_isHamiltonianVectorField hX x).2 (hsym x)
  ext Z
  refine momentMap_apply_conserved_along_hamiltonianIVP hμ hσ (fun x ↦ ?_) hconn ht₀ hsol ht
  have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp (hker x)) Z
  rwa [hμ.differential_apply_of_isHamiltonianVectorField hX x Z, LinearMap.zero_apply,
    neg_eq_zero] at h0
end MomentMapNoether

section ConcreteMomentMapNoether
attribute [local instance 100] LieRing.ofAssociativeRing
/-- **Translation moment-map conservation** on a linear symplectic space `(V, Ω)`. -/
theorem translationMomentMap_conserved_along_hamiltonianIVP
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Ω : TauCeti.SymplecticForm V)
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [IsLieAbelian 𝔤] (τ : 𝔤 →ₗ[ℝ] V)
    {H_func : V → ℝ}
    (hsym : ∀ x : V, ∀ Z : 𝔤, mvfderiv 𝓘(ℝ, V) H_func x
      (TauCeti.InfinitesimalAction.translation τ Z x) = 0)
    {calI : Set ℝ} {t₀ : ℝ} {z₀ : V} {γ : ℝ → V}
    (hconn : IsPreconnected calI) (ht₀ : t₀ ∈ calI)
    (hsol : IsManifoldIVPSolution 𝓘(ℝ, V)
      (Ω.constSmooth.hamiltonianVectorField H_func) calI t₀ z₀ γ)
    {t : ℝ} (ht : t ∈ calI) :
    Ω.translationMomentMap τ (γ t) = Ω.translationMomentMap τ z₀ :=
  momentMap_conserved_along_hamiltonianIVP (Ω.isMomentMap_translationMomentMap τ)
    Ω.isSymplectic_constSmooth.isNondegenerate hsym hconn ht₀ hsol ht
/-- **Linear symplectic moment-map conservation** under `sp(V, Ω)` invariance. -/
theorem linearMomentMap_conserved_along_hamiltonianIVP
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Ω : TauCeti.SymplecticForm V) {H_func : V → ℝ}
    (hsym : ∀ x : V, ∀ A : skewAdjointLieSubalgebra Ω.toBilinForm,
      mvfderiv 𝓘(ℝ, V) H_func x
        (((TauCeti.InfinitesimalAction.linear V).comp
          (skewAdjointLieSubalgebra Ω.toBilinForm).incl) A x) = 0)
    {calI : Set ℝ} {t₀ : ℝ} {z₀ : V} {γ : ℝ → V}
    (hconn : IsPreconnected calI) (ht₀ : t₀ ∈ calI)
    (hsol : IsManifoldIVPSolution 𝓘(ℝ, V)
      (Ω.constSmooth.hamiltonianVectorField H_func) calI t₀ z₀ γ)
    {t : ℝ} (ht : t ∈ calI) :
    Ω.linearMomentMap (γ t) = Ω.linearMomentMap z₀ :=
  momentMap_conserved_along_hamiltonianIVP Ω.isMomentMap_linearMomentMap
    Ω.isSymplectic_constSmooth.isNondegenerate hsym hconn ht₀ hsol ht
/-- **Spherical rotational moment-map conservation** on `(S², σ_area)` for `A ∈ so(3)`. -/
theorem sphereRotationMomentMap_conserved_along_hamiltonianIVP
    {H_func : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    {A : LieAlgebra.Orthogonal.so (Fin 3) ℝ}
    (hsym : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      mvfderiv (𝓡 2) H_func x (TauCeti.sphereRotationAction A x) = 0)
    {calI : Set ℝ} {t₀ : ℝ} {z₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hconn : IsPreconnected calI) (ht₀ : t₀ ∈ calI)
    (hsol : IsManifoldIVPSolution (𝓡 2)
      (TauCeti.sphereAreaForm.hamiltonianVectorField H_func) calI t₀ z₀ γ)
    {t : ℝ} (ht : t ∈ calI) :
    TauCeti.soThreeDualEquiv ℝ (WithLp.ofLp (γ t : EuclideanSpace ℝ (Fin 3))) A =
      TauCeti.soThreeDualEquiv ℝ (WithLp.ofLp (z₀ : EuclideanSpace ℝ (Fin 3))) A :=
  momentMap_apply_conserved_along_hamiltonianIVP TauCeti.isMomentMap_sphereRotationAction
    TauCeti.isSymplectic_sphereAreaForm.isNondegenerate hsym hconn ht₀ hsol ht
end ConcreteMomentMapNoether

end NoetherTheorem
end Papers.arxiv_2507_15678
