module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.SphereAreaIntegral
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar
import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# `4π` Coulomb Electric Flux

Formalization of the Coulomb electric flux analysis in Section 4.2
(`SciPostversion2__1_.tex:483-490`) of Borsboom and Posthuma (`arXiv:2502.16151v4`):

* `coulombOneFormVec`, `coulombFluxTwoForm`, `integralTopForm_pullback_coulombFluxTwoForm`: the
  `O(r⁻²)` Coulomb radial `1`-form with nonzero `4π` electric flux through `r S²`.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### `4π` Coulomb Electric Flux -/

section CoulombFlux
open scoped Matrix
/-- Local `Fact` recording `finrank ℝ Space3 = 2 + 1`. -/
local instance instFactFinrankSpace3TwoAddOne : Fact (Module.finrank ℝ Space3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
/-- Local `Fact` recording `finrank ℝ Space3 = 3`. -/
local instance instFactFinrankSpace3Coulomb : Fact (Module.finrank ℝ Space3 = 3) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Coulomb radial 1-form `ℰ(x) = ‖x‖⁻³ ⟪x, ·⟫` on `Space3 \ {0}`. -/
def coulombOneFormVec (x : Space3) : Space3 [⋀^Fin 1]→L[ℝ] ℝ :=
  (‖x‖ ^ 3)⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1) (innerSL ℝ x)
theorem coulombOneFormVec_def (x : Space3) : coulombOneFormVec x = (‖x‖ ^ 3)⁻¹ •
    ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1) (innerSL ℝ x) := (rfl)

/-- On spheres `r S²` (`r > 0`), the Coulomb 1-form falls off as `r⁻²` (`O(r⁻²)`). -/
theorem norm_coulombOneFormVec_smul {r : ℝ} (hr : 0 < r) (u : CompactBoundary3) :
    ‖coulombOneFormVec (r • (u : Space3))‖ = (r ^ 2)⁻¹ := by
  have hnorm : ‖r • (u : Space3)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
  rw [coulombOneFormVec_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3)),
    ContinuousAlternatingMap.norm_ofSubsingleton, innerSL_apply_norm, hnorm]; field_simp [hr.ne']

/-- Electric flux 2-form `E = *ℰ` of the Coulomb radial 1-form on `Space3`. -/
def coulombFluxTwoForm : TauCeti.RoughForm 𝓘(ℝ, Space3) Space3 ℝ 2 := fun x ↦
  stdSpace3Orientation.formHodgeStar (by simp : 1 + 2 = Module.finrank ℝ Space3)
    (coulombOneFormVec x)
theorem coulombFluxTwoForm_def (x : Space3) : coulombFluxTwoForm x =
    stdSpace3Orientation.formHodgeStar
      (by simp : 1 + 2 = Module.finrank ℝ Space3) (coulombOneFormVec x) := (rfl)

/-- For every radius `r > 0`, pulling back `E = *ℰ` along the sphere scaling map `p ↦ r • p`
on `S²` recovers the unit sphere area form `TauCeti.sphereAreaForm` identically. -/
theorem mpullback_smul_coulombFluxTwoForm_eq_sphereAreaForm {r : ℝ} (hr : 0 < r) :
    TauCeti.mpullback (𝓡 2) 𝓘(ℝ, Space3) (fun p : CompactBoundary3 ↦ r • (p : Space3))
        coulombFluxTwoForm = TauCeti.sphereAreaForm.1 := by
  ext p v; rw [TauCeti.mpullback_apply]
  set w : Fin 2 → Space3 := fun i ↦
    mfderiv (𝓡 2) 𝓘(ℝ, Space3) (fun q : CompactBoundary3 ↦ r • (q : Space3)) p (v i)
  change stdSpace3Orientation.formHodgeStar (by simp : 1 + 2 = Module.finrank ℝ Space3)
    (coulombOneFormVec (r • (p : Space3))) w = _
  rw [coulombOneFormVec_def, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hnorm : ‖r • (p : Space3)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp p.2, mul_one]
  have heq : ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1)
      (innerSL ℝ (r • (p : Space3))) =
      TauCeti.alternatingFormEquiv Space3 1 (exteriorPower.ιMulti ℝ 1 ![r • (p : Space3)]) := by
    ext u; rw [TauCeti.alternatingFormEquiv_ιMulti_apply]
    simp only [Matrix.det_unique, Matrix.of_apply, Matrix.cons_val_fin_one]; rfl
  have hmf (i : Fin 2) : w i = r • mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) p (v i) := by
    dsimp only [w]; change mvfderiv (𝓡 2) (fun q : CompactBoundary3 ↦ r • (q : Space3)) p (v i) = _
    rw [show (fun q : CompactBoundary3 ↦ r • (q : Space3)) =
        (r • ContinuousLinearMap.id ℝ Space3) ∘ ((↑) : CompactBoundary3 → Space3) from rfl,
      mvfderiv_comp_apply p ((r • ContinuousLinearMap.id ℝ Space3).contMDiff.mdifferentiable
        one_ne_zero _) ((contMDiff_coe_sphere p).mdifferentiableAt one_ne_zero) (v i),
      mvfderiv_eq_fderiv, (r • ContinuousLinearMap.id ℝ Space3).hasFDerivAt.fderiv]; rfl
  have hvec : (Fin.append ![r • (p : Space3)] w ∘ Fin.cast (by simp)) =
      fun j : Fin 3 ↦ (fun _ : Fin 3 ↦ r) j • Fin.cons (p : Space3)
        (fun i ↦ mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) p (v i)) j := by
    funext j; fin_cases j
    · rfl
    · exact hmf 0
    · exact hmf 1
  rw [heq, Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, hvec,
    stdSpace3Orientation.volumeForm.map_smul_univ (fun _ : Fin 3 ↦ r), hnorm, smul_eq_mul]
  simp only [Finset.prod_const, Finset.card_fin]
  rw [show (r ^ 3)⁻¹ * (r ^ 3 * stdSpace3Orientation.volumeForm (Fin.cons (p : Space3)
      (fun i ↦ mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) p (v i)))) =
    stdSpace3Orientation.volumeForm (Fin.cons (p : Space3)
      (fun i ↦ mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) p (v i))) by field_simp [hr.ne'],
    sphereAreaForm_eq_sphereVolumeForm]
  exact (Orientation.sphereVolumeForm_apply stdSpace3Orientation p v).symm

/-- **Nonzero Coulomb electric flux**: for every radius `r > 0`, `∫_{S²} (r • ·)^* (*ℰ) = 4π ≠ 0`,
even though `‖ℰ(r u)‖ = r⁻² → 0` as `r → ∞`. -/
theorem integralTopForm_pullback_coulombFluxTwoForm {r : ℝ} (hr : 0 < r) :
    TauCeti.integralTopForm stdSpace3Orientation.sphereOrientation
      (TauCeti.mpullback (𝓡 2) 𝓘(ℝ, Space3) (fun p : CompactBoundary3 ↦ r • (p : Space3))
        coulombFluxTwoForm) = 4 * Real.pi := by
  rw [mpullback_smul_coulombFluxTwoForm_eq_sphereAreaForm hr]; exact integralTopForm_sphereAreaForm
end CoulombFlux
end Papers.arxiv_2502_16151
