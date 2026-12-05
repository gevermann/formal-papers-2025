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

public import Papers.arxiv_2502_16151.Space3Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.UnitSphere
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Asymptotic Boundary-Flux Decay

Formalization of the sphere boundary-flux pairing and quantitative bound at the boundary of
Sections 4.1–4.2 of Borsboom and Posthuma (`arXiv:2502.16151v4`,
`SciPostversion2__1_.tex:411-413, 419, 468-471, 510`):

* `sphereBoundaryWedgePairing`, `abs_sphereBoundaryWedgePairing_le`.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### Asymptotic Boundary-Flux Decay on Spheres (`SciPostversion2__1_.tex:411-413, 419, 510`) -/

section AsymptoticBoundaryFlux
open scoped Topology
/-- Local `Fact` recording `finrank ℝ Space3 = 2 + 1`. -/
local instance instFactFinrankSpace3Flux : Fact (Module.finrank ℝ Space3 = 2 + 1) :=
  ⟨by simp⟩
/-- Local `Fact` recording `finrank ℝ Space3 = 3`. -/
local instance instFactFinrankSpace3FluxThree : Fact (Module.finrank ℝ Space3 = 3) :=
  ⟨by simp⟩
variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

/-- Manifold derivative of the radial dilation `q ↦ R • q` on `S² ⊂ ℝ³`. -/
theorem mfderiv_sphere_smul (R : ℝ) (p : CompactBoundary3) (v : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 2) 𝓘(ℝ, Space3) (fun q : CompactBoundary3 ↦ R • (q : Space3)) p v =
      R • mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) p v := by
  let L := R • ContinuousLinearMap.id ℝ Space3
  change mvfderiv (𝓡 2) (L ∘ ((↑) : CompactBoundary3 → Space3)) p v = _
  rw [mvfderiv_comp_apply p (L.contMDiff.mdifferentiable one_ne_zero _)
    ((contMDiff_coe_sphere p).mdifferentiableAt one_ne_zero) v, mvfderiv_eq_fderiv,
    L.hasFDerivAt.fderiv]; rfl

/-- Norm of `R • p` for `p ∈ S²` and `R ≥ 0`. -/
theorem norm_smul_unitSphere (R : ℝ) (hR : 0 ≤ R) (p : CompactBoundary3) :
    ‖R • (p : Space3)‖ = R := by
  rw [norm_smul, Real.norm_of_nonneg hR, mem_sphere_zero_iff_norm.mp p.2, mul_one]

section
variable (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
  (E : TauCeti.SmoothForm 𝓘(ℝ, Space3) Space3 (AdjointLieFiber IG G) 2)
  (ξ : C^∞⟮𝓘(ℝ, Space3), Space3; 𝓘(ℝ, AdjointLieFiber IG G), AdjointLieFiber IG G⟯)

/-- Boundary wedge pairing `∫_{r S²} κ(E ∧ ξ) = ∫_{S²} (r ·)^* κ(E ∧ ξ)` on radius-`R` sphere. -/
def sphereBoundaryWedgePairing (R : ℝ) : ℝ :=
  TauCeti.integralTopForm stdSpace3Orientation.sphereOrientation
    (TauCeti.mpullback (𝓡 2) 𝓘(ℝ, Space3) (fun p : CompactBoundary3 ↦ R • (p : Space3))
      (TauCeti.SmoothForm.wedgeWith κ E (TauCeti.SmoothForm.ofFunction ξ)).1)

theorem sphereBoundaryWedgePairing_def (R : ℝ) : sphereBoundaryWedgePairing κ E ξ R =
    TauCeti.integralTopForm stdSpace3Orientation.sphereOrientation (TauCeti.mpullback (𝓡 2)
      𝓘(ℝ, Space3) (fun p : CompactBoundary3 ↦ R • (p : Space3))
      (TauCeti.SmoothForm.wedgeWith κ E (TauCeti.SmoothForm.ofFunction ξ)).1) := (rfl)

/-- **Quantitative sphere boundary-flux bound**: `|∫_{R S²} κ(E ∧ ξ)| ≤ 4π ‖κ‖ B_E B_ξ R²`. -/
theorem abs_sphereBoundaryWedgePairing_le {R B_E B_ξ : ℝ} (hR : 0 ≤ R) (_hBE : 0 ≤ B_E)
    (hBξ : 0 ≤ B_ξ) (hbound : ∀ p : CompactBoundary3,
      ‖E.1 (R • (p : Space3))‖ ≤ B_E ∧ ‖ξ (R • (p : Space3))‖ ≤ B_ξ) :
    |sphereBoundaryWedgePairing κ E ξ R| ≤ 4 * Real.pi * ‖κ‖ * B_E * B_ξ * R ^ 2 := by
  let f : CompactBoundary3 → Space3 := fun p ↦ R • (p : Space3)
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, Space3) ∞ f :=
    (R • ContinuousLinearMap.id ℝ Space3).contDiff.contMDiff.comp contMDiff_coe_sphere
  let φ_s := TauCeti.SmoothForm.mpullback f hf
    (TauCeti.SmoothForm.wedgeWith κ E (TauCeti.SmoothForm.ofFunction ξ))
  let φ := φ_s.1; let ω₀_s := stdSpace3Orientation.sphereVolumeForm
  let ω₀ := ω₀_s.1; let M : ℝ := ‖κ‖ * B_E * B_ξ * R ^ 2
  have h_pt (p : CompactBoundary3) (c : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
      (hc : c.orientation = stdSpace3Orientation.sphereOrientation.orientationAt p) :
      |φ p c| ≤ M * ω₀ p c := by
    have hp_ne : (p : Space3) ≠ 0 := ne_zero_of_mem_unit_sphere p
    have hdim : Module.finrank ℝ (ℝ ∙ (p : Space3))ᗮ = 2 :=
      Submodule.finrank_orthogonal_span_singleton (n := 2) hp_ne
    let o_orth := stdSpace3Orientation.orthogonalSpanSingleton hp_ne
    let b_orth := o_orth.finOrthonormalBasis zero_lt_two hdim
    let eb := b_orth.toBasis.map (TauCeti.sphereTangentEquiv (n := 2) p).symm.toLinearEquiv
    have h_mvf (i : Fin 2) : mvfderiv (𝓡 2) ((↑) : CompactBoundary3 → Space3) p (eb i) =
        (b_orth i : Space3) := by
      rw [TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv]; simp [eb]
    have hω₀_eb : ω₀ p eb = 1 := by
      let vc : Fin 3 → Space3 := Fin.cons (p : Space3) fun i ↦ (b_orth i : Space3)
      have hpos : 0 < stdSpace3Orientation.volumeForm vc :=
        (stdSpace3Orientation.orientation_eq_orthogonalSpanSingleton_iff hp_ne
          b_orth.toBasis).mp (o_orth.finOrthonormalBasis_orientation zero_lt_two hdim)
      have horth : Pairwise fun i j : Fin 3 ↦ ⟪vc i, vc j⟫ = 0 := fun i j hij ↦ by
        have h0 (k : Fin 2) := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b_orth k).2
        cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact absurd rfl hij | succ b => exact h0 b
        | succ a => cases j using Fin.cases with
          | zero => exact (real_inner_comm _ _).trans (h0 a)
          | succ b => exact b_orth.orthonormal.2 fun h ↦ hij (congrArg Fin.succ h)
      have hve : ω₀ p eb = stdSpace3Orientation.volumeForm vc := by
        change stdSpace3Orientation.sphereVolumeForm.1 p eb = _
        rw [Orientation.sphereVolumeForm_apply]; congr 1; exact funext (Fin.cases rfl h_mvf)
      have habs : |stdSpace3Orientation.volumeForm vc| = 1 := by
        rw [stdSpace3Orientation.abs_volumeForm_apply_of_pairwise_orthogonal horth,
          Fin.prod_univ_three]
        change ‖(p : Space3)‖ * ‖(b_orth 0 : Space3)‖ * ‖(b_orth 1 : Space3)‖ = 1
        rw [mem_sphere_zero_iff_norm.mp p.2, Submodule.norm_coe, Submodule.norm_coe,
          b_orth.orthonormal.1 0, b_orth.orthonormal.1 1, mul_one, mul_one]
      rw [hve, ← abs_of_pos hpos, habs]
    have hφ_eb : |φ p eb| ≤ M := by
      let w := fun i ↦ mfderiv (𝓡 2) 𝓘(ℝ, Space3) f p (eb i)
      have hw (i : Fin 2) : ‖w i‖ = R := by
        rw [norm_tangentSpace_vectorSpace, show NormedSpace.fromTangentSpace _ (w i) =
          R • (b_orth i : Space3) by dsimp only [w]; rw [mfderiv_sphere_smul, h_mvf]; rfl,
          norm_smul, Real.norm_of_nonneg hR, Submodule.norm_coe, b_orth.orthonormal.1 i, mul_one]
      change |(TauCeti.SmoothForm.mpullback f hf (TauCeti.SmoothForm.wedgeWith κ E
        (TauCeti.SmoothForm.ofFunction ξ))).1 p eb| ≤ M
      rw [TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.wedgeWith_apply_zero_right,
        TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply, ← Real.norm_eq_abs]
      have hE_le : ‖E.1 (R • (p : Space3)) w‖ ≤ ‖E.1 (R • (p : Space3))‖ * R ^ 2 :=
        (ContinuousAlternatingMap.le_opNorm _ w).trans_eq
          (by rw [Fin.prod_univ_two, hw 0, hw 1]; ring)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul ((ContinuousLinearMap.le_opNorm
        κ _).trans (mul_le_mul_of_nonneg_left hE_le (norm_nonneg _))) (hbound p).2
        (norm_nonneg _) (by positivity)).trans ?_)
      rw [show ‖κ‖ * (‖E.1 (R • (p : Space3))‖ * R ^ 2) * B_ξ =
        ‖κ‖ * ‖E.1 (R • (p : Space3))‖ * B_ξ * R ^ 2 by ring]
      dsimp [M]; gcongr; exact (hbound p).1
    have hω₀_pos : 0 < ω₀ p c := by
      change 0 < stdSpace3Orientation.sphereVolumeForm.1 p c
      rw [Orientation.sphereVolumeForm_apply]
      exact (stdSpace3Orientation.orientation_eq_orientationAt_sphereOrientation_iff c).mp hc
    rw [show φ p c = ω₀ p c * φ p eb by
        rw [(φ p).apply_eq_det_mul eb c, (ω₀ p).apply_eq_det_mul eb c, hω₀_eb, mul_one, mul_comm],
      abs_mul, abs_of_pos hω₀_pos]
    exact (mul_le_mul_of_nonneg_left hφ_eb hω₀_pos.le).trans_eq (mul_comm _ M)
  have : CompactSpace CompactBoundary3 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hint_lin (a b : ℝ) : TauCeti.integralTopForm stdSpace3Orientation.sphereOrientation
      (a • ω₀_s + b • φ_s).1 = a * (4 * Real.pi) + b * sphereBoundaryWedgePairing κ E ξ R := by
    change TauCeti.integralTopForm _ ((a • ω₀_s).1 + (b • φ_s).1) = _
    rw [TauCeti.integralTopForm_add_of_compactSpace _ ((a • ω₀_s).isSmoothForm.of_le zero_le)
      ((b • φ_s).isSmoothForm.of_le zero_le)]
    change TauCeti.integralTopForm _ (a • ω₀_s.1) + TauCeti.integralTopForm _ (b • φ_s.1) = _
    rw [TauCeti.integralTopForm_smul, TauCeti.integralTopForm_smul,
      Orientation.integralTopForm_sphereOrientation_sphereVolumeForm stdSpace3Orientation]
    dsimp only [φ_s, f]; rw [TauCeti.SmoothForm.coe_mpullback, sphereBoundaryWedgePairing_def]
  have hsub_nn := TauCeti.integralTopForm_nonneg stdSpace3Orientation.sphereOrientation
    (φ := (M • ω₀_s + (-1 : ℝ) • φ_s).1) fun p c hc ↦ by
      have := (abs_le.mp (h_pt p c hc)).2; change 0 ≤ M * ω₀ p c + (-1 : ℝ) * φ p c; linarith
  have hadd_nn := TauCeti.integralTopForm_nonneg stdSpace3Orientation.sphereOrientation
    (φ := (M • ω₀_s + (1 : ℝ) • φ_s).1) fun p c hc ↦ by
      have := (abs_le.mp (h_pt p c hc)).1; change 0 ≤ M * ω₀ p c + (1 : ℝ) * φ p c; linarith
  rw [hint_lin] at hsub_nn hadd_nn; exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end AsymptoticBoundaryFlux

end Papers.arxiv_2502_16151
