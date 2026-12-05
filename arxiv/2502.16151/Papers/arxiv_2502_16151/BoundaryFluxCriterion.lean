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

public import Papers.arxiv_2502_16151.MomentumMapCounterexample
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary

/-!
# Sharp Boundary-Flux Vanishing Criterion

Formalization of the sharp boundary-flux vanishing criterion in Section 4.1 (`arXiv:2502.16151v4`,
`SciPostversion2__1_.tex:425-468`): `vanishing_boundary_flux_iff`.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

section BoundaryFluxCriterion

/-- Local `Fact` recording `finrank ℝ Space3 = 3`. -/
local instance instFactFinrankSpace3FluxCriterion : Fact (Module.finrank ℝ Space3 = 3) :=
  ⟨finrank_euclideanSpace_fin⟩
/-- Local smooth manifold instance on the boundary `S² = ∂D³`. -/
local instance instIsManifoldBoundaryCompactSpace3Criterion :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ω ((𝓡∂ (2 + 1)).boundary CompactSpace3) :=
  TauCeti.isManifold_boundary (n := 2) CompactSpace3
/-- Local `C^1` manifold instance on the boundary `S² = ∂D³`. -/
local instance instIsManifoldBoundaryCompactSpace3OneCriterion :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 ((𝓡∂ (2 + 1)).boundary CompactSpace3) :=
  TauCeti.isManifold_boundary (n := 2) CompactSpace3

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

private theorem boundaryRestriction_wedge_tensorLieForm_radial
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) (χ : Space3 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (c₀ : AdjointLieFiber IG G) (ξ : CompactLieGaugeAlg IG G)
    (u : (𝓡∂ (2 + 1)).boundary CompactSpace3)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u)) :
    let η_amb : TauCeti.SmoothForm 𝓘(ℝ, Space3) Space3 ℝ 2 :=
      ⟨fun z ↦ χ z • radialTwoForm.1 z, (TauCeti.isSmoothForm_modelSpace_iff.mpr
        (hχ.smul (TauCeti.isSmoothForm_modelSpace_iff.mp
          radialTwoForm.isSmoothForm))).mem_smoothBundleForms⟩
    let δE : Space3LieForm IG G 2 := tensorLieForm (TauCeti.SmoothForm.mpullback
      Subtype.val TauCeti.contMDiff_subtypeVal_closedBall η_amb) c₀
    TauCeti.boundaryRestriction (TauCeti.SmoothForm.wedgeWith κ δE
      (gaugeAlgToZeroForm IG G ξ)).1 u b = χ (u.1 : Space3) * κ c₀ (ξ u.1) *
        stdSpace3Orientation.volumeForm (Fin.cons (u.1 : Space3) (fun i ↦ mfderiv (𝓡∂ 3)
          𝓘(ℝ, Space3) Subtype.val u.1 (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3)
            Subtype.val u (b i)))) := by
  dsimp only; rw [TauCeti.boundaryRestriction_apply, wedgeWith_tensorLieForm_right,
    TauCeti.SmoothForm.mpullback_apply]
  set w : Fin 2 → Space3 := fun i ↦ mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val u.1
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) Subtype.val u (b i))
  change κ c₀ (ξ u.1) * (χ (u.1 : Space3) • radialTwoForm.1 (u.1 : Space3)) w =
    χ (u.1 : Space3) * κ c₀ (ξ u.1) * stdSpace3Orientation.volumeForm (Fin.cons (u.1 : Space3) w)
  have hrt : radialTwoForm.1 (u.1 : Space3) w =
      stdSpace3Orientation.volumeForm (Fin.cons (u.1 : Space3) w) :=
    (congrArg (radialTwoForm.1 (u.1 : Space3))
      (funext fun i ↦ by fin_cases i <;> rfl :
        (w : Fin 2 → TangentSpace 𝓘(ℝ, Space3) (u.1 : Space3)) = ![w 0, w 1])).trans
      ((radialTwoForm_apply (u.1 : Space3) (w 0) (w 1)).trans
        (congrArg stdSpace3Orientation.volumeForm
          (funext fun i ↦ by fin_cases i <;> rfl)))
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hrt]; ring

/-- **Sharp boundary flux vanishing criterion**: under the corrected sign `d⟨-μ, ξ⟩ = ι_{X_ξ} ω`,
Hamilton's momentum-map relation holds at all `(A, E)` and `(δA, δE)` iff
`∫_{∂D³} κ(δE ∧ ξ) = 0` for all `δE`, and (for positive-definite `κ` and standard orientation) iff
`ξ ∈ boundaryZeroLieIdeal IG G` (`ξ|_{∂D³} = 0`). -/
theorem vanishing_boundary_flux_iff [FiniteDimensional ℝ EG]
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hsym : IsSymmPosDefPairing IG G κ) (hκ : IsAdInvariantPairing IG G κ)
    (ξ : CompactLieGaugeAlg IG G) :
    ((∀ (A δA : Space3LieForm IG G 1) (E δE : Space3LieForm IG G 2),
        -momentumPairingVariation compactSpace3Orientation κ A δA E δE ξ =
          ymSymplecticForm compactSpace3Orientation κ (infGaugeGen A E ξ) (δA, δE)) ↔
      (∀ δE : Space3LieForm IG G 2, boundaryWedgePairing compactSpace3Orientation κ δE ξ = 0)) ∧
    ((∀ δE : Space3LieForm IG G 2, boundaryWedgePairing compactSpace3Orientation κ δE ξ = 0) ↔
      ξ ∈ boundaryZeroLieIdeal IG G) := by
  refine ⟨⟨fun h δE ↦ ?_, fun h A δA E δE ↦ ?_⟩, ⟨fun h ↦ ?_, fun hξ δE ↦ ?_⟩⟩
  · have h0 := h 0 0 0 δE
    rw [momentumPairingVariation_eq compactSpace3Orientation
      ((isSymmPosDefPairing_def _ _ _).mp hsym).1 hκ] at h0
    linarith
  · rw [momentumPairingVariation_eq compactSpace3Orientation
      ((isSymmPosDefPairing_def _ _ _).mp hsym).1 hκ, h δE]; ring
  · by_contra hnot; rw [mem_boundaryZeroLieIdeal_iff] at hnot; push Not at hnot
    obtain ⟨x₀, hx₀, hξx₀⟩ := hnot
    let c₀ : AdjointLieFiber IG G := ξ x₀
    have hc₀_pos : 0 < κ c₀ c₀ := ((isSymmPosDefPairing_def _ _ _).mp hsym).2 c₀ hξx₀
    obtain ⟨R, hR_pos, hR_ball⟩ := Metric.continuousAt_iff.mp
      (((κ c₀).continuous).comp ξ.continuous).continuousAt (κ c₀ c₀) hc₀_pos
    have hR_pos_sign (y : CompactSpace3) (hy : dist (y : Space3) (x₀ : Space3) < R) :
        0 < κ c₀ (ξ y) := by
      have hlt := hR_ball (x := y) hy; rw [Real.dist_eq, abs_lt] at hlt
      dsimp only [Function.comp_apply, c₀] at hlt; linarith
    let χ : ContDiffBump (x₀ : Space3) := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
    let δE : Space3LieForm IG G 2 := tensorLieForm (TauCeti.SmoothForm.mpullback Subtype.val
      TauCeti.contMDiff_subtypeVal_closedBall ⟨fun z ↦ χ z • radialTwoForm.1 z,
        (TauCeti.isSmoothForm_modelSpace_iff.mpr (χ.contDiff.smul
          (TauCeti.isSmoothForm_modelSpace_iff.mp
            radialTwoForm.isSmoothForm))).mem_smoothBundleForms⟩) c₀
    have : CompactSpace ((𝓡∂ (2 + 1)).boundary CompactSpace3) :=
      have : Fact (Module.finrank ℝ Space3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
      (TauCeti.sphereDiffeomorphBoundaryClosedBall (E := Space3) (n := 2)).toHomeomorph.compactSpace
    refine (TauCeti.integralTopForm_pos (TauCeti.boundaryOrientation compactSpace3Orientation)
      ((TauCeti.SmoothForm.isSmoothForm _).of_le zero_le).boundaryRestriction
      (isClosed_tsupport _).isCompact (fun u b hb ↦ ?_) ?_).ne'
      (by simpa only [boundaryWedgePairing_def] using h δE)
    · rw [boundaryRestriction_wedge_tensorLieForm_radial κ χ χ.contDiff c₀ ξ u b]
      have hvol := radialVolumeForm_pos_of_boundaryBasis u b hb
      by_cases hd : dist (u.1 : Space3) (x₀ : Space3) < R
      · exact mul_nonneg (mul_nonneg χ.nonneg (hR_pos_sign u.1 hd).le) hvol.le
      · rw [not_lt] at hd; rw [χ.zero_of_le_dist hd, zero_mul, zero_mul]
    · let u₀ : (𝓡∂ (2 + 1)).boundary CompactSpace3 := ⟨x₀, mem_boundary_compactSpace3_iff.mpr hx₀⟩
      let b₀ := ((TauCeti.boundaryOrientation compactSpace3Orientation).orientationAt u₀).someBasis
        (by simp)
      have hb₀ : b₀.orientation = _ := Orientation.someBasis_orientation _ (by simp)
      refine ⟨u₀, b₀, hb₀, ?_⟩
      rw [boundaryRestriction_wedge_tensorLieForm_radial κ χ χ.contDiff c₀ ξ u₀ b₀,
        χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hR_pos).le), one_mul]
      exact mul_pos hc₀_pos (radialVolumeForm_pos_of_boundaryBasis u₀ b₀ hb₀)
  · exact boundaryWedgePairing_eq_zero_of_mem_ideal compactSpace3Orientation κ δE hξ

end BoundaryFluxCriterion

end Papers.arxiv_2502_16151
