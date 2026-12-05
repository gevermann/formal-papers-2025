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

public import Papers.arxiv_2502_16151.MomentumMap
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Symplectic Variation Identity and Momentum-Map Pairing Helpers

Formalization of the symplectic 2-form, infinitesimal gauge generator, and exact symplectic
variation identity in Section 4.1 (`arXiv:2502.16151v4`, `SciPostversion2__1_.tex:425-468`):
`ymSymplecticForm`, `infGaugeGen`, `momentumPairing`, `momentumPairingVariation`,
`hasDerivAt_momentumPairing`, and `momentumPairingVariation_eq`.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

section SymplecticVariation

/-- Local `Fact` recording `finrank ℝ Space3 = 3`. -/
local instance instFactFinrankSpace3 : Fact (Module.finrank ℝ Space3 = 3) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

/-- Canonical symplectic 2-form on the Yang-Mills phase space `Ω¹(D³, 𝔤) × Ω²(D³, 𝔤)`:
`ω((α₁, β₁), (α₂, β₂)) = ∫_{D³} (κ(α₁ ∧ β₂) - κ(β₁ ∧ α₂))`. -/
def ymSymplecticForm (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (v₁ v₂ : Space3LieForm IG G 1 × Space3LieForm IG G 2) : ℝ :=
  bulkWedgePairing o κ rfl v₁.1 v₂.2 - bulkWedgePairing o κ rfl v₁.2 v₂.1

theorem ymSymplecticForm_def (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (v₁ v₂ : Space3LieForm IG G 1 × Space3LieForm IG G 2) : ymSymplecticForm o κ v₁ v₂ =
      bulkWedgePairing o κ rfl v₁.1 v₂.2 - bulkWedgePairing o κ rfl v₁.2 v₂.1 := (rfl)

theorem ymSymplecticForm_skew (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ} (hsym : ∀ x y, κ x y = κ y x)
    (v₁ v₂ : Space3LieForm IG G 1 × Space3LieForm IG G 2) :
    ymSymplecticForm o κ v₁ v₂ = -ymSymplecticForm o κ v₂ v₁ := by
  rw [ymSymplecticForm_def, ymSymplecticForm_def, bulkWedgePairing_comm_one_two o hsym v₁.1 v₂.2,
    bulkWedgePairing_comm_one_two o hsym v₂.1 v₁.2]; ring

/-- Tensor a real-valued `k`-form on `CompactSpace3` with a constant Lie-algebra element `c`. -/
def tensorLieForm {k : ℕ} (η : TauCeti.SmoothForm (𝓡∂ 3) CompactSpace3 ℝ k)
    (c : AdjointLieFiber IG G) : Space3LieForm IG G k :=
  TauCeti.SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ c) η

theorem tensorLieForm_apply {k : ℕ} (η : TauCeti.SmoothForm (𝓡∂ 3) CompactSpace3 ℝ k)
    (c : AdjointLieFiber IG G) (x : CompactSpace3) (v : Fin k → TangentSpace (𝓡∂ 3) x) :
    (tensorLieForm η c).1 x v = η.1 x v • c := by
  simp [tensorLieForm, TauCeti.RoughForm.mapCoeff_apply]

theorem wedgeWith_tensorLieForm_right
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (η : TauCeti.SmoothForm (𝓡∂ 3) CompactSpace3 ℝ 2) (c : AdjointLieFiber IG G)
    (ξ : CompactLieGaugeAlg IG G) (x : CompactSpace3) (v : Fin 2 → TangentSpace (𝓡∂ 3) x) :
    (TauCeti.SmoothForm.wedgeWith κ (tensorLieForm η c) (gaugeAlgToZeroForm IG G ξ)).1 x v =
      κ c (ξ x) * η.1 x v := by
  rw [TauCeti.SmoothForm.wedgeWith_apply_zero_right, tensorLieForm_apply,
    gaugeAlgToZeroForm_apply_zero, map_smul, smul_apply, smul_eq_mul, mul_comm]

theorem wedgeWith_tensorLieForm_tensorLieForm
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (α : TauCeti.SmoothForm (𝓡∂ 3) CompactSpace3 ℝ 1)
    (β : TauCeti.SmoothForm (𝓡∂ 3) CompactSpace3 ℝ 2) (c₁ c₂ : AdjointLieFiber IG G) :
    (TauCeti.SmoothForm.wedgeWith κ (tensorLieForm α c₁) (tensorLieForm β c₂)).1 =
      κ c₁ c₂ • (TauCeti.SmoothForm.wedge α β).1 := by
  ext x v; rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    TauCeti.SmoothForm.wedgeWith_apply, TauCeti.SmoothForm.wedge_apply, smul_eq_mul]
  simp only [tensorLieForm_apply, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm (κ c₁ c₂), mul_assoc]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [mul_smul_comm]; congr 1; ring

theorem mextDeriv_tensorLieForm_zero (f : C^∞⟮𝓡∂ 3, CompactSpace3; 𝓘(ℝ), ℝ⟯)
    (c : AdjointLieFiber IG G) :
    TauCeti.mextDerivₗ (𝓡∂ 3) 0 (tensorLieForm (TauCeti.SmoothForm.ofFunction f) c) =
      tensorLieForm (TauCeti.mextDerivₗ (𝓡∂ 3) 0 (TauCeti.SmoothForm.ofFunction f)) c :=
  TauCeti.SmoothForm.mextDerivₗ_mapCoeff _ _

variable [FiniteDimensional ℝ EG]

/-- Infinitesimal gauge generator `X_ξ(A, E) = (D_A ξ, [E, ξ])`. -/
def infGaugeGen (A : Space3LieForm IG G 1) (E : Space3LieForm IG G 2)
    (ξ : CompactLieGaugeAlg IG G) : Space3LieForm IG G 1 × Space3LieForm IG G 2 :=
  (covDerivZero A ξ,
    TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) E (gaugeAlgToZeroForm IG G ξ))

theorem infGaugeGen_def (A : Space3LieForm IG G 1) (E : Space3LieForm IG G 2)
    (ξ : CompactLieGaugeAlg IG G) : infGaugeGen A E ξ = (covDerivZero A ξ,
      TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) E
        (gaugeAlgToZeroForm IG G ξ)) := (rfl)

/-- Symplectic pairing with the infinitesimal gauge generator:
`ω_{(A,E)}(X_ξ, (δA, δE)) = ∫_{D³} (κ(D_A ξ ∧ δE) - κ([E, ξ] ∧ δA))`. -/
theorem ymSymplecticForm_infGaugeGen (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (A δA : Space3LieForm IG G 1) (E δE : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) :
    ymSymplecticForm o κ (infGaugeGen A E ξ) (δA, δE) =
      bulkWedgePairing o κ rfl (covDerivZero A ξ) δE - bulkWedgePairing o κ rfl
        (TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) E
          (gaugeAlgToZeroForm IG G ξ)) δA := (rfl)

/-- Candidate Gauss-law momentum map pairing `⟨μ(A, E), ξ⟩ = ∫_{D³} κ(D_A E ∧ ξ)`. -/
def momentumPairing (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (A : Space3LieForm IG G 1) (E : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) : ℝ :=
  bulkWedgePairing o κ rfl (covDerivTwo A E) (gaugeAlgToZeroForm IG G ξ)

theorem momentumPairing_def (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (A : Space3LieForm IG G 1) (E : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) :
    momentumPairing o κ A E ξ =
      bulkWedgePairing o κ rfl (covDerivTwo A E) (gaugeAlgToZeroForm IG G ξ) := (rfl)

/-- Directional derivative `d⟨μ, ξ⟩_{(A,E)}(δA, δE) = ∫_{D³} κ((D_A δE + [δA ∧ E]) ∧ ξ)`. -/
def momentumPairingVariation (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (A δA : Space3LieForm IG G 1) (E δE : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) : ℝ :=
  bulkWedgePairing o κ rfl (covDerivTwo A δE) (gaugeAlgToZeroForm IG G ξ) + bulkWedgePairing o κ rfl
    (TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) δA E)
    (gaugeAlgToZeroForm IG G ξ)

theorem momentumPairingVariation_def (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (A δA : Space3LieForm IG G 1) (E δE : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) :
    momentumPairingVariation o κ A δA E δE ξ =
      bulkWedgePairing o κ rfl (covDerivTwo A δE) (gaugeAlgToZeroForm IG G ξ) +
        bulkWedgePairing o κ rfl (TauCeti.SmoothForm.wedgeWith
          (AdjointLieFiber.lieBracketCLM IG G) δA E) (gaugeAlgToZeroForm IG G ξ) := (rfl)

/-- `momentumPairingVariation` is the exact `t = 0` directional derivative of
`t ↦ ⟨μ(A + t δA, E + t δE), ξ⟩`. -/
theorem hasDerivAt_momentumPairing (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ)
    (A δA : Space3LieForm IG G 1) (E δE : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) :
    HasDerivAt (fun t : ℝ ↦ momentumPairing o κ (A + t • δA) (E + t • δE) ξ)
      (momentumPairingVariation o κ A δA E δE ξ) 0 := by
  let c₀ := momentumPairing o κ A E ξ; let c₁ := momentumPairingVariation o κ A δA E δE ξ
  let c₂ := bulkWedgePairing o κ rfl (TauCeti.SmoothForm.wedgeWith
    (AdjointLieFiber.lieBracketCLM IG G) δA δE) (gaugeAlgToZeroForm IG G ξ)
  have hexpand (t : ℝ) :
      momentumPairing o κ (A + t • δA) (E + t • δE) ξ = c₀ + t * c₁ + t ^ 2 * c₂ := by
    simp only [c₀, c₁, c₂, momentumPairing_def, momentumPairingVariation_def, covDerivTwo_def,
      map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      bulkWedgePairing_add_left, bulkWedgePairing_smul_left]; ring
  exact (((((hasDerivAt_id 0).mul_const c₁).const_add c₀).congr_deriv (one_mul c₁)).fun_add
    (by simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂) |>.congr_deriv
      (add_zero c₁)).congr_of_eventuallyEq (Filter.Eventually.of_forall hexpand)

/-- **Exact symplectic variation identity**:
`d⟨μ, ξ⟩_{(A,E)}(δA, δE) = -ω_{(A,E)}(X_ξ, (δA, δE)) + ∫_{∂D³} κ(δE ∧ ξ)`. -/
theorem momentumPairingVariation_eq (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    {κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ}
    (hsym : ∀ x y, κ x y = κ y x) (hκ : IsAdInvariantPairing IG G κ)
    (A δA : Space3LieForm IG G 1) (E δE : Space3LieForm IG G 2) (ξ : CompactLieGaugeAlg IG G) :
    momentumPairingVariation o κ A δA E δE ξ =
      -ymSymplecticForm o κ (infGaugeGen A E ξ) (δA, δE) + boundaryWedgePairing o κ δE ξ := by
  rw [momentumPairingVariation_def, bulkWedgePairing_covDerivTwo_eq o hκ A δE ξ,
    ← bulkWedgePairing_comm_one_two o hsym (covDerivZero A ξ) δE, show bulkWedgePairing o κ rfl
      (TauCeti.SmoothForm.wedgeWith (AdjointLieFiber.lieBracketCLM IG G) δA E)
      (gaugeAlgToZeroForm IG G ξ) = bulkWedgePairing o κ rfl δA (TauCeti.SmoothForm.wedgeWith
        (AdjointLieFiber.lieBracketCLM IG G) E (gaugeAlgToZeroForm IG G ξ)) by
      rw [bulkWedgePairing_def, bulkWedgePairing_def, smoothForm_cast_refl, smoothForm_cast_refl]
      congr 2; exact TauCeti.SmoothBundleForm.ext fun y w ↦
        TauCeti.SmoothForm.wedgeWith_assoc_apply (AdjointLieFiber.lieBracketCLM IG G) κ
          (AdjointLieFiber.lieBracketCLM IG G) κ (fun a b c ↦ by
            simpa only [AdjointLieFiber.lieBracketCLM_apply] using
              lieInvariant_of_isAdInvariantPairing hκ a b c) δA E (gaugeAlgToZeroForm IG G ξ) y w,
    bulkWedgePairing_comm_one_two o hsym δA, ymSymplecticForm_infGaugeGen]; ring

theorem boundaryWedgePairing_eq_zero_of_mem_ideal
    (o : TauCeti.Manifold.Orientation (𝓡∂ 3) CompactSpace3 (Fin 3))
    (κ : AdjointLieFiber IG G →L[ℝ] AdjointLieFiber IG G →L[ℝ] ℝ) (δE : Space3LieForm IG G 2)
    {ξ : CompactLieGaugeAlg IG G} (hξ : ξ ∈ boundaryZeroLieIdeal IG G) :
    boundaryWedgePairing o κ δE ξ = 0 := by
  rw [boundaryWedgePairing_def, show TauCeti.boundaryRestriction (TauCeti.SmoothForm.wedgeWith κ
      δE (gaugeAlgToZeroForm IG G ξ)).1 = 0 by
    ext u v; rw [TauCeti.boundaryRestriction_apply, TauCeti.SmoothForm.wedgeWith_apply_zero_right,
      gaugeAlgToZeroForm_apply_zero, (mem_boundaryZeroLieIdeal_iff _ _ ξ).mp hξ u.1
        (mem_boundary_compactSpace3_iff.mp u.2), map_zero]; simp]
  exact TauCeti.integralTopForm_zero _

/-- Smooth radial 2-form `ι_x dVol` on `Space3`. -/
def radialTwoForm : TauCeti.SmoothForm 𝓘(ℝ, Space3) Space3 ℝ 2 :=
  ⟨fun x ↦ stdSpace3Orientation.volumeFormL.curryLeft x, (TauCeti.isSmoothForm_modelSpace_iff.mpr
    (stdSpace3Orientation.volumeFormL.curryLeft :
      Space3 →L[ℝ] Space3 [⋀^Fin 2]→L[ℝ] ℝ).contDiff).mem_smoothBundleForms⟩

theorem radialTwoForm_apply (x v₁ v₂ : Space3) :
    radialTwoForm.1 x ![v₁, v₂] = stdSpace3Orientation.volumeForm ![x, v₁, v₂] := by
  change stdSpace3Orientation.volumeFormL.curryLeft x ![v₁, v₂] = _
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, Orientation.volumeFormL_apply]

theorem mpullback_closedBall_apply {k : ℕ} (φ : TauCeti.RoughForm 𝓘(ℝ, Space3) Space3 ℝ k)
    (y : CompactSpace3) (c : Fin k → TangentSpace (𝓡∂ 3) y) :
    TauCeti.mpullback (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val φ y c =
      φ (y : Space3) (fun i ↦ (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) y) (c i)) := by
  rw [TauCeti.mpullback_apply]; congr 1; ext i; exact (ContinuousLinearMap.ext_iff.1
    (TauCeti.subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 3) y) (c i)).symm

end SymplecticVariation

end Papers.arxiv_2502_16151
