module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Manzoni, "On the solution of the
   harmonic-divgrad PDEs system", arXiv:2501.07506 (v2), https://arxiv.org/abs/2501.07506, DOI:
   https://doi.org/10.1007/s10958-026-08676-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RiemannianCovering
public import PaperLib.Geometry.Riemannian.PositiveSpaceForm
public import PaperLib.Geometry.Riemannian.SpaceForm
public import Papers.arxiv_2501_07506.SpaceFormClassification

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-!
# Space Forms and the Killing–Hopf Theorem

This module formalizes Section 2 of Federico Manzoni, *"On the solution of the harmonic-divgrad
PDEs system"* (`arXiv:2501.07506`), under standard Lean axioms:

1. **Definition of a space form** (`IsSpaceForm`): a complete smooth Riemannian manifold `(M, g)`
   of constant sectional curvature `K : ℝ`.
2. **Canonical examples of space forms**: Euclidean `D`-space `ℝ^D` (`K = 0`), the round
   `D`-sphere `S^D(1 / √K)` (`K > 0`), and hyperbolic `D`-space `ℍ^D(1 / √(-K))` (`K < 0`).
3. **The Killing–Hopf Theorem** (`killingHopf_pos`, `killingHopf_zero`, `killingHopf_neg`, and the
   unified curvature-sign trichotomy `killingHopf_trichotomy`), including the smooth Riemannian
   universal covering map `π : M̃ → M` satisfying `g̃ = π* g` (`IsCoveringMap π ∧ Surjective π ∧
   IsLocalRiemannianIsometry I I π`).

## Main declarations

- `Papers.«arxiv-2501.07506».IsSpaceForm`, `isSpaceForm_def`, `isSpaceForm_iff`: space-form
  predicate on smooth Riemannian manifolds.
- `Papers.«arxiv-2501.07506».isSpaceForm_euclideanSpace`,
  `Papers.«arxiv-2501.07506».isSpaceForm_sphereRoundMetricOfRadius`,
  `Papers.«arxiv-2501.07506».isSpaceForm_hyperbolicModelMetric`: the three canonical examples.
- `Papers.«arxiv-2501.07506».killingHopf_pos`,
  `Papers.«arxiv-2501.07506».killingHopf_zero`,
  `Papers.«arxiv-2501.07506».killingHopf_neg`,
  `Papers.«arxiv-2501.07506».killingHopf_trichotomy`: the Killing–Hopf universal Riemannian
  covering theorem across all three curvature regimes (`K > 0`, `K = 0`, `K < 0`).

## Source correspondence

- `main.tex` (`arXiv:2501.07506v2`):
  - Definition 2.1 (`main.tex:83–85`, Space form): `IsSpaceForm`, `isSpaceForm_iff`, and canonical
    examples `isSpaceForm_euclideanSpace`, `isSpaceForm_sphereRoundMetricOfRadius`,
    `isSpaceForm_hyperbolicModelMetric`.
  - Theorem 2.1 (`main.tex:87–119`, `\label{tkh}`, Killing–Hopf theorem and universal Riemannian
    covering diagram `π : M̃ → M` with `g̃ = π* g`): `killingHopf_pos`, `killingHopf_zero`,
    `killingHopf_neg`, `killingHopf_trichotomy`. Standard tacit manifold hypotheses (connectedness,
    boundarylessness, and `2 ≤ d` for the spherical `K > 0` branch where 1-manifolds have vacuous
    sectional curvature and `S¹` is not simply connected) are stated explicitly.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_07506

open Bundle CovariantDerivative Function Manifold Metric Module Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

universe u

/-! ### 1. Definition of Space Forms and Canonical Model Spaces -/

section SpaceFormDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian manifold `(M, g)` is a **space form** of sectional curvature `K : ℝ` if its
metric distance agrees with its Riemannian distance (`IsRiemannianManifold I M`), it is metrically
complete (`CompleteSpace M`, equivalent by Hopf–Rinow to geodesic completeness), and its
Levi-Civita connection has constant sectional curvature `K`. -/
def IsSpaceForm (K : ℝ) : Prop :=
  IsRiemannianManifold I M ∧
    CompleteSpace M ∧
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K

theorem isSpaceForm_def (K : ℝ) :
    IsSpaceForm I M K ↔
      IsRiemannianManifold I M ∧
        CompleteSpace M ∧
        (leviCivitaConnection I M).HasConstantSectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) K :=
  Iff.rfl

@[simp, grind =]
theorem isSpaceForm_iff (K : ℝ) :
    IsSpaceForm I M K ↔
      IsRiemannianManifold I M ∧
        CompleteSpace M ∧
        (leviCivitaConnection I M).HasConstantSectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) K :=
  Iff.rfl

/-- A space form's metric distance agrees with its Riemannian distance. -/
theorem IsSpaceForm.isRiemannianManifold {K : ℝ} (h : IsSpaceForm I M K) :
    IsRiemannianManifold I M :=
  h.1

/-- A space form is metrically complete. -/
theorem IsSpaceForm.completeSpace {K : ℝ} (h : IsSpaceForm I M K) :
    CompleteSpace M :=
  h.2.1

/-- The Levi-Civita connection of a space form of curvature `K` has constant sectional curvature
`K`. -/
theorem IsSpaceForm.hasConstantSectionalCurvature {K : ℝ}
    (h : IsSpaceForm I M K) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K :=
  h.2.2

end SpaceFormDef

section CanonicalModels

/-- `D`-dimensional Euclidean space `ℝ^D` (`D = d + 1`) is a flat space form (`K = 0`). -/
theorem isSpaceForm_euclideanSpace (d : ℕ) :
    IsSpaceForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin (d + 1))) 0 :=
  ⟨inferInstance, inferInstance, TauCeti.hasConstantSectionalCurvature_euclideanSpace d⟩

private def withMetricRiemannianIsometryLocal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) = g.toRiemannianMetric) :
    RiemannianIsometry I I (WithMetric g) M where
  toDiffeomorph := WithMetric.diffeomorph g ∞
  inner_mfderiv' x v w := by
    rw [show ⇑(WithMetric.diffeomorph g ∞) = WithMetric.ofWithMetric from
      WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]
    change RiemannianBundle.g.inner x.ofWithMetric _ _ = _
    rw [hg]
    rfl

/-- The round `(d + 1)`-sphere of radius `1 / √K` (`K > 0`) is a positive-curvature space form of
sectional curvature `K`. -/
theorem isSpaceForm_sphereRoundMetricOfRadius (d : ℕ) {K : ℝ} (hK : 0 < K) :
    let gS := TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
      (1 / Real.sqrt K) (one_div_pos.mpr (Real.sqrt_pos.mpr hK))
    let _ : T3Space (WithMetric gS) := (WithMetric.homeomorph gS).isEmbedding.t3Space
    let _ : PreconnectedSpace (WithMetric gS) := by
      have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega
      have _ : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
        Subtype.preconnectedSpace (isPathConnected_sphere
          (E := EuclideanSpace ℝ (Fin (d + 2))) hrank 0 zero_le_one).isConnected.isPreconnected
      exact DenseRange.preconnectedSpace (WithMetric.homeomorph gS).symm.surjective.denseRange
        (WithMetric.homeomorph gS).symm.continuous
    let _ : MetricSpace (WithMetric gS) :=
      MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) (WithMetric gS)
    IsSpaceForm (𝓡 (d + 1)) (WithMetric gS) K := by
  intro gS _ _ _
  refine ⟨⟨fun _ _ ↦ rfl⟩, complete_of_compact, ?_⟩
  let r : ℝ := 1 / Real.sqrt K
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr hK)
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
      TangentSpace (𝓡 (d + 1)) x) := ⟨gS.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) := Bundle.instIsContMDiffRiemannianBundle gS
  let Φ : RiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) (WithMetric gS)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
    withMetricRiemannianIsometryLocal gS rfl
  have hrK : (r ^ 2)⁻¹ = K := by
    dsimp only [r]
    rw [div_pow, one_pow, Real.sq_sqrt hK.le, one_div, inv_inv]
  refine (Φ.hasConstantSectionalCurvature_iff K).1 ?_
  rw [← hrK]
  exact TauCeti.hasConstantSectionalCurvature_sphereRoundMetricOfRadius hr

/-- Hyperbolic `(d + 1)`-space `WithMetric (hyperbolicModelMetric d hK)` (`K < 0`) is a
negative-curvature space form of sectional curvature `K`. -/
theorem isSpaceForm_hyperbolicModelMetric (d : ℕ) {K : ℝ} (hK : K < 0) :
    let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
    let gH := TauCeti.hyperbolicModelMetric d hK
    let _ : T3Space (WithMetric gH) := (WithMetric.homeomorph gH).isEmbedding.t3Space
    let _ : PreconnectedSpace (WithMetric gH) :=
      DenseRange.preconnectedSpace (WithMetric.homeomorph gH).symm.surjective.denseRange
        (WithMetric.homeomorph gH).symm.continuous
    let _ : MetricSpace (WithMetric gH) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) (WithMetric gH)
    IsSpaceForm 𝓘(ℝ, F) (WithMetric gH) K := by
  intro F gH _ _ _
  let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
      TangentSpace 𝓘(ℝ, F) x) := ⟨gH.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F
      (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦ TangentSpace 𝓘(ℝ, F) x) :=
    Bundle.instIsContMDiffRiemannianBundle gH
  let _ : IsContinuousRiemannianBundle F
      (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦ TangentSpace 𝓘(ℝ, F) x) :=
    Bundle.instIsContinuousRiemannianBundle gH.toContinuousRiemannianMetric
  let Φ : RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, F) (WithMetric gH)
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    withMetricRiemannianIsometryLocal gH rfl
  have hcomp : CompleteSpace (WithMetric gH) := by
    let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
    exact (IsometryClass.toIsometryEquiv Φ).completeSpace_iff.2
      (TauCeti.completeSpace_hyperbolicModel d hK)
  exact ⟨⟨fun _ _ ↦ rfl⟩, hcomp, (Φ.hasConstantSectionalCurvature_iff K).1
    (TauCeti.hasConstantSectionalCurvature_hyperbolicModel d hK)⟩

end CanonicalModels

/-! ### 2. The Killing–Hopf Theorem -/

section KillingHopf

/-- Pulling back a metric of constant sectional curvature `K` along a local Riemannian isometry
gives constant sectional curvature `K`. -/
private theorem hasConstantSectionalCurvature_of_isLocalRiemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [T2Space M'] [IsManifold I ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M' ↦ TangentSpace I x)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M' → M} (hf : IsLocalRiemannianIsometry I I f) {K : ℝ}
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K) :
    (leviCivitaConnection I M').HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M' ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [CovariantDerivative.hasConstantSectionalCurvature_iff]
  intro x
  rw [CovariantDerivative.hasSectionalCurvatureAt_iff]
  intro u v huv
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  have hcomp : e.toLinearEquiv ∘ ![u, v] = ![mfderiv I I f x u, mfderiv I I f x v] := by
    ext i; fin_cases i <;> simp [he]
  have huv' : LinearIndependent ℝ ![mfderiv I I f x u, mfderiv I I f x v] := by
    rw [← hcomp]
    exact (e.toLinearEquiv.toLinearMap.linearIndependent_iff (LinearEquiv.ker e.toLinearEquiv)).2
      huv
  rw [← hf.sectionalCurvature_mfderiv x u v]
  exact (hK.hasSectionalCurvatureAt (f x)).sectionalCurvature_eq _ _ huv'

private theorem universalCover_of_isSpaceForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {K : ℝ} (hM : IsSpaceForm I M K)
    {P : ∀ (M' : Type u) [MetricSpace M'] [CompleteSpace M'] [ChartedSpace H M']
      [SimplyConnectedSpace M'] [BoundarylessManifold I M'] [IsManifold I ∞ M']
      [RiemannianBundle (fun x' : M' ↦ TangentSpace I x')]
      [IsContMDiffRiemannianBundle I ∞ E (fun x' : M' ↦ TangentSpace I x')]
      [IsRiemannianManifold I M'], Prop}
    (hP : ∀ (M' : Type u) [MetricSpace M'] [CompleteSpace M'] [ChartedSpace H M']
      [SimplyConnectedSpace M'] [BoundarylessManifold I M'] [IsManifold I ∞ M']
      [RiemannianBundle (fun x' : M' ↦ TangentSpace I x')]
      [IsContMDiffRiemannianBundle I ∞ E (fun x' : M' ↦ TangentSpace I x')]
      [IsRiemannianManifold I M'], IsSpaceForm I M' K → P M') :
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : CompleteSpace M') (_ : ChartedSpace H M')
      (_ : SimplyConnectedSpace M') (_ : BoundarylessManifold I M') (_ : IsManifold I ∞ M')
      (_ : RiemannianBundle (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsRiemannianManifold I M')
      (proj : M' → M),
      IsCoveringMap proj ∧ Surjective proj ∧ IsLocalRiemannianIsometry I I proj ∧
      IsSpaceForm I M' K ∧ P M' := by
  have _ : IsRiemannianManifold I M := hM.isRiemannianManifold
  have _ : CompleteSpace M := hM.completeSpace
  obtain ⟨M', _, _, _, _, _, _, _, _, _, _, proj, hcov, hsurj, hloc⟩ :=
    TauCeti.Manifold.exists_universalCover_localRiemannianIsometry (I := I) (M := M)
  have hcurv' : (leviCivitaConnection I M').HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) K :=
    hasConstantSectionalCurvature_of_isLocalRiemannianIsometry hloc hM.hasConstantSectionalCurvature
  have hSF' : IsSpaceForm I M' K := ⟨inferInstance, inferInstance, hcurv'⟩
  exact ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    proj, hcov, hsurj, hloc, hSF', hP M' hSF'⟩

/-- **Killing–Hopf Theorem (positive curvature, `K > 0`)**:
Every connected, boundaryless `(d + 1)`-dimensional (`1 ≤ d`, so dimension `D = d + 1 ≥ 2`) space
form `(M, g)` of constant sectional curvature `K > 0` admits a smooth universal Riemannian covering
`proj : M' → M` (`g' = proj* g`) whose total space `(M', g')` is globally smoothly isometric to the
round `(d + 1)`-sphere `S^{d+1}(1 / √K)`. -/
theorem killingHopf_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    {K : ℝ} (hK : 0 < K) (hM : IsSpaceForm I M K) :
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : CompleteSpace M') (_ : ChartedSpace H M')
      (_ : SimplyConnectedSpace M') (_ : BoundarylessManifold I M') (_ : IsManifold I ∞ M')
      (_ : RiemannianBundle (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsRiemannianManifold I M')
      (proj : M' → M),
      IsCoveringMap proj ∧ Surjective proj ∧ IsLocalRiemannianIsometry I I proj ∧
      IsSpaceForm I M' K ∧
      Nonempty (RiemannianIsometry (𝓡 (d + 1)) I
        (WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
          (1 / Real.sqrt K) (one_div_pos.mpr (Real.sqrt_pos.mpr hK)))) M') :=
  universalCover_of_isSpaceForm hM fun _ _ _ _ _ _ _ _ _ _ hM' ↦
    TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius hd hdim hK
      hM'.hasConstantSectionalCurvature

/-- **Killing–Hopf Theorem (zero curvature, `K = 0`)**:
Every connected, boundaryless `D`-dimensional space form `(M, g)` of constant sectional curvature
`0` admits a smooth universal Riemannian covering `proj : M' → M` (`g' = proj* g`) whose total space
`(M', g')` is globally smoothly isometric to `EuclideanSpace ℝ (Fin D)`. -/
theorem killingHopf_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {D : ℕ} (hdim : Module.finrank ℝ E = D) (hM : IsSpaceForm I M 0) :
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : CompleteSpace M') (_ : ChartedSpace H M')
      (_ : SimplyConnectedSpace M') (_ : BoundarylessManifold I M') (_ : IsManifold I ∞ M')
      (_ : RiemannianBundle (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsRiemannianManifold I M')
      (proj : M' → M),
      IsCoveringMap proj ∧ Surjective proj ∧ IsLocalRiemannianIsometry I I proj ∧
      IsSpaceForm I M' 0 ∧
      Nonempty (RiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) I
        (EuclideanSpace ℝ (Fin D)) M') :=
  universalCover_of_isSpaceForm hM fun _ _ _ _ _ _ _ _ _ _ hM' ↦
    exists_riemannianIsometry_euclideanSpace_of_flat hdim hM'.hasConstantSectionalCurvature

/-- **Killing–Hopf Theorem (negative curvature, `K < 0`)**:
Every connected, boundaryless `(d + 1)`-dimensional space form `(M, g)` of constant sectional
curvature `K < 0` admits a smooth universal Riemannian covering `proj : M' → M` (`g' = proj* g`)
whose total space `(M', g')` is globally smoothly isometric to hyperbolic `(d + 1)`-space
`WithMetric (TauCeti.hyperbolicModelMetric d hK)`. -/
theorem killingHopf_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    {K : ℝ} (hK : K < 0) (hM : IsSpaceForm I M K) :
    let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : CompleteSpace M') (_ : ChartedSpace H M')
      (_ : SimplyConnectedSpace M') (_ : BoundarylessManifold I M') (_ : IsManifold I ∞ M')
      (_ : RiemannianBundle (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsRiemannianManifold I M')
      (proj : M' → M),
      IsCoveringMap proj ∧ Surjective proj ∧ IsLocalRiemannianIsometry I I proj ∧
      IsSpaceForm I M' K ∧
      Nonempty (RiemannianIsometry 𝓘(ℝ, F) I
        (WithMetric (TauCeti.hyperbolicModelMetric d hK)) M') :=
  universalCover_of_isSpaceForm hM fun _ _ _ _ _ _ _ _ _ _ hM' ↦
    exists_riemannianIsometry_hyperbolicModelMetric_of_neg hdim hK
      hM'.hasConstantSectionalCurvature

/-- **Unified Killing–Hopf Trichotomy Theorem**:
Every connected, boundaryless `(d + 1)`-dimensional (`1 ≤ d`, so dimension `D = d + 1 ≥ 2`) space
form `(M, g)` of constant sectional curvature `K : ℝ` admits a smooth universal Riemannian covering
`proj : M' → M` (`g' = proj* g`) whose total space `(M', g')` is globally smoothly isometric to:
- `S^{d+1}(1 / √K)` if `K > 0`,
- `ℝ^{d+1}` if `K = 0`,
- `ℍ^{d+1}(1 / √(-K))` if `K < 0`. -/
theorem killingHopf_trichotomy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d + 1)
    {K : ℝ} (hM : IsSpaceForm I M K) :
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : CompleteSpace M') (_ : ChartedSpace H M')
      (_ : SimplyConnectedSpace M') (_ : BoundarylessManifold I M') (_ : IsManifold I ∞ M')
      (_ : RiemannianBundle (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x' : M' ↦ TangentSpace I x'))
      (_ : IsRiemannianManifold I M')
      (proj : M' → M),
      IsCoveringMap proj ∧ Surjective proj ∧ IsLocalRiemannianIsometry I I proj ∧
      IsSpaceForm I M' K ∧
      ((∃ hK : 0 < K,
          Nonempty (RiemannianIsometry (𝓡 (d + 1)) I
            (WithMetric (TauCeti.sphereRoundMetricOfRadius
              (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
              (1 / Real.sqrt K) (one_div_pos.mpr (Real.sqrt_pos.mpr hK)))) M')) ∨
        (K = 0 ∧
          Nonempty (RiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I
            (EuclideanSpace ℝ (Fin (d + 1))) M')) ∨
        (∃ hK : K < 0,
          Nonempty (RiemannianIsometry
            𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) I
            (WithMetric (TauCeti.hyperbolicModelMetric d hK)) M'))) := by
  rcases lt_trichotomy K 0 with hneg | rfl | hpos
  · obtain ⟨M', _, _, _, _, _, _, _, _, _, proj, hcov, hsurj, hloc, hSF, hisom⟩ :=
      killingHopf_neg hdim hneg hM
    exact ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      proj, hcov, hsurj, hloc, hSF, Or.inr (Or.inr ⟨hneg, hisom⟩)⟩
  · obtain ⟨M', _, _, _, _, _, _, _, _, _, proj, hcov, hsurj, hloc, hSF, hisom⟩ :=
      killingHopf_zero hdim hM
    exact ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      proj, hcov, hsurj, hloc, hSF, Or.inr (Or.inl ⟨rfl, hisom⟩)⟩
  · obtain ⟨M', _, _, _, _, _, _, _, _, _, proj, hcov, hsurj, hloc, hSF, hisom⟩ :=
      killingHopf_pos hd hdim hpos hM
    exact ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      proj, hcov, hsurj, hloc, hSF, Or.inl ⟨hpos, hisom⟩⟩

end KillingHopf

end Papers.arxiv_2501_07506

end
