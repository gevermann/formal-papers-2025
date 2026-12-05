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

import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Manifold Model Order Reduction, MPG, POD, and Generalized Manifold Galerkin

This module formalizes in Lean with standard Lean axioms the differential-geometric model order
reduction (MOR) theory and proofs of Aboussalah and Ed-dib, *GeoHNNs: Geometric Hamiltonian Neural
Networks* (`arXiv:2507.15678v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_15678`:
* `manifoldApproxEdist_eq_zero_of_subset_range`, `manifoldApproxDist_eq_zero_of_subset_range`,
  `manifoldApproxDist_eq_csSup`: solution-set membership and worst-case approximation distance.
* `IsReductionMap.contMDiff_pointReductionOf`, `IsReductionMap.point_projection`,
  `IsReductionMap.isSmoothPointReduction`, `IsReductionMap.tangent_projection`,
  `IsReductionMap.eta`: smooth splitting and point/tangent projection identities of reduction maps.
* `reducedTrajectory_chain_rule`, `reducedTrajectory_isManifoldIVPSolution`,
  `exact_reproduction_of_solution`: exact reproduction of full-order solutions via the ROM.
* `pod_point_projection_iff_biorthogonal`, `pod_tangent_projection_iff_biorthogonal`,
  `pod_literalTypo_not_tangent_projection`, `mfderiv_podPointReduction`,
  `tangentReductionAt_mpgReductionMap_pod`: linear POD biorthogonality, literal-formula erratum,
  and POD tangent reduction `R_MPG|_{φ(m)} = Dϱ|_{φ(m)} = Wᵀ`.
* `mfderiv_pointReduction_comp_mfderiv`, `isReductionMap_mpgReductionMap`,
  `mpg_romVectorField_linear_eq_petrovGalerkin`,
  `isReductionMap_mpgReductionMap_pod_iff_biorthogonal`: Manifold Petrov--Galerkin (MPG) reduction.
* `cotangentPullback_comp_musicalFlat02_comp_mfderiv`, `gmgFiberMapAt_comp_mfderiv`,
  `gmgMapOnImage_tangentMap`, `isSmoothTensor02_riemannianMetric`, `isSmoothTensor02_smoothTwoForm`,
  `isSmoothTensor02_pullbackTensor02`, `isSmoothTensor02_pullbackTensor02_smoothTwoForm`,
  `isSmoothTensor02_pullbackTensor02_riemannianMetric`,
  `isNondegenerateTensor02_pullback_riemannianMetric`, `gmgMapOnImage_riemannianMetric_tangentMap`,
  `parabolaEmbedding_isSmoothEmbedding`, `parabola_mpg_and_riemannian_gmg_witness`: Generalized
  Manifold Galerkin (GMG), smooth `(0, 2)`-tensor pullbacks, Riemannian specialization, and curved
  dimension-reducing witness ($N_{\mathrm{red}} = 1 < 2 = N$).

## Source correspondence

* `Project/Sections/background.tex:180--337`: Section 2.4 on solution manifolds, reduction maps,
  ROM dynamics, exact reproduction, linear POD, Manifold Galerkin Projection (MPG), and GMG.
* `Project/Sections/mathematical_formalism.tex:319--395`: Appendix B proofs of Exact Reproduction,
  Manifold Galerkin Projection, Lemma `lemmaa`, and Generalized Manifold Galerkin.

## Formalization Notes

* In Example `ex: pod` (`Project/Sections/background.tex:284`), the linear tangent reduction is
  printed as `R|_h(v) := Wᵀ h` instead of `R|_h(v) := Wᵀ v`;
  `pod_literalTypo_not_tangent_projection` disproves `R|_{φ(ĥ)} ∘ dφ|_{ĥ} = id` on `ℝ²` when
  `Wᵀ V = I` for the literal formula, whereas `pod_tangent_projection_iff_biorthogonal` proves
  the equivalence for `R|_h(v) := Wᵀ v`.
-/

public section

namespace Papers.arxiv_2507_15678

open Bundle Matrix Set
open scoped ContDiff Manifold ENNReal Topology

/-! ### 1. Solution Set and Manifold Approximation Distance -/

section SolutionApproximation
/-- Every trajectory point `γ t μ` with `t ∈ calI` and `μ ∈ calP` belongs to `solutionSet`. -/
theorem apply_mem_solutionSet {P H_full : Type*} (γ : ℝ → P → H_full) {calI : Set ℝ}
    {calP : Set P} {t : ℝ} {μ : P} (ht : t ∈ calI) (hμ : μ ∈ calP) :
    γ t μ ∈ solutionSet γ calI calP := (mem_solutionSet_iff).mpr ⟨t, ht, μ, hμ, rfl⟩
/-- Nonemptiness of the parametric solution set from nonempty time and parameter sets. -/
theorem solutionSet_nonempty {P H_full : Type*} (γ : ℝ → P → H_full) {calI : Set ℝ}
    {calP : Set P} (hI : calI.Nonempty) (hP : calP.Nonempty) :
    (solutionSet γ calI calP).Nonempty := by
  rcases hI with ⟨t, ht⟩; rcases hP with ⟨μ, hμ⟩; exact ⟨γ t μ, apply_mem_solutionSet γ ht hμ⟩
/-- Monotonicity of the extended-real manifold approximation error with respect to `S`. -/
theorem manifoldApproxEdist_mono {H_red H_full : Type*} [PseudoEMetricSpace H_full]
    (φ : H_red → H_full) {S₁ S₂ : Set H_full} (hS : S₁ ⊆ S₂) :
    manifoldApproxEdist φ S₁ ≤ manifoldApproxEdist φ S₂ := by
  rw [manifoldApproxEdist_def, manifoldApproxEdist_def]; exact biSup_mono hS
/-- Vanishing of the extended-real and real manifold approximation distances when `S ⊆ range φ`. -/
theorem manifoldApproxEdist_eq_zero_of_subset_range {H_red H_full : Type*}
    [PseudoMetricSpace H_full] {φ : H_red → H_full} {S : Set H_full} (hS : S ⊆ Set.range φ) :
    manifoldApproxEdist φ S = 0 ∧ manifoldApproxDist φ S = 0 := by
  have he : manifoldApproxEdist φ S = 0 := by
    rw [manifoldApproxEdist_def]
    exact le_antisymm (iSup₂_le fun _ hh ↦ (Metric.infEDist_zero_of_mem (hS hh)).le) zero_le
  exact ⟨he, by rw [manifoldApproxDist_def, he, ENNReal.toReal_zero]⟩
/-- Vanishing of the real-valued manifold approximation distance when `S ⊆ Set.range φ`. -/
theorem manifoldApproxDist_eq_zero_of_subset_range {H_red H_full : Type*}
    [PseudoMetricSpace H_full] {φ : H_red → H_full} {S : Set H_full} (hS : S ⊆ Set.range φ) :
    manifoldApproxDist φ S = 0 := (manifoldApproxEdist_eq_zero_of_subset_range hS).2
/-- Supremum-infimum metric representation and nonnegativity of `manifoldApproxDist`. -/
theorem manifoldApproxDist_eq_csSup {H_red H_full : Type*} [MetricSpace H_full] [Nonempty H_red]
    (φ : H_red → H_full) {S : Set H_full} (hS : S.Nonempty)
    (hfin : manifoldApproxEdist φ S ≠ ⊤) :
    manifoldApproxDist φ S = (⨆ h : S, ⨅ h_red : H_red, dist (h : H_full) (φ h_red)) ∧
      0 ≤ manifoldApproxDist φ S := by
  refine ⟨?_, manifoldApproxDist_nonneg φ S⟩
  have hne : Nonempty S := hS.to_subtype
  let f : S → ℝ := fun h ↦ ⨅ h_red : H_red, dist (h : H_full) (φ h_red)
  have hf_eq : ∀ h : S, (Metric.infEDist (h : H_full) (Set.range φ)).toReal = f h := fun h ↦ by
    change Metric.infDist (h : H_full) (Set.range φ) = _
    rw [Metric.infDist_eq_iInf]
    exact (Set.rangeFactorization_surjective.iInf_comp
      (fun y : Set.range φ ↦ dist (h : H_full) (y : H_full))).symm
  have hf_le : ∀ h : S, f h ≤ manifoldApproxDist φ S := fun h ↦ by
    rw [← hf_eq h, manifoldApproxDist_def]; refine ENNReal.toReal_mono hfin ?_
    rw [manifoldApproxEdist_def]; exact le_biSup (fun x ↦ Metric.infEDist x (Set.range φ)) h.2
  have hbdd : BddAbove (Set.range f) := ⟨_, by rintro _ ⟨h, rfl⟩; exact hf_le h⟩
  refine le_antisymm ?_ (ciSup_le hf_le)
  obtain ⟨h₀⟩ := hne
  have hsup_nonneg : 0 ≤ ⨆ h : S, f h := (le_ciInf fun _ ↦ dist_nonneg).trans (le_ciSup hbdd h₀)
  rw [manifoldApproxDist_def]; refine ENNReal.toReal_le_of_le_ofReal hsup_nonneg ?_
  rw [manifoldApproxEdist_def]; refine iSup₂_le fun h hh ↦ ?_
  rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top (Set.range_nonempty φ)), hf_eq ⟨h, hh⟩]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨h, hh⟩)
end SolutionApproximation

/-! ### 2. Reduction Map Splitting, Exact Reproduction, and MPG -/

section ReductionAndMPG
variable {E_red : Type*} [NormedAddCommGroup E_red] [NormedSpace ℝ E_red]
  {M_red : Type*} [TopologicalSpace M_red] {J : ModelWithCorners ℝ E_red M_red}
  {H_red : Type*} [TopologicalSpace H_red] [ChartedSpace M_red H_red]
  {E_full : Type*} [NormedAddCommGroup E_full] [NormedSpace ℝ E_full]
  {M_full : Type*} [TopologicalSpace M_full] {I : ModelWithCorners ℝ E_full M_full}
  {H_full : Type*} [TopologicalSpace H_full] [ChartedSpace M_full H_full]

section SmoothManifoldMOR
variable [IsManifold J ∞ H_red] [IsManifold I ∞ H_full] {φ : H_red → H_full}
  {R : TangentBundle I H_full → TangentBundle J H_red}
/-- Smoothness of the point reduction `ϱ(h) = π(R(h, 0))` extracted from a reduction map `R`. -/
theorem IsReductionMap.contMDiff_pointReductionOf (hR : IsReductionMap J I φ R) :
    ContMDiff I J ∞ (pointReductionOf (I := I) (J := J) R) := by
  let f : H_full → TotalSpace E_red (TangentSpace J) :=
    fun x ↦ R (Bundle.zeroSection E_full (TangentSpace I) x)
  have hcomp : ContMDiff I (J.prod 𝓘(ℝ, E_red)) ∞ f :=
    hR.contMDiff.comp (Bundle.contMDiff_zeroSection ℝ (TangentSpace I))
  intro h
  let e := trivializationAt E_red (TangentSpace J) (f h).proj
  have hz : f h ∈ e.source := (Bundle.Trivialization.mem_source e).mpr
    (FiberBundle.mem_baseSet_trivializationAt E_red (TangentSpace J) (f h).proj)
  simpa [f, pointReductionOf_def, Bundle.zeroSection] using
    ((Bundle.Trivialization.contMDiffAt_iff (f := f) hz).mp (hcomp h)).1
/-- Point projection property `ϱ(φ(h_red)) = h_red` of the basepoint component of `R`. -/
theorem IsReductionMap.point_projection (hR : IsReductionMap J I φ R) (h_red : H_red) :
    pointReductionOf (I := I) (J := J) R (φ h_red) = h_red := by
  rw [pointReductionOf_apply]
  have h0 : TotalSpace.mk' E_full (φ h_red) (0 : TangentSpace I (φ h_red)) =
      tangentMap J I φ (TotalSpace.mk' E_red h_red (0 : TangentSpace J h_red)) := by
    simp [tangentMap]
  rw [h0, hR.leftInverse_tangentMap]
/-- The basepoint component `pointReductionOf R` of a reduction map is a smooth point reduction. -/
theorem IsReductionMap.isSmoothPointReduction (hR : IsReductionMap J I φ R) :
    IsSmoothPointReduction J I φ (pointReductionOf (I := I) (J := J) R) :=
  (isSmoothPointReduction_iff J I φ _).mpr ⟨hR.contMDiff_pointReductionOf, hR.point_projection⟩
/-- Tangent projection property `R|_{φ(h_red)}(dφ|_{h_red}(v_red)) = v_red`. -/
theorem IsReductionMap.tangent_projection (hR : IsReductionMap J I φ R) (h_red : H_red)
    (v_red : TangentSpace J h_red) :
    tangentReductionAt (I := I) (J := J) R (φ h_red) (mfderiv J I φ h_red v_red) = v_red := by
  rw [tangentReductionAt_apply]
  have hmk : TotalSpace.mk' E_full (φ h_red) (mfderiv J I φ h_red v_red) =
      tangentMap J I φ (TotalSpace.mk' E_red h_red v_red) := rfl
  rw [hmk, hR.leftInverse_tangentMap]
/-- Bundle splitting identity `R(h, v) = (ϱ(h), R|_h(v))` for a reduction map `R`. -/
theorem IsReductionMap.eta (hR : IsReductionMap J I φ R) (h : H_full) (v : TangentSpace I h) :
    R (TotalSpace.mk' E_full h v) = TotalSpace.mk' E_red
      (pointReductionOf (I := I) (J := J) R h) (tangentReductionAt (I := I) (J := J) R h v) := by
  ext; · exact hR.proj_eq h v
  · rw [tangentReductionAt_apply]; rfl
/-- On `Set.range φ`, `pointReductionOf R` agrees with the inverse `imagePointReduction`. -/
theorem IsReductionMap.pointReductionOf_eq_imagePointReduction (hR : IsReductionMap J I φ R)
    (hinj : Function.Injective φ) (y : Set.range φ) :
    pointReductionOf (I := I) (J := J) R y.1 = imagePointReduction hinj y := by
  rw [← apply_imagePointReduction hinj y, hR.point_projection]
/-- Chain-rule reduction of a full-order trajectory `γ` lying in `Set.range φ` on open `calI`. -/
theorem reducedTrajectory_chain_rule {X : (h : H_full) → TangentSpace I h} {calI : Set ℝ}
    {t₀ : ℝ} {m₀ : H_full} {γ : ℝ → H_full} (hR : IsReductionMap J I φ R)
    (hφ : ContMDiff J I ∞ φ) (hI : IsOpen calI) (hγ : IsManifoldIVPSolution I X calI t₀ m₀ γ)
    (hrange : ∀ t ∈ calI, γ t ∈ Set.range φ) :
    let β_red := pointReductionOf (I := I) (J := J) R ∘ γ
    (∀ t ∈ calI, φ (β_red t) = γ t) ∧ β_red t₀ = pointReductionOf (I := I) (J := J) R m₀ ∧
      ∀ t ∈ calI, HasMFDerivAt 𝓘(ℝ, ℝ) J β_red t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (romVectorField φ R X (β_red t))) := by
  dsimp only
  obtain ⟨hγ_int, hγ_init⟩ := (isManifoldIVPSolution_iff I X calI t₀ m₀ γ).mp hγ
  have hlift : ∀ t ∈ calI, φ ((pointReductionOf (I := I) (J := J) R ∘ γ) t) = γ t := by
    intro t ht; rcases hrange t ht with ⟨h_red, hh_red⟩
    simp only [Function.comp_apply, ← hh_red, hR.point_projection]
  refine ⟨hlift, by simp [hγ_init], fun t ht ↦ ?_⟩
  let β := pointReductionOf (I := I) (J := J) R ∘ γ
  have hnhds : calI ∈ 𝓝 t := hI.mem_nhds ht
  have hγ_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t))) :=
    (hγ_int.isMIntegralCurveAt hnhds).hasMFDerivAt
  have hβ_has : HasMFDerivAt 𝓘(ℝ, ℝ) J β t (mfderiv 𝓘(ℝ, ℝ) J β t) :=
    ((hR.contMDiff_pointReductionOf.mdifferentiable (by simp) (γ t)).comp t
      hγ_deriv.mdifferentiableAt).hasMFDerivAt
  have hcomp_has : HasMFDerivAt 𝓘(ℝ, ℝ) I (φ ∘ β) t
      ((mfderiv J I φ (β t)).comp (mfderiv 𝓘(ℝ, ℝ) J β t)) :=
    (hφ.mdifferentiable (by simp) (β t)).hasMFDerivAt.comp t hβ_has
  have hev : (φ ∘ β) =ᶠ[𝓝 t] γ := Filter.eventually_of_mem hnhds fun s hs ↦ hlift s hs
  have hclm_eq : (mfderiv J I φ (β t)).comp (mfderiv 𝓘(ℝ, ℝ) J β t) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)) :=
    (hcomp_has.congr_of_eventuallyEq hev.symm).mfderiv.symm.trans hγ_deriv.mfderiv
  have hvel_full : mfderiv J I φ (β t) (mfderiv 𝓘(ℝ, ℝ) J β t 1) = X (φ (β t)) := by
    have h1 : mfderiv J I φ (β t) (mfderiv 𝓘(ℝ, ℝ) J β t 1) = (1 : ℝ) • X (γ t) :=
      DFunLike.congr_fun hclm_eq (1 : ℝ)
    exact (h1.trans (one_smul ℝ (X (γ t)))).trans
      (congrArg (fun p : H_full ↦ (X p : E_full)) (hlift t ht).symm)
  have hvel_red : mfderiv 𝓘(ℝ, ℝ) J β t 1 = romVectorField φ R X (β t) := by
    have hbundle : tangentMap J I φ (TotalSpace.mk' E_red (β t) (mfderiv 𝓘(ℝ, ℝ) J β t 1)) =
        TotalSpace.mk' E_full (φ (β t)) (X (φ (β t))) :=
      congrArg (TotalSpace.mk' E_full (φ (β t))) hvel_full
    have hR_eq := congrArg TotalSpace.snd (congrArg R hbundle)
    rw [hR.leftInverse_tangentMap] at hR_eq
    exact hR_eq.trans (romVectorField_apply φ R X (β t)).symm
  have hclm_red : mfderiv 𝓘(ℝ, ℝ) J β t = (1 : ℝ →L[ℝ] ℝ).smulRight (romVectorField φ R X (β t)) :=
    ContinuousLinearMap.ext_ring (hvel_red.trans (one_smul ℝ (romVectorField φ R X (β t))).symm)
  exact hclm_red ▸ hβ_has
/-- The projected trajectory `pointReductionOf R ∘ γ` solves the reduced-order manifold IVP. -/
theorem reducedTrajectory_isManifoldIVPSolution {X : (h : H_full) → TangentSpace I h}
    {calI : Set ℝ} {t₀ : ℝ} {m₀ : H_full} {γ : ℝ → H_full} (hR : IsReductionMap J I φ R)
    (hφ : ContMDiff J I ∞ φ) (hI : IsOpen calI) (hγ : IsManifoldIVPSolution I X calI t₀ m₀ γ)
    (hrange : ∀ t ∈ calI, γ t ∈ Set.range φ) :
    IsManifoldIVPSolution J (romVectorField φ R X) calI t₀
      (pointReductionOf (I := I) (J := J) R m₀) (pointReductionOf (I := I) (J := J) R ∘ γ) := by
  obtain ⟨_, hinit, hderiv⟩ := reducedTrajectory_chain_rule hR hφ hI hγ hrange
  exact (isManifoldIVPSolution_iff _ _ _ _ _ _).mpr
    ⟨fun t ht ↦ (hderiv t ht).hasMFDerivWithinAt, hinit⟩
/-- Exact reproduction of a full-order solution via lifting the uniquely solvable ROM trajectory. -/
theorem exact_reproduction_of_solution {P : Type*} {X : P → (h : H_full) → TangentSpace I h}
    {γ₀ : P → H_full} {calI : Set ℝ} {t₀ : ℝ} (hφ : Manifold.IsSmoothEmbedding J I ∞ φ)
    (hR : IsReductionMap J I φ R) (μ : P) (hI : IsOpen calI)
    (hFOM : IsUniquelySolvableIVPOn I (X μ) calI t₀ (γ₀ μ))
    (hROM : IsUniquelySolvableIVPOn J (romVectorField φ R (X μ)) calI t₀
      (pointReductionOf (I := I) (J := J) R (γ₀ μ)))
    (hrange : ∀ t ∈ calI, ivpSolution hFOM t ∈ Set.range φ) :
    ∀ t ∈ calI, φ (ivpSolution hROM t) = ivpSolution hFOM t := by
  have hFOM_sol := ivpSolution_isManifoldIVPSolution hFOM
  obtain ⟨hlift, _, _⟩ := reducedTrajectory_chain_rule hR hφ.contMDiff hI hFOM_sol hrange
  have hβ_sol := reducedTrajectory_isManifoldIVPSolution hR hφ.contMDiff hI hFOM_sol hrange
  have heqOn := eqOn_ivpSolution_of_isManifoldIVPSolution hROM hβ_sol
  intro t ht; rw [← heqOn ht, hlift t ht]
/-- Consistency of the initial reduced state `pointReductionOf R (γ₀ μ)` with `φ⁻¹(γ(t₀; μ))`. -/
theorem reducedInitialState_eq_imagePointReduction {P : Type*}
    {X : P → (h : H_full) → TangentSpace I h} {γ₀ : P → H_full} {calI : Set ℝ} {t₀ : ℝ}
    (hφ : Manifold.IsSmoothEmbedding J I ∞ φ) (hR : IsReductionMap J I φ R) (μ : P)
    (ht₀ : t₀ ∈ calI) (hFOM : IsUniquelySolvableIVPOn I (X μ) calI t₀ (γ₀ μ))
    (hrange : ∀ t ∈ calI, ivpSolution hFOM t ∈ Set.range φ) :
    imagePointReduction hφ.isEmbedding.injective ⟨ivpSolution hFOM t₀, hrange t₀ ht₀⟩ =
      pointReductionOf (I := I) (J := J) R (γ₀ μ) := by
  rw [← hR.pointReductionOf_eq_imagePointReduction hφ.isEmbedding.injective]
  simp [ivpSolution_init]
end SmoothManifoldMOR

section GeneralMPG
variable (J I)
/-- The basepoint component of `mpgReductionMap I J ϱ` is `ϱ`. -/
theorem pointReductionOf_mpgReductionMap (ϱ : H_full → H_red) (h : H_full) :
    pointReductionOf (I := I) (J := J) (mpgReductionMap I J ϱ) h = ϱ h := by
  rw [pointReductionOf_apply, mpgReductionMap_apply]; rfl
/-- The tangent component of `mpgReductionMap I J ϱ` at `(h, v)` is `mfderiv I J ϱ h v`. -/
theorem tangentReductionAt_mpgReductionMap (ϱ : H_full → H_red) (h : H_full)
    (v : TangentSpace I h) :
    tangentReductionAt (I := I) (J := J) (mpgReductionMap I J ϱ) h v = mfderiv I J ϱ h v := by
  rw [tangentReductionAt_apply, mpgReductionMap_apply]; rfl
/-- Chain-rule left-inverse identity `dϱ|_{φ(h_red)} ∘ dφ|_{h_red} = id` for MPG. -/
theorem mfderiv_pointReduction_comp_mfderiv {φ : H_red → H_full} {ϱ : H_full → H_red}
    (hφ : Manifold.IsSmoothEmbedding J I ∞ φ) (hϱ : IsSmoothPointReduction J I φ ϱ)
    (h_red : H_red) :
    (mfderiv I J ϱ (φ h_red)).comp (mfderiv J I φ h_red) =
      ContinuousLinearMap.id ℝ (TangentSpace J h_red) := by
  obtain ⟨hϱ_smooth, hϱ_inv⟩ := (isSmoothPointReduction_iff J I φ ϱ).mp hϱ
  have hcomp := mfderiv_comp h_red (hϱ_smooth.mdifferentiable (by simp) (φ h_red))
    (hφ.contMDiff.mdifferentiable (by simp) h_red)
  rw [← hcomp, show ϱ ∘ φ = id from funext hϱ_inv, mfderiv_id]
/-- Manifold Galerkin Projection: `mpgReductionMap I J ϱ = tangentMap I J ϱ` is a reduction map. -/
theorem isReductionMap_mpgReductionMap [IsManifold J ∞ H_red] [IsManifold I ∞ H_full]
    {φ : H_red → H_full} {ϱ : H_full → H_red} (hφ : Manifold.IsSmoothEmbedding J I ∞ φ)
    (hϱ : IsSmoothPointReduction J I φ ϱ) : IsReductionMap J I φ (mpgReductionMap I J ϱ) := by
  obtain ⟨hϱ_smooth, hϱ_inv⟩ := (isSmoothPointReduction_iff J I φ ϱ).mp hϱ
  rw [isReductionMap_iff]
  refine ⟨by rw [mpgReductionMap_def]; exact hϱ_smooth.contMDiff_tangentMap le_rfl,
    fun h v ↦ by rw [pointReductionOf_mpgReductionMap, mpgReductionMap_apply]; rfl, ?_⟩
  rintro ⟨h_red, v_red⟩; rw [mpgReductionMap_apply]
  have hlin : (mfderiv I J ϱ (φ h_red) (mfderiv J I φ h_red v_red) : E_red) = v_red :=
    DFunLike.congr_fun (mfderiv_pointReduction_comp_mfderiv J I hφ hϱ h_red) v_red
  exact congrArg₂ (TotalSpace.mk' E_red) (hϱ_inv h_red) hlin
end GeneralMPG
end ReductionAndMPG

/-! ### 3. Linear POD, Literal Typo Counterexample, and Petrov--Galerkin Recovery -/

section LinearPODAndMPG
private lemma toEuclideanLin_comp_apply {d₁ d₂ d₃ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℝ)
    (B : Matrix (Fin d₂) (Fin d₃) ℝ) (x : EuclideanSpace ℝ (Fin d₃)) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) = Matrix.toEuclideanLin (A * B) x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.comp_apply, ← Matrix.toLin_mul]
private lemma forall_toEuclideanLin_eq_self_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin d), Matrix.toEuclideanLin M x = x) ↔ M = 1 := by
  constructor
  · intro h; apply Matrix.toEuclideanLin.injective; ext x
    rw [h x, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]
  · rintro rfl x
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]
/-- Linear POD point projection equivalence: `podPointReduction W ∘ podEmbedding V = id` iff
`Wᵀ * V = 1`. -/
theorem pod_point_projection_iff_biorthogonal {n r : ℕ}
    (V W : Matrix (Fin (2 * n)) (Fin (2 * r)) ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin (2 * r)), podPointReduction W (podEmbedding V x) = x) ↔
      Wᵀ * V = 1 := by
  simp_rw [podPointReduction_apply, podEmbedding_apply, toEuclideanLin_comp_apply]
  exact forall_toEuclideanLin_eq_self_iff (Wᵀ * V)
private lemma mfderiv_podEmbedding_apply {d_full d_red : ℕ}
    (V : Matrix (Fin d_full) (Fin d_red) ℝ) (x v : EuclideanSpace ℝ (Fin d_red)) :
    (mfderiv (𝓡 d_red) (𝓡 d_full) (podEmbedding V) x v : EuclideanSpace ℝ (Fin d_full)) =
      podEmbedding V v := DFunLike.congr_fun (podEmbedding V).hasMFDerivAt.mfderiv v
/-- Linear POD tangent projection equivalence for `podTangentReduction W` (`(h, v) ↦ Wᵀ v`). -/
theorem pod_tangent_projection_iff_biorthogonal {n r : ℕ}
    (V W : Matrix (Fin (2 * n)) (Fin (2 * r)) ℝ) :
    (∀ (h_hat v_hat : EuclideanSpace ℝ (Fin (2 * r))),
      podTangentReduction W (podEmbedding V h_hat)
        (mfderiv (𝓡 (2 * r)) (𝓡 (2 * n)) (podEmbedding V) h_hat v_hat) = v_hat) ↔ Wᵀ * V = 1 := by
  have hstep : ∀ h_hat v_hat : EuclideanSpace ℝ (Fin (2 * r)),
      podTangentReduction W (podEmbedding V h_hat)
        (mfderiv (𝓡 (2 * r)) (𝓡 (2 * n)) (podEmbedding V) h_hat v_hat) =
        Matrix.toEuclideanLin (Wᵀ * V) v_hat := fun h_hat v_hat ↦
    (podTangentReduction_apply W (podEmbedding V h_hat) _).trans
      (by rw [mfderiv_podEmbedding_apply, podEmbedding_apply, toEuclideanLin_comp_apply])
  refine ⟨fun h ↦ (forall_toEuclideanLin_eq_self_iff (Wᵀ * V)).mp
      fun v_hat ↦ (hstep 0 v_hat).symm.trans (h 0 v_hat),
    fun h h_hat v_hat ↦ (hstep h_hat v_hat).trans
      ((forall_toEuclideanLin_eq_self_iff (Wᵀ * V)).mpr h v_hat)⟩
/-- Counterexample to the literal basepoint-only formula `R|_h(v) := Wᵀ h` on `ℝ²` (`Wᵀ V = 1`). -/
theorem pod_literalTypo_not_tangent_projection :
    let V : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := 1
    let W : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := 1
    let v_hat : EuclideanSpace ℝ (Fin (2 * 1)) := EuclideanSpace.single 0 1
    Wᵀ * V = 1 ∧
      podLiteralTypoTangentReduction W (podEmbedding V 0)
        (mfderiv (𝓡 (2 * 1)) (𝓡 (2 * 1)) (podEmbedding V) 0 v_hat) ≠ v_hat ∧
      ¬ ∀ (h v : EuclideanSpace ℝ (Fin (2 * 1))),
        podLiteralTypoTangentReduction W (podEmbedding V h)
          (mfderiv (𝓡 (2 * 1)) (𝓡 (2 * 1)) (podEmbedding V) h v) = v := by
  dsimp only
  let I₂ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := 1
  let e₀ : EuclideanSpace ℝ (Fin (2 * 1)) := EuclideanSpace.single 0 1
  have hneq : podLiteralTypoTangentReduction I₂ (podEmbedding I₂ 0)
      (mfderiv (𝓡 (2 * 1)) (𝓡 (2 * 1)) (podEmbedding I₂) 0 e₀) ≠ e₀ := by
    have hval : podLiteralTypoTangentReduction I₂ (podEmbedding I₂ 0)
        (mfderiv (𝓡 (2 * 1)) (𝓡 (2 * 1)) (podEmbedding I₂) 0 e₀) = 0 :=
      (podLiteralTypoTangentReduction_apply _ _ _).trans (by simp)
    intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (h.symm.trans hval)
    simp [e₀] at h0
  exact ⟨by simp, hneq, fun hall ↦ hneq (hall 0 e₀)⟩
/-- When `Wᵀ * V = 1`, the linear POD map `podEmbedding V` is a smooth manifold embedding. -/
theorem podEmbedding_isSmoothEmbedding_of_biorthogonal {d_full d_red : ℕ}
    {V W : Matrix (Fin d_full) (Fin d_red) ℝ} (hVW : Wᵀ * V = 1) :
    Manifold.IsSmoothEmbedding (𝓡 d_red) (𝓡 d_full) ∞ (podEmbedding V) := by
  have hleft : Function.LeftInverse (podPointReduction W) (podEmbedding V) := fun x ↦ by
    rw [podPointReduction_apply, podEmbedding_apply, toEuclideanLin_comp_apply]
    exact (forall_toEuclideanLin_eq_self_iff (Wᵀ * V)).mpr hVW x
  have hclm_left : (podEmbedding V).HasLeftInverse := ⟨podPointReduction W, hleft⟩
  exact ⟨hclm_left.isImmersion,
    hleft.isEmbedding (podPointReduction W).continuous (podEmbedding V).continuous⟩
/-- Linear MPG reduction equivalence: `mpgReductionMap` is a reduction map iff `Wᵀ * V = 1`. -/
theorem isReductionMap_mpgReductionMap_pod_iff_biorthogonal {n r : ℕ}
    (V W : Matrix (Fin (2 * n)) (Fin (2 * r)) ℝ) :
    IsReductionMap (𝓡 (2 * r)) (𝓡 (2 * n)) (podEmbedding V)
      (mpgReductionMap (𝓡 (2 * n)) (𝓡 (2 * r)) (podPointReduction W)) ↔ Wᵀ * V = 1 := by
  refine ⟨fun hR ↦ (pod_point_projection_iff_biorthogonal V W).mp fun x ↦ by
      simpa [pointReductionOf_mpgReductionMap] using hR.point_projection x, fun hVW ↦
    isReductionMap_mpgReductionMap (𝓡 (2 * r)) (𝓡 (2 * n))
      (podEmbedding_isSmoothEmbedding_of_biorthogonal hVW)
      ((isSmoothPointReduction_iff _ _ _ _).mpr ⟨(podPointReduction W).contMDiff,
        (pod_point_projection_iff_biorthogonal V W).mpr hVW⟩)⟩
/-- Linear Petrov--Galerkin recovery: MPG-ROM vector field equals `ĥ ↦ Wᵀ X(V ĥ)`. -/
theorem mpg_romVectorField_linear_eq_petrovGalerkin {n r : ℕ}
    (V W : Matrix (Fin (2 * n)) (Fin (2 * r)) ℝ)
    (X : EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℝ (Fin (2 * n)))
    (h_red : EuclideanSpace ℝ (Fin (2 * r))) :
    romVectorField (I := 𝓡 (2 * n)) (J := 𝓡 (2 * r)) (podEmbedding V)
      (mpgReductionMap (𝓡 (2 * n)) (𝓡 (2 * r)) (podPointReduction W)) X h_red =
      podPointReduction W (X (podEmbedding V h_red)) := by
  have h1 := romVectorField_apply (I := 𝓡 (2 * n)) (J := 𝓡 (2 * r)) (podEmbedding V)
    (mpgReductionMap (𝓡 (2 * n)) (𝓡 (2 * r)) (podPointReduction W)) X h_red
  have h2 : (mpgReductionMap (𝓡 (2 * n)) (𝓡 (2 * r)) (podPointReduction W)
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * n))) (podEmbedding V h_red)
        (X (podEmbedding V h_red)))).snd =
      mfderiv (𝓡 (2 * n)) (𝓡 (2 * r)) (podPointReduction W) (podEmbedding V h_red)
        (X (podEmbedding V h_red)) := by rw [mpgReductionMap_apply]; rfl
  exact (h1.trans h2).trans
    (DFunLike.congr_fun (podPointReduction W).hasMFDerivAt.mfderiv (X (podEmbedding V h_red)))
/-- Differential of the linear POD point reduction: `d(Wᵀ)|_h = Wᵀ`. -/
theorem mfderiv_podPointReduction {d_full d_red : ℕ}
    (W : Matrix (Fin d_full) (Fin d_red) ℝ) (h : EuclideanSpace ℝ (Fin d_full)) :
    mfderiv (𝓡 d_full) (𝓡 d_red) (podPointReduction W) h = podPointReduction W :=
  (podPointReduction W).hasMFDerivAt.mfderiv
/-- Linear POD MPG tangent reduction: `R_MPG|_{φ(ĥ)}(v) = Wᵀ v` and `Dϱ|_{φ(ĥ)} = Wᵀ`. -/
theorem tangentReductionAt_mpgReductionMap_pod {n r : ℕ}
    (V W : Matrix (Fin (2 * n)) (Fin (2 * r)) ℝ)
    (h_red : EuclideanSpace ℝ (Fin (2 * r)))
    (v : EuclideanSpace ℝ (Fin (2 * n))) :
    tangentReductionAt (I := 𝓡 (2 * n)) (J := 𝓡 (2 * r))
        (mpgReductionMap (𝓡 (2 * n)) (𝓡 (2 * r)) (podPointReduction W))
        (podEmbedding V h_red) v = podPointReduction W v ∧
      mfderiv (𝓡 (2 * n)) (𝓡 (2 * r)) (podPointReduction W) (podEmbedding V h_red) =
        podPointReduction W :=
  ⟨(tangentReductionAt_mpgReductionMap (𝓡 (2 * r)) (𝓡 (2 * n))
      (podPointReduction W) (podEmbedding V h_red) v).trans
    (DFunLike.congr_fun (mfderiv_podPointReduction W (podEmbedding V h_red)) v),
    mfderiv_podPointReduction W (podEmbedding V h_red)⟩
end LinearPODAndMPG

/-! ### 4. Generalized Manifold Galerkin (GMG), Riemannian Pullbacks, and Curved Witness -/

section GeneralizedManifoldGalerkin
variable {E_red : Type*} [NormedAddCommGroup E_red] [NormedSpace ℝ E_red]
  {H_red : Type*} [TopologicalSpace H_red] (J : ModelWithCorners ℝ E_red H_red)
  {M_red : Type*} [TopologicalSpace M_red] [ChartedSpace H_red M_red]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Musical pullback identity `dφ*|_{m̌} ∘ ♭_τ ∘ dφ|_{m̌} = ♭_{φ* τ}` for `(0, 2)`-tensors. -/
theorem cotangentPullback_comp_musicalFlat02_comp_mfderiv (φ : M_red → M)
    (τ : (m : M) → TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ) (m_red : M_red) :
    (cotangentPullbackAt J I φ m_red).comp
      ((musicalFlat02 τ (φ m_red)).comp (mfderiv J I φ m_red)) =
      musicalFlat02 (pullbackTensor02 J I φ τ) m_red := by ext u w; simp
/-- Fiberwise GMG projection identity `R_GMG|_{φ(m̌)} ∘ dφ|_{m̌} = id` when `φ* τ` is invertible. -/
theorem gmgFiberMapAt_comp_mfderiv {φ : M_red → M}
    {τ : (m : M) → TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ}
    (hτ_red : IsNondegenerateTensor02 (pullbackTensor02 J I φ τ)) (m_red : M_red) :
    (gmgFiberMapAt J I φ τ m_red).comp (mfderiv J I φ m_red) =
      ContinuousLinearMap.id ℝ (TangentSpace J m_red) := by
  rw [gmgFiberMapAt_eq_comp, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    cotangentPullback_comp_musicalFlat02_comp_mfderiv, musicalSharp02_apply, musicalFlat02_apply]
  exact ((isNondegenerateTensor02_iff _).mp hτ_red m_red).inverse_comp_self
/-- Pointwise evaluation of the GMG fiber map on tangent vectors pushed forward by `mfderiv`. -/
theorem gmgFiberMapAt_mfderiv {φ : M_red → M}
    {τ : (m : M) → TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ}
    (hτ_red : IsNondegenerateTensor02 (pullbackTensor02 J I φ τ)) (m_red : M_red)
    (v_red : TangentSpace J m_red) :
    gmgFiberMapAt J I φ τ m_red (mfderiv J I φ m_red v_red) = v_red :=
  DFunLike.congr_fun (gmgFiberMapAt_comp_mfderiv J I hτ_red m_red) v_red
/-- Every pushed-forward tangent vector `tangentMap J I φ z_red` lies in the image subbundle. -/
theorem tangentMap_mem_ambientImageTangentSubbundle (φ : M_red → M)
    (z_red : TangentBundle J M_red) :
    tangentMap J I φ z_red ∈ ambientImageTangentSubbundle I φ :=
  (mem_ambientImageTangentSubbundle_iff).mpr ⟨z_red.proj, rfl⟩
/-- Generalized Manifold Galerkin bundle projection theorem on `ambientImageTangentSubbundle`. -/
theorem gmgMapOnImage_tangentMap {φ : M_red → M}
    {τ : (m : M) → TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ}
    (hφ : Manifold.IsSmoothEmbedding J I ∞ φ)
    (hτ_red : IsNondegenerateTensor02 (pullbackTensor02 J I φ τ)) (z_red : TangentBundle J M_red)
    (hz : tangentMap J I φ z_red ∈ ambientImageTangentSubbundle I φ :=
      tangentMap_mem_ambientImageTangentSubbundle J I φ z_red) :
    gmgMapOnImage J I hφ.isEmbedding.injective τ ⟨tangentMap J I φ z_red, hz⟩ = z_red := by
  rcases z_red with ⟨m_red, v_red⟩; rw [gmgMapOnImage_apply]
  have hm : imagePointReduction hφ.isEmbedding.injective
      ⟨φ m_red, mem_ambientImageTangentSubbundle_iff.mp hz⟩ = m_red :=
    imagePointReduction_apply_image hφ.isEmbedding.injective m_red _
  have hfun : ∀ m' : M_red, m' = m_red →
      TotalSpace.mk' E_red m' (gmgFiberMapAt J I φ τ m' (mfderiv J I φ m_red v_red)) =
        TotalSpace.mk' E_red m_red v_red := by
    intro m' hm'; subst hm'
    exact congrArg (TotalSpace.mk' E_red m') (gmgFiberMapAt_mfderiv J I hτ_red m' v_red)
  exact hfun _ hm

section SmoothTensor02Pullback
/-- Every smooth Riemannian metric `g` defines a smooth `(0, 2)`-tensor field `g.inner`. -/
theorem isSmoothTensor02_riemannianMetric [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    IsSmoothTensor02 I g.inner := by
  rw [isSmoothTensor02_iff]; exact g.contMDiff
/-- Every smooth two-form `σ` defines a smooth `(0, 2)`-tensor field `σ.flat`. -/
theorem isSmoothTensor02_smoothTwoForm [IsManifold I ∞ M] (σ : TauCeti.SmoothTwoForm I M) :
    IsSmoothTensor02 I σ.flat := by
  rw [isSmoothTensor02_iff]; exact σ.contMDiff_flat
/-- Pullback of a smooth `(0, 2)`-tensor field `τ` along a smooth map `φ` is smooth. -/
theorem isSmoothTensor02_pullbackTensor02 [IsManifold J ∞ M_red] [IsManifold I ∞ M]
    {φ : M_red → M} (hφ : ContMDiff J I ∞ φ)
    {τ : (m : M) → TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ}
    (hτ : IsSmoothTensor02 I τ) :
    IsSmoothTensor02 J (pullbackTensor02 J I φ τ) := by
  rw [isSmoothTensor02_iff] at hτ ⊢
  rw [pullbackTensor02_def, cotangentPullbackAt_def]
  intro m_red
  exact Bundle.contMDiffAt_bilinearForm_pullback (hτ (φ m_red)) (by simpa using hφ m_red)
/-- Pullback of the flat tensor `σ.flat` of a smooth two-form along a smooth map `φ` is a
smooth `(0, 2)`-tensor field. -/
theorem isSmoothTensor02_pullbackTensor02_smoothTwoForm [IsManifold J ∞ M_red] [IsManifold I ∞ M]
    {φ : M_red → M} (hφ : ContMDiff J I ∞ φ) (σ : TauCeti.SmoothTwoForm I M) :
    IsSmoothTensor02 J (pullbackTensor02 J I φ σ.flat) :=
  isSmoothTensor02_pullbackTensor02 J I hφ (isSmoothTensor02_smoothTwoForm I σ)
/-- Pullback of a smooth Riemannian metric `g.inner` along a smooth map `φ` is a smooth
`(0, 2)`-tensor field. -/
theorem isSmoothTensor02_pullbackTensor02_riemannianMetric [IsManifold J ∞ M_red]
    [IsManifold I ∞ M] {φ : M_red → M} (hφ : ContMDiff J I ∞ φ)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    IsSmoothTensor02 J (pullbackTensor02 J I φ g.inner) := by
  rw [isSmoothTensor02_iff, pullbackTensor02_def, cotangentPullbackAt_def]
  intro m_red
  exact g.contMDiffAt_pullback (by simpa using hφ m_red)
end SmoothTensor02Pullback

section RiemannianGMG
variable [IsManifold I ∞ M] (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
/-- Symmetry of the pullback of a smooth Riemannian metric along any map `φ`. -/
theorem pullbackTensor02_riemannianMetric_symm (φ : M_red → M) (m_red : M_red)
    (u w : TangentSpace J m_red) :
    pullbackTensor02 J I φ g.inner m_red u w = pullbackTensor02 J I φ g.inner m_red w u := by
  rw [pullbackTensor02_apply, pullbackTensor02_apply, g.symm]
/-- Strict positive-definiteness of the pullback of a Riemannian metric along a smooth immersion. -/
theorem pullbackTensor02_riemannianMetric_pos {φ : M_red → M}
    (hφ : Manifold.IsImmersion J I ∞ φ) (m_red : M_red) {v : TangentSpace J m_red} (hv : v ≠ 0) :
    0 < pullbackTensor02 J I φ g.inner m_red v v := by
  rw [pullbackTensor02_apply]
  have hinj := hφ.mfderiv_injective (by simp) m_red
  exact g.pos (φ m_red) (mfderiv J I φ m_red v) fun h0 ↦ hv (hinj (by rw [h0, map_zero]))
/-- Automatic nondegeneracy of the pullback of a Riemannian metric along a smooth immersion. -/
theorem isNondegenerateTensor02_pullback_riemannianMetric [FiniteDimensional ℝ E_red]
    {φ : M_red → M} (hφ : Manifold.IsImmersion J I ∞ φ) :
    IsNondegenerateTensor02 (pullbackTensor02 J I φ g.inner) :=
  (isNondegenerateTensor02_iff _).mpr fun m_red ↦
    ContinuousLinearMap.isInvertible_of_pos (E := E_red)
      (fun _ hv ↦ pullbackTensor02_riemannianMetric_pos J I g hφ m_red hv)
/-- Riemannian GMG bundle projection theorem for any finite-dimensional smooth embedding `φ`. -/
theorem gmgMapOnImage_riemannianMetric_tangentMap [FiniteDimensional ℝ E_red]
    {φ : M_red → M} (hφ : Manifold.IsSmoothEmbedding J I ∞ φ)
    (z_red : TangentBundle J M_red)
    (hz : tangentMap J I φ z_red ∈ ambientImageTangentSubbundle I φ :=
      tangentMap_mem_ambientImageTangentSubbundle J I φ z_red) :
    gmgMapOnImage J I hφ.isEmbedding.injective g.inner ⟨tangentMap J I φ z_red, hz⟩ = z_red :=
  gmgMapOnImage_tangentMap J I hφ
    (isNondegenerateTensor02_pullback_riemannianMetric J I g hφ.isImmersion) z_red hz
/-- Orthogonal Galerkin characterization of Riemannian GMG on `dφ(T_{m̌} M_red)`. -/
theorem gmgFiberMapAt_riemannianMetric_orthogonal [FiniteDimensional ℝ E_red] {φ : M_red → M}
    (hφ : Manifold.IsImmersion J I ∞ φ) (m_red : M_red) (v : TangentSpace I (φ m_red))
    (w_red : TangentSpace J m_red) :
    g.inner (φ m_red) (mfderiv J I φ m_red (gmgFiberMapAt J I φ g.inner m_red v))
      (mfderiv J I φ m_red w_red) = g.inner (φ m_red) v (mfderiv J I φ m_red w_red) := by
  have hinv := (isNondegenerateTensor02_iff _).mp
    (isNondegenerateTensor02_pullback_riemannianMetric J I g hφ) m_red
  rw [← pullbackTensor02_apply J I φ g.inner m_red, gmgFiberMapAt_apply, hinv.self_apply_inverse]
  rfl
end RiemannianGMG
end GeneralizedManifoldGalerkin

/-! ### 5. Curved Dimension-Reducing Witness ($N_{\mathrm{red}} = 1 < 2 = N$) -/

section Witness
/-- Nonlinear parabolic embedding `s ↦ (s₀, s₀²)` from `ℝ¹` into `ℝ²`. -/
noncomputable def parabolaEmbedding (s : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s 0, (s 0) ^ 2]
theorem parabolaEmbedding_def :
    parabolaEmbedding = fun s : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![s 0, (s 0) ^ 2] := by
  rfl
@[simp] theorem parabolaEmbedding_apply (s : EuclideanSpace ℝ (Fin 1)) :
    parabolaEmbedding s = WithLp.toLp 2 ![s 0, (s 0) ^ 2] := by rfl
/-- Coordinate projection `(x₀, x₁) ↦ (x₀)` serving as a smooth point reduction. -/
noncomputable def parabolaPointReduction (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x 0]
theorem parabolaPointReduction_def :
    parabolaPointReduction = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0] := by rfl
@[simp] theorem parabolaPointReduction_apply (x : EuclideanSpace ℝ (Fin 2)) :
    parabolaPointReduction x = WithLp.toLp 2 ![x 0] := by rfl
private noncomputable def parabolaLinIn :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) else 0)
private noncomputable def parabolaLinOut :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
private noncomputable def parabolaShearDiffeomorph :
    Diffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ where
  toFun x := WithLp.toLp 2 ![x 0, x 1 + (x 0) ^ 2]
  invFun y := WithLp.toLp 2 ![y 0, y 1 - (y 0) ^ 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    let c := fun i : Fin 2 ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff (n := ∞)
    rw [contMDiff_iff_contDiff]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i; · simpa using c 0
    · simpa using (c 1).add ((c 0).pow 2)
  contMDiff_invFun := by
    let c := fun i : Fin 2 ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff (n := ∞)
    rw [contMDiff_iff_contDiff]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i; · simpa using c 0
    · simpa using (c 1).sub ((c 0).pow 2)
/-- `parabolaPointReduction` is a smooth point reduction for `parabolaEmbedding`. -/
theorem parabolaPointReduction_isSmoothPointReduction :
    IsSmoothPointReduction (𝓡 1) (𝓡 2) parabolaEmbedding parabolaPointReduction := by
  rw [isSmoothPointReduction_iff]
  have hlin : parabolaPointReduction = parabolaLinOut := by ext x i; fin_cases i; rfl
  refine ⟨hlin ▸ parabolaLinOut.contMDiff, fun s ↦ ?_⟩; ext i; fin_cases i; simp
/-- The curved parabola `parabolaEmbedding : ℝ¹ → ℝ²` is a smooth manifold embedding. -/
theorem parabolaEmbedding_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ parabolaEmbedding := by
  have hleft : parabolaLinIn.HasLeftInverse := ⟨parabolaLinOut, fun s ↦ by
    ext i; fin_cases i; rfl⟩
  have heq : parabolaEmbedding = parabolaShearDiffeomorph ∘ parabolaLinIn := by
    ext s i
    have hsh : ∀ x : EuclideanSpace ℝ (Fin 2),
        parabolaShearDiffeomorph x = WithLp.toLp 2 ![x 0, x 1 + (x 0) ^ 2] := fun _ ↦ rfl
    fin_cases i <;> simp [hsh, parabolaLinIn]
  have himm : Manifold.IsImmersion (𝓡 1) (𝓡 2) ∞ parabolaEmbedding :=
    heq ▸ (TauCeti.isImmersion_diffeomorph_comp_iff parabolaShearDiffeomorph).mpr hleft.isImmersion
  obtain ⟨hϱ_smooth, hϱ_inv⟩ :=
    (isSmoothPointReduction_iff (𝓡 1) (𝓡 2) parabolaEmbedding parabolaPointReduction).mp
      parabolaPointReduction_isSmoothPointReduction
  exact ⟨himm, Function.LeftInverse.isEmbedding hϱ_inv hϱ_smooth.continuous
    (heq ▸ parabolaShearDiffeomorph.continuous.comp parabolaLinIn.continuous)⟩
private lemma mfderiv_parabolaEmbedding_one :
    (mfderiv (𝓡 1) (𝓡 2) parabolaEmbedding (WithLp.toLp 2 ![1]) (WithLp.toLp 2 ![1]) :
      EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![1, 2] := by
  let s₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let e₂ : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let L := e₂.comp (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then p₀ else p₀ + p₀)
  have hraw : HasFDerivAt
      (fun s : EuclideanSpace ℝ (Fin 1) ↦
        fun i : Fin 2 ↦ if i = 0 then p₀ s else ((p₀ : _ → ℝ) * (p₀ : _ → ℝ)) s)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then p₀ else p₀ + p₀) s₁ := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact p₀.hasFDerivAt
    · have hm := (p₀.hasFDerivAt (x := s₁)).mul (p₀.hasFDerivAt (x := s₁))
      have hs1 : p₀ s₁ = 1 := rfl
      rw [hs1, one_smul] at hm; exact hm
  have hfun : parabolaEmbedding = fun s ↦ e₂ (fun i : Fin 2 ↦
      if i = 0 then p₀ s else ((p₀ : _ → ℝ) * (p₀ : _ → ℝ)) s) := by
    ext s i; fin_cases i <;> simp [e₂, p₀, sq]
  have hmf : mfderiv (𝓡 1) (𝓡 2) parabolaEmbedding s₁ = L :=
    (hasMFDerivAt_iff_hasFDerivAt.mpr (hfun ▸ e₂.hasFDerivAt.comp s₁ hraw)).mfderiv
  refine (DFunLike.congr_fun hmf s₁).trans (PiLp.ext fun i ↦ ?_); fin_cases i
  · change (p₀ s₁ : ℝ) = 1; norm_num [p₀, s₁]
  · change (p₀ s₁ + p₀ s₁ : ℝ) = 2; norm_num [p₀, s₁]
/-- Intended-domain witness with strict dimension reduction (`1 < 2`): on the curved parabola in
`(ℝ², g_Euclid)`, both MPG and Riemannian GMG satisfy the reduction projection theorem, and at
`s = (1)` along `v = (0, 5)` Riemannian GMG disagrees with flat MPG. -/
theorem parabola_mpg_and_riemannian_gmg_witness :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
      (V := fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x)
    let s₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let v₅ : TangentSpace (𝓡 2) (parabolaEmbedding s₁) := WithLp.toLp 2 ![0, 5]
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsReductionMap (𝓡 1) (𝓡 2) parabolaEmbedding
        (mpgReductionMap (𝓡 2) (𝓡 1) parabolaPointReduction) ∧
      IsNondegenerateTensor02 (pullbackTensor02 (𝓡 1) (𝓡 2) parabolaEmbedding g.inner) ∧
      (∀ z_red : TangentBundle (𝓡 1) (EuclideanSpace ℝ (Fin 1)),
        gmgMapOnImage (𝓡 1) (𝓡 2) parabolaEmbedding_isSmoothEmbedding.isEmbedding.injective
          g.inner ⟨tangentMap (𝓡 1) (𝓡 2) parabolaEmbedding z_red,
            tangentMap_mem_ambientImageTangentSubbundle (𝓡 1) (𝓡 2) parabolaEmbedding z_red⟩ =
          z_red) ∧
      gmgFiberMapAt (𝓡 1) (𝓡 2) parabolaEmbedding g.inner s₁ v₅ ≠
        tangentReductionAt (I := 𝓡 2) (J := 𝓡 1)
          (mpgReductionMap (𝓡 2) (𝓡 1) parabolaPointReduction) (parabolaEmbedding s₁) v₅ := by
  intro g s₁ v₅
  refine ⟨by simp, isReductionMap_mpgReductionMap (𝓡 1) (𝓡 2) parabolaEmbedding_isSmoothEmbedding
      parabolaPointReduction_isSmoothPointReduction,
    isNondegenerateTensor02_pullback_riemannianMetric (𝓡 1) (𝓡 2) g
      parabolaEmbedding_isSmoothEmbedding.isImmersion,
    fun z_red ↦ gmgMapOnImage_riemannianMetric_tangentMap (𝓡 1) (𝓡 2) g
      parabolaEmbedding_isSmoothEmbedding z_red _, fun heq ↦ ?_⟩
  have horth := gmgFiberMapAt_riemannianMetric_orthogonal (𝓡 1) (𝓡 2) g
    parabolaEmbedding_isSmoothEmbedding.isImmersion s₁ v₅ s₁
  have hϱ_lin : parabolaPointReduction = parabolaLinOut := by ext x i; fin_cases i; rfl
  have hmpg_zero : (tangentReductionAt (I := 𝓡 2) (J := 𝓡 1)
      (mpgReductionMap (𝓡 2) (𝓡 1) parabolaPointReduction) (parabolaEmbedding s₁) v₅ :
      EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [tangentReductionAt_mpgReductionMap]
    have hm : (mfderiv (𝓡 2) (𝓡 1) parabolaPointReduction (parabolaEmbedding s₁) v₅ :
        EuclideanSpace ℝ (Fin 1)) = parabolaLinOut v₅ := by
      rw [hϱ_lin]; exact DFunLike.congr_fun parabolaLinOut.hasMFDerivAt.mfderiv v₅
    refine hm.trans (PiLp.ext fun i ↦ ?_); fin_cases i; rfl
  have hgmg_zero : gmgFiberMapAt (𝓡 1) (𝓡 2) parabolaEmbedding g.inner s₁ v₅ =
      (0 : TangentSpace (𝓡 1) s₁) := heq.trans hmpg_zero
  rw [hgmg_zero, map_zero, map_zero, zero_apply] at horth
  let u₅ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 5]
  have hinner : g.inner (parabolaEmbedding s₁) v₅
      (mfderiv (𝓡 1) (𝓡 2) parabolaEmbedding s₁ s₁) = 10 := by
    have h1 := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
      (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
      (V := fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x)
      (parabolaEmbedding s₁) v₅ (mfderiv (𝓡 1) (𝓡 2) parabolaEmbedding s₁ s₁)
    have h2 := congrArg (inner ℝ u₅) mfderiv_parabolaEmbedding_one
    have h3 : inner ℝ u₅ (WithLp.toLp 2 ![1, 2]) = 10 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [u₅]
    exact h1.trans (h2.trans h3)
  linarith [horth, hinner]
end Witness

end Papers.arxiv_2507_15678
