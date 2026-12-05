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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Papers.arxiv_2507_15678.Defs
public import TauCeti.Geometry.Manifold.DerivationBundle

import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smooth Manifolds, Configuration Spaces, Tangent Bundles, and Riemannian Optimization

This module formalizes in Lean with standard Lean axioms the topological-manifold,
differential-geometric, tangent-bundle, and Riemannian-optimization foundations of Aboussalah and
Ed-dib, *GeoHNNs: Geometric Hamiltonian Neural Networks* (`arXiv:2507.15678v1`), covering Sections
2.1 and 2.3 of the main text and Appendix A (`Mathematical Formalism`). Rigid-body Lie group
configuration spaces $\mathrm{SO}(3)$ and $\mathrm{SE}(3)$ live in
`Papers.arxiv_2507_15678.LieConfigSpaces`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_15678`:
* `exists_open_homeomorph_euclidean`, `exists_disjoint_open_nhds_of_t2`,
  `sigmaCompactSpace_of_manifold`, `exists_smoothPartitionOfUnity_subordinate`,
  `exists_smoothPartitionOfUnity_subordinate_univ`: local Euclidean homeomorphisms, Hausdorff
  separation, $\sigma$-compactness, and subordinate smooth partitions of unity on topological
  and smooth manifolds.
* `subset_maximalSmoothAtlasOf`, `isSmoothAtlas_maximalSmoothAtlasOf`,
  `subset_maximalSmoothAtlasOf_of_isSmoothAtlas`, `existsUnique_maximalSmoothAtlas`,
  `isSmoothAtlas_atlas`, `maximalSmoothAtlasOf_atlas_eq`: existence and uniqueness of the maximal
  smooth atlas containing any smooth atlas, bridged to `IsManifold` and `maximalAtlas`.
* `unitCircle_isSmoothManifold`, `unitCircle_isSmoothAtlas`, `doublePendulumTorus_isSmoothManifold`,
  `finrank_tangentSpace_doublePendulumTorus`, `euclideanConfigSpace_isSmoothManifold`,
  `nTorus_isSmoothManifold`, `finrank_tangentSpace_nTorus`: concrete configuration manifold
  witnesses for $S^1$, $S^1 \times S^1$, $\mathbb{R}^n$, and $\mathbb{T}^n = (S^1)^n$.
* `contMDiffOn_chart_comp_of_contMDiff`, `pointDerivation_leibniz`, `finrank_tangentSpace_eq`,
  `finrank_tangentSpace_unitCircle`, `finrank_tangentSpace_euclideanConfigSpace`,
  `finrank_pointDerivation_eq`: chart-transition smoothness, Leibniz rule, and dimension $n$ of
  both `TangentSpace (𝓡 n) p` and `PointDerivation (𝓡 n) p`.
* `mvfderiv_curveVelocityVector`, `mvfderiv_curveVelocityVector_zero`,
  `tangentToPointDerivation_curveVelocityVector_zero_apply`, `exists_smoothCurve_velocityVector_eq`:
  velocity vectors as curve derivatives and curve characterization of tangent vectors.
* `tangentBundle_isSmoothManifold`, `finrank_tangentBundle_tangentSpace_eq_two_mul`,
  `isLocalFrameOn_chartCoordinateFrame`, `vectorField_eq_sum_chartCoordinateFrame`,
  `curveVelocityVector_eq_of_isManifoldIVPSolution`,
  `euclidean_integralCurve_eq_add_intervalIntegral`: smooth $2n$-dimensional structure of $TM$,
  local coordinate vector field expansion, and manifold initial value problems.
* `eq_riemannianGradient_iff`, `existsUnique_riemannianGradient_at`,
  `contMDiff_riemannianGradient`, `riemannianGradient_eq_euclidean_gradient`,
  `riemannianGradient_euclideanSpace_eq_gradient`, `isManifoldRetraction_add`,
  `hasDerivAt_comp_riemannianGradientStep_zero`, `deriv_comp_riemannianGradientStep_zero`,
  `deriv_comp_riemannianGradientStep_zero_nonpos`: uniqueness, smoothness, and Euclidean
  specialization of the Riemannian gradient, additive retractions on normed spaces, and
  first-order descent of retraction-based Riemannian gradient steps.

## Source correspondence

* `Project/Sections/mathematical_formalism.tex:8--20` (Definition A.1, Remark A.2):
  `exists_open_homeomorph_euclidean`, `exists_disjoint_open_nhds_of_t2`,
  `sigmaCompactSpace_of_manifold`, `exists_smoothPartitionOfUnity_subordinate`,
  `exists_smoothPartitionOfUnity_subordinate_univ`.
* `Project/Sections/mathematical_formalism.tex:25--45` (Definitions A.3--A.4, Theorem A.5):
  `subset_maximalSmoothAtlasOf`, `isSmoothAtlas_maximalSmoothAtlasOf`,
  `existsUnique_maximalSmoothAtlas`, `isSmoothAtlas_atlas`, `maximalSmoothAtlasOf_atlas_eq`.
* `Project/Sections/background.tex:6--14` and `mathematical_formalism.tex:48--57` (Example A.6):
  `unitCircle_isSmoothManifold`, `unitCircle_isSmoothAtlas`, `finrank_tangentSpace_unitCircle`,
  `doublePendulumTorus_isSmoothManifold`, `finrank_tangentSpace_doublePendulumTorus`,
  `euclideanConfigSpace_isSmoothManifold`, `finrank_tangentSpace_euclideanConfigSpace`,
  `nTorus_isSmoothManifold`, `finrank_tangentSpace_nTorus`.
* `Project/Sections/mathematical_formalism.tex:61--95` (Definitions A.7--A.9, Theorem A.10):
  `contMDiffOn_chart_comp_of_contMDiff`, `pointDerivation_leibniz`, `finrank_tangentSpace_eq`,
  `finrank_pointDerivation_eq`.
* `Project/Sections/mathematical_formalism.tex:99--106, 284--290` (Definitions A.11, A.29,
  Theorem A.12): `mvfderiv_curveVelocityVector`, `mvfderiv_curveVelocityVector_zero`,
  `tangentToPointDerivation_curveVelocityVector_zero_apply`, `exists_smoothCurve_velocityVector_eq`.
* `Project/Sections/background.tex:15--26` and `mathematical_formalism.tex:113--176`
  (Definitions A.14, A.17, A.19, A.20, Theorem A.15, Example A.18):
  `tangentBundle_isSmoothManifold`, `finrank_tangentBundle_tangentSpace_eq_two_mul`,
  `isLocalFrameOn_chartCoordinateFrame`, `vectorField_eq_sum_chartCoordinateFrame`,
  `curveVelocityVector_eq_of_isManifoldIVPSolution`,
  `euclidean_integralCurve_eq_add_intervalIntegral`.
* `Project/Sections/mathematical_formalism.tex:278--315` (Definitions A.28--A.31):
  `eq_riemannianGradient_iff`, `existsUnique_riemannianGradient_at`,
  `contMDiff_riemannianGradient`, `riemannianGradient_eq_euclidean_gradient`,
  `riemannianGradient_euclideanSpace_eq_gradient`, `isManifoldRetraction_add`,
  `hasDerivAt_comp_riemannianGradientStep_zero`, `deriv_comp_riemannianGradientStep_zero`,
  `deriv_comp_riemannianGradientStep_zero_nonpos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_15678

open Bundle Set
open scoped ContDiff Manifold InnerProductSpace Gradient

/-! ### 1. Topological Manifolds and Smooth Partitions of Unity -/

section TopologicalManifoldAndPartition
/-- Local Euclidean property of a charted manifold: every point $p \in M$ lies in an open
neighborhood $U \subseteq M$ homeomorphic to an open subset $V \subseteq \mathbb{R}^n$. -/
theorem exists_open_homeomorph_euclidean {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (p : M) :
    ∃ (U : Set M) (V : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ Nonempty (U ≃ₜ V) :=
  let e := chartAt (EuclideanSpace ℝ (Fin n)) p
  ⟨e.source, e.target, e.open_source, e.open_target, mem_chart_source _ p,
    ⟨e.toHomeomorphSourceTarget⟩⟩
/-- Hausdorff separation: distinct points on a Hausdorff manifold admit disjoint open
neighborhoods. -/
theorem exists_disjoint_open_nhds_of_t2 {M : Type*} [TopologicalSpace M] [T2Space M]
    {p q : M} (hpq : p ≠ q) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ Disjoint U V :=
  t2_separation hpq
/-- Every second-countable topological manifold modeled on $\mathbb{R}^n$ is $\sigma$-compact. -/
theorem sigmaCompactSpace_of_manifold {n : ℕ} {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    SigmaCompactSpace M := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  exact sigmaCompactSpace_of_locallyCompact_secondCountable
/-- Existence of smooth partitions of unity subordinate to any open cover of a closed subset $s$
of a Hausdorff, second-countable smooth manifold $M$. -/
theorem exists_smoothPartitionOfUnity_subordinate {n : ℕ} {M ι : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {s : Set M} (hs : IsClosed s) (U : ι → Set M)
    (ho : ∀ i, IsOpen (U i)) (hU : s ⊆ ⋃ i, U i) :
    ∃ f : SmoothPartitionOfUnity ι (𝓡 n) M s, f.IsSubordinate U := by
  have : SigmaCompactSpace M := sigmaCompactSpace_of_manifold (n := n)
  exact SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) hs U ho hU
/-- Global smooth partition of unity subordinate to any open cover of a Hausdorff, second-countable
smooth manifold $M$. -/
theorem exists_smoothPartitionOfUnity_subordinate_univ {n : ℕ} {M ι : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (U : ι → Set M) (ho : ∀ i, IsOpen (U i)) (hU : (⋃ i, U i) = Set.univ) :
    ∃ f : SmoothPartitionOfUnity ι (𝓡 n) M Set.univ, f.IsSubordinate U :=
  exists_smoothPartitionOfUnity_subordinate isClosed_univ U ho (hU ▸ Subset.rfl)
end TopologicalManifoldAndPartition

/-! ### 2. Smooth Atlases and Unique Maximal Smooth Atlas -/

section SmoothAtlas
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
/-- Every smooth atlas is contained in its associated maximal smooth chart collection. -/
theorem subset_maximalSmoothAtlasOf
    {𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))} (h𝒜 : IsSmoothAtlas 𝒜) :
    𝒜 ⊆ maximalSmoothAtlasOf 𝒜 := by
  rw [isSmoothAtlas_iff] at h𝒜
  exact fun f hf ↦ mem_maximalSmoothAtlasOf_iff.mpr fun e he ↦ ⟨h𝒜.2 e he f hf, h𝒜.2 f hf e he⟩
/-- The collection `maximalSmoothAtlasOf 𝒜` generated by a smooth atlas `𝒜` is a smooth atlas. -/
theorem isSmoothAtlas_maximalSmoothAtlasOf
    {𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))} (h𝒜 : IsSmoothAtlas 𝒜) :
    IsSmoothAtlas (maximalSmoothAtlasOf 𝒜) := by
  have hsub := subset_maximalSmoothAtlasOf h𝒜
  rw [isSmoothAtlas_iff] at h𝒜 ⊢
  refine ⟨eq_univ_of_subset (iUnion₂_mono' fun e he ↦ ⟨e, hsub he, Subset.rfl⟩) h𝒜.1, ?_⟩
  intro f hf g hg
  let G := contDiffGroupoid ∞ (𝓡 n)
  refine G.locality fun x hx ↦ ?_
  rcases mem_iUnion₂.mp (h𝒜.1.symm ▸ mem_univ (f.symm x)) with ⟨e, he, hxe⟩
  let s := f.target ∩ f.symm ⁻¹' e.source
  refine ⟨s, f.symm.continuousOn_toFun.isOpen_inter_preimage f.open_target e.open_source,
    ⟨hx.1, hxe⟩, ?_⟩
  have htrans : (f.symm ≫ₕ e) ≫ₕ (e.symm ≫ₕ g) ∈ G := G.trans
    ((mem_maximalSmoothAtlasOf_iff.mp hf e he).2) ((mem_maximalSmoothAtlasOf_iff.mp hg e he).1)
  have heq : (f.symm ≫ₕ e) ≫ₕ (e.symm ≫ₕ g) ≈ (f.symm ≫ₕ g).restr s := calc
    (f.symm ≫ₕ e) ≫ₕ (e.symm ≫ₕ g)
      = f.symm ≫ₕ (e ≫ₕ e.symm) ≫ₕ g := by simp only [OpenPartialHomeomorph.trans_assoc]
    _ ≈ f.symm ≫ₕ OpenPartialHomeomorph.ofSet e.source e.open_source ≫ₕ g :=
        OpenPartialHomeomorph.EqOnSource.trans' (Setoid.refl _)
          (OpenPartialHomeomorph.EqOnSource.trans' e.self_trans_symm (Setoid.refl _))
    _ = (f.symm ≫ₕ OpenPartialHomeomorph.ofSet e.source e.open_source) ≫ₕ g := by
        rw [OpenPartialHomeomorph.trans_assoc]
    _ ≈ f.symm.restr s ≫ₕ g := by rw [OpenPartialHomeomorph.trans_of_set']; exact Setoid.refl _
    _ = (f.symm ≫ₕ g).restr s := by rw [OpenPartialHomeomorph.restr_trans]
  exact G.mem_of_eqOnSource htrans (Setoid.symm heq)
/-- Any smooth atlas containing `𝒜` is contained in `maximalSmoothAtlasOf 𝒜`. -/
theorem subset_maximalSmoothAtlasOf_of_isSmoothAtlas
    {𝒜 ℬ : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))}
    (hℬ : IsSmoothAtlas ℬ) (hsub : 𝒜 ⊆ ℬ) : ℬ ⊆ maximalSmoothAtlasOf 𝒜 := by
  rw [isSmoothAtlas_iff] at hℬ
  exact fun f hf ↦ mem_maximalSmoothAtlasOf_iff.mpr fun e he ↦
    ⟨hℬ.2 e (hsub he) f hf, hℬ.2 f hf e (hsub he)⟩
/-- Every smooth atlas `𝒜` on `M` is contained in a unique maximal smooth atlas. -/
theorem existsUnique_maximalSmoothAtlas
    {𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))} (h𝒜 : IsSmoothAtlas 𝒜) :
    ∃! 𝒜_max : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      IsSmoothAtlas 𝒜_max ∧ 𝒜 ⊆ 𝒜_max ∧ ∀ ℬ, IsSmoothAtlas ℬ → 𝒜 ⊆ ℬ → ℬ ⊆ 𝒜_max := by
  refine ⟨maximalSmoothAtlasOf 𝒜, ⟨isSmoothAtlas_maximalSmoothAtlasOf h𝒜,
    subset_maximalSmoothAtlasOf h𝒜, fun ℬ hℬ hsub ↦
      subset_maximalSmoothAtlasOf_of_isSmoothAtlas hℬ hsub⟩, ?_⟩
  rintro 𝒜' ⟨h𝒜'_sm, h𝒜'_sub, h𝒜'_max⟩
  exact Subset.antisymm (subset_maximalSmoothAtlasOf_of_isSmoothAtlas h𝒜'_sm h𝒜'_sub)
    (h𝒜'_max _ (isSmoothAtlas_maximalSmoothAtlasOf h𝒜) (subset_maximalSmoothAtlasOf h𝒜))
/-- The charted-space atlas of an `n`-dimensional smooth manifold satisfies `IsSmoothAtlas`. -/
theorem isSmoothAtlas_atlas [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] : IsSmoothAtlas (atlas (EuclideanSpace ℝ (Fin n)) M) := by
  rw [isSmoothAtlas_iff]
  exact ⟨eq_univ_iff_forall.mpr fun x ↦ mem_iUnion₂.mpr
    ⟨chartAt _ x, chart_mem_atlas _ x, mem_chart_source _ x⟩,
    fun _ he _ he' ↦ HasGroupoid.compatible he he'⟩
/-- On a smooth manifold `M`, `maximalSmoothAtlasOf` of the charted-space atlas coincides with
`(contDiffGroupoid ∞ (𝓡 n)).maximalAtlas M`. -/
theorem maximalSmoothAtlasOf_atlas_eq [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    maximalSmoothAtlasOf (atlas (EuclideanSpace ℝ (Fin n)) M) =
      (contDiffGroupoid ∞ (𝓡 n)).maximalAtlas M := by
  ext f; simp only [mem_maximalSmoothAtlasOf_iff, mem_maximalAtlas_iff, and_comm]
end SmoothAtlas

/-! ### 3. Concrete Configuration Manifold Witnesses -/

section ConfigurationExamples
/-- The unit circle $S^1 \subset \mathbb{R}^2$ is a smooth $1$-dimensional manifold. -/
theorem unitCircle_isSmoothManifold :
    IsManifold (𝓡 1) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := inferInstance
/-- The charted-space atlas of the unit circle $S^1$ forms a smooth $1$-dimensional atlas. -/
theorem unitCircle_isSmoothAtlas :
    IsSmoothAtlas (atlas (EuclideanSpace ℝ (Fin 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := isSmoothAtlas_atlas
/-- The double-pendulum torus $S^1 \times S^1$ is a smooth manifold modeled on
$\mathbb{R}^1 \times \mathbb{R}^1$. -/
theorem doublePendulumTorus_isSmoothManifold :
    IsManifold ((𝓡 1).prod (𝓡 1)) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := inferInstance
/-- Every tangent space of the double-pendulum torus $S^1 \times S^1$ has real dimension $2$. -/
theorem finrank_tangentSpace_doublePendulumTorus
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Module.finrank ℝ (TangentSpace ((𝓡 1).prod (𝓡 1)) q) = 2 := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2
  simp [Module.finrank_prod]
/-- Flat Euclidean configuration space $\mathbb{R}^n$ is a smooth $n$-dimensional manifold. -/
theorem euclideanConfigSpace_isSmoothManifold (n : ℕ) :
    IsManifold (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) := inferInstance
/-- The $n$-torus $\mathbb{T}^n = (S^1)^n$ of an $n$-joint configuration space is a smooth
manifold modeled on $\prod_{i=1}^n \mathbb{R}^1$. -/
theorem nTorus_isSmoothManifold (n : ℕ) :
    IsManifold (ModelWithCorners.pi fun _ : Fin n ↦ 𝓡 1) ∞
      (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := inferInstance
/-- Every tangent space of the $n$-torus $\mathbb{T}^n = (S^1)^n$ has real dimension $n$. -/
theorem finrank_tangentSpace_nTorus (n : ℕ)
    (q : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Module.finrank ℝ (TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓡 1) q) = n := by
  change Module.finrank ℝ (Fin n → EuclideanSpace ℝ (Fin 1)) = n
  simp [Module.finrank_pi_fintype]
end ConfigurationExamples

/-! ### 4. Smooth Maps, Point Derivations, and Dimension of Tangent Space -/

section DerivationsAndDimension
/-- Coordinate-transition smoothness of a smooth map between smooth manifolds: for charts `e` on
`M` and `e'` on `N`, `e' ∘ f ∘ e⁻¹` is smooth on `e(e.source ∩ f⁻¹(e'.source))`. -/
theorem contMDiffOn_chart_comp_of_contMDiff {m n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M)
    {e' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ N) :
    ContDiffOn ℝ ∞ (e' ∘ f ∘ e.symm) (e.symm ⁻¹' (e.source ∩ f ⁻¹' e'.source) ∩ e.target) := by
  have he_symm : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he
  have he'_on : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e' e'.source := contMDiffOn_of_mem_maximalAtlas he'
  let U := e.symm ⁻¹' (e.source ∩ f ⁻¹' e'.source) ∩ e.target
  have hfg : ContMDiffOn (𝓡 m) (𝓡 n) ∞ (f ∘ e.symm) U :=
    hf.comp_contMDiffOn (he_symm.mono inter_subset_right)
  exact (he'_on.comp hfg (fun _ hx ↦ hx.1.2)).contDiffOn
/-- Point derivations satisfy the Leibniz rule $D(fg) = f(p) D(g) + g(p) D(f)$. -/
theorem pointDerivation_leibniz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (p : M) (D : PointDerivation I p) (f g : PointedContMDiffMap ℝ I M ∞ p) :
    D (f * g) = f p * D g + g p * D f := by
  rw [Derivation.leibniz, PointedContMDiffMap.smul_def, PointedContMDiffMap.smul_def]
/-- Every tangent space $T_p M$ of an $n$-dimensional smooth manifold has real dimension $n$. -/
theorem finrank_tangentSpace_eq {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (p : M) :
    Module.finrank ℝ (TangentSpace (𝓡 n) p) = n := finrank_euclideanSpace_fin
/-- Every tangent space of the unit circle $S^1$ has real dimension $1$. -/
theorem finrank_tangentSpace_unitCircle (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Module.finrank ℝ (TangentSpace (𝓡 1) θ) = 1 := finrank_tangentSpace_eq θ
/-- Every tangent space of Euclidean configuration space $\mathbb{R}^n$ has real dimension $n$. -/
theorem finrank_tangentSpace_euclideanConfigSpace (n : ℕ) (q : EuclideanSpace ℝ (Fin n)) :
    Module.finrank ℝ (TangentSpace (𝓡 n) q) = n := finrank_tangentSpace_eq q
/-- On an $n$-dimensional Hausdorff smooth manifold, `PointDerivation (𝓡 n) p` has dimension $n$. -/
theorem finrank_pointDerivation_eq {n : ℕ}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (p : M) : Module.finrank ℝ (PointDerivation (𝓡 n) p) = n := by
  have hp : (𝓡 n).IsInteriorPoint p := by
    rw [ModelWithCorners.isInteriorPoint_iff]
    simp [(chartAt (EuclideanSpace ℝ (Fin n)) p).open_target.interior_eq]
  rw [(pointDerivationEquivTangentSpace (I := 𝓡 n) p hp).finrank_eq, finrank_tangentSpace_eq]
end DerivationsAndDimension

/-! ### 5. Velocity Vectors and Curve Characterization -/

section VelocityAndCurves
/-- The differential $df_{γ(t)}(\dot{γ}(t))$ along a differentiable curve $γ : \mathbb{R} \to M$
equals the time derivative $\frac{d}{dt}(f \circ γ)(t)$. -/
theorem mvfderiv_curveVelocityVector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {γ : ℝ → M} {f : M → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t)) :
    mvfderiv I f (γ t) (curveVelocityVector I γ t) = deriv (f ∘ γ) t := by
  rw [curveVelocityVector_apply, ← TauCeti.Manifold.curveVelocity_apply]
  exact (TauCeti.Manifold.hasDerivAt_comp_curve hf
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)).deriv.symm
/-- At $t = 0$, the differential $df_{γ(0)}(\dot{γ}(0))$ equals $\frac{d}{dt}(f \circ γ)|_{t=0}$. -/
theorem mvfderiv_curveVelocityVector_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {γ : ℝ → M} {f : M → ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ 0) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    mvfderiv I f (γ 0) (curveVelocityVector I γ 0) = deriv (f ∘ γ) 0 :=
  mvfderiv_curveVelocityVector (hγ.mdifferentiableAt (by simp))
    (hf.contMDiffAt.mdifferentiableAt (by simp))
/-- Acting on $f \in C^\infty(M)$, the point derivation of $\dot{γ}(0)$ equals
$\frac{d}{dt}(f \circ γ)|_{t=0}$. -/
theorem tangentToPointDerivation_curveVelocityVector_zero_apply {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {γ : ℝ → M} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ 0) (f : C^∞⟮𝓡 n, M; ℝ⟯) :
    tangentToPointDerivation (γ 0) (curveVelocityVector (𝓡 n) γ 0) f = deriv (f ∘ γ) 0 := by
  rw [tangentToPointDerivation_apply]; exact mvfderiv_curveVelocityVector_zero hγ f.contMDiff
/-- Every tangent vector $v \in T_p M$ on an $n$-dimensional smooth manifold arises as the
velocity vector at $t = 0$ of a smooth curve $γ : (-\varepsilon, \varepsilon) \to M$ with
$γ(0) = p$. -/
theorem exists_smoothCurve_velocityVector_eq {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (p : M) (v : TangentSpace (𝓡 n) p) :
    ∃ ε > 0, ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Set.Ioo (-ε) ε) ∧
      ∃ hp : γ 0 = p, hp ▸ curveVelocityVector (𝓡 n) γ 0 = v := by
  let e := extChartAt (𝓡 n) p
  let vE : EuclideanSpace ℝ (Fin n) := v
  let l : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ e p + t • vE
  have hl : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hl0 : l 0 = e p := by simp [l]
  have hnhds : l ⁻¹' e.target ∈ nhds (0 : ℝ) :=
    hl.continuous.continuousAt.preimage_mem_nhds (hl0 ▸ extChartAt_target_mem_nhds p)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  have hIoo : Set.Ioo (-ε) ε ⊆ l ⁻¹' e.target := fun t ht ↦
    hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht)
  let γ : ℝ → M := e.symm ∘ l
  have hγ_on : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Set.Ioo (-ε) ε) :=
    (contMDiffOn_extChartAt_symm p).comp hl.contMDiff.contMDiffOn hIoo
  have hp : γ 0 = p := by simp [γ, l, e]
  have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ 0 :=
    hγ_on.contMDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)
  have heq : e ∘ γ =ᶠ[nhds (0 : ℝ)] l := by filter_upwards [hnhds] with t ht using e.right_inv ht
  have hderiv_l : HasDerivAt l vE 0 := by
    simpa only [l, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const vE).const_add (e p)
  have hchart := TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_at.mdifferentiableAt (by simp)))
  rw [hp] at hchart
  have hvel : (curveVelocityVector (𝓡 n) γ 0 : EuclideanSpace ℝ (Fin n)) = vE := by
    rw [curveVelocityVector_apply, ← TauCeti.Manifold.curveVelocity_apply]
    exact hchart.unique (hderiv_l.congr_of_eventuallyEq heq)
  have htr : ∀ (q : M) (hq : q = p) (w : TangentSpace (𝓡 n) q),
      (w : EuclideanSpace ℝ (Fin n)) = vE → hq ▸ w = v := by rintro _ rfl w hw; exact hw
  exact ⟨ε, hε, γ, hγ_on, hp, htr (γ 0) hp (curveVelocityVector (𝓡 n) γ 0) hvel⟩
end VelocityAndCurves

/-! ### 6. Tangent Bundle Structure, Coordinate Vector Fields, and Manifold IVPs -/

section TangentBundleAndIVP
section ChartedTangent
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
/-- The tangent bundle $TM$ of an $n$-dimensional smooth manifold $M$ is a smooth manifold. -/
theorem tangentBundle_isSmoothManifold : IsManifold (𝓡 n).tangent ∞ (TangentBundle (𝓡 n) M) :=
  inferInstance
/-- Every tangent space $T_z(TM)$ of the tangent bundle of an $n$-dimensional smooth manifold $M$
has real dimension $2n$. -/
theorem finrank_tangentBundle_tangentSpace_eq_two_mul (z : TangentBundle (𝓡 n) M) :
    Module.finrank ℝ (TangentSpace (𝓡 n).tangent z) = 2 * n := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = 2 * n
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, two_mul]
/-- Over a chart trivialization domain around $p_0 \in M$, the coordinate vector fields associated
with the standard Euclidean basis form a smooth local frame for $TM$. -/
theorem isLocalFrameOn_chartCoordinateFrame (p₀ : M) :
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p₀
    IsLocalFrameOn (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞
      (e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) e.baseSet :=
  (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
    p₀).isLocalFrameOn_localFrame_baseSet (𝓡 n) ∞ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
/-- Over a chart trivialization domain around $p_0 \in M$, any smooth vector field $X$ expands in
the local coordinate frame with smooth coordinate component functions. -/
theorem vectorField_eq_sum_chartCoordinateFrame (p₀ : M) (X : (x : M) → TangentSpace (𝓡 n) x)
    (hX : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x (X x))
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p₀).baseSet) :
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p₀
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (∀ x ∈ e.baseSet, X x = ∑ i : Fin n, e.localFrameCoeff (𝓡 n) b i x (X x) • e.localFrame b i x) ∧
      ∀ i : Fin n, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun x ↦ e.localFrameCoeff (𝓡 n) b i x (X x)) e.baseSet := by
  intro e b
  exact ⟨fun x hx ↦ e.eq_sum_localFrameCoeff_smul hx,
    fun i ↦ contMDiffOn_baseSet_localFrameCoeff b hX i⟩
end ChartedTangent
/-- Along an open time set `calI`, any solution `γ` of the manifold IVP satisfies $\dot{γ}(t) =
X(γ(t))$ for all $t \in \text{calI}$ together with $γ(t_0) = m_0$. -/
theorem curveVelocityVector_eq_of_isManifoldIVPSolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {X : (m : M) → TangentSpace I m} {calI : Set ℝ} {t₀ : ℝ} {m₀ : M} {γ : ℝ → M}
    (hsol : IsManifoldIVPSolution I X calI t₀ m₀ γ) (hopen : IsOpen calI) :
    (∀ t ∈ calI, curveVelocityVector I γ t = X (γ t)) ∧ γ t₀ = m₀ := by
  rw [isManifoldIVPSolution_iff] at hsol
  refine ⟨fun t ht ↦ ?_, hsol.2⟩
  have hat : IsMIntegralCurveAt γ X t := hsol.1.isMIntegralCurveAt (hopen.mem_nhds ht)
  rw [curveVelocityVector_apply]
  exact (DFunLike.congr_fun hat.hasMFDerivAt.mfderiv (1 : ℝ)).trans (one_smul ℝ (X (γ t)))
/-- Integral formulation on flat Euclidean space: if $\dot{γ}(t) = X(γ(t))$ for continuous $X$,
then $γ(t) = γ(0) + \int_0^t X(γ(s))\,ds$. -/
theorem euclidean_integralCurve_eq_add_intervalIntegral {n : ℕ}
    {X : (x : EuclideanSpace ℝ (Fin n)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hX : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (X x : EuclideanSpace ℝ (Fin n))))
    (hγ : IsMIntegralCurve γ X) (t : ℝ) :
    γ t = γ 0 + ∫ s in (0 : ℝ)..t, (X (γ s) : EuclideanSpace ℝ (Fin n)) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt γ (X (γ s) : EuclideanSpace ℝ (Fin n)) s := fun s _ ↦ by
    simpa using TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
      (hγ.isMIntegralCurveAt s).hasMFDerivAt
  have hint : IntervalIntegrable (fun s ↦ (X (γ s) : EuclideanSpace ℝ (Fin n)))
      MeasureTheory.volume (0 : ℝ) t := (hX.comp hγ.continuous).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_sub_cancel]
end TangentBundleAndIVP

/-! ### 7. Riemannian Gradient and Retraction-Based Descent -/

section RiemannianOptimization
section GeneralRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
/-- Characterization and uniqueness of the Riemannian gradient: $w = \nabla^g f(p)$ iff
$g_p(w, v) = df_p(v)$ for every $v \in T_p M$. -/
theorem eq_riemannianGradient_iff (f : M → ℝ) (p : M) (w : TangentSpace I p) :
    w = riemannianGradient g f p ↔ ∀ v : TangentSpace I p, g.inner p w v = mvfderiv I f p v := by
  refine ⟨by rintro rfl v; exact inner_riemannianGradient g f p v, fun hw ↦ ?_⟩
  let d : TangentSpace I p := w - riemannianGradient g f p
  have hd0 : g.inner p d d = 0 := by
    simp only [d, map_sub, sub_apply, hw, inner_riemannianGradient, sub_self]
  exact sub_eq_zero.mp (by by_contra hne; exact (g.pos p d hne).ne' hd0)
/-- Existence and uniqueness of $\nabla^g f(p) \in T_p M$ satisfying $g_p(w, v) = df_p(v)$. -/
theorem existsUnique_riemannianGradient_at (f : M → ℝ) (p : M) :
    ∃! w : TangentSpace I p, ∀ v : TangentSpace I p, g.inner p w v = mvfderiv I f p v :=
  ⟨riemannianGradient g f p, inner_riemannianGradient g f p,
    fun w hw ↦ (eq_riemannianGradient_iff g f p w).mpr hw⟩
/-- For any smooth scalar function $f \in C^\infty(M)$, $\nabla^g f$ is a smooth vector field. -/
theorem contMDiff_riemannianGradient {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I I.tangent ∞ (fun p ↦ TotalSpace.mk' E p (riemannianGradient g f p)) := by
  have hcov := hf.contMDiff_totalSpaceMk_mvfderiv (n := ∞)
  simpa only [riemannianGradient_apply] using
    g.toNondegenerateMetric.contMDiff_sharp (n := ∞) le_rfl hcov
/-- First-order directional derivative of retraction-based Riemannian gradient descent at
$\alpha = 0$: $\frac{d}{d\alpha} f(\mathrm{Retr}_p(-\alpha \nabla^g f(p)))|_{\alpha=0} =
-\|\nabla^g f(p)\|_{g_p}^2$. -/
theorem hasDerivAt_comp_riemannianGradientStep_zero
    {Retr : TangentBundle I M → M} (hRetr : IsManifoldRetraction I Retr)
    {f : M → ℝ} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    HasDerivAt (fun α : ℝ ↦ f (riemannianGradientStep Retr g f α p))
      (-g.inner p (riemannianGradient g f p) (riemannianGradient g f p)) 0 := by
  rw [isManifoldRetraction_iff] at hRetr
  rcases hRetr with ⟨hR_smooth, hR_zero, hR_deriv⟩
  let w : TangentSpace I p := riemannianGradient g f p
  let wE : E := w
  let Φ : E → M := fun v ↦ Retr (TotalSpace.mk' E p v)
  let c : ℝ → E := fun α ↦ (-α) • wE
  have hΦ_smooth : ContMDiff 𝓘(ℝ, E) I ∞ Φ :=
    hR_smooth.comp (contMDiff_tangentBundle_mk_constBase contMDiff_id p)
  have hc_deriv : HasDerivAt c (-wE) 0 := by
    simpa only [c, Pi.neg_apply, neg_one_smul] using (hasDerivAt_id' (0 : ℝ)).neg.smul_const wE
  have hvel : TauCeti.Manifold.curveVelocity I (Φ ∘ c) 0 = mfderiv 𝓘(ℝ, E) I Φ (c 0) (-wE) :=
    (hΦ_smooth.contMDiffAt.mdifferentiableAt (by simp)).curveVelocity_comp_mfderiv hc_deriv
  have hc0 : c 0 = 0 := by simp [c]
  have hΦc0 : (Φ ∘ c) 0 = p := by dsimp only [Function.comp_apply, Φ]; rw [hc0]; exact hR_zero p
  have hmf := TauCeti.Manifold.hasMFDerivAt_curveVelocity
    ((hΦ_smooth.contMDiffAt.mdifferentiableAt (by simp)).comp 0
      hc_deriv.differentiableAt.mdifferentiableAt)
  have hvel_E : (TauCeti.Manifold.curveVelocity I (Φ ∘ c) 0 : E) = -wE := by
    rw [hvel, hc0, hR_deriv p]; rfl
  have hchain := TauCeti.Manifold.hasDerivAt_comp_curve (hΦc0.symm ▸ hf) hmf
  have hval_gen : ∀ (q : M) (_ : q = p) (u : TangentSpace I q),
      (u : E) = -wE → mvfderiv I f q u = -g.inner p w w := by
    rintro _ rfl u hu; have huw : u = -w := hu; rw [huw, map_neg, inner_riemannianGradient]
  rw [hval_gen ((Φ ∘ c) 0) hΦc0 (TauCeti.Manifold.curveVelocity I (Φ ∘ c) 0) hvel_E] at hchain
  have hfun : (fun α : ℝ ↦ f (riemannianGradientStep Retr g f α p)) = f ∘ (Φ ∘ c) := by
    ext α; rw [Function.comp_apply, Function.comp_apply, riemannianGradientStep_apply]; rfl
  rwa [hfun]
/-- Explicit derivative of $f$ at $\alpha = 0$ along `riemannianGradientStep`:
$\frac{d}{d\alpha} f(\mathrm{Retr}_p(-\alpha \nabla^g f(p)))|_{\alpha=0} =
-g_p(\nabla^g f(p), \nabla^g f(p))$. -/
theorem deriv_comp_riemannianGradientStep_zero
    {Retr : TangentBundle I M → M} (hRetr : IsManifoldRetraction I Retr)
    {f : M → ℝ} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    deriv (fun α : ℝ ↦ f (riemannianGradientStep Retr g f α p)) 0 =
      -g.inner p (riemannianGradient g f p) (riemannianGradient g f p) :=
  (hasDerivAt_comp_riemannianGradientStep_zero g hRetr hf).deriv
/-- First-order descent inequality: the initial rate of change of $f$ along
`riemannianGradientStep` is nonpositive, and strictly negative whenever $\nabla^g f(p) \neq 0$. -/
theorem deriv_comp_riemannianGradientStep_zero_nonpos
    {Retr : TangentBundle I M → M} (hRetr : IsManifoldRetraction I Retr)
    {f : M → ℝ} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    deriv (fun α : ℝ ↦ f (riemannianGradientStep Retr g f α p)) 0 ≤ 0 ∧
      (riemannianGradient g f p ≠ 0 →
        deriv (fun α : ℝ ↦ f (riemannianGradientStep Retr g f α p)) 0 < 0) := by
  rw [deriv_comp_riemannianGradientStep_zero g hRetr hf]
  refine ⟨?_, fun hne ↦ neg_lt_zero.mpr (g.pos p _ hne)⟩
  by_cases h0 : riemannianGradient g f p = 0
  · simp [h0]
  · exact neg_nonpos.mpr (le_of_lt (g.pos p _ h0))
end GeneralRiemannian

/-- On a finite-dimensional real inner product space equipped with a flat Euclidean Riemannian
metric, `riemannianGradient` coincides with the standard Euclidean `gradient`. -/
theorem riemannianGradient_eq_euclidean_gradient
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x))
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, F) x),
      g.inner x u v = ⟪NormedSpace.fromTangentSpace x u, NormedSpace.fromTangentSpace x v⟫_ℝ)
    (f : F → ℝ) (x : F) : NormedSpace.fromTangentSpace x (riemannianGradient g f x) = ∇ f x := by
  let u : TangentSpace 𝓘(ℝ, F) x := (NormedSpace.fromTangentSpace x).symm (∇ f x)
  have hu : u = riemannianGradient g f x := by
    rw [eq_riemannianGradient_iff]; intro v
    rw [hg, ContinuousLinearEquiv.apply_symm_apply, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply]
    by_cases hf : DifferentiableAt ℝ f x
    · exact inner_gradient_left
    · rw [gradient_eq_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hf]
      simp
  rw [← hu, ContinuousLinearEquiv.apply_symm_apply]
/-- Unconditional agreement of `riemannianGradient` with Euclidean `gradient` on $\mathbb{R}^n$
equipped with its canonical flat `ContMDiffRiemannianMetric`. -/
theorem riemannianGradient_euclideanSpace_eq_gradient {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    NormedSpace.fromTangentSpace x
      (riemannianGradient (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n))
        (V := fun y : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) y)) f x) = ∇ f x :=
  riemannianGradient_eq_euclidean_gradient _
    (fun y u v ↦ ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner y u v) f x
/-- Tangent-vector addition $(x, v) \mapsto x + v$ on any normed vector space is a smooth manifold
retraction. -/
theorem isManifoldRetraction_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsManifoldRetraction 𝓘(ℝ, F)
      (fun z : TangentBundle 𝓘(ℝ, F) F ↦ z.proj + NormedSpace.fromTangentSpace z.proj z.snd) := by
  rw [isManifoldRetraction_iff]
  refine ⟨?_, fun p ↦ by simp, fun p ↦ ?_⟩
  · have htriv := (Bundle.Trivialization.contMDiff_iff (IM := 𝓘(ℝ, F).tangent)
      (IB := 𝓘(ℝ, F)) (n := ∞) (e := trivializationAt F (TangentSpace 𝓘(ℝ, F)) (0 : F))
      (f := (id : TangentBundle 𝓘(ℝ, F) F → TangentBundle 𝓘(ℝ, F) F))
      (fun z ↦ by simp [TangentBundle.trivializationAt_source, chartAt_self_eq])).mp contMDiff_id
    convert htriv.1.add htriv.2 using 1
    ext z; simp; rfl
  · have hd : HasFDerivAt (fun v : F ↦ p + v) (ContinuousLinearMap.id ℝ F) 0 := by
      simpa using (hasFDerivAt_const p (0 : F)).fun_add (hasFDerivAt_id (0 : F))
    ext v
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun u : F ↦ p + u) 0 v = v
    rw [mfderiv_eq_fderiv, hd.fderiv]; rfl
end RiemannianOptimization

end Papers.arxiv_2507_15678
