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

public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# Core Definitions for Geometric Hamiltonian Neural Networks

This module formalizes in Lean with standard Lean axioms the foundational geometric, model-order
reduction, symmetric positive definite (SPD) inertia, symplectic Galerkin, and constrained
biorthogonal autoencoder definitions of Aboussalah and Ed-dib, *GeoHNNs: Geometric Hamiltonian
Neural Networks* (`arXiv:2507.15678v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_15678`:
* `IsSmoothAtlas`, `maximalSmoothAtlasOf`, `curveVelocityVector`, `riemannianGradient`,
  `IsManifoldRetraction`, `riemannianGradientStep`: smooth atlases, velocities, gradients, and
  manifold retractions.
* `solutionSet`, `manifoldApproxEdist`, `manifoldApproxDist`, `IsPointReduction`,
  `IsSmoothPointReduction`, `pointReductionOf`, `tangentReductionAt`, `IsReductionMap`,
  `romVectorField`, `IsManifoldIVPSolution`, `IsUniquelySolvableIVPOn`, `ivpSolution`: manifold
  model order reduction (MOR) and initial value problems.
* `mpgReductionMap`, `podEmbedding`, `podPointReduction`, `podTangentReduction`,
  `podLiteralTypoTangentReduction`, `IsSmoothTensor02`, `IsNondegenerateTensor02`,
  `musicalFlat02`, `musicalSharp02`, `cotangentPullbackAt`, `pullbackTensor02`,
  `ambientImageTangentSubbundle`, `imagePointReduction`, `gmgFiberMapAt`, `gmgMapOnImage`:
  Manifold Petrov--Galerkin (MPG), linear POD, and Generalized Manifold Galerkin (GMG).
* `symmetrizedInertia`, `choleskyInertia`, `spdExpMatrix`, `spdExpMap`, `geoHNNInverseInertia`,
  `geoHNNHamiltonian`, `geoHNNCotangentHamiltonian`, `smgFiberMapAt`, `smgMapOnImage`,
  `smgReducedHamiltonian`, `smgROMVectorField`, `biorthogonalManifold`, `BiorthogonalLayer`,
  `BiorthogonalAutoencoder`: SPD inertia maps, GeoHNN Hamiltonians, Symplectic Manifold Galerkin
  (SMG) reduction, and constrained biorthogonal autoencoders.

## Source correspondence

* `Project/Sections/mathematical_formalism.tex:25--45, 99--102, 171--176, 294--315`: smooth
  atlases, curve velocities, manifold IVPs, Riemannian gradients, and retractions.
* `Project/Sections/background.tex:184--334` and `mathematical_formalism.tex:336--378`: manifold
  MOR, point/tangent reductions, ROM dynamics, MPG, linear POD, and GMG reduction.
* `Project/Sections/methodology.tex:8--108` and `mathematical_formalism.tex:410--429`: SPD
  inertia parameterizations, GeoHNN Hamiltonians, SMG-ROM, and biorthogonal autoencoders.
-/

public section

namespace Papers.arxiv_2507_15678

open Bundle Matrix
open scoped ContDiff Manifold ENNReal MatrixOrder

/-! ### 1. Smooth Atlases, Velocity Vectors, Riemannian Gradients & Retractions -/

section SmoothAtlas
/-- A family `𝒜` of `n`-dimensional charts on `M` covering `M` with smooth transitions. -/
def IsSmoothAtlas {n : ℕ} {M : Type*} [TopologicalSpace M]
    (𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))) : Prop :=
  (⋃ e ∈ 𝒜, e.source) = Set.univ ∧ ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, e.symm ≫ₕ e' ∈ contDiffGroupoid ∞ (𝓡 n)
theorem isSmoothAtlas_def {n : ℕ} {M : Type*} [TopologicalSpace M]
    (𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))) : IsSmoothAtlas 𝒜 =
    ((⋃ e ∈ 𝒜, e.source) = Set.univ ∧
      ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, e.symm ≫ₕ e' ∈ contDiffGroupoid ∞ (𝓡 n)) := by rfl
@[simp] theorem isSmoothAtlas_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    (𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))) : IsSmoothAtlas 𝒜 ↔
    (⋃ e ∈ 𝒜, e.source) = Set.univ ∧
      ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, e.symm ≫ₕ e' ∈ contDiffGroupoid ∞ (𝓡 n) := by rfl
/-- All `n`-dimensional charts smoothly compatible in both directions with every chart of `𝒜`. -/
def maximalSmoothAtlasOf {n : ℕ} {M : Type*} [TopologicalSpace M]
    (𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))) :
    Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :=
  {f | ∀ e ∈ 𝒜, e.symm ≫ₕ f ∈ contDiffGroupoid ∞ (𝓡 n) ∧ f.symm ≫ₕ e ∈ contDiffGroupoid ∞ (𝓡 n)}
theorem maximalSmoothAtlasOf_def {n : ℕ} {M : Type*} [TopologicalSpace M]
    (𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))) : maximalSmoothAtlasOf 𝒜 =
    {f | ∀ e ∈ 𝒜,
      e.symm ≫ₕ f ∈ contDiffGroupoid ∞ (𝓡 n) ∧ f.symm ≫ₕ e ∈ contDiffGroupoid ∞ (𝓡 n)} := by rfl
@[simp] theorem mem_maximalSmoothAtlasOf_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    {𝒜 : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))}
    {f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} :
    f ∈ maximalSmoothAtlasOf 𝒜 ↔ ∀ e ∈ 𝒜,
      e.symm ≫ₕ f ∈ contDiffGroupoid ∞ (𝓡 n) ∧ f.symm ≫ₕ e ∈ contDiffGroupoid ∞ (𝓡 n) := by rfl
end SmoothAtlas

section CurveAndRetraction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
/-- The velocity tangent vector `γ̇(t) ∈ T_{γ(t)} M` of a curve `γ : ℝ → M` at time `t`. -/
noncomputable def curveVelocityVector (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
theorem curveVelocityVector_def (γ : ℝ → M) :
    curveVelocityVector I γ = fun t ↦ mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by rfl
@[simp] theorem curveVelocityVector_apply (γ : ℝ → M) (t : ℝ) :
    curveVelocityVector I γ t = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by rfl
/-- Smooth retraction `Retr : TM → M` centered at `0_p` with `d(Retr_p)|_{0_p} = id`. -/
structure IsManifoldRetraction [IsManifold I ∞ M] (Retr : TangentBundle I M → M) : Prop where
  /-- Smoothness of the retraction map `TM → M`. -/
  contMDiff : ContMDiff I.tangent I ∞ Retr
  /-- Centering condition `Retr_p(0_p) = p` at every point `p ∈ M`. -/
  map_zero (p : M) : Retr (TotalSpace.mk' E p 0) = p
  /-- First-order local rigidity `d(Retr_p)|_{0_p} = id_{T_p M}` along every tangent fiber. -/
  mfderiv_zero (p : M) : mfderiv 𝓘(ℝ, E) I (fun v : E ↦ Retr (TotalSpace.mk' E p v)) 0 =
    ContinuousLinearMap.id ℝ (TangentSpace I p)
theorem isManifoldRetraction_iff [IsManifold I ∞ M] (Retr : TangentBundle I M → M) :
    IsManifoldRetraction I Retr ↔
      ContMDiff I.tangent I ∞ Retr ∧ (∀ p : M, Retr (TotalSpace.mk' E p 0) = p) ∧
        ∀ p : M, mfderiv 𝓘(ℝ, E) I (fun v : E ↦ Retr (TotalSpace.mk' E p v)) 0 =
          ContinuousLinearMap.id ℝ (TangentSpace I p) :=
  ⟨fun h ↦ ⟨h.contMDiff, h.map_zero, h.mfderiv_zero⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
end CurveAndRetraction

section RiemannianGradient
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
section Grad
variable (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ)
/-- The Riemannian gradient `∇^g f(p) ∈ T_p M` of `f : M → ℝ` with respect to `g`. -/
noncomputable def riemannianGradient (p : M) : TangentSpace I p :=
  g.toNondegenerateMetric.sharp p (mvfderiv I f p).toLinearMap
theorem riemannianGradient_def : riemannianGradient g f =
    fun p ↦ g.toNondegenerateMetric.sharp p (mvfderiv I f p).toLinearMap := by rfl
theorem riemannianGradient_apply (p : M) : riemannianGradient g f p =
    g.toNondegenerateMetric.sharp p (mvfderiv I f p).toLinearMap := by rfl
@[simp] theorem inner_riemannianGradient (p : M) (v : TangentSpace I p) :
    g.inner p (riemannianGradient g f p) v = mvfderiv I f p v := by
  rw [riemannianGradient_apply, ← g.toNondegenerateMetric_apply,
    g.toNondegenerateMetric.apply_sharp_apply]; rfl
@[simp] theorem inner_riemannianGradient_right (p : M) (v : TangentSpace I p) :
    g.inner p v (riemannianGradient g f p) = mvfderiv I f p v := by
  rw [g.symm p v _, inner_riemannianGradient]
end Grad
/-- One step `x ↦ Retr_x(-α ∇^g f(x))` of retraction-based Riemannian gradient descent. -/
noncomputable def riemannianGradientStep (Retr : TangentBundle I M → M)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (α : ℝ) (x : M) : M :=
  Retr (TotalSpace.mk' E x (-α • riemannianGradient g f x))
theorem riemannianGradientStep_def (Retr : TangentBundle I M → M)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (α : ℝ) :
    riemannianGradientStep Retr g f α =
      fun x ↦ Retr (TotalSpace.mk' E x (-α • riemannianGradient g f x)) := by rfl
@[simp] theorem riemannianGradientStep_apply (Retr : TangentBundle I M → M)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (α : ℝ) (x : M) : riemannianGradientStep Retr g f α x =
      Retr (TotalSpace.mk' E x (-α • riemannianGradient g f x)) := by rfl
end RiemannianGradient

/-! ### 2. Manifold Model Order Reduction, MPG & GMG -/

section SolutionManifold
/-- Parametric full-order solution set `S = {γ(t; μ) | t ∈ calI, μ ∈ calP}`. -/
def solutionSet {P H_full : Type*} (γ : ℝ → P → H_full)
    (calI : Set ℝ) (calP : Set P) : Set H_full := {h | ∃ t ∈ calI, ∃ μ ∈ calP, γ t μ = h}
theorem solutionSet_def {P H_full : Type*} (γ : ℝ → P → H_full) (calI : Set ℝ) (calP : Set P) :
    solutionSet γ calI calP = {h | ∃ t ∈ calI, ∃ μ ∈ calP, γ t μ = h} := by rfl
@[simp] theorem mem_solutionSet_iff {P H_full : Type*} {γ : ℝ → P → H_full}
    {calI : Set ℝ} {calP : Set P} {h : H_full} :
    h ∈ solutionSet γ calI calP ↔ ∃ t ∈ calI, ∃ μ ∈ calP, γ t μ = h := by rfl
/-- Extended-real worst-case approximation error `sup_{h ∈ S} inf_{ȟ} edist(h, φ(ȟ))`. -/
noncomputable def manifoldApproxEdist {H_red H_full : Type*} [PseudoEMetricSpace H_full]
    (φ : H_red → H_full) (S : Set H_full) : ℝ≥0∞ := ⨆ h ∈ S, Metric.infEDist h (Set.range φ)
theorem manifoldApproxEdist_def {H_red H_full : Type*} [PseudoEMetricSpace H_full]
    (φ : H_red → H_full) (S : Set H_full) :
    manifoldApproxEdist φ S = ⨆ h ∈ S, Metric.infEDist h (Set.range φ) := by rfl
@[simp] theorem manifoldApproxEdist_empty {H_red H_full : Type*} [PseudoEMetricSpace H_full]
    (φ : H_red → H_full) : manifoldApproxEdist φ (∅ : Set H_full) = 0 := by
  simp [manifoldApproxEdist_def]
/-- Real-valued worst-case approximation distance `(manifoldApproxEdist φ S).toReal`. -/
noncomputable def manifoldApproxDist {H_red H_full : Type*} [PseudoMetricSpace H_full]
    (φ : H_red → H_full) (S : Set H_full) : ℝ := (manifoldApproxEdist φ S).toReal
theorem manifoldApproxDist_def {H_red H_full : Type*} [PseudoMetricSpace H_full]
    (φ : H_red → H_full) (S : Set H_full) :
    manifoldApproxDist φ S = (manifoldApproxEdist φ S).toReal := by rfl
@[simp] theorem manifoldApproxDist_nonneg {H_red H_full : Type*} [PseudoMetricSpace H_full]
    (φ : H_red → H_full) (S : Set H_full) : 0 ≤ manifoldApproxDist φ S := ENNReal.toReal_nonneg
@[simp] theorem manifoldApproxDist_empty {H_red H_full : Type*} [PseudoMetricSpace H_full]
    (φ : H_red → H_full) : manifoldApproxDist φ (∅ : Set H_full) = 0 := by
  simp [manifoldApproxDist_def]
/-- A map `ϱ : H_full → H_red` is a point reduction for `φ : H_red → H_full` when `ϱ ∘ φ = id`. -/
def IsPointReduction {H_red H_full : Type*} (φ : H_red → H_full) (ϱ : H_full → H_red) : Prop :=
  Function.LeftInverse ϱ φ
theorem isPointReduction_def {H_red H_full : Type*} (φ : H_red → H_full) (ϱ : H_full → H_red) :
    IsPointReduction φ ϱ = Function.LeftInverse ϱ φ := by rfl
@[simp] theorem isPointReduction_iff {H_red H_full : Type*}
    (φ : H_red → H_full) (ϱ : H_full → H_red) : IsPointReduction φ ϱ ↔ ∀ x, ϱ (φ x) = x := by rfl
end SolutionManifold

section ReductionMapsImplicit
variable {E_full : Type*} [NormedAddCommGroup E_full] [NormedSpace ℝ E_full]
  {M_full : Type*} [TopologicalSpace M_full] {I : ModelWithCorners ℝ E_full M_full}
  {H_full : Type*} [TopologicalSpace H_full] [ChartedSpace M_full H_full]
  {E_red : Type*} [NormedAddCommGroup E_red] [NormedSpace ℝ E_red]
  {M_red : Type*} [TopologicalSpace M_red] {J : ModelWithCorners ℝ E_red M_red}
  {H_red : Type*} [TopologicalSpace H_red] [ChartedSpace M_red H_red]
section BundleComponents
variable (R : TangentBundle I H_full → TangentBundle J H_red)
/-- Basepoint component `ϱ(h) = π(R(h, 0))` extracted from `R : TH_full → TH_red`. -/
noncomputable def pointReductionOf (h : H_full) : H_red := (R (TotalSpace.mk' E_full h 0)).proj
theorem pointReductionOf_def :
    pointReductionOf R = fun h ↦ (R (TotalSpace.mk' E_full h 0)).proj := by rfl
@[simp] theorem pointReductionOf_apply (h : H_full) :
    pointReductionOf R h = (R (TotalSpace.mk' E_full h 0)).proj := by rfl
/-- Tangent fiber component `R|_h(v) ∈ T_{ϱ(h)} H_red` extracted from `R : TH_full → TH_red`. -/
def tangentReductionAt (h : H_full) (v : TangentSpace I h) :
    TangentSpace J (pointReductionOf R h) := (R (TotalSpace.mk' E_full h v)).snd
theorem tangentReductionAt_def :
    tangentReductionAt R = fun h v ↦ (R (TotalSpace.mk' E_full h v)).snd := by rfl
@[simp] theorem tangentReductionAt_apply (h : H_full) (v : TangentSpace I h) :
    tangentReductionAt R h v = (R (TotalSpace.mk' E_full h v)).snd := by rfl
end BundleComponents
/-- Reduced-order model (ROM) vector field `X̌|_{ȟ} = R|_{φ(ȟ)}(X|_{φ(ȟ)}) ∈ T_{ȟ} H_red`. -/
def romVectorField (φ : H_red → H_full) (R : TangentBundle I H_full → TangentBundle J H_red)
    (X : (h : H_full) → TangentSpace I h) (h_red : H_red) : TangentSpace J h_red :=
  (R (TotalSpace.mk' E_full (φ h_red) (X (φ h_red)))).snd
theorem romVectorField_def (φ : H_red → H_full)
    (R : TangentBundle I H_full → TangentBundle J H_red) (X : (h : H_full) → TangentSpace I h) :
    romVectorField φ R X =
      fun h_red ↦ (R (TotalSpace.mk' E_full (φ h_red) (X (φ h_red)))).snd := by rfl
@[simp] theorem romVectorField_apply (φ : H_red → H_full)
    (R : TangentBundle I H_full → TangentBundle J H_red)
    (X : (h : H_full) → TangentSpace I h) (h_red : H_red) :
    romVectorField φ R X h_red = (R (TotalSpace.mk' E_full (φ h_red) (X (φ h_red)))).snd := by rfl
end ReductionMapsImplicit

section ReductionMapsExplicit
variable {E_red : Type*} [NormedAddCommGroup E_red] [NormedSpace ℝ E_red]
  {M_red : Type*} [TopologicalSpace M_red] (J : ModelWithCorners ℝ E_red M_red)
  {H_red : Type*} [TopologicalSpace H_red] [ChartedSpace M_red H_red]
  {E_full : Type*} [NormedAddCommGroup E_full] [NormedSpace ℝ E_full]
  {M_full : Type*} [TopologicalSpace M_full] (I : ModelWithCorners ℝ E_full M_full)
  {H_full : Type*} [TopologicalSpace H_full] [ChartedSpace M_full H_full]

/-- Smooth point reduction `ϱ : H_full → H_red` satisfying `ϱ ∘ φ = id`. -/
def IsSmoothPointReduction (φ : H_red → H_full) (ϱ : H_full → H_red) : Prop :=
  ContMDiff I J ∞ ϱ ∧ IsPointReduction φ ϱ
theorem isSmoothPointReduction_def (φ : H_red → H_full) (ϱ : H_full → H_red) :
    IsSmoothPointReduction J I φ ϱ = (ContMDiff I J ∞ ϱ ∧ IsPointReduction φ ϱ) := by rfl
@[simp] theorem isSmoothPointReduction_iff (φ : H_red → H_full) (ϱ : H_full → H_red) :
    IsSmoothPointReduction J I φ ϱ ↔ ContMDiff I J ∞ ϱ ∧ ∀ x, ϱ (φ x) = x := by
  rw [isSmoothPointReduction_def, isPointReduction_iff]

/-- Smooth bundle reduction map `R : TH_full → TH_red` fibering over `ϱ` with `R ∘ dφ = id`. -/
structure IsReductionMap [IsManifold J ∞ H_red] [IsManifold I ∞ H_full] (φ : H_red → H_full)
    (R : TangentBundle I H_full → TangentBundle J H_red) : Prop where
  /-- Smoothness of `R : TH_full → TH_red`. -/
  contMDiff : ContMDiff I.tangent J.tangent ∞ R
  /-- Fiber-preserving decomposition `R(h, v) = (ϱ(h), R|_h(v))`. -/
  proj_eq (h : H_full) (v : TangentSpace I h) :
    (R (TotalSpace.mk' E_full h v)).proj = pointReductionOf (I := I) (J := J) R h
  /-- Projection property `R ∘ dφ = id_{TH_red}`. -/
  leftInverse_tangentMap (z : TangentBundle J H_red) : R (tangentMap J I φ z) = z
theorem isReductionMap_iff [IsManifold J ∞ H_red] [IsManifold I ∞ H_full] (φ : H_red → H_full)
    (R : TangentBundle I H_full → TangentBundle J H_red) :
    IsReductionMap J I φ R ↔ ContMDiff I.tangent J.tangent ∞ R ∧
      (∀ (h : H_full) (v : TangentSpace I h),
        (R (TotalSpace.mk' E_full h v)).proj = pointReductionOf (I := I) (J := J) R h) ∧
      ∀ z : TangentBundle J H_red, R (tangentMap J I φ z) = z :=
  ⟨fun h ↦ ⟨h.contMDiff, h.proj_eq, h.leftInverse_tangentMap⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
end ReductionMapsExplicit

section ManifoldIVP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
section IVPDefs
variable (I : ModelWithCorners ℝ E H) (X : (m : M) → TangentSpace I m)
  (calI : Set ℝ) (t₀ : ℝ) (m₀ : M)

/-- A curve `γ : ℝ → M` solves the manifold IVP for `X` on `calI` with `γ(t₀) = m₀`. -/
def IsManifoldIVPSolution (γ : ℝ → M) : Prop := IsMIntegralCurveOn γ X calI ∧ γ t₀ = m₀
theorem isManifoldIVPSolution_def (γ : ℝ → M) :
    IsManifoldIVPSolution I X calI t₀ m₀ γ = (IsMIntegralCurveOn γ X calI ∧ γ t₀ = m₀) := by rfl
@[simp] theorem isManifoldIVPSolution_iff (γ : ℝ → M) :
    IsManifoldIVPSolution I X calI t₀ m₀ γ ↔ IsMIntegralCurveOn γ X calI ∧ γ t₀ = m₀ := by rfl

/-- Unique solvability of the manifold IVP for `X` on `calI` starting from `γ(t₀) = m₀`. -/
def IsUniquelySolvableIVPOn : Prop := ∃ γ : ℝ → M, IsManifoldIVPSolution I X calI t₀ m₀ γ ∧
    ∀ η : ℝ → M, IsManifoldIVPSolution I X calI t₀ m₀ η → Set.EqOn η γ calI
theorem isUniquelySolvableIVPOn_def : IsUniquelySolvableIVPOn I X calI t₀ m₀ =
    (∃ γ : ℝ → M, IsManifoldIVPSolution I X calI t₀ m₀ γ ∧
      ∀ η : ℝ → M, IsManifoldIVPSolution I X calI t₀ m₀ η → Set.EqOn η γ calI) := by rfl
@[simp] theorem isUniquelySolvableIVPOn_iff : IsUniquelySolvableIVPOn I X calI t₀ m₀ ↔
    ∃ γ : ℝ → M, IsManifoldIVPSolution I X calI t₀ m₀ γ ∧
      ∀ η : ℝ → M, IsManifoldIVPSolution I X calI t₀ m₀ η → Set.EqOn η γ calI := by rfl
end IVPDefs

section IVPSol
variable {I : ModelWithCorners ℝ E H} {X : (m : M) → TangentSpace I m}
  {calI : Set ℝ} {t₀ : ℝ} {m₀ : M} (h : IsUniquelySolvableIVPOn I X calI t₀ m₀)

/-- Canonical trajectory extracted from a uniquely solvable manifold initial value problem. -/
noncomputable def ivpSolution : ℝ → M := h.choose
theorem ivpSolution_isManifoldIVPSolution :
    IsManifoldIVPSolution I X calI t₀ m₀ (ivpSolution h) := h.choose_spec.1
theorem ivpSolution_isMIntegralCurveOn : IsMIntegralCurveOn (ivpSolution h) X calI :=
  (ivpSolution_isManifoldIVPSolution h).1
@[simp] theorem ivpSolution_init : ivpSolution h t₀ = m₀ :=
  (ivpSolution_isManifoldIVPSolution h).2
theorem eqOn_ivpSolution_of_isManifoldIVPSolution {η : ℝ → M}
    (hη : IsManifoldIVPSolution I X calI t₀ m₀ η) : Set.EqOn η (ivpSolution h) calI :=
  h.choose_spec.2 η hη
end IVPSol
end ManifoldIVP

section MPGAndPOD
section MPG
variable {E_full : Type*} [NormedAddCommGroup E_full] [NormedSpace ℝ E_full]
  {M_full : Type*} [TopologicalSpace M_full] (I : ModelWithCorners ℝ E_full M_full)
  {H_full : Type*} [TopologicalSpace H_full] [ChartedSpace M_full H_full]
  {E_red : Type*} [NormedAddCommGroup E_red] [NormedSpace ℝ E_red]
  {M_red : Type*} [TopologicalSpace M_red] (J : ModelWithCorners ℝ E_red M_red)
  {H_red : Type*} [TopologicalSpace H_red] [ChartedSpace M_red H_red]

/-- Manifold Petrov--Galerkin (MPG) reduction map `R_MPG(h, v) = (ϱ(h), dϱ|_h(v))`. -/
noncomputable def mpgReductionMap (ϱ : H_full → H_red) :
    TangentBundle I H_full → TangentBundle J H_red := tangentMap I J ϱ
theorem mpgReductionMap_def (ϱ : H_full → H_red) : mpgReductionMap I J ϱ = tangentMap I J ϱ := by
  rfl
@[simp] theorem mpgReductionMap_apply (ϱ : H_full → H_red) (z : TangentBundle I H_full) :
    mpgReductionMap I J ϱ z = tangentMap I J ϱ z := by rfl
end MPG

variable {d_full d_red : ℕ}

/-- Linear POD subspace embedding `ȟ ↦ V ȟ` associated with a reduced-basis matrix `V`. -/
noncomputable def podEmbedding (V : Matrix (Fin d_full) (Fin d_red) ℝ) :
    EuclideanSpace ℝ (Fin d_red) →L[ℝ] EuclideanSpace ℝ (Fin d_full) :=
  (Matrix.toEuclideanLin V).toContinuousLinearMap
theorem podEmbedding_def (V : Matrix (Fin d_full) (Fin d_red) ℝ) :
    podEmbedding V = (Matrix.toEuclideanLin V).toContinuousLinearMap := by rfl
@[simp] theorem podEmbedding_apply (V : Matrix (Fin d_full) (Fin d_red) ℝ)
    (x : EuclideanSpace ℝ (Fin d_red)) : podEmbedding V x = Matrix.toEuclideanLin V x := by rfl

section PODReduction
variable (W : Matrix (Fin d_full) (Fin d_red) ℝ)

/-- Linear POD point reduction `h ↦ Wᵀ h` associated with a projection matrix `W`. -/
noncomputable def podPointReduction :
    EuclideanSpace ℝ (Fin d_full) →L[ℝ] EuclideanSpace ℝ (Fin d_red) :=
  (Matrix.toEuclideanLin Wᵀ).toContinuousLinearMap
theorem podPointReduction_def :
    podPointReduction W = (Matrix.toEuclideanLin Wᵀ).toContinuousLinearMap := by rfl
@[simp] theorem podPointReduction_apply (h : EuclideanSpace ℝ (Fin d_full)) :
    podPointReduction W h = Matrix.toEuclideanLin Wᵀ h := by rfl

/-- Linear POD tangent reduction `(h, v) ↦ Wᵀ v` acting on tangent vectors `v`. -/
noncomputable def podTangentReduction (_h : EuclideanSpace ℝ (Fin d_full)) :
    EuclideanSpace ℝ (Fin d_full) →L[ℝ] EuclideanSpace ℝ (Fin d_red) :=
  (Matrix.toEuclideanLin Wᵀ).toContinuousLinearMap
theorem podTangentReduction_def :
    podTangentReduction W = fun _ ↦ (Matrix.toEuclideanLin Wᵀ).toContinuousLinearMap := by rfl
@[simp] theorem podTangentReduction_apply (h v : EuclideanSpace ℝ (Fin d_full)) :
    podTangentReduction W h v = Matrix.toEuclideanLin Wᵀ v := by rfl

/-- Basepoint-only map `(h, v) ↦ Wᵀ h` recording the literal printed formula `R|_h(v) := Wᵀ h`. -/
noncomputable def podLiteralTypoTangentReduction (h _v : EuclideanSpace ℝ (Fin d_full)) :
    EuclideanSpace ℝ (Fin d_red) := Matrix.toEuclideanLin Wᵀ h
theorem podLiteralTypoTangentReduction_def :
    podLiteralTypoTangentReduction W = fun h _ ↦ Matrix.toEuclideanLin Wᵀ h := by rfl
@[simp] theorem podLiteralTypoTangentReduction_apply (h v : EuclideanSpace ℝ (Fin d_full)) :
    podLiteralTypoTangentReduction W h v = Matrix.toEuclideanLin Wᵀ h := by rfl
end PODReduction
end MPGAndPOD

section Tensor02SingleManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
section Smooth02
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  (τ : (m : M) → TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ)

/-- Smoothness predicate for a fiberwise continuous `(0, 2)`-tensor field `τ`. -/
def IsSmoothTensor02 : Prop := ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun m ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) m (τ m))
theorem isSmoothTensor02_def : IsSmoothTensor02 I τ =
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun m ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) m (τ m)) := by rfl
@[simp] theorem isSmoothTensor02_iff : IsSmoothTensor02 I τ ↔
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun m ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) m (τ m)) := by rfl
end Smooth02

section Musical02
variable {I : ModelWithCorners ℝ E H}
  (τ : (m : M) → TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ)
/-- Strong nondegeneracy of `τ`, requiring every `τ m` to be invertible as a CLM. -/
def IsNondegenerateTensor02 : Prop := ∀ m : M, (τ m).IsInvertible
theorem isNondegenerateTensor02_def :
    IsNondegenerateTensor02 τ = ∀ m : M, (τ m).IsInvertible := by rfl
@[simp] theorem isNondegenerateTensor02_iff :
    IsNondegenerateTensor02 τ ↔ ∀ m : M, (τ m).IsInvertible := by rfl
/-- Musical flat map `♭_τ : T_m M →L[ℝ] T*_m M` sending `v ↦ τ_m(v, ·)`. -/
def musicalFlat02 (m : M) : TangentSpace I m →L[ℝ] (TangentSpace I m →L[ℝ] ℝ) := τ m
theorem musicalFlat02_def : musicalFlat02 τ = τ := by rfl
@[simp] theorem musicalFlat02_apply (m : M) : musicalFlat02 τ m = τ m := by rfl
/-- Musical sharp map `♯_τ : T*_m M →L[ℝ] T_m M`, defined as `(τ m).inverse`. -/
noncomputable def musicalSharp02 (m : M) : (TangentSpace I m →L[ℝ] ℝ) →L[ℝ] TangentSpace I m :=
  (τ m).inverse
theorem musicalSharp02_def : musicalSharp02 τ = fun m ↦ (τ m).inverse := by rfl
@[simp] theorem musicalSharp02_apply (m : M) : musicalSharp02 τ m = (τ m).inverse := by rfl
end Musical02
/-- Ambient tangent bundle restriction `E_{φ(M_red)} = {(m, v) ∈ TM | m ∈ Set.range φ}`. -/
def ambientImageTangentSubbundle (I : ModelWithCorners ℝ E H) {M_red : Type*}
    (φ : M_red → M) : Set (TangentBundle I M) := {z | z.proj ∈ Set.range φ}
theorem ambientImageTangentSubbundle_def (I : ModelWithCorners ℝ E H) {M_red : Type*}
    (φ : M_red → M) : ambientImageTangentSubbundle I φ = {z | z.proj ∈ Set.range φ} := by rfl
@[simp] theorem mem_ambientImageTangentSubbundle_iff {I : ModelWithCorners ℝ E H} {M_red : Type*}
    {φ : M_red → M} {z : TangentBundle I M} :
    z ∈ ambientImageTangentSubbundle I φ ↔ z.proj ∈ Set.range φ := by rfl
end Tensor02SingleManifold

section GMG
section ImagePoint
variable {M_red M : Type*} {φ : M_red → M} (hinj : Function.Injective φ)
/-- Inverse map `ϱ : φ(M_red) → M_red` on the image of an injective map `φ`. -/
noncomputable def imagePointReduction : Set.range φ → M_red := (Equiv.ofInjective φ hinj).symm
theorem imagePointReduction_def : imagePointReduction hinj = (Equiv.ofInjective φ hinj).symm := by
  rfl
@[simp] theorem imagePointReduction_apply_image (m_red : M_red) (hm : φ m_red ∈ Set.range φ) :
    imagePointReduction hinj ⟨φ m_red, hm⟩ = m_red := by
  rw [imagePointReduction_def]; exact Equiv.ofInjective_symm_apply hinj m_red
theorem apply_imagePointReduction (y : Set.range φ) : φ (imagePointReduction hinj y) = y.1 := by
  rw [imagePointReduction_def]; exact Equiv.apply_ofInjective_symm hinj y
end ImagePoint
variable {E_red : Type*} [NormedAddCommGroup E_red] [NormedSpace ℝ E_red]
  {H_red : Type*} [TopologicalSpace H_red] (J : ModelWithCorners ℝ E_red H_red)
  {M_red : Type*} [TopologicalSpace M_red] [ChartedSpace H_red M_red]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
/-- Cotangent pullback `dφ*|_{m̌} : T*_{φ(m̌)} M →L[ℝ] T*_{m̌} M_red` (`α ↦ α ∘ dφ|_{m̌}`). -/
noncomputable def cotangentPullbackAt (φ : M_red → M) (m_red : M_red) :
    (TangentSpace I (φ m_red) →L[ℝ] ℝ) →L[ℝ] (TangentSpace J m_red →L[ℝ] ℝ) :=
  (mfderiv J I φ m_red).precomp ℝ
theorem cotangentPullbackAt_def (φ : M_red → M) :
    cotangentPullbackAt J I φ = fun m_red ↦ (mfderiv J I φ m_red).precomp ℝ := by rfl
@[simp] theorem cotangentPullbackAt_apply (φ : M_red → M) (m_red : M_red)
    (α : TangentSpace I (φ m_red) →L[ℝ] ℝ) :
    cotangentPullbackAt J I φ m_red α = α.comp (mfderiv J I φ m_red) := by rfl
section PullbackAndFiber
variable (φ : M_red → M) (τ : (m : M) → TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ)
/-- Pullback `(0, 2)`-tensor field `(φ* τ)_{m̌}(u, w) = τ_{φ(m̌)}(dφ|_{m̌} u, dφ|_{m̌} w)`. -/
noncomputable def pullbackTensor02 (m_red : M_red) :
    TangentSpace J m_red →L[ℝ] TangentSpace J m_red →L[ℝ] ℝ :=
  (cotangentPullbackAt J I φ m_red).comp ((τ (φ m_red)).comp (mfderiv J I φ m_red))
theorem pullbackTensor02_def : pullbackTensor02 J I φ τ = fun m_red ↦
    (cotangentPullbackAt J I φ m_red).comp ((τ (φ m_red)).comp (mfderiv J I φ m_red)) := by rfl
@[simp] theorem pullbackTensor02_apply (m_red : M_red) (u w : TangentSpace J m_red) :
    pullbackTensor02 J I φ τ m_red u w =
      τ (φ m_red) (mfderiv J I φ m_red u) (mfderiv J I φ m_red w) := by rfl
/-- GMG fiberwise reduction `♯_{φ* τ} ∘ dφ*|_{m̌} ∘ ♭_τ : T_{φ(m̌)} M →L[ℝ] T_{m̌} M_red`. -/
noncomputable def gmgFiberMapAt (m_red : M_red) :
    TangentSpace I (φ m_red) →L[ℝ] TangentSpace J m_red :=
  (musicalSharp02 (pullbackTensor02 J I φ τ) m_red).comp
    ((cotangentPullbackAt J I φ m_red).comp (musicalFlat02 τ (φ m_red)))
theorem gmgFiberMapAt_def : gmgFiberMapAt J I φ τ = fun m_red ↦
    (musicalSharp02 (pullbackTensor02 J I φ τ) m_red).comp
      ((cotangentPullbackAt J I φ m_red).comp (musicalFlat02 τ (φ m_red))) := by rfl
theorem gmgFiberMapAt_eq_comp (m_red : M_red) : gmgFiberMapAt J I φ τ m_red =
    (musicalSharp02 (pullbackTensor02 J I φ τ) m_red).comp
      ((cotangentPullbackAt J I φ m_red).comp (musicalFlat02 τ (φ m_red))) := by rfl
@[simp] theorem gmgFiberMapAt_apply (m_red : M_red) (v : TangentSpace I (φ m_red)) :
    gmgFiberMapAt J I φ τ m_red v =
      (pullbackTensor02 J I φ τ m_red).inverse ((τ (φ m_red) v).comp (mfderiv J I φ m_red)) := by
  rfl
end PullbackAndFiber
section ImageBundleMap
variable {φ : M_red → M} (hinj : Function.Injective φ)
  (τ : (m : M) → TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ)
/-- Generalized Manifold Galerkin (GMG) bundle map `R_GMG : E_{φ(M_red)} → TM_red`. -/
noncomputable def gmgMapOnImage (z : ambientImageTangentSubbundle I φ) : TangentBundle J M_red :=
  let m_red := imagePointReduction hinj ⟨z.1.proj, mem_ambientImageTangentSubbundle_iff.mp z.2⟩
  TotalSpace.mk' E_red m_red (gmgFiberMapAt J I φ τ m_red z.1.snd)
theorem gmgMapOnImage_def : gmgMapOnImage J I hinj τ = fun z ↦
    let m_red := imagePointReduction hinj ⟨z.1.proj, mem_ambientImageTangentSubbundle_iff.mp z.2⟩
    TotalSpace.mk' E_red m_red (gmgFiberMapAt J I φ τ m_red z.1.snd) := by rfl
theorem gmgMapOnImage_apply (z : ambientImageTangentSubbundle I φ) : gmgMapOnImage J I hinj τ z =
    let m_red := imagePointReduction hinj ⟨z.1.proj, mem_ambientImageTangentSubbundle_iff.mp z.2⟩
    TotalSpace.mk' E_red m_red (gmgFiberMapAt J I φ τ m_red z.1.snd) := by rfl
@[simp] theorem gmgMapOnImage_proj (z : ambientImageTangentSubbundle I φ) :
    (gmgMapOnImage J I hinj τ z).proj =
      imagePointReduction hinj ⟨z.1.proj, mem_ambientImageTangentSubbundle_iff.mp z.2⟩ := by rfl
@[simp] theorem gmgMapOnImage_snd (z : ambientImageTangentSubbundle I φ) :
    (gmgMapOnImage J I hinj τ z).snd = gmgFiberMapAt J I φ τ
      (imagePointReduction hinj ⟨z.1.proj, mem_ambientImageTangentSubbundle_iff.mp z.2⟩)
      z.1.snd := by rfl
end ImageBundleMap
end GMG

/-! ### 3. SPD Inertia Parameterization, SMG-ROM & Constrained Biorthogonal Autoencoders -/

section SPDAndGeoHNN
/-- Euclidean symmetrization `½(A + Aᵀ) + ε I` of an unconstrained matrix `A`. -/
noncomputable def symmetrizedInertia {n : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (ε : ℝ) : Matrix n n ℝ := (2⁻¹ : ℝ) • (A + Aᵀ) + ε • (1 : Matrix n n ℝ)
theorem symmetrizedInertia_def {n : Type*} [DecidableEq n] (A : Matrix n n ℝ) (ε : ℝ) :
    symmetrizedInertia A ε = (2⁻¹ : ℝ) • (A + Aᵀ) + ε • (1 : Matrix n n ℝ) := by rfl
@[simp] theorem symmetrizedInertia_apply {n : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (ε : ℝ) (i j : n) :
    symmetrizedInertia A ε i j = 2⁻¹ * (A i j + A j i) + ε * (1 : Matrix n n ℝ) i j := by rfl
/-- Cholesky-type outer product parameterization `L * Lᵀ` of an inertia matrix. -/
def choleskyInertia {n : Type*} [Fintype n] (L : Matrix n n ℝ) : Matrix n n ℝ := L * Lᵀ
theorem choleskyInertia_def {n : Type*} [Fintype n] (L : Matrix n n ℝ) :
    choleskyInertia L = L * Lᵀ := by rfl
@[simp] theorem choleskyInertia_apply {n : Type*} [Fintype n] (L : Matrix n n ℝ) (i j : n) :
    choleskyInertia L i j = ∑ k, L i k * L j k := by simp [choleskyInertia_def, Matrix.mul_apply]
section SPDExp
variable {n : Type*} [Fintype n] [DecidableEq n] (M₀ : Matrix.PosDefMatrix n)
/-- Matrix `M₀^{1/2} exp(M₀^{-1/2} Ξ M₀^{-1/2}) M₀^{1/2}` of the SPD exponential map. -/
noncomputable def spdExpMatrix (Ξ : Matrix n n ℝ) : Matrix n n ℝ :=
  (M₀ : Matrix n n ℝ) ^ (1 / 2 : ℝ) * NormedSpace.exp
    ((M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * Ξ * (M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) *
    (M₀ : Matrix n n ℝ) ^ (1 / 2 : ℝ)
theorem spdExpMatrix_def (Ξ : Matrix n n ℝ) : spdExpMatrix M₀ Ξ =
    (M₀ : Matrix n n ℝ) ^ (1 / 2 : ℝ) * NormedSpace.exp
      ((M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * Ξ * (M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) *
      (M₀ : Matrix n n ℝ) ^ (1 / 2 : ℝ) := by rfl
@[simp] theorem spdExpMatrix_zero : spdExpMatrix M₀ 0 = (M₀ : Matrix n n ℝ) := by
  rw [spdExpMatrix_def, Matrix.mul_zero, Matrix.zero_mul, NormedSpace.exp_zero, Matrix.mul_one,
    ← Matrix.PosDefMatrix.coe_sqrt, M₀.sqrt_mul_sqrt]
private lemma posDef_spdExpMatrix {Ξ : Matrix n n ℝ} (hΞ : Ξ.IsSymm) :
    (spdExpMatrix M₀ Ξ).PosDef := by
  open scoped Matrix.Norms.L2Operator in
  rw [spdExpMatrix_def]
  have hInv : ((M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))).PosDef := M₀.invSqrt.prop
  have hInvT : ((M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))ᵀ =
      (M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hInv.1.eq
  have hArg : ((M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * Ξ *
      (M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, hInvT,
      hΞ.eq, Matrix.mul_assoc]
  have hHalf : ((M₀ : Matrix n n ℝ) ^ (1 / 2 : ℝ)).PosDef := M₀.sqrt.prop
  simpa only [← conjTranspose_eq_transpose_of_trivial, hHalf.1.eq] using
    hArg.posDef_exp.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hHalf.isUnit)
/-- Riemannian exponential map `Exp_{M₀}(Ξ) ∈ PosDefMatrix n` on the SPD manifold. -/
noncomputable def spdExpMap (Ξ : Matrix n n ℝ) (hΞ : Ξ.IsSymm) : Matrix.PosDefMatrix n :=
  ⟨spdExpMatrix M₀ Ξ, posDef_spdExpMatrix M₀ hΞ⟩
@[simp] theorem coe_spdExpMap (Ξ : Matrix n n ℝ) (hΞ : Ξ.IsSymm) :
    ((spdExpMap M₀ Ξ hΞ : Matrix.PosDefMatrix n) : Matrix n n ℝ) = spdExpMatrix M₀ Ξ := by rfl
@[simp] theorem spdExpMap_zero (h₀ : (0 : Matrix n n ℝ).IsSymm) : spdExpMap M₀ 0 h₀ = M₀ := by
  ext : 1; simp
section GeoHNNMap
variable {Q : Type*} (netM : Q → Matrix n n ℝ) (hSymm : ∀ q, (netM q).IsSymm)
/-- GeoHNN inverse inertia map `q ↦ M(q)⁻¹ = Exp_{M₀}(N_M(q)) ∈ PosDefMatrix n`. -/
noncomputable def geoHNNInverseInertia (q : Q) : Matrix.PosDefMatrix n :=
  spdExpMap M₀ (netM q) (hSymm q)
theorem geoHNNInverseInertia_def :
    geoHNNInverseInertia M₀ netM hSymm = fun q ↦ spdExpMap M₀ (netM q) (hSymm q) := by rfl
@[simp] theorem geoHNNInverseInertia_apply (q : Q) :
    geoHNNInverseInertia M₀ netM hSymm q = spdExpMap M₀ (netM q) (hSymm q) := by rfl
/-- GeoHNN separable mechanical Hamiltonian `H(q, p) = ½ pᵀ M(q)⁻¹ p + V(q)`. -/
noncomputable def geoHNNHamiltonian (netV : Q → ℝ) (q : Q) (p : n → ℝ) : ℝ :=
  (2⁻¹ : ℝ) * dotProduct p ((geoHNNInverseInertia M₀ netM hSymm q : Matrix n n ℝ).mulVec p) +
    netV q
theorem geoHNNHamiltonian_def (netV : Q → ℝ) : geoHNNHamiltonian M₀ netM hSymm netV = fun q p ↦
    (2⁻¹ : ℝ) * dotProduct p ((geoHNNInverseInertia M₀ netM hSymm q : Matrix n n ℝ).mulVec p) +
      netV q := by rfl
@[simp] theorem geoHNNHamiltonian_apply (netV : Q → ℝ) (q : Q) (p : n → ℝ) :
    geoHNNHamiltonian M₀ netM hSymm netV q p =
      (2⁻¹ : ℝ) * dotProduct p ((spdExpMatrix M₀ (netM q)).mulVec p) + netV q := by rfl
end GeoHNNMap
end SPDExp
section CotangentGeoHNN
variable {d : ℕ} (M₀ : Matrix.PosDefMatrix (Fin d))
  (netM : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (hSymm : ∀ q, (netM q).IsSymm) (netV : EuclideanSpace ℝ (Fin d) → ℝ)
/-- Canonical Euclidean cotangent-bundle GeoHNN Hamiltonian on `T*ℝ^d`. -/
noncomputable def geoHNNCotangentHamiltonian
    (z : TauCeti.CotangentBundle (𝓡 d) (EuclideanSpace ℝ (Fin d))) : ℝ :=
  geoHNNHamiltonian M₀ netM hSymm netV z.proj (fun i ↦ z.snd (EuclideanSpace.single i (1 : ℝ)))
theorem geoHNNCotangentHamiltonian_def : geoHNNCotangentHamiltonian M₀ netM hSymm netV =
    fun z ↦ geoHNNHamiltonian M₀ netM hSymm netV z.proj
      (fun i ↦ z.snd (EuclideanSpace.single i (1 : ℝ))) := by rfl
@[simp] theorem geoHNNCotangentHamiltonian_apply
    (z : TauCeti.CotangentBundle (𝓡 d) (EuclideanSpace ℝ (Fin d))) :
    geoHNNCotangentHamiltonian M₀ netM hSymm netV z = (2⁻¹ : ℝ) *
      dotProduct (fun i ↦ z.snd (EuclideanSpace.single i (1 : ℝ)))
        ((spdExpMatrix M₀ (netM z.proj)).mulVec
          (fun i ↦ z.snd (EuclideanSpace.single i (1 : ℝ)))) + netV z.proj := by rfl
end CotangentGeoHNN
end SPDAndGeoHNN

section SMG
/-- Reduced Hamiltonian `Ȟ = φ* H = H ∘ φ` on the reduced phase space `H_red`. -/
def smgReducedHamiltonian {H_red H_full : Type*} (φ : H_red → H_full) (H : H_full → ℝ) :
    H_red → ℝ := H ∘ φ
theorem smgReducedHamiltonian_def {H_red H_full : Type*} (φ : H_red → H_full) (H : H_full → ℝ) :
    smgReducedHamiltonian φ H = H ∘ φ := by rfl
@[simp] theorem smgReducedHamiltonian_apply {H_red H_full : Type*} (φ : H_red → H_full)
    (H : H_full → ℝ) (h_red : H_red) : smgReducedHamiltonian φ H h_red = H (φ h_red) := by rfl
variable {E_red : Type*} [NormedAddCommGroup E_red] [NormedSpace ℝ E_red]
  {M_red : Type*} [TopologicalSpace M_red] (J : ModelWithCorners ℝ E_red M_red)
  {H_red : Type*} [TopologicalSpace H_red] [ChartedSpace M_red H_red] [IsManifold J ∞ H_red]
  {E_full : Type*} [NormedAddCommGroup E_full] [NormedSpace ℝ E_full]
  {M_full : Type*} [TopologicalSpace M_full] (I : ModelWithCorners ℝ E_full M_full)
  {H_full : Type*} [TopologicalSpace H_full] [ChartedSpace M_full H_full] [IsManifold I ∞ H_full]
section SMGFiberAndROM
variable (φ : H_red → H_full) (ω₀ : TauCeti.SmoothTwoForm I H_full)
/-- Symplectic Manifold Galerkin fiberwise reduction `♯_{φ* ω₀} ∘ dφ*|_{ȟ} ∘ ♭_{ω₀}`. -/
noncomputable def smgFiberMapAt (hφ : ContMDiff J I ∞ φ) (h_red : H_red) :
    TangentSpace I (φ h_red) →L[ℝ] TangentSpace J h_red :=
  (TauCeti.SmoothTwoForm.flat (TauCeti.SmoothForm.mpullback φ hφ ω₀) h_red).inverse.comp
    ((cotangentPullbackAt J I φ h_red).comp (ω₀.flat (φ h_red)))
theorem smgFiberMapAt_def (hφ : ContMDiff J I ∞ φ) : smgFiberMapAt J I φ ω₀ hφ = fun h_red ↦
    (TauCeti.SmoothTwoForm.flat (TauCeti.SmoothForm.mpullback φ hφ ω₀) h_red).inverse.comp
      ((cotangentPullbackAt J I φ h_red).comp (ω₀.flat (φ h_red))) := by rfl
theorem smgFiberMapAt_eq_comp (hφ : ContMDiff J I ∞ φ) (h_red : H_red) :
    smgFiberMapAt J I φ ω₀ hφ h_red =
      (TauCeti.SmoothTwoForm.flat (TauCeti.SmoothForm.mpullback φ hφ ω₀) h_red).inverse.comp
        ((cotangentPullbackAt J I φ h_red).comp (ω₀.flat (φ h_red))) := by rfl
@[simp] theorem smgFiberMapAt_apply (hφ : ContMDiff J I ∞ φ) (h_red : H_red)
    (v : TangentSpace I (φ h_red)) : smgFiberMapAt J I φ ω₀ hφ h_red v =
      (TauCeti.SmoothTwoForm.flat (TauCeti.SmoothForm.mpullback φ hφ ω₀) h_red).inverse
        ((ω₀.flat (φ h_red) v).comp (mfderiv J I φ h_red)) := by rfl
/-- SMG reduced-order vector field `X̌_SMG|_{ȟ} = R_SMG|_{φ(ȟ)}(X_H|_{φ(ȟ)})`. -/
noncomputable def smgROMVectorField (H : H_full → ℝ) (hφ : ContMDiff J I ∞ φ) (h_red : H_red) :
    TangentSpace J h_red :=
  smgFiberMapAt J I φ ω₀ hφ h_red (ω₀.hamiltonianVectorField H (φ h_red))
theorem smgROMVectorField_def (H : H_full → ℝ) (hφ : ContMDiff J I ∞ φ) :
    smgROMVectorField J I φ ω₀ H hφ = fun h_red ↦
      smgFiberMapAt J I φ ω₀ hφ h_red (ω₀.hamiltonianVectorField H (φ h_red)) := by rfl
theorem smgROMVectorField_eq_smgFiberMapAt (H : H_full → ℝ) (hφ : ContMDiff J I ∞ φ)
    (h_red : H_red) : smgROMVectorField J I φ ω₀ H hφ h_red =
      smgFiberMapAt J I φ ω₀ hφ h_red (ω₀.hamiltonianVectorField H (φ h_red)) := by rfl
@[simp] theorem smgROMVectorField_apply (H : H_full → ℝ) (hφ : ContMDiff J I ∞ φ)
    (h_red : H_red) : smgROMVectorField J I φ ω₀ H hφ h_red =
      (TauCeti.SmoothTwoForm.flat (TauCeti.SmoothForm.mpullback φ hφ ω₀) h_red).inverse
        ((ω₀.flat (φ h_red) (ω₀.hamiltonianVectorField H (φ h_red))).comp
          (mfderiv J I φ h_red)) := by rfl
end SMGFiberAndROM
section SMGImageMap
variable {φ : H_red → H_full} (hinj : Function.Injective φ)
  (ω₀ : TauCeti.SmoothTwoForm I H_full) (hφ : ContMDiff J I ∞ φ)
/-- Symplectic Manifold Galerkin (SMG) bundle map `R_SMG : E_{φ(H_red)} → TH_red`. -/
noncomputable def smgMapOnImage (z : ambientImageTangentSubbundle I φ) : TangentBundle J H_red :=
  let h_red := imagePointReduction hinj ⟨z.1.proj, mem_ambientImageTangentSubbundle_iff.mp z.2⟩
  TotalSpace.mk' E_red h_red (smgFiberMapAt J I φ ω₀ hφ h_red z.1.snd)
theorem smgMapOnImage_def : smgMapOnImage J I hinj ω₀ hφ = fun z ↦
    let h_red := imagePointReduction hinj ⟨z.1.proj, mem_ambientImageTangentSubbundle_iff.mp z.2⟩
    TotalSpace.mk' E_red h_red (smgFiberMapAt J I φ ω₀ hφ h_red z.1.snd) := by rfl
theorem smgMapOnImage_apply (z : ambientImageTangentSubbundle I φ) :
    smgMapOnImage J I hinj ω₀ hφ z =
      let h_red := imagePointReduction hinj
        ⟨z.1.proj, mem_ambientImageTangentSubbundle_iff.mp z.2⟩
      TotalSpace.mk' E_red h_red (smgFiberMapAt J I φ ω₀ hφ h_red z.1.snd) := by rfl
@[simp] theorem smgMapOnImage_proj (z : ambientImageTangentSubbundle I φ) :
    (smgMapOnImage J I hinj ω₀ hφ z).proj =
      imagePointReduction hinj ⟨z.1.proj, mem_ambientImageTangentSubbundle_iff.mp z.2⟩ := by rfl
@[simp] theorem smgMapOnImage_snd (z : ambientImageTangentSubbundle I φ) :
    (smgMapOnImage J I hinj ω₀ hφ z).snd = smgFiberMapAt J I φ ω₀ hφ
      (imagePointReduction hinj ⟨z.1.proj, mem_ambientImageTangentSubbundle_iff.mp z.2⟩)
      z.1.snd := by rfl
end SMGImageMap
end SMG

section BiorthogonalAutoencoder
/-- Biorthogonal matrix manifold `ℬ_{n_out, n_in} = {(Φ, Ψ) | Ψᵀ Φ = I}`. -/
def biorthogonalManifold (n_out n_in : ℕ) :
    Set (Matrix (Fin n_out) (Fin n_in) ℝ × Matrix (Fin n_out) (Fin n_in) ℝ) :=
  {P | P.2ᵀ * P.1 = 1}
theorem biorthogonalManifold_def (n_out n_in : ℕ) : biorthogonalManifold n_out n_in =
    {P : Matrix (Fin n_out) (Fin n_in) ℝ × Matrix (Fin n_out) (Fin n_in) ℝ | P.2ᵀ * P.1 = 1} := by
  rfl
@[simp] theorem mem_biorthogonalManifold_iff {n_out n_in : ℕ}
    {P : Matrix (Fin n_out) (Fin n_in) ℝ × Matrix (Fin n_out) (Fin n_in) ℝ} :
    P ∈ biorthogonalManifold n_out n_in ↔ P.2ᵀ * P.1 = 1 := by rfl
/-- Paired encoder-decoder layer with `Ψᵀ Φ = I` and inverse activations `(σPlus, σMinus)`. -/
structure BiorthogonalLayer (n_out n_in : ℕ) where
  /-- Decoder weight matrix `Φ ∈ ℝ^{n_out × n_in}`. -/
  Φ : Matrix (Fin n_out) (Fin n_in) ℝ
  /-- Encoder weight matrix `Ψ ∈ ℝ^{n_out × n_in}`. -/
  Ψ : Matrix (Fin n_out) (Fin n_in) ℝ
  /-- Bias vector `b ∈ ℝ^{n_out}`. -/
  bias : EuclideanSpace ℝ (Fin n_out)
  /-- Smooth forward decoder activation `σ⁺ : ℝ^{n_in} → ℝ^{n_in}`. -/
  σPlus : EuclideanSpace ℝ (Fin n_in) → EuclideanSpace ℝ (Fin n_in)
  /-- Smooth inverse encoder activation `σ⁻ : ℝ^{n_in} → ℝ^{n_in}`. -/
  σMinus : EuclideanSpace ℝ (Fin n_in) → EuclideanSpace ℝ (Fin n_in)
  /-- Biorthogonality constraint `Ψᵀ Φ = I`. -/
  biorthogonal : (Φ, Ψ) ∈ biorthogonalManifold n_out n_in
  /-- Smoothness of `σ⁺`. -/
  smooth_σPlus : ContDiff ℝ ∞ σPlus
  /-- Smoothness of `σ⁻`. -/
  smooth_σMinus : ContDiff ℝ ∞ σMinus
  /-- Left-inverse relation `σ⁻ ∘ σ⁺ = id`. -/
  leftInverse_σ : Function.LeftInverse σMinus σPlus
  /-- Right-inverse relation `σ⁺ ∘ σ⁻ = id`. -/
  rightInverse_σ : Function.RightInverse σMinus σPlus
section LayerOps
variable {n_out n_in : ℕ} (L : BiorthogonalLayer n_out n_in)
/-- Single-layer encoder map `ρ(h) = σ⁻(Ψᵀ(h - b))` of a constrained biorthogonal layer. -/
noncomputable def BiorthogonalLayer.encode (h : EuclideanSpace ℝ (Fin n_out)) :
    EuclideanSpace ℝ (Fin n_in) := L.σMinus (Matrix.toEuclideanLin L.Ψᵀ (h - L.bias))
theorem BiorthogonalLayer.encode_def :
    L.encode = fun h ↦ L.σMinus (Matrix.toEuclideanLin L.Ψᵀ (h - L.bias)) := by rfl
@[simp] theorem BiorthogonalLayer.encode_apply (h : EuclideanSpace ℝ (Fin n_out)) :
    L.encode h = L.σMinus (Matrix.toEuclideanLin L.Ψᵀ (h - L.bias)) := by rfl
/-- Single-layer decoder map `φ(ĥ) = Φ σ⁺(ĥ) + b` of a constrained biorthogonal layer. -/
noncomputable def BiorthogonalLayer.decode (h_hat : EuclideanSpace ℝ (Fin n_in)) :
    EuclideanSpace ℝ (Fin n_out) := Matrix.toEuclideanLin L.Φ (L.σPlus h_hat) + L.bias
theorem BiorthogonalLayer.decode_def :
    L.decode = fun h_hat ↦ Matrix.toEuclideanLin L.Φ (L.σPlus h_hat) + L.bias := by rfl
@[simp] theorem BiorthogonalLayer.decode_apply (h_hat : EuclideanSpace ℝ (Fin n_in)) :
    L.decode h_hat = Matrix.toEuclideanLin L.Φ (L.σPlus h_hat) + L.bias := by rfl
end LayerOps
/-- Multi-layer constrained biorthogonal autoencoder between `ℝ^{d_in}` and `ℝ^{d_out}`. -/
inductive BiorthogonalAutoencoder : ℕ → ℕ → Type where
  /-- Zero-layer identity autoencoder on `ℝ^d`. -/
  | nil (d : ℕ) : BiorthogonalAutoencoder d d
  /-- Prepend an inner biorthogonal layer before an outer stack. -/
  | cons {d_in d_mid d_out : ℕ} (first : BiorthogonalLayer d_mid d_in)
      (rest : BiorthogonalAutoencoder d_mid d_out) : BiorthogonalAutoencoder d_in d_out
/-- Multi-layer decoder `φ_AE : ℝ^{d_red} → ℝ^{d_full}` of a biorthogonal autoencoder. -/
noncomputable def BiorthogonalAutoencoder.decode : {d_red d_full : ℕ} →
    BiorthogonalAutoencoder d_red d_full → EuclideanSpace ℝ (Fin d_red) →
      EuclideanSpace ℝ (Fin d_full)
  | _, _, .nil _ => fun x ↦ x
  | _, _, .cons first rest => fun x ↦ rest.decode (first.decode x)
/-- Multi-layer encoder `ρ_AE : ℝ^{d_full} → ℝ^{d_red}` of a biorthogonal autoencoder. -/
noncomputable def BiorthogonalAutoencoder.encode : {d_red d_full : ℕ} →
    BiorthogonalAutoencoder d_red d_full → EuclideanSpace ℝ (Fin d_full) →
      EuclideanSpace ℝ (Fin d_red)
  | _, _, .nil _ => fun y ↦ y
  | _, _, .cons first rest => fun y ↦ first.encode (rest.encode y)
section AutoencoderSimp
variable {d_in d_mid d_out : ℕ} (first : BiorthogonalLayer d_mid d_in)
  (rest : BiorthogonalAutoencoder d_mid d_out)
theorem BiorthogonalAutoencoder.decode_nil_def (d : ℕ) :
    (BiorthogonalAutoencoder.nil d).decode = id := by rfl
theorem BiorthogonalAutoencoder.decode_cons_def :
    (BiorthogonalAutoencoder.cons first rest).decode = rest.decode ∘ first.decode := by rfl
@[simp] theorem BiorthogonalAutoencoder.decode_nil (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (BiorthogonalAutoencoder.nil d).decode x = x := by rfl
@[simp] theorem BiorthogonalAutoencoder.decode_cons (x : EuclideanSpace ℝ (Fin d_in)) :
    (BiorthogonalAutoencoder.cons first rest).decode x = rest.decode (first.decode x) := by rfl
theorem BiorthogonalAutoencoder.encode_nil_def (d : ℕ) :
    (BiorthogonalAutoencoder.nil d).encode = id := by rfl
theorem BiorthogonalAutoencoder.encode_cons_def :
    (BiorthogonalAutoencoder.cons first rest).encode = first.encode ∘ rest.encode := by rfl
@[simp] theorem BiorthogonalAutoencoder.encode_nil (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    (BiorthogonalAutoencoder.nil d).encode y = y := by rfl
@[simp] theorem BiorthogonalAutoencoder.encode_cons (y : EuclideanSpace ℝ (Fin d_out)) :
    (BiorthogonalAutoencoder.cons first rest).encode y = first.encode (rest.encode y) := by rfl
end AutoencoderSimp
end BiorthogonalAutoencoder

end Papers.arxiv_2507_15678
