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

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.Riemannian.IsometryLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The Harmonic–Divgrad PDE System and Riemannian Covering Pullbacks

This module formalizes Definition 3.1 (`\label{def}`, `\label{C1a}`, `\label{C1b}`,
`main.tex:125–151`), the Riemannian Levi-Civita specialization, and the covering / local-isometry
pullback reduction in Theorem 3.2 (`main.tex:398–463`) of Federico Manzoni, *"On the solution of
the harmonic-divgrad PDEs system"* (`arXiv:2501.07506v2`), under standard Lean axioms:

1. **Pseudo-Riemannian harmonic–divgrad system (`IsHarmonicDivGradSolution`)**:
   On any smooth manifold `M` equipped with a smooth symmetric nondegenerate metric
   `g : ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary signature and a smooth
   connection `cov` on `TM`, we define the metric gradient `metricGradient`, the scalar connection
   Laplacian `metricLaplaceScalar`, the vector connection Laplacian `metricLaplaceVec` (`tr_g ∇²`),
   and the coupled harmonic–divgrad PDE system
   `[-k₁ + Δ] f - 2 ∇ⁱ hᵢ = 0` and `[-k₂ + Δ] hᵢ + 2 ∇ᵢ f = 0`.
2. **Riemannian specialization (`IsRiemannianHarmonicDivGradSolution`) and bridge**:
   For `g = ContMDiffNondegenerateMetric.ofRiemannianBundle I M` and
   `cov = leviCivitaConnection I M`, `metricLaplaceScalar` agrees with
   `TauCeti.Manifold.laplaceBeltrami`, `divVec` agrees with `TauCeti.Manifold.divergence`, and
   `metricLaplaceVec` equals `-cov.roughLaplacian cov` (since `roughLaplacian = -tr_g ∇²`),
   establishing exact equivalence of the general pseudo-Riemannian definition and the Riemannian
   formulation.
3. **Naturality under local Riemannian isometries and Riemannian covering descent**:
   Pulling back `(f, X)` along a local Riemannian isometry `proj : M̃ → M` intertwines
   `secondCovariantDerivative`, `roughLaplacian`, `mgradient`, `divergence`, and `laplaceBeltrami`,
   preserving solutions of the harmonic–divgrad system and descending triviality along surjective
   covering maps (`main.tex:398–463`).

## Main declarations

- `Papers.«arxiv-2501.07506».metricGradient`, `metricLaplaceScalar`, `metricLaplaceVec`,
  `Papers.«arxiv-2501.07506».IsHarmonicDivGradSolution`, `isHarmonicDivGradSolution_iff`:
  pseudo-Riemannian harmonic–divgrad operators and PDE system (Definition 3.1).
- `Papers.«arxiv-2501.07506».IsRiemannianHarmonicDivGradSolution`,
  `Papers.«arxiv-2501.07506».isHarmonicDivGradSolution_ofRiemannianBundle_iff`:
  Riemannian harmonic–divgrad system and exact pseudo-Riemannian equivalence.
- `Papers.«arxiv-2501.07506».mfderiv_secondCovariantDerivative_mpullback`,
  `Papers.«arxiv-2501.07506».mfderiv_roughLaplacian_mpullback`,
  `Papers.«arxiv-2501.07506».roughLaplacian_mpullback`,
  `IsRiemannianHarmonicDivGradSolution.pullback_of_isLocalRiemannianIsometry`,
  `IsRiemannianHarmonicDivGradSolution.eq_zero_of_surjective`,
  `Papers.«arxiv-2501.07506».contMDiff_roughLaplacian`:
  pullback invariance, covering descent, and smooth regularity of the rough Laplacian.

## Source correspondence

- `main.tex` (`arXiv:2501.07506v2`):
  - Definition 3.1 (`main.tex:125–151`, `\label{def}`, `\label{C1a}`, `\label{C1b}`):
    `IsHarmonicDivGradSolution`, `IsRiemannianHarmonicDivGradSolution`,
    `isHarmonicDivGradSolution_ofRiemannianBundle_iff`.
  - Theorem 3.2 covering pullback reduction (`main.tex:398–463`):
    `IsRiemannianHarmonicDivGradSolution.pullback_of_isLocalRiemannianIsometry`,
    `IsRiemannianHarmonicDivGradSolution.eq_zero_of_surjective`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_07506

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
  TauCeti.Manifold VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

/-! ### 1. Pseudo-Riemannian Operators and the Harmonic–Divgrad System -/

section PseudoRiemannianSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
/-- The **metric gradient** `∇♯ f` of `f : M → ℝ` with respect to a smooth symmetric nondegenerate
metric `g`, obtained by raising the differential `df` via `g.sharp`. -/
def metricGradient (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ) (x : M) :
    TangentSpace I x :=
  g.sharp x (mvfderiv I f x).toLinearMap

omit [T2Space M] in
theorem metricGradient_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) :
    metricGradient g f x = g.sharp x (mvfderiv I f x).toLinearMap := by
  rfl

omit [T2Space M] in
@[simp, grind =]
theorem apply_metricGradient (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    g x (metricGradient g f x) v = mvfderiv I f x v := by
  rw [metricGradient_def, g.apply_sharp_apply]
  rfl

omit [T2Space M] in
@[simp]
theorem metricGradient_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    metricGradient g (0 : M → ℝ) x = 0 := by
  have h0 : mvfderiv I (0 : M → ℝ) x = 0 := mvfderiv_const (I := I) (c := (0 : ℝ))
  rw [metricGradient_def, h0, ContinuousLinearMap.toLinearMap_zero, map_zero]

omit [T2Space M] in
/-- The **scalar connection Laplacian** `Δ_{g,∇} f = div_∇(grad_g f)` on `(M, g, ∇)`. -/
def metricLaplaceScalar (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (x : M) : ℝ :=
  divVec cov (metricGradient g f) x

omit [T2Space M] in
theorem metricLaplaceScalar_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (x : M) :
    metricLaplaceScalar g cov f x = divVec cov (metricGradient g f) x := by
  rfl

/-- The **vector connection Laplacian** `(Δ_{g,∇} X)(x) = g^{jk} (∇² X)_x(e_j, e_k)` on `(M, g, ∇)`,
contracting the second covariant derivative `∇² X` against `g` via `metricContract` (with analyst
sign `+tr_g ∇²`). -/
def metricLaplaceVec (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  (g x).toBilinForm.metricContract (g.nondegenerate x) (cov.secondCovariantDerivative cov X x)

theorem metricLaplaceVec_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (X : Π x : M, TangentSpace I x) (x : M) :
    metricLaplaceVec g cov X x =
      (g x).toBilinForm.metricContract (g.nondegenerate x)
        (cov.secondCovariantDerivative cov X x) := by
  rfl

@[simp]
theorem metricLaplaceVec_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    metricLaplaceVec g cov (0 : Π y : M, TangentSpace I y) x = 0 := by
  rw [metricLaplaceVec_def, cov.secondCovariantDerivative_zero cov x,
    LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ _ _
      (Module.finBasis ℝ (TangentSpace I x))]
  simp

/-- **Harmonic–divgrad PDE system on a pseudo-Riemannian manifold**:
For a smooth symmetric nondegenerate metric `g`, a smooth connection `cov` on `TM`, parameters
`k₁, k₂ : ℝ`, a smooth scalar function `f : M → ℝ`, and a smooth vector field `X`, `(f, X)`
solves the harmonic–divgrad equations if at every `x : M`:
- `(-k₁ * f x + metricLaplaceScalar g cov f x) - 2 * divVec cov X x = 0`,
- `(-k₂ • X x + metricLaplaceVec g cov X x) + (2 : ℝ) • metricGradient g f x = 0`. -/
structure IsHarmonicDivGradSolution (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (k₁ k₂ : ℝ) (f : M → ℝ) (X : Π x : M, TangentSpace I x) : Prop where
  /-- Smoothness of the scalar unknown `f`. -/
  contMDiff_scalar : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Smoothness of the vector unknown `X`. -/
  contMDiff_vec : CMDiff ∞ (T% X)
  /-- Scalar harmonic–divgrad equation: `[-k₁ + Δ] f - 2 div X = 0`. -/
  scalar_eq (x : M) : (-k₁ * f x + metricLaplaceScalar g cov f x) - 2 * divVec cov X x = 0
  /-- Vector harmonic–divgrad equation: `[-k₂ + Δ] X + 2 grad f = 0`. -/
  vec_eq (x : M) : (-k₂ • X x + metricLaplaceVec g cov X x) + (2 : ℝ) • metricGradient g f x = 0

@[simp, grind =]
theorem isHarmonicDivGradSolution_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (k₁ k₂ : ℝ) (f : M → ℝ) (X : Π x : M, TangentSpace I x) :
    IsHarmonicDivGradSolution g cov k₁ k₂ f X ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ CMDiff ∞ (T% X) ∧
        (∀ x : M, (-k₁ * f x + metricLaplaceScalar g cov f x) - 2 * divVec cov X x = 0) ∧
        (∀ x : M, (-k₂ • X x + metricLaplaceVec g cov X x) + (2 : ℝ) • metricGradient g f x = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- `(f = 0, X = 0)` is always a trivial solution of `IsHarmonicDivGradSolution`. -/
theorem isHarmonicDivGradSolution_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (k₁ k₂ : ℝ) :
    IsHarmonicDivGradSolution g cov k₁ k₂ 0 0 where
  contMDiff_scalar := contMDiff_const
  contMDiff_vec := contMDiff_zeroSection ℝ (TangentSpace I)
  scalar_eq x := by
    have hgrad : metricGradient g (0 : M → ℝ) = 0 := funext (metricGradient_zero g)
    simp [metricLaplaceScalar_def, hgrad]
  vec_eq x := by simp

end PseudoRiemannianSystem

/-! ### 2. Riemannian Specialization and Bridge to `laplaceBeltrami` & `roughLaplacian` -/

section RiemannianBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Riemannian harmonic–divgrad PDE system**: harmonic–divgrad equations on a smooth Riemannian
manifold `(M, g)` with its Levi-Civita connection `∇`, written directly in terms of
`TauCeti.Manifold.laplaceBeltrami`, `TauCeti.Manifold.divergence`, `TauCeti.Manifold.mgradient`,
and `CovariantDerivative.roughLaplacian` (recalling `roughLaplacian = -tr_g ∇²`, so `+Δ X =
-roughLaplacian X`):
- `(-k₁ * f x + laplaceBeltrami I f x) - 2 * divergence I X x = 0`,
- `(-k₂ • X x - (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x)
    + (2 : ℝ) • mgradient I f x = 0`. -/
structure IsRiemannianHarmonicDivGradSolution
    (k₁ k₂ : ℝ) (f : M → ℝ) (X : Π x : M, TangentSpace I x) : Prop where
  /-- Smoothness of the scalar unknown `f`. -/
  contMDiff_scalar : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Smoothness of the vector-field unknown `X`. -/
  contMDiff_vec : CMDiff ∞ (T% X)
  /-- Scalar harmonic–divgrad equation: `[-k₁ + Δ] f - 2 div X = 0`. -/
  scalar_eq (x : M) : (-k₁ * f x + laplaceBeltrami I f x) - 2 * divergence I X x = 0
  /-- Vector harmonic–divgrad equation: `[-k₂ + Δ_vec] X + 2 grad f = 0`, with
  `Δ_vec = -roughLaplacian`. -/
  vec_eq (x : M) :
    (-k₂ • X x - (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x) +
      (2 : ℝ) • mgradient I f x = 0

variable {I}

@[simp, grind =]
theorem isRiemannianHarmonicDivGradSolution_iff
    (k₁ k₂ : ℝ) (f : M → ℝ) (X : Π x : M, TangentSpace I x) :
    IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ CMDiff ∞ (T% X) ∧
        (∀ x : M, (-k₁ * f x + laplaceBeltrami I f x) - 2 * divergence I X x = 0) ∧
        (∀ x : M,
          (-k₂ • X x - (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x) +
            (2 : ℝ) • mgradient I f x = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- `(f = 0, X = 0)` is always a solution of `IsRiemannianHarmonicDivGradSolution`. -/
theorem isRiemannianHarmonicDivGradSolution_zero (k₁ k₂ : ℝ) :
    IsRiemannianHarmonicDivGradSolution I (M := M) k₁ k₂ 0 0 where
  contMDiff_scalar := contMDiff_const
  contMDiff_vec := contMDiff_zeroSection ℝ (TangentSpace I)
  scalar_eq x := by
    have hm : mgradient I (0 : M → ℝ) = 0 := by
      funext y; apply ext_inner_right ℝ; intro v; rw [inner_mgradient, Pi.zero_apply,
        inner_zero_left]
      have h0 : mvfderiv I (0 : M → ℝ) y = 0 := mvfderiv_const (I := I) (c := (0 : ℝ))
      rw [h0]; rfl
    have hlap : laplaceBeltrami I (0 : M → ℝ) x = 0 := by
      rw [laplaceBeltrami_def, hm, divergence_zero]
    simp [hlap]
  vec_eq x := by
    have hm : mgradient I (0 : M → ℝ) x = 0 := by
      apply ext_inner_right ℝ; intro v; rw [inner_mgradient, inner_zero_left]
      have h0 : mvfderiv I (0 : M → ℝ) x = 0 := mvfderiv_const (I := I) (c := (0 : ℝ))
      rw [h0]; rfl
    simp [hm]

omit [T2Space M] in
/-- For the bundled Riemannian metric `ofRiemannianBundle I M`, `metricGradient` equals
`mgradient I`. -/
@[simp]
theorem metricGradient_ofRiemannianBundle (f : M → ℝ) (x : M) :
    metricGradient (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) f x =
      mgradient I f x := by
  apply ext_inner_right ℝ
  intro v
  rw [← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M x,
    apply_metricGradient, inner_mgradient]

omit [T2Space M] in
/-- For `leviCivitaConnection I M`, `divVec` equals `divergence I`. -/
theorem divVec_leviCivitaConnection (X : Π x : M, TangentSpace I x) (x : M) :
    divVec (leviCivitaConnection I M) X x = divergence I X x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [divVec_def, divergence_eq_sum_inner I X x b,
    LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, real_inner_comm]
  rfl

omit [T2Space M] in
/-- For `ofRiemannianBundle I M` and `leviCivitaConnection I M`, `metricLaplaceScalar` equals
`laplaceBeltrami I`. -/
@[simp]
theorem metricLaplaceScalar_ofRiemannianBundle (f : M → ℝ) (x : M) :
    metricLaplaceScalar (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
        (leviCivitaConnection I M) f x =
      laplaceBeltrami I f x := by
  have hgrad : metricGradient (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) f =
      mgradient I f :=
    funext (metricGradient_ofRiemannianBundle f)
  rw [metricLaplaceScalar_def, hgrad, divVec_leviCivitaConnection, laplaceBeltrami_def]

/-- For `ofRiemannianBundle I M` and `leviCivitaConnection I M`, `metricLaplaceVec` equals the
negative rough Laplacian `-(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M)`. -/
@[simp]
theorem metricLaplaceVec_ofRiemannianBundle (X : Π x : M, TangentSpace I x) (x : M) :
    metricLaplaceVec (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
        (leviCivitaConnection I M) X x =
      -(leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X x := by
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [metricLaplaceVec_def,
    LinearMap.BilinForm.metricContract_eq_sum_pseudoOrthonormal (g x).toBilinForm
      (g.nondegenerate x) _ b.toBasis (fun _ ↦ 1) (fun _ ↦ one_pow 2) (fun i j ↦ by
        simp only [ContinuousLinearMap.toBilinForm_apply, g,
          ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, OrthonormalBasis.coe_toBasis]
        exact orthonormal_iff_ite.mp b.orthonormal i j),
    (leviCivitaConnection I M).roughLaplacian_eq_sum (leviCivitaConnection I M) X x b, neg_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_smul]; rfl

/-- **Exact equivalence of the pseudo-Riemannian and Riemannian harmonic–divgrad definitions** when
`g = ContMDiffNondegenerateMetric.ofRiemannianBundle I M` and `cov = leviCivitaConnection I M`. -/
theorem isHarmonicDivGradSolution_ofRiemannianBundle_iff
    (k₁ k₂ : ℝ) (f : M → ℝ) (X : Π x : M, TangentSpace I x) :
    IsHarmonicDivGradSolution (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
        (leviCivitaConnection I M) k₁ k₂ f X ↔
      IsRiemannianHarmonicDivGradSolution I k₁ k₂ f X := by
  simp only [isHarmonicDivGradSolution_iff, isRiemannianHarmonicDivGradSolution_iff,
    metricLaplaceScalar_ofRiemannianBundle, divVec_leviCivitaConnection,
    metricLaplaceVec_ofRiemannianBundle, metricGradient_ofRiemannianBundle, sub_eq_add_neg]

/-- Smoothness of `CovariantDerivative.roughLaplacian` on smooth vector fields. -/
theorem contMDiff_roughLaplacian {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M) X)) := by
  let cov := leviCivitaConnection I M
  intro x₀
  obtain ⟨U, hU, hx₀, e, he_frame, he_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x₀
  obtain ⟨ρ, -, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hU.mem_nhds hx₀)
  let F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
    fun i ↦ (ρ : M → ℝ) • e i
  have hF (i : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% (F i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρ (he_frame.contMDiffOn i)
  have hterm (i : Fin (Module.finrank ℝ E)) :
      CMDiff ∞ (T% (fun y ↦ cov (fun z ↦ cov X z (F i z)) y (F i y) -
        cov X y (cov (F i) y (F i y)))) :=
    (cov.contMDiff_apply (n := ∞) (hF i) (cov.contMDiff_apply (n := ∞) (hF i) hX)).sub_section
      (cov.contMDiff_apply (n := ∞) (cov.contMDiff_apply (n := ∞) (hF i) (hF i)) hX)
  have hsum : CMDiffAt ∞
      (T% (fun y ↦ -∑ i, (cov (fun z ↦ cov X z (F i z)) y (F i y) -
        cov X y (cov (F i) y (F i y))))) x₀ := by
    have hs : CMDiff ∞ (T% (fun y ↦ ∑ i, (cov (fun z ↦ cov X z (F i z)) y (F i y) -
        cov X y (cov (F i) y (F i y))))) :=
      ContMDiff.sum_section fun i _ ↦ hterm i
    exact hs.neg_section x₀
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx₀, ρ.eventuallyEq_one] with y hy hρy
  simp only [TotalSpace.mk_inj]
  have hFy (i : Fin (Module.finrank ℝ E)) : F i y = e i y := by
    simp [F, hρy]
  let by_ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) :=
    OrthonormalBasis.mk (he_ortho y hy)
      ((he_ortho y hy).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp only [Fintype.card_fin, TauCeti.finrank_tangentSpace])).ge
  rw [cov.roughLaplacian_eq_sum cov X y by_]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb_eq : by_ i = F i y := by simp [by_, OrthonormalBasis.coe_mk, hFy]
  rw [hb_eq, cov.secondCovariantDerivative_apply cov hX y (hF i) (F i y)]

end RiemannianBridge

/-! ### 3. Naturality Under Local Riemannian Isometries and Covering Descent -/

section CoveringPullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- A local Riemannian isometry `proj : M → N` intertwines `secondCovariantDerivative`:
`d(proj)_x ((∇² (proj* X))_x(u, v)) = (∇² X)_{proj(x)}(d(proj)_x u, d(proj)_x v)`. -/
theorem mfderiv_secondCovariantDerivative_mpullback {proj : M → N}
    (hπ : IsLocalRiemannianIsometry I J proj) {X : Π y : N, TangentSpace J y}
    (hX : CMDiff ∞ (T% X)) (x : M) (u v : TangentSpace I x) :
    mfderiv I J proj x
        ((leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
          (mpullback I J proj X) x u v) =
      (leviCivitaConnection J N).secondCovariantDerivative (leviCivitaConnection J N)
        X (proj x) (mfderiv I J proj x u) (mfderiv I J proj x v) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨Y, hY, hYx, hYπ⟩ := hπ.exists_contMDiff_mpullback_apply_eq (x := x) v
  have hπX : CMDiff ∞ (T% (mpullback I J proj X)) := hπ.contMDiff_mpullback hX
  have hπY : CMDiff ∞ (T% (mpullback I J proj Y)) := hπ.contMDiff_mpullback hY
  have hcoveq : (fun z : M ↦ leviCivitaConnection I M (mpullback I J proj X) z
        (mpullback I J proj Y z)) =
      mpullback I J proj (fun y : N ↦ leviCivitaConnection J N X y (Y y)) :=
    funext fun z ↦ hπ.leviCivitaConnection_mpullback_apply_mpullback
      ((hX (proj z)).mdifferentiableAt (by simp))
  have hXY_sm : CMDiff ∞ (T% (fun y : N ↦ leviCivitaConnection J N X y (Y y))) :=
    (leviCivitaConnection J N).contMDiff_apply hY hX
  rw [← hYx,
    (leviCivitaConnection I M).secondCovariantDerivative_apply (leviCivitaConnection I M)
      hπX x hπY u,
    hYx, ← hYπ,
    (leviCivitaConnection J N).secondCovariantDerivative_apply (leviCivitaConnection J N)
      hX (proj x) hY (mfderiv I J proj x u),
    map_sub, hcoveq,
    hπ.mfderiv_leviCivitaConnection_mpullback ((hXY_sm (proj x)).mdifferentiableAt (by simp)) u,
    ← hπ.mfderiv_leviCivitaConnection_mpullback ((hY (proj x)).mdifferentiableAt (by simp)) u,
    ← hπ.mfderiv_leviCivitaConnection_mpullback ((hX (proj x)).mdifferentiableAt (by simp))]

/-- A local Riemannian isometry `proj : M → N` intertwines `roughLaplacian` via `mfderiv`:
`d(proj)_x ((∇*∇ (proj* X))_x) = (∇*∇ X)_{proj(x)}`. -/
theorem mfderiv_roughLaplacian_mpullback {proj : M → N}
    (hπ : IsLocalRiemannianIsometry I J proj) {X : Π y : N, TangentSpace J y}
    (hX : CMDiff ∞ (T% X)) (x : M) :
    mfderiv I J proj x
        ((leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M)
          (mpullback I J proj X) x) =
      (leviCivitaConnection J N).roughLaplacian (leviCivitaConnection J N) X (proj x) := by
  obtain ⟨e, he⟩ := hπ.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).roughLaplacian_eq_sum (leviCivitaConnection I M) _ x b,
    (leviCivitaConnection J N).roughLaplacian_eq_sum (leviCivitaConnection J N) X (proj x)
      (b.map e),
    map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.map_apply, he, mfderiv_secondCovariantDerivative_mpullback hπ hX x]

/-- Pulling back `roughLaplacian X` along a local Riemannian isometry `proj` yields the rough
Laplacian of `mpullback I J proj X`. -/
theorem roughLaplacian_mpullback {proj : M → N}
    (hπ : IsLocalRiemannianIsometry I J proj) {X : Π y : N, TangentSpace J y}
    (hX : CMDiff ∞ (T% X)) (x : M) :
    (leviCivitaConnection I M).roughLaplacian (leviCivitaConnection I M)
        (mpullback I J proj X) x =
      mpullback I J proj
        ((leviCivitaConnection J N).roughLaplacian (leviCivitaConnection J N) X) x :=
  ((hπ.mpullback_apply_eq_iff _ _).2 (mfderiv_roughLaplacian_mpullback hπ hX x).symm).symm

/-- **Local-isometry pullback invariance**:
If `(f, X)` solves `IsRiemannianHarmonicDivGradSolution J k₁ k₂ f X` on `N` and `proj : M → N` is a
local Riemannian isometry, then `(f ∘ proj, mpullback I J proj X)` solves
`IsRiemannianHarmonicDivGradSolution I k₁ k₂ (f ∘ proj) (mpullback I J proj X)` on `M`. -/
theorem IsRiemannianHarmonicDivGradSolution.pullback_of_isLocalRiemannianIsometry
    {proj : M → N} (hπ : IsLocalRiemannianIsometry I J proj) {k₁ k₂ : ℝ}
    {f : N → ℝ} {X : Π y : N, TangentSpace J y}
    (hsol : IsRiemannianHarmonicDivGradSolution J k₁ k₂ f X) :
    IsRiemannianHarmonicDivGradSolution I k₁ k₂ (f ∘ proj) (mpullback I J proj X) where
  contMDiff_scalar := hsol.contMDiff_scalar.comp hπ.contMDiff
  contMDiff_vec := hπ.contMDiff_mpullback hsol.contMDiff_vec
  scalar_eq x := by
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    rw [Function.comp_apply,
      hπ.laplaceBeltrami_comp ((hsol.contMDiff_scalar (proj x)).of_le (by simp)),
      hπ.divergence_mpullback ((hsol.contMDiff_vec (proj x)).mdifferentiableAt (by simp))]
    exact hsol.scalar_eq (proj x)
  vec_eq x := by
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
    apply hπ.mfderiv_injective x
    rw [map_add, map_sub, map_smul, map_smul, map_zero,
      hπ.mfderiv_apply_mpullback, mfderiv_roughLaplacian_mpullback hπ hsol.contMDiff_vec x,
      ← hπ.mpullback_mgradient_comp ((hsol.contMDiff_scalar (proj x)).mdifferentiableAt (by simp)),
      hπ.mfderiv_apply_mpullback]
    exact hsol.vec_eq (proj x)

end CoveringPullback

section CoveringDescent

/-- **Covering descent**:
If `proj : M → N` is a surjective local Riemannian isometry (e.g. a universal Riemannian covering)
and the pulled-back fields `(f ∘ proj, mpullback I J proj X)` vanish identically on `M`, then
`f = 0` and `X = 0` on `N`. -/
theorem IsRiemannianHarmonicDivGradSolution.eq_zero_of_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {proj : M → N} (hπ : IsLocalRiemannianIsometry I J proj) (hsurj : Surjective proj)
    {f : N → ℝ} {X : Π y : N, TangentSpace J y}
    (hf0 : f ∘ proj = 0) (hX0 : mpullback I J proj X = 0) :
    f = 0 ∧ X = 0 := by
  refine ⟨funext fun y ↦ ?_, funext fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    exact congrFun hf0 x
  · obtain ⟨x, rfl⟩ := hsurj y
    have hx : mpullback I J proj X x = 0 := congrFun hX0 x
    simpa [map_zero] using ((hπ.mpullback_apply_eq_iff X 0).1 hx)

end CoveringDescent

end Papers.arxiv_2501_07506

end
