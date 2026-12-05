module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaël Da Costa, Bálint Mucsányi, Philipp
   Hennig, "Geometric Gaussian Approximations of Probability Distributions", arXiv:2507.00616v1,
   https://arxiv.org/abs/2507.00616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Covering.Basic
public import Papers.arxiv_2507_00616.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.Covering.Convex

/-!
# Relationship Between Reparametrised and Riemannian Gaussian Approximations

This module formalizes Section 3 ("Relationship Between the Approximations") of Nathaël Da Costa,
Bálint Mucsányi, and Philipp Hennig, *Geometric Gaussian Approximations of Probability
Distributions* (`arXiv:2507.00616v1`):

* **Part A — Theorem 1 (`\label{thm:reparamga-to-riemannga}`, `main.tex:106-127`)**:
  Given any smooth diffeomorphism $\boldsymbol{\varphi}\colon \mathbb{R}^d \to \mathbb{R}^d$,
  we define the pullback metric $\boldsymbol{\varphi}^{-1*} g_e$ (`pullbackEuclideanMetric`),
  show that $\boldsymbol{\varphi}$ is a Riemannian isometry (`reparamPullbackIsometry`), verify
  that $\boldsymbol{\varphi}^{-1*} g_e$ is flat and geodesically complete, compute its exponential
  map explicitly (`riemannianExpAt_pullbackEuclideanMetric`), establish the commutative diagram of
  isometries (`pullbackExpDiffeomorph`, `pullbackExpIsometry`), and prove `reparamGA_eq_riemannGA`.
* **Part B — Cartan–Hadamard for Complete Flat Metrics on $\mathbb{R}^d$ and Theorem 2
  (`\label{thm:converse}`, `main.tex:132-134`)**:
  For any complete flat smooth Riemannian metric $g$ on $\mathbb{R}^d$ and basepoint
  $\boldsymbol{\mu} \in \mathbb{R}^d$, we prove that the Riemannian exponential map is a global
  local Riemannian isometry (`isLocalRiemannianIsometry_riemannianExp_of_flat`) and a covering map
  (`isCoveringMap_riemannianExp_of_flat`), deduce via lifting on convex $\mathbb{R}^d$ that
  $\boldsymbol{\exp}_{\boldsymbol{\mu}}$ is a global smooth diffeomorphism (`flatExpDiffeomorph`),
  and conclude `riemannGA_eq_reparamGA_of_flat`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_00616

open Bundle CovariantDerivative Manifold MeasureTheory Matrix ProbabilityTheory Real Set TauCeti
open scoped ContDiff ENNReal Manifold MatrixOrder RealInnerProductSpace Topology

noncomputable section

/-! ### Private Transport Helpers -/

/-- Canonical linear isometric identification of tangent spaces at equal points of `WithMetric g`.
-/
private def tangentIsoOfEq {d : ℕ} {g : EuclideanRiemannianMetric d}
    {x y : TauCeti.WithMetric g} (h : x = y) :
    TangentSpace (EuclideanModel d) x ≃ₗᵢ[ℝ] TangentSpace (EuclideanModel d) y :=
  h ▸ LinearIsometryEquiv.refl ℝ (TangentSpace (EuclideanModel d) x)

/-- Transporting a tangent vector along an equality of basepoints leaves `riemannianExp`
invariant. -/
private theorem riemannianExp_tangentIsoOfEq {d : ℕ} {g : EuclideanRiemannianMetric d}
    {x y : TauCeti.WithMetric g} (h : x = y) (v : TangentSpace (EuclideanModel d) x) :
    TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) y
      (tangentIsoOfEq h v) =
      TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) x v := by
  subst h
  rfl

/-- `Matrix.toEuclideanLin` sends matrix multiplication to composition of linear maps. -/
private theorem toEuclideanLin_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext v i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-! ### Part A: Euclidean Jacobian Matrix, Pullback Metric, and Theorem 1 -/

/-- The Jacobian matrix $\mathrm{D}_{\boldsymbol{x}} f \in \mathbb{R}^{d \times d}$ of a map
$f\colon \mathbb{R}^d \to \mathbb{R}^d$ at $\boldsymbol{x} \in \mathbb{R}^d$ with respect to the
standard Euclidean coordinates (`main.tex:126`). -/
def fderivMatrix {d : ℕ} (f : EuclideanSpaceD d → EuclideanSpaceD d)
    (x : EuclideanSpaceD d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap

/-- Unfolding lemma for `fderivMatrix`. -/
theorem fderivMatrix_def {d : ℕ} (f : EuclideanSpaceD d → EuclideanSpaceD d)
    (x : EuclideanSpaceD d) :
    fderivMatrix f x = Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap := by
  rfl

/-- Applying `Matrix.toEuclideanLin` to `fderivMatrix f x` recovers `(fderiv ℝ f x).toLinearMap`. -/
@[simp]
theorem fderivMatrix_toEuclideanLin {d : ℕ} (f : EuclideanSpaceD d → EuclideanSpaceD d)
    (x : EuclideanSpaceD d) :
    (fderivMatrix f x).toEuclideanLin = (fderiv ℝ f x).toLinearMap := by
  rw [fderivMatrix_def, LinearEquiv.apply_symm_apply]

/-- Applying `(fderivMatrix f x).toEuclideanLin` to a vector equals `fderiv ℝ f x v`. -/
theorem fderivMatrix_toEuclideanLin_apply {d : ℕ} (f : EuclideanSpaceD d → EuclideanSpaceD d)
    (x v : EuclideanSpaceD d) :
    (fderivMatrix f x).toEuclideanLin v = fderiv ℝ f x v := by
  rw [fderivMatrix_toEuclideanLin]
  rfl

/-- The Jacobian matrix of the identity map is the identity matrix. -/
@[simp]
theorem fderivMatrix_id {d : ℕ} (x : EuclideanSpaceD d) :
    fderivMatrix (id : EuclideanSpaceD d → EuclideanSpaceD d) x = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [fderivMatrix_toEuclideanLin, fderiv_id]
  ext v i
  simp

/-- Chain rule for Euclidean Jacobian matrices:
$\mathrm{D}_{\boldsymbol{x}}(g \circ f) = \mathrm{D}_{f(\boldsymbol{x})} g \cdot
\mathrm{D}_{\boldsymbol{x}} f$. -/
theorem fderivMatrix_comp {d : ℕ} {g f : EuclideanSpaceD d → EuclideanSpaceD d}
    {x : EuclideanSpaceD d} (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    fderivMatrix (g ∘ f) x = fderivMatrix g (f x) * fderivMatrix f x := by
  apply Matrix.toEuclideanLin.injective
  rw [fderivMatrix_toEuclideanLin, toEuclideanLin_mul, fderivMatrix_toEuclideanLin,
    fderivMatrix_toEuclideanLin, fderiv_comp x hg hf]
  rfl

/-- A smooth diffeomorphism $\boldsymbol{\varphi}\colon \mathbb{R}^d \to \mathbb{R}^d$ is
differentiable everywhere in the Fréchet sense. -/
private theorem differentiableAt_diffeomorph {d : ℕ} (φ : EuclideanDiffeomorph d)
    (x : EuclideanSpaceD d) : DifferentiableAt ℝ φ x :=
  (φ.contMDiff.contDiff.differentiable (by simp)).differentiableAt

/-- For any smooth diffeomorphism $\boldsymbol{\varphi}$,
$\mathrm{D}_{\boldsymbol{\varphi}^{-1}(\boldsymbol{x})}\boldsymbol{\varphi} \cdot
\mathrm{D}_{\boldsymbol{x}}\boldsymbol{\varphi}^{-1} = \boldsymbol{I}$. -/
@[simp]
theorem fderivMatrix_mul_symm {d : ℕ} (φ : EuclideanDiffeomorph d) (x : EuclideanSpaceD d) :
    fderivMatrix φ (φ.symm x) * fderivMatrix φ.symm x = 1 := by
  have hcomp : (⇑φ ∘ ⇑φ.symm) = (id : EuclideanSpaceD d → EuclideanSpaceD d) := by
    funext y
    exact φ.apply_symm_apply y
  rw [← fderivMatrix_comp (differentiableAt_diffeomorph φ (φ.symm x))
    (differentiableAt_diffeomorph φ.symm x), hcomp, fderivMatrix_id]

/-- For any smooth diffeomorphism $\boldsymbol{\varphi}$,
$\mathrm{D}_{\boldsymbol{\varphi}(\boldsymbol{x})}\boldsymbol{\varphi}^{-1} \cdot
\mathrm{D}_{\boldsymbol{x}}\boldsymbol{\varphi} = \boldsymbol{I}$. -/
@[simp]
theorem fderivMatrix_symm_mul {d : ℕ} (φ : EuclideanDiffeomorph d) (x : EuclideanSpaceD d) :
    fderivMatrix φ.symm (φ x) * fderivMatrix φ x = 1 := by
  have hcomp : (⇑φ.symm ∘ ⇑φ) = (id : EuclideanSpaceD d → EuclideanSpaceD d) := by
    funext y
    exact φ.symm_apply_apply y
  rw [← fderivMatrix_comp (differentiableAt_diffeomorph φ.symm (φ x))
    (differentiableAt_diffeomorph φ x), hcomp, fderivMatrix_id]

/-- The pullback Riemannian metric $\boldsymbol{\varphi}^{-1*} g_e$ on $\mathbb{R}^d$ induced by a
smooth diffeomorphism $\boldsymbol{\varphi}\colon \mathbb{R}^d \to \mathbb{R}^d$ (`main.tex:107`).
-/
def pullbackEuclideanMetric {d : ℕ} (φ : EuclideanDiffeomorph d) :
    EuclideanRiemannianMetric d :=
  (euclideanMetric d).pullback φ.symm
    (φ.symm.contMDiff.of_le (by simp))
    (fun x ↦ (φ.symm.isInvertible_mfderiv (x := x) (by simp)).bijective.1)

/-- The fiberwise inner product of `pullbackEuclideanMetric φ` at $\boldsymbol{x}$ is the Euclidean
inner product of tangent vectors pushed forward by $\mathrm{d}\boldsymbol{\varphi}^{-1}$. -/
@[simp]
theorem pullbackEuclideanMetric_inner {d : ℕ} (φ : EuclideanDiffeomorph d)
    (x : EuclideanSpaceD d) (v w : TangentSpace (EuclideanModel d) x) :
    (pullbackEuclideanMetric φ).inner x v w =
      inner ℝ (mfderiv (EuclideanModel d) (EuclideanModel d) φ.symm x v)
        (mfderiv (EuclideanModel d) (EuclideanModel d) φ.symm x w) := by
  rw [pullbackEuclideanMetric, Bundle.ContMDiffRiemannianMetric.pullback_inner,
    euclideanMetric_inner]
  rfl

/-- A diffeomorphism $\boldsymbol{\varphi}\colon (\mathbb{R}^d, g_e) \to
(\mathbb{R}^d, \boldsymbol{\varphi}^{-1*} g_e)$ is a smooth Riemannian isometry
(`main.tex:110`). -/
def reparamPullbackIsometry {d : ℕ} (φ : EuclideanDiffeomorph d) :
    TauCeti.RiemannianIsometry (EuclideanModel d) (EuclideanModel d)
      (EuclideanSpaceD d) (TauCeti.WithMetric (pullbackEuclideanMetric φ)) where
  toDiffeomorph := φ.trans (TauCeti.WithMetric.diffeomorph (pullbackEuclideanMetric φ) ∞).symm
  inner_mfderiv' x v w := by
    let g := pullbackEuclideanMetric φ
    let Φ : EuclideanSpaceD d → TauCeti.WithMetric g :=
      ⇑(φ.trans (TauCeti.WithMetric.diffeomorph g ∞).symm)
    have hΦ : Φ = TauCeti.WithMetric.toWithMetric g ∘ φ := by
      funext y
      exact congrFun (TauCeti.WithMetric.coe_diffeomorph_symm (g := g) ∞) (φ y)
    have hmf : ∀ u : TangentSpace (EuclideanModel d) x,
        mfderiv (EuclideanModel d) (EuclideanModel d) WithMetric.ofWithMetric (Φ x)
          (mfderiv (EuclideanModel d) (EuclideanModel d) Φ x u) =
          mfderiv (EuclideanModel d) (EuclideanModel d) φ x u := by
      intro u
      have hto : MDifferentiableAt (EuclideanModel d) (EuclideanModel d)
          (TauCeti.WithMetric.toWithMetric g) (φ x) :=
        (TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := ∞)).mdifferentiableAt (by simp)
      rw [hΦ, Function.comp_apply,
        mfderiv_comp x hto (φ.contMDiff.mdifferentiableAt (by simp)),
        ContinuousLinearMap.comp_apply,
        TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    rw [TauCeti.WithMetric.inner_def, hmf v, hmf w]
    have hpt : (Φ x).ofWithMetric = φ x := by
      rw [hΦ, Function.comp_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
    have hinner : g.inner (Φ x).ofWithMetric
        (mfderiv (EuclideanModel d) (EuclideanModel d) φ x v)
        (mfderiv (EuclideanModel d) (EuclideanModel d) φ x w) =
        inner ℝ (mfderiv (EuclideanModel d) (EuclideanModel d) φ.symm (φ x)
            (mfderiv (EuclideanModel d) (EuclideanModel d) φ x v))
          (mfderiv (EuclideanModel d) (EuclideanModel d) φ.symm (φ x)
            (mfderiv (EuclideanModel d) (EuclideanModel d) φ x w)) := by
      rw [hpt]
      exact pullbackEuclideanMetric_inner φ (φ x) _ _
    rw [hinner]
    have hinv : ∀ u : TangentSpace (EuclideanModel d) x,
        mfderiv (EuclideanModel d) (EuclideanModel d) φ.symm (φ x)
          (mfderiv (EuclideanModel d) (EuclideanModel d) φ x u) = u := by
      intro u
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      let u' : EuclideanSpaceD d := u
      change fderiv ℝ φ.symm (φ x) (fderiv ℝ φ x u') = u'
      rw [← fderivMatrix_toEuclideanLin_apply, ← fderivMatrix_toEuclideanLin_apply,
        ← LinearMap.comp_apply, ← toEuclideanLin_mul, fderivMatrix_symm_mul]
      simp
    rw [hinv v, hinv w]
    rfl

/-- Evaluation of `reparamPullbackIsometry φ`. -/
@[simp]
theorem reparamPullbackIsometry_apply {d : ℕ} (φ : EuclideanDiffeomorph d)
    (x : EuclideanSpaceD d) :
    reparamPullbackIsometry φ x =
      TauCeti.WithMetric.toWithMetric (pullbackEuclideanMetric φ) (φ x) := by
  rw [← TauCeti.RiemannianIsometry.coe_toDiffeomorph]
  exact congrFun (TauCeti.WithMetric.coe_diffeomorph_symm (g := pullbackEuclideanMetric φ) ∞) (φ x)

/-- Evaluation of the inverse of `reparamPullbackIsometry φ`. -/
@[simp]
theorem reparamPullbackIsometry_symm_apply {d : ℕ} (φ : EuclideanDiffeomorph d)
    (y : TauCeti.WithMetric (pullbackEuclideanMetric φ)) :
    (reparamPullbackIsometry φ).symm y = φ.symm y.ofWithMetric := by
  rw [TauCeti.RiemannianIsometry.coe_symm]
  change φ.symm ((TauCeti.WithMetric.diffeomorph (pullbackEuclideanMetric φ) ∞) y) =
    φ.symm y.ofWithMetric
  rw [TauCeti.WithMetric.coe_diffeomorph]

/-- The pullback metric $\boldsymbol{\varphi}^{-1*} g_e$ is flat (`main.tex:111`). -/
theorem isFlatMetric_pullbackEuclideanMetric {d : ℕ} (φ : EuclideanDiffeomorph d) :
    IsFlatMetric (pullbackEuclideanMetric φ) := by
  rw [isFlatMetric_def]
  have : T2Space (TauCeti.WithMetric (pullbackEuclideanMetric φ)) :=
    (TauCeti.WithMetric.homeomorph (pullbackEuclideanMetric φ)).symm.t2Space
  rw [(reparamPullbackIsometry φ).hasConstantSectionalCurvature_iff 0]
  exact CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero
    (CovariantDerivative.leviCivitaConnection (EuclideanModel d) (EuclideanSpaceD d))
    (isMetricCompatible_leviCivitaConnection (EuclideanModel d))
    (fun x ↦ TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space x)

/-- The pullback metric $\boldsymbol{\varphi}^{-1*} g_e$ is geodesically complete. -/
theorem isGeodesicallyCompleteMetric_pullbackEuclideanMetric {d : ℕ} (φ : EuclideanDiffeomorph d) :
    IsGeodesicallyCompleteMetric (pullbackEuclideanMetric φ) := by
  rw [isGeodesicallyCompleteMetric_def]
  intro μ
  have hpt : TauCeti.WithMetric.toWithMetric (pullbackEuclideanMetric φ) μ =
      reparamPullbackIsometry φ (φ.symm μ) := by
    rw [reparamPullbackIsometry_apply, φ.apply_symm_apply]
  rw [hpt, ← (reparamPullbackIsometry φ).isGeodesicallyCompleteAt_iff (φ.symm μ)]
  exact TauCeti.Manifold.isGeodesicallyCompleteAt_model_space (φ.symm μ)

/-- Explicit formula for the exponential map of $\boldsymbol{\varphi}^{-1*} g_e$ at
$\boldsymbol{\varphi}(\boldsymbol{\mu})$ evaluated on
$\mathrm{D}_{\boldsymbol{\mu}}\boldsymbol{\varphi}(\boldsymbol{w})$. -/
theorem riemannianExpAt_pullbackEuclideanMetric_fderiv {d : ℕ} (φ : EuclideanDiffeomorph d)
    (μ w : EuclideanSpaceD d) :
    riemannianExpAt (pullbackEuclideanMetric φ) (φ μ)
      ((fderivMatrix φ μ).toEuclideanLin w) = φ (μ + w) := by
  have : T2Space (TauCeti.WithMetric (pullbackEuclideanMetric φ)) :=
    (TauCeti.WithMetric.homeomorph (pullbackEuclideanMetric φ)).symm.t2Space
  let g := pullbackEuclideanMetric φ
  let wT : TangentSpace (EuclideanModel d) μ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm w
  have hcoe : (⇑(reparamPullbackIsometry φ) :
      EuclideanSpaceD d → TauCeti.WithMetric g) =
      TauCeti.WithMetric.toWithMetric g ∘ φ := by
    funext y
    exact reparamPullbackIsometry_apply φ y
  have hto : MDifferentiableAt (EuclideanModel d) (EuclideanModel d)
      (TauCeti.WithMetric.toWithMetric g) (φ μ) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := ∞)).mdifferentiableAt (by simp)
  have hpt : reparamPullbackIsometry φ μ = TauCeti.WithMetric.toWithMetric g (φ μ) :=
    reparamPullbackIsometry_apply φ μ
  have hmf : tangentIsoOfEq hpt
      (mfderiv (EuclideanModel d) (EuclideanModel d) (reparamPullbackIsometry φ) μ wT) =
      mfderiv (EuclideanModel d) (EuclideanModel d) (TauCeti.WithMetric.toWithMetric g) (φ μ)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ μ)).symm
          ((fderivMatrix φ μ).toEuclideanLin w)) := by
    have hcomp : mfderiv (EuclideanModel d) (EuclideanModel d)
        (TauCeti.WithMetric.toWithMetric g ∘ φ) μ wT =
        mfderiv (EuclideanModel d) (EuclideanModel d) (TauCeti.WithMetric.toWithMetric g)
          (φ μ) (mfderiv (EuclideanModel d) (EuclideanModel d) φ μ wT) := by
      rw [mfderiv_comp μ hto (φ.contMDiff.mdifferentiableAt (by simp)),
        ContinuousLinearMap.comp_apply]
    have hmf_φ : mfderiv (EuclideanModel d) (EuclideanModel d) φ μ wT =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ μ)).symm
          ((fderivMatrix φ μ).toEuclideanLin w) := by
      rw [fderivMatrix_toEuclideanLin_apply, mfderiv_eq_fderiv]
      rfl
    have hcast : ∀ (f₁ f₂ : EuclideanSpaceD d → TauCeti.WithMetric g) (hf : f₁ = f₂)
        (hp : f₁ μ = f₂ μ),
        tangentIsoOfEq hp (mfderiv (EuclideanModel d) (EuclideanModel d) f₁ μ wT) =
          mfderiv (EuclideanModel d) (EuclideanModel d) f₂ μ wT := by
      intro f₁ f₂ hf hp
      subst hf
      rfl
    rw [hcast (reparamPullbackIsometry φ) (TauCeti.WithMetric.toWithMetric g ∘ φ) hcoe hpt,
      hcomp, hmf_φ]
  have h := (reparamPullbackIsometry φ).riemannianExp_mfderiv μ wT
  rw [← riemannianExp_tangentIsoOfEq hpt, hmf,
    TauCeti.Manifold.riemannianExp_model_space] at h
  have h2 := congrArg TauCeti.WithMetric.ofWithMetric h
  rw [reparamPullbackIsometry_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric] at h2
  rw [riemannianExpAt_def]
  simpa only [wT, ContinuousLinearEquiv.apply_symm_apply] using h2

/-- Explicit formula for the exponential map of $\boldsymbol{\varphi}^{-1*} g_e$ at
$\boldsymbol{\varphi}(\boldsymbol{\mu})$:
$\boldsymbol{\exp}_{\boldsymbol{\varphi}(\boldsymbol{\mu})}(\boldsymbol{v}) =
\boldsymbol{\varphi}(\boldsymbol{\mu} +
\mathrm{D}_{\boldsymbol{\varphi}(\boldsymbol{\mu})}\boldsymbol{\varphi}^{-1}
\boldsymbol{v})$. -/
theorem riemannianExpAt_pullbackEuclideanMetric {d : ℕ} (φ : EuclideanDiffeomorph d)
    (μ v : EuclideanSpaceD d) :
    riemannianExpAt (pullbackEuclideanMetric φ) (φ μ) v =
      φ (μ + (fderivMatrix φ.symm (φ μ)).toEuclideanLin v) := by
  have hv : (fderivMatrix φ μ).toEuclideanLin
      ((fderivMatrix φ.symm (φ μ)).toEuclideanLin v) = v := by
    have hmul : fderivMatrix φ μ * fderivMatrix φ.symm (φ μ) = 1 := by
      simpa only [φ.symm_apply_apply] using fderivMatrix_mul_symm φ (φ μ)
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hmul]
    simp
  conv_lhs => rw [← hv]
  exact riemannianExpAt_pullbackEuclideanMetric_fderiv φ μ
    ((fderivMatrix φ.symm (φ μ)).toEuclideanLin v)

/-- The exponential map $\boldsymbol{\exp}_{\boldsymbol{\varphi}(\boldsymbol{\mu})}$ under
$\boldsymbol{\varphi}^{-1*} g_e$ as a smooth diffeomorphism $\mathbb{R}^d \to \mathbb{R}^d$
(`main.tex:111-119`). -/
def pullbackExpDiffeomorph {d : ℕ} (φ : EuclideanDiffeomorph d) (μ : EuclideanSpaceD d) :
    EuclideanDiffeomorph d where
  toFun := riemannianExpAt (pullbackEuclideanMetric φ) (φ μ)
  invFun y := (fderivMatrix φ μ).toEuclideanLin (φ.symm y - μ)
  left_inv v := by
    change (fderivMatrix φ μ).toEuclideanLin
      (φ.symm (riemannianExpAt (pullbackEuclideanMetric φ) (φ μ) v) - μ) = v
    rw [riemannianExpAt_pullbackEuclideanMetric, φ.symm_apply_apply, add_sub_cancel_left]
    have hmul : fderivMatrix φ μ * fderivMatrix φ.symm (φ μ) = 1 := by
      simpa only [φ.symm_apply_apply] using fderivMatrix_mul_symm φ (φ μ)
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hmul]
    simp
  right_inv y := by
    change riemannianExpAt (pullbackEuclideanMetric φ) (φ μ)
      ((fderivMatrix φ μ).toEuclideanLin (φ.symm y - μ)) = y
    rw [riemannianExpAt_pullbackEuclideanMetric_fderiv, add_sub_cancel, φ.apply_symm_apply]
  contMDiff_toFun := by
    change ContMDiff (EuclideanModel d) (EuclideanModel d) ∞
      (riemannianExpAt (pullbackEuclideanMetric φ) (φ μ))
    have hEq : riemannianExpAt (pullbackEuclideanMetric φ) (φ μ) =
        fun v ↦ φ (μ + fderiv ℝ φ.symm (φ μ) v) := by
      funext v
      rw [riemannianExpAt_pullbackEuclideanMetric, fderivMatrix_toEuclideanLin_apply]
    rw [hEq]
    have haff : ContDiff ℝ ∞ (fun v : EuclideanSpaceD d ↦ μ + fderiv ℝ φ.symm (φ μ) v) :=
      contDiff_const.add (fderiv ℝ φ.symm (φ μ)).contDiff
    exact φ.contMDiff.comp haff.contMDiff
  contMDiff_invFun := by
    change ContMDiff (EuclideanModel d) (EuclideanModel d) ∞
      (fun y : EuclideanSpaceD d ↦ (fderivMatrix φ μ).toEuclideanLin (φ.symm y - μ))
    have hEq : (fun y : EuclideanSpaceD d ↦
        (fderivMatrix φ μ).toEuclideanLin (φ.symm y - μ)) =
        (fun x : EuclideanSpaceD d ↦ fderiv ℝ φ μ (x - μ)) ∘ φ.symm := by
      funext y
      simp
    rw [hEq]
    have hlin : ContDiff ℝ ∞ (fun x : EuclideanSpaceD d ↦ fderiv ℝ φ μ (x - μ)) :=
      (fderiv ℝ φ μ).contDiff.comp (contDiff_id.sub contDiff_const)
    exact hlin.contMDiff.comp φ.symm.contMDiff

/-- The underlying map of `pullbackExpDiffeomorph φ μ` is
`riemannianExpAt (pullbackEuclideanMetric φ) (φ μ)`. -/
theorem coe_pullbackExpDiffeomorph {d : ℕ} (φ : EuclideanDiffeomorph d) (μ : EuclideanSpaceD d) :
    ⇑(pullbackExpDiffeomorph φ μ) = riemannianExpAt (pullbackEuclideanMetric φ) (φ μ) := by
  rfl

/-- Pointwise evaluation of `pullbackExpDiffeomorph φ μ`. -/
@[simp]
theorem pullbackExpDiffeomorph_apply {d : ℕ} (φ : EuclideanDiffeomorph d)
    (μ v : EuclideanSpaceD d) :
    pullbackExpDiffeomorph φ μ v = riemannianExpAt (pullbackEuclideanMetric φ) (φ μ) v := by
  rfl

/-- Pointwise evaluation of the inverse of `pullbackExpDiffeomorph φ μ`. -/
@[simp]
theorem pullbackExpDiffeomorph_symm_apply {d : ℕ} (φ : EuclideanDiffeomorph d)
    (μ y : EuclideanSpaceD d) :
    (pullbackExpDiffeomorph φ μ).symm y = (fderivMatrix φ μ).toEuclideanLin (φ.symm y - μ) := by
  rfl

/-- The exponential map $\boldsymbol{\exp}_{\boldsymbol{\varphi}(\boldsymbol{\mu})}\colon
(T_{\boldsymbol{\varphi}(\boldsymbol{\mu})}\mathbb{R}^d, \tilde g_e) \to
(\mathbb{R}^d, \boldsymbol{\varphi}^{-1*} g_e)$ is a Riemannian isometry (`main.tex:111`). -/
def pullbackExpIsometry {d : ℕ} (φ : EuclideanDiffeomorph d) (μ : EuclideanSpaceD d) :
    TauCeti.RiemannianIsometry
      𝓘(ℝ, TangentSpace (EuclideanModel d)
        (TauCeti.WithMetric.toWithMetric (pullbackEuclideanMetric φ) (φ μ)))
      (EuclideanModel d)
      (TangentSpace (EuclideanModel d)
        (TauCeti.WithMetric.toWithMetric (pullbackEuclideanMetric φ) (φ μ)))
      (TauCeti.WithMetric (pullbackEuclideanMetric φ)) := by
  let g := pullbackEuclideanMetric φ
  let Φ := reparamPullbackIsometry φ
  let p₀ : TauCeti.WithMetric g := TauCeti.WithMetric.toWithMetric g (φ μ)
  have hp₀ : p₀ = Φ μ := (reparamPullbackIsometry_apply φ μ).symm
  let L : TangentSpace (EuclideanModel d) μ ≃ₗᵢ[ℝ] TangentSpace (EuclideanModel d) (Φ μ) :=
    (Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv μ).choose
  let eCast : TangentSpace (EuclideanModel d) p₀ ≃ₗᵢ[ℝ] TangentSpace (EuclideanModel d) (Φ μ) :=
    tangentIsoOfEq hp₀
  let TtoE : TangentSpace (EuclideanModel d) p₀ ≃L[ℝ] EuclideanSpaceD d :=
    (eCast.toContinuousLinearEquiv.trans L.symm.toContinuousLinearEquiv).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) μ)
  let ψ : TangentSpace (EuclideanModel d) p₀ → EuclideanSpaceD d := fun u ↦ μ + TtoE u
  let toF : TangentSpace (EuclideanModel d) p₀ → TauCeti.WithMetric g := fun u ↦ Φ (ψ u)
  let invF : TauCeti.WithMetric g → TangentSpace (EuclideanModel d) p₀ :=
    fun y ↦ TtoE.symm (Φ.symm y - μ)
  have hleft : Function.LeftInverse invF toF := fun u ↦ by
    simp only [invF, toF, ψ, Φ.symm_apply_apply, add_sub_cancel_left, TtoE.symm_apply_apply]
  have hright : Function.RightInverse invF toF := fun y ↦ by
    simp only [invF, toF, ψ, TtoE.apply_symm_apply, add_sub_cancel, Φ.apply_symm_apply]
  have hcont_to : ContMDiff 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) ∞ toF := by
    have hlin : ContDiff ℝ ∞ ψ := contDiff_const.add TtoE.toContinuousLinearMap.contDiff
    exact Φ.toDiffeomorph.contMDiff.comp hlin.contMDiff
  have hcont_inv :
      ContMDiff (EuclideanModel d) 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) ∞ invF := by
    have hinv : ContMDiff (EuclideanModel d) 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) ∞
        (fun x : EuclideanSpaceD d ↦ TtoE.symm (x - μ)) :=
      (TtoE.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
    have hEq : invF = (fun x : EuclideanSpaceD d ↦ TtoE.symm (x - μ)) ∘ ⇑Φ.toDiffeomorph.symm := by
      funext y
      simp only [invF, Function.comp_apply, TauCeti.RiemannianIsometry.coe_symm]
    rw [hEq]
    exact hinv.comp Φ.toDiffeomorph.symm.contMDiff
  have hinner : ∀ (x : TangentSpace (EuclideanModel d) p₀)
      (v w : TangentSpace 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) x),
      inner ℝ
        (mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) toF x v)
        (mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) toF x w) =
        inner ℝ v w := by
    intro x v w
    have hψ_fderiv : HasFDerivAt ψ TtoE.toContinuousLinearMap x :=
      (TtoE.toContinuousLinearMap.hasFDerivAt (x := x)).const_add μ
    have hψ_mf : mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) ψ x =
        TtoE.toContinuousLinearMap :=
      hψ_fderiv.hasMFDerivAt.mfderiv
    have hcomp : mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) toF x =
        (mfderiv (EuclideanModel d) (EuclideanModel d) Φ (ψ x)).comp
          (mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) ψ x) :=
      mfderiv_comp x (Φ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        hψ_fderiv.hasMFDerivAt.mdifferentiableAt
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Φ.inner_mfderiv, hψ_mf]
    let v' : TangentSpace (EuclideanModel d) p₀ := v
    let w' : TangentSpace (EuclideanModel d) p₀ := w
    change inner ℝ (L.symm (eCast v')) (L.symm (eCast w')) = inner ℝ v' w'
    rw [L.symm.inner_map_map, eCast.inner_map_map]
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := hcont_to
      contMDiff_invFun := hcont_inv
      inner_mfderiv' := hinner }

/-- The underlying map of `pullbackExpIsometry φ μ` is `riemannianExp` at `φ μ`. -/
theorem coe_pullbackExpIsometry {d : ℕ} (φ : EuclideanDiffeomorph d) (μ : EuclideanSpaceD d) :
    ⇑(pullbackExpIsometry φ μ) =
      TauCeti.Manifold.riemannianExp (EuclideanModel d)
        (TauCeti.WithMetric (pullbackEuclideanMetric φ))
        (TauCeti.WithMetric.toWithMetric (pullbackEuclideanMetric φ) (φ μ)) := by
  have : T2Space (TauCeti.WithMetric (pullbackEuclideanMetric φ)) :=
    (TauCeti.WithMetric.homeomorph (pullbackEuclideanMetric φ)).symm.t2Space
  funext v
  let g := pullbackEuclideanMetric φ
  let Φ := reparamPullbackIsometry φ
  let p₀ : TauCeti.WithMetric g := TauCeti.WithMetric.toWithMetric g (φ μ)
  have hp₀ : p₀ = Φ μ := (reparamPullbackIsometry_apply φ μ).symm
  set L := (Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv μ).choose
  have hL := (Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv μ).choose_spec
  set eCast : TangentSpace (EuclideanModel d) p₀ ≃ₗᵢ[ℝ] TangentSpace (EuclideanModel d) (Φ μ) :=
    tangentIsoOfEq hp₀
  change Φ (μ + NormedSpace.fromTangentSpace (𝕜 := ℝ) μ (L.symm (eCast v))) =
    TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀ v
  have h1 := Φ.riemannianExp_mfderiv μ (L.symm (eCast v))
  rw [TauCeti.Manifold.riemannianExp_model_space] at h1
  have h2 : mfderiv (EuclideanModel d) (EuclideanModel d) Φ μ (L.symm (eCast v)) = eCast v := by
    rw [← hL, L.apply_symm_apply]
  rw [h2] at h1
  rw [← h1]
  exact riemannianExp_tangentIsoOfEq hp₀ v

/-- Commutative diagram of isometries (`main.tex:113-119`):
$\boldsymbol{\exp}_{\boldsymbol{\varphi}(\boldsymbol{\mu})}^{-1} \circ \boldsymbol{\varphi}$ is the
affine map $\boldsymbol{x} \mapsto \mathrm{D}_{\boldsymbol{\mu}}\boldsymbol{\varphi}
(\boldsymbol{x} - \boldsymbol{\mu})$ sending $\boldsymbol{\mu} \mapsto \boldsymbol{0}$. -/
theorem pullbackExpDiffeomorph_symm_comp_eq {d : ℕ} (φ : EuclideanDiffeomorph d)
    (μ : EuclideanSpaceD d) :
    (⇑(pullbackExpDiffeomorph φ μ).symm ∘ ⇑φ) =
      fun x ↦ (fderivMatrix φ μ).toEuclideanLin (x - μ) := by
  funext x
  simp [pullbackExpDiffeomorph_symm_apply]

/-- Commutativity of the triangle of diffeomorphisms (`main.tex:113-119`):
$\boldsymbol{\exp}_{\boldsymbol{\varphi}(\boldsymbol{\mu})} \circ
(\boldsymbol{\exp}_{\boldsymbol{\varphi}(\boldsymbol{\mu})}^{-1} \circ \boldsymbol{\varphi}) =
\boldsymbol{\varphi}$. -/
theorem pullbackExpDiffeomorph_comp_symm_comp {d : ℕ} (φ : EuclideanDiffeomorph d)
    (μ : EuclideanSpaceD d) :
    (⇑(pullbackExpDiffeomorph φ μ) ∘ (⇑(pullbackExpDiffeomorph φ μ).symm ∘ ⇑φ)) = ⇑φ := by
  funext x
  exact (pullbackExpDiffeomorph φ μ).apply_symm_apply (φ x)

/-- The derivative of the Riemannian exponential map `riemannianExpAt g μ` at the origin
$\boldsymbol{0}$ is the identity (`main.tex:126`). -/
theorem fderiv_riemannianExpAt_zero {d : ℕ} (g : EuclideanRiemannianMetric d)
    (μ : EuclideanSpaceD d) :
    fderiv ℝ (riemannianExpAt g μ) 0 = ContinuousLinearMap.id ℝ (EuclideanSpaceD d) := by
  have : T2Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t2Space
  let p₀ := TauCeti.WithMetric.toWithMetric g μ
  let L₁ : EuclideanSpaceD d →L[ℝ] TangentSpace (EuclideanModel d) p₀ :=
    (mfderiv (EuclideanModel d) (EuclideanModel d) (TauCeti.WithMetric.toWithMetric g) μ).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm.toContinuousLinearMap
  have hL₁ : HasMFDerivAt (EuclideanModel d) 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) L₁ 0 L₁ :=
    L₁.hasFDerivAt.hasMFDerivAt
  have hexp : HasMFDerivAt 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d)
      (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀) (L₁ 0)
      (NormedSpace.fromTangentSpace
        (0 : TangentSpace (EuclideanModel d) p₀)).toContinuousLinearMap := by
    rw [map_zero]
    exact TauCeti.Manifold.hasMFDerivAt_riemannianExp_zero p₀
  have hcomp1 := hexp.comp 0 hL₁
  have hof := TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (g := g)
    ((TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀ ∘ L₁) 0)
  have hcomp2 := hof.comp 0 hcomp1
  have hEq : riemannianExpAt g μ =
      TauCeti.WithMetric.ofWithMetric ∘
        (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀ ∘ L₁) := by
    funext v
    rw [riemannianExpAt_def]
    rfl
  rw [hEq]
  have hmf : mfderiv (EuclideanModel d) (EuclideanModel d)
      (TauCeti.WithMetric.ofWithMetric ∘
        (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀ ∘ L₁)) 0 =
      ContinuousLinearMap.id ℝ (EuclideanSpaceD d) := by
    rw [hcomp2.mfderiv]
    ext v
    change (mfderiv (EuclideanModel d) (EuclideanModel d) (TauCeti.WithMetric.toWithMetric g) μ)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm v) = v
    rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply]
    rfl
  rw [mfderiv_eq_fderiv] at hmf
  exact hmf

/-- The Jacobian matrix of `riemannianExpAt g μ` at $\boldsymbol{0}$ is the identity matrix
(`main.tex:125-126`). -/
@[simp]
theorem fderivMatrix_riemannianExpAt_zero {d : ℕ} (g : EuclideanRiemannianMetric d)
    (μ : EuclideanSpaceD d) :
    fderivMatrix (riemannianExpAt g μ) 0 = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [fderivMatrix_toEuclideanLin, fderiv_riemannianExpAt_zero]
  ext v i
  simp

/-- By the chain rule and $\mathrm{D}_{\boldsymbol{0}}\boldsymbol{\exp} = \boldsymbol{I}$,
the Jacobian matrix of $\boldsymbol{\exp}_{\boldsymbol{\varphi}(\boldsymbol{\mu})}^{-1} \circ
\boldsymbol{\varphi}$ at $\boldsymbol{\mu}$ equals
$\mathrm{D}_{\boldsymbol{\mu}}\boldsymbol{\varphi}$ (`main.tex:122-125`). -/
theorem fderivMatrix_pullbackExpDiffeomorph_symm_comp {d : ℕ} (φ : EuclideanDiffeomorph d)
    (μ : EuclideanSpaceD d) :
    fderivMatrix (⇑(pullbackExpDiffeomorph φ μ).symm ∘ ⇑φ) μ = fderivMatrix φ μ := by
  have hinv : fderivMatrix (pullbackExpDiffeomorph φ μ).symm (φ μ) = 1 := by
    have hmul := fderivMatrix_symm_mul (pullbackExpDiffeomorph φ μ) 0
    have h0 : pullbackExpDiffeomorph φ μ 0 = φ μ := by
      rw [pullbackExpDiffeomorph_apply, riemannianExpAt_zero]
    rw [h0, coe_pullbackExpDiffeomorph, fderivMatrix_riemannianExpAt_zero, mul_one] at hmul
    exact hmul
  rw [fderivMatrix_comp (differentiableAt_diffeomorph (pullbackExpDiffeomorph φ μ).symm (φ μ))
    (differentiableAt_diffeomorph φ μ), hinv, one_mul]

/-- **Theorem 1 (`\label{thm:reparamga-to-riemannga}`, `main.tex:106-108`)**:
Any ReparamGA $\boldsymbol{\varphi}_*\mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ coincides
with the RiemannGA $\boldsymbol{\exp}_{\boldsymbol{\varphi}(\boldsymbol{\mu})*}
\mathcal{N}(\boldsymbol{0}, \mathrm{D}_{\boldsymbol{\mu}}\boldsymbol{\varphi}
\boldsymbol{\Sigma}(\mathrm{D}_{\boldsymbol{\mu}}\boldsymbol{\varphi})^\top)$ under the
pullback metric $\boldsymbol{\varphi}^{-1*} g_e$. -/
theorem reparamGA_eq_riemannGA {d : ℕ} (φ : EuclideanDiffeomorph d)
    (μ : EuclideanSpaceD d) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    reparamGA φ μ S =
      riemannGA (pullbackEuclideanMetric φ) (φ μ)
        (fderivMatrix φ μ * S * (fderivMatrix φ μ).transpose) := by
  let ψ := pullbackExpDiffeomorph φ μ
  let L := fderivMatrix φ μ
  have haff : (⇑ψ.symm ∘ ⇑φ) = fun x ↦ L.toEuclideanLin x + (-L.toEuclideanLin μ) := by
    funext x
    rw [pullbackExpDiffeomorph_symm_comp_eq]
    change L.toEuclideanLin (x - μ) = L.toEuclideanLin x + (-L.toEuclideanLin μ)
    rw [map_sub, sub_eq_add_neg]
  have hpush : (gaussianApprox μ S).map (⇑ψ.symm ∘ ⇑φ) =
      gaussianApprox 0 (L * S * L.transpose) := by
    rw [haff, map_affine_gaussianApprox μ hS L (-L.toEuclideanLin μ), add_neg_cancel]
  have hcomp : reparamGA φ μ S = ((gaussianApprox μ S).map (⇑ψ.symm ∘ ⇑φ)).map ψ := by
    rw [reparamGA_def,
      Measure.map_map ψ.continuous.measurable (ψ.symm.continuous.comp φ.continuous).measurable,
      pullbackExpDiffeomorph_comp_symm_comp]
  rw [hcomp, hpush, riemannGA_def, coe_pullbackExpDiffeomorph]

/-! ### Part B: Cartan–Hadamard for Complete Flat Metrics on $\mathbb{R}^d$ and Theorem 2 -/

/-- For a complete flat Riemannian metric $g$ on $\mathbb{R}^d$ and any $\boldsymbol{\mu} \in
\mathbb{R}^d$, the Riemannian exponential map at $\boldsymbol{\mu}$ is a global local Riemannian
isometry from $(T_{\boldsymbol{\mu}}\mathbb{R}^d, g_{\boldsymbol{\mu}})$ to $(\mathbb{R}^d, g)$. -/
theorem isLocalRiemannianIsometry_riemannianExp_of_flat {d : ℕ}
    (g : EuclideanRiemannianMetric d) (hg_flat : IsFlatMetric g)
    (hg_comp : IsGeodesicallyCompleteMetric g) (μ : EuclideanSpaceD d) :
    TauCeti.IsLocalRiemannianIsometry
      𝓘(ℝ, TangentSpace (EuclideanModel d) (TauCeti.WithMetric.toWithMetric g μ))
      (EuclideanModel d)
      (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g)
        (TauCeti.WithMetric.toWithMetric g μ)) := by
  have : T2Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t2Space
  rw [isGeodesicallyCompleteMetric_def] at hg_comp
  rw [isFlatMetric_def] at hg_flat
  have hg_flat' : ∀ x : TauCeti.WithMetric g,
      (CovariantDerivative.leviCivitaConnection (EuclideanModel d)
        (TauCeti.WithMetric g)).HasSectionalCurvatureAt
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (EuclideanModel d)) x 0 :=
    (CovariantDerivative.hasConstantSectionalCurvature_iff
      (CovariantDerivative.leviCivitaConnection (EuclideanModel d) (TauCeti.WithMetric g))
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (EuclideanModel d)) 0).mp hg_flat
  let p₀ := TauCeti.WithMetric.toWithMetric g μ
  have hdom : TauCeti.Manifold.expDomain (EuclideanModel d) (TauCeti.WithMetric g) p₀ = univ :=
    TauCeti.Manifold.expDomain_eq_univ_iff.mpr (hg_comp μ)
  have hsmooth : ContMDiff 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) ∞
      (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀) := by
    rw [← contMDiffOn_univ, ← hdom]
    exact TauCeti.Manifold.contMDiffOn_riemannianExp p₀
  have hinner : ∀ (v : TangentSpace (EuclideanModel d) p₀)
      (w z : TangentSpace 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) v),
      inner ℝ
        (mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d)
          (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀) v w)
        (mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d)
          (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀) v z) =
        inner ℝ w z := by
    intro v w z
    let w' : TangentSpace (EuclideanModel d) p₀ := w
    let z' : TangentSpace (EuclideanModel d) p₀ := z
    have hK : ∀ t ∈ Icc (0 : ℝ) 1,
        (CovariantDerivative.leviCivitaConnection (EuclideanModel d)
          (TauCeti.WithMetric g)).HasSectionalCurvatureAt
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection (EuclideanModel d))
          (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀ (t • v))
          0 := fun t _ ↦ hg_flat' _
    have hmetric := TauCeti.Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (I := EuclideanModel d) (M := TauCeti.WithMetric g) (p := p₀) (κ := 0)
      (hdom ▸ mem_univ v) hK w' z'
    rw [zero_mul, TauCeti.curvatureSine_zero_left, one_pow, one_mul] at hmetric
    change inner ℝ _ _ = inner ℝ w' z'
    rw [hmetric]
    set Pw : TangentSpace (EuclideanModel d) p₀ := (ℝ ∙ v).starProjection w'
    set Pz : TangentSpace (EuclideanModel d) p₀ := (ℝ ∙ v).starProjection z'
    have h1 : inner ℝ Pw (z' - Pz) = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero z' Pw (Submodule.coe_mem _)
    have h2 : inner ℝ (w' - Pw) Pz = 0 :=
      Submodule.starProjection_inner_eq_zero w' Pz (Submodule.coe_mem _)
    have hdecomp : inner ℝ w' z' = inner ℝ (Pw + (w' - Pw)) (Pz + (z' - Pz)) := by
      rw [add_sub_cancel, add_sub_cancel]
    rw [hdecomp, inner_add_left, inner_add_right, inner_add_right, h1, h2, add_zero, zero_add]
  refine
    { contMDiff := hsmooth
      inner_mfderiv := hinner
      isInvertible_mfderiv := fun v ↦ ?_ }
  set L := mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d)
    (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀) v
  have hinj : Function.Injective L := by
    intro w₁ w₂ hEq
    have hsub : L (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hnorm : inner ℝ (w₁ - w₂) (w₁ - w₂) = 0 := by
      rw [← hinner v (w₁ - w₂) (w₁ - w₂), hsub, inner_zero_right]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) v) =
      Module.finrank ℝ (TangentSpace (EuclideanModel d)
        (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀ v)) := by
    rfl
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

/-- Key Cartan–Hadamard geodesic identity: for a complete flat metric $g$ on $\mathbb{R}^d$,
the exponential map at $\boldsymbol{\mu}$ satisfies
$\boldsymbol{\exp}_{\boldsymbol{\mu}}(x + w) =
\boldsymbol{\exp}_{\boldsymbol{\exp}_{\boldsymbol{\mu}}(x)}
(\mathrm{d}(\boldsymbol{\exp}_{\boldsymbol{\mu}})_x w)$ for all $x, w$. -/
private theorem riemannianExp_add_of_flat {d : ℕ}
    (g : EuclideanRiemannianMetric d) (hg_flat : IsFlatMetric g)
    (hg_comp : IsGeodesicallyCompleteMetric g) (μ : EuclideanSpaceD d)
    (x w : TangentSpace (EuclideanModel d) (TauCeti.WithMetric.toWithMetric g μ)) :
    let p₀ := TauCeti.WithMetric.toWithMetric g μ
    let expMap := TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀
    expMap (x + w) =
      TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) (expMap x)
        (mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) expMap x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) := by
  have : T2Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t2Space
  have hg_comp_at := (isGeodesicallyCompleteMetric_def g ▸ hg_comp) μ
  let p₀ := TauCeti.WithMetric.toWithMetric g μ
  let expMap := TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀
  have hLoc := isLocalRiemannianIsometry_riemannianExp_of_flat g hg_flat hg_comp μ
  have hdom : TauCeti.Manifold.expDomain (EuclideanModel d) (TauCeti.WithMetric g) p₀ = univ :=
    TauCeti.Manifold.expDomain_eq_univ_iff.mpr hg_comp_at
  let γ : ℝ → TauCeti.WithMetric g := fun t ↦ expMap (x + t • w)
  have hgeo_line : TauCeti.Manifold.IsGeodesicCurveOn
      𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (fun t : ℝ ↦ x + t • w) univ :=
    TauCeti.Manifold.isGeodesicCurveOn_univ.mpr (TauCeti.Manifold.isGeodesicCurve_add_smul x w)
  have hgeo : TauCeti.Manifold.IsGeodesicCurveOn (EuclideanModel d) γ univ :=
    hLoc.isGeodesicCurveOn_comp hgeo_line
  have hfrom : TauCeti.Manifold.IsGeodesicCurveOnFrom (EuclideanModel d) γ univ (γ 0)
      (TauCeti.Manifold.curveVelocityWithin (EuclideanModel d) γ univ 0) :=
    hgeo.isGeodesicCurveOnFrom (mem_univ 0)
  have hγ0 : γ 0 = expMap x := by simp [γ]
  have hvel : tangentIsoOfEq hγ0
      (TauCeti.Manifold.curveVelocityWithin (EuclideanModel d) γ univ 0) =
      mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) expMap x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w) := by
    have hcv := TauCeti.Manifold.curveVelocity_riemannianExp_add_smul
      (I := EuclideanModel d) (M := TauCeti.WithMetric g) (p := p₀) (v := x) (w := w) (u := 0)
      (hdom ▸ mem_univ _)
    have hcv' : TauCeti.Manifold.curveVelocityWithin (EuclideanModel d) γ univ 0 =
        TauCeti.Manifold.curveVelocity (EuclideanModel d) γ 0 :=
      congrFun (TauCeti.Manifold.curveVelocityWithin_univ (I := EuclideanModel d) (γ := γ)) 0
    rw [hcv']
    have hsub : ∀ (z : TangentSpace (EuclideanModel d) p₀) (hz : x + (0 : ℝ) • w = z),
        tangentIsoOfEq (congrArg expMap hz)
          (mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) expMap
            (x + (0 : ℝ) • w) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x + (0 : ℝ) • w)).symm w)) =
          mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) expMap z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) := by
      intro z hz
      subst hz
      rfl
    have harg : tangentIsoOfEq hγ0 (TauCeti.Manifold.curveVelocity (EuclideanModel d) γ 0) =
        tangentIsoOfEq (congrArg expMap (by simp : x + (0 : ℝ) • w = x))
          (mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) expMap
            (x + (0 : ℝ) • w) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x + (0 : ℝ) • w)).symm w)) :=
      congrArg (tangentIsoOfEq hγ0) hcv
    rw [harg]
    exact hsub x (by simp)
  have heq := hfrom.eq_maximalGeodesic_of_univ 1
  rw [← TauCeti.Manifold.riemannianExp_def] at heq
  have hγ1 : γ 1 = expMap (x + w) := by simp [γ]
  rw [hγ1] at heq
  change expMap (x + w) =
    TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) (expMap x)
      (mfderiv 𝓘(ℝ, TangentSpace (EuclideanModel d) p₀) (EuclideanModel d) expMap x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
  rw [← heq, ← hvel, riemannianExp_tangentIsoOfEq]

/-- Cartan–Hadamard covering theorem for complete flat metrics on $\mathbb{R}^d$: the exponential
map $\boldsymbol{\exp}_{\boldsymbol{\mu}}\colon T_{\boldsymbol{\mu}}\mathbb{R}^d \to
(\mathbb{R}^d, g)$ is a topological covering map. -/
theorem isCoveringMap_riemannianExp_of_flat {d : ℕ}
    (g : EuclideanRiemannianMetric d) (hg_flat : IsFlatMetric g)
    (hg_comp : IsGeodesicallyCompleteMetric g) (μ : EuclideanSpaceD d) :
    IsCoveringMap
      (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g)
        (TauCeti.WithMetric.toWithMetric g μ)) := by
  let hHomeo := TauCeti.WithMetric.homeomorph g
  have : T2Space (TauCeti.WithMetric g) := hHomeo.symm.t2Space
  have : RegularSpace (TauCeti.WithMetric g) := hHomeo.isInducing.regularSpace
  have : T3Space (TauCeti.WithMetric g) := ⟨⟩
  have : PreconnectedSpace (TauCeti.WithMetric g) := by
    refine ⟨?_⟩
    have hsurj : hHomeo.symm '' univ = univ := by
      rw [image_univ]
      exact hHomeo.symm.surjective.range_eq
    rw [← hsurj]
    exact isPreconnected_univ.image hHomeo.symm hHomeo.symm.continuous.continuousOn
  let _ : MetricSpace (TauCeti.WithMetric g) :=
    TauCeti.MetricSpace.ofRiemannianMetric (EuclideanModel d) (TauCeti.WithMetric g)
  have hg_comp_all := isGeodesicallyCompleteMetric_def g ▸ hg_comp
  let p₀ := TauCeti.WithMetric.toWithMetric g μ
  let T := TangentSpace (EuclideanModel d) p₀
  let expMap : T → TauCeti.WithMetric g :=
    TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀
  have hLoc := isLocalRiemannianIsometry_riemannianExp_of_flat g hg_flat hg_comp μ
  have hexp_cont : Continuous expMap := hLoc.contMDiff.continuous
  intro q
  obtain ⟨R, hRpos, hNormR⟩ :=
    TauCeti.Manifold.exists_isNormalDomain_ball (I := EuclideanModel d)
      (M := TauCeti.WithMetric g) q
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hRpos
  have h2r : 2 * r = R := mul_div_cancel₀ R two_ne_zero
  have hNorm : TauCeti.Manifold.IsNormalDomain (EuclideanModel d) (TauCeti.WithMetric g) q
      (Metric.ball 0 (2 * r)) := h2r.symm ▸ hNormR
  have hsub : Metric.ball (0 : TangentSpace (EuclideanModel d) q) r ⊆ Metric.ball 0 (2 * r) :=
    Metric.ball_subset_ball (by linarith)
  let U : Set (TauCeti.WithMetric g) := Metric.ball q r
  have hU_eq : TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q ''
      Metric.ball 0 r = U := by
    rw [hNorm.image_riemannianExp_ball hsub, Metric.eball_ofReal]
  have hU2_eq : TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q ''
      Metric.ball 0 (2 * r) = Metric.ball q (2 * r) := by
    rw [hNorm.image_riemannianExp_ball Subset.rfl, Metric.eball_ofReal]
  have hIso : ∀ x : T, ∃ A : T ≃ₗᵢ[ℝ] TangentSpace (EuclideanModel d) (expMap x),
      ∀ w : T, expMap (x + w) =
        TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) (expMap x)
          (A w) := by
    intro x
    obtain ⟨A, hA⟩ := hLoc.exists_linearIsometryEquiv_eq_mfderiv x
    let eT : T ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, T) x := LinearIsometryEquiv.refl ℝ T
    refine ⟨eT.trans A, fun w ↦ ?_⟩
    change expMap (x + w) =
      TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) (expMap x) (A w)
    rw [hA w]
    exact riemannianExp_add_of_flat g hg_flat hg_comp μ x w
  choose A_all hA_all using hIso
  have hAx_eq : ∀ (x : expMap ⁻¹' {q}),
      ∃ A : T ≃ₗᵢ[ℝ] TangentSpace (EuclideanModel d) q,
        ∀ w : T, expMap (x.1 + w) =
          TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q (A w) := by
    intro x
    have hx : expMap x.1 = q := x.2
    refine ⟨(A_all x.1).trans (tangentIsoOfEq hx), fun w ↦ ?_⟩
    rw [LinearIsometryEquiv.trans_apply, riemannianExp_tangentIsoOfEq hx, hA_all x.1 w]
  choose Ax hAx using hAx_eq
  -- Injectivity on Metric.ball x (2 * r) for each x in the fiber.
  have hinj_2r : ∀ (x : expMap ⁻¹' {q}), InjOn expMap (Metric.ball x.1 (2 * r)) := by
    intro x z₁ hz₁ z₂ hz₂ hEq
    have h1 : expMap z₁ =
        TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q
          (Ax x (z₁ - x.1)) := by
      simpa only [add_sub_cancel] using hAx x (z₁ - x.1)
    have h2 : expMap z₂ =
        TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q
          (Ax x (z₂ - x.1)) := by
      simpa only [add_sub_cancel] using hAx x (z₂ - x.1)
    have hm1 : Ax x (z₁ - x.1) ∈ Metric.ball 0 (2 * r) := by
      rw [mem_ball_zero_iff, (Ax x).norm_map]
      simpa [Metric.mem_ball, dist_eq_norm] using hz₁
    have hm2 : Ax x (z₂ - x.1) ∈ Metric.ball 0 (2 * r) := by
      rw [mem_ball_zero_iff, (Ax x).norm_map]
      simpa [Metric.mem_ball, dist_eq_norm] using hz₂
    have heqA : Ax x (z₁ - x.1) = Ax x (z₂ - x.1) :=
      hNorm.injOn hm1 hm2 (h1.symm.trans (hEq.trans h2))
    exact sub_left_inj.mp ((Ax x).injective heqA)
  -- Distinct preimages in the fiber are separated by at least 2 * r.
  have hsep : ∀ (x₁ x₂ : expMap ⁻¹' {q}), x₁ ≠ x₂ → 2 * r ≤ dist x₁.1 x₂.1 := by
    intro x₁ x₂ hne
    by_contra hlt
    push Not at hlt
    have hm1 : x₁.1 ∈ Metric.ball x₁.1 (2 * r) := Metric.mem_ball_self (by linarith)
    have hm2 : x₂.1 ∈ Metric.ball x₁.1 (2 * r) := by
      rw [Metric.mem_ball, dist_comm]
      exact hlt
    have heq : x₁.1 = x₂.1 := hinj_2r x₁ hm1 hm2 (x₁.2.trans x₂.2.symm)
    exact hne (Subtype.ext heq)
  -- The fiber is discrete.
  have hdisc : DiscreteTopology (expMap ⁻¹' {q}) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    rw [isOpen_induced_iff]
    refine ⟨Metric.ball x.1 (2 * r), Metric.isOpen_ball, ?_⟩
    ext y
    simp only [mem_preimage, Metric.mem_ball, mem_singleton_iff]
    constructor
    · intro hy
      by_contra hne
      have hge := hsep x y (Ne.symm hne)
      rw [dist_comm] at hge
      linarith
    · rintro rfl
      simpa using (by linarith : 0 < 2 * r)
  -- Every y ∈ expMap ⁻¹' U lies in Metric.ball x r for some x ∈ expMap ⁻¹' {q}.
  have hcover : ∀ y : expMap ⁻¹' U, ∃ x : expMap ⁻¹' {q}, y.1 ∈ Metric.ball x.1 r := by
    intro y
    have hyU : expMap y.1 ∈ TauCeti.Manifold.riemannianExp (EuclideanModel d)
        (TauCeti.WithMetric g) q '' Metric.ball 0 r := by
      rw [hU_eq]
      exact y.2
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := hyU
    have hdom_q : TauCeti.Manifold.expDomain (EuclideanModel d) (TauCeti.WithMetric g) q = univ :=
      TauCeti.Manifold.expDomain_eq_univ_iff.mpr (hg_comp_all q.ofWithMetric)
    have hgeo_int : TauCeti.Manifold.geodesicInterval (EuclideanModel d)
        (TauCeti.WithMetric g) q v₀ = univ := by
      ext t
      simp [TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain, hdom_q]
    let γ₀ := TauCeti.Manifold.maximalGeodesic (EuclideanModel d) (TauCeti.WithMetric g) q v₀
    have hγ₀_1 : γ₀ 1 = expMap y.1 := by
      change TauCeti.Manifold.maximalGeodesic (EuclideanModel d) (TauCeti.WithMetric g) q v₀ 1 =
        expMap y.1
      rw [← TauCeti.Manifold.riemannianExp_def]
      exact hv₀_eq
    let v₁ : TangentSpace (EuclideanModel d) (γ₀ 1) :=
      TauCeti.Manifold.curveVelocityWithin (EuclideanModel d) γ₀
        (TauCeti.Manifold.geodesicInterval (EuclideanModel d) (TauCeti.WithMetric g) q v₀) 1
    have hnorm_v₁ : ‖v₁‖ = ‖v₀‖ :=
      TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic (hgeo_int ▸ mem_univ 1)
    have hback : TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) (γ₀ 1)
        (-v₁) = q := by
      rw [TauCeti.Manifold.riemannianExp_def]
      have hdom_γ1 : TauCeti.Manifold.expDomain (EuclideanModel d) (TauCeti.WithMetric g)
          (γ₀ 1) = univ :=
        TauCeti.Manifold.expDomain_eq_univ_iff.mpr (hg_comp_all (γ₀ 1).ofWithMetric)
      have hmem1 : (1 : ℝ) ∈ TauCeti.Manifold.geodesicInterval (EuclideanModel d)
          (TauCeti.WithMetric g) (γ₀ 1) (-v₁) := by
        rw [TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain, hdom_γ1]
        trivial
      have hsmul : TauCeti.Manifold.maximalGeodesic (EuclideanModel d) (TauCeti.WithMetric g)
          (γ₀ 1) (-v₁) 1 =
          TauCeti.Manifold.maximalGeodesic (EuclideanModel d) (TauCeti.WithMetric g)
            (γ₀ 1) v₁ (-1) := by
        have hs := TauCeti.Manifold.maximalGeodesic_smul (I := EuclideanModel d)
          (M := TauCeti.WithMetric g) (p := γ₀ 1) (v := v₁) (a := -1) (t := 1)
          (by simpa using hmem1)
        simpa using hs
      rw [hsmul, ← TauCeti.Manifold.maximalGeodesic_add (hgeo_int ▸ mem_univ 1)
        (hgeo_int ▸ mem_univ (1 + -1))]
      simp [TauCeti.Manifold.maximalGeodesic_zero]
    let wM : TangentSpace (EuclideanModel d) (expMap y.1) := tangentIsoOfEq hγ₀_1 (-v₁)
    have hnorm_wM : ‖wM‖ = ‖v₀‖ := by
      rw [(tangentIsoOfEq hγ₀_1).norm_map, norm_neg, hnorm_v₁]
    have hexp_wM : TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g)
        (expMap y.1) wM = q := by
      rw [riemannianExp_tangentIsoOfEq hγ₀_1 (-v₁)]
      exact hback
    let w : T := (A_all y.1).symm wM
    have hx_eq : expMap (y.1 + w) = q := by
      rw [hA_all y.1 w, (A_all y.1).apply_symm_apply]
      exact hexp_wM
    refine ⟨⟨y.1 + w, hx_eq⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_add_cancel_left, norm_neg, (A_all y.1).symm.norm_map,
      hnorm_wM]
    exact mem_ball_zero_iff.mp hv₀
  -- Uniqueness of the center x ∈ expMap ⁻¹' {q} with y ∈ Metric.ball x r.
  have huniq : ∀ {y : T} {x₁ x₂ : expMap ⁻¹' {q}},
      y ∈ Metric.ball x₁.1 r → y ∈ Metric.ball x₂.1 r → x₁ = x₂ := by
    intro y x₁ x₂ h1 h2
    by_contra hne
    have hge := hsep x₁ x₂ hne
    have htri : dist x₁.1 x₂.1 ≤ dist x₁.1 y + dist y x₂.1 := dist_triangle x₁.1 y x₂.1
    rw [Metric.mem_ball] at h1 h2
    rw [dist_comm] at h1
    linarith
  choose sheet hsheet using hcover
  -- Construct the trivializing homeomorphism H : expMap ⁻¹' U ≃ₜ U × (expMap ⁻¹' {q}).
  let logMap : TauCeti.WithMetric g → TangentSpace (EuclideanModel d) q :=
    TauCeti.Manifold.riemannianLog (EuclideanModel d) (TauCeti.WithMetric g) q
      (Metric.ball 0 (2 * r))
  have hlog_mem : ∀ u : U, logMap u.1 ∈ Metric.ball 0 r := by
    intro u
    have hu : u.1 ∈ TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q ''
        Metric.ball 0 r := hU_eq.symm ▸ u.2
    obtain ⟨v, hv, hv_eq⟩ := hu
    rw [← hv_eq]
    change TauCeti.Manifold.riemannianLog (EuclideanModel d) (TauCeti.WithMetric g) q
      (Metric.ball 0 (2 * r))
      (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q v) ∈
      Metric.ball 0 r
    rw [hNorm.riemannianLog_riemannianExp (hsub hv)]
    exact hv
  have hinv_mem : ∀ (u : U) (x : expMap ⁻¹' {q}),
      x.1 + (Ax x).symm (logMap u.1) ∈ expMap ⁻¹' U := by
    intro u x
    rw [mem_preimage, hAx x, (Ax x).apply_symm_apply]
    have hu2 : u.1 ∈ TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q ''
        Metric.ball 0 (2 * r) := by
      rw [hU2_eq]
      exact Metric.ball_subset_ball (by linarith) u.2
    rw [TauCeti.Manifold.riemannianExp_riemannianLog hu2]
    exact u.2
  have hH_left : ∀ y : expMap ⁻¹' U,
      (sheet y).1 + (Ax (sheet y)).symm (logMap (expMap y.1)) = y.1 := by
    intro y
    have hy : y.1 ∈ Metric.ball (sheet y).1 r := hsheet y
    have hdiff : Ax (sheet y) (y.1 - (sheet y).1) ∈ Metric.ball 0 (2 * r) := by
      rw [mem_ball_zero_iff, (Ax (sheet y)).norm_map]
      have h1 : ‖y.1 - (sheet y).1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      linarith
    have hexp_y : expMap y.1 =
        TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q
          (Ax (sheet y) (y.1 - (sheet y).1)) := by
      simpa only [add_sub_cancel] using hAx (sheet y) (y.1 - (sheet y).1)
    rw [hexp_y]
    have hlog_eq : logMap (TauCeti.Manifold.riemannianExp (EuclideanModel d)
        (TauCeti.WithMetric g) q (Ax (sheet y) (y.1 - (sheet y).1))) =
        Ax (sheet y) (y.1 - (sheet y).1) :=
      hNorm.riemannianLog_riemannianExp hdiff
    rw [hlog_eq, (Ax (sheet y)).symm_apply_apply, add_sub_cancel]
  have hH_right_sheet : ∀ (u : U) (x : expMap ⁻¹' {q}),
      sheet ⟨x.1 + (Ax x).symm (logMap u.1), hinv_mem u x⟩ = x := by
    intro u x
    apply huniq (hsheet ⟨x.1 + (Ax x).symm (logMap u.1), hinv_mem u x⟩)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, (Ax x).symm.norm_map]
    exact mem_ball_zero_iff.mp (hlog_mem u)
  have hH_right_exp : ∀ (u : U) (x : expMap ⁻¹' {q}),
      expMap (x.1 + (Ax x).symm (logMap u.1)) = u.1 := by
    intro u x
    rw [hAx x, (Ax x).apply_symm_apply]
    have hu2 : u.1 ∈ TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q ''
        Metric.ball 0 (2 * r) := by
      rw [hU2_eq]
      exact Metric.ball_subset_ball (by linarith) u.2
    exact TauCeti.Manifold.riemannianExp_riemannianLog hu2
  have hsheet_cont : Continuous sheet := by
    rw [continuous_iff_continuousAt]
    intro y
    refine ContinuousAt.congr (f := fun _ ↦ sheet y) continuousAt_const ?_
    have hopen : IsOpen {z : expMap ⁻¹' U | z.1 ∈ Metric.ball (sheet y).1 r} :=
      Metric.isOpen_ball.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds (hsheet y)] with z hz
    exact (huniq (hsheet z) hz).symm
  have hlog_cont : Continuous (fun u : U ↦ logMap u.1) := by
    have hsubU : U ⊆ TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) q ''
        Metric.ball 0 (2 * r) := by
      rw [hU2_eq]
      exact Metric.ball_subset_ball (by linarith)
    exact (hNorm.continuousOn_riemannianLog.mono hsubU).comp_continuous continuous_subtype_val
      (fun u ↦ u.2)
  have hinv_cont : Continuous (fun p : U × (expMap ⁻¹' {q}) ↦
      (⟨p.2.1 + (Ax p.2).symm (logMap p.1.1), hinv_mem p.1 p.2⟩ : expMap ⁻¹' U)) := by
    rw [continuous_prod_of_discrete_right]
    intro x
    have hadd : Continuous (fun u : U ↦ x.1 + (Ax x).symm (logMap u.1)) :=
      continuous_const.add ((Ax x).symm.continuous.comp hlog_cont)
    exact hadd.subtype_mk (fun u ↦ hinv_mem u x)
  refine ⟨hdisc, U, Metric.mem_ball_self hr, Metric.isOpen_ball,
    Metric.isOpen_ball.preimage hexp_cont, ?_⟩
  refine ⟨{
    toFun := fun y ↦ (⟨expMap y.1, y.2⟩, sheet y)
    invFun := fun p ↦ ⟨p.2.1 + (Ax p.2).symm (logMap p.1.1), hinv_mem p.1 p.2⟩
    left_inv := fun y ↦ Subtype.ext (hH_left y)
    right_inv := fun ⟨u, x⟩ ↦ Prod.ext (Subtype.ext (hH_right_exp u x)) (hH_right_sheet u x)
    continuous_toFun :=
      (Continuous.subtype_mk (hexp_cont.comp continuous_subtype_val) _).prodMk hsheet_cont
    continuous_invFun := hinv_cont }, fun _ ↦ rfl⟩

/-- For any complete flat smooth Riemannian metric $g$ on $\mathbb{R}^d$ and any basepoint
$\boldsymbol{\mu} \in \mathbb{R}^d$, the Riemannian exponential map
$\boldsymbol{\exp}_{\boldsymbol{\mu}}\colon \mathbb{R}^d \to \mathbb{R}^d$ is a global smooth
diffeomorphism (`main.tex:131-134`). -/
def flatExpDiffeomorph {d : ℕ} (g : EuclideanRiemannianMetric d)
    (hg_flat : IsFlatMetric g) (hg_comp : IsGeodesicallyCompleteMetric g)
    (μ : EuclideanSpaceD d) : EuclideanDiffeomorph d := by
  let hHomeo := TauCeti.WithMetric.homeomorph g
  have : T2Space (TauCeti.WithMetric g) := hHomeo.symm.t2Space
  let p₀ := TauCeti.WithMetric.toWithMetric g μ
  let T := TangentSpace (EuclideanModel d) p₀
  let expMap : T → TauCeti.WithMetric g :=
    TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g) p₀
  have hLoc := isLocalRiemannianIsometry_riemannianExp_of_flat g hg_flat hg_comp μ
  have hCov := isCoveringMap_riemannianExp_of_flat g hg_flat hg_comp μ
  let f : T → EuclideanSpaceD d := hHomeo ∘ expMap
  have hCov_f : IsCoveringMap f := fun x ↦ by
    have hx := (hCov (hHomeo.symm x)).homeomorph_comp hHomeo
    have hx' : IsEvenlyCovered f x ↑(expMap ⁻¹' {hHomeo.symm x}) := by
      simpa only [Homeomorph.apply_symm_apply] using hx
    exact hx'.to_isEvenlyCovered_preimage
  have hf0 : f 0 = μ := by
    simp only [f, expMap, p₀, Function.comp_apply, TauCeti.Manifold.riemannianExp_zero,
      hHomeo, TauCeti.WithMetric.coe_homeomorph, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  -- Lift the identity on convex univ ⊆ ℝ^d along the covering map f.
  let idUniv : C((univ : Set (EuclideanSpaceD d)), EuclideanSpaceD d) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hLift := hCov_f.existsUnique_continuousMap_lifts_of_convex
    (convex_univ : Convex ℝ (univ : Set (EuclideanSpaceD d))) idUniv
    ⟨μ, mem_univ μ⟩ (0 : T) hf0
  let F_univ : C((univ : Set (EuclideanSpaceD d)), T) := hLift.choose
  have hF_univ0 : F_univ ⟨μ, mem_univ μ⟩ = 0 := hLift.choose_spec.1.1
  have hF_univ_comp : f ∘ F_univ = idUniv := hLift.choose_spec.1.2
  let F : EuclideanSpaceD d → T := fun x ↦ F_univ ⟨x, mem_univ x⟩
  have hF_cont : Continuous F :=
    F_univ.continuous.comp (Continuous.subtype_mk continuous_id _)
  have hF_right : ∀ x : EuclideanSpaceD d, f (F x) = x := fun x ↦
    congrFun hF_univ_comp ⟨x, mem_univ x⟩
  -- Uniqueness of lifts on convex univ ⊆ T shows F ∘ f = id.
  have hF_left : ∀ v : T, F (f v) = v := by
    let fUniv : C((univ : Set T), EuclideanSpaceD d) :=
      ⟨fun v ↦ f v.1,
        (hHomeo.continuous.comp hLoc.contMDiff.continuous).comp continuous_subtype_val⟩
    have hUniq := hCov_f.existsUnique_continuousMap_lifts_of_convex
      (convex_univ : Convex ℝ (univ : Set T)) fUniv ⟨0, mem_univ 0⟩ (0 : T) rfl
    let G₁ : C((univ : Set T), T) :=
      ⟨fun v ↦ F (f v.1), hF_cont.comp fUniv.continuous⟩
    let G₂ : C((univ : Set T), T) := ⟨Subtype.val, continuous_subtype_val⟩
    have hG₁ : G₁ ⟨0, mem_univ 0⟩ = 0 ∧ f ∘ G₁ = fUniv := by
      refine ⟨?_, ?_⟩
      · change F (f 0) = 0
        rw [hf0]
        exact hF_univ0
      · funext v
        exact hF_right (f v.1)
    have hG₂ : G₂ ⟨0, mem_univ 0⟩ = 0 ∧ f ∘ G₂ = fUniv := ⟨rfl, rfl⟩
    have hEq : G₁ = G₂ := hUniq.unique hG₁ hG₂
    intro v
    exact DFunLike.congr_fun hEq ⟨v, mem_univ v⟩
  -- Identify T with EuclideanSpaceD d via the tangent map of toWithMetric g.
  let fwd : EuclideanSpaceD d →L[ℝ] T :=
    (mfderiv (EuclideanModel d) (EuclideanModel d) (TauCeti.WithMetric.toWithMetric g) μ).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm.toContinuousLinearMap
  let bwd : T →L[ℝ] EuclideanSpaceD d :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).toContinuousLinearMap.comp
      (mfderiv (EuclideanModel d) (EuclideanModel d) (TauCeti.WithMetric.ofWithMetric (g := g)) p₀)
  let L_μ : EuclideanSpaceD d ≃L[ℝ] T :=
    ContinuousLinearEquiv.equivOfInverse fwd bwd
      (fun v ↦ by
        dsimp only [fwd, bwd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
          ContinuousLinearEquiv.apply_symm_apply])
      (fun w ↦ by
        simp only [fwd, bwd, p₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply]
        simpa only [TauCeti.WithMetric.ofWithMetric_toWithMetric] using
          TauCeti.WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric (g := g) p₀ w)
  have hExp_eq : riemannianExpAt g μ = f ∘ L_μ := by
    funext v
    rw [riemannianExpAt_def]
    simp only [f, expMap, p₀, hHomeo, L_μ, fwd, Function.comp_apply,
      ContinuousLinearEquiv.equivOfInverse_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, TauCeti.WithMetric.coe_homeomorph]
  have hLoc_exp : IsLocalDiffeomorph 𝓘(ℝ, T) (EuclideanModel d) ∞ expMap :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq hLoc.contMDiff (by simp) (fun v ↦ by
      obtain ⟨e, he⟩ := hLoc.isInvertible_mfderiv v
      exact ⟨e, he⟩)
  have hLoc_riem : IsLocalDiffeomorph (EuclideanModel d) (EuclideanModel d) ∞
      (riemannianExpAt g μ) := by
    rw [hExp_eq, isLocalDiffeomorph_iff]
    intro v
    have h1 : IsLocalDiffeomorph (EuclideanModel d) (EuclideanModel d) ∞ hHomeo := by
      have : (⇑hHomeo : TauCeti.WithMetric g → EuclideanSpaceD d) =
          ⇑(TauCeti.WithMetric.diffeomorph g ∞) := by
        rw [TauCeti.WithMetric.coe_homeomorph, TauCeti.WithMetric.coe_diffeomorph]
      rw [this]
      exact (TauCeti.WithMetric.diffeomorph g ∞).isLocalDiffeomorph
    have h2 : IsLocalDiffeomorph (EuclideanModel d) 𝓘(ℝ, T) ∞ L_μ :=
      L_μ.toDiffeomorph.isLocalDiffeomorph
    have h12 : IsLocalDiffeomorphAt 𝓘(ℝ, T) (EuclideanModel d) ∞ (⇑hHomeo ∘ expMap) (L_μ v) :=
      (isLocalDiffeomorph_iff.mp hLoc_exp (L_μ v)).comp (EuclideanModel d) (EuclideanSpaceD d)
        (isLocalDiffeomorph_iff.mp h1 (expMap (L_μ v)))
    exact (isLocalDiffeomorph_iff.mp h2 v).comp (EuclideanModel d) (EuclideanSpaceD d) h12
  let invFun : EuclideanSpaceD d → EuclideanSpaceD d := fun x ↦ L_μ.symm (F x)
  have hLeft : Function.LeftInverse invFun (riemannianExpAt g μ) := by
    intro v
    simp only [invFun, hExp_eq, Function.comp_apply, hF_left, L_μ.symm_apply_apply]
  have hRight : Function.RightInverse invFun (riemannianExpAt g μ) := by
    intro x
    simp only [invFun, hExp_eq, Function.comp_apply, L_μ.apply_symm_apply, hF_right]
  have hSmooth_to : ContMDiff (EuclideanModel d) (EuclideanModel d) ∞ (riemannianExpAt g μ) :=
    hLoc_riem.contMDiff
  have hCont_inv : Continuous invFun := L_μ.symm.continuous.comp hF_cont
  have hSmooth_inv : ContMDiff (EuclideanModel d) (EuclideanModel d) ∞ invFun := by
    refine ContMDiff.of_comp_isLocalDiffeomorph hLoc_riem hCont_inv ?_
    have hcomp : riemannianExpAt g μ ∘ invFun = id := funext hRight
    rw [hcomp]
    exact contMDiff_id
  exact
    { toFun := riemannianExpAt g μ
      invFun := invFun
      left_inv := hLeft
      right_inv := hRight
      contMDiff_toFun := hSmooth_to
      contMDiff_invFun := hSmooth_inv }

/-- The underlying map of `flatExpDiffeomorph g hg_flat hg_comp μ` is `riemannianExpAt g μ`. -/
theorem coe_flatExpDiffeomorph {d : ℕ} (g : EuclideanRiemannianMetric d)
    (hg_flat : IsFlatMetric g) (hg_comp : IsGeodesicallyCompleteMetric g)
    (μ : EuclideanSpaceD d) :
    ⇑(flatExpDiffeomorph g hg_flat hg_comp μ) = riemannianExpAt g μ := by
  rfl

/-- Pointwise evaluation of `flatExpDiffeomorph g hg_flat hg_comp μ`. -/
@[simp]
theorem flatExpDiffeomorph_apply {d : ℕ} (g : EuclideanRiemannianMetric d)
    (hg_flat : IsFlatMetric g) (hg_comp : IsGeodesicallyCompleteMetric g)
    (μ v : EuclideanSpaceD d) :
    flatExpDiffeomorph g hg_flat hg_comp μ v = riemannianExpAt g μ v := by
  rfl

/-- **Theorem 2 (`\label{thm:converse}`, `main.tex:132-134`)**:
A RiemannGA $\boldsymbol{\exp}_{\boldsymbol{\mu}*} \mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma})$
under a complete flat Riemannian metric $g$ on $\mathbb{R}^d$ coincides with the ReparamGA
$\boldsymbol{\varphi}_* \mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma})$ for the global smooth
diffeomorphism $\boldsymbol{\varphi} = \boldsymbol{\exp}_{\boldsymbol{\mu}}$. -/
theorem riemannGA_eq_reparamGA_of_flat {d : ℕ} (g : EuclideanRiemannianMetric d)
    (hg_flat : IsFlatMetric g) (hg_comp : IsGeodesicallyCompleteMetric g)
    (μ : EuclideanSpaceD d) (S : Matrix (Fin d) (Fin d) ℝ) :
    riemannGA g μ S = reparamGA (flatExpDiffeomorph g hg_flat hg_comp μ) 0 S := by
  rw [riemannGA_def, reparamGA_def, coe_flatExpDiffeomorph]

/-- Corollary of Theorem 1 (`\label{thm:reparamga-to-riemannga}`, `main.tex:104-108`): every
Reparametrised Gaussian Approximation is a Riemannian Gaussian Approximation. -/
theorem IsReparamGA.isRiemannGA {d : ℕ} {q : Measure (EuclideanSpaceD d)}
    (hq : IsReparamGA q) : IsRiemannGA q := by
  rw [isReparamGA_iff] at hq
  rcases hq with ⟨φ, μ, S, hS, rfl⟩
  rw [isRiemannGA_iff]
  refine ⟨pullbackEuclideanMetric φ, φ μ, fderivMatrix φ μ * S * (fderivMatrix φ μ).transpose,
    isGeodesicallyCompleteMetric_pullbackEuclideanMetric φ, ?_, reparamGA_eq_riemannGA φ μ hS⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same (fderivMatrix φ μ)

/-- Corollary of Theorem 2 (`\label{thm:converse}`, `main.tex:132-134`): every Riemannian Gaussian
Approximation under a complete flat Riemannian metric is a Reparametrised Gaussian Approximation. -/
theorem isReparamGA_of_flat_riemannGA {d : ℕ} (g : EuclideanRiemannianMetric d)
    (hg_flat : IsFlatMetric g) (hg_comp : IsGeodesicallyCompleteMetric g)
    (μ : EuclideanSpaceD d) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    IsReparamGA (riemannGA g μ S) := by
  rw [isReparamGA_iff]
  exact ⟨flatExpDiffeomorph g hg_flat hg_comp μ, 0, S, hS,
    riemannGA_eq_reparamGA_of_flat g hg_flat hg_comp μ S⟩

end

end Papers.arxiv_2507_00616
