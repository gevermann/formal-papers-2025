module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Bermudez, "Metric Signature as an
   Auxiliary Order Parameter: A Causal Viability Criterion", arXiv:2510.07891 (v1),
   https://arxiv.org/abs/2510.07891v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2510_07891.CurvatureViability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Starobinsky Spectral Test, Minkowski Dispersion, and Curved Witness

Formalizes the quadratic Starobinsky spectral diagnostic, scalar–tensor Legendre equivalence,
Minkowski dispersion relation and tachyonic mode test, opposite-branch spectral dichotomy,
rescaling impossibility, and an explicit curved 4D Lorentzian witness from Section 3 of
Miguel Bermudez, *Metric Signature as an Auxiliary Order Parameter: A Causal Viability Criterion*
(`arXiv:2510.07891v1`), under standard Lean axioms.

## Main declarations

* `starobinskyPoly`, `starobinskyPolyDeriv`, `scalaronMassSq`, `starobinskyLagrangian`,
  `scalarTensorLagrangian`: $L_g = \sigma R + \alpha R^2$, $m_0^2 = \sigma/(6\alpha)$, and Legendre
  equivalence.
* `minkowskiMetric4_dalembertian_eq_sum_fderiv`, `minkowskiMetric4_dalembertian_cos`,
  `exists_tachyonic_mode_of_neg_massSq`: Minkowski $\Box_g$, dispersion, and tachyonic modes.
* `starobinskyLagrangian_negNondegenerateMetric`, `branchwise_spectral_dichotomy`,
  `not_exists_rescaling_viable`: $(1,3)$ vs. $(3,1)$ dichotomy and rescaling impossibility.
* `curvedMetric4`, `isLorentzianMetric_curvedMetric4`, `curvedMetric4_scalarCurvature_zero`,
  `starobinskyLagrangian_negNondegenerateMetric_curvedMetric4_ne`: 4D curved metric with
  $R(0) = 2 \neq 0$.

## Source correspondence & errata

* Section 3 (`signature_order_parameter_note.tex`, lines 245–310), Equations `(18)`–`(24)`
  (`eq:starobinsky`, `eq:scalaron-mass`, `eq:scalar-tensor-form`, `eq:sign-reversal`,
  `eq:opposite-branch-test`). Errata: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07891

open Bundle CovariantDerivative FiberBundle Filter Manifold MeasureTheory TauCeti.Manifold
  VectorField
open scoped ContDiff Manifold Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "R4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "e4" => EuclideanSpace.basisFun (Fin 4) ℝ
local notation "p4" => EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ)

private def sign4 (i : Fin 4) : ℝ := if i = 0 then -1 else 1

private lemma sign4_sq (i : Fin 4) : sign4 i ^ 2 = 1 := by
  dsimp only [sign4]; split_ifs <;> norm_num

/-! ### 1. Starobinsky Truncation and Scalar–Tensor Legendre Equivalence -/

section StarobinskyAndLegendre

/-- Starobinsky quadratic curvature polynomial $f(R) = \sigma R + \alpha R^2$. -/
def starobinskyPoly (sigma alpha R : ℝ) : ℝ := sigma * R + alpha * R ^ 2

/-- Unfolding formula for `starobinskyPoly`. -/
theorem starobinskyPoly_def (sigma alpha : ℝ) :
    starobinskyPoly sigma alpha = fun R ↦ sigma * R + alpha * R ^ 2 := by rfl

/-- Pointwise evaluation of `starobinskyPoly`. -/
@[simp] theorem starobinskyPoly_apply (sigma alpha R : ℝ) :
    starobinskyPoly sigma alpha R = sigma * R + alpha * R ^ 2 := by rfl

/-- Negating `R` flips `sigma ↦ -sigma` in `starobinskyPoly` while keeping `alpha`. -/
theorem starobinskyPoly_neg_left (sigma alpha R : ℝ) :
    starobinskyPoly sigma alpha (-R) = starobinskyPoly (-sigma) alpha R := by
  simp only [starobinskyPoly_apply]; ring

/-- Derivative polynomial $f'(R) = \sigma + 2 \alpha R$ of `starobinskyPoly`. -/
def starobinskyPolyDeriv (sigma alpha R : ℝ) : ℝ := sigma + 2 * alpha * R

/-- Unfolding formula for `starobinskyPolyDeriv`. -/
theorem starobinskyPolyDeriv_def (sigma alpha : ℝ) :
    starobinskyPolyDeriv sigma alpha = fun R ↦ sigma + 2 * alpha * R := by rfl

/-- Pointwise evaluation of `starobinskyPolyDeriv`. -/
@[simp] theorem starobinskyPolyDeriv_apply (sigma alpha R : ℝ) :
    starobinskyPolyDeriv sigma alpha R = sigma + 2 * alpha * R := by rfl

/-- Derivative of `starobinskyPoly sigma alpha` at `R`. -/
theorem hasDerivAt_starobinskyPoly (sigma alpha R : ℝ) :
    HasDerivAt (starobinskyPoly sigma alpha) (starobinskyPolyDeriv sigma alpha R) R := by
  convert ((hasDerivAt_id R).const_mul sigma).add ((hasDerivAt_pow 2 R).const_mul alpha) using 1
  · ext r; simp [starobinskyPoly_apply]
  · rw [starobinskyPolyDeriv_apply]; ring

/-- Derivative of `starobinskyPolyDeriv sigma alpha` at `R`. -/
theorem hasDerivAt_starobinskyPolyDeriv (sigma alpha R : ℝ) :
    HasDerivAt (starobinskyPolyDeriv sigma alpha) (2 * alpha) R := by
  convert ((hasDerivAt_id R).const_mul (2 * alpha)).const_add sigma using 1
  · ext r; simp [starobinskyPolyDeriv_apply, mul_assoc]
  · ring

/-- Scalaron mass squared $m_0^2 = \sigma / (6\alpha)$ around Minkowski space. -/
def scalaronMassSq (sigma alpha : ℝ) : ℝ := sigma / (6 * alpha)

/-- Unfolding formula for `scalaronMassSq`. -/
theorem scalaronMassSq_def (sigma alpha : ℝ) :
    scalaronMassSq sigma alpha = sigma / (6 * alpha) := by rfl

/-- The scalaron mass squared equals $f'(0) / (3 f''(0))$. -/
theorem scalaronMassSq_eq_ratio (sigma : ℝ) {alpha : ℝ} (hα : alpha ≠ 0) :
    deriv (starobinskyPoly sigma alpha) 0 /
        (3 * deriv (deriv (starobinskyPoly sigma alpha)) 0) =
      scalaronMassSq sigma alpha := by
  rw [show deriv (starobinskyPoly sigma alpha) = starobinskyPolyDeriv sigma alpha from
      funext fun r ↦ (hasDerivAt_starobinskyPoly sigma alpha r).deriv,
    (hasDerivAt_starobinskyPolyDeriv sigma alpha 0).deriv,
    starobinskyPolyDeriv_apply, mul_zero, add_zero, scalaronMassSq_def]
  field_simp [hα]; ring

/-- Negating `sigma` negates `scalaronMassSq`. -/
theorem scalaronMassSq_neg_left (sigma alpha : ℝ) :
    scalaronMassSq (-sigma) alpha = -scalaronMassSq sigma alpha := by
  simp only [scalaronMassSq_def, neg_div]

section MetricLagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Starobinsky quadratic curvature Lagrangian $L_g(x) = \sigma R[g](x) + \alpha R[g](x)^2$. -/
def starobinskyLagrangian (sigma alpha : ℝ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) : ℝ :=
  starobinskyPoly sigma alpha (g.scalarCurvature g.leviCivitaConnection x)

/-- Unfolding formula for `starobinskyLagrangian`. -/
theorem starobinskyLagrangian_def (sigma alpha : ℝ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    starobinskyLagrangian sigma alpha g = fun x ↦
      starobinskyPoly sigma alpha (g.scalarCurvature g.leviCivitaConnection x) := by rfl

/-- Pointwise evaluation of `starobinskyLagrangian`. -/
@[simp] theorem starobinskyLagrangian_apply (sigma alpha : ℝ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    starobinskyLagrangian sigma alpha g x =
      starobinskyPoly sigma alpha (g.scalarCurvature g.leviCivitaConnection x) := by rfl

end MetricLagrangian

/-- Scalar–tensor Legendre Lagrangian $L(\Phi, R) = \Phi R - (\Phi - \sigma)^2 / (4\alpha)$. -/
def scalarTensorLagrangian (sigma alpha Phi R : ℝ) : ℝ :=
  Phi * R - (Phi - sigma) ^ 2 / (4 * alpha)

/-- Unfolding formula for `scalarTensorLagrangian`. -/
theorem scalarTensorLagrangian_def (sigma alpha : ℝ) :
    scalarTensorLagrangian sigma alpha = fun Phi R ↦
      Phi * R - (Phi - sigma) ^ 2 / (4 * alpha) := by rfl

/-- Pointwise evaluation of `scalarTensorLagrangian`. -/
@[simp] theorem scalarTensorLagrangian_apply (sigma alpha Phi R : ℝ) :
    scalarTensorLagrangian sigma alpha Phi R =
      Phi * R - (Phi - sigma) ^ 2 / (4 * alpha) := by rfl

/-- Derivative of `scalarTensorLagrangian` with respect to the auxiliary scalar `Phi`. -/
theorem hasDerivAt_scalarTensorLagrangian (sigma : ℝ) {alpha : ℝ} (hα : alpha ≠ 0) (Phi R : ℝ) :
    HasDerivAt (fun p : ℝ ↦ scalarTensorLagrangian sigma alpha p R)
      (R - (Phi - sigma) / (2 * alpha)) Phi := by
  convert ((hasDerivAt_id Phi).mul_const R).sub
    ((((hasDerivAt_id Phi).sub_const sigma).pow 2).div_const (4 * alpha)) using 1
  · ext p; simp [scalarTensorLagrangian_apply]
  · simp only [id_eq, one_mul, Nat.cast_ofNat]; field_simp; ring

/-- Stationarity of `scalarTensorLagrangian` in `Phi` is equivalent to $\Phi = f'(R)$. -/
theorem scalarTensorLagrangian_stationary_iff {sigma alpha Phi R : ℝ} (hα : alpha ≠ 0) :
    deriv (fun p : ℝ ↦ scalarTensorLagrangian sigma alpha p R) Phi = 0 ↔
      Phi = starobinskyPolyDeriv sigma alpha R := by
  rw [(hasDerivAt_scalarTensorLagrangian sigma hα Phi R).deriv, sub_eq_zero,
    starobinskyPolyDeriv_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; field_simp; ring⟩
  have h' := congrArg (2 * alpha * ·) h
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hα)] at h'; linarith

/-- On $\Phi = \sigma + 2\alpha R$, `scalarTensorLagrangian` equals `starobinskyPoly`. -/
theorem scalarTensorLagrangian_eq_starobinskyPoly {sigma alpha R : ℝ} (hα : alpha ≠ 0) :
    scalarTensorLagrangian sigma alpha (starobinskyPolyDeriv sigma alpha R) R =
      starobinskyPoly sigma alpha R := by
  rw [scalarTensorLagrangian_apply, starobinskyPolyDeriv_apply, starobinskyPoly_apply]
  field_simp; ring

/-- For `0 < alpha`, `scalarTensorLagrangian` is globally bounded above by `starobinskyPoly`,
with equality iff $\Phi = \sigma + 2 \alpha R$. -/
theorem scalarTensorLagrangian_le_starobinskyPoly {sigma alpha Phi R : ℝ} (hα : 0 < alpha) :
    scalarTensorLagrangian sigma alpha Phi R ≤ starobinskyPoly sigma alpha R ∧
      (scalarTensorLagrangian sigma alpha Phi R = starobinskyPoly sigma alpha R ↔
        Phi = starobinskyPolyDeriv sigma alpha R) := by
  have h4α : 0 < 4 * alpha := by positivity
  have hdiff : starobinskyPoly sigma alpha R - scalarTensorLagrangian sigma alpha Phi R =
      (Phi - starobinskyPolyDeriv sigma alpha R) ^ 2 / (4 * alpha) := by
    rw [starobinskyPoly_apply, scalarTensorLagrangian_apply, starobinskyPolyDeriv_apply]
    field_simp; ring
  refine ⟨by linarith [div_nonneg (sq_nonneg (Phi - starobinskyPolyDeriv sigma alpha R)) h4α.le],
    by rw [eq_comm, ← sub_eq_zero, hdiff, div_eq_zero_iff, sq_eq_zero_iff,
      or_iff_left h4α.ne', sub_eq_zero]⟩

end StarobinskyAndLegendre

/-! ### 2. Minkowski Dispersion Relation and Tachyonic Mode Test -/

section MinkowskiDispersion

private lemma sum_one_two_three (f : Fin 4 → ℝ) :
    ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), f i = f 1 + f 2 + f 3 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma hessian_minkowskiMetric4_basis_eq_fderiv
    {ψ : E4 → ℝ} (hψ : ContMDiff R4 𝓘(ℝ, ℝ) ∞ ψ) (x v : E4) :
    minkowskiMetric4.hessian ψ x ((NormedSpace.fromTangentSpace x).symm v)
        ((NormedSpace.fromTangentSpace x).symm v) =
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) x v := by
  let V : Π y : E4, TangentSpace R4 y := fun y ↦ (NormedSpace.fromTangentSpace y).symm v
  have hV : MDiffAt (T% V) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v)
  have hhess := minkowskiMetric4.hessian_apply_eq_mvfderiv_sub hψ V hV (x := x)
  have hlc : minkowskiMetric4.leviCivitaConnection V x (V x) = 0 := by
    rw [minkowskiMetric4_def, leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hV (V x)]
    have hf := leviCivitaConnection_eq_fderiv_model_space (x := x) (differentiableAt_const v) v
    change tangentSpaceCastModel R4 x (CovariantDerivative.leviCivitaConnection R4 E4 V x (V x)) =
      fderiv ℝ (V : E4 → E4) x v at hf
    rw [show fderiv ℝ (V : E4 → E4) x = 0 from fderiv_const_apply v, zero_apply] at hf
    exact (tangentSpaceCastModel R4 x).injective (hf.trans (map_zero _).symm)
  rwa [hlc, map_zero, sub_zero, show (fun y ↦ mvfderiv R4 ψ y (V y)) = fun y ↦ fderiv ℝ ψ y v
    from funext fun y ↦ by rw [mvfderiv_eq_fderiv]; rfl, mvfderiv_eq_fderiv] at hhess

/-- On 4D Minkowski space `minkowskiMetric4`, the d'Alembertian of a smooth scalar field `ψ`
equals `-(∂₀² ψ) + ∂₁² ψ + ∂₂² ψ + ∂₃² ψ`. -/
theorem minkowskiMetric4_dalembertian_eq_sum_fderiv
    {ψ : E4 → ℝ} (hψ : ContMDiff R4 𝓘(ℝ, ℝ) ∞ ψ) (x : E4) :
    minkowskiMetric4.dalembertian ψ x =
      -(fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.basisFun (Fin 4) ℝ 0)) x
          (EuclideanSpace.basisFun (Fin 4) ℝ 0)) +
        ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.basisFun (Fin 4) ℝ i)) x
            (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let bT : Module.Basis (Fin 4) ℝ (TangentSpace R4 x) :=
    (e4).toBasis.map (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
  have hb (i j : Fin 4) :
      (minkowskiMetric4 x).toBilinForm (bT i) (bT j) = if i = j then sign4 i else 0 := by
    have hbi (k : Fin 4) : NormedSpace.fromTangentSpace x (bT k) = e4 k := by simp [bT]
    change minkowskiMetric4 x (bT i) (bT j) = if i = j then sign4 i else 0
    rw [minkowskiMetric4_apply, minkowskiBilin4CLM_apply, hbi i, hbi j]
    fin_cases i <;> fin_cases j <;> simp [sign4]
  rw [← minkowskiMetric4.metricTrace_hessian_eq_dalembertian ψ x,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (minkowskiMetric4.nondegenerate x)
      (minkowskiMetric4.hessian ψ x) bT sign4 sign4_sq hb]
  have hterm (i : Fin 4) : sign4 i * minkowskiMetric4.hessian ψ x (bT i) (bT i) =
      sign4 i * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (e4 i)) x (e4 i) := by
    rw [show bT i = (NormedSpace.fromTangentSpace x).symm (e4 i) from by simp [bT],
      hessian_minkowskiMetric4_basis_eq_fderiv hψ x (e4 i)]
  simp_rw [hterm]; rw [Fin.sum_univ_four, sum_one_two_three]; simp [sign4]; ring

private lemma minkowskiMetric4_dalembertian_comp_clm
    {φ φ' φ'' : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h1 : ∀ t, HasDerivAt φ (φ' t) t) (h2 : ∀ t, HasDerivAt φ' (φ'' t) t)
    (L : E4 →L[ℝ] ℝ) (x : E4) :
    minkowskiMetric4.dalembertian (fun y ↦ φ (L y)) x =
      (-(L (e4 0)) ^ 2 + ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), (L (e4 i)) ^ 2) * φ'' (L x) := by
  have hψ : ContMDiff R4 𝓘(ℝ, ℝ) ∞ (fun y ↦ φ (L y)) :=
    (contMDiff_iff_contDiff (n := ∞)).2 (hφ.comp L.contDiff)
  rw [minkowskiMetric4_dalembertian_eq_sum_fderiv hψ x]
  have hfd2 (v : E4) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ φ (L z)) y v) x v = φ'' (L x) * (L v) ^ 2 := by
    have hfun : (fun y ↦ fderiv ℝ (fun z ↦ φ (L z)) y v) = fun y ↦ φ' (L y) * L v :=
      funext fun y ↦ by
        have hd : HasFDerivAt (fun z ↦ φ (L z)) (φ' (L y) • L) y :=
          (h1 (L y)).comp_hasFDerivAt y L.hasFDerivAt
        rw [hd.fderiv]; simp [smul_eq_mul]
    have hd : HasFDerivAt (fun y ↦ φ' (L y) * L v) (L v • φ'' (L x) • L) x :=
      ((h2 (L x)).comp_hasFDerivAt x L.hasFDerivAt).mul_const (L v)
    rw [hfun, hd.fderiv]; simp [smul_eq_mul]; ring
  simp_rw [hfd2, sum_one_two_three]; ring

/-- Exact d'Alembertian formula on a 4D Minkowski plane wave
$\psi(x) = \cos(\omega_0 x_0 - (k_1 x_1 + k_2 x_2 + k_3 x_3))$. -/
theorem minkowskiMetric4_dalembertian_cos_eq (ω₀ k₁ k₂ k₃ : ℝ) (x : E4) :
    minkowskiMetric4.dalembertian
        (fun y : E4 ↦ Real.cos (ω₀ * y 0 - (k₁ * y 1 + k₂ * y 2 + k₃ * y 3))) x =
      (ω₀ ^ 2 - (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2)) *
        Real.cos (ω₀ * x 0 - (k₁ * x 1 + k₂ * x 2 + k₃ * x 3)) := by
  let L : E4 →L[ℝ] ℝ := ω₀ • p4 0 - (k₁ • p4 1 + k₂ • p4 2 + k₃ • p4 3)
  have hL (y : E4) : L y = ω₀ * y 0 - (k₁ * y 1 + k₂ * y 2 + k₃ * y 3) := by
    simp [L, EuclideanSpace.proj, smul_eq_mul]
  have hfun : (fun y : E4 ↦ Real.cos (ω₀ * y 0 - (k₁ * y 1 + k₂ * y 2 + k₃ * y 3))) =
      fun y ↦ Real.cos (L y) := funext fun y ↦ congrArg Real.cos (hL y).symm
  rw [hfun, minkowskiMetric4_dalembertian_comp_clm (φ := Real.cos) (φ' := fun t ↦ -Real.sin t)
    (φ'' := fun t ↦ -Real.cos t) Real.contDiff_cos Real.hasDerivAt_cos
    (fun t ↦ (Real.hasDerivAt_sin t).neg) L x, sum_one_two_three]
  simp only [hL, EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.isValue]; norm_num; ring

/-- **Minkowski dispersion relation**: a plane wave
$\psi(x) = \cos(\omega_0 x_0 - (k_1 x_1 + k_2 x_2 + k_3 x_3))$ solves $(\Box_g - m^2)\psi = 0$
everywhere on 4D Minkowski space iff $\omega_0^2 = k_1^2 + k_2^2 + k_3^2 + m^2$. -/
theorem minkowskiMetric4_dalembertian_cos (ω₀ k₁ k₂ k₃ m2 : ℝ) :
    (∀ x : E4,
      minkowskiMetric4.dalembertian
          (fun y : E4 ↦ Real.cos (ω₀ * y 0 - (k₁ * y 1 + k₂ * y 2 + k₃ * y 3))) x -
        m2 * Real.cos (ω₀ * x 0 - (k₁ * x 1 + k₂ * x 2 + k₃ * x 3)) = 0) ↔
      ω₀ ^ 2 = k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 + m2 := by
  refine ⟨fun h ↦ ?_, fun h x ↦ by rw [minkowskiMetric4_dalembertian_cos_eq, h]; ring⟩
  have h0 := h 0; rw [minkowskiMetric4_dalembertian_cos_eq] at h0
  simp only [PiLp.zero_apply, mul_zero, add_zero, sub_zero, Real.cos_zero, mul_one] at h0; linarith

/-- **Tachyonic exponential mode**: whenever $m^2 < 0$, taking $\gamma = \sqrt{-m^2} > 0$,
$\psi(x) = \exp(\gamma x_0)$ is smooth, solves $\Box_{g_M}\psi = m^2 \psi$ everywhere, and grows
unboundedly along the future timelike coordinate axis. -/
theorem exists_tachyonic_mode_of_neg_massSq {m2 : ℝ} (hm2 : m2 < 0) :
    ∃ ψ : E4 → ℝ,
      ContMDiff R4 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ x : E4, minkowskiMetric4.dalembertian ψ x = m2 * ψ x) ∧
      Filter.Tendsto
        (fun t : ℝ ↦ ψ (t • EuclideanSpace.basisFun (Fin 4) ℝ 0)) Filter.atTop Filter.atTop ∧
      (∀ B : ℝ, ∃ x : E4, B < ψ x) := by
  let γ : ℝ := Real.sqrt (-m2)
  have hγpos : 0 < γ := Real.sqrt_pos.mpr (neg_pos.mpr hm2)
  let L : E4 →L[ℝ] ℝ := γ • p4 0
  have hL (y : E4) : L y = γ * y 0 := by simp [L, EuclideanSpace.proj, smul_eq_mul]
  let ψ : E4 → ℝ := fun y ↦ Real.exp (L y)
  have htend : Filter.Tendsto (fun t : ℝ ↦ ψ (t • e4 0)) Filter.atTop Filter.atTop := by
    rw [show (fun t : ℝ ↦ ψ (t • e4 0)) = fun t ↦ Real.exp (γ * t) from
      funext fun t ↦ by simp [ψ, hL, smul_eq_mul]]
    exact Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hγpos Filter.tendsto_id)
  refine ⟨ψ, (contMDiff_iff_contDiff (n := ∞)).2 (Real.contDiff_exp.comp L.contDiff),
    fun x ↦ ?_, htend, fun B ↦ by
      obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop B).exists; exact ⟨t • e4 0, ht⟩⟩
  rw [minkowskiMetric4_dalembertian_comp_clm (φ := Real.exp) (φ' := Real.exp)
    (φ'' := Real.exp) Real.contDiff_exp Real.hasDerivAt_exp Real.hasDerivAt_exp L x,
    sum_one_two_three]
  simp only [hL, EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.isValue]; norm_num
  rw [← neg_mul, show -γ ^ 2 = m2 by linarith [Real.sq_sqrt (neg_pos.mpr hm2).le]]
  dsimp only [ψ]; rw [hL x]

end MinkowskiDispersion

/-! ### 3. Branchwise Spectral Dichotomy and Rescaling Impossibility -/

section BranchwiseDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Sign-reversal transformation of the Starobinsky Lagrangian**: replacing $g \mapsto -g$
effectively replaces $(\sigma, \alpha) \mapsto (-\sigma, \alpha)$. -/
theorem starobinskyLagrangian_negNondegenerateMetric (sigma alpha : ℝ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    starobinskyLagrangian sigma alpha (negNondegenerateMetric g) x =
      starobinskyLagrangian (-sigma) alpha g x := by
  rw [starobinskyLagrangian_apply, starobinskyLagrangian_apply, starobinskyPoly_apply,
    starobinskyPoly_apply, negNondegenerateMetric_scalarCurvature_leviCivita]
  ring

/-- The volume measure is invariant under $g \mapsto -g$ (`negNondegenerateMetric_volume`), so
the integrated Starobinsky action flips $\sigma \mapsto -\sigma$ while retaining $\alpha$. -/
theorem integral_starobinskyLagrangian_negNondegenerateMetric [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] (sigma alpha : ℝ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ∫ x, starobinskyLagrangian sigma alpha (negNondegenerateMetric g) x
        ∂(negNondegenerateMetric g).volume =
      ∫ x, starobinskyLagrangian (-sigma) alpha g x ∂g.volume := by
  rw [negNondegenerateMetric_volume]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦
      starobinskyLagrangian_negNondegenerateMetric sigma alpha g x)

/-- **Branchwise spectral dichotomy**: for $\sigma > 0$ and $\alpha > 0$, $(1, 3)$ has
$f'(0) > 0$ and $m_0^2 > 0$, whereas $(3, 1)$ has $\widetilde{f}'(0) < 0$ and
$\widetilde{m}_0^2 < 0$. -/
theorem branchwise_spectral_dichotomy {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha) :
    (0 < starobinskyPolyDeriv sigma alpha 0 ∧ 0 < scalaronMassSq sigma alpha) ∧
      (starobinskyPolyDeriv (-sigma) alpha 0 < 0 ∧ scalaronMassSq (-sigma) alpha < 0) := by
  have hm : 0 < scalaronMassSq sigma alpha := by rw [scalaronMassSq_def]; positivity
  refine ⟨⟨by simpa [starobinskyPolyDeriv_apply] using hσ, hm⟩,
    ⟨by simpa [starobinskyPolyDeriv_apply] using hσ, ?_⟩⟩
  rw [scalaronMassSq_neg_left]; linarith

/-- Multiplying the Starobinsky polynomial by any nonzero constant `c` preserves
`scalaronMassSq`. -/
theorem scalaronMassSq_smul {c : ℝ} (hc : c ≠ 0) (sigma : ℝ) {alpha : ℝ} (hα : alpha ≠ 0) :
    scalaronMassSq (c * sigma) (c * alpha) = scalaronMassSq sigma alpha := by
  simp only [scalaronMassSq_def]
  field_simp [hc, hα]

/-- Rescaling the opposite-branch Starobinsky polynomial by `c ≠ 0` preserves
$\widetilde{m}_0^2 = -\sigma/(6\alpha)$. -/
theorem scalaronMassSq_neg_smul {c : ℝ} (hc : c ≠ 0) (sigma : ℝ) {alpha : ℝ} (hα : alpha ≠ 0) :
    scalaronMassSq (-c * sigma) (c * alpha) = -(sigma / (6 * alpha)) := by
  rw [show -c * sigma = c * (-sigma) by ring, scalaronMassSq_smul hc (-sigma) hα,
    scalaronMassSq_neg_left, scalaronMassSq_def]

/-- **Rescaling impossibility**: for $\sigma > 0$ and $\alpha > 0$, no overall nonzero rescaling
$c \cdot (-\sigma R + \alpha R^2)$ makes both $c(-\sigma) > 0$ and the scalaron mass squared
positive. -/
theorem not_exists_rescaling_viable {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧ 0 < c * (-sigma) ∧ 0 < scalaronMassSq (-c * sigma) (c * alpha) := by
  rintro ⟨c, hc, _, hm⟩
  rw [scalaronMassSq_neg_smul hc sigma hα.ne'] at hm
  linarith [show 0 < sigma / (6 * alpha) by positivity]

/-- **Tachyonic scalaron mode on the opposite `(3, 1)` branch**: for $\sigma, \alpha > 0$, the
opposite-branch scalaron mass squared is negative and admits an exponentially growing mode on 4D
Minkowski space. -/
theorem exists_tachyonic_scalaron_mode_opposite_branch {sigma alpha : ℝ}
    (hσ : 0 < sigma) (hα : 0 < alpha) :
    ∃ ψ : E4 → ℝ,
      ContMDiff R4 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ x : E4, minkowskiMetric4.dalembertian ψ x = scalaronMassSq (-sigma) alpha * ψ x) ∧
      Filter.Tendsto
        (fun t : ℝ ↦ ψ (t • EuclideanSpace.basisFun (Fin 4) ℝ 0)) Filter.atTop Filter.atTop ∧
      (∀ B : ℝ, ∃ x : E4, B < ψ x) :=
  exists_tachyonic_mode_of_neg_massSq (branchwise_spectral_dichotomy hσ hα).2.2

end BranchwiseDichotomy

/-! ### 4. Explicit Curved Non-Flat 4D Lorentzian Witness (`curvedMetric4`) -/

section CurvedWitness

/-- Bilinear form field $g_x(u, v) = -u_0 v_0 + (1 + x_0^2) u_1 v_1 + u_2 v_2 + u_3 v_3$ on
`EuclideanSpace ℝ (Fin 4)`. -/
def curvedBilin4CLM (x : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  minkowskiBilin4CLM + (x 0 ^ 2) • (p4 1).smulRight (p4 1)

/-- Unfolding formula for `curvedBilin4CLM`. -/
theorem curvedBilin4CLM_def (x : E4) :
    curvedBilin4CLM x = minkowskiBilin4CLM + (x 0 ^ 2) • (p4 1).smulRight (p4 1) := by rfl

/-- Coordinate evaluation of `curvedBilin4CLM`. -/
@[simp] theorem curvedBilin4CLM_apply (x u v : E4) :
    curvedBilin4CLM x u v =
      -(u 0 * v 0) + (1 + x 0 ^ 2) * (u 1 * v 1) + u 2 * v 2 + u 3 * v 3 := by
  simp only [curvedBilin4CLM, add_apply, minkowskiBilin4CLM_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
  ring

/-- Symmetry of `curvedBilin4CLM x`. -/
theorem curvedBilin4CLM_isSymm (x : E4) : (curvedBilin4CLM x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, curvedBilin4CLM_apply]; ring⟩

/-- Nondegeneracy of `curvedBilin4CLM x` for every $x \in \mathbb{R}^4$. -/
theorem curvedBilin4CLM_nondegenerate (x : E4) : (curvedBilin4CLM x).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : E4, (∀ v, (curvedBilin4CLM x).toBilinForm u v = 0) → u = 0 := by
    intro u hu; ext i
    have hi : curvedBilin4CLM x u (e4 i) = 0 := hu (e4 i)
    rw [curvedBilin4CLM_apply] at hi
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_one,
      mul_zero, neg_zero, add_zero, zero_add, neg_eq_zero, mul_eq_zero, PiLp.zero_apply] at hi ⊢
    all_goals first | exact hi | exact hi.resolve_left (by positivity)
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [← (curvedBilin4CLM_isSymm x).eq]; exact hv u⟩

private lemma contDiff_curvedBilin4CLM : ContDiff ℝ ∞ curvedBilin4CLM := by
  change ContDiff ℝ ∞ fun x : E4 ↦ minkowskiBilin4CLM + (p4 0 x ^ 2) • (p4 1).smulRight (p4 1)
  exact contDiff_const.add (((p4 0).contDiff.pow 2).smul contDiff_const)

/-- Explicit curved 4D Lorentzian metric $ds^2 = -dt^2 + (1 + t^2) dx_1^2 + dx_2^2 + dx_3^2$
on `EuclideanSpace ℝ (Fin 4)`. -/
def curvedMetric4 : ContMDiffNondegenerateMetric (I := R4) (M := E4) where
  toContMDiffSection := ⟨curvedBilin4CLM, fun a ↦ by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id,
      (contDiff_curvedBilin4CLM.contMDiff.contMDiffAt (x := a)).congr_of_eventuallyEq ?_⟩
    let T := trivializationAt (E4 →L[ℝ] ℝ) (fun y : E4 ↦ TangentSpace R4 y →L[ℝ] ℝ) a
    filter_upwards [T.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ a)] with x hx₂
    ext u v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space]
    change (T.continuousLinearMapAt ℝ x (curvedBilin4CLM x u : TangentSpace R4 x →L[ℝ] ℝ)) v = _
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
    dsimp only; rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]; rfl⟩
  symm := curvedBilin4CLM_isSymm
  nondegenerate := curvedBilin4CLM_nondegenerate

/-- Unfolding formula for `curvedMetric4`. -/
theorem curvedMetric4_def : curvedMetric4.toContMDiffSection.toFun = curvedBilin4CLM := by rfl

/-- Pointwise evaluation of `curvedMetric4`. -/
@[simp] theorem curvedMetric4_apply (x : E4) (u v : TangentSpace R4 x) :
    curvedMetric4 x u v =
      curvedBilin4CLM x (NormedSpace.fromTangentSpace x u)
        (NormedSpace.fromTangentSpace x v) := by rfl

/-- At the origin `0`, `curvedMetric4` coincides with `minkowskiMetric4`. -/
theorem curvedMetric4_zero : curvedMetric4 0 = minkowskiMetric4 0 := by
  ext u v
  simp only [curvedMetric4_apply, minkowskiMetric4_apply, curvedBilin4CLM_apply,
    minkowskiBilin4CLM_apply, PiLp.zero_apply]; ring

/-- `curvedMetric4` is a 4D Lorentzian metric of signature `(3, 1)` everywhere. -/
theorem isLorentzianMetric_curvedMetric4 : IsLorentzianMetric 3 curvedMetric4 := by
  rw [isLorentzianMetric_iff]; intro x
  have h0 : curvedMetric4.signature 0 = minkowskiMetric4.signature 0 := Prod.ext
    (by simp only [ContMDiffNondegenerateMetric.signature_fst, curvedMetric4_zero])
    (by simp only [ContMDiffNondegenerateMetric.signature_snd, curvedMetric4_zero])
  rw [curvedMetric4.signature_eq x 0, h0]
  exact (isLorentzianMetric_iff 3 minkowskiMetric4).1 isLorentzianMetric_minkowskiMetric4 0

/-- The sign-reversed curved metric `negNondegenerateMetric curvedMetric4` has signature
`(1, 3)` everywhere. -/
theorem negNondegenerateMetric_curvedMetric4_signature (x : E4) :
    (negNondegenerateMetric curvedMetric4).signature x = (1, 3) :=
  (negNondegenerateMetric_isLorentzianMetric_swap curvedMetric4).1
    isLorentzianMetric_curvedMetric4 x

/-- Christoffel one-form $\Gamma_x(u, v) = (u_1 v_1 x_0) e_0 + \frac{(u_0 v_1 + u_1 v_0) x_0}{1 +
x_0^2} e_1$ for `curvedMetric4`. -/
def curvedGamma (x : E4) : TangentSpace R4 x →L[ℝ] TangentSpace R4 x →L[ℝ] TangentSpace R4 x :=
  let φ := (NormedSpace.fromTangentSpace x).toContinuousLinearMap
  let ψ := (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap
  let p₀ := (p4 0).comp φ; let p₁ := (p4 1).comp φ; let c₁ : ℝ := x 0 / (1 + x 0 ^ 2)
  p₁.smulRight (p₁.smulRight (x 0 • ψ (e4 0))) +
    p₀.smulRight (p₁.smulRight (c₁ • ψ (e4 1))) + p₁.smulRight (p₀.smulRight (c₁ • ψ (e4 1)))

/-- Coordinate evaluation of `curvedGamma`. -/
@[simp] theorem curvedGamma_apply (x : E4) (u v : TangentSpace R4 x) :
    curvedGamma x u v =
      (NormedSpace.fromTangentSpace x).symm
        (((NormedSpace.fromTangentSpace x u) 1 * (NormedSpace.fromTangentSpace x v) 1 * x 0) •
            e4 0 +
          (((NormedSpace.fromTangentSpace x u) 0 * (NormedSpace.fromTangentSpace x v) 1 +
            (NormedSpace.fromTangentSpace x u) 1 * (NormedSpace.fromTangentSpace x v) 0) *
            (x 0 / (1 + x 0 ^ 2))) • e4 1) := by
  refine (NormedSpace.fromTangentSpace x).injective ?_
  simp only [curvedGamma, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, EuclideanSpace.proj,
    PiLp.proj_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
    add_assoc]
  congr 1; · congr 1; ring
  · rw [← add_smul]; congr 1; ring

/-- Symmetry of `curvedGamma` in its two tangent arguments. -/
theorem curvedGamma_symm (x : E4) (u v : TangentSpace R4 x) :
    curvedGamma x u v = curvedGamma x v u := by
  simp only [curvedGamma_apply]
  refine congrArg (NormedSpace.fromTangentSpace x).symm (congrArg₂ (· + ·) ?_ ?_) <;>
    congr 1 <;> ring

/-- Vanishing of `curvedGamma` at the origin `0`. -/
theorem curvedGamma_zero (u v : TangentSpace R4 (0 : E4)) : curvedGamma 0 u v = 0 := by
  simp [curvedGamma_apply]

/-- Explicit Levi-Civita covariant derivative $\nabla = D + \Gamma$ for `curvedMetric4`. -/
def curvedCov : CovariantDerivative R4 E4 (fun x : E4 ↦ TangentSpace R4 x) :=
  (CovariantDerivative.leviCivitaConnection R4 E4).addOneForm curvedGamma

/-- Unfolding formula for `curvedCov`. -/
theorem curvedCov_def :
    curvedCov = (CovariantDerivative.leviCivitaConnection R4 E4).addOneForm curvedGamma := by rfl

/-- Evaluation of `curvedCov` on a vector field `Y` at `x` along `v`. -/
theorem curvedCov_apply (Y : Π x : E4, TangentSpace R4 x) (x : E4) (v : TangentSpace R4 x) :
    curvedCov Y x v =
      CovariantDerivative.leviCivitaConnection R4 E4 Y x v + curvedGamma x (Y x) v := by rfl

private lemma fderiv_curvedBilin4CLM_apply (y u w v : E4) :
    fderiv ℝ curvedBilin4CLM y v u w = 2 * y 0 * v 0 * (u 1 * w 1) := by
  rw [← TauCeti.fderiv_clm_apply_const_apply₂
    (contDiff_curvedBilin4CLM.differentiable (by simp) y) u w v]
  have hd : HasFDerivAt (fun z : E4 ↦ curvedBilin4CLM z u w) _ y :=
    ((hasFDerivAt_const (-(u 0 * w 0) + u 1 * w 1 + u 2 * w 2 + u 3 * w 3) y).add
      (((p4 0).hasFDerivAt.pow 2).const_mul (u 1 * w 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.add_apply, curvedBilin4CLM_apply, EuclideanSpace.proj, PiLp.proj_apply]
        ring)
  rw [hd.fderiv]
  simp only [zero_add, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
    Nat.reduceSub, pow_one]; ring

/-- `curvedCov` is a Levi-Civita connection of `curvedMetric4`. -/
theorem isLeviCivitaConnection_curvedCov : curvedMetric4.IsLeviCivitaConnection curvedCov := by
  refine ⟨?_, ?_⟩
  · rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro y Y Z hY hZ v
    let Y' : E4 → E4 := fun z ↦ NormedSpace.fromTangentSpace z (Y z)
    let Z' : E4 → E4 := fun z ↦ NormedSpace.fromTangentSpace z (Z z)
    let v' : E4 := NormedSpace.fromTangentSpace y v
    have hfY : DifferentiableAt ℝ Y' y :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hfZ : DifferentiableAt ℝ Z' y :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    have hlc (W : Π z : E4, TangentSpace R4 z) (hW : MDiffAt (T% W) y) :
        NormedSpace.fromTangentSpace y (CovariantDerivative.leviCivitaConnection R4 E4 W y v) =
          fderiv ℝ (fun z ↦ NormedSpace.fromTangentSpace z (W z)) y v' := by
      have h := leviCivitaConnection_eq_fderiv_model_space (V := W)
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hW) v'
      rwa [show (fun z ↦ NormedSpace.fromTangentSpace z (W z)) = (W : E4 → E4) from
        funext fun z ↦ NormedSpace.fromTangentSpace_apply z (W z)]
    rw [show (fun z ↦ curvedMetric4 z (Y z) (Z z)) = fun z ↦ curvedBilin4CLM z (Y' z) (Z' z)
        from rfl, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    change fderiv ℝ (fun z ↦ curvedBilin4CLM z (Y' z) (Z' z)) y v' = _
    rw [TauCeti.fderiv_bilin_apply (contDiff_curvedBilin4CLM.differentiable (by simp) y) hfY hfZ,
      fderiv_curvedBilin4CLM_apply]
    simp only [curvedMetric4_apply, curvedCov_apply, map_add, add_apply, hlc Y hY, hlc Z hZ,
      curvedGamma_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hc : curvedBilin4CLM y ((Y' y 1 * v' 1 * y 0) • e4 0 +
          ((Y' y 0 * v' 1 + Y' y 1 * v' 0) * (y 0 / (1 + y 0 ^ 2))) • e4 1) (Z' y) +
        curvedBilin4CLM y (Y' y) ((Z' y 1 * v' 1 * y 0) • e4 0 +
          ((Z' y 0 * v' 1 + Z' y 1 * v' 0) * (y 0 / (1 + y 0 ^ 2))) • e4 1) =
        2 * y 0 * v' 0 * (Y' y 1 * Z' y 1) := by
      have hpos : 1 + y 0 ^ 2 ≠ 0 := by positivity
      simp only [curvedBilin4CLM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.isValue]
      norm_num; field_simp; ring
    dsimp only [Y', Z', v'] at hc ⊢; rw [map_add, add_apply, map_add] at hc; linarith [hc]
  · rw [← CovariantDerivative.isTorsionFree_iff_torsion_eq_zero]
    exact CovariantDerivative.isTorsionFree_addOneForm
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero R4)) curvedGamma_symm

/-- `curvedMetric4.leviCivitaConnection` agrees with `curvedCov` on every differentiable vector
field. -/
theorem curvedMetric4_leviCivitaConnection_eq
    {Y : Π x : E4, TangentSpace R4 x} {x : E4} (hY : MDiffAt (T% Y) x) (v : TangentSpace R4 x) :
    curvedMetric4.leviCivitaConnection Y x v = curvedCov Y x v :=
  curvedMetric4.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    isLeviCivitaConnection_curvedCov hY v

private lemma hasFDerivAt_curvedGamma_zero (w v : E4) :
    HasFDerivAt (fun y : E4 ↦ NormedSpace.fromTangentSpace y
        (curvedGamma y ((NormedSpace.fromTangentSpace y).symm w)
          ((NormedSpace.fromTangentSpace y).symm v)))
      ((p4 0).smulRight ((w 1 * v 1) • e4 0 + (w 0 * v 1 + w 1 * v 0) • e4 1)) 0 := by
  have hq : HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2)) 1 0 := by
    have hd := (hasDerivAt_id (0 : ℝ)).div
      ((hasDerivAt_const 0 (1 : ℝ)).add (hasDerivAt_pow 2 0)) (by norm_num)
    rw [show (fun t : ℝ ↦ t / (1 + t ^ 2)) = id / ((fun _ ↦ 1) + (· ^ 2)) from rfl]
    convert hd using 1; norm_num
  have hqF : HasFDerivAt (fun y : E4 ↦ y 0 / (1 + y 0 ^ 2)) (p4 0) 0 := by
    have h1 := hq.comp_hasFDerivAt (0 : E4) (p4 0).hasFDerivAt; rw [one_smul] at h1; exact h1
  refine ((((p4 0).hasFDerivAt.const_mul (w 1 * v 1)).smul_const (e4 0)).add
    ((hqF.const_mul (w 0 * v 1 + w 1 * v 0)).smul_const (e4 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [curvedGamma_apply]) |>.congr_fderiv ?_
  ext u i; simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.proj, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Riemann curvature tensor of `curvedMetric4` at the origin `0`. -/
theorem curvedMetric4_curvatureTensor_zero (u v w : TangentSpace R4 (0 : E4)) :
    curvedMetric4.leviCivitaConnection.curvatureTensor 0 u v w =
      (NormedSpace.fromTangentSpace (0 : E4)).symm
        (((NormedSpace.fromTangentSpace 0 u) 0 * (NormedSpace.fromTangentSpace 0 v) 1 -
          (NormedSpace.fromTangentSpace 0 u) 1 * (NormedSpace.fromTangentSpace 0 v) 0) •
          ((NormedSpace.fromTangentSpace 0 w) 1 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
            (NormedSpace.fromTangentSpace 0 w) 0 • EuclideanSpace.basisFun (Fin 4) ℝ 1)) := by
  let u₀ := NormedSpace.fromTangentSpace (0 : E4) u
  let v₀ := NormedSpace.fromTangentSpace (0 : E4) v
  let w₀ := NormedSpace.fromTangentSpace (0 : E4) w
  let C (a : E4) : Π y : E4, TangentSpace R4 y := fun y ↦ (NormedSpace.fromTangentSpace y).symm a
  have hC (a : E4) : CMDiff ∞ (T% (C a)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  let cov₀ := CovariantDerivative.leviCivitaConnection R4 E4
  have hcov₀ (a y : E4) (z : TangentSpace R4 y) : cov₀ (C a) y z = 0 := by
    have hf := leviCivitaConnection_eq_fderiv_model_space (x := y) (V := C a)
      (differentiableAt_const a) (NormedSpace.fromTangentSpace y z)
    rw [show fderiv ℝ (C a : E4 → E4) y = 0 from fderiv_const_apply a, zero_apply] at hf
    exact (tangentSpaceCastModel R4 y).injective (hf.trans (map_zero _).symm)
  have hdiff_g (a b : E4) : MDiffAt (T% (fun y ↦ curvedGamma y (C a y) (C b y))) 0 :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2
      (hasFDerivAt_curvedGamma_zero a b).differentiableAt
  have hdiff_c (a b : E4) : MDiffAt (T% (fun y ↦ curvedCov (C a) y (C b y))) 0 := by
    rw [show (T% (fun y ↦ curvedCov (C a) y (C b y))) =
        T% (fun y ↦ curvedGamma y (C a y) (C b y)) from
      funext fun y ↦ by rw [curvedCov_apply, hcov₀, zero_add]]; exact hdiff_g a b
  have hR0 : cov₀.curvatureOperator (C u₀) (C v₀) (C w₀) 0 = 0 := by
    rw [CovariantDerivative.curvatureOperator_apply, hcov₀,
      show (fun y ↦ cov₀ (C w₀) y (C u₀ y)) = 0 from funext fun y ↦ hcov₀ w₀ y (C u₀ y),
      show (fun y ↦ cov₀ (C w₀) y (C v₀ y)) = 0 from funext fun y ↦ hcov₀ w₀ y (C v₀ y),
      cov₀.zero]; simp only [Pi.zero_apply, zero_apply, sub_self]
  have hdiff_0 (a : E4) : MDiffAt (T% (fun y ↦ cov₀ (C w₀) y (C a y))) 0 := by
    rw [show (T% (fun y ↦ cov₀ (C w₀) y (C a y))) = T% (C 0) from
      funext fun y ↦ by simp [C, hcov₀]]; exact ((hC 0) 0).mdifferentiableAt (by simp)
  have hc0 (z : TangentSpace R4 (0 : E4)) : C (NormedSpace.fromTangentSpace 0 z) 0 = z :=
    (NormedSpace.fromTangentSpace 0).symm_apply_apply z
  rw [← hc0 u, ← hc0 v, ← hc0 w,
    curvedMetric4.leviCivitaConnection.curvatureTensor_apply 0 (hC u₀) (hC v₀) (hC w₀),
    curvedMetric4.leviCivitaConnection.curvatureOperator_congr_covariantDerivative
      (fun _ _ hσ ↦ by ext z; exact curvedMetric4_leviCivitaConnection_eq hσ z)
      ((hC w₀).mdifferentiable (by simp)) (hdiff_c w₀ u₀) (hdiff_c w₀ v₀),
    curvedCov_def, CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero cov₀
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero R4) curvedGamma
      ((hC u₀ 0).mdifferentiableAt (by simp)) ((hC v₀ 0).mdifferentiableAt (by simp))
      (hdiff_0 u₀) (hdiff_0 v₀) (hdiff_g w₀ u₀) (hdiff_g w₀ v₀)]
  simp only [hR0, hcov₀, curvedGamma_zero, map_zero, zero_apply, sub_zero, zero_add, add_zero]
  refine (NormedSpace.fromTangentSpace (0 : E4)).injective ?_
  rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  have hfG (a b : E4) :
      NormedSpace.fromTangentSpace 0 (cov₀ (fun y ↦ curvedGamma y (C w₀ y) (C a y)) 0 (C b 0)) =
        ((p4 0).smulRight ((w₀ 1 * a 1) • e4 0 + (w₀ 0 * a 1 + w₀ 1 * a 0) • e4 1)) b := by
    have hf := leviCivitaConnection_eq_fderiv_model_space (x := (0 : E4))
      (V := fun y ↦ curvedGamma y (C w₀ y) (C a y))
      (hasFDerivAt_curvedGamma_zero w₀ a).differentiableAt b
    exact hf.trans
      (congrFun (congrArg DFunLike.coe (hasFDerivAt_curvedGamma_zero w₀ a).fderiv) b)
  rw [hfG v₀ u₀, hfG u₀ v₀, hc0 u, hc0 v, hc0 w]; dsimp only [u₀, v₀, w₀]
  ext i
  simp only [ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, PiLp.proj_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero,
    sub_zero] <;> ring

private def minkowskiBasis0 : Module.Basis (Fin 4) ℝ (TangentSpace R4 (0 : E4)) :=
  (e4).toBasis.map (NormedSpace.fromTangentSpace (0 : E4)).symm.toLinearEquiv

private lemma fromTS_minkowskiBasis0 (k : Fin 4) :
    NormedSpace.fromTangentSpace (0 : E4) (minkowskiBasis0 k) = e4 k := by simp [minkowskiBasis0]

private lemma curvedMetric4_minkowskiBasis0 (i j : Fin 4) :
    curvedMetric4 0 (minkowskiBasis0 i) (minkowskiBasis0 j) = if i = j then sign4 i else 0 := by
  rw [curvedMetric4_apply, curvedBilin4CLM_apply, fromTS_minkowskiBasis0, fromTS_minkowskiBasis0]
  fin_cases i <;> fin_cases j <;> simp [sign4]

/-- Ricci tensor of `curvedMetric4` at the origin `0`: `Ric₀(u, v) = -u₀ v₀ + u₁ v₁`. -/
theorem curvedMetric4_ricciTensor_zero (u v : TangentSpace R4 (0 : E4)) :
    curvedMetric4.leviCivitaConnection.ricciTensor 0 u v =
      -((NormedSpace.fromTangentSpace 0 u) 0 * (NormedSpace.fromTangentSpace 0 v) 0) +
        (NormedSpace.fromTangentSpace 0 u) 1 * (NormedSpace.fromTangentSpace 0 v) 1 := by
  rw [curvedMetric4.ricciTensor_eq_sum_pseudoOrthonormal curvedMetric4.leviCivitaConnection 0
    minkowskiBasis0 sign4 sign4_sq curvedMetric4_minkowskiBasis0 u v, Fin.sum_univ_four]
  simp_rw [curvedMetric4_curvatureTensor_zero, curvedMetric4_apply,
    ContinuousLinearEquiv.apply_symm_apply, curvedBilin4CLM_apply, fromTS_minkowskiBasis0]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_mul,
    sign4]
  norm_num; ring

/-- **Non-flat scalar curvature witness**: `curvedMetric4` has scalar curvature $R(0) = 2$. -/
theorem curvedMetric4_scalarCurvature_zero :
    curvedMetric4.scalarCurvature curvedMetric4.leviCivitaConnection 0 = 2 := by
  rw [curvedMetric4.scalarCurvature_eq_sum_pseudoOrthonormal curvedMetric4.leviCivitaConnection 0
    minkowskiBasis0 sign4 sign4_sq curvedMetric4_minkowskiBasis0, Fin.sum_univ_four]
  simp_rw [curvedMetric4_ricciTensor_zero, fromTS_minkowskiBasis0]
  simp only [EuclideanSpace.basisFun_apply, sign4]; norm_num

/-- `curvedMetric4` has nonvanishing scalar curvature at the origin `0`. -/
theorem curvedMetric4_scalarCurvature_zero_ne_zero :
    curvedMetric4.scalarCurvature curvedMetric4.leviCivitaConnection 0 ≠ 0 := by
  rw [curvedMetric4_scalarCurvature_zero]; norm_num

/-- **Branch separation on curved spacetimes**: for $\sigma \neq 0$, `starobinskyLagrangian`
takes distinct values on `negNondegenerateMetric curvedMetric4` and `curvedMetric4` at `0`. -/
theorem starobinskyLagrangian_negNondegenerateMetric_curvedMetric4_ne
    {sigma alpha : ℝ} (hσ : sigma ≠ 0) :
    starobinskyLagrangian sigma alpha (negNondegenerateMetric curvedMetric4) 0 ≠
      starobinskyLagrangian sigma alpha curvedMetric4 0 := by
  rw [starobinskyLagrangian_negNondegenerateMetric, starobinskyLagrangian_apply,
    starobinskyLagrangian_apply, starobinskyPoly_apply, starobinskyPoly_apply,
    curvedMetric4_scalarCurvature_zero]
  intro h; apply hσ; linarith

end CurvedWitness

end Papers.arxiv_2510_07891
