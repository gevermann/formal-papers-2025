module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Riemannian curvature of gaussian distribution in dual
   coordinate system", arXiv:2507.08141v1, https://arxiv.org/abs/2507.08141. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_08141/README.md.
-/

public import PaperLib.Geometry.Riemannian.IsothermalEikonal
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2507_08141.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Fisher Information Metric in Natural and Dual Coordinates

This module formalizes Section 2.4 (Equations `(me2)` and `(b6)`) and Section 3 (the metric
pullback theorem `\label{b7}` and the explicit dual metric, determinant, and inverse Fisher matrix
theorem `\label{b5}`) of `arXiv:2507.08141`, together with the canonical `C^∞` Riemannian metric
bundles on `thetaDomain` and `dualDomain` via `Bundle.ContMDiffRiemannianMetric` and
`TauCeti.RiemannianIsometry`.

## Main declarations

- `Papers.arxiv_2507_08141.integrable_sub_pow_gaussianMeasure`,
  `Papers.arxiv_2507_08141.integral_sub_gaussianMeasure`,
  `Papers.arxiv_2507_08141.integral_sub_cube_gaussianMeasure`,
  `Papers.arxiv_2507_08141.integral_sub_pow_four_gaussianMeasure`: integrability and exact first,
  third, and fourth centered moments of `gaussianMeasure μ σ`.
- `Papers.arxiv_2507_08141.secondPartialThetaLogLikelihood`,
  `Papers.arxiv_2507_08141.thetaFisherEntry`, `Papers.arxiv_2507_08141.thetaFisherMatrix`,
  `Papers.arxiv_2507_08141.thetaFisherEntry_eq_neg_integral_secondPartial`,
  `Papers.arxiv_2507_08141.thetaFisherMatrix_eq`,
  `Papers.arxiv_2507_08141.posDef_thetaFisherMatrix`: score-product and negative-Hessian Fisher
  information matrix `diag(1/σ², 2/σ²)` in natural coordinates.
- `Papers.arxiv_2507_08141.dualFisherEntry`, `Papers.arxiv_2507_08141.dualFisherMatrix`,
  `Papers.arxiv_2507_08141.dualFisherEntry_eq_invJacobian_quadForm`,
  `Papers.arxiv_2507_08141.dualFisherMatrix_eq`,
  `Papers.arxiv_2507_08141.det_dualFisherMatrix`,
  `Papers.arxiv_2507_08141.dualInvFisherMatrix`,
  `Papers.arxiv_2507_08141.inv_dualFisherMatrix`,
  `Papers.arxiv_2507_08141.posDef_dualFisherMatrix`: Fisher information matrix `G_d`, determinant
  `1 / (2 σ⁶)`, and inverse matrix `G_d⁻¹` in dual coordinates `ξ = (μ, μ² + σ²)`.
- `Papers.arxiv_2507_08141.thetaFisherRiemannianMetric`,
  `Papers.arxiv_2507_08141.dualFisherRiemannianMetric`,
  `Papers.arxiv_2507_08141.dualCoordRiemannianIsometry`: smooth `ContMDiffRiemannianMetric`
  realizations on `thetaDomain` and `dualDomain` and their coordinate Riemannian isometry.

## Source correspondence

- `Manuscript.tex`, Remark 3 Eqs. (3)--(4) (lines 516--534), Section 2.4 natural Fisher matrix
  Eq. (12) (lines 652--696), Section 3 Theorem 2 pullback formula (lines 701--787), and Section 3
  Theorem 3 explicit dual metric, determinant, and inverse matrix (lines 791--872) of
  `arXiv:2507.08141v1`.
-/

public section

noncomputable section

open Bundle MeasureTheory ProbabilityTheory Set TauCeti.Manifold TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Real Topology

namespace Papers.arxiv_2507_08141

/-! ### Centered Gaussian moments up to order four -/

/-- Coordinate projection `y ↦ y i` on `EuclideanSpace ℝ (Fin 2)` with codomain `ℝ`. -/
private def coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private theorem coordProj_apply (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    coordProj i y = y i := by
  rfl

/-- Integrability of every monomial `z ↦ z ^ k` under centered `gaussianReal 0 v`. -/
private theorem integrable_pow_gaussianReal_zero (v : ℝ≥0) (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 v) := by
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet (fun z : ℝ ↦ z) (gaussianReal 0 v)) := by
    simp
  have hint := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem k
  simpa using hint

/-- Integrability of every centered power `x ↦ (x - μ) ^ k` under `gaussianMeasure μ σ`. -/
theorem integrable_sub_pow_gaussianMeasure (μ σ : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (x - μ) ^ k) (gaussianMeasure μ σ) := by
  rw [gaussianMeasure_def]
  have hmap : (gaussianReal μ (varNNReal σ)).map (fun x : ℝ ↦ x - μ) =
      gaussianReal 0 (varNNReal σ) := by
    simpa using gaussianReal_map_sub_const (μ := μ) (v := varNNReal σ) μ
  have hint0 : Integrable (fun z : ℝ ↦ z ^ k)
      ((gaussianReal μ (varNNReal σ)).map (fun x : ℝ ↦ x - μ)) := by
    rw [hmap]
    exact integrable_pow_gaussianReal_zero (varNNReal σ) k
  exact (integrable_map_measure
    ((measurable_id.pow_const k).aestronglyMeasurable)
    ((measurable_id.sub_const μ).aemeasurable)).mp hint0

/-- Reduction of centered `k`-th moments under `gaussianMeasure μ σ` to `gaussianReal 0 (σ²)`. -/
private theorem integral_sub_pow_eq_zero_mean (μ σ : ℝ) (k : ℕ) :
    ∫ x, (x - μ) ^ k ∂(gaussianMeasure μ σ) =
      ∫ z, z ^ k ∂(gaussianReal 0 (varNNReal σ)) := by
  rw [gaussianMeasure_def]
  have hmap : (gaussianReal μ (varNNReal σ)).map (fun x : ℝ ↦ x - μ) =
      gaussianReal 0 (varNNReal σ) := by
    simpa using gaussianReal_map_sub_const (μ := μ) (v := varNNReal σ) μ
  rw [← hmap]
  simpa using (integral_map
    ((measurable_id.sub_const μ).aemeasurable)
    ((measurable_id.pow_const k).aestronglyMeasurable)).symm

/-- Centered first moment `∫ (x - μ) dN(μ, σ²) = 0`. -/
@[simp]
theorem integral_sub_gaussianMeasure (μ σ : ℝ) :
    ∫ x, (x - μ) ∂(gaussianMeasure μ σ) = 0 := by
  rw [integral_sub (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ μ)
    (integrable_id_gaussianMeasure μ σ) (integrable_const μ),
    integral_id_gaussianMeasure, integral_const]
  simp

/-- Centered third moment `∫ (x - μ)³ dN(μ, σ²) = 0` by reflection symmetry of `N(0, σ²)`. -/
@[simp]
theorem integral_sub_cube_gaussianMeasure (μ σ : ℝ) :
    ∫ x, (x - μ) ^ 3 ∂(gaussianMeasure μ σ) = 0 := by
  rw [integral_sub_pow_eq_zero_mean μ σ 3]
  set v := varNNReal σ
  have hneg : (gaussianReal 0 v).map (fun z : ℝ ↦ -z) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
  have hsymm : ∫ z, z ^ 3 ∂(gaussianReal 0 v) = -∫ z, z ^ 3 ∂(gaussianReal 0 v) := by
    calc
      ∫ z, z ^ 3 ∂(gaussianReal 0 v)
        = ∫ z, z ^ 3 ∂((gaussianReal 0 v).map (fun y : ℝ ↦ -y)) := by
            rw [hneg]
      _ = ∫ y, (-y) ^ 3 ∂(gaussianReal 0 v) := by
            simpa using integral_map measurable_neg.aemeasurable
              ((measurable_id.pow_const 3).aestronglyMeasurable)
      _ = ∫ y, -(y ^ 3) ∂(gaussianReal 0 v) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            ring
      _ = -∫ y, y ^ 3 ∂(gaussianReal 0 v) := by
            rw [integral_neg]
  linarith

/-- Centered fourth moment `∫ (x - μ)⁴ dN(μ, σ²) = 3 σ⁴` via fourth derivative of the Gaussian
moment-generating function at `0`. -/
theorem integral_sub_pow_four_gaussianMeasure (μ σ : ℝ) :
    ∫ x, (x - μ) ^ 4 ∂(gaussianMeasure μ σ) = 3 * σ ^ 4 := by
  rw [integral_sub_pow_eq_zero_mean μ σ 4]
  set v : ℝ := (varNNReal σ : ℝ)
  have hv_eq : v = σ ^ 2 := coe_varNNReal σ
  have hmgf := iteratedDeriv_mgf_zero (X := fun z : ℝ ↦ z)
    (μ := gaussianReal 0 (varNNReal σ)) (by simp) 4
  have hpow : (∫ z, z ^ 4 ∂(gaussianReal 0 (varNNReal σ))) =
      iteratedDeriv 4 (mgf (fun z : ℝ ↦ z) (gaussianReal 0 (varNNReal σ))) 0 := by
    simpa using hmgf.symm
  rw [hpow, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  let f0 : ℝ → ℝ := fun t ↦ Real.exp (v * t ^ 2 / 2)
  let f1 : ℝ → ℝ := fun t ↦ v * t * Real.exp (v * t ^ 2 / 2)
  let f2 : ℝ → ℝ := fun t ↦ (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2)
  let f3 : ℝ → ℝ := fun t ↦ (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * Real.exp (v * t ^ 2 / 2)
  let f4 : ℝ → ℝ := fun t ↦
    (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * Real.exp (v * t ^ 2 / 2)
  have hexp_deriv (t : ℝ) : HasDerivAt f0 (f1 t) t := by
    have hq : HasDerivAt (fun s : ℝ ↦ v * s ^ 2 / 2) (v * (2 * t) / 2) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul v).div_const 2
    have he := (Real.hasDerivAt_exp (v * t ^ 2 / 2)).comp t hq
    refine he.congr_deriv ?_
    dsimp only [f1]
    ring
  have hd1 : deriv f0 = f1 := funext fun t ↦ (hexp_deriv t).deriv
  have hd2 : deriv f1 = f2 := by
    funext t
    have hp : HasDerivAt (fun s : ℝ ↦ v * s) v t := by
      simpa using (hasDerivAt_id t).const_mul v
    have hm := hp.mul (hexp_deriv t)
    change HasDerivAt f1 _ t at hm
    rw [hm.deriv]
    dsimp only [f0, f1, f2]
    ring
  have hd3 : deriv f2 = f3 := by
    funext t
    have hp : HasDerivAt (fun s : ℝ ↦ v + v ^ 2 * s ^ 2) (0 + v ^ 2 * (2 * t)) t := by
      exact (hasDerivAt_const t v).add (by simpa using (hasDerivAt_pow 2 t).const_mul (v ^ 2))
    have hm := hp.mul (hexp_deriv t)
    change HasDerivAt f2 _ t at hm
    rw [hm.deriv]
    dsimp only [f0, f1, f2, f3]
    ring
  have hd4 : deriv f3 = f4 := by
    funext t
    have hp1 : HasDerivAt (fun s : ℝ ↦ 3 * v ^ 2 * s) (3 * v ^ 2 * 1) t :=
      (hasDerivAt_id t).const_mul (3 * v ^ 2)
    have hp2 : HasDerivAt (fun s : ℝ ↦ v ^ 3 * s ^ 3) (v ^ 3 * (3 * t ^ (3 - 1))) t :=
      (hasDerivAt_pow 3 t).const_mul (v ^ 3)
    have hm := (hp1.add hp2).mul (hexp_deriv t)
    change HasDerivAt f3 _ t at hm
    rw [hm.deriv]
    dsimp only [f0, f1, f3, f4, Pi.add_apply]
    ring
  change iteratedDeriv 4 f0 0 = 3 * σ ^ 4
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    hd1, hd2, hd3, hd4]
  dsimp only [f4]
  rw [hv_eq]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_div,
    Real.exp_zero, mul_one]
  ring

/-! ### Second partial derivatives and Fisher metric in natural coordinates -/

/-- Second natural coordinate partial derivative `∂_{θ_i} ∂_{θ_j} l(x, θ)` of
`gaussianLogLikelihood`. -/
def secondPartialThetaLogLikelihood (i j : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  fderiv ℝ (fun η ↦ partialThetaLogLikelihood j η x) θ (EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `secondPartialThetaLogLikelihood`. -/
theorem secondPartialThetaLogLikelihood_def (i j : Fin 2) (θ : EuclideanSpace ℝ (Fin 2))
    (x : ℝ) :
    secondPartialThetaLogLikelihood i j θ x =
      fderiv ℝ (fun η ↦ partialThetaLogLikelihood j η x) θ (EuclideanSpace.single i (1 : ℝ)) := by
  rfl

/-- Fréchet derivative of `θ ↦ partialThetaLogLikelihood 0 θ x` at `(μ, σ)` for `0 < σ`. -/
theorem hasFDerivAt_partialThetaLogLikelihood_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasFDerivAt (fun θ ↦ partialThetaLogLikelihood 0 θ x)
      ((-1 / σ ^ 2) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (-2 * (x - μ) / σ ^ 3) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (vec2 μ σ) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (x - θ 0) * ((θ 1) ^ 2)⁻¹
  have hev : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ partialThetaLogLikelihood 0 θ x) =ᶠ[𝓝 (vec2 μ σ)]
      g := by
    filter_upwards [thetaDomain.isOpen.mem_nhds (by simp [hσ] : vec2 μ σ ∈ thetaDomain)] with θ hθ
    have hθ1 : 0 < θ 1 := mem_thetaDomain.mp hθ
    have h1 := partialThetaLogLikelihood_zero (θ 0) hθ1 x
    rw [vec2_eta] at h1
    dsimp only [g]
    rw [h1, div_eq_mul_inv]
  have h0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) (coordProj 0) (vec2 μ σ) :=
    (coordProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) (coordProj 1) (vec2 μ σ) :=
    (coordProj 1).hasFDerivAt
  have hsubx : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ x - θ 0)
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) - coordProj 0) (vec2 μ σ) :=
    (hasFDerivAt_const x (vec2 μ σ)).sub h0
  have hinv_sq : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ((θ 1) ^ 2)⁻¹)
      ((-2 / σ ^ 3) • coordProj 1) (vec2 μ σ) := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
      simpa using hasDerivAt_pow 2 σ
    have hinv : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * σ) / (σ ^ 2) ^ 2) (vec2 μ σ 1) := by
      rw [vec2_one]
      exact hsq.inv (pow_ne_zero 2 hσ.ne')
    have hdc := hinv.comp_hasFDerivAt (vec2 μ σ) h1
    refine hdc.congr_fderiv ?_
    ext v
    simp only [smul_apply, coordProj_apply, smul_eq_mul]
    have hne : σ ≠ 0 := hσ.ne'
    field_simp [hne]
  refine ((hsubx.mul hinv_sq).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, zero_apply, vec2_zero, vec2_one, coordProj_apply,
    smul_eq_mul]
  change (x - μ) * (-2 / σ ^ 3 * v 1) + (σ ^ 2)⁻¹ * (0 - v 0) =
    -1 / σ ^ 2 * v 0 + -2 * (x - μ) / σ ^ 3 * v 1
  have hne : σ ≠ 0 := hσ.ne'
  field_simp [hne]
  ring

/-- Fréchet derivative of `θ ↦ partialThetaLogLikelihood 1 θ x` at `(μ, σ)` for `0 < σ`. -/
theorem hasFDerivAt_partialThetaLogLikelihood_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasFDerivAt (fun θ ↦ partialThetaLogLikelihood 1 θ x)
      ((-2 * (x - μ) / σ ^ 3) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (1 / σ ^ 2 - 3 * (x - μ) ^ 2 / σ ^ 4) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (vec2 μ σ) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ -(θ 1)⁻¹ + (x - θ 0) ^ 2 * ((θ 1) ^ 3)⁻¹
  have hev : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ partialThetaLogLikelihood 1 θ x) =ᶠ[𝓝 (vec2 μ σ)]
      g := by
    filter_upwards [thetaDomain.isOpen.mem_nhds (by simp [hσ] : vec2 μ σ ∈ thetaDomain)] with θ hθ
    have hθ1 : 0 < θ 1 := mem_thetaDomain.mp hθ
    have h1 := partialThetaLogLikelihood_one (θ 0) hθ1 x
    rw [vec2_eta] at h1
    dsimp only [g]
    rw [h1]
    ring
  have h0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) (coordProj 0) (vec2 μ σ) :=
    (coordProj 0).hasFDerivAt
  have h1 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) (coordProj 1) (vec2 μ σ) :=
    (coordProj 1).hasFDerivAt
  have hneg_inv : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ -(θ 1)⁻¹)
      ((1 / σ ^ 2) • coordProj 1) (vec2 μ σ) := by
    have hd0 : HasDerivAt (fun s : ℝ ↦ -s⁻¹) (- -(σ ^ 2)⁻¹) (vec2 μ σ 1) := by
      rw [vec2_one]
      exact (hasDerivAt_inv hσ.ne').neg
    have hd := hd0.comp_hasFDerivAt (vec2 μ σ) h1
    refine hd.congr_fderiv ?_
    ext v
    simp only [smul_apply, coordProj_apply, smul_eq_mul]
    ring
  have hsubx_sq : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (x - θ 0) ^ 2)
      ((-2 * (x - μ)) • coordProj 0) (vec2 μ σ) := by
    have hd1 : HasDerivAt (fun m : ℝ ↦ x - m) (0 - 1) μ :=
      (hasDerivAt_const μ x).sub (hasDerivAt_id μ)
    have hd2 : HasDerivAt (fun m : ℝ ↦ (x - m) ^ 2)
        ((2 * (x - μ) ^ (2 - 1)) * (0 - 1)) (vec2 μ σ 0) := by
      rw [vec2_zero]
      exact (hasDerivAt_pow 2 (x - μ)).comp μ hd1
    have hdc := hd2.comp_hasFDerivAt (vec2 μ σ) h0
    refine hdc.congr_fderiv ?_
    ext v
    simp only [smul_apply, coordProj_apply, smul_eq_mul]
    ring
  have hinv_cube : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ((θ 1) ^ 3)⁻¹)
      ((-3 / σ ^ 4) • coordProj 1) (vec2 μ σ) := by
    have hcb : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * σ ^ (3 - 1)) σ := hasDerivAt_pow 3 σ
    have hinv : HasDerivAt (fun s : ℝ ↦ (s ^ 3)⁻¹)
        (-(3 * σ ^ (3 - 1)) / (σ ^ 3) ^ 2) (vec2 μ σ 1) := by
      rw [vec2_one]
      exact hcb.inv (pow_ne_zero 3 hσ.ne')
    have hdc := hinv.comp_hasFDerivAt (vec2 μ σ) h1
    refine hdc.congr_fderiv ?_
    ext v
    simp only [smul_apply, coordProj_apply, smul_eq_mul]
    have hne : σ ≠ 0 := hσ.ne'
    field_simp [hne]
  refine ((hneg_inv.add (hsubx_sq.mul hinv_cube)).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, vec2_zero, vec2_one, coordProj_apply, smul_eq_mul]
  change 1 / σ ^ 2 * v 1 + ((x - μ) ^ 2 * (-3 / σ ^ 4 * v 1) + (σ ^ 3)⁻¹ * (-2 * (x - μ) * v 0)) =
    -2 * (x - μ) / σ ^ 3 * v 0 + (1 / σ ^ 2 - 3 * (x - μ) ^ 2 / σ ^ 4) * v 1
  have hne : σ ≠ 0 := hσ.ne'
  field_simp [hne]
  ring

/-- Second natural partial derivative `∂²_{μ,μ} l(x, θ) = -1 / σ²`. -/
@[simp]
theorem secondPartialThetaLogLikelihood_zero_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    secondPartialThetaLogLikelihood 0 0 (vec2 μ σ) x = -1 / σ ^ 2 := by
  rw [secondPartialThetaLogLikelihood_def,
    (hasFDerivAt_partialThetaLogLikelihood_zero μ hσ x).fderiv]
  simp [EuclideanSpace.single]

/-- Mixed second natural partial derivative `∂_σ ∂_μ l(x, θ) = -2 (x - μ) / σ³`. -/
@[simp]
theorem secondPartialThetaLogLikelihood_one_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    secondPartialThetaLogLikelihood 1 0 (vec2 μ σ) x = -2 * (x - μ) / σ ^ 3 := by
  rw [secondPartialThetaLogLikelihood_def,
    (hasFDerivAt_partialThetaLogLikelihood_zero μ hσ x).fderiv]
  simp [EuclideanSpace.single]

/-- Mixed second natural partial derivative `∂_μ ∂_σ l(x, θ) = -2 (x - μ) / σ³`. -/
@[simp]
theorem secondPartialThetaLogLikelihood_zero_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    secondPartialThetaLogLikelihood 0 1 (vec2 μ σ) x = -2 * (x - μ) / σ ^ 3 := by
  rw [secondPartialThetaLogLikelihood_def,
    (hasFDerivAt_partialThetaLogLikelihood_one μ hσ x).fderiv]
  simp [EuclideanSpace.single]

/-- Second natural partial derivative `∂²_{σ,σ} l(x, θ) = 1 / σ² - 3 (x - μ)² / σ⁴`. -/
@[simp]
theorem secondPartialThetaLogLikelihood_one_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    secondPartialThetaLogLikelihood 1 1 (vec2 μ σ) x = 1 / σ ^ 2 - 3 * (x - μ) ^ 2 / σ ^ 4 := by
  rw [secondPartialThetaLogLikelihood_def,
    (hasFDerivAt_partialThetaLogLikelihood_one μ hσ x).fderiv]
  simp [EuclideanSpace.single]

/-- `(i, j)`-entry `g_{ij}(θ) = E[∂_{θ_i} l · ∂_{θ_j} l]` of the Fisher information matrix in
natural coordinates `θ ∈ thetaDomain`. -/
def thetaFisherEntry (θ : thetaDomain) (i j : Fin 2) : ℝ :=
  ∫ x, partialThetaLogLikelihood i θ.1 x * partialThetaLogLikelihood j θ.1 x
    ∂(gaussianMeasure (θ.1 0) (θ.1 1))

/-- Definitional unfolding of `thetaFisherEntry`. -/
theorem thetaFisherEntry_def (θ : thetaDomain) (i j : Fin 2) :
    thetaFisherEntry θ i j =
      ∫ x, partialThetaLogLikelihood i θ.1 x * partialThetaLogLikelihood j θ.1 x
        ∂(gaussianMeasure (θ.1 0) (θ.1 1)) := by
  rfl

/-- Fisher information matrix `g(θ)` in natural coordinates `θ = (μ, σ) ∈ thetaDomain`. -/
def thetaFisherMatrix (θ : thetaDomain) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (thetaFisherEntry θ)

/-- Definitional unfolding of `thetaFisherMatrix`. -/
theorem thetaFisherMatrix_def (θ : thetaDomain) :
    thetaFisherMatrix θ = Matrix.of (thetaFisherEntry θ) := by
  rfl

/-- Rewriting helper expressing `thetaFisherEntry θ i j` via `vec2 (θ.1 0) (θ.1 1)`. -/
private theorem thetaFisherEntry_eq_vec2 (θ : thetaDomain) (i j : Fin 2) :
    thetaFisherEntry θ i j =
      ∫ x, partialThetaLogLikelihood i (vec2 (θ.1 0) (θ.1 1)) x *
          partialThetaLogLikelihood j (vec2 (θ.1 0) (θ.1 1)) x
        ∂(gaussianMeasure (θ.1 0) (θ.1 1)) := by
  conv_lhs => rw [thetaFisherEntry_def, ← vec2_eta θ.1]
  simp only [vec2_zero, vec2_one]

/-- `(0, 0)`-entry `g_{11}(θ) = 1 / σ²` of `thetaFisherMatrix`. -/
@[simp]
theorem thetaFisherEntry_zero_zero (θ : thetaDomain) :
    thetaFisherEntry θ 0 0 = 1 / (θ.1 1) ^ 2 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [thetaFisherEntry_eq_vec2]
  simp only [partialThetaLogLikelihood_zero (θ.1 0) hσ]
  have heq : ∫ x, (x - θ.1 0) / (θ.1 1) ^ 2 * ((x - θ.1 0) / (θ.1 1) ^ 2)
      ∂(gaussianMeasure (θ.1 0) (θ.1 1)) =
      ∫ x, (x - θ.1 0) ^ 2 * ((θ.1 1) ^ 4)⁻¹ ∂(gaussianMeasure (θ.1 0) (θ.1 1)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [heq, integral_mul_const, integral_sub_sq_gaussianMeasure]
  have hne : θ.1 1 ≠ 0 := hσ.ne'
  field_simp [hne]

/-- Off-diagonal `(0, 1)`-entry `g_{12}(θ) = 0` of `thetaFisherMatrix`. -/
@[simp]
theorem thetaFisherEntry_zero_one (θ : thetaDomain) :
    thetaFisherEntry θ 0 1 = 0 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [thetaFisherEntry_eq_vec2]
  simp only [partialThetaLogLikelihood_zero (θ.1 0) hσ,
    partialThetaLogLikelihood_one (θ.1 0) hσ]
  have h1 := integrable_sub_pow_gaussianMeasure (θ.1 0) (θ.1 1) 1
  have h3 := integrable_sub_pow_gaussianMeasure (θ.1 0) (θ.1 1) 3
  have heq : ∫ x, (x - θ.1 0) / (θ.1 1) ^ 2 * (-1 / (θ.1 1) + (x - θ.1 0) ^ 2 / (θ.1 1) ^ 3)
      ∂(gaussianMeasure (θ.1 0) (θ.1 1)) =
      ∫ x, ((x - θ.1 0) ^ 1 * (-((θ.1 1) ^ 3)⁻¹) + (x - θ.1 0) ^ 3 * ((θ.1 1) ^ 5)⁻¹)
        ∂(gaussianMeasure (θ.1 0) (θ.1 1)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [heq,
    integral_add (f := fun x : ℝ ↦ (x - θ.1 0) ^ 1 * (-((θ.1 1) ^ 3)⁻¹))
      (g := fun x : ℝ ↦ (x - θ.1 0) ^ 3 * ((θ.1 1) ^ 5)⁻¹)
      (h1.mul_const _) (h3.mul_const _),
    integral_mul_const, integral_mul_const]
  simp [pow_one, integral_sub_gaussianMeasure, integral_sub_cube_gaussianMeasure]

/-- Off-diagonal `(1, 0)`-entry `g_{21}(θ) = 0` of `thetaFisherMatrix`. -/
@[simp]
theorem thetaFisherEntry_one_zero (θ : thetaDomain) :
    thetaFisherEntry θ 1 0 = 0 := by
  rw [thetaFisherEntry_def]
  have hcomm : ∫ x, partialThetaLogLikelihood 1 θ.1 x * partialThetaLogLikelihood 0 θ.1 x
      ∂(gaussianMeasure (θ.1 0) (θ.1 1)) = thetaFisherEntry θ 0 1 := by
    rw [thetaFisherEntry_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hcomm, thetaFisherEntry_zero_one]

/-- `(1, 1)`-entry `g_{22}(θ) = 2 / σ²` of `thetaFisherMatrix`. -/
@[simp]
theorem thetaFisherEntry_one_one (θ : thetaDomain) :
    thetaFisherEntry θ 1 1 = 2 / (θ.1 1) ^ 2 := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  rw [thetaFisherEntry_eq_vec2]
  simp only [partialThetaLogLikelihood_one (θ.1 0) hσ]
  have h2 := integrable_sub_pow_gaussianMeasure (θ.1 0) (θ.1 1) 2
  have h4 := integrable_sub_pow_gaussianMeasure (θ.1 0) (θ.1 1) 4
  have heq : ∫ x, (-1 / (θ.1 1) + (x - θ.1 0) ^ 2 / (θ.1 1) ^ 3) *
        (-1 / (θ.1 1) + (x - θ.1 0) ^ 2 / (θ.1 1) ^ 3) ∂(gaussianMeasure (θ.1 0) (θ.1 1)) =
      ∫ x, ((((θ.1 1) ^ 2)⁻¹ + (x - θ.1 0) ^ 2 * (-2 * ((θ.1 1) ^ 4)⁻¹)) +
        (x - θ.1 0) ^ 4 * ((θ.1 1) ^ 6)⁻¹) ∂(gaussianMeasure (θ.1 0) (θ.1 1)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [heq,
    integral_add (f := fun x : ℝ ↦ ((θ.1 1) ^ 2)⁻¹ + (x - θ.1 0) ^ 2 * (-2 * ((θ.1 1) ^ 4)⁻¹))
      (g := fun x : ℝ ↦ (x - θ.1 0) ^ 4 * ((θ.1 1) ^ 6)⁻¹)
      ((integrable_const _).add (h2.mul_const _)) (h4.mul_const _),
    integral_add (f := fun _ : ℝ ↦ ((θ.1 1) ^ 2)⁻¹)
      (g := fun x : ℝ ↦ (x - θ.1 0) ^ 2 * (-2 * ((θ.1 1) ^ 4)⁻¹))
      (integrable_const _) (h2.mul_const _),
    integral_const, integral_mul_const, integral_mul_const,
    integral_sub_sq_gaussianMeasure, integral_sub_pow_four_gaussianMeasure]
  simp only [probReal_univ, one_smul]
  have hne : θ.1 1 ≠ 0 := hσ.ne'
  field_simp [hne]
  ring

/-- Bartlett second-derivative identity `E[∂_i l · ∂_j l] = -E[∂_i ∂_j l]` for the Gaussian
Fisher information matrix in natural coordinates. -/
theorem thetaFisherEntry_eq_neg_integral_secondPartial (θ : thetaDomain) (i j : Fin 2) :
    thetaFisherEntry θ i j =
      -∫ x, secondPartialThetaLogLikelihood i j θ.1 x ∂(gaussianMeasure (θ.1 0) (θ.1 1)) := by
  set μ := θ.1 0
  set σ := θ.1 1
  have hσ : 0 < σ := mem_thetaDomain.mp θ.2
  have hθ_eq : θ.1 = vec2 μ σ := (vec2_eta θ.1).symm
  have hne : σ ≠ 0 := hσ.ne'
  fin_cases i
  · fin_cases j
    · rw [Fin.zero_eta, thetaFisherEntry_zero_zero, hθ_eq]
      simp only [vec2_one, secondPartialThetaLogLikelihood_zero_zero μ hσ,
        integral_const, probReal_univ, one_smul]
      ring
    · rw [Fin.zero_eta, Fin.mk_one, thetaFisherEntry_zero_one, hθ_eq]
      simp only [secondPartialThetaLogLikelihood_zero_one μ hσ]
      have heq : ∫ x, -2 * (x - μ) / σ ^ 3 ∂(gaussianMeasure μ σ) =
          ∫ x, (x - μ) * (-2 / σ ^ 3) ∂(gaussianMeasure μ σ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        ring
      rw [heq, integral_mul_const, integral_sub_gaussianMeasure]
      ring
  · fin_cases j
    · rw [Fin.mk_one, Fin.zero_eta, thetaFisherEntry_one_zero, hθ_eq]
      simp only [secondPartialThetaLogLikelihood_one_zero μ hσ]
      have heq : ∫ x, -2 * (x - μ) / σ ^ 3 ∂(gaussianMeasure μ σ) =
          ∫ x, (x - μ) * (-2 / σ ^ 3) ∂(gaussianMeasure μ σ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        ring
      rw [heq, integral_mul_const, integral_sub_gaussianMeasure]
      ring
    · rw [Fin.mk_one, thetaFisherEntry_one_one, hθ_eq]
      simp only [vec2_one, secondPartialThetaLogLikelihood_one_one μ hσ]
      have h2 := integrable_sub_pow_gaussianMeasure μ σ 2
      have heq : ∫ x, (1 / σ ^ 2 - 3 * (x - μ) ^ 2 / σ ^ 4) ∂(gaussianMeasure μ σ) =
          ∫ x, ((1 / σ ^ 2) + (x - μ) ^ 2 * (-3 / σ ^ 4)) ∂(gaussianMeasure μ σ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        ring
      rw [heq,
        integral_add (f := fun _ : ℝ ↦ 1 / σ ^ 2) (g := fun x : ℝ ↦ (x - μ) ^ 2 * (-3 / σ ^ 4))
          (integrable_const _) (h2.mul_const _),
        integral_const, integral_mul_const, integral_sub_sq_gaussianMeasure]
      simp only [probReal_univ, one_smul]
      field_simp [hne]
      ring

/-- Explicit natural Fisher information matrix `g(θ) = [[1 / σ², 0], [0, 2 / σ²]]`. -/
theorem thetaFisherMatrix_eq (θ : thetaDomain) :
    thetaFisherMatrix θ = Matrix.of ![![1 / (θ.1 1) ^ 2, 0], ![0, 2 / (θ.1 1) ^ 2]] := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact thetaFisherEntry_zero_zero θ
    · exact thetaFisherEntry_zero_one θ
  · fin_cases j
    · exact thetaFisherEntry_one_zero θ
    · exact thetaFisherEntry_one_one θ

/-- Positive-definiteness of `thetaFisherMatrix θ` for every `θ ∈ thetaDomain`. -/
theorem posDef_thetaFisherMatrix (θ : thetaDomain) : (thetaFisherMatrix θ).PosDef := by
  have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i
    · fin_cases j
      · simp [thetaFisherMatrix_eq]
      · simp [thetaFisherMatrix_eq]
    · fin_cases j
      · simp [thetaFisherMatrix_eq]
      · simp [thetaFisherMatrix_eq]
  · have hsum : (v.sum fun i xi ↦ v.sum fun j xj ↦
        star xi * thetaFisherMatrix θ i j * xj) =
        ∑ i : Fin 2, ∑ j : Fin 2, v i * thetaFisherMatrix θ i j * v j := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp
    rw [hsum, thetaFisherMatrix_eq θ, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
    have h1 : 0 < 1 / (θ.1 1) ^ 2 := by positivity
    have h2 : 0 < 2 / (θ.1 1) ^ 2 := by positivity
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        ext i
        fin_cases i
        · exact hv0
        · exact h1
      have hp0 : 0 ≤ v 0 * (1 / (θ.1 1) ^ 2) * v 0 := by
        have hsq : 0 ≤ (v 0) ^ 2 := sq_nonneg (v 0)
        nlinarith
      have hp1 : 0 < v 1 * (2 / (θ.1 1) ^ 2) * v 1 := by
        have hsq : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hv1
        nlinarith
      linarith
    · have hp0 : 0 < v 0 * (1 / (θ.1 1) ^ 2) * v 0 := by
        have hsq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
        nlinarith
      have hp1 : 0 ≤ v 1 * (2 / (θ.1 1) ^ 2) * v 1 := by
        have hsq : 0 ≤ (v 1) ^ 2 := sq_nonneg (v 1)
        nlinarith
      linarith

/-! ### Fisher information metric in dual coordinates `ξ = (μ, μ² + σ²)` -/

/-- `(α, β)`-entry `g_{αβ}(ξ) = E[∂_{ξ_α} l · ∂_{ξ_β} l]` of the Fisher information matrix in dual
coordinates `ξ ∈ dualDomain`. -/
def dualFisherEntry (ξ : dualDomain) (α β : Fin 2) : ℝ :=
  ∫ x, partialDualLogLikelihood α ξ.1 x * partialDualLogLikelihood β ξ.1 x
    ∂(gaussianMeasure (dualToTheta ξ.1 0) (dualToTheta ξ.1 1))

/-- Definitional unfolding of `dualFisherEntry`. -/
theorem dualFisherEntry_def (ξ : dualDomain) (α β : Fin 2) :
    dualFisherEntry ξ α β =
      ∫ x, partialDualLogLikelihood α ξ.1 x * partialDualLogLikelihood β ξ.1 x
        ∂(gaussianMeasure (dualToTheta ξ.1 0) (dualToTheta ξ.1 1)) := by
  rfl

/-- Fisher information matrix `G_d(ξ)` in dual coordinates `ξ ∈ dualDomain`. -/
def dualFisherMatrix (ξ : dualDomain) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (dualFisherEntry ξ)

/-- Definitional unfolding of `dualFisherMatrix`. -/
theorem dualFisherMatrix_def (ξ : dualDomain) :
    dualFisherMatrix ξ = Matrix.of (dualFisherEntry ξ) := by
  rfl

/-- Integrability of `partialThetaLogLikelihood i θ x * partialThetaLogLikelihood j θ x` under
`gaussianMeasure`. -/
private theorem integrable_mul_partialThetaLogLikelihood (i j : Fin 2) (μ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    Integrable
      (fun x : ℝ ↦
        partialThetaLogLikelihood i (vec2 μ σ) x * partialThetaLogLikelihood j (vec2 μ σ) x)
      (gaussianMeasure μ σ) := by
  have h1 := integrable_sub_pow_gaussianMeasure μ σ 1
  have h2 := integrable_sub_pow_gaussianMeasure μ σ 2
  have h3 := integrable_sub_pow_gaussianMeasure μ σ 3
  have h4 := integrable_sub_pow_gaussianMeasure μ σ 4
  fin_cases i
  · fin_cases j
    · simp only [Fin.zero_eta, partialThetaLogLikelihood_zero μ hσ]
      have heq : (fun x : ℝ ↦ (x - μ) / σ ^ 2 * ((x - μ) / σ ^ 2)) =
          fun x : ℝ ↦ (x - μ) ^ 2 * (σ ^ 4)⁻¹ := by
        funext x
        ring
      rw [heq]
      exact h2.mul_const _
    · simp only [Fin.zero_eta, Fin.mk_one, partialThetaLogLikelihood_zero μ hσ,
        partialThetaLogLikelihood_one μ hσ]
      have heq : (fun x : ℝ ↦ (x - μ) / σ ^ 2 * (-1 / σ + (x - μ) ^ 2 / σ ^ 3)) =
          fun x : ℝ ↦ (x - μ) ^ 1 * (-(σ ^ 3)⁻¹) + (x - μ) ^ 3 * (σ ^ 5)⁻¹ := by
        funext x
        ring
      rw [heq]
      exact (h1.mul_const _).add (h3.mul_const _)
  · fin_cases j
    · simp only [Fin.mk_one, Fin.zero_eta, partialThetaLogLikelihood_zero μ hσ,
        partialThetaLogLikelihood_one μ hσ]
      have heq : (fun x : ℝ ↦ (-1 / σ + (x - μ) ^ 2 / σ ^ 3) * ((x - μ) / σ ^ 2)) =
          fun x : ℝ ↦ (x - μ) ^ 1 * (-(σ ^ 3)⁻¹) + (x - μ) ^ 3 * (σ ^ 5)⁻¹ := by
        funext x
        ring
      rw [heq]
      exact (h1.mul_const _).add (h3.mul_const _)
    · simp only [Fin.mk_one, partialThetaLogLikelihood_one μ hσ]
      have heq : (fun x : ℝ ↦ (-1 / σ + (x - μ) ^ 2 / σ ^ 3) * (-1 / σ + (x - μ) ^ 2 / σ ^ 3)) =
          fun x : ℝ ↦ ((σ ^ 2)⁻¹ + (x - μ) ^ 2 * (-2 * (σ ^ 4)⁻¹)) + (x - μ) ^ 4 * (σ ^ 6)⁻¹ := by
        funext x
        ring
      rw [heq]
      exact ((integrable_const _).add (h2.mul_const _)).add (h4.mul_const _)

/-- Dual Fisher metric quadratic pullback formula in terms of the inverse Jacobian columns
`B̄^i_α`: `g_{αβ}(ξ) = (1 / σ²) B̄^1_α B̄^1_β + (2 / σ²) B̄^2_α B̄^2_β`. -/
theorem dualFisherEntry_eq_invJacobian_quadForm (θ : thetaDomain) (α β : Fin 2) :
    dualFisherEntry (dualCoordDiffeomorph θ) α β =
      (1 / (θ.1 1) ^ 2) * invJacobianDualToTheta (θ.1 0) (θ.1 1) 0 α *
          invJacobianDualToTheta (θ.1 0) (θ.1 1) 0 β +
        (2 / (θ.1 1) ^ 2) * invJacobianDualToTheta (θ.1 0) (θ.1 1) 1 α *
          invJacobianDualToTheta (θ.1 0) (θ.1 1) 1 β := by
  set μ := θ.1 0
  set σ := θ.1 1
  have hσ : 0 < σ := mem_thetaDomain.mp θ.2
  have hθ_eq : θ.1 = vec2 μ σ := (vec2_eta θ.1).symm
  rw [dualFisherEntry_def, dualCoordDiffeomorph_coe, dualToTheta_thetaToDual θ.2, hθ_eq]
  simp only [vec2_zero, vec2_one]
  let f00 : ℝ → ℝ := fun x ↦ (invJacobianDualToTheta μ σ 0 α * invJacobianDualToTheta μ σ 0 β) *
    (partialThetaLogLikelihood 0 (vec2 μ σ) x * partialThetaLogLikelihood 0 (vec2 μ σ) x)
  let f01 : ℝ → ℝ := fun x ↦ (invJacobianDualToTheta μ σ 0 α * invJacobianDualToTheta μ σ 1 β) *
    (partialThetaLogLikelihood 0 (vec2 μ σ) x * partialThetaLogLikelihood 1 (vec2 μ σ) x)
  let f10 : ℝ → ℝ := fun x ↦ (invJacobianDualToTheta μ σ 1 α * invJacobianDualToTheta μ σ 0 β) *
    (partialThetaLogLikelihood 1 (vec2 μ σ) x * partialThetaLogLikelihood 0 (vec2 μ σ) x)
  let f11 : ℝ → ℝ := fun x ↦ (invJacobianDualToTheta μ σ 1 α * invJacobianDualToTheta μ σ 1 β) *
    (partialThetaLogLikelihood 1 (vec2 μ σ) x * partialThetaLogLikelihood 1 (vec2 μ σ) x)
  have hexp : ∫ x, partialDualLogLikelihood α (thetaToDual (vec2 μ σ)) x *
        partialDualLogLikelihood β (thetaToDual (vec2 μ σ)) x ∂(gaussianMeasure μ σ) =
      ∫ x, ((f00 x + f01 x) + (f10 x + f11 x)) ∂(gaussianMeasure μ σ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [f00, f01, f10, f11]
    rw [partialDualLogLikelihood_eq_sum_invJacobian α μ hσ x,
      partialDualLogLikelihood_eq_sum_invJacobian β μ hσ x, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  have hi00 : Integrable f00 (gaussianMeasure μ σ) :=
    (integrable_mul_partialThetaLogLikelihood 0 0 μ hσ).const_mul _
  have hi01 : Integrable f01 (gaussianMeasure μ σ) :=
    (integrable_mul_partialThetaLogLikelihood 0 1 μ hσ).const_mul _
  have hi10 : Integrable f10 (gaussianMeasure μ σ) :=
    (integrable_mul_partialThetaLogLikelihood 1 0 μ hσ).const_mul _
  have hi11 : Integrable f11 (gaussianMeasure μ σ) :=
    (integrable_mul_partialThetaLogLikelihood 1 1 μ hσ).const_mul _
  rw [hexp,
    integral_add (f := fun x ↦ f00 x + f01 x) (g := fun x ↦ f10 x + f11 x)
      (hi00.add hi01) (hi10.add hi11),
    integral_add (f := f00) (g := f01) hi00 hi01,
    integral_add (f := f10) (g := f11) hi10 hi11]
  dsimp only [f00, f01, f10, f11]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hg00 : ∫ x, partialThetaLogLikelihood 0 (vec2 μ σ) x *
      partialThetaLogLikelihood 0 (vec2 μ σ) x ∂(gaussianMeasure μ σ) = 1 / σ ^ 2 := by
    rw [← hθ_eq]
    exact thetaFisherEntry_zero_zero θ
  have hg01 : ∫ x, partialThetaLogLikelihood 0 (vec2 μ σ) x *
      partialThetaLogLikelihood 1 (vec2 μ σ) x ∂(gaussianMeasure μ σ) = 0 := by
    rw [← hθ_eq]
    exact thetaFisherEntry_zero_one θ
  have hg10 : ∫ x, partialThetaLogLikelihood 1 (vec2 μ σ) x *
      partialThetaLogLikelihood 0 (vec2 μ σ) x ∂(gaussianMeasure μ σ) = 0 := by
    rw [← hθ_eq]
    exact thetaFisherEntry_one_zero θ
  have hg11 : ∫ x, partialThetaLogLikelihood 1 (vec2 μ σ) x *
      partialThetaLogLikelihood 1 (vec2 μ σ) x ∂(gaussianMeasure μ σ) = 2 / σ ^ 2 := by
    rw [← hθ_eq]
    exact thetaFisherEntry_one_one θ
  rw [hg00, hg01, hg10, hg11]
  ring

/-- `(0, 0)`-entry `(σ² + 2 μ²) / σ⁴` of `dualFisherMatrix`. -/
@[simp]
theorem dualFisherEntry_zero_zero (θ : thetaDomain) :
    dualFisherEntry (dualCoordDiffeomorph θ) 0 0 =
      ((θ.1 1) ^ 2 + 2 * (θ.1 0) ^ 2) / (θ.1 1) ^ 4 := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualFisherEntry_eq_invJacobian_quadForm θ 0 0]
  simp only [invJacobianDualToTheta_zero_zero, invJacobianDualToTheta_one_zero]
  field_simp [hne]

/-- `(0, 1)`-entry `-μ / σ⁴` of `dualFisherMatrix`. -/
@[simp]
theorem dualFisherEntry_zero_one (θ : thetaDomain) :
    dualFisherEntry (dualCoordDiffeomorph θ) 0 1 = -(θ.1 0) / (θ.1 1) ^ 4 := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualFisherEntry_eq_invJacobian_quadForm θ 0 1]
  simp only [invJacobianDualToTheta_zero_zero, invJacobianDualToTheta_zero_one,
    invJacobianDualToTheta_one_zero, invJacobianDualToTheta_one_one]
  field_simp [hne]
  ring

/-- `(1, 0)`-entry `-μ / σ⁴` of `dualFisherMatrix`. -/
@[simp]
theorem dualFisherEntry_one_zero (θ : thetaDomain) :
    dualFisherEntry (dualCoordDiffeomorph θ) 1 0 = -(θ.1 0) / (θ.1 1) ^ 4 := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualFisherEntry_eq_invJacobian_quadForm θ 1 0]
  simp only [invJacobianDualToTheta_zero_zero, invJacobianDualToTheta_zero_one,
    invJacobianDualToTheta_one_zero, invJacobianDualToTheta_one_one]
  field_simp [hne]
  ring

/-- `(1, 1)`-entry `1 / (2 σ⁴)` of `dualFisherMatrix`. -/
@[simp]
theorem dualFisherEntry_one_one (θ : thetaDomain) :
    dualFisherEntry (dualCoordDiffeomorph θ) 1 1 = 1 / (2 * (θ.1 1) ^ 4) := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualFisherEntry_eq_invJacobian_quadForm θ 1 1]
  simp only [invJacobianDualToTheta_zero_one, invJacobianDualToTheta_one_one]
  field_simp [hne]
  ring

/-- Explicit Fisher information matrix in dual coordinates `ξ = (μ, μ² + σ²)`:
`G_d = σ⁻⁴ [[σ² + 2 μ², -μ], [-μ, 1 / 2]]`. -/
theorem dualFisherMatrix_eq (θ : thetaDomain) :
    dualFisherMatrix (dualCoordDiffeomorph θ) =
      Matrix.of ![![((θ.1 1) ^ 2 + 2 * (θ.1 0) ^ 2) / (θ.1 1) ^ 4, -(θ.1 0) / (θ.1 1) ^ 4],
        ![-(θ.1 0) / (θ.1 1) ^ 4, 1 / (2 * (θ.1 1) ^ 4)]] := by
  ext α β
  fin_cases α
  · fin_cases β
    · exact dualFisherEntry_zero_zero θ
    · exact dualFisherEntry_zero_one θ
  · fin_cases β
    · exact dualFisherEntry_one_zero θ
    · exact dualFisherEntry_one_one θ

/-- Direct evaluation of `dualFisherMatrix ξ` in dual coordinates `(ξ₁, ξ₂) ∈ dualDomain` with
`ξ₂ - ξ₁² = σ²`. -/
theorem dualFisherMatrix_eq_coords (ξ : dualDomain) :
    dualFisherMatrix ξ =
      Matrix.of ![![(ξ.1 1 + (ξ.1 0) ^ 2) / (ξ.1 1 - (ξ.1 0) ^ 2) ^ 2,
          -(ξ.1 0) / (ξ.1 1 - (ξ.1 0) ^ 2) ^ 2],
        ![-(ξ.1 0) / (ξ.1 1 - (ξ.1 0) ^ 2) ^ 2,
          1 / (2 * (ξ.1 1 - (ξ.1 0) ^ 2) ^ 2)]] := by
  set θ := dualCoordDiffeomorph.symm ξ
  have hξ : ξ = dualCoordDiffeomorph θ := (dualCoordDiffeomorph.apply_symm_apply ξ).symm
  have hsub : 0 ≤ ξ.1 1 - (ξ.1 0) ^ 2 := sub_nonneg.mpr (mem_dualDomain.mp ξ.2).le
  have hθ0 : θ.1 0 = ξ.1 0 := by
    rw [dualCoordDiffeomorph_symm_coe, dualToTheta_zero]
  have hθ1_sq : (θ.1 1) ^ 2 = ξ.1 1 - (ξ.1 0) ^ 2 := by
    rw [dualCoordDiffeomorph_symm_coe, dualToTheta_one]
    exact Real.sq_sqrt hsub
  have hθ1_pow4 : (θ.1 1) ^ 4 = (ξ.1 1 - (ξ.1 0) ^ 2) ^ 2 := by
    calc
      (θ.1 1) ^ 4 = ((θ.1 1) ^ 2) ^ 2 := by ring
      _ = (ξ.1 1 - (ξ.1 0) ^ 2) ^ 2 := by rw [hθ1_sq]
  have hlhs : dualFisherMatrix ξ = dualFisherMatrix (dualCoordDiffeomorph θ) :=
    congrArg dualFisherMatrix hξ
  rw [hlhs, dualFisherMatrix_eq θ, hθ0, hθ1_sq, hθ1_pow4]
  ext α β
  fin_cases α
  · fin_cases β
    · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · fin_cases β
    · simp only [Fin.mk_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Determinant of the dual Fisher information matrix: `det G_d = 1 / (2 σ⁶)`. -/
@[simp]
theorem det_dualFisherMatrix (θ : thetaDomain) :
    (dualFisherMatrix (dualCoordDiffeomorph θ)).det = 1 / (2 * (θ.1 1) ^ 6) := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualFisherMatrix_eq θ, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hne]
  ring

/-- Inverse Fisher information matrix `G_d⁻¹ = [[σ², 2 μ σ²], [2 μ σ², 2 σ⁴ + 4 μ² σ²]]` in dual
coordinates. -/
def dualInvFisherMatrix (μ σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![σ ^ 2, 2 * μ * σ ^ 2], ![2 * μ * σ ^ 2, 2 * σ ^ 4 + 4 * μ ^ 2 * σ ^ 2]]

/-- Definitional unfolding of `dualInvFisherMatrix`. -/
theorem dualInvFisherMatrix_def (μ σ : ℝ) :
    dualInvFisherMatrix μ σ =
      Matrix.of ![![σ ^ 2, 2 * μ * σ ^ 2], ![2 * μ * σ ^ 2, 2 * σ ^ 4 + 4 * μ ^ 2 * σ ^ 2]] := by
  rfl

/-- Right-inverse matrix identity `dualFisherMatrix (dualCoordDiffeomorph θ) * G_d⁻¹ = 1`. -/
theorem dualFisherMatrix_mul_dualInvFisherMatrix (θ : thetaDomain) :
    dualFisherMatrix (dualCoordDiffeomorph θ) * dualInvFisherMatrix (θ.1 0) (θ.1 1) = 1 := by
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualFisherMatrix_eq θ, dualInvFisherMatrix_def]
  ext α β
  fin_cases α
  · fin_cases β
    · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      field_simp [hne]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_ne,
        ne_eq, zero_ne_one, not_false_eq_true]
      field_simp [hne]
      ring
  · fin_cases β
    · simp only [Fin.mk_one, Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_ne,
        ne_eq, one_ne_zero, not_false_eq_true]
      field_simp [hne]
      ring
    · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      field_simp [hne]
      ring

/-- Exact nonsingular matrix inverse `(dualFisherMatrix (dualCoordDiffeomorph θ))⁻¹ = G_d⁻¹`. -/
theorem inv_dualFisherMatrix (θ : thetaDomain) :
    (dualFisherMatrix (dualCoordDiffeomorph θ))⁻¹ = dualInvFisherMatrix (θ.1 0) (θ.1 1) :=
  Matrix.inv_eq_right_inv (dualFisherMatrix_mul_dualInvFisherMatrix θ)

/-- Positive-definiteness of `dualFisherMatrix ξ` at every point `ξ ∈ dualDomain`. -/
theorem posDef_dualFisherMatrix (ξ : dualDomain) : (dualFisherMatrix ξ).PosDef := by
  set θ := dualCoordDiffeomorph.symm ξ
  have hξ : ξ = dualCoordDiffeomorph θ := (dualCoordDiffeomorph.apply_symm_apply ξ).symm
  rw [hξ]
  set μ := θ.1 0
  set σ := θ.1 1
  have hσ : 0 < σ := mem_thetaDomain.mp θ.2
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext α β
    fin_cases α
    · fin_cases β
      · simp [dualFisherMatrix_eq θ]
      · simp [dualFisherMatrix_eq θ]
    · fin_cases β
      · simp [dualFisherMatrix_eq θ]
      · simp [dualFisherMatrix_eq θ]
  · have hsum : (v.sum fun i xi ↦ v.sum fun j xj ↦
        star xi * dualFisherMatrix (dualCoordDiffeomorph θ) i j * xj) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          v i * dualFisherMatrix (dualCoordDiffeomorph θ) i j * v j := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp
    rw [hsum, dualFisherMatrix_eq θ, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hquad :
        (v 0 * ((σ ^ 2 + 2 * μ ^ 2) / σ ^ 4) * v 0 + v 0 * (-μ / σ ^ 4) * v 1) +
          (v 1 * (-μ / σ ^ 4) * v 0 + v 1 * (1 / (2 * σ ^ 4)) * v 1) =
        ((v 0) ^ 2 * σ ^ 2 + (1 / 2) * (2 * μ * v 0 - v 1) ^ 2) / σ ^ 4 := by
      have hne : σ ≠ 0 := hσ.ne'
      field_simp [hne]
      ring
    rw [hquad]
    have hden : 0 < σ ^ 4 := by positivity
    apply div_pos _ hden
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        ext i
        fin_cases i
        · exact hv0
        · exact h1
      rw [hv0]
      have heq0 : (0 : ℝ) ^ 2 * σ ^ 2 + 1 / 2 * (2 * μ * 0 - v 1) ^ 2 =
          (1 / 2) * (v 1) ^ 2 := by
        ring
      rw [heq0]
      have hsq1 : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hv1
      positivity
    · have hp0 : 0 < (v 0) ^ 2 * σ ^ 2 := by
        have hsq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
        positivity
      have hp1 : 0 ≤ (1 / 2 : ℝ) * (2 * μ * v 0 - v 1) ^ 2 := by positivity
      linarith

/-- Concrete evaluation of `dualFisherMatrix` and its determinant at `shiftedGaussianDual = (1, 2)`
(`μ = 1, σ = 1`), yielding `[[3, -1], [-1, 1/2]]` and determinant `1/2`. -/
theorem dualFisherMatrix_shiftedGaussianDual :
    dualFisherMatrix shiftedGaussianDual = Matrix.of ![![3, -1], ![-1, 1 / 2]] ∧
      (dualFisherMatrix shiftedGaussianDual).det = 1 / 2 := by
  rw [← dualCoordDiffeomorph_shiftedGaussianTheta]
  constructor
  · rw [dualFisherMatrix_eq shiftedGaussianTheta, shiftedGaussianTheta_coe]
    ext α β
    fin_cases α
    · fin_cases β
      · norm_num [vec2_zero, vec2_one]
      · norm_num [vec2_zero, vec2_one]
    · fin_cases β
      · norm_num [vec2_zero, vec2_one]
      · norm_num [vec2_zero, vec2_one]
  · rw [det_dualFisherMatrix shiftedGaussianTheta, shiftedGaussianTheta_coe]
    norm_num [vec2_one]

/-! ### Smooth `ContMDiffRiemannianMetric` realizations and Riemannian isometry -/

/-- Ambient linear isomorphism `(μ, σ) ↦ (√2 σ, μ)` mapping `thetaDomain` onto
`poincareRightHalfPlane`. -/
def thetaToPoincareLinear (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.sqrt 2 * θ 1) (θ 0)

/-- Inverse linear isomorphism `(z₀, z₁) ↦ (z₁, z₀ / √2)`. -/
def poincareToThetaLinear (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (z 1) (z 0 / Real.sqrt 2)

/-- Smooth diffeomorphism `thetaDomain ≃ₘ^∞ poincareRightHalfPlane` realizing
`(μ, σ) ↦ (√2 σ, μ)`. -/
def thetaPoincareDiffeomorph :
    thetaDomain ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ poincareRightHalfPlane where
  toFun θ := ⟨thetaToPoincareLinear θ.1, by
    rw [mem_poincareRightHalfPlane, thetaToPoincareLinear, vec2_zero]
    have hσ : 0 < θ.1 1 := mem_thetaDomain.mp θ.2
    positivity⟩
  invFun z := ⟨poincareToThetaLinear z.1, by
    rw [mem_thetaDomain, poincareToThetaLinear, vec2_one]
    have hz : 0 < z.1 0 := mem_poincareRightHalfPlane.mp z.2
    positivity⟩
  left_inv θ := by
    apply Subtype.ext
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp [poincareToThetaLinear, thetaToPoincareLinear]
    · simp only [Fin.mk_one, poincareToThetaLinear, thetaToPoincareLinear, vec2_zero, vec2_one]
      field_simp [h2]
  right_inv z := by
    apply Subtype.ext
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, poincareToThetaLinear, thetaToPoincareLinear, vec2_zero, vec2_one]
      field_simp [h2]
    · simp [poincareToThetaLinear, thetaToPoincareLinear]
  contMDiff_toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff poincareRightHalfPlane]
    have hcd : ContDiff ℝ ∞ thetaToPoincareLinear := by
      have heq : thetaToPoincareLinear =
          fun y : EuclideanSpace ℝ (Fin 2) ↦
            (Real.sqrt 2 * coordProj 1 y) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (coordProj 0 y) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        funext y
        ext i
        fin_cases i
        · simp [thetaToPoincareLinear, coordProj_apply, EuclideanSpace.single]
        · simp [thetaToPoincareLinear, coordProj_apply, EuclideanSpace.single]
      rw [heq]
      exact ((contDiff_const.mul (coordProj 1).contDiff).smul contDiff_const).add
        ((coordProj 0).contDiff.smul contDiff_const)
    exact hcd.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff thetaDomain]
    have hcd : ContDiff ℝ ∞ poincareToThetaLinear := by
      have heq : poincareToThetaLinear =
          fun y : EuclideanSpace ℝ (Fin 2) ↦
            (coordProj 1 y) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (coordProj 0 y / Real.sqrt 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        funext y
        ext i
        fin_cases i
        · simp [poincareToThetaLinear, coordProj_apply, EuclideanSpace.single]
        · simp [poincareToThetaLinear, coordProj_apply, EuclideanSpace.single]
      rw [heq]
      exact ((coordProj 1).contDiff.smul contDiff_const).add
        (((coordProj 0).contDiff.div_const (Real.sqrt 2)).smul contDiff_const)
    exact hcd.contMDiff.comp contMDiff_subtype_val

private theorem contDiffOn_two_poincareFactor :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (z 0 ^ 2)⁻¹) poincareRightHalfPlane :=
  contDiffOn_const.mul contDiffOn_poincareHalfPlane_factor

private theorem two_poincareFactor_pos {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ poincareRightHalfPlane) :
    0 < 2 * (z 0 ^ 2)⁻¹ :=
  mul_pos two_pos (poincareHalfPlane_factor_pos hz)

/-- Scaled Poincaré half-plane isothermal metric `2 z₀⁻² (dz₀² + dz₁²)`. -/
def scaledPoincareMetric :
    ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun z : poincareRightHalfPlane ↦ TangentSpace (𝓡 2) z) :=
  isothermalMetric poincareRightHalfPlane (fun z ↦ 2 * (z 0 ^ 2)⁻¹)
    contDiffOn_two_poincareFactor (fun _ hz ↦ two_poincareFactor_pos hz)

/-- Definitional unfolding of `scaledPoincareMetric`. -/
theorem scaledPoincareMetric_def :
    scaledPoincareMetric =
      isothermalMetric poincareRightHalfPlane (fun z ↦ 2 * (z 0 ^ 2)⁻¹)
        (contDiffOn_const.mul contDiffOn_poincareHalfPlane_factor)
        (fun _ hz ↦ mul_pos two_pos (poincareHalfPlane_factor_pos hz)) := by
  rfl

/-- Smooth Fisher Riemannian metric on `thetaDomain`, obtained by pulling back
`scaledPoincareMetric` along `thetaPoincareDiffeomorph`. -/
def thetaFisherRiemannianMetric :
    ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun θ : thetaDomain ↦ TangentSpace (𝓡 2) θ) :=
  scaledPoincareMetric.pullback thetaPoincareDiffeomorph
    (by simpa using thetaPoincareDiffeomorph.contMDiff)
    (fun θ ↦ (thetaPoincareDiffeomorph.isInvertible_mfderiv (by simp) (x := θ)).injective)

/-- Definitional unfolding of `thetaFisherRiemannianMetric`. -/
theorem thetaFisherRiemannianMetric_def :
    thetaFisherRiemannianMetric =
      scaledPoincareMetric.pullback thetaPoincareDiffeomorph
        (by simpa using thetaPoincareDiffeomorph.contMDiff)
        (fun θ ↦ (thetaPoincareDiffeomorph.isInvertible_mfderiv (by simp) (x := θ)).injective) := by
  rfl

/-- Helper evaluating `mfderiv` of a map between open subsets of `EuclideanSpace ℝ (Fin 2)` that
restricts an ambient map with Fréchet derivative `L`. -/
private theorem tangentSpaceCastModel_mfderiv_opens_apply
    {U V : Opens (EuclideanSpace ℝ (Fin 2))} {f : U → V}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {x : U}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f x)
    (hA : HasFDerivAt A L x.1)
    (hcomp : (Subtype.val : V → EuclideanSpace ℝ (Fin 2)) ∘ f =
      A ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin 2)))
    (v : TangentSpace (𝓡 2) x) :
    tangentSpaceCastModel (𝓡 2) (f x) (mfderiv (𝓡 2) (𝓡 2) f x v) =
      L (tangentSpaceCastModel (𝓡 2) x v) := by
  have h1 := congrArg (fun g : U → EuclideanSpace ℝ (Fin 2) ↦ mfderiv (𝓡 2) (𝓡 2) g x v) hcomp
  dsimp only at h1
  rw [mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hf,
    mfderiv_comp x hA.hasMFDerivAt.mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    mfderiv_subtype_val, mfderiv_subtype_val, hA.hasMFDerivAt.mfderiv] at h1
  have e₁ := TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓡 2) (f x)
    (mfderiv (𝓡 2) (𝓡 2) f x v)
  have e₂ := TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓡 2) x v
  exact e₁.symm.trans (h1.trans (congrArg L e₂))

/-- Explicit coordinate evaluation of `mfderiv` of `thetaPoincareDiffeomorph`. -/
private theorem mfderiv_thetaPoincareDiffeomorph_apply (θ : thetaDomain)
    (v : TangentSpace (𝓡 2) θ) :
    tangentSpaceCastModel (𝓡 2) (thetaPoincareDiffeomorph θ)
        (mfderiv (𝓡 2) (𝓡 2) thetaPoincareDiffeomorph θ v) =
      thetaToPoincareLinear (tangentSpaceCastModel (𝓡 2) θ v) := by
  have hcomp : ((Subtype.val : poincareRightHalfPlane → EuclideanSpace ℝ (Fin 2)) ∘
      thetaPoincareDiffeomorph) =
      thetaToPoincareLinear ∘ (Subtype.val : thetaDomain → EuclideanSpace ℝ (Fin 2)) := by
    rfl
  have hlin : HasFDerivAt thetaToPoincareLinear
      (((Real.sqrt 2) • coordProj 1).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (coordProj 0).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) θ.1 := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (coordProj 0) θ.1 :=
      (coordProj 0).hasFDerivAt
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (coordProj 1) θ.1 :=
      (coordProj 1).hasFDerivAt
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt 2 * y 1)
        ((Real.sqrt 2) • coordProj 1) θ.1 := h1.const_mul (Real.sqrt 2)
    have heq : thetaToPoincareLinear =
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          (Real.sqrt 2 * y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (y 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext y
      ext i
      fin_cases i
      · simp [thetaToPoincareLinear, EuclideanSpace.single]
      · simp [thetaToPoincareLinear, EuclideanSpace.single]
    rw [heq]
    exact (hmul.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (h0.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hmfd := tangentSpaceCastModel_mfderiv_opens_apply
    (thetaPoincareDiffeomorph.contMDiff.mdifferentiableAt (by simp)) hlin hcomp v
  rw [hmfd]
  ext i
  fin_cases i
  · simp [thetaToPoincareLinear, coordProj_apply, EuclideanSpace.single]
  · simp [thetaToPoincareLinear, coordProj_apply, EuclideanSpace.single]

/-- The fiberwise inner product of `thetaFisherRiemannianMetric` at `θ = (μ, σ) ∈ thetaDomain`
equals `(1 / σ²) u₀ v₀ + (2 / σ²) u₁ v₁`. -/
@[simp]
theorem thetaFisherRiemannianMetric_inner (θ : thetaDomain) (u v : TangentSpace (𝓡 2) θ) :
    thetaFisherRiemannianMetric.inner θ u v =
      (1 / (θ.1 1) ^ 2) * tangentSpaceCastModel (𝓡 2) θ u 0 *
          tangentSpaceCastModel (𝓡 2) θ v 0 +
        (2 / (θ.1 1) ^ 2) * tangentSpaceCastModel (𝓡 2) θ u 1 *
          tangentSpaceCastModel (𝓡 2) θ v 1 := by
  rw [thetaFisherRiemannianMetric, Bundle.ContMDiffRiemannianMetric.pullback_inner,
    scaledPoincareMetric, isothermalMetric_inner,
    mfderiv_thetaPoincareDiffeomorph_apply, mfderiv_thetaPoincareDiffeomorph_apply]
  have hz0 : (thetaPoincareDiffeomorph θ).1 0 = Real.sqrt 2 * θ.1 1 := by
    change thetaToPoincareLinear θ.1 0 = Real.sqrt 2 * θ.1 1
    rw [thetaToPoincareLinear, vec2_zero]
  rw [hz0]
  set u' := tangentSpaceCastModel (𝓡 2) θ u
  set v' := tangentSpaceCastModel (𝓡 2) θ v
  have hinner : inner ℝ (thetaToPoincareLinear u') (thetaToPoincareLinear v') =
      (Real.sqrt 2 * u' 1) * (Real.sqrt 2 * v' 1) + u' 0 * v' 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [thetaToPoincareLinear, vec2_zero, vec2_one, RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hmul2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  have hden : (Real.sqrt 2 * θ.1 1) ^ 2 = 2 * (θ.1 1) ^ 2 := by
    calc
      (Real.sqrt 2 * θ.1 1) ^ 2 = (Real.sqrt 2) ^ 2 * (θ.1 1) ^ 2 := by ring
      _ = 2 * (θ.1 1) ^ 2 := by rw [hsq2]
  have hprod : (Real.sqrt 2 * u' 1) * (Real.sqrt 2 * v' 1) = 2 * u' 1 * v' 1 := by
    calc
      (Real.sqrt 2 * u' 1) * (Real.sqrt 2 * v' 1) =
          (Real.sqrt 2 * Real.sqrt 2) * u' 1 * v' 1 := by ring
      _ = 2 * u' 1 * v' 1 := by rw [hmul2]
  rw [hden, hprod]
  field_simp [hne]
  ring

/-- Smooth Fisher Riemannian metric `G_d` on `dualDomain`, obtained by pulling back
`thetaFisherRiemannianMetric` along `dualCoordDiffeomorph.symm`. -/
def dualFisherRiemannianMetric :
    ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
  thetaFisherRiemannianMetric.pullback dualCoordDiffeomorph.symm
    (by simpa using dualCoordDiffeomorph.symm.contMDiff)
    (fun ξ ↦ (dualCoordDiffeomorph.symm.isInvertible_mfderiv (by simp) (x := ξ)).injective)

/-- Definitional unfolding of `dualFisherRiemannianMetric`. -/
theorem dualFisherRiemannianMetric_def :
    dualFisherRiemannianMetric =
      thetaFisherRiemannianMetric.pullback dualCoordDiffeomorph.symm
        (by simpa using dualCoordDiffeomorph.symm.contMDiff)
        (fun ξ ↦
          (dualCoordDiffeomorph.symm.isInvertible_mfderiv (by simp) (x := ξ)).injective) := by
  rfl

/-- Riemannian isometry `(dualDomain, G_d) ≃ᵢ (thetaDomain, g)` induced by
`dualCoordDiffeomorph.symm`. -/
def dualCoordRiemannianIsometry :
    let _ : RiemannianBundle (fun ξ : dualDomain ↦ TangentSpace (𝓡 2) ξ) :=
      ⟨dualFisherRiemannianMetric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun θ : thetaDomain ↦ TangentSpace (𝓡 2) θ) :=
      ⟨thetaFisherRiemannianMetric.toRiemannianMetric⟩
    TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) dualDomain thetaDomain :=
  thetaFisherRiemannianMetric.pullbackRiemannianIsometry dualCoordDiffeomorph.symm
    (by simpa using dualCoordDiffeomorph.symm.contMDiff)
    (fun ξ ↦ (dualCoordDiffeomorph.symm.isInvertible_mfderiv (by simp) (x := ξ)).injective)

/-- Explicit coordinate evaluation of `mfderiv` of `dualCoordDiffeomorph.symm` at
`dualCoordDiffeomorph θ`. -/
theorem mfderiv_dualCoordDiffeomorph_symm_apply (θ : thetaDomain)
    (v : TangentSpace (𝓡 2) (dualCoordDiffeomorph θ)) :
    let v' := tangentSpaceCastModel (𝓡 2) (dualCoordDiffeomorph θ) v
    tangentSpaceCastModel (𝓡 2) (dualCoordDiffeomorph.symm (dualCoordDiffeomorph θ))
        (mfderiv (𝓡 2) (𝓡 2) dualCoordDiffeomorph.symm (dualCoordDiffeomorph θ) v) =
      vec2 (v' 0) (-(θ.1 0) / (θ.1 1) * v' 0 + 1 / (2 * (θ.1 1)) * v' 1) := by
  intro v'
  set μ := θ.1 0
  set σ := θ.1 1
  have hσ : 0 < σ := mem_thetaDomain.mp θ.2
  have hcomp : ((Subtype.val : thetaDomain → EuclideanSpace ℝ (Fin 2)) ∘
      dualCoordDiffeomorph.symm) =
      dualToTheta ∘ (Subtype.val : dualDomain → EuclideanSpace ℝ (Fin 2)) := by
    funext ξ
    exact dualCoordDiffeomorph_symm_coe ξ
  have hfd_base := hasFDerivAt_dualToTheta μ hσ
  rw [vec2_eta θ.1, ← dualCoordDiffeomorph_coe θ] at hfd_base
  have hmfd := tangentSpaceCastModel_mfderiv_opens_apply
    (dualCoordDiffeomorph.symm.contMDiff.mdifferentiableAt (by simp)) hfd_base hcomp v
  rw [hmfd]
  ext i
  fin_cases i
  · simp [v', EuclideanSpace.single]
  · simp [v', EuclideanSpace.single]

/-- Fiberwise inner product of `dualFisherRiemannianMetric` at `ξ = dualCoordDiffeomorph θ` matches
the quadratic form of `dualFisherMatrix ξ` (`G_d`). -/
theorem dualFisherRiemannianMetric_inner (θ : thetaDomain)
    (u v : TangentSpace (𝓡 2) (dualCoordDiffeomorph θ)) :
    let ξ := dualCoordDiffeomorph θ
    let u' : Fin 2 → ℝ := fun α ↦ tangentSpaceCastModel (𝓡 2) ξ u α
    let v' : Fin 2 → ℝ := fun β ↦ tangentSpaceCastModel (𝓡 2) ξ v β
    dualFisherRiemannianMetric.inner ξ u v = u' ⬝ᵥ (dualFisherMatrix ξ *ᵥ v') := by
  intro ξ u' v'
  have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
  rw [dualFisherRiemannianMetric, Bundle.ContMDiffRiemannianMetric.pullback_inner,
    thetaFisherRiemannianMetric_inner,
    mfderiv_dualCoordDiffeomorph_symm_apply θ u, mfderiv_dualCoordDiffeomorph_symm_apply θ v,
    dualFisherMatrix_eq θ]
  have hsymm_θ : (dualCoordDiffeomorph.symm (dualCoordDiffeomorph θ)).1 1 = θ.1 1 := by
    rw [dualCoordDiffeomorph.symm_apply_apply]
  rw [hsymm_θ]
  simp only [vec2_zero, vec2_one, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  dsimp only [u', v']
  field_simp [hne]
  ring

end Papers.arxiv_2507_08141
