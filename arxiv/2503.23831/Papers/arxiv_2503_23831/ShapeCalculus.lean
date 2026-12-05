
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Fullana, Alejandro Quirós Rodríguez,
   Vincent Le Chenadec, Taraneh Sayadi, "Adjoint-based optimization of the Rayleigh-Bénard
   instability with melting boundary", arXiv:2503.23831, https://arxiv.org/abs/2503.23831.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Level-Set Geometry and Shape Calculus on Moving Boundaries

Formalizes the level-set distance and normal operators from Section 2 (`\label{sec:equations}`)
and the shape calculus theorems from Appendix A (`\label{theo:boundary_integral}`,
`\label{theo:surface_transport}`, `\label{coro:surface_transport}`) of Fullana,
Quirós Rodríguez, Le Chenadec, and Sayadi (`arXiv:2503.23831v1`).

## Main declarations

- `Papers.«arxiv-2503.23831».Vec2`, `grad2`, `div2`, `laplacian2`: 2D Euclidean differential
  operators on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.«arxiv-2503.23831».levelSetSignature`, `signedDistance`, `unitNormal`, `normalDeriv`:
  level-set sign function (`\eqref{eq:signature}`), signed distance
  (`\Omega_S`/`\Gamma`/`\Omega_L`), unit normal (`\eqref{eq:normal_vector}`), and normal
  derivative.
- `Papers.«arxiv-2503.23831».PeriodicCurve2D`, `MovingPeriodicCurve2D`, `meanCurvature`,
  `tangentialDiv`, `curveIntegral`: periodic and time-dependent 2D interface curves with arc-length
  integration, mean curvature, and tangential divergence.
- `Papers.«arxiv-2503.23831».hasDerivAt_curveIntegral_normalPerturbation`: derivative of a boundary
  integral under normal level-set perturbation (`\label{theo:boundary_integral}`).
- `Papers.«arxiv-2503.23831».hasDerivAt_movingCurveIntegral`: surface transport theorem on a
  moving curve (`\label{theo:surface_transport}`).
- `Papers.«arxiv-2503.23831».integral_movingCurve_ibp`: integration by parts in time on a moving
  surface (`\label{coro:surface_transport}`).

## Source correspondence

- `RB.tex`:
  - Signed distance & signature (`\eqref{eq:signature}`, `\eqref{eq:normal_vector}`):
    `signedDistance`, `levelSetSignature`, `unitNormal`, `normalDeriv`.
  - Theorem A (`\label{theo:boundary_integral}`):
    `hasDerivAt_curveIntegral_normalPerturbation`.
  - Theorem B (`\label{theo:surface_transport}`):
    `hasDerivAt_movingCurveIntegral`.
  - Corollary 1 / Corollary B (`\label{coro:surface_transport}`):
    `integral_movingCurve_ibp`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Topology InnerProductSpace
open scoped Gradient Interval

namespace Papers.arxiv_2503_23831

/-! ### 1. Two-Dimensional Euclidean Vector Calculus -/

/-- Two-dimensional Euclidean space `ℝ²` modeled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Construct a 2D Euclidean vector from horizontal and vertical coordinates `(x, y)`. -/
noncomputable def mkVec2 (x y : ℝ) : Vec2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp]
lemma mkVec2_apply_zero (x y : ℝ) : mkVec2 x y 0 = x := rfl

@[simp]
lemma mkVec2_apply_one (x y : ℝ) : mkVec2 x y 1 = y := rfl

lemma inner_vec2 (u v : Vec2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma norm_sq_vec2 (u : Vec2) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]
  ring

/-- Spatial gradient `∇f` on `Vec2`. -/
noncomputable def grad2 (f : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  gradient f x

lemma grad2_def (f : Vec2 → ℝ) (x : Vec2) : grad2 f x = gradient f x := rfl

/-- Spatial divergence `∇ · v = ∂₀ v₀ + ∂₁ v₁` on `Vec2`. -/
noncomputable def div2 (v : Vec2 → Vec2) (x : Vec2) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ v x (EuclideanSpace.single i 1) i

lemma div2_def (v : Vec2 → Vec2) (x : Vec2) :
    div2 v x = ∑ i : Fin 2, fderiv ℝ v x (EuclideanSpace.single i 1) i := rfl

/-- Spatial Laplacian `∇² f = ∇ · (∇ f)` on `Vec2`. -/
noncomputable def laplacian2 (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  div2 (grad2 f) x

lemma laplacian2_def (f : Vec2 → ℝ) (x : Vec2) : laplacian2 f x = div2 (grad2 f) x := rfl

lemma grad2_eq_gradient (f : Vec2 → ℝ) (x : Vec2) : grad2 f x = gradient f x := rfl

lemma inner_grad2_eq_fderiv (f : Vec2 → ℝ) (x v : Vec2) :
    inner ℝ (grad2 f x) v = fderiv ℝ f x v := by
  rw [grad2, gradient, toDual_symm_apply]

lemma hasDerivAt_comp_vec2 {f : Vec2 → ℝ} {γ : ℝ → Vec2} {γ' : Vec2} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ f (γ s)) (inner ℝ (grad2 f (γ t)) γ') t := by
  rw [inner_grad2_eq_fderiv]
  exact hf.hasFDerivAt.comp_hasDerivAt t hγ

lemma hasDerivAt_comp_time_space {f : ℝ → Vec2 → ℝ} {γ : ℝ → Vec2} {γ' : Vec2} {t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, γ t))
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ f s (γ s))
      (deriv (fun s ↦ f s (γ t)) t + inner ℝ (grad2 (f t) (γ t)) γ') t := by
  have hpair : HasDerivAt (fun s : ℝ ↦ (s, γ s)) ((1 : ℝ), γ') t :=
    (hasDerivAt_id t).prodMk hγ
  have hcomp : HasDerivAt (fun s ↦ f s (γ s))
      (fderiv ℝ (Function.uncurry f) (t, γ t) (1, γ')) t := by
    exact hf.hasFDerivAt.comp_hasDerivAt t hpair
  have ht : HasDerivAt (fun s ↦ f s (γ t)) (fderiv ℝ (Function.uncurry f) (t, γ t) (1, 0)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (s, γ t)) ((1 : ℝ), (0 : Vec2)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t))
    exact hf.hasFDerivAt.comp_hasDerivAt t hp
  have hx : HasFDerivAt (fun x ↦ f t x) ((fderiv ℝ (Function.uncurry f) (t, γ t)).comp
      (ContinuousLinearMap.inr ℝ ℝ Vec2)) (γ t) := by
    have hp : HasFDerivAt (fun x : Vec2 ↦ (t, x)) (ContinuousLinearMap.inr ℝ ℝ Vec2) (γ t) :=
      (hasFDerivAt_const (t : ℝ) (γ t)).prodMk (hasFDerivAt_id (γ t))
    exact hf.hasFDerivAt.comp (γ t) hp
  have hderiv_t : deriv (fun s ↦ f s (γ t)) t = fderiv ℝ (Function.uncurry f) (t, γ t) (1, 0) :=
    ht.deriv
  have hgrad_x : inner ℝ (grad2 (f t) (γ t)) γ' =
      fderiv ℝ (Function.uncurry f) (t, γ t) (0, γ') := by
    rw [inner_grad2_eq_fderiv, hx.fderiv]
    rfl
  convert hcomp using 1
  rw [hderiv_t, hgrad_x, ← map_add]
  congr 1
  ext <;> simp

private lemma continuous_deriv_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ 1 g) : Continuous (deriv g) := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have heq : deriv g = fun x ↦ fderiv ℝ g x 1 := by
    funext x
    exact ((hg.differentiable h1ne x).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).deriv
  rw [heq]
  exact (hg.continuous_fderiv h1ne).clm_apply continuous_const

/-! ### 2. Level-Set Signed Distance, Signature, and Unit Normal -/

/-- Signature function `S(φ)` from `\eqref{eq:signature}`: `-1` on `φ < 0`, `0` on `φ = 0`,
and `+1` on `φ > 0`. -/
noncomputable def levelSetSignature (r : ℝ) : ℝ :=
  if r < 0 then -1 else if r = 0 then 0 else 1

@[simp]
lemma levelSetSignature_of_neg {r : ℝ} (hr : r < 0) : levelSetSignature r = -1 := by
  simp [levelSetSignature, hr]

@[simp]
lemma levelSetSignature_zero : levelSetSignature 0 = 0 := by
  simp [levelSetSignature]

@[simp]
lemma levelSetSignature_of_pos {r : ℝ} (hr : 0 < r) : levelSetSignature r = 1 := by
  have h1 : ¬ r < 0 := not_lt.mpr hr.le
  have h2 : r ≠ 0 := hr.ne'
  simp [levelSetSignature, h1, h2]

lemma levelSetSignature_mul_self_eq_abs (r : ℝ) : levelSetSignature r * r = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [levelSetSignature_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [levelSetSignature_of_pos hr, abs_of_pos hr]; ring

lemma abs_levelSetSignature_le_one (r : ℝ) : |levelSetSignature r| ≤ 1 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp [levelSetSignature_of_neg hr]
  · simp
  · simp [levelSetSignature_of_pos hr]

/-- Signed distance level-set function `φ(x)` relative to solid region `Ω_S`, interface `Γ`,
and liquid region `Ω_L` (negative in `Ω_S`, zero on `Γ`, positive in `Ω_L`). -/
noncomputable def signedDistance (Ω_S Ω_L Γ : Set Vec2) (x : Vec2) : ℝ := by
  classical
  exact if x ∈ Γ then 0 else if x ∈ Ω_S then -Metric.infDist x Γ
    else if x ∈ Ω_L then Metric.infDist x Γ else 0

lemma signedDistance_eq_zero_of_mem_interface {Ω_S Ω_L Γ : Set Vec2} {x : Vec2} (hx : x ∈ Γ) :
    signedDistance Ω_S Ω_L Γ x = 0 := by
  classical
  simp [signedDistance, hx]

lemma signedDistance_neg_of_mem_solid {Ω_S Ω_L Γ : Set Vec2} {x : Vec2}
    (hΓ_closed : IsClosed Γ) (hΓ_ne : Γ.Nonempty) (hxS : x ∈ Ω_S) (hxΓ : x ∉ Γ) :
    signedDistance Ω_S Ω_L Γ x < 0 := by
  classical
  simp only [signedDistance, hxΓ, ↓reduceIte, hxS, Left.neg_neg_iff]
  exact (hΓ_closed.notMem_iff_infDist_pos hΓ_ne).mp hxΓ

lemma signedDistance_pos_of_mem_liquid {Ω_S Ω_L Γ : Set Vec2} {x : Vec2}
    (hΓ_closed : IsClosed Γ) (hΓ_ne : Γ.Nonempty) (hxL : x ∈ Ω_L) (hxS : x ∉ Ω_S) (hxΓ : x ∉ Γ) :
    0 < signedDistance Ω_S Ω_L Γ x := by
  classical
  simp only [signedDistance, hxΓ, ↓reduceIte, hxS, hxL]
  exact (hΓ_closed.notMem_iff_infDist_pos hΓ_ne).mp hxΓ

/-- Outward unit normal vector `n = ∇φ / ‖∇φ‖` from `\eqref{eq:normal_vector}`. -/
noncomputable def unitNormal (φ : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  ‖grad2 φ x‖⁻¹ • grad2 φ x

lemma unitNormal_def (φ : Vec2 → ℝ) (x : Vec2) :
    unitNormal φ x = ‖grad2 φ x‖⁻¹ • grad2 φ x := rfl

lemma norm_unitNormal_eq_one {φ : Vec2 → ℝ} {x : Vec2} (hφ : grad2 φ x ≠ 0) :
    ‖unitNormal φ x‖ = 1 := by
  rw [unitNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ)]

/-- Normal derivative `∂f/∂n = ∇f · n` relative to level-set function `φ`. -/
noncomputable def normalDeriv (φ f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  inner ℝ (grad2 f x) (unitNormal φ x)

lemma normalDeriv_def (φ f : Vec2 → ℝ) (x : Vec2) :
    normalDeriv φ f x = inner ℝ (grad2 f x) (unitNormal φ x) := rfl

lemma normalDeriv_eq_zero_of_const {φ : Vec2 → ℝ} (c : ℝ) (x : Vec2) :
    normalDeriv φ (fun _ ↦ c) x = 0 := by
  simp [normalDeriv, grad2, gradient]

/-! ### 3. Periodic and Moving Curves in `ℝ²` -/

/-- A `C²` horizontally `b`-periodic regular interface curve `γ : ℝ → Vec2`
(`γ(ξ + b) = γ(ξ) + (b, 0)`). -/
structure PeriodicCurve2D (b : ℝ) where
  /-- Parametrization of the interface curve. -/
  pos : ℝ → Vec2
  /-- Horizontal periodicity `γ(ξ + b) = γ(ξ) + (b, 0)`. -/
  periodic : ∀ ξ, pos (ξ + b) = pos ξ + mkVec2 b 0
  /-- `C²` regularity of the curve parametrization. -/
  contDiff : ContDiff ℝ 2 pos
  /-- Regularity (`∂_ξ γ(ξ) ≠ 0`). -/
  regular : ∀ ξ, deriv pos ξ ≠ 0

/-- Unit tangent vector `τ(ξ) = ∂_ξ γ(ξ) / ‖∂_ξ γ(ξ)‖`. -/
noncomputable def unitTangent {b : ℝ} (γ : PeriodicCurve2D b) (ξ : ℝ) : Vec2 :=
  ‖deriv γ.pos ξ‖⁻¹ • deriv γ.pos ξ

lemma unitTangent_def {b : ℝ} (γ : PeriodicCurve2D b) (ξ : ℝ) :
    unitTangent γ ξ = ‖deriv γ.pos ξ‖⁻¹ • deriv γ.pos ξ := rfl

lemma norm_unitTangent_eq_one {b : ℝ} (γ : PeriodicCurve2D b) (ξ : ℝ) :
    ‖unitTangent γ ξ‖ = 1 := by
  rw [unitTangent, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (γ.regular ξ))]

lemma deriv_pos_eq_norm_smul_unitTangent {b : ℝ} (γ : PeriodicCurve2D b) (ξ : ℝ) :
    deriv γ.pos ξ = ‖deriv γ.pos ξ‖ • unitTangent γ ξ := by
  rw [unitTangent, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (γ.regular ξ)), one_smul]

/-- Arc-length integral `∫_Γ f ds = ∫_0^b f(γ(ξ)) ‖∂_ξ γ(ξ)‖ dξ`. -/
noncomputable def curveIntegral {b : ℝ} (γ : PeriodicCurve2D b) (f : Vec2 → ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..b, f (γ.pos ξ) * ‖deriv γ.pos ξ‖

lemma curveIntegral_def {b : ℝ} (γ : PeriodicCurve2D b) (f : Vec2 → ℝ) :
    curveIntegral γ f = ∫ ξ in (0 : ℝ)..b, f (γ.pos ξ) * ‖deriv γ.pos ξ‖ := rfl

/-- Mean curvature `κ(ξ) = ‖∂_ξ γ(ξ)‖⁻¹ ⟨τ(ξ), ∂_ξ n(ξ)⟩ = div_Γ n` along `γ` with respect
to a unit normal field `n : ℝ → Vec2`. -/
noncomputable def meanCurvature {b : ℝ} (γ : PeriodicCurve2D b) (n : ℝ → Vec2) (ξ : ℝ) : ℝ :=
  ‖deriv γ.pos ξ‖⁻¹ * inner ℝ (unitTangent γ ξ) (deriv n ξ)

/-- Tangential divergence `div_Γ w = ⟨τ, Dw · τ⟩` of a 2D vector field `w` along `γ`. -/
noncomputable def tangentialDiv {b : ℝ} (γ : PeriodicCurve2D b) (w : Vec2 → Vec2) (ξ : ℝ) : ℝ :=
  inner ℝ (unitTangent γ ξ) (fderiv ℝ w (γ.pos ξ) (unitTangent γ ξ))

/-- Differentiation of `‖v(s)‖` at `s₀` when `v(s₀) ≠ 0`. -/
lemma hasDerivAt_norm_of_ne_zero {v : ℝ → Vec2} {v' : Vec2} {s₀ : ℝ}
    (hv : HasDerivAt v v' s₀) (hne : v s₀ ≠ 0) :
    HasDerivAt (fun s ↦ ‖v s‖) (inner ℝ (‖v s₀‖⁻¹ • v s₀) v') s₀ := by
  have hinner : HasDerivAt (fun s ↦ inner ℝ (v s) (v s))
      (inner ℝ (v s₀) v' + inner ℝ v' (v s₀)) s₀ := hv.inner ℝ hv
  have hnorm_sq : (fun s ↦ ‖v s‖ ^ 2) = (fun s ↦ inner ℝ (v s) (v s)) := by
    funext s; exact (real_inner_self_eq_norm_sq (v s)).symm
  have hsq : HasDerivAt (fun s ↦ ‖v s‖ ^ 2) (2 * inner ℝ (v s₀) v') s₀ := by
    rw [hnorm_sq]
    convert hinner using 1
    rw [real_inner_comm v' (v s₀)]
    ring
  have hpos : 0 < ‖v s₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsqrt := hsq.sqrt hpos.ne'
  have heq : (fun s ↦ √(‖v s‖ ^ 2)) = (fun s ↦ ‖v s‖) := by
    funext s; exact Real.sqrt_sq (norm_nonneg (v s))
  rw [heq] at hsqrt
  convert hsqrt using 1
  rw [Real.sqrt_sq (norm_nonneg (v s₀)), inner_smul_left, RCLike.conj_to_real]
  field_simp [norm_ne_zero_iff.mpr hne]

/-- Differentiation under a compact interval integral for integrands with continuous partial
derivatives on `closedBall t₀ 1 ×ˢ uIcc a b`. -/
lemma hasDerivAt_intervalIntegral_of_continuousOn {F F' : ℝ → ℝ → ℝ} {a b t₀ : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Metric.closedBall t₀ 1 ×ˢ Set.uIcc a b))
    (hF' : ContinuousOn (Function.uncurry F') (Metric.closedBall t₀ 1 ×ˢ Set.uIcc a b))
    (hderiv : ∀ t ∈ Metric.closedBall t₀ 1, ∀ ξ ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ F s ξ) (F' t ξ) t) :
    HasDerivAt (fun s ↦ ∫ ξ in a..b, F s ξ) (∫ ξ in a..b, F' t₀ ξ) t₀ := by
  have hcompact : IsCompact (Metric.closedBall t₀ 1 ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall t₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hF'
  have hmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Ι a b)) := by
    filter_upwards [Metric.closedBall_mem_nhds t₀ zero_lt_one] with t ht
    have hcont_t : ContinuousOn (F t) (Set.uIcc a b) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun ξ hξ ↦ ⟨ht, hξ⟩
    exact (hcont_t.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hint : IntervalIntegrable (F t₀) volume a b := by
    have hcont_t0 : ContinuousOn (F t₀) (Set.uIcc a b) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun ξ hξ ↦
        ⟨Metric.mem_closedBall_self zero_le_one, hξ⟩
    exact hcont_t0.intervalIntegrable
  have h'meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Ι a b)) := by
    have hcont_t0 : ContinuousOn (F' t₀) (Set.uIcc a b) :=
      hF'.comp (continuous_const.prodMk continuous_id).continuousOn fun ξ hξ ↦
        ⟨Metric.mem_closedBall_self zero_le_one, hξ⟩
    exact (hcont_t0.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hbound : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ t ∈ Metric.closedBall t₀ 1, ‖F' t ξ‖ ≤ C := by
    refine Filter.Eventually.of_forall fun ξ hξ t ht ↦ ?_
    exact hC (t, ξ) ⟨ht, Set.uIoc_subset_uIcc hξ⟩
  have hdiff : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ t ∈ Metric.closedBall t₀ 1,
      HasDerivAt (fun s ↦ F s ξ) (F' t ξ) t := by
    refine Filter.Eventually.of_forall fun ξ hξ t ht ↦ ?_
    exact hderiv t ht ξ (Set.uIoc_subset_uIcc hξ)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t₀ zero_lt_one) hmeas hint h'meas hbound
    intervalIntegrable_const hdiff).2

/-! ### 4. Theorem A: Derivative of a Boundary Integral (`\label{theo:boundary_integral}`) -/

/-- **Theorem A (`\label{theo:boundary_integral}`):** For a periodic regular curve `γ` with unit
normal `n(ξ) = unitNormal φ (γ(ξ))` orthogonal to the tangent, under the normal perturbation
`γ_λ(ξ) = γ(ξ) + λ η(ξ) n(ξ)` where `η(ξ) = -δφ(γ(ξ)) / ‖∇φ(γ(ξ))‖`, the shape derivative of
the boundary integral `J(λ) = ∫_{Γ_λ} f ds_λ` at `λ = 0` equals
`-∫_Γ (δφ / ‖∇φ‖) (∂f/∂n + f κ) ds`. -/
theorem hasDerivAt_curveIntegral_normalPerturbation {b : ℝ} (γ : PeriodicCurve2D b)
    {φ δφ f : Vec2 → ℝ}
    (hφ_diff : ContDiff ℝ 2 φ)
    (hφ_grad : ∀ ξ, grad2 φ (γ.pos ξ) ≠ 0)
    (hφ_orth : ∀ ξ, inner ℝ (unitTangent γ ξ) (unitNormal φ (γ.pos ξ)) = 0)
    (hδφ_diff : ContDiff ℝ 1 δφ)
    (hf_diff : ContDiff ℝ 1 f) :
    let n : ℝ → Vec2 := fun ξ ↦ unitNormal φ (γ.pos ξ)
    let η : ℝ → ℝ := fun ξ ↦ -(δφ (γ.pos ξ) / ‖grad2 φ (γ.pos ξ)‖)
    let γ_pert : ℝ → ℝ → Vec2 := fun lam ξ ↦ γ.pos ξ + lam • (η ξ • n ξ)
    HasDerivAt
      (fun lam ↦ ∫ ξ in (0 : ℝ)..b, f (γ_pert lam ξ) * ‖deriv (γ_pert lam) ξ‖)
      (-∫ ξ in (0 : ℝ)..b,
        (δφ (γ.pos ξ) / ‖grad2 φ (γ.pos ξ)‖) *
          (normalDeriv φ f (γ.pos ξ) + f (γ.pos ξ) * meanCurvature γ n ξ) *
          ‖deriv γ.pos ξ‖)
      0 := by
  intro n η γ_pert
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hγ1 : ContDiff ℝ 1 γ.pos := γ.contDiff.of_le (by norm_num)
  have hderiv_γ_cont : Continuous (deriv γ.pos) := continuous_deriv_of_contDiff hγ1
  have hgradφ_γ_diff : ContDiff ℝ 1 (fun ξ ↦ grad2 φ (γ.pos ξ)) := by
    have hgrad_c1 : ContDiff ℝ 1 (grad2 φ) :=
      (toDual ℝ Vec2).symm.contDiff.comp (hφ_diff.fderiv_right (by norm_num))
    exact hgrad_c1.comp hγ1
  have hn_diff : ContDiff ℝ 1 n := by
    have hnorm_c1 : ContDiff ℝ 1 (fun ξ ↦ ‖grad2 φ (γ.pos ξ)‖) :=
      hgradφ_γ_diff.norm ℝ hφ_grad
    exact (hnorm_c1.inv fun ξ ↦ norm_ne_zero_iff.mpr (hφ_grad ξ)).smul hgradφ_γ_diff
  have hη_diff : ContDiff ℝ 1 η := by
    have hnorm_c1 : ContDiff ℝ 1 (fun ξ ↦ ‖grad2 φ (γ.pos ξ)‖) :=
      hgradφ_γ_diff.norm ℝ hφ_grad
    exact ((hδφ_diff.comp hγ1).div hnorm_c1 fun ξ ↦ norm_ne_zero_iff.mpr (hφ_grad ξ)).neg
  have hpert_field : ContDiff ℝ 1 (fun ξ ↦ η ξ • n ξ) := hη_diff.smul hn_diff
  have hderiv_γ_pert : ∀ lam ξ,
      deriv (γ_pert lam) ξ = deriv γ.pos ξ + lam • deriv (fun s ↦ η s • n s) ξ := by
    intro lam ξ
    have h1 : HasDerivAt γ.pos (deriv γ.pos ξ) ξ :=
      (hγ1.differentiable h1ne ξ).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ η s • n s) (deriv (fun s ↦ η s • n s) ξ) ξ :=
      (hpert_field.differentiable h1ne ξ).hasDerivAt
    exact (h1.add (h2.const_smul lam)).deriv
  have hderiv_pert_field : ∀ ξ,
      deriv (fun s ↦ η s • n s) ξ = deriv η ξ • n ξ + η ξ • deriv n ξ := by
    intro ξ
    have h1 : HasDerivAt η (deriv η ξ) ξ := (hη_diff.differentiable h1ne ξ).hasDerivAt
    have h2 : HasDerivAt n (deriv n ξ) ξ := (hn_diff.differentiable h1ne ξ).hasDerivAt
    have hsmul : HasDerivAt (fun s ↦ η s • n s) (deriv η ξ • n ξ + η ξ • deriv n ξ) ξ := by
      convert h1.smul h2 using 1
      abel
    exact hsmul.deriv
  have hcompact_Icc : IsCompact (Set.uIcc (0 : ℝ) b) := isCompact_uIcc
  obtain ⟨m_min, hm_pos, hm_le⟩ : ∃ m > 0, ∀ ξ ∈ Set.uIcc (0 : ℝ) b, m ≤ ‖deriv γ.pos ξ‖ := by
    by_cases hne : (Set.uIcc (0 : ℝ) b).Nonempty
    · obtain ⟨ξ₀, hξ₀, hmin⟩ := hcompact_Icc.exists_isMinOn hne hderiv_γ_cont.norm.continuousOn
      exact ⟨‖deriv γ.pos ξ₀‖, norm_pos_iff.mpr (γ.regular ξ₀), fun ξ hξ ↦ hmin hξ⟩
    · exact ⟨1, zero_lt_one, fun ξ hξ ↦ False.elim (hne ⟨ξ, hξ⟩)⟩
  have hpert_deriv_cont : Continuous (deriv (fun s ↦ η s • n s)) :=
    continuous_deriv_of_contDiff hpert_field
  obtain ⟨M_pert, hM_pert⟩ :=
    hcompact_Icc.exists_bound_of_continuousOn hpert_deriv_cont.continuousOn
  set δ : ℝ := min (1 : ℝ) (m_min / (2 * (|M_pert| + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hreg_near : ∀ lam ∈ Metric.closedBall (0 : ℝ) δ, ∀ ξ ∈ Set.uIcc (0 : ℝ) b,
      deriv (γ_pert lam) ξ ≠ 0 := by
    intro lam hlam ξ hξ hzero
    rw [hderiv_γ_pert] at hzero
    have heq : deriv γ.pos ξ = -(lam • deriv (fun s ↦ η s • n s) ξ) :=
      eq_neg_of_add_eq_zero_left hzero
    have hnorm_eq : ‖deriv γ.pos ξ‖ = |lam| * ‖deriv (fun s ↦ η s • n s) ξ‖ := by
      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs]
    have hlam_le : |lam| ≤ δ := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hlam
    have hbound1 : |lam| * ‖deriv (fun s ↦ η s • n s) ξ‖ ≤ δ * |M_pert| :=
      mul_le_mul hlam_le ((hM_pert ξ hξ).trans (le_abs_self _)) (norm_nonneg _) hδ_pos.le
    have hbound2 : δ * |M_pert| < m_min := by
      have hle1 : δ ≤ m_min / (2 * (|M_pert| + 1)) := min_le_right _ _
      have hpos1 : 0 < 2 * (|M_pert| + 1) := by positivity
      calc δ * |M_pert| ≤ (m_min / (2 * (|M_pert| + 1))) * |M_pert| :=
            mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
        _ < m_min := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hpos1]
            nlinarith [abs_nonneg M_pert]
    linarith [hm_le ξ hξ]
  let F : ℝ → ℝ → ℝ := fun s ξ ↦
    f (γ_pert (δ * s) ξ) * ‖deriv (γ_pert (δ * s)) ξ‖
  let F' : ℝ → ℝ → ℝ := fun s ξ ↦
    δ * (inner ℝ (grad2 f (γ_pert (δ * s) ξ)) (η ξ • n ξ) * ‖deriv (γ_pert (δ * s)) ξ‖ +
      f (γ_pert (δ * s) ξ) *
        inner ℝ (‖deriv (γ_pert (δ * s)) ξ‖⁻¹ • deriv (γ_pert (δ * s)) ξ)
          (deriv (fun r ↦ η r • n r) ξ))
  have hpos_cont : Continuous (fun p : ℝ × ℝ ↦ γ_pert (δ * p.1) p.2) :=
    (hγ1.continuous.comp continuous_snd).add
      ((continuous_const.mul continuous_fst).smul (hpert_field.continuous.comp continuous_snd))
  have hvel_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (γ_pert (δ * p.1)) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (γ_pert (δ * p.1)) p.2) =
        (fun p : ℝ × ℝ ↦ deriv γ.pos p.2 + (δ * p.1) • deriv (fun r ↦ η r • n r) p.2) := by
      funext p; exact hderiv_γ_pert (δ * p.1) p.2
    rw [heq]
    exact (hderiv_γ_cont.comp continuous_snd).add
      ((continuous_const.mul continuous_fst).smul (hpert_deriv_cont.comp continuous_snd))
  have hF_cont : ContinuousOn (Function.uncurry F)
      (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) b) :=
    ((hf_diff.continuous.comp hpos_cont).mul hvel_cont.norm).continuousOn
  have hF'_cont : ContinuousOn (Function.uncurry F')
      (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) b) := by
    have hgradf_cont : Continuous (grad2 f) := by
      change Continuous (fun x ↦ (toDual ℝ Vec2).symm (fderiv ℝ f x))
      exact (toDual ℝ Vec2).symm.continuous.comp (hf_diff.continuous_fderiv h1ne)
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ ?_)
    · exact (((hgradf_cont.comp hpos_cont).inner
        (hpert_field.continuous.comp continuous_snd)).mul hvel_cont.norm).continuousOn
    · refine (hf_diff.continuous.comp hpos_cont).continuousOn.mul ?_
      refine ContinuousOn.inner ?_ (hpert_deriv_cont.comp continuous_snd).continuousOn
      have hinv : ContinuousOn (fun p : ℝ × ℝ ↦ ‖deriv (γ_pert (δ * p.1)) p.2‖⁻¹)
          (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) b) := by
        refine ContinuousOn.inv₀ hvel_cont.norm.continuousOn fun p hp ↦ ?_
        rw [norm_ne_zero_iff]
        apply hreg_near (δ * p.1) _ p.2 hp.2
        have hp1 : |p.1| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hp.1
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
          abs_of_pos hδ_pos]
        nlinarith
      exact hinv.smul hvel_cont.continuousOn
  have hF_deriv : ∀ s ∈ Metric.closedBall (0 : ℝ) 1, ∀ ξ ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun r ↦ F r ξ) (F' s ξ) s := by
    intro s hs ξ hξ
    have hs_scaled : HasDerivAt (fun r : ℝ ↦ δ * r) δ s := by
      simpa using (hasDerivAt_id s).const_mul δ
    have hγ_s : HasDerivAt (fun r ↦ γ_pert (δ * r) ξ) (δ • (η ξ • n ξ)) s := by
      have hlin : HasDerivAt (fun lam ↦ γ.pos ξ + lam • (η ξ • n ξ)) (η ξ • n ξ) (δ * s) := by
        simpa using ((hasDerivAt_id (δ * s)).smul_const (η ξ • n ξ)).const_add (γ.pos ξ)
      have hc := hlin.scomp s hs_scaled
      convert hc using 1
      rfl
    have hf_s : HasDerivAt (fun r ↦ f (γ_pert (δ * r) ξ))
        (δ * (η ξ * inner ℝ (grad2 f (γ_pert (δ * s) ξ)) (n ξ))) s := by
      have hc := hasDerivAt_comp_vec2 (hf_diff.differentiable h1ne _) hγ_s
      convert hc using 1
      rw [inner_smul_right, inner_smul_right]
    have hdv_s : HasDerivAt (fun r ↦ deriv (γ_pert (δ * r)) ξ)
        (δ • deriv (fun q ↦ η q • n q) ξ) s := by
      have heq : (fun r ↦ deriv (γ_pert (δ * r)) ξ) =
          (fun r ↦ deriv γ.pos ξ + (δ * r) • deriv (fun q ↦ η q • n q) ξ) := by
        funext r; exact hderiv_γ_pert (δ * r) ξ
      rw [heq]
      have hlin : HasDerivAt (fun lam ↦ deriv γ.pos ξ + lam • deriv (fun q ↦ η q • n q) ξ)
          (deriv (fun q ↦ η q • n q) ξ) (δ * s) := by
        simpa using ((hasDerivAt_id (δ * s)).smul_const (deriv (fun q ↦ η q • n q) ξ)).const_add
          (deriv γ.pos ξ)
      have hc := hlin.scomp s hs_scaled
      convert hc using 1
      rfl
    have hne_s : deriv (γ_pert (δ * s)) ξ ≠ 0 := by
      apply hreg_near (δ * s) _ ξ hξ
      have hs1 : |s| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hs
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_pos hδ_pos]
      nlinarith
    have hnorm_s : HasDerivAt (fun r ↦ ‖deriv (γ_pert (δ * r)) ξ‖)
        (δ * inner ℝ (‖deriv (γ_pert (δ * s)) ξ‖⁻¹ • deriv (γ_pert (δ * s)) ξ)
          (deriv (fun q ↦ η q • n q) ξ)) s := by
      have hn := hasDerivAt_norm_of_ne_zero hdv_s hne_s
      convert hn using 1
      rw [inner_smul_right]
    have hprod := hf_s.mul hnorm_s
    convert hprod using 1
    dsimp [F']
    rw [inner_smul_right]
    ring
  have hmain := hasDerivAt_intervalIntegral_of_continuousOn hF_cont hF'_cont hF_deriv
  have hunscale : HasDerivAt (fun lam : ℝ ↦ δ⁻¹ * lam) δ⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul δ⁻¹
  have h0 : δ⁻¹ * (0 : ℝ) = 0 := mul_zero _
  have hmain0 : HasDerivAt (fun s ↦ ∫ ξ in (0 : ℝ)..b, F s ξ)
      (∫ ξ in (0 : ℝ)..b, F' (δ⁻¹ * 0) ξ) (δ⁻¹ * 0) := by
    rwa [h0]
  have hcomp_unscale : HasDerivAt (fun lam ↦ ∫ ξ in (0 : ℝ)..b, F (δ⁻¹ * lam) ξ)
      ((∫ ξ in (0 : ℝ)..b, F' 0 ξ) * δ⁻¹) 0 := by
    convert hmain0.scomp (0 : ℝ) hunscale using 1
    · rfl
    rw [h0, smul_eq_mul, mul_comm]
  have hfun_eq : (fun lam ↦ ∫ ξ in (0 : ℝ)..b, F (δ⁻¹ * lam) ξ) =
      (fun lam ↦ ∫ ξ in (0 : ℝ)..b, f (γ_pert lam ξ) * ‖deriv (γ_pert lam) ξ‖) := by
    funext lam
    congr 1 with ξ
    dsimp [F]
    rw [← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul]
  rw [hfun_eq] at hcomp_unscale
  convert hcomp_unscale using 1
  rw [mul_comm, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  congr 1 with ξ
  have hγ0 : γ_pert (δ * 0) ξ = γ.pos ξ := by simp [γ_pert]
  have hdv0 : deriv (γ_pert (δ * 0)) ξ = deriv γ.pos ξ := by
    rw [mul_zero, hderiv_γ_pert]; simp
  dsimp [F']
  rw [hγ0, hdv0, ← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
  have h_inner1 : inner ℝ (grad2 f (γ.pos ξ)) (η ξ • n ξ) =
      η ξ * normalDeriv φ f (γ.pos ξ) := by
    rw [inner_smul_right, normalDeriv]
  have h_inner2 : inner ℝ (‖deriv γ.pos ξ‖⁻¹ • deriv γ.pos ξ) (deriv (fun r ↦ η r • n r) ξ) =
      η ξ * meanCurvature γ n ξ * ‖deriv γ.pos ξ‖ := by
    change inner ℝ (unitTangent γ ξ) (deriv (fun r ↦ η r • n r) ξ) = _
    rw [hderiv_pert_field, inner_add_right, inner_smul_right, inner_smul_right,
      hφ_orth ξ, mul_zero, zero_add, meanCurvature]
    have hnorm_ne : ‖deriv γ.pos ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (γ.regular ξ)
    field_simp [hnorm_ne]
  rw [h_inner1, h_inner2]
  dsimp [η]
  ring

/-! ### 5. Theorem B and Corollary 1 / Corollary B: Surface Transport and Moving-Surface IBP -/

/-- A time-dependent family `γ : ℝ → ℝ → Vec2` of `b`-periodic regular curves over `[0, T]`. -/
structure MovingPeriodicCurve2D (b : ℝ) where
  /-- Time-dependent curve parametrization `γ(t, ξ)`. -/
  pos : ℝ → ℝ → Vec2
  /-- Horizontal periodicity in `ξ` at each time `t`. -/
  periodic : ∀ t ξ, pos t (ξ + b) = pos t ξ + mkVec2 b 0
  /-- Joint `C²` regularity in `(t, ξ)`. -/
  contDiff : ContDiff ℝ 2 (Function.uncurry pos)
  /-- Spatial regularity `∂_ξ γ(t, ξ) ≠ 0` for all `t, ξ`. -/
  regular : ∀ t ξ, deriv (pos t) ξ ≠ 0

/-- Curve snapshot at fixed time `t` as a `PeriodicCurve2D b`. -/
def MovingPeriodicCurve2D.atTime {b : ℝ} (γ : MovingPeriodicCurve2D b) (t : ℝ) :
    PeriodicCurve2D b where
  pos := γ.pos t
  periodic := γ.periodic t
  contDiff := γ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  regular := γ.regular t

@[simp]
lemma MovingPeriodicCurve2D.atTime_pos {b : ℝ} (γ : MovingPeriodicCurve2D b) (t : ℝ) :
    (γ.atTime t).pos = γ.pos t := rfl

/-- Curve velocity vector `w(t, ξ) = ∂_t γ(t, ξ)`. -/
noncomputable def MovingPeriodicCurve2D.velocity {b : ℝ} (γ : MovingPeriodicCurve2D b)
    (t ξ : ℝ) : Vec2 :=
  deriv (fun s ↦ γ.pos s ξ) t

/-- Tangential divergence `div_{S_t} w = ‖∂_ξ γ‖⁻¹ ⟨τ, ∂_ξ(t ↦ w(t, ξ))⟩` along `S_t`. -/
noncomputable def MovingPeriodicCurve2D.tangentialDivVelocity {b : ℝ}
    (γ : MovingPeriodicCurve2D b) (t ξ : ℝ) : ℝ :=
  ‖deriv (γ.pos t) ξ‖⁻¹ *
    inner ℝ (unitTangent (γ.atTime t) ξ) (deriv (fun η ↦ γ.velocity t η) ξ)

lemma MovingPeriodicCurve2D.tangentialDivVelocity_def {b : ℝ}
    (γ : MovingPeriodicCurve2D b) (t ξ : ℝ) :
    γ.tangentialDivVelocity t ξ =
      ‖deriv (γ.pos t) ξ‖⁻¹ *
        inner ℝ (unitTangent (γ.atTime t) ξ) (deriv (fun η ↦ γ.velocity t η) ξ) := rfl

/-- Material time derivative `ḟ(t, ξ) = ⟨w(t, ξ), ∇f̂(γ(t, ξ), t)⟩ + ∂_t f̂(γ(t, ξ), t)`
from `\label{theo:surface_transport}`. -/
noncomputable def materialTimeDeriv {b : ℝ} (γ : MovingPeriodicCurve2D b)
    (fhat : ℝ → Vec2 → ℝ) (t ξ : ℝ) : ℝ :=
  inner ℝ (γ.velocity t ξ) (grad2 (fhat t) (γ.pos t ξ)) +
    deriv (fun s ↦ fhat s (γ.pos t ξ)) t

private lemma movingCurve_deriv_pos_eq_fderiv {b : ℝ} (γ : MovingPeriodicCurve2D b) (t ξ : ℝ) :
    deriv (γ.pos t) ξ = fderiv ℝ (Function.uncurry γ.pos) (t, ξ) (0, 1) := by
  have h2ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hη : HasDerivAt (fun r : ℝ ↦ (t, r)) ((0 : ℝ), (1 : ℝ)) ξ :=
    (hasDerivAt_const ξ t).prodMk (hasDerivAt_id ξ)
  exact ((γ.contDiff.differentiable h2ne (t, ξ)).hasFDerivAt.comp_hasDerivAt ξ hη).deriv

private lemma movingCurve_velocity_eq_fderiv {b : ℝ} (γ : MovingPeriodicCurve2D b) (t ξ : ℝ) :
    γ.velocity t ξ = fderiv ℝ (Function.uncurry γ.pos) (t, ξ) (1, 0) := by
  have h2ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hs : HasDerivAt (fun r : ℝ ↦ (r, ξ)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t ξ)
  exact ((γ.contDiff.differentiable h2ne (t, ξ)).hasFDerivAt.comp_hasDerivAt t hs).deriv

private lemma movingCurve_hasDerivAt_deriv_pos_time {b : ℝ} (γ : MovingPeriodicCurve2D b)
    (t ξ : ℝ) :
    HasDerivAt (fun s ↦ deriv (γ.pos s) ξ) (deriv (fun η ↦ γ.velocity t η) ξ) t := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hfderiv_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p) :=
    γ.contDiff.fderiv_right (by norm_num)
  have hdt : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry γ.pos) (s, ξ) (0, 1))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (0, 1)) (t, ξ) (1, 0)) t := by
    have hclm : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (0, 1)) :=
      hfderiv_c1.clm_apply contDiff_const
    have hp : HasDerivAt (fun s : ℝ ↦ (s, ξ)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t ξ)
    exact (hclm.differentiable h1ne (t, ξ)).hasFDerivAt.comp_hasDerivAt t hp
  have hdξ : HasDerivAt (fun η ↦ fderiv ℝ (Function.uncurry γ.pos) (t, η) (1, 0))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (1, 0)) (t, ξ) (0, 1)) ξ := by
    have hclm : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (1, 0)) :=
      hfderiv_c1.clm_apply contDiff_const
    have hp : HasDerivAt (fun η : ℝ ↦ (t, η)) ((0 : ℝ), (1 : ℝ)) ξ :=
      (hasDerivAt_const ξ t).prodMk (hasDerivAt_id ξ)
    exact (hclm.differentiable h1ne (t, ξ)).hasFDerivAt.comp_hasDerivAt ξ hp
  have hsymm :
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (0, 1)) (t, ξ) (1, 0) =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (1, 0)) (t, ξ) (0, 1) := by
    have hsymm_bilinear :=
      (γ.contDiff.contDiffAt (x := (t, ξ))).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    simpa [fderiv_clm_apply, hfderiv_c1.differentiable h1ne (t, ξ)] using hsymm_bilinear
  have heq_t : (fun s ↦ deriv (γ.pos s) ξ) =
      (fun s ↦ fderiv ℝ (Function.uncurry γ.pos) (s, ξ) (0, 1)) := by
    funext s; exact movingCurve_deriv_pos_eq_fderiv γ s ξ
  have heq_ξ : (fun η ↦ γ.velocity t η) =
      (fun η ↦ fderiv ℝ (Function.uncurry γ.pos) (t, η) (1, 0)) := by
    funext η; exact movingCurve_velocity_eq_fderiv γ t η
  rw [heq_t, heq_ξ, hdξ.deriv, ← hsymm]
  exact hdt

private lemma movingCurve_continuous_deriv_pos {b : ℝ} (γ : MovingPeriodicCurve2D b) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (γ.pos p.1) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (γ.pos p.1) p.2) =
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (0, 1)) := by
    funext p; exact movingCurve_deriv_pos_eq_fderiv γ p.1 p.2
  rw [heq]
  exact (γ.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma movingCurve_continuous_velocity {b : ℝ} (γ : MovingPeriodicCurve2D b) :
    Continuous (fun p : ℝ × ℝ ↦ γ.velocity p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ γ.velocity p.1 p.2) =
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (1, 0)) := by
    funext p; exact movingCurve_velocity_eq_fderiv γ p.1 p.2
  rw [heq]
  exact (γ.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma movingCurve_continuous_deriv_velocity {b : ℝ} (γ : MovingPeriodicCurve2D b) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun η ↦ γ.velocity p.1 η) p.2) := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hfderiv_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p) :=
    γ.contDiff.fderiv_right (by norm_num)
  have hclm : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) p (1, 0)) :=
    hfderiv_c1.clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun η ↦ γ.velocity p.1 η) p.2) =
      (fun p : ℝ × ℝ ↦
        fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry γ.pos) q (1, 0)) p (0, 1)) := by
    funext p
    have heq_ξ : (fun η ↦ γ.velocity p.1 η) =
        (fun η ↦ fderiv ℝ (Function.uncurry γ.pos) (p.1, η) (1, 0)) := by
      funext η; exact movingCurve_velocity_eq_fderiv γ p.1 η
    rw [heq_ξ]
    have hp : HasDerivAt (fun η : ℝ ↦ (p.1, η)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hclm.differentiable h1ne p).hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
  rw [heq]
  exact (hclm.continuous_fderiv h1ne).clm_apply continuous_const

private lemma movingCurve_continuous_tangentialDivVelocity {b : ℝ} (γ : MovingPeriodicCurve2D b) :
    Continuous (fun p : ℝ × ℝ ↦ γ.tangentialDivVelocity p.1 p.2) := by
  have hdξ := movingCurve_continuous_deriv_pos γ
  have hdξv := movingCurve_continuous_deriv_velocity γ
  unfold MovingPeriodicCurve2D.tangentialDivVelocity unitTangent MovingPeriodicCurve2D.atTime
  refine Continuous.mul ?_ (Continuous.inner ?_ hdξv)
  · exact hdξ.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (γ.regular p.1 p.2)
  · exact (hdξ.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (γ.regular p.1 p.2)).smul hdξ

private lemma movingCurve_continuous_grad {b : ℝ} (γ : MovingPeriodicCurve2D b)
    {fhat : ℝ → Vec2 → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry fhat)) :
    Continuous (fun p : ℝ × ℝ ↦ grad2 (fhat p.1) (γ.pos p.1 p.2)) := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      (toDual ℝ Vec2).symm ((fderiv ℝ (Function.uncurry fhat) (p.1, γ.pos p.1 p.2)).comp
        (ContinuousLinearMap.inr ℝ ℝ Vec2))) := by
    refine (toDual ℝ Vec2).symm.continuous.comp ?_
    exact ((hf.continuous_fderiv h1ne).comp
      (continuous_fst.prodMk γ.contDiff.continuous)).clm_comp continuous_const
  convert h1 using 1
  funext p
  have hx : HasFDerivAt (fun x ↦ fhat p.1 x)
      ((fderiv ℝ (Function.uncurry fhat) (p.1, γ.pos p.1 p.2)).comp
        (ContinuousLinearMap.inr ℝ ℝ Vec2)) (γ.pos p.1 p.2) := by
    have hp : HasFDerivAt (fun x : Vec2 ↦ (p.1, x))
        (ContinuousLinearMap.inr ℝ ℝ Vec2) (γ.pos p.1 p.2) :=
      (hasFDerivAt_const (p.1 : ℝ) (γ.pos p.1 p.2)).prodMk (hasFDerivAt_id (γ.pos p.1 p.2))
    exact (hf.differentiable h1ne (p.1, γ.pos p.1 p.2)).hasFDerivAt.comp (γ.pos p.1 p.2) hp
  rw [grad2, gradient, hx.fderiv]

private lemma movingCurve_continuous_dt {b : ℝ} (γ : MovingPeriodicCurve2D b)
    {fhat : ℝ → Vec2 → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry fhat)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ fhat s (γ.pos p.1 p.2)) p.1) := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ fhat s (γ.pos p.1 p.2)) p.1) =
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry fhat) (p.1, γ.pos p.1 p.2) (1, 0)) := by
    funext p
    have hp : HasDerivAt (fun s : ℝ ↦ (s, γ.pos p.1 p.2)) ((1 : ℝ), (0 : Vec2)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (γ.pos p.1 p.2))
    exact ((hf.differentiable h1ne (p.1, γ.pos p.1 p.2)).hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
  rw [heq]
  exact ((hf.continuous_fderiv h1ne).comp (continuous_fst.prodMk γ.contDiff.continuous)).clm_apply
    continuous_const

/-- **Theorem B (`\label{theo:surface_transport}`): Surface transport theorem.** For a moving
periodic curve `S_t` with velocity `w(t, ξ) = ∂_t γ(t, ξ)` and a `C¹` ambient scalar field
`f̂(t, x)`,
`d/dt ∫_{S_t} f(x, t) dS_t = ∫_{S_t} (ḟ(x, t) + f(x, t) div_{S_t} w(x, t)) dS_t`. -/
theorem hasDerivAt_movingCurveIntegral {b : ℝ} (γ : MovingPeriodicCurve2D b)
    {fhat : ℝ → Vec2 → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry fhat)) (t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ ∫ ξ in (0 : ℝ)..b, fhat t (γ.pos t ξ) * ‖deriv (γ.pos t) ξ‖)
      (∫ ξ in (0 : ℝ)..b,
        (materialTimeDeriv γ fhat t₀ ξ +
          fhat t₀ (γ.pos t₀ ξ) * γ.tangentialDivVelocity t₀ ξ) * ‖deriv (γ.pos t₀) ξ‖)
      t₀ := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h2ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let F : ℝ → ℝ → ℝ := fun t ξ ↦ fhat t (γ.pos t ξ) * ‖deriv (γ.pos t) ξ‖
  let F' : ℝ → ℝ → ℝ := fun t ξ ↦
    (materialTimeDeriv γ fhat t ξ +
      fhat t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) * ‖deriv (γ.pos t) ξ‖
  have hdξ_cont := movingCurve_continuous_deriv_pos γ
  have hvel_cont := movingCurve_continuous_velocity γ
  have hdiv_cont := movingCurve_continuous_tangentialDivVelocity γ
  have hgradf_cont := movingCurve_continuous_grad γ hf
  have hdt_f_cont := movingCurve_continuous_dt γ hf
  have hF_cont : ContinuousOn (Function.uncurry F)
      (Metric.closedBall t₀ 1 ×ˢ Set.uIcc (0 : ℝ) b) :=
    ((hf.continuous.comp (continuous_fst.prodMk γ.contDiff.continuous)).mul
      hdξ_cont.norm).continuousOn
  have hF'_cont : ContinuousOn (Function.uncurry F')
      (Metric.closedBall t₀ 1 ×ˢ Set.uIcc (0 : ℝ) b) := by
    have hmat_cont : Continuous (fun p : ℝ × ℝ ↦ materialTimeDeriv γ fhat p.1 p.2) :=
      (hvel_cont.inner hgradf_cont).add hdt_f_cont
    exact ((hmat_cont.add
      ((hf.continuous.comp (continuous_fst.prodMk γ.contDiff.continuous)).mul hdiv_cont)).mul
        hdξ_cont.norm).continuousOn
  have hF_deriv : ∀ t ∈ Metric.closedBall t₀ 1, ∀ ξ ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun s ↦ F s ξ) (F' t ξ) t := by
    intro t _ ξ _
    have hγ_t : HasDerivAt (fun s ↦ γ.pos s ξ) (γ.velocity t ξ) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (s, ξ)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t ξ)
      have hcomp :=
        ((γ.contDiff.differentiable h2ne (t, ξ)).hasFDerivAt
          (f := Function.uncurry γ.pos)).comp_hasDerivAt t hp
      have hderiv_eq : γ.velocity t ξ = fderiv ℝ (Function.uncurry γ.pos) (t, ξ) (1, 0) :=
        hcomp.deriv
      rwa [hderiv_eq]
    have hf_t : HasDerivAt (fun s ↦ fhat s (γ.pos s ξ)) (materialTimeDeriv γ fhat t ξ) t := by
      have hc := hasDerivAt_comp_time_space (hf.differentiable h1ne (t, γ.pos t ξ)) hγ_t
      convert hc using 1
      dsimp [materialTimeDeriv]
      rw [real_inner_comm]
      ring
    have hnorm_t : HasDerivAt (fun s ↦ ‖deriv (γ.pos s) ξ‖)
        (γ.tangentialDivVelocity t ξ * ‖deriv (γ.pos t) ξ‖) t := by
      have hn := hasDerivAt_norm_of_ne_zero (movingCurve_hasDerivAt_deriv_pos_time γ t ξ)
        (γ.regular t ξ)
      convert hn using 1
      dsimp [MovingPeriodicCurve2D.tangentialDivVelocity, unitTangent, MovingPeriodicCurve2D.atTime]
      have hne : ‖deriv (γ.pos t) ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (γ.regular t ξ)
      field_simp [hne]
    have hprod := hf_t.mul hnorm_t
    convert hprod using 1
    dsimp [F']
    ring
  exact hasDerivAt_intervalIntegral_of_continuousOn hF_cont hF'_cont hF_deriv

/-- **Corollary 1 / Corollary B (`\label{coro:surface_transport}`): Integration by parts in time
on a moving
surface.** For `C¹` ambient scalar fields `ĝ, ĥ : ℝ → Vec2 → ℝ` along a moving periodic curve
`S_t` on `[0, T]`,
`∫_0^T ∫_{S_t} ĝ ∂_t ĥ dS_t dt = ∫_{S_T} g h dS_T - ∫_{S_0} g h dS_0`
`  - ∫_0^T ∫_{S_t} (∂_t ĝ ĥ + w · ∇(ĝ ĥ) + g h div_{S_t} w) dS_t dt`. -/
theorem integral_movingCurve_ibp {b T : ℝ} (γ : MovingPeriodicCurve2D b)
    {ghat hhat : ℝ → Vec2 → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry ghat))
    (hh : ContDiff ℝ 1 (Function.uncurry hhat)) :
    (∫ t in (0 : ℝ)..T, ∫ ξ in (0 : ℝ)..b,
      ghat t (γ.pos t ξ) * deriv (fun s ↦ hhat s (γ.pos t ξ)) t * ‖deriv (γ.pos t) ξ‖) =
      (∫ ξ in (0 : ℝ)..b, ghat T (γ.pos T ξ) * hhat T (γ.pos T ξ) * ‖deriv (γ.pos T) ξ‖) -
      (∫ ξ in (0 : ℝ)..b, ghat 0 (γ.pos 0 ξ) * hhat 0 (γ.pos 0 ξ) * ‖deriv (γ.pos 0) ξ‖) -
      (∫ t in (0 : ℝ)..T, ∫ ξ in (0 : ℝ)..b,
        (deriv (fun s ↦ ghat s (γ.pos t ξ)) t * hhat t (γ.pos t ξ) +
          inner ℝ (γ.velocity t ξ) (grad2 (fun x ↦ ghat t x * hhat t x) (γ.pos t ξ)) +
          ghat t (γ.pos t ξ) * hhat t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) *
          ‖deriv (γ.pos t) ξ‖) := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let fhat : ℝ → Vec2 → ℝ := fun t x ↦ ghat t x * hhat t x
  have hf : ContDiff ℝ 1 (Function.uncurry fhat) := hg.mul hh
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ ∫ ξ in (0 : ℝ)..b, fhat s (γ.pos s ξ) * ‖deriv (γ.pos s) ξ‖)
        (∫ ξ in (0 : ℝ)..b,
          (materialTimeDeriv γ fhat t ξ +
            fhat t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) * ‖deriv (γ.pos t) ξ‖) t :=
    fun t _ ↦ hasDerivAt_movingCurveIntegral γ hf t
  have hdξ_cont := movingCurve_continuous_deriv_pos γ
  have hvel_cont := movingCurve_continuous_velocity γ
  have hdiv_cont := movingCurve_continuous_tangentialDivVelocity γ
  have hdt_g_cont := movingCurve_continuous_dt γ hg
  have hdt_h_cont := movingCurve_continuous_dt γ hh
  have hgradf_cont := movingCurve_continuous_grad γ hf
  let I1 : ℝ → ℝ → ℝ := fun t ξ ↦
    ghat t (γ.pos t ξ) * deriv (fun s ↦ hhat s (γ.pos t ξ)) t * ‖deriv (γ.pos t) ξ‖
  let I2 : ℝ → ℝ → ℝ := fun t ξ ↦
    (deriv (fun s ↦ ghat s (γ.pos t ξ)) t * hhat t (γ.pos t ξ) +
      inner ℝ (γ.velocity t ξ) (grad2 (fun x ↦ ghat t x * hhat t x) (γ.pos t ξ)) +
      ghat t (γ.pos t ξ) * hhat t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) *
      ‖deriv (γ.pos t) ξ‖
  have h1_joint_cont : Continuous (Function.uncurry I1) :=
    ((hg.continuous.comp (continuous_fst.prodMk γ.contDiff.continuous)).mul hdt_h_cont).mul
      hdξ_cont.norm
  have h2_joint_cont : Continuous (Function.uncurry I2) := by
    refine Continuous.mul (Continuous.add (Continuous.add ?_ ?_) ?_) hdξ_cont.norm
    · exact hdt_g_cont.mul (hh.continuous.comp (continuous_fst.prodMk γ.contDiff.continuous))
    · exact hvel_cont.inner hgradf_cont
    · exact ((hg.continuous.comp (continuous_fst.prodMk γ.contDiff.continuous)).mul
        (hh.continuous.comp (continuous_fst.prodMk γ.contDiff.continuous))).mul hdiv_cont
  have hprod_t : ∀ t ξ,
      deriv (fun s ↦ fhat s (γ.pos t ξ)) t =
        deriv (fun s ↦ ghat s (γ.pos t ξ)) t * hhat t (γ.pos t ξ) +
          ghat t (γ.pos t ξ) * deriv (fun s ↦ hhat s (γ.pos t ξ)) t := by
    intro t ξ
    have hg_s : HasDerivAt (fun s ↦ ghat s (γ.pos t ξ))
        (deriv (fun s ↦ ghat s (γ.pos t ξ)) t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (s, γ.pos t ξ)) ((1 : ℝ), (0 : Vec2)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (γ.pos t ξ))
      have hcomp :=
        ((hg.differentiable h1ne (t, γ.pos t ξ)).hasFDerivAt
          (f := Function.uncurry ghat)).comp_hasDerivAt t hp
      have hderiv_eq : deriv (fun s ↦ ghat s (γ.pos t ξ)) t =
          fderiv ℝ (Function.uncurry ghat) (t, γ.pos t ξ) (1, 0) := hcomp.deriv
      rwa [hderiv_eq]
    have hh_s : HasDerivAt (fun s ↦ hhat s (γ.pos t ξ))
        (deriv (fun s ↦ hhat s (γ.pos t ξ)) t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (s, γ.pos t ξ)) ((1 : ℝ), (0 : Vec2)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (γ.pos t ξ))
      have hcomp :=
        ((hh.differentiable h1ne (t, γ.pos t ξ)).hasFDerivAt
          (f := Function.uncurry hhat)).comp_hasDerivAt t hp
      have hderiv_eq : deriv (fun s ↦ hhat s (γ.pos t ξ)) t =
          fderiv ℝ (Function.uncurry hhat) (t, γ.pos t ξ) (1, 0) := hcomp.deriv
      rwa [hderiv_eq]
    exact (hg_s.mul hh_s).deriv
  have hpointwise : ∀ t ξ,
      (materialTimeDeriv γ fhat t ξ + fhat t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) *
        ‖deriv (γ.pos t) ξ‖ = I1 t ξ + I2 t ξ := by
    intro t ξ
    dsimp [materialTimeDeriv, fhat, I1, I2]
    rw [hprod_t t ξ]
    ring
  have h_sum_cont : Continuous (fun t ↦ ∫ ξ in (0 : ℝ)..b,
      (materialTimeDeriv γ fhat t ξ + fhat t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) *
        ‖deriv (γ.pos t) ξ‖) := by
    have heq : (fun t ↦ ∫ ξ in (0 : ℝ)..b,
        (materialTimeDeriv γ fhat t ξ + fhat t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) *
          ‖deriv (γ.pos t) ξ‖) =
        (fun t ↦ ∫ ξ in (0 : ℝ)..b, (I1 t ξ + I2 t ξ)) := by
      funext t; congr 1 with ξ; exact hpointwise t ξ
    rw [heq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (h1_joint_cont.add h2_joint_cont) 0 b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (h_sum_cont.intervalIntegrable 0 T)
  have hint1 : IntervalIntegrable (fun t ↦ ∫ ξ in (0 : ℝ)..b, I1 t ξ) volume 0 T :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      h1_joint_cont 0 b).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun t ↦ ∫ ξ in (0 : ℝ)..b, I2 t ξ) volume 0 T :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      h2_joint_cont 0 b).intervalIntegrable 0 T
  have hsplit : (∫ t in (0 : ℝ)..T, ∫ ξ in (0 : ℝ)..b,
      (materialTimeDeriv γ fhat t ξ + fhat t (γ.pos t ξ) * γ.tangentialDivVelocity t ξ) *
        ‖deriv (γ.pos t) ξ‖) =
      (∫ t in (0 : ℝ)..T, ∫ ξ in (0 : ℝ)..b, I1 t ξ) +
      (∫ t in (0 : ℝ)..T, ∫ ξ in (0 : ℝ)..b, I2 t ξ) := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    congr 1 with t
    have hi1 : IntervalIntegrable (I1 t) volume 0 b :=
      (h1_joint_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 b
    have hi2 : IntervalIntegrable (I2 t) volume 0 b :=
      (h2_joint_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 b
    rw [← intervalIntegral.integral_add hi1 hi2]
    congr 1 with ξ
    exact hpointwise t ξ
  change (∫ t in (0 : ℝ)..T, ∫ ξ in (0 : ℝ)..b, I1 t ξ) =
    (∫ ξ in (0 : ℝ)..b, fhat T (γ.pos T ξ) * ‖deriv (γ.pos T) ξ‖) -
    (∫ ξ in (0 : ℝ)..b, fhat 0 (γ.pos 0 ξ) * ‖deriv (γ.pos 0) ξ‖) -
    (∫ t in (0 : ℝ)..T, ∫ ξ in (0 : ℝ)..b, I2 t ξ)
  linarith

/-! ### 6. Concrete Non-Vacuity Benchmarks: Flat and Perturbed Interfaces -/

/-- Explicit flat interface `γ_flat(ξ) = (ξ, h₀)` of horizontal period `b` (initial
Rayleigh–Bénard interface `h₀ = 0.05` on domain width `b = 4`). -/
noncomputable def flatInterfaceCurve (b h₀ : ℝ) : PeriodicCurve2D b where
  pos := fun ξ ↦ mkVec2 ξ h₀
  periodic := fun ξ ↦ by
    ext i
    fin_cases i <;> simp [mkVec2]
  contDiff := by
    have hlin : (fun ξ : ℝ ↦ mkVec2 ξ h₀) =
        fun ξ ↦ ξ • mkVec2 1 0 + mkVec2 0 h₀ := by
      funext ξ; ext i
      fin_cases i <;> simp [mkVec2]
    rw [hlin]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  regular := by
    intro ξ hzero
    have hderiv : deriv (fun r ↦ mkVec2 r h₀) ξ = mkVec2 1 0 := by
      have hlin : (fun r : ℝ ↦ mkVec2 r h₀) =
          fun r ↦ r • mkVec2 1 0 + mkVec2 0 h₀ := by
        funext r; ext i
        fin_cases i <;> simp [mkVec2]
      rw [hlin]
      simpa using (((hasDerivAt_id ξ).smul_const (mkVec2 1 0)).const_add (mkVec2 0 h₀)).deriv
    rw [hderiv] at hzero
    have h0 := congr_arg (fun v : Vec2 ↦ v 0) hzero
    simp at h0

lemma flatInterfaceCurve_arcLength (b h₀ : ℝ) :
    curveIntegral (flatInterfaceCurve b h₀) (fun _ ↦ 1) = b := by
  have hderiv : ∀ ξ, deriv (flatInterfaceCurve b h₀).pos ξ = mkVec2 1 0 := by
    intro ξ
    change deriv (fun r ↦ mkVec2 r h₀) ξ = mkVec2 1 0
    have hlin : (fun r : ℝ ↦ mkVec2 r h₀) =
        fun r ↦ r • mkVec2 1 0 + mkVec2 0 h₀ := by
      funext r; ext i
      fin_cases i <;> simp [mkVec2]
    rw [hlin]
    simpa using (((hasDerivAt_id ξ).smul_const (mkVec2 1 0)).const_add (mkVec2 0 h₀)).deriv
  have hnorm : ∀ ξ, ‖deriv (flatInterfaceCurve b h₀).pos ξ‖ = 1 := by
    intro ξ
    rw [hderiv]
    have hsq : ‖mkVec2 1 0‖ ^ 2 = 1 := by
      rw [norm_sq_vec2]; simp
    nlinarith [norm_nonneg (mkVec2 1 0)]
  dsimp [curveIntegral]
  simp_rw [hnorm, one_mul]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

end Papers.arxiv_2503_23831
