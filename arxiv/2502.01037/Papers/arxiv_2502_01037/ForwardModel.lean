module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Junyong Eom, Gen Nakamura, Goro
   Nishimura, "Direct inversion scheme of time-domain fluorescence diffuse optical tomography by
   asymptotic analysis of peak time", arXiv:2502.01037, https://arxiv.org/abs/2502.01037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import PaperLib.Geometry.Foliation.CodimOneEuclidean
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_01037.LevySubordinator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward FDOT Model, Diffusive Kernels, and Asymptotic Profile

This module formalizes the half-space diffusion forward model, Robin kernel bounds, and asymptotic
temporal profile for time-domain fluorescence diffuse optical tomography (FDOT) from Chen, Eom,
Nakamura, and Nishimura (`arXiv:2502.01037`, CC BY 4.0), in Lean with standard Lean axioms.

## Main declarations

- Geometry & PDEs: `Papers.«arxiv-2502.01037».upperHalfSpace`,
  `Papers.«arxiv-2502.01037».boundaryPlane`, `Papers.«arxiv-2502.01037».outwardNormal`,
  `Papers.«arxiv-2502.01037».diffusionOp`, `Papers.«arxiv-2502.01037».robinBoundaryOp`,
  `Papers.«arxiv-2502.01037».diffusionOp_robinMode_eq_zero`,
  `Papers.«arxiv-2502.01037».robinBoundaryOp_robinMode_eq_zero`.
- Convolution & distances: `Papers.«arxiv-2502.01037».fluorescenceDecay`,
  `Papers.«arxiv-2502.01037».fluorescenceConv`,
  `Papers.«arxiv-2502.01037».tendsto_fluorescenceConv_nhdsGT_zero`,
  `Papers.«arxiv-2502.01037».hasDerivAt_fluorescenceConv`,
  `Papers.«arxiv-2502.01037».deriv_fluorescenceConv_eq_zero_iff`,
  `Papers.«arxiv-2502.01037».fluorescenceConv_ibp_one`,
  `Papers.«arxiv-2502.01037».fluorescenceConv_ibp_two`,
  `Papers.«arxiv-2502.01037».absorptionRate`, `Papers.«arxiv-2502.01037».distParam`,
  `Papers.«arxiv-2502.01037».norm_sub_midpoint_sq_eq`.
- Robin kernel & responses: `Papers.«arxiv-2502.01037».robinKernelArg`,
  `Papers.«arxiv-2502.01037».robinKernelFactor`,
  `Papers.«arxiv-2502.01037».erfc_eq_two_div_sqrt_pi_mul_integral_Ioi`,
  `Papers.«arxiv-2502.01037».robinKernelFactor_gt`,
  `Papers.«arxiv-2502.01037».robinKernelFactor_lt`,
  `Papers.«arxiv-2502.01037».zeroLifetimeResponse`, `Papers.«arxiv-2502.01037».emissionResponse`,
  `Papers.«arxiv-2502.01037».IsPeakTime`, `Papers.«arxiv-2502.01037».asymptoticPrefactor`,
  `Papers.«arxiv-2502.01037».asymptoticAmplitude`, `Papers.«arxiv-2502.01037».asymptoticResponse`,
  `Papers.«arxiv-2502.01037».asymptoticLogDeriv`,
  `Papers.«arxiv-2502.01037».zeroLifetimeResponse_pos`.

## Source correspondence (`arXiv.tex`)

- Section 1 (`\eqref{ue_sys}`, `\eqref{um_sys}`, `\eqref{source term}`): `upperHalfSpace`,
  `boundaryPlane`, `outwardNormal`, `diffusionOp`, `robinBoundaryOp`,
  `diffusionOp_robinMode_eq_zero`, `robinBoundaryOp_robinMode_eq_zero`, `fluorescenceDecay`,
  `fluorescenceConv`, `tendsto_fluorescenceConv_nhdsGT_zero`.
- Section 1 & 2.1 (`\eqref{def_distance}`, `\eqref{radii}`, `\eqref{defk}`): `absorptionRate`,
  `distParam`, `mul_distParam_sq_sub_xc_two_sq`, `norm_sub_midpoint_sq_eq`.
- Section 2.1 (`\eqref{um-point2}`, `\eqref{defIt}`, `\eqref{cubicpoly}`, lines 299–309) &
  2.2 (lines 504–516): `robinKernelArg`, `robinKernelFactor`, `robinKernelFactor_gt`,
  `robinKernelFactor_lt`, `zeroLifetimeResponse`, `emissionResponse`, `IsPeakTime`,
  `asymptoticPrefactor`, `asymptoticAmplitude`, `asymptoticResponse`, `asymptoticLogDeriv`,
  `hasDerivAt_fluorescenceConv`, `deriv_fluorescenceConv_eq_zero_iff`,
  `fluorescenceConv_ibp_one`, `fluorescenceConv_ibp_two`, `hasDerivAt_asymptoticResponse`,
  `hasDerivAt_asymptoticLogDeriv`, `hasDerivAt_deriv_asymptoticResponse`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2502_01037

/-! ### Half-space geometry and coupled diffusion PDE operators -/

/-- The upper half-space domain in three-dimensional Euclidean space. -/
abbrev upperHalfSpace : Set (EuclideanSpace ℝ (Fin 3)) :=
  MeasureTheory.euclideanUpperHalfSpace 3

/-- The measurement boundary plane of the half-space domain. -/
abbrev boundaryPlane : Set (EuclideanSpace ℝ (Fin 3)) :=
  frontier (MeasureTheory.euclideanUpperHalfSpace 3)

/-- Membership characterization for `upperHalfSpace`. -/
theorem mem_upperHalfSpace_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ upperHalfSpace ↔ 0 < x 2 := by
  rw [MeasureTheory.mem_euclideanUpperHalfSpace,
    MeasureTheory.verticalCoord_apply_of_pos (by decide : 0 < 3)]
  rfl

/-- Membership characterization for `boundaryPlane`. -/
theorem mem_boundaryPlane_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ boundaryPlane ↔ x 2 = 0 := by
  dsimp [boundaryPlane]
  rw [MeasureTheory.frontier_euclideanUpperHalfSpace (by decide : 0 < 3), Set.mem_ofPred_eq,
    MeasureTheory.verticalCoord_apply_of_pos (by decide : 0 < 3)]
  rfl

/-- The unit exterior normal vector `(0, 0, -1)` on the boundary of `upperHalfSpace`. -/
def outwardNormal : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -1]

/-- Defining formula for `outwardNormal`. -/
theorem outwardNormal_def : outwardNormal = WithLp.toLp 2 ![0, 0, -1] := by rfl

/-- Coordinate evaluation of `outwardNormal`. -/
@[simp, grind =]
theorem outwardNormal_apply (i : Fin 3) : outwardNormal i = ![0, 0, -1] i := by rfl

/-- `outwardNormal` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_outwardNormal : ‖outwardNormal‖ = 1 := by
  have hsq : ‖outwardNormal‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three, outwardNormal_apply]
  nlinarith [norm_nonneg outwardNormal]

section DiffusionOperators

open scoped Laplacian

/-- Parabolic diffusion operator `(v⁻¹ ∂_t - D Δ + μ_a) u` evaluated at `(x, t)`. -/
def diffusionOp (v D μa : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  v⁻¹ * deriv (u x) t - D * Δ (fun y ↦ u y t) x + μa * u x t

/-- Defining formula for `diffusionOp`. -/
theorem diffusionOp_def (v D μa : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    diffusionOp v D μa u x t =
      v⁻¹ * deriv (u x) t - D * Δ (fun y ↦ u y t) x + μa * u x t := by rfl

/-- Robin boundary operator `∂_ν u + β u` evaluated at `(x, t)` using the unit exterior normal
`outwardNormal`. -/
def robinBoundaryOp (β : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  TauCeti.Manifold.normalDeriv (fun _ ↦ outwardNormal) (fun y ↦ u y t) x + β * u x t

/-- Defining formula for `robinBoundaryOp`. -/
theorem robinBoundaryOp_def (β : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    robinBoundaryOp β u x t =
      TauCeti.Manifold.normalDeriv (fun _ ↦ outwardNormal) (fun y ↦ u y t) x + β * u x t := by
  rfl

private lemma hasFDerivAt_robinMode_spatial (β η c : ℝ) (hη : η ≠ 0)
    (y : EuclideanSpace ℝ (Fin 3)) :
    let φ : ℝ → ℝ := fun z ↦ (Real.cos (η * z) + (β / η) * Real.sin (η * z)) * c
    let φ' : ℝ → ℝ := fun z ↦ (-η * Real.sin (η * z) + β * Real.cos (η * z)) * c
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ (x 2))
      (φ' (y 2) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) y := by
  intro φ φ'
  let p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hcos : HasDerivAt (fun z ↦ Real.cos (η * z)) (-η * Real.sin (η * (y 2))) (y 2) := by
    have h := (Real.hasDerivAt_cos (η * y 2)).comp (y 2) ((hasDerivAt_id' (y 2)).const_mul η)
    exact h.congr_deriv (by ring)
  have hsin : HasDerivAt (fun z ↦ (β / η) * Real.sin (η * z))
      (β * Real.cos (η * (y 2))) (y 2) := by
    have h : HasDerivAt (fun z ↦ Real.sin (η * z)) (η * Real.cos (η * (y 2))) (y 2) :=
      ((Real.hasDerivAt_sin (η * y 2)).comp (y 2)
        ((hasDerivAt_id' (y 2)).const_mul η)).congr_deriv (by ring)
    exact (h.const_mul (β / η)).congr_deriv (by field_simp)
  exact (((hcos.add hsin).mul_const c).comp_hasFDerivAt y p.hasFDerivAt).congr_fderiv
    (by ext w; dsimp [φ', p])

/-- A separated Robin–diffusion eigenmode satisfies `diffusionOp v D μa u x t = 0`. -/
theorem diffusionOp_robinMode_eq_zero {v : ℝ} (hv : v ≠ 0) (D μa β : ℝ) {η : ℝ} (hη : η ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    diffusionOp v D μa
      (fun y τ ↦ (Real.cos (η * y 2) + (β / η) * Real.sin (η * y 2)) *
        Real.exp (-(v * (μa + D * η ^ 2) * τ))) x t = 0 := by
  let c : ℝ := Real.exp (-(v * (μa + D * η ^ 2) * t))
  let φ : ℝ → ℝ := fun z ↦ (Real.cos (η * z) + (β / η) * Real.sin (η * z)) * c
  let φ' : ℝ → ℝ := fun z ↦ (-η * Real.sin (η * z) + β * Real.cos (η * z)) * c
  let p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hderiv_t : deriv (fun τ ↦ (Real.cos (η * x 2) + (β / η) * Real.sin (η * x 2)) *
      Real.exp (-(v * (μa + D * η ^ 2) * τ))) t = -(v * (μa + D * η ^ 2)) * φ (x 2) := by
    have h : HasDerivAt (fun τ ↦ (Real.cos (η * x 2) + (β / η) * Real.sin (η * x 2)) *
        Real.exp (-(v * (μa + D * η ^ 2) * τ))) (-(v * (μa + D * η ^ 2)) * φ (x 2)) t :=
      ((((hasDerivAt_id' t).const_mul (v * (μa + D * η ^ 2))).neg.exp).const_mul
        (Real.cos (η * x 2) + (β / η) * Real.sin (η * x 2))).congr_deriv (by dsimp [φ, c]; ring)
    exact h.deriv
  have hf1 : ∀ y : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun z ↦ φ (z 2)) y = φ' (y 2) • p :=
    fun y ↦ (hasFDerivAt_robinMode_spatial β η c hη y).fderiv
  have hd_φ' : HasDerivAt φ' (-η ^ 2 * φ (x 2)) (x 2) := by
    have hs := ((Real.hasDerivAt_sin (η * x 2)).comp (x 2)
      ((hasDerivAt_id' (x 2)).const_mul η)).const_mul (-η)
    have hc := ((Real.hasDerivAt_cos (η * x 2)).comp (x 2)
      ((hasDerivAt_id' (x 2)).const_mul η)).const_mul β
    refine ((hs.add hc).mul_const c).congr_deriv ?_
    dsimp [φ, c]; field_simp [hη]; ring
  have hf2 : HasFDerivAt (fderiv ℝ (fun z ↦ φ (z 2)))
      (((-η ^ 2 * φ (x 2)) • p).smulRight p) x := by
    rw [show fderiv ℝ (fun z ↦ φ (z 2)) = fun y ↦ φ' (y 2) • p from funext hf1]
    exact (hd_φ'.comp_hasFDerivAt x p.hasFDerivAt).smul_const p
  have hlap : Δ (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ (z 2)) x = -η ^ 2 * φ (x 2) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := fun z : EuclideanSpace ℝ (Fin 3) ↦ φ (z 2))
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp only [Fin.sum_univ_three, iteratedFDeriv_two_apply, hf2.fderiv,
      EuclideanSpace.basisFun_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    change (-(η ^ 2) * φ (x 2)) * (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) 2) *
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) 2) +
      (-(η ^ 2) * φ (x 2)) * (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) 2) *
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) 2) +
      (-(η ^ 2) * φ (x 2)) * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 2) *
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 2) = -η ^ 2 * φ (x 2)
    simp
  rw [diffusionOp_def]
  change v⁻¹ * deriv (fun τ ↦ (Real.cos (η * x 2) + (β / η) * Real.sin (η * x 2)) *
      Real.exp (-(v * (μa + D * η ^ 2) * τ))) t -
    D * Δ (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ (z 2)) x + μa * φ (x 2) = 0
  rw [hderiv_t, hlap]; field_simp [hv]; ring

/-- A separated Robin–diffusion eigenmode satisfies `robinBoundaryOp β u x t = 0` on
`boundaryPlane`. -/
theorem robinBoundaryOp_robinMode_eq_zero (v D μa β : ℝ) {η : ℝ} (hη : η ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ boundaryPlane) (t : ℝ) :
    robinBoundaryOp β
      (fun y τ ↦ (Real.cos (η * y 2) + (β / η) * Real.sin (η * y 2)) *
        Real.exp (-(v * (μa + D * η ^ 2) * τ))) x t = 0 := by
  let c : ℝ := Real.exp (-(v * (μa + D * η ^ 2) * t))
  rw [robinBoundaryOp_def, TauCeti.Manifold.normalDeriv_def,
    (hasFDerivAt_robinMode_spatial β η c hη x).fderiv]
  rw [mem_boundaryPlane_iff] at hx
  simp [hx, outwardNormal_apply, c]

end DiffusionOperators

/-! ### Fluorescence decay kernel and exponential time convolution -/

/-- Exponential fluorescence decay kernel `ℓ⁻¹ exp (-t / ℓ)`. -/
def fluorescenceDecay (ℓ t : ℝ) : ℝ := ℓ⁻¹ * Real.exp (-t / ℓ)

/-- Defining formula for `fluorescenceDecay`. -/
theorem fluorescenceDecay_def (ℓ t : ℝ) : fluorescenceDecay ℓ t = ℓ⁻¹ * Real.exp (-t / ℓ) := by
  rfl

/-- `fluorescenceDecay ℓ t` is strictly positive whenever `ℓ > 0`. -/
theorem fluorescenceDecay_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) : 0 < fluorescenceDecay ℓ t := by
  rw [fluorescenceDecay_def]; positivity

/-- `fluorescenceDecay ℓ t` is nonnegative whenever `ℓ ≥ 0`. -/
theorem fluorescenceDecay_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (t : ℝ) : 0 ≤ fluorescenceDecay ℓ t := by
  rw [fluorescenceDecay_def]; positivity

/-- Fluorescence lifetime convolution `(f_ℓ * u)(t)` with zero-lifetime extension `u(t)`. -/
def fluorescenceConv (ℓ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  if ℓ = 0 then u t else ∫ s in (0 : ℝ)..t, fluorescenceDecay ℓ (t - s) * u s

/-- Defining formula for `fluorescenceConv`. -/
theorem fluorescenceConv_def (ℓ : ℝ) (u : ℝ → ℝ) (t : ℝ) : fluorescenceConv ℓ u t =
    if ℓ = 0 then u t else ∫ s in (0 : ℝ)..t, ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * u s := by rfl

/-- At zero lifetime `ℓ = 0`, `fluorescenceConv 0 u t` reduces to `u t`. -/
@[simp, grind =]
theorem fluorescenceConv_zero (u : ℝ → ℝ) (t : ℝ) : fluorescenceConv 0 u t = u t := by
  simp [fluorescenceConv_def]

/-- For nonzero lifetime `ℓ ≠ 0`, `fluorescenceConv ℓ u 0` vanishes. -/
@[simp, grind =]
theorem fluorescenceConv_at_zero {ℓ : ℝ} (hℓ : ℓ ≠ 0) (u : ℝ → ℝ) :
    fluorescenceConv ℓ u 0 = 0 := by simp [fluorescenceConv_def, hℓ]

/-- For `ℓ ≠ 0` and `0 ≤ t`, `fluorescenceConv ℓ u t` equals the open-interval integral over
`Set.Ioo 0 t`. -/
theorem fluorescenceConv_eq_setIntegral_Ioo {ℓ : ℝ} (hℓ : ℓ ≠ 0) (u : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fluorescenceConv ℓ u t = ∫ s in Set.Ioo 0 t, ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * u s := by
  rw [fluorescenceConv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ),
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

/-- Factored representation of `fluorescenceConv ℓ u t` separating `ℓ⁻¹ exp (-t / ℓ)`. -/
theorem fluorescenceConv_eq_exp_mul_integral {ℓ : ℝ} (hℓ : ℓ ≠ 0) (u : ℝ → ℝ) (t : ℝ) :
    fluorescenceConv ℓ u t =
      ℓ⁻¹ * Real.exp (-t / ℓ) * ∫ s in (0 : ℝ)..t, Real.exp (s / ℓ) * u s := by
  rw [fluorescenceConv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show -(t - s) / ℓ = -t / ℓ + s / ℓ by ring, Real.exp_add]; ring

private lemma hasDerivAt_exp_sub_div (ℓ t s : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-(t - x) / ℓ)) (ℓ⁻¹ * Real.exp (-(t - s) / ℓ)) s := by
  rw [show (fun x : ℝ ↦ Real.exp (-(t - x) / ℓ)) = fun x ↦ Real.exp ((x - t) * ℓ⁻¹) from
    funext fun x ↦ by congr 1; ring]
  exact (((hasDerivAt_id' s).sub_const t).mul_const ℓ⁻¹).exp.congr_deriv
    (by rw [show (s - t) * ℓ⁻¹ = -(t - s) / ℓ by ring]; ring)

private lemma integral_exp_decay_kernel (ℓ a b : ℝ) :
    ∫ s in a..b, ℓ⁻¹ * Real.exp (-(b - s) / ℓ) = Real.exp (0 : ℝ) - Real.exp (-(b - a) / ℓ) := by
  simpa [sub_self] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_exp_sub_div ℓ b s) (Continuous.intervalIntegrable (by fun_prop) a b)

private lemma abs_integral_exp_decay_mul_le {ℓ t a b M : ℝ} (hℓ : 0 < ℓ) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_int : IntervalIntegrable (fun s ↦ ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * g s)
      volume a b) (hg_bd : ∀ s ∈ Set.Icc a b, |g s| ≤ M) :
    |∫ s in a..b, ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * g s| ≤
      M * (Real.exp (-(t - b) / ℓ) - Real.exp (-(t - a) / ℓ)) := by
  have hle : ∫ s in a..b, |ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * g s| ≤
      ∫ s in a..b, M * (ℓ⁻¹ * Real.exp (-(t - s) / ℓ)) := by
    refine intervalIntegral.integral_mono_on hab hg_int.abs
      (Continuous.intervalIntegrable (by fun_prop) a b) fun s hs ↦ ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < ℓ⁻¹ * Real.exp (-(t - s) / ℓ)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hg_bd s hs) (by positivity)
  have hker := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_exp_sub_div ℓ t s) (Continuous.intervalIntegrable (by fun_prop) a b)
  calc |∫ s in a..b, ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * g s|
      ≤ ∫ s in a..b, |ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * g s| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, M * (ℓ⁻¹ * Real.exp (-(t - s) / ℓ)) := hle
    _ = M * (Real.exp (-(t - b) / ℓ) - Real.exp (-(t - a) / ℓ)) := by
        rw [intervalIntegral.integral_const_mul, hker]

/-- Zero-lifetime limit: if `t > 0` and `u` is continuous on `[0, t]`, then
`fluorescenceConv ℓ u t → u t` as `ℓ → 0⁺`. -/
theorem tendsto_fluorescenceConv_nhdsGT_zero {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hu : ContinuousOn u (Set.Icc 0 t)) :
    Tendsto (fun ℓ ↦ fluorescenceConv ℓ u t) (𝓝[>] 0) (𝓝 (u t)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ((hu.sub continuousOn_const).norm)
  have hM_nn : 0 ≤ M :=
    le_trans (norm_nonneg (u t - u t)) (hM (Set.mem_image_of_mem _ ⟨ht.le, le_rfl⟩))
  obtain ⟨δ₀, _, hδ₀⟩ := Metric.continuousWithinAt_iff.mp (hu t ⟨ht.le, le_rfl⟩) (ε / 3)
    (by positivity)
  let δ : ℝ := min (δ₀ / 2) (t / 2); let c : ℝ := t - δ
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hc_pos : 0 < c := by dsimp [c, δ]; linarith [min_le_right (δ₀ / 2) (t / 2)]
  have hc_lt : c < t := by dsimp [c]; linarith
  have hmul_tend : ∀ {C r : ℝ}, 0 ≤ C → 0 < r →
      ∀ᶠ ℓ : ℝ in 𝓝[>] 0, C * Real.exp (-r / ℓ) < ε / 3 := fun {C r} hC hr ↦ by
    rcases eq_or_lt_of_le hC with rfl | _
    · exact Eventually.of_forall fun _ ↦ by rw [zero_mul]; positivity
    · have htend : Tendsto (fun ℓ : ℝ ↦ Real.exp (-r / ℓ)) (𝓝[>] 0) (𝓝 0) := by
        rw [show (fun ℓ : ℝ ↦ Real.exp (-r / ℓ)) = fun ℓ ↦ Real.exp (-(r * ℓ⁻¹)) from
          funext fun ℓ ↦ by congr 1; ring]
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop hr tendsto_inv_nhdsGT_zero))
      exact (htend.const_mul C).eventually
        (by simpa using gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  filter_upwards [eventually_mem_nhdsWithin, hmul_tend hM_nn hδ_pos,
    hmul_tend (abs_nonneg (u t)) ht] with ℓ (hℓ : 0 < ℓ) hbd1 hbd2
  rw [Real.dist_eq, fluorescenceConv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ.ne')]
  have hker_cont : Continuous fun s : ℝ ↦ ℓ⁻¹ * Real.exp (-(t - s) / ℓ) := by fun_prop
  have hdiff_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable
      (fun s ↦ ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * (u s - u t)) volume a b := fun a b ha hab hb ↦
    (hker_cont.continuousOn.mul ((hu.mono (Set.uIcc_subset_Icc ⟨ha, hab.trans hb⟩
      ⟨ha.trans hab, hb⟩)).sub continuousOn_const)).intervalIntegrable
  have hsplit_ut : (∫ s in (0 : ℝ)..t, ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * u s) - u t =
      (∫ s in (0 : ℝ)..t, ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * (u s - u t)) -
        Real.exp (-t / ℓ) * u t := by
    have hu_int : IntervalIntegrable (fun s ↦ ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * u s) volume 0 t :=
      (hker_cont.continuousOn.mul hu).intervalIntegrable_of_Icc (μ := volume) ht.le
    have hsub := intervalIntegral.integral_sub hu_int
      ((hker_cont.intervalIntegrable 0 t).mul_const (u t))
    rw [show (fun s ↦ ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * u s - ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * u t) =
        fun s ↦ ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * (u s - u t) from funext fun _ ↦ by ring,
      intervalIntegral.integral_mul_const, integral_exp_decay_kernel ℓ 0 t,
      Real.exp_zero, sub_zero] at hsub; linarith
  have hi1 := hdiff_int 0 c le_rfl hc_pos.le hc_lt.le
  have hi2 := hdiff_int c t hc_pos.le hc_lt.le le_rfl
  rw [hsplit_ut, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hp1 : |∫ s in (0 : ℝ)..c, ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * (u s - u t)| ≤
      M * Real.exp (-δ / ℓ) := by
    refine (abs_integral_exp_decay_mul_le hℓ hc_pos.le hi1 fun s hs ↦ ?_).trans
      (mul_le_mul_of_nonneg_left ?_ hM_nn)
    · simpa [Real.norm_eq_abs] using hM (Set.mem_image_of_mem _ ⟨hs.1, hs.2.trans hc_lt.le⟩)
    · rw [show t - c = δ by dsimp [c]; ring]; linarith [Real.exp_pos (-(t - 0) / ℓ)]
  have hp2 : |∫ s in c..t, ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * (u s - u t)| ≤ ε / 3 := by
    refine (abs_integral_exp_decay_mul_le hℓ hc_lt.le hi2 fun s hs ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_one _))
    · have hs_dist : dist s t < δ₀ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        linarith [hs.1, min_le_left (δ₀ / 2) (t / 2)]
      simpa [Real.dist_eq] using (hδ₀ ⟨hc_pos.le.trans hs.1, hs.2⟩ hs_dist).le
    · rw [sub_self, neg_zero, zero_div, Real.exp_zero]; linarith [Real.exp_pos (-(t - c) / ℓ)]
  have hp3 : |Real.exp (-t / ℓ) * u t| = |u t| * Real.exp (-t / ℓ) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt (by linarith)

private lemma hasDerivAt_fluorescenceConv_of_integral {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ} {t : ℝ}
    (hI : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (s / ℓ) * u s)
      (Real.exp (t / ℓ) * u t) t) :
    HasDerivAt (fluorescenceConv ℓ u) (ℓ⁻¹ * u t - ℓ⁻¹ * fluorescenceConv ℓ u t) t := by
  rw [show fluorescenceConv ℓ u = fun τ ↦ ℓ⁻¹ * Real.exp (-τ / ℓ) *
    ∫ s in (0 : ℝ)..τ, Real.exp (s / ℓ) * u s from funext fun τ ↦
      fluorescenceConv_eq_exp_mul_integral hℓ.ne' u τ]
  have hpref : HasDerivAt (fun τ : ℝ ↦ ℓ⁻¹ * Real.exp (-τ / ℓ))
      (-ℓ⁻¹ * (ℓ⁻¹ * Real.exp (-t / ℓ))) t := by
    rw [show (fun τ : ℝ ↦ ℓ⁻¹ * Real.exp (-τ / ℓ)) = fun τ ↦ ℓ⁻¹ * Real.exp (-(τ * ℓ⁻¹)) from
      funext fun τ ↦ by congr 2; ring]
    exact ((((hasDerivAt_id' t).mul_const ℓ⁻¹).neg.exp).const_mul ℓ⁻¹).congr_deriv
      (by simp only [Pi.neg_apply]; rw [show -(t * ℓ⁻¹) = -t / ℓ by ring]; ring)
  refine (hpref.mul hI).congr_deriv ?_
  have hexp : Real.exp (-t / ℓ) * Real.exp (t / ℓ) = 1 := by
    rw [← Real.exp_add, show -t / ℓ + t / ℓ = 0 by ring, Real.exp_zero]
  dsimp only; linear_combination (ℓ⁻¹ * u t) * hexp

/-- Exact time derivative of `fluorescenceConv ℓ u` at `t > 0` when `u` is integrable on `[0, t]`
and continuous on `(0, ∞)`. -/
theorem hasDerivAt_fluorescenceConv {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hu_int : IntervalIntegrable u volume 0 t) (hu_cont : ContinuousOn u (Set.Ioi 0)) :
    HasDerivAt (fluorescenceConv ℓ u) (ℓ⁻¹ * u t - ℓ⁻¹ * fluorescenceConv ℓ u t) t :=
  have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (s / ℓ) := by fun_prop
  hasDerivAt_fluorescenceConv_of_integral hℓ <| intervalIntegral.integral_hasDerivAt_right
    (hu_int.continuousOn_mul hexp_cont.continuousOn)
    ⟨Set.Ioi 0, Ioi_mem_nhds ht, (hexp_cont.continuousOn.mul hu_cont).aestronglyMeasurable
      measurableSet_Ioi⟩ (hexp_cont.continuousAt.mul (hu_cont.continuousAt (Ioi_mem_nhds ht)))

/-- Derivative of `fluorescenceConv ℓ u` at `t > 0` for `u` continuous on `[0, ∞)`. -/
theorem hasDerivAt_fluorescenceConv_of_continuousOn {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ}
    {t : ℝ} (ht : 0 < t) (hu : ContinuousOn u (Set.Ici 0)) :
    HasDerivAt (fluorescenceConv ℓ u) (ℓ⁻¹ * u t - ℓ⁻¹ * fluorescenceConv ℓ u t) t :=
  hasDerivAt_fluorescenceConv hℓ ht
    ((hu.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
    (hu.mono Set.Ioi_subset_Ici_self)

/-- Derivative of `fluorescenceConv ℓ u` at any `t : ℝ` for globally continuous `u`. -/
theorem hasDerivAt_fluorescenceConv_of_continuous {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ}
    (hu : Continuous u) (t : ℝ) :
    HasDerivAt (fluorescenceConv ℓ u) (ℓ⁻¹ * u t - ℓ⁻¹ * fluorescenceConv ℓ u t) t :=
  hasDerivAt_fluorescenceConv_of_integral hℓ
    ((((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s / ℓ)).mul hu).integral_hasStrictDerivAt
      0 t).hasDerivAt)

/-- Critical-point equivalence for `fluorescenceConv ℓ u`: for `ℓ > 0` and `t > 0`,
`deriv (fluorescenceConv ℓ u) t = 0` holds if and only if `u t = fluorescenceConv ℓ u t`. -/
theorem deriv_fluorescenceConv_eq_zero_iff {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hu_int : IntervalIntegrable u volume 0 t) (hu_cont : ContinuousOn u (Set.Ioi 0)) :
    deriv (fluorescenceConv ℓ u) t = 0 ↔ u t = fluorescenceConv ℓ u t := by
  rw [(hasDerivAt_fluorescenceConv hℓ ht hu_int hu_cont).deriv,
    show ℓ⁻¹ * u t - ℓ⁻¹ * fluorescenceConv ℓ u t = ℓ⁻¹ * (u t - fluorescenceConv ℓ u t) by ring,
    mul_eq_zero, inv_eq_zero, or_iff_right hℓ.ne', sub_eq_zero]

/-- First integration-by-parts expansion for `fluorescenceConv` when `u 0 = 0`. -/
theorem fluorescenceConv_ibp_one {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu_cont : ContinuousOn u (Set.Icc 0 t))
    (hu_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u (deriv u s) s)
    (hdu_int : IntervalIntegrable (deriv u) volume 0 t) (hu0 : u 0 = 0) :
    fluorescenceConv ℓ u t = u t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / ℓ) * deriv u s := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hℓ.ne', hu0]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by rwa [Set.uIcc_of_le ht_pos.le])
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(t - s) / ℓ)).continuousOn
    (by rw [min_eq_left ht_pos.le, max_eq_right ht_pos.le]; exact hu_deriv)
    (fun s _ ↦ hasDerivAt_exp_sub_div ℓ t s) hdu_int
    ((by fun_prop : Continuous fun s : ℝ ↦ ℓ⁻¹ * Real.exp (-(t - s) / ℓ)).intervalIntegrable 0 t)
  rw [fluorescenceConv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ.ne'),
    show (∫ s in (0 : ℝ)..t, ℓ⁻¹ * Real.exp (-(t - s) / ℓ) * u s) = ∫ s in (0 : ℝ)..t,
      u s * (ℓ⁻¹ * Real.exp (-(t - s) / ℓ)) from intervalIntegral.integral_congr fun s _ ↦ by ring,
    hibp, show (∫ s in (0 : ℝ)..t, deriv u s * Real.exp (-(t - s) / ℓ)) = ∫ s in (0 : ℝ)..t,
      Real.exp (-(t - s) / ℓ) * deriv u s from intervalIntegral.integral_congr fun s _ ↦ by ring,
    hu0]; simp

/-- First integration-by-parts expansion for globally `C¹` functions with `u 0 = 0`. -/
theorem fluorescenceConv_ibp_one_of_contDiff {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : ContDiff ℝ 1 u) (hu0 : u 0 = 0) :
    fluorescenceConv ℓ u t = u t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / ℓ) * deriv u s :=
  fluorescenceConv_ibp_one hℓ ht hu.continuous.continuousOn
    (fun s _ ↦ (hu.differentiable (by simp) s).hasDerivAt)
    ((hu.continuous_deriv (by simp)).intervalIntegrable 0 t) hu0

/-- Second integration-by-parts expansion for `fluorescenceConv` when `u 0 = 0` and
`deriv u 0 = 0`. -/
theorem fluorescenceConv_ibp_two {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu_cont : ContinuousOn u (Set.Icc 0 t)) (hdu_cont : ContinuousOn (deriv u) (Set.Icc 0 t))
    (hu_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u (deriv u s) s)
    (hdu_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (deriv u) (deriv (deriv u) s) s)
    (hddu_int : IntervalIntegrable (deriv (deriv u)) volume 0 t)
    (hu0 : u 0 = 0) (hdu0 : deriv u 0 = 0) : fluorescenceConv ℓ u t =
      u t - ℓ * deriv u t + ℓ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / ℓ) * deriv (deriv u) s := by
  have hibp1 := fluorescenceConv_ibp_one hℓ ht hu_cont hu_deriv
    (hdu_cont.intervalIntegrable_of_Icc ht) hu0
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hℓ.ne', hu0, hdu0]
  have hexp_d : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt (fun τ : ℝ ↦ ℓ * Real.exp (-(t - τ) / ℓ)) (Real.exp (-(t - s) / ℓ)) s :=
    fun s _ ↦ ((hasDerivAt_exp_sub_div ℓ t s).const_mul ℓ).congr_deriv (by field_simp [hℓ.ne'])
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by rwa [Set.uIcc_of_le ht_pos.le])
    (by fun_prop : Continuous fun s : ℝ ↦ ℓ * Real.exp (-(t - s) / ℓ)).continuousOn
    (by rw [min_eq_left ht_pos.le, max_eq_right ht_pos.le]; exact hdu_deriv)
    (by rw [min_eq_left ht_pos.le, max_eq_right ht_pos.le]; exact hexp_d)
    hddu_int ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(t - s) / ℓ)).intervalIntegrable 0 t)
  rw [hibp1, show (∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / ℓ) * deriv u s) =
      ∫ s in (0 : ℝ)..t, deriv u s * Real.exp (-(t - s) / ℓ) from
        intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _,
    hibp2, show (∫ s in (0 : ℝ)..t, deriv (deriv u) s * (ℓ * Real.exp (-(t - s) / ℓ))) =
      ℓ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / ℓ) * deriv (deriv u) s by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring, hdu0]
  simp [sub_self, Real.exp_zero]; ring

/-- Second integration-by-parts expansion for globally `C²` functions with `u 0 = 0` and
`deriv u 0 = 0`. -/
theorem fluorescenceConv_ibp_two_of_contDiff {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) (hdu0 : deriv u 0 = 0) :
    fluorescenceConv ℓ u t =
      u t - ℓ * deriv u t + ℓ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / ℓ) * deriv (deriv u) s := by
  obtain ⟨_, _, hdu⟩ := (contDiff_succ_iff_deriv (n := 1)).mp hu
  have h1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  exact fluorescenceConv_ibp_two hℓ ht h1.continuous.continuousOn hdu.continuous.continuousOn
    (fun s _ ↦ (h1.differentiable (by simp) s).hasDerivAt)
    (fun s _ ↦ (hdu.differentiable (by simp) s).hasDerivAt)
    ((hdu.continuous_deriv (by simp)).intervalIntegrable 0 t) hu0 hdu0

/-! ### Distance parameter and sphere parallelogram geometry -/

/-- Effective absorption rate `k := v * μ_a`. -/
def absorptionRate (v μa : ℝ) : ℝ := v * μa

/-- Defining formula for `absorptionRate`. -/
theorem absorptionRate_def (v μa : ℝ) : absorptionRate v μa = v * μa := by rfl

/-- Positivity of `absorptionRate` when `v > 0` and `μa > 0`. -/
theorem absorptionRate_pos {v μa : ℝ} (hv : 0 < v) (hμa : 0 < μa) : 0 < absorptionRate v μa :=
  mul_pos hv hμa

/-- Distance parameter `λ := √((‖x_d - x_c‖² + ‖x_s - x_c‖²) / (2 v D))`. -/
def distParam (v D : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((‖xd - xc‖ ^ 2 + ‖xs - xc‖ ^ 2) / (2 * v * D))

/-- Defining formula for `distParam`. -/
theorem distParam_def (v D : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) :
    distParam v D xd xs xc = Real.sqrt ((‖xd - xc‖ ^ 2 + ‖xs - xc‖ ^ 2) / (2 * v * D)) := by rfl

/-- `distParam` is always nonnegative. -/
theorem distParam_nonneg (v D : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ distParam v D xd xs xc := Real.sqrt_nonneg _

/-- Squared distance parameter identity for `v > 0` and `D > 0`. -/
theorem distParam_sq {v D : ℝ} (hv : 0 < v) (hD : 0 < D) (xd xs xc : EuclideanSpace ℝ (Fin 3)) :
    (distParam v D xd xs xc) ^ 2 = (‖xd - xc‖ ^ 2 + ‖xs - xc‖ ^ 2) / (2 * v * D) := by
  rw [distParam_def, Real.sq_sqrt (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by positivity))]

private lemma norm_sub_sq_eq_sum (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

/-- Horizontal-offset decomposition of `v D λ² - x_{c3}²` for boundary source/detector pairs. -/
theorem mul_distParam_sq_sub_xc_two_sq {v D : ℝ} (hv : 0 < v) (hD : 0 < D)
    {xd xs : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (xc : EuclideanSpace ℝ (Fin 3)) : v * D * (distParam v D xd xs xc) ^ 2 - (xc 2) ^ 2 =
      ((xd 0 - xc 0) ^ 2 + (xd 1 - xc 1) ^ 2 + (xs 0 - xc 0) ^ 2 + (xs 1 - xc 1) ^ 2) / 2 := by
  rw [distParam_sq hv hD, norm_sub_sq_eq_sum, norm_sub_sq_eq_sum]
  rw [mem_boundaryPlane_iff] at hxd hxs; rw [hxd, hxs]; field_simp [hv.ne', hD.ne']; ring

/-- Depth bound `x_{c3} ≤ √(v D) λ` for boundary source/detector pairs. -/
theorem xc_two_le_sqrt_mul_distParam {v D : ℝ} (hv : 0 < v) (hD : 0 < D)
    {xd xs : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (xc : EuclideanSpace ℝ (Fin 3)) : xc 2 ≤ Real.sqrt (v * D) * distParam v D xd xs xc := by
  have hdiff := mul_distParam_sq_sub_xc_two_sq hv hD hxd hxs xc
  have hsq : (xc 2) ^ 2 ≤ (Real.sqrt (v * D) * distParam v D xd xs xc) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg (xd 0 - xc 0), sq_nonneg (xd 1 - xc 1),
      sq_nonneg (xs 0 - xc 0), sq_nonneg (xs 1 - xc 1)]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (distParam_nonneg _ _ _ _ _))).2

/-- Strict positivity of `distParam` for boundary source/detector pairs and interior targets. -/
theorem distParam_pos {v D : ℝ} (hv : 0 < v) (hD : 0 < D) {xd xs xc : EuclideanSpace ℝ (Fin 3)}
    (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace) :
    0 < distParam v D xd xs xc := by
  have hle := xc_two_le_sqrt_mul_distParam hv hD hxd hxs xc
  rw [mem_upperHalfSpace_iff] at hxc; by_contra hle0
  rw [le_antisymm (not_lt.mp hle0) (distParam_nonneg v D xd xs xc), mul_zero] at hle; linarith

/-- Exact sphere parallelogram identity `‖x_c - (x_d + x_s)/2‖² = v D λ² - ‖x_d - x_s‖² / 4`. -/
theorem norm_sub_midpoint_sq_eq {v D : ℝ} (hv : 0 < v) (hD : 0 < D)
    (xd xs xc : EuclideanSpace ℝ (Fin 3)) :
    ‖xc - (2 : ℝ)⁻¹ • (xd + xs)‖ ^ 2 =
      v * D * (distParam v D xd xs xc) ^ 2 - ‖xd - xs‖ ^ 2 / 4 := by
  rw [distParam_sq hv hD, norm_sub_sq_eq_sum, norm_sub_sq_eq_sum, norm_sub_sq_eq_sum,
    norm_sub_sq_eq_sum]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; field_simp [hv.ne', hD.ne']; ring

/-- Lower bound `x_{c3}² ≤ v D λ² - ‖x_d - x_s‖² / 4` ensuring the sphere radius is real and
positive whenever `x_c ∈ upperHalfSpace`. -/
theorem xc_two_sq_le_sphere_radicand {v D : ℝ} (hv : 0 < v) (hD : 0 < D)
    {xd xs : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (xc : EuclideanSpace ℝ (Fin 3)) :
    (xc 2) ^ 2 ≤ v * D * (distParam v D xd xs xc) ^ 2 - ‖xd - xs‖ ^ 2 / 4 := by
  rw [← norm_sub_midpoint_sq_eq hv hD xd xs xc, norm_sub_sq_eq_sum]
  rw [mem_boundaryPlane_iff] at hxd hxs
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hxd, hxs, add_zero, mul_zero, sub_zero]
  nlinarith [sq_nonneg (xc 0 - (2 : ℝ)⁻¹ * (xd 0 + xs 0)),
    sq_nonneg (xc 1 - (2 : ℝ)⁻¹ * (xd 1 + xs 1))]

/-! ### Robin boundary kernel, temporal responses, peak time, and asymptotic profile -/

/-- Argument `(h + 2 β v D t) / √(4 v D t)` entering the Robin reflection kernel. -/
def robinKernelArg (v D β h t : ℝ) : ℝ := (h + 2 * β * v * D * t) / Real.sqrt (4 * v * D * t)

/-- Defining formula for `robinKernelArg`. -/
theorem robinKernelArg_def (v D β h t : ℝ) :
    robinKernelArg v D β h t = (h + 2 * β * v * D * t) / Real.sqrt (4 * v * D * t) := by rfl

/-- Positivity of `robinKernelArg` for positive parameters. -/
theorem robinKernelArg_pos {v D β h t : ℝ} (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β)
    (hh : 0 < h) (ht : 0 < t) : 0 < robinKernelArg v D β h t := by
  rw [robinKernelArg_def]; positivity

/-- Robin boundary reflection kernel factor
`1 - β √(π v D t) exp (ξ²) erfc (ξ)` where `ξ := robinKernelArg v D β h t`. -/
def robinKernelFactor (v D β h t : ℝ) : ℝ :=
  1 - β * Real.sqrt (Real.pi * v * D * t) * Real.exp ((robinKernelArg v D β h t) ^ 2) *
    TauCeti.Real.erfc (robinKernelArg v D β h t)

/-- Defining formula for `robinKernelFactor`. -/
theorem robinKernelFactor_def (v D β h t : ℝ) :
    robinKernelFactor v D β h t =
      1 - β * Real.sqrt (Real.pi * v * D * t) * Real.exp ((robinKernelArg v D β h t) ^ 2) *
        TauCeti.Real.erfc (robinKernelArg v D β h t) := by rfl

/-- Improper-integral definition of the complementary error function `erfc`. -/
theorem erfc_eq_two_div_sqrt_pi_mul_integral_Ioi (ξ : ℝ) :
    TauCeti.Real.erfc ξ = (2 / Real.sqrt Real.pi) * ∫ s in Set.Ioi ξ, Real.exp (-s ^ 2) := by
  rw [TauCeti.Real.integral_Ioi_exp_neg_sq ξ]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma robinKernelPrefactor_mul_erfcTerm {v D β h t : ℝ} (hv : 0 < v) (hD : 0 < D)
    (hβ : 0 < β) (hh : 0 < h) (ht : 0 < t) :
    β * Real.sqrt (Real.pi * v * D * t) * Real.exp ((robinKernelArg v D β h t) ^ 2) *
        (Real.exp (-(robinKernelArg v D β h t) ^ 2) /
          (Real.sqrt Real.pi * robinKernelArg v D β h t)) =
      2 * β * v * D * t / (h + 2 * β * v * D * t) := by
  set ξ := robinKernelArg v D β h t; have hden : 0 < h + 2 * β * v * D * t := by positivity
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hvdt : 0 < Real.sqrt (v * D * t) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt (Real.pi * v * D * t) = Real.sqrt Real.pi * Real.sqrt (v * D * t) := by
    rw [show Real.pi * v * D * t = Real.pi * (v * D * t) by ring]
    exact Real.sqrt_mul Real.pi_pos.le _
  have hsqrt4 : Real.sqrt (4 * v * D * t) = 2 * Real.sqrt (v * D * t) := by
    rw [show 4 * v * D * t = 2 ^ 2 * (v * D * t) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  have hexp : Real.exp (ξ ^ 2) * Real.exp (-ξ ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [show β * Real.sqrt (Real.pi * v * D * t) * Real.exp (ξ ^ 2) * (Real.exp (-ξ ^ 2) /
        (Real.sqrt Real.pi * ξ)) = β * (Real.sqrt Real.pi * Real.sqrt (v * D * t)) *
        (Real.exp (ξ ^ 2) * Real.exp (-ξ ^ 2)) / (Real.sqrt Real.pi * ξ) by rw [hsqrt]; ring,
    hexp, mul_one, show ξ = (h + 2 * β * v * D * t) / (2 * Real.sqrt (v * D * t)) by
      dsimp [ξ]; rw [robinKernelArg_def, hsqrt4]]
  field_simp [hπ.ne', hvdt.ne', hden.ne']; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ v * D * t)]

/-- Lower enveloping bound on `robinKernelFactor`:
`h / (h + 2 β v D t) < robinKernelFactor v D β h t`. -/
theorem robinKernelFactor_gt {v D β h t : ℝ} (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β)
    (hh : 0 < h) (ht : 0 < t) : h / (h + 2 * β * v * D * t) < robinKernelFactor v D β h t := by
  set ξ := robinKernelArg v D β h t
  have h1 := TauCeti.Real.neg_one_pow_mul_erfc_sub_erfcAsympSum_pos 1
    (robinKernelArg_pos hv hD hβ hh ht)
  rw [pow_one, neg_one_mul, neg_sub, sub_pos, show TauCeti.Real.erfcAsympSum 1 ξ =
    Real.exp (-ξ ^ 2) / (Real.sqrt Real.pi * ξ) by simp [TauCeti.Real.erfcAsympSum_def]] at h1
  have hmul := mul_lt_mul_of_pos_left h1
    (by positivity : 0 < β * Real.sqrt (Real.pi * v * D * t) * Real.exp (ξ ^ 2))
  rw [robinKernelPrefactor_mul_erfcTerm hv hD hβ hh ht] at hmul; rw [robinKernelFactor_def]
  have hden : h + 2 * β * v * D * t ≠ 0 := by positivity
  linarith [show h / (h + 2 * β * v * D * t) =
    1 - 2 * β * v * D * t / (h + 2 * β * v * D * t) by field_simp [hden]; ring]

/-- Upper enveloping bound on `robinKernelFactor`:
`robinKernelFactor v D β h t < h / (h + 2 β v D t) + 4 β (v D t)² / (h + 2 β v D t)³`. -/
theorem robinKernelFactor_lt {v D β h t : ℝ} (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β)
    (hh : 0 < h) (ht : 0 < t) : robinKernelFactor v D β h t <
      h / (h + 2 * β * v * D * t) + 4 * β * (v * D * t) ^ 2 / (h + 2 * β * v * D * t) ^ 3 := by
  set ξ := robinKernelArg v D β h t
  have h2 := TauCeti.Real.neg_one_pow_mul_erfc_sub_erfcAsympSum_pos 2
    (robinKernelArg_pos hv hD hβ hh ht)
  rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, sub_pos] at h2
  have hc1 : TauCeti.Real.erfcAsympCoeff 1 = 1 / 2 := by
    rw [TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]; norm_num
  have hsum2 : TauCeti.Real.erfcAsympSum 2 ξ =
      Real.exp (-ξ ^ 2) / (Real.sqrt Real.pi * ξ) * (1 - 1 / (2 * ξ ^ 2)) := by
    rw [TauCeti.Real.erfcAsympSum_succ, TauCeti.Real.erfcAsympSum_succ,
      TauCeti.Real.erfcAsympSum_zero, zero_add]
    simp only [pow_zero, TauCeti.Real.erfcAsympCoeff_zero, mul_zero, pow_one, mul_one, hc1]; ring
  rw [hsum2] at h2
  have hmul := mul_lt_mul_of_pos_left h2
    (by positivity : 0 < β * Real.sqrt (Real.pi * v * D * t) * Real.exp (ξ ^ 2))
  have hden : h + 2 * β * v * D * t ≠ 0 := by positivity
  rw [show β * Real.sqrt (Real.pi * v * D * t) * Real.exp (ξ ^ 2) * (Real.exp (-ξ ^ 2) /
        (Real.sqrt Real.pi * ξ) * (1 - 1 / (2 * ξ ^ 2))) = 2 * β * v * D * t /
        (h + 2 * β * v * D * t) - 4 * β * (v * D * t) ^ 2 / (h + 2 * β * v * D * t) ^ 3 by
      rw [← mul_assoc, robinKernelPrefactor_mul_erfcTerm hv hD hβ hh ht, show ξ ^ 2 =
        (h + 2 * β * v * D * t) ^ 2 / (4 * v * D * t) by dsimp [ξ]; rw [robinKernelArg_def,
          div_pow, Real.sq_sqrt (by positivity)]]
      field_simp [hden, hv.ne', hD.ne', ht.ne']] at hmul
  rw [robinKernelFactor_def]
  linarith [show h / (h + 2 * β * v * D * t) =
    1 - 2 * β * v * D * t / (h + 2 * β * v * D * t) by field_simp [hden]; ring]

/-- Strict positivity of `robinKernelFactor` for positive parameters. -/
theorem robinKernelFactor_pos {v D β h t : ℝ} (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β)
    (hh : 0 < h) (ht : 0 < t) : 0 < robinKernelFactor v D β h t :=
  lt_trans (by positivity) (robinKernelFactor_gt hv hD hβ hh ht)

/-- `robinKernelFactor` is strictly less than `1` for positive `v, D, β, t`. -/
theorem robinKernelFactor_lt_one {v D β t : ℝ} (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β)
    (h : ℝ) (ht : 0 < t) : robinKernelFactor v D β h t < 1 := by
  rw [robinKernelFactor_def]
  linarith [mul_pos (by positivity : 0 < β * Real.sqrt (Real.pi * v * D * t) *
    Real.exp ((robinKernelArg v D β h t) ^ 2)) (TauCeti.Real.erfc_pos (robinKernelArg v D β h t))]

/-- Uniform relative upper bound
`robinKernelFactor v D β h t < (1 + (β h)⁻¹) * (h / (h + 2 β v D t))`. -/
theorem robinKernelFactor_lt_one_add_inv_mul {v D β h t : ℝ} (hv : 0 < v) (hD : 0 < D)
    (hβ : 0 < β) (hh : 0 < h) (ht : 0 < t) :
    robinKernelFactor v D β h t < (1 + (β * h)⁻¹) * (h / (h + 2 * β * v * D * t)) := by
  have hlt := robinKernelFactor_lt hv hD hβ hh ht
  have hden : 0 < h + 2 * β * v * D * t := by positivity
  have h4 : 4 * β ^ 2 * (v * D * t) ^ 2 < (h + 2 * β * v * D * t) ^ 2 := by
    nlinarith [sq_nonneg h, mul_pos hh (by positivity : 0 < β * v * D * t)]
  have hbound : 4 * β * (v * D * t) ^ 2 / (h + 2 * β * v * D * t) ^ 3 <
      (β * h)⁻¹ * (h / (h + 2 * β * v * D * t)) := by
    rw [show (β * h)⁻¹ * (h / (h + 2 * β * v * D * t)) = (h * (h + 2 * β * v * D * t) ^ 2) /
        ((β * h) * (h + 2 * β * v * D * t) ^ 3) by field_simp [hβ.ne', hh.ne', hden.ne'],
      div_lt_div_iff₀ (by positivity) (by positivity)]
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right (by
      nlinarith [mul_lt_mul_of_pos_left h4 hh] :
        4 * β * (v * D * t) ^ 2 * (β * h) < h * (h + 2 * β * v * D * t) ^ 2) (pow_pos hden 3)
  linarith

/-- Zero-lifetime temporal fluorescence response `u_m(x_d, t; x_s)`. -/
def zeroLifetimeResponse (v D μa β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (c * Real.exp (-(v * μa * t)) / (16 * Real.pi ^ 3 * D ^ 2 * v)) *
    ∫ s in Set.Ioo 0 t, ((t - s) * s) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-‖xd - xc‖ ^ 2 / (4 * v * D * (t - s))) *
      Real.exp (-‖xs - xc‖ ^ 2 / (4 * v * D * s)) *
      robinKernelFactor v D β (xc 2) (t - s) * robinKernelFactor v D β (xc 2) s

/-- Defining formula for `zeroLifetimeResponse`. -/
theorem zeroLifetimeResponse_def (v D μa β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : zeroLifetimeResponse v D μa β c xd xs xc t =
      (c * Real.exp (-(v * μa * t)) / (16 * Real.pi ^ 3 * D ^ 2 * v)) *
        ∫ s in Set.Ioo 0 t, ((t - s) * s) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-‖xd - xc‖ ^ 2 / (4 * v * D * (t - s))) *
          Real.exp (-‖xs - xc‖ ^ 2 / (4 * v * D * s)) *
          robinKernelFactor v D β (xc 2) (t - s) * robinKernelFactor v D β (xc 2) s := by rfl

/-- `zeroLifetimeResponse` vanishes for `t ≤ 0`. -/
@[simp, grind =]
theorem zeroLifetimeResponse_nonpos (v D μa β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : t ≤ 0) : zeroLifetimeResponse v D μa β c xd xs xc t = 0 := by
  rw [zeroLifetimeResponse_def, Set.Ioo_eq_empty_of_le ht, setIntegral_empty, mul_zero]

/-- Positive-lifetime fluorescence emission temporal response `U_m(x_d, t; x_s)`. -/
def emissionResponse (v D μa β c ℓ : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  fluorescenceConv ℓ (zeroLifetimeResponse v D μa β c xd xs xc) t

/-- Defining formula for `emissionResponse`. -/
theorem emissionResponse_def (v D μa β c ℓ : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    emissionResponse v D μa β c ℓ xd xs xc t =
      fluorescenceConv ℓ (zeroLifetimeResponse v D μa β c xd xs xc) t := by rfl

/-- At zero lifetime `ℓ = 0`, `emissionResponse` reduces to `zeroLifetimeResponse`. -/
@[simp, grind =]
theorem emissionResponse_zero (v D μa β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    emissionResponse v D μa β c 0 xd xs xc t = zeroLifetimeResponse v D μa β c xd xs xc t :=
  fluorescenceConv_zero _ t

/-- Peak-time predicate on `(0, ∞)`: `tPeak > 0` maximizes `f` over all `t > 0`. -/
def IsPeakTime (f : ℝ → ℝ) (tPeak : ℝ) : Prop := 0 < tPeak ∧ ∀ t > 0, f t ≤ f tPeak

/-- Defining formula for `IsPeakTime`. -/
theorem isPeakTime_def (f : ℝ → ℝ) (tPeak : ℝ) :
    IsPeakTime f tPeak = (0 < tPeak ∧ ∀ t > 0, f t ≤ f tPeak) := by rfl

/-- Equivalence characterization for `IsPeakTime`. -/
theorem isPeakTime_iff (f : ℝ → ℝ) (tPeak : ℝ) :
    IsPeakTime f tPeak ↔ 0 < tPeak ∧ ∀ t > 0, f t ≤ f tPeak := Iff.rfl

/-- Asymptotic amplitude prefactor `C_0`. -/
def asymptoticPrefactor (v D c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  c / (8 * Real.pi ^ (5 / 2 : ℝ) * v ^ (1 / 2 : ℝ) * D ^ (3 / 2 : ℝ)) * (‖xd - xc‖⁻¹ + ‖xs - xc‖⁻¹)

/-- Defining formula for `asymptoticPrefactor`. -/
theorem asymptoticPrefactor_def (v D c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) :
    asymptoticPrefactor v D c xd xs xc =
      c / (8 * Real.pi ^ (5 / 2 : ℝ) * v ^ (1 / 2 : ℝ) * D ^ (3 / 2 : ℝ)) *
        (‖xd - xc‖⁻¹ + ‖xs - xc‖⁻¹) := by rfl

private lemma ne_of_boundary_of_upperHalfSpace {x xc : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace) : x ≠ xc := fun h ↦ by
  rw [mem_boundaryPlane_iff] at hx; rw [mem_upperHalfSpace_iff] at hxc; rw [h] at hx; linarith

/-- Positivity of `asymptoticPrefactor` for positive parameters and separated target. -/
theorem asymptoticPrefactor_pos {v D c : ℝ} (hv : 0 < v) (hD : 0 < D) (hc : 0 < c)
    {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (hxc : xc ∈ upperHalfSpace) : 0 < asymptoticPrefactor v D c xd xs xc := by
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_boundary_of_upperHalfSpace hxd hxc))
  have h2 := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_boundary_of_upperHalfSpace hxs hxc))
  rw [asymptoticPrefactor_def]; positivity

/-- Non-exponential amplitude profile `f(t)` in the asymptotic response `u_m^a(t)`. -/
def asymptoticAmplitude (v D β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  asymptoticPrefactor v D c xd xs xc * t ^ (-(3 / 2 : ℝ)) * (xc 2 / (xc 2 + β * v * D * t)) ^ 2

/-- Defining formula for `asymptoticAmplitude`. -/
theorem asymptoticAmplitude_def (v D β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    asymptoticAmplitude v D β c xd xs xc t = asymptoticPrefactor v D c xd xs xc *
      t ^ (-(3 / 2 : ℝ)) * (xc 2 / (xc 2 + β * v * D * t)) ^ 2 := by rfl

/-- Positivity of `asymptoticAmplitude` for `t > 0` and interior target. -/
theorem asymptoticAmplitude_pos {v D β c t : ℝ} (hv : 0 < v) (hD : 0 < D) (hβ : 0 ≤ β)
    (hc : 0 < c) (ht : 0 < t) {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane)
    (hxs : xs ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace) :
    0 < asymptoticAmplitude v D β c xd xs xc t := by
  have hpref := asymptoticPrefactor_pos hv hD hc hxd hxs hxc
  rw [mem_upperHalfSpace_iff] at hxc; rw [asymptoticAmplitude_def]; positivity

/-- Asymptotic zero-lifetime response `u_m^a(t)`. -/
def asymptoticResponse (v D μa β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  asymptoticPrefactor v D c xd xs xc * Real.exp (-(absorptionRate v μa * t)) *
    t ^ (-(3 / 2 : ℝ)) * Real.exp (-(distParam v D xd xs xc) ^ 2 / t) *
    (xc 2 / (xc 2 + β * v * D * t)) ^ 2

/-- Defining formula for `asymptoticResponse`. -/
theorem asymptoticResponse_def (v D μa β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    asymptoticResponse v D μa β c xd xs xc t =
      asymptoticPrefactor v D c xd xs xc * Real.exp (-(absorptionRate v μa * t)) *
        t ^ (-(3 / 2 : ℝ)) * Real.exp (-(distParam v D xd xs xc) ^ 2 / t) *
        (xc 2 / (xc 2 + β * v * D * t)) ^ 2 := by rfl

/-- Exponential-times-amplitude factorization `u_m^a(t) = exp(-(k t + λ² / t)) f(t)`. -/
@[simp, grind =]
theorem asymptoticResponse_eq_exp_mul_amplitude (v D μa β c : ℝ)
    (xd xs xc : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : asymptoticResponse v D μa β c xd xs xc t =
      Real.exp (-(absorptionRate v μa * t + (distParam v D xd xs xc) ^ 2 / t)) *
        asymptoticAmplitude v D β c xd xs xc t := by
  rw [asymptoticResponse_def, asymptoticAmplitude_def, neg_add, Real.exp_add, neg_div]; ring

/-- Positivity of `asymptoticResponse` for `t > 0` and interior target. -/
theorem asymptoticResponse_pos {v D μa β c t : ℝ} (hv : 0 < v) (hD : 0 < D) (hβ : 0 ≤ β)
    (hc : 0 < c) (ht : 0 < t) {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane)
    (hxs : xs ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace) :
    0 < asymptoticResponse v D μa β c xd xs xc t := by
  rw [asymptoticResponse_eq_exp_mul_amplitude]
  exact mul_pos (Real.exp_pos _) (asymptoticAmplitude_pos hv hD hβ hc ht hxd hxs hxc)

/-- Logarithmic derivative `P(t)` of the asymptotic profile `u_m^a(t)`. -/
def asymptoticLogDeriv (v D k β lam xc3 t : ℝ) : ℝ :=
  -k - (3 / 2 : ℝ) * t⁻¹ + lam ^ 2 * (t ^ 2)⁻¹ - 2 * β * v * D / (xc3 + β * v * D * t)

/-- Defining formula for `asymptoticLogDeriv`. -/
theorem asymptoticLogDeriv_def (v D k β lam xc3 t : ℝ) : asymptoticLogDeriv v D k β lam xc3 t =
    -k - (3 / 2 : ℝ) * t⁻¹ + lam ^ 2 * (t ^ 2)⁻¹ - 2 * β * v * D / (xc3 + β * v * D * t) := by
  rfl

/-- Exact first derivative of `asymptoticResponse` at `t > 0` with `xc 2 + β v D t ≠ 0`:
`(u_m^a)'(t) = P(t) u_m^a(t)`. -/
theorem hasDerivAt_asymptoticResponse (v D μa β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : 0 < t) (hden : xc 2 + β * v * D * t ≠ 0) :
    HasDerivAt (asymptoticResponse v D μa β c xd xs xc)
      (asymptoticLogDeriv v D (absorptionRate v μa) β (distParam v D xd xs xc) (xc 2) t *
        asymptoticResponse v D μa β c xd xs xc t) t := by
  let C0 := asymptoticPrefactor v D c xd xs xc; let k := absorptionRate v μa
  let lam := distParam v D xd xs xc; let h := xc 2
  rw [show asymptoticResponse v D μa β c xd xs xc = fun τ ↦ C0 * Real.exp (-(k * τ)) *
    τ ^ (-(3 / 2 : ℝ)) * Real.exp (-lam ^ 2 / τ) * (h / (h + β * v * D * τ)) ^ 2 from
      funext fun _ ↦ rfl]
  have d1 : HasDerivAt (fun τ : ℝ ↦ C0 * Real.exp (-(k * τ))) (C0 * Real.exp (-(k * t)) * (-k)) t :=
    ((((hasDerivAt_id' t).const_mul k).neg.exp).const_mul C0).congr_deriv (by simp; ring)
  have d2 := Real.hasDerivAt_rpow_const (x := t) (p := -(3 / 2 : ℝ)) (Or.inl ht.ne')
  have d3 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-lam ^ 2 / τ))
      (Real.exp (-lam ^ 2 / t) * (lam ^ 2 * (t ^ 2)⁻¹)) t := by
    rw [show (fun τ : ℝ ↦ Real.exp (-lam ^ 2 / τ)) = fun τ ↦ Real.exp ((-lam ^ 2) * τ⁻¹) from
      funext fun _ ↦ congrArg Real.exp (div_eq_mul_inv _ _)]
    exact (((hasDerivAt_inv ht.ne').const_mul (-lam ^ 2)).congr_deriv (by ring)).exp
  have hd4 : HasDerivAt (fun τ : ℝ ↦ h + β * v * D * τ) (β * v * D) t := by
    simpa using ((hasDerivAt_id' t).const_mul (β * v * D)).const_add h
  have hq4 : HasDerivAt (fun τ : ℝ ↦ h / (h + β * v * D * τ))
      (-h * (β * v * D) / (h + β * v * D * t) ^ 2) t := by
    rw [show (fun τ : ℝ ↦ h / (h + β * v * D * τ)) = fun τ ↦ h * (h + β * v * D * τ)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]
    exact ((hd4.inv hden).const_mul h).congr_deriv (by ring)
  have d4 : HasDerivAt (fun τ : ℝ ↦ (h / (h + β * v * D * τ)) ^ 2)
      (2 * (h / (h + β * v * D * t)) * (-h * (β * v * D) / (h + β * v * D * t) ^ 2)) t :=
    (hq4.pow 2).congr_deriv (by simp)
  refine (((d1.mul d2).mul d3).mul d4).congr_deriv ?_
  rw [show t ^ (-(3 / 2 : ℝ) - 1) = t ^ (-(3 / 2 : ℝ)) * t⁻¹ by
    rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]]
  change _ = asymptoticLogDeriv v D k β lam h t * (C0 * Real.exp (-(k * t)) *
    t ^ (-(3 / 2 : ℝ)) * Real.exp (-lam ^ 2 / t) * (h / (h + β * v * D * t)) ^ 2)
  simp only [Pi.mul_apply]; rw [asymptoticLogDeriv_def]
  set u := h + β * v * D * t; have hu : u ≠ 0 := hden; field_simp [ht.ne', hu]; ring

/-- Pointwise `deriv` formula for `asymptoticResponse`. -/
theorem deriv_asymptoticResponse (v D μa β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : 0 < t) (hden : xc 2 + β * v * D * t ≠ 0) :
    deriv (asymptoticResponse v D μa β c xd xs xc) t =
      asymptoticLogDeriv v D (absorptionRate v μa) β (distParam v D xd xs xc) (xc 2) t *
        asymptoticResponse v D μa β c xd xs xc t :=
  (hasDerivAt_asymptoticResponse v D μa β c xd xs xc ht hden).deriv

/-- Exact first derivative of `asymptoticLogDeriv` away from `t = 0` and `xc3 + β v D t = 0`. -/
theorem hasDerivAt_asymptoticLogDeriv (v D k β lam xc3 : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hden : xc3 + β * v * D * t ≠ 0) : HasDerivAt (asymptoticLogDeriv v D k β lam xc3)
      ((3 / 2 : ℝ) * (t ^ 2)⁻¹ - 2 * lam ^ 2 * (t ^ 3)⁻¹ +
        2 * (β * v * D) ^ 2 * ((xc3 + β * v * D * t) ^ 2)⁻¹) t := by
  rw [show asymptoticLogDeriv v D k β lam xc3 = fun τ ↦ -k - (3 / 2 : ℝ) * τ⁻¹ +
    lam ^ 2 * (τ ^ 2)⁻¹ - 2 * β * v * D / (xc3 + β * v * D * τ) from funext fun _ ↦ rfl]
  have d1 : HasDerivAt (fun τ : ℝ ↦ -k - (3 / 2 : ℝ) * τ⁻¹) ((3 / 2 : ℝ) * (t ^ 2)⁻¹) t :=
    ((hasDerivAt_const t (-k)).sub ((hasDerivAt_inv ht).const_mul (3 / 2 : ℝ))).congr_deriv
      (by ring)
  have d2 : HasDerivAt (fun τ : ℝ ↦ lam ^ 2 * (τ ^ 2)⁻¹) (-2 * lam ^ 2 * (t ^ 3)⁻¹) t :=
    (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul (lam ^ 2)).congr_deriv
      (by field_simp [ht]; ring)
  have hd3 : HasDerivAt (fun τ : ℝ ↦ xc3 + β * v * D * τ) (β * v * D) t := by
    simpa using ((hasDerivAt_id' t).const_mul (β * v * D)).const_add xc3
  have d3 : HasDerivAt (fun τ : ℝ ↦ 2 * β * v * D / (xc3 + β * v * D * τ))
      (-2 * (β * v * D) ^ 2 * ((xc3 + β * v * D * t) ^ 2)⁻¹) t := by
    rw [show (fun τ : ℝ ↦ 2 * β * v * D / (xc3 + β * v * D * τ)) =
      fun τ ↦ (2 * β * v * D) * (xc3 + β * v * D * τ)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
    exact ((hd3.inv hden).const_mul (2 * β * v * D)).congr_deriv (by ring)
  exact ((d1.add d2).sub d3).congr_deriv (by ring)

/-- Pointwise `deriv` formula for `asymptoticLogDeriv`. -/
theorem deriv_asymptoticLogDeriv (v D k β lam xc3 : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hden : xc3 + β * v * D * t ≠ 0) :
    deriv (asymptoticLogDeriv v D k β lam xc3) t = (3 / 2 : ℝ) * (t ^ 2)⁻¹ -
      2 * lam ^ 2 * (t ^ 3)⁻¹ + 2 * (β * v * D) ^ 2 * ((xc3 + β * v * D * t) ^ 2)⁻¹ :=
  (hasDerivAt_asymptoticLogDeriv v D k β lam xc3 ht hden).deriv

/-- Exact second derivative of `asymptoticResponse`: `(u_m^a)''(t) = (P'(t) + P(t)²) u_m^a(t)`. -/
theorem hasDerivAt_deriv_asymptoticResponse (v D μa β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : 0 < t) (hden : xc 2 + β * v * D * t ≠ 0) :
    HasDerivAt (deriv (asymptoticResponse v D μa β c xd xs xc))
      ((deriv (asymptoticLogDeriv v D (absorptionRate v μa) β (distParam v D xd xs xc) (xc 2)) t +
        (asymptoticLogDeriv v D (absorptionRate v μa) β (distParam v D xd xs xc) (xc 2) t) ^ 2) *
        asymptoticResponse v D μa β c xd xs xc t) t := by
  let P := asymptoticLogDeriv v D (absorptionRate v μa) β (distParam v D xd xs xc) (xc 2)
  have hev : deriv (asymptoticResponse v D μa β c xd xs xc) =ᶠ[𝓝 t]
      fun τ ↦ P τ * asymptoticResponse v D μa β c xd xs xc τ := by
    filter_upwards [isOpen_Ioi.eventually_mem ht, (isOpen_ne.preimage
      (by fun_prop : Continuous fun τ ↦ xc 2 + β * v * D * τ)).eventually_mem hden] with τ hτ hτd
    exact deriv_asymptoticResponse v D μa β c xd xs xc hτ hτd
  have dP := hasDerivAt_asymptoticLogDeriv v D (absorptionRate v μa) β (distParam v D xd xs xc)
    (xc 2) ht.ne' hden
  rw [← deriv_asymptoticLogDeriv v D (absorptionRate v μa) β (distParam v D xd xs xc)
    (xc 2) ht.ne' hden] at dP
  exact ((dP.mul (hasDerivAt_asymptoticResponse v D μa β c xd xs xc ht hden)).congr_of_eventuallyEq
    hev).congr_deriv (by ring)

/-- Pointwise second derivative `deriv^[2]` formula for `asymptoticResponse`. -/
theorem deriv_two_asymptoticResponse (v D μa β c : ℝ) (xd xs xc : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : 0 < t) (hden : xc 2 + β * v * D * t ≠ 0) :
    deriv^[2] (asymptoticResponse v D μa β c xd xs xc) t =
      (deriv (asymptoticLogDeriv v D (absorptionRate v μa) β (distParam v D xd xs xc) (xc 2)) t +
        (asymptoticLogDeriv v D (absorptionRate v μa) β (distParam v D xd xs xc) (xc 2) t) ^ 2) *
        asymptoticResponse v D μa β c xd xs xc t := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_asymptoticResponse v D μa β c xd xs xc ht hden).deriv

/-- Strict positivity of the zero-lifetime response `u_m(x_d, t; x_s)` for `t > 0`, positive
velocity, diffusivity, Robin parameter, and source strength, boundary source/detector points, and
interior target `x_c ∈ upperHalfSpace`. -/
theorem zeroLifetimeResponse_pos {v D μa β c t : ℝ} (hv : 0 < v) (hD : 0 < D)
    (hβ : 0 < β) (hc : 0 < c) (ht : 0 < t) {xd xs xc : EuclideanSpace ℝ (Fin 3)}
    (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane) (hxc : xc ∈ upperHalfSpace) :
    0 < zeroLifetimeResponse v D μa β c xd xs xc t := by
  let a := ‖xd - xc‖ ^ 2 / (4 * v * D); let b := ‖xs - xc‖ ^ 2 / (4 * v * D)
  have ha : 0 < a := div_pos (sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (ne_of_boundary_of_upperHalfSpace hxd hxc)))) (by positivity)
  have hb : 0 < b := div_pos (sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (ne_of_boundary_of_upperHalfSpace hxs hxc)))) (by positivity)
  rw [mem_upperHalfSpace_iff] at hxc
  let F : ℝ → ℝ := fun s ↦ ((t - s) * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖xd - xc‖ ^ 2 /
    (4 * v * D * (t - s))) * Real.exp (-‖xs - xc‖ ^ 2 / (4 * v * D * s)) *
    robinKernelFactor v D β (xc 2) (t - s) * robinKernelFactor v D β (xc 2) s
  have hF_pos : ∀ s ∈ Set.Ioo 0 t, 0 < F s := fun s hs ↦ by
    have := robinKernelFactor_pos hv hD hβ hxc (sub_pos.mpr hs.2)
    have := robinKernelFactor_pos hv hD hβ hxc hs.1
    have : 0 < (t - s) * s := mul_pos (sub_pos.mpr hs.2) hs.1; dsimp [F]; positivity
  have hK_meas : Measurable (fun τ : ℝ ↦ robinKernelFactor v D β (xc 2) τ) :=
    let harg : Measurable (fun τ : ℝ ↦ robinKernelArg v D β (xc 2) τ) :=
      (measurable_const.add (measurable_id.const_mul _)).div
        (Real.continuous_sqrt.measurable.comp (measurable_id.const_mul _))
    measurable_const.sub (((measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (measurable_id.const_mul _))).mul (Real.measurable_exp.comp (harg.pow_const 2))).mul
      (TauCeti.Real.continuous_erfc.measurable.comp harg))
  have hF_meas : Measurable F :=
    (((((measurable_const.sub measurable_id).mul measurable_id).pow_const (-(3 / 2 : ℝ))).mul
      (Real.measurable_exp.comp (measurable_const.div (measurable_const.mul
        (measurable_const.sub measurable_id))))).mul
      (Real.measurable_exp.comp (measurable_const.div (measurable_const.mul measurable_id)))).mul
      (hK_meas.comp (measurable_const.sub measurable_id)) |>.mul hK_meas
  have hF_int : IntegrableOn F (Set.Ioo 0 t) := by
    refine (integrableOn_levy_conv ha hb ht).mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hhk : robinKernelFactor v D β (xc 2) (t - s) * robinKernelFactor v D β (xc 2) s ≤ 1 :=
      (mul_le_mul (robinKernelFactor_lt_one hv hD hβ (xc 2) (sub_pos.mpr hs.2)).le
        (robinKernelFactor_lt_one hv hD hβ (xc 2) hs.1).le
        (robinKernelFactor_pos hv hD hβ hxc hs.1).le zero_le_one).trans_eq (mul_one 1)
    rw [Real.norm_of_nonneg (hF_pos s hs).le, show F s = (((t - s) * s) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-‖xd - xc‖ ^ 2 / (4 * v * D * (t - s))) * Real.exp (-‖xs - xc‖ ^ 2 /
        (4 * v * D * s))) * (robinKernelFactor v D β (xc 2) (t - s) *
        robinKernelFactor v D β (xc 2) s) by dsimp [F]; ring]
    refine (mul_le_mul_of_nonneg_left hhk (mul_nonneg (mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le) _) (Real.exp_pos _).le)
      (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_one, mul_assoc, ← Real.exp_add]; congr 2; dsimp [a, b]
    field_simp [hv.ne', hD.ne', (sub_pos.mpr hs.2).ne', hs.1.ne']; ring
  have hint_pos : 0 < ∫ s in Set.Ioo 0 t, F s := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hF_int]
    · exact lt_of_lt_of_le (by simpa [Real.volume_Ioo] using ht)
        (measure_mono fun s hs ↦ ⟨(hF_pos s hs).ne', hs⟩)
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun s hs ↦ (hF_pos s hs).le
  rw [zeroLifetimeResponse_def]; exact mul_pos (div_pos (mul_pos hc (Real.exp_pos _))
    (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos Real.pi_pos 3)) (pow_pos hD 2)) hv)) hint_pos

end Papers.arxiv_2502_01037
