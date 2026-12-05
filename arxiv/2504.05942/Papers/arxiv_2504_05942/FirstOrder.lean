module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Willems, Axel Klar, Giovanni Samaey,
   "Higher-Order Meshless Schemes for Hyperbolic Equations", arXiv:2504.05942,
   https://arxiv.org/abs/2504.05942, DOI: https://doi.org/10.1007/s10915-025-03124-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05942.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order Positivity-Preserving Meshless Schemes in 1D and 2D

This module formalizes the first-order positivity-preserving meshless fallback schemes used by the
MOOD procedure in 1D and 2D, including upwind stencil properties, convex-combination expansions
under forward Euler time stepping, discrete maximum principles (DMP), positivity preservation,
affine polynomial exactness in 1D, and the 2D rotated-frame divergence identity and flux splitting
of Chandrashekar (2004).

## Main declarations

* 1D upwind meshless scheme: `IsUpwindStencil1D`, `upwind1DRhs`, `upwind1DEulerStep`,
  `SatisfiesCFL1D`, `upwind1DEulerStep_eq_convex_sum`, `upwind1DEulerStep_dmp`,
  `upwind1DEulerStep_nonneg`, `upwind1DRhs_affine_exact`.
* 2D rotated coordinate frame & flux splitting: `normalVec2D`, `tangentVec2D`,
  `rotatedVelNormal`, `rotatedVelTangent`, `rotAlpha`, `rotBeta`, `rotated_divergence_eq`,
  `normalMidpointFlux`, `tangentMidpointFlux`.
* 2D Chandrashekar scheme & DMP: `chandrashekar2DCoeff`, `chandrashekar2DRhs`,
  `chandrashekar2DRhs_eq_flux_divergence`, `chandrashekar2DRhs_offdiag_nonneg`, `SatisfiesCFL2D`,
  `chandrashekar2DEulerStep`, `chandrashekar2DEulerStep_dmp`, `chandrashekar2DEulerStep_nonneg`.

## Source correspondence

`main.tex` (`arXiv:2504.05942`):
* `section:FirstOrder1D` (`main.tex:110-116`), eq. `(10)` (`eq:1DCFLCondition`):
  `IsUpwindStencil1D`, `upwind1DRhs`, `upwind1DEulerStep`, `SatisfiesCFL1D`,
  `upwind1DEulerStep_eq_convex_sum`, `upwind1DEulerStep_dmp`, `upwind1DEulerStep_nonneg`,
  `upwind1DRhs_affine_exact`.
* `section:FirstOrder2D` (`main.tex:238-268`), eqs. `(11)`–`(18)` (`eq:PraveenDivergence1`,
  `eq:PraveenVelRotation`, `eq:PraveenCoeffRotation`, `eq:PraveenDivergence2`, `eq:nFlux`,
  `eq:sFlux`): `normalVec2D`, `tangentVec2D`, `rotatedVelNormal`, `rotatedVelTangent`, `rotAlpha`,
  `rotBeta`, `rotated_divergence_eq`, `normalMidpointFlux`, `tangentMidpointFlux`,
  `chandrashekar2DRhs`, `chandrashekar2DRhs_eq_flux_divergence`, `chandrashekar2DEulerStep_dmp`,
  `chandrashekar2DEulerStep_nonneg`.

## Formalization Notes

In `main.tex:263` (`eq:sFlux`), the tangential numerical diffusion term omits the factor
`(u_j - u_i)`; `tangentMidpointFlux` restores `(u_j - u_i)` so that `chandrashekar2DRhs` in
`main.tex:266` follows identically from `rotated_divergence_eq`. See
`Papers/arxiv_2504_05942/Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2504_05942

/-! ### 1. One-Dimensional Upwind Meshless Scheme (`section:FirstOrder1D`) -/

section FirstOrder1D

variable {ι : Type*}

/-- Upwind stencil condition in 1D (`main.tex:112`): every neighbour `k ∈ U` lies upwind of `x_i`
relative to velocity `a`, i.e., `a * (x k - x i) ≤ 0`. -/
def IsUpwindStencil1D (a : ℝ) (x : ι → ℝ) (U : Finset ι) (i : ι) : Prop :=
  ∀ k ∈ U, a * (x k - x i) ≤ 0

/-- Definitional characterization of `IsUpwindStencil1D`. -/
theorem isUpwindStencil1D_def (a : ℝ) (x : ι → ℝ) (U : Finset ι) (i : ι) :
    IsUpwindStencil1D a x U i ↔ ∀ k ∈ U, a * (x k - x i) ≤ 0 := Iff.rfl

/-- For `0 ≤ a`, placing all stencil nodes to the left (`x k ≤ x i`) satisfies
`IsUpwindStencil1D`. -/
theorem isUpwindStencil1D_of_nonneg {a : ℝ} (ha : 0 ≤ a) {x : ι → ℝ} {U : Finset ι} {i : ι}
    (hleft : ∀ k ∈ U, x k ≤ x i) : IsUpwindStencil1D a x U i := fun k hk ↦
  mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr (hleft k hk))

/-- For `a ≤ 0`, placing all stencil nodes to the right (`x i ≤ x k`) satisfies
`IsUpwindStencil1D`. -/
theorem isUpwindStencil1D_of_nonpos {a : ℝ} (ha : a ≤ 0) {x : ι → ℝ} {U : Finset ι} {i : ι}
    (hright : ∀ k ∈ U, x i ≤ x k) : IsUpwindStencil1D a x U i := fun k hk ↦
  mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr (hright k hk))

/-- First-order semi-discrete 1D upwind meshless right-hand side (`main.tex:113`). -/
noncomputable def upwind1DRhs (a : ℝ) (x w u : ι → ℝ) (U : Finset ι) (i : ι) : ℝ :=
  -a * (∑ k ∈ U, w k * (x k - x i) * (u k - u i)) / mls1DLinearDenom x w U i

/-- Definitional formula for `upwind1DRhs`. -/
theorem upwind1DRhs_def (a : ℝ) (x w u : ι → ℝ) (U : Finset ι) (i : ι) :
    upwind1DRhs a x w u U i =
      -a * (∑ k ∈ U, w k * (x k - x i) * (u k - u i)) / mls1DLinearDenom x w U i := rfl

/-- `upwind1DRhs` equals `-a` times the 1D linear MLS spatial derivative on `U`. -/
theorem upwind1DRhs_eq_neg_mul_mls1DLinearDeriv (a : ℝ) (x w u : ι → ℝ) (U : Finset ι) (i : ι) :
    upwind1DRhs a x w u U i = -a * mls1DLinearDeriv x w u U i := by
  rw [upwind1DRhs_def, mls1DLinearDeriv_def]
  have hterm : ∀ k ∈ U,
      mls1DLinearCoeff x w U i k * (u k - u i) =
        (w k * (x k - x i) * (u k - u i)) / mls1DLinearDenom x w U i := fun k _ ↦ by
    rw [mls1DLinearCoeff_def]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  ring

/-- `upwind1DRhs` vanishes identically on constant states. -/
theorem upwind1DRhs_const (a c : ℝ) (x w : ι → ℝ) (U : Finset ι) (i : ι) :
    upwind1DRhs a x w (fun _ ↦ c) U i = 0 := by
  simp [upwind1DRhs_def]

/-- Exact spatial advection `-a * c₁` on any 1D affine profile `u(x) = c₀ + c₁ * x`. -/
theorem upwind1DRhs_affine_exact {x w : ι → ℝ} {U : Finset ι} {i : ι}
    (hden : mls1DLinearDenom x w U i ≠ 0) (a c₀ c₁ : ℝ) :
    upwind1DRhs a x w (fun k ↦ c₀ + c₁ * x k) U i = -a * c₁ := by
  rw [upwind1DRhs_eq_neg_mul_mls1DLinearDeriv, mls1DLinearDeriv_affine hden c₀ c₁]

/-- Forward Euler time step `u_i^{n+1} = u_i^n + Δt · rhs_i` for the 1D upwind scheme. -/
noncomputable def upwind1DEulerStep (a dt : ℝ) (x w u : ι → ℝ) (U : Finset ι) (i : ι) : ℝ :=
  u i + dt * upwind1DRhs a x w u U i

/-- Definitional formula for `upwind1DEulerStep`. -/
theorem upwind1DEulerStep_def (a dt : ℝ) (x w u : ι → ℝ) (U : Finset ι) (i : ι) :
    upwind1DEulerStep a dt x w u U i = u i + dt * upwind1DRhs a x w u U i := rfl

/-- `upwind1DEulerStep` preserves constant states. -/
theorem upwind1DEulerStep_const (a dt c : ℝ) (x w : ι → ℝ) (U : Finset ι) (i : ι) :
    upwind1DEulerStep a dt x w (fun _ ↦ c) U i = c := by
  simp [upwind1DEulerStep_def, upwind1DRhs_const]

/-- 1D upwind CFL condition (`eq:1DCFLCondition`, `main.tex:115`). -/
def SatisfiesCFL1D (a dt : ℝ) (x w : ι → ℝ) (U : Finset ι) (i : ι) : Prop :=
  0 ≤ 1 + a * dt * (∑ k ∈ U, w k * (x k - x i)) / mls1DLinearDenom x w U i

/-- Definitional characterization of `SatisfiesCFL1D`. -/
theorem satisfiesCFL1D_def (a dt : ℝ) (x w : ι → ℝ) (U : Finset ι) (i : ι) :
    SatisfiesCFL1D a dt x w U i ↔
      0 ≤ 1 + a * dt * (∑ k ∈ U, w k * (x k - x i)) / mls1DLinearDenom x w U i := Iff.rfl

/-- Convex-combination decomposition of `upwind1DEulerStep`: writes `u_i^{n+1}` as
`c₀ * u_i + ∑_{k ∈ U} c_k * u_k` with weights summing to `1`. -/
theorem upwind1DEulerStep_eq_convex_sum (a dt : ℝ) (x w u : ι → ℝ) (U : Finset ι) (i : ι) :
    upwind1DEulerStep a dt x w u U i =
      (1 + a * dt * (∑ k ∈ U, w k * (x k - x i)) / mls1DLinearDenom x w U i) * u i +
        ∑ k ∈ U, (-a * dt * w k * (x k - x i) / mls1DLinearDenom x w U i) * u k ∧
    (1 + a * dt * (∑ k ∈ U, w k * (x k - x i)) / mls1DLinearDenom x w U i) +
      ∑ k ∈ U, (-a * dt * w k * (x k - x i) / mls1DLinearDenom x w U i) = 1 := by
  set D := mls1DLinearDenom x w U i
  have hsum_coeff :
      ∑ k ∈ U, (-a * dt * w k * (x k - x i) / D) =
        -a * dt * (∑ k ∈ U, w k * (x k - x i)) / D := by
    rw [← Finset.sum_div, Finset.mul_sum]
    refine congrArg (· / D) (Finset.sum_congr rfl fun k _ ↦ by ring)
  constructor
  · rw [upwind1DEulerStep_def, upwind1DRhs_def]
    have hsplit :
        dt * (-a * ∑ k ∈ U, w k * (x k - x i) * (u k - u i)) / D =
          (∑ k ∈ U, (-a * dt * w k * (x k - x i) / D) * u k) -
            (∑ k ∈ U, (-a * dt * w k * (x k - x i) / D)) * u i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hdiv_assoc :
        u i + dt * (-a * (∑ k ∈ U, w k * (x k - x i) * (u k - u i)) / D) =
          u i + dt * (-a * ∑ k ∈ U, w k * (x k - x i) * (u k - u i)) / D := by
      ring
    rw [hdiv_assoc, hsplit, hsum_coeff]
    ring
  · rw [hsum_coeff]
    ring

/-- **1D Discrete Maximum Principle (`main.tex:114-116`)**: under `IsUpwindStencil1D`, nonnegative
time step `0 ≤ dt`, nonnegative weights, `0 < mls1DLinearDenom`, and `SatisfiesCFL1D`, the
forward Euler update stays within `[u_min, u_max]`. -/
theorem upwind1DEulerStep_dmp {a dt u_min u_max : ℝ} {x w u : ι → ℝ} {U : Finset ι} {i : ι}
    (hupw : IsUpwindStencil1D a x U i) (hdt : 0 ≤ dt) (hw : ∀ k ∈ U, 0 ≤ w k)
    (hden : 0 < mls1DLinearDenom x w U i) (hcfl : SatisfiesCFL1D a dt x w U i)
    (hmin_i : u_min ≤ u i) (hmin_U : ∀ k ∈ U, u_min ≤ u k)
    (hmax_i : u i ≤ u_max) (hmax_U : ∀ k ∈ U, u k ≤ u_max) :
    u_min ≤ upwind1DEulerStep a dt x w u U i ∧ upwind1DEulerStep a dt x w u U i ≤ u_max := by
  obtain ⟨hexp, hsum1⟩ := upwind1DEulerStep_eq_convex_sum a dt x w u U i
  set D := mls1DLinearDenom x w U i
  set c₀ := 1 + a * dt * (∑ k ∈ U, w k * (x k - x i)) / D
  set c : ι → ℝ := fun k ↦ -a * dt * w k * (x k - x i) / D
  have hc₀ : 0 ≤ c₀ := hcfl
  have hc : ∀ k ∈ U, 0 ≤ c k := fun k hk ↦ by
    have h1 : 0 ≤ -(a * (x k - x i)) := neg_nonneg.mpr (hupw k hk)
    have hnum : 0 ≤ -a * dt * w k * (x k - x i) := by
      have : -a * dt * w k * (x k - x i) = -(a * (x k - x i)) * dt * w k := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg h1 hdt) (hw k hk)
    exact div_nonneg hnum hden.le
  constructor
  · calc
      u_min = (c₀ + ∑ k ∈ U, c k) * u_min := by rw [hsum1, one_mul]
      _ = c₀ * u_min + ∑ k ∈ U, c k * u_min := by rw [← Finset.sum_mul, ← add_mul]
      _ ≤ c₀ * u i + ∑ k ∈ U, c k * u k :=
        add_le_add (mul_le_mul_of_nonneg_left hmin_i hc₀)
          (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hmin_U k hk) (hc k hk))
      _ = upwind1DEulerStep a dt x w u U i := hexp.symm
  · calc
      upwind1DEulerStep a dt x w u U i = c₀ * u i + ∑ k ∈ U, c k * u k := hexp
      _ ≤ c₀ * u_max + ∑ k ∈ U, c k * u_max :=
        add_le_add (mul_le_mul_of_nonneg_left hmax_i hc₀)
          (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hmax_U k hk) (hc k hk))
      _ = (c₀ + ∑ k ∈ U, c k) * u_max := by rw [← Finset.sum_mul, ← add_mul]
      _ = u_max := by rw [hsum1, one_mul]

/-- **1D Positivity Preservation (`main.tex:114-116`)**: if nodal values are nonnegative on
`{i} ∪ U`, then `upwind1DEulerStep` is nonnegative under `SatisfiesCFL1D`. -/
theorem upwind1DEulerStep_nonneg {a dt : ℝ} {x w u : ι → ℝ} {U : Finset ι} {i : ι}
    (hupw : IsUpwindStencil1D a x U i) (hdt : 0 ≤ dt) (hw : ∀ k ∈ U, 0 ≤ w k)
    (hden : 0 < mls1DLinearDenom x w U i) (hcfl : SatisfiesCFL1D a dt x w U i)
    (hu_i : 0 ≤ u i) (hu_U : ∀ k ∈ U, 0 ≤ u k) :
    0 ≤ upwind1DEulerStep a dt x w u U i := by
  have hmax_i : u i ≤ u i + ∑ k ∈ U, u k := le_add_of_nonneg_right (Finset.sum_nonneg hu_U)
  have hmax_U : ∀ k ∈ U, u k ≤ u i + ∑ j ∈ U, u j := fun k hk ↦ by
    have hle : u k ≤ ∑ j ∈ U, u j := Finset.single_le_sum hu_U hk
    linarith
  exact (upwind1DEulerStep_dmp (u_min := 0) (u_max := u i + ∑ k ∈ U, u k)
    hupw hdt hw hden hcfl hu_i hu_U hmax_i hmax_U).1

end FirstOrder1D

/-! ### 2. Two-Dimensional Rotated Frame and Flux Splitting (`section:FirstOrder2D`) -/

section FirstOrder2D

/-- Unit normal vector `\hat{n}_{ij} = (cos θ, sin θ)` (`main.tex:242`). -/
noncomputable def normalVec2D (θ : ℝ) : ℝ × ℝ :=
  (Real.cos θ, Real.sin θ)

/-- Definitional formula for `normalVec2D`. -/
theorem normalVec2D_def (θ : ℝ) : normalVec2D θ = (Real.cos θ, Real.sin θ) := rfl

/-- Unit tangent vector `\hat{s}_{ij} = (-sin θ, cos θ)` (`main.tex:242`). -/
noncomputable def tangentVec2D (θ : ℝ) : ℝ × ℝ :=
  (-Real.sin θ, Real.cos θ)

/-- Definitional formula for `tangentVec2D`. -/
theorem tangentVec2D_def (θ : ℝ) : tangentVec2D θ = (-Real.sin θ, Real.cos θ) := rfl

/-- `normalVec2D θ` has Euclidean norm squared `1`. -/
theorem normalVec2D_norm_sq (θ : ℝ) : (normalVec2D θ).1 ^ 2 + (normalVec2D θ).2 ^ 2 = 1 := by
  rw [normalVec2D_def]
  exact Real.cos_sq_add_sin_sq θ

/-- `tangentVec2D θ` has Euclidean norm squared `1`. -/
theorem tangentVec2D_norm_sq (θ : ℝ) : (tangentVec2D θ).1 ^ 2 + (tangentVec2D θ).2 ^ 2 = 1 := by
  rw [tangentVec2D_def]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- `normalVec2D θ` and `tangentVec2D θ` are orthogonal. -/
theorem normalVec2D_dot_tangentVec2D (θ : ℝ) :
    (normalVec2D θ).1 * (tangentVec2D θ).1 + (normalVec2D θ).2 * (tangentVec2D θ).2 = 0 := by
  rw [normalVec2D_def, tangentVec2D_def]
  ring

/-- Normal velocity component `\vec{a} · \hat{n}_{ij} = a_x cos θ + a_y sin θ`
(`eq:PraveenVelRotation`). -/
noncomputable def rotatedVelNormal (ax ay θ : ℝ) : ℝ :=
  ax * Real.cos θ + ay * Real.sin θ

/-- Definitional formula for `rotatedVelNormal`. -/
theorem rotatedVelNormal_def (ax ay θ : ℝ) :
    rotatedVelNormal ax ay θ = ax * Real.cos θ + ay * Real.sin θ := rfl

/-- Tangential velocity component `\vec{a} · \hat{s}_{ij} = -a_x sin θ + a_y cos θ`
(`eq:PraveenVelRotation`). -/
noncomputable def rotatedVelTangent (ax ay θ : ℝ) : ℝ :=
  -ax * Real.sin θ + ay * Real.cos θ

/-- Definitional formula for `rotatedVelTangent`. -/
theorem rotatedVelTangent_def (ax ay θ : ℝ) :
    rotatedVelTangent ax ay θ = -ax * Real.sin θ + ay * Real.cos θ := rfl

/-- Reconstruction of `a_x` from normal and tangential components (`eq:PraveenVelRotation`). -/
theorem rotatedVel_reconstruct_x (ax ay θ : ℝ) :
    rotatedVelNormal ax ay θ * Real.cos θ - rotatedVelTangent ax ay θ * Real.sin θ = ax := by
  rw [rotatedVelNormal_def, rotatedVelTangent_def]
  have h := Real.cos_sq_add_sin_sq θ
  calc
    (ax * Real.cos θ + ay * Real.sin θ) * Real.cos θ -
        (-ax * Real.sin θ + ay * Real.cos θ) * Real.sin θ
      = ax * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = ax * 1 := by rw [h]
    _ = ax := mul_one ax

/-- Reconstruction of `a_y` from normal and tangential components (`eq:PraveenVelRotation`). -/
theorem rotatedVel_reconstruct_y (ax ay θ : ℝ) :
    rotatedVelNormal ax ay θ * Real.sin θ + rotatedVelTangent ax ay θ * Real.cos θ = ay := by
  rw [rotatedVelNormal_def, rotatedVelTangent_def]
  have h := Real.cos_sq_add_sin_sq θ
  calc
    (ax * Real.cos θ + ay * Real.sin θ) * Real.sin θ +
        (-ax * Real.sin θ + ay * Real.cos θ) * Real.cos θ
      = ay * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = ay * 1 := by rw [h]
    _ = ay := mul_one ay

/-- Rotated MLS weight `\bar{\alpha}_{ij} = \alpha_{ij} \cos \theta + \beta_{ij} \sin \theta`
(`eq:PraveenCoeffRotation`). -/
noncomputable def rotAlpha (α β θ : ℝ) : ℝ :=
  α * Real.cos θ + β * Real.sin θ

/-- Definitional formula for `rotAlpha`. -/
theorem rotAlpha_def (α β θ : ℝ) : rotAlpha α β θ = α * Real.cos θ + β * Real.sin θ := rfl

/-- Rotated MLS weight `\bar{\beta}_{ij} = -\alpha_{ij} \sin \theta + \beta_{ij} \cos \theta`
(`eq:PraveenCoeffRotation`). -/
noncomputable def rotBeta (α β θ : ℝ) : ℝ :=
  -α * Real.sin θ + β * Real.cos θ

/-- Definitional formula for `rotBeta`. -/
theorem rotBeta_def (α β θ : ℝ) : rotBeta α β θ = -α * Real.sin θ + β * Real.cos θ := rfl

/-- Orthogonal invariance of the inner product under rotation by `θ`. -/
theorem rotCoeff_dot_rotatedVel (ax ay α β θ : ℝ) :
    rotAlpha α β θ * rotatedVelNormal ax ay θ + rotBeta α β θ * rotatedVelTangent ax ay θ =
      α * ax + β * ay := by
  rw [rotAlpha_def, rotBeta_def, rotatedVelNormal_def, rotatedVelTangent_def]
  have h := Real.cos_sq_add_sin_sq θ
  calc
    (α * Real.cos θ + β * Real.sin θ) * (ax * Real.cos θ + ay * Real.sin θ) +
        (-α * Real.sin θ + β * Real.cos θ) * (-ax * Real.sin θ + ay * Real.cos θ)
      = (α * ax + β * ay) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = (α * ax + β * ay) * 1 := by rw [h]
    _ = α * ax + β * ay := mul_one _

/-- **2D Rotated Divergence Identity (`eq:PraveenDivergence1` = `eq:PraveenDivergence2`)**:
equivalence of the Cartesian and edge-rotated midpoint divergence forms (`main.tex:239-260`). -/
theorem rotated_divergence_eq {ι : Type*} (ax ay : ℝ) (α β θ umid : ι → ℝ) (C : Finset ι)
    (ui : ℝ) :
    2 * ax * ∑ j ∈ C, α j * (umid j - ui) + 2 * ay * ∑ j ∈ C, β j * (umid j - ui) =
      2 * ∑ j ∈ C,
          rotAlpha (α j) (β j) (θ j) * rotatedVelNormal ax ay (θ j) * (umid j - ui) +
        2 * ∑ j ∈ C,
          rotBeta (α j) (β j) (θ j) * rotatedVelTangent ax ay (θ j) * (umid j - ui) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hid := rotCoeff_dot_rotatedVel ax ay (α j) (β j) (θ j)
  calc
    2 * ax * (α j * (umid j - ui)) + 2 * ay * (β j * (umid j - ui))
      = 2 * (α j * ax + β j * ay) * (umid j - ui) := by ring
    _ = 2 * (rotAlpha (α j) (β j) (θ j) * rotatedVelNormal ax ay (θ j) +
          rotBeta (α j) (β j) (θ j) * rotatedVelTangent ax ay (θ j)) * (umid j - ui) := by
        rw [hid]
    _ = 2 * (rotAlpha (α j) (β j) (θ j) * rotatedVelNormal ax ay (θ j) * (umid j - ui)) +
          2 * (rotBeta (α j) (β j) (θ j) * rotatedVelTangent ax ay (θ j) * (umid j - ui)) := by
        ring

/-- Upwind midpoint flux along the normal direction `\hat{n}_{ij}` (`eq:nFlux`). -/
noncomputable def normalMidpointFlux (an ui uj : ℝ) : ℝ :=
  ((an + |an|) / 2) * ui + ((an - |an|) / 2) * uj

/-- Definitional formula for `normalMidpointFlux`. -/
theorem normalMidpointFlux_def (an ui uj : ℝ) :
    normalMidpointFlux an ui uj = ((an + |an|) / 2) * ui + ((an - |an|) / 2) * uj := rfl

/-- Constant-state consistency of `normalMidpointFlux`. -/
theorem normalMidpointFlux_const (an u : ℝ) : normalMidpointFlux an u u = an * u := by
  rw [normalMidpointFlux_def]; ring

/-- Difference `normalMidpointFlux an ui uj - an * ui` in terms of `uj - ui`. -/
theorem normalMidpointFlux_sub_left (an ui uj : ℝ) :
    normalMidpointFlux an ui uj - an * ui = ((an - |an|) / 2) * (uj - ui) := by
  rw [normalMidpointFlux_def]; ring

/-- Diffusive midpoint flux along the tangential direction `\hat{s}_{ij}` (repaired `eq:sFlux`,
including the `(u_j - u_i)` factor in the numerical diffusion term). -/
noncomputable def tangentMidpointFlux (as rbeta ui uj : ℝ) : ℝ :=
  as * ((ui + uj) / 2) - Real.sign rbeta * (|as| / 2) * (uj - ui)

/-- Definitional formula for `tangentMidpointFlux`. -/
theorem tangentMidpointFlux_def (as rbeta ui uj : ℝ) :
    tangentMidpointFlux as rbeta ui uj =
      as * ((ui + uj) / 2) - Real.sign rbeta * (|as| / 2) * (uj - ui) := rfl

/-- Constant-state consistency of `tangentMidpointFlux`. -/
theorem tangentMidpointFlux_const (as rbeta u : ℝ) :
    tangentMidpointFlux as rbeta u u = as * u := by
  rw [tangentMidpointFlux_def]; ring

/-- Algebraic identity `rbeta * Real.sign rbeta = |rbeta|`. -/
private theorem mul_sign_eq_abs (r : ℝ) : r * Real.sign r = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr]; ring

/-- Tangential flux residual `rbeta * (tangentMidpointFlux as rbeta ui uj - as * ui)`. -/
theorem rotBeta_mul_tangentMidpointFlux_sub_left (as rbeta ui uj : ℝ) :
    rbeta * (tangentMidpointFlux as rbeta ui uj - as * ui) =
      ((rbeta * as - |rbeta * as|) / 2) * (uj - ui) := by
  rw [tangentMidpointFlux_def, abs_mul, ← mul_sign_eq_abs rbeta]
  ring

end FirstOrder2D

/-! ### 3. Two-Dimensional Chandrashekar Positivity-Preserving Scheme (`main.tex:266-268`) -/

section Chandrashekar2D

variable {ι : Type*}

/-- Nonnegative off-diagonal coupling coefficient in the 2D Chandrashekar scheme
(`main.tex:266`). -/
noncomputable def chandrashekar2DCoeff (ax ay α β θ : ℝ) : ℝ :=
  -(rotAlpha α β θ * (rotatedVelNormal ax ay θ - |rotatedVelNormal ax ay θ|) +
    (rotBeta α β θ * rotatedVelTangent ax ay θ - |rotBeta α β θ * rotatedVelTangent ax ay θ|))

/-- Definitional formula for `chandrashekar2DCoeff`. -/
theorem chandrashekar2DCoeff_def (ax ay α β θ : ℝ) :
    chandrashekar2DCoeff ax ay α β θ =
      -(rotAlpha α β θ * (rotatedVelNormal ax ay θ - |rotatedVelNormal ax ay θ|) +
        (rotBeta α β θ * rotatedVelTangent ax ay θ -
          |rotBeta α β θ * rotatedVelTangent ax ay θ|)) := rfl

/-- `chandrashekar2DCoeff` is nonnegative whenever `0 ≤ rotAlpha α β θ`. -/
theorem chandrashekar2DCoeff_nonneg {ax ay α β θ : ℝ} (halpha : 0 ≤ rotAlpha α β θ) :
    0 ≤ chandrashekar2DCoeff ax ay α β θ := by
  rw [chandrashekar2DCoeff_def, neg_nonneg]
  have h1 : rotAlpha α β θ * (rotatedVelNormal ax ay θ - |rotatedVelNormal ax ay θ|) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos halpha (sub_nonpos.mpr (le_abs_self _))
  have h2 : rotBeta α β θ * rotatedVelTangent ax ay θ -
      |rotBeta α β θ * rotatedVelTangent ax ay θ| ≤ 0 :=
    sub_nonpos.mpr (le_abs_self _)
  linarith

/-- Semi-discrete 2D Chandrashekar positivity-preserving right-hand side (`main.tex:266`). -/
noncomputable def chandrashekar2DRhs (ax ay : ℝ) (α β θ u : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  -∑ j ∈ C,
    (rotAlpha (α j) (β j) (θ j) *
        (rotatedVelNormal ax ay (θ j) - |rotatedVelNormal ax ay (θ j)|) +
      (rotBeta (α j) (β j) (θ j) * rotatedVelTangent ax ay (θ j) -
        |rotBeta (α j) (β j) (θ j) * rotatedVelTangent ax ay (θ j)|)) * (u j - u i)

/-- Definitional formula for `chandrashekar2DRhs`. -/
theorem chandrashekar2DRhs_def (ax ay : ℝ) (α β θ u : ι → ℝ) (C : Finset ι) (i : ι) :
    chandrashekar2DRhs ax ay α β θ u C i =
      -∑ j ∈ C,
        (rotAlpha (α j) (β j) (θ j) *
            (rotatedVelNormal ax ay (θ j) - |rotatedVelNormal ax ay (θ j)|) +
          (rotBeta (α j) (β j) (θ j) * rotatedVelTangent ax ay (θ j) -
            |rotBeta (α j) (β j) (θ j) * rotatedVelTangent ax ay (θ j)|)) * (u j - u i) := rfl

/-- Expresses `chandrashekar2DRhs` in terms of `chandrashekar2DCoeff`. -/
theorem chandrashekar2DRhs_eq_sum_coeff (ax ay : ℝ) (α β θ u : ι → ℝ) (C : Finset ι) (i : ι) :
    chandrashekar2DRhs ax ay α β θ u C i =
      ∑ j ∈ C, chandrashekar2DCoeff ax ay (α j) (β j) (θ j) * (u j - u i) := by
  rw [chandrashekar2DRhs_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [chandrashekar2DCoeff_def]
  ring

/-- `chandrashekar2DRhs` vanishes identically on constant states. -/
theorem chandrashekar2DRhs_const (ax ay c : ℝ) (α β θ : ι → ℝ) (C : Finset ι) (i : ι) :
    chandrashekar2DRhs ax ay α β θ (fun _ ↦ c) C i = 0 := by
  simp [chandrashekar2DRhs_def]

/-- Positivity of the off-diagonal coefficient of `(u j - u i)` in `chandrashekar2DRhs`
whenever `0 ≤ rotAlpha (α j) (β j) (θ j)`. -/
theorem chandrashekar2DRhs_offdiag_nonneg {ax ay α β θ : ℝ} (halpha : 0 ≤ rotAlpha α β θ) :
    0 ≤ -(rotAlpha α β θ * (rotatedVelNormal ax ay θ - |rotatedVelNormal ax ay θ|) +
      (rotBeta α β θ * rotatedVelTangent ax ay θ -
        |rotBeta α β θ * rotatedVelTangent ax ay θ|)) :=
  chandrashekar2DCoeff_nonneg halpha

/-- **Flux-divergence equivalence (`main.tex:260-266`)**: `chandrashekar2DRhs` equals `-2` times
the rotated divergence built from `normalMidpointFlux` and `tangentMidpointFlux`. -/
theorem chandrashekar2DRhs_eq_flux_divergence (ax ay : ℝ) (α β θ u : ι → ℝ) (C : Finset ι)
    (i : ι) :
    chandrashekar2DRhs ax ay α β θ u C i =
      -2 * ∑ j ∈ C,
        (rotAlpha (α j) (β j) (θ j) *
            (normalMidpointFlux (rotatedVelNormal ax ay (θ j)) (u i) (u j) -
              rotatedVelNormal ax ay (θ j) * u i) +
          rotBeta (α j) (β j) (θ j) *
            (tangentMidpointFlux (rotatedVelTangent ax ay (θ j))
              (rotBeta (α j) (β j) (θ j)) (u i) (u j) -
              rotatedVelTangent ax ay (θ j) * u i)) := by
  rw [chandrashekar2DRhs_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [normalMidpointFlux_sub_left, rotBeta_mul_tangentMidpointFlux_sub_left]
  ring

/-- 2D Chandrashekar forward-Euler CFL condition (`main.tex:267`). -/
def SatisfiesCFL2D (ax ay dt : ℝ) (α β θ : ι → ℝ) (C : Finset ι) : Prop :=
  0 ≤ 1 - dt * ∑ j ∈ C, chandrashekar2DCoeff ax ay (α j) (β j) (θ j)

/-- Definitional characterization of `SatisfiesCFL2D`. -/
theorem satisfiesCFL2D_def (ax ay dt : ℝ) (α β θ : ι → ℝ) (C : Finset ι) :
    SatisfiesCFL2D ax ay dt α β θ C ↔
      0 ≤ 1 - dt * ∑ j ∈ C, chandrashekar2DCoeff ax ay (α j) (β j) (θ j) := Iff.rfl

/-- Forward Euler time step `u_i^{n+1} = u_i^n + Δt · rhs_i` for the 2D Chandrashekar scheme. -/
noncomputable def chandrashekar2DEulerStep (ax ay dt : ℝ) (α β θ u : ι → ℝ) (C : Finset ι)
    (i : ι) : ℝ :=
  u i + dt * chandrashekar2DRhs ax ay α β θ u C i

/-- Definitional formula for `chandrashekar2DEulerStep`. -/
theorem chandrashekar2DEulerStep_def (ax ay dt : ℝ) (α β θ u : ι → ℝ) (C : Finset ι) (i : ι) :
    chandrashekar2DEulerStep ax ay dt α β θ u C i =
      u i + dt * chandrashekar2DRhs ax ay α β θ u C i := rfl

/-- Convex-combination decomposition of `chandrashekar2DEulerStep`. -/
theorem chandrashekar2DEulerStep_eq_convex_sum (ax ay dt : ℝ) (α β θ u : ι → ℝ) (C : Finset ι)
    (i : ι) :
    chandrashekar2DEulerStep ax ay dt α β θ u C i =
      (1 - dt * ∑ j ∈ C, chandrashekar2DCoeff ax ay (α j) (β j) (θ j)) * u i +
        ∑ j ∈ C, (dt * chandrashekar2DCoeff ax ay (α j) (β j) (θ j)) * u j ∧
    (1 - dt * ∑ j ∈ C, chandrashekar2DCoeff ax ay (α j) (β j) (θ j)) +
      ∑ j ∈ C, (dt * chandrashekar2DCoeff ax ay (α j) (β j) (θ j)) = 1 := by
  rw [chandrashekar2DEulerStep_def, chandrashekar2DRhs_eq_sum_coeff]
  have hsum_coeff :
      ∑ j ∈ C, dt * chandrashekar2DCoeff ax ay (α j) (β j) (θ j) =
        dt * ∑ j ∈ C, chandrashekar2DCoeff ax ay (α j) (β j) (θ j) := by
    rw [← Finset.mul_sum]
  constructor
  · have hsplit :
        dt * ∑ j ∈ C, chandrashekar2DCoeff ax ay (α j) (β j) (θ j) * (u j - u i) =
          (∑ j ∈ C, (dt * chandrashekar2DCoeff ax ay (α j) (β j) (θ j)) * u j) -
            (∑ j ∈ C, dt * chandrashekar2DCoeff ax ay (α j) (β j) (θ j)) * u i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hsum_coeff]
    ring
  · rw [hsum_coeff]
    ring

/-- **2D Discrete Maximum Principle (`main.tex:266-267`)**: under nonnegativity of the rotated
normal weights `rotAlpha`, `0 ≤ dt`, and `SatisfiesCFL2D`, the 2D Chandrashekar forward Euler
step preserves nodal bounds `[u_min, u_max]`. -/
theorem chandrashekar2DEulerStep_dmp {ax ay dt u_min u_max : ℝ} {α β θ u : ι → ℝ}
    {C : Finset ι} {i : ι}
    (halpha : ∀ j ∈ C, 0 ≤ rotAlpha (α j) (β j) (θ j)) (hdt : 0 ≤ dt)
    (hcfl : SatisfiesCFL2D ax ay dt α β θ C)
    (hmin_i : u_min ≤ u i) (hmin_C : ∀ j ∈ C, u_min ≤ u j)
    (hmax_i : u i ≤ u_max) (hmax_C : ∀ j ∈ C, u j ≤ u_max) :
    u_min ≤ chandrashekar2DEulerStep ax ay dt α β θ u C i ∧
      chandrashekar2DEulerStep ax ay dt α β θ u C i ≤ u_max := by
  obtain ⟨hexp, hsum1⟩ := chandrashekar2DEulerStep_eq_convex_sum ax ay dt α β θ u C i
  set c₀ := 1 - dt * ∑ j ∈ C, chandrashekar2DCoeff ax ay (α j) (β j) (θ j)
  set c : ι → ℝ := fun j ↦ dt * chandrashekar2DCoeff ax ay (α j) (β j) (θ j)
  have hc₀ : 0 ≤ c₀ := hcfl
  have hc : ∀ j ∈ C, 0 ≤ c j := fun j hj ↦
    mul_nonneg hdt (chandrashekar2DCoeff_nonneg (halpha j hj))
  constructor
  · calc
      u_min = (c₀ + ∑ j ∈ C, c j) * u_min := by rw [hsum1, one_mul]
      _ = c₀ * u_min + ∑ j ∈ C, c j * u_min := by rw [add_mul, Finset.sum_mul]
      _ ≤ c₀ * u i + ∑ j ∈ C, c j * u j :=
        add_le_add (mul_le_mul_of_nonneg_left hmin_i hc₀)
          (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmin_C j hj) (hc j hj))
      _ = chandrashekar2DEulerStep ax ay dt α β θ u C i := hexp.symm
  · calc
      chandrashekar2DEulerStep ax ay dt α β θ u C i = c₀ * u i + ∑ j ∈ C, c j * u j := hexp
      _ ≤ c₀ * u_max + ∑ j ∈ C, c j * u_max :=
        add_le_add (mul_le_mul_of_nonneg_left hmax_i hc₀)
          (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmax_C j hj) (hc j hj))
      _ = (c₀ + ∑ j ∈ C, c j) * u_max := by rw [add_mul, Finset.sum_mul]
      _ = u_max := by rw [hsum1, one_mul]

/-- **2D Positivity Preservation (`main.tex:266-267`)**: if nodal values are nonnegative on
`{i} ∪ C`, then `chandrashekar2DEulerStep` is nonnegative under `SatisfiesCFL2D`. -/
theorem chandrashekar2DEulerStep_nonneg {ax ay dt : ℝ} {α β θ u : ι → ℝ}
    {C : Finset ι} {i : ι}
    (halpha : ∀ j ∈ C, 0 ≤ rotAlpha (α j) (β j) (θ j)) (hdt : 0 ≤ dt)
    (hcfl : SatisfiesCFL2D ax ay dt α β θ C)
    (hu_i : 0 ≤ u i) (hu_C : ∀ j ∈ C, 0 ≤ u j) :
    0 ≤ chandrashekar2DEulerStep ax ay dt α β θ u C i := by
  have hmax_i : u i ≤ u i + ∑ j ∈ C, u j := le_add_of_nonneg_right (Finset.sum_nonneg hu_C)
  have hmax_C : ∀ j ∈ C, u j ≤ u i + ∑ k ∈ C, u k := fun j hj ↦ by
    have hle : u j ≤ ∑ k ∈ C, u k := Finset.single_le_sum hu_C hj
    linarith
  exact (chandrashekar2DEulerStep_dmp (u_min := 0) (u_max := u i + ∑ j ∈ C, u j)
    halpha hdt hcfl hu_i hu_C hmax_i hmax_C).1

end Chandrashekar2D

end Papers.arxiv_2504_05942
