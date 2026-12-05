module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, Ronojoy Adhikari,
   "Elastohydrodynamic instabilities of a soft robotic arm in a viscous fluid", arXiv:2510.18125
   (v2), https://arxiv.org/abs/2510.18125, DOI: https://doi.org/10.1103/c914-x8r2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18125.Kinematics
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Euler-Bernoulli Beam and Inextensible Filament Asymptotic Limits

Formalization of Section VIII (Eqs. (38)--(44)) and the corresponding dispersion-relation limits
(Section VI, Eqs. (30)--(34)) of Mohamed Warda and Ronojoy Adhikari,
*Elastohydrodynamic instabilities of a soft robotic arm in a viscous fluid*,
`arXiv:2510.18125v2` (`DOI: 10.1103/c914-x8r2`).

## Main declarations

* `Papers.arxiv_2510_18125.compressionFactor`,
  `Papers.arxiv_2510_18125.compressionFactor_pos`,
  `Papers.arxiv_2510_18125.compressionFactor_le_one`,
  `Papers.arxiv_2510_18125.axial_strain_eq_compressionFactor`,
  `Papers.arxiv_2510_18125.effective_bending_stiffness_ge`,
  `Papers.arxiv_2510_18125.effective_bending_stiffness_lt`,
  `Papers.arxiv_2510_18125.effective_bending_stiffness_strictMono`.
* `Papers.arxiv_2510_18125.IsRapidAngularRelaxation`,
  `Papers.arxiv_2510_18125.IsLongitudinalPDE`,
  `Papers.arxiv_2510_18125.IsTransverseDeflectionPDE`,
  `Papers.arxiv_2510_18125.rapid_relaxation_deriv`,
  `Papers.arxiv_2510_18125.rapid_relaxation_deflection_eq`,
  `Papers.arxiv_2510_18125.rapid_relaxation_deflection_of_deriv`,
  `Papers.arxiv_2510_18125.rapid_relaxation_shear_eq`,
  `Papers.arxiv_2510_18125.tendsto_rapid_relaxation_shear`.
* `Papers.arxiv_2510_18125.tendsto_shear_stiffness_ratio`,
  `Papers.arxiv_2510_18125.tendsto_effective_bending_coeff`,
  `Papers.arxiv_2510_18125.tendsto_deflection_rhs_extensibleBeam`,
  `Papers.arxiv_2510_18125.unshearable_deriv_relations`,
  `Papers.arxiv_2510_18125.extensible_euler_bernoulli_pde`,
  `Papers.arxiv_2510_18125.extensible_euler_bernoulli_system`,
  `Papers.arxiv_2510_18125.extensible_euler_bernoulli_bc`.
* `Papers.arxiv_2510_18125.tendsto_compressionFactor_inextensible`,
  `Papers.arxiv_2510_18125.inextensible_filament_pde`,
  `Papers.arxiv_2510_18125.tendsto_extensibleBeam_rhs_inextensible`.
* `Papers.arxiv_2510_18125.cosseratDispersionPoly`,
  `Papers.arxiv_2510_18125.dimCosseratDispersionPoly`,
  `Papers.arxiv_2510_18125.extensibleBeamDispersionPoly`,
  `Papers.arxiv_2510_18125.inextensibleFilamentDispersionPoly`,
  `Papers.arxiv_2510_18125.tendsto_cosseratDispersion_extensibleBeam_along`,
  `Papers.arxiv_2510_18125.tendsto_cosseratDispersion_extensibleBeam`,
  `Papers.arxiv_2510_18125.tendsto_dimCosseratParams_extensibleBeam`,
  `Papers.arxiv_2510_18125.tendsto_extensibleBeamDispersion_inextensibleFilament`.

## Source correspondence

* `manuscript.tex` (`arXiv:2510.18125v2`):
  - Section V (Eqs. (18)--(19), (21), (23)): `compressionFactor`,
    `axial_strain_eq_compressionFactor`, `IsLongitudinalPDE`, `IsTransverseDeflectionPDE`.
  - Section VI (Eqs. (30), (32)--(34)): `cosseratDispersionPoly`,
    `dimCosseratDispersionPoly`, `dimCosseratDispersionPoly_eq_cosseratDispersionPoly`.
  - Section VIII (Eqs. (38)--(44)): `IsRapidAngularRelaxation`,
    `rapid_relaxation_deriv`, `rapid_relaxation_deflection_eq`,
    `rapid_relaxation_shear_eq`, `tendsto_rapid_relaxation_shear`,
    `tendsto_shear_stiffness_ratio`, `tendsto_deflection_rhs_extensibleBeam`,
    `extensible_euler_bernoulli_pde`, `extensible_euler_bernoulli_system`,
    `effective_bending_stiffness_ge`, `effective_bending_stiffness_lt`,
    `effective_bending_stiffness_strictMono`, `tendsto_compressionFactor_inextensible`,
    `inextensible_filament_pde`, `tendsto_extensibleBeam_rhs_inextensible`,
    `extensible_euler_bernoulli_bc`, `tendsto_cosseratDispersion_extensibleBeam_along`,
    `tendsto_cosseratDispersion_extensibleBeam`, `tendsto_dimCosseratParams_extensibleBeam`,
    `tendsto_extensibleBeamDispersion_inextensibleFilament`.
-/

public section

namespace Papers.arxiv_2510_18125

open Filter Topology

/-! ### Section 1: Pre-Stressed Compression Factor and Rapid Angular Relaxation -/

/-- Pre-stressed axial compression factor $\nu = 1 - \mathcal{F}/k_1$ due to the applied follower
force (Eq. (19)). -/
noncomputable def compressionFactor (k₁ F : ℝ) : ℝ :=
  1 - F / k₁

theorem compressionFactor_def :
    compressionFactor = fun k₁ F ↦ 1 - F / k₁ := by rfl

@[simp]
theorem compressionFactor_apply (k₁ F : ℝ) :
    compressionFactor k₁ F = 1 - F / k₁ := by rfl

/-- Under $0 < k_1$ and $\mathcal{F} < k_1$, the pre-stressed compression factor satisfies
$\nu > 0$. -/
theorem compressionFactor_pos (k₁ F : ℝ) (hk₁ : 0 < k₁) (hFk₁ : F < k₁) :
    0 < compressionFactor k₁ F := by
  rw [compressionFactor_apply, sub_pos, div_lt_one hk₁]
  exact hFk₁

/-- Under $0 < k_1$ and $0 \leq \mathcal{F}$, axial compression bounds $\nu \leq 1$. -/
theorem compressionFactor_le_one (k₁ F : ℝ) (hk₁ : 0 < k₁) (hF0 : 0 ≤ F) :
    compressionFactor k₁ F ≤ 1 := by
  rw [compressionFactor_apply, sub_le_self_iff]
  exact div_nonneg hF0 (le_of_lt hk₁)

/-- Under $0 < k_1$ and $0 < \mathcal{F}$, axial compression strictly shrinks $\nu < 1$. -/
theorem compressionFactor_lt_one (k₁ F : ℝ) (hk₁ : 0 < k₁) (hF0 : 0 < F) :
    compressionFactor k₁ F < 1 := by
  rw [compressionFactor_apply, sub_lt_self_iff]
  exact div_pos hF0 hk₁

/-- Under the linear constitutive law $\Sigma = K(E - \bar{E})$, matching the terminal follower
stress $\Sigma = (-\mathcal{F}, 0, 0)$ uniquely selects the uniform compression deformation
$E = (\nu, 0, 0)$ with $\nu = 1 - \mathcal{F}/k_1$ (Eqs. (18)--(19)). -/
theorem axial_strain_eq_compressionFactor (P : RodConstitutiveParams) (F : ℝ)
    (E : Fin 3 → ℝ) (hstress : stressLaw P E = followerStress F) :
    E 0 = compressionFactor P.k₁ F ∧ E 1 = 0 ∧ E 2 = 0 := by
  have h0 : stressLaw P E 0 = followerStress F 0 := congr_fun hstress 0
  have h1 : stressLaw P E 1 = followerStress F 1 := congr_fun hstress 1
  have h2 : stressLaw P E 2 = followerStress F 2 := congr_fun hstress 2
  rw [stressLaw_zero, followerStress_zero] at h0
  rw [stressLaw_one, followerStress_one] at h1
  rw [stressLaw_two, followerStress_two] at h2
  have hk₁ : P.k₁ ≠ 0 := ne_of_gt P.hk₁
  have hk₂ : P.k₂ ≠ 0 := ne_of_gt P.hk₂
  have hk₃ : P.k₃ ≠ 0 := ne_of_gt P.hk₃
  refine ⟨?_, (mul_eq_zero.mp h1).resolve_left hk₂, (mul_eq_zero.mp h2).resolve_left hk₃⟩
  rw [compressionFactor_apply]
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ hk₁
  have hlin : P.k₁ * (E 0 - (1 - F / P.k₁)) = P.k₁ * (E 0 - 1) - (-F) := by
    field_simp [hk₁]
    ring
  rw [hlin, h0, sub_self, mul_zero]

/-- Rapid angular relaxation equilibrium equation
$k_3 \partial_u^2 \theta^{(1)} + (k_2 \nu + \mathcal{F})(\partial_u y^{(1)} - \nu \theta^{(1)})
= 0$ obtained when $\gamma_3 \partial_t \theta^{(1)} \approx 0$ (Eq. (38)). -/
def IsRapidAngularRelaxation (P : RodConstitutiveParams) (F ν d2θ dy θ : ℝ) : Prop :=
  P.k₃ * d2θ + (P.k₂ * ν + F) * (dy - ν * θ) = 0

@[simp]
theorem isRapidAngularRelaxation_iff (P : RodConstitutiveParams) (F ν d2θ dy θ : ℝ) :
    IsRapidAngularRelaxation P F ν d2θ dy θ ↔
      P.k₃ * d2θ + (P.k₂ * ν + F) * (dy - ν * θ) = 0 := Iff.rfl

/-- Linearized longitudinal diffusive PDE $\gamma_1 \partial_t x^{(1)} = k_1 \partial_u^2 x^{(1)}$
from the first component of $\Gamma \partial_t \xi = \mathcal{M}\xi$ (Eqs. (21) and (42)). -/
def IsLongitudinalPDE (P : RodConstitutiveParams) (dtx d2x : ℝ) : Prop :=
  P.γ₁ * dtx = P.k₁ * d2x

@[simp]
theorem isLongitudinalPDE_iff (P : RodConstitutiveParams) (dtx d2x : ℝ) :
    IsLongitudinalPDE P dtx d2x ↔ P.γ₁ * dtx = P.k₁ * d2x := Iff.rfl

/-- Linearized transverse deflection PDE
$\gamma_2 \partial_t y^{(1)} = k_2 \partial_u^2 y^{(1)} - (k_2 \nu + \mathcal{F})
\partial_u \theta^{(1)}$ from the second component of
$\Gamma \partial_t \xi = \mathcal{M}\xi$ (Eq. (21)). -/
def IsTransverseDeflectionPDE (P : RodConstitutiveParams) (F ν dty d2y dθ : ℝ) : Prop :=
  P.γ₂ * dty = P.k₂ * d2y - (P.k₂ * ν + F) * dθ

@[simp]
theorem isTransverseDeflectionPDE_iff (P : RodConstitutiveParams) (F ν dty d2y dθ : ℝ) :
    IsTransverseDeflectionPDE P F ν dty d2y dθ ↔
      P.γ₂ * dty = P.k₂ * d2y - (P.k₂ * ν + F) * dθ := Iff.rfl

/-- Differentiating the rapid angular relaxation relation Eq. (38) once in $u$ yields Eq. (39):
$k_3 \partial_u^3 \theta^{(1)} + (k_2 \nu + \mathcal{F})(\partial_u^2 y^{(1)} -
\nu \partial_u \theta^{(1)}) = 0$. -/
theorem rapid_relaxation_deriv (P : RodConstitutiveParams) (F ν : ℝ)
    {d2θ d3θ dy d2y θ dθ : ℝ → ℝ} {u : ℝ}
    (hrelax : ∀ s, IsRapidAngularRelaxation P F ν (d2θ s) (dy s) (θ s))
    (hd2θ : HasDerivAt d2θ (d3θ u) u)
    (hdy : HasDerivAt dy (d2y u) u)
    (hθ : HasDerivAt θ (dθ u) u) :
    P.k₃ * d3θ u + (P.k₂ * ν + F) * (d2y u - ν * dθ u) = 0 := by
  let g : ℝ → ℝ := fun s ↦ P.k₃ * d2θ s + (P.k₂ * ν + F) * (dy s - ν * θ s)
  have hg_zero : g = fun _ ↦ 0 := funext fun s ↦ hrelax s
  have hg_const : HasDerivAt g 0 u := by
    rw [hg_zero]
    exact hasDerivAt_const u 0
  have hg_deriv : HasDerivAt g (P.k₃ * d3θ u + (P.k₂ * ν + F) * (d2y u - ν * dθ u)) u :=
    (hd2θ.const_mul P.k₃).add ((hdy.sub (hθ.const_mul ν)).const_mul (P.k₂ * ν + F))
  exact hg_deriv.unique hg_const

/-- Eliminating $\partial_u^2 y^{(1)}$ between Eq. (39) and the transverse deflection PDE Eq. (21)
yields Eq. (40):
$\gamma_2 \partial_t y^{(1)} = -\frac{k_2 k_3}{k_2 \nu + \mathcal{F}} \partial_u^3 \theta^{(1)} -
\mathcal{F} \partial_u \theta^{(1)}$. -/
theorem rapid_relaxation_deflection_eq (P : RodConstitutiveParams) {F ν dty d2y dθ d3θ : ℝ}
    (hdiff : P.k₃ * d3θ + (P.k₂ * ν + F) * (d2y - ν * dθ) = 0)
    (hpde : IsTransverseDeflectionPDE P F ν dty d2y dθ)
    (hne : P.k₂ * ν + F ≠ 0) :
    P.γ₂ * dty = -(P.k₂ * P.k₃ / (P.k₂ * ν + F)) * d3θ - F * dθ := by
  rw [isTransverseDeflectionPDE_iff] at hpde
  have hd2y : d2y = ν * dθ - P.k₃ * d3θ / (P.k₂ * ν + F) := by
    apply eq_of_sub_eq_zero
    apply mul_left_cancel₀ hne
    calc
      (P.k₂ * ν + F) * (d2y - (ν * dθ - P.k₃ * d3θ / (P.k₂ * ν + F)))
        = P.k₃ * d3θ + (P.k₂ * ν + F) * (d2y - ν * dθ) := by
          field_simp [hne]
          ring
      _ = 0 := hdiff
      _ = (P.k₂ * ν + F) * 0 := (mul_zero _).symm
  rw [hpde, hd2y]
  field_simp [hne]
  ring

/-- Function-level rapid relaxation elimination combining Eq. (38), spatial differentiation
Eq. (39), and Eq. (21) to obtain Eq. (40). -/
theorem rapid_relaxation_deflection_of_deriv (P : RodConstitutiveParams) {F ν : ℝ}
    {dty d2θ d3θ dy d2y θ dθ : ℝ → ℝ} {u : ℝ}
    (hrelax : ∀ s, IsRapidAngularRelaxation P F ν (d2θ s) (dy s) (θ s))
    (hd2θ : HasDerivAt d2θ (d3θ u) u)
    (hdy : HasDerivAt dy (d2y u) u)
    (hθ : HasDerivAt θ (dθ u) u)
    (hpde : IsTransverseDeflectionPDE P F ν (dty u) (d2y u) (dθ u))
    (hne : P.k₂ * ν + F ≠ 0) :
    P.γ₂ * dty u = -(P.k₂ * P.k₃ / (P.k₂ * ν + F)) * d3θ u - F * dθ u :=
  rapid_relaxation_deflection_eq P
    (rapid_relaxation_deriv P F ν hrelax hd2θ hdy hθ) hpde hne

/-- Solving the rapid angular relaxation equation Eq. (38) for the transverse shear strain gives
$\partial_u y^{(1)} - \nu \theta^{(1)} = -\frac{k_3}{k_2 \nu + \mathcal{F}}
\partial_u^2 \theta^{(1)}$. -/
theorem rapid_relaxation_shear_eq (P : RodConstitutiveParams) {F ν d2θ dy θ : ℝ}
    (hrelax : IsRapidAngularRelaxation P F ν d2θ dy θ)
    (hne : P.k₂ * ν + F ≠ 0) :
    dy - ν * θ = -(P.k₃ * d2θ) / (P.k₂ * ν + F) := by
  rw [isRapidAngularRelaxation_iff] at hrelax
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ hne
  calc
    (P.k₂ * ν + F) * (dy - ν * θ - -(P.k₃ * d2θ) / (P.k₂ * ν + F))
      = P.k₃ * d2θ + (P.k₂ * ν + F) * (dy - ν * θ) := by
        field_simp [hne]
        ring
    _ = 0 := hrelax
    _ = (P.k₂ * ν + F) * 0 := (mul_zero _).symm

/-- Consequently, in the vanishing-shear limit $k_2 \to \infty$ ($\nu \neq 0$), the shear strain
residual $-\frac{k_3 \partial_u^2 \theta^{(1)}}{k_2 \nu + \mathcal{F}}$ converges to $0$,
justifying the unshearable constraint $\partial_u y^{(1)} = \nu \theta^{(1)}$ (Eq. (41)). -/
theorem tendsto_rapid_relaxation_shear (k₃ F d2θ : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    Tendsto (fun k₂ : ℝ ↦ -(k₃ * d2θ) / (k₂ * ν + F)) atTop (nhds 0) := by
  have hnum : Tendsto (fun k₂ : ℝ ↦ -(k₃ * d2θ) / k₂) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hdiv : Tendsto (fun k₂ : ℝ ↦ F / k₂) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun k₂ : ℝ ↦ ν + F / k₂) atTop (nhds ν) := by
    simpa using tendsto_const_nhds.add hdiv
  have hq : Tendsto (fun k₂ : ℝ ↦ (-(k₃ * d2θ) / k₂) / (ν + F / k₂)) atTop (nhds (0 / ν)) :=
    hnum.div hden hν
  rw [zero_div] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k₂ hk₂
  have hk₂_ne : k₂ ≠ 0 := ne_of_gt hk₂
  field_simp [hk₂_ne]

/-! ### Section 2: Unshearable Extensible Euler-Bernoulli Beam Limit ($k_2 \to \infty$) -/

/-- In the vanishing-shear limit $k_2 \to \infty$ with $\nu \neq 0$, the shear stiffness ratio
$k_2 / (k_2 \nu + \mathcal{F})$ converges to $1 / \nu$ (Section VIII, Eq. (40) to Eq. (42)). -/
theorem tendsto_shear_stiffness_ratio {ν : ℝ} (F : ℝ) (hν : ν ≠ 0) :
    Tendsto (fun k₂ : ℝ ↦ k₂ / (k₂ * ν + F)) atTop (nhds (1 / ν)) := by
  have hdiv : Tendsto (fun k₂ : ℝ ↦ F / k₂) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun k₂ : ℝ ↦ ν + F / k₂) atTop (nhds ν) := by
    simpa using tendsto_const_nhds.add hdiv
  have hinv : Tendsto (fun k₂ : ℝ ↦ (ν + F / k₂)⁻¹) atTop (nhds (1 / ν)) := by
    rw [one_div]
    exact hden.inv₀ hν
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k₂ hk₂
  have hk₂_ne : k₂ ≠ 0 := ne_of_gt hk₂
  field_simp [hk₂_ne]

/-- Consequently, the effective bending coefficient $-k_2 k_3 / (k_2 \nu + \mathcal{F})$ in
Eq. (40) converges to $-k_3 / \nu$ as $k_2 \to \infty$. -/
theorem tendsto_effective_bending_coeff (k₃ F : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    Tendsto (fun k₂ : ℝ ↦ -(k₂ * k₃ / (k₂ * ν + F))) atTop (nhds (-k₃ / ν)) := by
  have h := (tendsto_shear_stiffness_ratio F hν).const_mul (-k₃)
  have hlim : -k₃ * (1 / ν) = -k₃ / ν := by ring
  rw [hlim] at h
  refine h.congr fun k₂ ↦ ?_
  ring

/-- Differentiating the unshearable constraint $\partial_u y^{(1)} = \nu \theta^{(1)}$ (Eq. (41))
three times yields $\partial_u^2 y^{(1)} = \nu \partial_u \theta^{(1)}$,
$\partial_u^3 y^{(1)} = \nu \partial_u^2 \theta^{(1)}$, and
$\partial_u^4 y^{(1)} = \nu \partial_u^3 \theta^{(1)}$. -/
theorem unshearable_deriv_relations {ν : ℝ} {dy d2y d3y d4y θ dθ d2θ d3θ : ℝ → ℝ} {u : ℝ}
    (hunshear : ∀ s, dy s = ν * θ s)
    (hdy : ∀ s, HasDerivAt dy (d2y s) s) (hd2y : ∀ s, HasDerivAt d2y (d3y s) s)
    (hd3y : HasDerivAt d3y (d4y u) u)
    (hθ : ∀ s, HasDerivAt θ (dθ s) s) (hdθ : ∀ s, HasDerivAt dθ (d2θ s) s)
    (hd2θ : HasDerivAt d2θ (d3θ u) u) :
    (∀ s, d2y s = ν * dθ s) ∧ (∀ s, d3y s = ν * d2θ s) ∧ d4y u = ν * d3θ u := by
  have hfun1 : dy = fun s ↦ ν * θ s := funext hunshear
  have hd2_all : ∀ s, d2y s = ν * dθ s := by
    intro s
    have hdy' : HasDerivAt dy (ν * dθ s) s := by
      rw [hfun1]
      exact (hθ s).const_mul ν
    exact (hdy s).unique hdy'
  have hfun2 : d2y = fun s ↦ ν * dθ s := funext hd2_all
  have hd3_all : ∀ s, d3y s = ν * d2θ s := by
    intro s
    have hd2y' : HasDerivAt d2y (ν * d2θ s) s := by
      rw [hfun2]
      exact (hdθ s).const_mul ν
    exact (hd2y s).unique hd2y'
  have hfun3 : d3y = fun s ↦ ν * d2θ s := funext hd3_all
  have hd4_u : d4y u = ν * d3θ u := by
    have hd3y' : HasDerivAt d3y (ν * d3θ u) u := by
      rw [hfun3]
      exact hd2θ.const_mul ν
    exact hd3y.unique hd3y'
  exact ⟨hd2_all, hd3_all, hd4_u⟩

/-- Closed fourth-order extensible Euler-Bernoulli transverse beam equation (Eq. (42)):
eliminating $\theta^{(1)}$ via $\partial_u y^{(1)} = \nu \theta^{(1)}$ ($\nu \neq 0$) converts
$\gamma_2 \partial_t y^{(1)} = -(k_3/\nu)\partial_u^3 \theta^{(1)} -
\mathcal{F}\partial_u \theta^{(1)}$ into
$\gamma_2 \partial_t y^{(1)} = -(k_3/\nu^2)\partial_u^4 y^{(1)} -
(\mathcal{F}/\nu)\partial_u^2 y^{(1)}$. -/
theorem extensible_euler_bernoulli_pde (P : RodConstitutiveParams) {F ν dty d2y d4y dθ d3θ : ℝ}
    (hν : ν ≠ 0)
    (hd2 : d2y = ν * dθ)
    (hd4 : d4y = ν * d3θ)
    (hlim : P.γ₂ * dty = -(P.k₃ / ν) * d3θ - F * dθ) :
    P.γ₂ * dty = -(P.k₃ / ν ^ 2) * d4y - (F / ν) * d2y := by
  rw [hlim, hd2, hd4]
  field_simp [hν]

/-- In the vanishing-shear limit $k_2 \to \infty$ ($\nu \neq 0$) under the unshearable
kinematic relations $\partial_u^2 y^{(1)} = \nu \partial_u \theta^{(1)}$ and
$\partial_u^4 y^{(1)} = \nu \partial_u^3 \theta^{(1)}$, the right-hand side of Eq. (40)
converges directly to the right-hand side of the extensible Euler-Bernoulli PDE Eq. (42). -/
theorem tendsto_deflection_rhs_extensibleBeam (P : RodConstitutiveParams) (F : ℝ)
    {ν d2y d4y dθ d3θ : ℝ} (hν : ν ≠ 0) (hd2 : d2y = ν * dθ) (hd4 : d4y = ν * d3θ) :
    Tendsto
      (fun k₂ : ℝ ↦ -(k₂ * P.k₃ / (k₂ * ν + F)) * d3θ - F * dθ)
      atTop
      (nhds (-(P.k₃ / ν ^ 2) * d4y - (F / ν) * d2y)) := by
  have hcoeff := (tendsto_effective_bending_coeff P.k₃ F hν).mul_const d3θ
  have hlim :
      Tendsto
        (fun k₂ : ℝ ↦ -(k₂ * P.k₃ / (k₂ * ν + F)) * d3θ - F * dθ)
        atTop
        (nhds ((-P.k₃ / ν) * d3θ - F * dθ)) :=
    hcoeff.sub tendsto_const_nhds
  have heq : (-P.k₃ / ν) * d3θ - F * dθ = -(P.k₃ / ν ^ 2) * d4y - (F / ν) * d2y := by
    rw [hd2, hd4]
    field_simp [hν]
  rwa [heq] at hlim

/-- Coupled centerline PDE system for an unshearable extensible Euler-Bernoulli beam (Eq. (42)). -/
theorem extensible_euler_bernoulli_system (P : RodConstitutiveParams)
    {F ν dtx d2x dty d2y d4y dθ d3θ : ℝ}
    (hν : ν ≠ 0)
    (hlong : IsLongitudinalPDE P dtx d2x)
    (hd2 : d2y = ν * dθ)
    (hd4 : d4y = ν * d3θ)
    (hlim : P.γ₂ * dty = -(P.k₃ / ν) * d3θ - F * dθ) :
    P.γ₁ * dtx = P.k₁ * d2x ∧
      P.γ₂ * dty = -(P.k₃ / ν ^ 2) * d4y - (F / ν) * d2y :=
  ⟨hlong, extensible_euler_bernoulli_pde P hν hd2 hd4 hlim⟩

/-- Clamped-free Euler-Bernoulli beam boundary conditions (Eq. (44)): eliminating $\theta^{(1)}$
from the linearized Cosserat boundary conditions Eq. (23) using
$\partial_u y^{(1)} = \nu \theta^{(1)}$ and rapid angular relaxation Eq. (38) at $u = L$ yields
$y^{(1)}(0) = \partial_u y^{(1)}(0) = 0$ and
$\partial_u^2 y^{(1)}(L) = \partial_u^3 y^{(1)}(L) = 0$. -/
theorem extensible_euler_bernoulli_bc (P : RodConstitutiveParams) {F ν : ℝ}
    {y dy d2y d3y θ dθ d2θ : ℝ → ℝ}
    (hy0 : y 0 = 0)
    (hθ0 : θ 0 = 0)
    (hshearL : dy P.L - ν * θ P.L = 0)
    (hdθL : dθ P.L = 0)
    (hrelaxL : IsRapidAngularRelaxation P F ν (d2θ P.L) (dy P.L) (θ P.L))
    (hunshear0 : dy 0 = ν * θ 0)
    (hd2yL : d2y P.L = ν * dθ P.L)
    (hd3yL : d3y P.L = ν * d2θ P.L) :
    y 0 = 0 ∧ dy 0 = 0 ∧ d2y P.L = 0 ∧ d3y P.L = 0 := by
  have hdy0 : dy 0 = 0 := by
    rw [hunshear0, hθ0, mul_zero]
  have hd2yL' : d2y P.L = 0 := by
    rw [hd2yL, hdθL, mul_zero]
  have hd2θL : d2θ P.L = 0 := by
    rw [isRapidAngularRelaxation_iff, hshearL, mul_zero, add_zero] at hrelaxL
    exact (mul_eq_zero.mp hrelaxL).resolve_left (ne_of_gt P.hk₃)
  have hd3yL' : d3y P.L = 0 := by
    rw [hd3yL, hd2θL, mul_zero]
  exact ⟨hy0, hdy0, hd2yL', hd3yL'⟩

/-! ### Section 3: Effective Bending Stiffening and Inextensible Filament Limit ($k_1 \to \infty$)
-/

/-- Axial compression $0 \leq \mathcal{F} < k_1$ yields $0 < \nu \leq 1$, increasing both the
effective bending stiffness $k_3 / \nu^2 \geq k_3$ and effective load
$\mathcal{F}/\nu \geq \mathcal{F}$ (Section VIII). -/
theorem effective_bending_stiffness_ge (P : RodConstitutiveParams) (F : ℝ)
    (hF0 : 0 ≤ F) (hFk₁ : F < P.k₁) :
    0 < compressionFactor P.k₁ F ∧
      compressionFactor P.k₁ F ≤ 1 ∧
      P.k₃ ≤ P.k₃ / (compressionFactor P.k₁ F) ^ 2 ∧
      F ≤ F / compressionFactor P.k₁ F := by
  have hν_pos : 0 < compressionFactor P.k₁ F := compressionFactor_pos P.k₁ F P.hk₁ hFk₁
  have hν_le : compressionFactor P.k₁ F ≤ 1 := compressionFactor_le_one P.k₁ F P.hk₁ hF0
  have hν_sq_pos : 0 < (compressionFactor P.k₁ F) ^ 2 := sq_pos_of_pos hν_pos
  have hν_sq_le : (compressionFactor P.k₁ F) ^ 2 ≤ 1 := by
    nlinarith
  have hk₃_ge : P.k₃ ≤ P.k₃ / (compressionFactor P.k₁ F) ^ 2 := by
    rw [le_div_iff₀ hν_sq_pos]
    nlinarith [P.hk₃]
  have hF_ge : F ≤ F / compressionFactor P.k₁ F := by
    rw [le_div_iff₀ hν_pos]
    nlinarith
  exact ⟨hν_pos, hν_le, hk₃_ge, hF_ge⟩

/-- Strict compression $0 < \mathcal{F} < k_1$ strictly increases the effective bending stiffness
$k_3 / \nu^2 > k_3$ and effective follower load $\mathcal{F}/\nu > \mathcal{F}$. -/
theorem effective_bending_stiffness_lt (P : RodConstitutiveParams) (F : ℝ)
    (hF0 : 0 < F) (hFk₁ : F < P.k₁) :
    P.k₃ < P.k₃ / (compressionFactor P.k₁ F) ^ 2 ∧
      F < F / compressionFactor P.k₁ F := by
  have hν_pos : 0 < compressionFactor P.k₁ F := compressionFactor_pos P.k₁ F P.hk₁ hFk₁
  have hν_lt : compressionFactor P.k₁ F < 1 := compressionFactor_lt_one P.k₁ F P.hk₁ hF0
  have hν_sq_pos : 0 < (compressionFactor P.k₁ F) ^ 2 := sq_pos_of_pos hν_pos
  have hν_sq_lt : (compressionFactor P.k₁ F) ^ 2 < 1 := by
    nlinarith
  have hk₃_lt : P.k₃ < P.k₃ / (compressionFactor P.k₁ F) ^ 2 := by
    rw [lt_div_iff₀ hν_sq_pos]
    nlinarith [P.hk₃]
  have hF_lt : F < F / compressionFactor P.k₁ F := by
    rw [lt_div_iff₀ hν_pos]
    nlinarith
  exact ⟨hk₃_lt, hF_lt⟩

/-- Increasing the follower force $0 \leq \mathcal{F}_1 < \mathcal{F}_2 < k_1$ strictly increases
both the effective bending stiffness $k_3 / \nu^2$ and the effective follower load
$\mathcal{F}/\nu$ (Section VIII). -/
theorem effective_bending_stiffness_strictMono (P : RodConstitutiveParams) (F₁ F₂ : ℝ)
    (hF₁ : 0 ≤ F₁) (h12 : F₁ < F₂) (h2k₁ : F₂ < P.k₁) :
    P.k₃ / (compressionFactor P.k₁ F₁) ^ 2 < P.k₃ / (compressionFactor P.k₁ F₂) ^ 2 ∧
      F₁ / compressionFactor P.k₁ F₁ < F₂ / compressionFactor P.k₁ F₂ := by
  have hν₁_pos : 0 < compressionFactor P.k₁ F₁ :=
    compressionFactor_pos P.k₁ F₁ P.hk₁ (lt_trans h12 h2k₁)
  have hν₂_pos : 0 < compressionFactor P.k₁ F₂ := compressionFactor_pos P.k₁ F₂ P.hk₁ h2k₁
  have hν_lt : compressionFactor P.k₁ F₂ < compressionFactor P.k₁ F₁ := by
    simp only [compressionFactor_apply]
    linarith [div_lt_div_of_pos_right h12 P.hk₁]
  have hsq_lt : (compressionFactor P.k₁ F₂) ^ 2 < (compressionFactor P.k₁ F₁) ^ 2 := by
    nlinarith
  have hk₃_mono :
      P.k₃ / (compressionFactor P.k₁ F₁) ^ 2 < P.k₃ / (compressionFactor P.k₁ F₂) ^ 2 :=
    div_lt_div_of_pos_left P.hk₃ (sq_pos_of_pos hν₂_pos) hsq_lt
  have hF₂_pos : 0 < F₂ := lt_of_le_of_lt hF₁ h12
  have hF_mono : F₁ / compressionFactor P.k₁ F₁ < F₂ / compressionFactor P.k₁ F₂ :=
    lt_trans (div_lt_div_of_pos_right h12 hν₁_pos)
      (div_lt_div_of_pos_left hF₂_pos hν₂_pos hν_lt)
  exact ⟨hk₃_mono, hF_mono⟩

/-- In the inextensible limit $k_1 \to \infty$, the compression factor $\nu = 1 - \mathcal{F}/k_1$
converges to $1$ (Section VIII, Eq. (43)). -/
theorem tendsto_compressionFactor_inextensible (F : ℝ) :
    Tendsto (fun k₁ : ℝ ↦ compressionFactor k₁ F) atTop (nhds 1) := by
  have hdiv : Tendsto (fun k₁ : ℝ ↦ F / k₁) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa [compressionFactor_apply] using tendsto_const_nhds.sub hdiv

/-- Inextensible filament PDE (Eq. (43)): specializing Eq. (42) to $\nu = 1$ yields
$\gamma_2 \partial_t y^{(1)} = -k_3 \partial_u^4 y^{(1)} - \mathcal{F} \partial_u^2 y^{(1)}$. -/
theorem inextensible_filament_pde (P : RodConstitutiveParams) (F : ℝ) {dty d2y d4y : ℝ}
    (hbeam : P.γ₂ * dty = -(P.k₃ / (1 : ℝ) ^ 2) * d4y - (F / 1) * d2y) :
    P.γ₂ * dty = -P.k₃ * d4y - F * d2y := by
  simpa using hbeam

/-- In the inextensible limit $k_1 \to \infty$, the right-hand side of Eq. (42) converges to the
right-hand side of the inextensible filament PDE Eq. (43). -/
theorem tendsto_extensibleBeam_rhs_inextensible (P : RodConstitutiveParams) (F d2y d4y : ℝ) :
    Tendsto
      (fun k₁ : ℝ ↦
        -(P.k₃ / (compressionFactor k₁ F) ^ 2) * d4y - (F / compressionFactor k₁ F) * d2y)
      atTop
      (nhds (-P.k₃ * d4y - F * d2y)) := by
  have hν : Tendsto (fun k₁ : ℝ ↦ compressionFactor k₁ F) atTop (nhds 1) :=
    tendsto_compressionFactor_inextensible F
  have hk₃ :
      Tendsto (fun k₁ : ℝ ↦ -(P.k₃ / (compressionFactor k₁ F) ^ 2) * d4y)
        atTop (nhds (-(P.k₃ / (1 : ℝ) ^ 2) * d4y)) :=
    ((tendsto_const_nhds (x := P.k₃)).div (hν.pow 2) (by norm_num)).neg.mul_const d4y
  have hF :
      Tendsto (fun k₁ : ℝ ↦ (F / compressionFactor k₁ F) * d2y)
        atTop (nhds ((F / (1 : ℝ)) * d2y)) :=
    ((tendsto_const_nhds (x := F)).div hν (by norm_num)).mul_const d2y
  have hlim := hk₃.sub hF
  have heq : -(P.k₃ / (1 : ℝ) ^ 2) * d4y - (F / (1 : ℝ)) * d2y = -P.k₃ * d4y - F * d2y := by
    ring
  rwa [heq] at hlim

/-! ### Section 4: Dispersion Relation Convergence in the Beam and Filament Limits -/

/-- Non-dimensionalized transverse Cosserat dispersion polynomial (Eqs. (30) and (32)--(34)):
$\frac{\tilde{\gamma}_3}{\tilde{k}_2}\omega^2 -
\left(\left(\frac{1}{\tilde{k}_2} + \tilde{\gamma}_3\right)q^2 -
\nu\left(\nu + \frac{\tilde{\mathcal{F}}}{\tilde{k}_2}\right)\right)\omega +
q^4 + \tilde{\mathcal{F}}\left(\nu + \frac{\tilde{\mathcal{F}}}{\tilde{k}_2}\right)q^2$. -/
noncomputable def cosseratDispersionPoly (k₂Tilde γ₃Tilde FTilde ν q ω : ℝ) : ℝ :=
  (γ₃Tilde / k₂Tilde) * ω ^ 2 -
    ((1 / k₂Tilde + γ₃Tilde) * q ^ 2 - ν * (ν + FTilde / k₂Tilde)) * ω +
    q ^ 4 + FTilde * (ν + FTilde / k₂Tilde) * q ^ 2

theorem cosseratDispersionPoly_def :
    cosseratDispersionPoly = fun k₂Tilde γ₃Tilde FTilde ν q ω ↦
      (γ₃Tilde / k₂Tilde) * ω ^ 2 -
        ((1 / k₂Tilde + γ₃Tilde) * q ^ 2 - ν * (ν + FTilde / k₂Tilde)) * ω +
        q ^ 4 + FTilde * (ν + FTilde / k₂Tilde) * q ^ 2 := by rfl

@[simp]
theorem cosseratDispersionPoly_apply (k₂Tilde γ₃Tilde FTilde ν q ω : ℝ) :
    cosseratDispersionPoly k₂Tilde γ₃Tilde FTilde ν q ω =
      (γ₃Tilde / k₂Tilde) * ω ^ 2 -
        ((1 / k₂Tilde + γ₃Tilde) * q ^ 2 - ν * (ν + FTilde / k₂Tilde)) * ω +
        q ^ 4 + FTilde * (ν + FTilde / k₂Tilde) * q ^ 2 := by rfl

/-- Dimensional transverse Cosserat dispersion polynomial in Eq. (30). -/
noncomputable def dimCosseratDispersionPoly (P : RodConstitutiveParams) (F ν q ωDim : ℝ) : ℝ :=
  (P.γ₃ / P.k₂) * (P.γ₂ * P.L ^ 4 / P.k₃) * ωDim ^ 2 -
    ((P.γ₂ * P.L ^ 2 / P.k₂ + P.γ₃ * P.L ^ 2 / P.k₃) * q ^ 2 -
      (P.γ₂ * P.L ^ 4 / P.k₃) * ν * (ν + F / P.k₂)) * ωDim +
    q ^ 4 + (F * P.L ^ 2 / P.k₃) * (ν + F / P.k₂) * q ^ 2

theorem dimCosseratDispersionPoly_def :
    dimCosseratDispersionPoly = fun P F ν q ωDim ↦
      (P.γ₃ / P.k₂) * (P.γ₂ * P.L ^ 4 / P.k₃) * ωDim ^ 2 -
        ((P.γ₂ * P.L ^ 2 / P.k₂ + P.γ₃ * P.L ^ 2 / P.k₃) * q ^ 2 -
          (P.γ₂ * P.L ^ 4 / P.k₃) * ν * (ν + F / P.k₂)) * ωDim +
        q ^ 4 + (F * P.L ^ 2 / P.k₃) * (ν + F / P.k₂) * q ^ 2 := by rfl

@[simp]
theorem dimCosseratDispersionPoly_apply (P : RodConstitutiveParams) (F ν q ωDim : ℝ) :
    dimCosseratDispersionPoly P F ν q ωDim =
      (P.γ₃ / P.k₂) * (P.γ₂ * P.L ^ 4 / P.k₃) * ωDim ^ 2 -
        ((P.γ₂ * P.L ^ 2 / P.k₂ + P.γ₃ * P.L ^ 2 / P.k₃) * q ^ 2 -
          (P.γ₂ * P.L ^ 4 / P.k₃) * ν * (ν + F / P.k₂)) * ωDim +
        q ^ 4 + (F * P.L ^ 2 / P.k₃) * (ν + F / P.k₂) * q ^ 2 := by rfl

/-- Exact equivalence between the dimensional dispersion polynomial Eq. (30) and the
non-dimensionalized dispersion polynomial under Eqs. (32)--(34) and
$\omega = \tau_2 \omega_{\mathrm{dim}}$. -/
theorem dimCosseratDispersionPoly_eq_cosseratDispersionPoly (P : RodConstitutiveParams)
    (F ν q ωDim : ℝ) :
    dimCosseratDispersionPoly P F ν q ωDim =
      cosseratDispersionPoly
        (P.k₂ * P.L ^ 2 / P.k₃)
        (P.γ₃ / (P.γ₂ * P.L ^ 2))
        (F * P.L ^ 2 / P.k₃)
        ν q ((P.γ₂ * P.L ^ 4 / P.k₃) * ωDim) := by
  have hk₂ : P.k₂ ≠ 0 := ne_of_gt P.hk₂
  have hk₃ : P.k₃ ≠ 0 := ne_of_gt P.hk₃
  have hγ₂ : P.γ₂ ≠ 0 := ne_of_gt P.hγ₂
  have hL : P.L ≠ 0 := ne_of_gt P.hL
  simp only [dimCosseratDispersionPoly_apply, cosseratDispersionPoly_apply]
  field_simp [hk₂, hk₃, hγ₂, hL]

/-- Non-dimensional fourth-order extensible Euler-Bernoulli beam dispersion polynomial
$\omega + \frac{1}{\nu^2} q^4 + \frac{\tilde{\mathcal{F}}}{\nu} q^2$ corresponding to Eq. (42). -/
noncomputable def extensibleBeamDispersionPoly (FTilde ν q ω : ℝ) : ℝ :=
  ω + (1 / ν ^ 2) * q ^ 4 + (FTilde / ν) * q ^ 2

theorem extensibleBeamDispersionPoly_def :
    extensibleBeamDispersionPoly = fun FTilde ν q ω ↦
      ω + (1 / ν ^ 2) * q ^ 4 + (FTilde / ν) * q ^ 2 := by rfl

@[simp]
theorem extensibleBeamDispersionPoly_apply (FTilde ν q ω : ℝ) :
    extensibleBeamDispersionPoly FTilde ν q ω =
      ω + (1 / ν ^ 2) * q ^ 4 + (FTilde / ν) * q ^ 2 := by rfl

/-- Non-dimensional fourth-order inextensible filament dispersion polynomial
$\omega + q^4 + \tilde{\mathcal{F}} q^2$ corresponding to Eq. (43). -/
def inextensibleFilamentDispersionPoly (FTilde q ω : ℝ) : ℝ :=
  ω + q ^ 4 + FTilde * q ^ 2

theorem inextensibleFilamentDispersionPoly_def :
    inextensibleFilamentDispersionPoly = fun FTilde q ω ↦
      ω + q ^ 4 + FTilde * q ^ 2 := by rfl

@[simp]
theorem inextensibleFilamentDispersionPoly_apply (FTilde q ω : ℝ) :
    inextensibleFilamentDispersionPoly FTilde q ω =
      ω + q ^ 4 + FTilde * q ^ 2 := by rfl

/-- Specializing `extensibleBeamDispersionPoly` to $\nu = 1$ recovers
`inextensibleFilamentDispersionPoly`. -/
theorem extensibleBeamDispersionPoly_one (FTilde q ω : ℝ) :
    extensibleBeamDispersionPoly FTilde 1 q ω =
      inextensibleFilamentDispersionPoly FTilde q ω := by
  simp [extensibleBeamDispersionPoly_apply, inextensibleFilamentDispersionPoly_apply]

/-- Along any filter in which $\tilde{k}_2 \to \infty$ and $\tilde{\gamma}_3 \to 0$, dividing
the Cosserat dispersion polynomial Eq. (30) by $\nu^2$ ($\nu \neq 0$) converges to the extensible
Euler-Bernoulli beam dispersion polynomial
$\omega + \frac{1}{\nu^2} q^4 + \frac{\tilde{\mathcal{F}}}{\nu} q^2$. -/
theorem tendsto_cosseratDispersion_extensibleBeam_along {α : Type*} {l : Filter α}
    {k₂Tilde γ₃Tilde : α → ℝ} (hk₂ : Tendsto k₂Tilde l atTop) (hγ₃ : Tendsto γ₃Tilde l (nhds 0))
    (FTilde q ω : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    Tendsto
      (fun a ↦ (1 / ν ^ 2) * cosseratDispersionPoly (k₂Tilde a) (γ₃Tilde a) FTilde ν q ω)
      l
      (nhds (extensibleBeamDispersionPoly FTilde ν q ω)) := by
  have h1 : Tendsto (fun a ↦ (1 : ℝ) / k₂Tilde a) l (nhds 0) :=
    tendsto_const_nhds.div_atTop hk₂
  have h2 : Tendsto (fun a ↦ FTilde / k₂Tilde a) l (nhds 0) :=
    tendsto_const_nhds.div_atTop hk₂
  have h3 : Tendsto (fun a ↦ γ₃Tilde a / k₂Tilde a) l (nhds 0) :=
    hγ₃.div_atTop hk₂
  have ht1 :
      Tendsto (fun a ↦ (γ₃Tilde a / k₂Tilde a) * ω ^ 2) l (nhds ((0 : ℝ) * ω ^ 2)) :=
    h3.mul_const (ω ^ 2)
  have ht2 :
      Tendsto (fun a ↦ ((1 / k₂Tilde a + γ₃Tilde a) * q ^ 2 - ν * (ν + FTilde / k₂Tilde a)) * ω)
        l
        (nhds ((((0 : ℝ) + 0) * q ^ 2 - ν * (ν + 0)) * ω)) :=
    (((h1.add hγ₃).mul_const (q ^ 2)).sub
      ((tendsto_const_nhds (x := ν)).mul ((tendsto_const_nhds (x := ν)).add h2))).mul_const ω
  have ht3 :
      Tendsto (fun a ↦ FTilde * (ν + FTilde / k₂Tilde a) * q ^ 2)
        l (nhds (FTilde * (ν + 0) * q ^ 2)) :=
    ((tendsto_const_nhds (x := FTilde)).mul
      ((tendsto_const_nhds (x := ν)).add h2)).mul_const (q ^ 2)
  have hlim :
      Tendsto
        (fun a ↦ (1 / ν ^ 2) * cosseratDispersionPoly (k₂Tilde a) (γ₃Tilde a) FTilde ν q ω)
        l
        (nhds ((1 / ν ^ 2) * ((0 : ℝ) * ω ^ 2 -
          (((0 : ℝ) + 0) * q ^ 2 - ν * (ν + 0)) * ω +
          q ^ 4 + FTilde * (ν + 0) * q ^ 2))) := by
    simp only [cosseratDispersionPoly_apply]
    exact (((ht1.sub ht2).add (tendsto_const_nhds (x := q ^ 4))).add ht3).const_mul (1 / ν ^ 2)
  have heq :
      (1 / ν ^ 2) * ((0 : ℝ) * ω ^ 2 -
        (((0 : ℝ) + 0) * q ^ 2 - ν * (ν + 0)) * ω +
        q ^ 4 + FTilde * (ν + 0) * q ^ 2) =
      extensibleBeamDispersionPoly FTilde ν q ω := by
    simp only [extensibleBeamDispersionPoly_apply]
    field_simp [hν]
    ring
  rwa [heq] at hlim

/-- As $\tilde{k}_2 \to \infty$ and $\tilde{\gamma}_3 \to 0$, dividing the Cosserat dispersion
polynomial Eq. (30) by $\nu^2$ ($\nu \neq 0$) converges to the extensible Euler-Bernoulli beam
dispersion polynomial $\omega + \frac{1}{\nu^2} q^4 + \frac{\tilde{\mathcal{F}}}{\nu} q^2$. -/
theorem tendsto_cosseratDispersion_extensibleBeam (FTilde q ω : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    Tendsto
      (fun p : ℝ × ℝ ↦ (1 / ν ^ 2) * cosseratDispersionPoly p.1 p.2 FTilde ν q ω)
      (atTop ×ˢ nhds (0 : ℝ))
      (nhds (extensibleBeamDispersionPoly FTilde ν q ω)) :=
  tendsto_cosseratDispersion_extensibleBeam_along tendsto_fst tendsto_snd FTilde q ω hν

/-- For a Cosserat rod `P` with fixed $k_3, \gamma_2, L > 0$ and $\nu \neq 0$, as $k_2 \to \infty$
and $\gamma_3 \to 0$, evaluating the scaled non-dimensionalized Cosserat dispersion polynomial
Eq. (30) at $\tilde{k}_2 = k_2 L^2 / k_3$ and $\tilde{\gamma}_3 = \gamma_3 / (\gamma_2 L^2)$
converges to the extensible Euler-Bernoulli beam dispersion polynomial with
$\tilde{\mathcal{F}} = \mathcal{F} L^2 / k_3$ and
$\omega = (\gamma_2 L^4 / k_3) \omega_{\mathrm{dim}}$. -/
theorem tendsto_dimCosseratParams_extensibleBeam (P : RodConstitutiveParams)
    (F q ωDim : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        (1 / ν ^ 2) * cosseratDispersionPoly (p.1 * P.L ^ 2 / P.k₃) (p.2 / (P.γ₂ * P.L ^ 2))
          (F * P.L ^ 2 / P.k₃) ν q ((P.γ₂ * P.L ^ 4 / P.k₃) * ωDim))
      (atTop ×ˢ nhds (0 : ℝ))
      (nhds
        (extensibleBeamDispersionPoly (F * P.L ^ 2 / P.k₃) ν q
          ((P.γ₂ * P.L ^ 4 / P.k₃) * ωDim))) := by
  have hscale : 0 < P.L ^ 2 / P.k₃ := div_pos (sq_pos_of_pos P.hL) P.hk₃
  have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (atTop ×ˢ nhds (0 : ℝ)) atTop := tendsto_fst
  have hk₂ :
      Tendsto (fun p : ℝ × ℝ ↦ p.1 * P.L ^ 2 / P.k₃) (atTop ×ˢ nhds (0 : ℝ)) atTop :=
    (hfst.atTop_mul_const hscale).congr fun p ↦ (mul_div_assoc p.1 (P.L ^ 2) P.k₃).symm
  have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (atTop ×ˢ nhds (0 : ℝ)) (nhds (0 : ℝ)) := tendsto_snd
  have hγ₃ :
      Tendsto (fun p : ℝ × ℝ ↦ p.2 / (P.γ₂ * P.L ^ 2)) (atTop ×ˢ nhds (0 : ℝ)) (nhds 0) := by
    have hdiv := hsnd.div_const (P.γ₂ * P.L ^ 2)
    rwa [zero_div] at hdiv
  exact tendsto_cosseratDispersion_extensibleBeam_along hk₂ hγ₃
    (F * P.L ^ 2 / P.k₃) q ((P.γ₂ * P.L ^ 4 / P.k₃) * ωDim) hν

/-- As $k_1 \to \infty$ ($\nu = 1 - \mathcal{F}/k_1 \to 1$), the extensible Euler-Bernoulli
dispersion polynomial converges to the inextensible filament dispersion polynomial
$\omega + q^4 + \tilde{\mathcal{F}} q^2$. -/
theorem tendsto_extensibleBeamDispersion_inextensibleFilament (F FTilde q ω : ℝ) :
    Tendsto
      (fun k₁ : ℝ ↦ extensibleBeamDispersionPoly FTilde (compressionFactor k₁ F) q ω)
      atTop
      (nhds (inextensibleFilamentDispersionPoly FTilde q ω)) := by
  have hν : Tendsto (fun k₁ : ℝ ↦ compressionFactor k₁ F) atTop (nhds 1) :=
    tendsto_compressionFactor_inextensible F
  have hν_sq : Tendsto (fun k₁ : ℝ ↦ (compressionFactor k₁ F) ^ 2) atTop (nhds ((1 : ℝ) ^ 2)) :=
    hν.pow 2
  have h1 : Tendsto (fun k₁ : ℝ ↦ (1 : ℝ) / (compressionFactor k₁ F) ^ 2)
      atTop (nhds ((1 : ℝ) / (1 : ℝ) ^ 2)) :=
    tendsto_const_nhds.div hν_sq (by norm_num)
  have h2 : Tendsto (fun k₁ : ℝ ↦ FTilde / compressionFactor k₁ F)
      atTop (nhds (FTilde / (1 : ℝ))) :=
    tendsto_const_nhds.div hν (by norm_num)
  have hlim :
      Tendsto
        (fun k₁ : ℝ ↦ extensibleBeamDispersionPoly FTilde (compressionFactor k₁ F) q ω)
        atTop
        (nhds (ω + ((1 : ℝ) / (1 : ℝ) ^ 2) * q ^ 4 + (FTilde / (1 : ℝ)) * q ^ 2)) := by
    simp only [extensibleBeamDispersionPoly_apply]
    exact (tendsto_const_nhds.add (h1.mul_const (q ^ 4))).add (h2.mul_const (q ^ 2))
  have heq :
      ω + ((1 : ℝ) / (1 : ℝ) ^ 2) * q ^ 4 + (FTilde / (1 : ℝ)) * q ^ 2 =
        inextensibleFilamentDispersionPoly FTilde q ω := by
    simp [inextensibleFilamentDispersionPoly_apply]
  rwa [heq] at hlim

end Papers.arxiv_2510_18125
