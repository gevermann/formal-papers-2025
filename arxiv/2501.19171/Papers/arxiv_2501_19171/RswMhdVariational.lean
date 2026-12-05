module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Plasma dynamics in thin domains", arXiv:2501.19171 (v1), https://arxiv.org/abs/2501.19171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19171.CartanVectorCalc
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Variational Principle, Euler–Poincaré Equations, and Stream-Function Formulation of RSW-MHD

This module formalizes Section 2 and Subsection 2.1 of Holm, Hu, and Street, *Plasma dynamics in
thin domains* (`arXiv:2501.19171v1`, `main.tex:224-456`):

1. **Dimensional and non-dimensional RSW-MHD equations (`RswParams`, `RswScaling`)**:
   - Rossby number `Ro`, magnetic Rossby number `Roₘ`, Froude number `Fr`, magnetic-to-fluid
     Rossby ratio `μ = Ro / Roₘ`, dimensional momentum equation (`rswDimMomentumResidual`),
     non-dimensional momentum equation (`rswMomentumResidual`), continuity equation
     (`continuityResidual`), magnetic advection (`magneticAdvectionResidual`), weighted
     incompressibility `∇ · (η B) = 0` (`weightedMagDiv`), and dimensional-to-nondimensional
     equivalence (`rswDim_to_nondim_momentum`).
2. **Euler–Poincaré variational derivation
   (`rswLagrangianDensity`, `hasDerivAt_rswLagrangianDensity`)**:
   - RSW-MHD action integrand (`eqn:RSW-MHD-action`), exact Gateaux first variation with
     respect to `(u, η, B)` yielding the variational derivatives `rswVarDerivU`, `rswVarDerivEta`,
     and `rswVarDerivB` (`eqn:RSW-MHD-vars`), Lin-constrained variations (`linVarU`, `linVarEta`,
     `linVarB`, `eqn:EP-vars`), Euler–Poincaré motion residual (`rswEulerPoincareResidual`),
     and equivalence with the Cartesian RSW-MHD momentum equation when `∇⊥ · R = f`
     (`rswEulerPoincare_eq_momentumResidual`).
3. **Kelvin–Noether circulation theorem (`rsw_kelvinNoether_circulation`)**:
   - Coordinate-free closed-loop circulation balance on smooth `2`-manifolds (Remark 2.4) and
     the planar-to-3D `J × B` cross-product identity (`vec3CrossB_curl3B_eq_curl2_perp`).
4. **Stream-function formulation (`magFieldOfStream`, `rswStreamMomentumResidual`)**:
   - Stream function `η B = ∇⊥ ψ` (`eq:psi def`), automatic satisfaction of `∇ · (η B) = 0`
     (`weightedMagDiv_magFieldOfStream_eq_zero`), advection of `ψ` implying magnetic advection of
     `B = η⁻¹ ∇⊥ ψ` (`stream_advection_implies_mag_advection`), stream-function Lagrangian
     (`rswStreamLagrangianDensity`), and equivalence of the stream-function and `B`-field
     momentum equations (`rswStreamMomentum_eq_rswMomentum`).

## Main declarations

- `RswParams`, `RswScaling`, `rswDimMomentumResidual`, `rswMomentumResidual`,
  `continuityResidual`, `magneticAdvectionResidual`, `weightedMagDiv`,
  `rswDim_to_nondim_momentum`.
- `rswLagrangianDensity`, `rswVarDerivU`, `rswVarDerivEta`, `rswVarDerivB`,
  `hasDerivAt_rswLagrangianDensity`, `linVarU`, `linVarEta`, `linVarB`,
  `rswEulerPoincareResidual`, `rswEulerPoincare_eq_momentumResidual`.
- `rsw_kelvinNoether_circulation`, `vec3CrossB_curl3B_eq_curl2_perp`.
- `magFieldOfStream`, `weightedMagDiv_magFieldOfStream_eq_zero`,
  `stream_advection_implies_mag_advection`, `rswStreamLagrangianDensity`,
  `rswStreamMomentumResidual`, `rswStreamMomentum_eq_rswMomentum`.

## Source correspondence

- `main.tex` (`arXiv:2501.19171v1`):
  - Equations (`\label{eqn:RSW-MHD-motion-VC}`, `\label{eqn:RSW-MHD-motion-VC-nondim}`,
    `\label{eqn:advection-eta-VC}`, `\label{eqn:advection-B-VC}`,
    `\label{eqn:divergence-condition}`, lines 227–255): `RswParams`, `RswScaling`,
    `rswDimMomentumResidual`, `rswMomentumResidual`, `rswDim_to_nondim_momentum`.
  - Equations (`\label{eqn:RSW-MHD-action}`, `\label{eqn:RSW-MHD-vars}`, `\label{eqn:EP-vars}`,
    `\label{eqn:EPmot}`, `\label{eqn: RSWMHD-motion}`, `\label{eq: SWMHD B}`, lines 285–382):
    `rswLagrangianDensity`, `hasDerivAt_rswLagrangianDensity`, `linVarU`, `linVarEta`, `linVarB`,
    `rswEulerPoincareResidual`, `rswEulerPoincare_eq_momentumResidual`. Here `rswVarDerivB`
    records the exact variational derivative `-(η(x) / μ²) • B(x)` matching the action integrand
    and `eq:RSWMHD-coord-free-motion` (line 366).
  - Remark 2.4 (lines 384–395): `rsw_kelvinNoether_circulation`, `vec3CrossB_curl3B_eq_curl2_perp`.
  - Equations (`\label{eq:psi def}` – `\label{eqn: psi mot}`, lines 398–456): `magFieldOfStream`,
    `weightedMagDiv_magFieldOfStream_eq_zero`, `stream_advection_implies_mag_advection`,
    `rswStreamLagrangianDensity`, `rswStreamMomentumResidual`, `rswStreamMomentum_eq_rswMomentum`.
-/

@[expose] public noncomputable section

open Bundle Filter Manifold MeasureTheory Set VectorField TauCeti
open scoped ContDiff Manifold Topology InnerProductSpace

namespace Papers.arxiv_2501_19171

/-! ### Dimensional and non-dimensional RSW-MHD parameters and equations -/

section Equations

/-- Non-dimensional and physical parameters for Rotating Shallow Water MHD
(`arXiv:2501.19171v1`, eqs. 227 & 239): fluid Rossby number `Ro`, magnetic Rossby number `Roₘ`,
Froude number `Fr`, Rossby ratio `μ`, Coriolis parameter `f`, and gravitational acceleration `g`. -/
@[ext] structure RswParams where
  /-- Fluid Rossby number `Ro = U / (f L)`. -/
  Ro : ℝ
  /-- Magnetic Rossby number `Roₘ = B₀ / (f L)`. -/
  Roₘ : ℝ
  /-- Froude number `Fr = U / √(g H)`. -/
  Fr : ℝ
  /-- Ratio of fluid to magnetic Rossby numbers `μ = Ro / Roₘ`. -/
  μ : ℝ
  /-- Coriolis parameter `f`. -/
  f : ℝ
  /-- Gravitational acceleration `g`. -/
  g : ℝ
  /-- Non-degeneracy `Ro ≠ 0`. -/
  ro_ne_zero : Ro ≠ 0
  /-- Non-degeneracy `Fr ≠ 0`. -/
  fr_ne_zero : Fr ≠ 0
  /-- Non-degeneracy `μ ≠ 0`. -/
  mu_ne_zero : μ ≠ 0

/-- Geostrophic balance parameter `Ro / Fr²` (`arXiv:2501.19171v1`, line 241). -/
def RswParams.rossbyToFroudeSq (p : RswParams) : ℝ :=
  p.Ro / p.Fr ^ 2

/-- Magnetization regime ratio `Ro / μ²` (`arXiv:2501.19171v1`, Remark 2.3, line 310). -/
def RswParams.rossbyToMagSq (p : RswParams) : ℝ :=
  p.Ro / p.μ ^ 2

/-- Characteristic physical scales for non-dimensionalizing RSW-MHD (`arXiv:2501.19171v1`,
lines 237–241): horizontal length `L`, depth `H`, velocity `U`, magnetic field `B₀`, Coriolis `f`,
and gravity `g`. -/
@[ext] structure RswScaling where
  /-- Characteristic horizontal length scale `L`. -/
  L : ℝ
  /-- Characteristic depth scale `H`. -/
  H : ℝ
  /-- Characteristic horizontal velocity scale `U`. -/
  U : ℝ
  /-- Characteristic magnetic field scale `B₀`. -/
  B₀ : ℝ
  /-- Coriolis parameter `f`. -/
  f : ℝ
  /-- Gravitational acceleration `g`. -/
  g : ℝ
  /-- Positivity `0 < L`. -/
  hL : 0 < L
  /-- Positivity `0 < H`. -/
  hH : 0 < H
  /-- Positivity `0 < U`. -/
  hU : 0 < U
  /-- Positivity `0 < B₀`. -/
  hB₀ : 0 < B₀
  /-- Non-vanishing Coriolis parameter `f ≠ 0`. -/
  hf : f ≠ 0
  /-- Positivity `0 < g`. -/
  hg : 0 < g

/-- Non-dimensional parameters induced by `RswScaling` (`arXiv:2501.19171v1`, lines 237–241). -/
def RswScaling.toParams (s : RswScaling) : RswParams where
  Ro := s.U / (s.f * s.L)
  Roₘ := s.B₀ / (s.f * s.L)
  Fr := s.U / Real.sqrt (s.g * s.H)
  μ := (s.U / (s.f * s.L)) / (s.B₀ / (s.f * s.L))
  f := s.f
  g := s.g
  ro_ne_zero := div_ne_zero s.hU.ne' (mul_ne_zero s.hf s.hL.ne')
  fr_ne_zero := div_ne_zero s.hU.ne' (Real.sqrt_pos.mpr (mul_pos s.hg s.hH)).ne'
  mu_ne_zero := div_ne_zero
    (div_ne_zero s.hU.ne' (mul_ne_zero s.hf s.hL.ne'))
    (div_ne_zero s.hB₀.ne' (mul_ne_zero s.hf s.hL.ne'))

/-- Squared Froude number identity `Fr² = U² / (g H)` (`arXiv:2501.19171v1`, line 238). -/
theorem RswScaling.frSq_eq (s : RswScaling) :
    s.toParams.Fr ^ 2 = s.U ^ 2 / (s.g * s.H) := by
  simp only [RswScaling.toParams, div_pow, Real.sq_sqrt (mul_pos s.hg s.hH).le]

/-- Magnetic-to-fluid Rossby ratio simplifies to `μ = U / B₀` (`arXiv:2501.19171v1`, line 241). -/
theorem RswScaling.mu_eq (s : RswScaling) :
    s.toParams.μ = s.U / s.B₀ := by
  simp only [RswScaling.toParams]
  rw [div_div_div_cancel_right₀ (mul_ne_zero s.hf s.hL.ne')]

/-- Dimensional RSW-MHD momentum residual (`arXiv:2501.19171v1`, eq. 227):
`∂_t u + u · ∇u + f u⊥ + g ∇(η - h) - B · ∇B`. -/
def rswDimMomentumResidual (f g : ℝ) (h : Vec2 → ℝ) (u u_t B : Vec2 → Vec2)
    (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  u_t x + vecAdvect u u x + f • perp (u x) +
    g • grad (fun y ↦ η y - h y) x - vecAdvect B B x

/-- Non-dimensional RSW-MHD momentum residual (`arXiv:2501.19171v1`, eq. 239):
`∂_t u + u · ∇u + (f / Ro) u⊥ + (1 / Fr²) ∇(η - h) - (1 / μ²) B · ∇B`. -/
def rswMomentumResidual (p : RswParams) (h : Vec2 → ℝ) (u u_t B : Vec2 → Vec2)
    (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  u_t x + vecAdvect u u x + (p.f / p.Ro) • perp (u x) +
    (1 / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x - (1 / p.μ ^ 2) • vecAdvect B B x

theorem rswMomentumResidual_def (p : RswParams) (h : Vec2 → ℝ) (u u_t B : Vec2 → Vec2)
    (η : Vec2 → ℝ) (x : Vec2) :
    rswMomentumResidual p h u u_t B η x =
      u_t x + vecAdvect u u x + (p.f / p.Ro) • perp (u x) +
        (1 / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x - (1 / p.μ ^ 2) • vecAdvect B B x := rfl

/-- Continuity equation residual `∂_t η + ∇ · (η u)` (`arXiv:2501.19171v1`, eq. 245). -/
def continuityResidual (η η_t : Vec2 → ℝ) (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  η_t x + div2 (fun y ↦ η y • u y) x

theorem continuityResidual_def (η η_t : Vec2 → ℝ) (u : Vec2 → Vec2) (x : Vec2) :
    continuityResidual η η_t u x = η_t x + div2 (fun y ↦ η y • u y) x := rfl

/-- Magnetic advection residual `∂_t B + u · ∇B - B · ∇u` (`arXiv:2501.19171v1`, eq. 248). -/
def magneticAdvectionResidual (u B B_t : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  B_t x + lieBracketVec2 u B x

theorem magneticAdvectionResidual_def (u B B_t : Vec2 → Vec2) (x : Vec2) :
    magneticAdvectionResidual u B B_t x = B_t x + lieBracketVec2 u B x := rfl

/-- Weighted magnetic divergence `∇ · (η B)` (`arXiv:2501.19171v1`, eq. 254). -/
def weightedMagDiv (η : Vec2 → ℝ) (B : Vec2 → Vec2) (x : Vec2) : ℝ :=
  div2 (fun y ↦ η y • B y) x

theorem weightedMagDiv_def (η : Vec2 → ℝ) (B : Vec2 → Vec2) (x : Vec2) :
    weightedMagDiv η B x = div2 (fun y ↦ η y • B y) x := rfl

/-- Dimensional-to-nondimensional scaling identity (`arXiv:2501.19171v1`, eqs. 227 & 239):
under `u_dim = U u`, `B_dim = B₀ B`, `η_dim = H η`, `h_dim = H h`, `∇_dim = L⁻¹ ∇`,
`∂_{t,dim} = (U / L) ∂_t`, the dimensional momentum residual equals `(U² / L)` times the
non-dimensional momentum residual. -/
theorem rswDim_to_nondim_momentum (s : RswScaling) {h : Vec2 → ℝ} {u u_t B : Vec2 → Vec2}
    {η : Vec2 → ℝ} (x : Vec2)
    (hu : DifferentiableAt ℝ u x) (hB : DifferentiableAt ℝ B x)
    (hη : DifferentiableAt ℝ η x) (hh : DifferentiableAt ℝ h x) :
    let u_dim := fun y ↦ s.U • u y
    let u_t_dim := fun y ↦ (s.U ^ 2 / s.L) • u_t y
    let B_dim := fun y ↦ s.B₀ • B y
    let η_dim := fun y ↦ s.H * η y
    let h_dim := fun y ↦ s.H * h y
    u_t_dim x + (1 / s.L) • vecAdvect u_dim u_dim x + s.f • perp (u_dim x) +
        (s.g / s.L) • grad (fun y ↦ η_dim y - h_dim y) x -
        (1 / s.L) • vecAdvect B_dim B_dim x =
      (s.U ^ 2 / s.L) •
        (u_t x + vecAdvect u u x +
          (1 / s.toParams.Ro) • perp (u x) +
          (1 / s.toParams.Fr ^ 2) • grad (fun y ↦ η y - h y) x -
          (1 / s.toParams.μ ^ 2) • vecAdvect B B x) := by
  intro u_dim u_t_dim B_dim η_dim h_dim
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hB0 : DifferentiableAt ℝ (fun y ↦ B y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB
  have hB1 : DifferentiableAt ℝ (fun y ↦ B y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB
  have hadv_u : vecAdvect u_dim u_dim x = (s.U ^ 2) • vecAdvect u u x := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, u_dim, vecAdvect_apply_zero, advect_def, PiLp.smul_apply,
        smul_eq_mul, partialX_const_mul s.U hu0, partialY_const_mul s.U hu0]
      ring
    · simp only [Fin.mk_one, u_dim, vecAdvect_apply_one, advect_def, PiLp.smul_apply,
        smul_eq_mul, partialX_const_mul s.U hu1, partialY_const_mul s.U hu1]
      ring
  have hadv_B : vecAdvect B_dim B_dim x = (s.B₀ ^ 2) • vecAdvect B B x := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, B_dim, vecAdvect_apply_zero, advect_def, PiLp.smul_apply,
        smul_eq_mul, partialX_const_mul s.B₀ hB0, partialY_const_mul s.B₀ hB0]
      ring
    · simp only [Fin.mk_one, B_dim, vecAdvect_apply_one, advect_def, PiLp.smul_apply,
        smul_eq_mul, partialX_const_mul s.B₀ hB1, partialY_const_mul s.B₀ hB1]
      ring
  have hgrad_ηh : grad (fun y ↦ η_dim y - h_dim y) x = s.H • grad (fun y ↦ η y - h y) x := by
    have hfun : (fun y ↦ η_dim y - h_dim y) = fun y ↦ s.H * (η y - h y) := by
      ext y; simp [η_dim, h_dim]; ring
    rw [hfun]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.smul_apply, smul_eq_mul]
      rw [partialX_const_mul (f := fun y ↦ η y - h y) s.H (hη.sub hh)]
    · simp only [Fin.mk_one, grad_apply_one, PiLp.smul_apply, smul_eq_mul]
      rw [partialY_const_mul (f := fun y ↦ η y - h y) s.H (hη.sub hh)]
  rw [hadv_u, hadv_B, hgrad_ηh, s.frSq_eq, s.mu_eq]
  simp only [u_dim, u_t_dim, perp_smul, RswScaling.toParams]
  have hU : s.U ≠ 0 := s.hU.ne'
  have hL : s.L ≠ 0 := s.hL.ne'
  have hf : s.f ≠ 0 := s.hf
  have hg : s.g ≠ 0 := s.hg.ne'
  have hH : s.H ≠ 0 := s.hH.ne'
  have hB₀ : s.B₀ ≠ 0 := s.hB₀.ne'
  ext i; fin_cases i <;>
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hU, hL, hf, hg, hH, hB₀]

end Equations

/-! ### Euler–Poincaré variational principle and Kelvin–Noether circulation theorem -/

section Variational

private theorem hasDerivAt_cubic_zero (a₀ a₁ a₂ a₃ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3) a₁ 0 := by
  have hid := hasDerivAt_id (0 : ℝ)
  have h1 := ((hasDerivAt_const 0 a₀).add (hid.const_mul a₁)).add
    ((hid.pow 2).const_mul a₂)
  have h2 := h1.add ((hid.pow 3).const_mul a₃)
  have hfn : (fun ε : ℝ ↦ a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3) =
      (((fun _ ↦ a₀) + fun y ↦ a₁ * id y) + fun y ↦ a₂ * (id ^ 2) y) +
        fun y ↦ a₃ * (id ^ 3) y := by
    ext ε; simp
  have hval : 0 + a₁ * 1 + a₂ * ((2 : ℕ) * id (0 : ℝ) ^ (2 - 1) * 1) +
      a₃ * ((3 : ℕ) * id (0 : ℝ) ^ (3 - 1) * 1) = a₁ := by
    simp
  rw [hval] at h2
  rwa [hfn]

/-- RSW-MHD Lagrangian spatial integrand (`arXiv:2501.19171v1`, eqs. 289–292):
`((1/2)|u|² + Ro⁻¹ (u · R) - (2 μ²)⁻¹ |B|² - (2 Fr²)⁻¹ (η - 2 h)) η`. -/
def rswLagrangianDensity (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : ℝ :=
  ((1 / 2 : ℝ) * ‖u x‖ ^ 2 + (1 / p.Ro) * ⟪u x, R x⟫_ℝ -
    (1 / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 - (1 / (2 * p.Fr ^ 2)) * (η x - 2 * h x)) * η x

theorem rswLagrangianDensity_def (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) :
    rswLagrangianDensity p R h u B η x =
      ((1 / 2 : ℝ) * ‖u x‖ ^ 2 + (1 / p.Ro) * ⟪u x, R x⟫_ℝ -
        (1 / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 - (1 / (2 * p.Fr ^ 2)) * (η x - 2 * h x)) * η x := rfl

/-- Normalized velocity variational derivative `η⁻¹ δℓ/δu = u + Ro⁻¹ R =: V`
(`arXiv:2501.19171v1`, eq. 317). -/
def rswVarDerivU (p : RswParams) (R u : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  u x + (1 / p.Ro) • R x

/-- Depth variational derivative
`δℓ/δη = (1/2)|u|² + Ro⁻¹ (u · R) - (2 μ²)⁻¹ |B|² - Fr⁻²(η - h) =: β`
(`arXiv:2501.19171v1`, eq. 319). -/
def rswVarDerivEta (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : ℝ :=
  (1 / 2 : ℝ) * ‖u x‖ ^ 2 + (1 / p.Ro) * ⟪u x, R x⟫_ℝ -
    (1 / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 - (1 / p.Fr ^ 2) * (η x - h x)

/-- Magnetic field variational derivative `δℓ/δB = -(η / μ²) B`
(`arXiv:2501.19171v1`, eq. 321). -/
def rswVarDerivB (p : RswParams) (B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  (-(η x / p.μ ^ 2)) • B x

/-- Exact Gateaux first variation of the RSW-MHD Lagrangian density (`arXiv:2501.19171v1`,
eqs. 316–322) along `(u + ε δu, B + ε δB, η + ε δη)` at `ε = 0`. -/
theorem hasDerivAt_rswLagrangianDensity (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u δu B δB : Vec2 → Vec2) (η δη : Vec2 → ℝ) (x : Vec2) :
    HasDerivAt
      (fun ε : ℝ ↦ rswLagrangianDensity p R h
        (fun y ↦ u y + ε • δu y) (fun y ↦ B y + ε • δB y) (fun y ↦ η y + ε * δη y) x)
      (⟪η x • rswVarDerivU p R u x, δu x⟫_ℝ +
        rswVarDerivEta p R h u B η x * δη x +
        ⟪rswVarDerivB p B η x, δB x⟫_ℝ) 0 := by
  have hu_norm : ∀ ε : ℝ, ‖u x + ε • δu x‖ ^ 2 =
      ‖u x‖ ^ 2 + 2 * ⟪u x, δu x⟫_ℝ * ε + ‖δu x‖ ^ 2 * ε ^ 2 := by
    intro ε
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (δu x) (u x)]
    simp only [RCLike.conj_to_real]
    ring
  have hB_norm : ∀ ε : ℝ, ‖B x + ε • δB x‖ ^ 2 =
      ‖B x‖ ^ 2 + 2 * ⟪B x, δB x⟫_ℝ * ε + ‖δB x‖ ^ 2 * ε ^ 2 := by
    intro ε
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (δB x) (B x)]
    simp only [RCLike.conj_to_real]
    ring
  have hinner_uR : ∀ ε : ℝ, ⟪u x + ε • δu x, R x⟫_ℝ =
      ⟪u x, R x⟫_ℝ + ⟪δu x, R x⟫_ℝ * ε := by
    intro ε
    rw [inner_add_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  have hpoly : (fun ε : ℝ ↦ rswLagrangianDensity p R h
      (fun y ↦ u y + ε • δu y) (fun y ↦ B y + ε • δB y) (fun y ↦ η y + ε * δη y) x) =
      fun ε : ℝ ↦
        (rswLagrangianDensity p R h u B η x) +
        (⟪η x • rswVarDerivU p R u x, δu x⟫_ℝ +
          rswVarDerivEta p R h u B η x * δη x +
          ⟪rswVarDerivB p B η x, δB x⟫_ℝ) * ε +
        (((1 / 2 : ℝ) * ‖δu x‖ ^ 2 - (1 / (2 * p.μ ^ 2)) * ‖δB x‖ ^ 2) * η x +
          (⟪u x, δu x⟫_ℝ + (1 / p.Ro) * ⟪δu x, R x⟫_ℝ -
            (1 / p.μ ^ 2) * ⟪B x, δB x⟫_ℝ - (1 / (2 * p.Fr ^ 2)) * δη x) * δη x) * ε ^ 2 +
        (((1 / 2 : ℝ) * ‖δu x‖ ^ 2 - (1 / (2 * p.μ ^ 2)) * ‖δB x‖ ^ 2) * δη x) * ε ^ 3 := by
    ext ε
    simp only [rswLagrangianDensity, rswVarDerivU, rswVarDerivEta, rswVarDerivB,
      hu_norm ε, hB_norm ε, hinner_uR ε, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_comm (δu x)]
    simp only [RCLike.conj_to_real]
    ring
  rw [hpoly]
  exact hasDerivAt_cubic_zero _ _ _ _

/-- Lin-constrained velocity variation `δu = ∂_t ξ - ad_u ξ = ∂_t ξ + [u, ξ]`
(`arXiv:2501.19171v1`, eq. 328). -/
def linVarU (u ξ_t ξ : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  ξ_t x + lieBracketVec2 u ξ x

/-- Lin-constrained depth variation `δη = -ℒ_ξ η = -∇ · (η ξ)`
(`arXiv:2501.19171v1`, eq. 330). -/
def linVarEta (η : Vec2 → ℝ) (ξ : Vec2 → Vec2) (x : Vec2) : ℝ :=
  -div2 (fun y ↦ η y • ξ y) x

/-- Lin-constrained magnetic variation `δB = ad_ξ B = [ξ, B]`
(`arXiv:2501.19171v1`, eq. 332). -/
def linVarB (B ξ : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  lieBracketVec2 ξ B x

/-- Coordinate-free Euler–Poincaré motion residual in vector representation
(`arXiv:2501.19171v1`, eqs. 360 & 370):
`∂_t V + ℒ_u V - ∇β - μ⁻² ℒ_B B♭`, where `V = u + Ro⁻¹ R` and `β = δℓ/δη`. -/
def rswEulerPoincareResidual (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u u_t B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  let V := rswVarDerivU p R u
  u_t x + (vecAdvect u V x + (V x 0 • grad (fun y ↦ u y 0) x + V x 1 • grad (fun y ↦ u y 1) x)) -
    grad (rswVarDerivEta p R h u B η) x -
    (1 / p.μ ^ 2) • (vecAdvect B B x +
      (B x 0 • grad (fun y ↦ B y 0) x + B x 1 • grad (fun y ↦ B y 1) x))

/-- Equivalence of the Euler–Poincaré motion equation (`arXiv:2501.19171v1`, eq. 370) and the
Cartesian RSW-MHD momentum equation (`arXiv:2501.19171v1`, eq. 239) when `∇⊥ · R = f`. -/
theorem rswEulerPoincare_eq_momentumResidual (p : RswParams) {R : Vec2 → Vec2} {h : Vec2 → ℝ}
    {u u_t B : Vec2 → Vec2} {η : Vec2 → ℝ} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (hR : DifferentiableAt ℝ R x)
    (hB : DifferentiableAt ℝ B x) (hη : DifferentiableAt ℝ η x)
    (hh : DifferentiableAt ℝ h x) (hcor : curl2 R x = p.f) :
    rswEulerPoincareResidual p R h u u_t B η x =
      rswMomentumResidual p h u u_t B η x := by
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hB0 : DifferentiableAt ℝ (fun y ↦ B y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB
  have hB1 : DifferentiableAt ℝ (fun y ↦ B y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB
  have hR0 : DifferentiableAt ℝ (fun y ↦ R y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hR
  have hR1 : DifferentiableAt ℝ (fun y ↦ R y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hR
  have hlieR := lieDeriv_oneForm_vec_eq_curl2_perp_add_grad_inner hu hR
  have hlieB := lieDeriv_oneForm_vec_eq_curl2_perp_add_grad_inner hB hB
  have hselfB := vecAdvect_self_eq_curl2_perp_add_half_grad_normSq hB
  have hu_sq_eq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 := by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
  have hB_sq_eq : (fun y ↦ ‖B y‖ ^ 2) = fun y ↦ B y 0 * B y 0 + B y 1 * B y 1 := by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
  have hu_sq_pt : ∀ y, ‖u y‖ ^ 2 = u y 0 * u y 0 + u y 1 * u y 1 := fun y ↦ congrFun hu_sq_eq y
  have hB_sq_pt : ∀ y, ‖B y‖ ^ 2 = B y 0 * B y 0 + B y 1 * B y 1 := fun y ↦ congrFun hB_sq_eq y
  have hgrad_u_norm : grad (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x =
      u x 0 • grad (fun y ↦ u y 0) x + u x 1 • grad (fun y ↦ u y 1) x := by
    simp only [hu_sq_pt]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partialX_const_mul (f := fun y ↦ u y 0 * u y 0 + u y 1 * u y 1) (1 / 2 : ℝ)
          ((hu0.mul hu0).add (hu1.mul hu1)),
        partialX_add (f := fun y ↦ u y 0 * u y 0) (g := fun y ↦ u y 1 * u y 1)
          (hu0.mul hu0) (hu1.mul hu1),
        partialX_mul (f := fun y ↦ u y 0) hu0 hu0,
        partialX_mul (f := fun y ↦ u y 1) hu1 hu1]
      ring
    · simp only [Fin.mk_one, grad_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partialY_const_mul (f := fun y ↦ u y 0 * u y 0 + u y 1 * u y 1) (1 / 2 : ℝ)
          ((hu0.mul hu0).add (hu1.mul hu1)),
        partialY_add (f := fun y ↦ u y 0 * u y 0) (g := fun y ↦ u y 1 * u y 1)
          (hu0.mul hu0) (hu1.mul hu1),
        partialY_mul (f := fun y ↦ u y 0) hu0 hu0,
        partialY_mul (f := fun y ↦ u y 1) hu1 hu1]
      ring
  have hgrad_B_norm : grad (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x =
      B x 0 • grad (fun y ↦ B y 0) x + B x 1 • grad (fun y ↦ B y 1) x := by
    simp only [hB_sq_pt]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partialX_const_mul (f := fun y ↦ B y 0 * B y 0 + B y 1 * B y 1) (1 / 2 : ℝ)
          ((hB0.mul hB0).add (hB1.mul hB1)),
        partialX_add (f := fun y ↦ B y 0 * B y 0) (g := fun y ↦ B y 1 * B y 1)
          (hB0.mul hB0) (hB1.mul hB1),
        partialX_mul (f := fun y ↦ B y 0) hB0 hB0,
        partialX_mul (f := fun y ↦ B y 1) hB1 hB1]
      ring
    · simp only [Fin.mk_one, grad_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partialY_const_mul (f := fun y ↦ B y 0 * B y 0 + B y 1 * B y 1) (1 / 2 : ℝ)
          ((hB0.mul hB0).add (hB1.mul hB1)),
        partialY_add (f := fun y ↦ B y 0 * B y 0) (g := fun y ↦ B y 1 * B y 1)
          (hB0.mul hB0) (hB1.mul hB1),
        partialY_mul (f := fun y ↦ B y 0) hB0 hB0,
        partialY_mul (f := fun y ↦ B y 1) hB1 hB1]
      ring
  have hd_u2 : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x := by
    have : (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) =
        fun y ↦ (1 / 2 : ℝ) * (u y 0 * u y 0 + u y 1 * u y 1) := by
      ext y; rw [hu_sq_pt y]
    rw [this]; exact ((hu0.mul hu0).add (hu1.mul hu1)).const_mul _
  have hd_uR : DifferentiableAt ℝ (fun y ↦ (1 / p.Ro) * ⟪u y, R y⟫_ℝ) x := by
    have : (fun y ↦ (1 / p.Ro) * ⟪u y, R y⟫_ℝ) =
        fun y ↦ (1 / p.Ro) * (u y 0 * R y 0 + u y 1 * R y 1) := by
      ext y; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [this]; exact ((hu0.mul hR0).add (hu1.mul hR1)).const_mul _
  have hd_B2 : DifferentiableAt ℝ (fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) x := by
    have : (fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) =
        fun y ↦ (1 / p.μ ^ 2) * ((1 / 2 : ℝ) * (B y 0 * B y 0 + B y 1 * B y 1)) := by
      ext y; rw [hB_sq_pt y]; ring
    rw [this]; exact (((hB0.mul hB0).add (hB1.mul hB1)).const_mul _).const_mul _
  have hd_ηh : DifferentiableAt ℝ (fun y ↦ (1 / p.Fr ^ 2) * (η y - h y)) x :=
    (hη.sub hh).const_mul _
  have huR_eq : (fun y ↦ ⟪u y, R y⟫_ℝ) = fun y ↦ u y 0 * R y 0 + u y 1 * R y 1 := by
    ext y; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hβ_fn : rswVarDerivEta p R h u B η =
      fun y ↦ ((1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * ⟪u y, R y⟫_ℝ -
        (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) - (1 / p.Fr ^ 2) * (η y - h y) :=
    funext fun _ ↦ rfl
  have hgrad_β : grad (rswVarDerivEta p R h u B η) x =
      grad (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x +
      (1 / p.Ro) • grad (fun y ↦ ⟪u y, R y⟫_ℝ) x -
      (1 / p.μ ^ 2) • grad (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x -
      (1 / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x := by
    rw [hβ_fn]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [partialX_sub
          (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * ⟪u y, R y⟫_ℝ -
            (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
          (g := fun y ↦ (1 / p.Fr ^ 2) * (η y - h y))
          ((hd_u2.add hd_uR).sub hd_B2) hd_ηh,
        partialX_sub
          (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * ⟪u y, R y⟫_ℝ)
          (g := fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
          (hd_u2.add hd_uR) hd_B2,
        partialX_add
          (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2)
          (g := fun y ↦ (1 / p.Ro) * ⟪u y, R y⟫_ℝ)
          hd_u2 hd_uR,
        partialX_const_mul (f := fun y ↦ η y - h y) (1 / p.Fr ^ 2) (hη.sub hh)]
      have hR_part : partialX (fun y ↦ (1 / p.Ro) * ⟪u y, R y⟫_ℝ) x =
          (1 / p.Ro) * partialX (fun y ↦ ⟪u y, R y⟫_ℝ) x := by
        have hfun : (fun y ↦ (1 / p.Ro) * ⟪u y, R y⟫_ℝ) =
            fun y ↦ (1 / p.Ro) * (u y 0 * R y 0 + u y 1 * R y 1) := by
          ext y; rw [congrFun huR_eq y]
        rw [huR_eq, hfun,
          partialX_const_mul (f := fun y ↦ u y 0 * R y 0 + u y 1 * R y 1) (1 / p.Ro)
            ((hu0.mul hR0).add (hu1.mul hR1))]
      have hB_scale : partialX (fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) x =
          (1 / p.μ ^ 2) * partialX (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x := by
        have hfun : (fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) =
            fun y ↦ (1 / p.μ ^ 2) * ((1 / 2 : ℝ) * ‖B y‖ ^ 2) := by
          ext y; ring
        have hd_half : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x := by
          have : (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) =
              fun y ↦ (1 / 2 : ℝ) * (B y 0 * B y 0 + B y 1 * B y 1) := by
            ext y; rw [hB_sq_pt y]
          rw [this]; exact ((hB0.mul hB0).add (hB1.mul hB1)).const_mul _
        rw [hfun, partialX_const_mul (1 / p.μ ^ 2) hd_half]
      rw [hR_part, hB_scale]
    · simp only [Fin.mk_one, grad_apply_one, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [partialY_sub
          (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * ⟪u y, R y⟫_ℝ -
            (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
          (g := fun y ↦ (1 / p.Fr ^ 2) * (η y - h y))
          ((hd_u2.add hd_uR).sub hd_B2) hd_ηh,
        partialY_sub
          (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * ⟪u y, R y⟫_ℝ)
          (g := fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
          (hd_u2.add hd_uR) hd_B2,
        partialY_add
          (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2)
          (g := fun y ↦ (1 / p.Ro) * ⟪u y, R y⟫_ℝ)
          hd_u2 hd_uR,
        partialY_const_mul (f := fun y ↦ η y - h y) (1 / p.Fr ^ 2) (hη.sub hh)]
      have hR_part : partialY (fun y ↦ (1 / p.Ro) * ⟪u y, R y⟫_ℝ) x =
          (1 / p.Ro) * partialY (fun y ↦ ⟪u y, R y⟫_ℝ) x := by
        have hfun : (fun y ↦ (1 / p.Ro) * ⟪u y, R y⟫_ℝ) =
            fun y ↦ (1 / p.Ro) * (u y 0 * R y 0 + u y 1 * R y 1) := by
          ext y; rw [congrFun huR_eq y]
        rw [huR_eq, hfun,
          partialY_const_mul (f := fun y ↦ u y 0 * R y 0 + u y 1 * R y 1) (1 / p.Ro)
            ((hu0.mul hR0).add (hu1.mul hR1))]
      have hB_scale : partialY (fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) x =
          (1 / p.μ ^ 2) * partialY (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x := by
        have hfun : (fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) =
            fun y ↦ (1 / p.μ ^ 2) * ((1 / 2 : ℝ) * ‖B y‖ ^ 2) := by
          ext y; ring
        have hd_half : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x := by
          have : (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) =
              fun y ↦ (1 / 2 : ℝ) * (B y 0 * B y 0 + B y 1 * B y 1) := by
            ext y; rw [hB_sq_pt y]
          rw [this]; exact ((hB0.mul hB0).add (hB1.mul hB1)).const_mul _
        rw [hfun, partialY_const_mul (1 / p.μ ^ 2) hd_half]
      rw [hR_part, hB_scale]
  have hadv_V : vecAdvect u (rswVarDerivU p R u) x =
      vecAdvect u u x + (1 / p.Ro) • vecAdvect u R x := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, rswVarDerivU, vecAdvect_apply_zero, advect_def, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [partialX_add hu0 (hR0.const_mul (1 / p.Ro)), partialX_const_mul (1 / p.Ro) hR0,
        partialY_add hu0 (hR0.const_mul (1 / p.Ro)), partialY_const_mul (1 / p.Ro) hR0]
      ring
    · simp only [Fin.mk_one, rswVarDerivU, vecAdvect_apply_one, advect_def, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [partialX_add hu1 (hR1.const_mul (1 / p.Ro)), partialX_const_mul (1 / p.Ro) hR1,
        partialY_add hu1 (hR1.const_mul (1 / p.Ro)), partialY_const_mul (1 / p.Ro) hR1]
      ring
  have hterm_R : vecAdvect u R x +
      (R x 0 • grad (fun y ↦ u y 0) x + R x 1 • grad (fun y ↦ u y 1) x) =
      p.f • perp (u x) + grad (fun y ↦ ⟪u y, R y⟫_ℝ) x := by
    rw [hlieR, hcor]
  simp only [rswEulerPoincareResidual, rswMomentumResidual]
  rw [hadv_V, hgrad_β, ← hgrad_B_norm]
  ext i; fin_cases i
  · have hu_c := congrArg (fun v : Vec2 ↦ v 0) hgrad_u_norm
    have hR_c := congrArg (fun v : Vec2 ↦ v 0) hterm_R
    simp only [Fin.zero_eta, rswVarDerivU, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hu_c hR_c ⊢
    linear_combination (1 / p.Ro) * hR_c - hu_c
  · have hu_c := congrArg (fun v : Vec2 ↦ v 1) hgrad_u_norm
    have hR_c := congrArg (fun v : Vec2 ↦ v 1) hterm_R
    simp only [Fin.mk_one, rswVarDerivU, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hu_c hR_c ⊢
    linear_combination (1 / p.Ro) * hR_c - hu_c

/-! ### Kelvin–Noether circulation theorem for RSW-MHD -/

section KelvinNoether

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Coordinate-free Kelvin–Noether circulation theorem for RSW-MHD (`arXiv:2501.19171v1`,
Remark 2.4, eqs. 388–389): around any closed `C¹` loop `γ` (`γ a = γ b`), the exact Bernoulli
gradient `dβ` integrates to zero, leaving only the magnetic Lorentz circulation
`-μ⁻² ∮_γ ℒ_B B♭`. -/
theorem rsw_kelvinNoether_circulation (p : RswParams)
    (u_t_flat u_flat R_form B_flat : SmoothForm I M ℝ 1)
    (β : SmoothForm I M ℝ 0)
    (u B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hem : u_t_flat + SmoothForm.lieDeriv u (u_flat + (1 / p.Ro) • R_form) =
      mextDerivₗ I 0 β - (1 / p.μ ^ 2) • SmoothForm.lieDeriv B B_flat)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ} (hab : γ a = γ b) :
    pathIntegral ((u_t_flat + SmoothForm.lieDeriv u (u_flat + (1 / p.Ro) • R_form) :
        SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) γ a b =
      -(1 / p.μ ^ 2) *
        pathIntegral ((SmoothForm.lieDeriv B B_flat : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1)
          γ a b := by
  have hi1 : IntervalIntegrable
      (fun t ↦ ((mextDerivₗ I 0 β : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) (γ t)
        fun _ ↦ Manifold.curveVelocity I γ t) volume a b :=
    (mextDerivₗ I 0 β).isSmoothForm.of_le (by exact_mod_cast le_top)
      |>.intervalIntegrable_apply_curveVelocity hγ a b
  have hi2 : IntervalIntegrable
      (fun t ↦ (((1 / p.μ ^ 2) • SmoothForm.lieDeriv B B_flat : SmoothForm I M ℝ 1) :
        RoughForm I M ℝ 1) (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume a b :=
    ((1 / p.μ ^ 2) • SmoothForm.lieDeriv B B_flat).isSmoothForm.of_le (by exact_mod_cast le_top)
      |>.intervalIntegrable_apply_curveVelocity hγ a b
  have hsub : ((mextDerivₗ I 0 β - (1 / p.μ ^ 2) • SmoothForm.lieDeriv B B_flat :
      SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) =
      ((mextDerivₗ I 0 β : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) -
        (((1 / p.μ ^ 2) • SmoothForm.lieDeriv B B_flat : SmoothForm I M ℝ 1) :
          RoughForm I M ℝ 1) := by
    rw [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm, sub_eq_add_neg]
  rw [hem, hsub, pathIntegral_sub hi1 hi2, pathIntegral_mextDerivₗ_eq_zero β hγ hab, zero_sub]
  simp only [pathIntegral_def, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

end KelvinNoether

/-- Three-dimensional embedded Lorentz force identity (`arXiv:2501.19171v1`, Remark 2.4, line 394):
for `B₃ = (B₁, B₂, 0)` and `∇₃ × B₃ = (0, 0, ∇⊥ · B)`, the horizontal components of
`-B₃ × (∇₃ × B₃)` coincide with `(∇⊥ · B) B⊥`. -/
theorem vec3CrossB_curl3B_eq_curl2_perp (B : Vec2 → Vec2) (x : Vec2) :
    let B3 : Fin 3 → ℝ := ![B x 0, B x 1, 0]
    let curlB3 : Fin 3 → ℝ := ![0, 0, curl2 B x]
    let negCross : Fin 3 → ℝ :=
      ![-(B3 1 * curlB3 2 - B3 2 * curlB3 1),
        -(B3 2 * curlB3 0 - B3 0 * curlB3 2),
        -(B3 0 * curlB3 1 - B3 1 * curlB3 0)]
    negCross 0 = (curl2 B x • perp (B x)) 0 ∧
      negCross 1 = (curl2 B x • perp (B x)) 1 ∧
      negCross 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [perp_def]; ring
  · simp [perp_def]; ring
  · simp

end Variational

/-! ### Magnetic stream-function formulation -/

section StreamFunction

/-- Magnetic field reconstructed from depth `η` and scalar magnetic stream function `ψ`
(`arXiv:2501.19171v1`, eq. 399): `B = η⁻¹ ∇⊥ ψ`. -/
def magFieldOfStream (η ψ : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  (η x)⁻¹ • gradPerp ψ x

theorem magFieldOfStream_def (η ψ : Vec2 → ℝ) (x : Vec2) :
    magFieldOfStream η ψ x = (η x)⁻¹ • gradPerp ψ x := rfl

/-- For non-vanishing depth `η(x) ≠ 0`, `B = η⁻¹ ∇⊥ ψ` satisfies `η B = ∇⊥ ψ`
(`arXiv:2501.19171v1`, eq. 399). -/
theorem smul_magFieldOfStream {η ψ : Vec2 → ℝ} {x : Vec2} (hη : η x ≠ 0) :
    η x • magFieldOfStream η ψ x = gradPerp ψ x := by
  simp [magFieldOfStream, smul_smul, mul_inv_cancel₀ hη]

/-- Any magnetic field generated by a `C²` stream function `ψ` automatically satisfies the weighted
incompressibility constraint `∇ · (η B) = 0` (`arXiv:2501.19171v1`, eqs. 254 & 399). -/
theorem weightedMagDiv_magFieldOfStream_eq_zero {η ψ : Vec2 → ℝ}
    (hη : ∀ y, η y ≠ 0) (hψ : ContDiff ℝ 2 ψ) (x : Vec2) :
    weightedMagDiv η (magFieldOfStream η ψ) x = 0 := by
  have heq : (fun y ↦ η y • magFieldOfStream η ψ y) = gradPerp ψ :=
    funext fun y ↦ smul_magFieldOfStream (hη y)
  simp only [weightedMagDiv, heq, div2_gradPerp_eq_zero hψ x]

/-- Stream-function RSW-MHD Lagrangian density (`arXiv:2501.19171v1`, eq. 411):
`((1/2)|u|² + Ro⁻¹ (u · R) - (2 μ²)⁻¹ |η⁻¹ ∇⊥ ψ|² - (2 Fr²)⁻¹ (η - 2 h)) η`. -/
def rswStreamLagrangianDensity (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u : Vec2 → Vec2) (η ψ : Vec2 → ℝ) (x : Vec2) : ℝ :=
  rswLagrangianDensity p R h u (magFieldOfStream η ψ) η x

/-- Stream-function RSW-MHD momentum residual (`arXiv:2501.19171v1`, eq. 450):
`∂_t u + u · ∇u + (f / Ro) u⊥ + (1 / Fr²) ∇(η - h) + (η μ²)⁻¹ (∇⊥ · (η⁻¹ ∇⊥ ψ)) ∇ψ
  - μ⁻² ∇(|∇⊥ ψ|² / (2 η²))`. -/
def rswStreamMomentumResidual (p : RswParams) (h : Vec2 → ℝ) (u u_t : Vec2 → Vec2)
    (η ψ : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  let B := magFieldOfStream η ψ
  u_t x + vecAdvect u u x + (p.f / p.Ro) • perp (u x) +
    (1 / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
    (1 / (η x * p.μ ^ 2) * curl2 B x) • grad ψ x -
    (1 / p.μ ^ 2) • grad (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x

/-- Equivalence of the stream-function momentum residual (`arXiv:2501.19171v1`, eq. 450) and the
magnetic-field momentum residual (`arXiv:2501.19171v1`, eq. 239) when `η(x) ≠ 0` and
`B = η⁻¹ ∇⊥ ψ` (`arXiv:2501.19171v1`, eqs. 452–456). -/
theorem rswStreamMomentum_eq_rswMomentum (p : RswParams) {h : Vec2 → ℝ} {u u_t : Vec2 → Vec2}
    {η ψ : Vec2 → ℝ} {x : Vec2}
    (hη_ne : η x ≠ 0) (hη : DifferentiableAt ℝ η x) (hψ : ContDiff ℝ 2 ψ) :
    rswStreamMomentumResidual p h u u_t η ψ x =
      rswMomentumResidual p h u u_t (magFieldOfStream η ψ) η x := by
  have hB : DifferentiableAt ℝ (magFieldOfStream η ψ) x := by
    have hgx : DifferentiableAt ℝ (partialX ψ) x := differentiableAt_partialX hψ x
    have hgy : DifferentiableAt ℝ (partialY ψ) x := differentiableAt_partialY hψ x
    have hgp : DifferentiableAt ℝ (gradPerp ψ) x := by
      have hgp_eq : gradPerp ψ = fun y ↦ (-partialY ψ y) • basisX + (partialX ψ y) • basisY := by
        ext y i; fin_cases i <;> simp [gradPerp_def, basisX_def, basisY_def]
      rw [hgp_eq]
      exact (hgy.neg.smul (differentiableAt_const basisX)).add
        (hgx.smul (differentiableAt_const basisY))
    exact (hη.inv hη_ne).smul hgp
  have hgrad_psi : grad ψ x = -(η x • perp (magFieldOfStream η ψ x)) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.neg_apply, PiLp.smul_apply, perp_apply_zero,
        magFieldOfStream, gradPerp_apply_one, smul_eq_mul]
      field_simp [hη_ne]
    · simp only [Fin.mk_one, grad_apply_one, PiLp.neg_apply, PiLp.smul_apply, perp_apply_one,
        magFieldOfStream, gradPerp_apply_zero, smul_eq_mul]
      field_simp [hη_ne]
  have hself := vecAdvect_self_eq_curl2_perp_add_half_grad_normSq hB
  simp only [rswStreamMomentumResidual, rswMomentumResidual]
  rw [hgrad_psi, hself]
  ext i; fin_cases i <;>
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      field_simp [hη_ne, p.mu_ne_zero]
      ring

/-- Transport of depth `η` (`∂_t η + ∇ · (η u) = 0`) and material advection of the magnetic
stream function `ψ` (`∂_t ψ + u · ∇ψ = 0`) imply the magnetic induction equation
`∂_t B + u · ∇B - B · ∇u = 0` for `B = η⁻¹ ∇⊥ ψ` (`arXiv:2501.19171v1`, eqs. 399–410). -/
theorem stream_advection_implies_mag_advection {u : Vec2 → Vec2} {η η_t ψ ψ_t : Vec2 → ℝ}
    {x : Vec2} (hη_ne : η x ≠ 0)
    (hη : DifferentiableAt ℝ η x) (hu : DifferentiableAt ℝ u x)
    (hψ : ContDiff ℝ 2 ψ) (hψ_t : DifferentiableAt ℝ ψ_t x)
    (hcont : continuityResidual η η_t u x = 0)
    (hadv_ψ : ∀ y, ψ_t y + advect u ψ y = 0) :
    let B := magFieldOfStream η ψ
    let B_t := fun y ↦ (-(η_t y / (η y) ^ 2)) • gradPerp ψ y + (η y)⁻¹ • gradPerp ψ_t y
    magneticAdvectionResidual u B B_t x = 0 := by
  intro B B_t
  have hd_zero : fderiv ℝ (fun y ↦ ψ_t y + advect u ψ y) x = 0 := by
    have heq0 : (fun y ↦ ψ_t y + advect u ψ y) = fun _ ↦ (0 : ℝ) := funext hadv_ψ
    rw [heq0]; simp
  have hpx_zero : partialX (fun y ↦ ψ_t y + advect u ψ y) x = 0 := by
    simp [partialX_def, hd_zero]
  have hpy_zero : partialY (fun y ↦ ψ_t y + advect u ψ y) x = 0 := by
    simp [partialY_def, hd_zero]
  have hsymm : partialX (partialY ψ) x = partialY (partialX ψ) x :=
    partialX_partialY_eq hψ x
  have hgx : DifferentiableAt ℝ (partialX ψ) x := differentiableAt_partialX hψ x
  have hgy : DifferentiableAt ℝ (partialY ψ) x := differentiableAt_partialY hψ x
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hadv_eq : advect u ψ = fun y ↦ u y 0 * partialX ψ y + u y 1 * partialY ψ y := by
    ext y; simp [advect_def]
  have hpx_adv : partialX (advect u ψ) x =
      partialX (fun y ↦ u y 0) x * partialX ψ x + u x 0 * partialX (partialX ψ) x +
      (partialX (fun y ↦ u y 1) x * partialY ψ x + u x 1 * partialX (partialY ψ) x) := by
    rw [hadv_eq,
      partialX_add (f := fun y ↦ u y 0 * partialX ψ y) (g := fun y ↦ u y 1 * partialY ψ y)
        (hu0.mul hgx) (hu1.mul hgy),
      partialX_mul (f := fun y ↦ u y 0) hu0 hgx,
      partialX_mul (f := fun y ↦ u y 1) hu1 hgy]
    ring
  have hpy_adv : partialY (advect u ψ) x =
      partialY (fun y ↦ u y 0) x * partialX ψ x + u x 0 * partialY (partialX ψ) x +
      (partialY (fun y ↦ u y 1) x * partialY ψ x + u x 1 * partialY (partialY ψ) x) := by
    rw [hadv_eq,
      partialY_add (f := fun y ↦ u y 0 * partialX ψ y) (g := fun y ↦ u y 1 * partialY ψ y)
        (hu0.mul hgx) (hu1.mul hgy),
      partialY_mul (f := fun y ↦ u y 0) hu0 hgx,
      partialY_mul (f := fun y ↦ u y 1) hu1 hgy]
    ring
  have hpx_sum : partialX ψ_t x + partialX (advect u ψ) x = 0 := by
    have hdiff_adv' : DifferentiableAt ℝ (advect u ψ) x := by
      rw [hadv_eq]; exact (hu0.mul hgx).add (hu1.mul hgy)
    exact (partialX_add hψ_t hdiff_adv').symm.trans hpx_zero
  have hpy_sum : partialY ψ_t x + partialY (advect u ψ) x = 0 := by
    have hdiff_adv' : DifferentiableAt ℝ (advect u ψ) x := by
      rw [hadv_eq]; exact (hu0.mul hgx).add (hu1.mul hgy)
    exact (partialY_add hψ_t hdiff_adv').symm.trans hpy_zero
  have hcont_exp : η_t x + (η x * (partialX (fun y ↦ u y 0) x + partialY (fun y ↦ u y 1) x) +
      (u x 0 * partialX η x + u x 1 * partialY η x)) = 0 := by
    have hdiv := div2_smul_eq hη hu
    simpa only [continuityResidual_def, hdiv, div2_def, advect_def] using hcont
  have hB0_eq : (fun y ↦ B y 0) = fun y ↦ -(η y)⁻¹ * partialY ψ y := by
    ext y; simp [B, magFieldOfStream, gradPerp_def]
  have hB1_eq : (fun y ↦ B y 1) = fun y ↦ (η y)⁻¹ * partialX ψ y := by
    ext y; simp [B, magFieldOfStream, gradPerp_def]
  have h_mul_inv : (fun y ↦ η y * (η y)⁻¹) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    (hη.continuousAt.eventually_ne hη_ne).mono fun y hy ↦ mul_inv_cancel₀ hy
  have hinvX : partialX (fun y ↦ (η y)⁻¹) x = -(partialX η x / (η x) ^ 2) := by
    have h0 : partialX (fun y ↦ η y * (η y)⁻¹) x = 0 := by
      simp [partialX_def, h_mul_inv.fderiv_eq]
    have hm := partialX_mul (g := fun y ↦ (η y)⁻¹) hη (hη.inv hη_ne)
    have hlin : η x * partialX (fun y ↦ (η y)⁻¹) x + (η x)⁻¹ * partialX η x = 0 := hm.symm.trans h0
    have hlin' : (η x) ^ 2 * partialX (fun y ↦ (η y)⁻¹) x + partialX η x = 0 := by
      calc (η x) ^ 2 * partialX (fun y ↦ (η y)⁻¹) x + partialX η x
          = η x * (η x * partialX (fun y ↦ (η y)⁻¹) x + (η x)⁻¹ * partialX η x) := by
              field_simp [hη_ne]
        _ = 0 := by rw [hlin, mul_zero]
    rw [← neg_div, eq_div_iff (pow_ne_zero 2 hη_ne), mul_comm, eq_neg_of_add_eq_zero_left hlin']
  have hinvY : partialY (fun y ↦ (η y)⁻¹) x = -(partialY η x / (η x) ^ 2) := by
    have h0 : partialY (fun y ↦ η y * (η y)⁻¹) x = 0 := by
      simp [partialY_def, h_mul_inv.fderiv_eq]
    have hm := partialY_mul (g := fun y ↦ (η y)⁻¹) hη (hη.inv hη_ne)
    have hlin : η x * partialY (fun y ↦ (η y)⁻¹) x + (η x)⁻¹ * partialY η x = 0 := hm.symm.trans h0
    have hlin' : (η x) ^ 2 * partialY (fun y ↦ (η y)⁻¹) x + partialY η x = 0 := by
      calc (η x) ^ 2 * partialY (fun y ↦ (η y)⁻¹) x + partialY η x
          = η x * (η x * partialY (fun y ↦ (η y)⁻¹) x + (η x)⁻¹ * partialY η x) := by
              field_simp [hη_ne]
        _ = 0 := by rw [hlin, mul_zero]
    rw [← neg_div, eq_div_iff (pow_ne_zero 2 hη_ne), mul_comm, eq_neg_of_add_eq_zero_left hlin']
  have hpx_B0 : partialX (fun y ↦ B y 0) x =
      -((-(partialX η x / (η x) ^ 2)) * partialY ψ x + (η x)⁻¹ * partialX (partialY ψ) x) := by
    rw [hB0_eq]
    have hneg_eq : (fun y ↦ -(η y)⁻¹ * partialY ψ y) = fun y ↦ -((η y)⁻¹ * partialY ψ y) := by
      ext y; ring
    rw [hneg_eq, partialX_neg, partialX_mul (f := fun y ↦ (η y)⁻¹) (hη.inv hη_ne) hgy, hinvX]
    ring
  have hpy_B0 : partialY (fun y ↦ B y 0) x =
      -((-(partialY η x / (η x) ^ 2)) * partialY ψ x + (η x)⁻¹ * partialY (partialY ψ) x) := by
    rw [hB0_eq]
    have hneg_eq : (fun y ↦ -(η y)⁻¹ * partialY ψ y) = fun y ↦ -((η y)⁻¹ * partialY ψ y) := by
      ext y; ring
    rw [hneg_eq, partialY_neg, partialY_mul (f := fun y ↦ (η y)⁻¹) (hη.inv hη_ne) hgy, hinvY]
    ring
  have hpx_B1 : partialX (fun y ↦ B y 1) x =
      -(partialX η x / (η x) ^ 2) * partialX ψ x + (η x)⁻¹ * partialX (partialX ψ) x := by
    rw [hB1_eq, partialX_mul (f := fun y ↦ (η y)⁻¹) (hη.inv hη_ne) hgx, hinvX]
    ring
  have hpy_B1 : partialY (fun y ↦ B y 1) x =
      -(partialY η x / (η x) ^ 2) * partialX ψ x + (η x)⁻¹ * partialY (partialX ψ) x := by
    rw [hB1_eq, partialY_mul (f := fun y ↦ (η y)⁻¹) (hη.inv hη_ne) hgx, hinvY]
    ring
  ext i; fin_cases i
  · change B_t x 0 + (u x 0 * partialX (fun y ↦ B y 0) x + u x 1 * partialY (fun y ↦ B y 0) x -
        (B x 0 * partialX (fun y ↦ u y 0) x + B x 1 * partialY (fun y ↦ u y 0) x)) = 0
    rw [hpx_B0, hpy_B0]
    simp only [B_t, B, magFieldOfStream, gradPerp_apply_zero, gradPerp_apply_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hpy_t : partialY ψ_t x = -partialY (advect u ψ) x := by linarith
    rw [hpy_t, hpy_adv, hsymm]
    have hη_t : η_t x = -(η x * (partialX (fun y ↦ u y 0) x + partialY (fun y ↦ u y 1) x) +
        (u x 0 * partialX η x + u x 1 * partialY η x)) := by linarith
    rw [hη_t]
    field_simp [hη_ne]
    ring
  · change B_t x 1 + (u x 0 * partialX (fun y ↦ B y 1) x + u x 1 * partialY (fun y ↦ B y 1) x -
        (B x 0 * partialX (fun y ↦ u y 1) x + B x 1 * partialY (fun y ↦ u y 1) x)) = 0
    rw [hpx_B1, hpy_B1]
    simp only [B_t, B, magFieldOfStream, gradPerp_apply_zero, gradPerp_apply_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hpx_t : partialX ψ_t x = -partialX (advect u ψ) x := by linarith
    rw [hpx_t, hpx_adv, hsymm]
    have hη_t : η_t x = -(η x * (partialX (fun y ↦ u y 0) x + partialY (fun y ↦ u y 1) x) +
        (u x 0 * partialX η x + u x 1 * partialY η x)) := by linarith
    rw [hη_t]
    field_simp [hη_ne]
    ring

end StreamFunction

end Papers.arxiv_2501_19171
