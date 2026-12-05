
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

public import Papers.arxiv_2503_23831.ShapeCalculus
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Governing Equations and Numerical Discretization of the Rayleigh–Bénard–Stefan System

Formalizes Section 2 (`\label{sec:equations}`) of Fullana, Quirós Rodríguez, Le Chenadec, and
Sayadi (`arXiv:2503.23831v1`): dimensionless numbers (`\eqref{eq:Prandlt number}`,
`\eqref{eq:Rayleight number}`, `\eqref{eq:stefan_number}`, `\eqref{eq:Rae}`, `\eqref{eq:avh}`),
the coupled Boussinesq Navier–Stokes and two-phase Stefan forward problem (`\eqref{FP}`),
normal velocity extension and its upwind CFL maximum principle (`\eqref{eq:velo_extension}`–
`\eqref{eq:discrete_velo}`), Mikula's conservative/non-conservative level-set advection splitting
and semi-implicit M-matrix invertibility (`\eqref{eq:mikula0}`–`\eqref{eq:mikula7}`), and a
planar steady conduction solution witness.

## Main declarations

- `Papers.«arxiv-2503.23831».prandtlNumber`, `rayleighNumber`, `stefanNumber`,
  `averageFluidHeight`, `effectiveRayleighNumber`, `criticalRayleighNumber`: dimensionless
  parameters and Rayleigh–Bénard instability threshold (`\eqref{eq:Prandlt number}`–
  `\eqref{eq:avh}`).
- `Papers.«arxiv-2503.23831».PhysicalParams`, `ForwardFields`, `IsForwardSolution`: the
  coupled Boussinesq–Stefan forward problem (`\eqref{FP}`).
- `Papers.«arxiv-2503.23831».stefan_normal_velocity_equiv`: equivalence between the normal
  Stefan condition (`\eqref{eq:stefan condition}`) and the level-set Stefan PDE (`FP.j`).
- `Papers.«arxiv-2503.23831».upwindStep2D`, `upwindStep2D_convex_bounds`: first-order upwind
  velocity extension (`\eqref{eq:discrete_velo}`) and discrete maximum principle under CFL.
- `Papers.«arxiv-2503.23831».div_smul_field_product_rule`, `mikulaImplicitOperator`,
  `mikulaImplicitOperator_nonneg_of_nonneg`, `mikulaImplicitOperator_injective`: Mikula
  advection identity (`\eqref{eq:mikula1}`) and semi-implicit linear system (`\eqref{eq:mikula7}`).

## Source correspondence

- `RB.tex` (`\label{sec:equations}`):
  - `\eqref{eq:Prandlt number}`: `prandtlNumber`.
  - `\eqref{eq:Rayleight number}`: `rayleighNumber`.
  - `\eqref{eq:stefan_number}`: `stefanNumber`.
  - `\eqref{eq:Rae}`, `\eqref{eq:avh}`: `effectiveRayleighNumber`, `averageFluidHeight`.
  - `\eqref{eq:boussinesq}`, `\eqref{eq:boussinesq2}`, `\eqref{eq:melting}`,
    `\eqref{eq:stefan condition}`, `\eqref{FP}`: `IsForwardSolution`,
    `stefan_normal_velocity_equiv`.
  - `\eqref{eq:discrete_velo}`: `upwindStep2D`, `upwindStep2D_convex_bounds`.
  - `\eqref{eq:mikula0}`–`\eqref{eq:mikula7}`: `div_smul_field_product_rule`,
    `mikulaImplicitOperator_nonneg_of_nonneg`, `mikulaImplicitOperator_injective`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Topology InnerProductSpace

namespace Papers.arxiv_2503_23831

/-! ### 1. Dimensionless Numbers and Effective Rayleigh Threshold -/

/-- Prandtl number `Pr = ν / k` (`\eqref{eq:Prandlt number}`). -/
noncomputable def prandtlNumber (ν k : ℝ) : ℝ := ν / k

/-- Global Rayleigh number `Ra = (g α_t ΔT H³) / (ν k)` (`\eqref{eq:Rayleight number}`). -/
noncomputable def rayleighNumber (g α_t ΔT H ν k : ℝ) : ℝ :=
  (g * α_t * ΔT * H ^ 3) / (ν * k)

/-- Stefan number `St = (k ΔT) / L_H` (`\eqref{eq:stefan_number}`). -/
noncomputable def stefanNumber (k ΔT L_H : ℝ) : ℝ := (k * ΔT) / L_H

/-- Horizontally averaged fluid height `h̄(t) = b⁻¹ ∫_0^b h(x, t) dx` (`\eqref{eq:avh}`). -/
noncomputable def averageFluidHeight (b : ℝ) (h : ℝ → ℝ) : ℝ :=
  b⁻¹ * ∫ x in (0 : ℝ)..b, h x

/-- Effective Rayleigh number `Ra_e = Ra (1 - T_M) h̄³` (`\eqref{eq:Rae}`). -/
noncomputable def effectiveRayleighNumber (Ra T_M h_bar : ℝ) : ℝ :=
  Ra * (1 - T_M) * h_bar ^ 3

/-- Critical effective Rayleigh threshold `Ra_c = 1707.76` for onset of convection (line 317). -/
def criticalRayleighNumber : ℝ := 1707.76

lemma prandtlNumber_pos {ν k : ℝ} (hν : 0 < ν) (hk : 0 < k) :
    0 < prandtlNumber ν k :=
  div_pos hν hk

lemma rayleighNumber_pos {g α_t ΔT H ν k : ℝ}
    (hg : 0 < g) (hα : 0 < α_t) (hΔ : 0 < ΔT) (hH : 0 < H) (hν : 0 < ν) (hk : 0 < k) :
    0 < rayleighNumber g α_t ΔT H ν k := by
  unfold rayleighNumber
  positivity

lemma stefanNumber_pos {k ΔT L_H : ℝ} (hk : 0 < k) (hΔ : 0 < ΔT) (hL : 0 < L_H) :
    0 < stefanNumber k ΔT L_H := by
  unfold stefanNumber
  positivity

@[simp]
lemma effectiveRayleighNumber_zero_melting (Ra h_bar : ℝ) :
    effectiveRayleighNumber Ra 0 h_bar = Ra * h_bar ^ 3 := by
  simp [effectiveRayleighNumber]

lemma effectiveRayleighNumber_strictMono_height {Ra T_M h₁ h₂ : ℝ}
    (hRa : 0 < Ra) (hTM : T_M < 1) (hh₁ : 0 ≤ h₁) (hh₁₂ : h₁ < h₂) :
    effectiveRayleighNumber Ra T_M h₁ < effectiveRayleighNumber Ra T_M h₂ := by
  unfold effectiveRayleighNumber
  have h1m : 0 < Ra * (1 - T_M) := mul_pos hRa (sub_pos.mpr hTM)
  have hcube : h₁ ^ 3 < h₂ ^ 3 := pow_lt_pow_left₀ hh₁₂ hh₁ (by decide)
  exact mul_lt_mul_of_pos_left hcube h1m

lemma benchmark_subcritical_ra1e4 :
    effectiveRayleighNumber (10 ^ 4 : ℝ) 0 (1 / 2) < criticalRayleighNumber := by
  norm_num [effectiveRayleighNumber, criticalRayleighNumber]

lemma benchmark_supercritical_ra1e5 :
    criticalRayleighNumber < effectiveRayleighNumber (10 ^ 5 : ℝ) 0 (1 / 2) := by
  norm_num [effectiveRayleighNumber, criticalRayleighNumber]

/-! ### 2. Boussinesq–Stefan Forward Problem (`\eqref{FP}`) -/

/-- Physical and geometric parameters of the Rayleigh–Bénard–Stefan problem (Section 2). -/
structure PhysicalParams where
  /-- Horizontal aspect ratio `b > 0`. -/
  aspectRatio : ℝ
  /-- System height `H > 0`. -/
  height : ℝ
  /-- Prandtl number `Pr > 0`. -/
  prandtl : ℝ
  /-- Rayleigh number `Ra > 0`. -/
  rayleigh : ℝ
  /-- Stefan number `St > 0`. -/
  stefan : ℝ
  /-- Bottom wall temperature `T_b`. -/
  bottomTemp : ℝ
  /-- Melting temperature `T_M < T_b`. -/
  meltingTemp : ℝ
  /-- Initial flat interface height `h₀ ∈ (0, H)`. -/
  initHeight : ℝ
  aspectRatio_pos : 0 < aspectRatio
  height_pos : 0 < height
  prandtl_pos : 0 < prandtl
  rayleigh_pos : 0 < rayleigh
  stefan_pos : 0 < stefan
  meltingTemp_lt_bottomTemp : meltingTemp < bottomTemp
  initHeight_pos : 0 < initHeight
  initHeight_lt_height : initHeight < height

/-- Time-dependent state fields `(T_S, T_L, u, p, φ)` of the forward Boussinesq–Stefan system. -/
structure ForwardFields where
  /-- Solid-phase temperature field `T_S(t, x)`. -/
  tempSolid : ℝ → Vec2 → ℝ
  /-- Liquid-phase temperature field `T_L(t, x)`. -/
  tempLiquid : ℝ → Vec2 → ℝ
  /-- Liquid velocity field `u(t, x)`. -/
  velocity : ℝ → Vec2 → Vec2
  /-- Liquid pressure field `p(t, x)`. -/
  pressure : ℝ → Vec2 → ℝ
  /-- Signed-distance level-set function `φ(t, x)`. -/
  levelSet : ℝ → Vec2 → ℝ

/-- Liquid domain `Ω_L(t) = {x | 0 < φ(t, x)}`. -/
def liquidDomain (φ : ℝ → Vec2 → ℝ) (t : ℝ) : Set Vec2 :=
  {x | 0 < φ t x}

/-- Solid domain `Ω_S(t) = {x | φ(t, x) < 0}`. -/
def solidDomain (φ : ℝ → Vec2 → ℝ) (t : ℝ) : Set Vec2 :=
  {x | φ t x < 0}

/-- Moving interface `Γ(t) = {x | φ(t, x) = 0}`. -/
def interfaceSet (φ : ℝ → Vec2 → ℝ) (t : ℝ) : Set Vec2 :=
  {x | φ t x = 0}

/-- Convective acceleration `(u · ∇) u` of a 2D velocity field `u`. -/
noncomputable def vecConvection2 (u : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  fderiv ℝ u x (u x)

/-- Componentwise vector Laplacian `∇² u = (∇² u₀, ∇² u₁)` on `Vec2`. -/
noncomputable def vecLaplacian2 (u : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  mkVec2 (laplacian2 (fun y ↦ u y 0) x) (laplacian2 (fun y ↦ u y 1) x)

/-- Vertical unit basis vector `e_y = (0, 1)` in `Vec2`. -/
noncomputable def unitEy : Vec2 := mkVec2 0 1

/-- Jump in normal temperature gradient `[∇T]^S_L · n = ∂T_S/∂n - ∂T_L/∂n`
(`\eqref{eq:stefan condition}`). -/
noncomputable def normalGradJump (φ T_S T_L : Vec2 → ℝ) (x : Vec2) : ℝ :=
  normalDeriv φ T_S x - normalDeriv φ T_L x

/-- Predicate characterizing classical solutions of the forward Boussinesq–Stefan problem
`\eqref{FP}` (`FP.a`–`FP.d`, `FP.f`–`FP.k`) with `St = 1` on `[0, t_f]`. -/
def IsForwardSolution (P : PhysicalParams) (t_f : ℝ) (w : ℝ → ℝ)
    (T₀ φ₀ : Vec2 → ℝ) (F : ForwardFields) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x ∈ solidDomain F.levelSet t,
    deriv (fun s ↦ F.tempSolid s x) t = laplacian2 (F.tempSolid t) x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x ∈ liquidDomain F.levelSet t,
    P.prandtl⁻¹ • (deriv (fun s ↦ F.velocity s x) t + vecConvection2 (F.velocity t) x) =
      -grad2 (F.pressure t) x + (P.rayleigh * F.tempLiquid t x) • unitEy +
        vecLaplacian2 (F.velocity t) x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x ∈ liquidDomain F.levelSet t,
    div2 (F.velocity t) x = 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x ∈ liquidDomain F.levelSet t,
    deriv (fun s ↦ F.tempLiquid s x) t + inner ℝ (F.velocity t x) (grad2 (F.tempLiquid t) x) =
      laplacian2 (F.tempLiquid t) x) ∧
  (∀ x ∈ solidDomain F.levelSet 0, F.tempSolid 0 x = T₀ x) ∧
  (∀ x ∈ liquidDomain F.levelSet 0, F.tempLiquid 0 x = T₀ x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x : ℝ,
    F.tempSolid t (mkVec2 x P.height) = w x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x : ℝ,
    F.tempLiquid t (mkVec2 x 0) = P.bottomTemp) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x ∈ interfaceSet F.levelSet t,
    F.tempSolid t x = P.meltingTemp ∧ F.tempLiquid t x = P.meltingTemp) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) t_f, ∀ x ∈ interfaceSet F.levelSet t,
    deriv (fun s ↦ F.levelSet s x) t =
      -inner ℝ (grad2 (F.tempSolid t) x - grad2 (F.tempLiquid t) x) (grad2 (F.levelSet t) x)) ∧
  (∀ x : Vec2, F.levelSet 0 x = φ₀ x)

/-! ### 3. Isotherm Tangential Orthogonality and Stefan Normal Velocity Bridge -/

/-- Along an isotherm curve `T(γ(s)) = T_M`, the gradient `∇T` is orthogonal to the unit
tangent `τ(ξ)`. -/
theorem tangential_grad_eq_zero_of_const_on_curve {b : ℝ} (γ : PeriodicCurve2D b)
    {T : Vec2 → ℝ} {T_M ξ : ℝ} (hT_diff : DifferentiableAt ℝ T (γ.pos ξ))
    (hT_const : ∀ s, T (γ.pos s) = T_M) :
    inner ℝ (grad2 T (γ.pos ξ)) (unitTangent γ ξ) = 0 := by
  have h1ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hγ_deriv : HasDerivAt γ.pos (deriv γ.pos ξ) ξ :=
    ((γ.contDiff.of_le (by norm_num)).differentiable h1ne ξ).hasDerivAt
  have hcomp := hasDerivAt_comp_vec2 hT_diff hγ_deriv
  have hzero : deriv (fun s ↦ T (γ.pos s)) ξ = 0 := by
    have heq : (fun s ↦ T (γ.pos s)) = fun _ ↦ T_M := funext hT_const
    rw [heq, deriv_const]
  rw [hcomp.deriv] at hzero
  rw [unitTangent_def, inner_smul_right, hzero, mul_zero]

/-- In `ℝ²`, any vector `g` orthogonal to a unit vector `τ` is proportional to any unit vector `n`
orthogonal to `τ`: `g = ⟨g, n⟩ • n`. -/
theorem vec2_eq_inner_smul_normal_of_orth {τ n g : Vec2}
    (hτ : ‖τ‖ = 1) (hn : ‖n‖ = 1) (hτn : inner ℝ τ n = 0) (hτg : inner ℝ τ g = 0) :
    g = inner ℝ g n • n := by
  have hτ_sq : τ 0 ^ 2 + τ 1 ^ 2 = 1 := by
    have h := norm_sq_vec2 τ; rw [hτ, one_pow] at h; exact h.symm
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h := norm_sq_vec2 n; rw [hn, one_pow] at h; exact h.symm
  rw [inner_vec2] at hτn hτg
  have hcross : g 0 * n 1 - g 1 * n 0 = 0 := by
    calc g 0 * n 1 - g 1 * n 0
      _ = (g 0 * n 1 - g 1 * n 0) * (τ 0 ^ 2 + τ 1 ^ 2) := by rw [hτ_sq]; ring
      _ = τ 0 * (n 1 * (τ 0 * g 0 + τ 1 * g 1) - g 1 * (τ 0 * n 0 + τ 1 * n 1)) +
            τ 1 * (-n 0 * (τ 0 * g 0 + τ 1 * g 1) + g 0 * (τ 0 * n 0 + τ 1 * n 1)) := by ring
      _ = 0 := by rw [hτg, hτn]; ring
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, inner_vec2]
  fin_cases i <;> dsimp
  · calc g 0 = g 0 * (n 0 ^ 2 + n 1 ^ 2) - n 1 * (g 0 * n 1 - g 1 * n 0) := by
          rw [hn_sq, hcross]; ring
      _ = (g 0 * n 0 + g 1 * n 1) * n 0 := by ring
  · calc g 1 = g 1 * (n 0 ^ 2 + n 1 ^ 2) + n 0 * (g 0 * n 1 - g 1 * n 0) := by
          rw [hn_sq, hcross]; ring
      _ = (g 0 * n 0 + g 1 * n 1) * n 1 := by ring

/-- Equivalence between the normal Stefan law `v = [∇T]^S_L · n` (`\eqref{eq:stefan condition}`
with `St = 1`) coupled to `∂_t φ + v ‖∇φ‖ = 0`, and the level-set Stefan equation `(FP.j)`
`∂_t φ = -⟨∇T_S - ∇T_L, ∇φ⟩`. -/
theorem stefan_normal_velocity_equiv {φ T_S T_L : Vec2 → ℝ} {x : Vec2} {φ_t v : ℝ}
    (hφ : grad2 φ x ≠ 0) (hv : v = normalGradJump φ T_S T_L x) :
    φ_t + v * ‖grad2 φ x‖ = 0 ↔
      φ_t = -inner ℝ (grad2 T_S x - grad2 T_L x) (grad2 φ x) := by
  have hnorm : ‖grad2 φ x‖ ≠ 0 := norm_ne_zero_iff.mpr hφ
  have hjump : normalGradJump φ T_S T_L x * ‖grad2 φ x‖ =
      inner ℝ (grad2 T_S x - grad2 T_L x) (grad2 φ x) := by
    rw [normalGradJump, normalDeriv_def, normalDeriv_def, unitNormal_def]
    rw [← inner_sub_left, inner_smul_right]
    field_simp [hnorm]
  rw [hv, hjump]
  constructor <;> intro h <;> linarith

/-! ### 4. First-Order Upwind Velocity Extension (`\eqref{eq:discrete_velo}`) -/

/-- Positive part `(x)⁺ = max(0, x)` (line 240). -/
def posPart (x : ℝ) : ℝ := max 0 x

/-- Negative part `(x)⁻ = min(0, x)` (line 240). -/
def negPart (x : ℝ) : ℝ := min 0 x

lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

lemma negPart_nonpos (x : ℝ) : negPart x ≤ 0 := min_le_left 0 x

lemma posPart_add_negPart (x : ℝ) : posPart x + negPart x = x := by
  unfold posPart negPart
  rcases le_total 0 x with hx | hx
  · simp [max_eq_right hx, min_eq_left hx]
  · simp [max_eq_left hx, min_eq_right hx]

lemma posPart_sub_negPart (x : ℝ) : posPart x - negPart x = |x| := by
  unfold posPart negPart
  rcases le_total 0 x with hx | hx
  · simp [max_eq_right hx, min_eq_left hx, abs_of_nonneg hx]
  · simp [max_eq_left hx, min_eq_right hx, abs_of_nonpos hx]

/-- One forward-Euler first-order upwind step (`\eqref{eq:discrete_velo}`, lines 234–239) on a
periodic `Nx × Ny` grid. -/
noncomputable def upwindStep2D {Nx Ny : ℕ} (τ Δ : ℝ) (S nx ny F : ZMod Nx × ZMod Ny → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) : ℝ :=
  F (i, j) - τ *
    (posPart (S (i, j) * nx (i, j)) * ((F (i, j) - F (i - 1, j)) / Δ) +
     negPart (S (i, j) * nx (i, j)) * ((F (i + 1, j) - F (i, j)) / Δ) +
     posPart (S (i, j) * ny (i, j)) * ((F (i, j) - F (i, j - 1)) / Δ) +
     negPart (S (i, j) * ny (i, j)) * ((F (i, j + 1) - F (i, j)) / Δ))

/-- **Discrete Maximum Principle for Upwind Velocity Extension (`\eqref{eq:discrete_velo}`):**
Under the CFL condition `(τ / Δ) (|S_{i,j} n^x_{i,j}| + |S_{i,j} n^y_{i,j}|) ≤ 1` with `τ ≥ 0`
and `Δ > 0`, every updated value `F^{n+1}_{i,j}` lies in `[m, M]` whenever `m ≤ F^n ≤ M`. -/
theorem upwindStep2D_convex_bounds {Nx Ny : ℕ} {τ Δ m M : ℝ}
    {S nx ny F : ZMod Nx × ZMod Ny → ℝ}
    (hτ : 0 ≤ τ) (hΔ : 0 < Δ)
    (hbounds : ∀ p, m ≤ F p ∧ F p ≤ M)
    (hcfl : ∀ i j, (τ / Δ) * (|S (i, j) * nx (i, j)| + |S (i, j) * ny (i, j)|) ≤ 1)
    (i : ZMod Nx) (j : ZMod Ny) :
    m ≤ upwindStep2D τ Δ S nx ny F i j ∧ upwindStep2D τ Δ S nx ny F i j ≤ M := by
  set cx := S (i, j) * nx (i, j)
  set cy := S (i, j) * ny (i, j)
  set α₁ := (τ / Δ) * posPart cx
  set α₂ := (τ / Δ) * (-negPart cx)
  set α₃ := (τ / Δ) * posPart cy
  set α₄ := (τ / Δ) * (-negPart cy)
  set α₀ := 1 - (α₁ + α₂ + α₃ + α₄)
  have hα₁ : 0 ≤ α₁ := mul_nonneg (div_nonneg hτ hΔ.le) (posPart_nonneg cx)
  have hα₂ : 0 ≤ α₂ := mul_nonneg (div_nonneg hτ hΔ.le) (neg_nonneg.mpr (negPart_nonpos cx))
  have hα₃ : 0 ≤ α₃ := mul_nonneg (div_nonneg hτ hΔ.le) (posPart_nonneg cy)
  have hα₄ : 0 ≤ α₄ := mul_nonneg (div_nonneg hτ hΔ.le) (neg_nonneg.mpr (negPart_nonpos cy))
  have hsum : α₁ + α₂ + α₃ + α₄ = (τ / Δ) * (|cx| + |cy|) := by
    dsimp [α₁, α₂, α₃, α₄]
    rw [← posPart_sub_negPart cx, ← posPart_sub_negPart cy]
    ring
  have hα₀ : 0 ≤ α₀ := by
    dsimp [α₀]
    linarith [hcfl i j]
  have hconvex : upwindStep2D τ Δ S nx ny F i j =
      α₀ * F (i, j) + α₁ * F (i - 1, j) + α₂ * F (i + 1, j) +
        α₃ * F (i, j - 1) + α₄ * F (i, j + 1) := by
    unfold upwindStep2D
    dsimp [α₀, α₁, α₂, α₃, α₄, cx, cy]
    field_simp [hΔ.ne']
    ring
  rw [hconvex]
  have h0 := hbounds (i, j)
  have h1 := hbounds (i - 1, j)
  have h2 := hbounds (i + 1, j)
  have h3 := hbounds (i, j - 1)
  have h4 := hbounds (i, j + 1)
  constructor
  · have hlow : (α₀ + α₁ + α₂ + α₃ + α₄) * m ≤
        α₀ * F (i, j) + α₁ * F (i - 1, j) + α₂ * F (i + 1, j) +
          α₃ * F (i, j - 1) + α₄ * F (i, j + 1) := by
      nlinarith [h0.1, h1.1, h2.1, h3.1, h4.1]
    have h1eq : α₀ + α₁ + α₂ + α₃ + α₄ = 1 := by dsimp [α₀]; ring
    rwa [h1eq, one_mul] at hlow
  · have hhigh : α₀ * F (i, j) + α₁ * F (i - 1, j) + α₂ * F (i + 1, j) +
        α₃ * F (i, j - 1) + α₄ * F (i, j + 1) ≤
        (α₀ + α₁ + α₂ + α₃ + α₄) * M := by
      nlinarith [h0.2, h1.2, h2.2, h3.2, h4.2]
    have h1eq : α₀ + α₁ + α₂ + α₃ + α₄ = 1 := by dsimp [α₀]; ring
    rwa [h1eq, one_mul] at hhigh

/-! ### 5. Mikula Semi-Implicit Level-Set Scheme (`\eqref{eq:mikula0}`–`\eqref{eq:mikula7}`) -/

/-- **Mikula Conservative / Non-Conservative Splitting (`\eqref{eq:mikula1}`):** For `C¹` scalar
`φ` and `C¹` vector field `V` on `Vec2`, `∇ · (φ V) - φ (∇ · V) = ⟨∇φ, V⟩`. -/
theorem div_smul_field_product_rule {φ : Vec2 → ℝ} {V : Vec2 → Vec2} {x : Vec2}
    (hφ : DifferentiableAt ℝ φ x) (hV : DifferentiableAt ℝ V x) :
    div2 (fun y ↦ φ y • V y) x - φ x * div2 V x = inner ℝ (grad2 φ x) (V x) := by
  rw [div2_def, div2_def]
  have hfderiv : fderiv ℝ (fun y ↦ φ y • V y) x =
      φ x • fderiv ℝ V x + (fderiv ℝ φ x).smulRight (V x) :=
    hφ.hasFDerivAt.smul hV.hasFDerivAt |>.fderiv
  have hsum : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ φ y • V y) x (EuclideanSpace.single i 1) i -
        φ x * fderiv ℝ V x (EuclideanSpace.single i 1) i =
      fderiv ℝ φ x (EuclideanSpace.single i 1) * V x i := by
    intro i
    simp [hfderiv, smul_eq_mul]
  calc (∑ i : Fin 2, fderiv ℝ (fun y ↦ φ y • V y) x (EuclideanSpace.single i 1) i) -
        φ x * ∑ i : Fin 2, fderiv ℝ V x (EuclideanSpace.single i 1) i
    _ = ∑ i : Fin 2, (fderiv ℝ (fun y ↦ φ y • V y) x (EuclideanSpace.single i 1) i -
          φ x * fderiv ℝ V x (EuclideanSpace.single i 1) i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = ∑ i : Fin 2, fderiv ℝ φ x (EuclideanSpace.single i 1) * V x i := by
        refine Finset.sum_congr rfl fun i _ ↦ hsum i
    _ = inner ℝ (grad2 φ x) (V x) := by
        rw [inner_vec2, Fin.sum_univ_two]
        have he0 : fderiv ℝ φ x (EuclideanSpace.single 0 1) = grad2 φ x 0 := by
          rw [← inner_grad2_eq_fderiv, inner_vec2]
          simp [EuclideanSpace.single]
        have he1 : fderiv ℝ φ x (EuclideanSpace.single 1 1) = grad2 φ x 1 := by
          rw [← inner_grad2_eq_fderiv, inner_vec2]
          simp [EuclideanSpace.single]
        rw [he0, he1]

/-- Finite-volume edge diffusion coefficient `a_{pq} = F (φ̄_p - φ̄_{pq}) / |∇φ_{pq}|`
(`\eqref{eq:mikula6}`). -/
noncomputable def mikulaFluxCoeff (F φ_p φ_pq gradNorm_pq : ℝ) : ℝ :=
  (F * (φ_p - φ_pq)) / gradNorm_pq

/-- Dominant forward (inflow) part `a^f_{pq} = max(a_{pq}, 0)` (`\eqref{eq:mikula6b}`). -/
def mikulaForwardCoeff (a_pq : ℝ) : ℝ := posPart a_pq

/-- Dominant backward (outflow) part `a^b_{pq} = min(a_{pq}, 0)` (`\eqref{eq:mikula6b}`). -/
def mikulaBackwardCoeff (a_pq : ℝ) : ℝ := negPart a_pq

lemma mikula_flux_combine (F φ_p φ_q φ_pq gradNorm_pq : ℝ) :
    ((F * φ_pq) / gradNorm_pq) * (φ_q - φ_p) -
      ((F * φ_p) / gradNorm_pq) * (φ_q - φ_p) =
    mikulaFluxCoeff F φ_p φ_pq gradNorm_pq * (φ_p - φ_q) := by
  unfold mikulaFluxCoeff
  ring

lemma mikulaForward_add_backward (a_pq : ℝ) :
    mikulaForwardCoeff a_pq + mikulaBackwardCoeff a_pq = a_pq :=
  posPart_add_negPart a_pq

/-- Left-hand side implicit linear operator `(M φ)_p = φ_p + (τ / Δ²) ∑_q a^f_{pq} (φ_p - φ_q)`
of the semi-implicit level-set system `\eqref{eq:mikula7}`. -/
noncomputable def mikulaImplicitOperator {Cell : Type*} [Fintype Cell]
    (τ Δ : ℝ) (af : Cell → Cell → ℝ) : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ) where
  toFun φ p := φ p + (τ / Δ ^ 2) * ∑ q : Cell, af p q * (φ p - φ q)
  map_add' φ ψ := by
    ext p
    simp only [Pi.add_apply]
    have hsum : ∑ q : Cell, af p q * (φ p + ψ p - (φ q + ψ q)) =
        (∑ q : Cell, af p q * (φ p - φ q)) + ∑ q : Cell, af p q * (ψ p - ψ q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [hsum]
    ring
  map_smul' c φ := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : ∑ q : Cell, af p q * (c * φ p - c * φ q) =
        c * ∑ q : Cell, af p q * (φ p - φ q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [hsum]
    ring

/-- **Discrete Maximum Principle for Mikula Semi-Implicit Operator (`\eqref{eq:mikula7}`):**
For `τ ≥ 0`, `Δ > 0`, and non-negative inflow weights `a^f_{pq} ≥ 0`, if `(M φ)_p ≥ 0` for every
cell `p`, then `φ_p ≥ 0` everywhere. -/
theorem mikulaImplicitOperator_nonneg_of_nonneg {Cell : Type*} [Fintype Cell]
    {τ Δ : ℝ} {af : Cell → Cell → ℝ} {φ : Cell → ℝ}
    (hτ : 0 ≤ τ) (haf : ∀ p q, 0 ≤ af p q)
    (hM : ∀ p, 0 ≤ mikulaImplicitOperator τ Δ af φ p) :
    ∀ p, 0 ≤ φ p := by
  intro p
  by_cases hne : Nonempty Cell
  · obtain ⟨p₀, _, hmin⟩ := Finset.univ.exists_min_image φ Finset.univ_nonempty
    have hsum_nonpos : ∑ q : Cell, af p₀ q * (φ p₀ - φ q) ≤ 0 := by
      refine Finset.sum_nonpos fun q _ ↦ ?_
      exact mul_nonpos_of_nonneg_of_nonpos (haf p₀ q) (sub_nonpos.mpr (hmin q (Finset.mem_univ q)))
    have hcoeff : 0 ≤ τ / Δ ^ 2 := div_nonneg hτ (sq_nonneg Δ)
    have hterm_nonpos : (τ / Δ ^ 2) * ∑ q : Cell, af p₀ q * (φ p₀ - φ q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff hsum_nonpos
    have hp₀ : 0 ≤ φ p₀ := by
      have hMp₀ := hM p₀
      dsimp [mikulaImplicitOperator] at hMp₀
      linarith
    exact hp₀.trans (hmin p (Finset.mem_univ p))
  · exact False.elim (hne ⟨p⟩)

/-- **Unique Solvability of Mikula Semi-Implicit Step (`\eqref{eq:mikula7}`):**
For `τ ≥ 0` and `a^f_{pq} ≥ 0`, the semi-implicit linear operator `M` is injective (and hence
bijective on finite-dimensional cell spaces `Cell → ℝ`). -/
theorem mikulaImplicitOperator_injective {Cell : Type*} [Fintype Cell]
    {τ Δ : ℝ} {af : Cell → Cell → ℝ}
    (hτ : 0 ≤ τ) (haf : ∀ p q, 0 ≤ af p q) :
    Function.Injective (mikulaImplicitOperator τ Δ af) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro φ hφ
  rw [LinearMap.mem_ker] at hφ
  funext p
  have hpos : 0 ≤ φ p :=
    mikulaImplicitOperator_nonneg_of_nonneg (Δ := Δ) hτ haf (fun q ↦ by rw [hφ]; simp) p
  have hneg : 0 ≤ (-φ) p := by
    refine mikulaImplicitOperator_nonneg_of_nonneg (Δ := Δ) hτ haf (fun q ↦ ?_) p
    rw [map_neg, hφ]
    simp
  simp only [Pi.neg_apply] at hneg
  simp only [Pi.zero_apply]
  linarith

/-! ### 6. Concrete Non-Vacuity Witness: Planar Conduction Equilibrium -/

/-- Planar linear liquid temperature `T_L(x, y) = T_b + (T_M - T_b) (y / h₀)` has zero
Laplacian `∇² T_L = 0` everywhere. -/
theorem planarConduction_laplacian_zero (T_b T_M h₀ : ℝ) (x : Vec2) :
    laplacian2 (fun y : Vec2 ↦ T_b + (T_M - T_b) * (y 1 / h₀)) x = 0 := by
  let c : ℝ := (T_M - T_b) / h₀
  have hfun : (fun y : Vec2 ↦ T_b + (T_M - T_b) * (y 1 / h₀)) =
      fun y : Vec2 ↦ T_b + inner ℝ (mkVec2 0 c) y := by
    funext y
    rw [inner_vec2, mkVec2_apply_zero, mkVec2_apply_one]
    dsimp [c]
    ring
  rw [hfun]
  have hgrad : grad2 (fun y : Vec2 ↦ T_b + inner ℝ (mkVec2 0 c) y) = fun _ ↦ mkVec2 0 c := by
    funext y
    have hf : HasFDerivAt (fun z : Vec2 ↦ T_b + inner ℝ (mkVec2 0 c) z)
        (toDual ℝ Vec2 (mkVec2 0 c)) y :=
      (InnerProductSpace.toDual ℝ Vec2 (mkVec2 0 c)).hasFDerivAt.const_add T_b
    rw [grad2_def, gradient, hf.fderiv, LinearIsometryEquiv.symm_apply_apply]
  rw [laplacian2_def, div2_def, hgrad]
  simp

end Papers.arxiv_2503_23831
