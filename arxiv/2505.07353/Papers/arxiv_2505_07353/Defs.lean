module

/-
Source paper attribution (adapted work):
  Title: Neural Operators for Adaptive Control of Traffic Flow Models
  Authors: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Copyright (c) 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Source: https://arxiv.org/abs/2505.07353 (arXiv:2505.07353v1; DOI: 10.1016/j.ifacol.2025.08.059)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties.
  Changes: Formalized in Lean 4 as an AI-authored adapted work; no author endorsement implied.
-/

public import PaperLib.Analysis.PDE.BacksteppingKernel.Existence
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Adaptive Neural-Operator Control of ARZ Traffic Flow

Defines the Aw–Rascle–Zhang (ARZ) equilibrium parameters, the linearized 2×2 hyperbolic PDE plant
`\eqref{eq:uv_def}`–`\eqref{eq:uv_def_v0}`, passive identifier `\eqref{eq:uv_identifier_u}`–
`\eqref{eq:uv_identifier_U}`, projection update law `\eqref{eq:lawc12}`, backstepping kernel PDE
`\eqref{eq:kernel_1}`–`\eqref{eq:kernel_4}` on `BacksteppingKernel.backsteppingTriangle`,
backstepping operator `T`, Lyapunov functionals `V₁`, `V₂`, `V`, `V₃`, `V₄`, state norm `S`, and
spatial/temporal signal norms for `arXiv:2505.07353v1` (`IFAC_TrafficFlow.tex`, Section 2).
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set MeasureTheory Filter Topology

/-- Triangular domain `𝒯 = {(x, ξ) | 0 ≤ ξ ≤ x ≤ 1}` reused from `PaperLib`. -/
abbrev kernelTriangle : Set (ℝ × ℝ) := BacksteppingKernel.backsteppingTriangle

/-- Space-time strip `[0, 1] × [0, ∞)` on which the hyperbolic PDE states evolve. -/
abbrev spaceTimeStrip : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)

/-- Physical parameters of the Aw–Rascle–Zhang (ARZ) traffic flow model in the congested regime
(`IFAC_TrafficFlow.tex`, lines 91–112). -/
structure ARZParams where
  /-- Free-flow velocity `v_f > 0`. -/
  v_f : ℝ
  /-- Maximum traffic density `ρ_m > 0`. -/
  rho_m : ℝ
  /-- Traffic pressure coefficient `c₀ > 0`. -/
  c0 : ℝ
  /-- Traffic pressure exponent `γ₀ > 0`. -/
  gamma0 : ℝ
  /-- Equilibrium traffic density `ρ₁* ∈ (0, ρ_m)`. -/
  rho1_star : ℝ
  /-- Relaxation time `τ > 0`. -/
  tau : ℝ
  hv_f : 0 < v_f
  hrho_m : 0 < rho_m
  hc0 : 0 < c0
  hgamma0 : 0 < gamma0
  hrho1_pos : 0 < rho1_star
  hrho1_lt : rho1_star < rho_m
  htau : 0 < tau
  hcongested : v_f * (1 - (rho1_star / rho_m) ^ gamma0) < gamma0 * c0 * rho1_star ^ gamma0

/-- Greenshields equilibrium velocity-density relation `V(ρ₁) = v_f (1 - (ρ₁/ρ_m)^{γ₀})`
(`IFAC_TrafficFlow.tex`, eq. (5)). -/
def ARZParams.greenshieldV (P : ARZParams) (rho1 : ℝ) : ℝ :=
  P.v_f * (1 - (rho1 / P.rho_m) ^ P.gamma0)

theorem ARZParams.greenshieldV_def (P : ARZParams) (rho1 : ℝ) :
    P.greenshieldV rho1 = P.v_f * (1 - (rho1 / P.rho_m) ^ P.gamma0) := by rfl

/-- Traffic pressure `p₁(ρ₁) = c₀ ρ₁^{γ₀}` (`IFAC_TrafficFlow.tex`, line 98). -/
def ARZParams.pressureP (P : ARZParams) (rho1 : ℝ) : ℝ :=
  P.c0 * rho1 ^ P.gamma0

theorem ARZParams.pressureP_def (P : ARZParams) (rho1 : ℝ) :
    P.pressureP rho1 = P.c0 * rho1 ^ P.gamma0 := by rfl

/-- Equilibrium velocity `v₁* = V(ρ₁*)`. -/
def ARZParams.v1Star (P : ARZParams) : ℝ := P.greenshieldV P.rho1_star

theorem ARZParams.v1Star_def (P : ARZParams) :
    P.v1Star = P.greenshieldV P.rho1_star := by rfl

/-- Transport speed `λ = v₁*` in Riemann coordinates (`IFAC_TrafficFlow.tex`, line 112). -/
def ARZParams.lam (P : ARZParams) : ℝ := P.v1Star

theorem ARZParams.lam_def (P : ARZParams) : P.lam = P.v1Star := by rfl

/-- Counter-propagating transport speed `μ = γ₀ p₁* - v₁*` (`IFAC_TrafficFlow.tex`, line 112). -/
def ARZParams.mu (P : ARZParams) : ℝ := P.gamma0 * P.pressureP P.rho1_star - P.v1Star

theorem ARZParams.mu_def (P : ARZParams) :
    P.mu = P.gamma0 * P.pressureP P.rho1_star - P.v1Star := by rfl

/-- Proximal reflection coefficient `r = (ρ₁* V(ρ₁*) + v₁*) / v₁*`
(`IFAC_TrafficFlow.tex`, line 112). -/
def ARZParams.reflCoeff (P : ARZParams) : ℝ :=
  (P.rho1_star * P.v1Star + P.v1Star) / P.v1Star

theorem ARZParams.reflCoeff_def (P : ARZParams) :
    P.reflCoeff = (P.rho1_star * P.v1Star + P.v1Star) / P.v1Star := by rfl

/-- Spatially varying coupling coefficient `c(x) = -(1/τ) exp(-x / (τ v₁*))`
(`IFAC_TrafficFlow.tex`, line 112). -/
def ARZParams.couplingC (P : ARZParams) (x : ℝ) : ℝ :=
  -(1 / P.tau) * Real.exp (-(x / (P.tau * P.v1Star)))

theorem ARZParams.couplingC_def (P : ARZParams) (x : ℝ) :
    P.couplingC x = -(1 / P.tau) * Real.exp (-(x / (P.tau * P.v1Star))) := by rfl

/-- Parameters of the linearized 2×2 hyperbolic plant and adaptive controller
(`IFAC_TrafficFlow.tex`, Section 2, lines 106–143). -/
structure SystemParams where
  /-- Right-going transport speed `λ > 0`. -/
  lam : ℝ
  /-- Left-going transport speed `μ > 0`. -/
  mu : ℝ
  /-- Proximal boundary coupling coefficient `r`. -/
  r : ℝ
  /-- Known uniform bound `c̄ ≥ 0` on `|c(x)|` and `|ĉ(x, t)|`. -/
  cBar : ℝ
  /-- Identifier damping gain `ρ > 0`. -/
  rho : ℝ
  /-- Spatial weight gain `γ > 0` in the update law and `V₃`. -/
  gamma : ℝ
  /-- Adaptation gain `γ₁ > 0` in the update law. -/
  gamma1 : ℝ
  hlam : 0 < lam
  hmu : 0 < mu
  hcBar : 0 ≤ cBar
  hrho : 0 < rho
  hgamma : 0 < gamma
  hgamma1 : 0 < gamma1

/-- Pointwise projection operator `Proj_{c̄}(y, ĉ)` onto `[-c̄, c̄]`
(`IFAC_TrafficFlow.tex`, eq. (15) and line 408). -/
def projOp (cBar y cHat : ℝ) : ℝ :=
  if (cBar ≤ cHat ∧ 0 < y) ∨ (cHat ≤ -cBar ∧ y < 0) then 0 else y

theorem projOp_def (cBar y cHat : ℝ) :
    projOp cBar y cHat =
      if (cBar ≤ cHat ∧ 0 < y) ∨ (cHat ≤ -cBar ∧ y < 0) then 0 else y := by rfl

/-- Squared spatial `L²([0, 1])` norm `‖f‖² = ∫₀¹ f(x)² dx`. -/
def spatialL2Sq (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (f x) ^ 2

theorem spatialL2Sq_def (f : ℝ → ℝ) :
    spatialL2Sq f = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by rfl

/-- Spatial `L²([0, 1])` norm `‖f‖ = √(∫₀¹ f(x)² dx)`. -/
def spatialL2Norm (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (spatialL2Sq f)

theorem spatialL2Norm_def (f : ℝ → ℝ) :
    spatialL2Norm f = Real.sqrt (spatialL2Sq f) := by rfl

/-- Spatial `L∞([0, 1])` norm `‖f‖_∞ = sup_{x ∈ [0, 1]} |f(x)|`. -/
def spatialLinfNorm (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1)

theorem spatialLinfNorm_def (f : ℝ → ℝ) :
    spatialLinfNorm f = sSup ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1) := by rfl

/-- Combined state `L²` norm squared `‖ϖ(t)‖² = ‖u(·, t)‖² + ‖v(·, t)‖²`
(`IFAC_TrafficFlow.tex`, line 128). -/
def varpiNormSq (u v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  spatialL2Sq (fun x ↦ u x t) + spatialL2Sq (fun x ↦ v x t)

theorem varpiNormSq_def (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    varpiNormSq u v t = spatialL2Sq (fun x ↦ u x t) + spatialL2Sq (fun x ↦ v x t) := by rfl

/-- Temporal `L²([0, ∞))` membership for a scalar signal `g : ℝ → ℝ`. -/
def IsL2InTime (g : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t ↦ (g t) ^ 2) (Ici (0 : ℝ)) volume

@[simp]
theorem isL2InTime_iff (g : ℝ → ℝ) :
    IsL2InTime g ↔ IntegrableOn (fun t ↦ (g t) ^ 2) (Ici (0 : ℝ)) volume := by rfl

/-- Temporal `L¹([0, ∞))` membership for a scalar signal `g : ℝ → ℝ`. -/
def IsL1InTime (g : ℝ → ℝ) : Prop :=
  IntegrableOn g (Ici (0 : ℝ)) volume

@[simp]
theorem isL1InTime_iff (g : ℝ → ℝ) :
    IsL1InTime g ↔ IntegrableOn g (Ici (0 : ℝ)) volume := by rfl

/-- Temporal `L∞([0, ∞))` uniform boundedness on `[0, ∞)`. -/
def IsLinfInTime (g : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), |g t| ≤ M

@[simp]
theorem isLinfInTime_iff (g : ℝ → ℝ) :
    IsLinfInTime g ↔ ∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), |g t| ≤ M := by rfl

/-- Classical `C¹` regularity on the space-time strip `[0, 1] × [0, ∞)` with continuous partial
derivatives `fx` and `ft` representing the Fréchet derivative within `spaceTimeStrip`. -/
def IsC1OnStrip (f fx ft : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) spaceTimeStrip ∧
  ContinuousOn (Function.uncurry fx) spaceTimeStrip ∧
  ContinuousOn (Function.uncurry ft) spaceTimeStrip ∧
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
    HasFDerivWithinAt (Function.uncurry f)
      (fx x t • ContinuousLinearMap.fst ℝ ℝ ℝ + ft x t • ContinuousLinearMap.snd ℝ ℝ ℝ)
      spaceTimeStrip (x, t)

theorem isC1OnStrip_iff (f fx ft : ℝ → ℝ → ℝ) :
    IsC1OnStrip f fx ft ↔
      ContinuousOn (Function.uncurry f) spaceTimeStrip ∧
      ContinuousOn (Function.uncurry fx) spaceTimeStrip ∧
      ContinuousOn (Function.uncurry ft) spaceTimeStrip ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
        HasFDerivWithinAt (Function.uncurry f)
          (fx x t • ContinuousLinearMap.fst ℝ ℝ ℝ + ft x t • ContinuousLinearMap.snd ℝ ℝ ℝ)
          spaceTimeStrip (x, t) := by rfl

/-- Classical `C¹` solution of the backstepping kernel PDE `\eqref{eq:kernel_1}`–
`\eqref{eq:kernel_4}` on `𝒯 = kernelTriangle` for transport speeds `λ, μ`, coupling `r`,
and parameter `c`. -/
def IsKernelPDESol (lam mu r : ℝ) (c : ℝ → ℝ) (Ku Kv : ℝ × ℝ → ℝ) : Prop :=
  ∃ Ku_x Ku_xi Kv_x Kv_xi : ℝ × ℝ → ℝ,
    ContinuousOn Ku kernelTriangle ∧ ContinuousOn Kv kernelTriangle ∧
    ContinuousOn Ku_x kernelTriangle ∧ ContinuousOn Ku_xi kernelTriangle ∧
    ContinuousOn Kv_x kernelTriangle ∧ ContinuousOn Kv_xi kernelTriangle ∧
    (∀ p ∈ kernelTriangle,
      HasFDerivWithinAt Ku
        (Ku_x p • ContinuousLinearMap.fst ℝ ℝ ℝ + Ku_xi p • ContinuousLinearMap.snd ℝ ℝ ℝ)
        kernelTriangle p) ∧
    (∀ p ∈ kernelTriangle,
      HasFDerivWithinAt Kv
        (Kv_x p • ContinuousLinearMap.fst ℝ ℝ ℝ + Kv_xi p • ContinuousLinearMap.snd ℝ ℝ ℝ)
        kernelTriangle p) ∧
    (∀ p ∈ kernelTriangle, mu * Ku_x p = lam * Ku_xi p + c p.2 * Kv p) ∧
    (∀ p ∈ kernelTriangle, mu * Kv_x p = -(mu * Kv_xi p)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, Ku (x, x) = -(c x) / (lam + mu)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, Kv (x, 0) = (lam * r / mu) * Ku (x, 0))

theorem isKernelPDESol_iff (lam mu r : ℝ) (c : ℝ → ℝ) (Ku Kv : ℝ × ℝ → ℝ) :
    IsKernelPDESol lam mu r c Ku Kv ↔
      ∃ Ku_x Ku_xi Kv_x Kv_xi : ℝ × ℝ → ℝ,
        ContinuousOn Ku kernelTriangle ∧ ContinuousOn Kv kernelTriangle ∧
        ContinuousOn Ku_x kernelTriangle ∧ ContinuousOn Ku_xi kernelTriangle ∧
        ContinuousOn Kv_x kernelTriangle ∧ ContinuousOn Kv_xi kernelTriangle ∧
        (∀ p ∈ kernelTriangle,
          HasFDerivWithinAt Ku
            (Ku_x p • ContinuousLinearMap.fst ℝ ℝ ℝ + Ku_xi p • ContinuousLinearMap.snd ℝ ℝ ℝ)
            kernelTriangle p) ∧
        (∀ p ∈ kernelTriangle,
          HasFDerivWithinAt Kv
            (Kv_x p • ContinuousLinearMap.fst ℝ ℝ ℝ + Kv_xi p • ContinuousLinearMap.snd ℝ ℝ ℝ)
            kernelTriangle p) ∧
        (∀ p ∈ kernelTriangle, mu * Ku_x p = lam * Ku_xi p + c p.2 * Kv p) ∧
        (∀ p ∈ kernelTriangle, mu * Kv_x p = -(mu * Kv_xi p)) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, Ku (x, x) = -(c x) / (lam + mu)) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, Kv (x, 0) = (lam * r / mu) * Ku (x, 0)) := by rfl

/-- Backstepping operator `T[f, g](x) = g(x) - ∫₀ˣ K^u(x, ξ) f(ξ) dξ - ∫₀ˣ K^v(x, ξ) g(ξ) dξ`
(`IFAC_TrafficFlow.tex`, eq. (17)). -/
def backsteppingT (Ku Kv : ℝ × ℝ → ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x - (∫ ξ in (0 : ℝ)..x, Ku (x, ξ) * f ξ) - ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) * g ξ

theorem backsteppingT_def (Ku Kv : ℝ × ℝ → ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    backsteppingT Ku Kv f g x =
      g x - (∫ ξ in (0 : ℝ)..x, Ku (x, ξ) * f ξ) - ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) * g ξ := by
  rfl

/-- Approximate adaptive backstepping boundary control law
`U(t) = ∫₀¹ (K̂^u(1, ξ, t) û(ξ, t) + K̂^v(1, ξ, t) v̂(ξ, t)) dξ`
(`IFAC_TrafficFlow.tex`, eq. (29)). -/
def approxControlU (KuHat KvHat : ℝ × ℝ → ℝ → ℝ) (uHat vHat : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, (KuHat (1, ξ) t * uHat ξ t + KvHat (1, ξ) t * vHat ξ t)

theorem approxControlU_def (KuHat KvHat : ℝ × ℝ → ℝ → ℝ) (uHat vHat : ℝ → ℝ → ℝ) (t : ℝ) :
    approxControlU KuHat KvHat uHat vHat t =
      ∫ ξ in (0 : ℝ)..1, (KuHat (1, ξ) t * uHat ξ t + KvHat (1, ξ) t * vHat ξ t) := by
  rfl

/-- Classical closed-loop solution of the 2×2 hyperbolic plant `\eqref{eq:uv_def}`–
`\eqref{eq:uv_def_v0}`, passive identifier `\eqref{eq:uv_identifier_u}`–
`\eqref{eq:uv_identifier_U}`, projection update law `\eqref{eq:lawc12}`, and approximate
neural-operator feedback `\eqref{eq:U_NO}` (`IFAC_TrafficFlow.tex`, Sections 2 and 4). -/
structure ClosedLoopSol (P : SystemParams) (c : ℝ → ℝ)
    (KuHat KvHat : ℝ × ℝ → ℝ → ℝ) where
  /-- True plant state `u(x, t)`. -/
  u : ℝ → ℝ → ℝ
  /-- Spatial partial derivative `u_x(x, t)`. -/
  ux : ℝ → ℝ → ℝ
  /-- Temporal partial derivative `u_t(x, t)`. -/
  ut : ℝ → ℝ → ℝ
  /-- True plant state `v(x, t)`. -/
  v : ℝ → ℝ → ℝ
  /-- Spatial partial derivative `v_x(x, t)`. -/
  vx : ℝ → ℝ → ℝ
  /-- Temporal partial derivative `v_t(x, t)`. -/
  vt : ℝ → ℝ → ℝ
  /-- Passive identifier state `û(x, t)`. -/
  uHat : ℝ → ℝ → ℝ
  /-- Spatial partial derivative `û_x(x, t)`. -/
  uHat_x : ℝ → ℝ → ℝ
  /-- Temporal partial derivative `û_t(x, t)`. -/
  uHat_t : ℝ → ℝ → ℝ
  /-- Passive identifier state `v̂(x, t)`. -/
  vHat : ℝ → ℝ → ℝ
  /-- Spatial partial derivative `v̂_x(x, t)`. -/
  vHat_x : ℝ → ℝ → ℝ
  /-- Temporal partial derivative `v̂_t(x, t)`. -/
  vHat_t : ℝ → ℝ → ℝ
  /-- Online parameter estimate `ĉ(x, t)`. -/
  cHat : ℝ → ℝ → ℝ
  /-- Spatial partial derivative `ĉ_x(x, t)`. -/
  cHat_x : ℝ → ℝ → ℝ
  /-- Temporal partial derivative `ĉ_t(x, t)`. -/
  cHat_t : ℝ → ℝ → ℝ
  /-- True coupling coefficient `c ∈ C¹([0, 1])` bounded by `c̄`. -/
  c' : ℝ → ℝ
  hc_cont : ContinuousOn c (Icc (0 : ℝ) 1)
  hc'_cont : ContinuousOn c' (Icc (0 : ℝ) 1)
  hc_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (c' x) (Icc (0 : ℝ) 1) x
  hc_bound : ∀ x ∈ Icc (0 : ℝ) 1, |c x| ≤ P.cBar
  /-- `C¹` regularity on the strip `[0, 1] × [0, ∞)`. -/
  hu_c1 : IsC1OnStrip u ux ut
  hv_c1 : IsC1OnStrip v vx vt
  huHat_c1 : IsC1OnStrip uHat uHat_x uHat_t
  hvHat_c1 : IsC1OnStrip vHat vHat_x vHat_t
  hcHat_c1 : IsC1OnStrip cHat cHat_x cHat_t
  /-- Parameter estimate stays within `[-c̄, c̄]` (`‖ĉ(·, t)‖_∞ ≤ c̄`). -/
  hcHat_bound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), |cHat x t| ≤ P.cBar
  /-- Spatial continuity of approximate kernels on `x = 1` for each `t ≥ 0`. -/
  hKuHat_cont : ∀ t ∈ Ici (0 : ℝ), ContinuousOn (fun ξ ↦ KuHat (1, ξ) t) (Icc (0 : ℝ) 1)
  hKvHat_cont : ∀ t ∈ Ici (0 : ℝ), ContinuousOn (fun ξ ↦ KvHat (1, ξ) t) (Icc (0 : ℝ) 1)
  /-- Plant PDE `\eqref{eq:uv_def}`–`\eqref{eq:uv_def_v0}`. -/
  hplant_u : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), ut x t = -(P.lam * ux x t)
  hplant_v : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ), vt x t = P.mu * vx x t + c x * u x t
  hplant_bc0 : ∀ t ∈ Ici (0 : ℝ), u 0 t = P.r * v 0 t
  hplant_bc1 : ∀ t ∈ Ici (0 : ℝ), v 1 t = approxControlU KuHat KvHat uHat vHat t
  /-- Passive identifier PDE `\eqref{eq:uv_identifier_u}`–`\eqref{eq:uv_identifier_U}`. -/
  hid_u : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
    uHat_t x t = -(P.lam * uHat_x x t) + P.rho * (u x t - uHat x t) * varpiNormSq u v t
  hid_v : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
    vHat_t x t = P.mu * vHat_x x t + cHat x t * u x t +
      P.rho * (v x t - vHat x t) * varpiNormSq u v t
  hid_bc0 : ∀ t ∈ Ici (0 : ℝ), uHat 0 t = P.r * vHat 0 t
  hid_bc1 : ∀ t ∈ Ici (0 : ℝ), vHat 1 t = approxControlU KuHat KvHat uHat vHat t
  /-- Adaptive parameter update law `\eqref{eq:lawc12}`. -/
  hupdate : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
    cHat_t x t =
      projOp P.cBar
        (P.gamma1 * Real.exp (P.gamma * x) * (v x t - vHat x t) * u x t) (cHat x t)

/-- Lyapunov component `V₁(t) = ∫₀¹ e^{-δ x} w(x, t)² dx` (`IFAC_TrafficFlow.tex`, eq. (36)). -/
def lyapV1 (delta : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * (w x t) ^ 2

theorem lyapV1_def (delta : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapV1 delta w t = ∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * (w x t) ^ 2 := by rfl

/-- Lyapunov component `V₂(t) = ∫₀¹ e^{k x} z(x, t)² dx` (`IFAC_TrafficFlow.tex`, eq. (37)). -/
def lyapV2 (k : ℝ) (z : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.exp (k * x) * (z x t) ^ 2

theorem lyapV2_def (k : ℝ) (z : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapV2 k z t = ∫ x in (0 : ℝ)..1, Real.exp (k * x) * (z x t) ^ 2 := by rfl

/-- Target-system Lyapunov functional `V(t) = V₁(t) + a V₂(t)`
(`IFAC_TrafficFlow.tex`, eq. (35)). -/
def lyapV (a delta k : ℝ) (w z : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  lyapV1 delta w t + a * lyapV2 k z t

theorem lyapV_def (a delta k : ℝ) (w z : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapV a delta k w z t = lyapV1 delta w t + a * lyapV2 k z t := by rfl

/-- Weighted identifier-error Lyapunov functional
`V₃(t) = ∫₀¹ e^{-γ x} e² dx + p ∫₀¹ e^{γ x} ε² dx + (p / γ₁) ‖c̃‖²`
(with weight `p > 0` repairing the boundary-sign omission in `IFAC_TrafficFlow.tex`, eq. (68)). -/
def lyapV3 (p gamma gamma1 : ℝ) (e eps cTilde : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, Real.exp (-(gamma * x)) * (e x t) ^ 2) +
  p * (∫ x in (0 : ℝ)..1, Real.exp (gamma * x) * (eps x t) ^ 2) +
  (p / gamma1) * spatialL2Sq (fun x ↦ cTilde x t)

theorem lyapV3_def (p gamma gamma1 : ℝ) (e eps cTilde : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapV3 p gamma gamma1 e eps cTilde t =
      (∫ x in (0 : ℝ)..1, Real.exp (-(gamma * x)) * (e x t) ^ 2) +
      p * (∫ x in (0 : ℝ)..1, Real.exp (gamma * x) * (eps x t) ^ 2) +
      (p / gamma1) * spatialL2Sq (fun x ↦ cTilde x t) := by rfl

/-- Combined squared state-and-estimation norm
`S(t) = ‖u(t)‖² + ‖v(t)‖² + ‖û(t)‖² + ‖v̂(t)‖² + ‖c̃(t)‖²` (`IFAC_TrafficFlow.tex`, eq. (34)). -/
def stateNormS (u v uHat vHat cTilde : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  spatialL2Sq (fun x ↦ u x t) + spatialL2Sq (fun x ↦ v x t) +
  spatialL2Sq (fun x ↦ uHat x t) + spatialL2Sq (fun x ↦ vHat x t) +
  spatialL2Sq (fun x ↦ cTilde x t)

theorem stateNormS_def (u v uHat vHat cTilde : ℝ → ℝ → ℝ) (t : ℝ) :
    stateNormS u v uHat vHat cTilde t =
      spatialL2Sq (fun x ↦ u x t) + spatialL2Sq (fun x ↦ v x t) +
      spatialL2Sq (fun x ↦ uHat x t) + spatialL2Sq (fun x ↦ vHat x t) +
      spatialL2Sq (fun x ↦ cTilde x t) := by rfl

end

end

end Papers.arxiv_2505_07353
