module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "Safe
   Stabilization of the Stefan Problem with a High-Order Moving Boundary Dynamics by PDE
   Backstepping", arXiv:2510.06571, https://arxiv.org/abs/2510.06571v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Problem Formulation, Solution Structures, and Analytical Witness

Formalizes the physical parameters, initial configurations, classical solution structures,
admissibility assumptions, explicit feedback heat-flux laws, and an exact $C^\infty$ traveling-wave
classical solution witness for Koga and Krstic (`arXiv:2510.06571`, Sections II, III, and VI):

- Physical parameters (`StefanSecondOrderParams`, `ThirdOrderStefanParams`), initial configurations
  (`StefanInitialConfig`, `ThirdOrderInitialConfig`), and classical solution structures for the
  open-loop second-order Stefan problem (`ClassicalStefanSol`), closed-loop second-order Stefan
  problem (`ClosedLoopStefanSol`), and closed-loop third-order Stefan problem
  (`ClosedLoopThirdOrderSol`).
- Explicit backstepping boundary heat flux control laws (`feedbackHeatFlux`, Eq. (29);
  `thirdOrderFeedbackHeatFlux`, Eq. (61)).
- Admissibility assumptions on the initial data (`IsAdmissibleStefanInitial`, Assumption 1) and
  nonnegative initial interface velocity (`IsNonnegInitialVelocity`, Assumption 2).
- Explicit non-equilibrium $C^\infty$ traveling-wave analytical solution witness
  (`exists_travelingWave_classicalStefanSol`).
-/

@[expose] public section

namespace Papers.arxiv_2510_06571

open MeasureTheory Set Filter Topology

/-! ### 1. Physical Parameters, Initial Configurations, and Solution Structures -/

/-- Physical parameters of the 1D one-phase Stefan problem with second-order moving-boundary
dynamics (`ProblemStatement.tex`, Eqs. (1)–(6)). -/
@[ext]
structure StefanSecondOrderParams where
  /-- Domain length $L > 0$. -/
  L : ℝ
  /-- Thermal diffusivity $\alpha > 0$. -/
  α : ℝ
  /-- Thermal conductivity $k > 0$. -/
  k : ℝ
  /-- Stefan latent-heat coupling parameter $\beta > 0$. -/
  β : ℝ
  /-- Phase-transformation relaxation time $\varepsilon > 0$. -/
  ε : ℝ
  /-- Equilibrium melting temperature $T_{\mathrm{m}}$. -/
  T_m : ℝ
  hL : 0 < L
  hα : 0 < α
  hk : 0 < k
  hβ : 0 < β
  hε : 0 < ε

/-- Initial configuration $(s_0, v_0, T_0)$ for the second-order Stefan problem (Eqs. (4), (6)). -/
@[ext]
structure StefanInitialConfig where
  /-- Initial liquid-solid interface position $s_0$. -/
  s₀ : ℝ
  /-- Initial interface velocity $v_0 = \dot{s}(0)$. -/
  v₀ : ℝ
  /-- Initial liquid temperature profile $T_0 : \mathbb{R} \to \mathbb{R}$. -/
  T₀ : ℝ → ℝ

/-- **Assumption 1 (`ass:initial`)**: $0 < s_0 < L$ and
$T_0 \in C^1([0, s_0]; [T_{\mathrm{m}}, +\infty))$ with $T_0(s_0) = T_{\mathrm{m}}$. -/
def IsAdmissibleStefanInitial (p : StefanSecondOrderParams) (cfg : StefanInitialConfig) :
    Prop :=
  0 < cfg.s₀ ∧ cfg.s₀ < p.L ∧ ContDiffOn ℝ 1 cfg.T₀ (Icc 0 cfg.s₀) ∧
    (∀ x ∈ Icc 0 cfg.s₀, p.T_m ≤ cfg.T₀ x) ∧ cfg.T₀ cfg.s₀ = p.T_m

@[simp]
theorem isAdmissibleStefanInitial_iff (p : StefanSecondOrderParams) (cfg : StefanInitialConfig) :
    IsAdmissibleStefanInitial p cfg ↔
      0 < cfg.s₀ ∧ cfg.s₀ < p.L ∧ ContDiffOn ℝ 1 cfg.T₀ (Icc 0 cfg.s₀) ∧
        (∀ x ∈ Icc 0 cfg.s₀, p.T_m ≤ cfg.T₀ x) ∧ cfg.T₀ cfg.s₀ = p.T_m :=
  Iff.rfl

/-- **Assumption 2 (`ass:CBFinitial`)**: nonnegative initial moving-boundary velocity
$v_0 \ge 0$. -/
def IsNonnegInitialVelocity (cfg : StefanInitialConfig) : Prop :=
  0 ≤ cfg.v₀

@[simp]
theorem isNonnegInitialVelocity_iff (cfg : StefanInitialConfig) :
    IsNonnegInitialVelocity cfg ↔ 0 ≤ cfg.v₀ :=
  Iff.rfl

/-- Classical solution $(T, s)$ on $[0, \infty)$ of the 1D one-phase Stefan problem with
second-order moving-boundary ODE (`ProblemStatement.tex`, Eqs. (1)–(6)) driven by boundary heat
flux $q_{\mathrm{c}}(t)$. -/
structure ClassicalStefanSol (p : StefanSecondOrderParams) (cfg : StefanInitialConfig)
    (qc : ℝ → ℝ) where
  /-- Liquid temperature field $T(x, t)$. -/
  T : ℝ → ℝ → ℝ
  /-- Spatial partial derivative $T_x(x, t)$. -/
  Tx : ℝ → ℝ → ℝ
  /-- Second spatial partial derivative $T_{xx}(x, t)$. -/
  Txx : ℝ → ℝ → ℝ
  /-- Temporal partial derivative $T_t(x, t)$. -/
  Tt : ℝ → ℝ → ℝ
  /-- Mixed partial derivative $T_{xt}(x, t) = \partial_x T_t = \partial_t T_x$. -/
  Txt : ℝ → ℝ → ℝ
  /-- Moving interface position $s(t)$. -/
  s : ℝ → ℝ
  /-- Interface velocity $\dot{s}(t)$. -/
  sDot : ℝ → ℝ
  /-- Interface acceleration $\ddot{s}(t)$. -/
  sDDot : ℝ → ℝ
  hs_pos : ∀ t ≥ 0, 0 < s t
  hs_deriv_Ici : ∀ t ≥ 0, HasDerivWithinAt s (sDot t) (Ici 0) t
  hs_deriv : ∀ t > 0, HasDerivAt s (sDot t) t
  hsDot_deriv_Ici : ∀ t ≥ 0, HasDerivWithinAt sDot (sDDot t) (Ici 0) t
  hsDot_deriv : ∀ t > 0, HasDerivAt sDot (sDDot t) t
  hsDDot_cont : ContinuousOn sDDot (Ici 0)
  hT_cont : ContinuousOn (Function.uncurry T) {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (s q.2)}
  hTx_cont : ContinuousOn (Function.uncurry Tx) {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (s q.2)}
  hTxx_cont : ContinuousOn (Function.uncurry Txx) {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (s q.2)}
  hTt_cont : ContinuousOn (Function.uncurry Tt) {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (s q.2)}
  hTxt_cont : ContinuousOn (Function.uncurry Txt) {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (s q.2)}
  hT_dx_Icc : ∀ t ≥ 0, ∀ x ∈ Icc 0 (s t),
    HasDerivWithinAt (fun y ↦ T y t) (Tx x t) (Icc 0 (s t)) x
  hTx_dx : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), HasDerivAt (fun y ↦ Tx y t) (Txx x t) x
  hT_dt : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), HasDerivAt (fun τ ↦ T x τ) (Tt x t) t
  hTx_dt : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), HasDerivAt (fun τ ↦ Tx x τ) (Txt x t) t
  hTt_dx : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), HasDerivAt (fun y ↦ Tt y t) (Txt x t) x
  /-- Heat equation $T_t(x, t) = \alpha T_{xx}(x, t)$ for $t > 0, 0 < x < s(t)$ (Eq. (1)). -/
  hpde : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), Tt x t = p.α * Txx x t
  /-- Neumann boundary heat flux $-k T_x(0, t) = q_{\mathrm{c}}(t)$ for $t > 0$ (Eq. (2)). -/
  hbc_left : ∀ t > 0, -p.k * Tx 0 t = qc t
  /-- Melting temperature interface condition $T(s(t), t) = T_{\mathrm{m}}$ (Eq. (3)). -/
  hbc_right : ∀ t ≥ 0, T (s t) t = p.T_m
  /-- Initial interface position $s(0) = s_0$ (Eq. (4a)). -/
  hic_s : s 0 = cfg.s₀
  /-- Initial temperature profile $T(x, 0) = T_0(x)$ for $x \in [0, s_0]$ (Eq. (4b)). -/
  hic_T : ∀ x ∈ Icc 0 cfg.s₀, T x 0 = cfg.T₀ x
  /-- Second-order interface ODE $\varepsilon \ddot{s}(t) = -\dot{s}(t) - \beta T_x(s(t), t)$
  (Eq. (5)). -/
  hode : ∀ t > 0, p.ε * sDDot t = -sDot t - p.β * Tx (s t) t
  /-- Initial interface velocity $\dot{s}(0) = v_0$ (Eq. (6)). -/
  hic_sDot : sDot 0 = cfg.v₀

/-- Explicit backstepping boundary heat flux control law $q_{\mathrm{c}}(t)$ for the second-order
Stefan problem (`Control_1.tex`, Eq. (29)). -/
noncomputable def feedbackHeatFlux (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(p.k * c₂ / p.α) * (∫ x in (0 : ℝ)..(s t), (T x t - p.T_m)) -
    (p.k / p.β) * (c₁ * (s t - s_r) + c₂ * p.ε * sDot t)

theorem feedbackHeatFlux_def (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (t : ℝ) :
    feedbackHeatFlux p s_r c₁ c₂ T s sDot t =
      -(p.k * c₂ / p.α) * (∫ x in (0 : ℝ)..(s t), (T x t - p.T_m)) -
        (p.k / p.β) * (c₁ * (s t - s_r) + c₂ * p.ε * sDot t) :=
  rfl

/-- Closed-loop classical solution of (1)–(6) with boundary heat flux control law (29). -/
structure ClosedLoopStefanSol (p : StefanSecondOrderParams) (cfg : StefanInitialConfig)
    (s_r c₁ c₂ : ℝ) where
  /-- Closed-loop liquid temperature field $T(x, t)$. -/
  T : ℝ → ℝ → ℝ
  /-- Spatial partial derivative $T_x(x, t)$. -/
  Tx : ℝ → ℝ → ℝ
  /-- Second spatial partial derivative $T_{xx}(x, t)$. -/
  Txx : ℝ → ℝ → ℝ
  /-- Temporal partial derivative $T_t(x, t)$. -/
  Tt : ℝ → ℝ → ℝ
  /-- Mixed partial derivative $T_{xt}(x, t) = \partial_x T_t = \partial_t T_x$. -/
  Txt : ℝ → ℝ → ℝ
  /-- Moving interface position $s(t)$. -/
  s : ℝ → ℝ
  /-- Interface velocity $\dot{s}(t)$. -/
  sDot : ℝ → ℝ
  /-- Interface acceleration $\ddot{s}(t)$. -/
  sDDot : ℝ → ℝ
  /-- Underlying open-loop `ClassicalStefanSol` driven by `feedbackHeatFlux`. -/
  toClassical : ClassicalStefanSol p cfg (feedbackHeatFlux p s_r c₁ c₂ T s sDot)
  hT_eq : toClassical.T = T
  hTx_eq : toClassical.Tx = Tx
  hTxx_eq : toClassical.Txx = Txx
  hTt_eq : toClassical.Tt = Tt
  hTxt_eq : toClassical.Txt = Txt
  hs_eq : toClassical.s = s
  hsDot_eq : toClassical.sDot = sDot
  hsDDot_eq : toClassical.sDDot = sDDot

/-- Physical parameters of the third-order moving-boundary Stefan problem (`HighOrder_2.tex`,
Eqs. (54)–(57)). -/
@[ext]
structure ThirdOrderStefanParams where
  /-- Domain length $L > 0$. -/
  L : ℝ
  /-- Thermal diffusivity $\alpha > 0$. -/
  α : ℝ
  /-- Thermal conductivity $k > 0$. -/
  k : ℝ
  /-- Stefan latent-heat coupling parameter $\beta > 0$. -/
  β : ℝ
  /-- First CBF relaxation time $\varepsilon_1 > 0$. -/
  ε₁ : ℝ
  /-- Second CBF relaxation time $\varepsilon_2 > 0$. -/
  ε₂ : ℝ
  /-- Equilibrium melting temperature $T_{\mathrm{m}}$. -/
  T_m : ℝ
  hL : 0 < L
  hα : 0 < α
  hk : 0 < k
  hβ : 0 < β
  hε₁ : 0 < ε₁
  hε₂ : 0 < ε₂

/-- Projection of third-order parameters onto `StefanSecondOrderParams` with effective relaxation
time $\varepsilon_1 + \varepsilon_2$. -/
def ThirdOrderStefanParams.toSecondOrder (p : ThirdOrderStefanParams) :
    StefanSecondOrderParams where
  L := p.L
  α := p.α
  k := p.k
  β := p.β
  ε := p.ε₁ + p.ε₂
  T_m := p.T_m
  hL := p.hL
  hα := p.hα
  hk := p.hk
  hβ := p.hβ
  hε := add_pos p.hε₁ p.hε₂

theorem ThirdOrderStefanParams.toSecondOrder_def (p : ThirdOrderStefanParams) :
    p.toSecondOrder = {
      L := p.L, α := p.α, k := p.k, β := p.β, ε := p.ε₁ + p.ε₂, T_m := p.T_m,
      hL := p.hL, hα := p.hα, hk := p.hk, hβ := p.hβ, hε := add_pos p.hε₁ p.hε₂
    } :=
  rfl

/-- Initial configuration $(s_0, v_0, a_0, T_0)$ for the third-order Stefan problem
(`HighOrder_2.tex`, Section VI). -/
@[ext]
structure ThirdOrderInitialConfig where
  /-- Initial interface position $s_0$. -/
  s₀ : ℝ
  /-- Initial interface velocity $v_0 = \dot{s}(0)$. -/
  v₀ : ℝ
  /-- Initial interface acceleration $a_0 = \ddot{s}(0)$. -/
  a₀ : ℝ
  /-- Initial liquid temperature profile $T_0 : \mathbb{R} \to \mathbb{R}$. -/
  T₀ : ℝ → ℝ

/-- Projection of third-order initial configuration onto `StefanInitialConfig`. -/
def ThirdOrderInitialConfig.toSecondOrder (cfg : ThirdOrderInitialConfig) :
    StefanInitialConfig where
  s₀ := cfg.s₀
  v₀ := cfg.v₀
  T₀ := cfg.T₀

theorem ThirdOrderInitialConfig.toSecondOrder_def (cfg : ThirdOrderInitialConfig) :
    cfg.toSecondOrder = { s₀ := cfg.s₀, v₀ := cfg.v₀, T₀ := cfg.T₀ } :=
  rfl

/-- Explicit backstepping boundary heat flux control law $q_{\mathrm{c}}(t)$ for the third-order
Stefan problem (`HighOrder_2.tex`, Eq. (61)). -/
noncomputable def thirdOrderFeedbackHeatFlux (p : ThirdOrderStefanParams) (s_r c₁ c₂ c₃ : ℝ)
    (T : ℝ → ℝ → ℝ) (s sDot sDDot : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(p.k * c₃ / p.α) * (∫ x in (0 : ℝ)..(s t), (T x t - p.T_m)) -
    (p.k / p.β) *
      (c₁ * (s t - s_r) + c₂ * (p.ε₁ + p.ε₂) * sDot t + c₃ * p.ε₁ * p.ε₂ * sDDot t)

theorem thirdOrderFeedbackHeatFlux_def (p : ThirdOrderStefanParams) (s_r c₁ c₂ c₃ : ℝ)
    (T : ℝ → ℝ → ℝ) (s sDot sDDot : ℝ → ℝ) (t : ℝ) :
    thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ T s sDot sDDot t =
      -(p.k * c₃ / p.α) * (∫ x in (0 : ℝ)..(s t), (T x t - p.T_m)) -
        (p.k / p.β) *
          (c₁ * (s t - s_r) + c₂ * (p.ε₁ + p.ε₂) * sDot t + c₃ * p.ε₁ * p.ε₂ * sDDot t) :=
  rfl

/-- Closed-loop classical solution of the third-order moving-boundary Stefan problem
(`HighOrder_2.tex`, Eqs. (1)–(4), (57), (61)). -/
structure ClosedLoopThirdOrderSol (p : ThirdOrderStefanParams) (cfg : ThirdOrderInitialConfig)
    (s_r c₁ c₂ c₃ : ℝ) where
  /-- Closed-loop liquid temperature field $T(x, t)$. -/
  T : ℝ → ℝ → ℝ
  /-- Spatial partial derivative $T_x(x, t)$. -/
  Tx : ℝ → ℝ → ℝ
  /-- Second spatial partial derivative $T_{xx}(x, t)$. -/
  Txx : ℝ → ℝ → ℝ
  /-- Temporal partial derivative $T_t(x, t)$. -/
  Tt : ℝ → ℝ → ℝ
  /-- Moving interface position $s(t)$. -/
  s : ℝ → ℝ
  /-- Interface velocity $\dot{s}(t)$. -/
  sDot : ℝ → ℝ
  /-- Interface acceleration $\ddot{s}(t)$. -/
  sDDot : ℝ → ℝ
  /-- Interface jerk $\dddot{s}(t)$. -/
  sDDDot : ℝ → ℝ
  hs_pos : ∀ t ≥ 0, 0 < s t
  hs_deriv_Ici : ∀ t ≥ 0, HasDerivWithinAt s (sDot t) (Ici 0) t
  hs_deriv : ∀ t > 0, HasDerivAt s (sDot t) t
  hsDot_deriv_Ici : ∀ t ≥ 0, HasDerivWithinAt sDot (sDDot t) (Ici 0) t
  hsDot_deriv : ∀ t > 0, HasDerivAt sDot (sDDot t) t
  hsDDot_deriv_Ici : ∀ t ≥ 0, HasDerivWithinAt sDDot (sDDDot t) (Ici 0) t
  hsDDot_deriv : ∀ t > 0, HasDerivAt sDDot (sDDDot t) t
  hsDDDot_cont : ContinuousOn sDDDot (Ici 0)
  hT_cont : ContinuousOn (Function.uncurry T) {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (s q.2)}
  hTx_cont : ContinuousOn (Function.uncurry Tx) {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (s q.2)}
  hTxx_cont : ContinuousOn (Function.uncurry Txx) {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (s q.2)}
  hTt_cont : ContinuousOn (Function.uncurry Tt) {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (s q.2)}
  hT_dx_Icc : ∀ t ≥ 0, ∀ x ∈ Icc 0 (s t),
    HasDerivWithinAt (fun y ↦ T y t) (Tx x t) (Icc 0 (s t)) x
  hTx_dx : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), HasDerivAt (fun y ↦ Tx y t) (Txx x t) x
  hT_dt : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), HasDerivAt (fun τ ↦ T x τ) (Tt x t) t
  hpde : ∀ t > 0, ∀ x ∈ Ioo 0 (s t), Tt x t = p.α * Txx x t
  hbc_left : ∀ t > 0,
    -p.k * Tx 0 t = thirdOrderFeedbackHeatFlux p s_r c₁ c₂ c₃ T s sDot sDDot t
  hbc_right : ∀ t ≥ 0, T (s t) t = p.T_m
  hic_s : s 0 = cfg.s₀
  hic_T : ∀ x ∈ Icc 0 cfg.s₀, T x 0 = cfg.T₀ x
  hode3 : ∀ t > 0,
    p.ε₁ * p.ε₂ * sDDDot t + (p.ε₁ + p.ε₂) * sDDot t = -sDot t - p.β * Tx (s t) t
  hic_sDot : sDot 0 = cfg.v₀
  hic_sDDot : sDDot 0 = cfg.a₀

/-! ### 2. Non-Equilibrium Analytical Traveling-Wave Solution Witness -/

/-- Exact $C^\infty$ non-equilibrium traveling-wave classical solution of the second-order Stefan
problem (1)–(6) for any physical parameters `p` and initial interface position $s_0 \in (0, L)$:
$s(t) = s_0 + \alpha t$,
$T(x, t) = T_{\mathrm{m}} + \frac{\alpha}{\beta}(e^{\alpha t - (x - s_0)} - 1)$,
$q_{\mathrm{c}}(t) = \frac{k \alpha}{\beta} e^{\alpha t + s_0} > 0$, verifying joint non-vacuity
of `IsAdmissibleStefanInitial`, `IsNonnegInitialVelocity`, and `ClassicalStefanSol`. -/
theorem exists_travelingWave_classicalStefanSol (p : StefanSecondOrderParams) {s₀ : ℝ}
    (hs₀_pos : 0 < s₀) (hs₀_lt : s₀ < p.L) :
    ∃ (cfg : StefanInitialConfig) (qc : ℝ → ℝ) (sol : ClassicalStefanSol p cfg qc),
      IsAdmissibleStefanInitial p cfg ∧ IsNonnegInitialVelocity cfg ∧
        (∀ t ≥ 0, 0 < qc t) ∧ (∀ t ≥ 0, 0 < sol.sDot t) ∧
        (∀ t ≥ 0, ∀ x ∈ Ico 0 (sol.s t), p.T_m < sol.T x t) := by
  let cfg : StefanInitialConfig := {
    s₀ := s₀
    v₀ := p.α
    T₀ := fun x ↦ p.T_m + (p.α / p.β) * (Real.exp (-(x - s₀)) - 1)
  }
  let qc : ℝ → ℝ := fun t ↦ (p.k * p.α / p.β) * Real.exp (p.α * t + s₀)
  let T : ℝ → ℝ → ℝ := fun x t ↦ p.T_m + (p.α / p.β) * (Real.exp (p.α * t - (x - s₀)) - 1)
  let Tx : ℝ → ℝ → ℝ := fun x t ↦ -(p.α / p.β) * Real.exp (p.α * t - (x - s₀))
  let Txx : ℝ → ℝ → ℝ := fun x t ↦ (p.α / p.β) * Real.exp (p.α * t - (x - s₀))
  let Tt : ℝ → ℝ → ℝ := fun x t ↦ (p.α ^ 2 / p.β) * Real.exp (p.α * t - (x - s₀))
  let Txt : ℝ → ℝ → ℝ := fun x t ↦ -(p.α ^ 2 / p.β) * Real.exp (p.α * t - (x - s₀))
  let s : ℝ → ℝ := fun t ↦ s₀ + p.α * t
  let sDot : ℝ → ℝ := fun _ ↦ p.α
  let sDDot : ℝ → ℝ := fun _ ↦ 0
  have hexp_cont : Continuous (fun q : ℝ × ℝ ↦ Real.exp (p.α * q.2 - (q.1 - s₀))) :=
    Real.continuous_exp.comp
      ((continuous_const.mul continuous_snd).sub (continuous_fst.sub continuous_const))
  have hd_x : ∀ x t : ℝ, HasDerivAt (fun y ↦ T y t) (Tx x t) x := fun x t ↦ by
    have hin : HasDerivAt (fun y : ℝ ↦ p.α * t - (y - s₀)) (-1) x := by
      simpa using ((hasDerivAt_id x).sub_const s₀).const_sub (p.α * t)
    refine (((hin.exp.sub_const 1).const_mul (p.α / p.β)).const_add p.T_m).congr_deriv ?_
    dsimp [Tx]; ring
  have hd_xx : ∀ x t : ℝ, HasDerivAt (fun y ↦ Tx y t) (Txx x t) x := fun x t ↦ by
    have hin : HasDerivAt (fun y : ℝ ↦ p.α * t - (y - s₀)) (-1) x := by
      simpa using ((hasDerivAt_id x).sub_const s₀).const_sub (p.α * t)
    refine (hin.exp.const_mul (-(p.α / p.β))).congr_deriv ?_
    dsimp [Txx]; ring
  have hd_t : ∀ x t : ℝ, HasDerivAt (fun τ ↦ T x τ) (Tt x t) t := fun x t ↦ by
    have hin : HasDerivAt (fun τ : ℝ ↦ p.α * τ - (x - s₀)) p.α t := by
      simpa using ((hasDerivAt_id t).const_mul p.α).sub_const (x - s₀)
    refine (((hin.exp.sub_const 1).const_mul (p.α / p.β)).const_add p.T_m).congr_deriv ?_
    dsimp [Tt]; ring
  have hd_xt : ∀ x t : ℝ, HasDerivAt (fun τ ↦ Tx x τ) (Txt x t) t := fun x t ↦ by
    have hin : HasDerivAt (fun τ : ℝ ↦ p.α * τ - (x - s₀)) p.α t := by
      simpa using ((hasDerivAt_id t).const_mul p.α).sub_const (x - s₀)
    refine (hin.exp.const_mul (-(p.α / p.β))).congr_deriv ?_
    dsimp [Txt]; ring
  have hd_tx : ∀ x t : ℝ, HasDerivAt (fun y ↦ Tt y t) (Txt x t) x := fun x t ↦ by
    have hin : HasDerivAt (fun y : ℝ ↦ p.α * t - (y - s₀)) (-1) x := by
      simpa using ((hasDerivAt_id x).sub_const s₀).const_sub (p.α * t)
    refine (hin.exp.const_mul (p.α ^ 2 / p.β)).congr_deriv ?_
    dsimp [Txt]; ring
  let sol : ClassicalStefanSol p cfg qc := {
    T := T, Tx := Tx, Txx := Txx, Tt := Tt, Txt := Txt
    s := s, sDot := sDot, sDDot := sDDot
    hs_pos := fun t ht ↦ by dsimp [s]; nlinarith [p.hα]
    hs_deriv_Ici := fun t _ ↦ by
      simpa [s, sDot] using ((hasDerivAt_id t).const_mul p.α).const_add s₀ |>.hasDerivWithinAt
    hs_deriv := fun t _ ↦ by
      simpa [s, sDot] using ((hasDerivAt_id t).const_mul p.α).const_add s₀
    hsDot_deriv_Ici := fun t _ ↦ hasDerivWithinAt_const t (Ici 0) p.α
    hsDot_deriv := fun t _ ↦ hasDerivAt_const t p.α
    hsDDot_cont := continuousOn_const
    hT_cont := (continuousOn_const.add
      (continuousOn_const.mul (hexp_cont.continuousOn.sub continuousOn_const)))
    hTx_cont := continuousOn_const.mul hexp_cont.continuousOn
    hTxx_cont := continuousOn_const.mul hexp_cont.continuousOn
    hTt_cont := continuousOn_const.mul hexp_cont.continuousOn
    hTxt_cont := continuousOn_const.mul hexp_cont.continuousOn
    hT_dx_Icc := fun t _ x _ ↦ (hd_x x t).hasDerivWithinAt
    hTx_dx := fun t _ x _ ↦ hd_xx x t
    hT_dt := fun t _ x _ ↦ hd_t x t
    hTx_dt := fun t _ x _ ↦ hd_xt x t
    hTt_dx := fun t _ x _ ↦ hd_tx x t
    hpde := fun t _ x _ ↦ by dsimp [Tt, Txx]; ring
    hbc_left := fun t _ ↦ by
      dsimp [Tx, qc]
      have hsub : p.α * t - (0 - s₀) = p.α * t + s₀ := by ring
      rw [hsub]; ring
    hbc_right := fun t _ ↦ by
      dsimp [T, s]
      have hsub : p.α * t - (s₀ + p.α * t - s₀) = 0 := by ring
      rw [hsub, Real.exp_zero, sub_self, mul_zero, add_zero]
    hic_s := by dsimp [s]; ring
    hic_T := fun x _ ↦ by dsimp [T, cfg]; ring_nf
    hode := fun t _ ↦ by
      dsimp [sDDot, sDot, Tx, s]
      have hsub : p.α * t - (s₀ + p.α * t - s₀) = 0 := by ring
      rw [hsub, Real.exp_zero, mul_one]
      have hβ : p.β ≠ 0 := p.hβ.ne'
      field_simp [hβ]; ring
    hic_sDot := rfl
  }
  have hT₀_c1 : ContDiff ℝ 1 cfg.T₀ := by
    have hin : ContDiff ℝ 1 (fun x : ℝ ↦ -(x - s₀)) :=
      (contDiff_id.sub contDiff_const).neg
    exact contDiff_const.add (contDiff_const.mul (hin.exp.sub contDiff_const))
  refine ⟨cfg, qc, sol,
    ⟨hs₀_pos, hs₀_lt, hT₀_c1.contDiffOn, fun x hx ↦ ?_, ?_⟩,
    p.hα.le, fun t _ ↦ ?_, fun _ _ ↦ p.hα, fun t _ x hx ↦ ?_⟩
  · dsimp [cfg]
    have h1 : 1 ≤ Real.exp (-(x - s₀)) := Real.one_le_exp (by linarith [hx.2])
    nlinarith [div_pos p.hα p.hβ]
  · simp [cfg]
  · dsimp [qc]; positivity [p.hk, p.hα, p.hβ, Real.exp_pos (p.α * t + s₀)]
  · dsimp [sol, T]
    have h1 : 1 < Real.exp (p.α * t - (x - s₀)) :=
      Real.one_lt_exp_iff.mpr (by dsimp [sol, s] at hx; linarith [hx.2])
    nlinarith [div_pos p.hα p.hβ]

end Papers.arxiv_2510_06571
