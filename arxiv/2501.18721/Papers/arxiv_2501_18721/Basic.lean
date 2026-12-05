module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Option Valuation PDEs, CEV Cauchy Reduction, and Heat Equation Predicates

Formalization of the foundational payoff, boundary limit conditions, terminal and forward CEV
partial differential operators, classical solution predicates, time-reversal equivalence, and whole-
line heat equation predicates from Section 1 of Ekaterina A. Ladykova and Olga S. Rozanova,
*On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`).

## Main declarations

- **Call payoff and option boundary conditions**:
  - `Papers.arxiv_2501_18721.callPayoff`: European call payoff $\Phi(x) = \max(0, x - K)$,
    together with convexity, linear growth, and asymptotic slope $\Phi(x)/x \to 1$ as
    $x \to +\infty$.
  - `Papers.arxiv_2501_18721.HasOptionBoundaryLimits`,
    `Papers.arxiv_2501_18721.HasOptionBoundaryLimitsIoi`: traditional option boundary limits
    $U(t, 0^+) = 0$ and $U(t, +\infty) = +\infty$.
- **CEV differential operators and classical solution predicates**:
  - `Papers.arxiv_2501_18721.cevTerminalOp`, `Papers.arxiv_2501_18721.cevOp`: terminal
    Black--Scholes--CEV spatial operator and zero-rate forward CEV diffusion operator
    $\frac{1}{2}\sigma^2 x^{2\alpha}\partial_x^2$.
  - `Papers.arxiv_2501_18721.IsCEVTerminalSol`, `Papers.arxiv_2501_18721.SolvesCEVPDEOn`,
    `Papers.arxiv_2501_18721.IsCEVCauchySol`,
    `Papers.arxiv_2501_18721.IsCEVClosedCauchySol`: classical solution predicates on
    $(0, \infty)$ and $[0, \infty)$.
  - `Papers.arxiv_2501_18721.timeReverse`,
    `Papers.arxiv_2501_18721.isCEVTerminalSol_zero_iff_isCEVCauchySol_timeReverse`: exact
    reduction of the zero-rate terminal boundary value problem to the forward CEV Cauchy problem
    via $t = T - \tau$.
- **Heat equation predicates**:
  - `Papers.arxiv_2501_18721.SolvesHeatPDEOn`, `Papers.arxiv_2501_18721.IsHeatCauchySol`:
    whole-line classical heat equation predicates and linear superposition closure.

## Source correspondence

- **Terminal CEV option PDE and call payoff** (`\eqref{Main}`, `\eqref{MainD}`, `\eqref{call}`,
  `\eqref{BC_opt}`, `main.tex` lines 93--100, 129--131):
  `Papers.arxiv_2501_18721.cevTerminalOp`, `Papers.arxiv_2501_18721.IsCEVTerminalSol`,
  `Papers.arxiv_2501_18721.callPayoff`,
  `Papers.arxiv_2501_18721.HasOptionBoundaryLimits`,
  `Papers.arxiv_2501_18721.HasOptionBoundaryLimitsIoi`.
- **Zero-rate forward CEV Cauchy problem** (`\eqref{Main1}`, `\eqref{MainD1}`,
  `main.tex` lines 145--150):
  `Papers.arxiv_2501_18721.cevOp`, `Papers.arxiv_2501_18721.SolvesCEVPDEOn`,
  `Papers.arxiv_2501_18721.IsCEVCauchySol`, `Papers.arxiv_2501_18721.IsCEVClosedCauchySol`,
  `Papers.arxiv_2501_18721.timeReverse`,
  `Papers.arxiv_2501_18721.isCEVTerminalSol_zero_iff_isCEVCauchySol_timeReverse`.

## Formalization Notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter Set

/-! ### 1. Call Option Payoff and Option Boundary Limits -/

/-- European call option payoff $\max(0, x - K)$ at strike $K$ and asset price $x$. -/
def callPayoff (K x : ℝ) : ℝ := max 0 (x - K)

/-- Unfolding formula for `callPayoff`. -/
theorem callPayoff_def (K x : ℝ) : callPayoff K x = max 0 (x - K) := by rfl

@[simp, grind =]
theorem callPayoff_apply (K x : ℝ) : callPayoff K x = max 0 (x - K) := by rfl

/-- The call option payoff is everywhere nonnegative. -/
theorem callPayoff_nonneg (K x : ℝ) : 0 ≤ callPayoff K x := le_max_left 0 (x - K)

/-- Below or at the strike price $K$, the call option payoff vanishes. -/
theorem callPayoff_of_le {K x : ℝ} (h : x ≤ K) : callPayoff K x = 0 :=
  max_eq_left (sub_nonpos.mpr h)

/-- Above or at the strike price $K$, the call option payoff equals $x - K$. -/
theorem callPayoff_of_ge {K x : ℝ} (h : K ≤ x) : callPayoff K x = x - K :=
  max_eq_right (sub_nonneg.mpr h)

/-- At zero asset price, a call option with nonnegative strike has zero payoff. -/
theorem callPayoff_zero_right {K : ℝ} (hK : 0 ≤ K) : callPayoff K 0 = 0 :=
  callPayoff_of_le hK

/-- Continuity of the call option payoff $x \mapsto \max(0, x - K)$ on $\mathbb{R}$. -/
theorem continuous_callPayoff (K : ℝ) : Continuous (callPayoff K) :=
  continuous_const.max (continuous_id.sub continuous_const)

/-- Convexity of the call option payoff $x \mapsto \max(0, x - K)$ on $\mathbb{R}$. -/
theorem convexOn_callPayoff (K : ℝ) : ConvexOn ℝ Set.univ (callPayoff K) :=
  (convexOn_const 0 convex_univ).sup ((convexOn_id convex_univ).sub (concaveOn_const K convex_univ))

/-- For nonnegative strike $K \ge 0$ and asset price $x \ge 0$, $\max(0, x - K) \le x$. -/
theorem callPayoff_le_self {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) : callPayoff K x ≤ x :=
  max_le hx (sub_le_self x hK)

/-- For nonnegative strike $K \ge 0$ and asset price $x \ge 0$, $|\max(0, x - K)| \le x$. -/
theorem abs_callPayoff_le_self {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) : |callPayoff K x| ≤ x := by
  rw [abs_of_nonneg (callPayoff_nonneg K x)]
  exact callPayoff_le_self hK hx

/-- The call option payoff diverges to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_callPayoff_atTop (K : ℝ) : Tendsto (callPayoff K) atTop atTop :=
  tendsto_atTop_mono (fun x ↦ le_max_right 0 (x - K))
    (tendsto_atTop_add_const_right atTop (-K) tendsto_id)

/-- Asymptotic unit slope of the call payoff: $\mathrm{callPayoff}(K, x) / x \to 1$ as
$x \to +\infty$. -/
theorem tendsto_callPayoff_div_self_atTop (K : ℝ) :
    Tendsto (fun x ↦ callPayoff K x / x) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ ↦ K / x) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := K)).div_atTop tendsto_id
  have hlim : Tendsto (fun x : ℝ ↦ 1 - K / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop (0 : ℝ)] with x hxK hx0
  rw [callPayoff_of_ge hxK, sub_div, div_self hx0.ne']

/-- The call option payoff does not have sublinear growth at infinity:
$\mathrm{callPayoff}(K, x) / x$ does not converge to $0$ as $x \to +\infty$. -/
theorem not_tendsto_callPayoff_div_self_zero (K : ℝ) :
    ¬ Tendsto (fun x ↦ callPayoff K x / x) atTop (𝓝 0) :=
  fun h0 ↦ zero_ne_one (tendsto_nhds_unique h0 (tendsto_callPayoff_div_self_atTop K))

/-- Traditional option boundary conditions $U(t, 0^+) = 0$ and $U(t, +\infty) = +\infty$ on the
open time horizon $t \in (0, T)$. -/
def HasOptionBoundaryLimits (T : ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioo 0 T,
    Filter.Tendsto (U t) (𝓝[>] 0) (𝓝 0) ∧ Filter.Tendsto (U t) Filter.atTop Filter.atTop

/-- Unfolding formula for `HasOptionBoundaryLimits`. -/
theorem hasOptionBoundaryLimits_def (T : ℝ) (U : ℝ → ℝ → ℝ) :
    HasOptionBoundaryLimits T U = (∀ t ∈ Set.Ioo 0 T,
      Filter.Tendsto (U t) (𝓝[>] 0) (𝓝 0) ∧ Filter.Tendsto (U t) Filter.atTop Filter.atTop) := by
  rfl

@[simp, grind =]
theorem hasOptionBoundaryLimits_iff {T : ℝ} {U : ℝ → ℝ → ℝ} :
    HasOptionBoundaryLimits T U ↔ ∀ t ∈ Set.Ioo 0 T,
      Filter.Tendsto (U t) (𝓝[>] 0) (𝓝 0) ∧ Filter.Tendsto (U t) Filter.atTop Filter.atTop :=
  Iff.rfl

/-- Traditional option boundary conditions $U(t, 0^+) = 0$ and $U(t, +\infty) = +\infty$ for all
positive times $t > 0$. -/
def HasOptionBoundaryLimitsIoi (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, Filter.Tendsto (U t) (𝓝[>] 0) (𝓝 0) ∧ Filter.Tendsto (U t) Filter.atTop Filter.atTop

/-- Unfolding formula for `HasOptionBoundaryLimitsIoi`. -/
theorem hasOptionBoundaryLimitsIoi_def (U : ℝ → ℝ → ℝ) :
    HasOptionBoundaryLimitsIoi U = (∀ t > 0,
      Filter.Tendsto (U t) (𝓝[>] 0) (𝓝 0) ∧ Filter.Tendsto (U t) Filter.atTop Filter.atTop) := by
  rfl

@[simp, grind =]
theorem hasOptionBoundaryLimitsIoi_iff {U : ℝ → ℝ → ℝ} :
    HasOptionBoundaryLimitsIoi U ↔ ∀ t > 0,
      Filter.Tendsto (U t) (𝓝[>] 0) (𝓝 0) ∧ Filter.Tendsto (U t) Filter.atTop Filter.atTop :=
  Iff.rfl

/-- Global positive-time option boundary limits imply option boundary limits on $(0, T)$. -/
theorem HasOptionBoundaryLimitsIoi.hasOptionBoundaryLimits {U : ℝ → ℝ → ℝ}
    (h : HasOptionBoundaryLimitsIoi U) (T : ℝ) : HasOptionBoundaryLimits T U :=
  fun t ht ↦ h t ht.1

/-! ### 2. CEV Differential Operators and Classical Solution Predicates -/

/-- Spatial Black--Scholes--CEV pricing operator
$r x V'(x) + \frac{1}{2}\sigma^2 x^{2\alpha} V''(x) - r V(x)$ appearing in the terminal boundary
value problem $U_\tau + \mathcal{L}_{r,\sigma,\alpha} U = 0$. -/
noncomputable def cevTerminalOp (r σ α : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  r * x * deriv V x + (1 / 2) * σ ^ 2 * x ^ (2 * α) * deriv (deriv V) x - r * V x

/-- Unfolding formula for `cevTerminalOp`. -/
theorem cevTerminalOp_def (r σ α : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    cevTerminalOp r σ α V x =
      r * x * deriv V x + (1 / 2) * σ ^ 2 * x ^ (2 * α) * deriv (deriv V) x - r * V x := by rfl

@[simp, grind =]
theorem cevTerminalOp_apply (r σ α : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    cevTerminalOp r σ α V x =
      r * x * deriv V x + (1 / 2) * σ ^ 2 * x ^ (2 * α) * deriv (deriv V) x - r * V x := by rfl

/-- Zero-rate CEV diffusion operator $\frac{1}{2}\sigma^2 x^{2\alpha} V''(x)$. -/
noncomputable def cevOp (σ α : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * σ ^ 2 * x ^ (2 * α) * deriv (deriv V) x

/-- Unfolding formula for `cevOp`. -/
theorem cevOp_def (σ α : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    cevOp σ α V x = (1 / 2) * σ ^ 2 * x ^ (2 * α) * deriv (deriv V) x := by rfl

@[simp, grind =]
theorem cevOp_apply (σ α : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    cevOp σ α V x = (1 / 2) * σ ^ 2 * x ^ (2 * α) * deriv (deriv V) x := by rfl

/-- At zero risk-free rate $r = 0$, `cevTerminalOp` reduces to `cevOp`. -/
theorem cevTerminalOp_zero_rate (σ α : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    cevTerminalOp 0 σ α V x = cevOp σ α V x := by simp

/-- The CEV operator vanishes on constant functions. -/
theorem cevOp_const (σ α c x : ℝ) : cevOp σ α (fun _ ↦ c) x = 0 := by simp

/-- The CEV operator vanishes on the identity function $y \mapsto y$. -/
theorem cevOp_id (σ α x : ℝ) : cevOp σ α (fun y ↦ y) x = 0 := by
  have hd : deriv (fun y : ℝ ↦ y) = fun _ ↦ 1 := funext fun _ ↦ deriv_id _
  simp [hd]

/-- The CEV operator vanishes on any affine function $y \mapsto C_1 + C_2 y$. -/
theorem cevOp_affine (σ α C₁ C₂ x : ℝ) : cevOp σ α (fun y ↦ C₁ + C₂ * y) x = 0 := by
  have hd : deriv (fun y : ℝ ↦ C₁ + C₂ * y) = fun _ ↦ C₂ := by
    ext y
    exact (((hasDerivAt_const y C₁).add ((hasDerivAt_id' y).const_mul C₂)).congr_deriv
      (by ring)).deriv
  simp [hd]

/-- Homogeneity of the CEV operator under scalar multiplication. -/
theorem cevOp_const_mul (σ α c : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    cevOp σ α (fun y ↦ c * V y) x = c * cevOp σ α V x := by
  have hd1 : deriv (fun y ↦ c * V y) = fun y ↦ c * deriv V y :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [cevOp_def, cevOp_def, hd1, deriv_const_mul_field c]
  ring

/-- Additivity of the CEV operator on functions differentiable near $x$ with differentiable first
derivatives at $x$. -/
theorem cevOp_add (σ α : ℝ) {V₁ V₂ : ℝ → ℝ} {x : ℝ}
    (hV₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V₁ y)
    (hV₂ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V₂ y)
    (hdV₁ : DifferentiableAt ℝ (deriv V₁) x)
    (hdV₂ : DifferentiableAt ℝ (deriv V₂) x) :
    cevOp σ α (fun y ↦ V₁ y + V₂ y) x = cevOp σ α V₁ x + cevOp σ α V₂ x := by
  have hderiv : deriv (fun y ↦ V₁ y + V₂ y) =ᶠ[𝓝 x] fun y ↦ deriv V₁ y + deriv V₂ y := by
    filter_upwards [hV₁, hV₂] with y hy₁ hy₂ using deriv_fun_add hy₁ hy₂
  rw [cevOp_def, cevOp_def, cevOp_def, hderiv.deriv_eq, deriv_fun_add hdV₁ hdV₂]
  ring

/-- Linearity of the CEV operator under subtraction for functions differentiable near $x$ with
differentiable first derivatives at $x$. -/
theorem cevOp_sub (σ α : ℝ) {V₁ V₂ : ℝ → ℝ} {x : ℝ}
    (hV₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V₁ y)
    (hV₂ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V₂ y)
    (hdV₁ : DifferentiableAt ℝ (deriv V₁) x)
    (hdV₂ : DifferentiableAt ℝ (deriv V₂) x) :
    cevOp σ α (fun y ↦ V₁ y - V₂ y) x = cevOp σ α V₁ x - cevOp σ α V₂ x := by
  have hderiv : deriv (fun y ↦ V₁ y - V₂ y) =ᶠ[𝓝 x] fun y ↦ deriv V₁ y - deriv V₂ y := by
    filter_upwards [hV₁, hV₂] with y hy₁ hy₂ using deriv_fun_sub hy₁ hy₂
  rw [cevOp_def, cevOp_def, cevOp_def, hderiv.deriv_eq, deriv_fun_sub hdV₁ hdV₂]
  ring

/-- Classical solution of the terminal CEV option valuation problem
$U_\tau + r x U_x + \frac{1}{2}\sigma^2 x^{2\alpha} U_{xx} - r U = 0$ on $(0, T) \times (0, \infty)$
with continuity on $[0, T] \times (0, \infty)$ and terminal condition $U(T, x) = \Phi(x)$ for
$x > 0$. -/
def IsCEVTerminalSol (r σ α T : ℝ) (Φ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ioi 0) ∧
    (∀ τ ∈ Set.Ioo 0 T, ∀ x > 0,
      DifferentiableAt ℝ (fun s ↦ U s x) τ ∧
        DifferentiableAt ℝ (U τ) x ∧
        DifferentiableAt ℝ (deriv (U τ)) x ∧
        deriv (fun s ↦ U s x) τ + cevTerminalOp r σ α (U τ) x = 0) ∧
    (∀ x > 0, U T x = Φ x)

/-- Unfolding formula for `IsCEVTerminalSol`. -/
theorem isCEVTerminalSol_def (r σ α T : ℝ) (Φ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsCEVTerminalSol r σ α T Φ U =
      (ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ioi 0) ∧
        (∀ τ ∈ Set.Ioo 0 T, ∀ x > 0,
          DifferentiableAt ℝ (fun s ↦ U s x) τ ∧
            DifferentiableAt ℝ (U τ) x ∧
            DifferentiableAt ℝ (deriv (U τ)) x ∧
            deriv (fun s ↦ U s x) τ + cevTerminalOp r σ α (U τ) x = 0) ∧
        (∀ x > 0, U T x = Φ x)) := by rfl

@[simp, grind =]
theorem isCEVTerminalSol_iff {r σ α T : ℝ} {Φ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsCEVTerminalSol r σ α T Φ U ↔
      ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ioi 0) ∧
        (∀ τ ∈ Set.Ioo 0 T, ∀ x > 0,
          DifferentiableAt ℝ (fun s ↦ U s x) τ ∧
            DifferentiableAt ℝ (U τ) x ∧
            DifferentiableAt ℝ (deriv (U τ)) x ∧
            deriv (fun s ↦ U s x) τ + cevTerminalOp r σ α (U τ) x = 0) ∧
        (∀ x > 0, U T x = Φ x) := Iff.rfl

/-- Classical solution of the forward zero-rate CEV PDE
$U_t = \frac{1}{2}\sigma^2 x^{2\alpha} U_{xx}$ on $I \times (0, \infty)$. -/
def SolvesCEVPDEOn (σ α : ℝ) (I : Set ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x > 0,
    DifferentiableAt ℝ (fun s ↦ U s x) t ∧
      DifferentiableAt ℝ (U t) x ∧
      DifferentiableAt ℝ (deriv (U t)) x ∧
      deriv (fun s ↦ U s x) t = cevOp σ α (U t) x

/-- Unfolding formula for `SolvesCEVPDEOn`. -/
theorem solvesCEVPDEOn_def (σ α : ℝ) (I : Set ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesCEVPDEOn σ α I U =
      (∀ t ∈ I, ∀ x > 0,
        DifferentiableAt ℝ (fun s ↦ U s x) t ∧
          DifferentiableAt ℝ (U t) x ∧
          DifferentiableAt ℝ (deriv (U t)) x ∧
          deriv (fun s ↦ U s x) t = cevOp σ α (U t) x) := by rfl

@[simp, grind =]
theorem solvesCEVPDEOn_iff {σ α : ℝ} {I : Set ℝ} {U : ℝ → ℝ → ℝ} :
    SolvesCEVPDEOn σ α I U ↔
      ∀ t ∈ I, ∀ x > 0,
        DifferentiableAt ℝ (fun s ↦ U s x) t ∧
          DifferentiableAt ℝ (U t) x ∧
          DifferentiableAt ℝ (deriv (U t)) x ∧
          deriv (fun s ↦ U s x) t = cevOp σ α (U t) x := Iff.rfl

/-- Classical solution of the forward CEV Cauchy problem on $[0, T] \times (0, \infty)$ with initial
condition $U(0, x) = \Phi(x)$ for $x > 0$. -/
def IsCEVCauchySol (σ α T : ℝ) (Φ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ioi 0) ∧
    SolvesCEVPDEOn σ α (Set.Ioo 0 T) U ∧ (∀ x > 0, U 0 x = Φ x)

/-- Unfolding formula for `IsCEVCauchySol`. -/
theorem isCEVCauchySol_def (σ α T : ℝ) (Φ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsCEVCauchySol σ α T Φ U = (ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ioi 0) ∧
      SolvesCEVPDEOn σ α (Set.Ioo 0 T) U ∧ (∀ x > 0, U 0 x = Φ x)) := by rfl

@[simp, grind =]
theorem isCEVCauchySol_iff {σ α T : ℝ} {Φ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsCEVCauchySol σ α T Φ U ↔ ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ioi 0) ∧
      SolvesCEVPDEOn σ α (Set.Ioo 0 T) U ∧ (∀ x > 0, U 0 x = Φ x) := Iff.rfl

/-- Classical solution of the forward CEV Cauchy problem continuous up to the spatial boundary
$[0, T] \times [0, \infty)$ with initial condition $U(0, x) = \Phi(x)$ for $x \ge 0$. -/
def IsCEVClosedCauchySol (σ α T : ℝ) (Φ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
    SolvesCEVPDEOn σ α (Set.Ioo 0 T) U ∧ (∀ x ≥ 0, U 0 x = Φ x)

/-- Unfolding formula for `IsCEVClosedCauchySol`. -/
theorem isCEVClosedCauchySol_def (σ α T : ℝ) (Φ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsCEVClosedCauchySol σ α T Φ U =
      (ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
        SolvesCEVPDEOn σ α (Set.Ioo 0 T) U ∧ (∀ x ≥ 0, U 0 x = Φ x)) := by rfl

@[simp, grind =]
theorem isCEVClosedCauchySol_iff {σ α T : ℝ} {Φ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsCEVClosedCauchySol σ α T Φ U ↔
      ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ici 0) ∧
        SolvesCEVPDEOn σ α (Set.Ioo 0 T) U ∧ (∀ x ≥ 0, U 0 x = Φ x) := Iff.rfl

/-- Every closed-half-line CEV Cauchy solution restricts to an open-half-line CEV Cauchy
solution. -/
theorem IsCEVClosedCauchySol.toIsCEVCauchySol {σ α T : ℝ} {Φ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : IsCEVClosedCauchySol σ α T Φ U) : IsCEVCauchySol σ α T Φ U :=
  ⟨h.1.mono (Set.prod_mono_right Set.Ioi_subset_Ici_self), h.2.1, fun x hx ↦ h.2.2 x hx.le⟩

/-- Congruence of `SolvesCEVPDEOn` under agreement on `(0, ∞)`. -/
theorem solvesCEVPDEOn_congr_pos {σ α : ℝ} {I : Set ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hEq : ∀ s : ℝ, ∀ x > 0, U₁ s x = U₂ s x) (h₁ : SolvesCEVPDEOn σ α I U₁) :
    SolvesCEVPDEOn σ α I U₂ := by
  intro t ht x hx
  obtain ⟨hdt, hdx, hdxx, hpde⟩ := h₁ t ht x hx
  have htime : (fun s ↦ U₁ s x) = fun s ↦ U₂ s x := funext fun s ↦ hEq s x hx
  have hspace : U₁ t =ᶠ[𝓝 x] U₂ t := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using hEq t y hy
  rw [htime] at hdt hpde
  refine ⟨hdt, hdx.congr_of_eventuallyEq hspace.symm,
    hdxx.congr_of_eventuallyEq hspace.deriv.symm, ?_⟩
  rw [hpde, cevOp_def, cevOp_def, hspace.deriv.deriv_eq]

/-- Restriction of `SolvesCEVPDEOn` to a smaller time subset. -/
theorem SolvesCEVPDEOn.mono {σ α : ℝ} {I J : Set ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesCEVPDEOn σ α J U) (hIJ : I ⊆ J) : SolvesCEVPDEOn σ α I U :=
  fun t ht ↦ h t (hIJ ht)

/-- Closure of `SolvesCEVPDEOn` under pointwise addition. -/
theorem SolvesCEVPDEOn.add {σ α : ℝ} {I : Set ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (h₁ : SolvesCEVPDEOn σ α I U₁) (h₂ : SolvesCEVPDEOn σ α I U₂) :
    SolvesCEVPDEOn σ α I (fun t x ↦ U₁ t x + U₂ t x) := by
  intro t ht x hx
  have ht₁ := h₁ t ht x hx
  have ht₂ := h₂ t ht x hx
  have hnhds₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (U₁ t) y :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ (h₁ t ht y hy).2.1
  have hnhds₂ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (U₂ t) y :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ (h₂ t ht y hy).2.1
  have hderiv :
      deriv (fun y ↦ U₁ t y + U₂ t y) =ᶠ[𝓝 x] fun y ↦ deriv (U₁ t) y + deriv (U₂ t) y := by
    filter_upwards [hnhds₁, hnhds₂] with y hy₁ hy₂ using deriv_fun_add hy₁ hy₂
  refine ⟨ht₁.1.add ht₂.1, ht₁.2.1.add ht₂.2.1,
    (ht₁.2.2.1.add ht₂.2.2.1).congr_of_eventuallyEq hderiv, ?_⟩
  dsimp only
  rw [deriv_fun_add ht₁.1 ht₂.1, ht₁.2.2.2, ht₂.2.2.2,
    cevOp_add σ α hnhds₁ hnhds₂ ht₁.2.2.1 ht₂.2.2.1]

/-- Closure of `SolvesCEVPDEOn` under scalar multiplication. -/
theorem SolvesCEVPDEOn.const_mul {σ α : ℝ} {I : Set ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesCEVPDEOn σ α I U) (c : ℝ) :
    SolvesCEVPDEOn σ α I (fun t x ↦ c * U t x) := by
  intro t ht x hx
  have htU := h t ht x hx
  have hd1 : deriv (fun y ↦ c * U t y) = fun y ↦ c * deriv (U t) y :=
    funext fun _ ↦ deriv_const_mul_field c
  refine ⟨htU.1.const_mul c, htU.2.1.const_mul c, ?_, ?_⟩
  · dsimp only; rw [hd1]; exact htU.2.2.1.const_mul c
  · dsimp only; rw [deriv_const_mul_field c, htU.2.2.2, cevOp_const_mul]

/-- Closure of `SolvesCEVPDEOn` under pointwise subtraction. -/
theorem SolvesCEVPDEOn.sub {σ α : ℝ} {I : Set ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (h₁ : SolvesCEVPDEOn σ α I U₁) (h₂ : SolvesCEVPDEOn σ α I U₂) :
    SolvesCEVPDEOn σ α I (fun t x ↦ U₁ t x - U₂ t x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using h₁.add (h₂.const_mul (-1))

/-- Closure of `IsCEVCauchySol` under addition of solutions and initial data. -/
theorem IsCEVCauchySol.add {σ α T : ℝ} {Φ₁ Φ₂ : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (h₁ : IsCEVCauchySol σ α T Φ₁ U₁) (h₂ : IsCEVCauchySol σ α T Φ₂ U₂) :
    IsCEVCauchySol σ α T (fun x ↦ Φ₁ x + Φ₂ x) (fun t x ↦ U₁ t x + U₂ t x) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun x hx ↦ by dsimp only; rw [h₁.2.2 x hx, h₂.2.2 x hx]⟩

/-- Closure of `IsCEVCauchySol` under subtraction of solutions and initial data. -/
theorem IsCEVCauchySol.sub {σ α T : ℝ} {Φ₁ Φ₂ : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (h₁ : IsCEVCauchySol σ α T Φ₁ U₁) (h₂ : IsCEVCauchySol σ α T Φ₂ U₂) :
    IsCEVCauchySol σ α T (fun x ↦ Φ₁ x - Φ₂ x) (fun t x ↦ U₁ t x - U₂ t x) :=
  ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, fun x hx ↦ by dsimp only; rw [h₁.2.2 x hx, h₂.2.2 x hx]⟩

/-- Closure of `IsCEVCauchySol` under scalar multiplication. -/
theorem IsCEVCauchySol.const_mul {σ α T : ℝ} {Φ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : IsCEVCauchySol σ α T Φ U) (c : ℝ) :
    IsCEVCauchySol σ α T (fun x ↦ c * Φ x) (fun t x ↦ c * U t x) :=
  ⟨continuousOn_const.mul h.1, h.2.1.const_mul c, fun x hx ↦ by dsimp only; rw [h.2.2 x hx]⟩

/-- Every stationary affine profile $(t, x) \mapsto C_1 + C_2 x$ solves the CEV PDE on any time set
$I$ for all parameters $\sigma, \alpha \in \mathbb{R}$. -/
theorem solvesCEVPDEOn_affine (σ α : ℝ) (I : Set ℝ) (C₁ C₂ : ℝ) :
    SolvesCEVPDEOn σ α I (fun _ x ↦ C₁ + C₂ * x) := by
  intro t _ x _
  have hd : deriv (fun y : ℝ ↦ C₁ + C₂ * y) = fun _ ↦ C₂ := by
    ext y
    exact (((hasDerivAt_const y C₁).add ((hasDerivAt_id' y).const_mul C₂)).congr_deriv
      (by ring)).deriv
  refine ⟨differentiableAt_const _,
    (differentiableAt_const C₁).add (differentiableAt_id.const_mul C₂), ?_, ?_⟩
  · dsimp only; rw [hd]; exact differentiableAt_const C₂
  · dsimp only; rw [deriv_const, cevOp_affine]

/-- Time-reversal transformation $(t, x) \mapsto U(T - t, x)$ converting a terminal problem on
$[0, T]$ into a forward initial value problem. -/
def timeReverse (T : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := U (T - t) x

/-- Unfolding formula for `timeReverse`. -/
theorem timeReverse_def (T : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeReverse T U t x = U (T - t) x := by rfl

@[simp, grind =]
theorem timeReverse_apply (T : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeReverse T U t x = U (T - t) x := by rfl

/-- Applying `timeReverse T` twice recovers the original spacetime function. -/
theorem timeReverse_timeReverse (T : ℝ) (U : ℝ → ℝ → ℝ) :
    timeReverse T (timeReverse T U) = U := by ext t x; simp

/-- Pointwise involution property of `timeReverse T`. -/
theorem timeReverse_timeReverse_apply (T : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeReverse T (timeReverse T U) t x = U t x := by simp

private lemma continuousOn_timeReverse {T : ℝ} {U : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hU : ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ S)) :
    ContinuousOn (Function.uncurry (timeReverse T U)) (Set.Icc 0 T ×ˢ S) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ (T - p.1, p.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  refine hU.comp hcont.continuousOn ?_
  rintro ⟨t, x⟩ ⟨⟨ht0, htT⟩, hx⟩
  exact ⟨⟨by linarith, by linarith⟩, hx⟩

/-- Exact equivalence between the zero-rate terminal CEV problem on $[0, T] \times (0, \infty)$ and
the forward CEV Cauchy problem for the time-reversed function `timeReverse T U`. -/
theorem isCEVTerminalSol_zero_iff_isCEVCauchySol_timeReverse
    {σ α T : ℝ} {Φ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsCEVTerminalSol 0 σ α T Φ U ↔ IsCEVCauchySol σ α T Φ (timeReverse T U) := by
  constructor
  · rintro ⟨hcont, hpde, hterm⟩
    refine ⟨continuousOn_timeReverse hcont, ?_, fun x hx ↦ by simpa using hterm x hx⟩
    intro t ⟨ht0, htT⟩ x hx
    obtain ⟨hdt, hdx, hdxx, heq⟩ := hpde (T - t) ⟨by linarith, by linarith⟩ x hx
    have hhas : HasDerivAt (fun s ↦ U (T - s) x) (deriv (fun s ↦ U s x) (T - t) * (-1)) t :=
      hdt.hasDerivAt.comp t ((hasDerivAt_id t).const_sub T)
    refine ⟨hhas.differentiableAt, hdx, hdxx, ?_⟩
    change deriv (fun s ↦ U (T - s) x) t = cevOp σ α (U (T - t)) x
    rw [hhas.deriv]
    rw [cevTerminalOp_zero_rate] at heq
    linarith
  · rintro ⟨hcont, hpde, hinit⟩
    have hcont' : ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ioi 0) := by
      rw [← timeReverse_timeReverse T U]
      exact continuousOn_timeReverse hcont
    refine ⟨hcont', ?_, fun x hx ↦ by simpa using hinit x hx⟩
    intro τ ⟨hτ0, hτT⟩ x hx
    obtain ⟨hdt, hdx, hdxx, heq⟩ := hpde (T - τ) ⟨by linarith, by linarith⟩ x hx
    have hhas : HasDerivAt (fun s ↦ timeReverse T U (T - s) x)
        (deriv (fun s ↦ timeReverse T U s x) (T - τ) * (-1)) τ :=
      hdt.hasDerivAt.comp τ ((hasDerivAt_id τ).const_sub T)
    have hfun : (fun s ↦ timeReverse T U (T - s) x) = fun s ↦ U s x := by ext s; simp
    have hslice : timeReverse T U (T - τ) = U τ := by ext y; simp
    rw [hfun] at hhas
    rw [hslice] at hdx hdxx heq
    refine ⟨hhas.differentiableAt, hdx, hdxx, ?_⟩
    rw [hhas.deriv, heq, cevTerminalOp_zero_rate]
    ring

/-! ### 3. Heat Equation Predicates -/

/-- Classical solution of the whole-line heat equation $w_t = \kappa w_{yy}$ on
$I \times \mathbb{R}$. -/
def SolvesHeatPDEOn (κ : ℝ) (I : Set ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ y : ℝ,
    DifferentiableAt ℝ (fun s ↦ w s y) t ∧
      DifferentiableAt ℝ (w t) y ∧
      DifferentiableAt ℝ (deriv (w t)) y ∧
      deriv (fun s ↦ w s y) t = κ * deriv (deriv (w t)) y

/-- Unfolding formula for `SolvesHeatPDEOn`. -/
theorem solvesHeatPDEOn_def (κ : ℝ) (I : Set ℝ) (w : ℝ → ℝ → ℝ) :
    SolvesHeatPDEOn κ I w =
      (∀ t ∈ I, ∀ y : ℝ,
        DifferentiableAt ℝ (fun s ↦ w s y) t ∧
          DifferentiableAt ℝ (w t) y ∧
          DifferentiableAt ℝ (deriv (w t)) y ∧
          deriv (fun s ↦ w s y) t = κ * deriv (deriv (w t)) y) := by rfl

@[simp, grind =]
theorem solvesHeatPDEOn_iff {κ : ℝ} {I : Set ℝ} {w : ℝ → ℝ → ℝ} :
    SolvesHeatPDEOn κ I w ↔
      ∀ t ∈ I, ∀ y : ℝ,
        DifferentiableAt ℝ (fun s ↦ w s y) t ∧
          DifferentiableAt ℝ (w t) y ∧
          DifferentiableAt ℝ (deriv (w t)) y ∧
          deriv (fun s ↦ w s y) t = κ * deriv (deriv (w t)) y := Iff.rfl

/-- Closure of `SolvesHeatPDEOn` under pointwise addition. -/
theorem SolvesHeatPDEOn.add {κ : ℝ} {I : Set ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (h₁ : SolvesHeatPDEOn κ I w₁) (h₂ : SolvesHeatPDEOn κ I w₂) :
    SolvesHeatPDEOn κ I (fun t y ↦ w₁ t y + w₂ t y) := by
  intro t ht y
  have ht₁ := h₁ t ht y
  have ht₂ := h₂ t ht y
  have hd : deriv (fun z ↦ w₁ t z + w₂ t z) = fun z ↦ deriv (w₁ t) z + deriv (w₂ t) z :=
    funext fun z ↦ deriv_fun_add (h₁ t ht z).2.1 (h₂ t ht z).2.1
  refine ⟨ht₁.1.add ht₂.1, ht₁.2.1.add ht₂.2.1, ?_, ?_⟩
  · dsimp only; rw [hd]; exact ht₁.2.2.1.add ht₂.2.2.1
  · dsimp only
    rw [deriv_fun_add ht₁.1 ht₂.1, ht₁.2.2.2, ht₂.2.2.2, hd, deriv_fun_add ht₁.2.2.1 ht₂.2.2.1]
    ring

/-- Closure of `SolvesHeatPDEOn` under scalar multiplication. -/
theorem SolvesHeatPDEOn.const_mul {κ : ℝ} {I : Set ℝ} {w : ℝ → ℝ → ℝ}
    (h : SolvesHeatPDEOn κ I w) (c : ℝ) :
    SolvesHeatPDEOn κ I (fun t y ↦ c * w t y) := by
  intro t ht y
  have htw := h t ht y
  have hd : deriv (fun z ↦ c * w t z) = fun z ↦ c * deriv (w t) z :=
    funext fun _ ↦ deriv_const_mul_field c
  refine ⟨htw.1.const_mul c, htw.2.1.const_mul c, ?_, ?_⟩
  · dsimp only; rw [hd]; exact htw.2.2.1.const_mul c
  · dsimp only; rw [deriv_const_mul_field c, htw.2.2.2, hd, deriv_const_mul_field c]; ring

/-- Closure of `SolvesHeatPDEOn` under pointwise subtraction. -/
theorem SolvesHeatPDEOn.sub {κ : ℝ} {I : Set ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (h₁ : SolvesHeatPDEOn κ I w₁) (h₂ : SolvesHeatPDEOn κ I w₂) :
    SolvesHeatPDEOn κ I (fun t y ↦ w₁ t y - w₂ t y) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using h₁.add (h₂.const_mul (-1))

/-- Classical solution of the Cauchy problem for the whole-line heat equation $w_t = \kappa w_{yy}$
on $[0, T] \times \mathbb{R}$ with initial data $w(0, y) = \psi(y)$. -/
def IsHeatCauchySol (κ T : ℝ) (ψ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ) ∧
    SolvesHeatPDEOn κ (Set.Ioo 0 T) w ∧ (∀ y : ℝ, w 0 y = ψ y)

/-- Unfolding formula for `IsHeatCauchySol`. -/
theorem isHeatCauchySol_def (κ T : ℝ) (ψ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) :
    IsHeatCauchySol κ T ψ w = (ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ) ∧
      SolvesHeatPDEOn κ (Set.Ioo 0 T) w ∧ (∀ y : ℝ, w 0 y = ψ y)) := by rfl

@[simp, grind =]
theorem isHeatCauchySol_iff {κ T : ℝ} {ψ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} :
    IsHeatCauchySol κ T ψ w ↔ ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ) ∧
      SolvesHeatPDEOn κ (Set.Ioo 0 T) w ∧ (∀ y : ℝ, w 0 y = ψ y) := Iff.rfl

/-- Closure of `IsHeatCauchySol` under addition of solutions and initial data. -/
theorem IsHeatCauchySol.add {κ T : ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (h₁ : IsHeatCauchySol κ T ψ₁ w₁) (h₂ : IsHeatCauchySol κ T ψ₂ w₂) :
    IsHeatCauchySol κ T (fun y ↦ ψ₁ y + ψ₂ y) (fun t y ↦ w₁ t y + w₂ t y) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun y ↦ by dsimp only; rw [h₁.2.2 y, h₂.2.2 y]⟩

/-- Closure of `IsHeatCauchySol` under subtraction of solutions and initial data. -/
theorem IsHeatCauchySol.sub {κ T : ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (h₁ : IsHeatCauchySol κ T ψ₁ w₁) (h₂ : IsHeatCauchySol κ T ψ₂ w₂) :
    IsHeatCauchySol κ T (fun y ↦ ψ₁ y - ψ₂ y) (fun t y ↦ w₁ t y - w₂ t y) :=
  ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, fun y ↦ by dsimp only; rw [h₁.2.2 y, h₂.2.2 y]⟩

/-- Closure of `IsHeatCauchySol` under scalar multiplication. -/
theorem IsHeatCauchySol.const_mul {κ T : ℝ} {ψ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (h : IsHeatCauchySol κ T ψ w) (c : ℝ) :
    IsHeatCauchySol κ T (fun y ↦ c * ψ y) (fun t y ↦ c * w t y) :=
  ⟨continuousOn_const.mul h.1, h.2.1.const_mul c, fun y ↦ by dsimp only; rw [h.2.2 y]⟩

end Papers.arxiv_2501_18721
