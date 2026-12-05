module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minghong Han, Bingsong Long, Hairong Yuan,
   "Uniqueness of transonic shock solutions in general approximate nozzles for steady potential
   flow", arXiv:2508.16904, https://arxiv.org/abs/2508.16904v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Steady Potential Flow Transonic Shocks in Axisymmetric Nozzles

Core definitions for steady irrotational isentropic perfect gas potential flow on a
two-dimensional axisymmetric Riemannian manifold `M = [a, b] × S¹` with metric
`G = (dx¹)² + n(x¹)² (dx²)²` (specializing to the unit 2-sphere `S²` when `n(θ) = sin θ`).

Coordinates are represented on the universal cover `E2 := EuclideanSpace ℝ (Fin 2)` with
`x 0` the longitudinal coordinate (`θ` on `S²`, `x¹` on `M`) and `x 1` the `2π`-periodic
angular coordinate (`φ` on `S²`, `x²` on `M`).
-/

public section

namespace Papers.arxiv_2508_16904

/-- Two-dimensional Euclidean coordinate space for the universal cover of `[a, b] × S¹`,
where coordinate `0` is the longitudinal variable (`θ` or `x¹`) and coordinate `1` is the
`2π`-periodic angular variable (`φ` or `x²`). -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `E2` from longitudinal coordinate `x₁` and angular coordinate `x₂`. -/
noncomputable def mkE2 (x₁ x₂ : ℝ) : E2 :=
  WithLp.toLp 2 ![x₁, x₂]

/-- Standard longitudinal basis vector `e₀ = (1, 0)` in `E2`. -/
noncomputable def e1 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Standard angular basis vector `e₁ = (0, 1)` in `E2`. -/
noncomputable def e2 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Shift a point in `E2` by `T` along the angular coordinate. -/
noncomputable def shift2 (x : E2) (T : ℝ) : E2 :=
  mkE2 (x 0) (x 1 + T)

/-- Periodicity of a function on `E2` with period `2π` in the angular coordinate. -/
def Periodic2 (f : E2 → ℝ) : Prop :=
  ∀ x : E2, f (shift2 x (2 * Real.pi)) = f x

lemma mkE2_def (x₁ x₂ : ℝ) : mkE2 x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := by rfl

lemma e1_def : e1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

lemma e2_def : e2 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

lemma shift2_def (x : E2) (T : ℝ) : shift2 x T = mkE2 (x 0) (x 1 + T) := by rfl

lemma periodic2_def (f : E2 → ℝ) :
    Periodic2 f ↔ ∀ x : E2, f (shift2 x (2 * Real.pi)) = f x := by rfl

@[simp]
lemma mkE2_zero (x₁ x₂ : ℝ) : mkE2 x₁ x₂ 0 = x₁ := by rfl

@[simp]
lemma mkE2_one (x₁ x₂ : ℝ) : mkE2 x₁ x₂ 1 = x₂ := by rfl

@[simp]
lemma mkE2_eta (x : E2) : mkE2 (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

@[simp]
lemma e1_zero : e1 0 = 1 := by
  simp [e1]

@[simp]
lemma e1_one : e1 1 = 0 := by
  simp [e1]

@[simp]
lemma e2_zero : e2 0 = 0 := by
  simp [e2]

@[simp]
lemma e2_one : e2 1 = 1 := by
  simp [e2]

@[simp]
lemma shift2_zero (x : E2) (T : ℝ) : shift2 x T 0 = x 0 := by rfl

@[simp]
lemma shift2_one (x : E2) (T : ℝ) : shift2 x T 1 = x 1 + T := by rfl

lemma shift2_eq_add (x : E2) (T : ℝ) : shift2 x T = x + T • e2 := by
  ext i
  fin_cases i <;> simp [shift2, e2]

lemma mkE2_eq_add (x₁ x₂ : ℝ) : mkE2 x₁ x₂ = x₁ • e1 + x₂ • e2 := by
  ext i
  fin_cases i <;> simp [mkE2, e1, e2]

/-! ### Gas dynamics state functions (Bernoulli's law) -/

/-- Critical sonic speed `c_* = √(2 c₀² / (γ + 1))` from Bernoulli's law (1.2). -/
noncomputable def critSonicSpeed (γ c₀ : ℝ) : ℝ :=
  Real.sqrt (2 * c₀ ^ 2 / (γ + 1))

/-- Maximum (vacuum) flow speed `u_max = √(2 c₀² / (γ - 1))` from Bernoulli's law (1.2). -/
noncomputable def maxSpeed (γ c₀ : ℝ) : ℝ :=
  Real.sqrt (2 * c₀ ^ 2 / (γ - 1))

/-- Squared local sonic speed `c²(q²) = c₀² - ((γ - 1) / 2) q²` from Bernoulli's law (1.2). -/
noncomputable def sonicSpeedSq (γ c₀ qSq : ℝ) : ℝ :=
  c₀ ^ 2 - (γ - 1) / 2 * qSq

/-- Local sonic speed `c(q²) = √(c²(q²))`. -/
noncomputable def sonicSpeed (γ c₀ qSq : ℝ) : ℝ :=
  Real.sqrt (sonicSpeedSq γ c₀ qSq)

/-- Mass density `ρ(q²) = ((c₀² - ((γ - 1)/2) q²) / γ)^(1 / (γ - 1))` from (1.4). -/
noncomputable def density (γ c₀ qSq : ℝ) : ℝ :=
  (sonicSpeedSq γ c₀ qSq / γ) ^ (1 / (γ - 1))

/-- Scalar pressure `p(q²) = ρ(q²)^γ` for an isentropic polytropic gas. -/
noncomputable def pressure (γ c₀ qSq : ℝ) : ℝ :=
  (density γ c₀ qSq) ^ γ

/-- One-dimensional mass flux `F(u) = ρ(u²) · u`. -/
noncomputable def massFlux (γ c₀ u : ℝ) : ℝ :=
  density γ c₀ (u ^ 2) * u

lemma critSonicSpeed_def (γ c₀ : ℝ) :
    critSonicSpeed γ c₀ = Real.sqrt (2 * c₀ ^ 2 / (γ + 1)) := by rfl

lemma maxSpeed_def (γ c₀ : ℝ) :
    maxSpeed γ c₀ = Real.sqrt (2 * c₀ ^ 2 / (γ - 1)) := by rfl

lemma sonicSpeedSq_def (γ c₀ qSq : ℝ) :
    sonicSpeedSq γ c₀ qSq = c₀ ^ 2 - (γ - 1) / 2 * qSq := by rfl

lemma sonicSpeed_def (γ c₀ qSq : ℝ) :
    sonicSpeed γ c₀ qSq = Real.sqrt (sonicSpeedSq γ c₀ qSq) := by rfl

lemma density_def (γ c₀ qSq : ℝ) :
    density γ c₀ qSq = (sonicSpeedSq γ c₀ qSq / γ) ^ (1 / (γ - 1)) := by rfl

lemma pressure_def (γ c₀ qSq : ℝ) :
    pressure γ c₀ qSq = (density γ c₀ qSq) ^ γ := by rfl

lemma massFlux_def (γ c₀ u : ℝ) :
    massFlux γ c₀ u = density γ c₀ (u ^ 2) * u := by rfl

/-! ### Partial derivatives and axisymmetric metric operators -/

/-- First partial derivative `∂₁φ` along the longitudinal coordinate. -/
noncomputable def partial1 (φ : E2 → ℝ) (x : E2) : ℝ :=
  fderiv ℝ φ x e1

/-- First partial derivative `∂₂φ` along the angular coordinate. -/
noncomputable def partial2 (φ : E2 → ℝ) (x : E2) : ℝ :=
  fderiv ℝ φ x e2

/-- Second partial derivative `∂₁₁φ`. -/
noncomputable def partial11 (φ : E2 → ℝ) (x : E2) : ℝ :=
  fderiv ℝ (partial1 φ) x e1

/-- Mixed second partial derivative `∂₁₂φ = ∂₂(∂₁φ)`. -/
noncomputable def partial12 (φ : E2 → ℝ) (x : E2) : ℝ :=
  fderiv ℝ (partial1 φ) x e2

/-- Second partial derivative `∂₂₂φ`. -/
noncomputable def partial22 (φ : E2 → ℝ) (x : E2) : ℝ :=
  fderiv ℝ (partial2 φ) x e2

/-- Squared Riemannian norm `|∇_G φ|² = (∂₁φ)² + (∂₂φ)² / n(x¹)²` of the gradient. -/
noncomputable def metricGradSq (n : ℝ → ℝ) (φ : E2 → ℝ) (x : E2) : ℝ :=
  (partial1 φ x) ^ 2 + (partial2 φ x) ^ 2 / (n (x 0)) ^ 2

/-- Left-hand side of the steady potential flow PDE (1.5) / (3.1) on the axisymmetric manifold
with metric `G = (dx¹)² + n(x¹)² (dx²)²`. -/
noncomputable def potentialFlowOp (γ c₀ : ℝ) (n : ℝ → ℝ) (φ : E2 → ℝ) (x : E2) : ℝ :=
  let c2 := sonicSpeedSq γ c₀ (metricGradSq n φ x)
  let p1 := partial1 φ x
  let p2 := partial2 φ x
  let p11 := partial11 φ x
  let p12 := partial12 φ x
  let p22 := partial22 φ x
  let nv := n (x 0)
  let nd := deriv n (x 0)
  (c2 - p1 ^ 2) * p11
    + (c2 - p2 ^ 2 / nv ^ 2) * (p22 / nv ^ 2)
    - 2 * (p1 * p2 * p12) / nv ^ 2
    + (nd / nv) * (c2 + p2 ^ 2 / nv ^ 2) * p1

lemma partial1_def (φ : E2 → ℝ) (x : E2) : partial1 φ x = fderiv ℝ φ x e1 := by rfl

lemma partial2_def (φ : E2 → ℝ) (x : E2) : partial2 φ x = fderiv ℝ φ x e2 := by rfl

lemma partial11_def (φ : E2 → ℝ) (x : E2) : partial11 φ x = fderiv ℝ (partial1 φ) x e1 := by rfl

lemma partial12_def (φ : E2 → ℝ) (x : E2) : partial12 φ x = fderiv ℝ (partial1 φ) x e2 := by rfl

lemma partial22_def (φ : E2 → ℝ) (x : E2) : partial22 φ x = fderiv ℝ (partial2 φ) x e2 := by rfl

lemma metricGradSq_def (n : ℝ → ℝ) (φ : E2 → ℝ) (x : E2) :
    metricGradSq n φ x = (partial1 φ x) ^ 2 + (partial2 φ x) ^ 2 / (n (x 0)) ^ 2 := by rfl

lemma potentialFlowOp_def (γ c₀ : ℝ) (n : ℝ → ℝ) (φ : E2 → ℝ) (x : E2) :
    potentialFlowOp γ c₀ n φ x =
      (sonicSpeedSq γ c₀ (metricGradSq n φ x) - (partial1 φ x) ^ 2) * partial11 φ x
        + (sonicSpeedSq γ c₀ (metricGradSq n φ x) - (partial2 φ x) ^ 2 / (n (x 0)) ^ 2)
            * (partial22 φ x / (n (x 0)) ^ 2)
        - 2 * (partial1 φ x * partial2 φ x * partial12 φ x) / (n (x 0)) ^ 2
        + (deriv n (x 0) / n (x 0))
            * (sonicSpeedSq γ c₀ (metricGradSq n φ x) + (partial2 φ x) ^ 2 / (n (x 0)) ^ 2)
            * partial1 φ x := by rfl

/-! ### Domains, shock surface, and boundary components -/

/-- Closed nozzle domain `[a, b] × ℝ` (universal cover of `[a, b] × S¹`). -/
def nozzleStrip (a b : ℝ) : Set E2 :=
  {x : E2 | a ≤ x 0 ∧ x 0 ≤ b}

/-- Open upstream (supersonic) region `Ω⁻ = {(x¹, x²) | a < x¹ < x_s(x²)}`. -/
def upstreamRegion (a : ℝ) (x_s : ℝ → ℝ) : Set E2 :=
  {x : E2 | a < x 0 ∧ x 0 < x_s (x 1)}

/-- Open downstream (subsonic) region `Ω⁺ = {(x¹, x²) | x_s(x²) < x¹ < b}`. -/
def downstreamRegion (b : ℝ) (x_s : ℝ → ℝ) : Set E2 :=
  {x : E2 | x_s (x 1) < x 0 ∧ x 0 < b}

/-- Shock curve `S = {(x_s(x²), x²) | x² ∈ ℝ}`. -/
def shockCurve (x_s : ℝ → ℝ) : Set E2 :=
  {x : E2 | x 0 = x_s (x 1)}

/-- Entry boundary `Σ₀ = {a} × ℝ`. -/
def entryBoundary (a : ℝ) : Set E2 :=
  {x : E2 | x 0 = a}

/-- Exit boundary `Σ₁ = {b} × ℝ`. -/
def exitBoundary (b : ℝ) : Set E2 :=
  {x : E2 | x 0 = b}

/-- Closed upstream region `{(x¹, x²) | a ≤ x¹ ≤ x_s(x²)}`. -/
def closedUpstream (a : ℝ) (x_s : ℝ → ℝ) : Set E2 :=
  {x : E2 | a ≤ x 0 ∧ x 0 ≤ x_s (x 1)}

/-- Closed downstream region `{(x¹, x²) | x_s(x²) ≤ x¹ ≤ b}`. -/
def closedDownstream (b : ℝ) (x_s : ℝ → ℝ) : Set E2 :=
  {x : E2 | x_s (x 1) ≤ x 0 ∧ x 0 ≤ b}

@[simp]
lemma mem_nozzleStrip {a b : ℝ} {x : E2} :
    x ∈ nozzleStrip a b ↔ a ≤ x 0 ∧ x 0 ≤ b := by rfl

@[simp]
lemma mem_upstreamRegion {a : ℝ} {x_s : ℝ → ℝ} {x : E2} :
    x ∈ upstreamRegion a x_s ↔ a < x 0 ∧ x 0 < x_s (x 1) := by rfl

@[simp]
lemma mem_downstreamRegion {b : ℝ} {x_s : ℝ → ℝ} {x : E2} :
    x ∈ downstreamRegion b x_s ↔ x_s (x 1) < x 0 ∧ x 0 < b := by rfl

@[simp]
lemma mem_shockCurve {x_s : ℝ → ℝ} {x : E2} :
    x ∈ shockCurve x_s ↔ x 0 = x_s (x 1) := by rfl

@[simp]
lemma mem_entryBoundary {a : ℝ} {x : E2} :
    x ∈ entryBoundary a ↔ x 0 = a := by rfl

@[simp]
lemma mem_exitBoundary {b : ℝ} {x : E2} :
    x ∈ exitBoundary b ↔ x 0 = b := by rfl

@[simp]
lemma mem_closedUpstream {a : ℝ} {x_s : ℝ → ℝ} {x : E2} :
    x ∈ closedUpstream a x_s ↔ a ≤ x 0 ∧ x 0 ≤ x_s (x 1) := by rfl

@[simp]
lemma mem_closedDownstream {b : ℝ} {x_s : ℝ → ℝ} {x : E2} :
    x ∈ closedDownstream b x_s ↔ x_s (x 1) ≤ x 0 ∧ x 0 ≤ b := by rfl

/-- Smoothness and positivity assumption on the metric warp factor `n` on `[a, b]`. -/
def IsValidNozzleMetric (a b : ℝ) (n : ℝ → ℝ) : Prop :=
  a < b ∧ (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 n t) ∧ ∀ t ∈ Set.Icc a b, 0 < n t

lemma isValidNozzleMetric_iff (a b : ℝ) (n : ℝ → ℝ) :
    IsValidNozzleMetric a b n ↔
      a < b ∧ (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 n t) ∧ ∀ t ∈ Set.Icc a b, 0 < n t := by
  rfl

/-- Sharp non-choking condition ensuring that the upstream mass flux `F(u₀) n(a)` remains
strictly below the critical sonic flux capacity `F(c_*) n(t)` throughout `[a, b]`. -/
def NonChokingCondition (γ c₀ a b : ℝ) (n : ℝ → ℝ) (u₀ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc a b, massFlux γ c₀ u₀ * n a < massFlux γ c₀ (critSonicSpeed γ c₀) * n t

lemma nonChokingCondition_iff (γ c₀ a b : ℝ) (n : ℝ → ℝ) (u₀ : ℝ) :
    NonChokingCondition γ c₀ a b n u₀ ↔
      ∀ t ∈ Set.Icc a b,
        massFlux γ c₀ u₀ * n a < massFlux γ c₀ (critSonicSpeed γ c₀) * n t := by
  rfl

/-- Normal component (unnormalized) of the gradient `∇_G φ` along the shock normal
`ν^# = (1, -x_s'(x²)/n(x_s(x²))²)`. -/
noncomputable def shockNormalDeriv (n x_s : ℝ → ℝ) (φ : E2 → ℝ) (y : ℝ) : ℝ :=
  let p := mkE2 (x_s y) y
  partial1 φ p - deriv x_s y / (n (x_s y)) ^ 2 * partial2 φ p

lemma shockNormalDeriv_def (n x_s : ℝ → ℝ) (φ : E2 → ℝ) (y : ℝ) :
    shockNormalDeriv n x_s φ y =
      partial1 φ (mkE2 (x_s y) y)
        - deriv x_s y / (n (x_s y)) ^ 2 * partial2 φ (mkE2 (x_s y) y) := by rfl

/-! ### Transonic shock solutions (Definitions 1.1 and 3.1) -/

/-- A piecewise smooth transonic shock solution `(x_s, φ)` of the steady potential flow
boundary value problem (3.1)–(3.7) on the axisymmetric manifold `[a, b] × S¹` with metric
`G = (dx¹)² + n(x¹)² (dx²)²`, under the standing inflow/outflow assumption `∂₁φ ≥ 0` on `∂Ω`.

Here `φ` is continuous across the `C¹` shock curve `S = {(x_s(x²), x²)}`, agrees on the closed
upstream/downstream domains with `2π`-periodic `C²` extensions `φm, φp`, is strictly supersonic
in `Ω⁻` and strictly subsonic in `Ω⁺`, solves the potential flow PDE in `Ω⁻ ∪ Ω⁺`, satisfies the
boundary conditions `∇_G φ = (u₀, 0)` on `Σ₀` and `|∇_G φ| = c₁` on `Σ₁`, and satisfies the
Rankine-Hugoniot mass-flux condition on `S` (Bernoulli's law (1.11)/(3.7) holds identically by
the definition of `c²`). -/
def IsTransonicShockSolution (γ c₀ a b : ℝ) (n : ℝ → ℝ) (u₀ c₁ : ℝ)
    (x_s : ℝ → ℝ) (φ : E2 → ℝ) : Prop :=
  Function.Periodic x_s (2 * Real.pi) ∧
  ContDiff ℝ 1 x_s ∧
  (∀ y : ℝ, a < x_s y ∧ x_s y < b) ∧
  Periodic2 φ ∧
  ContinuousOn φ (nozzleStrip a b) ∧
  ∃ φm φp : E2 → ℝ,
    Periodic2 φm ∧
    Periodic2 φp ∧
    (∀ x ∈ closedUpstream a x_s, ContDiffAt ℝ 2 φm x) ∧
    (∀ x ∈ closedDownstream b x_s, ContDiffAt ℝ 2 φp x) ∧
    Set.EqOn φ φm (closedUpstream a x_s) ∧
    Set.EqOn φ φp (closedDownstream b x_s) ∧
    (∀ x ∈ closedUpstream a x_s,
      critSonicSpeed γ c₀ ^ 2 < metricGradSq n φm x ∧
      metricGradSq n φm x < maxSpeed γ c₀ ^ 2) ∧
    (∀ x ∈ closedDownstream b x_s,
      metricGradSq n φp x < critSonicSpeed γ c₀ ^ 2) ∧
    (∀ x ∈ upstreamRegion a x_s, potentialFlowOp γ c₀ n φm x = 0) ∧
    (∀ x ∈ downstreamRegion b x_s, potentialFlowOp γ c₀ n φp x = 0) ∧
    (∀ y : ℝ, partial1 φm (mkE2 a y) = u₀ ∧ partial2 φm (mkE2 a y) = 0) ∧
    (∀ y : ℝ, metricGradSq n φp (mkE2 b y) = c₁ ^ 2) ∧
    (∀ y : ℝ, 0 ≤ partial1 φm (mkE2 a y)) ∧
    (∀ y : ℝ, 0 ≤ partial1 φp (mkE2 b y)) ∧
    (∀ y : ℝ,
      density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) * shockNormalDeriv n x_s φm y =
      density γ c₀ (metricGradSq n φp (mkE2 (x_s y) y)) * shockNormalDeriv n x_s φp y)

lemma isTransonicShockSolution_iff (γ c₀ a b : ℝ) (n : ℝ → ℝ) (u₀ c₁ : ℝ)
    (x_s : ℝ → ℝ) (φ : E2 → ℝ) :
    IsTransonicShockSolution γ c₀ a b n u₀ c₁ x_s φ ↔
      Function.Periodic x_s (2 * Real.pi) ∧
      ContDiff ℝ 1 x_s ∧
      (∀ y : ℝ, a < x_s y ∧ x_s y < b) ∧
      Periodic2 φ ∧
      ContinuousOn φ (nozzleStrip a b) ∧
      ∃ φm φp : E2 → ℝ,
        Periodic2 φm ∧
        Periodic2 φp ∧
        (∀ x ∈ closedUpstream a x_s, ContDiffAt ℝ 2 φm x) ∧
        (∀ x ∈ closedDownstream b x_s, ContDiffAt ℝ 2 φp x) ∧
        Set.EqOn φ φm (closedUpstream a x_s) ∧
        Set.EqOn φ φp (closedDownstream b x_s) ∧
        (∀ x ∈ closedUpstream a x_s,
          critSonicSpeed γ c₀ ^ 2 < metricGradSq n φm x ∧
          metricGradSq n φm x < maxSpeed γ c₀ ^ 2) ∧
        (∀ x ∈ closedDownstream b x_s,
          metricGradSq n φp x < critSonicSpeed γ c₀ ^ 2) ∧
        (∀ x ∈ upstreamRegion a x_s, potentialFlowOp γ c₀ n φm x = 0) ∧
        (∀ x ∈ downstreamRegion b x_s, potentialFlowOp γ c₀ n φp x = 0) ∧
        (∀ y : ℝ, partial1 φm (mkE2 a y) = u₀ ∧ partial2 φm (mkE2 a y) = 0) ∧
        (∀ y : ℝ, metricGradSq n φp (mkE2 b y) = c₁ ^ 2) ∧
        (∀ y : ℝ, 0 ≤ partial1 φm (mkE2 a y)) ∧
        (∀ y : ℝ, 0 ≤ partial1 φp (mkE2 b y)) ∧
        (∀ y : ℝ,
          density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) * shockNormalDeriv n x_s φm y =
          density γ c₀ (metricGradSq n φp (mkE2 (x_s y) y)) * shockNormalDeriv n x_s φp y) := by
  rfl

/-- Definition 1.1: Transonic shock solution of steady potential flow on the unit 2-sphere `S²`
in `Ω = [θ₀, θ₁] × S¹` with `0 < θ₀ < θ₁ < π` and metric `dθ² + sin²θ dφ²`. -/
def IsSphereTransonicShockSolution (γ c₀ θ₀ θ₁ u₀ cθ₁ : ℝ)
    (θ_s : ℝ → ℝ) (φ : E2 → ℝ) : Prop :=
  IsTransonicShockSolution γ c₀ θ₀ θ₁ Real.sin u₀ cθ₁ θ_s φ

lemma isSphereTransonicShockSolution_iff (γ c₀ θ₀ θ₁ u₀ cθ₁ : ℝ)
    (θ_s : ℝ → ℝ) (φ : E2 → ℝ) :
    IsSphereTransonicShockSolution γ c₀ θ₀ θ₁ u₀ cθ₁ θ_s φ ↔
      IsTransonicShockSolution γ c₀ θ₀ θ₁ Real.sin u₀ cθ₁ θ_s φ := by
  rfl

/-- A symmetric (1D) background transonic shock solution depending only on the longitudinal
coordinate `x¹`, with flat shock `x_s ≡ x_b ∈ (a, b)`. -/
def IsBackgroundTransonicShockSolution (γ c₀ a b : ℝ) (n : ℝ → ℝ) (u₀ u₁ x_b : ℝ)
    (φ_b : ℝ → ℝ) : Prop :=
  a < x_b ∧ x_b < b ∧
  IsTransonicShockSolution γ c₀ a b n u₀ u₁ (fun _ => x_b) (fun x => φ_b (x 0))

lemma isBackgroundTransonicShockSolution_iff (γ c₀ a b : ℝ) (n : ℝ → ℝ) (u₀ u₁ x_b : ℝ)
    (φ_b : ℝ → ℝ) :
    IsBackgroundTransonicShockSolution γ c₀ a b n u₀ u₁ x_b φ_b ↔
      a < x_b ∧ x_b < b ∧
      IsTransonicShockSolution γ c₀ a b n u₀ u₁ (fun _ => x_b) (fun x => φ_b (x 0)) := by
  rfl

/-- Non-choking condition on the unit 2-sphere `S²`. -/
def SphereNonChokingCondition (γ c₀ θ₀ θ₁ u₀ : ℝ) : Prop :=
  NonChokingCondition γ c₀ θ₀ θ₁ Real.sin u₀

lemma sphereNonChokingCondition_iff (γ c₀ θ₀ θ₁ u₀ : ℝ) :
    SphereNonChokingCondition γ c₀ θ₀ θ₁ u₀ ↔
      NonChokingCondition γ c₀ θ₀ θ₁ Real.sin u₀ := by
  rfl

end Papers.arxiv_2508_16904
