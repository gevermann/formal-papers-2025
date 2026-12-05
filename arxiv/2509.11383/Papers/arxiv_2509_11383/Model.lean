module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin (Franklin) Feng, Yue Hu, and Xu Kuang,
   "Prioritizing Recurrent Services", arXiv:2509.11383 (2025-09-14),
   https://arxiv.org/abs/2509.11383v1.
   Original paper copyright (c) 2025 Lin (Franklin) Feng, Yue Hu, and Xu Kuang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Two-Class Reentrant Fluid Queueing Model and Kernel Representation

Formalization of Section 3, the integral and Fubini kernel reformulation of
Appendix A.1, and Lemma `\ref{lem:K_i_props}` (proved in
Appendix A.3) of Lin (Franklin) Feng, Yue Hu, and Xu Kuang, *Prioritizing Recurrent Services*
(`arXiv:2509.11383`, 2025-09-14).

## Main declarations

- `Papers.arxiv_2509_11383.effectiveReturnRate`: effective return rate $\kappa_i = r_i \gamma_i$.
- `Papers.arxiv_2509_11383.IsFeasibleAllocation`, `Papers.arxiv_2509_11383.IsNonnegQueueState`,
  `Papers.arxiv_2509_11383.admissibleControlSet`: control simplex, nonnegative state cone, and
  state-dependent admissible allocation set `\eqref{eq:CU_q}`.
- `Papers.arxiv_2509_11383.reentrantDrift`, `Papers.arxiv_2509_11383.holdingCost`: controlled
  ODE drift `\eqref{eq:dynamics}` and cumulative holding cost $\int_0^T (q_1^p(t) + q_2^p(t))\,dt$.
- `Papers.arxiv_2509_11383.IsReentrantTrajOn`, `Papers.arxiv_2509_11383.IsPolicyTrajOn`,
  `Papers.arxiv_2509_11383.IsAdmissiblePolicy`, `Papers.arxiv_2509_11383.PrioritizesClassAt`,
  `Papers.arxiv_2509_11383.IsFixedPriorityPolicy`,
  `Papers.arxiv_2509_11383.IsStateDependentPolicy`,
  `Papers.arxiv_2509_11383.IsOptimalTrajectory`, `Papers.arxiv_2509_11383.IsOptimalPolicy`:
  admissible trajectories, priority policies, and optimality.
- `Papers.arxiv_2509_11383.reentrantToEuclidean`,
  `Papers.arxiv_2509_11383.isPiecewiseAdmissibleProcess_of_hasDerivAt`: bridge from
  `(Fin 2 → ℝ) × (Fin 2 → ℝ)` trajectories to `EuclideanSpace ℝ (Fin 4)` and
  `Dynamics.IsPiecewiseAdmissibleProcess`.
- `Papers.arxiv_2509_11383.reentrantKernel`, `Papers.arxiv_2509_11383.reentrantCumKernel`,
  `Papers.arxiv_2509_11383.IsReentrantTrajOn.reentrantReturn_eq_integral`,
  `Papers.arxiv_2509_11383.IsReentrantTrajOn.reentrantPrimary_eq_integral`,
  `Papers.arxiv_2509_11383.IsReentrantTrajOn.holdingCost_eq`,
  `Papers.arxiv_2509_11383.IsReentrantTrajOn.primary_sub_eq_integral`: integral trajectory
  and Fubini kernel representation.
- `Papers.arxiv_2509_11383.reentrantCumKernel_nonpos`,
  `Papers.arxiv_2509_11383.reentrantCumKernel_zero_le_one`,
  `Papers.arxiv_2509_11383.reentrantCumKernel_sub_monoOn`: Lemma `\ref{lem:K_i_props}` and
  monotonicity of $K_2 - K_1$.

## Source correspondence

- Section 1 & Section 3 (`\label{sec:model}`, `\eqref{eq:dynamics}`):
  `effectiveReturnRate`, `IsFeasibleAllocation`, `IsNonnegQueueState`, `reentrantDrift`,
  `holdingCost`, `IsReentrantTrajOn`, `IsPolicyTrajOn`, `IsAdmissiblePolicy`,
  `PrioritizesClassAt`, `IsFixedPriorityPolicy`, `IsStateDependentPolicy`,
  `IsOptimalTrajectory`, `IsOptimalPolicy`.
- Appendix A.1 (`\label{subsec:proof_opt_policy_FP}`, `\eqref{eq:CU_q}`) & Appendix A.3:
  `admissibleControlSet`, `reentrantKernel`, `reentrantCumKernel`,
  `IsReentrantTrajOn.reentrantReturn_eq_integral`,
  `IsReentrantTrajOn.reentrantPrimary_eq_integral`, `IsReentrantTrajOn.holdingCost_eq`,
  `IsReentrantTrajOn.primary_sub_eq_integral`, `reentrantCumKernel_nonpos`,
  `reentrantCumKernel_sub_monoOn`, `reentrantCumKernel_zero_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2509_11383

/-! ### 1. Parameters, states, controls, dynamics, and policies -/

/-- Effective return rate $\kappa_i = r_i \gamma_i$ of job class `i : Fin 2`. -/
def effectiveReturnRate (r γ : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  r i * γ i

lemma effectiveReturnRate_def (r γ : Fin 2 → ℝ) :
    effectiveReturnRate r γ = fun i ↦ r i * γ i :=
  rfl

@[simp, grind =]
lemma effectiveReturnRate_apply (r γ : Fin 2 → ℝ) (i : Fin 2) :
    effectiveReturnRate r γ i = r i * γ i :=
  rfl

/-- Control simplex feasibility: $u_i \ge 0$ for each class and $u_1 + u_2 \le 1$. -/
def IsFeasibleAllocation (u : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ 1

lemma isFeasibleAllocation_def (u : Fin 2 → ℝ) :
    IsFeasibleAllocation u = ((∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ 1) :=
  rfl

@[simp, grind =]
lemma isFeasibleAllocation_iff (u : Fin 2 → ℝ) :
    IsFeasibleAllocation u ↔ (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ 1 :=
  Iff.rfl

lemma IsFeasibleAllocation.nonneg {u : Fin 2 → ℝ} (hu : IsFeasibleAllocation u) (i : Fin 2) :
    0 ≤ u i :=
  hu.1 i

lemma IsFeasibleAllocation.le_one {u : Fin 2 → ℝ} (hu : IsFeasibleAllocation u) (i : Fin 2) :
    u i ≤ 1 := by
  have h0 : 0 ≤ u 0 := hu.1 0
  have h1 : 0 ≤ u 1 := hu.1 1
  fin_cases i
  · dsimp; linarith [hu.2]
  · dsimp; linarith [hu.2]

/-- Queue nonnegativity predicate: $q_i^p \ge 0$ and $q_i^r \ge 0$ for $i \in \{0, 1\}$. -/
def IsNonnegQueueState (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Prop :=
  ∀ i, 0 ≤ q.1 i ∧ 0 ≤ q.2 i

lemma isNonnegQueueState_def (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    IsNonnegQueueState q = (∀ i, 0 ≤ q.1 i ∧ 0 ≤ q.2 i) :=
  rfl

@[simp, grind =]
lemma isNonnegQueueState_iff (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    IsNonnegQueueState q ↔ ∀ i, 0 ≤ q.1 i ∧ 0 ≤ q.2 i :=
  Iff.rfl

/-- State-dependent admissible allocation set `\eqref{eq:CU_q}` at state `q`:
feasible allocations satisfying $\mu u_i \le \gamma_i q_i^r$ whenever $q_i^p = 0$. -/
def admissibleControlSet (γ : Fin 2 → ℝ) (μ : ℝ)
    (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  {u | IsFeasibleAllocation u ∧ ∀ i, q.1 i = 0 → μ * u i ≤ γ i * q.2 i}

@[simp, grind =]
lemma mem_admissibleControlSet_iff {γ : Fin 2 → ℝ} {μ : ℝ}
    {q : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : Fin 2 → ℝ} :
    u ∈ admissibleControlSet γ μ q ↔
      IsFeasibleAllocation u ∧ ∀ i, q.1 i = 0 → μ * u i ≤ γ i * q.2 i :=
  Iff.rfl

/-- Drift vector field of `\eqref{eq:dynamics}`:
$\dot q_i^p = -\mu u_i + \gamma_i q_i^r$ and $\dot q_i^r = r_i \mu u_i - \gamma_i q_i^r$. -/
def reentrantDrift (r γ : Fin 2 → ℝ) (μ : ℝ)
    (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (u : Fin 2 → ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun i ↦ -μ * u i + γ i * q.2 i, fun i ↦ r i * μ * u i - γ i * q.2 i)

lemma reentrantDrift_def (r γ : Fin 2 → ℝ) (μ : ℝ) :
    reentrantDrift r γ μ = fun q u ↦
      (fun i ↦ -μ * u i + γ i * q.2 i, fun i ↦ r i * μ * u i - γ i * q.2 i) :=
  rfl

@[simp, grind =]
lemma reentrantDrift_apply (r γ : Fin 2 → ℝ) (μ : ℝ)
    (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (u : Fin 2 → ℝ) :
    reentrantDrift r γ μ q u =
      (fun i ↦ -μ * u i + γ i * q.2 i, fun i ↦ r i * μ * u i - γ i * q.2 i) :=
  rfl

/-- Cumulative primary-queue holding cost $\int_0^T (q_1^p(t) + q_2^p(t))\,dt$ on $[0, T]$. -/
def holdingCost (T : ℝ) (q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..T, (q t).1 0 + (q t).1 1

lemma holdingCost_def (T : ℝ) (q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    holdingCost T q = ∫ t in (0 : ℝ)..T, (q t).1 0 + (q t).1 1 :=
  rfl

@[simp, grind =]
lemma holdingCost_apply (T : ℝ) (q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    holdingCost T q = ∫ t in (0 : ℝ)..T, (q t).1 0 + (q t).1 1 :=
  rfl

/-- Admissible state-control trajectory `(q, u)` on `[0, T]` starting at `q₀`:
`q` is continuous, `u` is interval-integrable and feasible on `[0, T]`, `q` stays nonnegative,
and `q` solves the integral Carathéodory form of `\eqref{eq:dynamics}`. -/
def IsReentrantTrajOn (r γ : Fin 2 → ℝ) (μ : ℝ) (q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (T : ℝ) (q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (u : ℝ → Fin 2 → ℝ) : Prop :=
  ContinuousOn q (Icc 0 T) ∧
    IntervalIntegrable u volume 0 T ∧
    (∀ t ∈ Icc 0 T, IsFeasibleAllocation (u t)) ∧
    (∀ t ∈ Icc 0 T, IsNonnegQueueState (q t)) ∧
    ∀ t ∈ Icc 0 T, q t = q₀ + ∫ s in (0 : ℝ)..t, reentrantDrift r γ μ (q s) (u s)

lemma isReentrantTrajOn_def (r γ : Fin 2 → ℝ) (μ : ℝ) (q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (T : ℝ) (q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (u : ℝ → Fin 2 → ℝ) :
    IsReentrantTrajOn r γ μ q₀ T q u =
      (ContinuousOn q (Icc 0 T) ∧
        IntervalIntegrable u volume 0 T ∧
        (∀ t ∈ Icc 0 T, IsFeasibleAllocation (u t)) ∧
        (∀ t ∈ Icc 0 T, IsNonnegQueueState (q t)) ∧
        ∀ t ∈ Icc 0 T, q t = q₀ + ∫ s in (0 : ℝ)..t, reentrantDrift r γ μ (q s) (u s)) :=
  rfl

@[simp, grind =]
lemma isReentrantTrajOn_iff {r γ : Fin 2 → ℝ} {μ : ℝ} {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    {T : ℝ} {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ} :
    IsReentrantTrajOn r γ μ q₀ T q u ↔
      ContinuousOn q (Icc 0 T) ∧
        IntervalIntegrable u volume 0 T ∧
        (∀ t ∈ Icc 0 T, IsFeasibleAllocation (u t)) ∧
        (∀ t ∈ Icc 0 T, IsNonnegQueueState (q t)) ∧
        ∀ t ∈ Icc 0 T, q t = q₀ + ∫ s in (0 : ℝ)..t, reentrantDrift r γ μ (q s) (u s) :=
  Iff.rfl

/-- Trajectory `(q, u)` on `[0, T]` generated by a feedback policy `ψ` from `q₀`. -/
def IsPolicyTrajOn (r γ : Fin 2 → ℝ) (μ : ℝ)
    (ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ)
    (q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (T : ℝ)
    (q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (u : ℝ → Fin 2 → ℝ) : Prop :=
  IsReentrantTrajOn r γ μ q₀ T q u ∧ ∀ t ∈ Icc 0 T, u t = ψ (q t)

@[simp, grind =]
lemma isPolicyTrajOn_iff {r γ : Fin 2 → ℝ} {μ : ℝ}
    {ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ}
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ} :
    IsPolicyTrajOn r γ μ ψ q₀ T q u ↔
      IsReentrantTrajOn r γ μ q₀ T q u ∧ ∀ t ∈ Icc 0 T, u t = ψ (q t) :=
  Iff.rfl

/-- A feedback policy `ψ` is admissible if from every nonnegative initial state `q₀` it induces
an admissible trajectory `(q, u)` for all horizons `T ≥ 0`. -/
def IsAdmissiblePolicy (r γ : Fin 2 → ℝ) (μ : ℝ)
    (ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ) : Prop :=
  ∀ q₀, IsNonnegQueueState q₀ → ∃ q u, ∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ ψ q₀ T q u

@[simp, grind =]
lemma isAdmissiblePolicy_iff {r γ : Fin 2 → ℝ} {μ : ℝ}
    {ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ} :
    IsAdmissiblePolicy r γ μ ψ ↔
      ∀ q₀, IsNonnegQueueState q₀ → ∃ q u, ∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ ψ q₀ T q u :=
  Iff.rfl

/-- Policy `ψ` prioritizes class `i` at state `q` if it devotes full capacity `1` when
`q.1 i > 0` and allocates `min 1 (γ i * q.2 i / μ)` to hold `q.1 i = 0` when empty. -/
def PrioritizesClassAt (γ : Fin 2 → ℝ) (μ : ℝ)
    (ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ) (i : Fin 2)
    (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Prop :=
  (0 < q.1 i → ψ q i = 1) ∧ (q.1 i = 0 → ψ q i = min 1 (γ i * q.2 i / μ))

@[simp, grind =]
lemma prioritizesClassAt_iff {γ : Fin 2 → ℝ} {μ : ℝ}
    {ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ} {i : Fin 2}
    {q : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    PrioritizesClassAt γ μ ψ i q ↔
      (0 < q.1 i → ψ q i = 1) ∧ (q.1 i = 0 → ψ q i = min 1 (γ i * q.2 i / μ)) :=
  Iff.rfl

/-- Fixed priority policy: prioritizes one fixed class `i` at every nonnegative state `q`. -/
def IsFixedPriorityPolicy (γ : Fin 2 → ℝ) (μ : ℝ)
    (ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ) : Prop :=
  ∃ i : Fin 2, ∀ q, IsNonnegQueueState q → PrioritizesClassAt γ μ ψ i q

@[simp, grind =]
lemma isFixedPriorityPolicy_iff {γ : Fin 2 → ℝ} {μ : ℝ}
    {ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ} :
    IsFixedPriorityPolicy γ μ ψ ↔
      ∃ i : Fin 2, ∀ q, IsNonnegQueueState q → PrioritizesClassAt γ μ ψ i q :=
  Iff.rfl

/-- Strictly state-dependent policy: not a fixed priority policy. -/
def IsStateDependentPolicy (γ : Fin 2 → ℝ) (μ : ℝ)
    (ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ) : Prop :=
  ¬ IsFixedPriorityPolicy γ μ ψ

@[simp, grind =]
lemma isStateDependentPolicy_iff {γ : Fin 2 → ℝ} {μ : ℝ}
    {ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ} :
    IsStateDependentPolicy γ μ ψ ↔ ¬ IsFixedPriorityPolicy γ μ ψ :=
  Iff.rfl

/-- Trajectory `(q*, u*)` is optimal on `[0, T]` from `q₀` if it is admissible and minimizes
`holdingCost T` among all admissible trajectories from `q₀` on `[0, T]`. -/
def IsOptimalTrajectory (r γ : Fin 2 → ℝ) (μ : ℝ)
    (q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (T : ℝ)
    (qStar : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (uStar : ℝ → Fin 2 → ℝ) : Prop :=
  IsReentrantTrajOn r γ μ q₀ T qStar uStar ∧
    ∀ q u, IsReentrantTrajOn r γ μ q₀ T q u → holdingCost T qStar ≤ holdingCost T q

@[simp, grind =]
lemma isOptimalTrajectory_iff {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ}
    {qStar : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {uStar : ℝ → Fin 2 → ℝ} :
    IsOptimalTrajectory r γ μ q₀ T qStar uStar ↔
      IsReentrantTrajOn r γ μ q₀ T qStar uStar ∧
        ∀ q u, IsReentrantTrajOn r γ μ q₀ T q u → holdingCost T qStar ≤ holdingCost T q :=
  Iff.rfl

/-- Policy `ψ` is optimal if for every nonnegative initial state `q₀` it generates a trajectory
`(q*, u*)` that is optimal over every sufficiently long horizon `T`. -/
def IsOptimalPolicy (r γ : Fin 2 → ℝ) (μ : ℝ)
    (ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ) : Prop :=
  ∀ q₀, IsNonnegQueueState q₀ →
    ∃ qStar uStar, (∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ ψ q₀ T qStar uStar) ∧
      ∀ᶠ T in atTop, IsOptimalTrajectory r γ μ q₀ T qStar uStar

@[simp, grind =]
lemma isOptimalPolicy_iff {r γ : Fin 2 → ℝ} {μ : ℝ}
    {ψ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Fin 2 → ℝ} :
    IsOptimalPolicy r γ μ ψ ↔
      ∀ q₀, IsNonnegQueueState q₀ →
        ∃ qStar uStar, (∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ ψ q₀ T qStar uStar) ∧
          ∀ᶠ T in atTop, IsOptimalTrajectory r γ μ q₀ T qStar uStar :=
  Iff.rfl

/-! ### 2. Piecewise-`C¹` and Hilbert-space Pontryagin bridge -/

/-- Continuous linear equivalence between `(Fin 2 → ℝ) × (Fin 2 → ℝ)` and
`EuclideanSpace ℝ (Fin 4)` ordering coordinates as `(q₁ᵖ, q₁ʳ, q₂ᵖ, q₂ʳ)`. -/
def reentrantToEuclidean : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun q := !₂[q.1 0, q.2 0, q.1 1, q.2 1]
  invFun x := (![x 0, x 2], ![x 1, x 3])
  map_add' q q' := by
    ext k
    fin_cases k <;> simp
  map_smul' c q := by
    ext k
    fin_cases k <;> simp
  left_inv q := by
    ext i <;> fin_cases i <;> simp
  right_inv x := by
    ext k
    fin_cases k <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
lemma reentrantToEuclidean_apply (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    reentrantToEuclidean q = !₂[q.1 0, q.2 0, q.1 1, q.2 1] :=
  rfl

@[simp]
lemma reentrantToEuclidean_symm_apply (x : EuclideanSpace ℝ (Fin 4)) :
    reentrantToEuclidean.symm x = (![x 0, x 2], ![x 1, x 3]) :=
  rfl

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {f : ℝ → E}
    (L : E →L[ℝ] F) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_pi_fin2 {a b : ℝ} {f : ℝ → Fin 2 → ℝ}
    (h0 : IntervalIntegrable (fun s ↦ f s 0) volume a b)
    (h1 : IntervalIntegrable (fun s ↦ f s 1) volume a b) :
    IntervalIntegrable f volume a b := by
  have hcoord : ∀ i : Fin 2, IntervalIntegrable (fun s ↦ f s i) volume a b := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  exact ⟨integrable_pi_iff.2 fun i ↦ (hcoord i).1, integrable_pi_iff.2 fun i ↦ (hcoord i).2⟩

private lemma intervalIntegrable_prod_mk {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {a b : ℝ} {f : ℝ → E} {g : ℝ → F}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ (f s, g s)) volume a b :=
  ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩

/-- Helper: integrability of `reentrantDrift r γ μ (q s) (u s)` on `0..T` from continuity of
`q` and interval-integrability of `u`. -/
lemma intervalIntegrable_reentrantDrift (r γ : Fin 2 → ℝ) (μ : ℝ) {T : ℝ}
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ}
    (hT : 0 ≤ T) (hq : ContinuousOn q (Icc 0 T)) (hu : IntervalIntegrable u volume 0 T) :
    IntervalIntegrable (fun s ↦ reentrantDrift r γ μ (q s) (u s)) volume 0 T := by
  have hu0 : IntervalIntegrable (fun s ↦ u s 0) volume 0 T :=
    intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) 0) hu
  have hu1 : IntervalIntegrable (fun s ↦ u s 1) volume 0 T :=
    intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) 1) hu
  have hq2_cont : ContinuousOn (fun s ↦ (q s).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hq
  have hq20 : IntervalIntegrable (fun s ↦ (q s).2 0) volume 0 T :=
    (((continuous_apply 0).comp_continuousOn hq2_cont).mono (uIcc_of_le hT).le).intervalIntegrable
  have hq21 : IntervalIntegrable (fun s ↦ (q s).2 1) volume 0 T :=
    (((continuous_apply 1).comp_continuousOn hq2_cont).mono (uIcc_of_le hT).le).intervalIntegrable
  have hp : IntervalIntegrable (fun s i ↦ -μ * u s i + γ i * (q s).2 i) volume 0 T :=
    intervalIntegrable_pi_fin2 ((hu0.const_mul (-μ)).add (hq20.const_mul (γ 0)))
      ((hu1.const_mul (-μ)).add (hq21.const_mul (γ 1)))
  have hr : IntervalIntegrable (fun s i ↦ r i * μ * u s i - γ i * (q s).2 i) volume 0 T :=
    intervalIntegrable_pi_fin2 ((hu0.const_mul (r 0 * μ)).sub (hq20.const_mul (γ 0)))
      ((hu1.const_mul (r 1 * μ)).sub (hq21.const_mul (γ 1)))
  exact intervalIntegrable_prod_mk hp hr

/-- Any piecewise differentiable solution to `\eqref{eq:dynamics}` starting at `q₀` and staying
nonnegative is an admissible trajectory `IsReentrantTrajOn`. -/
theorem isReentrantTrajOn_of_hasDerivAt_off_finset {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ} (hT : 0 ≤ T)
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ} {F : Finset ℝ}
    (hq₀ : q 0 = q₀) (hcont : ContinuousOn q (Icc 0 T))
    (hu_int : IntervalIntegrable u volume 0 T)
    (hu_feas : ∀ t ∈ Icc 0 T, IsFeasibleAllocation (u t))
    (hq_nn : ∀ t ∈ Icc 0 T, IsNonnegQueueState (q t))
    (hderiv : ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt q (reentrantDrift r γ μ (q t) (u t)) t) :
    IsReentrantTrajOn r γ μ q₀ T q u := by
  refine ⟨hcont, hu_int, hu_feas, hq_nn, fun t ht ↦ ?_⟩
  have hsub_uIcc : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rwa [uIcc_of_le hT] at hsub_uIcc
  have hint := (intervalIntegrable_reentrantDrift r γ μ hT hcont hu_int).mono_set hsub_uIcc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    (hcont.mono hsub) (fun s hs ↦ by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact hderiv s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩) hint
  rw [hq₀] at hftc
  exact (eq_add_of_sub_eq' hftc.symm)

/-- Bridge from `IsReentrantTrajOn` with piecewise derivatives to
`Dynamics.IsPiecewiseAdmissibleProcess` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem isPiecewiseAdmissibleProcess_of_hasDerivAt (r γ : Fin 2 → ℝ) (μ : ℝ)
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ} (hT : 0 ≤ T)
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ} {F : Finset ℝ}
    (hq₀ : q 0 = q₀) (hcont : ContinuousOn q (Icc 0 T))
    (hu_int : IntervalIntegrable u volume 0 T)
    (hu_feas : ∀ t ∈ Icc 0 T, IsFeasibleAllocation (u t))
    (hderiv : ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt q (reentrantDrift r γ μ (q t) (u t)) t) :
    Dynamics.IsPiecewiseAdmissibleProcess
      (fun _ x v ↦ reentrantToEuclidean (reentrantDrift r γ μ (reentrantToEuclidean.symm x) v))
      (fun _ x _ ↦ x 0 + x 2)
      {v : Fin 2 → ℝ | IsFeasibleAllocation v}
      0 T (reentrantToEuclidean q₀) (fun t ↦ reentrantToEuclidean (q t)) u := by
  have hint_d : IntervalIntegrable (fun s ↦ reentrantDrift r γ μ (q s) (u s)) volume 0 T :=
    intervalIntegrable_reentrantDrift r γ μ hT hcont hu_int
  have hcont_x : ContinuousOn (fun t ↦ reentrantToEuclidean (q t)) (Icc 0 T) :=
    reentrantToEuclidean.continuous.comp_continuousOn hcont
  have hx0 : ContinuousOn (fun t ↦ reentrantToEuclidean (q t) 0) (Icc 0 T) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).comp_continuousOn hcont_x
  have hx2 : ContinuousOn (fun t ↦ reentrantToEuclidean (q t) 2) (Icc 0 T) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).comp_continuousOn hcont_x
  refine ⟨by simp [hq₀], hcont_x, hu_feas, ?_, ?_, F, fun t ht ↦ ?_⟩
  · simpa [Function.comp_def] using
      intervalIntegrable_clm_comp reentrantToEuclidean.toContinuousLinearMap hint_d
  · exact ((hx0.add hx2).mono (uIcc_of_le hT).le).intervalIntegrable
  · simpa [Function.comp_def] using
      reentrantToEuclidean.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)

/-! ### 3. Triangular Fubini swap, kernel representation, and Lemma `lem:K_i_props` -/

/-- General triangular Fubini swap on `[0, T]` (`0 ≤ T`):
for interval-integrable `w` and `g` and continuous `k`,
`∫ t in 0..T, w t * ∫ s in 0..t, k (t - s) * g s =
  ∫ s in 0..T, (∫ t in s..T, w t * k (t - s)) * g s`. -/
theorem intervalIntegral_mul_kernel_swap {T : ℝ} (hT : 0 ≤ T)
    {w k g : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 T)
    (hk : Continuous k) (hg : IntervalIntegrable g volume 0 T) :
    ∫ t in (0 : ℝ)..T, w t * ∫ s in (0 : ℝ)..t, k (t - s) * g s =
      ∫ s in (0 : ℝ)..T, (∫ t in s..T, w t * k (t - s)) * g s := by
  let G : ℝ → ℝ → ℝ := fun t s ↦ w t * ((Iio t).indicator (fun s ↦ k (t - s) * g s) s)
  have hk_bound : ∃ C, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ‖k (t - s)‖ ≤ C := by
    have hk_cont : ContinuousOn (fun p : ℝ × ℝ ↦ k (p.1 - p.2)) (Icc 0 T ×ˢ Icc 0 T) :=
      (hk.comp (continuous_fst.sub continuous_snd)).continuousOn
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hk_cont
    exact ⟨C, fun t ht s hs ↦ hC (t, s) ⟨ht, hs⟩⟩
  obtain ⟨C, hC⟩ := hk_bound
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩ 0 ⟨le_rfl, hT⟩)
  have hwi : Integrable w (volume.restrict (Ioc 0 T)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hw
  have hgi : Integrable g (volume.restrict (Ioc 0 T)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hg
  have hGi : IntegrableOn (Function.uncurry G) (Ι 0 T ×ˢ Ι 0 T) := by
    rw [uIoc_of_le hT, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.mono' ((hwi.norm.const_mul C).mul_prod hgi.norm) ?_ ?_
    · have heq : Function.uncurry G = fun p : ℝ × ℝ ↦
          w p.1 * ({p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ k (p.1 - p.2) * g p.2) p) := by
        ext ⟨t, s⟩
        simp [G, indicator]
      have hm_k : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ k (p.1 - p.2))
          ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) :=
        (hk.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      have hm_g : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2)
          ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) :=
        hgi.aestronglyMeasurable.comp_snd
      rw [heq]
      exact (hwi.aestronglyMeasurable.comp_fst).mul
        ((hm_k.mul hm_g).indicator (measurableSet_lt measurable_snd measurable_fst))
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      simp only [Function.uncurry, G, norm_mul]
      by_cases hlt : p.2 < p.1
      · simp only [indicator_of_mem (mem_Iio.2 hlt), norm_mul]
        have hCp := hC p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)
        calc ‖w p.1‖ * (‖k (p.1 - p.2)‖ * ‖g p.2‖)
            = (‖k (p.1 - p.2)‖ * ‖w p.1‖) * ‖g p.2‖ := by ring
          _ ≤ (C * ‖w p.1‖) * ‖g p.2‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp (norm_nonneg _))
                (norm_nonneg _)
      · simp only [indicator_of_notMem (mem_Iio.not.2 hlt), norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) (norm_nonneg _)
  have hleft : EqOn (fun t ↦ ∫ s in (0 : ℝ)..T, G t s)
      (fun t ↦ w t * ∫ s in (0 : ℝ)..t, k (t - s) * g s) (uIcc 0 T) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have hset : Ioc 0 T ∩ Iio t = Ioo 0 t := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans ht.2⟩, h.2⟩⟩
    simp only [G, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le ht.1,
      setIntegral_indicator measurableSet_Iio, hset, integral_Ioc_eq_integral_Ioo]
  have hright : EqOn (fun s ↦ ∫ t in (0 : ℝ)..T, G t s)
      (fun s ↦ (∫ t in s..T, w t * k (t - s)) * g s) (uIcc 0 T) := by
    intro s hs
    rw [uIcc_of_le hT] at hs
    have hGs : ∀ t, G t s = (Ioi s).indicator (fun t ↦ w t * k (t - s)) t * g s := by
      intro t
      by_cases hst : s < t
      · simp [G, indicator, hst, mul_assoc]
      · simp [G, indicator, hst]
    calc ∫ t in (0 : ℝ)..T, G t s
        = (∫ t in (0 : ℝ)..T, (Ioi s).indicator (fun t ↦ w t * k (t - s)) t) * g s := by
            simp_rw [hGs, intervalIntegral.integral_mul_const]
      _ = (∫ t in s..T, w t * k (t - s)) * g s := by
            rw [intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Ioi,
              Ioc_inter_Ioi, sup_eq_right.2 hs.1, ← intervalIntegral.integral_of_le hs.2]
  rw [← intervalIntegral.integral_congr hleft, intervalIntegral_intervalIntegral_swap hGi,
    intervalIntegral.integral_congr hright]

/-- Primary-queue impulse kernel $k_i(\tau) = \mu[(r_i - 1) - r_i e^{-\gamma_i \tau}]$. -/
def reentrantKernel (r γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) (τ : ℝ) : ℝ :=
  μ * ((r i - 1) - r i * Real.exp (-γ i * τ))

lemma reentrantKernel_def (r γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) :
    reentrantKernel r γ μ i = fun τ ↦ μ * ((r i - 1) - r i * Real.exp (-γ i * τ)) :=
  rfl

@[simp, grind =]
lemma reentrantKernel_apply (r γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) (τ : ℝ) :
    reentrantKernel r γ μ i τ = μ * ((r i - 1) - r i * Real.exp (-γ i * τ)) :=
  rfl

lemma continuous_reentrantKernel (r γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) :
    Continuous (reentrantKernel r γ μ i) := by
  rw [reentrantKernel_def]
  fun_prop

lemma reentrantKernel_zero (r γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) :
    reentrantKernel r γ μ i 0 = -μ := by
  simp [reentrantKernel]

lemma hasDerivAt_reentrantKernel (r γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) (τ : ℝ) :
    HasDerivAt (reentrantKernel r γ μ i) (μ * r i * γ i * Real.exp (-γ i * τ)) τ := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-γ i * x)) (-γ i * Real.exp (-γ i * τ)) τ := by
    simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (-γ i)).exp)
  have h := ((hexp.const_mul (r i)).const_sub (r i - 1)).const_mul μ
  rw [reentrantKernel_def]
  convert h using 1
  ring

/-- Cumulative kernel
$K_i(\tau) = \mu[(r_i - 1)\tau - \frac{r_i}{\gamma_i}(1 - e^{-\gamma_i \tau})]$. -/
def reentrantCumKernel (r γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) (τ : ℝ) : ℝ :=
  μ * ((r i - 1) * τ - (r i / γ i) * (1 - Real.exp (-γ i * τ)))

lemma reentrantCumKernel_def (r γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) :
    reentrantCumKernel r γ μ i =
      fun τ ↦ μ * ((r i - 1) * τ - (r i / γ i) * (1 - Real.exp (-γ i * τ))) :=
  rfl

@[simp, grind =]
lemma reentrantCumKernel_apply (r γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) (τ : ℝ) :
    reentrantCumKernel r γ μ i τ =
      μ * ((r i - 1) * τ - (r i / γ i) * (1 - Real.exp (-γ i * τ))) :=
  rfl

lemma reentrantCumKernel_zero (r γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) :
    reentrantCumKernel r γ μ i 0 = 0 := by
  simp [reentrantCumKernel]

lemma hasDerivAt_reentrantCumKernel {r γ : Fin 2 → ℝ} (μ : ℝ) {i : Fin 2} (hγ : γ i ≠ 0) (τ : ℝ) :
    HasDerivAt (reentrantCumKernel r γ μ i) (reentrantKernel r γ μ i τ) τ := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-γ i * x)) (-γ i * Real.exp (-γ i * τ)) τ := by
    simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (-γ i)).exp)
  have hlin : HasDerivAt (fun x : ℝ ↦ (r i - 1) * x) (r i - 1) τ := by
    simpa using (hasDerivAt_id τ).const_mul (r i - 1)
  have h := (hlin.sub ((hexp.const_sub 1).const_mul (r i / γ i))).const_mul μ
  rw [reentrantCumKernel_def]
  convert h using 1
  simp only [reentrantKernel_apply]
  field_simp

lemma integral_reentrantKernel {r γ : Fin 2 → ℝ} (μ : ℝ) {i : Fin 2} (hγ : γ i ≠ 0) (a b : ℝ) :
    ∫ x in a..b, reentrantKernel r γ μ i x =
      reentrantCumKernel r γ μ i b - reentrantCumKernel r γ μ i a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_reentrantCumKernel μ hγ x)
    ((continuous_reentrantKernel r γ μ i).intervalIntegrable a b)

lemma integral_reentrantKernel_zero {r γ : Fin 2 → ℝ} (μ : ℝ) {i : Fin 2} (hγ : γ i ≠ 0) (τ : ℝ) :
    ∫ x in (0 : ℝ)..τ, reentrantKernel r γ μ i x = reentrantCumKernel r γ μ i τ := by
  rw [integral_reentrantKernel μ hγ 0 τ, reentrantCumKernel_zero, sub_zero]

/-- Explicit integral solution for the return queue $q_i^r(t)$ along any `IsReentrantTrajOn`
trajectory (`\label{subsec:proof_opt_policy_FP}`, line 326). -/
theorem IsReentrantTrajOn.reentrantReturn_eq_integral {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ} {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    {u : ℝ → Fin 2 → ℝ} (hq : IsReentrantTrajOn r γ μ q₀ T q u)
    {i : Fin 2} {t : ℝ} (ht : t ∈ Icc 0 T) :
    (q t).2 i = Real.exp (-γ i * t) * q₀.2 i +
      r i * μ * ∫ s in (0 : ℝ)..t, Real.exp (-γ i * (t - s)) * u s i := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hcont_q : ContinuousOn q (Icc 0 T) := hq.1
  have hu_int : IntervalIntegrable u volume 0 T := hq.2.1
  have hu_i : IntervalIntegrable (fun s ↦ u s i) volume 0 T :=
    intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) i) hu_int
  have hmul_int : IntervalIntegrable (fun x ↦ Real.exp (γ i * x) * u x i) volume 0 T :=
    hu_i.continuousOn_mul (by fun_prop)
  have hI_cont : ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..s, Real.exp (γ i * x) * u x i)
      (Icc 0 T) := by
    simpa [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hmul_int (by simp [hT])
  have hw_eq_prod : ∀ s, ∫ x in (0 : ℝ)..s, Real.exp (-γ i * (s - x)) * u x i =
      Real.exp (-γ i * s) * ∫ x in (0 : ℝ)..s, Real.exp (γ i * x) * u x i := by
    intro s
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  let w : ℝ → ℝ := fun s ↦ Real.exp (-γ i * s) * q₀.2 i +
    r i * μ * ∫ x in (0 : ℝ)..s, Real.exp (-γ i * (s - x)) * u x i
  have hw_cont : ContinuousOn w (Icc 0 T) := by
    have hprod_cont : ContinuousOn (fun s ↦ Real.exp (-γ i * s) * q₀.2 i +
        r i * μ * (Real.exp (-γ i * s) * ∫ x in (0 : ℝ)..s, Real.exp (γ i * x) * u x i))
        (Icc 0 T) :=
      ((Continuous.continuousOn (by fun_prop)).mul continuousOn_const).add
        (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul hI_cont))
    exact hprod_cont.congr fun s _ ↦ by dsimp [w]; rw [hw_eq_prod]
  have hw_eq : ∀ s ∈ Icc 0 T, w s = q₀.2 i + ∫ x in (0 : ℝ)..s, (r i * μ * u x i - γ i * w x) := by
    intro s hs
    have hsub_u : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2
    have hswap := intervalIntegral_mul_kernel_swap hs.1 (w := fun _ ↦ γ i)
      (k := fun τ ↦ Real.exp (-γ i * τ)) (g := fun x ↦ u x i)
      intervalIntegrable_const (by fun_prop) (hu_i.mono_set hsub_u)
    have hker : ∀ x ∈ uIcc 0 s, (∫ y in x..s, γ i * Real.exp (-γ i * (y - x))) * u x i =
        (1 - Real.exp (-γ i * (s - x))) * u x i := by
      intro x _
      congr 1
      have hd : ∀ y, HasDerivAt (fun z ↦ -Real.exp (-γ i * (z - x)))
          (γ i * Real.exp (-γ i * (y - x))) y := by
        intro y
        have h1 : HasDerivAt (fun z ↦ -γ i * (z - x)) (-γ i) y := by
          simpa using ((hasDerivAt_id y).sub_const x).const_mul (-γ i)
        convert h1.exp.neg using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
        (Continuous.intervalIntegrable (by fun_prop) x s)]
      simp; ring
    have hinner : ∫ y in (0 : ℝ)..s, γ i * w y =
        (1 - Real.exp (-γ i * s)) * q₀.2 i +
          r i * μ * ∫ x in (0 : ℝ)..s, (1 - Real.exp (-γ i * (s - x))) * u x i := by
      have hw_i : IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..y, Real.exp (-γ i * (y - x)) * u x i)
          volume 0 s := by
        have hsub : uIcc 0 s ⊆ Icc 0 T := by
          rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
        have hprod_cont : ContinuousOn (fun y ↦ Real.exp (-γ i * y) *
            ∫ x in (0 : ℝ)..y, Real.exp (γ i * x) * u x i) (Icc 0 T) :=
          (Continuous.continuousOn (by fun_prop)).mul hI_cont
        exact (hprod_cont.mono hsub).intervalIntegrable.congr (fun y _ ↦ (hw_eq_prod y).symm)
      have h1 : ∫ y in (0 : ℝ)..s, γ i * (Real.exp (-γ i * y) * q₀.2 i) =
          (1 - Real.exp (-γ i * s)) * q₀.2 i := by
        have hd : ∀ y, HasDerivAt (fun z ↦ -Real.exp (-γ i * z) * q₀.2 i)
            (γ i * (Real.exp (-γ i * y) * q₀.2 i)) y := by
          intro y
          have h0 : HasDerivAt (fun z ↦ -γ i * z) (-γ i) y := by
            simpa using (hasDerivAt_id y).const_mul (-γ i)
          convert (h0.exp.neg).mul_const (q₀.2 i) using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
          (Continuous.intervalIntegrable (by fun_prop) 0 s)]
        simp; ring
      have h2 : ∫ y in (0 : ℝ)..s, γ i * (r i * μ *
            ∫ x in (0 : ℝ)..y, Real.exp (-γ i * (y - x)) * u x i) =
          r i * μ * ∫ x in (0 : ℝ)..s, (1 - Real.exp (-γ i * (s - x))) * u x i := by
        calc ∫ y in (0 : ℝ)..s, γ i * (r i * μ *
                ∫ x in (0 : ℝ)..y, Real.exp (-γ i * (y - x)) * u x i)
            = r i * μ * ∫ y in (0 : ℝ)..s, γ i *
                ∫ x in (0 : ℝ)..y, Real.exp (-γ i * (y - x)) * u x i := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun y _ ↦ by ring
          _ = r i * μ * ∫ x in (0 : ℝ)..s, (1 - Real.exp (-γ i * (s - x))) * u x i := by
              rw [hswap, intervalIntegral.integral_congr hker]
      have hw_split : (fun y ↦ γ i * w y) = (fun y ↦ γ i * (Real.exp (-γ i * y) * q₀.2 i) +
          γ i * (r i * μ * ∫ x in (0 : ℝ)..y, Real.exp (-γ i * (y - x)) * u x i)) := by
        ext y; simp only [w]; ring
      rw [hw_split, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 s) ((hw_i.const_mul (r i * μ)).const_mul _),
        h1, h2]
    have hsplit : ∫ x in (0 : ℝ)..s, (r i * μ * u x i - γ i * w x) =
        r i * μ * (∫ x in (0 : ℝ)..s, u x i) - ∫ x in (0 : ℝ)..s, γ i * w x := by
      have hu_s : IntervalIntegrable (fun x ↦ u x i) volume 0 s := hu_i.mono_set hsub_u
      have hw_s : IntervalIntegrable (fun x ↦ γ i * w x) volume 0 s := by
        have hsub : uIcc 0 s ⊆ Icc 0 T := by
          rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
        exact ((hw_cont.const_mul (γ i)).mono hsub).intervalIntegrable
      rw [intervalIntegral.integral_sub (hu_s.const_mul (r i * μ)) hw_s,
        intervalIntegral.integral_const_mul]
    rw [hsplit, hinner]
    have hu_s : IntervalIntegrable (fun x ↦ u x i) volume 0 s := hu_i.mono_set hsub_u
    have hexp_s : IntervalIntegrable (fun x ↦ (1 - Real.exp (-γ i * (s - x))) * u x i) volume 0 s :=
      hu_s.continuousOn_mul (by fun_prop)
    have hdiff := intervalIntegral.integral_sub hu_s hexp_s
    have heq_sub : (∫ x in (0 : ℝ)..s, u x i) -
        (∫ x in (0 : ℝ)..s, (1 - Real.exp (-γ i * (s - x))) * u x i) =
        ∫ x in (0 : ℝ)..s, Real.exp (-γ i * (s - x)) * u x i := by
      rw [← hdiff]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    dsimp only [w]
    rw [← heq_sub]
    ring
  have hq_eq : ∀ s ∈ Icc 0 T, (q s).2 i =
      q₀.2 i + ∫ x in (0 : ℝ)..s, (r i * μ * u x i - γ i * (q x).2 i) := by
    intro s hs
    have hdrift := hq.2.2.2.2 s hs
    have hproj := congrArg (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 i) hdrift
    have hsub_u : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2
    have hd_int := (intervalIntegrable_reentrantDrift r γ μ hT hcont_q hu_int).mono_set hsub_u
    let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
    have hcomm : L (∫ x in (0 : ℝ)..s, reentrantDrift r γ μ (q x) (u x)) =
        ∫ x in (0 : ℝ)..s, L (reentrantDrift r γ μ (q x) (u x)) :=
      (L.intervalIntegral_comp_comm hd_int).symm
    have hproj' : (q s).2 i = q₀.2 i + L (∫ x in (0 : ℝ)..s, reentrantDrift r γ μ (q x) (u x)) :=
      hproj
    rw [hcomm] at hproj'
    simpa [L, reentrantDrift_apply] using hproj'
  let Δ : ℝ → ℝ := fun s ↦ (q s).2 i - w s
  have hΔ_cont : ContinuousOn Δ (Icc 0 T) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).continuous.comp_continuousOn
      hcont_q |>.sub hw_cont
  have hΔ_int_eq : ∀ s ∈ Icc 0 T, Δ s = -γ i * ∫ x in (0 : ℝ)..s, Δ x := by
    intro s hs
    have hsub : uIcc 0 s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have hsub_u : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2
    have hq_i : IntervalIntegrable (fun x ↦ (q x).2 i) volume 0 s :=
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).continuous.comp_continuousOn
        hcont_q).mono hsub).intervalIntegrable
    have hw_i : IntervalIntegrable w volume 0 s := (hw_cont.mono hsub).intervalIntegrable
    have hu_s : IntervalIntegrable (fun x ↦ u x i) volume 0 s := hu_i.mono_set hsub_u
    dsimp only [Δ]
    rw [hq_eq s hs, hw_eq s hs]
    have h1 := intervalIntegral.integral_sub (hu_s.const_mul (r i * μ)) (hq_i.const_mul (γ i))
    have h2 := intervalIntegral.integral_sub (hu_s.const_mul (r i * μ)) (hw_i.const_mul (γ i))
    have hq_mul : ∫ x in (0 : ℝ)..s, γ i * (q x).2 i = γ i * ∫ x in (0 : ℝ)..s, (q x).2 i :=
      intervalIntegral.integral_const_mul (γ i) _
    have hw_mul : ∫ x in (0 : ℝ)..s, γ i * w x = γ i * ∫ x in (0 : ℝ)..s, w x :=
      intervalIntegral.integral_const_mul (γ i) _
    have hsub_q_w := intervalIntegral.integral_sub hq_i hw_i
    rw [h1, h2, hq_mul, hw_mul]
    linear_combination γ i * hsub_q_w
  let Δ' : ℝ → ℝ := fun s ↦ Δ (projIcc 0 T hT s)
  have hΔ'_cont : Continuous Δ' :=
    hΔ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦ Subtype.mem _
  have hΔ_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt Δ ((-γ i) • Δ s) (Icc 0 T) s := by
    intro s hs
    have hprim : HasDerivAt (fun v ↦ ∫ x in (0 : ℝ)..v, Δ' x) (Δ' s) s :=
      hΔ'_cont.integral_hasStrictDerivAt 0 s |>.hasDerivAt
    have hprim' : HasDerivAt (fun v ↦ -γ i * ∫ x in (0 : ℝ)..v, Δ' x) ((-γ i) * Δ' s) s :=
      hprim.const_mul (-γ i)
    have hcongr : EqOn (fun v ↦ -γ i * ∫ x in (0 : ℝ)..v, Δ' x) Δ (Icc 0 T) := by
      intro v hv
      have h_eq_int : ∫ x in (0 : ℝ)..v, Δ' x = ∫ x in (0 : ℝ)..v, Δ x := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        have hx' : x ∈ Icc 0 T := (uIcc_of_le hv.1 ▸ Icc_subset_Icc_right hv.2) hx
        simp [Δ', projIcc_of_mem hT hx']
      dsimp only
      rw [h_eq_int, ← hΔ_int_eq v hv]
    have hd := hprim'.hasDerivWithinAt (s := Icc 0 T) |>.congr hcongr.symm (hcongr hs).symm
    simpa [Δ', projIcc_of_mem hT hs, smul_eq_mul] using hd
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc
    (g := fun _ ↦ -γ i) continuousOn_const hΔ_deriv ⟨le_rfl, hT⟩ ht
  have hΔ0 : Δ 0 = 0 := by simp [Δ, hq_eq 0 ⟨le_rfl, hT⟩, w]
  rw [hΔ0, smul_zero] at hsol
  exact sub_eq_zero.1 hsol

/-- Integral representation for the primary queue $q_i^p(t)$ along any `IsReentrantTrajOn`
trajectory (`\label{subsec:proof_opt_policy_FP}`, line 334):
$q_i^p(t) = q_{i,0}^p + (1 - e^{-\gamma_i t}) q_{i,0}^r + \int_0^t k_i(t - s) u_i(s)\,ds$. -/
theorem IsReentrantTrajOn.reentrantPrimary_eq_integral {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ} {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    {u : ℝ → Fin 2 → ℝ} (hq : IsReentrantTrajOn r γ μ q₀ T q u)
    {i : Fin 2} {t : ℝ} (ht : t ∈ Icc 0 T) :
    (q t).1 i = q₀.1 i + (1 - Real.exp (-γ i * t)) * q₀.2 i +
      ∫ s in (0 : ℝ)..t, reentrantKernel r γ μ i (t - s) * u s i := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hu_int : IntervalIntegrable u volume 0 T := hq.2.1
  have hu_i : IntervalIntegrable (fun s ↦ u s i) volume 0 T :=
    intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) i) hu_int
  have hsub_u : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hu_t : IntervalIntegrable (fun s ↦ u s i) volume 0 t := hu_i.mono_set hsub_u
  have hdrift := hq.2.2.2.2 t ht
  have hproj := congrArg (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 i) hdrift
  have hd_int := (intervalIntegrable_reentrantDrift r γ μ hT hq.1 hu_int).mono_set hsub_u
  let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  have hcomm : L (∫ s in (0 : ℝ)..t, reentrantDrift r γ μ (q s) (u s)) =
      ∫ s in (0 : ℝ)..t, L (reentrantDrift r γ μ (q s) (u s)) :=
    (L.intervalIntegral_comp_comm hd_int).symm
  have hq_int : IntervalIntegrable (fun s ↦ (q s).2 i) volume 0 t := by
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).continuous.comp_continuousOn
      hq.1).mono hsub).intervalIntegrable
  have hp_eq : (q t).1 i = (q₀.1 i - μ * ∫ s in (0 : ℝ)..t, u s i) +
      ∫ s in (0 : ℝ)..t, γ i * (q s).2 i := by
    have hproj' : (q t).1 i = q₀.1 i + L (∫ s in (0 : ℝ)..t, reentrantDrift r γ μ (q s) (u s)) :=
      hproj
    rw [hcomm] at hproj'
    simp only [L, ContinuousLinearMap.coe_comp, ContinuousLinearMap.proj_apply,
      Function.comp_apply, reentrantDrift_apply] at hproj'
    change (q t).1 i = q₀.1 i + ∫ s in (0 : ℝ)..t, (-μ * u s i + γ i * (q s).2 i) at hproj'
    rw [hproj', intervalIntegral.integral_add (hu_t.const_mul (-μ)) (hq_int.const_mul (γ i)),
      intervalIntegral.integral_const_mul]
    ring
  have hqr_int : ∫ s in (0 : ℝ)..t, γ i * (q s).2 i =
      (1 - Real.exp (-γ i * t)) * q₀.2 i +
        r i * μ * ∫ s in (0 : ℝ)..t, (1 - Real.exp (-γ i * (t - s))) * u s i := by
    have heq : EqOn (fun s ↦ γ i * (q s).2 i) (fun s ↦ γ i * (Real.exp (-γ i * s) * q₀.2 i +
        r i * μ * ∫ x in (0 : ℝ)..s, Real.exp (-γ i * (s - x)) * u x i)) (uIcc 0 t) := by
      intro s hs
      have hs' : s ∈ Icc 0 T := (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2) hs
      dsimp only
      rw [hq.reentrantReturn_eq_integral hs']
    rw [intervalIntegral.integral_congr heq]
    have hswap := intervalIntegral_mul_kernel_swap ht.1 (w := fun _ ↦ γ i)
      (k := fun τ ↦ Real.exp (-γ i * τ)) (g := fun s ↦ u s i)
      intervalIntegrable_const (by fun_prop) hu_t
    have hker : ∀ s ∈ uIcc 0 t, (∫ x in s..t, γ i * Real.exp (-γ i * (x - s))) * u s i =
        (1 - Real.exp (-γ i * (t - s))) * u s i := by
      intro s _
      congr 1
      have hd : ∀ x, HasDerivAt (fun z ↦ -Real.exp (-γ i * (z - s)))
          (γ i * Real.exp (-γ i * (x - s))) x := by
        intro x
        have h1 : HasDerivAt (fun z ↦ -γ i * (z - s)) (-γ i) x := by
          simpa using ((hasDerivAt_id x).sub_const s).const_mul (-γ i)
        convert h1.exp.neg using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        (Continuous.intervalIntegrable (by fun_prop) s t)]
      simp; ring
    have h1 : ∫ s in (0 : ℝ)..t, γ i * (Real.exp (-γ i * s) * q₀.2 i) =
        (1 - Real.exp (-γ i * t)) * q₀.2 i := by
      have hd : ∀ s, HasDerivAt (fun z ↦ -Real.exp (-γ i * z) * q₀.2 i)
          (γ i * (Real.exp (-γ i * s) * q₀.2 i)) s := by
        intro s
        have h0 : HasDerivAt (fun z ↦ -γ i * z) (-γ i) s := by
          simpa using (hasDerivAt_id s).const_mul (-γ i)
        convert (h0.exp.neg).mul_const (q₀.2 i) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      simp; ring
    have h2 : ∫ s in (0 : ℝ)..t, γ i * (r i * μ *
          ∫ x in (0 : ℝ)..s, Real.exp (-γ i * (s - x)) * u x i) =
        r i * μ * ∫ s in (0 : ℝ)..t, (1 - Real.exp (-γ i * (t - s))) * u s i := by
      calc ∫ s in (0 : ℝ)..t, γ i * (r i * μ *
              ∫ x in (0 : ℝ)..s, Real.exp (-γ i * (s - x)) * u x i)
          = r i * μ * ∫ s in (0 : ℝ)..t, γ i *
              ∫ x in (0 : ℝ)..s, Real.exp (-γ i * (s - x)) * u x i := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ ↦ by ring
        _ = r i * μ * ∫ s in (0 : ℝ)..t, (1 - Real.exp (-γ i * (t - s))) * u s i := by
            rw [hswap, intervalIntegral.integral_congr hker]
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have h_int_w : IntervalIntegrable (fun s ↦ γ i * (r i * μ *
        ∫ x in (0 : ℝ)..s, Real.exp (-γ i * (s - x)) * u x i)) volume 0 t := by
      have hmul_int : IntervalIntegrable (fun x ↦ Real.exp (γ i * x) * u x i) volume 0 T :=
        hu_i.continuousOn_mul (by fun_prop)
      have hI_cont : ContinuousOn (fun s ↦ γ i * (r i * μ * (Real.exp (-γ i * s) *
          ∫ x in (0 : ℝ)..s, Real.exp (γ i * x) * u x i))) (Icc 0 T) :=
        continuousOn_const.mul (continuousOn_const.mul
          ((Continuous.continuousOn (by fun_prop)).mul (by
            simpa [uIcc_of_le hT] using
              intervalIntegral.continuousOn_primitive_interval' hmul_int (by simp [hT]))))
      refine (hI_cont.mono hsub).intervalIntegrable.congr fun s _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      congr 2
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hsplit_eq : (fun s ↦ γ i * (Real.exp (-γ i * s) * q₀.2 i +
        r i * μ * ∫ x in (0 : ℝ)..s, Real.exp (-γ i * (s - x)) * u x i)) =
        (fun s ↦ γ i * (Real.exp (-γ i * s) * q₀.2 i) +
          γ i * (r i * μ * ∫ x in (0 : ℝ)..s, Real.exp (-γ i * (s - x)) * u x i)) := by
      ext s; ring
    rw [hsplit_eq, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 t) h_int_w, h1, h2]
  rw [hp_eq, hqr_int]
  have hexp_t : IntervalIntegrable (fun s ↦ (1 - Real.exp (-γ i * (t - s))) * u s i) volume 0 t :=
    hu_t.continuousOn_mul (by fun_prop)
  have hcomb : -μ * (∫ s in (0 : ℝ)..t, u s i) +
      r i * μ * (∫ s in (0 : ℝ)..t, (1 - Real.exp (-γ i * (t - s))) * u s i) =
      ∫ s in (0 : ℝ)..t, reentrantKernel r γ μ i (t - s) * u s i := by
    rw [← intervalIntegral.integral_const_mul (-μ), ← intervalIntegral.integral_const_mul (r i * μ),
      ← intervalIntegral.integral_add (hu_t.const_mul (-μ)) (hexp_t.const_mul (r i * μ))]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [reentrantKernel_apply]
    ring
  rw [← hcomb]
  ring

/-- Baseline initial-state contribution $C_T(q_0)$ in the Fubini objective reformulation
(`\label{subsec:proof_opt_policy_FP}`, line 345). -/
def reentrantInitCost (γ : Fin 2 → ℝ) (q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (T : ℝ) : ℝ :=
  ∑ i : Fin 2, ∫ t in (0 : ℝ)..T, q₀.1 i + (1 - Real.exp (-γ i * t)) * q₀.2 i

@[simp, grind =]
lemma reentrantInitCost_apply (γ : Fin 2 → ℝ) (q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (T : ℝ) :
    reentrantInitCost γ q₀ T =
      ∑ i : Fin 2, ∫ t in (0 : ℝ)..T, q₀.1 i + (1 - Real.exp (-γ i * t)) * q₀.2 i :=
  rfl

/-- Fubini kernel reformulation of the cumulative holding cost
(`\label{subsec:proof_opt_policy_FP}`, line 345):
$\int_0^T (q_1^p(t) + q_2^p(t))\,dt = C_T(q_0) + \sum_{i=1}^2 \int_0^T u_i(s) K_i(T - s)\,ds$. -/
theorem IsReentrantTrajOn.holdingCost_eq {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ} (hT : 0 ≤ T)
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u : ℝ → Fin 2 → ℝ}
    (hq : IsReentrantTrajOn r γ μ q₀ T q u) (hγ : ∀ i, γ i ≠ 0) :
    holdingCost T q = reentrantInitCost γ q₀ T +
      ∑ i : Fin 2, ∫ s in (0 : ℝ)..T, u s i * reentrantCumKernel r γ μ i (T - s) := by
  have hpi : ∀ i, IntervalIntegrable (fun t ↦ (q t).1 i) volume 0 T := by
    intro i
    exact ((((continuous_apply i).comp continuous_fst).comp_continuousOn hq.1).mono
      (uIcc_of_le hT).le).intervalIntegrable
  have hker_int : ∀ i, IntervalIntegrable
      (fun t ↦ ∫ s in (0 : ℝ)..t, reentrantKernel r γ μ i (t - s) * u s i) volume 0 T := by
    intro i
    have heq : EqOn (fun t ↦ (q t).1 i - (q₀.1 i + (1 - Real.exp (-γ i * t)) * q₀.2 i))
        (fun t ↦ ∫ s in (0 : ℝ)..t, reentrantKernel r γ μ i (t - s) * u s i) (Ι 0 T) := by
      intro t ht
      have ht_icc : t ∈ Icc 0 T := (uIoc_of_le hT ▸ Ioc_subset_Icc_self) ht
      dsimp only
      rw [hq.reentrantPrimary_eq_integral ht_icc]; ring
    have hbase : IntervalIntegrable
        (fun t ↦ (q t).1 i - (q₀.1 i + (1 - Real.exp (-γ i * t)) * q₀.2 i)) volume 0 T :=
      (hpi i).sub (Continuous.intervalIntegrable (by fun_prop) 0 T)
    exact hbase.congr heq
  have hclass : ∀ i, ∫ t in (0 : ℝ)..T, (q t).1 i =
      (∫ t in (0 : ℝ)..T, q₀.1 i + (1 - Real.exp (-γ i * t)) * q₀.2 i) +
        ∫ s in (0 : ℝ)..T, u s i * reentrantCumKernel r γ μ i (T - s) := by
    intro i
    have heq : EqOn (fun t ↦ (q t).1 i) (fun t ↦ (q₀.1 i + (1 - Real.exp (-γ i * t)) * q₀.2 i) +
        ∫ s in (0 : ℝ)..t, reentrantKernel r γ μ i (t - s) * u s i) (uIcc 0 T) := by
      intro t ht
      rw [uIcc_of_le hT] at ht
      exact hq.reentrantPrimary_eq_integral ht
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 T) (hker_int i)]
    congr 1
    have hswap := intervalIntegral_mul_kernel_swap hT (w := fun _ ↦ (1 : ℝ))
      (k := reentrantKernel r γ μ i) (g := fun s ↦ u s i)
      intervalIntegrable_const (continuous_reentrantKernel r γ μ i)
      (intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) i) hq.2.1)
    simp only [one_mul] at hswap
    rw [hswap]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_comm (u s i)]
    congr 1
    have hchg := intervalIntegral.integral_comp_sub_right
      (fun τ ↦ reentrantKernel r γ μ i τ) s (a := s) (b := T)
    simp only [sub_self] at hchg
    rw [hchg, integral_reentrantKernel_zero μ (hγ i)]
  rw [holdingCost_apply, intervalIntegral.integral_add (hpi 0) (hpi 1), hclass 0, hclass 1]
  simp only [reentrantInitCost_apply, Fin.sum_univ_two]
  ring

/-- Difference of primary queue lengths between two admissible trajectories from the same `q₀`. -/
theorem IsReentrantTrajOn.primary_sub_eq_integral {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ}
    {q q' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u u' : ℝ → Fin 2 → ℝ}
    (hq : IsReentrantTrajOn r γ μ q₀ T q u) (hq' : IsReentrantTrajOn r γ μ q₀ T q' u')
    {i : Fin 2} {t : ℝ} (ht : t ∈ Icc 0 T) :
    (q t).1 i - (q' t).1 i =
      ∫ s in (0 : ℝ)..t, reentrantKernel r γ μ i (t - s) * (u s i - u' s i) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub_u : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hu_t : IntervalIntegrable (fun s ↦ u s i) volume 0 t :=
    (intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) i) hq.2.1).mono_set hsub_u
  have hu'_t : IntervalIntegrable (fun s ↦ u' s i) volume 0 t :=
    (intervalIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ) i) hq'.2.1).mono_set hsub_u
  have hk_cont : ContinuousOn (fun s ↦ reentrantKernel r γ μ i (t - s)) (uIcc 0 t) :=
    ((continuous_reentrantKernel r γ μ i).comp (continuous_const.sub continuous_id)).continuousOn
  rw [hq.reentrantPrimary_eq_integral ht, hq'.reentrantPrimary_eq_integral ht,
    add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (hu_t.continuousOn_mul hk_cont) (hu'_t.continuousOn_mul hk_cont)]
  refine intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Lemma `\ref{lem:K_i_props}` Part 1: $K_i(\tau) \le 0$ for all $\tau \ge 0$ when
$r_i \le 1$, $\gamma_i > 0$, $\mu > 0$. -/
theorem reentrantCumKernel_nonpos {r γ : Fin 2 → ℝ} {μ : ℝ} (hr : ∀ i, r i ≤ 1)
    (hr₀ : ∀ i, 0 ≤ r i) (hγ : ∀ i, 0 < γ i) (hμ : 0 < μ) (i : Fin 2) {τ : ℝ} (hτ : 0 ≤ τ) :
    reentrantCumKernel r γ μ i τ ≤ 0 := by
  rw [reentrantCumKernel_apply]
  have h1 : (r i - 1) * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hr i)) hτ
  have h2 : 0 ≤ (r i / γ i) * (1 - Real.exp (-γ i * τ)) := by
    refine mul_nonneg (div_nonneg (hr₀ i) (hγ i).le) ?_
    have hexp : Real.exp (-γ i * τ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hγ i])
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)

/-- Derivative of $(K_2 - K_1)/\mu$, i.e. $F'(\tau) = r_2(1 - e^{-\gamma_2 \tau}) -
r_1(1 - e^{-\gamma_1 \tau})$, is nonnegative for all $\tau \ge 0$ when $0 < r_1 < r_2 < 1$
and $\kappa_1 \le \kappa_2$ (`\label{subsec:proof_supp_lem}`, lines 557–563). -/
theorem reentrantCumKernel_sub_deriv_nonneg {r γ : Fin 2 → ℝ}
    (hr₀ : ∀ i, 0 < r i) (hr_lt : r 0 < r 1) (hγ : ∀ i, 0 < γ i)
    (hκ : effectiveReturnRate r γ 0 ≤ effectiveReturnRate r γ 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ r 1 * (1 - Real.exp (-γ 1 * τ)) - r 0 * (1 - Real.exp (-γ 0 * τ)) := by
  let F' : ℝ → ℝ := fun t ↦ r 1 * (1 - Real.exp (-γ 1 * t)) - r 0 * (1 - Real.exp (-γ 0 * t))
  let F'' : ℝ → ℝ := fun t ↦
    effectiveReturnRate r γ 1 * Real.exp (-γ 1 * t) -
      effectiveReturnRate r γ 0 * Real.exp (-γ 0 * t)
  have hF'_deriv : ∀ t : ℝ, HasDerivAt F' (F'' t) t := by
    intro t
    have h0 : HasDerivAt (fun x : ℝ ↦ Real.exp (-γ 0 * x)) (-γ 0 * Real.exp (-γ 0 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ 0)).exp
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-γ 1 * x)) (-γ 1 * Real.exp (-γ 1 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ 1)).exp
    have hd := ((h1.const_sub 1).const_mul (r 1)).sub ((h0.const_sub 1).const_mul (r 0))
    convert hd using 1
    simp only [F'', effectiveReturnRate_apply]
    ring
  have hF'_cont : Continuous F' :=
    continuous_iff_continuousAt.2 fun t ↦ (hF'_deriv t).continuousAt
  have hF'0 : F' 0 = 0 := by simp [F']
  by_cases hγ_le : γ 1 ≤ γ 0
  · have hmono : MonotoneOn F' (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hF'_cont.continuousOn
        (fun t _ ↦ (hF'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (by rw [interior_Ici] at ht; exact ht.le : (0 : ℝ) ≤ t)
      rw [(hF'_deriv t).deriv]
      dsimp only [F'']
      have hexp : Real.exp (-γ 0 * t) ≤ Real.exp (-γ 1 * t) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hκ₀_nn : 0 ≤ effectiveReturnRate r γ 0 :=
        mul_nonneg (hr₀ 0).le (hγ 0).le
      have h1 : effectiveReturnRate r γ 0 * Real.exp (-γ 0 * t) ≤
          effectiveReturnRate r γ 0 * Real.exp (-γ 1 * t) :=
        mul_le_mul_of_nonneg_left hexp hκ₀_nn
      have h2 : effectiveReturnRate r γ 0 * Real.exp (-γ 1 * t) ≤
          effectiveReturnRate r γ 1 * Real.exp (-γ 1 * t) :=
        mul_le_mul_of_nonneg_right hκ (Real.exp_nonneg _)
      linarith
    simpa [F', hF'0] using hmono self_mem_Ici hτ hτ
  · push Not at hγ_le
    have hκ_lt : effectiveReturnRate r γ 0 < effectiveReturnRate r γ 1 := by
      simp only [effectiveReturnRate_apply]
      nlinarith [hr₀ 0, hγ 0]
    let sStar : ℝ := Real.log (effectiveReturnRate r γ 1 / effectiveReturnRate r γ 0) /
      (γ 1 - γ 0)
    have hκ₀_pos : 0 < effectiveReturnRate r γ 0 := mul_pos (hr₀ 0) (hγ 0)
    have hκ_ratio : 1 < effectiveReturnRate r γ 1 / effectiveReturnRate r γ 0 :=
      (one_lt_div hκ₀_pos).2 hκ_lt
    have hsStar_pos : 0 < sStar :=
      div_pos (Real.log_pos hκ_ratio) (sub_pos.2 hγ_le)
    have hF''_sign : ∀ t : ℝ, F'' t = effectiveReturnRate r γ 0 * Real.exp (-γ 1 * t) *
        (effectiveReturnRate r γ 1 / effectiveReturnRate r γ 0 - Real.exp ((γ 1 - γ 0) * t)) := by
      intro t
      dsimp only [F'']
      have hexp_eq : Real.exp (-γ 0 * t) = Real.exp (-γ 1 * t) * Real.exp ((γ 1 - γ 0) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq]
      have hne : effectiveReturnRate r γ 0 ≠ 0 := hκ₀_pos.ne'
      field_simp
    have hexp_sStar : Real.exp ((γ 1 - γ 0) * sStar) =
        effectiveReturnRate r γ 1 / effectiveReturnRate r γ 0 := by
      have hne : γ 1 - γ 0 ≠ 0 := (sub_pos.2 hγ_le).ne'
      rw [show (γ 1 - γ 0) * sStar =
          Real.log (effectiveReturnRate r γ 1 / effectiveReturnRate r γ 0) by
        dsimp only [sStar]; field_simp]
      exact Real.exp_log (zero_lt_one.trans hκ_ratio)
    have hmono : MonotoneOn F' (Icc 0 sStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 sStar) hF'_cont.continuousOn
        (fun t _ ↦ (hF'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hF'_deriv t).deriv, hF''_sign t]
      have hmul : (γ 1 - γ 0) * t ≤ (γ 1 - γ 0) * sStar :=
        mul_le_mul_of_nonneg_left ht.2.le (sub_pos.2 hγ_le).le
      have hexp_le : Real.exp ((γ 1 - γ 0) * t) ≤
          effectiveReturnRate r γ 1 / effectiveReturnRate r γ 0 :=
        (Real.exp_le_exp.2 hmul).trans_eq hexp_sStar
      exact mul_nonneg (mul_nonneg hκ₀_pos.le (Real.exp_nonneg _)) (sub_nonneg.2 hexp_le)
    have hanti : AntitoneOn F' (Ici sStar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici sStar) hF'_cont.continuousOn
        (fun t _ ↦ (hF'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      rw [(hF'_deriv t).deriv, hF''_sign t]
      have hmul : (γ 1 - γ 0) * sStar ≤ (γ 1 - γ 0) * t :=
        mul_le_mul_of_nonneg_left ht.le (sub_pos.2 hγ_le).le
      have hexp_ge : effectiveReturnRate r γ 1 / effectiveReturnRate r γ 0 ≤
          Real.exp ((γ 1 - γ 0) * t) :=
        hexp_sStar.symm.trans_le (Real.exp_le_exp.2 hmul)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hκ₀_pos.le (Real.exp_nonneg _))
        (sub_nonpos.2 hexp_ge)
    have htend : Tendsto F' atTop (𝓝 (r 1 - r 0)) := by
      have h0 : Tendsto (fun t ↦ r 0 * (1 - Real.exp (-γ 0 * t))) atTop (𝓝 (r 0 * (1 - 0))) := by
        refine Tendsto.const_mul (r 0) (tendsto_const_nhds.sub ?_)
        exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 (hγ 0)))
      have h1 : Tendsto (fun t ↦ r 1 * (1 - Real.exp (-γ 1 * t))) atTop (𝓝 (r 1 * (1 - 0))) := by
        refine Tendsto.const_mul (r 1) (tendsto_const_nhds.sub ?_)
        exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 (hγ 1)))
      have hsub := h1.sub h0
      simpa only [F', sub_zero, mul_one] using hsub
    rcases le_total τ sStar with hτ_le | hτ_ge
    · simpa [F', hF'0] using hmono ⟨le_rfl, hsStar_pos.le⟩ ⟨hτ, hτ_le⟩ hτ
    · have hge_lim : r 1 - r 0 ≤ F' τ := by
        refine le_of_tendsto htend ?_
        filter_upwards [eventually_ge_atTop τ] with M hM
        exact hanti hτ_ge (hτ_ge.trans hM) hM
      exact (sub_pos.2 hr_lt).le.trans hge_lim

/-- Monotonicity of $K_2(\tau) - K_1(\tau)$ on $[0, \infty)$ when $0 < r_1 < r_2 < 1$ and
$\kappa_1 \le \kappa_2$. -/
theorem reentrantCumKernel_sub_monoOn {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ i, 0 < r i) (hr_lt : r 0 < r 1) (hγ : ∀ i, 0 < γ i) (hμ : 0 < μ)
    (hκ : effectiveReturnRate r γ 0 ≤ effectiveReturnRate r γ 1) :
    MonotoneOn (fun τ ↦ reentrantCumKernel r γ μ 1 τ - reentrantCumKernel r γ μ 0 τ) (Ici 0) := by
  have hderiv : ∀ τ : ℝ, HasDerivAt
      (fun x ↦ reentrantCumKernel r γ μ 1 x - reentrantCumKernel r γ μ 0 x)
      (μ * (r 1 * (1 - Real.exp (-γ 1 * τ)) - r 0 * (1 - Real.exp (-γ 0 * τ)))) τ := by
    intro τ
    have hd := (hasDerivAt_reentrantCumKernel (r := r) μ (hγ 1).ne' τ).sub
      (hasDerivAt_reentrantCumKernel (r := r) μ (hγ 0).ne' τ)
    convert hd using 1
    simp only [reentrantKernel_apply]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.2 fun τ ↦ (hderiv τ).continuousAt).continuousOn
    (fun τ _ ↦ (hderiv τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := by rw [interior_Ici] at hτ; exact hτ.le
  rw [(hderiv τ).deriv]
  exact mul_nonneg hμ.le (reentrantCumKernel_sub_deriv_nonneg hr₀ hr_lt hγ hκ hτ0)

/-- Lemma `\ref{lem:K_i_props}` Part 2: when $0 < r_1 < r_2 < 1$ and $\kappa_1 \le \kappa_2$,
$K_1(\tau) \le K_2(\tau)$ for all $\tau \ge 0$. -/
theorem reentrantCumKernel_zero_le_one {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ i, 0 < r i) (hr_lt : r 0 < r 1) (hγ : ∀ i, 0 < γ i) (hμ : 0 < μ)
    (hκ : effectiveReturnRate r γ 0 ≤ effectiveReturnRate r γ 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    reentrantCumKernel r γ μ 0 τ ≤ reentrantCumKernel r γ μ 1 τ := by
  have hmono := reentrantCumKernel_sub_monoOn hr₀ hr_lt hγ hμ hκ self_mem_Ici hτ hτ
  simp only [reentrantCumKernel_zero, sub_zero] at hmono
  linarith

end Papers.arxiv_2509_11383
