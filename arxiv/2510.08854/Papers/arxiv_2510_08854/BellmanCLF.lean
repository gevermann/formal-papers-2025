module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijeet, Mohamed Naveed Gul Mohamed,
   Aayushman Sharma, Suman Chakravorty, "Optimal Control with Lyapunov Stability Guarantees for
   Space Applications", arXiv:2510.08854 (v1), https://arxiv.org/abs/2510.08854v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08854/README.md.
-/

public import PaperLib.Optimization.Control.InfiniteHorizonBellman
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Infinite-Horizon Optimal Control, Bellman CLFs, and Local LQR Stabilization

Formalization of Section 2.1 (`\label{sec:background}`, Problem Formulation) of
Abhijeet, Mohamed Naveed Gul Mohamed, Aayushman Sharma, and Suman Chakravorty,
*Optimal Control with Lyapunov Stability Guarantees for Space Applications* (`arXiv:2510.08854`):

- **Infinite-horizon optimal control problem**: `ihocpExtendedValue` and
  `ihocpOptCost` specializing `Dynamics.infiniteHorizonValue` and `Dynamics.infiniteHorizonOptCost`
  to discrete-time nonlinear dynamics `f : (n → ℝ) → (m → ℝ) → (n → ℝ)`.
- **Standing assumptions**: `CostPositiveDefinite`, `CostRadiallySeparated`,
  `GlobalFiniteTimeControllable`, and `Matrix.IsControllable`.
- **Bellman optimality and CLF/GAS guarantees**: `ihocpOptCost_le_step`,
  `ihocpOptCost_satisfies_bellman`,
  `exists_bellmanPolicy_of_coercive`, `ihocpOptCost_isDiscreteCLF_and_gas`,
  `suboptimalBellman_isDiscreteCLF_and_gas`, and `suboptimalBellman_eq_ciInf_isDiscreteCLF_and_gas`.
- **Linear-quadratic regulator terminal cost and
  local ellipsoidal invariance**: `quadraticStageCost`, `linearTerminalCost`,
  `linearFeedbackPolicy`, `linearInfiniteHorizonOptCost_eq_quad`, and
  `local_nonlinear_lqr_ellipsoid_invariant`.
-/

public section

open Filter Matrix
open scoped Topology ENNReal NNReal Matrix

namespace Papers.arxiv_2510_08854

/-! ### 1. Infinite-horizon optimal control problem and standing assumptions -/

section ProblemFormulationDefs
variable {n m : Type*}

/-- Extended-real infinite-horizon cost-to-go in `ℝ≥0∞` for the discrete-time nonlinear control
system `x_{t+1} = f(x_t, u_t)`. -/
noncomputable def ihocpExtendedValue (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (x : n → ℝ) : ℝ≥0∞ :=
  Dynamics.infiniteHorizonValue f c x

/-- Definitional bridge from `ihocpExtendedValue` to `Dynamics.infiniteHorizonValue`. -/
theorem ihocpExtendedValue_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (x : n → ℝ) :
    ihocpExtendedValue f c x = Dynamics.infiniteHorizonValue f c x := by
  unfold ihocpExtendedValue; rfl

/-- Real-valued optimal infinite-horizon cost-to-go `J^*_∞(x)`. -/
noncomputable def ihocpOptCost (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (x : n → ℝ) : ℝ :=
  Dynamics.infiniteHorizonOptCost f c x

/-- Definitional bridge from `ihocpOptCost` to `Dynamics.infiniteHorizonOptCost`. -/
theorem ihocpOptCost_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (x : n → ℝ) :
    ihocpOptCost f c x = Dynamics.infiniteHorizonOptCost f c x := by
  unfold ihocpOptCost; rfl

/-- Assumption 1: positive definiteness of the incremental cost `c(x, u)`
around the origin `(0, 0)`. -/
def CostPositiveDefinite (c : (n → ℝ) → (m → ℝ) → ℝ) : Prop :=
  c 0 0 = 0 ∧ ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u

/-- Definitional unfolding of `CostPositiveDefinite`. -/
theorem costPositiveDefinite_def (c : (n → ℝ) → (m → ℝ) → ℝ) :
    CostPositiveDefinite c = (c 0 0 = 0 ∧ ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u) := by
  unfold CostPositiveDefinite; rfl

/-- Radial state separation of the stage cost `c(x, u)` away from `0` (used to deduce Lyapunov
stability and attractivity from summable stage cost). -/
def CostRadiallySeparated [Fintype n] (c : (n → ℝ) → (m → ℝ) → ℝ) : Prop :=
  ∀ r > 0, ∃ η > 0, ∀ x u, r ≤ ‖x‖ → η ≤ c x u

/-- Definitional unfolding of `CostRadiallySeparated`. -/
theorem costRadiallySeparated_def [Fintype n] (c : (n → ℝ) → (m → ℝ) → ℝ) :
    CostRadiallySeparated c = (∀ r > 0, ∃ η > 0, ∀ x u, r ≤ ‖x‖ → η ≤ c x u) := by
  unfold CostRadiallySeparated; rfl

/-- Assumption 2: every initial state `x : n → ℝ` can be
steered in finite time into any target set `Ω` containing the origin in its interior. -/
def GlobalFiniteTimeControllable (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) : Prop :=
  ∀ (x : n → ℝ) (Ω : Set (n → ℝ)), (0 : n → ℝ) ∈ interior Ω →
    (Dynamics.hittingFeasible f Ω x).Nonempty

/-- Definitional unfolding of `GlobalFiniteTimeControllable`. -/
theorem globalFiniteTimeControllable_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) :
    GlobalFiniteTimeControllable f =
      (∀ (x : n → ℝ) (Ω : Set (n → ℝ)), (0 : n → ℝ) ∈ interior Ω →
        (Dynamics.hittingFeasible f Ω x).Nonempty) := by
  unfold GlobalFiniteTimeControllable; rfl

/-- Every `CostPositiveDefinite` stage cost is everywhere nonnegative. -/
theorem CostPositiveDefinite.nonneg {c : (n → ℝ) → (m → ℝ) → ℝ} (hc : CostPositiveDefinite c)
    (x : n → ℝ) (u : m → ℝ) : 0 ≤ c x u := by
  by_cases h : (x, u) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hc.1.ge
  · exact (hc.2 x u h).le

end ProblemFormulationDefs

/-! ### 2. Bellman optimality equation, Corollary 1, and suboptimal Bellman CLF/GAS -/

section BellmanAndCLF
variable {n m : Type*}

/-- **Bellman optimality equation**: when `c` is positive definite and
`ihocpExtendedValue f c` is everywhere finite, `J^*_∞(x) = ⨅ u, (c x u + J^*_∞(f x u))`. -/
theorem ihocpOptCost_satisfies_bellman {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hc : CostPositiveDefinite c)
    (hfin : ∀ z, ihocpExtendedValue f c z ≠ ⊤) (x : n → ℝ) :
    BddBelow (Set.range fun u : m → ℝ ↦ c x u + ihocpOptCost f c (f x u)) ∧
      ihocpOptCost f c x = ⨅ u : m → ℝ, (c x u + ihocpOptCost f c (f x u)) :=
  Dynamics.infiniteHorizonOptCost_eq_ciInf hc.nonneg hfin x

/-- If `π : (n → ℝ) → (m → ℝ)` attains the infimum in the Bellman equation
for `ihocpOptCost f c`, then `(ihocpOptCost f c, π)` is a stationary Bellman policy. -/
theorem ihocpOptCost_isBellmanPolicy_of_attains {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hc : CostPositiveDefinite c)
    (hfin : ∀ z, ihocpExtendedValue f c z ≠ ⊤) {π : (n → ℝ) → (m → ℝ)}
    (hatt : ∀ x, c x (π x) + ihocpOptCost f c (f x (π x)) = ihocpOptCost f c x) :
    Dynamics.IsBellmanPolicy f c (ihocpOptCost f c) π := by
  intro x
  obtain ⟨hbdd, hbell⟩ := ihocpOptCost_satisfies_bellman hc hfin x
  refine ⟨(hatt x).symm, fun u ↦ ?_⟩
  rw [hbell]
  exact ciInf_le hbdd u

/-- **Corollary 1**: if the optimal cost-to-go `J^*_∞` satisfies the
Bellman equation via an attaining feedback policy `π`, is continuous at `0`,
and `c` satisfies Assumption 1 (`CostPositiveDefinite`) and radial separation, then `J^*_∞` is a
Control Lyapunov Function (`Dynamics.IsDiscreteCLF`) that renders the origin globally
asymptotically stable (`Dynamics.IsDiscreteGAS`). -/
theorem ihocpOptCost_isDiscreteCLF_and_gas [Fintype n] {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hf0 : f 0 0 = 0)
    (hc : CostPositiveDefinite c) (hc_sep : CostRadiallySeparated c)
    (hfin : ∀ z, ihocpExtendedValue f c z ≠ ⊤)
    (hcont : ContinuousAt (ihocpOptCost f c) 0)
    {π : (n → ℝ) → (m → ℝ)}
    (hatt : ∀ x, c x (π x) + ihocpOptCost f c (f x (π x)) = ihocpOptCost f c x) :
    Dynamics.IsDiscreteCLF f (ihocpOptCost f c) ∧
      Dynamics.IsDiscreteGAS (fun x ↦ f x (π x)) := by
  have hB : Dynamics.IsBellmanPolicy f c (ihocpOptCost f c) π :=
    ihocpOptCost_isBellmanPolicy_of_attains hc hfin hatt
  have hJ0 : ihocpOptCost f c 0 = 0 := Dynamics.infiniteHorizonOptCost_zero hf0 hc.1
  have hJ_nn : ∀ x, 0 ≤ ihocpOptCost f c x := Dynamics.infiniteHorizonOptCost_nonneg f c
  exact ⟨hB.isDiscreteCLF hc.2 hJ0 hJ_nn,
    hB.isDiscreteGAS hc.1 hc.2 hJ0 hJ_nn hcont hc_sep⟩

/-- **Suboptimal Bellman CLF and GAS theorem**: any nonnegative
function `J_inf` with `J_∞(0) = 0` continuous at `0` admitting a Bellman policy `π` under a
positive-definite, radially separated stage cost `c` is a Control Lyapunov Function rendering the
origin globally asymptotically stable. -/
theorem suboptimalBellman_isDiscreteCLF_and_gas [Fintype n] {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} {J_inf : (n → ℝ) → ℝ} {π : (n → ℝ) → (m → ℝ)}
    (hc : CostPositiveDefinite c) (hc_sep : CostRadiallySeparated c)
    (hJ0 : J_inf 0 = 0) (hJ_nn : ∀ x, 0 ≤ J_inf x) (hJ_cont : ContinuousAt J_inf 0)
    (hB : Dynamics.IsBellmanPolicy f c J_inf π) :
    Dynamics.IsDiscreteCLF f J_inf ∧ Dynamics.IsDiscreteGAS (fun x ↦ f x (π x)) :=
  ⟨hB.isDiscreteCLF hc.2 hJ0 hJ_nn, hB.isDiscreteGAS hc.1 hc.2 hJ0 hJ_nn hJ_cont hc_sep⟩

/-- **One-step Bellman suboptimality inequality**: for any nonnegative stage cost `c`, whenever the
successor state `f x u` has finite infinite-horizon value, `ihocpOptCost f c x ≤ c x u +
ihocpOptCost f c (f x u)`. -/
theorem ihocpOptCost_le_step {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hc : ∀ z v, 0 ≤ c z v)
    {x : n → ℝ} {u : m → ℝ} (hfin : ihocpExtendedValue f c (f x u) ≠ ⊤) :
    ihocpOptCost f c x ≤ c x u + ihocpOptCost f c (f x u) := by
  have h1 := (Dynamics.infiniteHorizonOptCost_le_sum_add hc (x := x) (u := fun _ ↦ u) (T := 1)
    (by simpa [Dynamics.autonomousRollout_succ, Dynamics.autonomousRollout_zero,
      ihocpExtendedValue_def] using hfin)).2
  simpa [ihocpOptCost_def, Dynamics.autonomousRollout_succ, Dynamics.autonomousRollout_zero]
    using h1

/-- **Suboptimal Bellman infimum CLF and GAS theorem**: if
`J_inf` vanishes at `0`, is everywhere nonnegative and continuous at `0`, and satisfies the
attained infimum Bellman equation `J_inf x = min_u (c(x, u) + J_inf(f(x, u)))` under a
positive-definite, radially separated stage cost `c`, then there exists a feedback policy `π`
forming a stationary Bellman policy such that `J_inf` is a Control Lyapunov Function rendering the
origin globally asymptotically stable under `x ↦ f x (π x)`. -/
theorem suboptimalBellman_eq_ciInf_isDiscreteCLF_and_gas [Fintype n]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ} {J_inf : (n → ℝ) → ℝ}
    (hc : CostPositiveDefinite c) (hc_sep : CostRadiallySeparated c)
    (hJ0 : J_inf 0 = 0) (hJ_nn : ∀ x, 0 ≤ J_inf x) (hJ_cont : ContinuousAt J_inf 0)
    (hbell : ∀ x, J_inf x = ⨅ u : m → ℝ, (c x u + J_inf (f x u)))
    (hatt : ∀ x, ∃ u_star : m → ℝ,
      c x u_star + J_inf (f x u_star) = ⨅ u : m → ℝ, (c x u + J_inf (f x u))) :
    ∃ π : (n → ℝ) → (m → ℝ),
      Dynamics.IsBellmanPolicy f c J_inf π ∧
        Dynamics.IsDiscreteCLF f J_inf ∧
        Dynamics.IsDiscreteGAS (fun x ↦ f x (π x)) := by
  classical
  let π : (n → ℝ) → (m → ℝ) := fun x ↦ (hatt x).choose
  have hB : Dynamics.IsBellmanPolicy f c J_inf π := by
    intro x
    have hbdd : BddBelow (Set.range fun u : m → ℝ ↦ c x u + J_inf (f x u)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact add_nonneg (hc.nonneg x u) (hJ_nn (f x u))
    refine ⟨?_, fun u ↦ ?_⟩
    · rw [hbell x]
      exact ((hatt x).choose_spec).symm
    · rw [hbell x]
      exact ciInf_le hbdd u
  exact ⟨π, hB, suboptimalBellman_isDiscreteCLF_and_gas hc hc_sep hJ0 hJ_nn hJ_cont hB⟩

/-- **Existence of an optimal stationary Bellman feedback policy**: when
`u ↦ f x u` and `u ↦ c x u` are continuous, `c` is positive definite and radially coercive in `u`,
`ihocpOptCost f c` is lower semicontinuous, and `ihocpExtendedValue f c` is everywhere finite,
there exists a stationary feedback policy `π` attaining the Bellman equation everywhere. -/
theorem exists_bellmanPolicy_of_coercive [Fintype m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    (hc : CostPositiveDefinite c)
    (hf_cont : ∀ x, Continuous fun u : m → ℝ ↦ f x u)
    (hc_cont : ∀ x, Continuous fun u : m → ℝ ↦ c x u)
    (hlsc : LowerSemicontinuous (ihocpOptCost f c))
    (hfin : ∀ z, ihocpExtendedValue f c z ≠ ⊤)
    (hcoerc : ∀ x (R : ℝ), ∃ B : ℝ, ∀ u : m → ℝ, B ≤ ‖u‖ → R ≤ c x u) :
    ∃ π : (n → ℝ) → (m → ℝ), Dynamics.IsBellmanPolicy f c (ihocpOptCost f c) π := by
  classical
  have hex : ∀ x : n → ℝ,
      ∃ u_star : m → ℝ, c x u_star + ihocpOptCost f c (f x u_star) = ihocpOptCost f c x := by
    intro x
    obtain ⟨hbdd, hbell⟩ := ihocpOptCost_satisfies_bellman hc hfin x
    let h : (m → ℝ) → ℝ := fun u ↦ c x u + ihocpOptCost f c (f x u)
    have hh_lsc : LowerSemicontinuous h :=
      (hc_cont x).lowerSemicontinuous.add (hlsc.comp (hf_cont x))
    obtain ⟨B, hB⟩ := hcoerc x (h 0 + 1)
    let R₀ : ℝ := max B 0
    have hR₀_nn : 0 ≤ R₀ := le_max_right B 0
    let K : Set (m → ℝ) := Metric.closedBall 0 R₀
    have h0_mem : (0 : m → ℝ) ∈ K := by
      simp [K, Metric.mem_closedBall, dist_self, hR₀_nn]
    obtain ⟨u_star, _, hu_min⟩ :=
      (hh_lsc.lowerSemicontinuousOn K).exists_isMinOn ⟨0, h0_mem⟩ (isCompact_closedBall 0 R₀)
    have hmin_all : ∀ u : m → ℝ, h u_star ≤ h u := fun u ↦ by
      by_cases hu : u ∈ K
      · exact hu_min hu
      · have hgt : R₀ < ‖u‖ := by
          simpa [K, Metric.mem_closedBall, dist_zero_right] using hu
        have hB_le : B ≤ ‖u‖ := (le_max_left B 0).trans hgt.le
        have hc_ge : h 0 + 1 ≤ c x u := hB u hB_le
        have hJ_nn : 0 ≤ ihocpOptCost f c (f x u) := Dynamics.infiniteHorizonOptCost_nonneg f c _
        have hle0 : h u_star ≤ h 0 := hu_min h0_mem
        dsimp [h] at hc_ge ⊢
        linarith
    have hinf_eq : h u_star = ⨅ u : m → ℝ, h u :=
      le_antisymm (le_ciInf hmin_all) (ciInf_le hbdd u_star)
    exact ⟨u_star, hinf_eq.trans hbell.symm⟩
  exact ⟨fun x ↦ (hex x).choose,
    ihocpOptCost_isBellmanPolicy_of_attains hc hfin fun x ↦ (hex x).choose_spec⟩

end BellmanAndCLF

/-! ### 3. Linear-quadratic terminal cost and local LQR invariance -/

section TerminalLQRDefs
variable {n m : Type*}

/-- Quadratic incremental cost `c_quad(x, u) = xᵀ Q x + uᵀ R u`. -/
def quadraticStageCost [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)

/-- Definitional unfolding of `quadraticStageCost`. -/
theorem quadraticStageCost_def [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    quadraticStageCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := by
  unfold quadraticStageCost; rfl

/-- Quadratic terminal LQR cost-to-go `\bar{J}_∞(x) = xᵀ P_∞ x`. -/
def linearTerminalCost [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x)

/-- Definitional unfolding of `linearTerminalCost`. -/
theorem linearTerminalCost_def [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) :
    linearTerminalCost P x = x ⬝ᵥ (P *ᵥ x) := by
  unfold linearTerminalCost; rfl

/-- Linear feedback policy `π_LQR(x) = -K_∞ x` associated with stabilizing DARE solution `P`. -/
noncomputable def linearFeedbackPolicy [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (x : n → ℝ) : m → ℝ :=
  -(Matrix.lqrGain A B R P *ᵥ x)

/-- Definitional unfolding of `linearFeedbackPolicy`. -/
theorem linearFeedbackPolicy_def [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (x : n → ℝ) :
    linearFeedbackPolicy A B R P x = -(Matrix.lqrGain A B R P *ᵥ x) := by
  unfold linearFeedbackPolicy; rfl

end TerminalLQRDefs

section TerminalLQRProofs
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma posSemidef_quad_nonneg {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosSemidef) (v : k → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_pos {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosDef) {v : k → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S *ᵥ v) := by
  have hnn := posSemidef_quad_nonneg hS.posSemidef v
  refine lt_of_le_of_ne hnn fun h0 ↦ hv ?_
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h0.symm)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma posDef_quad_lower_bound {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosDef) : ∃ c₀ > 0, ∀ z : k → ℝ, c₀ * ‖z‖ ^ 2 ≤ z ⬝ᵥ (S *ᵥ z) := by
  classical
  by_cases hn : Nonempty k
  · have hcont : Continuous (fun z : k → ℝ ↦ z ⬝ᵥ (S *ᵥ z)) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    have hcomp : IsCompact (Metric.sphere (0 : k → ℝ) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : k → ℝ) 1).Nonempty := by
      let i₀ : k := Classical.arbitrary k
      refine ⟨Pi.single i₀ 1, ?_⟩
      simp [Pi.norm_single]
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hz₀_norm : ‖z₀‖ = 1 := by simpa using hz₀_mem
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀_norm
    refine ⟨z₀ ⬝ᵥ (S *ᵥ z₀), posDef_quad_pos hS hz₀_ne, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let w : k → ℝ := (‖z‖)⁻¹ • z
      have hw_mem : w ∈ Metric.sphere (0 : k → ℝ) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hzn]
      have hmin_w : z₀ ⬝ᵥ (S *ᵥ z₀) ≤ w ⬝ᵥ (S *ᵥ w) := hz₀_min hw_mem
      have hw_quad : w ⬝ᵥ (S *ᵥ w) = (‖z‖ ^ 2)⁻¹ * (z ⬝ᵥ (S *ᵥ z)) := by
        simp only [w, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hw_quad] at hmin_w
      have hzn2_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have hmul := mul_le_mul_of_nonneg_left hmin_w hzn2_pos.le
      have hcancel : ‖z‖ ^ 2 * ((‖z‖ ^ 2)⁻¹ * (z ⬝ᵥ (S *ᵥ z))) = z ⬝ᵥ (S *ᵥ z) := by
        field_simp [hzn]
      linarith
  · refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
    have hz : z = 0 := funext fun i ↦ (hn ⟨i⟩).elim
    simp [hz]

/-- Positive definiteness of `quadraticStageCost Q R` when `Q.PosDef` and `R.PosDef`. -/
theorem quadraticStageCost_costPositiveDefinite {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) : CostPositiveDefinite (quadraticStageCost Q R) := by
  refine ⟨by simp [quadraticStageCost], fun x u hne ↦ ?_⟩
  dsimp [quadraticStageCost]
  by_cases hx : x = 0
  · have hu : u ≠ 0 := fun hu ↦ hne (Prod.ext hx hu)
    subst hx
    simp only [mulVec_zero, dotProduct_zero, zero_add]
    exact posDef_quad_pos hR hu
  · linarith [posDef_quad_pos hQ hx, posSemidef_quad_nonneg hR.posSemidef u]

/-- Every positive-definite quadratic stage cost `quadraticStageCost Q R` (`Q.PosDef`, `R.PosDef`)
satisfies `CostRadiallySeparated`. -/
theorem quadraticStageCost_costRadiallySeparated {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) : CostRadiallySeparated (quadraticStageCost Q R) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := posDef_quad_lower_bound hQ
  intro r hr
  refine ⟨c₀ * r ^ 2, mul_pos hc₀_pos (sq_pos_of_pos hr), fun x u hx ↦ ?_⟩
  have hQ_ge : c₀ * r ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hx 2) hc₀_pos.le).trans (hc₀ x)
  dsimp [quadraticStageCost]
  linarith [posSemidef_quad_nonneg hR.posSemidef u]

/-- Under Assumption 3 (`Matrix.IsControllable A B`), `R.PosDef`, and `Q = Cᵀ * C` observable,
there exists a unique stabilizing DARE solution `P_∞` (`Matrix.IsStabilizingDARE`), and `P_∞` is
strictly positive definite (`P_∞.PosDef`). -/
theorem existsUnique_posDef_dare_of_isControllable [DecidableEq n] [DecidableEq m]
    {p : Type*} [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hctrl : Matrix.IsControllable A B) (hobs : Matrix.IsObservable A C) :
    ∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B (Cᵀ * C) R P ∧ P.PosDef := by
  obtain ⟨P, hP, huniq⟩ := Matrix.existsUnique_isStabilizingDARE hR hctrl.isStabilizable
    hobs.isDetectable
  have hP_pos : P.PosDef := by
    have heq := huniq (Matrix.loewnerLim (Matrix.riccatiIter A B (Cᵀ * C) R 0))
      (Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hctrl.isStabilizable hobs.isDetectable)
    rw [← heq]
    exact Matrix.posDef_loewnerLim_riccatiIter_of_isObservable hR hctrl.isStabilizable hobs
  exact ⟨P, ⟨hP, hP_pos⟩, fun P' hP' ↦ huniq P' hP'.1⟩

/-- **Exact LQR value evaluation**: for any stabilizing DARE solution
`P` of `(A, B, Q, R)` with `Q.PosDef` and `R.PosDef`, the optimal infinite-horizon linear
cost `\bar{J}_∞(x)` equals `xᵀ P x`, and `(linearTerminalCost P, linearFeedbackPolicy A B R P)` is
a Bellman policy for the linear system `x_{t+1} = A x_t + B u_t`. -/
theorem linearInfiniteHorizonOptCost_eq_quad [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hP : Matrix.IsStabilizingDARE A B Q R P) :
    let f_lin : (n → ℝ) → (m → ℝ) → (n → ℝ) := fun x u ↦ A *ᵥ x + B *ᵥ u
    (∀ x, ihocpOptCost f_lin (quadraticStageCost Q R) x = linearTerminalCost P x) ∧
      Dynamics.IsBellmanPolicy f_lin (quadraticStageCost Q R)
        (linearTerminalCost P) (linearFeedbackPolicy A B R P) := by
  intro f_lin
  obtain ⟨hP_psd, hdare, -⟩ := Matrix.isStabilizingDARE_iff.mp hP
  let K := Matrix.lqrGain A B R P
  let Astar := A - B * K
  have hiter_eq : ∀ (x : n → ℝ) (k : ℕ),
      (fun z ↦ f_lin z (linearFeedbackPolicy A B R P z))^[k] x = (Astar ^ k) *ᵥ x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp [f_lin, linearFeedbackPolicy, K, Astar]
      rw [pow_succ', ← mulVec_mulVec, sub_mulVec, mulVec_neg, mulVec_mulVec, ← sub_eq_add_neg,
        mulVec_mulVec]
  have hroll_cl : ∀ (x : n → ℝ) (k : ℕ),
      Dynamics.autonomousRollout f_lin x
        (Dynamics.feedbackControlSeq f_lin (linearFeedbackPolicy A B R P) x) k =
        (Astar ^ k) *ᵥ x := by
    intro x k
    rw [Dynamics.autonomousRollout_feedbackControlSeq, hiter_eq]
  have hhasSum : ∀ x : n → ℝ,
      HasSum (fun k : ℕ ↦ quadraticStageCost Q R
        (Dynamics.autonomousRollout f_lin x
          (Dynamics.feedbackControlSeq f_lin (linearFeedbackPolicy A B R P) x) k)
        (Dynamics.feedbackControlSeq f_lin (linearFeedbackPolicy A B R P) x k))
        (linearTerminalCost P x) := by
    intro x
    have h0 := Matrix.hasSum_stageCost_of_isStabilizingDARE hQ.posSemidef hR hP x
    refine h0.congr_fun fun k ↦ ?_
    rw [hroll_cl x k, Dynamics.feedbackControlSeq_apply, hiter_eq]
    rfl
  have hc_nn : ∀ x u, 0 ≤ quadraticStageCost Q R x u := fun x u ↦
    add_nonneg (posSemidef_quad_nonneg hQ.posSemidef x) (posSemidef_quad_nonneg hR.posSemidef u)
  have hB : Dynamics.IsBellmanPolicy f_lin (quadraticStageCost Q R)
      (linearTerminalCost P) (linearFeedbackPolicy A B R P) := by
    intro x
    have hstep := Matrix.lqr_step_completion_of_squares A B Q hR hP_psd x
    refine ⟨?_, fun u ↦ ?_⟩
    · have hopt := hstep (linearFeedbackPolicy A B R P x)
      dsimp [linearFeedbackPolicy, K] at hopt
      rw [neg_add_cancel, zero_dotProduct, add_zero, hdare] at hopt
      exact hopt.symm
    · have hu := hstep u
      have hnn := posSemidef_quad_nonneg (Matrix.posDef_lqrControlHessian B hR hP_psd).posSemidef
        (u + Matrix.lqrGain A B R P *ᵥ x)
      rw [hdare] at hu
      dsimp [quadraticStageCost, linearTerminalCost, f_lin]
      linarith
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := posDef_quad_lower_bound hQ
  refine ⟨fun x ↦ ?_, hB⟩
  apply le_antisymm
  · rw [ihocpOptCost_def]
    exact (Dynamics.infiniteHorizonOptCost_le_tsum hc_nn (hhasSum x).summable).trans_eq
      (hhasSum x).tsum_eq
  · have hsum_x := (hhasSum x).summable
    rw [ihocpOptCost_def, Dynamics.infiniteHorizonOptCost_eq_sInf hc_nn ⟨_, hsum_x⟩]
    refine le_csInf ⟨_, ⟨_, hsum_x, (hhasSum x).tsum_eq⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hcongr : ∀ k, Dynamics.autonomousRollout f_lin x u k =
        Matrix.controlTrajectory A B x u k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Dynamics.autonomousRollout_succ, ih, Matrix.controlTrajectory_succ]
    have hu' : Summable (fun k : ℕ ↦
        Matrix.controlTrajectory A B x u k ⬝ᵥ (Q *ᵥ Matrix.controlTrajectory A B x u k) +
          u k ⬝ᵥ (R *ᵥ u k)) := by
      dsimp [quadraticStageCost] at hu
      simp_rw [hcongr] at hu
      exact hu
    have hlim : Tendsto (Matrix.controlTrajectory A B x u) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpos_eps : 0 < c₀ * ε ^ 2 := mul_pos hc₀_pos (sq_pos_of_pos hε)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu'.tendsto_atTop_zero (c₀ * ε ^ 2) hpos_eps
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_zero_right]
      by_contra hge
      push Not at hge
      have hlt := hN k hk
      have hnn_k : 0 ≤ Matrix.controlTrajectory A B x u k ⬝ᵥ
          (Q *ᵥ Matrix.controlTrajectory A B x u k) + u k ⬝ᵥ (R *ᵥ u k) :=
        add_nonneg (posSemidef_quad_nonneg hQ.posSemidef _) (posSemidef_quad_nonneg hR.posSemidef _)
      rw [Real.dist_0_eq_abs, abs_of_nonneg hnn_k] at hlt
      have hquad_ge : c₀ * ε ^ 2 ≤ Matrix.controlTrajectory A B x u k ⬝ᵥ
          (Q *ᵥ Matrix.controlTrajectory A B x u k) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hge 2) hc₀_pos.le).trans (hc₀ _)
      linarith [posSemidef_quad_nonneg hR.posSemidef (u k)]
    have hle := Matrix.le_tsum_stageCost_of_isStabilizingDARE hR hP hlim hu'
    dsimp [quadraticStageCost, linearTerminalCost]
    simp_rw [hcongr]
    exact hle

private def entryL1Bound (M : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, |M i j|

private lemma entryL1Bound_nonneg (M : Matrix n n ℝ) : 0 ≤ entryL1Bound M := by
  unfold entryL1Bound
  positivity

private lemma abs_entry_le_entryL1Bound (M : Matrix n n ℝ) (i j : n) :
    |M i j| ≤ entryL1Bound M := by
  unfold entryL1Bound
  calc
    |M i j| ≤ ∑ j' : n, |M i j'| :=
      Finset.single_le_sum (fun j' _ ↦ abs_nonneg (M i j')) (Finset.mem_univ j)
    _ ≤ ∑ i' : n, ∑ j' : n, |M i' j'| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : n, |M i' j'|)
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _) (Finset.mem_univ i)

private lemma continuous_linearTerminalCost (P : Matrix n n ℝ) :
    Continuous (linearTerminalCost P) := by
  unfold linearTerminalCost dotProduct Matrix.mulVec
  fun_prop

/-- **Local nonlinear LQR ellipsoidal invariance and Lyapunov decrease**: if `f(x, u) = A x + B u +
rem(x, u)` with higher-order remainder `‖rem(x, -K x)‖ ≤ C_rem * ‖x‖ ^ 2` near `0`, and `P.PosDef`
solves `Matrix.IsStabilizingDARE A B Q R P` with `Q.PosDef`, `R.PosDef`, then for all sufficiently
small `M > 0` the sublevel ellipsoid `Ω_M = {x | xᵀ P x ≤ M}` contains `0` in its interior, is
positively invariant under `x ↦ f(x, -K x)`, and `W(x) = xᵀ P x` strictly decreases on
`Ω_M \ {0}`. -/
theorem local_nonlinear_lqr_ellipsoid_invariant [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hP : Matrix.IsStabilizingDARE A B Q R P) (hP_pos : P.PosDef)
    {rem : (n → ℝ) → (m → ℝ) → (n → ℝ)} {C_rem r_loc : ℝ} (hr_loc : 0 < r_loc)
    (hrem_bound : ∀ x : n → ℝ, ‖x‖ ≤ r_loc →
      ‖rem x (linearFeedbackPolicy A B R P x)‖ ≤ C_rem * ‖x‖ ^ 2) :
    let f : (n → ℝ) → (m → ℝ) → (n → ℝ) := fun x u ↦ A *ᵥ x + B *ᵥ u + rem x u
    let π_loc : (n → ℝ) → (m → ℝ) := linearFeedbackPolicy A B R P
    let W : (n → ℝ) → ℝ := linearTerminalCost P
    ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M ≤ M₀ →
      (0 : n → ℝ) ∈ interior (Dynamics.hittingLevelSet W M) ∧
      Dynamics.IsPositiveInvariantSet (fun x ↦ f x (π_loc x)) Set.univ
        (Dynamics.hittingLevelSet W M) ∧
      (∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W M, r ≤ ‖x‖ →
        η ≤ W x - W (f x (π_loc x))) := by
  intro f π_loc W
  obtain ⟨hP_psd, hdare, -⟩ := Matrix.isStabilizingDARE_iff.mp hP
  obtain ⟨c_Q, hcQ_pos, hcQ⟩ := posDef_quad_lower_bound hQ
  obtain ⟨c_P, hcP_pos, hcP⟩ := posDef_quad_lower_bound hP_pos
  let K := Matrix.lqrGain A B R P
  let Astar := A - B * K
  have hP_symm : P.IsSymm := hP_pos.isHermitian.isSymm
  have hstein := Matrix.steinLinearMap_of_dare hQ.posSemidef hR hP_psd hdare
  have hlin_dec : ∀ x : n → ℝ,
      W x - W (Astar *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) + (-(K *ᵥ x)) ⬝ᵥ (R *ᵥ (-(K *ᵥ x))) := by
    intro x
    have hs := congrArg (fun M : Matrix n n ℝ ↦ x ⬝ᵥ (M *ᵥ x)) hstein
    rw [Matrix.steinLinearMap_def] at hs
    rw [sub_mulVec, dotProduct_sub, add_mulVec, dotProduct_add,
      Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec x Astarᵀ _, vecMul_transpose,
      Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec x Kᵀ _, vecMul_transpose] at hs
    change x ⬝ᵥ (P *ᵥ x) - (Astar *ᵥ x) ⬝ᵥ (P *ᵥ (Astar *ᵥ x)) =
      x ⬝ᵥ (Q *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) at hs
    dsimp [W, linearTerminalCost]
    rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    exact hs
  let L_P : ℝ := (Fintype.card n : ℝ) * entryL1Bound P
  have hLP_nn : 0 ≤ L_P := mul_nonneg (Nat.cast_nonneg _) (entryL1Bound_nonneg P)
  have hP_mul_bound : ∀ v : n → ℝ, ‖P *ᵥ v‖ ≤ L_P * ‖v‖ := by
    intro v
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hLP_nn (norm_nonneg v))]
    intro i
    dsimp [Matrix.mulVec, dotProduct]
    calc
      ‖∑ j : n, P i j * v j‖ ≤ ∑ j : n, ‖P i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : n, entryL1Bound P * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_entry_le_entryL1Bound P i j) (norm_le_pi_norm v j)
          (abs_nonneg _) (entryL1Bound_nonneg P)
      _ = L_P * ‖v‖ := by simp [L_P, mul_assoc]
  let L_A : ℝ := (Fintype.card n : ℝ) * entryL1Bound Astar
  have hLA_nn : 0 ≤ L_A := mul_nonneg (Nat.cast_nonneg _) (entryL1Bound_nonneg Astar)
  have hA_mul_bound : ∀ x : n → ℝ, ‖Astar *ᵥ x‖ ≤ L_A * ‖x‖ := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hLA_nn (norm_nonneg x))]
    intro i
    dsimp [Matrix.mulVec, dotProduct]
    calc
      ‖∑ j : n, Astar i j * x j‖ ≤ ∑ j : n, ‖Astar i j * x j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : n, entryL1Bound Astar * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_entry_le_entryL1Bound Astar i j) (norm_le_pi_norm x j)
          (abs_nonneg _) (entryL1Bound_nonneg Astar)
      _ = L_A * ‖x‖ := by simp [L_A, mul_assoc]
  have hdot_bound : ∀ u v : n → ℝ, |u ⬝ᵥ v| ≤ (Fintype.card n : ℝ) * ‖u‖ * ‖v‖ := by
    intro u v
    dsimp [dotProduct]
    calc
      |∑ i : n, u i * v i| ≤ ∑ i : n, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : n, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
      _ = (Fintype.card n : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]
  let C_rem' : ℝ := max C_rem 0
  have hCrem_nn : 0 ≤ C_rem' := le_max_right _ _
  let C_err : ℝ := (Fintype.card n : ℝ) * L_P * C_rem' * (2 * L_A + C_rem' * r_loc)
  have hCerr_nn : 0 ≤ C_err := by
    dsimp [C_err]
    positivity
  let r₀ : ℝ := min r_loc (c_Q / (2 * (C_err + 1)))
  have hr₀_pos : 0 < r₀ := lt_min hr_loc (div_pos hcQ_pos (by positivity))
  refine ⟨c_P * r₀ ^ 2, mul_pos hcP_pos (sq_pos_of_pos hr₀_pos), fun M hM_pos hM_le ↦ ?_⟩
  have h0_int : (0 : n → ℝ) ∈ interior (Dynamics.hittingLevelSet W M) := by
    have hopen : IsOpen {x : n → ℝ | W x < M} :=
      isOpen_lt (continuous_linearTerminalCost P) continuous_const
    have hsub : {x : n → ℝ | W x < M} ⊆ Dynamics.hittingLevelSet W M :=
      fun z hz ↦ (le_of_lt hz : W z ≤ M)
    have h0_mem : (0 : n → ℝ) ∈ {x : n → ℝ | W x < M} := by simp [W, linearTerminalCost, hM_pos]
    exact interior_mono hsub (by rw [hopen.interior_eq]; exact h0_mem)
  have hnorm_in_Ω : ∀ x ∈ Dynamics.hittingLevelSet W M, ‖x‖ ≤ r₀ := by
    intro x hx
    rw [Dynamics.mem_hittingLevelSet_iff] at hx
    have hsq : c_P * ‖x‖ ^ 2 ≤ c_P * r₀ ^ 2 := (hcP x).trans (hx.trans hM_le)
    have hsq' : ‖x‖ ^ 2 ≤ r₀ ^ 2 := le_of_mul_le_mul_left hsq hcP_pos
    nlinarith [norm_nonneg x, hr₀_pos]
  have hdec_step : ∀ x ∈ Dynamics.hittingLevelSet W M,
      (c_Q / 2) * ‖x‖ ^ 2 ≤ W x - W (f x (π_loc x)) := by
    intro x hx
    have hxn_r₀ : ‖x‖ ≤ r₀ := hnorm_in_Ω x hx
    have hxn_rloc : ‖x‖ ≤ r_loc := hxn_r₀.trans (min_le_left _ _)
    let e : n → ℝ := rem x (π_loc x)
    have he_norm : ‖e‖ ≤ C_rem' * ‖x‖ ^ 2 :=
      (hrem_bound x hxn_rloc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hf_eq : f x (π_loc x) = Astar *ᵥ x + e := by
      dsimp [f, π_loc, linearFeedbackPolicy, K, Astar, e]
      rw [mulVec_neg, sub_mulVec, mulVec_mulVec, sub_eq_add_neg]
    have hW_expand : W (f x (π_loc x)) = W (Astar *ᵥ x) +
        2 * (e ⬝ᵥ (P *ᵥ (Astar *ᵥ x))) + e ⬝ᵥ (P *ᵥ e) := by
      dsimp [W, linearTerminalCost]
      rw [hf_eq, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      have hsym_dot : (Astar *ᵥ x) ⬝ᵥ (P *ᵥ e) = e ⬝ᵥ (P *ᵥ (Astar *ᵥ x)) := by
        rw [← hP_symm.eq, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hP_symm.eq]
      linarith
    have hquad_err : |2 * (e ⬝ᵥ (P *ᵥ (Astar *ᵥ x))) + e ⬝ᵥ (P *ᵥ e)| ≤ C_err * ‖x‖ ^ 3 := by
      have h1 : |e ⬝ᵥ (P *ᵥ (Astar *ᵥ x))| ≤
          (Fintype.card n : ℝ) * ‖e‖ * (L_P * (L_A * ‖x‖)) := by
        refine (hdot_bound e _).trans ?_
        have hPA : ‖P *ᵥ (Astar *ᵥ x)‖ ≤ L_P * (L_A * ‖x‖) :=
          (hP_mul_bound _).trans (mul_le_mul_of_nonneg_left (hA_mul_bound x) hLP_nn)
        exact mul_le_mul_of_nonneg_left hPA (by positivity)
      have h2 : |e ⬝ᵥ (P *ᵥ e)| ≤ (Fintype.card n : ℝ) * ‖e‖ * (L_P * ‖e‖) := by
        refine (hdot_bound e _).trans ?_
        exact mul_le_mul_of_nonneg_left (hP_mul_bound e) (by positivity)
      have h1' : (Fintype.card n : ℝ) * ‖e‖ * (L_P * (L_A * ‖x‖)) ≤
          (Fintype.card n : ℝ) * L_P * C_rem' * L_A * ‖x‖ ^ 3 := by
        calc
          (Fintype.card n : ℝ) * ‖e‖ * (L_P * (L_A * ‖x‖))
            ≤ (Fintype.card n : ℝ) * (C_rem' * ‖x‖ ^ 2) * (L_P * (L_A * ‖x‖)) := by
              have hnn_rhs : 0 ≤ L_P * (L_A * ‖x‖) := by positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left he_norm (Nat.cast_nonneg _)) hnn_rhs
          _ = (Fintype.card n : ℝ) * L_P * C_rem' * L_A * ‖x‖ ^ 3 := by ring
      have h2' : (Fintype.card n : ℝ) * ‖e‖ * (L_P * ‖e‖) ≤
          (Fintype.card n : ℝ) * L_P * C_rem' * (C_rem' * r_loc) * ‖x‖ ^ 3 := by
        calc
          (Fintype.card n : ℝ) * ‖e‖ * (L_P * ‖e‖)
            ≤ (Fintype.card n : ℝ) * (C_rem' * ‖x‖ ^ 2) * (L_P * (C_rem' * ‖x‖ ^ 2)) := by
              refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left he_norm hLP_nn)
                (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left he_norm (Nat.cast_nonneg _)
          _ = (Fintype.card n : ℝ) * L_P * C_rem' * (C_rem' * ‖x‖) * ‖x‖ ^ 3 := by ring
          _ ≤ (Fintype.card n : ℝ) * L_P * C_rem' * (C_rem' * r_loc) * ‖x‖ ^ 3 := by
              have hnn_pre : 0 ≤ (Fintype.card n : ℝ) * L_P * C_rem' := by positivity
              have hmul_loc : C_rem' * ‖x‖ ≤ C_rem' * r_loc :=
                mul_le_mul_of_nonneg_left hxn_rloc hCrem_nn
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul_loc hnn_pre)
                (by positivity)
      calc
        |2 * (e ⬝ᵥ (P *ᵥ (Astar *ᵥ x))) + e ⬝ᵥ (P *ᵥ e)|
          ≤ 2 * |e ⬝ᵥ (P *ᵥ (Astar *ᵥ x))| + |e ⬝ᵥ (P *ᵥ e)| := by
            simpa [abs_mul] using abs_add_le (2 * (e ⬝ᵥ (P *ᵥ (Astar *ᵥ x)))) (e ⬝ᵥ (P *ᵥ e))
        _ ≤ 2 * ((Fintype.card n : ℝ) * L_P * C_rem' * L_A * ‖x‖ ^ 3) +
              (Fintype.card n : ℝ) * L_P * C_rem' * (C_rem' * r_loc) * ‖x‖ ^ 3 := by linarith
        _ = C_err * ‖x‖ ^ 3 := by dsimp [C_err]; ring
    have herr_half : C_err * ‖x‖ ^ 3 ≤ (c_Q / 2) * ‖x‖ ^ 2 := by
      have hxr : ‖x‖ ≤ c_Q / (2 * (C_err + 1)) := hxn_r₀.trans (min_le_right _ _)
      have hCerr1_pos : 0 < C_err + 1 := by linarith
      have hmul : C_err * ‖x‖ ≤ c_Q / 2 := by
        have h1 : (C_err + 1) * ‖x‖ ≤ c_Q / 2 := by
          have := mul_le_mul_of_nonneg_left hxr hCerr1_pos.le
          have hcancel : (C_err + 1) * (c_Q / (2 * (C_err + 1))) = c_Q / 2 := by
            field_simp [hCerr1_pos.ne']
          linarith
        nlinarith [norm_nonneg x]
      calc
        C_err * ‖x‖ ^ 3 = (C_err * ‖x‖) * ‖x‖ ^ 2 := by ring
        _ ≤ (c_Q / 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    have hlin_ge : c_Q * ‖x‖ ^ 2 ≤ W x - W (Astar *ᵥ x) := by
      rw [hlin_dec x]
      linarith [hcQ x, posSemidef_quad_nonneg hR.posSemidef (-(K *ᵥ x))]
    have habs_le := (abs_le.mp hquad_err).2
    linarith
  refine ⟨h0_int, ⟨Set.subset_univ _, fun x hx ↦ ?_⟩, fun r hr ↦ ?_⟩
  · rw [Dynamics.mem_hittingLevelSet_iff] at hx ⊢
    have hnonneg : 0 ≤ W x - W (f x (π_loc x)) :=
      (mul_nonneg (by positivity) (sq_nonneg _)).trans (hdec_step x hx)
    linarith
  · refine ⟨(c_Q / 2) * r ^ 2, mul_pos (by positivity) (sq_pos_of_pos hr), fun x hx hxr ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hxr 2) (by positivity)).trans
      (hdec_step x hx)

end TerminalLQRProofs

end Papers.arxiv_2510_08854
