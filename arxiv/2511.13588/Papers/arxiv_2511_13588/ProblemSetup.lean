module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin Castellano, Shijie Pan, Enrique
   Mallada, "Data-driven Acceleration of MPC with Guarantees", arXiv:2511.13588 (v2),
   https://arxiv.org/abs/2511.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.PontryaginDifference
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Problem Setup, Conservative Erosion, and Trajectory Bounds

Formalizes Sections 2 and 3 (and the trajectory perturbation bounds of Appendix A) of
*Data-driven Acceleration of MPC with Guarantees* (`arXiv:2511.13588v2`).

## Main declarations

- `Papers.arxiv_2511_13588.erodedSet`: the $\varepsilon$-erosion
  $\mathbb{X}_{-\varepsilon} = \mathbb{X} \ominus \mathbb{B}_\varepsilon$ defined via
  `Set.pontryaginDiff`.
- `Papers.arxiv_2511_13588.IsFiniteAdmissible`,
  `Papers.arxiv_2511_13588.IsInfAdmissible`: admissible open-loop control sequences for the
  original and conservative MPC problems.
- `Papers.arxiv_2511_13588.optCostFin`, `Papers.arxiv_2511_13588.optCostInf`,
  `Papers.arxiv_2511_13588.conservativeCostFin`,
  `Papers.arxiv_2511_13588.conservativeCostInf`: optimal cost-to-go functionals in `ℝ≥0∞`.
- `Papers.arxiv_2511_13588.IsEquilibriumOrigin`,
  `Papers.arxiv_2511_13588.IsLipschitzDynamics`,
  `Papers.arxiv_2511_13588.IsStationaryBellman`,
  `Papers.arxiv_2511_13588.IsShrunkFeasible`,
  `Papers.arxiv_2511_13588.IsPerturbLipschitz`,
  `Papers.arxiv_2511_13588.IsValueLipschitz`: standing structural assumptions.
- `Papers.arxiv_2511_13588.norm_dynamics_le`: origin-equilibrium norm bound
  (`eq:bound-dist-to-origin`).
- `Papers.arxiv_2511_13588.norm_stateRollout_sub_le`: trajectory perturbation bound
  (`eq:bread-and-butter`).
- `Papers.arxiv_2511_13588.conservativeCostInf_lipschitz_of_invariant`: repaired sufficient
  condition for value-function Lipschitzness in the control-invariant regime.

## Source correspondence

- Eq. (1) (`eq:og-prob`, `main.tex:162-172`): `optCostFin`, `optCostInf`.
- Assumption 1 (`assn:lipschitz-dynamics`, `main.tex:181-190`): `IsLipschitzDynamics`.
- Assumption 2 & Eq. (3) (`assn:stationarity`, `eq:bellman`, `main.tex:192-199`):
  `IsStationaryBellman`.
- Eq. (4) (`eq:conservative-prob`, `main.tex:223-235`): `erodedSet`, `conservativeCostFin`,
  `conservativeCostInf`.
- Assumption 3 (`assn:shrunk-feasible`, `main.tex:236-238`): `IsShrunkFeasible`.
- Assumption 4 (`assn:J-locally-lipschitz`, `main.tex:240-260`): `IsPerturbLipschitz`,
  `IsValueLipschitz`.
- Proposition 1 (`main.tex:265-270`): `conservativeCostInf_lipschitz_of_invariant`.
- Eq. (9) (`eq:bound-dist-to-origin`, `main.tex:698-701`): `norm_dynamics_le`.
- Eq. (10) (`eq:bread-and-butter`, `main.tex:734-740`): `norm_stateRollout_sub_le`,
  `norm_dynamics_sub_same_control_le`.

## Formalization notes

Proposition 1 (`main.tex:265-270`) requires an invariance or feasibility-preservation assumption
on the conservative constraint set; see `README.md#formalization-notes` and
`LipschitzErrata.lean`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open PaperLib

namespace Papers.arxiv_2511_13588

section Erosion

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The $\varepsilon$-erosion
$\mathbb{X}_{-\varepsilon} = \mathbb{X} \ominus \mathbb{B}_\varepsilon$ of a state constraint set
`X : Set E`, defined via `Set.pontryaginDiff` with `Metric.closedBall 0 ε`. -/
@[nolint defsWithUnderscore]
def erodedSet (X : Set E) (ε : ℝ) : Set E :=
  Set.pontryaginDiff X (Metric.closedBall (0 : E) ε)

/-- Definitional formula for `erodedSet`. -/
theorem erodedSet_def (X : Set E) (ε : ℝ) :
    erodedSet X ε = Set.pontryaginDiff X (Metric.closedBall (0 : E) ε) := by
  rfl

/-- Membership in `erodedSet X ε` is equivalent to `Metric.closedBall x ε ⊆ X`. -/
@[simp, grind =]
lemma mem_erodedSet_iff {X : Set E} {ε : ℝ} {x : E} :
    x ∈ erodedSet X ε ↔ Metric.closedBall x ε ⊆ X := by
  rw [erodedSet_def, Set.mem_pontryaginDiff_closedBall_iff_subset]

/-- For $\varepsilon \ge 0$, `erodedSet X ε ⊆ X`. -/
lemma erodedSet_subset (X : Set E) {ε : ℝ} (hε : 0 ≤ ε) : erodedSet X ε ⊆ X :=
  Set.pontryaginDiff_subset_self_of_zero_mem (Metric.mem_closedBall_self hε)

/-- Antitonicity of `erodedSet` in the erosion radius `ε`. -/
lemma erodedSet_anti_right (X : Set E) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    erodedSet X ε₂ ⊆ erodedSet X ε₁ :=
  Set.pontryaginDiff_anti_right (Metric.closedBall_subset_closedBall hε)

/-- Compactness preservation for `erodedSet X ε` when `0 ≤ ε`. -/
theorem isCompact_erodedSet [T2Space E] {X : Set E} (hX : IsCompact X) {ε : ℝ} (hε : 0 ≤ ε) :
    IsCompact (erodedSet X ε) :=
  Set.isCompact_pontryaginDiff hX.isClosed hX (Metric.nonempty_closedBall.mpr hε)

end Erosion

section ErosionNormed

/-- At $\varepsilon = 0$ on a normed space, the eroded set equals `X`. -/
@[simp, grind =]
lemma erodedSet_zero {E : Type*} [NormedAddCommGroup E] (X : Set E) : erodedSet X 0 = X := by
  ext x
  simp

end ErosionNormed

section TrajectoriesAndCosts

variable {E U : Type*}

/-- Closed-loop discrete-time state trajectory generated by a stationary policy `π : E → U` under
autonomous dynamics `f : E → U → E`. -/
@[nolint defsWithUnderscore]
def policyRollout (f : E → U → E) (π : E → U) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => f (policyRollout f π x₀ k) (π (policyRollout f π x₀ k))

/-- Definitional recursion for `policyRollout`. -/
theorem policyRollout_def (f : E → U → E) (π : E → U) (x₀ : E) :
    policyRollout f π x₀ = Nat.rec x₀ (fun _ xk ↦ f xk (π xk)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (policyRollout f π x₀ k) (π (policyRollout f π x₀ k)) = _
    rw [ih]

/-- At step `0`, `policyRollout` evaluates to `x₀`. -/
@[simp, grind =]
lemma policyRollout_zero (f : E → U → E) (π : E → U) (x₀ : E) :
    policyRollout f π x₀ 0 = x₀ := by
  rfl

/-- One-step transition of `policyRollout`. -/
@[simp, grind =]
lemma policyRollout_succ (f : E → U → E) (π : E → U) (x₀ : E) (k : ℕ) :
    policyRollout f π x₀ (k + 1) = f (policyRollout f π x₀ k) (π (policyRollout f π x₀ k)) := by
  rfl

/-- Bridge from `policyRollout` to `Dynamics.stateRollout`. -/
theorem policyRollout_eq_stateRollout (f : E → U → E) (π : E → U) (x₀ : E) :
    policyRollout f π x₀ =
      Dynamics.stateRollout (fun _ ↦ f) x₀ (fun k ↦ π (policyRollout f π x₀ k)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [policyRollout_succ, Dynamics.stateRollout_succ, ih]

/-- Infinite-horizon discounted cost-to-go of a stationary policy `π : E → U` in `ℝ`. -/
@[nolint defsWithUnderscore]
def policyCost (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (π : E → U) (x₀ : E) : ℝ :=
  ∑' t : ℕ, γ ^ t * c (policyRollout f π x₀ t) (π (policyRollout f π x₀ t))

/-- Definitional formula for `policyCost`. -/
theorem policyCost_def (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (π : E → U) (x₀ : E) :
    policyCost f c γ π x₀ =
      ∑' t : ℕ, γ ^ t * c (policyRollout f π x₀ t) (π (policyRollout f π x₀ t)) := by
  rfl

/-- One-step Bellman unfolding of `policyCost` when the discounted stage-cost series is summable. -/
theorem policyCost_eq_bellman (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (π : E → U) (x₀ : E)
    (hs : Summable fun t : ℕ ↦ γ ^ t * c (policyRollout f π x₀ t) (π (policyRollout f π x₀ t))) :
    policyCost f c γ π x₀ = c x₀ (π x₀) + γ * policyCost f c γ π (f x₀ (π x₀)) := by
  have hshift : ∀ t : ℕ, policyRollout f π x₀ (t + 1) = policyRollout f π (f x₀ (π x₀)) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [policyRollout_succ, ih, policyRollout_succ]
  rw [policyCost_def, hs.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, policyRollout_zero, hshift, pow_succ', mul_assoc]
  rw [tsum_mul_left, policyCost_def]

/-- Admissibility of a finite-horizon control sequence `u : ℕ → U` for horizon `T ≥ 1` starting
from `x₀`: inputs lie in `U_set` for `t < T` and intermediate states `1 ≤ t < T` lie in `S`. -/
@[nolint defsWithUnderscore]
def IsFiniteAdmissible (f : E → U → E) (S : Set E) (U_set : Set U) (T : ℕ) (x₀ : E)
    (u : ℕ → U) : Prop :=
  1 ≤ T ∧ (∀ t < T, u t ∈ U_set) ∧
    (∀ t, 1 ≤ t → t < T → Dynamics.stateRollout (fun _ ↦ f) x₀ u t ∈ S)

/-- Membership unfolding of `IsFiniteAdmissible`. -/
@[simp, grind =]
lemma isFiniteAdmissible_iff {f : E → U → E} {S : Set E} {U_set : Set U} {T : ℕ} {x₀ : E}
    {u : ℕ → U} :
    IsFiniteAdmissible f S U_set T x₀ u ↔
      1 ≤ T ∧ (∀ t < T, u t ∈ U_set) ∧
        (∀ t, 1 ≤ t → t < T → Dynamics.stateRollout (fun _ ↦ f) x₀ u t ∈ S) := by
  rfl

/-- Admissibility of an infinite-horizon control sequence `u : ℕ → U` starting from `x₀`:
all inputs lie in `U_set` and all future states `t ≥ 1` lie in `S`. -/
@[nolint defsWithUnderscore]
def IsInfAdmissible (f : E → U → E) (S : Set E) (U_set : Set U) (x₀ : E) (u : ℕ → U) : Prop :=
  (∀ t : ℕ, u t ∈ U_set) ∧ (∀ t : ℕ, Dynamics.stateRollout (fun _ ↦ f) x₀ u (t + 1) ∈ S)

/-- Membership unfolding of `IsInfAdmissible`. -/
@[simp, grind =]
lemma isInfAdmissible_iff {f : E → U → E} {S : Set E} {U_set : Set U} {x₀ : E} {u : ℕ → U} :
    IsInfAdmissible f S U_set x₀ u ↔
      (∀ t : ℕ, u t ∈ U_set) ∧ (∀ t : ℕ, Dynamics.stateRollout (fun _ ↦ f) x₀ u (t + 1) ∈ S) := by
  rfl

/-- Finite-horizon discounted trajectory cost in `ℝ≥0∞` (allowing `+∞` terminal cost `F`). -/
@[nolint defsWithUnderscore]
def trajCostFin (f : E → U → E) (c : E → U → ℝ) (F : E → ℝ≥0∞) (γ : ℝ) (T : ℕ) (x₀ : E)
    (u : ℕ → U) : ℝ≥0∞ :=
  (∑ t ∈ Finset.range T,
      ENNReal.ofReal (γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀ u t) (u t))) +
    F (Dynamics.stateRollout (fun _ ↦ f) x₀ u T)

/-- Definitional formula for `trajCostFin`. -/
theorem trajCostFin_def (f : E → U → E) (c : E → U → ℝ) (F : E → ℝ≥0∞) (γ : ℝ) (T : ℕ) (x₀ : E)
    (u : ℕ → U) :
    trajCostFin f c F γ T x₀ u =
      (∑ t ∈ Finset.range T,
          ENNReal.ofReal (γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀ u t) (u t))) +
        F (Dynamics.stateRollout (fun _ ↦ f) x₀ u T) := by
  rfl

/-- Infinite-horizon discounted trajectory cost in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
def trajCostInf (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (x₀ : E) (u : ℕ → U) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀ u t) (u t))

/-- Definitional formula for `trajCostInf`. -/
theorem trajCostInf_def (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (x₀ : E) (u : ℕ → U) :
    trajCostInf f c γ x₀ u =
      ∑' t : ℕ, ENNReal.ofReal (γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀ u t) (u t)) := by
  rfl

/-- Optimal finite-horizon cost-to-go `J(x₀)` for Problem (1) in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
def optCostFin (f : E → U → E) (c : E → U → ℝ) (F : E → ℝ≥0∞) (γ : ℝ) (X : Set E) (U_set : Set U)
    (T : ℕ) (x₀ : E) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ u, IsFiniteAdmissible f X U_set T x₀ u ∧ v = trajCostFin f c F γ T x₀ u}

/-- Definitional formula for `optCostFin`. -/
theorem optCostFin_def (f : E → U → E) (c : E → U → ℝ) (F : E → ℝ≥0∞) (γ : ℝ) (X : Set E)
    (U_set : Set U) (T : ℕ) (x₀ : E) :
    optCostFin f c F γ X U_set T x₀ =
      sInf {v : ℝ≥0∞ | ∃ u, IsFiniteAdmissible f X U_set T x₀ u ∧
        v = trajCostFin f c F γ T x₀ u} := by
  rfl

/-- Optimal infinite-horizon cost-to-go `J(x₀)` for Problem (1) in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
def optCostInf (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (X : Set E) (U_set : Set U)
    (x₀ : E) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ u, IsInfAdmissible f X U_set x₀ u ∧ v = trajCostInf f c γ x₀ u}

/-- Definitional formula for `optCostInf`. -/
theorem optCostInf_def (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (X : Set E) (U_set : Set U)
    (x₀ : E) :
    optCostInf f c γ X U_set x₀ =
      sInf {v : ℝ≥0∞ | ∃ u, IsInfAdmissible f X U_set x₀ u ∧ v = trajCostInf f c γ x₀ u} := by
  rfl

/-- Monotonicity of `optCostFin` under shrinking the state constraint set `S₁ ⊆ S₂`. -/
theorem optCostFin_anti_set (f : E → U → E) (c : E → U → ℝ) (F : E → ℝ≥0∞) (γ : ℝ)
    {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (U_set : Set U) (T : ℕ) (x₀ : E) :
    optCostFin f c F γ S₂ U_set T x₀ ≤ optCostFin f c F γ S₁ U_set T x₀ := by
  rw [optCostFin_def, optCostFin_def]
  refine sInf_le_sInf ?_
  rintro v ⟨u, ⟨hT, hu, hx⟩, rfl⟩
  exact ⟨u, ⟨hT, hu, fun t ht1 ht2 ↦ hS (hx t ht1 ht2)⟩, rfl⟩

/-- Monotonicity of `optCostInf` under shrinking the state constraint set `S₁ ⊆ S₂`. -/
theorem optCostInf_anti_set (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) {S₁ S₂ : Set E}
    (hS : S₁ ⊆ S₂) (U_set : Set U) (x₀ : E) :
    optCostInf f c γ S₂ U_set x₀ ≤ optCostInf f c γ S₁ U_set x₀ := by
  rw [optCostInf_def, optCostInf_def]
  refine sInf_le_sInf ?_
  rintro v ⟨u, ⟨hu, hx⟩, rfl⟩
  exact ⟨u, ⟨hu, fun t ↦ hS (hx t)⟩, rfl⟩

end TrajectoriesAndCosts

section ConservativeCosts

variable {E U : Type*} [SeminormedAddCommGroup E]

/-- Conservative finite-horizon cost-to-go `J(x₀, ε)` for Problem (4) with state constraint
`erodedSet X ε`. -/
@[nolint defsWithUnderscore]
def conservativeCostFin (f : E → U → E) (c : E → U → ℝ) (F : E → ℝ≥0∞) (γ : ℝ) (X : Set E)
    (U_set : Set U) (T : ℕ) (ε : ℝ) (x₀ : E) : ℝ≥0∞ :=
  optCostFin f c F γ (erodedSet X ε) U_set T x₀

/-- Definitional formula for `conservativeCostFin`. -/
theorem conservativeCostFin_def (f : E → U → E) (c : E → U → ℝ) (F : E → ℝ≥0∞) (γ : ℝ) (X : Set E)
    (U_set : Set U) (T : ℕ) (ε : ℝ) (x₀ : E) :
    conservativeCostFin f c F γ X U_set T ε x₀ =
      optCostFin f c F γ (erodedSet X ε) U_set T x₀ := by
  rfl

/-- Conservative infinite-horizon cost-to-go `J(x₀, ε)` for Problem (4) with state constraint
`erodedSet X ε`. -/
@[nolint defsWithUnderscore]
def conservativeCostInf (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (X : Set E) (U_set : Set U)
    (ε : ℝ) (x₀ : E) : ℝ≥0∞ :=
  optCostInf f c γ (erodedSet X ε) U_set x₀

/-- Definitional formula for `conservativeCostInf`. -/
theorem conservativeCostInf_def (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (X : Set E) (U_set : Set U)
    (ε : ℝ) (x₀ : E) :
    conservativeCostInf f c γ X U_set ε x₀ =
      optCostInf f c γ (erodedSet X ε) U_set x₀ := by
  rfl

/-- For `ε ≥ 0`, the original finite-horizon optimal cost never exceeds the conservative cost:
`J_fin(x₀, 0) ≤ J_fin(x₀, ε)`. -/
theorem optCostFin_le_conservativeCostFin (f : E → U → E) (c : E → U → ℝ) (F : E → ℝ≥0∞) (γ : ℝ)
    (X : Set E) (U_set : Set U) (T : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (x₀ : E) :
    optCostFin f c F γ X U_set T x₀ ≤ conservativeCostFin f c F γ X U_set T ε x₀ := by
  rw [conservativeCostFin_def]
  exact optCostFin_anti_set f c F γ (erodedSet_subset X hε) U_set T x₀

/-- For `ε ≥ 0`, the original infinite-horizon optimal cost never exceeds the conservative cost:
`J(x₀, 0) ≤ J(x₀, ε)`. -/
theorem optCostInf_le_conservativeCostInf (f : E → U → E) (c : E → U → ℝ) (γ : ℝ)
    (X : Set E) (U_set : Set U) {ε : ℝ} (hε : 0 ≤ ε) (x₀ : E) :
    optCostInf f c γ X U_set x₀ ≤ conservativeCostInf f c γ X U_set ε x₀ := by
  rw [conservativeCostInf_def]
  exact optCostInf_anti_set f c γ (erodedSet_subset X hε) U_set x₀

end ConservativeCosts

section ConservativeCostsNormed

/-- At `ε = 0` on a normed space, `conservativeCostFin` reduces to `optCostFin`. -/
@[simp]
lemma conservativeCostFin_zero {E U : Type*} [NormedAddCommGroup E] (f : E → U → E)
    (c : E → U → ℝ) (F : E → ℝ≥0∞) (γ : ℝ) (X : Set E) (U_set : Set U) (T : ℕ) (x₀ : E) :
    conservativeCostFin f c F γ X U_set T 0 x₀ = optCostFin f c F γ X U_set T x₀ := by
  simp [conservativeCostFin_def]

/-- At `ε = 0` on a normed space, `conservativeCostInf` reduces to `optCostInf`. -/
@[simp]
lemma conservativeCostInf_zero {E U : Type*} [NormedAddCommGroup E] (f : E → U → E)
    (c : E → U → ℝ) (γ : ℝ) (X : Set E) (U_set : Set U) (x₀ : E) :
    conservativeCostInf f c γ X U_set 0 x₀ = optCostInf f c γ X U_set x₀ := by
  simp [conservativeCostInf_def]

end ConservativeCostsNormed

section BellmanInequality

variable {E U : Type*}

private def consCtrl (u₀ : U) (u_tail : ℕ → U) : ℕ → U
  | 0 => u₀
  | t + 1 => u_tail t

private lemma stateRollout_cons_eq {f : E → U → E} (x₀ : E) (u₀ : U) (u_tail : ℕ → U) (t : ℕ) :
    Dynamics.stateRollout (fun _ ↦ f) x₀ (consCtrl u₀ u_tail) (t + 1) =
      Dynamics.stateRollout (fun _ ↦ f) (f x₀ u₀) u_tail t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Dynamics.stateRollout_succ, ih, Dynamics.stateRollout_succ]
    rfl

private lemma trajCostInf_cons_eq {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (x₀ : E) (u₀ : U) (u_tail : ℕ → U) :
    trajCostInf f c γ x₀ (consCtrl u₀ u_tail) =
      ENNReal.ofReal (c x₀ u₀) +
        ENNReal.ofReal γ * trajCostInf f c γ (f x₀ u₀) u_tail := by
  let g : ℕ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal
    (γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀ (consCtrl u₀ u_tail) t)
      (consCtrl u₀ u_tail t))
  have h0 : ∑' t : ℕ, g t = g 0 + ∑' t : ℕ, g (t + 1) := by
    rw [tsum_eq_add_tsum_ite (f := g) 0]
    congr 1
    have hinj := Function.Injective.tsum_eq Nat.succ_injective
      (f := fun t : ℕ ↦ if t = 0 then (0 : ℝ≥0∞) else g t) fun n hn ↦ by
        cases n with
        | zero => simp at hn
        | succ k => exact ⟨k, rfl⟩
    simp only [Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte] at hinj
    exact (tsum_congr fun b ↦ by split_ifs <;> rfl).trans hinj.symm
  rw [trajCostInf_def]
  change ∑' t : ℕ, g t =
    ENNReal.ofReal (c x₀ u₀) + ENNReal.ofReal γ * trajCostInf f c γ (f x₀ u₀) u_tail
  rw [h0]
  have hg0 : g 0 = ENNReal.ofReal (c x₀ u₀) := by
    simp [g, consCtrl]
  have htail : (∑' t : ℕ, g (t + 1)) = ENNReal.ofReal γ * trajCostInf f c γ (f x₀ u₀) u_tail := by
    rw [trajCostInf_def, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    have hct : consCtrl u₀ u_tail (t + 1) = u_tail t := rfl
    change ENNReal.ofReal (γ ^ (t + 1) *
        c (Dynamics.stateRollout (fun _ ↦ f) x₀ (consCtrl u₀ u_tail) (t + 1))
          (consCtrl u₀ u_tail (t + 1))) = _
    rw [hct, stateRollout_cons_eq, pow_succ', mul_assoc, ENNReal.ofReal_mul hγ]
  rw [hg0, htail]

/-- One-step Bellman optimality inequality for `optCostInf` when `0 < γ`:
for any `u₀ ∈ U_set` with `f x₀ u₀ ∈ S`,
`optCostInf ... x₀ ≤ ENNReal.ofReal (c x₀ u₀) + ENNReal.ofReal γ * optCostInf ... (f x₀ u₀)`. -/
theorem optCostInf_le_bellman {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {S : Set E} {U_set : Set U} {x₀ : E} {u₀ : U} (hu₀ : u₀ ∈ U_set) (hf₀ : f x₀ u₀ ∈ S) :
    optCostInf f c γ S U_set x₀ ≤
      ENNReal.ofReal (c x₀ u₀) + ENNReal.ofReal γ * optCostInf f c γ S U_set (f x₀ u₀) := by
  have hg_ne0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hg_top : ENNReal.ofReal γ ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← tsub_le_iff_left, mul_comm (ENNReal.ofReal γ),
    ← ENNReal.div_le_iff_le_mul (Or.inl hg_ne0) (Or.inl hg_top), optCostInf_def]
  refine le_sInf ?_
  rintro v ⟨u_tail, hu_tail, rfl⟩
  rw [ENNReal.div_le_iff_le_mul (Or.inl hg_ne0) (Or.inl hg_top), tsub_le_iff_left,
    mul_comm _ (ENNReal.ofReal γ)]
  have hadm : IsInfAdmissible f S U_set x₀ (consCtrl u₀ u_tail) := by
    refine ⟨?_, ?_⟩
    · intro t
      cases t with
      | zero => exact hu₀
      | succ t => exact hu_tail.1 t
    · intro t
      rw [stateRollout_cons_eq]
      cases t with
      | zero => exact hf₀
      | succ t => exact hu_tail.2 t
  have hs : optCostInf f c γ S U_set x₀ ≤ trajCostInf f c γ x₀ (consCtrl u₀ u_tail) := by
    rw [optCostInf_def]
    exact sInf_le ⟨consCtrl u₀ u_tail, hadm, rfl⟩
  rw [← optCostInf_def]
  exact hs.trans_eq (trajCostInf_cons_eq hγ.le x₀ u₀ u_tail)

end BellmanInequality

section SimpleAssumptions

variable {E U : Type*}

/-- **Stationary Bellman relation** (`assn:stationarity` and `eq:bellman`, `main.tex:192-199`):
a stationary policy `πStar : E → U` maps `X` into `U_set`, keeps transitions inside target set
`S`, and satisfies `J x = c x (πStar x) + γ * J (f x (πStar x))` for all `x ∈ X`. -/
@[nolint defsWithUnderscore]
def IsStationaryBellman (f : E → U → E) (c : E → U → ℝ) (γ : ℝ) (X S : Set E) (U_set : Set U)
    (J : E → ℝ) (πStar : E → U) : Prop :=
  ∀ x ∈ X, πStar x ∈ U_set ∧ f x (πStar x) ∈ S ∧
    J x = c x (πStar x) + γ * J (f x (πStar x))

/-- Unfolding of `IsStationaryBellman`. -/
@[simp, grind =]
lemma isStationaryBellman_iff {f : E → U → E} {c : E → U → ℝ} {γ : ℝ} {X S : Set E}
    {U_set : Set U} {J : E → ℝ} {πStar : E → U} :
    IsStationaryBellman f c γ X S U_set J πStar ↔
      ∀ x ∈ X, πStar x ∈ U_set ∧ f x (πStar x) ∈ S ∧
        J x = c x (πStar x) + γ * J (f x (πStar x)) := by
  rfl

/-- **Perturbation Lipschitz bound in `ε`** (`assn:J-lip-1`, `main.tex:245-248`):
`0 < L` and `J_ε x₀ - J_0 x₀ ≤ L * ε` for all `x₀ ∈ X`. -/
@[nolint defsWithUnderscore]
def IsPerturbLipschitz (J_ε J_0 : E → ℝ) (X : Set E) (ε L : ℝ) : Prop :=
  0 < L ∧ ∀ x₀ ∈ X, J_ε x₀ - J_0 x₀ ≤ L * ε

/-- Unfolding of `IsPerturbLipschitz`. -/
@[simp, grind =]
lemma isPerturbLipschitz_iff {J_ε J_0 : E → ℝ} {X : Set E} {ε L : ℝ} :
    IsPerturbLipschitz J_ε J_0 X ε L ↔ 0 < L ∧ ∀ x₀ ∈ X, J_ε x₀ - J_0 x₀ ≤ L * ε := by
  rfl

end SimpleAssumptions

section ShrunkAssumption

variable {E U : Type*} [SeminormedAddCommGroup E]

/-- **Feasibility of the shrunk problem** (`assn:shrunk-feasible`, `main.tex:236-238`):
`0 < ε` and for every `x₀ ∈ X`, there exists an infinite-horizon conservative-admissible control
sequence keeping future states in `erodedSet X ε`. -/
@[nolint defsWithUnderscore]
def IsShrunkFeasible (f : E → U → E) (X : Set E) (U_set : Set U) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ x₀ ∈ X, ∃ u : ℕ → U, IsInfAdmissible f (erodedSet X ε) U_set x₀ u

/-- Unfolding of `IsShrunkFeasible`. -/
@[simp, grind =]
lemma isShrunkFeasible_iff {f : E → U → E} {X : Set E} {U_set : Set U} {ε : ℝ} :
    IsShrunkFeasible f X U_set ε ↔
      0 < ε ∧ ∀ x₀ ∈ X, ∃ u : ℕ → U, IsInfAdmissible f (erodedSet X ε) U_set x₀ u := by
  rfl

end ShrunkAssumption

section ValueLipschitzAssumption

variable {E : Type*} [NormedAddCommGroup E]

/-- **Lipschitz continuity of the conservative cost-to-go in `x`** (`assn:J-lip-2`,
`main.tex:250-253`): `0 < L_J` and `J_ε x₀ - J_ε x₀' ≤ L_J * ‖x₀ - x₀'‖` for all `x₀, x₀' ∈ X`. -/
@[nolint defsWithUnderscore]
def IsValueLipschitz (J_ε : E → ℝ) (X : Set E) (L_J : ℝ) : Prop :=
  0 < L_J ∧ ∀ x₀ ∈ X, ∀ x₀' ∈ X, J_ε x₀ - J_ε x₀' ≤ L_J * ‖x₀ - x₀'‖

/-- Unfolding of `IsValueLipschitz`. -/
@[simp, grind =]
lemma isValueLipschitz_iff {J_ε : E → ℝ} {X : Set E} {L_J : ℝ} :
    IsValueLipschitz J_ε X L_J ↔
      0 < L_J ∧ ∀ x₀ ∈ X, ∀ x₀' ∈ X, J_ε x₀ - J_ε x₀' ≤ L_J * ‖x₀ - x₀'‖ := by
  rfl

/-- Symmetric norm bound from `IsValueLipschitz`: `|J_ε x₀ - J_ε x₀'| ≤ L_J * ‖x₀ - x₀'‖`. -/
theorem IsValueLipschitz.abs_sub_le {J_ε : E → ℝ} {X : Set E} {L_J : ℝ}
    (hJ : IsValueLipschitz J_ε X L_J) {x₀ x₀' : E} (hx : x₀ ∈ X) (hx' : x₀' ∈ X) :
    |J_ε x₀ - J_ε x₀'| ≤ L_J * ‖x₀ - x₀'‖ := by
  rw [abs_sub_le_iff]
  exact ⟨hJ.2 x₀ hx x₀' hx', by rw [norm_sub_rev]; exact hJ.2 x₀' hx' x₀ hx⟩

end ValueLipschitzAssumption

section AssumptionsAndTrajectoryBounds

variable {E U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U]

/-- **Equilibrium at the origin** (`main.tex:175`): `0 ∈ X`, `0 ∈ U_set`, and `f 0 0 = 0`. -/
@[nolint defsWithUnderscore]
def IsEquilibriumOrigin (f : E → U → E) (X : Set E) (U_set : Set U) : Prop :=
  (0 : E) ∈ X ∧ (0 : U) ∈ U_set ∧ f 0 0 = 0

/-- Membership unfolding of `IsEquilibriumOrigin`. -/
@[simp, grind =]
lemma isEquilibriumOrigin_iff {f : E → U → E} {X : Set E} {U_set : Set U} :
    IsEquilibriumOrigin f X U_set ↔ (0 : E) ∈ X ∧ (0 : U) ∈ U_set ∧ f 0 0 = 0 := by
  rfl

/-- **Lipschitz dynamics assumption** (`assn:lipschitz-dynamics`, `main.tex:181-190`):
`0 ≤ L_f`, `0 ≤ L_u`, and `‖f x u - f x' u'‖ ≤ L_f * ‖x - x'‖ + L_u * ‖u - u'‖` on `X × U_set`. -/
@[nolint defsWithUnderscore]
def IsLipschitzDynamics (f : E → U → E) (X : Set E) (U_set : Set U) (L_f L_u : ℝ) : Prop :=
  0 ≤ L_f ∧ 0 ≤ L_u ∧
    ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, ∀ u' ∈ U_set,
      ‖f x u - f x' u'‖ ≤ L_f * ‖x - x'‖ + L_u * ‖u - u'‖

/-- Membership unfolding of `IsLipschitzDynamics`. -/
@[simp, grind =]
lemma isLipschitzDynamics_iff {f : E → U → E} {X : Set E} {U_set : Set U} {L_f L_u : ℝ} :
    IsLipschitzDynamics f X U_set L_f L_u ↔
      0 ≤ L_f ∧ 0 ≤ L_u ∧
        ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, ∀ u' ∈ U_set,
          ‖f x u - f x' u'‖ ≤ L_f * ‖x - x'‖ + L_u * ‖u - u'‖ := by
  rfl

/-- **Eq. (9) (`eq:bound-dist-to-origin`, `main.tex:699-701`)**:
for all `x ∈ X` and `u ∈ U_set`, `‖f x u‖ ≤ L_f * ‖x‖ + L_u * ‖u‖`. -/
theorem norm_dynamics_le {f : E → U → E} {X : Set E} {U_set : Set U} {L_f L_u : ℝ}
    (heq : IsEquilibriumOrigin f X U_set) (hlip : IsLipschitzDynamics f X U_set L_f L_u)
    {x : E} (hx : x ∈ X) {u : U} (hu : u ∈ U_set) :
    ‖f x u‖ ≤ L_f * ‖x‖ + L_u * ‖u‖ := by
  have h := hlip.2.2 x hx 0 heq.1 u hu 0 heq.2.1
  simpa [heq.2.2] using h

/-- **Trajectory perturbation bound (`eq:bread-and-butter`, `main.tex:734-736`)**:
for trajectories staying in `X` with controls in `U_set` up to step `t`,
`‖x_t - x'_t‖ ≤ L_f ^ t * ‖x₀ - x₀'‖ + L_u * ∑ l ∈ range t, L_f ^ (t - 1 - l) * ‖u l - u' l‖`.
(Corrects the typo `L_f^k` to `L_f^t` in `main.tex:735`.) -/
theorem norm_stateRollout_sub_le {f : E → U → E} {X : Set E} {U_set : Set U} {L_f L_u : ℝ}
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) {x₀ x₀' : E} {u u' : ℕ → U} (t : ℕ)
    (hx : ∀ s < t, Dynamics.stateRollout (fun _ ↦ f) x₀ u s ∈ X)
    (hx' : ∀ s < t, Dynamics.stateRollout (fun _ ↦ f) x₀' u' s ∈ X)
    (hu : ∀ s < t, u s ∈ U_set) (hu' : ∀ s < t, u' s ∈ U_set) :
    ‖Dynamics.stateRollout (fun _ ↦ f) x₀ u t -
        Dynamics.stateRollout (fun _ ↦ f) x₀' u' t‖ ≤
      L_f ^ t * ‖x₀ - x₀'‖ +
        L_u * ∑ l ∈ Finset.range t, L_f ^ (t - 1 - l) * ‖u l - u' l‖ := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hx_lt : ∀ s < t, Dynamics.stateRollout (fun _ ↦ f) x₀ u s ∈ X :=
      fun s hs ↦ hx s (Nat.lt_succ_of_lt hs)
    have hx'_lt : ∀ s < t, Dynamics.stateRollout (fun _ ↦ f) x₀' u' s ∈ X :=
      fun s hs ↦ hx' s (Nat.lt_succ_of_lt hs)
    have hu_lt : ∀ s < t, u s ∈ U_set := fun s hs ↦ hu s (Nat.lt_succ_of_lt hs)
    have hu'_lt : ∀ s < t, u' s ∈ U_set := fun s hs ↦ hu' s (Nat.lt_succ_of_lt hs)
    have ih_t := ih hx_lt hx'_lt hu_lt hu'_lt
    have hstep := hlip.2.2
      (Dynamics.stateRollout (fun _ ↦ f) x₀ u t) (hx t (Nat.lt_succ_self t))
      (Dynamics.stateRollout (fun _ ↦ f) x₀' u' t) (hx' t (Nat.lt_succ_self t))
      (u t) (hu t (Nat.lt_succ_self t))
      (u' t) (hu' t (Nat.lt_succ_self t))
    simp only [Dynamics.stateRollout_succ]
    have hmul : L_f * ‖Dynamics.stateRollout (fun _ ↦ f) x₀ u t -
        Dynamics.stateRollout (fun _ ↦ f) x₀' u' t‖ ≤
        L_f ^ (t + 1) * ‖x₀ - x₀'‖ +
          L_u * ∑ l ∈ Finset.range t, L_f ^ (t - l) * ‖u l - u' l‖ := by
      have h1 := mul_le_mul_of_nonneg_left ih_t hlip.1
      have hsum : L_f * (L_u * ∑ l ∈ Finset.range t, L_f ^ (t - 1 - l) * ‖u l - u' l‖) =
          L_u * ∑ l ∈ Finset.range t, L_f ^ (t - l) * ‖u l - u' l‖ := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlt : l < t := Finset.mem_range.mp hl
        have hsub : t - l = (t - 1 - l) + 1 := by omega
        rw [hsub, pow_succ', mul_assoc]
      calc
        L_f * ‖Dynamics.stateRollout (fun _ ↦ f) x₀ u t -
            Dynamics.stateRollout (fun _ ↦ f) x₀' u' t‖
            ≤ L_f * (L_f ^ t * ‖x₀ - x₀'‖ +
                L_u * ∑ l ∈ Finset.range t, L_f ^ (t - 1 - l) * ‖u l - u' l‖) := h1
        _ = L_f ^ (t + 1) * ‖x₀ - x₀'‖ +
              L_u * ∑ l ∈ Finset.range t, L_f ^ (t - l) * ‖u l - u' l‖ := by
          rw [mul_add, ← mul_assoc, ← pow_succ', hsum]
    have hsplit : ∑ l ∈ Finset.range (t + 1), L_f ^ (t - l) * ‖u l - u' l‖ =
        (∑ l ∈ Finset.range t, L_f ^ (t - l) * ‖u l - u' l‖) + ‖u t - u' t‖ := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hsum_congr : ∑ l ∈ Finset.range (t + 1), L_f ^ (t + 1 - 1 - l) * ‖u l - u' l‖ =
        ∑ l ∈ Finset.range (t + 1), L_f ^ (t - l) * ‖u l - u' l‖ := by
      simp only [Nat.add_sub_cancel]
    rw [hsum_congr, hsplit, mul_add]
    linarith [hstep, hmul]

/-- One-step specialization (`main.tex:738-740`) under the same control `u`:
`‖f x₀ u - f x₀' u‖ ≤ L_f * ‖x₀ - x₀'‖`. -/
theorem norm_dynamics_sub_same_control_le {f : E → U → E} {X : Set E} {U_set : Set U}
    {L_f L_u : ℝ} (hlip : IsLipschitzDynamics f X U_set L_f L_u) {x₀ x₀' : E} (hx₀ : x₀ ∈ X)
    (hx₀' : x₀' ∈ X) {u : U} (hu : u ∈ U_set) :
    ‖f x₀ u - f x₀' u‖ ≤ L_f * ‖x₀ - x₀'‖ := by
  have h := hlip.2.2 x₀ hx₀ x₀' hx₀' u hu u hu
  simpa using h

/-- **Repaired Proposition 1 (`main.tex:265-270`)**:
In the forward-invariant regime where every state in `X` mapped under any control in `U_set`
remains in `erodedSet X ε` (so any control sequence admissible from `x₀'` remains admissible from
`x₀`), if `c` is `L_c`-Lipschitz in `x` (`0 < L_c`), `0 ≤ γ`, and `γ * max L_f L_u < 1`, then
`conservativeCostInf` (when finite on `X`) is `L_J`-Lipschitz with
`L_J = L_c / (1 - γ * max L_f L_u)`. -/
theorem conservativeCostInf_lipschitz_of_invariant {f : E → U → E} {c : E → U → ℝ} {γ : ℝ}
    {X : Set E} {U_set : Set U} {ε L_f L_u L_c : ℝ} (hε : 0 ≤ ε)
    (hγ₀ : 0 ≤ γ) (hlip : IsLipschitzDynamics f X U_set L_f L_u)
    (hinv : ∀ x ∈ X, ∀ u ∈ U_set, f x u ∈ erodedSet X ε)
    (hLc_pos : 0 < L_c)
    (hc_lip : ∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, |c x u - c x' u| ≤ L_c * ‖x - x'‖)
    (hcontract : γ * max L_f L_u < 1)
    (hfin : ∀ x ∈ X, conservativeCostInf f c γ X U_set ε x ≠ ⊤) :
    IsValueLipschitz (fun x ↦ (conservativeCostInf f c γ X U_set ε x).toReal) X
      (L_c / (1 - γ * max L_f L_u)) := by
  let L_J := L_c / (1 - γ * max L_f L_u)
  have hLf_nn : 0 ≤ L_f := hlip.1
  have hL_lt : γ * L_f < 1 :=
    (mul_le_mul_of_nonneg_left (le_max_left L_f L_u) hγ₀).trans_lt hcontract
  have hdenom_max : 0 < 1 - γ * max L_f L_u := sub_pos.mpr hcontract
  have hdenom_f : 0 < 1 - γ * L_f := sub_pos.mpr hL_lt
  have hLJ_pos : 0 < L_J := div_pos hLc_pos hdenom_max
  refine ⟨hLJ_pos, fun x₀ hx₀ x₀' hx₀' ↦ ?_⟩
  have hle_f : (conservativeCostInf f c γ X U_set ε x₀).toReal -
      (conservativeCostInf f c γ X U_set ε x₀').toReal ≤
      (L_c / (1 - γ * L_f)) * ‖x₀ - x₀'‖ := by
    let bound := ENNReal.ofReal ((L_c / (1 - γ * L_f)) * ‖x₀ - x₀'‖)
    have h_enn : conservativeCostInf f c γ X U_set ε x₀ ≤
        conservativeCostInf f c γ X U_set ε x₀' + bound := by
      rw [← tsub_le_iff_right, conservativeCostInf_def, optCostInf_def]
      refine le_sInf ?_
      rintro v ⟨u', hu', rfl⟩
      rw [tsub_le_iff_right]
      have h_adm : IsInfAdmissible f (erodedSet X ε) U_set x₀ u' := by
        refine ⟨hu'.1, fun t ↦ ?_⟩
        have hprev : Dynamics.stateRollout (fun _ ↦ f) x₀ u' t ∈ X := by
          induction t with
          | zero => exact hx₀
          | succ t ih => exact erodedSet_subset X hε (hinv _ ih _ (hu'.1 t))
        exact hinv _ hprev _ (hu'.1 t)
      have hx_in : ∀ t, Dynamics.stateRollout (fun _ ↦ f) x₀ u' t ∈ X := by
        intro t
        cases t with
        | zero => exact hx₀
        | succ t => exact erodedSet_subset X hε (h_adm.2 t)
      have hx'_in : ∀ t, Dynamics.stateRollout (fun _ ↦ f) x₀' u' t ∈ X := by
        intro t
        cases t with
        | zero => exact hx₀'
        | succ t => exact erodedSet_subset X hε (hu'.2 t)
      have hterm : ∀ t : ℕ,
          ENNReal.ofReal (γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀ u' t) (u' t)) ≤
            ENNReal.ofReal (γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀' u' t) (u' t)) +
              ENNReal.ofReal ((γ * L_f) ^ t * (L_c * ‖x₀ - x₀'‖)) := by
        intro t
        have htail_nn : 0 ≤ (γ * L_f) ^ t * (L_c * ‖x₀ - x₀'‖) :=
          mul_nonneg (pow_nonneg (mul_nonneg hγ₀ hLf_nn) t) (mul_nonneg hLc_pos.le (norm_nonneg _))
        have hroll : ‖Dynamics.stateRollout (fun _ ↦ f) x₀ u' t -
            Dynamics.stateRollout (fun _ ↦ f) x₀' u' t‖ ≤ L_f ^ t * ‖x₀ - x₀'‖ := by
          have h := norm_stateRollout_sub_le hlip t (fun s _ ↦ hx_in s) (fun s _ ↦ hx'_in s)
            (fun s _ ↦ hu'.1 s) (fun s _ ↦ hu'.1 s)
          simpa using h
        have hcdiff := hc_lip _ (hx_in t) _ (hx'_in t) (u' t) (hu'.1 t)
        have hcle : γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀ u' t) (u' t) ≤
            γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀' u' t) (u' t) +
              (γ * L_f) ^ t * (L_c * ‖x₀ - x₀'‖) := by
          have h2 := (le_abs_self _).trans hcdiff
          have h3 : c (Dynamics.stateRollout (fun _ ↦ f) x₀ u' t) (u' t) ≤
              c (Dynamics.stateRollout (fun _ ↦ f) x₀' u' t) (u' t) +
                L_c * (L_f ^ t * ‖x₀ - x₀'‖) := by
            nlinarith [mul_le_mul_of_nonneg_left hroll hLc_pos.le]
          calc
            γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀ u' t) (u' t)
                ≤ γ ^ t * (c (Dynamics.stateRollout (fun _ ↦ f) x₀' u' t) (u' t) +
                    L_c * (L_f ^ t * ‖x₀ - x₀'‖)) :=
                  mul_le_mul_of_nonneg_left h3 (pow_nonneg hγ₀ t)
            _ = γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀' u' t) (u' t) +
                  (γ * L_f) ^ t * (L_c * ‖x₀ - x₀'‖) := by
              rw [mul_add, mul_pow]
              ring
        by_cases hct : 0 ≤ γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀' u' t) (u' t)
        · rw [← ENNReal.ofReal_add hct htail_nn]
          exact ENNReal.ofReal_le_ofReal hcle
        · have hcneg : γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀' u' t) (u' t) ≤ 0 :=
            le_of_not_ge hct
          calc
            ENNReal.ofReal (γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀ u' t) (u' t))
                ≤ ENNReal.ofReal ((γ * L_f) ^ t * (L_c * ‖x₀ - x₀'‖)) :=
                  ENNReal.ofReal_le_ofReal (by linarith)
            _ ≤ ENNReal.ofReal
                  (γ ^ t * c (Dynamics.stateRollout (fun _ ↦ f) x₀' u' t) (u' t)) +
                  ENNReal.ofReal ((γ * L_f) ^ t * (L_c * ‖x₀ - x₀'‖)) := le_add_self
      have htsum_geom :
          ∑' t : ℕ, ENNReal.ofReal ((γ * L_f) ^ t * (L_c * ‖x₀ - x₀'‖)) = bound := by
        have hsum_real : Summable fun t : ℕ ↦ (γ * L_f) ^ t * (L_c * ‖x₀ - x₀'‖) :=
          (summable_geometric_of_lt_one (mul_nonneg hγ₀ hLf_nn) hL_lt).mul_right _
        have hnn : ∀ t : ℕ, 0 ≤ (γ * L_f) ^ t * (L_c * ‖x₀ - x₀'‖) := fun t ↦
          mul_nonneg (pow_nonneg (mul_nonneg hγ₀ hLf_nn) t) (mul_nonneg hLc_pos.le (norm_nonneg _))
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_real,
          tsum_mul_right, tsum_geometric_of_lt_one (mul_nonneg hγ₀ hLf_nn) hL_lt]
        have heq : (1 - γ * L_f)⁻¹ * (L_c * ‖x₀ - x₀'‖) =
            (L_c / (1 - γ * L_f)) * ‖x₀ - x₀'‖ := by
          rw [div_eq_mul_inv]
          ring
        rw [heq]
      have hcost_le : trajCostInf f c γ x₀ u' ≤ trajCostInf f c γ x₀' u' + bound := by
        rw [trajCostInf_def, trajCostInf_def, ← htsum_geom, ← tsum_add]
        exact tsum_le_tsum hterm
      have hs : conservativeCostInf f c γ X U_set ε x₀ ≤ trajCostInf f c γ x₀ u' := by
        rw [conservativeCostInf_def, optCostInf_def]
        exact sInf_le ⟨u', h_adm, rfl⟩
      exact hs.trans hcost_le
    have h_real : (conservativeCostInf f c γ X U_set ε x₀).toReal ≤
        (conservativeCostInf f c γ X U_set ε x₀').toReal +
          (L_c / (1 - γ * L_f)) * ‖x₀ - x₀'‖ := by
      have hb_nn : 0 ≤ (L_c / (1 - γ * L_f)) * ‖x₀ - x₀'‖ :=
        mul_nonneg (div_nonneg hLc_pos.le hdenom_f.le) (norm_nonneg _)
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin x₀' hx₀', ENNReal.ofReal_ne_top⟩)
        h_enn
      rw [ENNReal.toReal_add (hfin x₀' hx₀') ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hb_nn] at h1
      exact h1
    linarith
  have hmono : L_c / (1 - γ * L_f) ≤ L_J := by
    refine div_le_div_of_nonneg_left hLc_pos.le hdenom_max ?_
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left L_f L_u) hγ₀) 1
  exact hle_f.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _))

end AssumptionsAndTrajectoryBounds

end Papers.arxiv_2511_13588
