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

public import PaperLib.Geometry.Euclidean.DirectionalCone
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2511_13588.ProblemSetup

import Mathlib.Tactic.Linarith

/-!
# Nonparametric Policy, Local Feasibility Radii, and Recursive Feasibility

Formalizes Section 4 (through Proposition 3) and Appendices A.1 and B.1 of
*Data-driven Acceleration of MPC with Guarantees* (`arXiv:2511.13588v2`).

## Main declarations

- `Papers.arxiv_2511_13588.IsDatasetConsistent`: offline conservative dataset specification
  (`eq:dataset`).
- `Papers.arxiv_2511_13588.nonparamIndex`,
  `Papers.arxiv_2511_13588.nonparamPolicy`: regularized nonparametric lookup policy (`def:npp`).
- `Papers.arxiv_2511_13588.nearestNeighborIndex`,
  `Papers.arxiv_2511_13588.nearestNeighborPolicy`: pure 1-nearest-neighbor lookup policy.
- `Papers.arxiv_2511_13588.IsOneStepFeasible`,
  `Papers.arxiv_2511_13588.IsOneStepFeasibleConservative`,
  `Papers.arxiv_2511_13588.IsRecursivelyFeasible`: feasibility predicates (`dfn:7`).
- `Papers.arxiv_2511_13588.localFeasibilityRadius`,
  `Papers.arxiv_2511_13588.eps_div_le_localFeasibilityRadius`,
  `Papers.arxiv_2511_13588.oneStepFeasible_of_mem_closedBall_localFeasibilityRadius`:
  local feasibility radius certificate (`prop:local-feasibility`, `eq:feasibility-radius`).
- `Papers.arxiv_2511_13588.feasibleSetRadius`,
  `Papers.arxiv_2511_13588.oneStepFeasibilityRadiusByState`,
  `Papers.arxiv_2511_13588.oneStepFeasibilityRadiusBySucc`:
  inscribed-ball feasibility radii (Appendix B.1, `proof:one-step-feasibility`).
- `Papers.arxiv_2511_13588.recursivelyFeasible_nearestNeighbor_of_cover`,
  `Papers.arxiv_2511_13588.recursivelyFeasible_nonparamPolicy_of_cover`,
  `Papers.arxiv_2511_13588.recursivelyFeasible_nonparamPolicy_of_selected`:
  repaired recursive feasibility theorems (`prop:recursive-feasibility`).

## Source correspondence

- Eq. (5) (`eq:dataset`, `main.tex:279-281`): `IsDatasetConsistent`.
- Definition 1 (`def:npp`, `main.tex:285-289`): `nonparamIndex`, `nonparamPolicy`.
- Definition 2 (`dfn:7`, `main.tex:306-309`): `IsOneStepFeasible`, `IsOneStepFeasibleConservative`,
  `IsRecursivelyFeasible`.
- Proposition 2 & Eq. (6) (`prop:local-feasibility`, `eq:feasibility-radius`, `main.tex:311-317`):
  `localFeasibilityRadius`, `eps_div_le_localFeasibilityRadius`,
  `oneStepFeasible_of_mem_closedBall_localFeasibilityRadius`.
- Proposition 3 (`prop:recursive-feasibility`, `main.tex:319-326`):
  `recursivelyFeasible_nearestNeighbor_of_cover`,
  `recursivelyFeasible_nonparamPolicy_of_cover`,
  `recursivelyFeasible_nonparamPolicy_of_selected`.
- Appendix B.1 (`proof:one-step-feasibility`, `main.tex:789-837`):
  `feasibleSetRadius`, `oneStepFeasibilityRadiusByState`, `oneStepFeasibilityRadiusBySucc`,
  `oneStepFeasible_of_mem_closedBall_radiusByState`,
  `oneStepFeasible_of_mem_closedBall_radiusBySucc`,
  `oneStepFeasibilityRadiusBySucc_le_localFeasibilityRadius`.

## Formalization notes

Proposition 3 (`main.tex:319-326`) as stated does not hold for the regularized policy
`nonparamPolicy` without tightening the covering radius by `(lam - L_J) / (lam + L_J)` (or
verifying selection inside each cell); the unnumbered one-step feasibility list in Appendix B.1
(`main.tex:797-806`) omits `∩ X` in the statement though its proof (`main.tex:815`) assumes
`x₀ ∈ X`. See `README.md#formalization-notes` and `SelectionCoverErratum.lean`.
-/

public section

noncomputable section

open scoped NNReal

namespace Papers.arxiv_2511_13588

section DatasetAndPolicy

variable {E U : Type*}

/-- Offline conservative dataset consistency (`eq:dataset`, `main.tex:280`):
each entry `(xD i, uD i, jD i)` satisfies `xD i ∈ X`, `uD i ∈ U_set`, conservative transition
`f (xD i) (uD i) ∈ erodedSet X ε`, `jD i = J_ε (xD i)`, and the conservative Bellman equation. -/
@[nolint defsWithUnderscore]
def IsDatasetConsistent [SeminormedAddCommGroup E] (f : E → U → E) (c : E → U → ℝ) (γ : ℝ)
    (X : Set E) (U_set : Set U) (ε : ℝ) (J_ε : E → ℝ) {N : ℕ}
    (xD : Fin N → E) (uD : Fin N → U) (jD : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, xD i ∈ X ∧ uD i ∈ U_set ∧ f (xD i) (uD i) ∈ erodedSet X ε ∧
    jD i = J_ε (xD i) ∧ jD i = c (xD i) (uD i) + γ * J_ε (f (xD i) (uD i))

/-- Unfolding of `IsDatasetConsistent`. -/
@[simp, grind =]
lemma isDatasetConsistent_iff [SeminormedAddCommGroup E] {f : E → U → E} {c : E → U → ℝ} {γ : ℝ}
    {X : Set E} {U_set : Set U} {ε : ℝ} {J_ε : E → ℝ} {N : ℕ}
    {xD : Fin N → E} {uD : Fin N → U} {jD : Fin N → ℝ} :
    IsDatasetConsistent f c γ X U_set ε J_ε xD uD jD ↔
      ∀ i : Fin N, xD i ∈ X ∧ uD i ∈ U_set ∧ f (xD i) (uD i) ∈ erodedSet X ε ∧
        jD i = J_ε (xD i) ∧ jD i = c (xD i) (uD i) + γ * J_ε (f (xD i) (uD i)) := by
  rfl

/-- Minimizing index $\iota \in \mathrm{argmin}_{i} \{ \mathbf{J}_i + \lambda \|x - x_i\| \}$
for the nonparametric policy (`def:npp`, `main.tex:287`). -/
@[nolint defsWithUnderscore]
def nonparamIndex [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] (xD : Fin N → E) (jD : Fin N → ℝ)
    (lam : ℝ) (x : E) : Fin N :=
  Classical.choose
    (Finset.univ.exists_min_image (fun i : Fin N ↦ jD i + lam * ‖x - xD i‖) Finset.univ_nonempty)

/-- Definitional minimality property of `nonparamIndex`. -/
theorem nonparamIndex_le [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] (xD : Fin N → E)
    (jD : Fin N → ℝ) (lam : ℝ) (x : E) (k : Fin N) :
    jD (nonparamIndex xD jD lam x) + lam * ‖x - xD (nonparamIndex xD jD lam x)‖ ≤
      jD k + lam * ‖x - xD k‖ := by
  have h := (Classical.choose_spec
    (Finset.univ.exists_min_image (fun i : Fin N ↦ jD i + lam * ‖x - xD i‖)
      Finset.univ_nonempty)).2
  exact h k (Finset.mem_univ k)

/-- **Nonparametric policy** (`def:npp`, `main.tex:285-289`):
$\pi_{\mathcal{D}}(x) = u_\iota$ where
$\iota = \mathrm{argmin}_i \{\mathbf{J}_i + \lambda \|x - x_i\|\}$. -/
@[nolint defsWithUnderscore]
def nonparamPolicy [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] (xD : Fin N → E)
    (uD : Fin N → U) (jD : Fin N → ℝ) (lam : ℝ) (x : E) : U :=
  uD (nonparamIndex xD jD lam x)

/-- Definitional formula for `nonparamPolicy`. -/
theorem nonparamPolicy_def [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] (xD : Fin N → E)
    (uD : Fin N → U) (jD : Fin N → ℝ) (lam : ℝ) (x : E) :
    nonparamPolicy xD uD jD lam x = uD (nonparamIndex xD jD lam x) := by
  rfl

/-- Every output of `nonparamPolicy` belongs to the dataset control range, hence to `U_set`
whenever `∀ i, uD i ∈ U_set`. -/
theorem nonparamPolicy_mem [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] {xD : Fin N → E}
    {uD : Fin N → U} {U_set : Set U} (hu : ∀ i, uD i ∈ U_set) (jD : Fin N → ℝ) (lam : ℝ)
    (x : E) :
    nonparamPolicy xD uD jD lam x ∈ U_set := by
  rw [nonparamPolicy_def]
  exact hu _

/-- Pure 1-nearest-neighbor index minimizing `‖x - xD i‖`. -/
@[nolint defsWithUnderscore]
def nearestNeighborIndex [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] (xD : Fin N → E)
    (x : E) : Fin N :=
  nonparamIndex xD 0 1 x

/-- Definitional formula for `nearestNeighborIndex`. -/
theorem nearestNeighborIndex_def [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] (xD : Fin N → E)
    (x : E) :
    nearestNeighborIndex xD x = nonparamIndex xD 0 1 x := by
  rfl

/-- Minimality of `nearestNeighborIndex`. -/
theorem nearestNeighborIndex_le [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] (xD : Fin N → E)
    (x : E) (k : Fin N) :
    ‖x - xD (nearestNeighborIndex xD x)‖ ≤ ‖x - xD k‖ := by
  rw [nearestNeighborIndex_def]
  have h := nonparamIndex_le xD 0 1 x k
  simpa using h

/-- Pure 1-nearest-neighbor policy returning `uD (nearestNeighborIndex xD x)`. -/
@[nolint defsWithUnderscore]
def nearestNeighborPolicy [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] (xD : Fin N → E)
    (uD : Fin N → U) (x : E) : U :=
  uD (nearestNeighborIndex xD x)

/-- Definitional formula for `nearestNeighborPolicy`. -/
theorem nearestNeighborPolicy_def [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] (xD : Fin N → E)
    (uD : Fin N → U) (x : E) :
    nearestNeighborPolicy xD uD x = uD (nearestNeighborIndex xD x) := by
  rfl

end DatasetAndPolicy

section FeasibilityPredicates

variable {E U : Type*}

/-- **One-step feasibility** (`dfn:7`, `main.tex:306-309`) w.r.t. Problem (1):
`x ∈ X`, `u ∈ U_set`, and `f x u ∈ X`. -/
@[nolint defsWithUnderscore]
def IsOneStepFeasible (f : E → U → E) (X : Set E) (U_set : Set U) (x : E) (u : U) : Prop :=
  x ∈ X ∧ u ∈ U_set ∧ f x u ∈ X

/-- Unfolding of `IsOneStepFeasible`. -/
@[simp, grind =]
lemma isOneStepFeasible_iff {f : E → U → E} {X : Set E} {U_set : Set U} {x : E} {u : U} :
    IsOneStepFeasible f X U_set x u ↔ x ∈ X ∧ u ∈ U_set ∧ f x u ∈ X := by
  rfl

/-- **Conservative one-step feasibility** (`dfn:7`, `main.tex:306-309`) w.r.t. Problem (4):
`x ∈ X`, `u ∈ U_set`, and `f x u ∈ erodedSet X ε`. -/
@[nolint defsWithUnderscore]
def IsOneStepFeasibleConservative [SeminormedAddCommGroup E] (f : E → U → E) (X : Set E)
    (U_set : Set U) (ε : ℝ) (x : E) (u : U) : Prop :=
  x ∈ X ∧ u ∈ U_set ∧ f x u ∈ erodedSet X ε

/-- Unfolding of `IsOneStepFeasibleConservative`. -/
@[simp, grind =]
lemma isOneStepFeasibleConservative_iff [SeminormedAddCommGroup E] {f : E → U → E} {X : Set E}
    {U_set : Set U} {ε : ℝ} {x : E} {u : U} :
    IsOneStepFeasibleConservative f X U_set ε x u ↔
      x ∈ X ∧ u ∈ U_set ∧ f x u ∈ erodedSet X ε := by
  rfl

/-- **Recursive feasibility** of a stationary policy `π` over `X`:
every state `x ∈ X` satisfies `IsOneStepFeasible f X U_set x (π x)`. -/
@[nolint defsWithUnderscore]
def IsRecursivelyFeasible (f : E → U → E) (X : Set E) (U_set : Set U) (π : E → U) : Prop :=
  ∀ x ∈ X, IsOneStepFeasible f X U_set x (π x)

/-- Unfolding of `IsRecursivelyFeasible`. -/
@[simp, grind =]
lemma isRecursivelyFeasible_iff {f : E → U → E} {X : Set E} {U_set : Set U} {π : E → U} :
    IsRecursivelyFeasible f X U_set π ↔ ∀ x ∈ X, IsOneStepFeasible f X U_set x (π x) := by
  rfl

/-- A recursively feasible policy keeps every closed-loop rollout in `X` and `U_set` for all
future steps `t : ℕ`. -/
theorem IsRecursivelyFeasible.policyRollout_mem {f : E → U → E} {X : Set E} {U_set : Set U}
    {π : E → U} (hrec : IsRecursivelyFeasible f X U_set π) {x₀ : E} (hx₀ : x₀ ∈ X) (t : ℕ) :
    policyRollout f π x₀ t ∈ X ∧ π (policyRollout f π x₀ t) ∈ U_set := by
  have hX : ∀ k : ℕ, policyRollout f π x₀ k ∈ X := by
    intro k
    induction k with
    | zero =>
      rw [policyRollout_zero]
      exact hx₀
    | succ k ih =>
      rw [policyRollout_succ]
      exact (isOneStepFeasible_iff.mp ((isRecursivelyFeasible_iff.mp hrec) _ ih)).2.2
  exact ⟨hX t, (isOneStepFeasible_iff.mp ((isRecursivelyFeasible_iff.mp hrec) _ (hX t))).2.1⟩

/-- A recursively feasible policy induces an infinite-horizon admissible open-loop control
sequence for Problem (1). -/
theorem IsRecursivelyFeasible.isInfAdmissible {f : E → U → E} {X : Set E} {U_set : Set U}
    {π : E → U} (hrec : IsRecursivelyFeasible f X U_set π) {x₀ : E} (hx₀ : x₀ ∈ X) :
    IsInfAdmissible f X U_set x₀ (fun t ↦ π (policyRollout f π x₀ t)) := by
  rw [isInfAdmissible_iff]
  refine ⟨fun t ↦ (hrec.policyRollout_mem hx₀ t).2, fun t ↦ ?_⟩
  have hroll := congrFun (policyRollout_eq_stateRollout f π x₀) (t + 1)
  rw [← hroll]
  exact (hrec.policyRollout_mem hx₀ (t + 1)).1

end FeasibilityPredicates

section LocalFeasibility

private lemma ne_univ_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {X : Set E} (hX : IsCompact X) : X ≠ Set.univ := by
  intro huniv
  obtain ⟨M, hM⟩ := hX.isBounded.subset_closedBall (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R := max M 0 + 1
  let y : E := (R / ‖v‖) • v
  have hyM : dist y 0 ≤ M := Metric.mem_closedBall.mp (hM (huniv ▸ Set.mem_univ y))
  have hy_norm : ‖y‖ = R := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  rw [dist_zero_right, hy_norm] at hyM
  linarith [le_max_left M 0]

/-- **Local feasibility radius** (`eq:feasibility-radius`, `main.tex:314`):
$r(x) = \mathrm{dist}(f(x, u), \partial\mathbb{X}) / L_f$. -/
@[nolint defsWithUnderscore]
def localFeasibilityRadius {E U : Type*} [PseudoMetricSpace E] (f : E → U → E) (X : Set E)
    (L_f : ℝ) (x : E) (u : U) : ℝ :=
  Metric.infDist (f x u) (frontier X) / L_f

/-- Definitional formula for `localFeasibilityRadius`. -/
theorem localFeasibilityRadius_def {E U : Type*} [PseudoMetricSpace E] (f : E → U → E) (X : Set E)
    (L_f : ℝ) (x : E) (u : U) :
    localFeasibilityRadius f X L_f x u = Metric.infDist (f x u) (frontier X) / L_f := by
  rfl

/-- Helper: in a real normed space with `X` closed and `X ≠ Set.univ`, if `x' ∈ X` and
`dist y x' ≤ Metric.infDist x' (frontier X)`, then `y ∈ X`. -/
theorem mem_of_dist_le_infDist_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hXc : IsClosed X) (hXne : X ≠ Set.univ) {x' y : E} (hx' : x' ∈ X)
    (hdist : dist y x' ≤ Metric.infDist x' (frontier X)) :
    y ∈ X := by
  let d := Metric.infDist x' (frontier X)
  have hd_eq : d = Metric.infDist x' Xᶜ :=
    EuclideanGeometry.infDist_frontier_eq_infDist_compl hx'
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x') (s := frontier X)) with hd0 | hd_pos
  · have hdy0 : dist y x' = 0 := le_antisymm (hdist.trans hd0.symm.le) dist_nonneg
    rw [dist_eq_zero.mp hdy0]
    exact hx'
  · have hball : Metric.ball x' d ⊆ X :=
      (EuclideanGeometry.ball_subset_iff_le_infDist_compl hXne x' d).mpr hd_eq.le
    have hcb : Metric.closedBall x' d ⊆ X := by
      rw [← closure_ball x' hd_pos.ne']
      exact hXc.closure_subset_iff.mpr hball
    exact hcb (Metric.mem_closedBall.mpr hdist)

/-- Lower bound in `eq:feasibility-radius` (`main.tex:314`): if `(x, u)` is conservative one-step
feasible at level `ε ≥ 0`, `0 < L_f`, and `X ≠ Set.univ`, then
`ε / L_f ≤ localFeasibilityRadius f X L_f x u`. -/
theorem eps_div_le_localFeasibilityRadius {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {X : Set E} {U_set : Set U} {ε L_f : ℝ} (hε : 0 ≤ ε) (hLf : 0 < L_f)
    (hXne : X ≠ Set.univ) {x : E} {u : U}
    (hcons : IsOneStepFeasibleConservative f X U_set ε x u) :
    ε / L_f ≤ localFeasibilityRadius f X L_f x u := by
  have hcons' := isOneStepFeasibleConservative_iff.mp hcons
  have hx' : f x u ∈ X := erodedSet_subset X hε hcons'.2.2
  have hcb : Metric.closedBall (f x u) ε ⊆ X := mem_erodedSet_iff.mp hcons'.2.2
  have hb : Metric.ball (f x u) ε ⊆ X := Metric.ball_subset_closedBall.trans hcb
  have hinf : ε ≤ Metric.infDist (f x u) (frontier X) := by
    rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl hx']
    exact (EuclideanGeometry.ball_subset_iff_le_infDist_compl hXne (f x u) ε).mp hb
  rw [localFeasibilityRadius_def]
  exact div_le_div_of_nonneg_right hinf hLf.le

/-- **Proposition 2 (`prop:local-feasibility`, `main.tex:311-317`)**:
if `X` is compact in a nontrivial normed space, `f` is `(L_f, L_u)`-Lipschitz with `0 < L_f`, and
`(x, u)` is conservative one-step feasible at level `ε ≥ 0`, then `(x₀, u)` is one-step feasible
w.r.t. Problem (1) for every
`x₀ ∈ Metric.closedBall x (localFeasibilityRadius f X L_f x u) ∩ X`. -/
theorem oneStepFeasible_of_mem_closedBall_localFeasibilityRadius {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [NormedAddCommGroup U]
    {f : E → U → E} {X : Set E} {U_set : Set U} {ε L_f L_u : ℝ} (hX : IsCompact X)
    (hε : 0 ≤ ε) (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f) {x : E} {u : U}
    (hcons : IsOneStepFeasibleConservative f X U_set ε x u) {x₀ : E}
    (hx₀ : x₀ ∈ Metric.closedBall x (localFeasibilityRadius f X L_f x u) ∩ X) :
    IsOneStepFeasible f X U_set x₀ u := by
  have hXne : X ≠ Set.univ := ne_univ_of_isCompact hX
  have hcons' := isOneStepFeasibleConservative_iff.mp hcons
  have hx' : f x u ∈ X := erodedSet_subset X hε hcons'.2.2
  have hdist_x₀ : ‖x₀ - x‖ ≤ localFeasibilityRadius f X L_f x u := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx₀.1
  have hstep : dist (f x₀ u) (f x u) ≤ Metric.infDist (f x u) (frontier X) := by
    rw [dist_eq_norm]
    have hnorm := norm_dynamics_sub_same_control_le hlip hx₀.2 hcons'.1 hcons'.2.1
    have hmul : L_f * ‖x₀ - x‖ ≤ L_f * localFeasibilityRadius f X L_f x u :=
      mul_le_mul_of_nonneg_left hdist_x₀ hLf.le
    rw [localFeasibilityRadius_def, mul_div_cancel₀ _ hLf.ne'] at hmul
    exact hnorm.trans hmul
  rw [isOneStepFeasible_iff]
  exact ⟨hx₀.2, hcons'.2.1, mem_of_dist_le_infDist_frontier hX.isClosed hXne hx' hstep⟩

/-- One-step variant of Proposition 2 starting from `IsOneStepFeasible f X U_set x u` directly
(used in Algorithm 2 when verifying cells without erosion margin). -/
theorem oneStepFeasible_of_mem_closedBall_localFeasibilityRadius' {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [NormedAddCommGroup U]
    {f : E → U → E} {X : Set E} {U_set : Set U} {L_f L_u : ℝ} (hX : IsCompact X)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f) {x : E} {u : U}
    (hfeas : IsOneStepFeasible f X U_set x u) {x₀ : E}
    (hx₀ : x₀ ∈ Metric.closedBall x (localFeasibilityRadius f X L_f x u) ∩ X) :
    IsOneStepFeasible f X U_set x₀ u := by
  have hcons : IsOneStepFeasibleConservative f X U_set 0 x u := by
    rw [isOneStepFeasibleConservative_iff, erodedSet_zero]
    exact isOneStepFeasible_iff.mp hfeas
  exact oneStepFeasible_of_mem_closedBall_localFeasibilityRadius hX le_rfl hlip hLf hcons hx₀

end LocalFeasibility

section InscribedFeasibilityRadii

/-- **Inscribed ball radius** of the constraint set `X` (`main.tex:793-795`):
$R \triangleq \sup \{r \ge 0 : \mathbb{B}_{\mathbb{X}}(0, r) \subseteq \mathbb{X}\}$. -/
@[nolint defsWithUnderscore]
def feasibleSetRadius {E : Type*} [NormedAddCommGroup E] (X : Set E) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ Metric.closedBall (0 : E) r ⊆ X}

/-- Definitional formula for `feasibleSetRadius`. -/
theorem feasibleSetRadius_def {E : Type*} [NormedAddCommGroup E] (X : Set E) :
    feasibleSetRadius X = sSup {r : ℝ | 0 ≤ r ∧ Metric.closedBall (0 : E) r ⊆ X} := by
  rfl

/-- State-control feasibility radius from Appendix B.1 item 1 (`main.tex:798-801`):
$r(x, u) = \max\{0, (R - L_u \|u\|) / L_f - \|x\|\}$. -/
@[nolint defsWithUnderscore]
def oneStepFeasibilityRadiusByState {E U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U]
    (X : Set E) (L_f L_u : ℝ) (x : E) (u : U) : ℝ :=
  max 0 ((feasibleSetRadius X - L_u * ‖u‖) / L_f - ‖x‖)

/-- Definitional formula for `oneStepFeasibilityRadiusByState`. -/
theorem oneStepFeasibilityRadiusByState_def {E U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup U] (X : Set E) (L_f L_u : ℝ) (x : E) (u : U) :
    oneStepFeasibilityRadiusByState X L_f L_u x u =
      max 0 ((feasibleSetRadius X - L_u * ‖u‖) / L_f - ‖x‖) := by
  rfl

/-- Successor-state feasibility radius from Appendix B.1 item 2 (`main.tex:802-805`):
$r(x') = (R - \|x'\|) / L_f$. -/
@[nolint defsWithUnderscore]
def oneStepFeasibilityRadiusBySucc {E : Type*} [NormedAddCommGroup E] (X : Set E) (L_f : ℝ)
    (x' : E) : ℝ :=
  (feasibleSetRadius X - ‖x'‖) / L_f

/-- Definitional formula for `oneStepFeasibilityRadiusBySucc`. -/
theorem oneStepFeasibilityRadiusBySucc_def {E : Type*} [NormedAddCommGroup E] (X : Set E)
    (L_f : ℝ) (x' : E) :
    oneStepFeasibilityRadiusBySucc X L_f x' = (feasibleSetRadius X - ‖x'‖) / L_f := by
  rfl

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- For a compact set `X` with `0 ∈ X` in a nontrivial normed space, `0 ≤ feasibleSetRadius X`
and the closed ball of radius `feasibleSetRadius X` around `0` is contained in `X`. -/
theorem closedBall_feasibleSetRadius_subset {X : Set E} (hX : IsCompact X) (h0 : (0 : E) ∈ X) :
    0 ≤ feasibleSetRadius X ∧ Metric.closedBall (0 : E) (feasibleSetRadius X) ⊆ X := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ Metric.closedBall (0 : E) r ⊆ X}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using h0⟩
  obtain ⟨M, hM⟩ := hX.isBounded.subset_closedBall (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hS_bdd : BddAbove S := by
    refine ⟨max M 0 + 1, fun r hr ↦ ?_⟩
    let y : E := (r / ‖v‖) • v
    have hy_norm : ‖y‖ = r := by
      dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.1 hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
    have hyX : y ∈ X := hr.2 (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_norm.le)
    have hyM : dist y 0 ≤ M := Metric.mem_closedBall.mp (hM hyX)
    rw [dist_zero_right, hy_norm] at hyM
    linarith [le_max_left M 0]
  have hR_nn : 0 ≤ feasibleSetRadius X := by
    rw [feasibleSetRadius_def]
    exact le_csSup hS_bdd ⟨le_rfl, by simpa using h0⟩
  refine ⟨hR_nn, ?_⟩
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · rw [← hR0]
    simpa using h0
  · have hball : Metric.ball (0 : E) (feasibleSetRadius X) ⊆ X := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      obtain ⟨r, hrS, hyr⟩ := exists_lt_of_lt_csSup hS_ne hy
      exact hrS.2 (by rw [Metric.mem_closedBall, dist_zero_right]; exact hyr.le)
    rw [← closure_ball (0 : E) hR_pos.ne']
    exact hX.isClosed.closure_subset_iff.mpr hball

/-- **Appendix B.1 item 1 (`proof:one-step-feasibility`, `main.tex:798-801`)**:
if `(x, u)` is one-step feasible, `X` is compact with `0 ∈ X`, `0 ∈ U_set`, `f 0 0 = 0`, and
`0 < L_f`, then `(x₀, u)` is one-step feasible for all
`x₀ ∈ Metric.closedBall x (oneStepFeasibilityRadiusByState X L_f L_u x u) ∩ X`. -/
theorem oneStepFeasible_of_mem_closedBall_radiusByState [NormedAddCommGroup U]
    {f : E → U → E} {X : Set E} {U_set : Set U} {L_f L_u : ℝ} (hX : IsCompact X)
    (heq : IsEquilibriumOrigin f X U_set) (hlip : IsLipschitzDynamics f X U_set L_f L_u)
    (hLf : 0 < L_f) {x : E} {u : U} (hfeas : IsOneStepFeasible f X U_set x u) {x₀ : E}
    (hx₀ : x₀ ∈ Metric.closedBall x (oneStepFeasibilityRadiusByState X L_f L_u x u) ∩ X) :
    IsOneStepFeasible f X U_set x₀ u := by
  have heq' := isEquilibriumOrigin_iff.mp heq
  have hfeas' := isOneStepFeasible_iff.mp hfeas
  let r := oneStepFeasibilityRadiusByState X L_f L_u x u
  have hr_mem : ‖x₀ - x‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm, r] using hx₀.1
  rcases le_or_gt ((feasibleSetRadius X - L_u * ‖u‖) / L_f - ‖x‖) 0 with hle | hr_pos
  · have hr_eq0 : r = 0 := by
      dsimp [r]
      rw [oneStepFeasibilityRadiusByState_def]
      exact max_eq_left hle
    rw [hr_eq0] at hr_mem
    have hx₀x : x₀ = x := sub_eq_zero.mp (norm_le_zero_iff.mp hr_mem)
    rw [hx₀x]
    exact hfeas
  · have hr_eq : r = (feasibleSetRadius X - L_u * ‖u‖) / L_f - ‖x‖ := by
      dsimp [r]
      rw [oneStepFeasibilityRadiusByState_def]
      exact max_eq_right hr_pos.le
    have hnorm_x₀ : ‖x₀‖ ≤ ‖x‖ + r := by
      calc
        ‖x₀‖ = ‖(x₀ - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖x₀ - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + r := by linarith
    have hstep : ‖f x₀ u‖ ≤ L_f * (‖x‖ + r) + L_u * ‖u‖ := by
      have h1 := norm_dynamics_le heq hlip hx₀.2 hfeas'.2.1
      have h2 := mul_le_mul_of_nonneg_left hnorm_x₀ hLf.le
      linarith
    have hR_le : L_f * (‖x‖ + r) + L_u * ‖u‖ = feasibleSetRadius X := by
      rw [hr_eq]
      field_simp [hLf.ne']
      ring
    have hcb := (closedBall_feasibleSetRadius_subset hX heq'.1).2
    rw [isOneStepFeasible_iff]
    refine ⟨hx₀.2, hfeas'.2.1, hcb ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hstep.trans_eq hR_le

/-- **Appendix B.1 item 2 (`proof:one-step-feasibility`, `main.tex:802-805`)**:
for `x' = f x u` with `(x, u)` one-step feasible, `(x₀, u)` is one-step feasible for all
`x₀ ∈ Metric.closedBall x (oneStepFeasibilityRadiusBySucc X L_f x') ∩ X`. -/
theorem oneStepFeasible_of_mem_closedBall_radiusBySucc [NormedAddCommGroup U]
    {f : E → U → E} {X : Set E} {U_set : Set U} {L_f L_u : ℝ} (hX : IsCompact X)
    (h0 : (0 : E) ∈ X) (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f)
    {x : E} {u : U} (hfeas : IsOneStepFeasible f X U_set x u) {x₀ : E}
    (hx₀ : x₀ ∈ Metric.closedBall x (oneStepFeasibilityRadiusBySucc X L_f (f x u)) ∩ X) :
    IsOneStepFeasible f X U_set x₀ u := by
  have hfeas' := isOneStepFeasible_iff.mp hfeas
  let r := oneStepFeasibilityRadiusBySucc X L_f (f x u)
  have hr_mem : ‖x₀ - x‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm, r] using hx₀.1
  have hnorm_diff : ‖f x₀ u - f x u‖ ≤ L_f * r :=
    (norm_dynamics_sub_same_control_le hlip hx₀.2 hfeas'.1 hfeas'.2.1).trans
      (mul_le_mul_of_nonneg_left hr_mem hLf.le)
  have hnorm_x₀' : ‖f x₀ u‖ ≤ ‖f x u‖ + L_f * r := by
    calc
      ‖f x₀ u‖ = ‖(f x₀ u - f x u) + f x u‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x₀ u - f x u‖ + ‖f x u‖ := norm_add_le _ _
      _ ≤ ‖f x u‖ + L_f * r := by linarith
  have hR_eq : ‖f x u‖ + L_f * r = feasibleSetRadius X := by
    dsimp [r]
    rw [oneStepFeasibilityRadiusBySucc_def, mul_div_cancel₀ _ hLf.ne']
    ring
  have hcb := (closedBall_feasibleSetRadius_subset hX h0).2
  rw [isOneStepFeasible_iff]
  refine ⟨hx₀.2, hfeas'.2.1, hcb ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hnorm_x₀'.trans_eq hR_eq

/-- Frontier comparison from Appendix B.1 item 2 (`main.tex:804, 834`):
`oneStepFeasibilityRadiusBySucc X L_f x' ≤ Metric.infDist x' (frontier X) / L_f` for `x' ∈ X`. -/
theorem oneStepFeasibilityRadiusBySucc_le_localFeasibilityRadius
    {f : E → U → E} {X : Set E} {L_f : ℝ} (hX : IsCompact X) (h0 : (0 : E) ∈ X)
    (hLf : 0 < L_f) {x : E} {u : U} (hx' : f x u ∈ X) :
    oneStepFeasibilityRadiusBySucc X L_f (f x u) ≤ localFeasibilityRadius f X L_f x u := by
  rw [oneStepFeasibilityRadiusBySucc_def, localFeasibilityRadius_def]
  refine div_le_div_of_nonneg_right ?_ hLf.le
  have hXne : X ≠ Set.univ := ne_univ_of_isCompact hX
  rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl hx']
  obtain ⟨hR_nn, hR_sub⟩ := closedBall_feasibleSetRadius_subset hX h0
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · rw [← hR0, zero_sub]
    exact (neg_nonpos.mpr (norm_nonneg _)).trans Metric.infDist_nonneg
  · refine (Metric.le_infDist (Set.nonempty_compl.mpr hXne)).mpr fun y hy ↦ ?_
    have hy_not : ¬ ‖y‖ ≤ feasibleSetRadius X := fun hle ↦
      hy (hR_sub (by rw [Metric.mem_closedBall, dist_zero_right]; exact hle))
    have hy_gt : feasibleSetRadius X < ‖y‖ := lt_of_not_ge hy_not
    have htri : ‖y‖ ≤ ‖y - f x u‖ + ‖f x u‖ := by
      calc
        ‖y‖ = ‖(y - f x u) + f x u‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - f x u‖ + ‖f x u‖ := norm_add_le _ _
    rw [dist_comm, dist_eq_norm]
    linarith

end InscribedFeasibilityRadii

section RecursiveFeasibility

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [NormedAddCommGroup U]

/-- **Repaired Proposition 3.1 (pure 1-NN, `main.tex:322`)**:
if every dataset pair `(xD i, uD i)` is conservative one-step feasible at level `ε ≥ 0` and
`Set.range xD` is an `(ε / L_f)`-cover of `X`, then `nearestNeighborPolicy xD uD` is recursively
feasible for Problem (1) over `X`. -/
theorem recursivelyFeasible_nearestNeighbor_of_cover {f : E → U → E} {X : Set E} {U_set : Set U}
    {ε L_f L_u : ℝ} (hX : IsCompact X) (hε : 0 ≤ ε)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f) {N : ℕ} [NeZero N]
    {xD : Fin N → E} {uD : Fin N → U}
    (hcons : ∀ i : Fin N, IsOneStepFeasibleConservative f X U_set ε (xD i) (uD i))
    (hcov : Metric.IsCover (Real.toNNReal (ε / L_f)) X (Set.range xD)) :
    IsRecursivelyFeasible f X U_set (nearestNeighborPolicy xD uD) := by
  intro x hx
  have hXne : X ≠ Set.univ := ne_univ_of_isCompact hX
  obtain ⟨y, ⟨k, rfl⟩, hy_dist⟩ := hcov hx
  have hdist_k : ‖x - xD k‖ ≤ ε / L_f := by
    have h1 : dist x (xD k) ≤ (Real.toNNReal (ε / L_f) : ℝ) := by
      simpa [edist_dist] using hy_dist
    rw [Real.coe_toNNReal _ (div_nonneg hε hLf.le), dist_eq_norm] at h1
    exact h1
  let ι := nearestNeighborIndex xD x
  have hdist_ι : ‖x - xD ι‖ ≤ localFeasibilityRadius f X L_f (xD ι) (uD ι) := by
    have h1 : ‖x - xD ι‖ ≤ ‖x - xD k‖ := nearestNeighborIndex_le xD x k
    have h2 : ε / L_f ≤ localFeasibilityRadius f X L_f (xD ι) (uD ι) :=
      eps_div_le_localFeasibilityRadius hε hLf hXne (hcons ι)
    exact (h1.trans hdist_k).trans h2
  rw [nearestNeighborPolicy_def]
  exact oneStepFeasible_of_mem_closedBall_localFeasibilityRadius hX hε hlip hLf (hcons ι)
    ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist_ι, hx⟩

/-- **Repaired Proposition 3 (selection-ball criterion)**:
for any policy `π x = uD (idx x)`, if every `x ∈ X` falls within the local feasibility ball of its
selected entry `idx x`, then `π` is recursively feasible for Problem (1) over `X`. -/
theorem recursivelyFeasible_of_selected_in_localBall {f : E → U → E} {X : Set E} {U_set : Set U}
    {ε L_f L_u : ℝ} (hX : IsCompact X) (hε : 0 ≤ ε)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f) {N : ℕ}
    {xD : Fin N → E} {uD : Fin N → U} (idx : E → Fin N)
    (hcons : ∀ i : Fin N, IsOneStepFeasibleConservative f X U_set ε (xD i) (uD i))
    (hsel : ∀ x ∈ X, x ∈ Metric.closedBall (xD (idx x))
      (localFeasibilityRadius f X L_f (xD (idx x)) (uD (idx x)))) :
    IsRecursivelyFeasible f X U_set (fun x ↦ uD (idx x)) := by
  intro x hx
  exact oneStepFeasible_of_mem_closedBall_localFeasibilityRadius hX hε hlip hLf (hcons (idx x))
    ⟨hsel x hx, hx⟩

/-- Specialization of `recursivelyFeasible_of_selected_in_localBall` to `nonparamPolicy`. -/
theorem recursivelyFeasible_nonparamPolicy_of_selected {f : E → U → E} {X : Set E} {U_set : Set U}
    {ε L_f L_u : ℝ} (hX : IsCompact X) (hε : 0 ≤ ε)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f) {N : ℕ} [NeZero N]
    {xD : Fin N → E} {uD : Fin N → U} (jD : Fin N → ℝ) (lam : ℝ)
    (hcons : ∀ i : Fin N, IsOneStepFeasibleConservative f X U_set ε (xD i) (uD i))
    (hsel : ∀ x ∈ X, x ∈ Metric.closedBall (xD (nonparamIndex xD jD lam x))
      (localFeasibilityRadius f X L_f (xD (nonparamIndex xD jD lam x))
        (uD (nonparamIndex xD jD lam x)))) :
    IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD lam) :=
  recursivelyFeasible_of_selected_in_localBall hX hε hlip hLf (nonparamIndex xD jD lam) hcons hsel

/-- **Repaired Proposition 3 for `nonparamPolicy` via `(lam - L_J) / (lam + L_J)` cover**:
if `L_J < lam`, `J_ε` is `L_J`-Lipschitz on `X`, `jD i = J_ε (xD i)`, and `Set.range xD` forms a
`((lam - L_J) / (lam + L_J)) * (ε / L_f)`-cover of `X`, then `nonparamPolicy xD uD jD lam` is
recursively feasible for Problem (1) over `X`. -/
theorem recursivelyFeasible_nonparamPolicy_of_cover {f : E → U → E} {X : Set E} {U_set : Set U}
    {ε L_f L_u L_J lam : ℝ} {J_ε : E → ℝ} (hX : IsCompact X) (hε : 0 ≤ ε)
    (hlip : IsLipschitzDynamics f X U_set L_f L_u) (hLf : 0 < L_f)
    (hJ : IsValueLipschitz J_ε X L_J) (hlam : L_J < lam) {N : ℕ} [NeZero N]
    {xD : Fin N → E} {uD : Fin N → U} {jD : Fin N → ℝ}
    (hcons : ∀ i : Fin N, IsOneStepFeasibleConservative f X U_set ε (xD i) (uD i))
    (hjD : ∀ i : Fin N, jD i = J_ε (xD i))
    (hcov : Metric.IsCover (Real.toNNReal (((lam - L_J) / (lam + L_J)) * (ε / L_f)))
      X (Set.range xD)) :
    IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD lam) := by
  have hXne : X ≠ Set.univ := ne_univ_of_isCompact hX
  have hJ' := isValueLipschitz_iff.mp hJ
  have hLJ_pos : 0 < L_J := hJ'.1
  have hsub_pos : 0 < lam - L_J := sub_pos.mpr hlam
  have hadd_pos : 0 < lam + L_J := by linarith
  have hcoeff_nn : 0 ≤ ((lam - L_J) / (lam + L_J)) * (ε / L_f) :=
    mul_nonneg (div_nonneg hsub_pos.le hadd_pos.le) (div_nonneg hε hLf.le)
  refine recursivelyFeasible_nonparamPolicy_of_selected hX hε hlip hLf jD lam hcons fun x hx ↦ ?_
  obtain ⟨y, ⟨k, rfl⟩, hy_dist⟩ := hcov hx
  have hdist_k : ‖x - xD k‖ ≤ ((lam - L_J) / (lam + L_J)) * (ε / L_f) := by
    have h1 : dist x (xD k) ≤ (Real.toNNReal (((lam - L_J) / (lam + L_J)) * (ε / L_f)) : ℝ) := by
      simpa [edist_dist] using hy_dist
    rw [Real.coe_toNNReal _ hcoeff_nn, dist_eq_norm] at h1
    exact h1
  let ι := nonparamIndex xD jD lam x
  have hmin := nonparamIndex_le xD jD lam x k
  have hcons_k := isOneStepFeasibleConservative_iff.mp (hcons k)
  have hcons_ι := isOneStepFeasibleConservative_iff.mp (hcons ι)
  have hj_diff : jD k - jD ι ≤ L_J * (‖x - xD k‖ + ‖x - xD ι‖) := by
    rw [hjD k, hjD ι]
    have hlipJ := hJ'.2 (xD k) hcons_k.1 (xD ι) hcons_ι.1
    have htri : ‖xD k - xD ι‖ ≤ ‖x - xD k‖ + ‖x - xD ι‖ := by
      calc
        ‖xD k - xD ι‖ = ‖(x - xD ι) - (x - xD k)‖ := by congr 1; abel
        _ ≤ ‖x - xD ι‖ + ‖x - xD k‖ := norm_sub_le _ _
        _ = ‖x - xD k‖ + ‖x - xD ι‖ := add_comm _ _
    exact hlipJ.trans (mul_le_mul_of_nonneg_left htri hLJ_pos.le)
  have hbound_ι : (lam - L_J) * ‖x - xD ι‖ ≤ (lam + L_J) * ‖x - xD k‖ := by
    change jD ι + lam * ‖x - xD ι‖ ≤ jD k + lam * ‖x - xD k‖ at hmin
    linarith
  have hdist_ι : ‖x - xD ι‖ ≤ ε / L_f := by
    have hdiv : ‖x - xD ι‖ ≤ ((lam + L_J) / (lam - L_J)) * ‖x - xD k‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsub_pos]
      linarith
    have hmul : ((lam + L_J) / (lam - L_J)) * ‖x - xD k‖ ≤ ε / L_f := by
      calc
        ((lam + L_J) / (lam - L_J)) * ‖x - xD k‖
            ≤ ((lam + L_J) / (lam - L_J)) * (((lam - L_J) / (lam + L_J)) * (ε / L_f)) :=
              mul_le_mul_of_nonneg_left hdist_k (div_nonneg hadd_pos.le hsub_pos.le)
        _ = ε / L_f := by
              field_simp [hsub_pos.ne', hadd_pos.ne']
    exact hdiv.trans hmul
  have hrad : ε / L_f ≤ localFeasibilityRadius f X L_f (xD ι) (uD ι) :=
    eps_div_le_localFeasibilityRadius hε hLf hXne (hcons ι)
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hdist_ι.trans hrad

end RecursiveFeasibility

end Papers.arxiv_2511_13588
