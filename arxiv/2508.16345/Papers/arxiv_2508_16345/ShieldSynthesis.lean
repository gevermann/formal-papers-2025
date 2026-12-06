module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Horn Brorholt, Andreas Holck
   Høeg-Petersen, Peter Gjøl Jensen, Kim Guldstrand Larsen, Marius Mikučionis, Christian
   Schilling, Andrzej Wąsowski, "Uppaal Coshy: Automatic Synthesis of Compact Shields for
   Hybrid Systems", arXiv:2508.16345 (v1), https://arxiv.org/abs/2508.16345v1, DOI:
   https://doi.org/10.1007/978-3-032-09524-4_7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.FixedPoints

/-!
# Shield Synthesis for Euclidean Markov Decision Processes

This module formalizes partition-based shield synthesis for Euclidean Markov decision processes
(EMDPs) from *Uppaal Coshy: Automatic Synthesis of Compact Shields for Hybrid Systems*
(`arXiv:2508.16345v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16345.EMDP`: $k$-dimensional EMDPs with compact (`IsClosed` and
  `Bornology.IsBounded`) state space and Lebesgue-normalized transition densities.
* `Papers.arxiv_2508_16345.Trajectory`, `Papers.arxiv_2508_16345.EMDP.IsRun`,
  `Papers.arxiv_2508_16345.EMDP.IsStochasticStrategy`,
  `Papers.arxiv_2508_16345.EMDP.IsStochasticOutcome`,
  `Papers.arxiv_2508_16345.EMDP.IsOutcome`, `Papers.arxiv_2508_16345.Trajectory.IsSafe`,
  `Papers.arxiv_2508_16345.EMDP.IsShield`, and
  `Papers.arxiv_2508_16345.uniformStochasticStrategy`: runs, stochastic and nondeterministic
  strategies, invariants, shields, and shielded stochastic policy safety bridges.
* `Papers.arxiv_2508_16345.gridCell`, `Papers.arxiv_2508_16345.cellIndex`,
  `Papers.arxiv_2508_16345.stateCell`, `Papers.arxiv_2508_16345.gridCells`,
  `Papers.arxiv_2508_16345.finite_gridCells`, `Papers.arxiv_2508_16345.cellReachable`, and
  `Papers.arxiv_2508_16345.exists_cellReachable`: rectangular grid partitioning, finiteness on
  bounded state spaces, and the induced finite cell transition relation.
* `Papers.arxiv_2508_16345.initSafeCells`, `Papers.arxiv_2508_16345.safeStepOrderHom`,
  `Papers.arxiv_2508_16345.safeCells`,
  `Papers.arxiv_2508_16345.iterate_ncard_safeStepOrderHom_gridCells`,
  `Papers.arxiv_2508_16345.iterate_ncard_succ_safeStepOrderHom_univ`, and
  `Papers.arxiv_2508_16345.safety_transfer`: greatest fixed point safe cells, finite-step Tarski
  stabilization, and safety transfer from cell shields to concrete EMDP shields.
* `Papers.arxiv_2508_16345.rawPermissiveStrategy`,
  `Papers.arxiv_2508_16345.exists_counterexample_rawPermissiveStrategy_not_isShield`,
  `Papers.arxiv_2508_16345.mostPermissiveShield`,
  `Papers.arxiv_2508_16345.IsNonBlockingCellStrategy`,
  `Papers.arxiv_2508_16345.queryGranularity`, and
  `Papers.arxiv_2508_16345.twoDimShieldExample`: literal permissive formula counterexample,
  repaired most permissive non-blocking shield, grid-refinement monotonicity, and 2D continuous
  EMDP witness.

## Source correspondence

* Section 2 (`master.tex:176-200, 282, 572, 575`): `EMDP`, `Trajectory`, `EMDP.IsRun`,
  `EMDP.IsStochasticStrategy`, `EMDP.IsStochasticOutcome`, `EMDP.IsOutcome`, `Trajectory.IsSafe`,
  `EMDP.IsShield`, `uniformStochasticStrategy`.
* Section 2.3 (`master.tex:237-251`, Eq. (1)): `gridCell`, `cellIndex`, `stateCell`,
  `gridCells`, `finite_gridCells`, `cellReachable`, `exists_cellReachable`.
* Section 2.3 (`master.tex:253-273`, Eq. (2) & Theorem 1):
  `initSafeCells`, `safeStepOrderHom`, `safeCells`, `safeCells_eq`, `isGreatest_safeCells`,
  `iterate_ncard_safeStepOrderHom_gridCells`, `iterate_ncard_succ_safeStepOrderHom_univ`,
  `IsCellShield`, `inducedStrategy`, `safety_transfer`, `mostPermissiveShield`.
* Appendix A (`master.tex:677-714`, Eq. (3)):
  `queryGranularity`, `notMem_safeCells_of_not_subset`,
  `inducedStrategy_mostPermissiveShield_subset_of_subdivision`.

## Formalization Notes

* In `arXiv:2508.16345v1`, Section 2.3 (`master.tex:266`), the displayed formula
  $\nu_\varphi(C) = \{a \in A \mid \forall C' \in \mathcal{P}_\gamma^\omega.\ C \xrightarrow{a} C'
  \implies C' \in \mathcal{C}_\varphi\}$ (`rawPermissiveStrategy`) omits the guard
  $C \in \mathcal{C}_\varphi$. Because runs and outcomes (`master.tex:189, 193`) may start at any
  $s_0 \in S$ and safety (`master.tex:198`) requires $s_i \in \varphi$ for all $i \ge 0$, an unsafe
  cell $C_0 \notin \mathcal{C}_\varphi^0$ whose outgoing transitions enter $\mathcal{C}_\varphi$
  receives $a \in \nu_\varphi(C_0)$, admitting an unsafe outcome (`s₀ ∉ φ`). This is witnessed in
  `exists_counterexample_rawPermissiveStrategy_not_isShield`; `mostPermissiveShield` adds
  $C \in \mathcal{C}_\varphi$ (matching `master.tex:710, 712`) and is proved to be the
  pointwise-greatest non-blocking cell shield.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2508_16345

/-- $k$-dimensional Euclidean state space `EuclideanSpace ℝ (Fin k)`. -/
abbrev ESpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-! ### Part 1: Euclidean Markov Decision Processes, Strategies, and Shields -/

/-- A $k$-dimensional Euclidean Markov decision process (EMDP) over a finite action type `A`, with
closed and bounded state space and nonnegative Lebesgue-normalized transition densities. -/
@[ext]
structure EMDP (k : ℕ) (A : Type*) [Fintype A] where
  /-- The state space $S \subseteq \mathbb{R}^k$. -/
  states : Set (EuclideanSpace ℝ (Fin k))
  /-- Closedness of $S$. -/
  isClosed_states : IsClosed states
  /-- Metric boundedness of $S$. -/
  isBounded_states : Bornology.IsBounded states
  /-- Transition probability density $T(s, a)(s')$. -/
  transitionDensity : EuclideanSpace ℝ (Fin k) → A → EuclideanSpace ℝ (Fin k) → ℝ
  /-- Nonnegativity of $T(s, a)(s')$ for $s, s' \in S$ and $a \in A$. -/
  transitionDensity_nonneg :
    ∀ ⦃s⦄, s ∈ states → ∀ a ⦃s'⦄, s' ∈ states → 0 ≤ transitionDensity s a s'
  /-- Normalization $\int_{s' \in S} T(s, a)(s') \, ds' = 1$ for $s \in S$ and $a \in A$. -/
  integral_transitionDensity_eq_one :
    ∀ ⦃s⦄, s ∈ states → ∀ a, (∫ s' in states, transitionDensity s a s') = 1

section EMDPBasic
variable {k : ℕ} {A : Type*} [Fintype A]

/-- The state space of an EMDP is Borel measurable. -/
theorem EMDP.measurableSet_states (M : EMDP k A) : MeasurableSet M.states :=
  M.isClosed_states.measurableSet

/-- The state space of an EMDP is compact in `EuclideanSpace ℝ (Fin k)`. -/
theorem EMDP.isCompact_states (M : EMDP k A) : IsCompact M.states :=
  Metric.isCompact_of_isClosed_isBounded M.isClosed_states M.isBounded_states

/-- For every `s ∈ M.states` and `a : A`, `M.transitionDensity s a` is integrable on `M.states`. -/
theorem EMDP.integrableOn_transitionDensity (M : EMDP k A) {s : ESpace k} (hs : s ∈ M.states)
    (a : A) : IntegrableOn (M.transitionDensity s a) M.states volume := by
  by_contra hnot
  have hzero : (∫ s' in M.states, M.transitionDensity s a s') = 0 := integral_undef hnot
  linarith [M.integral_transitionDensity_eq_one hs a]

/-- Every `s ∈ M.states` and `a : A` admits `s' ∈ M.states` with positive transition density. -/
theorem EMDP.exists_pos_transitionDensity (M : EMDP k A) {s : ESpace k} (hs : s ∈ M.states)
    (a : A) : ∃ s' ∈ M.states, 0 < M.transitionDensity s a s' := by
  by_contra h; push Not at h
  have heq : EqOn (M.transitionDensity s a) 0 M.states := fun s' hs' ↦
    le_antisymm (h s' hs') (M.transitionDensity_nonneg hs a hs')
  have hzero : (∫ s' in M.states, M.transitionDensity s a s') = 0 := by
    rw [setIntegral_congr_fun M.measurableSet_states heq]; simp
  linarith [M.integral_transitionDensity_eq_one hs a]

/-- Nonempty state spaces of EMDPs over nonempty action alphabets have nonzero Lebesgue volume. -/
theorem EMDP.volume_states_ne_zero (M : EMDP k A) [Nonempty A] (hne : M.states.Nonempty) :
    volume M.states ≠ 0 := by
  rcases hne with ⟨s, hs⟩; obtain ⟨a⟩ := ‹Nonempty A›; intro hvol
  have hres : volume.restrict M.states = 0 := Measure.restrict_eq_zero.mpr hvol
  have hzero : (∫ s' in M.states, M.transitionDensity s a s') = 0 := by simp [hres]
  linarith [M.integral_transitionDensity_eq_one hs a]

/-- Nonempty state spaces of EMDPs over nonempty action alphabets have positive Lebesgue volume. -/
theorem EMDP.volume_states_pos (M : EMDP k A) [Nonempty A] (hne : M.states.Nonempty) :
    0 < volume M.states := pos_iff_ne_zero.mpr (M.volume_states_ne_zero hne)

end EMDPBasic

/-- An infinite alternating state-action trajectory $x_0 a_0 x_1 a_1 \dots$ over `X` and `A`. -/
@[ext]
structure Trajectory (X A : Type*) where
  /-- The state visited at discrete step `i`. -/
  state : ℕ → X
  /-- The action selected at discrete step `i`. -/
  action : ℕ → A

/-- A trajectory `π` is safe with respect to `φ` if every visited state lies in `φ`. -/
def Trajectory.IsSafe {X A : Type*} (φ : Set X) (π : Trajectory X A) : Prop := ∀ i, π.state i ∈ φ

theorem Trajectory.isSafe_def {X A : Type*} (φ : Set X) (π : Trajectory X A) :
    π.IsSafe φ ↔ ∀ i, π.state i ∈ φ := Iff.rfl

@[simp, grind =]
theorem Trajectory.isSafe_iff {X A : Type*} {φ : Set X} {π : Trajectory X A} :
    π.IsSafe φ ↔ ∀ i, π.state i ∈ φ := Iff.rfl

/-- Safety of trajectories is monotone in the invariant set `φ`. -/
theorem Trajectory.IsSafe.mono {X A : Type*} {φ₁ φ₂ : Set X} {π : Trajectory X A}
    (hφ : φ₁ ⊆ φ₂) (hπ : π.IsSafe φ₁) : π.IsSafe φ₂ := fun i ↦ hφ (hπ i)

section UniformStrategy
variable {k : ℕ} {A : Type*}

/-- Uniform stochastic strategy induced by `σ`, assigning `((σ s).ncard)⁻¹` on `σ s` and `0`
outside `σ s`. -/
noncomputable def uniformStochasticStrategy (σ : ESpace k → Set A) (s : ESpace k) (a : A) : ℝ :=
  (σ s).indicator (fun _ ↦ ((σ s).ncard : ℝ)⁻¹) a

theorem uniformStochasticStrategy_def (σ : ESpace k → Set A) (s : ESpace k) (a : A) :
    uniformStochasticStrategy σ s a = (σ s).indicator (fun _ ↦ ((σ s).ncard : ℝ)⁻¹) a := by
  rfl

theorem uniformStochasticStrategy_apply_of_mem {σ : ESpace k → Set A} {s : ESpace k} {a : A}
    (ha : a ∈ σ s) : uniformStochasticStrategy σ s a = ((σ s).ncard : ℝ)⁻¹ :=
  Set.indicator_of_mem ha _

theorem uniformStochasticStrategy_apply_of_notMem {σ : ESpace k → Set A} {s : ESpace k} {a : A}
    (ha : a ∉ σ s) : uniformStochasticStrategy σ s a = 0 := Set.indicator_of_notMem ha _

theorem uniformStochasticStrategy_nonneg (σ : ESpace k → Set A) (s : ESpace k) (a : A) :
    0 ≤ uniformStochasticStrategy σ s a := Set.indicator_nonneg (fun _ _ ↦ by positivity) a

@[simp, grind =]
theorem uniformStochasticStrategy_pos_iff [Finite A] {σ : ESpace k → Set A} {s : ESpace k}
    {a : A} : 0 < uniformStochasticStrategy σ s a ↔ a ∈ σ s := by
  by_cases ha : a ∈ σ s
  · rw [uniformStochasticStrategy_apply_of_mem ha]
    exact ⟨fun _ ↦ ha, fun _ ↦ inv_pos.mpr
      (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite (σ s))).mpr ⟨a, ha⟩))⟩
  · rw [uniformStochasticStrategy_apply_of_notMem ha]
    exact ⟨fun h ↦ False.elim ((lt_irrefl (0 : ℝ)) h), fun h ↦ False.elim (ha h)⟩

end UniformStrategy

section EMDPTrajectories
variable {k : ℕ} {A : Type*} [Fintype A]

/-- A trajectory `π` is a run of `M` if every state lies in `M.states` and every transition has
strictly positive density. -/
def EMDP.IsRun (M : EMDP k A) (π : Trajectory (ESpace k) A) : Prop :=
  ∀ i, π.state i ∈ M.states ∧ 0 < M.transitionDensity (π.state i) (π.action i) (π.state (i + 1))

theorem EMDP.isRun_def (M : EMDP k A) (π : Trajectory (ESpace k) A) :
    M.IsRun π ↔ ∀ i,
      π.state i ∈ M.states ∧ 0 < M.transitionDensity (π.state i) (π.action i) (π.state (i + 1))
  := by rfl

@[simp, grind =]
theorem EMDP.isRun_iff {M : EMDP k A} {π : Trajectory (ESpace k) A} :
    M.IsRun π ↔ ∀ i,
      π.state i ∈ M.states ∧ 0 < M.transitionDensity (π.state i) (π.action i) (π.state (i + 1)) :=
  Iff.rfl

theorem EMDP.IsRun.state_mem {M : EMDP k A} {π : Trajectory (ESpace k) A} (hπ : M.IsRun π)
    (i : ℕ) : π.state i ∈ M.states := (hπ i).1

theorem EMDP.IsRun.transitionDensity_pos {M : EMDP k A} {π : Trajectory (ESpace k) A}
    (hπ : M.IsRun π) (i : ℕ) :
    0 < M.transitionDensity (π.state i) (π.action i) (π.state (i + 1)) := (hπ i).2

/-- Any initial state `s₀ ∈ M.states` and action schedule `act : ℕ → A` admit an infinite run. -/
theorem EMDP.exists_isRun_of_mem (M : EMDP k A) {s₀ : ESpace k} (hs₀ : s₀ ∈ M.states)
    (act : ℕ → A) :
    ∃ π : Trajectory (ESpace k) A, π.state 0 = s₀ ∧ π.action = act ∧ M.IsRun π := by
  classical
  let nextState : {s // s ∈ M.states} → A → {s' // s' ∈ M.states} := fun s a ↦
    ⟨(M.exists_pos_transitionDensity s.2 a).choose,
      (M.exists_pos_transitionDensity s.2 a).choose_spec.1⟩
  let seq : ℕ → {s // s ∈ M.states} := Nat.rec ⟨s₀, hs₀⟩ (fun i cur ↦ nextState cur (act i))
  exact ⟨⟨fun i ↦ (seq i).1, act⟩, rfl, rfl, fun i ↦
    ⟨(seq i).2, (M.exists_pos_transitionDensity (seq i).2 (act i)).choose_spec.2⟩⟩

/-- A memoryless stochastic strategy `σbar` maps each `s ∈ M.states` to a probability distribution
on `A`. -/
def EMDP.IsStochasticStrategy (M : EMDP k A) (σbar : ESpace k → A → ℝ) : Prop :=
  ∀ s ∈ M.states, (∀ a, 0 ≤ σbar s a) ∧ ∑ a, σbar s a = 1

theorem EMDP.isStochasticStrategy_def (M : EMDP k A) (σbar : ESpace k → A → ℝ) :
    M.IsStochasticStrategy σbar ↔ ∀ s ∈ M.states, (∀ a, 0 ≤ σbar s a) ∧ ∑ a, σbar s a = 1
  := by rfl

@[simp, grind =]
theorem EMDP.isStochasticStrategy_iff {M : EMDP k A} {σbar : ESpace k → A → ℝ} :
    M.IsStochasticStrategy σbar ↔ ∀ s ∈ M.states, (∀ a, 0 ≤ σbar s a) ∧ ∑ a, σbar s a = 1 :=
  Iff.rfl

/-- Under a stochastic strategy on `M`, each action probability at `s ∈ M.states` is at most `1`. -/
theorem EMDP.IsStochasticStrategy.le_one {M : EMDP k A} {σbar : ESpace k → A → ℝ}
    (hσ : M.IsStochasticStrategy σbar) {s : ESpace k} (hs : s ∈ M.states) (a : A) :
    σbar s a ≤ 1 := by
  have hle := Finset.single_le_sum (fun b _ ↦ (hσ s hs).1 b) (Finset.mem_univ a)
  linarith [(hσ s hs).2]

/-- Under a stochastic strategy on `M`, each `s ∈ M.states` has an action of positive weight. -/
theorem EMDP.IsStochasticStrategy.exists_pos {M : EMDP k A} {σbar : ESpace k → A → ℝ}
    (hσ : M.IsStochasticStrategy σbar) {s : ESpace k} (hs : s ∈ M.states) :
    ∃ a : A, 0 < σbar s a := by
  by_contra h; push Not at h
  have hzero := Finset.sum_eq_zero fun a (_ : a ∈ Finset.univ) ↦ le_antisymm (h a) ((hσ s hs).1 a)
  linarith [(hσ s hs).2]

/-- A trajectory `π` is a stochastic outcome of `σbar` if it is a run of `M` and selects actions
of positive probability under `σbar` at every step. -/
def EMDP.IsStochasticOutcome (M : EMDP k A) (σbar : ESpace k → A → ℝ)
    (π : Trajectory (ESpace k) A) : Prop := M.IsRun π ∧ ∀ i, 0 < σbar (π.state i) (π.action i)

theorem EMDP.isStochasticOutcome_def (M : EMDP k A) (σbar : ESpace k → A → ℝ)
    (π : Trajectory (ESpace k) A) :
    M.IsStochasticOutcome σbar π ↔ M.IsRun π ∧ ∀ i, 0 < σbar (π.state i) (π.action i) := by rfl

@[simp, grind =]
theorem EMDP.isStochasticOutcome_iff {M : EMDP k A} {σbar : ESpace k → A → ℝ}
    {π : Trajectory (ESpace k) A} :
    M.IsStochasticOutcome σbar π ↔ M.IsRun π ∧ ∀ i, 0 < σbar (π.state i) (π.action i) := Iff.rfl

/-- Every stochastic strategy on `M` generates an infinite outcome from any `s₀ ∈ M.states`. -/
theorem EMDP.exists_isStochasticOutcome_of_mem {M : EMDP k A} {σbar : ESpace k → A → ℝ}
    (hσ : M.IsStochasticStrategy σbar) {s₀ : ESpace k} (hs₀ : s₀ ∈ M.states) :
    ∃ π : Trajectory (ESpace k) A, π.state 0 = s₀ ∧ M.IsStochasticOutcome σbar π := by
  classical
  let chooseAct : {s // s ∈ M.states} → A := fun s ↦ (hσ.exists_pos s.2).choose
  let nextState : {s // s ∈ M.states} → {s' // s' ∈ M.states} := fun s ↦
    ⟨(M.exists_pos_transitionDensity s.2 (chooseAct s)).choose,
      (M.exists_pos_transitionDensity s.2 (chooseAct s)).choose_spec.1⟩
  let seq : ℕ → {s // s ∈ M.states} := Nat.rec ⟨s₀, hs₀⟩ (fun _ cur ↦ nextState cur)
  exact ⟨⟨fun i ↦ (seq i).1, fun i ↦ chooseAct (seq i)⟩, rfl,
    fun i ↦ ⟨(seq i).2,
      (M.exists_pos_transitionDensity (seq i).2 (chooseAct (seq i))).choose_spec.2⟩,
    fun i ↦ (hσ.exists_pos (seq i).2).choose_spec⟩

/-- A trajectory `π` is an outcome of a nondeterministic strategy `σ` if `π` is a run of `M` and
`π.action i ∈ σ (π.state i)` for all `i`. -/
def EMDP.IsOutcome (M : EMDP k A) (σ : ESpace k → Set A) (π : Trajectory (ESpace k) A) : Prop :=
  M.IsRun π ∧ ∀ i, π.action i ∈ σ (π.state i)

theorem EMDP.isOutcome_def (M : EMDP k A) (σ : ESpace k → Set A) (π : Trajectory (ESpace k) A) :
    M.IsOutcome σ π ↔ M.IsRun π ∧ ∀ i, π.action i ∈ σ (π.state i) := by rfl

@[simp, grind =]
theorem EMDP.isOutcome_iff {M : EMDP k A} {σ : ESpace k → Set A} {π : Trajectory (ESpace k) A} :
    M.IsOutcome σ π ↔ M.IsRun π ∧ ∀ i, π.action i ∈ σ (π.state i) := Iff.rfl

/-- Outcomes are monotone in the nondeterministic strategy `σ` on `M.states`. -/
theorem EMDP.IsOutcome.mono {M : EMDP k A} {σ₁ σ₂ : ESpace k → Set A}
    {π : Trajectory (ESpace k) A} (hσ : ∀ s ∈ M.states, σ₁ s ⊆ σ₂ s) (hπ : M.IsOutcome σ₁ π) :
    M.IsOutcome σ₂ π := ⟨hπ.1, fun i ↦ hσ (π.state i) (hπ.1.state_mem i) (hπ.2 i)⟩

/-- A nondeterministic strategy `σ` is a shield for `M` with respect to `φ` if every outcome of
`σ` is safe with respect to `φ`. -/
def EMDP.IsShield (M : EMDP k A) (φ : Set (ESpace k)) (σ : ESpace k → Set A) : Prop :=
  ∀ π, M.IsOutcome σ π → π.IsSafe φ

theorem EMDP.isShield_def (M : EMDP k A) (φ : Set (ESpace k)) (σ : ESpace k → Set A) :
    M.IsShield φ σ ↔ ∀ π, M.IsOutcome σ π → π.IsSafe φ := by rfl

@[simp, grind =]
theorem EMDP.isShield_iff {M : EMDP k A} {φ : Set (ESpace k)} {σ : ESpace k → Set A} :
    M.IsShield φ σ ↔ ∀ π, M.IsOutcome σ π → π.IsSafe φ := Iff.rfl

/-- Any strategy pointwise refining a shield on `M.states` is again a shield. -/
theorem EMDP.IsShield.of_subset {M : EMDP k A} {φ : Set (ESpace k)} {σ₁ σ₂ : ESpace k → Set A}
    (hσ : ∀ s ∈ M.states, σ₁ s ⊆ σ₂ s) (hshield : M.IsShield φ σ₂) : M.IsShield φ σ₁ :=
  fun π hπ ↦ hshield π (hπ.mono hσ)

/-- Every stochastic outcome of `σbar` supported in `σ` on `M.states` is an outcome of `σ`. -/
theorem EMDP.IsStochasticOutcome.toIsOutcome {M : EMDP k A} {σ : ESpace k → Set A}
    {σbar : ESpace k → A → ℝ} {π : Trajectory (ESpace k) A}
    (hsupp : ∀ s ∈ M.states, ∀ a, 0 < σbar s a → a ∈ σ s) (hπ : M.IsStochasticOutcome σbar π) :
    M.IsOutcome σ π := ⟨hπ.1, fun i ↦ hsupp (π.state i) (hπ.1.state_mem i) (π.action i) (hπ.2 i)⟩

/-- Shielded reinforcement-learning safety guarantee: if `σ` is a shield for `φ` and `σbar` is
supported in `σ` on `M.states`, every stochastic outcome of `σbar` satisfies `φ`. -/
theorem EMDP.IsShield.isSafe_of_isStochasticOutcome {M : EMDP k A} {φ : Set (ESpace k)}
    {σ : ESpace k → Set A} {σbar : ESpace k → A → ℝ} {π : Trajectory (ESpace k) A}
    (hshield : M.IsShield φ σ) (hsupp : ∀ s ∈ M.states, ∀ a, 0 < σbar s a → a ∈ σ s)
    (hπ : M.IsStochasticOutcome σbar π) : π.IsSafe φ := hshield π (hπ.toIsOutcome hsupp)

/-- When `σ s` is nonempty for all `s ∈ M.states`, `uniformStochasticStrategy σ` is a valid
stochastic strategy on `M`. -/
theorem isStochasticStrategy_uniformStochasticStrategy (M : EMDP k A) {σ : ESpace k → Set A}
    (hσ : ∀ s ∈ M.states, (σ s).Nonempty) :
    M.IsStochasticStrategy (uniformStochasticStrategy σ) := by
  classical
  intro s hs; refine ⟨uniformStochasticStrategy_nonneg σ s, ?_⟩
  let Sfin : Finset A := Finset.univ.filter (· ∈ σ s)
  have hcoe : (Sfin : Set A) = σ s := by ext a; simp [Sfin]
  have hcard : (Sfin.card : ℝ) = ((σ s).ncard : ℝ) := by rw [← hcoe, Set.ncard_coe_finset]
  have hne : ((σ s).ncard : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((Set.ncard_pos (Set.toFinite (σ s))).mpr (hσ s hs)).ne'
  calc
    ∑ a : A, uniformStochasticStrategy σ s a
      = ∑ a : A, if a ∈ σ s then ((σ s).ncard : ℝ)⁻¹ else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by simp [uniformStochasticStrategy, Set.indicator_apply]
    _ = ∑ a ∈ Sfin, ((σ s).ncard : ℝ)⁻¹ := by rw [← Finset.sum_filter]
    _ = (Sfin.card : ℝ) * ((σ s).ncard : ℝ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by rw [hcard, mul_inv_cancel₀ hne]

/-- Stochastic outcomes of `uniformStochasticStrategy σ` coincide with outcomes of `σ`. -/
theorem isStochasticOutcome_uniformStochasticStrategy_iff {M : EMDP k A} {σ : ESpace k → Set A}
    {π : Trajectory (ESpace k) A} :
    M.IsStochasticOutcome (uniformStochasticStrategy σ) π ↔ M.IsOutcome σ π := by simp

/-- Every stochastic outcome of `uniformStochasticStrategy σ` for a shield `σ` is safe. -/
theorem EMDP.IsShield.isSafe_uniformStochasticStrategy {M : EMDP k A} {φ : Set (ESpace k)}
    {σ : ESpace k → Set A} {π : Trajectory (ESpace k) A} (hshield : M.IsShield φ σ)
    (hπ : M.IsStochasticOutcome (uniformStochasticStrategy σ) π) : π.IsSafe φ :=
  hshield π (isStochasticOutcome_uniformStochasticStrategy_iff.mp hπ)

end EMDPTrajectories

/-! ### Part 2: Rectangular Grid Partitioning and Induced Cell Transition System -/

section GridCellsOnly
variable {k : ℕ}

/-- Half-open rectangular grid cell $\prod_{i=0}^{k-1} [\omega_i + p_i \gamma_i,
\omega_i + (p_i + 1)\gamma_i)$ in `EuclideanSpace ℝ (Fin k)` for cell index `p : Fin k → ℕ`. -/
def gridCell (γ ω : ESpace k) (p : Fin k → ℕ) : Set (ESpace k) :=
  {s | ∀ i, ω i + (p i : ℝ) * γ i ≤ s i ∧ s i < ω i + ((p i : ℝ) + 1) * γ i}

theorem gridCell_def (γ ω : ESpace k) (p : Fin k → ℕ) :
    gridCell γ ω p =
      {s | ∀ i, ω i + (p i : ℝ) * γ i ≤ s i ∧ s i < ω i + ((p i : ℝ) + 1) * γ i} := by
  rfl

@[simp, grind =]
theorem mem_gridCell_iff {γ ω : ESpace k} {p : Fin k → ℕ} {s : ESpace k} :
    s ∈ gridCell γ ω p ↔
      ∀ i, ω i + (p i : ℝ) * γ i ≤ s i ∧ s i < ω i + ((p i : ℝ) + 1) * γ i := Iff.rfl

/-- Every rectangular grid cell with positive granularity in each dimension is nonempty. -/
theorem gridCell_nonempty {γ ω : ESpace k} (hγ : ∀ i, 0 < γ i) (p : Fin k → ℕ) :
    (gridCell γ ω p).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i ↦ ω i + (p i : ℝ) * γ i), fun i ↦ ?_⟩
  simp only [le_refl, true_and]; linarith [hγ i]

/-- Distinct cell index vectors yield disjoint rectangular grid cells. -/
theorem pairwiseDisjoint_gridCell {γ ω : ESpace k} {p q : Fin k → ℕ} (hpq : p ≠ q) :
    Disjoint (gridCell γ ω p) (gridCell γ ω q) := by
  rw [Set.disjoint_left]; intro s hsp hsq
  rcases Function.ne_iff.mp hpq with ⟨i, hi⟩
  have hpi := hsp i; have hqi := hsq i; have hγpos : 0 < γ i := by linarith
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (p i : ℝ) + 1 ≤ (q i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [mul_le_mul_of_nonneg_right hle hγpos.le]
  · have hle : (q i : ℝ) + 1 ≤ (p i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [mul_le_mul_of_nonneg_right hle hγpos.le]

/-- When all granularities are strictly positive, `gridCell γ ω` is injective. -/
theorem gridCell_injective {γ ω : ESpace k} (hγ : ∀ i, 0 < γ i) :
    Function.Injective (gridCell γ ω) := by
  intro p q heq; by_contra hpq
  rcases gridCell_nonempty hγ p with ⟨s, hs⟩
  exact (Set.disjoint_left.mp (pairwiseDisjoint_gridCell hpq)) hs (heq ▸ hs)

/-- Integer grid coordinate `⌊(s i - ω i) / γ i⌋₊` of state `s` in dimension `i`. -/
noncomputable def cellIndex (γ ω s : ESpace k) (i : Fin k) : ℕ := ⌊(s i - ω i) / γ i⌋₊

theorem cellIndex_def (γ ω s : ESpace k) (i : Fin k) :
    cellIndex γ ω s i = ⌊(s i - ω i) / γ i⌋₊ := by rfl

@[simp, grind =]
theorem cellIndex_apply (γ ω s : ESpace k) (i : Fin k) :
    cellIndex γ ω s i = ⌊(s i - ω i) / γ i⌋₊ := by rfl

/-- The unique rectangular grid cell `[s]_{P_γ^ω}` assigned to state `s`. -/
noncomputable def stateCell (γ ω s : ESpace k) : Set (ESpace k) := gridCell γ ω (cellIndex γ ω s)

theorem stateCell_def (γ ω s : ESpace k) : stateCell γ ω s = gridCell γ ω (cellIndex γ ω s) := by
  rfl

/-- Every state `s` with `ω ≤ s` coordinatewise belongs to `stateCell γ ω s` when `0 < γ`. -/
theorem mem_stateCell {γ ω s : ESpace k} (hγ : ∀ i, 0 < γ i) (hω : ∀ i, ω i ≤ s i) :
    s ∈ stateCell γ ω s := by
  simp only [stateCell, mem_gridCell_iff, cellIndex_apply]; intro i
  have hdiv : 0 ≤ (s i - ω i) / γ i := div_nonneg (sub_nonneg.mpr (hω i)) (hγ i).le
  exact ⟨by linarith [(le_div_iff₀ (hγ i)).mp (Nat.floor_le hdiv)],
    by linarith [(div_lt_iff₀ (hγ i)).mp (Nat.lt_floor_add_one ((s i - ω i) / γ i))]⟩

/-- If `s ∈ gridCell γ ω p`, then `cellIndex γ ω s = p`. -/
theorem eq_cellIndex_of_mem_gridCell {γ ω s : ESpace k} {p : Fin k → ℕ}
    (hs : s ∈ gridCell γ ω p) : cellIndex γ ω s = p := by
  funext i; obtain ⟨hlo, hhi⟩ := hs i; have hγpos : 0 < γ i := by linarith
  have hdiv_lo : (p i : ℝ) ≤ (s i - ω i) / γ i := (le_div_iff₀ hγpos).mpr (by linarith)
  have hdiv_hi : (s i - ω i) / γ i < (p i : ℝ) + 1 := (div_lt_iff₀ hγpos).mpr (by linarith)
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg (p i)) hdiv_lo)).mpr ⟨hdiv_lo, hdiv_hi⟩

/-- If `s ∈ gridCell γ ω p`, then `stateCell γ ω s = gridCell γ ω p`. -/
theorem eq_stateCell_of_mem_gridCell {γ ω s : ESpace k} {p : Fin k → ℕ}
    (hs : s ∈ gridCell γ ω p) : stateCell γ ω s = gridCell γ ω p := by
  rw [stateCell_def, eq_cellIndex_of_mem_gridCell hs]

/-- Active grid $\mathcal{P}_\gamma^\omega$ of rectangular cells overlapping `S`. -/
def gridCells (S : Set (ESpace k)) (γ ω : ESpace k) : Set (Set (ESpace k)) :=
  {C | (∃ p : Fin k → ℕ, C = gridCell γ ω p) ∧ (C ∩ S).Nonempty}

theorem gridCells_def (S : Set (ESpace k)) (γ ω : ESpace k) :
    gridCells S γ ω = {C | (∃ p : Fin k → ℕ, C = gridCell γ ω p) ∧ (C ∩ S).Nonempty} := by rfl

@[simp, grind =]
theorem mem_gridCells_iff {S : Set (ESpace k)} {γ ω : ESpace k} {C : Set (ESpace k)} :
    C ∈ gridCells S γ ω ↔ (∃ p : Fin k → ℕ, C = gridCell γ ω p) ∧ (C ∩ S).Nonempty := Iff.rfl

/-- For `s ∈ S` with `ω ≤ s` and `0 < γ`, `stateCell γ ω s` belongs to `gridCells S γ ω`. -/
theorem stateCell_mem_gridCells {S : Set (ESpace k)} {γ ω s : ESpace k} (hs : s ∈ S)
    (hγ : ∀ i, 0 < γ i) (hω : ∀ i, ω i ≤ s i) : stateCell γ ω s ∈ gridCells S γ ω :=
  ⟨⟨cellIndex γ ω s, rfl⟩, ⟨s, mem_stateCell hγ hω, hs⟩⟩

/-- Any `C ∈ gridCells S γ ω` containing `s` equals `stateCell γ ω s`. -/
theorem eq_stateCell_of_mem_gridCells {S : Set (ESpace k)} {γ ω s : ESpace k}
    {C : Set (ESpace k)} (hC : C ∈ gridCells S γ ω) (hsC : s ∈ C) : C = stateCell γ ω s := by
  rcases hC.1 with ⟨p, rfl⟩; exact (eq_stateCell_of_mem_gridCell hsC).symm

/-- Every `s ∈ S` with `ω ≤ s` lies in a unique cell of `gridCells S γ ω` when `0 < γ`. -/
theorem existsUnique_gridCells_of_mem {S : Set (ESpace k)} {γ ω s : ESpace k} (hs : s ∈ S)
    (hγ : ∀ i, 0 < γ i) (hω : ∀ i, ω i ≤ s i) : ∃! C, C ∈ gridCells S γ ω ∧ s ∈ C :=
  ⟨stateCell γ ω s, ⟨stateCell_mem_gridCells hs hγ hω, mem_stateCell hγ hω⟩,
    fun _ h ↦ eq_stateCell_of_mem_gridCells h.1 h.2⟩

/-- When `S` is bounded and `0 < γ` coordinatewise, `gridCells S γ ω` is finite. -/
theorem finite_gridCells {S : Set (ESpace k)} {γ ω : ESpace k} (hS : Bornology.IsBounded S)
    (hγ : ∀ i, 0 < γ i) : (gridCells S γ ω).Finite := by
  rcases hS.subset_closedBall (0 : ESpace k) with ⟨R, hR⟩
  let B : Fin k → ℕ := fun i ↦ ⌊(R - ω i) / γ i⌋₊
  refine (Set.finite_range
    (fun g : ∀ i : Fin k, Fin (B i + 1) ↦ gridCell γ ω (fun i ↦ (g i : ℕ)))).subset ?_
  rintro C ⟨⟨p, rfl⟩, ⟨s, hsC, hsS⟩⟩
  have hpB : ∀ i, p i ≤ B i := fun i ↦ by
    have hnorm : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hsS
    have hsi : s i ≤ R := (le_abs_self (s i)).trans ((Real.norm_eq_abs (s i)).symm.le.trans
      ((PiLp.norm_apply_le s i).trans hnorm))
    exact Nat.le_floor ((le_div_iff₀ (hγ i)).mpr (by linarith [(hsC i).1]))
  exact ⟨fun i ↦ ⟨p i, Nat.lt_succ_of_le (hpB i)⟩, rfl⟩

/-- Zero-step safe cells $\mathcal{C}_\varphi^0 = \{C \in \mathcal{P}_\gamma^\omega \mid
C \subseteq \varphi\}$. -/
def initSafeCells (S : Set (ESpace k)) (γ ω : ESpace k) (φ : Set (ESpace k)) :
    Set (Set (ESpace k)) := {C ∈ gridCells S γ ω | C ⊆ φ}

theorem initSafeCells_def (S : Set (ESpace k)) (γ ω : ESpace k) (φ : Set (ESpace k)) :
    initSafeCells S γ ω φ = {C ∈ gridCells S γ ω | C ⊆ φ} := by rfl

@[simp, grind =]
theorem mem_initSafeCells_iff {S : Set (ESpace k)} {γ ω : ESpace k} {φ C : Set (ESpace k)} :
    C ∈ initSafeCells S γ ω φ ↔ C ∈ gridCells S γ ω ∧ C ⊆ φ := Iff.rfl

theorem initSafeCells_subset_gridCells (S : Set (ESpace k)) (γ ω : ESpace k)
    (φ : Set (ESpace k)) : initSafeCells S γ ω φ ⊆ gridCells S γ ω := fun _ hC ↦ hC.1

end GridCellsOnly

/-! ### Part 3: Safe Cells Fixed Point, Finite-Step Convergence, Safety Transfer, and Shields -/

section InducedStrategyDefs
variable {k : ℕ} {A : Type*}

/-- Concrete strategy $\sigma(s) = \nu([s]_{\mathcal{P}_\gamma^\omega})$ induced by `ν`. -/
noncomputable def inducedStrategy (γ ω : ESpace k) (ν : Set (ESpace k) → Set A) (s : ESpace k) :
    Set A := ν (stateCell γ ω s)

theorem inducedStrategy_def (γ ω : ESpace k) (ν : Set (ESpace k) → Set A) (s : ESpace k) :
    inducedStrategy γ ω ν s = ν (stateCell γ ω s) := by rfl

@[simp, grind =]
theorem inducedStrategy_apply (γ ω : ESpace k) (ν : Set (ESpace k) → Set A) (s : ESpace k) :
    inducedStrategy γ ω ν s = ν (stateCell γ ω s) := by rfl

/-- Projection of a concrete trajectory `π` onto its sequence of visited grid cells. -/
noncomputable def Trajectory.toCellTrajectory (γ ω : ESpace k) (π : Trajectory (ESpace k) A) :
    Trajectory (Set (ESpace k)) A := ⟨fun i ↦ stateCell γ ω (π.state i), π.action⟩

@[simp, grind =]
theorem Trajectory.toCellTrajectory_state (γ ω : ESpace k) (π : Trajectory (ESpace k) A) (i : ℕ) :
    (π.toCellTrajectory γ ω).state i = stateCell γ ω (π.state i) := by rfl

@[simp, grind =]
theorem Trajectory.toCellTrajectory_action (γ ω : ESpace k) (π : Trajectory (ESpace k) A) :
    (π.toCellTrajectory γ ω).action = π.action := by rfl

end InducedStrategyDefs

private lemma iterate_antitone_subset {α : Type*} (F : Set α →o Set α) {G : Set α}
    (hFG : F G ⊆ G) : ∀ n : ℕ, (F^[n + 1]) G ⊆ (F^[n]) G
  | 0 => hFG
  | n + 1 => by
      simpa only [Function.iterate_succ_apply'] using F.mono (iterate_antitone_subset F hFG n)

private lemma iterate_subset_base {α : Type*} (F : Set α →o Set α) {G : Set α} (hFG : F G ⊆ G) :
    ∀ n : ℕ, (F^[n]) G ⊆ G
  | 0 => Set.Subset.rfl
  | n + 1 => (iterate_antitone_subset F hFG n).trans (iterate_subset_base F hFG n)

private lemma gfp_subset_iterate {α : Type*} (F : Set α →o Set α) {G : Set α} (hgfp : F.gfp ⊆ G) :
    ∀ n : ℕ, F.gfp ⊆ (F^[n]) G
  | 0 => hgfp
  | n + 1 => by
      rw [Function.iterate_succ_apply', ← F.map_gfp]; exact F.mono (gfp_subset_iterate F hgfp n)

private lemma eq_gfp_of_iterate_eq_succ {α : Type*} (F : Set α →o Set α) {G : Set α}
    (hFG : F G ⊆ G) (hgfp : F.gfp ⊆ G) {m n : ℕ} (hmn : m ≤ n)
    (hstab : (F^[m + 1]) G = (F^[m]) G) : (F^[n]) G = F.gfp := by
  have hfix : F ((F^[m]) G) = (F^[m]) G := by rwa [← Function.iterate_succ_apply' F m G]
  have hchain : ∀ d : ℕ, (F^[m + d]) G ⊆ (F^[m]) G := fun d ↦ by
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => rw [← add_assoc]; exact (iterate_antitone_subset F hFG (m + d)).trans ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact Set.Subset.antisymm ((hchain d).trans (F.le_gfp hfix.ge)) (gfp_subset_iterate F hgfp _)

private lemma iterate_ncard_eq_gfp {α : Type*} (F : Set α →o Set α) {G : Set α}
    (hfin : G.Finite) (hFG : F G ⊆ G) (hgfp : F.gfp ⊆ G) : (F^[G.ncard]) G = F.gfp := by
  by_cases hex : ∃ m < G.ncard, (F^[m + 1]) G = (F^[m]) G
  · rcases hex with ⟨m, hm, hstab⟩; exact eq_gfp_of_iterate_eq_succ F hFG hgfp hm.le hstab
  · push Not at hex
    have hcard : ∀ m ≤ G.ncard, ((F^[m]) G).ncard + m ≤ G.ncard := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm; have hm_lt := Nat.lt_of_succ_le hm
          have hssub := ssubset_of_subset_of_ne (iterate_antitone_subset F hFG m) (hex m hm_lt)
          have hlt := Set.ncard_lt_ncard hssub (hfin.subset (iterate_subset_base F hFG m))
          have hih := ih hm_lt.le; omega
    have hzero : ((F^[G.ncard]) G).ncard = 0 := by have := hcard G.ncard le_rfl; omega
    have hemp := (Set.ncard_eq_zero (hfin.subset (iterate_subset_base F hFG G.ncard))).mp hzero
    exact Set.Subset.antisymm (hemp ▸ Set.empty_subset _) (gfp_subset_iterate F hgfp G.ncard)

section CellTransitionAndSafeCells
variable {k : ℕ} {A : Type*} [Fintype A]

/-- Existential positive-density reachability $C \xrightarrow{a} C'$ between cells of
`gridCells M.states γ ω`. -/
def cellReachable (M : EMDP k A) (γ ω : ESpace k) (C : Set (ESpace k)) (a : A)
    (C' : Set (ESpace k)) : Prop :=
  C ∈ gridCells M.states γ ω ∧ C' ∈ gridCells M.states γ ω ∧
    ∃ s ∈ C ∩ M.states, ∃ s' ∈ C' ∩ M.states, 0 < M.transitionDensity s a s'

theorem cellReachable_def (M : EMDP k A) (γ ω : ESpace k) (C : Set (ESpace k)) (a : A)
    (C' : Set (ESpace k)) : cellReachable M γ ω C a C' ↔
      C ∈ gridCells M.states γ ω ∧ C' ∈ gridCells M.states γ ω ∧
        ∃ s ∈ C ∩ M.states, ∃ s' ∈ C' ∩ M.states, 0 < M.transitionDensity s a s'
  := by rfl

@[simp, grind =]
theorem cellReachable_iff {M : EMDP k A} {γ ω : ESpace k} {C : Set (ESpace k)} {a : A}
    {C' : Set (ESpace k)} : cellReachable M γ ω C a C' ↔
      C ∈ gridCells M.states γ ω ∧ C' ∈ gridCells M.states γ ω ∧
        ∃ s ∈ C ∩ M.states, ∃ s' ∈ C' ∩ M.states, 0 < M.transitionDensity s a s' := Iff.rfl

/-- Every active cell `C ∈ gridCells M.states γ ω` and action `a : A` has a reachable successor
cell `C' ∈ gridCells M.states γ ω` whenever `0 < γ` and `ω` bounds `M.states` from below. -/
theorem exists_cellReachable (M : EMDP k A) {γ ω : ESpace k} (hγ : ∀ i, 0 < γ i)
    (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i) {C : Set (ESpace k)} (hC : C ∈ gridCells M.states γ ω)
    (a : A) : ∃ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' := by
  rcases hC.2 with ⟨s, hsC, hsM⟩
  rcases M.exists_pos_transitionDensity hsM a with ⟨s', hs'M, hpos⟩
  have hC' := stateCell_mem_gridCells hs'M hγ (hω s' hs'M)
  exact ⟨stateCell γ ω s', hC', hC, hC', s, ⟨hsC, hsM⟩, s',
    ⟨mem_stateCell hγ (hω s' hs'M), hs'M⟩, hpos⟩

/-- Monotone one-step controllable safety operator
$X \mapsto \mathcal{C}_\varphi^0 \cap \{C \in \mathcal{P}_\gamma^\omega \mid \exists a \in A,\
\forall C' \in \mathcal{P}_\gamma^\omega,\ C \xrightarrow{a} C' \implies C' \in X\}$. -/
def safeStepOrderHom (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k)) :
    Set (Set (ESpace k)) →o Set (Set (ESpace k)) where
  toFun X := initSafeCells M.states γ ω φ ∩
    {C ∈ gridCells M.states γ ω |
      ∃ a : A, ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → C' ∈ X}
  monotone' _ _ hXY _ hC :=
    let ⟨a, ha⟩ := hC.2.2; ⟨hC.1, hC.2.1, a, fun C' hC' hr ↦ hXY (ha C' hC' hr)⟩

theorem safeStepOrderHom_apply (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (X : Set (Set (ESpace k))) : safeStepOrderHom M γ ω φ X =
      initSafeCells M.states γ ω φ ∩
        {C ∈ gridCells M.states γ ω |
          ∃ a : A, ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → C' ∈ X} :=
  by rfl

@[simp, grind =]
theorem mem_safeStepOrderHom_iff {M : EMDP k A} {γ ω : ESpace k} {φ : Set (ESpace k)}
    {X : Set (Set (ESpace k))} {C : Set (ESpace k)} : C ∈ safeStepOrderHom M γ ω φ X ↔
      C ∈ initSafeCells M.states γ ω φ ∧ C ∈ gridCells M.states γ ω ∧
        ∃ a : A, ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → C' ∈ X := Iff.rfl

theorem safeStepOrderHom_subset_initSafeCells (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (X : Set (Set (ESpace k))) : safeStepOrderHom M γ ω φ X ⊆ initSafeCells M.states γ ω φ :=
  fun _ hC ↦ ((mem_safeStepOrderHom_iff (M := M)).mp hC).1

theorem safeStepOrderHom_subset_gridCells (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (X : Set (Set (ESpace k))) : safeStepOrderHom M γ ω φ X ⊆ gridCells M.states γ ω :=
  fun _ hC ↦ ((mem_safeStepOrderHom_iff (M := M)).mp hC).1.1

/-- Maximal set of safe cells $\mathcal{C}_\varphi$, defined as the greatest fixed point of
`safeStepOrderHom M γ ω φ`. -/
def safeCells (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k)) : Set (Set (ESpace k)) :=
  (safeStepOrderHom M γ ω φ).gfp

theorem safeCells_def (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k)) :
    safeCells M γ ω φ = (safeStepOrderHom M γ ω φ).gfp := by rfl

/-- Exact fixed-point identity characterizing `safeCells M γ ω φ`. -/
theorem safeCells_eq (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k)) :
    safeCells M γ ω φ = initSafeCells M.states γ ω φ ∩
      {C ∈ gridCells M.states γ ω |
        ∃ a : A, ∀ C' ∈ gridCells M.states γ ω,
          cellReachable M γ ω C a C' → C' ∈ safeCells M γ ω φ} :=
  ((safeStepOrderHom M γ ω φ).map_gfp).symm

theorem safeCells_subset_initSafeCells (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k)) :
    safeCells M γ ω φ ⊆ initSafeCells M.states γ ω φ := by
  rw [safeCells_eq M]; exact Set.inter_subset_left

theorem safeCells_subset_gridCells (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k)) :
    safeCells M γ ω φ ⊆ gridCells M.states γ ω :=
  (safeCells_subset_initSafeCells M γ ω φ).trans (initSafeCells_subset_gridCells _ _ _ _)

/-- Any cell not contained in `φ` is immediately excluded from `safeCells M γ ω φ`. -/
theorem notMem_safeCells_of_not_subset (M : EMDP k A) (γ ω : ESpace k) {φ C : Set (ESpace k)}
    (hC : ¬ C ⊆ φ) : C ∉ safeCells M γ ω φ :=
  fun hmem ↦ hC (safeCells_subset_initSafeCells M γ ω φ hmem).2

/-- Coinduction principle: every post-fixed point `X ⊆ safeStepOrderHom M γ ω φ X` is contained
in `safeCells M γ ω φ`. -/
theorem subset_safeCells_of_postFixed (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    {X : Set (Set (ESpace k))} (hX : X ⊆ safeStepOrderHom M γ ω φ X) : X ⊆ safeCells M γ ω φ :=
  (safeStepOrderHom M γ ω φ).le_gfp hX

/-- Every fixed point of `safeStepOrderHom M γ ω φ` is contained in `safeCells M γ ω φ`. -/
theorem le_safeCells_of_fixed (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    {X : Set (Set (ESpace k))} (hX : safeStepOrderHom M γ ω φ X = X) : X ⊆ safeCells M γ ω φ :=
  (safeStepOrderHom M γ ω φ).le_gfp hX.ge

/-- Tarski maximality: `safeCells M γ ω φ` is the greatest fixed point of
`safeStepOrderHom M γ ω φ`. -/
theorem isGreatest_safeCells (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k)) :
    IsGreatest (Function.fixedPoints (safeStepOrderHom M γ ω φ)) (safeCells M γ ω φ) :=
  (safeStepOrderHom M γ ω φ).isGreatest_gfp

private lemma safeStepOrderHom_univ_eq_gridCells (M : EMDP k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) :
    safeStepOrderHom M γ ω φ Set.univ = safeStepOrderHom M γ ω φ (gridCells M.states γ ω) := by
  ext C; exact ⟨fun ⟨h0, hg, a, _⟩ ↦ ⟨h0, hg, a, fun _ hC' _ ↦ hC'⟩,
    fun ⟨h0, hg, a, _⟩ ↦ ⟨h0, hg, a, fun _ _ _ ↦ Set.mem_univ _⟩⟩

/-- Finite-step Tarski convergence from `gridCells M.states γ ω` in `(gridCells M.states γ ω).ncard`
iterations when `0 < γ` coordinatewise. -/
theorem iterate_ncard_safeStepOrderHom_gridCells (M : EMDP k A) {γ ω : ESpace k}
    (φ : Set (ESpace k)) (hγ : ∀ i, 0 < γ i) :
    ((safeStepOrderHom M γ ω φ)^[(gridCells M.states γ ω).ncard]) (gridCells M.states γ ω) =
      safeCells M γ ω φ :=
  iterate_ncard_eq_gfp (safeStepOrderHom M γ ω φ) (finite_gridCells M.isBounded_states hγ)
    (safeStepOrderHom_subset_gridCells M γ ω φ _) (safeCells_subset_gridCells M γ ω φ)

/-- Finite-step Tarski convergence from `Set.univ` in `(gridCells M.states γ ω).ncard + 1`
iterations when `0 < γ` coordinatewise. -/
theorem iterate_ncard_succ_safeStepOrderHom_univ (M : EMDP k A) {γ ω : ESpace k}
    (φ : Set (ESpace k)) (hγ : ∀ i, 0 < γ i) :
    ((safeStepOrderHom M γ ω φ)^[(gridCells M.states γ ω).ncard + 1]) Set.univ =
      safeCells M γ ω φ := by
  rw [Function.iterate_succ_apply, safeStepOrderHom_univ_eq_gridCells,
    ← Function.iterate_succ_apply, Function.iterate_succ_apply',
    iterate_ncard_safeStepOrderHom_gridCells M φ hγ, safeCells_def,
    (safeStepOrderHom M γ ω φ).map_gfp]

/-- Cell-level run of the finite labeled transition system induced by `M`, `γ`, and `ω`. -/
def IsCellRun (M : EMDP k A) (γ ω : ESpace k) (πc : Trajectory (Set (ESpace k)) A) : Prop :=
  ∀ i, cellReachable M γ ω (πc.state i) (πc.action i) (πc.state (i + 1))

theorem isCellRun_def (M : EMDP k A) (γ ω : ESpace k) (πc : Trajectory (Set (ESpace k)) A) :
    IsCellRun M γ ω πc ↔ ∀ i, cellReachable M γ ω (πc.state i) (πc.action i) (πc.state (i + 1))
  := by rfl

@[simp, grind =]
theorem isCellRun_iff {M : EMDP k A} {γ ω : ESpace k} {πc : Trajectory (Set (ESpace k)) A} :
    IsCellRun M γ ω πc ↔ ∀ i, cellReachable M γ ω (πc.state i) (πc.action i) (πc.state (i + 1)) :=
  Iff.rfl

theorem IsCellRun.state_mem_gridCells {M : EMDP k A} {γ ω : ESpace k}
    {πc : Trajectory (Set (ESpace k)) A} (hπc : IsCellRun M γ ω πc) (i : ℕ) :
    πc.state i ∈ gridCells M.states γ ω := (hπc i).1

/-- Cell-level outcome of a nondeterministic cell strategy `ν`. -/
def IsCellOutcome (M : EMDP k A) (γ ω : ESpace k) (ν : Set (ESpace k) → Set A)
    (πc : Trajectory (Set (ESpace k)) A) : Prop :=
  IsCellRun M γ ω πc ∧ ∀ i, πc.action i ∈ ν (πc.state i)

theorem isCellOutcome_def (M : EMDP k A) (γ ω : ESpace k) (ν : Set (ESpace k) → Set A)
    (πc : Trajectory (Set (ESpace k)) A) :
    IsCellOutcome M γ ω ν πc ↔ IsCellRun M γ ω πc ∧ ∀ i, πc.action i ∈ ν (πc.state i) := by rfl

@[simp, grind =]
theorem isCellOutcome_iff {M : EMDP k A} {γ ω : ESpace k} {ν : Set (ESpace k) → Set A}
    {πc : Trajectory (Set (ESpace k)) A} :
    IsCellOutcome M γ ω ν πc ↔ IsCellRun M γ ω πc ∧ ∀ i, πc.action i ∈ ν (πc.state i) := Iff.rfl

/-- A cell-level strategy `ν` is a shield on the abstract cell transition system with respect to
`φ` if every cell outcome of `ν` stays inside `initSafeCells M.states γ ω φ`. -/
def IsCellShield (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (ν : Set (ESpace k) → Set A) : Prop :=
  ∀ πc, IsCellOutcome M γ ω ν πc → πc.IsSafe (initSafeCells M.states γ ω φ)

theorem isCellShield_def (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k))
    (ν : Set (ESpace k) → Set A) : IsCellShield M γ ω φ ν ↔
      ∀ πc, IsCellOutcome M γ ω ν πc → πc.IsSafe (initSafeCells M.states γ ω φ) := by rfl

@[simp, grind =]
theorem isCellShield_iff {M : EMDP k A} {γ ω : ESpace k} {φ : Set (ESpace k)}
    {ν : Set (ESpace k) → Set A} : IsCellShield M γ ω φ ν ↔
      ∀ πc, IsCellOutcome M γ ω ν πc → πc.IsSafe (initSafeCells M.states γ ω φ) := Iff.rfl

/-- Every concrete run of `M` projects via `Trajectory.toCellTrajectory` to a cell run when `0 < γ`
and `ω` bounds `M.states` from below. -/
theorem EMDP.IsRun.isCellRun_toCellTrajectory {M : EMDP k A} {γ ω : ESpace k}
    {π : Trajectory (ESpace k) A} (hγ : ∀ i, 0 < γ i) (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i)
    (hπ : M.IsRun π) : IsCellRun M γ ω (π.toCellTrajectory γ ω) := fun i ↦ by
  have hs := hπ.state_mem i; have hs' := hπ.state_mem (i + 1)
  exact ⟨stateCell_mem_gridCells hs hγ (hω _ hs), stateCell_mem_gridCells hs' hγ (hω _ hs'),
    π.state i, ⟨mem_stateCell hγ (hω _ hs), hs⟩,
    π.state (i + 1), ⟨mem_stateCell hγ (hω _ hs'), hs'⟩, hπ.transitionDensity_pos i⟩

/-- Every concrete outcome of `inducedStrategy γ ω ν` projects to a cell outcome of `ν`. -/
theorem EMDP.IsOutcome.isCellOutcome_toCellTrajectory {M : EMDP k A} {γ ω : ESpace k}
    {ν : Set (ESpace k) → Set A} {π : Trajectory (ESpace k) A} (hγ : ∀ i, 0 < γ i)
    (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i) (hπ : M.IsOutcome (inducedStrategy γ ω ν) π) :
    IsCellOutcome M γ ω ν (π.toCellTrajectory γ ω) :=
  ⟨hπ.1.isCellRun_toCellTrajectory hγ hω, hπ.2⟩

/-- Safety transfer from the finite cell transition system to the continuous EMDP: if `ν` is a
cell shield for `M`, `γ`, `ω`, and `φ`, with `0 < γ` and `ω ≤ s` on `M.states`, then
`inducedStrategy γ ω ν` is a concrete shield for `M` with respect to `φ`. -/
theorem safety_transfer (M : EMDP k A) {γ ω : ESpace k} {φ : Set (ESpace k)}
    {ν : Set (ESpace k) → Set A} (hγ : ∀ i, 0 < γ i) (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i)
    (hν : IsCellShield M γ ω φ ν) : M.IsShield φ (inducedStrategy γ ω ν) := fun π hπ i ↦
  (hν (π.toCellTrajectory γ ω)
    (EMDP.IsOutcome.isCellOutcome_toCellTrajectory (M := M) hγ hω hπ) i).2
    (mem_stateCell hγ (hω _ (hπ.1.state_mem i)))

/-- Literal one-step permissive strategy formula
$\{a \in A \mid \forall C' \in \mathcal{P}_\gamma^\omega,\ C \xrightarrow{a} C' \implies
C' \in \mathcal{C}_\varphi\}$ without an initial-cell membership guard. -/
def rawPermissiveStrategy (M : EMDP k A) (γ ω : ESpace k) (φ C : Set (ESpace k)) : Set A :=
  {a : A | ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → C' ∈ safeCells M γ ω φ}

theorem rawPermissiveStrategy_def (M : EMDP k A) (γ ω : ESpace k) (φ C : Set (ESpace k)) :
    rawPermissiveStrategy M γ ω φ C =
      {a : A | ∀ C' ∈ gridCells M.states γ ω,
        cellReachable M γ ω C a C' → C' ∈ safeCells M γ ω φ} := by rfl

@[simp, grind =]
theorem mem_rawPermissiveStrategy_iff {M : EMDP k A} {γ ω : ESpace k} {φ C : Set (ESpace k)}
    {a : A} : a ∈ rawPermissiveStrategy M γ ω φ C ↔
      ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → C' ∈ safeCells M γ ω φ :=
  Iff.rfl

/-- Every cell outcome of `rawPermissiveStrategy` lands in `safeCells M γ ω φ` at all steps
`i + 1`, regardless of its initial cell. -/
theorem mem_safeCells_succ_of_isCellOutcome_rawPermissiveStrategy {M : EMDP k A} {γ ω : ESpace k}
    {φ : Set (ESpace k)} {πc : Trajectory (Set (ESpace k)) A}
    (hπc : IsCellOutcome M γ ω (rawPermissiveStrategy M γ ω φ) πc) (i : ℕ) :
    πc.state (i + 1) ∈ safeCells M γ ω φ := hπc.2 i (πc.state (i + 1)) (hπc.1 i).2.1 (hπc.1 i)

/-- Any cell outcome of `rawPermissiveStrategy` starting in `safeCells M γ ω φ` remains in
`safeCells M γ ω φ` for all `i ≥ 0`. -/
theorem isSafe_safeCells_of_isCellOutcome_rawPermissiveStrategy {M : EMDP k A} {γ ω : ESpace k}
    {φ : Set (ESpace k)} {πc : Trajectory (Set (ESpace k)) A}
    (hπc : IsCellOutcome M γ ω (rawPermissiveStrategy M γ ω φ) πc)
    (h0 : πc.state 0 ∈ safeCells M γ ω φ) : πc.IsSafe (safeCells M γ ω φ)
  | 0 => h0
  | i + 1 => mem_safeCells_succ_of_isCellOutcome_rawPermissiveStrategy hπc i

/-- Repaired most permissive cell shield $\nu_\varphi(C) = \{a \in A \mid C \in \mathcal{C}_\varphi
\wedge \forall C' \in \mathcal{P}_\gamma^\omega,\ C \xrightarrow{a} C' \implies
C' \in \mathcal{C}_\varphi\}$. -/
def mostPermissiveShield (M : EMDP k A) (γ ω : ESpace k) (φ C : Set (ESpace k)) : Set A :=
  {a : A | C ∈ safeCells M γ ω φ ∧
    ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → C' ∈ safeCells M γ ω φ}

theorem mostPermissiveShield_def (M : EMDP k A) (γ ω : ESpace k) (φ C : Set (ESpace k)) :
    mostPermissiveShield M γ ω φ C =
      {a : A | C ∈ safeCells M γ ω φ ∧
        ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → C' ∈ safeCells M γ ω φ} :=
  by rfl

@[simp, grind =]
theorem mem_mostPermissiveShield_iff {M : EMDP k A} {γ ω : ESpace k} {φ C : Set (ESpace k)}
    {a : A} : a ∈ mostPermissiveShield M γ ω φ C ↔ C ∈ safeCells M γ ω φ ∧
      ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → C' ∈ safeCells M γ ω φ :=
  Iff.rfl

/-- On every safe cell `C ∈ safeCells M γ ω φ`, `mostPermissiveShield` equals
`rawPermissiveStrategy`. -/
theorem mostPermissiveShield_eq_rawPermissiveStrategy_of_mem {M : EMDP k A} {γ ω : ESpace k}
    {φ C : Set (ESpace k)} (hC : C ∈ safeCells M γ ω φ) :
    mostPermissiveShield M γ ω φ C = rawPermissiveStrategy M γ ω φ C := by ext a; simp [hC]

/-- Outside `safeCells M γ ω φ`, `mostPermissiveShield` is empty. -/
theorem mostPermissiveShield_eq_empty_of_notMem {M : EMDP k A} {γ ω : ESpace k}
    {φ C : Set (ESpace k)} (hC : C ∉ safeCells M γ ω φ) :
    mostPermissiveShield M γ ω φ C = ∅ := by ext a; simp [hC]

/-- `mostPermissiveShield M γ ω φ C` is nonempty if and only if `C ∈ safeCells M γ ω φ`. -/
@[simp, grind =]
theorem mostPermissiveShield_nonempty_iff {M : EMDP k A} {γ ω : ESpace k}
    {φ C : Set (ESpace k)} :
    (mostPermissiveShield M γ ω φ C).Nonempty ↔ C ∈ safeCells M γ ω φ := by
  refine ⟨fun ⟨_, ha⟩ ↦ ha.1, fun hC ↦ ?_⟩
  have hfp := hC; rw [safeCells_eq] at hfp; rcases hfp.2.2 with ⟨a, ha⟩; exact ⟨a, hC, ha⟩

/-- `mostPermissiveShield M γ ω φ` is unconditionally a cell shield. -/
theorem isCellShield_mostPermissiveShield (M : EMDP k A) (γ ω : ESpace k) (φ : Set (ESpace k)) :
    IsCellShield M γ ω φ (mostPermissiveShield M γ ω φ) :=
  fun _ hπc i ↦ safeCells_subset_initSafeCells M γ ω φ (hπc.2 i).1

/-- When `0 < γ` and `ω ≤ s` on `M.states`, `mostPermissiveShield` induces a concrete EMDP
shield. -/
theorem isShield_inducedStrategy_mostPermissiveShield (M : EMDP k A) {γ ω : ESpace k}
    (φ : Set (ESpace k)) (hγ : ∀ i, 0 < γ i) (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i) :
    M.IsShield φ (inducedStrategy γ ω (mostPermissiveShield M γ ω φ)) :=
  safety_transfer M hγ hω (isCellShield_mostPermissiveShield M γ ω φ)

/-- A cell strategy `ν` is non-blocking on `gridCells M.states γ ω` if from every cell where `ν`
is nonempty, every `ν`-allowed reachable successor cell also has nonempty `ν`. -/
def IsNonBlockingCellStrategy (M : EMDP k A) (γ ω : ESpace k)
    (ν : Set (ESpace k) → Set A) : Prop :=
  ∀ C ∈ gridCells M.states γ ω, (ν C).Nonempty →
    ∀ a ∈ ν C, ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → (ν C').Nonempty

theorem isNonBlockingCellStrategy_def (M : EMDP k A) (γ ω : ESpace k)
    (ν : Set (ESpace k) → Set A) : IsNonBlockingCellStrategy M γ ω ν ↔
      ∀ C ∈ gridCells M.states γ ω, (ν C).Nonempty →
        ∀ a ∈ ν C, ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → (ν C').Nonempty
  := by rfl

@[simp, grind =]
theorem isNonBlockingCellStrategy_iff {M : EMDP k A} {γ ω : ESpace k}
    {ν : Set (ESpace k) → Set A} : IsNonBlockingCellStrategy M γ ω ν ↔
      ∀ C ∈ gridCells M.states γ ω, (ν C).Nonempty →
        ∀ a ∈ ν C, ∀ C' ∈ gridCells M.states γ ω, cellReachable M γ ω C a C' → (ν C').Nonempty :=
  Iff.rfl

/-- `mostPermissiveShield M γ ω φ` is a non-blocking cell strategy. -/
theorem isNonBlockingCellStrategy_mostPermissiveShield (M : EMDP k A) (γ ω : ESpace k)
    (φ : Set (ESpace k)) : IsNonBlockingCellStrategy M γ ω (mostPermissiveShield M γ ω φ) :=
  fun _ _ _ _ ha C' hC' hr ↦ (mostPermissiveShield_nonempty_iff (M := M)).mpr (ha.2 C' hC' hr)

/-- Every active cell where a non-blocking strategy `ν` is nonempty initiates an infinite cell
outcome of `ν` when `0 < γ` and `ω` bounds `M.states` from below. -/
theorem IsNonBlockingCellStrategy.exists_isCellOutcome_of_nonempty {M : EMDP k A} {γ ω : ESpace k}
    {ν : Set (ESpace k) → Set A} (hγ : ∀ i, 0 < γ i) (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i)
    (hnb : IsNonBlockingCellStrategy M γ ω ν) {C₀ : Set (ESpace k)}
    (hC₀ : C₀ ∈ gridCells M.states γ ω) (hne₀ : (ν C₀).Nonempty) :
    ∃ πc : Trajectory (Set (ESpace k)) A, πc.state 0 = C₀ ∧ IsCellOutcome M γ ω ν πc := by
  classical
  let Active := {C : Set (ESpace k) // C ∈ gridCells M.states γ ω ∧ (ν C).Nonempty}
  let actOf : Active → A := fun C ↦ C.2.2.choose
  let nextCell : Active → Active := fun C ↦
    let hEx := exists_cellReachable M hγ hω C.2.1 (actOf C)
    ⟨hEx.choose, hEx.choose_spec.1, hnb C.1 C.2.1 C.2.2 (actOf C) C.2.2.choose_spec
      hEx.choose hEx.choose_spec.1 hEx.choose_spec.2⟩
  let seq : ℕ → Active := Nat.rec ⟨C₀, hC₀, hne₀⟩ (fun _ cur ↦ nextCell cur)
  exact ⟨⟨fun i ↦ (seq i).1, fun i ↦ actOf (seq i)⟩, rfl,
    fun i ↦ (exists_cellReachable M hγ hω (seq i).2.1 (actOf (seq i))).choose_spec.2,
    fun i ↦ (seq i).2.2.choose_spec⟩

/-- Pointwise maximality: `mostPermissiveShield` contains every non-blocking cell shield `ν` on
`gridCells M.states γ ω` when `0 < γ` and `ω` bounds `M.states` from below. -/
theorem subset_mostPermissiveShield_of_isCellShield_of_isNonBlocking {M : EMDP k A}
    {γ ω : ESpace k} {φ : Set (ESpace k)} {ν : Set (ESpace k) → Set A} (hγ : ∀ i, 0 < γ i)
    (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i) (hν : IsCellShield M γ ω φ ν)
    (hnb : IsNonBlockingCellStrategy M γ ω ν) :
    ∀ C ∈ gridCells M.states γ ω, ν C ⊆ mostPermissiveShield M γ ω φ C := by
  let X : Set (Set (ESpace k)) := {C ∈ gridCells M.states γ ω | (ν C).Nonempty}
  have hXsafe : X ⊆ safeCells M γ ω φ := subset_safeCells_of_postFixed M γ ω φ fun C ⟨hCg, hne⟩ ↦ by
    rcases hnb.exists_isCellOutcome_of_nonempty hγ hω hCg hne with ⟨πc, h0, hπc⟩
    rcases hne with ⟨a, ha⟩
    exact ⟨h0 ▸ hν πc hπc 0, hCg, a, fun C' hC' hr ↦ ⟨hC', hnb C hCg ⟨a, ha⟩ a ha C' hC' hr⟩⟩
  exact fun C hCg a ha ↦ ⟨hXsafe ⟨hCg, ⟨a, ha⟩⟩,
    fun C' hC' hr ↦ hXsafe ⟨hC', hnb C hCg ⟨a, ha⟩ a ha C' hC' hr⟩⟩

/-- Every concrete strategy induced by a non-blocking cell shield `ν` is pointwise contained on
`M.states` in the concrete shield induced by `mostPermissiveShield M γ ω φ`. -/
theorem inducedStrategy_subset_mostPermissiveShield {M : EMDP k A} {γ ω : ESpace k}
    {φ : Set (ESpace k)} {ν : Set (ESpace k) → Set A} (hγ : ∀ i, 0 < γ i)
    (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i) (hν : IsCellShield M γ ω φ ν)
    (hnb : IsNonBlockingCellStrategy M γ ω ν) : ∀ s ∈ M.states,
      inducedStrategy γ ω ν s ⊆ inducedStrategy γ ω (mostPermissiveShield M γ ω φ) s :=
  fun s hs ↦ subset_mostPermissiveShield_of_isCellShield_of_isNonBlocking hγ hω hν hnb
    (stateCell γ ω s) (stateCell_mem_gridCells hs hγ (hω s hs))

end CellTransitionAndSafeCells

/-! ### Part 4: Query Granularity and Grid-Refinement Monotonicity -/

section QueryGranularity
variable {k : ℕ}

/-- Grid granularity vector $\gamma_i = (u_i - l_i) / N_i$ computed from query lower bounds `l`,
upper bounds `u`, and positive cell counts `numCells`. -/
noncomputable def queryGranularity (lower upper : ESpace k) (numCells : Fin k → ℕ) : ESpace k :=
  WithLp.toLp 2 fun i ↦ (upper i - lower i) / (numCells i : ℝ)

@[simp, grind =]
theorem queryGranularity_apply (lower upper : ESpace k) (numCells : Fin k → ℕ) (i : Fin k) :
    queryGranularity lower upper numCells i = (upper i - lower i) / (numCells i : ℝ) := by rfl

/-- `queryGranularity` is strictly positive when `lower < upper` and `0 < numCells`. -/
theorem queryGranularity_pos {lower upper : ESpace k} {numCells : Fin k → ℕ}
    (hlu : ∀ i, lower i < upper i) (hN : ∀ i, 0 < numCells i) (i : Fin k) :
    0 < queryGranularity lower upper numCells i :=
  div_pos (sub_pos.mpr (hlu i)) (Nat.cast_pos.mpr (hN i))

/-- Under an integer grid subdivision $\gamma_{\mathrm{coarse}, i} = m_i \gamma_{\mathrm{fine}, i}$
with $m_i > 0$, `gridCell γf ω p` lies inside `gridCell γc ω (fun i ↦ p i / m i)`. -/
theorem gridCell_subset_of_subdivision {γf γc ω : ESpace k} {m : Fin k → ℕ} (hγf : ∀ i, 0 < γf i)
    (hm : ∀ i, 0 < m i) (hsub : ∀ i, γc i = (m i : ℝ) * γf i) (p : Fin k → ℕ) :
    gridCell γf ω p ⊆ gridCell γc ω (fun i ↦ p i / m i) := by
  intro s hs i; obtain ⟨hlo, hhi⟩ := hs i
  have hle_div : ((p i / m i : ℕ) : ℝ) * (m i : ℝ) ≤ (p i : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (p i) (m i)
  have hlt_div : (p i : ℝ) + 1 ≤ (((p i / m i : ℕ) : ℝ) + 1) * (m i : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by simpa [mul_comm] using Nat.lt_mul_div_succ (p i) (hm i))
  refine ⟨?_, ?_⟩
  · have h1 : ((p i / m i : ℕ) * (m i : ℝ)) * γf i ≤ (p i : ℝ) * γf i :=
      mul_le_mul_of_nonneg_right hle_div (hγf i).le
    rw [mul_assoc, ← hsub i] at h1; linarith
  · have h2 : ((p i : ℝ) + 1) * γf i ≤ (((p i / m i : ℕ) + 1) * (m i : ℝ)) * γf i :=
      mul_le_mul_of_nonneg_right hlt_div (hγf i).le
    rw [mul_assoc, ← hsub i] at h2; linarith

end QueryGranularity

section GridRefinement
variable {k : ℕ} {A : Type*} [Fintype A]

/-- Grid-refinement monotonicity: subdividing a coarse grid `γc` by positive integer factors `m`
(`γc i = m i * γf i`) yields a fine `mostPermissiveShield` at least as permissive on `M.states`. -/
theorem inducedStrategy_mostPermissiveShield_subset_of_subdivision (M : EMDP k A)
    {γf γc ω : ESpace k} {φ : Set (ESpace k)} {m : Fin k → ℕ} (hγf : ∀ i, 0 < γf i)
    (hm : ∀ i, 0 < m i) (hsub : ∀ i, γc i = (m i : ℝ) * γf i)
    (hω : ∀ s ∈ M.states, ∀ i, ω i ≤ s i) : ∀ s ∈ M.states,
      inducedStrategy γc ω (mostPermissiveShield M γc ω φ) s ⊆
        inducedStrategy γf ω (mostPermissiveShield M γf ω φ) s := by
  have hγc : ∀ i, 0 < γc i := fun i ↦ hsub i ▸ mul_pos (Nat.cast_pos.mpr (hm i)) (hγf i)
  let Xf := {Cf ∈ gridCells M.states γf ω | ∃ Cc ∈ safeCells M γc ω φ, Cf ⊆ Cc}
  have hXf_safe : Xf ⊆ safeCells M γf ω φ := subset_safeCells_of_postFixed M γf ω φ
    fun Cf ⟨hCfg, Cc, hCcSafe, hCfCc⟩ ↦ by
      have hCcInit := safeCells_subset_initSafeCells M γc ω φ hCcSafe
      have hCcEq := hCcSafe; rw [safeCells_eq] at hCcEq; rcases hCcEq.2.2 with ⟨a, ha⟩
      refine ⟨⟨hCfg, hCfCc.trans hCcInit.2⟩, hCfg, a, fun Cf' hCf'g hreach ↦ ⟨hCf'g, ?_⟩⟩
      rcases hCf'g.1 with ⟨pf', rfl⟩
      have hsub' := gridCell_subset_of_subdivision (ω := ω) hγf hm hsub pf'
      rcases hreach.2.2 with ⟨s₀, ⟨hs₀Cf, hs₀M⟩, s₁, ⟨hs₁Cf', hs₁M⟩, hpos⟩
      have hCc'g : gridCell γc ω (fun i ↦ pf' i / m i) ∈ gridCells M.states γc ω :=
        ⟨⟨_, rfl⟩, ⟨s₁, hsub' hs₁Cf', hs₁M⟩⟩
      exact ⟨_, ha _ hCc'g ⟨hCcInit.1, hCc'g, s₀, ⟨hCfCc hs₀Cf, hs₀M⟩, s₁,
        ⟨hsub' hs₁Cf', hs₁M⟩, hpos⟩, hsub'⟩
  intro s hs a ha
  have hs_f := mem_stateCell hγf (hω s hs)
  have hsub_s : stateCell γf ω s ⊆ stateCell γc ω s := by
    have h1 := gridCell_subset_of_subdivision (ω := ω) hγf hm hsub (cellIndex γf ω s)
    rwa [← eq_stateCell_of_mem_gridCell (h1 hs_f)] at h1
  refine ⟨hXf_safe ⟨stateCell_mem_gridCells hs hγf (hω s hs), _, ha.1, hsub_s⟩,
    fun Cf' hCf'g hreach ↦ ?_⟩
  rcases hCf'g.1 with ⟨pf', rfl⟩
  have hsub' := gridCell_subset_of_subdivision (ω := ω) hγf hm hsub pf'
  rcases hreach.2.2 with ⟨s₀, ⟨hs₀Cf, hs₀M⟩, s₁, ⟨hs₁Cf', hs₁M⟩, hpos⟩
  have hCc'g : gridCell γc ω (fun i ↦ pf' i / m i) ∈ gridCells M.states γc ω :=
    ⟨⟨_, rfl⟩, ⟨s₁, hsub' hs₁Cf', hs₁M⟩⟩
  exact hXf_safe ⟨hCf'g, _, ha.2 _ hCc'g ⟨stateCell_mem_gridCells hs hγc (hω s hs), hCc'g,
    s₀, ⟨hsub_s hs₀Cf, hs₀M⟩, s₁, ⟨hsub' hs₁Cf', hs₁M⟩, hpos⟩, hsub'⟩

end GridRefinement

/-! ### Part 5: Concrete Continuous EMDPs, Counterexample, and 2D Intended-Domain Witness -/

section ConcreteEMDPInstances

private def euclideanBox {k : ℕ} (a b : Fin k → ℝ) : Set (ESpace k) :=
  {s | ∀ i, a i ≤ s i ∧ s i ≤ b i}

private lemma euclideanBox_eq_preimage {k : ℕ} (a b : Fin k → ℝ) :
    euclideanBox a b = (@WithLp.ofLp 2 (Fin k → ℝ)) ⁻¹' Set.Icc a b := by
  ext s; simp [euclideanBox, Set.mem_Icc, Pi.le_def, forall_and]

private lemma isCompact_euclideanBox {k : ℕ} (a b : Fin k → ℝ) : IsCompact (euclideanBox a b) := by
  have himg : euclideanBox a b =
      (WithLp.toLp 2) '' (Set.univ.pi fun i : Fin k ↦ Set.Icc (a i) (b i)) := by
    ext s; exact ⟨fun hs ↦ ⟨WithLp.ofLp s, fun i _ ↦ hs i, rfl⟩, fun ⟨_, hx, rfl⟩ i ↦ hx i trivial⟩
  rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma isClosed_euclideanBox {k : ℕ} (a b : Fin k → ℝ) : IsClosed (euclideanBox a b) :=
  (isCompact_euclideanBox a b).isClosed

private lemma isBounded_euclideanBox {k : ℕ} (a b : Fin k → ℝ) :
    Bornology.IsBounded (euclideanBox a b) := (isCompact_euclideanBox a b).isBounded

private lemma volume_real_euclideanBox {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i ≤ b i) :
    volume.real (euclideanBox a b) = ∏ i : Fin k, (b i - a i) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin k → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin k)
  have hvol : volume (euclideanBox a b) = volume (Set.Icc a b) := by
    rw [euclideanBox_eq_preimage]
    exact hmp.measure_preimage isClosed_Icc.measurableSet.nullMeasurableSet
  rw [Measure.real, hvol, Real.volume_Icc_pi_toReal hab]

private lemma setIntegral_euclideanBox_indicator {k : ℕ} {a₀ b₀ a₁ b₁ : Fin k → ℝ}
    (ha₀ : ∀ i, a₀ i ≤ a₁ i) (ha₁b₁ : ∀ i, a₁ i ≤ b₁ i) (hb₀ : ∀ i, b₁ i ≤ b₀ i) (c : ℝ) :
    (∫ s' in euclideanBox a₀ b₀, (euclideanBox a₁ b₁).indicator (fun _ ↦ c) s') =
      (∏ i : Fin k, (b₁ i - a₁ i)) * c := by
  have hsub : euclideanBox a₁ b₁ ⊆ euclideanBox a₀ b₀ := fun s hs i ↦
    ⟨(ha₀ i).trans (hs i).1, (hs i).2.trans (hb₀ i)⟩
  rw [setIntegral_indicator (isClosed_euclideanBox a₁ b₁).measurableSet,
    Set.inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul,
    volume_real_euclideanBox ha₁b₁]

private lemma fin1_interval_eq_box (a b : ℝ) :
    {s : ESpace 1 | a ≤ s 0 ∧ s 0 ≤ b} = euclideanBox (fun _ ↦ a) (fun _ ↦ b) := by
  ext s; simp [euclideanBox, Fin.forall_fin_one]

private lemma fin2_rect_eq_box (a₀ b₀ a₁ b₁ : ℝ) :
    {s : ESpace 2 | a₀ ≤ s 0 ∧ s 0 ≤ b₀ ∧ a₁ ≤ s 1 ∧ s 1 ≤ b₁} = euclideanBox ![a₀, a₁] ![b₀, b₁] :=
  by ext s; simp [euclideanBox, Fin.forall_fin_two, and_assoc]

/-- 1D continuous EMDP on `[0, 2]` with transition density `2` on `[1, 3 / 2]` and `0` elsewhere,
demonstrating that `rawPermissiveStrategy` permits unsafe initial states in `[0, 1)`. -/
noncomputable def rawShieldCounterexampleEMDP : EMDP 1 Unit where
  states := {s | 0 ≤ s 0 ∧ s 0 ≤ 2}
  isClosed_states := by rw [fin1_interval_eq_box]; exact isClosed_euclideanBox _ _
  isBounded_states := by rw [fin1_interval_eq_box]; exact isBounded_euclideanBox _ _
  transitionDensity _ _ s' := if 1 ≤ s' 0 ∧ s' 0 ≤ 3 / 2 then 2 else 0
  transitionDensity_nonneg _ _ _ _ _ := by split_ifs <;> norm_num
  integral_transitionDensity_eq_one := by
    intro _ _ _
    have hfn : (fun s' : ESpace 1 ↦ if 1 ≤ s' 0 ∧ s' 0 ≤ 3 / 2 then (2 : ℝ) else 0) =
        (euclideanBox (fun _ ↦ 1) (fun _ ↦ 3 / 2)).indicator (fun _ ↦ (2 : ℝ)) := by
      ext s'; simp [Set.indicator, euclideanBox, Fin.forall_fin_one]
    rw [fin1_interval_eq_box, hfn, setIntegral_euclideanBox_indicator (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) 2]; norm_num

/-- Compiling 1D counterexample showing that `rawPermissiveStrategy` (without `C ∈ safeCells`)
fails to be a cell shield or induce an EMDP shield under all standing assumptions. -/
theorem exists_counterexample_rawPermissiveStrategy_not_isShield :
    let M := rawShieldCounterexampleEMDP
    let φ : Set (ESpace 1) := {s | 1 ≤ s 0 ∧ s 0 ≤ 2}
    let ω : ESpace 1 := 0
    let γ : ESpace 1 := WithLp.toLp 2 (fun _ ↦ 1)
    0 < γ 0 ∧ (∀ s ∈ M.states, ω 0 ≤ s 0) ∧ φ ⊆ M.states ∧ (safeCells M γ ω φ).Nonempty ∧
      ¬ IsCellShield M γ ω φ (rawPermissiveStrategy M γ ω φ) ∧
      ¬ M.IsShield φ (inducedStrategy γ ω (rawPermissiveStrategy M γ ω φ)) := by
  intro M φ ω γ
  have hγ : ∀ i : Fin 1, 0 < γ i := fun i ↦ by fin_cases i; norm_num [γ]
  have hω : ∀ s ∈ M.states, ∀ i : Fin 1, ω i ≤ s i := fun s hs i ↦ by
    fin_cases i; simpa [ω, M, rawShieldCounterexampleEMDP] using hs.1
  let C₁ : Set (ESpace 1) := gridCell γ ω (fun _ ↦ 1)
  let s54 : ESpace 1 := WithLp.toLp 2 (fun _ ↦ (5 / 4 : ℝ))
  have hs54_C₁ : s54 ∈ C₁ := fun i ↦ by fin_cases i; norm_num [s54, C₁, ω, γ]
  have hs54_M : s54 ∈ M.states := by simp [s54, M, rawShieldCounterexampleEMDP]; norm_num
  have hC₁_grid : C₁ ∈ gridCells M.states γ ω := ⟨⟨fun _ ↦ 1, rfl⟩, ⟨s54, hs54_C₁, hs54_M⟩⟩
  have hC₁_init : C₁ ∈ initSafeCells M.states γ ω φ := ⟨hC₁_grid, fun s hs ↦ by
    have hs0 := hs 0; norm_num [ω, γ] at hs0; exact ⟨by linarith, by linarith⟩⟩
  have hreach_eq_C₁ : ∀ C C', cellReachable M γ ω C () C' → C' = C₁ := by
    intro C C' hr; rcases hr.2.2 with ⟨_, _, s', ⟨hs'C', _⟩, hpos⟩
    have hbounds : 1 ≤ s' 0 ∧ s' 0 ≤ 3 / 2 := by
      by_contra hb; simp [M, rawShieldCounterexampleEMDP, hb] at hpos
    have hs'C₁ : s' ∈ C₁ := fun i ↦ by
      rw [Subsingleton.elim i 0]; norm_num [ω, γ]; exact ⟨by linarith, by linarith⟩
    exact (eq_stateCell_of_mem_gridCells hr.2.1 hs'C').trans (eq_stateCell_of_mem_gridCell hs'C₁)
  have hC₁_safe : C₁ ∈ safeCells M γ ω φ := by
    refine subset_safeCells_of_postFixed M γ ω φ (fun C hC ↦ ?_) (Set.mem_singleton C₁)
    rw [Set.mem_singleton_iff] at hC; subst hC
    exact ⟨hC₁_init, hC₁_grid, (), fun C' _ hr ↦ Set.mem_singleton_iff.mpr (hreach_eq_C₁ _ _ hr)⟩
  have hnotShield : ¬ M.IsShield φ (inducedStrategy γ ω (rawPermissiveStrategy M γ ω φ)) := by
    intro hsh
    let π : Trajectory (ESpace 1) Unit := ⟨Nat.rec 0 (fun _ _ ↦ s54), fun _ ↦ ()⟩
    have hrun : M.IsRun π := fun i ↦ by
      cases i <;> · simp [π, s54, M, rawShieldCounterexampleEMDP]; norm_num
    have hout : M.IsOutcome (inducedStrategy γ ω (rawPermissiveStrategy M γ ω φ)) π :=
      ⟨hrun, fun _ _ _ hr ↦ (hreach_eq_C₁ _ _ hr) ▸ hC₁_safe⟩
    have hsafe0 := hsh π hout 0; norm_num [π, φ] at hsafe0
  exact ⟨hγ 0, fun s hs ↦ hω s hs 0, fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩, ⟨C₁, hC₁_safe⟩,
    fun hcell ↦ hnotShield (safety_transfer M hγ hω hcell), hnotShield⟩

private lemma setIntegral_fin2_square_ite {a b : ℝ} (h0a : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2)
    (c : ℝ) : (∫ s' in {s : ESpace 2 | 0 ≤ s 0 ∧ s 0 ≤ 2 ∧ 0 ≤ s 1 ∧ s 1 ≤ 2},
      if a ≤ s' 0 ∧ s' 0 ≤ b ∧ a ≤ s' 1 ∧ s' 1 ≤ b then c else 0) = (b - a) * (b - a) * c := by
  have hfn : (fun s' : ESpace 2 ↦ if a ≤ s' 0 ∧ s' 0 ≤ b ∧ a ≤ s' 1 ∧ s' 1 ≤ b then c else 0) =
      (euclideanBox ![a, a] ![b, b]).indicator (fun _ ↦ c) := by
    ext s'; simp [Set.indicator, euclideanBox, Fin.forall_fin_two, and_assoc]
  rw [fin2_rect_eq_box, hfn, setIntegral_euclideanBox_indicator
    (fun i ↦ by fin_cases i <;> exact h0a) (fun i ↦ by fin_cases i <;> exact hab)
    (fun i ↦ by fin_cases i <;> exact hb2) c]
  simp [Fin.prod_univ_two]

/-- Non-degenerate 2D (`k = 2`), two-action (`A = Bool`) continuous EMDP on `[0, 2] × [0, 2]`:
action `true` transitions uniformly into `[0, 1/2] × [0, 1/2]`, while action `false` transitions
uniformly into `[5/4, 7/4] × [5/4, 7/4]`. -/
noncomputable def twoDimShieldExample : EMDP 2 Bool where
  states := {s | 0 ≤ s 0 ∧ s 0 ≤ 2 ∧ 0 ≤ s 1 ∧ s 1 ≤ 2}
  isClosed_states := by rw [fin2_rect_eq_box]; exact isClosed_euclideanBox _ _
  isBounded_states := by rw [fin2_rect_eq_box]; exact isBounded_euclideanBox _ _
  transitionDensity _ a s' :=
    if a then (if 0 ≤ s' 0 ∧ s' 0 ≤ 1 / 2 ∧ 0 ≤ s' 1 ∧ s' 1 ≤ 1 / 2 then 4 else 0)
    else (if 5 / 4 ≤ s' 0 ∧ s' 0 ≤ 7 / 4 ∧ 5 / 4 ≤ s' 1 ∧ s' 1 ≤ 7 / 4 then 4 else 0)
  transitionDensity_nonneg := by
    intro _ _ a _ _; cases a <;> · dsimp only; split_ifs <;> norm_num
  integral_transitionDensity_eq_one := by
    intro _ _ a; cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [setIntegral_fin2_square_ite (by norm_num) (by norm_num) (by norm_num)]; norm_num
    · simp only [↓reduceIte]
      rw [setIntegral_fin2_square_ite (by norm_num) (by norm_num) (by norm_num)]; norm_num

@[simp, grind =]
theorem twoDimShieldExample_states :
    twoDimShieldExample.states = {s | 0 ≤ s 0 ∧ s 0 ≤ 2 ∧ 0 ≤ s 1 ∧ s 1 ≤ 2} := by rfl

/-- Non-degenerate 2D intended-domain verification on `twoDimShieldExample` with safety property
`φ = [0, 1] × [0, 1] ⊂ [0, 2] × [0, 2]`: `safeCells` is nonempty, `mostPermissiveShield` equals
`{true}` on `[0, 1) × [0, 1)`, induces a genuine concrete `EMDP.IsShield`, and admits an explicit
safe infinite outcome. -/
theorem twoDimShieldExample_intendedDomain_witness :
    let M := twoDimShieldExample
    let φ : Set (ESpace 2) := {s | 0 ≤ s 0 ∧ s 0 ≤ 1 ∧ 0 ≤ s 1 ∧ s 1 ≤ 1}
    let ω : ESpace 2 := 0
    let γ : ESpace 2 := WithLp.toLp 2 (fun _ ↦ 1)
    let C₀₀ : Set (ESpace 2) := gridCell γ ω ![0, 0]
    let π : Trajectory (ESpace 2) Bool := ⟨fun _ ↦ WithLp.toLp 2 ![1 / 4, 1 / 4], fun _ ↦ true⟩
    φ ⊂ M.states ∧ C₀₀ ∈ safeCells M γ ω φ ∧ mostPermissiveShield M γ ω φ C₀₀ = {true} ∧
      M.IsShield φ (inducedStrategy γ ω (mostPermissiveShield M γ ω φ)) ∧
      M.IsOutcome (inducedStrategy γ ω (mostPermissiveShield M γ ω φ)) π ∧ π.IsSafe φ := by
  intro M φ ω γ C₀₀ π
  have hγ : ∀ i : Fin 2, 0 < γ i := fun _ ↦ by norm_num [γ]
  have hω : ∀ s ∈ M.states, ∀ i : Fin 2, ω i ≤ s i := fun s hs i ↦ by
    fin_cases i
    · simpa [ω] using hs.1
    · simpa [ω] using hs.2.2.1
  have hφ_ssub : φ ⊂ M.states := by
    refine ssubset_iff_subset_not_subset.mpr ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
    · exact ⟨hs.1, by linarith [hs.2.1], hs.2.2.1, by linarith [hs.2.2.2]⟩
    · have hbad : WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2] ∈ M.states := by
        simp [M, twoDimShieldExample]; norm_num
      have hbadφ := hsub hbad; norm_num [φ] at hbadφ
  let s₀ : ESpace 2 := WithLp.toLp 2 ![(1 / 4 : ℝ), 1 / 4]
  have hs₀_C₀₀ : s₀ ∈ C₀₀ := fun i ↦ by fin_cases i <;> norm_num [s₀, C₀₀, ω, γ]
  have hs₀_M : s₀ ∈ M.states := by simp [s₀, M, twoDimShieldExample]; norm_num
  have hC₀₀_grid : C₀₀ ∈ gridCells M.states γ ω := ⟨⟨![0, 0], rfl⟩, ⟨s₀, hs₀_C₀₀, hs₀_M⟩⟩
  have hC₀₀_init : C₀₀ ∈ initSafeCells M.states γ ω φ := ⟨hC₀₀_grid, fun s hs ↦ by
    have h0 := hs 0; have h1 := hs 1; norm_num [ω, γ] at h0 h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have htrue_reach : ∀ C', cellReachable M γ ω C₀₀ true C' → C' = C₀₀ := by
    intro C' hr; rcases hr.2.2 with ⟨_, _, s', ⟨hs'C', _⟩, hpos⟩
    have hs'box : 0 ≤ s' 0 ∧ s' 0 ≤ 1 / 2 ∧ 0 ≤ s' 1 ∧ s' 1 ≤ 1 / 2 := by
      simp only [M, twoDimShieldExample, ↓reduceIte] at hpos
      split_ifs at hpos with h2
      · exact h2
      · linarith
    have hs'C₀₀ : s' ∈ C₀₀ := by
      rw [mem_gridCell_iff, Fin.forall_fin_two]; norm_num [ω, γ]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    exact (eq_stateCell_of_mem_gridCells hr.2.1 hs'C').trans (eq_stateCell_of_mem_gridCell hs'C₀₀)
  have hC₀₀_safe : C₀₀ ∈ safeCells M γ ω φ := by
    refine subset_safeCells_of_postFixed M γ ω φ (fun C hC ↦ ?_) (Set.mem_singleton C₀₀)
    rw [Set.mem_singleton_iff] at hC; subst hC
    exact ⟨hC₀₀_init, hC₀₀_grid, true,
      fun C' _ hr ↦ Set.mem_singleton_iff.mpr (htrue_reach C' hr)⟩
  have hfalse_not : false ∉ mostPermissiveShield M γ ω φ C₀₀ := by
    intro hfalse
    let s₁ : ESpace 2 := WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]
    let C₁₁ : Set (ESpace 2) := gridCell γ ω ![1, 1]
    have hs₁_C₁₁ : s₁ ∈ C₁₁ := fun i ↦ by fin_cases i <;> norm_num [s₁, C₁₁, ω, γ]
    have hs₁_M : s₁ ∈ M.states := by simp [s₁, M, twoDimShieldExample]; norm_num
    have hC₁₁_grid : C₁₁ ∈ gridCells M.states γ ω := ⟨⟨![1, 1], rfl⟩, ⟨s₁, hs₁_C₁₁, hs₁_M⟩⟩
    have hreach11 : cellReachable M γ ω C₀₀ false C₁₁ := ⟨hC₀₀_grid, hC₁₁_grid,
      s₀, ⟨hs₀_C₀₀, hs₀_M⟩, s₁, ⟨hs₁_C₁₁, hs₁_M⟩, by simp [s₁, M, twoDimShieldExample]; norm_num⟩
    have hs₁_φ := (safeCells_subset_initSafeCells M γ ω φ
      (hfalse.2 C₁₁ hC₁₁_grid hreach11)).2 hs₁_C₁₁
    norm_num [s₁, φ] at hs₁_φ
  have hshield_eq : mostPermissiveShield M γ ω φ C₀₀ = {true} := by
    ext a; cases a
    · simp [hfalse_not]
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨hC₀₀_safe, fun C' _ hr ↦ (htrue_reach C' hr) ▸ hC₀₀_safe⟩⟩
  have hisShield := isShield_inducedStrategy_mostPermissiveShield M φ hγ hω
  have hout : M.IsOutcome (inducedStrategy γ ω (mostPermissiveShield M γ ω φ)) π :=
    ⟨fun _ ↦ ⟨hs₀_M, by simp [π, M, twoDimShieldExample]; norm_num⟩, fun _ ↦ by
      change true ∈ mostPermissiveShield M γ ω φ (stateCell γ ω s₀)
      rw [eq_stateCell_of_mem_gridCell hs₀_C₀₀, hshield_eq]; exact Set.mem_singleton true⟩
  exact ⟨hφ_ssub, hC₀₀_safe, hshield_eq, hisShield, hout, hisShield π hout⟩

end ConcreteEMDPInstances

attribute [nolint defsWithUnderscore]
  ESpace EMDP.states EMDP.transitionDensity Trajectory.state Trajectory.action Trajectory.IsSafe
  uniformStochasticStrategy EMDP.IsRun EMDP.IsStochasticStrategy EMDP.IsStochasticOutcome
  EMDP.IsOutcome EMDP.IsShield gridCell cellIndex stateCell gridCells initSafeCells
  inducedStrategy Trajectory.toCellTrajectory cellReachable safeStepOrderHom safeCells IsCellRun
  IsCellOutcome IsCellShield rawPermissiveStrategy mostPermissiveShield IsNonBlockingCellStrategy
  queryGranularity rawShieldCounterexampleEMDP twoDimShieldExample

end Papers.arxiv_2508_16345
