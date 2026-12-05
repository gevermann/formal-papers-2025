module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Delattre, Nicolas Fournier, "Markov
   Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm",
   arXiv:2501.08800, https://arxiv.org/abs/2501.08800, DOI: https://doi.org/10.1137/25m1726200.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2501_08800.Model

import Mathlib.Data.Matrix.Diagonal
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Absorbing Terminal States, Entrance Time, and Stopped Episode Paths

This module formalizes the core definitions and pathwise absorption results of Subsection 2.5
and Section 7 of Sylvain Delattre and Nicolas Fournier, *Markov Decision Processes: On the
Convergence of the Monte-Carlo First-Visit Algorithm* (`arXiv:2501.08800`), with the companion
law-invariance and finite-time absorption theorems proved in
`Papers.arxiv_2501_08800.AbsorbingRemark`:

1. **Maximal and policy transition matrices**: `FiniteMDP.maxTransMatrix` ($\bar{P}$),
   `FiniteMDP.policyTransMatrix` ($P_\pi$), positivity of stationary Markov policies
   (`IsPositiveSMPolicy`), and the support equivalence
   `0 < (M.policyTransMatrix π ^ n) x y ↔ 0 < (M.maxTransMatrix ^ n) x y`.
2. **Absorbing terminal state set**: `FiniteMDP.HasAbsorbingTerminal` (`reward_dirac`,
   `trans_absorbing`, `reachable`) and its algebraic consequences for transition powers and
   rewards.
3. **Entrance time $T_\Delta$ and pathwise absorption**: `terminalHitTime`, its measurability and
   stopping-time property for `Filtration.piLE`, almost-sure trapping in $\Delta$ with zero
   subsequent rewards (`FiniteMDP.ae_mem_terminal_of_ge_hitTime`), truncation of discounted
   returns at $T_\Delta$ (`FiniteMDP.ae_totalReward_eq_trunc_terminalHitTime`), and vanishing of
   SM value functions on $\Delta$ (`FiniteMDP.valueSM_eq_zero_of_mem_terminal`).
4. **Stopped episode paths**: `normalizeOnTerminal`, `stoppedStep`, `stoppedPath`, and their
   measurability and hitting-time preservation properties.

## Main declarations

* `Papers.arxiv_2501_08800.FiniteMDP.maxTransMatrix`,
  `Papers.arxiv_2501_08800.FiniteMDP.policyTransMatrix`,
  `Papers.arxiv_2501_08800.IsPositiveSMPolicy`,
  `Papers.arxiv_2501_08800.FiniteMDP.policyTransMatrix_pos_iff_maxTransMatrix_pos`,
  `Papers.arxiv_2501_08800.FiniteMDP.policyTransMatrix_pow_pos_iff_maxTransMatrix_pow_pos`.
* `Papers.arxiv_2501_08800.FiniteMDP.HasAbsorbingTerminal`,
  `Papers.arxiv_2501_08800.pmf_indicator_tsum_eq_one_iff`,
  `Papers.arxiv_2501_08800.pmf_sum_filter_eq_one_iff`.
* `Papers.arxiv_2501_08800.terminalHitTime`,
  `Papers.arxiv_2501_08800.isStoppingTime_terminalHitTime`,
  `Papers.arxiv_2501_08800.measurable_terminalHitTime`,
  `Papers.arxiv_2501_08800.FiniteMDP.ae_mem_terminal_of_ge_hitTime`,
  `Papers.arxiv_2501_08800.FiniteMDP.ae_totalReward_eq_trunc_terminalHitTime`,
  `Papers.arxiv_2501_08800.FiniteMDP.valueSM_eq_zero_of_mem_terminal`.
* `Papers.arxiv_2501_08800.normalizeOnTerminal`,
  `Papers.arxiv_2501_08800.stoppedStep`,
  `Papers.arxiv_2501_08800.stoppedPath`,
  `Papers.arxiv_2501_08800.stoppedPath_mem_iff`,
  `Papers.arxiv_2501_08800.stoppedPath_eq_of_lt_hitTime`,
  `Papers.arxiv_2501_08800.terminalHitTime_stoppedPath`.

## Source correspondence

* Subsection 2.5 (`\label{smrs}`, Assumption 6 `\label{tri}`, Remark 7 `\label{any}`) in
  `3revision.tex` (lines 598–643): `FiniteMDP.maxTransMatrix`,
  `FiniteMDP.HasAbsorbingTerminal`, `terminalHitTime`, `IsPositiveSMPolicy`.
* Section 7 (`\label{mrs}`, proof of Remark 7 `\label{any}`) in `3revision.tex` (lines 1241–1294):
  `FiniteMDP.policyTransMatrix_pow_pos_iff_maxTransMatrix_pow_pos`,
  `FiniteMDP.ae_mem_terminal_of_ge_hitTime`, `FiniteMDP.ae_totalReward_eq_trunc_terminalHitTime`,
  `FiniteMDP.valueSM_eq_zero_of_mem_terminal`, `stoppedPath`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### Private algebraic and measurability helpers -/

section PrivateHelpers

private lemma matrix_mul_pos_iff_of_nonneg {X : Type*} [Fintype X]
    {B C : Matrix X X ℝ} (hB : ∀ x y, 0 ≤ B x y) (hC : ∀ x y, 0 ≤ C x y) (x y : X) :
    0 < (B * C) x y ↔ ∃ z : X, 0 < B x z ∧ 0 < C z y := by
  rw [Matrix.mul_apply]
  have hterm : ∀ z : X, 0 ≤ B x z * C z y := fun z ↦ mul_nonneg (hB x z) (hC z y)
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∑ z : X, B x z * C z y = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rcases (hB x z).eq_or_lt with hBz | hBz
      · rw [← hBz, zero_mul]
      · have hCz : C z y = 0 := le_antisymm (hnone z hBz) (hC z y)
        rw [hCz, mul_zero]
    linarith
  · rintro ⟨z, hBz, hCz⟩
    exact lt_of_lt_of_le (mul_pos hBz hCz)
      (Finset.single_le_sum (fun w _ ↦ hterm w) (Finset.mem_univ z))

private lemma withTopNat_measurableSpace_eq_enat :
    (WithTop.instMeasurableSpace : MeasurableSpace (WithTop ℕ)) = ENat.instMeasurableSpace := by
  refine le_antisymm le_top fun s _ ↦ ?_
  rw [← Set.biUnion_of_singleton s]
  exact MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ measurableSet_singleton x

end PrivateHelpers

/-! ### Maximal transition matrix, policy transition matrix, and positive SM policies -/

section TransitionMatrices

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  (M : FiniteMDP X A)

/-- Maximal transition matrix $\bar{P}(x, y) = \max_{a \in \mathcal{A}_x} P(x, a, y)$. -/
def FiniteMDP.maxTransMatrix : Matrix X X ℝ :=
  Matrix.of fun x y ↦
    Finset.univ.sup' Finset.univ_nonempty fun a : A x ↦ (M.P ⟨x, a⟩ y).toReal

/-- Definitional unfolding of `FiniteMDP.maxTransMatrix`. -/
lemma FiniteMDP.maxTransMatrix_def :
    M.maxTransMatrix =
      Matrix.of fun x y ↦
        Finset.univ.sup' Finset.univ_nonempty fun a : A x ↦ (M.P ⟨x, a⟩ y).toReal := by
  rfl

/-- Entrywise evaluation of `FiniteMDP.maxTransMatrix`. -/
@[simp] lemma FiniteMDP.maxTransMatrix_apply (x y : X) :
    M.maxTransMatrix x y =
      Finset.univ.sup' Finset.univ_nonempty fun a : A x ↦ (M.P ⟨x, a⟩ y).toReal := by
  rfl

/-- Every transition probability `(M.P ⟨x, a⟩ y).toReal` is bounded above by `M.maxTransMatrix`. -/
lemma FiniteMDP.prob_toReal_le_maxTransMatrix (x : X) (a : A x) (y : X) :
    (M.P ⟨x, a⟩ y).toReal ≤ M.maxTransMatrix x y := by
  rw [FiniteMDP.maxTransMatrix_apply]
  exact Finset.le_sup' (f := fun b : A x ↦ (M.P ⟨x, b⟩ y).toReal) (Finset.mem_univ a)

/-- Nonnegativity of `M.maxTransMatrix x y`. -/
lemma FiniteMDP.maxTransMatrix_nonneg (x y : X) : 0 ≤ M.maxTransMatrix x y := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (A x))
  exact ENNReal.toReal_nonneg.trans (M.prob_toReal_le_maxTransMatrix x a y)

/-- `M.maxTransMatrix x y` is strictly positive iff some action `a` has positive probability of
transitioning from `x` to `y`. -/
lemma FiniteMDP.maxTransMatrix_pos_iff (x y : X) :
    0 < M.maxTransMatrix x y ↔ ∃ a : A x, 0 < (M.P ⟨x, a⟩ y).toReal := by
  rw [FiniteMDP.maxTransMatrix_apply, Finset.lt_sup'_iff]
  simp only [Finset.mem_univ, true_and]

/-- Nonnegativity of all entries of powers of `M.maxTransMatrix`. -/
lemma FiniteMDP.maxTransMatrix_pow_nonneg [DecidableEq X] (n : ℕ) (x y : X) :
    0 ≤ (M.maxTransMatrix ^ n) x y :=
  Matrix.pow_apply_nonneg M.maxTransMatrix_nonneg n x y

/-- Policy transition matrix $P_\pi(x, y) = \sum_{a \in \mathcal{A}_x} P(x, a, y)\,\pi(x, a)$. -/
def FiniteMDP.policyTransMatrix (π : SMPolicy X A) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ M.policyTrans π x y

/-- Definitional unfolding of `FiniteMDP.policyTransMatrix`. -/
lemma FiniteMDP.policyTransMatrix_def (π : SMPolicy X A) :
    M.policyTransMatrix π = Matrix.of fun x y ↦ M.policyTrans π x y := by
  rfl

/-- Entrywise evaluation of `FiniteMDP.policyTransMatrix`. -/
@[simp] lemma FiniteMDP.policyTransMatrix_apply (π : SMPolicy X A) (x y : X) :
    M.policyTransMatrix π x y = M.policyTrans π x y := by
  rfl

/-- Nonnegativity of `M.policyTransMatrix π x y`. -/
lemma FiniteMDP.policyTransMatrix_nonneg (π : SMPolicy X A) (x y : X) :
    0 ≤ M.policyTransMatrix π x y :=
  M.policyTrans_nonneg π x y

/-- Each row of `M.policyTransMatrix π` sums to `1`. -/
lemma FiniteMDP.sum_policyTransMatrix_row_eq_one (π : SMPolicy X A) (x : X) :
    ∑ y : X, M.policyTransMatrix π x y = 1 :=
  M.sum_policyTrans_eq_one π x

/-- Nonnegativity of all entries of powers of `M.policyTransMatrix π`. -/
lemma FiniteMDP.policyTransMatrix_pow_nonneg [DecidableEq X] (π : SMPolicy X A)
    (n : ℕ) (x y : X) : 0 ≤ (M.policyTransMatrix π ^ n) x y :=
  Matrix.pow_apply_nonneg (M.policyTransMatrix_nonneg π) n x y

/-- Each row of any power `M.policyTransMatrix π ^ n` sums to `1`. -/
lemma FiniteMDP.sum_policyTransMatrix_pow_row_eq_one [DecidableEq X] (π : SMPolicy X A) :
    ∀ (n : ℕ) (x : X), ∑ y : X, (M.policyTransMatrix π ^ n) x y = 1 := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  | succ n ih =>
    intro x
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, M.sum_policyTransMatrix_row_eq_one, mul_one]
    exact ih x

/-- A stationary Markov policy `π` is *positive* if $\pi(x, a) > 0$ for every state-action pair
$(x, a) \in \mathcal{Z}$. -/
def IsPositiveSMPolicy {X : Type*} {A : X → Type*} (π : SMPolicy X A) : Prop :=
  ∀ (x : X) (a : A x), π x a ≠ 0

/-- Definitional equivalence for `IsPositiveSMPolicy`. -/
lemma isPositiveSMPolicy_iff {X : Type*} {A : X → Type*} (π : SMPolicy X A) :
    IsPositiveSMPolicy π ↔ ∀ (x : X) (a : A x), π x a ≠ 0 :=
  Iff.rfl

/-- Every action probability under a positive SM policy has strictly positive real value. -/
lemma IsPositiveSMPolicy.toReal_pos {X : Type*} {A : X → Type*} {π : SMPolicy X A}
    (hπ : IsPositiveSMPolicy π) (x : X) (a : A x) : 0 < (π x a).toReal :=
  ENNReal.toReal_pos (hπ x a) (PMF.apply_ne_top (π x) a)

/-- Characterization of `IsPositiveSMPolicy` via strict positivity of `(π x a).toReal`. -/
lemma isPositiveSMPolicy_iff_toReal_pos {X : Type*} {A : X → Type*} (π : SMPolicy X A) :
    IsPositiveSMPolicy π ↔ ∀ (x : X) (a : A x), 0 < (π x a).toReal := by
  refine ⟨fun h x a ↦ h.toReal_pos x a, fun h x a h0 ↦ ?_⟩
  have hp := h x a
  rw [h0, ENNReal.toReal_zero] at hp
  exact lt_irrefl 0 hp

/-- For a positive SM policy `π`, `P_π(x, y) > 0 ↔ \bar{P}(x, y) > 0`. -/
theorem FiniteMDP.policyTransMatrix_pos_iff_maxTransMatrix_pos {π : SMPolicy X A}
    (hπ : IsPositiveSMPolicy π) (x y : X) :
    0 < M.policyTransMatrix π x y ↔ 0 < M.maxTransMatrix x y := by
  rw [FiniteMDP.policyTransMatrix_apply, FiniteMDP.policyTrans_def, M.maxTransMatrix_pos_iff]
  have hterm : ∀ a : A x, 0 ≤ (M.P ⟨x, a⟩ y).toReal * (π x a).toReal := fun a ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∑ a : A x, (M.P ⟨x, a⟩ y).toReal * (π x a).toReal = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have h0 : (M.P ⟨x, a⟩ y).toReal = 0 := le_antisymm (hnone a) ENNReal.toReal_nonneg
      rw [h0, zero_mul]
    linarith
  · rintro ⟨a, ha⟩
    exact lt_of_lt_of_le (mul_pos ha (hπ.toReal_pos x a))
      (Finset.single_le_sum (fun b _ ↦ hterm b) (Finset.mem_univ a))

/-- For a positive SM policy `π`, `P_π^n` and `\bar{P}^n` have identical strictly positive support
for every power `n : ℕ`. -/
theorem FiniteMDP.policyTransMatrix_pow_pos_iff_maxTransMatrix_pow_pos [DecidableEq X]
    {π : SMPolicy X A} (hπ : IsPositiveSMPolicy π) :
    ∀ (n : ℕ) (x y : X),
      0 < (M.policyTransMatrix π ^ n) x y ↔ 0 < (M.maxTransMatrix ^ n) x y := by
  intro n
  induction n with
  | zero =>
    intro x y
    simp only [pow_zero, Matrix.one_apply]
  | succ n ih =>
    intro x y
    rw [pow_succ, pow_succ,
      matrix_mul_pos_iff_of_nonneg (M.policyTransMatrix_pow_nonneg π n)
        (M.policyTransMatrix_nonneg π),
      matrix_mul_pos_iff_of_nonneg (M.maxTransMatrix_pow_nonneg n) M.maxTransMatrix_nonneg]
    exact exists_congr fun z ↦
      and_congr (ih x z) (M.policyTransMatrix_pos_iff_maxTransMatrix_pos hπ z y)

end TransitionMatrices

/-! ### Absorbing terminal states -/

section AbsorbingAssumption

/-- For any PMF, placing mass `1` on `s` is equivalent to vanishing outside `s`. -/
lemma pmf_indicator_tsum_eq_one_iff {ι : Type*} (p : PMF ι) (s : Set ι) :
    (∑' y : ι, s.indicator p y = 1) ↔ ∀ y : ι, y ∉ s → p y = 0 := by
  constructor
  · intro hsum y hy
    have hpoint : ∀ i : ι, s.indicator p i + sᶜ.indicator p i = p i := fun i ↦ by
      by_cases hi : i ∈ s
      · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hi]
      · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hi]
    have htot : ∑' i : ι, s.indicator p i + ∑' i : ι, sᶜ.indicator p i = 1 := by
      rw [← tsum_add]
      simp_rw [hpoint]
      exact p.tsum_coe
    rw [hsum] at htot
    have hcompl : ∑' i : ι, sᶜ.indicator p i = 0 := by
      have htot' : (1 : ℝ≥0∞) + ∑' i : ι, sᶜ.indicator p i = 1 + 0 := by
        simpa only [add_zero] using htot
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp htot'
    have h0 : sᶜ.indicator p y = 0 := (tsum_eq_zero_iff.mp hcompl) y
    rwa [Set.indicator_of_mem hy] at h0
  · intro hzero
    have hcongr : ∀ i : ι, s.indicator p i = p i := fun i ↦ by
      by_cases hi : i ∈ s
      · exact Set.indicator_of_mem hi p
      · rw [Set.indicator_of_notMem hi, hzero i hi]
    simp_rw [hcongr]
    exact p.tsum_coe

/-- Equivalent `Finset.filter` formulation of `pmf_indicator_tsum_eq_one_iff` on a finite type. -/
lemma pmf_sum_filter_eq_one_iff {ι : Type*} [Fintype ι] (p : PMF ι) (s : Set ι)
    [DecidablePred (· ∈ s)] :
    (∑ y ∈ Finset.univ.filter (· ∈ s), p y = 1) ↔ ∀ y : ι, y ∉ s → p y = 0 := by
  rw [← pmf_indicator_tsum_eq_one_iff p s, tsum_fintype]
  have hsum : ∑ y ∈ Finset.univ.filter (· ∈ s), p y = ∑ y : ι, s.indicator p y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ s
    · simp [Set.indicator_of_mem, hy]
    · simp [Set.indicator_of_notMem, hy]
  rw [hsum]

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]

/-- Absorbing terminal state set condition: inside $\Delta$, every transition produces a
deterministic zero reward and stays in $\Delta$ with probability $1$, and $\Delta$ is reachable
from every state in finitely many steps under $\bar{P}$. -/
structure FiniteMDP.HasAbsorbingTerminal [DecidableEq X] (M : FiniteMDP X A)
    (Δ : Set X) : Prop where
  /-- Every transition out of a terminal state produces reward `0` almost surely. -/
  reward_dirac : ∀ x ∈ Δ, ∀ (a : A x) (y : X), M.S ⟨x, a⟩ y = Measure.dirac (0 : ℝ)
  /-- Every transition out of a terminal state stays in `Δ` with probability `1`. -/
  trans_absorbing : ∀ x ∈ Δ, ∀ (a : A x), ∑' y : X, Δ.indicator (M.P ⟨x, a⟩) y = 1
  /-- From every state `x`, some terminal state `y ∈ Δ` is reachable in finitely many steps. -/
  reachable : ∀ x : X, ∃ y ∈ Δ, ∃ n : ℕ, 0 < (M.maxTransMatrix ^ n) x y

variable [DecidableEq X] {M : FiniteMDP X A} {Δ : Set X}

/-- Equivalent form of the absorbing transition condition via vanishing off `Δ`. -/
lemma FiniteMDP.HasAbsorbingTerminal.prob_eq_zero_of_not_mem (hΔ : M.HasAbsorbingTerminal Δ)
    {x : X} (hx : x ∈ Δ) (a : A x) {y : X} (hy : y ∉ Δ) : M.P ⟨x, a⟩ y = 0 :=
  (pmf_indicator_tsum_eq_one_iff (M.P ⟨x, a⟩) Δ).mp (hΔ.trans_absorbing x hx a) y hy

/-- `Δ` is nonempty under `HasAbsorbingTerminal` (since `X` is nonempty). -/
lemma FiniteMDP.HasAbsorbingTerminal.nonempty (hΔ : M.HasAbsorbingTerminal Δ) : Δ.Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y, hy, _, _⟩ := hΔ.reachable x
  exact ⟨y, hy⟩

/-- Mean transition reward vanishes out of any terminal state. -/
lemma FiniteMDP.HasAbsorbingTerminal.meanReward_eq_zero (hΔ : M.HasAbsorbingTerminal Δ)
    {x : X} (hx : x ∈ Δ) (a : A x) (y : X) : M.meanReward ⟨x, a⟩ y = 0 := by
  rw [FiniteMDP.meanReward_def, hΔ.reward_dirac x hx a y, integral_dirac]

/-- Mean instantaneous reward vanishes on `Δ`. -/
lemma FiniteMDP.HasAbsorbingTerminal.instantReward_eq_zero (hΔ : M.HasAbsorbingTerminal Δ)
    {x : X} (hx : x ∈ Δ) (a : A x) : M.instantReward ⟨x, a⟩ = 0 := by
  rw [FiniteMDP.instantReward_def]
  exact Finset.sum_eq_zero fun y _ ↦ by rw [hΔ.meanReward_eq_zero hx a y, mul_zero]

/-- Policy instantaneous reward vanishes on `Δ`. -/
lemma FiniteMDP.HasAbsorbingTerminal.policyReward_eq_zero (hΔ : M.HasAbsorbingTerminal Δ)
    (π : SMPolicy X A) {x : X} (hx : x ∈ Δ) : M.policyReward π x = 0 := by
  rw [FiniteMDP.policyReward_def]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [hΔ.instantReward_eq_zero hx a, zero_mul]

/-- Transition probabilities from `Δ` to `Δᶜ` vanish under every SM policy `π`. -/
lemma FiniteMDP.HasAbsorbingTerminal.policyTrans_eq_zero_of_not_mem
    (hΔ : M.HasAbsorbingTerminal Δ) (π : SMPolicy X A) {x : X} (hx : x ∈ Δ)
    {y : X} (hy : y ∉ Δ) : M.policyTrans π x y = 0 := by
  rw [FiniteMDP.policyTrans_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [hΔ.prob_eq_zero_of_not_mem hx a hy, ENNReal.toReal_zero, zero_mul]

/-- All powers of `M.policyTransMatrix π` vanish on transitions from `Δ` to `Δᶜ`. -/
lemma FiniteMDP.HasAbsorbingTerminal.policyTransMatrix_pow_eq_zero_of_not_mem
    (hΔ : M.HasAbsorbingTerminal Δ) (π : SMPolicy X A) :
    ∀ (n : ℕ) {x : X}, x ∈ Δ → ∀ {y : X}, y ∉ Δ → (M.policyTransMatrix π ^ n) x y = 0
  | 0, x, hx, y, hy => by
    have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
    simp [hxy]
  | n + 1, x, hx, y, hy => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ Δ
    · rw [FiniteMDP.policyTransMatrix_apply, hΔ.policyTrans_eq_zero_of_not_mem π hz hy, mul_zero]
    · rw [hΔ.policyTransMatrix_pow_eq_zero_of_not_mem π n hx hz, zero_mul]

/-- The probability of lying in `Δ` after `n` steps is nondecreasing in `n`. -/
lemma FiniteMDP.HasAbsorbingTerminal.sum_policyTransMatrix_pow_mem_mono
    (hΔ : M.HasAbsorbingTerminal Δ) (π : SMPolicy X A) (x : X) :
    Monotone fun n : ℕ ↦ ∑ y : X, Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ n) x y) y := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hstep : ∑ y : X, Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ (n + 1)) x y) y =
      ∑ z : X, (M.policyTransMatrix π ^ n) x z *
        ∑ y : X, Δ.indicator (fun y ↦ M.policyTransMatrix π z y) y := by
    have h1 : ∀ y : X, Δ.indicator (fun y ↦ (M.policyTransMatrix π ^ (n + 1)) x y) y =
        ∑ z : X, (M.policyTransMatrix π ^ n) x z *
          Δ.indicator (fun y ↦ M.policyTransMatrix π z y) y := fun y ↦ by
      by_cases hy : y ∈ Δ
      · simp only [Set.indicator_of_mem hy, pow_succ, Matrix.mul_apply]
      · simp only [Set.indicator_of_notMem hy, mul_zero, Finset.sum_const_zero]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hstep]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : z ∈ Δ
  · rw [Set.indicator_of_mem hz]
    have hrow : ∑ y : X, Δ.indicator (fun y ↦ M.policyTransMatrix π z y) y = 1 := by
      have hcongr : ∀ y : X,
          Δ.indicator (fun y ↦ M.policyTransMatrix π z y) y = M.policyTransMatrix π z y :=
        fun y ↦ by
          by_cases hy : y ∈ Δ
          · exact Set.indicator_of_mem hy _
          · rw [Set.indicator_of_notMem hy, FiniteMDP.policyTransMatrix_apply,
              hΔ.policyTrans_eq_zero_of_not_mem π hz hy]
      simp_rw [hcongr]
      exact M.sum_policyTransMatrix_row_eq_one π z
    rw [hrow, mul_one]
  · rw [Set.indicator_of_notMem hz]
    refine mul_nonneg (M.policyTransMatrix_pow_nonneg π n x z) ?_
    refine Finset.sum_nonneg fun y _ ↦ ?_
    exact Set.indicator_nonneg (fun _ _ ↦ M.policyTransMatrix_nonneg π z y) y

end AbsorbingAssumption

/-! ### Entrance time `T_Δ`, stopping-time property, and measurability -/

section TerminalHitTime

/-- First entrance time $T_\Delta = \inf\{t \ge 0 : X_t \in \Delta\} \in \mathbb{N}\cup\{\infty\}$
of an episode trajectory into `Δ`. -/
def terminalHitTime {X : Type*} {A : X → Type*} (Δ : Set X) (w : EpisodePath X A) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ (w n).1.1 ∈ Δ}

/-- Definitional unfolding of `terminalHitTime`. -/
lemma terminalHitTime_def {X : Type*} {A : X → Type*} (Δ : Set X) (w : EpisodePath X A) :
    terminalHitTime Δ w = sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ (w n).1.1 ∈ Δ} := by
  rfl

/-- `terminalHitTime Δ w = ⊤` iff the trajectory never visits `Δ`. -/
lemma terminalHitTime_eq_top_iff {X : Type*} {A : X → Type*} (Δ : Set X) (w : EpisodePath X A) :
    terminalHitTime Δ w = ⊤ ↔ ∀ n : ℕ, (w n).1.1 ∉ Δ := by
  rw [terminalHitTime_def]
  constructor
  · intro htop n hn
    have hle : sInf {t : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = t ∧ (w k).1.1 ∈ Δ} ≤ (n : ℕ∞) :=
      sInf_le ⟨n, rfl, hn⟩
    rw [htop] at hle
    exact (ENat.natCast_lt_top n).not_ge hle
  · intro hnone
    have hemp : {t : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = t ∧ (w k).1.1 ∈ Δ} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, _, hk⟩
      exact hnone k hk
    rw [hemp, sInf_empty]

/-- `terminalHitTime Δ w ≠ ⊤` iff the trajectory visits `Δ` at some step. -/
lemma terminalHitTime_ne_top_iff {X : Type*} {A : X → Type*} (Δ : Set X) (w : EpisodePath X A) :
    terminalHitTime Δ w ≠ ⊤ ↔ ∃ n : ℕ, (w n).1.1 ∈ Δ := by
  rw [ne_eq, terminalHitTime_eq_top_iff]
  push Not
  rfl

/-- `terminalHitTime Δ w < ⊤` iff the trajectory visits `Δ` at some step. -/
lemma terminalHitTime_lt_top_iff {X : Type*} {A : X → Type*} (Δ : Set X) (w : EpisodePath X A) :
    terminalHitTime Δ w < ⊤ ↔ ∃ n : ℕ, (w n).1.1 ∈ Δ := by
  rw [lt_top_iff_ne_top, terminalHitTime_ne_top_iff]

/-- `terminalHitTime Δ w ≤ n` iff some step `k ≤ n` lies in `Δ`. -/
lemma terminalHitTime_le_coe_iff {X : Type*} {A : X → Type*} (Δ : Set X) (w : EpisodePath X A)
    (n : ℕ) : terminalHitTime Δ w ≤ (n : ℕ∞) ↔ ∃ k ≤ n, (w k).1.1 ∈ Δ := by
  constructor
  · intro hle
    have hne : terminalHitTime Δ w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
    obtain ⟨m, hm⟩ := (terminalHitTime_ne_top_iff Δ w).mp hne
    have hS : ({t : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = t ∧ (w k).1.1 ∈ Δ}).Nonempty := ⟨m, m, rfl, hm⟩
    have hmem := csInf_mem hS
    rcases hmem with ⟨k, hk_eq, hk_mem⟩
    refine ⟨k, ?_, hk_mem⟩
    rw [terminalHitTime_def, ← hk_eq] at hle
    exact Nat.cast_le.mp hle
  · rintro ⟨k, hkn, hk⟩
    rw [terminalHitTime_def]
    have hle : sInf {t : ℕ∞ | ∃ j : ℕ, (j : ℕ∞) = t ∧ (w j).1.1 ∈ Δ} ≤ (k : ℕ∞) :=
      sInf_le ⟨k, rfl, hk⟩
    exact hle.trans (Nat.cast_le.mpr hkn)

/-- `terminalHitTime Δ w = n` iff `n` is the smallest time with `(w n).1.1 ∈ Δ`. -/
lemma terminalHitTime_eq_coe_iff {X : Type*} {A : X → Type*} (Δ : Set X) (w : EpisodePath X A)
    (n : ℕ) : terminalHitTime Δ w = (n : ℕ∞) ↔ (w n).1.1 ∈ Δ ∧ ∀ k < n, (w k).1.1 ∉ Δ := by
  constructor
  · intro heq
    have hne : terminalHitTime Δ w ≠ ⊤ := by rw [heq]; exact ENat.natCast_ne_top n
    obtain ⟨m, hm⟩ := (terminalHitTime_ne_top_iff Δ w).mp hne
    have hmem := csInf_mem (s := {t : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = t ∧ (w k).1.1 ∈ Δ})
      ⟨m, m, rfl, hm⟩
    rcases hmem with ⟨k, hk_eq, hk_mem⟩
    rw [← terminalHitTime_def, heq] at hk_eq
    have hkn : k = n := Nat.cast_injective hk_eq
    subst hkn
    refine ⟨hk_mem, fun j hjn hj ↦ ?_⟩
    have hle : (k : ℕ∞) ≤ (j : ℕ∞) := by
      rw [← heq, terminalHitTime_def]
      exact sInf_le ⟨j, rfl, hj⟩
    exact hjn.not_ge (Nat.cast_le.mp hle)
  · rintro ⟨hn, hlt⟩
    rw [terminalHitTime_def]
    refine le_antisymm (sInf_le ⟨n, rfl, hn⟩) (le_sInf ?_)
    rintro t ⟨k, rfl, hk⟩
    refine Nat.cast_le.mpr ?_
    by_contra hkn
    exact hlt k (not_le.mp hkn) hk

/-- If `(w 0).1.1 ∈ Δ`, then `terminalHitTime Δ w = 0`. -/
lemma terminalHitTime_eq_zero_of_mem {X : Type*} {A : X → Type*} {Δ : Set X}
    {w : EpisodePath X A} (h0 : (w 0).1.1 ∈ Δ) : terminalHitTime Δ w = 0 := by
  have h := (terminalHitTime_eq_coe_iff Δ w 0).mpr ⟨h0, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  simpa only [Nat.cast_zero] using h

/-- If `terminalHitTime Δ w = (n : ℕ∞)`, then `(w n).1.1 ∈ Δ`. -/
lemma mem_of_terminalHitTime_eq_coe {X : Type*} {A : X → Type*} {Δ : Set X}
    {w : EpisodePath X A} {n : ℕ} (h : terminalHitTime Δ w = (n : ℕ∞)) : (w n).1.1 ∈ Δ :=
  ((terminalHitTime_eq_coe_iff Δ w n).mp h).1

/-- `terminalHitTime Δ` is a stopping time with respect to the canonical coordinate filtration
`Filtration.piLE`. -/
theorem isStoppingTime_terminalHitTime {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] (Δ : Set X) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ EpisodeStep X A)) (terminalHitTime Δ) := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  intro n
  have hmeas_u : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ EpisodeStep X A) n]
      (⋃ k ∈ Finset.range (n + 1), {w : EpisodePath X A | (w k).1.1 ∈ Δ}) := by
    refine Finset.measurableSet_biUnion (Finset.range (n + 1)) fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmeas_step : MeasurableSet {p : EpisodeStep X A | p.1.1 ∈ Δ} :=
      measurable_fst (@MeasurableSet.of_discrete (StateAction X A) _ _ {z | z.1 ∈ Δ})
    have hmeas_k : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ EpisodeStep X A) k]
        (fun w : EpisodePath X A ↦ w k) :=
      Filtration.adapted_piLE (X := fun _ : ℕ ↦ EpisodeStep X A) k
    exact Filtration.mono (Filtration.piLE (X := fun _ : ℕ ↦ EpisodeStep X A)) hkn _
      (hmeas_k hmeas_step)
  have hset : {w : EpisodePath X A | terminalHitTime Δ w ≤ (n : ℕ∞)} =
      ⋃ k ∈ Finset.range (n + 1), {w : EpisodePath X A | (w k).1.1 ∈ Δ} := by
    ext w
    simp [terminalHitTime_le_coe_iff]
  exact hset.symm ▸ hmeas_u

/-- Measurability of `terminalHitTime Δ`. -/
theorem measurable_terminalHitTime {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] (Δ : Set X) :
    Measurable (terminalHitTime (X := X) (A := A) Δ) :=
  withTopNat_measurableSpace_eq_enat ▸ (isStoppingTime_terminalHitTime Δ).measurable'

/-- Measurability of the non-absorption event `{w | terminalHitTime Δ w = ⊤}`. -/
lemma measurableSet_terminalHitTime_eq_top {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] (Δ : Set X) :
    MeasurableSet {w : EpisodePath X A | terminalHitTime Δ w = ⊤} :=
  (isStoppingTime_terminalHitTime Δ).measurableSet_eq_top

/-- Measurability of the finite-absorption event `{w | terminalHitTime Δ w < ⊤}`. -/
lemma measurableSet_terminalHitTime_lt_top {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] (Δ : Set X) :
    MeasurableSet {w : EpisodePath X A | terminalHitTime Δ w < ⊤} := by
  have heq : {w : EpisodePath X A | terminalHitTime Δ w < ⊤} =
      ({w : EpisodePath X A | terminalHitTime Δ w = ⊤})ᶜ := by
    ext w
    simp [lt_top_iff_ne_top]
  rw [heq]
  exact (measurableSet_terminalHitTime_eq_top Δ).compl

end TerminalHitTime

/-! ### Almost-sure absorption and return truncation -/

section DeterministicTruncation

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  (M : FiniteMDP X A)

/-- Deterministic truncation identity: if all rewards from step `T + 1` onward vanish, then
`M.totalReward w = M.truncReward T w`. -/
lemma FiniteMDP.totalReward_eq_truncReward_of_reward_eq_zero_ge
    {w : EpisodePath X A} {T : ℕ} (h : ∀ t : ℕ, T ≤ t → (w (t + 1)).2 = 0) :
    M.totalReward w = M.truncReward T w := by
  rw [FiniteMDP.totalReward_def, FiniteMDP.truncReward_def]
  refine tsum_eq_sum fun t ht ↦ ?_
  rw [Finset.mem_range, not_lt] at ht
  rw [h t ht, mul_zero]

end DeterministicTruncation

section InitStateAE

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
  (M : FiniteMDP X A)

/-- Starting from state `x`, the initial state `X_0` equals `x` almost surely under
`M.episodeLaw x (smToPolicy π)`. -/
lemma FiniteMDP.ae_eval_zero_state_eq (x : X) (π : SMPolicy X A) :
    ∀ᵐ w ∂(M.episodeLaw x (smToPolicy π)), (w 0).1.1 = x := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  rw [ae_iff, M.episodeLaw_smToPolicy, M.episodeLawFromInit_def]
  have hmeas : MeasurableSet {p : EpisodeStep X A | p.1.1 ≠ x} :=
    measurable_fst (@MeasurableSet.of_discrete (StateAction X A) _ _ {z | z.1 ≠ x})
  have hpre : {w : EpisodePath X A | ¬(w 0).1.1 = x} =
      (fun w : EpisodePath X A ↦ w 0) ⁻¹' {p : EpisodeStep X A | p.1.1 ≠ x} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hmeas,
    markovChainLaw_map_eval_zero, initFromPMF_apply _ hmeas]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hz : z.1 = x
  · simp [Set.indicator_of_notMem, hz]
  · rw [initStateActionPMF_apply_of_ne hz, zero_mul]

end InitStateAE

section AbsorptionAE

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
  [DecidableEq X]
  (M : FiniteMDP X A)

/-- Under an absorbing terminal set `Δ`, once an episode enters `Δ`, it almost surely remains in
`Δ` at every subsequent step and receives zero reward at every subsequent step. -/
theorem FiniteMDP.ae_mem_terminal_of_ge_hitTime {Δ : Set X} (hΔ : M.HasAbsorbingTerminal Δ)
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) :
    ∀ᵐ w ∂(M.episodeLawFromInit ν π),
      ∀ n m : ℕ, (w n).1.1 ∈ Δ → n ≤ m → (w m).1.1 ∈ Δ ∧ (w (m + 1)).2 = 0 := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  have _ : IsProbabilityMeasure (initFromPMF ν) := isProbabilityMeasure_initFromPMF ν
  have hstep : ∀ k : ℕ, ∀ᵐ w ∂(M.episodeLawFromInit ν π),
      (w k).1.1 ∈ Δ → (w (k + 1)).1.1 ∈ Δ ∧ (w (k + 1)).2 = 0 := by
    intro k
    let bad : Set (EpisodeStep X A × EpisodeStep X A) :=
      {q | q.1.1.1 ∈ Δ ∧ ¬(q.2.1.1 ∈ Δ ∧ q.2.2 = 0)}
    have hbad_meas : MeasurableSet bad := by
      have h1 : MeasurableSet {q : EpisodeStep X A × EpisodeStep X A | q.1.1.1 ∈ Δ} :=
        (measurable_fst.comp measurable_fst)
          (@MeasurableSet.of_discrete (StateAction X A) _ _ {z | z.1 ∈ Δ})
      have h2 : MeasurableSet {q : EpisodeStep X A × EpisodeStep X A | q.2.1.1 ∈ Δ} :=
        (measurable_fst.comp measurable_snd)
          (@MeasurableSet.of_discrete (StateAction X A) _ _ {z | z.1 ∈ Δ})
      have h3 : MeasurableSet {q : EpisodeStep X A × EpisodeStep X A | q.2.2 = 0} :=
        (measurable_snd.comp measurable_snd) (measurableSet_singleton (0 : ℝ))
      exact h1.inter (h2.inter h3).compl
    have hproj_meas : Measurable (fun w : EpisodePath X A ↦ (w k, w (k + 1))) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
    rw [ae_iff]
    have hset :
        {w : EpisodePath X A | ¬((w k).1.1 ∈ Δ → (w (k + 1)).1.1 ∈ Δ ∧ (w (k + 1)).2 = 0)} =
          (fun w : EpisodePath X A ↦ (w k, w (k + 1))) ⁻¹' bad := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, bad, not_imp]
    rw [hset, ← Measure.map_apply hproj_meas hbad_meas, M.episodeLawFromInit_def,
      markovChainLaw_map_pair_succ (initFromPMF ν) (M.smStepKernel π) k,
      Measure.compProd_apply hbad_meas]
    have hzero_slice : ∀ p : EpisodeStep X A,
        M.smStepKernel π p (Prod.mk p ⁻¹' bad) = 0 := fun p ↦ by
      by_cases hp : p.1.1 ∈ Δ
      · have hslice : Prod.mk p ⁻¹' bad = {q : EpisodeStep X A | ¬(q.1.1 ∈ Δ ∧ q.2 = 0)} := by
          ext q; simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq, hp, true_and]
        have hslice_meas : MeasurableSet {q : EpisodeStep X A | ¬(q.1.1 ∈ Δ ∧ q.2 = 0)} :=
          ((measurable_fst (@MeasurableSet.of_discrete (StateAction X A) _ _ {z | z.1 ∈ Δ})).inter
            (measurable_snd (measurableSet_singleton (0 : ℝ)))).compl
        rw [FiniteMDP.smStepKernel_apply, hslice, M.stepDistFrom_apply p.1 π hslice_meas]
        refine Finset.sum_eq_zero fun z' _ ↦ ?_
        by_cases hz' : z'.1 ∈ Δ
        · have hpre :
              (fun r : ℝ ↦ (z', r)) ⁻¹' {q : EpisodeStep X A | ¬(q.1.1 ∈ Δ ∧ q.2 = 0)} =
                ({0} : Set ℝ)ᶜ := by
            ext r
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, hz', true_and, Set.mem_compl_iff,
              Set.mem_singleton_iff]
          rw [hpre, hΔ.reward_dirac p.1.1 hp p.1.2 z'.1,
            Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl,
            Set.indicator_of_notMem (by simp), mul_zero]
        · rw [hΔ.prob_eq_zero_of_not_mem hp p.1.2 hz', zero_mul, zero_mul]
      · have hslice : Prod.mk p ⁻¹' bad = ∅ := by
          ext q
          simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq, hp, false_and,
            Set.mem_empty_iff_false]
        rw [hslice, measure_empty]
    simp_rw [hzero_slice, lintegral_zero]
  filter_upwards [ae_all_iff.mpr hstep] with w hw n m hn hnm
  have hmem : ∀ d : ℕ, (w (n + d)).1.1 ∈ Δ := fun d ↦ by
    induction d with
    | zero => simpa only [Nat.add_zero] using hn
    | succ d ih => exact (hw (n + d) ih).1
  have hm : (w m).1.1 ∈ Δ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact hmem d
  exact ⟨hm, (hw m hm).2⟩

/-- Almost-sure absorption under `M.episodeLaw x (smToPolicy π)`. -/
theorem FiniteMDP.ae_mem_terminal_of_ge_hitTime_episodeLaw {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) (x : X) (π : SMPolicy X A) :
    ∀ᵐ w ∂(M.episodeLaw x (smToPolicy π)),
      ∀ n m : ℕ, (w n).1.1 ∈ Δ → n ≤ m → (w m).1.1 ∈ Δ ∧ (w (m + 1)).2 = 0 := by
  rw [M.episodeLaw_smToPolicy]
  exact M.ae_mem_terminal_of_ge_hitTime hΔ (initStateActionPMF x π) π

/-- Under an absorbing terminal set `Δ`, whenever `terminalHitTime Δ w = T`, the total discounted
return `M.totalReward w` coincides almost surely with the finite sum `M.truncReward T w`. -/
theorem FiniteMDP.ae_totalReward_eq_trunc_terminalHitTime {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) (ν : PMF (StateAction X A)) (π : SMPolicy X A) :
    ∀ᵐ w ∂(M.episodeLawFromInit ν π),
      ∀ T : ℕ, terminalHitTime Δ w = (T : ℕ∞) →
        M.totalReward w = ∑ t ∈ Finset.range T, M.γ ^ t * (w (t + 1)).2 := by
  filter_upwards [M.ae_mem_terminal_of_ge_hitTime hΔ ν π] with w hw T hT
  rw [← FiniteMDP.truncReward_def]
  exact M.totalReward_eq_truncReward_of_reward_eq_zero_ge fun t ht ↦
    (hw T t (mem_of_terminalHitTime_eq_coe hT) ht).2

/-- Almost-sure return truncation under `M.episodeLaw x (smToPolicy π)`. -/
theorem FiniteMDP.ae_totalReward_eq_trunc_terminalHitTime_episodeLaw {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) (x : X) (π : SMPolicy X A) :
    ∀ᵐ w ∂(M.episodeLaw x (smToPolicy π)),
      ∀ T : ℕ, terminalHitTime Δ w = (T : ℕ∞) →
        M.totalReward w = ∑ t ∈ Finset.range T, M.γ ^ t * (w (t + 1)).2 := by
  rw [M.episodeLaw_smToPolicy]
  exact M.ae_totalReward_eq_trunc_terminalHitTime hΔ (initStateActionPMF x π) π

/-- Starting from a terminal state `x ∈ Δ`, `M.totalReward = 0` almost surely under
`M.episodeLaw x (smToPolicy π)`. -/
theorem FiniteMDP.ae_totalReward_eq_zero_of_mem_terminal {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) {x : X} (hx : x ∈ Δ) (π : SMPolicy X A) :
    ∀ᵐ w ∂(M.episodeLaw x (smToPolicy π)), M.totalReward w = 0 := by
  filter_upwards [M.ae_eval_zero_state_eq x π,
    M.ae_totalReward_eq_trunc_terminalHitTime_episodeLaw hΔ x π] with w hw0 htr
  have hT : terminalHitTime Δ w = (0 : ℕ) := terminalHitTime_eq_zero_of_mem (hw0.symm ▸ hx)
  simpa only [Finset.range_zero, Finset.sum_empty] using htr 0 hT

/-- Every SM policy has value `0` on an absorbing terminal set `Δ`. -/
theorem FiniteMDP.valueSM_eq_zero_of_mem_terminal {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) (π : SMPolicy X A) {x : X} (hx : x ∈ Δ) :
    M.valueSM π x = 0 := by
  rw [FiniteMDP.valueSM_def, FiniteMDP.valuePolicy_def]
  rw [integral_congr_ae (M.ae_totalReward_eq_zero_of_mem_terminal hΔ hx π), integral_zero]

end AbsorptionAE

/-! ### Stopped episode paths -/

section StoppedPath

/-- Normalize a single episode step on `Δ` by replacing the irrelevant terminal action with a
fixed canonical action in `A x` while keeping the state `x` and reward `r`. -/
def normalizeOnTerminal {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (p : EpisodeStep X A) : EpisodeStep X A :=
  let _ := Classical.propDecidable (p.1.1 ∈ Δ)
  if p.1.1 ∈ Δ then (⟨p.1.1, Classical.arbitrary (A p.1.1)⟩, p.2) else p

/-- `normalizeOnTerminal Δ p` replaces the action by `Classical.arbitrary` when `p.1.1 ∈ Δ`. -/
@[simp] lemma normalizeOnTerminal_of_mem {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    {Δ : Set X} {p : EpisodeStep X A} (hp : p.1.1 ∈ Δ) :
    normalizeOnTerminal Δ p = (⟨p.1.1, Classical.arbitrary (A p.1.1)⟩, p.2) := by
  simp [normalizeOnTerminal, hp]

/-- `normalizeOnTerminal Δ p` leaves `p` unchanged when `p.1.1 ∉ Δ`. -/
@[simp] lemma normalizeOnTerminal_of_notMem {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    {Δ : Set X} {p : EpisodeStep X A} (hp : p.1.1 ∉ Δ) :
    normalizeOnTerminal Δ p = p := by
  simp [normalizeOnTerminal, hp]

/-- `normalizeOnTerminal` preserves the state coordinate. -/
@[simp] lemma normalizeOnTerminal_state {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (p : EpisodeStep X A) : (normalizeOnTerminal Δ p).1.1 = p.1.1 := by
  by_cases hp : p.1.1 ∈ Δ <;> simp [hp]

/-- `normalizeOnTerminal` preserves the reward coordinate. -/
@[simp] lemma normalizeOnTerminal_reward {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (p : EpisodeStep X A) : (normalizeOnTerminal Δ p).2 = p.2 := by
  by_cases hp : p.1.1 ∈ Δ <;> simp [hp]

/-- Measurability of `normalizeOnTerminal Δ`. -/
lemma measurable_normalizeOnTerminal {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] (Δ : Set X) :
    Measurable (normalizeOnTerminal (X := X) (A := A) Δ) := by
  classical
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  let f : StateAction X A → StateAction X A := fun z ↦
    if z.1 ∈ Δ then ⟨z.1, Classical.arbitrary (A z.1)⟩ else z
  have hfirst_eq : (fun p : EpisodeStep X A ↦ (normalizeOnTerminal Δ p).1) = f ∘ Prod.fst := by
    funext p
    by_cases hp : p.1.1 ∈ Δ <;> simp [f, hp]
  have hfirst : Measurable (fun p : EpisodeStep X A ↦ (normalizeOnTerminal Δ p).1) := by
    rw [hfirst_eq]
    exact (Measurable.of_discrete (f := f)).comp measurable_fst
  have hpair : normalizeOnTerminal (X := X) (A := A) Δ =
      fun p ↦ ((normalizeOnTerminal Δ p).1, p.2) := by
    funext p
    by_cases hp : p.1.1 ∈ Δ <;> simp [hp]
  rw [hpair]
  exact hfirst.prodMk measurable_snd

/-- One-step recursion for the stopped episode path: once in `Δ`, freeze the terminal state
(with canonical action) and set all subsequent rewards to `0`. -/
def stoppedStep {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (prev next : EpisodeStep X A) : EpisodeStep X A :=
  let _ := Classical.propDecidable (prev.1.1 ∈ Δ)
  if prev.1.1 ∈ Δ then (prev.1, 0) else normalizeOnTerminal Δ next

/-- Once `prev.1.1 ∈ Δ`, `stoppedStep Δ prev next` freezes the state-action pair with reward `0`. -/
@[simp] lemma stoppedStep_of_mem {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    {Δ : Set X} {prev next : EpisodeStep X A} (hp : prev.1.1 ∈ Δ) :
    stoppedStep Δ prev next = (prev.1, 0) := by
  simp [stoppedStep, hp]

/-- While `prev.1.1 ∉ Δ`, `stoppedStep Δ prev next` advances via `normalizeOnTerminal Δ next`. -/
@[simp] lemma stoppedStep_of_notMem {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    {Δ : Set X} {prev next : EpisodeStep X A} (hp : prev.1.1 ∉ Δ) :
    stoppedStep Δ prev next = normalizeOnTerminal Δ next := by
  simp [stoppedStep, hp]

/-- Measurability of `stoppedStep Δ` as an uncurried function on pairs. -/
lemma measurable_stoppedStep {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] (Δ : Set X) :
    Measurable (fun q : EpisodeStep X A × EpisodeStep X A ↦ stoppedStep Δ q.1 q.2) := by
  classical
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have hcond : MeasurableSet {q : EpisodeStep X A × EpisodeStep X A | q.1.1.1 ∈ Δ} :=
    (measurable_fst.comp measurable_fst)
      (@MeasurableSet.of_discrete (StateAction X A) _ _ {z | z.1 ∈ Δ})
  have hfun : (fun q : EpisodeStep X A × EpisodeStep X A ↦ stoppedStep Δ q.1 q.2) =
      fun q ↦ if q.1.1.1 ∈ Δ then (q.1.1, (0 : ℝ)) else normalizeOnTerminal Δ q.2 := by
    funext q
    by_cases hq : q.1.1.1 ∈ Δ <;> simp [hq]
  rw [hfun]
  exact Measurable.ite hcond
    ((measurable_fst.comp measurable_fst).prodMk measurable_const)
    ((measurable_normalizeOnTerminal Δ).comp measurable_snd)

/-- Stopped trajectory associated to an episode path `w` and terminal set `Δ`: agrees identically
with `w` strictly before `T_Δ`, records `(X_{T_Δ}, R_{T_Δ})` with canonical action at `T_Δ`, and
freezes at `(X_{T_Δ}, 0)` after `T_Δ`. -/
def stoppedPath {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (w : EpisodePath X A) : EpisodePath X A
  | 0 => normalizeOnTerminal Δ (w 0)
  | t + 1 => stoppedStep Δ (stoppedPath Δ w t) (w (t + 1))

/-- Evaluation of `stoppedPath Δ w` at time `0`. -/
@[simp] lemma stoppedPath_zero {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (w : EpisodePath X A) :
    stoppedPath Δ w 0 = normalizeOnTerminal Δ (w 0) := by
  rfl

/-- Evaluation of `stoppedPath Δ w` at time `t + 1`. -/
@[simp] lemma stoppedPath_succ {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (w : EpisodePath X A) (t : ℕ) :
    stoppedPath Δ w (t + 1) = stoppedStep Δ (stoppedPath Δ w t) (w (t + 1)) := by
  rfl

/-- Measurability of `stoppedPath Δ`. -/
lemma measurable_stoppedPath {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] (Δ : Set X) :
    Measurable (stoppedPath (X := X) (A := A) Δ) := by
  rw [measurable_pi_iff]
  intro t
  induction t with
  | zero => exact (measurable_normalizeOnTerminal Δ).comp (measurable_pi_apply 0)
  | succ t ih =>
    exact (measurable_stoppedStep Δ).comp (ih.prodMk (measurable_pi_apply (t + 1)))

/-- `(stoppedPath Δ w t).1.1 ∈ Δ` iff `terminalHitTime Δ w ≤ t`. -/
lemma stoppedPath_mem_iff {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (w : EpisodePath X A) :
    ∀ t : ℕ, (stoppedPath Δ w t).1.1 ∈ Δ ↔ terminalHitTime Δ w ≤ (t : ℕ∞)
  | 0 => by
    rw [stoppedPath_zero, normalizeOnTerminal_state, terminalHitTime_le_coe_iff]
    simp only [Nat.le_zero, exists_eq_left]
  | t + 1 => by
    rw [stoppedPath_succ]
    by_cases ht : (stoppedPath Δ w t).1.1 ∈ Δ
    · rw [stoppedStep_of_mem ht]
      have hle : terminalHitTime Δ w ≤ (t : ℕ∞) := (stoppedPath_mem_iff Δ w t).mp ht
      exact ⟨fun _ ↦ hle.trans (Nat.cast_le.mpr (Nat.le_succ t)), fun _ ↦ ht⟩
    · rw [stoppedStep_of_notMem ht, normalizeOnTerminal_state, terminalHitTime_le_coe_iff]
      have hprev : ∀ k ≤ t, (w k).1.1 ∉ Δ := fun k hk hmem ↦
        ht ((stoppedPath_mem_iff Δ w t).mpr ((terminalHitTime_le_coe_iff Δ w t).mpr ⟨k, hk, hmem⟩))
      constructor
      · intro h; exact ⟨t + 1, le_rfl, h⟩
      · rintro ⟨k, hk, hmem⟩
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact hmem
        · exact (hprev k (Nat.lt_succ_iff.mp hlt) hmem).elim

/-- `stoppedPath Δ w` agrees with `w` at every time `t < terminalHitTime Δ w`. -/
lemma stoppedPath_eq_of_lt_hitTime {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (w : EpisodePath X A) :
    ∀ t : ℕ, (t : ℕ∞) < terminalHitTime Δ w → stoppedPath Δ w t = w t
  | 0, hlt => by
    have h0 : (w 0).1.1 ∉ Δ := fun h ↦
      hlt.not_ge ((terminalHitTime_le_coe_iff Δ w 0).mpr ⟨0, le_rfl, h⟩)
    rw [stoppedPath_zero, normalizeOnTerminal_of_notMem h0]
  | t + 1, hlt => by
    have ht_not : (stoppedPath Δ w t).1.1 ∉ Δ := fun h ↦
      hlt.not_ge (((stoppedPath_mem_iff Δ w t).mp h).trans (Nat.cast_le.mpr (Nat.le_succ t)))
    have ht1 : (w (t + 1)).1.1 ∉ Δ := fun h ↦
      hlt.not_ge ((terminalHitTime_le_coe_iff Δ w (t + 1)).mpr ⟨t + 1, le_rfl, h⟩)
    rw [stoppedPath_succ, stoppedStep_of_notMem ht_not, normalizeOnTerminal_of_notMem ht1]

/-- `stoppedPath Δ` preserves `terminalHitTime Δ`. -/
lemma terminalHitTime_stoppedPath {X : Type*} {A : X → Type*} [∀ x, Nonempty (A x)]
    (Δ : Set X) (w : EpisodePath X A) :
    terminalHitTime Δ (stoppedPath Δ w) = terminalHitTime Δ w := by
  cases h : terminalHitTime Δ w with
  | top =>
    refine (terminalHitTime_eq_top_iff Δ (stoppedPath Δ w)).mpr fun n hn ↦ ?_
    have hle := (stoppedPath_mem_iff Δ w n).mp hn
    rw [h] at hle
    exact (ENat.natCast_lt_top n).not_ge hle
  | coe n =>
    refine (terminalHitTime_eq_coe_iff Δ (stoppedPath Δ w) n).mpr ⟨?_, fun k hk hmem ↦ ?_⟩
    · exact (stoppedPath_mem_iff Δ w n).mpr h.le
    · have hle := (stoppedPath_mem_iff Δ w k).mp hmem
      rw [h] at hle
      exact hk.not_ge (Nat.cast_le.mp hle)

end StoppedPath

end Papers.arxiv_2501_08800
