module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Markovich, D. V. Osipov, "Information
   Spreading in Random Graphs Evoving by Norros-Reittu Model", arXiv:2505.09713,
   https://arxiv.org/abs/2505.09713. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Basic
import TauCeti.Probability.Cdf

/-!
# Definitions for Information Spreading in Norros–Reittu Random Graphs

Core mathematical definitions and discrete Markov-chain constructions for message propagation on
random multigraphs evolving under the Norros–Reittu preferential attachment model.

## Main declarations

* `totalCapacity`: cumulative node capacity $L_N = \sum_{i=0}^N \Lambda_i$.
* `HasNorrosReittuCapacityTail`, `hasNorrosReittuCapacityTail_cdf_paretoMeasure`,
  `paretoMeasure_not_integrable_id`, `paretoMeasure_integral_id`: `ProbabilityTheory.IsCdf`
  regular-variation tail $1 - F(x) = x^{-\tau + 1}\ell(x)$ with $\tau > 1$,
  `Asymptotics.IsSlowlyVarying ℓ`, lower support bound $1$, Pareto realization, and the
  infinite/finite-mean dichotomy across $1 < \tau \le 2$ and $\tau > 2$.
* `edgeIntensity`, `edgeSurvivalProb`, `edgeDeletionProb`: Poisson edge-addition intensity
  $\Lambda_i \Lambda_j / L_j$ and old-edge deletion probability $P_{N+1} = 1 - L_N / L_{N+1}$.
* `transmissionProb`: conditional single-step message transmission probability
  $p_{k+1}(S_k, \Lambda) = 1 - \prod_{w \in S_k} \exp(-\Lambda_w \Lambda_{k+1} / L_{k+1})$.
* `NorrosReittuState`, `initialNorrosReittuState`, `initialNorrosReittuRandomState`,
  `norrosReittuStepPMF`, `norrosReittuPathPMF`: exact discrete-time Markov evolution of the
  Norros–Reittu multigraph and infected node set, including the random self-loop initial state.
* `norrosReittuClockSpreadPMF`, `norrosReittuClockJointPMF`, `norrosReittuRatioCDF`:
  Poisson-clock marginal spread PMF, joint spread/node-count PMF, and infected-fraction CDF on the
  full Norros–Reittu chain.
* `infectedSpreadStepPMF`, `infectedSpreadPathPMF`: marginal Bernoulli-step infection-set
  evolution ignoring self-loops and deleted old edges.
* `poissonBinomialCountPMF`: Poisson-binomial success-count PMF $\psi(i, p, k)$ for $\#S_k$.

## Source correspondence

* `main__3_.tex`, Section 1 (`\label{Sec1}`, equations `(2)`,
  `(3a)`, `(3)`), Section 2 (`\label{Sec2}`, equation `(0)`, Step 1, Step $N+1$, equation
  `(eq:e1)`, `\label{lemma1}` equations `(12a)`, `(12aa)`), and Section 3 (`\label{Sec3}`,
  equation `(eq:e2)`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Nat NNReal Topology unitInterval

namespace Papers.arxiv_2505_09713

noncomputable section

/-! ### Node capacities and regular variation -/

/-- Cumulative node capacity $L_N = \sum_{i=0}^N \Lambda_i$ after $N$ evolution steps. -/
def totalCapacity (Λ : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), Λ i

lemma totalCapacity_def (Λ : ℕ → ℝ) (N : ℕ) :
    totalCapacity Λ N = ∑ i ∈ Finset.range (N + 1), Λ i := by
  unfold totalCapacity; rfl

@[simp]
lemma totalCapacity_zero (Λ : ℕ → ℝ) : totalCapacity Λ 0 = Λ 0 := by
  simp [totalCapacity_def]

lemma totalCapacity_succ (Λ : ℕ → ℝ) (N : ℕ) :
    totalCapacity Λ (N + 1) = totalCapacity Λ N + Λ (N + 1) := by
  simp [totalCapacity_def, Finset.sum_range_succ]

lemma totalCapacity_pos {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 < Λ i) (N : ℕ) :
    0 < totalCapacity Λ N := by
  rw [totalCapacity_def]
  exact Finset.sum_pos (fun i _ ↦ hΛ i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩

lemma totalCapacity_nonneg {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (N : ℕ) :
    0 ≤ totalCapacity Λ N := by
  rw [totalCapacity_def]
  exact Finset.sum_nonneg (fun i _ ↦ hΛ i)

lemma totalCapacity_le_succ {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (N : ℕ) :
    totalCapacity Λ N ≤ totalCapacity Λ (N + 1) := by
  rw [totalCapacity_succ]
  linarith [hΛ (N + 1)]

/-- Regular-variation condition for the common capacity cumulative distribution function $F$:
$F$ satisfies `ProbabilityTheory.IsCdf F`, $\tau > 1$, $\ell$ is slowly varying
(`Asymptotics.IsSlowlyVarying ℓ`), $1 - F(x) = x^{-\tau + 1} \ell(x)$ for $x \ge 1$, and
$F(x) = 0$ for $x < 1$ (corresponding to $\mathbb{P}(\Lambda_0 \ge 1) = 1$). -/
def HasNorrosReittuCapacityTail (F : ℝ → ℝ) (τ : ℝ) (ℓ : ℝ → ℝ) : Prop :=
  ProbabilityTheory.IsCdf F ∧ 1 < τ ∧ Asymptotics.IsSlowlyVarying ℓ ∧
    (∀ x : ℝ, 1 ≤ x → 1 - F x = x ^ (-τ + 1) * ℓ x) ∧
    (∀ x : ℝ, x < 1 → F x = 0)

lemma hasNorrosReittuCapacityTail_def (F : ℝ → ℝ) (τ : ℝ) (ℓ : ℝ → ℝ) :
    HasNorrosReittuCapacityTail F τ ℓ =
      (ProbabilityTheory.IsCdf F ∧ 1 < τ ∧ Asymptotics.IsSlowlyVarying ℓ ∧
        (∀ x : ℝ, 1 ≤ x → 1 - F x = x ^ (-τ + 1) * ℓ x) ∧
        (∀ x : ℝ, x < 1 → F x = 0)) := by
  unfold HasNorrosReittuCapacityTail; rfl

lemma hasNorrosReittuCapacityTail_iff {F : ℝ → ℝ} {τ : ℝ} {ℓ : ℝ → ℝ} :
    HasNorrosReittuCapacityTail F τ ℓ ↔
      ProbabilityTheory.IsCdf F ∧ 1 < τ ∧ Asymptotics.IsSlowlyVarying ℓ ∧
        (∀ x : ℝ, 1 ≤ x → 1 - F x = x ^ (-τ + 1) * ℓ x) ∧
        (∀ x : ℝ, x < 1 → F x = 0) := by
  unfold HasNorrosReittuCapacityTail; exact Iff.rfl

/-- Any distribution function satisfying `HasNorrosReittuCapacityTail F τ ℓ` is a valid CDF. -/
lemma HasNorrosReittuCapacityTail.isCdf {F : ℝ → ℝ} {τ : ℝ} {ℓ : ℝ → ℝ}
    (h : HasNorrosReittuCapacityTail F τ ℓ) : ProbabilityTheory.IsCdf F := by
  rw [hasNorrosReittuCapacityTail_iff] at h
  exact h.1

/-- If a probability measure `μ` on `ℝ` has a CDF satisfying `HasNorrosReittuCapacityTail`, then
its upper tail equals $x^{-\tau + 1}\ell(x)$ for $x \ge 1$ and it assigns zero mass to
$(-\infty, 1)$. -/
lemma HasNorrosReittuCapacityTail.measureReal_Ioi_of_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ : ℝ} {ℓ : ℝ → ℝ} (h : HasNorrosReittuCapacityTail (cdf μ) τ ℓ) :
    (∀ x : ℝ, 1 ≤ x → μ.real (Set.Ioi x) = x ^ (-τ + 1) * ℓ x) ∧ μ (Set.Iio 1) = 0 := by
  rcases hasNorrosReittuCapacityTail_iff.mp h with ⟨_, _, _, htail, hlt⟩
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf, htail x hx]
  · have hle : μ.real (Set.Iio 1) ≤ 0 :=
      (MeasureTheory.Measure.measureReal_Iio_le_iff_forall_cdf_le μ).mpr fun y hy ↦
        (hlt y hy).le
    rw [← measureReal_eq_zero_iff]
    exact le_antisymm hle measureReal_nonneg

/-- For every $\tau > 1$, the cumulative distribution function of `paretoMeasure 1 (τ - 1)`
satisfies `HasNorrosReittuCapacityTail (cdf (paretoMeasure 1 (τ - 1))) τ (fun _ ↦ 1)`. -/
lemma hasNorrosReittuCapacityTail_cdf_paretoMeasure {τ : ℝ} (hτ : 1 < τ) :
    HasNorrosReittuCapacityTail (cdf (paretoMeasure 1 (τ - 1))) τ (fun _ ↦ 1) := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  rw [hasNorrosReittuCapacityTail_iff]
  refine ⟨ProbabilityTheory.isCdf_cdf _, hτ,
    ⟨Eventually.of_forall fun _ ↦ zero_lt_one, fun c _ ↦ by simp⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hpow : x⁻¹ ^ (τ - 1) = x ^ (-τ + 1) := by
      rw [Real.inv_rpow hx0, ← Real.rpow_neg hx0]
      congr 1
      ring
    simp [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hτ1 x, not_lt.mpr hx, hpow]
  · simp [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hτ1 x, hx]

/-- The canonical Pareto capacity distribution function $F(x) = \max(0, 1 - x^{-\tau + 1})$
satisfies `HasNorrosReittuCapacityTail F τ (fun _ ↦ 1)` for every $\tau > 1$. -/
lemma hasNorrosReittuCapacityTail_pareto {τ : ℝ} (hτ : 1 < τ) :
    HasNorrosReittuCapacityTail (fun x : ℝ ↦ if 1 ≤ x then 1 - x ^ (-τ + 1) else 0)
      τ (fun _ ↦ 1) := by
  have hτ1 : 0 < τ - 1 := sub_pos.mpr hτ
  have hfun : (fun x : ℝ ↦ if 1 ≤ x then 1 - x ^ (-τ + 1) else 0) =
      cdf (paretoMeasure 1 (τ - 1)) := by
    ext x
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hτ1 x]
    by_cases hx : 1 ≤ x
    · have hnot : ¬ x < 1 := not_lt.mpr hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      have hpow : x⁻¹ ^ (τ - 1) = x ^ (-τ + 1) := by
        rw [Real.inv_rpow hx0, ← Real.rpow_neg hx0]
        congr 1
        ring
      simp [hx, hnot, hpow]
    · have hlt : x < 1 := lt_of_not_ge hx
      simp [hx, hlt]
  rw [hfun]
  exact hasNorrosReittuCapacityTail_cdf_paretoMeasure hτ

/-- For $1 < \tau \le 2$, the Pareto capacity law `paretoMeasure 1 (τ - 1)` has infinite mean. -/
lemma paretoMeasure_not_integrable_id {τ : ℝ} (hτ1 : 1 < τ) (hτ2 : τ ≤ 2) :
    ¬ Integrable id (paretoMeasure 1 (τ - 1)) :=
  TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one (sub_pos.mpr hτ1) (by linarith)

/-- For $\tau > 2$, the Pareto capacity law `paretoMeasure 1 (τ - 1)` has finite mean equal to
$(\tau - 1) / (\tau - 2)$. -/
lemma paretoMeasure_integral_id {τ : ℝ} (hτ : 2 < τ) :
    Integrable id (paretoMeasure 1 (τ - 1)) ∧
      ∫ x, x ∂paretoMeasure 1 (τ - 1) = (τ - 1) / (τ - 2) := by
  refine ⟨(TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one
    (by linarith)).mpr (by linarith), ?_⟩
  rw [TauCeti.Probability.integral_id_paretoMeasure zero_lt_one (by linarith)]
  ring

/-! ### Edge intensities, deletion probabilities, and transmission probability -/

/-- Poisson edge-addition intensity $\Lambda_i \Lambda_j / L_j$ between node $i$ and new node
$j$. -/
def edgeIntensity (Λ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  Λ i * Λ j / totalCapacity Λ j

lemma edgeIntensity_def (Λ : ℕ → ℝ) (i j : ℕ) :
    edgeIntensity Λ i j = Λ i * Λ j / totalCapacity Λ j := by
  unfold edgeIntensity; rfl

lemma edgeIntensity_nonneg {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (i j : ℕ) :
    0 ≤ edgeIntensity Λ i j := by
  rw [edgeIntensity_def]
  exact div_nonneg (mul_nonneg (hΛ i) (hΛ j)) (totalCapacity_nonneg hΛ j)

/-- Survival probability $L_N / L_{N+1}$ of an existing edge of $G_N$ at step $N + 1$. -/
def edgeSurvivalProb (Λ : ℕ → ℝ) (N : ℕ) : ℝ :=
  totalCapacity Λ N / totalCapacity Λ (N + 1)

lemma edgeSurvivalProb_def (Λ : ℕ → ℝ) (N : ℕ) :
    edgeSurvivalProb Λ N = totalCapacity Λ N / totalCapacity Λ (N + 1) := by
  unfold edgeSurvivalProb; rfl

lemma edgeSurvivalProb_nonneg {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (N : ℕ) :
    0 ≤ edgeSurvivalProb Λ N :=
  div_nonneg (totalCapacity_nonneg hΛ N) (totalCapacity_nonneg hΛ (N + 1))

lemma edgeSurvivalProb_le_one {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (N : ℕ) :
    edgeSurvivalProb Λ N ≤ 1 := by
  by_cases h0 : totalCapacity Λ (N + 1) = 0
  · simp [edgeSurvivalProb_def, h0]
  · rw [edgeSurvivalProb_def, div_le_one (lt_of_le_of_ne (totalCapacity_nonneg hΛ (N + 1))
      (Ne.symm h0))]
    exact totalCapacity_le_succ hΛ N

/-- Deletion probability $P_{N+1} := 1 - L_N / L_{N+1}$ of each old edge at step $N + 1$. -/
def edgeDeletionProb (Λ : ℕ → ℝ) (N : ℕ) : ℝ :=
  1 - edgeSurvivalProb Λ N

lemma edgeDeletionProb_def (Λ : ℕ → ℝ) (N : ℕ) :
    edgeDeletionProb Λ N = 1 - totalCapacity Λ N / totalCapacity Λ (N + 1) := by
  unfold edgeDeletionProb edgeSurvivalProb; rfl

/-- Unit-interval clamping of the old-edge survival probability $L_N / L_{N+1}$. -/
def edgeSurvivalProbUnit (Λ : ℕ → ℝ) (N : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (edgeSurvivalProb Λ N)

lemma coe_edgeSurvivalProbUnit_of_nonneg {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (N : ℕ) :
    (edgeSurvivalProbUnit Λ N : ℝ) = edgeSurvivalProb Λ N := by
  unfold edgeSurvivalProbUnit
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    ⟨edgeSurvivalProb_nonneg hΛ N, edgeSurvivalProb_le_one hΛ N⟩)

/-- Conditional message transmission probability at step $k + 1$ given current infected set $S$:
$p_{k+1}(S, \Lambda) = 1 - \prod_{w \in S} \exp(-\Lambda_w \Lambda_{k+1} / L_{k+1})$. -/
def transmissionProb (Λ : ℕ → ℝ) (S : Finset ℕ) (k : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 - ∏ w ∈ S, Real.exp (-edgeIntensity Λ w (k + 1)))

lemma coe_transmissionProb_of_nonneg {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (S : Finset ℕ) (k : ℕ) :
    (transmissionProb Λ S k : ℝ) =
      1 - ∏ w ∈ S, Real.exp (-(Λ w * Λ (k + 1) / totalCapacity Λ (k + 1))) := by
  have hprod_pos : 0 < ∏ w ∈ S, Real.exp (-edgeIntensity Λ w (k + 1)) :=
    Finset.prod_pos fun w _ ↦ Real.exp_pos _
  have hprod_le : ∏ w ∈ S, Real.exp (-edgeIntensity Λ w (k + 1)) ≤ 1 := by
    rw [← Real.exp_sum, Real.exp_le_one_iff, Finset.sum_neg_distrib, neg_nonpos]
    exact Finset.sum_nonneg fun w _ ↦ edgeIntensity_nonneg hΛ w (k + 1)
  have hmem : 1 - ∏ w ∈ S, Real.exp (-edgeIntensity Λ w (k + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  unfold transmissionProb
  have hval := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
  simpa only [edgeIntensity_def] using hval

lemma coe_transmissionProb_eq_one_sub_exp_sum {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    (S : Finset ℕ) (k : ℕ) :
    (transmissionProb Λ S k : ℝ) =
      1 - Real.exp (-(Λ (k + 1) / totalCapacity Λ (k + 1) * ∑ w ∈ S, Λ w)) := by
  rw [coe_transmissionProb_of_nonneg hΛ, ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

@[simp]
lemma coe_transmissionProb_singleton_zero {Λ : ℕ → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (k : ℕ) :
    (transmissionProb Λ {0} k : ℝ) =
      1 - Real.exp (-(Λ 0 * Λ (k + 1) / totalCapacity Λ (k + 1))) := by
  rw [coe_transmissionProb_of_nonneg hΛ, Finset.prod_singleton]

/-! ### Discrete-time Norros–Reittu multigraph and infection Markov chains -/

/-- State of the Norros–Reittu multigraph and message-holding node set at step $N$:
`edges i j` records the undirected edge multiplicity between vertices $i$ and $j$, and `infected`
records the subset $S_N \subseteq \{0, \dots, N\}$ of nodes holding the message. -/
@[ext]
structure NorrosReittuState where
  /-- Undirected edge multiplicity between vertices $i$ and $j$. -/
  edges : ℕ → ℕ → ℕ
  /-- Finite set of vertices that have received the message. -/
  infected : Finset ℕ

/-- Canonical initial state $G_0$ with zero edges and single informed vertex $S_0 = \{0\}$. -/
def initialNorrosReittuState : NorrosReittuState where
  edges := fun _ _ ↦ 0
  infected := {0}

@[simp]
lemma initialNorrosReittuState_infected : initialNorrosReittuState.infected = {0} := by
  unfold initialNorrosReittuState; rfl

@[simp]
lemma initialNorrosReittuState_edges (i j : ℕ) : initialNorrosReittuState.edges i j = 0 := by
  unfold initialNorrosReittuState; rfl

/-- Poisson `PMF` on `ℕ` with rate `r : ℝ≥0`. -/
def poissonPMF (r : ℝ≥0) : PMF ℕ :=
  (ProbabilityTheory.poissonMeasure r).toPMF

lemma poissonPMF_def (r : ℝ≥0) :
    poissonPMF r = (ProbabilityTheory.poissonMeasure r).toPMF := by
  unfold poissonPMF; rfl

/-- The measure associated to `poissonPMF r` equals `ProbabilityTheory.poissonMeasure r`. -/
@[simp]
lemma poissonPMF_toMeasure (r : ℝ≥0) :
    (poissonPMF r).toMeasure = poissonMeasure r := by
  rw [poissonPMF_def, Measure.toPMF_toMeasure]

lemma poissonPMF_apply (r : ℝ≥0) (n : ℕ) :
    poissonPMF r n = ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / n !) := by
  rw [poissonPMF, Measure.toPMF_apply, ProbabilityTheory.poissonMeasure_singleton]

@[simp]
lemma poissonPMF_apply_zero (r : ℝ≥0) :
    poissonPMF r 0 = ENNReal.ofReal (Real.exp (-r)) := by
  simp [poissonPMF_apply]

/-- Random initial state $G_0$ with a $\mathrm{Poisson}(\Lambda_0)$ number of self-loops on
vertex $0$, no other edges, and single informed vertex $S_0 = \{0\}$. -/
def initialNorrosReittuRandomState (Λ : ℕ → ℝ) : PMF NorrosReittuState :=
  (poissonPMF (Real.toNNReal (Λ 0))).map fun k ↦
    { edges := fun i j ↦ if i = 0 ∧ j = 0 then k else 0
      infected := {0} }

lemma initialNorrosReittuRandomState_def (Λ : ℕ → ℝ) :
    initialNorrosReittuRandomState Λ =
      (poissonPMF (Real.toNNReal (Λ 0))).map fun k ↦
        { edges := fun i j ↦ if i = 0 ∧ j = 0 then k else 0
          infected := {0} } := by
  unfold initialNorrosReittuRandomState; rfl

/-- Every initial state in the support of `initialNorrosReittuRandomState Λ` has infected vertex
set equal to `{0}`. -/
lemma mem_support_initialNorrosReittuRandomState_infected {Λ : ℕ → ℝ} {s : NorrosReittuState}
    (hs : s ∈ (initialNorrosReittuRandomState Λ).support) : s.infected = {0} := by
  rw [initialNorrosReittuRandomState_def, PMF.mem_support_map_iff] at hs
  rcases hs with ⟨_, _, rfl⟩
  rfl

/-- Binomial `PMF` on `ℕ` with `n` trials and success probability `q : unitInterval`. -/
def binomialNatPMF (n : ℕ) (q : unitInterval) : PMF ℕ :=
  (ProbabilityTheory.binomial n q).toPMF

/-- Bernoulli `PMF` on `Bool` with success probability `q : unitInterval`. -/
def bernoulliBoolPMF (q : unitInterval) : PMF Bool :=
  (ProbabilityTheory.bernoulliMeasure true false q).toPMF

@[simp]
lemma bernoulliBoolPMF_apply_true (q : unitInterval) :
    bernoulliBoolPMF q true = unitInterval.toNNReal q := by
  rw [bernoulliBoolPMF, Measure.toPMF_apply,
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem q (MeasurableSet.singleton true)
      (Set.mem_singleton true) (by simp)]

@[simp]
lemma bernoulliBoolPMF_apply_false (q : unitInterval) :
    bernoulliBoolPMF q false = unitInterval.toNNReal (σ q) := by
  rw [bernoulliBoolPMF, Measure.toPMF_apply,
    ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem q (MeasurableSet.singleton false)
      (by simp) (Set.mem_singleton false)]

/-- Joint law of new Poisson edge counts $E_{k+1}(i, k+1)$ for $i \in \{0, \dots, k+1\}$ at step
$k + 1$, where $E_{k+1}(i, k+1) \sim \mathrm{Poisson}(\Lambda_i \Lambda_{k+1} / L_{k+1})$. -/
def newEdgesPMF (Λ : ℕ → ℝ) (k : ℕ) : PMF (Fin (k + 2) → ℕ) :=
  PMF.pi fun i : Fin (k + 2) ↦ poissonPMF (Real.toNNReal (edgeIntensity Λ i.1 (k + 1)))

lemma newEdgesPMF_def (Λ : ℕ → ℝ) (k : ℕ) :
    newEdgesPMF Λ k =
      PMF.pi fun i : Fin (k + 2) ↦
        poissonPMF (Real.toNNReal (edgeIntensity Λ i.1 (k + 1))) := by
  unfold newEdgesPMF; rfl

/-- Independent binomial thinning of old edges on $\{0, \dots, k\}^2$ with survival probability
$q = L_k / L_{k+1}$ (corresponding to independent deletion with probability $1 - q$). -/
def thinEdgesPMF (q : unitInterval) (edges : ℕ → ℕ → ℕ) (k : ℕ) :
    PMF (ℕ → ℕ → ℕ) :=
  (PMF.pi fun idx : Fin ((k + 1) * (k + 1)) ↦
    let p := finProdFinEquiv.symm idx
    binomialNatPMF (edges p.1.1 p.2.1) q).map
    fun counts i j ↦
      if hi : i ≤ j then
        if hj : j < k + 1 then
          counts (finProdFinEquiv (⟨i, Nat.lt_of_le_of_lt hi hj⟩, ⟨j, hj⟩))
        else 0
      else
        if hi' : i < k + 1 then
          counts (finProdFinEquiv (⟨j, Nat.lt_trans (Nat.lt_of_not_ge hi) hi'⟩, ⟨i, hi'⟩))
        else 0

/-- Adjoin new undirected edges incident to vertex $k + 1$ onto a thinned multigraph on
$\{0, \dots, k\}$. -/
def addNewEdges (k : ℕ) (thinned : ℕ → ℕ → ℕ) (newEdges : Fin (k + 2) → ℕ) (i j : ℕ) : ℕ :=
  if i = k + 1 then
    if hj : j < k + 2 then newEdges ⟨j, hj⟩ else 0
  else if j = k + 1 then
    if hi : i < k + 2 then newEdges ⟨i, hi⟩ else 0
  else
    thinned i j

/-- Update the infected vertex set at step $k + 1$: vertex $k + 1$ receives the message iff at
least one new edge connects $k + 1$ to some $w \in S_k$. -/
def updateInfected (S : Finset ℕ) (k : ℕ) (newEdges : Fin (k + 2) → ℕ) : Finset ℕ := by
  classical
  exact if ∃ w ∈ S, ∃ hw : w < k + 2, 0 < newEdges ⟨w, hw⟩ then insert (k + 1) S else S

lemma updateInfected_def (S : Finset ℕ) (k : ℕ) (newEdges : Fin (k + 2) → ℕ) :
    updateInfected S k newEdges = by
      classical
      exact if ∃ w ∈ S, ∃ hw : w < k + 2, 0 < newEdges ⟨w, hw⟩ then insert (k + 1) S else S := by
  unfold updateInfected; rfl

/-- Single-step Markov transition kernel of the full Norros–Reittu multigraph and
message-spreading process from step $k$ to step $k + 1$. -/
def norrosReittuStepPMF (Λ : ℕ → ℝ) (k : ℕ) (state : NorrosReittuState) :
    PMF NorrosReittuState :=
  (thinEdgesPMF (edgeSurvivalProbUnit Λ k) state.edges k).bind fun thinned ↦
    (newEdgesPMF Λ k).map fun newEdges ↦
      { edges := addNewEdges k thinned newEdges
        infected := updateInfected state.infected k newEdges }

lemma norrosReittuStepPMF_def (Λ : ℕ → ℝ) (k : ℕ) (state : NorrosReittuState) :
    norrosReittuStepPMF Λ k state =
      (thinEdgesPMF (edgeSurvivalProbUnit Λ k) state.edges k).bind fun thinned ↦
        (newEdgesPMF Λ k).map fun newEdges ↦
          { edges := addNewEdges k thinned newEdges
            infected := updateInfected state.infected k newEdges } := by
  unfold norrosReittuStepPMF; rfl

/-- Joint law of the $K$-step trajectory $(G_0, S_0), (G_1, S_1), \dots, (G_K, S_K)$ of the
Norros–Reittu multigraph and message-spreading process starting from `init`. -/
def norrosReittuPathPMF (Λ : ℕ → ℝ) (init : NorrosReittuState) :
    (K : ℕ) → PMF (Fin (K + 1) → NorrosReittuState)
  | 0 => PMF.pure (fun _ ↦ init)
  | K + 1 =>
    (norrosReittuPathPMF Λ init K).bind fun path ↦
      (norrosReittuStepPMF Λ K (path (Fin.last K))).map fun next ↦
        Fin.snoc path next

lemma norrosReittuPathPMF_zero (Λ : ℕ → ℝ) (init : NorrosReittuState) :
    norrosReittuPathPMF Λ init 0 = PMF.pure (fun _ ↦ init) := by
  simp [norrosReittuPathPMF]

lemma norrosReittuPathPMF_succ (Λ : ℕ → ℝ) (init : NorrosReittuState) (K : ℕ) :
    norrosReittuPathPMF Λ init (K + 1) =
      (norrosReittuPathPMF Λ init K).bind fun path ↦
        (norrosReittuStepPMF Λ K (path (Fin.last K))).map fun next ↦
          Fin.snoc path next := by
  simp [norrosReittuPathPMF]

/-- Marginal law of the infected-node count $\#S_{K^*}$ under the full Norros–Reittu Markov
chain evaluated at a random Poisson step count $K^* \sim \mathrm{Poisson}(r)$. -/
def norrosReittuClockSpreadPMF (Λ : ℕ → ℝ) (init : NorrosReittuState) (r : ℝ≥0) : PMF ℕ :=
  (poissonPMF r).bind fun k ↦
    (norrosReittuPathPMF Λ init k).map fun path ↦ (path (Fin.last k)).infected.card

lemma norrosReittuClockSpreadPMF_def (Λ : ℕ → ℝ) (init : NorrosReittuState) (r : ℝ≥0) :
    norrosReittuClockSpreadPMF Λ init r =
      (poissonPMF r).bind fun k ↦
        (norrosReittuPathPMF Λ init k).map fun path ↦ (path (Fin.last k)).infected.card := by
  unfold norrosReittuClockSpreadPMF; rfl

/-- Joint law of $(\#S_{K^*}, N_{K^*}) = (\#S_{K^*}, K^* + 1)$ under the full Norros–Reittu
Markov chain evaluated at a random Poisson step count $K^* \sim \mathrm{Poisson}(r)$. -/
def norrosReittuClockJointPMF (Λ : ℕ → ℝ) (init : NorrosReittuState) (r : ℝ≥0) :
    PMF (ℕ × ℕ) :=
  (poissonPMF r).bind fun k ↦
    (norrosReittuPathPMF Λ init k).map fun path ↦ ((path (Fin.last k)).infected.card, k + 1)

lemma norrosReittuClockJointPMF_def (Λ : ℕ → ℝ) (init : NorrosReittuState) (r : ℝ≥0) :
    norrosReittuClockJointPMF Λ init r =
      (poissonPMF r).bind fun k ↦
        (norrosReittuPathPMF Λ init k).map fun path ↦
          ((path (Fin.last k)).infected.card, k + 1) := by
  unfold norrosReittuClockJointPMF; rfl

/-- Cumulative distribution function $\mathbb{P}(\#S_{K^*} / N_{K^*} \le x)$ of the infected
node fraction under the full Poisson-clock Norros–Reittu joint law
`norrosReittuClockJointPMF Λ init r`. -/
def norrosReittuRatioCDF (Λ : ℕ → ℝ) (init : NorrosReittuState) (r : ℝ≥0) (x : ℝ) : ℝ :=
  (norrosReittuClockJointPMF Λ init r).toMeasure.real
    { pair : ℕ × ℕ | (pair.1 : ℝ) / (pair.2 : ℝ) ≤ x }

lemma norrosReittuRatioCDF_def (Λ : ℕ → ℝ) (init : NorrosReittuState) (r : ℝ≥0) (x : ℝ) :
    norrosReittuRatioCDF Λ init r x =
      (norrosReittuClockJointPMF Λ init r).toMeasure.real
        { pair : ℕ × ℕ | (pair.1 : ℝ) / (pair.2 : ℝ) ≤ x } := by
  unfold norrosReittuRatioCDF; rfl

/-- Single-step Markov transition of the infected vertex set alone: at step $k + 1$, vertex
$k + 1$ is added to $S$ with probability $p_{k+1}(S, \Lambda)$. -/
def infectedSpreadStepPMF (Λ : ℕ → ℝ) (k : ℕ) (S : Finset ℕ) : PMF (Finset ℕ) :=
  (bernoulliBoolPMF (transmissionProb Λ S k)).map fun b ↦
    if b then insert (k + 1) S else S

lemma infectedSpreadStepPMF_def (Λ : ℕ → ℝ) (k : ℕ) (S : Finset ℕ) :
    infectedSpreadStepPMF Λ k S =
      (bernoulliBoolPMF (transmissionProb Λ S k)).map fun b ↦
        if b then insert (k + 1) S else S := by
  unfold infectedSpreadStepPMF; rfl

/-- Joint law of the $K$-step infected-set trajectory $S_0, S_1, \dots, S_K$ under the simplified
Bernoulli-step evolution without self-loops or old edges. -/
def infectedSpreadPathPMF (Λ : ℕ → ℝ) (S₀ : Finset ℕ) :
    (K : ℕ) → PMF (Fin (K + 1) → Finset ℕ)
  | 0 => PMF.pure (fun _ ↦ S₀)
  | K + 1 =>
    (infectedSpreadPathPMF Λ S₀ K).bind fun path ↦
      (infectedSpreadStepPMF Λ K (path (Fin.last K))).map fun next ↦
        Fin.snoc path next

lemma infectedSpreadPathPMF_zero (Λ : ℕ → ℝ) (S₀ : Finset ℕ) :
    infectedSpreadPathPMF Λ S₀ 0 = PMF.pure (fun _ ↦ S₀) := by
  simp [infectedSpreadPathPMF]

lemma infectedSpreadPathPMF_succ (Λ : ℕ → ℝ) (S₀ : Finset ℕ) (K : ℕ) :
    infectedSpreadPathPMF Λ S₀ (K + 1) =
      (infectedSpreadPathPMF Λ S₀ K).bind fun path ↦
        (infectedSpreadStepPMF Λ K (path (Fin.last K))).map fun next ↦
          Fin.snoc path next := by
  simp [infectedSpreadPathPMF]

/-! ### Poisson-binomial PMF for $\#S_k$ -/

/-- Probability mass function $\psi(i, p, k) = \mathbb{P}(\#S_k = i)$ for $k$ independent
Bernoulli steps with success probabilities $p_1, \dots, p_k$ starting from $\#S_0 = 1$: equals
the Poisson-binomial mass at $i - 1$ for $1 \le i \le k + 1$ and $0$ otherwise. -/
def poissonBinomialCountPMF (i : ℕ) (p : ℕ → unitInterval) (k : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ k + 1 then
    (TauCeti.Probability.poissonBinomialMeasure (fun j : Fin k ↦ p (j.1 + 1))).real {i - 1}
  else
    0

lemma poissonBinomialCountPMF_of_mem {i k : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1)
    (p : ℕ → unitInterval) :
    poissonBinomialCountPMF i p k =
      (TauCeti.Probability.poissonBinomialMeasure
        (fun j : Fin k ↦ p (j.1 + 1))).real {i - 1} := by
  simp [poissonBinomialCountPMF, hi1, hik]

lemma poissonBinomialCountPMF_of_not_mem {i k : ℕ} (h : ¬ (1 ≤ i ∧ i ≤ k + 1))
    (p : ℕ → unitInterval) :
    poissonBinomialCountPMF i p k = 0 := by
  simp [poissonBinomialCountPMF, h]

@[simp]
lemma poissonBinomialCountPMF_zero_left (p : ℕ → unitInterval) (k : ℕ) :
    poissonBinomialCountPMF 0 p k = 0 := by
  simp [poissonBinomialCountPMF]

lemma poissonBinomialCountPMF_of_gt {i k : ℕ} (h : k + 1 < i) (p : ℕ → unitInterval) :
    poissonBinomialCountPMF i p k = 0 := by
  simp [poissonBinomialCountPMF, not_le.mpr h]

lemma poissonBinomialCountPMF_nonneg (i : ℕ) (p : ℕ → unitInterval) (k : ℕ) :
    0 ≤ poissonBinomialCountPMF i p k := by
  unfold poissonBinomialCountPMF
  split_ifs
  · exact MeasureTheory.measureReal_nonneg
  · exact le_rfl

end

end Papers.arxiv_2505_09713
