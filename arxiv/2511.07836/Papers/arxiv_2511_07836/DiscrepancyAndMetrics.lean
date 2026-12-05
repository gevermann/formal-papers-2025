module

/-
Source paper attribution (adapted work):
  Author: Julian G. Soltes.
  Title: "Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate
    High-Dimensional Numerical Optimization", arXiv:2511.07836 (2026-08-11 revision),
    https://arxiv.org/abs/2511.07836.
  Copyright (c) 2026 Julian G. Soltes, retained under Creative Commons Attribution 4.0
    International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
    https://creativecommons.org/licenses/by/4.0/legalcode (including the Section 5
    disclaimer of warranties).
  Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
  No endorsement by the original author is implied.
-/

public import PaperLib.NumberTheory.Discrepancy.Centered
public import Papers.arxiv_2511_07836.HyperellipsoidSampling
public import Papers.arxiv_2511_07836.SpaceAndQMC

import Mathlib.Analysis.MeanInequalities

/-!
# Differential Evolution Operators, Geometric Mean Metrics, and the HDS Discrepancy Dichotomy

This module formalizes under standard Lean axioms the Differential Evolution (`DE/best/1/bin`)
baseline operators, geometric mean fitness-error comparison metrics, normalized $L_2$-star versus
centered-$L_2$ discrepancy dichotomy, and an end-to-end $100$-dimensional intended-domain witness
from Julian G. Soltes, *Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate
High-Dimensional Numerical Optimization* (`arXiv:2511.07836`, 2026-08-11 revision, Sections 2.1.1,
2.1.2, 3.1, and 3.3, Tables 1 and 4).

## Main declarations

- **Differential Evolution (`DE/best/1/bin`) (`section DifferentialEvolution`)**:
  - `Papers.arxiv_2511_07836.deFuncEvals`,
    `Papers.arxiv_2511_07836.deFuncEvals_sixtyFour_hundred`,
    `Papers.arxiv_2511_07836.deFuncEvals_thousand_hundred`: evaluation budget
    $F_{\mathrm{eval}} = N \cdot n_{\mathrm{iter}}$ and benchmark evaluations $6400$ and $100000$.
  - `Papers.arxiv_2511_07836.deBest1Donor`, `Papers.arxiv_2511_07836.deBinomialCrossover`,
    `Papers.arxiv_2511_07836.deBest1BinTrial`,
    `Papers.arxiv_2511_07836.deBinomialCrossover_jRand`,
    `Papers.arxiv_2511_07836.deBinomialCrossover_ne_target_of_ne_at_jRand`,
    `Papers.arxiv_2511_07836.deBinomialCrossover_mem_searchBox`: `DE/best/1` mutation donor,
    binomial crossover with mandatory donor coordinate `jRand`, composite `DE/best/1/bin` trial
    generator, trial diversity, and search-box preservation.
  - `Papers.arxiv_2511_07836.deGreedySelect`, `Papers.arxiv_2511_07836.deGreedyGeneration`,
    `Papers.arxiv_2511_07836.deGreedyRun`, `Papers.arxiv_2511_07836.bestPopFitness`,
    `Papers.arxiv_2511_07836.bestPopFitness_deGreedyGeneration_le`,
    `Papers.arxiv_2511_07836.antitone_bestPopFitness_deGreedyRun`,
    `Papers.arxiv_2511_07836.antitone_bestPopFitness_deBest1BinRun`: greedy elitist selection and
    anytime best-fitness monotonicity across arbitrary and `DE/best/1/bin` multi-generation runs.
- **Geometric mean error and improvement factor (`section GeometricMeanMetrics`)**:
  - `Papers.arxiv_2511_07836.geomMean`, `Papers.arxiv_2511_07836.improvementFactor`: geometric
    mean fitness error and relative improvement factor $R_{\mathrm{err}}$.
  - `Papers.arxiv_2511_07836.geomMean_pos`, `Papers.arxiv_2511_07836.geomMean_const`,
    `Papers.arxiv_2511_07836.geomMean_eq_exp_mean_log`, `Papers.arxiv_2511_07836.geomMean_div`,
    `Papers.arxiv_2511_07836.improvementFactor_eq_div_geomMean`,
    `Papers.arxiv_2511_07836.improvementFactor_swap`,
    `Papers.arxiv_2511_07836.one_lt_improvementFactor_iff`,
    `Papers.arxiv_2511_07836.one_lt_improvementFactor_of_forall_lt`,
    `Papers.arxiv_2511_07836.improvementFactor_mul_left`,
    `Papers.arxiv_2511_07836.geomMean_improvementFactor`,
    `Papers.arxiv_2511_07836.geomMean_le_arithMean`: log-mean identity, ratio homomorphism,
    reciprocal symmetry, strict pointwise dominance, per-task scale invariance, multi-dimension
    aggregation, and the AM–GM inequality.
- **Normalized $L_2$-star vs centered-$L_2$ dichotomy (`section DiscrepancyDichotomy`)**:
  - `Papers.arxiv_2511_07836.normL2StarDiscrepancySq`,
    `Papers.arxiv_2511_07836.normL2CenteredDiscrepancySq`, `Papers.arxiv_2511_07836.centerConfig`:
    $N^{-2}$-normalized squared $L_2$-star and Hickernell centered $L_2$ discrepancies and the
    unit-cube center configuration.
  - `Papers.arxiv_2511_07836.normL2StarDiscrepancySq_const_half`,
    `Papers.arxiv_2511_07836.normL2CenteredDiscrepancySq_const_half`,
    `Papers.arxiv_2511_07836.integral_normL2StarDiscrepancySq_uniformCube`,
    `Papers.arxiv_2511_07836.integral_normL2CenteredDiscrepancySq_uniformCube`: exact closed-form
    evaluations at $(1/2, \dots, 1/2)$ and exact expectations under the i.i.d. uniform cube law.
  - `Papers.arxiv_2511_07836.integral_normL2StarDiscrepancySq_lt_const_half`,
    `Papers.arxiv_2511_07836.integral_normL2StarDiscrepancySq_eq_const_half_one_two`,
    `Papers.arxiv_2511_07836.d100_table4_discrepancy_dichotomy`,
    `Papers.arxiv_2511_07836.d100_table4_benchmark_sample_sizes`,
    `Papers.arxiv_2511_07836.ofLp_mem_interiorSubcube_of_mem_ball_eucCenter`,
    `Papers.arxiv_2511_07836.exists_hyperellipsoid_radius_d100_dichotomy`: proof that in high
    dimension ($d = 100$, $2 \le N \le 1000$, covering Table 4's $N \in \{10, 100, 500, 1000\}$),
    interior hyperellipsoid concentration inside `interiorSubcube` simultaneously elevates
    normalized $L_2$-star discrepancy above and depresses normalized centered-$L_2$ discrepancy
    below i.i.d. uniform sampling (with sharpness of $d \ge 2$ at $d = 1, N = 2$).
- **Intended-domain $100\mathrm{D}$ witness (`section IntendedDomainWitness`)**:
  - `Papers.arxiv_2511_07836.eucCenter`,
    `Papers.arxiv_2511_07836.hds_d100_intended_domain_witness`: concrete anisotropic
    $D = 100, N = 1000$ HDS hyperellipsoid witness jointly verifying QMC/DE budgets, positive
    $\chi^2_{0.9999, 100}$ radial scaling, conditional-volume probability law, bijective CEC2017
    denormalization onto $[-100, 100]^{100}$, zero unit-cube rejections, and the strict
    $L_2$-star vs centered-$L_2$ discrepancy dichotomy.

## Source correspondence

References to `HDS.tex` (`arXiv:2511.07836`, 2026-08-11 revision):
- Section 2.1.1 (ll. 56–64): `deFuncEvals`, `deFuncEvals_sixtyFour_hundred`,
  `deFuncEvals_thousand_hundred`, `deBest1Donor`, `deBinomialCrossover`, `deBest1BinTrial`,
  `deBinomialCrossover_jRand`, `deBinomialCrossover_ne_target_of_ne_at_jRand`,
  `deBinomialCrossover_mem_searchBox`, `deGreedySelect`, `deGreedyGeneration`, `deGreedyRun`,
  `bestPopFitness`, `bestPopFitness_deGreedyGeneration_le`,
  `antitone_bestPopFitness_deGreedyRun`, `antitone_bestPopFitness_deBest1BinRun`.
- Sections 2.1.2 and 3.1, Table 1 (`\label{tab:optimization_results}`, ll. 65–69, 193–222):
  `geomMean`, `improvementFactor`, `geomMean_eq_exp_mean_log`, `geomMean_div`,
  `improvementFactor_eq_div_geomMean`, `improvementFactor_swap`,
  `one_lt_improvementFactor_iff`, `one_lt_improvementFactor_of_forall_lt`,
  `improvementFactor_mul_left`, `geomMean_improvementFactor`, `geomMean_le_arithMean`.
- Sections 2.1.2 and 3.3, Table 4 (`\label{tab:discrepancies}`, ll. 70, 277–300):
  `normL2StarDiscrepancySq`, `normL2CenteredDiscrepancySq`, `centerConfig`,
  `normL2StarDiscrepancySq_const_half`, `normL2CenteredDiscrepancySq_const_half`,
  `integral_normL2StarDiscrepancySq_uniformCube`,
  `integral_normL2CenteredDiscrepancySq_uniformCube`,
  `integral_normL2StarDiscrepancySq_lt_const_half`,
  `integral_normL2StarDiscrepancySq_eq_const_half_one_two`,
  `d100_table4_discrepancy_dichotomy`, `d100_table4_benchmark_sample_sizes`,
  `ofLp_mem_interiorSubcube_of_mem_ball_eucCenter`,
  `exists_hyperellipsoid_radius_d100_dichotomy`, `hds_d100_intended_domain_witness`.

-/

@[expose] public section

open MeasureTheory NumberTheory.Discrepancy ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2511_07836

/-! ### 1. Differential Evolution (`DE/best/1/bin`) Operators and Elitist Monotonicity -/

section DifferentialEvolution

/-- Total number of objective function evaluations `N * nIter` in a Differential Evolution trial
with population size `N` and `nIter` evolutionary iterations. -/
def deFuncEvals (N nIter : ℕ) : ℕ := N * nIter
lemma deFuncEvals_def (N nIter : ℕ) : deFuncEvals N nIter = N * nIter := rfl

/-- Benchmark evaluation budget `64 * 100 = 6400` for `N = 64` and `100` DE iterations. -/
@[simp] theorem deFuncEvals_sixtyFour_hundred : deFuncEvals 64 100 = 6400 := rfl
/-- Benchmark evaluation budget `1000 * 100 = 100000` for `N = 1000` and `100` DE iterations. -/
@[simp] theorem deFuncEvals_thousand_hundred : deFuncEvals 1000 100 = 100000 := rfl

/-- Mutant donor vector `v = xBest + F • (xR1 - xR2)` of the `DE/best/1` mutation strategy in
`ℝ^D`, formed from the best individual `xBest`, random individuals `xR1`, `xR2`, and differential
weight `F`. -/
def deBest1Donor {D : ℕ} (xBest xR1 xR2 : Fin D → ℝ) (F : ℝ) : Fin D → ℝ :=
  xBest + F • (xR1 - xR2)
lemma deBest1Donor_def {D : ℕ} (xBest xR1 xR2 : Fin D → ℝ) (F : ℝ) :
    deBest1Donor xBest xR1 xR2 F = xBest + F • (xR1 - xR2) := rfl
@[simp, grind =]
theorem deBest1Donor_apply {D : ℕ} (xBest xR1 xR2 : Fin D → ℝ) (F : ℝ) (j : Fin D) :
    deBest1Donor xBest xR1 xR2 F j = xBest j + F * (xR1 j - xR2 j) := rfl

/-- Binomial (`bin`) crossover operator forming a candidate trial vector in `ℝ^D` from `target`
and mutant `donor` using coordinatewise Bernoulli mask `mask` and mandatory donor index `jRand`. -/
def deBinomialCrossover {D : ℕ} (target donor : Fin D → ℝ) (mask : Fin D → Bool)
    (jRand : Fin D) : Fin D → ℝ :=
  fun j ↦ if j = jRand ∨ mask j then donor j else target j
lemma deBinomialCrossover_def {D : ℕ} (target donor : Fin D → ℝ) (mask : Fin D → Bool)
    (jRand : Fin D) :
    deBinomialCrossover target donor mask jRand =
      fun j ↦ if j = jRand ∨ mask j then donor j else target j := rfl
@[simp, grind =]
theorem deBinomialCrossover_apply {D : ℕ} (target donor : Fin D → ℝ) (mask : Fin D → Bool)
    (jRand j : Fin D) :
    deBinomialCrossover target donor mask jRand j =
      if j = jRand ∨ mask j then donor j else target j := rfl

/-- At the mandatory index `jRand`, binomial crossover always selects the donor coordinate
`donor jRand` regardless of `mask`. -/
theorem deBinomialCrossover_jRand {D : ℕ} (target donor : Fin D → ℝ) (mask : Fin D → Bool)
    (jRand : Fin D) :
    deBinomialCrossover target donor mask jRand jRand = donor jRand := by
  simp only [deBinomialCrossover_apply, true_or, ↓reduceIte]

/-- Whenever `donor jRand ≠ target jRand`, mandatory-index crossover produces a trial vector
strictly distinct from `target` even if every `mask` bit is `false`. -/
theorem deBinomialCrossover_ne_target_of_ne_at_jRand {D : ℕ} {target donor : Fin D → ℝ}
    (mask : Fin D → Bool) {jRand : Fin D} (hne : donor jRand ≠ target jRand) :
    deBinomialCrossover target donor mask jRand ≠ target := by
  intro heq
  have hj := congr_fun heq jRand
  rw [deBinomialCrossover_jRand] at hj
  exact hne hj

/-- Binomial crossover preserves membership in any rectangular parameter `searchBox bMin bMax`. -/
theorem deBinomialCrossover_mem_searchBox {D : ℕ} {bMin bMax target donor : Fin D → ℝ}
    (htarget : target ∈ searchBox bMin bMax) (hdonor : donor ∈ searchBox bMin bMax)
    (mask : Fin D → Bool) (jRand : Fin D) :
    deBinomialCrossover target donor mask jRand ∈ searchBox bMin bMax := by
  rw [mem_searchBox] at htarget hdonor ⊢
  intro j
  rw [deBinomialCrossover_apply]
  split_ifs
  · exact hdonor j
  · exact htarget j

/-- Greedy elitist selection between a parent `target` and candidate `trial` when minimizing an
objective `f : α → ℝ` (`trial` replaces `target` whenever `f trial ≤ f target`). -/
noncomputable def deGreedySelect {α : Type*} (f : α → ℝ) (target trial : α) : α :=
  if f trial ≤ f target then trial else target

lemma deGreedySelect_def {α : Type*} (f : α → ℝ) (target trial : α) :
    deGreedySelect f target trial = if f trial ≤ f target then trial else target := rfl

/-- Evaluating `f` at `deGreedySelect f target trial` yields `min (f target) (f trial)`. -/
theorem f_deGreedySelect_eq_min {α : Type*} (f : α → ℝ) (target trial : α) :
    f (deGreedySelect f target trial) = min (f target) (f trial) := by
  rw [deGreedySelect_def]
  split_ifs with h
  · exact (min_eq_right h).symm
  · exact (min_eq_left (le_of_not_ge h)).symm

/-- Greedy selection never worsens the objective relative to `target`. -/
theorem f_deGreedySelect_le_target {α : Type*} (f : α → ℝ) (target trial : α) :
    f (deGreedySelect f target trial) ≤ f target := by
  rw [f_deGreedySelect_eq_min f target trial]; exact min_le_left _ _

/-- Greedy selection achieves objective at most `f trial`. -/
theorem f_deGreedySelect_le_trial {α : Type*} (f : α → ℝ) (target trial : α) :
    f (deGreedySelect f target trial) ≤ f trial := by
  rw [f_deGreedySelect_eq_min f target trial]; exact min_le_right _ _

/-- Synchronous greedy elitist Differential Evolution generation update across an `N`-member
population `pop` and candidate trial batch `trials`. -/
noncomputable def deGreedyGeneration {N : ℕ} {α : Type*} (f : α → ℝ)
    (pop trials : Fin N → α) : Fin N → α :=
  fun i ↦ deGreedySelect f (pop i) (trials i)
lemma deGreedyGeneration_def {N : ℕ} {α : Type*} (f : α → ℝ) (pop trials : Fin N → α) :
    deGreedyGeneration f pop trials = fun i ↦ deGreedySelect f (pop i) (trials i) := rfl
@[simp, grind =]
theorem deGreedyGeneration_apply {N : ℕ} {α : Type*} (f : α → ℝ) (pop trials : Fin N → α)
    (i : Fin N) :
    deGreedyGeneration f pop trials i = deGreedySelect f (pop i) (trials i) := rfl

/-- Multi-generation elitist Differential Evolution trajectory starting from `initPop` and driven
by per-generation trial batches `trialsSeq : ℕ → Fin N → α`. -/
noncomputable def deGreedyRun {N : ℕ} {α : Type*} (f : α → ℝ) (initPop : Fin N → α)
    (trialsSeq : ℕ → Fin N → α) : ℕ → Fin N → α
  | 0 => initPop
  | t + 1 => deGreedyGeneration f (deGreedyRun f initPop trialsSeq t) (trialsSeq t)

@[simp, grind =]
theorem deGreedyRun_zero {N : ℕ} {α : Type*} (f : α → ℝ) (initPop : Fin N → α)
    (trialsSeq : ℕ → Fin N → α) :
    deGreedyRun f initPop trialsSeq 0 = initPop := rfl

@[simp, grind =]
theorem deGreedyRun_succ {N : ℕ} {α : Type*} (f : α → ℝ) (initPop : Fin N → α)
    (trialsSeq : ℕ → Fin N → α) (t : ℕ) :
    deGreedyRun f initPop trialsSeq (t + 1) =
      deGreedyGeneration f (deGreedyRun f initPop trialsSeq t) (trialsSeq t) := rfl

/-- Minimum objective value `min_{i ∈ Fin N} f (pop i)` attained by a nonempty population
`pop : Fin N → α`. -/
def bestPopFitness {N : ℕ} [NeZero N] {α : Type*} (f : α → ℝ) (pop : Fin N → α) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f (pop i))
lemma bestPopFitness_def {N : ℕ} [NeZero N] {α : Type*} (f : α → ℝ) (pop : Fin N → α) :
    bestPopFitness f pop = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f (pop i)) := rfl

/-- Every population member's objective bounds `bestPopFitness f pop` from above. -/
theorem bestPopFitness_le {N : ℕ} [NeZero N] {α : Type*} (f : α → ℝ) (pop : Fin N → α)
    (i : Fin N) :
    bestPopFitness f pop ≤ f (pop i) := by
  rw [bestPopFitness_def]; exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Some member of a nonempty population attains `bestPopFitness f pop`. -/
theorem exists_mem_eq_bestPopFitness {N : ℕ} [NeZero N] {α : Type*} (f : α → ℝ)
    (pop : Fin N → α) :
    ∃ i : Fin N, f (pop i) = bestPopFitness f pop := by
  rw [bestPopFitness_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin N ↦ f (pop i))
  exact ⟨i, hi.symm⟩

/-- **Single-generation elitist monotonicity.** A greedy Differential Evolution generation step
never increases `bestPopFitness`. -/
theorem bestPopFitness_deGreedyGeneration_le {N : ℕ} [NeZero N] {α : Type*} (f : α → ℝ)
    (pop trials : Fin N → α) :
    bestPopFitness f (deGreedyGeneration f pop trials) ≤ bestPopFitness f pop := by
  rw [bestPopFitness_def, bestPopFitness_def]
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (f_deGreedySelect_le_target f (pop i) _)

/-- After one greedy generation step, `bestPopFitness` is also bounded above by the best trial
objective in `trials`. -/
theorem bestPopFitness_deGreedyGeneration_le_trials {N : ℕ} [NeZero N] {α : Type*} (f : α → ℝ)
    (pop trials : Fin N → α) :
    bestPopFitness f (deGreedyGeneration f pop trials) ≤ bestPopFitness f trials := by
  rw [bestPopFitness_def, bestPopFitness_def]
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (f_deGreedySelect_le_trial f (pop i) _)

/-- **Multi-generation anytime elitist monotonicity.** Across any sequence of trial batches
`trialsSeq : ℕ → Fin N → α`, `bestPopFitness` along `deGreedyRun f initPop trialsSeq` is
monotonically non-increasing (`Antitone`). -/
theorem antitone_bestPopFitness_deGreedyRun {N : ℕ} [NeZero N] {α : Type*} (f : α → ℝ)
    (initPop : Fin N → α) (trialsSeq : ℕ → Fin N → α) :
    Antitone fun t ↦ bestPopFitness f (deGreedyRun f initPop trialsSeq t) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [deGreedyRun_succ]
    exact bestPopFitness_deGreedyGeneration_le f _ _

/-- At every generation `t`, the best population fitness is at most the best fitness of the initial
sample sequence `initPop`. -/
theorem bestPopFitness_deGreedyRun_le_init {N : ℕ} [NeZero N] {α : Type*} (f : α → ℝ)
    (initPop : Fin N → α) (trialsSeq : ℕ → Fin N → α) (t : ℕ) :
    bestPopFitness f (deGreedyRun f initPop trialsSeq t) ≤ bestPopFitness f initPop := by
  simpa using antitone_bestPopFitness_deGreedyRun f initPop trialsSeq (Nat.zero_le t)

/-- Composite `DE/best/1/bin` candidate trial vector in `ℝ^D` formed by `deBest1Donor` and
`deBinomialCrossover`. -/
def deBest1BinTrial {D : ℕ} (target xBest xR1 xR2 : Fin D → ℝ) (F : ℝ) (mask : Fin D → Bool)
    (jRand : Fin D) : Fin D → ℝ :=
  deBinomialCrossover target (deBest1Donor xBest xR1 xR2 F) mask jRand

lemma deBest1BinTrial_def {D : ℕ} (target xBest xR1 xR2 : Fin D → ℝ) (F : ℝ)
    (mask : Fin D → Bool) (jRand : Fin D) :
    deBest1BinTrial target xBest xR1 xR2 F mask jRand =
      deBinomialCrossover target (deBest1Donor xBest xR1 xR2 F) mask jRand := rfl
@[simp, grind =]
lemma deBest1BinTrial_apply {D : ℕ} (target xBest xR1 xR2 : Fin D → ℝ) (F : ℝ)
    (mask : Fin D → Bool) (jRand j : Fin D) :
    deBest1BinTrial target xBest xR1 xR2 F mask jRand j =
      if j = jRand ∨ mask j then xBest j + F * (xR1 j - xR2 j) else target j := rfl

/-- Multi-generation `DE/best/1/bin` trajectory on `ℝ^D`. -/
noncomputable def deBest1BinRun {N D : ℕ} (f : (Fin D → ℝ) → ℝ) (initPop : Fin N → Fin D → ℝ)
    (bestIdx : ℕ → Fin N) (r1 r2 : ℕ → Fin N → Fin N) (F : ℕ → Fin N → ℝ)
    (mask : ℕ → Fin N → Fin D → Bool) (jRand : ℕ → Fin N → Fin D) : ℕ → Fin N → Fin D → ℝ
  | 0 => initPop
  | t + 1 => deGreedyGeneration f (deBest1BinRun f initPop bestIdx r1 r2 F mask jRand t) fun i ↦
      deBest1BinTrial (deBest1BinRun f initPop bestIdx r1 r2 F mask jRand t i)
        (deBest1BinRun f initPop bestIdx r1 r2 F mask jRand t (bestIdx t))
        (deBest1BinRun f initPop bestIdx r1 r2 F mask jRand t (r1 t i))
        (deBest1BinRun f initPop bestIdx r1 r2 F mask jRand t (r2 t i))
        (F t i) (mask t i) (jRand t i)

@[simp, grind =]
lemma deBest1BinRun_zero {N D : ℕ} (f : (Fin D → ℝ) → ℝ) (initPop : Fin N → Fin D → ℝ)
    (bestIdx : ℕ → Fin N) (r1 r2 : ℕ → Fin N → Fin N) (F : ℕ → Fin N → ℝ)
    (mask : ℕ → Fin N → Fin D → Bool) (jRand : ℕ → Fin N → Fin D) :
    deBest1BinRun f initPop bestIdx r1 r2 F mask jRand 0 = initPop := rfl

/-- **Anytime monotonicity of `DE/best/1/bin` on `ℝ^D`.** -/
theorem antitone_bestPopFitness_deBest1BinRun {N D : ℕ} [NeZero N] (f : (Fin D → ℝ) → ℝ)
    (initPop : Fin N → Fin D → ℝ) (bestIdx : ℕ → Fin N) (r1 r2 : ℕ → Fin N → Fin N)
    (F : ℕ → Fin N → ℝ) (mask : ℕ → Fin N → Fin D → Bool) (jRand : ℕ → Fin N → Fin D) :
    Antitone fun t ↦ bestPopFitness f (deBest1BinRun f initPop bestIdx r1 r2 F mask jRand t) :=
  antitone_nat_of_succ_le fun _ ↦ bestPopFitness_deGreedyGeneration_le f _ _

end DifferentialEvolution

/-! ### 2. Geometric Mean Fitness Error and Improvement Ratio $R_{\mathrm{err}}$ -/

section GeometricMeanMetrics

/-- Unweighted geometric mean `(∏ m, v m) ^ (M : ℝ)⁻¹` across `M` benchmark tasks. -/
noncomputable def geomMean {M : ℕ} (v : Fin M → ℝ) : ℝ :=
  (∏ m : Fin M, v m) ^ (M : ℝ)⁻¹

/-- Definitional expansion of `geomMean`. -/
theorem geomMean_def {M : ℕ} (v : Fin M → ℝ) :
    geomMean v = (∏ m : Fin M, v m) ^ (M : ℝ)⁻¹ := rfl

/-- Geometric mean fitness-error improvement factor
`R_err = (∏ m, (sobolErr m / hdsErr m)) ^ (M : ℝ)⁻¹` of HDS relative to Sobol across `M`
minimization benchmark functions. -/
noncomputable def improvementFactor {M : ℕ} (sobolErr hdsErr : Fin M → ℝ) : ℝ :=
  geomMean fun m ↦ sobolErr m / hdsErr m

/-- Definitional expansion of `improvementFactor`. -/
theorem improvementFactor_def {M : ℕ} (sobolErr hdsErr : Fin M → ℝ) :
    improvementFactor sobolErr hdsErr = geomMean fun m ↦ sobolErr m / hdsErr m := rfl

/-- Nonnegativity of `geomMean` for nonnegative entries. -/
theorem geomMean_nonneg {M : ℕ} {v : Fin M → ℝ} (hv : ∀ m, 0 ≤ v m) :
    0 ≤ geomMean v := by
  rw [geomMean_def]
  exact Real.rpow_nonneg (Finset.prod_nonneg fun m _ ↦ hv m) _

/-- Strict positivity of `geomMean` for strictly positive entries. -/
theorem geomMean_pos {M : ℕ} {v : Fin M → ℝ} (hv : ∀ m, 0 < v m) :
    0 < geomMean v := by
  rw [geomMean_def]
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun m _ ↦ hv m) _

/-- Geometric mean of a positive constant vector `(c, ..., c)` equals `c`. -/
@[simp]
theorem geomMean_const {M : ℕ} [NeZero M] {c : ℝ} (hc : 0 < c) :
    geomMean (fun _ : Fin M ↦ c) = c := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [geomMean_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul hc.le, mul_inv_cancel₀ hM, Real.rpow_one]

/-- **Log-mean identity.** For strictly positive entries `v m > 0`, `geomMean v` equals the
exponential of the arithmetic mean of `Real.log (v m)`. -/
theorem geomMean_eq_exp_mean_log {M : ℕ} {v : Fin M → ℝ} (hv : ∀ m, 0 < v m) :
    geomMean v = Real.exp ((∑ m : Fin M, Real.log (v m)) / (M : ℝ)) := by
  have hprod : 0 < ∏ m : Fin M, v m := Finset.prod_pos fun m _ ↦ hv m
  rw [geomMean_def, Real.rpow_def_of_pos hprod, Real.log_prod fun m _ ↦ (hv m).ne',
    div_eq_mul_inv]

/-- Multiplicativity of `geomMean` on nonnegative vectors. -/
theorem geomMean_mul {M : ℕ} {u v : Fin M → ℝ} (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m) :
    geomMean (fun m ↦ u m * v m) = geomMean u * geomMean v := by
  rw [geomMean_def, geomMean_def, geomMean_def, Finset.prod_mul_distrib,
    Real.mul_rpow (Finset.prod_nonneg fun m _ ↦ hu m) (Finset.prod_nonneg fun m _ ↦ hv m)]

/-- Inversion homomorphism of `geomMean` on nonnegative vectors. -/
theorem geomMean_inv {M : ℕ} {v : Fin M → ℝ} (hv : ∀ m, 0 ≤ v m) :
    geomMean (fun m ↦ (v m)⁻¹) = (geomMean v)⁻¹ := by
  rw [geomMean_def, geomMean_def, Finset.prod_inv_distrib,
    Real.inv_rpow (Finset.prod_nonneg fun m _ ↦ hv m)]

/-- **Ratio homomorphism of `geomMean`.** For strictly positive vectors `u, v`, the geometric mean
of the pointwise ratios `u m / v m` equals `geomMean u / geomMean v`. -/
theorem geomMean_div {M : ℕ} {u v : Fin M → ℝ} (hu : ∀ m, 0 < u m) (hv : ∀ m, 0 < v m) :
    geomMean (fun m ↦ u m / v m) = geomMean u / geomMean v := by
  simp_rw [div_eq_mul_inv]
  rw [geomMean_mul (fun m ↦ (hu m).le) (fun m ↦ inv_nonneg.mpr (hv m).le),
    geomMean_inv (fun m ↦ (hv m).le)]

/-- **Aggregate error-ratio identity.** For strictly positive benchmark errors `sobolErr` and
`hdsErr`, the geometric mean improvement factor equals the ratio of geometric mean errors
`geomMean sobolErr / geomMean hdsErr`. -/
theorem improvementFactor_eq_div_geomMean {M : ℕ} {sobolErr hdsErr : Fin M → ℝ}
    (hSobol : ∀ m, 0 < sobolErr m) (hHds : ∀ m, 0 < hdsErr m) :
    improvementFactor sobolErr hdsErr = geomMean sobolErr / geomMean hdsErr := by
  rw [improvementFactor_def, geomMean_div hSobol hHds]

/-- Strict positivity of `improvementFactor` for strictly positive benchmark errors. -/
theorem improvementFactor_pos {M : ℕ} {sobolErr hdsErr : Fin M → ℝ}
    (hSobol : ∀ m, 0 < sobolErr m) (hHds : ∀ m, 0 < hdsErr m) :
    0 < improvementFactor sobolErr hdsErr :=
  geomMean_pos fun m ↦ div_pos (hSobol m) (hHds m)

/-- **Reciprocal symmetry.** Swapping `sobolErr` and `hdsErr` inverts `improvementFactor`. -/
theorem improvementFactor_swap {M : ℕ} {sobolErr hdsErr : Fin M → ℝ}
    (hSobol : ∀ m, 0 < sobolErr m) (hHds : ∀ m, 0 < hdsErr m) :
    improvementFactor hdsErr sobolErr = (improvementFactor sobolErr hdsErr)⁻¹ := by
  rw [improvementFactor_eq_div_geomMean hHds hSobol,
    improvementFactor_eq_div_geomMean hSobol hHds, inv_div]

/-- `1 < improvementFactor sobolErr hdsErr` holds if and only if HDS achieves strictly smaller
geometric mean error than Sobol. -/
theorem one_lt_improvementFactor_iff {M : ℕ} {sobolErr hdsErr : Fin M → ℝ}
    (hSobol : ∀ m, 0 < sobolErr m) (hHds : ∀ m, 0 < hdsErr m) :
    1 < improvementFactor sobolErr hdsErr ↔ geomMean hdsErr < geomMean sobolErr := by
  rw [improvementFactor_eq_div_geomMean hSobol hHds, one_lt_div (geomMean_pos hHds)]

/-- Whenever `M ≥ 1` and HDS achieves strictly smaller positive error than Sobol on every benchmark
task, `1 < improvementFactor sobolErr hdsErr`. -/
theorem one_lt_improvementFactor_of_forall_lt {M : ℕ} [NeZero M] {sobolErr hdsErr : Fin M → ℝ}
    (hHds : ∀ m, 0 < hdsErr m) (hlt : ∀ m, hdsErr m < sobolErr m) :
    1 < improvementFactor sobolErr hdsErr := by
  have hrat (m : Fin M) : 1 < sobolErr m / hdsErr m := (one_lt_div (hHds m)).mpr (hlt m)
  rw [improvementFactor_def, geomMean_eq_exp_mean_log fun m ↦ zero_lt_one.trans (hrat m),
    Real.one_lt_exp_iff]
  exact div_pos (Finset.sum_pos (fun m _ ↦ Real.log_pos (hrat m)) Finset.univ_nonempty)
    (Nat.cast_pos.mpr (NeZero.pos M))

/-- **Per-task scale invariance.** Rescaling each benchmark function `m` by any positive
unit-conversion factor `w m > 0` leaves `improvementFactor` unchanged. -/
theorem improvementFactor_mul_left {M : ℕ} {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (sobolErr hdsErr : Fin M → ℝ) :
    improvementFactor (fun m ↦ w m * sobolErr m) (fun m ↦ w m * hdsErr m) =
      improvementFactor sobolErr hdsErr := by
  rw [improvementFactor_def, improvementFactor_def]
  congr 1
  ext m
  exact mul_div_mul_left (sobolErr m) (hdsErr m) (hw m).ne'

/-- **Multi-dimension aggregation identity.** Aggregating per-dimension improvement factors across
`K` tested dimensions via `geomMean` equals the ratio of the two-stage geometric mean errors. -/
theorem geomMean_improvementFactor {K M : ℕ} {sobolErr hdsErr : Fin K → Fin M → ℝ}
    (hSobol : ∀ k m, 0 < sobolErr k m) (hHds : ∀ k m, 0 < hdsErr k m) :
    geomMean (fun k ↦ improvementFactor (sobolErr k) (hdsErr k)) =
      geomMean (fun k ↦ geomMean (sobolErr k)) / geomMean (fun k ↦ geomMean (hdsErr k)) := by
  simp_rw [improvementFactor_eq_div_geomMean (fun m ↦ hSobol _ m) (fun m ↦ hHds _ m)]
  exact geomMean_div (fun k ↦ geomMean_pos (hSobol k)) (fun k ↦ geomMean_pos (hHds k))

/-- **Arithmetic–Geometric Mean Inequality.** For `M ≥ 1` and nonnegative benchmark values
`v m ≥ 0`, the geometric mean never exceeds the arithmetic mean `(∑ m, v m) / M`. -/
theorem geomMean_le_arithMean {M : ℕ} [NeZero M] {v : Fin M → ℝ} (hv : ∀ m, 0 ≤ v m) :
    geomMean v ≤ (∑ m : Fin M, v m) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let w : Fin M → ℝ := fun _ ↦ (M : ℝ)⁻¹
  have hw : ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ w m :=
    fun _ _ ↦ inv_nonneg.mpr hM_pos.le
  have hw_sum : ∑ m ∈ (Finset.univ : Finset (Fin M)), w m = 1 := by
    simp [w, Finset.sum_const, mul_inv_cancel₀ hM_pos.ne']
  have hamgm :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ w v hw hw_sum fun m _ ↦ hv m
  have hprod : ∏ m : Fin M, v m ^ (M : ℝ)⁻¹ = geomMean v := by
    rw [geomMean_def, Real.finsetProd_rpow Finset.univ v (fun m _ ↦ hv m) (M : ℝ)⁻¹]
  have hsum : ∑ m : Fin M, w m * v m = (∑ m : Fin M, v m) / (M : ℝ) := by
    dsimp [w]
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rwa [hprod, hsum] at hamgm

end GeometricMeanMetrics

/-! ### 3. Normalized $L_2$-Star vs Centered-$L_2$ Discrepancy Dichotomy -/

section DiscrepancyDichotomy

/-- Normalized squared $L_2$-star discrepancy `(L_{2,N}(P))² / N²` matching the
`scipy.stats.qmc.discrepancy` (`method='L2-star'`) convention. -/
noncomputable def normL2StarDiscrepancySq {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  l2StarDiscrepancySq P / (N : ℝ) ^ 2

/-- Definitional expansion of `normL2StarDiscrepancySq`. -/
theorem normL2StarDiscrepancySq_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2StarDiscrepancySq P = l2StarDiscrepancySq P / (N : ℝ) ^ 2 := rfl

/-- Normalized squared Hickernell centered $L_2$ discrepancy `(CD_{2,N}(P))² / N²` matching the
`scipy.stats.qmc.discrepancy` (`method='CD'`) convention. -/
noncomputable def normL2CenteredDiscrepancySq {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  l2CenteredDiscrepancySq P / (N : ℝ) ^ 2

/-- Definitional expansion of `normL2CenteredDiscrepancySq`. -/
theorem normL2CenteredDiscrepancySq_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2CenteredDiscrepancySq P = l2CenteredDiscrepancySq P / (N : ℝ) ^ 2 := rfl

/-- Nonnegativity of `normL2StarDiscrepancySq`. -/
theorem normL2StarDiscrepancySq_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ normL2StarDiscrepancySq P :=
  div_nonneg (l2StarDiscrepancySq_nonneg P) (sq_nonneg _)

/-- Nonnegativity of `normL2CenteredDiscrepancySq`. -/
theorem normL2CenteredDiscrepancySq_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ normL2CenteredDiscrepancySq P :=
  div_nonneg (l2CenteredDiscrepancySq_nonneg P) (sq_nonneg _)

/-- Degenerate `N`-point configuration placing every sample at the unit-cube center
`(1 / 2, ..., 1 / 2) ∈ [0, 1]^d`. -/
noncomputable def centerConfig (d N : ℕ) : Fin N → Fin d → ℝ :=
  fun _ _ ↦ (1 / 2 : ℝ)

/-- Definitional expansion of `centerConfig`. -/
theorem centerConfig_def (d N : ℕ) :
    centerConfig d N = fun _ _ ↦ (1 / 2 : ℝ) := rfl

@[simp, grind =]
theorem centerConfig_apply (d N : ℕ) (k : Fin N) (i : Fin d) :
    centerConfig d N k i = 1 / 2 := rfl

/-- Exact evaluation of `normL2StarDiscrepancySq` when all `N ≥ 1` points sit at
`(1 / 2, ..., 1 / 2)`. -/
theorem normL2StarDiscrepancySq_const_half (d N : ℕ) [NeZero N] :
    normL2StarDiscrepancySq (fun (_ : Fin N) (_ : Fin d) ↦ (1 / 2 : ℝ)) =
      (1 / 3 : ℝ) ^ d - 2 * (3 / 8 : ℝ) ^ d + (1 / 2 : ℝ) ^ d := by
  have hN : ((N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [normL2StarDiscrepancySq_def, l2StarDiscrepancySq_const_half, mul_div_cancel_left₀ _ hN]

/-- Exact evaluation of `normL2CenteredDiscrepancySq` when all `N ≥ 1` points sit at
`(1 / 2, ..., 1 / 2)`. -/
theorem normL2CenteredDiscrepancySq_const_half (d N : ℕ) [NeZero N] :
    normL2CenteredDiscrepancySq (fun (_ : Fin N) (_ : Fin d) ↦ (1 / 2 : ℝ)) =
      (13 / 12 : ℝ) ^ d - 1 := by
  have hN : ((N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [normL2CenteredDiscrepancySq_def, l2CenteredDiscrepancySq_const_half,
    mul_div_cancel_left₀ _ hN]

/-- Exact mean normalized squared $L_2$-star discrepancy under the `N`-fold i.i.d. uniform product
measure on `([0, 1]^d)^N` for `N ≥ 1`. -/
theorem integral_normL2StarDiscrepancySq_uniformCube (d N : ℕ) [NeZero N] :
    ∫ P, normL2StarDiscrepancySq P ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d) =
      ((1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d) / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [normL2StarDiscrepancySq_def]
  rw [integral_div, integral_l2StarDiscrepancySq_uniformCube, sq, mul_div_mul_left _ _ hN]

/-- Exact mean normalized squared centered $L_2$ discrepancy under the `N`-fold i.i.d. uniform
product measure on `([0, 1]^d)^N` for `N ≥ 1`. -/
theorem integral_normL2CenteredDiscrepancySq_uniformCube (d N : ℕ) [NeZero N] :
    ∫ P, normL2CenteredDiscrepancySq P ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d) =
      ((5 / 4 : ℝ) ^ d - (13 / 12 : ℝ) ^ d) / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [normL2CenteredDiscrepancySq_def]
  rw [integral_div, integral_l2CenteredDiscrepancySq_uniformCube, sq, mul_div_mul_left _ _ hN]

private lemma half_star_gap_pos {d : ℕ} (hd : 2 ≤ d) :
    ((1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d) / 2 <
      (1 / 3 : ℝ) ^ d - 2 * (3 / 8 : ℝ) ^ d + (1 / 2 : ℝ) ^ d := by
  rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d) with rfl | rfl | rfl | hd5
  · norm_num
  · norm_num
  · norm_num
  · have hpow43 : (4 : ℝ) < (4 / 3 : ℝ) ^ d := by
      calc
        (4 : ℝ) < (4 / 3 : ℝ) ^ 5 := by norm_num
        _ ≤ (4 / 3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd5
    have hsplit : (1 / 2 : ℝ) ^ d = (4 / 3 : ℝ) ^ d * (3 / 8 : ℝ) ^ d := by
      rw [← mul_pow]
      norm_num
    have h38_pos : (0 : ℝ) < (3 / 8 : ℝ) ^ d := by positivity
    have h13_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ d := by positivity
    have hdom : 2 * (3 / 8 : ℝ) ^ d < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d := by
      rw [hsplit]
      nlinarith
    linarith

/-- **Multidimensional $L_2$-star penalty of center concentration.** In every dimension `d ≥ 2` and
for every sample size `N ≥ 2`, concentrating all `N` samples at `(1 / 2, ..., 1 / 2)` yields
strictly larger normalized squared $L_2$-star discrepancy than the i.i.d. uniform expectation on
`([0, 1]^d)^N`. -/
theorem integral_normL2StarDiscrepancySq_lt_const_half {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) :
    ∫ Q, normL2StarDiscrepancySq Q ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d) <
      normL2StarDiscrepancySq (centerConfig d N) := by
  have _ : NeZero N := ⟨by omega⟩
  rw [integral_normL2StarDiscrepancySq_uniformCube, centerConfig_def,
    normL2StarDiscrepancySq_const_half]
  have hnum_pos : 0 < (1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d :=
    sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiv_le : ((1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d) / (N : ℝ) ≤
      ((1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d) / 2 :=
    div_le_div_of_nonneg_left hnum_pos.le (by norm_num) hN_cast
  exact hdiv_le.trans_lt (half_star_gap_pos hd)

/-- **Sharpness of `2 ≤ d` at `N = 2`.** In one dimension (`d = 1`) with `N = 2` points, the i.i.d.
uniform expectation of `normL2StarDiscrepancySq` equals `normL2StarDiscrepancySq (centerConfig 1 2)`
(both equal `1 / 12`), showing that `2 ≤ d` in `integral_normL2StarDiscrepancySq_lt_const_half`
cannot be relaxed to `1 ≤ d` for all `N ≥ 2`. -/
theorem integral_normL2StarDiscrepancySq_eq_const_half_one_two :
    ∫ Q, normL2StarDiscrepancySq Q ∂(Measure.pi fun _ : Fin 2 ↦ uniformCubeMeasure 1) =
      normL2StarDiscrepancySq (centerConfig 1 2) := by
  rw [integral_normL2StarDiscrepancySq_uniformCube, centerConfig_def,
    normL2StarDiscrepancySq_const_half]
  norm_num

private lemma d100_centered_const_lt_uniform {N : ℕ} (hN_pos : 1 ≤ N) (hN_le : N ≤ 1000) :
    (13 / 12 : ℝ) ^ 100 - 1 < ((5 / 4 : ℝ) ^ 100 - (13 / 12 : ℝ) ^ 100) / (N : ℝ) := by
  have hbase6 : (2 : ℝ) < (15 / 13 : ℝ) ^ 6 := by norm_num
  have hpow96 : (65536 : ℝ) < (15 / 13 : ℝ) ^ 96 := by
    calc
      (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
      _ < ((15 / 13 : ℝ) ^ 6) ^ 16 := pow_lt_pow_left₀ hbase6 (by norm_num) (by decide)
      _ = (15 / 13 : ℝ) ^ 96 := by rw [← pow_mul]
  have hpow100 : (65536 : ℝ) < (15 / 13 : ℝ) ^ 100 :=
    hpow96.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1312_pos : (0 : ℝ) < (13 / 12 : ℝ) ^ 100 := by positivity
  have h54_eq : (5 / 4 : ℝ) ^ 100 = (15 / 13 : ℝ) ^ 100 * (13 / 12 : ℝ) ^ 100 := by
    rw [← mul_pow]
    norm_num
  have h54_gt : 65536 * (13 / 12 : ℝ) ^ 100 < (5 / 4 : ℝ) ^ 100 := by
    rw [h54_eq]
    exact mul_lt_mul_of_pos_right hpow100 h1312_pos
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_real_le : (N : ℝ) ≤ 1000 := by exact_mod_cast hN_le
  have h1312_ge_one : (1 : ℝ) ≤ (13 / 12 : ℝ) ^ 100 := one_le_pow₀ (by norm_num)
  rw [lt_div_iff₀ hN_real_pos]
  nlinarith

/-- **100D Table 4 Discrepancy Dichotomy at the Cube Center.** In dimension `d = 100`, for every
sample size `2 ≤ N ≤ 1000`, `centerConfig 100 N` simultaneously has normalized squared $L_2$-star
discrepancy strictly above and normalized squared centered $L_2$ discrepancy strictly below the
i.i.d. uniform cube expectation. -/
theorem d100_table4_discrepancy_dichotomy {N : ℕ} (hN₂ : 2 ≤ N) (hN₁₀₀₀ : N ≤ 1000) :
    ∫ Q, normL2StarDiscrepancySq Q ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure 100) <
        normL2StarDiscrepancySq (centerConfig 100 N) ∧
      normL2CenteredDiscrepancySq (centerConfig 100 N) <
        ∫ Q, normL2CenteredDiscrepancySq Q
          ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure 100) := by
  have _ : NeZero N := ⟨by omega⟩
  refine ⟨integral_normL2StarDiscrepancySq_lt_const_half (by omega) hN₂, ?_⟩
  rw [centerConfig_def, normL2CenteredDiscrepancySq_const_half,
    integral_normL2CenteredDiscrepancySq_uniformCube]
  exact d100_centered_const_lt_uniform (by omega) hN₁₀₀₀

/-- Specialization of `d100_table4_discrepancy_dichotomy` to all four sample sizes
`N ∈ {10, 100, 500, 1000}` reported in Table 4 of Soltes (`arXiv:2511.07836`, 2026-08-11
revision, Section 3.3). -/
theorem d100_table4_benchmark_sample_sizes {N : ℕ}
    (hN : N ∈ ({10, 100, 500, 1000} : Set ℕ)) :
    ∫ Q, normL2StarDiscrepancySq Q ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure 100) <
        normL2StarDiscrepancySq (centerConfig 100 N) ∧
      normL2CenteredDiscrepancySq (centerConfig 100 N) <
        ∫ Q, normL2CenteredDiscrepancySq Q
          ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure 100) := by
  simp only [mem_insert_iff, mem_singleton_iff] at hN
  rcases hN with rfl | rfl | rfl | rfl <;>
    exact d100_table4_discrepancy_dichotomy (by omega) (by omega)

/-- Euclidean center vector `(1 / 2, ..., 1 / 2)` of the normalized unit hypercube in
`EuclideanSpace ℝ (Fin D)`. -/
noncomputable def eucCenter (D : ℕ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

/-- Definitional expansion of `eucCenter`. -/
theorem eucCenter_def (D : ℕ) :
    eucCenter D = WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) := rfl

@[simp, grind =]
theorem eucCenter_ofLp_apply (D : ℕ) (i : Fin D) :
    (eucCenter D).ofLp i = 1 / 2 := rfl

private noncomputable def warnockNormPoly (d N : ℕ) (Q : Fin N → Fin d → ℝ) : ℝ :=
  ((N : ℝ) ^ 2 / (3 : ℝ) ^ d -
    (2 * (N : ℝ) / (2 : ℝ) ^ d) * ∑ k : Fin N, ∏ i : Fin d, (1 - (Q k i) ^ 2) +
    ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, (1 - max (Q k i) (Q l i))) / (N : ℝ) ^ 2

private noncomputable def hickernellNormPoly (d N : ℕ) (Q : Fin N → Fin d → ℝ) : ℝ :=
  ((N : ℝ) ^ 2 * (13 / 12 : ℝ) ^ d -
    2 * (N : ℝ) * ∑ k : Fin N, ∏ i : Fin d,
      (1 + 1 / 2 * |Q k i - 1 / 2| - 1 / 2 * |Q k i - 1 / 2| ^ 2) +
    ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d,
      (1 + 1 / 2 * |Q k i - 1 / 2| + 1 / 2 * |Q l i - 1 / 2| - 1 / 2 * |Q k i - Q l i|)) /
    (N : ℝ) ^ 2

private lemma continuous_warnockNormPoly (d N : ℕ) : Continuous (warnockNormPoly d N) := by
  unfold warnockNormPoly
  fun_prop

private lemma continuous_hickernellNormPoly (d N : ℕ) : Continuous (hickernellNormPoly d N) := by
  unfold hickernellNormPoly
  fun_prop

private lemma warnockNormPoly_eq_of_mem_unitCube {d N : ℕ} {Q : Fin N → Fin d → ℝ}
    (hQ : ∀ k, Q k ∈ Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) :
    warnockNormPoly d N Q = normL2StarDiscrepancySq Q := by
  rw [normL2StarDiscrepancySq_def, l2StarDiscrepancySq_eq_warnock hQ, warnockNormPoly]

private lemma hickernellNormPoly_eq_of_mem_unitCube {d N : ℕ} {Q : Fin N → Fin d → ℝ}
    (hQ : ∀ k, Q k ∈ Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) :
    hickernellNormPoly d N Q = normL2CenteredDiscrepancySq Q := by
  rw [normL2CenteredDiscrepancySq_def, l2CenteredDiscrepancySq_eq_hickernell hQ,
    hickernellNormPoly]

/-- Every point in `Metric.ball (eucCenter D) r` maps into the concentric interior subcube
`interiorSubcube D (1 / 2 - r)` separated from every face of `[0, 1]^D` by margin `1 / 2 - r`. -/
theorem ofLp_mem_interiorSubcube_of_mem_ball_eucCenter {D : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ Metric.ball (eucCenter D) r) :
    x.ofLp ∈ interiorSubcube D (1 / 2 - r) := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [mem_interiorSubcube]
  intro i
  have hcoord : |x.ofLp i - 1 / 2| < r := by
    calc
      |x.ofLp i - 1 / 2| = ‖(x - eucCenter D).ofLp i‖ := by
        rw [PiLp.sub_apply, eucCenter_ofLp_apply, Real.norm_eq_abs]
      _ ≤ ‖x - eucCenter D‖ := PiLp.norm_apply_le (x - eucCenter D) i
      _ < r := hx
  rw [abs_lt] at hcoord
  exact ⟨by linarith, by linarith⟩

private lemma mem_Ioo_of_mem_ball_eucCenter {D : ℕ} {r : ℝ} (hr : r < 1 / 2)
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ Metric.ball (eucCenter D) r) (i : Fin D) :
    x.ofLp i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hcoord : |x.ofLp i - 1 / 2| < 1 / 2 := by
    calc
      |x.ofLp i - 1 / 2| = ‖(x - eucCenter D).ofLp i‖ := by
        rw [PiLp.sub_apply, eucCenter_ofLp_apply, Real.norm_eq_abs]
      _ ≤ ‖x - eucCenter D‖ := PiLp.norm_apply_le (x - eucCenter D) i
      _ < r := hx
      _ < 1 / 2 := hr
  rw [abs_lt] at hcoord
  exact ⟨by linarith, by linarith⟩

/-- **Non-Degenerate Hyperellipsoid Neighborhood Dichotomy (`D = 100`).** For every sample count
`2 ≤ N ≤ 1000`, there exists an interior Euclidean radius `r ∈ (0, 1 / 2)` around `eucCenter 100`
such that for *every* non-degenerate HDS hyperellipsoid `openHyperellipsoid σ R c lam`
(`R ∈ Matrix.orthogonalGroup (Fin 100) ℝ`, `∀ i, 0 < σ i`, `0 < lam`) contained in
`Metric.ball (eucCenter 100) r`, the hyperellipsoid has strictly positive `100D` Lebesgue volume
and *every* `N`-sample realization `P` drawn from `openHyperellipsoid σ R c lam` simultaneously
lies inside `unitClosedCube 100` (zero boundary rejections) while exhibiting normalized squared
$L_2$-star discrepancy strictly above and normalized squared centered $L_2$ discrepancy strictly
below the i.i.d. uniform cube expectation. -/
theorem exists_hyperellipsoid_radius_d100_dichotomy {N : ℕ} (hN₂ : 2 ≤ N) (hN₁₀₀₀ : N ≤ 1000) :
    ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ (σ : Fin 100 → ℝ) (R : Matrix (Fin 100) (Fin 100) ℝ)
        (c : EuclideanSpace ℝ (Fin 100)) (lam : ℝ),
        R ∈ Matrix.orthogonalGroup (Fin 100) ℝ → (∀ i, 0 < σ i) → 0 < lam →
        openHyperellipsoid σ R c lam ⊆ Metric.ball (eucCenter 100) r →
        0 < volume.real (openHyperellipsoid σ R c lam) ∧
          ∀ P : Fin N → EuclideanSpace ℝ (Fin 100),
            (∀ k, P k ∈ openHyperellipsoid σ R c lam) →
              (∀ k, (P k).ofLp ∈ unitClosedCube 100) ∧
                ∫ Q, normL2StarDiscrepancySq Q
                    ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure 100) <
                  normL2StarDiscrepancySq (fun k ↦ (P k).ofLp) ∧
                normL2CenteredDiscrepancySq (fun k ↦ (P k).ofLp) <
                  ∫ Q, normL2CenteredDiscrepancySq Q
                    ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure 100) := by
  let Φ : (Fin N → EuclideanSpace ℝ (Fin 100)) → (Fin N → Fin 100 → ℝ) :=
    fun P k ↦ (P k).ofLp
  have hΦ_cont : Continuous Φ := by
    dsimp [Φ]
    fun_prop
  let eStar : ℝ :=
    ∫ Q, normL2StarDiscrepancySq Q ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure 100)
  let eCent : ℝ :=
    ∫ Q, normL2CenteredDiscrepancySq Q ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure 100)
  let U : Set (Fin N → EuclideanSpace ℝ (Fin 100)) :=
    {P | eStar < warnockNormPoly 100 N (Φ P) ∧ hickernellNormPoly 100 N (Φ P) < eCent}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const ((continuous_warnockNormPoly 100 N).comp hΦ_cont)).inter
      (isOpen_lt ((continuous_hickernellNormPoly 100 N).comp hΦ_cont) continuous_const)
  let P₀ : Fin N → EuclideanSpace ℝ (Fin 100) := fun _ ↦ eucCenter 100
  have hΦP₀ : Φ P₀ = centerConfig 100 N := rfl
  have hcenter_uc :
      ∀ k, centerConfig 100 N k ∈ Set.univ.pi fun _ : Fin 100 ↦ Set.Ico (0 : ℝ) 1 := by
    intro _
    simp only [Set.mem_univ_pi]
    exact fun _ ↦ ⟨by norm_num, by norm_num⟩
  obtain ⟨hStar₀, hCent₀⟩ := d100_table4_discrepancy_dichotomy hN₂ hN₁₀₀₀
  have hP₀_mem : P₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · rwa [hΦP₀, warnockNormPoly_eq_of_mem_unitCube hcenter_uc]
    · rwa [hΦP₀, hickernellNormPoly_eq_of_mem_unitCube hcenter_uc]
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open P₀ hP₀_mem
  refine ⟨min (ε / 2) (1 / 4), ⟨lt_min (half_pos hε_pos) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro σ R c lam hR hσ hlam hsub
  have hvol_pos : 0 < volume.real (openHyperellipsoid σ R c lam) := by
    rw [volume_real_openHyperellipsoid hR hσ c hlam]
    have hball_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 100)) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
        measure_ball_lt_top.ne
    exact mul_pos (mul_pos (pow_pos hlam 100) (Finset.prod_pos fun i _ ↦ hσ i)) hball_pos
  refine ⟨hvol_pos, fun P hP ↦ ?_⟩
  set r := min (ε / 2) (1 / 4)
  have hr_lt_half : r < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have hP_ball (k : Fin N) : P k ∈ Metric.ball (eucCenter 100) r := hsub (hP k)
  have hP_Ioo (k : Fin N) (i : Fin 100) : (P k).ofLp i ∈ Set.Ioo (0 : ℝ) 1 :=
    mem_Ioo_of_mem_ball_eucCenter hr_lt_half (hP_ball k) i
  have hP_closed (k : Fin N) : (P k).ofLp ∈ unitClosedCube 100 :=
    mem_unitClosedCube.mpr fun i ↦ ⟨(hP_Ioo k i).1.le, (hP_Ioo k i).2.le⟩
  have hP_uc (k : Fin N) :
      (P k).ofLp ∈ Set.univ.pi fun _ : Fin 100 ↦ Set.Ico (0 : ℝ) 1 := by
    simp only [Set.mem_univ_pi]
    exact fun i ↦ ⟨(hP_Ioo k i).1.le, (hP_Ioo k i).2⟩
  have hP_in_U : P ∈ U := by
    apply hball_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    intro k
    exact (Metric.mem_ball.mp (hP_ball k)).trans hr_lt_ε
  refine ⟨hP_closed, ?_, ?_⟩
  · simpa only [Φ, warnockNormPoly_eq_of_mem_unitCube hP_uc] using hP_in_U.1
  · simpa only [Φ, hickernellNormPoly_eq_of_mem_unitCube hP_uc] using hP_in_U.2

end DiscrepancyDichotomy

/-! ### 4. Intended-Domain End-to-End 100D HDS Joint Non-Vacuity Witness -/

section IntendedDomainWitness

private lemma openHyperellipsoid_id_subset_ball {D : ℕ} {σ : Fin D → ℝ}
    (hσ_pos : ∀ i, 0 < σ i) {s r lam : ℝ} (hs_pos : 0 < s) (hσ_le : ∀ i, σ i ≤ s)
    (hlam : 0 < lam) (hlam_s : lam * s < r) (c : EuclideanSpace ℝ (Fin D)) :
    openHyperellipsoid σ (1 : Matrix (Fin D) (Fin D) ℝ) c lam ⊆ Metric.ball c r := by
  have h1_orth : (1 : Matrix (Fin D) (Fin D) ℝ) ∈ Matrix.orthogonalGroup (Fin D) ℝ :=
    one_mem (Matrix.orthogonalGroup (Fin D) ℝ)
  intro x hx
  rw [mem_openHyperellipsoid_iff h1_orth hσ_pos c hlam, Matrix.transpose_one,
    Matrix.one_mulVec] at hx
  have hterm_le (i : Fin D) : ((x - c).ofLp i / s) ^ 2 ≤ ((x - c).ofLp i / σ i) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (hσ_pos i) 2)
      (pow_le_pow_left₀ (hσ_pos i).le (hσ_le i) 2)
  have hsum_lt : ∑ i : Fin D, ((x - c).ofLp i / s) ^ 2 < lam ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_lt hx
  have hnorm_div : ‖x - c‖ ^ 2 / s ^ 2 = ∑ i : Fin D, ((x - c).ofLp i / s) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ (div_pow _ _ 2).symm
  rw [← hnorm_div, div_lt_iff₀ (pow_pos hs_pos 2), ← mul_pow] at hsum_lt
  have hnorm_lt : ‖x - c‖ < lam * s :=
    (sq_lt_sq₀ (norm_nonneg _) (mul_pos hlam hs_pos).le).mp hsum_lt
  rw [Metric.mem_ball, dist_eq_norm]
  exact hnorm_lt.trans hlam_s

/-- **End-to-End 100D Intended-Domain HDS Witness (`D = 100, N = 1000`).** Jointly certifies at the
flagship high-dimensional CEC2017 benchmark parameters `D = 100, N = 1000, nIter = 100`:
1. Exact QMC initialization size `initQmcCount 100 = 32768` and DE budget
   `deFuncEvals 1000 100 = 100000`;
2. Strict positivity of the default global radial scale
   `0 < hdsRadialScale 100 defaultConfidenceLevel`;
3. Existence of an explicit, genuinely anisotropic (`σ 0 ≠ σ 1`), positive-definite HDS
   hyperellipsoid centered at `eucCenter 100` with `1 ∈ Matrix.orthogonalGroup (Fin 100) ℝ` whose
   closure is an affine ellipsoid (`Convex.IsEllipsoid`), whose Gaussian-radial HDS sampling law
   equals the probability measure `volume[|openHyperellipsoid ...]`, which maps bijectively onto
   its image inside the CEC2017 search box `[-100, 100]^{100}` under
   `denormalizeSample (cec2017Min 100) (cec2017Max 100)`, and for which inhabited `1000`-sample
   realizations exist and *every* `1000`-sample realization satisfies zero unit-cube rejections and
   the strict $L_2$-star vs centered-$L_2$ discrepancy dichotomy. -/
theorem hds_d100_intended_domain_witness :
    let lam := hdsRadialScale 100 defaultConfidenceLevel
    initQmcCount 100 = 32768 ∧
      deFuncEvals 1000 100 = 100000 ∧
      0 < lam ∧
      Set.BijOn (denormalizeSample (cec2017Min 100) (cec2017Max 100))
        (unitClosedCube 100) (searchBox (cec2017Min 100) (cec2017Max 100)) ∧
      ∃ σ : Fin 100 → ℝ,
        (∀ i, 0 < σ i) ∧
        σ 0 ≠ σ 1 ∧
        Convex.IsEllipsoid
          (closedHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam) ∧
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
            (stdGaussian (EuclideanSpace ℝ (Fin 100)))).map
          (fun p ↦
            hdsGaussianSample σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam p.1 p.2) =
          volume[|openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam] ∧
        IsProbabilityMeasure
          (volume[|openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam]) ∧
        Set.BijOn (denormalizeSample (cec2017Min 100) (cec2017Max 100))
          (WithLp.ofLp ''
            openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam)
          (denormalizeSample (cec2017Min 100) (cec2017Max 100) ''
            (WithLp.ofLp ''
              openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam)) ∧
        denormalizeSample (cec2017Min 100) (cec2017Max 100) ''
            (WithLp.ofLp ''
              openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam) ⊆
          searchBox (cec2017Min 100) (cec2017Max 100) ∧
        (∃ P : Fin 1000 → EuclideanSpace ℝ (Fin 100),
          ∀ k, P k ∈
            openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam) ∧
        ∀ P : Fin 1000 → EuclideanSpace ℝ (Fin 100),
          (∀ k, P k ∈
            openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam) →
            (∀ k, (P k).ofLp ∈ unitClosedCube 100) ∧
              ∫ Q, normL2StarDiscrepancySq Q
                  ∂(Measure.pi fun _ : Fin 1000 ↦ uniformCubeMeasure 100) <
                normL2StarDiscrepancySq (fun k ↦ (P k).ofLp) ∧
              normL2CenteredDiscrepancySq (fun k ↦ (P k).ofLp) <
                ∫ Q, normL2CenteredDiscrepancySq Q
                  ∂(Measure.pi fun _ : Fin 1000 ↦ uniformCubeMeasure 100) := by
  intro lam
  have h100_lt : 100 < 2 ^ 55 :=
    lt_of_lt_of_le (by norm_num : 100 < 2 ^ 7)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hlam : 0 < lam := hdsRadialScale_defaultConfidenceLevel_pos h100_lt
  have hbij_cube := bijOn_denormalizeSample_unitClosedCube (cec2017Min_lt_cec2017Max 100)
  obtain ⟨r, ⟨hr_pos, hr_lt⟩, hdich⟩ :=
    exists_hyperellipsoid_radius_d100_dichotomy (N := 1000) (by omega) (by omega)
  let s : ℝ := r / (2 * lam)
  have hs_pos : 0 < s := div_pos hr_pos (mul_pos two_pos hlam)
  let σ : Fin 100 → ℝ := fun i ↦ s / ((i.1 : ℝ) + 1)
  have hσ_pos (i : Fin 100) : 0 < σ i := div_pos hs_pos (by positivity)
  have hσ_le (i : Fin 100) : σ i ≤ s :=
    div_le_self hs_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) i.1])
  have hσ_aniso : σ 0 ≠ σ 1 := by
    dsimp [σ]
    intro heq
    have h0 : s / ((0 : ℝ) + 1) = s := by ring
    have h1 : s / ((1 : ℝ) + 1) = s / 2 := by ring
    linarith
  have h1_orth : (1 : Matrix (Fin 100) (Fin 100) ℝ) ∈ Matrix.orthogonalGroup (Fin 100) ℝ :=
    one_mem (Matrix.orthogonalGroup (Fin 100) ℝ)
  have hlam_s : lam * s < r := by
    dsimp [s]
    have hEq : lam * (r / (2 * lam)) = r / 2 := by field_simp [hlam.ne']
    rw [hEq]
    exact half_lt_self hr_pos
  have hsub :
      openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam ⊆
        Metric.ball (eucCenter 100) r :=
    openHyperellipsoid_id_subset_ball hσ_pos hs_pos hσ_le hlam hlam_s (eucCenter 100)
  obtain ⟨_, hforallP⟩ := hdich σ 1 (eucCenter 100) lam h1_orth hσ_pos hlam hsub
  have hmap := map_hdsGaussianSample_eq_cond_volume h1_orth hσ_pos (eucCenter 100) hlam
  have _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hprob :
      IsProbabilityMeasure
        (volume[|openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam]) := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_hdsGaussianSample σ 1 (eucCenter 100) lam).aemeasurable).2 inferInstance
  have hc_mem :
      eucCenter 100 ∈
        openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam := by
    rw [mem_openHyperellipsoid_iff h1_orth hσ_pos (eucCenter 100) hlam]
    simp [pow_pos hlam 2]
  have hbij_ell :
      Set.BijOn (denormalizeSample (cec2017Min 100) (cec2017Max 100))
        (WithLp.ofLp ''
          openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam)
        (denormalizeSample (cec2017Min 100) (cec2017Max 100) ''
          (WithLp.ofLp ''
            openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam)) :=
    ((denormalizeHomeomorph (cec2017Min 100) (cec2017Max 100)
      (cec2017Min_lt_cec2017Max 100)).injective.injOn).bijOn_image
  have himg_sub :
      denormalizeSample (cec2017Min 100) (cec2017Max 100) ''
          (WithLp.ofLp ''
            openHyperellipsoid σ (1 : Matrix (Fin 100) (Fin 100) ℝ) (eucCenter 100) lam) ⊆
        searchBox (cec2017Min 100) (cec2017Max 100) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_Ioo := fun i ↦ mem_Ioo_of_mem_ball_eucCenter hr_lt (hsub hx) i
    have hx_cube : x.ofLp ∈ unitClosedCube 100 :=
      mem_unitClosedCube.mpr fun i ↦ ⟨(hx_Ioo i).1.le, (hx_Ioo i).2.le⟩
    exact hbij_cube.mapsTo hx_cube
  refine ⟨initQmcCount_hundred, deFuncEvals_thousand_hundred, hlam, hbij_cube, σ, hσ_pos,
    hσ_aniso, isEllipsoid_closedHyperellipsoid h1_orth hσ_pos (eucCenter 100) hlam, hmap, hprob,
    hbij_ell, himg_sub, ⟨fun _ ↦ eucCenter 100, fun _ ↦ hc_mem⟩, hforallP⟩

end IntendedDomainWitness

end Papers.arxiv_2511_07836
