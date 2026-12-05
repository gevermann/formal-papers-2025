module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-fan Wang, Yu Tu, Kai Zhang, Dai Zhou,
   Onur Bilgen, "An adaptive switch strategy for acquisition functions in Bayesian optimization
   of wind farm layout", arXiv:2502.10778 (v1), https://arxiv.org/abs/2502.10778v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2502_10778.AcquisitionMES
public import Papers.arxiv_2502_10778.KrigingSampling
public import Papers.arxiv_2502_10778.WakeAerodynamics

import Mathlib.Data.List.Sort

/-!
# Adaptive-Switch Bayesian Optimization Framework and Kriging-Coupled Convergence

This module formalizes under standard Lean axioms the adaptive-switch Bayesian optimization (BO)
loop, stopping criteria, Kriging-coupled discrete convergence theory, and layout-vector coordinate
bijection from Wang, Tu, Zhang, Zhou, and Bilgen, `arXiv:2502.10778v1`:

1. **Elite population diversity & best-value tracking (`topPopulationValues`, `topPopulationStdDev`,
   `bestObservedValue`, `bestObservedPair`)**: descending elite extraction, `sampleStdDev`
   diversity monitoring, constant-population vanishing characterization, Popoviciu's half-span upper
   bound $\sigma(Y_{\mathrm{pop}}) \le (b - a)/2$, pairwise separation lower bound
   `topPopulationStdDev_ge_of_two_mem`, and anytime best-value tracking.
2. **Adaptive-switch BO loop & Kriging-coupled convergence (`BOConfig`, `wfloCaseSettings`,
   `BOStatus`, `BOIterate`, `budgetExceeded`, `diversityConverged`, `mesConverged`,
   `initBOIterate`, `boFrameworkStep`, `boFrameworkRun`, `boActiveSteps`, `argmaxOnFinite`,
   `pickMSPKriging`, `evalMESKriging`, `pickMESKriging`, `krigingBOStep`, `krigingBORun`,
   `krigingBOActiveSteps`)**: budget, elite-diversity, and MES stopping criteria, $N \le N_{\max}$
   budget invariant, anytime optimality monotonicity, evaluation accounting, finite-domain discrete
   convergence of `krigingBORun` under $\epsilon = 0$ and $\epsilon_{\mathrm{MES}} > 0$
   independently of $N_{\max}$, and automatic `.stoppedMES` termination at $\sup_{x \in D} f(x)$
   upon domain exhaustion (`krigingBOStep_stoppedMES_of_exhausted`).
3. **Layout-vector coordinate equivalence & Kriging scale homogeneity (`vecToLayout`,
   `layoutToVec`, `layoutEquivVec`, `krigingPredStd_nonneg_scale`)**: canonical bijection
   $(\mathrm{Fin}\,(2N) \to \mathbb{R}) \simeq \mathrm{TurbineLayout}\,N$ and positive amplitude
   homogeneity of `krigingPredStd` (consumed by the end-to-end multi-step WFLO `krigingBORun`
   trajectory witness in `WindFarmCasesCFD`).

## Main declarations

* `topPopulationValues`, `topPopulationStdDev`, `topPopulationStdDev_nonneg`,
  `topPopulationStdDev_eq_zero_iff`, `topPopulationStdDev_le_half_span`,
  `topPopulationStdDev_ge_of_two_mem`, `bestObservedValue`, `bestObservedPair`.
* `BOConfig`, `wfloCaseSettings`, `BOStatus`, `BOIterate`, `budgetExceeded`, `diversityConverged`,
  `mesConverged`, `initBOIterate`, `boFrameworkStep`, `boFrameworkRun`, `boActiveSteps`,
  `boFrameworkRun_evals_le`, `bestObj_le_bestObj_boFrameworkRun`,
  `boFrameworkRun_evals_eq_add_activeSteps`, `bestObservedValue_eq_sSup_of_exhausted`.
* `argmaxOnFinite`, `pickMSPKriging`, `evalMESKriging`, `pickMESKriging`, `krigingBOStep`,
  `krigingBORun`, `krigingBOActiveSteps`, `pickMESKriging_mem_and_not_mem`,
  `nodup_and_feasible_krigingBOStep`, `krigingBOActiveSteps_le_card`,
  `krigingBOStep_stoppedMES_of_exhausted`.
* `vecToLayout`, `layoutToVec`, `layoutEquivVec`, `krigingPredStd_nonneg_scale`.

## Source correspondence

* `\label{sec:boframework}`, `\label{algo:bo}` (`main.tex` lines 339–394): elite diversity,
  stopping rules, `boFrameworkStep`, `boFrameworkRun`, `krigingBOStep`, `krigingBORun`, and
  finite-domain convergence.
* `\label{sec:settings}`, `\label{tab:settings}` (`main.tex` lines 562–640): `wfloCaseSettings`.

## Formalization Notes

None.
-/

@[expose] public section

open ProbabilityTheory Real Set

namespace Papers.arxiv_2502_10778

/-! ### Elite population selection, diversity standard deviation, and anytime best value -/

section PopulationDiversityAndBest

/-- Sort a list of real objective values in descending order via insertion sort. -/
noncomputable def sortDesc (ys : List ℝ) : List ℝ :=
  @List.insertionSort ℝ (fun a b ↦ b ≤ a) (fun _ _ ↦ Classical.propDecidable _) ys

private lemma length_sortDesc (ys : List ℝ) : (sortDesc ys).length = ys.length :=
  @List.length_insertionSort ℝ (fun a b ↦ b ≤ a) (fun _ _ ↦ Classical.propDecidable _) ys

private lemma mem_sortDesc {ys : List ℝ} {y : ℝ} : y ∈ sortDesc ys ↔ y ∈ ys :=
  @List.mem_insertionSort ℝ (fun a b ↦ b ≤ a) (fun _ _ ↦ Classical.propDecidable _) ys y

private lemma pairwise_sortDesc (ys : List ℝ) : List.Pairwise (fun a b ↦ b ≤ a) (sortDesc ys) := by
  let : DecidableRel (fun a b : ℝ ↦ b ≤ a) := fun _ _ ↦ Classical.propDecidable _
  have : Std.Total (fun a b : ℝ ↦ b ≤ a) := ⟨fun a b ↦ le_total b a⟩
  have : IsTrans ℝ (fun a b : ℝ ↦ b ≤ a) := ⟨fun _ _ _ hab hbc ↦ hbc.trans hab⟩
  exact List.pairwise_insertionSort (fun a b : ℝ ↦ b ≤ a) ys

/-- Extract the top `m` objective values from `ys` sorted in descending order. -/
noncomputable def topPopulationValues (m : ℕ) (ys : List ℝ) : List ℝ :=
  (sortDesc ys).take m

lemma topPopulationValues_def (m : ℕ) (ys : List ℝ) :
    topPopulationValues m ys = (sortDesc ys).take m := rfl

@[simp, grind =] theorem topPopulationValues_zero (ys : List ℝ) :
    topPopulationValues 0 ys = [] := by simp [topPopulationValues_def]

@[simp, grind =] theorem topPopulationValues_nil (m : ℕ) :
    topPopulationValues m [] = [] := by simp [topPopulationValues_def, sortDesc]

@[simp, grind =] theorem topPopulationValues_length (m : ℕ) (ys : List ℝ) :
    (topPopulationValues m ys).length = min m ys.length := by
  rw [topPopulationValues_def, List.length_take, length_sortDesc]

/-- Every value in `topPopulationValues m ys` belongs to `ys`. -/
theorem topPopulationValues_subset (m : ℕ) (ys : List ℝ) :
    topPopulationValues m ys ⊆ ys := fun _ hy ↦
  mem_sortDesc.mp (List.mem_of_mem_take hy)

/-- Descending-order sorting invariant on `topPopulationValues m ys`. -/
theorem pairwise_ge_topPopulationValues (m : ℕ) (ys : List ℝ) :
    List.Pairwise (fun a b ↦ b ≤ a) (topPopulationValues m ys) :=
  (pairwise_sortDesc ys).take

/-- Every selected value in `topPopulationValues m ys` dominates every discarded value. -/
theorem le_of_mem_topPopulationValues_of_mem_drop {m : ℕ} {ys : List ℝ} {yTop yRest : ℝ}
    (hTop : yTop ∈ topPopulationValues m ys) (hRest : yRest ∈ (sortDesc ys).drop m) :
    yRest ≤ yTop := by
  have hpair := pairwise_sortDesc ys
  rw [← List.take_append_drop m (sortDesc ys), List.pairwise_append] at hpair
  exact hpair.2.2 yTop hTop yRest hRest

/-- Standard deviation of the top `m` training objective values via `sampleStdDev`. -/
noncomputable def topPopulationStdDev (m : ℕ) (ys : List ℝ) : ℝ :=
  ProbabilityTheory.sampleStdDev (topPopulationValues m ys).get

lemma topPopulationStdDev_def (m : ℕ) (ys : List ℝ) :
    topPopulationStdDev m ys = ProbabilityTheory.sampleStdDev (topPopulationValues m ys).get := rfl

/-- `topPopulationStdDev m ys` is nonnegative for all `m` and `ys`. -/
theorem topPopulationStdDev_nonneg (m : ℕ) (ys : List ℝ) : 0 ≤ topPopulationStdDev m ys :=
  ProbabilityTheory.sampleStdDev_nonneg _

@[simp, grind =] theorem topPopulationStdDev_zero (ys : List ℝ) :
    topPopulationStdDev 0 ys = 0 := by
  rw [topPopulationStdDev_def]
  have : IsEmpty (Fin (topPopulationValues 0 ys).length) := by simp
  exact ProbabilityTheory.sampleStdDev_of_isEmpty _

@[simp, grind =] theorem topPopulationStdDev_nil (m : ℕ) :
    topPopulationStdDev m [] = 0 := by
  rw [topPopulationStdDev_def]
  have : IsEmpty (Fin (topPopulationValues m []).length) := by simp
  exact ProbabilityTheory.sampleStdDev_of_isEmpty _

/-- `topPopulationStdDev m ys = 0` iff all entries in `topPopulationValues m ys` are equal. -/
theorem topPopulationStdDev_eq_zero_iff (m : ℕ) (ys : List ℝ) :
    topPopulationStdDev m ys = 0 ↔
      ∀ i j : Fin (topPopulationValues m ys).length,
        (topPopulationValues m ys).get i = (topPopulationValues m ys).get j :=
  ProbabilityTheory.sampleStdDev_eq_zero_iff _

/-- When all values in `topPopulationValues m ys` equal `c`, `topPopulationStdDev m ys = 0`. -/
theorem topPopulationStdDev_eq_zero_of_const {m : ℕ} {ys : List ℝ} (c : ℝ)
    (hconst : ∀ y ∈ topPopulationValues m ys, y = c) : topPopulationStdDev m ys = 0 := by
  rw [topPopulationStdDev_eq_zero_iff]; intro i j
  rw [hconst _ (List.get_mem _ i), hconst _ (List.get_mem _ j)]

/-- Popoviciu's inequality for `sampleStdDev`: if `x i ∈ [a, b]`, `sampleStdDev x ≤ (b - a)/2`. -/
theorem sampleStdDev_le_half_span {ι : Type*} [Fintype ι] {x : ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ i : ι, a ≤ x i ∧ x i ≤ b) :
    ProbabilityTheory.sampleStdDev x ≤ (b - a) / 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [ProbabilityTheory.sampleStdDev_of_isEmpty]; linarith
  · let mid : ℝ := (a + b) / 2
    let μ : ℝ := ProbabilityTheory.sampleMean x
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hPoint : ∀ i : ι, (x i - mid) ^ 2 ≤ ((b - a) / 2) ^ 2 := fun i ↦ by
      rcases hmem i with ⟨hai, hbi⟩; dsimp only [mid]; nlinarith
    have hSumUpper : ∑ i : ι, (x i - mid) ^ 2 ≤ ((b - a) / 2) ^ 2 * (Fintype.card ι : ℝ) :=
      calc ∑ i : ι, (x i - mid) ^ 2
          ≤ ∑ _i : ι, ((b - a) / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hPoint i
        _ = ((b - a) / 2) ^ 2 * (Fintype.card ι : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    have hDecomp : ∑ i : ι, (x i - mid) ^ 2 - ∑ i : ι, (x i - μ) ^ 2 =
        2 * (μ - mid) * (∑ i : ι, ProbabilityTheory.centerVec x i) +
          (Fintype.card ι : ℝ) * (μ - mid) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      have hconst : (Fintype.card ι : ℝ) * (μ - mid) ^ 2 = ∑ _i : ι, (μ - mid) ^ 2 := by
        simp [nsmul_eq_mul]
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ProbabilityTheory.centerVec_apply, μ]; ring
    rw [ProbabilityTheory.sum_centerVec, mul_zero, zero_add] at hDecomp
    have hSumLe : ∑ i : ι, (x i - μ) ^ 2 ≤ ∑ i : ι, (x i - mid) ^ 2 := by
      linarith [mul_nonneg hcard_pos.le (sq_nonneg (μ - mid))]
    have hVarLe : ProbabilityTheory.sampleVariance x ≤ ((b - a) / 2) ^ 2 := by
      rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def]
      exact (div_le_iff₀ hcard_pos).mpr (hSumLe.trans hSumUpper)
    rw [ProbabilityTheory.sampleStdDev_def, ← Real.sqrt_sq (show 0 ≤ (b - a) / 2 by linarith)]
    exact Real.sqrt_le_sqrt hVarLe

/-- Popoviciu's inequality for `topPopulationStdDev`: if all top `m` values lie in `[a, b]`,
then `topPopulationStdDev m ys ≤ (b - a) / 2`. -/
theorem topPopulationStdDev_le_half_span {m : ℕ} {ys : List ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ y ∈ topPopulationValues m ys, a ≤ y ∧ y ≤ b) :
    topPopulationStdDev m ys ≤ (b - a) / 2 :=
  sampleStdDev_le_half_span hab fun i ↦ hmem _ (List.get_mem _ i)

/-- Maximum observed objective value `max Y` of a response list (totalized to `0` on `[]`). -/
def bestObservedValue : List ℝ → ℝ
  | [] => 0
  | [y] => y
  | y :: z :: zs => max y (bestObservedValue (z :: zs))

@[simp, grind =] theorem bestObservedValue_nil : bestObservedValue [] = 0 := rfl
@[simp, grind =] theorem bestObservedValue_singleton (y : ℝ) : bestObservedValue [y] = y := rfl
@[simp, grind =] theorem bestObservedValue_cons_cons (y z : ℝ) (zs : List ℝ) :
    bestObservedValue (y :: z :: zs) = max y (bestObservedValue (z :: zs)) := rfl

/-- Step recurrence for `bestObservedValue` when prepending `y` to a nonempty list `ys`. -/
theorem bestObservedValue_cons_of_ne_nil (y : ℝ) {ys : List ℝ} (hys : ys ≠ []) :
    bestObservedValue (y :: ys) = max y (bestObservedValue ys) := by
  cases ys with | nil => contradiction | cons z zs => rfl

/-- Every element in `ys` is bounded above by `bestObservedValue ys`. -/
theorem le_bestObservedValue {ys : List ℝ} {y : ℝ} (hy : y ∈ ys) : y ≤ bestObservedValue ys := by
  induction ys with
  | nil => simp at hy
  | cons a rest ih =>
    cases rest with
    | nil => simp at hy; simp [hy]
    | cons b bs =>
      simp only [bestObservedValue]
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)

/-- For any nonempty response list `ys ≠ []`, `bestObservedValue ys` is attained in `ys`. -/
theorem bestObservedValue_mem {ys : List ℝ} (hys : ys ≠ []) : bestObservedValue ys ∈ ys := by
  induction ys with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      simp only [bestObservedValue]
      rcases max_choice a (bestObservedValue (b :: bs)) with hmax | hmax
      · rw [hmax]; exact List.mem_cons_self
      · rw [hmax]; exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b bs))

theorem bestObservedValue_le_iff {ys : List ℝ} (hys : ys ≠ []) (c : ℝ) :
    bestObservedValue ys ≤ c ↔ ∀ y ∈ ys, y ≤ c :=
  ⟨fun h _y hy ↦ (le_bestObservedValue hy).trans h, fun h ↦ h _ (bestObservedValue_mem hys)⟩

/-- Appending a single observation `y` to nonempty `ys` updates `bestObservedValue` via `max`. -/
theorem bestObservedValue_append_singleton {ys : List ℝ} (hys : ys ≠ []) (y : ℝ) :
    bestObservedValue (ys ++ [y]) = max (bestObservedValue ys) y := by
  induction ys with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hne_app : (b :: bs) ++ [y] ≠ [] := by simp
      rw [List.cons_append, bestObservedValue_cons_of_ne_nil a hne_app, ih hne,
        bestObservedValue_cons_of_ne_nil a hne, max_assoc]

/-- `bestObservedValue` is monotone nondecreasing when appending new observations `zs` to `ys ≠ []`.
-/
theorem bestObservedValue_le_append {ys : List ℝ} (hys : ys ≠ []) (zs : List ℝ) :
    bestObservedValue ys ≤ bestObservedValue (ys ++ zs) :=
  (bestObservedValue_le_iff hys _).mpr fun _y hy ↦
    le_bestObservedValue (List.mem_append_left zs hy)

/-- Extract `(argmax Y, max Y)` from aligned lists `xs` and `ys`. -/
noncomputable def bestObservedPair {α : Type*} (defaultX : α) : List α → List ℝ → α × ℝ
  | [], _ => (defaultX, 0)
  | _, [] => (defaultX, 0)
  | [x], [y] => (x, y)
  | x :: x' :: xs, y :: y' :: ys =>
      let rest := bestObservedPair defaultX (x' :: xs) (y' :: ys)
      if rest.2 ≤ y then (x, y) else rest
  | x :: _, [y] => (x, y)
  | [x], y :: _ => (x, y)

/-- `bestObservedPair` attains `bestObservedValue ys` and lies in `xs.zip ys` when `xs ≠ []`. -/
theorem bestObservedPair_spec {α : Type*} (defaultX : α) {xs : List α} {ys : List ℝ}
    (hlen : xs.length = ys.length) (hxs : xs ≠ []) :
    (bestObservedPair defaultX xs ys).2 = bestObservedValue ys ∧
      bestObservedPair defaultX xs ys ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x restX ih =>
    cases ys with
    | nil => simp at hlen
    | cons y restY =>
      cases restX with
      | nil => cases restY with | nil => simp [bestObservedPair] | cons _ _ => simp at hlen
      | cons x' xs' =>
        cases restY with
        | nil => simp at hlen
        | cons y' ys' =>
          have hlen' : (x' :: xs').length = (y' :: ys').length := by simpa using hlen
          obtain ⟨hval, hmem⟩ := ih hlen' (List.cons_ne_nil x' xs')
          simp only [bestObservedPair, bestObservedValue]
          split_ifs with hle
          · refine ⟨?_, List.mem_cons_self⟩; rw [hval] at hle; exact (max_eq_left hle).symm
          · push Not at hle; refine ⟨?_, List.mem_cons_of_mem _ hmem⟩
            rw [hval] at hle ⊢; exact (max_eq_right hle.le).symm

end PopulationDiversityAndBest

/-! ### Adaptive-switch Bayesian optimization framework and convergence properties -/

section BOFramework

/-- Hyperparameter configuration for the adaptive-switch Bayesian optimization framework. -/
@[ext]
structure BOConfig where
  /-- Maximum total objective evaluation budget $N_{\max}$. -/
  nMax : ℕ
  /-- Elite training population size `popSize` for diversity standard-deviation monitoring. -/
  popSize : ℕ
  /-- $\ell_1$ proximity threshold $\epsilon$ triggering the switch from MSP to MES. -/
  epsSwitch : ℝ
  /-- Elite population standard-deviation stopping threshold $\epsilon_1$. -/
  epsVar : ℝ
  /-- MES information-gain stopping threshold $\epsilon_2$. -/
  epsMES : ℝ
  /-- Number $K$ of sampled global-maximum values $y^*$ in the MES Monte Carlo average. -/
  K : ℕ

/-- Canonical WFLO settings: $N_{\max} = 1000$, `popSize = 20`, $\epsilon = 0$, $\epsilon_1 = 0.1$,
$\epsilon_2 = 0.0001$, $K = 10$. -/
noncomputable def wfloCaseSettings : BOConfig := ⟨1000, 20, 0, 1 / 10, 1 / 10000, 10⟩

@[simp, grind =] theorem wfloCaseSettings_nMax : wfloCaseSettings.nMax = 1000 := rfl
@[simp, grind =] theorem wfloCaseSettings_popSize : wfloCaseSettings.popSize = 20 := rfl
@[simp, grind =] theorem wfloCaseSettings_epsSwitch : wfloCaseSettings.epsSwitch = 0 := rfl
@[simp, grind =] theorem wfloCaseSettings_epsVar : wfloCaseSettings.epsVar = 1 / 10 := rfl
@[simp, grind =] theorem wfloCaseSettings_epsMES : wfloCaseSettings.epsMES = 1 / 10000 := rfl
@[simp, grind =] theorem wfloCaseSettings_K : wfloCaseSettings.K = 10 := rfl

/-- Execution status of the Bayesian optimization loop. -/
inductive BOStatus : Type
  /-- Loop is active and eligible for further objective evaluations. -/
  | active : BOStatus
  /-- Loop halted because elite population standard deviation fell below $\epsilon_1$. -/
  | stoppedVar : BOStatus
  /-- Loop halted after switching to MES because maximum MES fell below $\epsilon_2$. -/
  | stoppedMES : BOStatus
  /-- Loop halted because total evaluations reached the budget $N_{\max}$. -/
  | stoppedBudget : BOStatus
  deriving DecidableEq, Repr

/-- Trajectory iterate of the $d$-dimensional adaptive-switch Bayesian optimization loop. -/
@[ext]
structure BOIterate (d : ℕ) : Type where
  /-- Accumulated list of evaluated $d$-dimensional design vectors. -/
  samples : List (Fin d → ℝ)
  /-- Observed objective values aligned with `samples`. -/
  values : List ℝ
  /-- Total objective evaluations expended up to this iterate. -/
  evals : ℕ
  /-- Current active or halted execution status. -/
  status : BOStatus
  /-- Whether the most recent transition triggered the switch from MSP to MES. -/
  usedSwitch : Bool

/-- Budget termination predicate $N_{\max} \le N$. -/
def budgetExceeded (nMax evals : ℕ) : Prop := nMax ≤ evals
lemma budgetExceeded_def (nMax evals : ℕ) : budgetExceeded nMax evals = (nMax ≤ evals) := rfl
@[simp, grind =] theorem budgetExceeded_iff {nMax evals : ℕ} :
    budgetExceeded nMax evals ↔ nMax ≤ evals := Iff.rfl

/-- Elite-diversity termination predicate $\mathrm{var} \le \epsilon_1$. -/
def diversityConverged (eps1 var : ℝ) : Prop := var ≤ eps1
lemma diversityConverged_def (eps1 var : ℝ) : diversityConverged eps1 var = (var ≤ eps1) := rfl
@[simp, grind =] theorem diversityConverged_iff {eps1 var : ℝ} :
    diversityConverged eps1 var ↔ var ≤ eps1 := Iff.rfl

theorem diversityConverged_iff_lt_or_eq {eps1 var : ℝ} :
    diversityConverged eps1 var ↔ var < eps1 ∨ var = eps1 := le_iff_lt_or_eq

theorem not_ge_diversity_iff_lt {eps1 var : ℝ} :
    ¬ (eps1 ≤ var) ↔ var < eps1 ∧ diversityConverged eps1 var :=
  ⟨fun h ↦ ⟨lt_of_not_ge h, (lt_of_not_ge h).le⟩, fun ⟨hlt, _⟩ ↦ not_le.mpr hlt⟩

/-- MES information-gain termination predicate $\alpha_{\mathrm{MES}} \le \epsilon_2$. -/
def mesConverged (eps2 afVal : ℝ) : Prop := afVal ≤ eps2
lemma mesConverged_def (eps2 afVal : ℝ) : mesConverged eps2 afVal = (afVal ≤ eps2) := rfl
@[simp, grind =] theorem mesConverged_iff {eps2 afVal : ℝ} :
    mesConverged eps2 afVal ↔ afVal ≤ eps2 := Iff.rfl

theorem mesConverged_iff_lt_or_eq {eps2 afVal : ℝ} :
    mesConverged eps2 afVal ↔ afVal < eps2 ∨ afVal = eps2 := le_iff_lt_or_eq

/-- Strict sub-threshold MES `afVal < eps2` implies `mesConverged eps2 afVal`. -/
theorem lt_imp_mesConverged {eps2 afVal : ℝ} (h : afVal < eps2) : mesConverged eps2 afVal := h.le

/-- Construct the initial active `BOIterate` by evaluating `f` across `initSamples`. -/
def initBOIterate {d : ℕ} (f : (Fin d → ℝ) → ℝ) (initSamples : List (Fin d → ℝ)) : BOIterate d :=
  { samples := initSamples, values := initSamples.map f, evals := initSamples.length
    status := .active, usedSwitch := false }

@[simp, grind =] theorem initBOIterate_samples {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (initSamples : List (Fin d → ℝ)) : (initBOIterate f initSamples).samples = initSamples := rfl
@[simp, grind =] theorem initBOIterate_values {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (initSamples : List (Fin d → ℝ)) :
    (initBOIterate f initSamples).values = initSamples.map f := rfl
@[simp, grind =] theorem initBOIterate_evals {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (initSamples : List (Fin d → ℝ)) :
    (initBOIterate f initSamples).evals = initSamples.length := rfl
@[simp, grind =] theorem initBOIterate_status {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (initSamples : List (Fin d → ℝ)) : (initBOIterate f initSamples).status = .active := rfl

/-- Single deterministic iteration of the adaptive-switch Bayesian optimization framework. -/
noncomputable def boFrameworkStep {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    (st : BOIterate d) : BOIterate d :=
  if st.status ≠ .active then st
  else if cfg.nMax ≤ st.evals then { st with status := .stoppedBudget }
  else if @decide (topPopulationStdDev cfg.popSize st.values < cfg.epsVar)
      (Classical.propDecidable _) then { st with status := .stoppedVar }
  else
    let xMSP := pickMSP st.samples st.values
    if @decide (mspSwitchTriggered xMSP st.samples.get cfg.epsSwitch)
        (Classical.propDecidable _) then
      let xMES := pickMES st.samples st.values
      if @decide (evalMES st.samples st.values xMES < cfg.epsMES)
          (Classical.propDecidable _) then
        { st with status := .stoppedMES, usedSwitch := true }
      else
        { samples := st.samples ++ [xMES], values := st.values ++ [f xMES]
          evals := st.evals + 1, status := .active, usedSwitch := true }
    else
      { samples := st.samples ++ [xMSP], values := st.values ++ [f xMSP]
        evals := st.evals + 1, status := .active, usedSwitch := false }

/-- Execute `steps` transitions of `boFrameworkStep` from initial iterate `st`. -/
noncomputable def boFrameworkRun {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ) :
    ℕ → BOIterate d → BOIterate d
  | 0, st => st
  | n + 1, st =>
      boFrameworkStep cfg f pickMSP pickMES evalMES
        (boFrameworkRun cfg f pickMSP pickMES evalMES n st)

@[simp, grind =] theorem boFrameworkRun_zero {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ) (st : BOIterate d) :
    boFrameworkRun cfg f pickMSP pickMES evalMES 0 st = st := rfl

@[simp, grind =] theorem boFrameworkRun_succ {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ) (n : ℕ) (st : BOIterate d) :
    boFrameworkRun cfg f pickMSP pickMES evalMES (n + 1) st =
      boFrameworkStep cfg f pickMSP pickMES evalMES
        (boFrameworkRun cfg f pickMSP pickMES evalMES n st) := rfl

/-- Count active objective-evaluating transitions during `n` steps of `boFrameworkRun`. -/
noncomputable def boActiveSteps {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ) :
    ℕ → BOIterate d → ℕ
  | 0, _ => 0
  | n + 1, st =>
      let prev := boFrameworkRun cfg f pickMSP pickMES evalMES n st
      let next := boFrameworkStep cfg f pickMSP pickMES evalMES prev
      boActiveSteps cfg f pickMSP pickMES evalMES n st + if next.status = .active then 1 else 0

@[simp, grind =] theorem boActiveSteps_zero {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ) (st : BOIterate d) :
    boActiveSteps cfg f pickMSP pickMES evalMES 0 st = 0 := rfl

/-- Post-termination freezing: once `st.status ≠ .active`, `boFrameworkStep` returns `st`. -/
theorem boFrameworkStep_eq_self_of_stopped {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    {st : BOIterate d} (hstop : st.status ≠ .active) :
    boFrameworkStep cfg f pickMSP pickMES evalMES st = st := by
  simp [boFrameworkStep, hstop]

/-- Once stopped, `boFrameworkRun` freezes `st` across any number of steps `n`. -/
theorem boFrameworkRun_eq_self_of_stopped {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    (n : ℕ) {st : BOIterate d} (hstop : st.status ≠ .active) :
    boFrameworkRun cfg f pickMSP pickMES evalMES n st = st := by
  induction n with
  | zero => rfl
  | succ k ih => rw [boFrameworkRun_succ, ih, boFrameworkStep_eq_self_of_stopped _ _ _ _ _ hstop]

/-- Immediate elite-diversity termination when `topPopulationStdDev cfg.popSize st.values <
cfg.epsVar`. -/
theorem boFrameworkStep_stoppedVar_of_lt {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    {st : BOIterate d} (hact : st.status = .active) (hbud : st.evals < cfg.nMax)
    (hvar : topPopulationStdDev cfg.popSize st.values < cfg.epsVar) :
    boFrameworkStep cfg f pickMSP pickMES evalMES st = { st with status := .stoppedVar } := by
  have hnotbud : ¬ (cfg.nMax ≤ st.evals) := not_le.mpr hbud
  have hdec : @decide (topPopulationStdDev cfg.popSize st.values < cfg.epsVar)
      (Classical.propDecidable _) = true := @decide_eq_true _ (Classical.propDecidable _) hvar
  simp [boFrameworkStep, hact, hnotbud, hdec]

/-- Immediate MES termination when MSP triggers the switch and MES falls below `cfg.epsMES`. -/
theorem boFrameworkStep_stoppedMES_of_lt {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    {st : BOIterate d} (hact : st.status = .active) (hbud : st.evals < cfg.nMax)
    (hvar : cfg.epsVar ≤ topPopulationStdDev cfg.popSize st.values)
    (hsw : mspSwitchTriggered (pickMSP st.samples st.values) st.samples.get cfg.epsSwitch)
    (hmes : evalMES st.samples st.values (pickMES st.samples st.values) < cfg.epsMES) :
    boFrameworkStep cfg f pickMSP pickMES evalMES st =
      { st with status := .stoppedMES, usedSwitch := true } := by
  have hnotbud : ¬ (cfg.nMax ≤ st.evals) := not_le.mpr hbud
  have hdec_var : @decide (topPopulationStdDev cfg.popSize st.values < cfg.epsVar)
      (Classical.propDecidable _) = false :=
    @decide_eq_false _ (Classical.propDecidable _) (not_lt.mpr hvar)
  have hdec_sw : @decide (mspSwitchTriggered (pickMSP st.samples st.values) st.samples.get
      cfg.epsSwitch) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) hsw
  have hdec_mes : @decide (evalMES st.samples st.values (pickMES st.samples st.values) <
      cfg.epsMES) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) hmes
  simp [boFrameworkStep, hact, hnotbud, hdec_var, hdec_sw, hdec_mes]

private lemma boFrameworkStep_branch_spec {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ) (st : BOIterate d) :
    let next := boFrameworkStep cfg f pickMSP pickMES evalMES st
    ((st.status ≠ .active ∧ next = st) ∨
      (st.status = .active ∧ cfg.nMax ≤ st.evals ∧ next = { st with status := .stoppedBudget }) ∨
      (st.status = .active ∧ st.evals < cfg.nMax ∧
        next = { st with status := .stoppedVar }) ∨
      (st.status = .active ∧ st.evals < cfg.nMax ∧
        next = { st with status := .stoppedMES, usedSwitch := true })) ∨
    (st.status = .active ∧ st.evals < cfg.nMax ∧
      ∃ xNew : Fin d → ℝ,
        (next = BOIterate.mk (st.samples ++ [xNew]) (st.values ++ [f xNew]) (st.evals + 1)
            .active true ∨
          next = BOIterate.mk (st.samples ++ [xNew]) (st.values ++ [f xNew]) (st.evals + 1)
            .active false)) := by
  dsimp only; unfold boFrameworkStep
  by_cases hstop : st.status ≠ .active
  · left; left; exact ⟨hstop, by simp [hstop]⟩
  · have hact : st.status = .active := not_ne_iff.mp hstop
    simp only [hstop, ↓reduceIte]
    by_cases hbud : cfg.nMax ≤ st.evals
    · left; right; left; exact ⟨hact, hbud, by simp [hbud]⟩
    · have hlt : st.evals < cfg.nMax := lt_of_not_ge hbud
      simp only [hbud, ↓reduceIte]
      by_cases hvar : @decide (topPopulationStdDev cfg.popSize st.values < cfg.epsVar)
          (Classical.propDecidable _) = true
      · left; right; right; left; exact ⟨hact, hlt, by simp [hvar]⟩
      · simp only [hvar, Bool.false_eq_true, ↓reduceIte]
        by_cases hsw : @decide (mspSwitchTriggered (pickMSP st.samples st.values) st.samples.get
            cfg.epsSwitch) (Classical.propDecidable _) = true
        · simp only [hsw, ↓reduceIte]
          by_cases hmes : @decide (evalMES st.samples st.values (pickMES st.samples st.values) <
              cfg.epsMES) (Classical.propDecidable _) = true
          · left; right; right; right; exact ⟨hact, hlt, by simp [hmes]⟩
          · right; refine ⟨hact, hlt, pickMES st.samples st.values, Or.inl ?_⟩; simp [hmes]
        · right; refine ⟨hact, hlt, pickMSP st.samples st.values, Or.inr ?_⟩; simp [hsw]

/-- Sample-value list length alignment is preserved across `boFrameworkStep`. -/
theorem samples_length_eq_values_length_boFrameworkStep {d : ℕ} (cfg : BOConfig)
    (f : (Fin d → ℝ) → ℝ) (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    {st : BOIterate d} (hlen : st.samples.length = st.values.length) :
    (boFrameworkStep cfg f pickMSP pickMES evalMES st).samples.length =
      (boFrameworkStep cfg f pickMSP pickMES evalMES st).values.length := by
  rcases boFrameworkStep_branch_spec cfg f pickMSP pickMES evalMES st with
    (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, _, h | h⟩ <;> rw [h] <;> simp [hlen]

/-- Sample-value list length alignment is preserved across `boFrameworkRun`. -/
theorem samples_length_eq_values_length_boFrameworkRun {d : ℕ} (cfg : BOConfig)
    (f : (Fin d → ℝ) → ℝ) (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    (n : ℕ) {st : BOIterate d} (hlen : st.samples.length = st.values.length) :
    (boFrameworkRun cfg f pickMSP pickMES evalMES n st).samples.length =
      (boFrameworkRun cfg f pickMSP pickMES evalMES n st).values.length := by
  induction n with
  | zero => exact hlen
  | succ k ih => exact samples_length_eq_values_length_boFrameworkStep _ _ _ _ _ ih

/-- Exact objective-evaluation alignment `values = samples.map f` across `boFrameworkStep`. -/
theorem values_eq_map_boFrameworkStep {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    {st : BOIterate d} (hmap : st.values = st.samples.map f) :
    (boFrameworkStep cfg f pickMSP pickMES evalMES st).values =
      (boFrameworkStep cfg f pickMSP pickMES evalMES st).samples.map f := by
  rcases boFrameworkStep_branch_spec cfg f pickMSP pickMES evalMES st with
    (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, _, h | h⟩ <;> rw [h] <;> simp [hmap]

/-- Exact objective-evaluation alignment `values = samples.map f` across `boFrameworkRun`. -/
theorem values_eq_map_boFrameworkRun {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    (n : ℕ) {st : BOIterate d} (hmap : st.values = st.samples.map f) :
    (boFrameworkRun cfg f pickMSP pickMES evalMES n st).values =
      (boFrameworkRun cfg f pickMSP pickMES evalMES n st).samples.map f := by
  induction n with
  | zero => exact hmap
  | succ k ih => exact values_eq_map_boFrameworkStep _ _ _ _ _ ih

/-- Each `boFrameworkStep` increments `evals` by at most `1` and never decreases it. -/
theorem evals_le_boFrameworkStep {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ) (st : BOIterate d) :
    st.evals ≤ (boFrameworkStep cfg f pickMSP pickMES evalMES st).evals ∧
      (boFrameworkStep cfg f pickMSP pickMES evalMES st).evals ≤ st.evals + 1 := by
  rcases boFrameworkStep_branch_spec cfg f pickMSP pickMES evalMES st with
    (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, _, h | h⟩ <;> rw [h] <;> simp

/-- Total objective evaluations `evals` are monotone nondecreasing in horizon `n`. -/
theorem evals_mono_boFrameworkRun {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    {m n : ℕ} (hmn : m ≤ n) (st : BOIterate d) :
    (boFrameworkRun cfg f pickMSP pickMES evalMES m st).evals ≤
      (boFrameworkRun cfg f pickMSP pickMES evalMES n st).evals := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (evals_le_boFrameworkStep _ _ _ _ _ _).1

/-- Budget invariant $N \le N_{\max}$ across `boFrameworkStep`. -/
theorem boFrameworkStep_evals_le {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    {st : BOIterate d} (hbud : st.evals ≤ cfg.nMax) :
    (boFrameworkStep cfg f pickMSP pickMES evalMES st).evals ≤ cfg.nMax := by
  rcases boFrameworkStep_branch_spec cfg f pickMSP pickMES evalMES st with
    (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, hlt, _, h | h⟩
  · rw [h]; exact hbud
  · rw [h]; exact hbud
  · rw [h]; exact hbud
  · rw [h]; exact hbud
  · rw [h]; simp; omega
  · rw [h]; simp; omega

/-- Budget invariant $N \le N_{\max}$ across any horizon `n` of `boFrameworkRun`. -/
theorem boFrameworkRun_evals_le {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    (n : ℕ) {st : BOIterate d} (hbud : st.evals ≤ cfg.nMax) :
    (boFrameworkRun cfg f pickMSP pickMES evalMES n st).evals ≤ cfg.nMax := by
  induction n with
  | zero => exact hbud
  | succ k ih => exact boFrameworkStep_evals_le _ _ _ _ _ ih

/-- Nonemptiness of `values` is preserved across `boFrameworkStep`. -/
theorem values_ne_nil_boFrameworkStep {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    {st : BOIterate d} (hne : st.values ≠ []) :
    (boFrameworkStep cfg f pickMSP pickMES evalMES st).values ≠ [] := by
  rcases boFrameworkStep_branch_spec cfg f pickMSP pickMES evalMES st with
    (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, _, h | h⟩ <;> rw [h] <;> simp [hne]

/-- Nonemptiness of `values` is preserved across `boFrameworkRun`. -/
theorem values_ne_nil_boFrameworkRun {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    (n : ℕ) {st : BOIterate d} (hne : st.values ≠ []) :
    (boFrameworkRun cfg f pickMSP pickMES evalMES n st).values ≠ [] := by
  induction n with
  | zero => exact hne
  | succ k ih => exact values_ne_nil_boFrameworkStep _ _ _ _ _ ih

/-- Anytime optimality monotonicity across `boFrameworkStep` whenever `st.values ≠ []`. -/
theorem bestObj_le_bestObj_boFrameworkStep {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    {st : BOIterate d} (hne : st.values ≠ []) :
    bestObservedValue st.values ≤
      bestObservedValue (boFrameworkStep cfg f pickMSP pickMES evalMES st).values := by
  rcases boFrameworkStep_branch_spec cfg f pickMSP pickMES evalMES st with
    (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, _, h | h⟩
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]; exact bestObservedValue_le_append hne _
  · rw [h]; exact bestObservedValue_le_append hne _

/-- Anytime optimality monotonicity across `boFrameworkRun` over all horizons `n`. -/
theorem bestObj_le_bestObj_boFrameworkRun {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    (n : ℕ) {st : BOIterate d} (hne : st.values ≠ []) :
    bestObservedValue st.values ≤
      bestObservedValue (boFrameworkRun cfg f pickMSP pickMES evalMES n st).values := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact ih.trans (bestObj_le_bestObj_boFrameworkStep _ _ _ _ _
      (values_ne_nil_boFrameworkRun _ _ _ _ _ k hne))

private lemma step_evals_and_samples_add_active {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ) (st : BOIterate d) :
    let next := boFrameworkStep cfg f pickMSP pickMES evalMES st
    let inc := if next.status = .active then 1 else 0
    next.evals = st.evals + inc ∧ next.samples.length = st.samples.length + inc := by
  dsimp only
  rcases boFrameworkStep_branch_spec cfg f pickMSP pickMES evalMES st with
    (⟨hstop, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, _, h | h⟩
  · rw [h]; simp [hstop]
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp

/-- Exact evaluation and sample-size accounting across `boFrameworkRun`. -/
theorem boFrameworkRun_evals_eq_add_activeSteps {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    (n : ℕ) (st : BOIterate d) :
    (boFrameworkRun cfg f pickMSP pickMES evalMES n st).evals =
        st.evals + boActiveSteps cfg f pickMSP pickMES evalMES n st ∧
      (boFrameworkRun cfg f pickMSP pickMES evalMES n st).samples.length =
        st.samples.length + boActiveSteps cfg f pickMSP pickMES evalMES n st := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨hevals, hlen⟩ := ih
    obtain ⟨hstep_e, hstep_l⟩ := step_evals_and_samples_add_active cfg f pickMSP pickMES evalMES
      (boFrameworkRun cfg f pickMSP pickMES evalMES k st)
    simp only [boFrameworkRun_succ, boActiveSteps]
    omega

/-- Exact evaluation count `initSamples.length + boActiveSteps` starting from `initBOIterate`. -/
theorem boFrameworkRun_init_evals_eq {d : ℕ} (cfg : BOConfig) (f : (Fin d → ℝ) → ℝ)
    (pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ)
    (evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ)
    (n : ℕ) (initSamples : List (Fin d → ℝ)) :
    (boFrameworkRun cfg f pickMSP pickMES evalMES n (initBOIterate f initSamples)).evals =
      initSamples.length +
        boActiveSteps cfg f pickMSP pickMES evalMES n (initBOIterate f initSamples) :=
  (boFrameworkRun_evals_eq_add_activeSteps cfg f pickMSP pickMES evalMES n
    (initBOIterate f initSamples)).1

private theorem nodup_and_feasible_boFrameworkStep_of_discrete_switch {d : ℕ} {cfg : BOConfig}
    (hsw0 : cfg.epsSwitch = 0) (D : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ)
    {pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ}
    {evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ}
    (hmsp_dom : ∀ xs ys, (∀ x ∈ xs, x ∈ D) → pickMSP xs ys ∈ D)
    (hmes_fresh : ∀ xs ys, xs.Nodup → (∀ x ∈ xs, x ∈ D) →
      mspSwitchTriggered (pickMSP xs ys) xs.get 0 →
      cfg.epsMES ≤ evalMES xs ys (pickMES xs ys) →
      pickMES xs ys ∈ D ∧ pickMES xs ys ∉ xs)
    {st : BOIterate d} (hnodup : st.samples.Nodup) (hdom : ∀ x ∈ st.samples, x ∈ D) :
    (boFrameworkStep cfg f pickMSP pickMES evalMES st).samples.Nodup ∧
      ∀ x ∈ (boFrameworkStep cfg f pickMSP pickMES evalMES st).samples, x ∈ D := by
  unfold boFrameworkStep
  split_ifs with hstop hbud hvar
  · exact ⟨hnodup, hdom⟩
  · exact ⟨hnodup, hdom⟩
  · exact ⟨hnodup, hdom⟩
  · dsimp only
    split_ifs with htrig hmes
    · exact ⟨hnodup, hdom⟩
    · have htrig0 : mspSwitchTriggered (pickMSP st.samples st.values) st.samples.get 0 := by
        have ht := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp htrig
        rwa [hsw0] at ht
      have hmes_ge : cfg.epsMES ≤
          evalMES st.samples st.values (pickMES st.samples st.values) :=
        not_lt.mp ((@decide_eq_true_iff _ (Classical.propDecidable _)).not.mp hmes)
      obtain ⟨hmesD, hmesNot⟩ := hmes_fresh st.samples st.values hnodup hdom htrig0 hmes_ge
      refine ⟨List.nodup_append.mpr ⟨hnodup, List.nodup_singleton _, fun x hx y hy ↦ by
        rw [List.mem_singleton.mp hy]; rintro rfl; exact hmesNot hx⟩, fun x hx ↦ ?_⟩
      rcases List.mem_append.mp hx with hxOld | hxNew
      · exact hdom x hxOld
      · rw [List.mem_singleton.mp hxNew]; exact hmesD
    · have hnot_trig0 : ¬ mspSwitchTriggered (pickMSP st.samples st.values)
          st.samples.get 0 := by
        have ht := (@decide_eq_true_iff _ (Classical.propDecidable _)).not.mp htrig
        rwa [hsw0] at ht
      have hmspNot : pickMSP st.samples st.values ∉ st.samples := fun hmem ↦ by
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
        exact hnot_trig0 ((mspSwitchTriggered_zero_iff_mem_range _ _).mpr ⟨i, hi⟩)
      have hmspD : pickMSP st.samples st.values ∈ D := hmsp_dom st.samples st.values hdom
      refine ⟨List.nodup_append.mpr ⟨hnodup, List.nodup_singleton _, fun x hx y hy ↦ by
        rw [List.mem_singleton.mp hy]; rintro rfl; exact hmspNot hx⟩, fun x hx ↦ ?_⟩
      rcases List.mem_append.mp hx with hxOld | hxNew
      · exact hdom x hxOld
      · rw [List.mem_singleton.mp hxNew]; exact hmspD

private theorem boActiveSteps_le_card_of_discrete_switch {d : ℕ} {cfg : BOConfig}
    (hsw0 : cfg.epsSwitch = 0) {D : Set (Fin d → ℝ)} (hD_fin : D.Finite)
    (f : (Fin d → ℝ) → ℝ)
    {pickMSP pickMES : List (Fin d → ℝ) → List ℝ → Fin d → ℝ}
    {evalMES : List (Fin d → ℝ) → List ℝ → (Fin d → ℝ) → ℝ}
    (hmsp_dom : ∀ xs ys, (∀ x ∈ xs, x ∈ D) → pickMSP xs ys ∈ D)
    (hmes_fresh : ∀ xs ys, xs.Nodup → (∀ x ∈ xs, x ∈ D) →
      mspSwitchTriggered (pickMSP xs ys) xs.get 0 →
      cfg.epsMES ≤ evalMES xs ys (pickMES xs ys) →
      pickMES xs ys ∈ D ∧ pickMES xs ys ∉ xs)
    (n : ℕ) {st : BOIterate d} (hnodup : st.samples.Nodup) (hdom : ∀ x ∈ st.samples, x ∈ D) :
    let out := boFrameworkRun cfg f pickMSP pickMES evalMES n st
    out.samples.Nodup ∧ (∀ x ∈ out.samples, x ∈ D) ∧
      out.samples.length ≤ Nat.card D ∧
      boActiveSteps cfg f pickMSP pickMES evalMES n st ≤ Nat.card D - st.samples.length := by
  have hInv : (boFrameworkRun cfg f pickMSP pickMES evalMES n st).samples.Nodup ∧
      ∀ x ∈ (boFrameworkRun cfg f pickMSP pickMES evalMES n st).samples, x ∈ D := by
    induction n with
    | zero => exact ⟨hnodup, hdom⟩
    | succ k ih =>
      exact nodup_and_feasible_boFrameworkStep_of_discrete_switch hsw0 D f hmsp_dom hmes_fresh
        ih.1 ih.2
  classical
  let out := boFrameworkRun cfg f pickMSP pickMES evalMES n st
  have hsub : out.samples.toFinset ⊆ hD_fin.toFinset := fun x hx ↦
    hD_fin.mem_toFinset.mpr (hInv.2 x (List.mem_toFinset.mp hx))
  have hcard_eq : hD_fin.toFinset.card = Nat.card D := by
    have : Fintype D := hD_fin.fintype
    rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
  have hlen_le : out.samples.length ≤ Nat.card D := by
    rw [← List.toFinset_card_of_nodup hInv.1, ← hcard_eq]
    exact Finset.card_le_card hsub
  have hact_eq := (boFrameworkRun_evals_eq_add_activeSteps cfg f pickMSP pickMES evalMES n st).2
  change out.samples.length = st.samples.length + boActiveSteps cfg f pickMSP pickMES evalMES n st
    at hact_eq
  exact ⟨hInv.1, hInv.2, hlen_le, by omega⟩

/-- **Global Optimality upon Finite-Domain Exhaustion**: when `st.samples` covers nonempty `D`
and `st.values = st.samples.map f`, `bestObservedValue st.values = sSup (f '' D)`. -/
theorem bestObservedValue_eq_sSup_of_exhausted {d : ℕ} {D : Set (Fin d → ℝ)} (hD_ne : D.Nonempty)
    (f : (Fin d → ℝ) → ℝ) {st : BOIterate d}
    (hmap : st.values = st.samples.map f) (hdom : ∀ x ∈ st.samples, x ∈ D)
    (hexh : ∀ x ∈ D, x ∈ st.samples) :
    bestObservedValue st.values = sSup (f '' D) ∧
      ∃ xOpt ∈ st.samples, xOpt ∈ D ∧ IsMaxOn f D xOpt ∧ f xOpt = bestObservedValue st.values := by
  obtain ⟨x₀, hx₀D⟩ := hD_ne
  have hsamp_ne : st.samples ≠ [] := List.ne_nil_of_mem (hexh x₀ hx₀D)
  have hval_ne : st.values ≠ [] := by rw [hmap]; simpa using hsamp_ne
  have hmem_best := bestObservedValue_mem hval_ne
  rw [hmap, List.mem_map] at hmem_best
  obtain ⟨xOpt, hxOpt_mem, hxOpt_eq⟩ := hmem_best
  have hxOpt_D : xOpt ∈ D := hdom xOpt hxOpt_mem
  have hMaxOn : IsMaxOn f D xOpt := by
    rw [isMaxOn_iff]; intro z hzD
    have hfz_mem : f z ∈ st.values := by rw [hmap]; exact List.mem_map_of_mem (hexh z hzD)
    rw [hxOpt_eq, ← hmap]; exact le_bestObservedValue hfz_mem
  have hsSup : sSup (f '' D) = f xOpt := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨f x₀, Set.mem_image_of_mem f hx₀D⟩ ?_
      fun w hw ↦ ⟨f xOpt, Set.mem_image_of_mem f hxOpt_D, hw⟩
    rintro _ ⟨z, hzD, rfl⟩; exact isMaxOn_iff.mp hMaxOn z hzD
  have hxOpt_val : f xOpt = bestObservedValue st.values := by rw [hxOpt_eq, hmap]
  exact ⟨by rw [hsSup, hxOpt_val], xOpt, hxOpt_mem, hxOpt_D, hMaxOn, hxOpt_val⟩

/-- Canonical maximizer of `g : α → ℝ` over a finite nonempty candidate set `D : Set α`. -/
noncomputable def argmaxOnFinite {α : Type*} (D : Set α) (hD_fin : D.Finite)
    (hD_ne : D.Nonempty) (g : α → ℝ) : α :=
  (hD_fin.toFinset.exists_max_image g (hD_fin.toFinset_nonempty.mpr hD_ne)).choose

/-- Membership `argmaxOnFinite D hD_fin hD_ne g ∈ D`. -/
theorem argmaxOnFinite_mem {α : Type*} (D : Set α) (hD_fin : D.Finite)
    (hD_ne : D.Nonempty) (g : α → ℝ) :
    argmaxOnFinite D hD_fin hD_ne g ∈ D :=
  hD_fin.mem_toFinset.mp
    (hD_fin.toFinset.exists_max_image g (hD_fin.toFinset_nonempty.mpr hD_ne)).choose_spec.1

/-- Maximality bound `g x ≤ g (argmaxOnFinite D hD_fin hD_ne g)` for every `x ∈ D`. -/
theorem le_argmaxOnFinite {α : Type*} {D : Set α} (hD_fin : D.Finite)
    (hD_ne : D.Nonempty) (g : α → ℝ) {x : α} (hx : x ∈ D) :
    g x ≤ g (argmaxOnFinite D hD_fin hD_ne g) :=
  (hD_fin.toFinset.exists_max_image g (hD_fin.toFinset_nonempty.mpr hD_ne)).choose_spec.2
    x (hD_fin.mem_toFinset.mpr hx)

/-- `IsMaxOn g D` for `argmaxOnFinite D hD_fin hD_ne g`. -/
theorem isMaxOn_argmaxOnFinite {α : Type*} (D : Set α) (hD_fin : D.Finite)
    (hD_ne : D.Nonempty) (g : α → ℝ) :
    IsMaxOn g D (argmaxOnFinite D hD_fin hD_ne g) :=
  isMaxOn_iff.mpr fun _ hx ↦ le_argmaxOnFinite hD_fin hD_ne g hx

/-- Uniqueness of `argmaxOnFinite`: if `x₀ ∈ D` strictly dominates every `y ∈ D` with `y ≠ x₀`,
then `argmaxOnFinite D hD_fin hD_ne g = x₀`. -/
theorem argmaxOnFinite_eq_of_strict_upper {α : Type*} {D : Set α} (hD_fin : D.Finite)
    (hD_ne : D.Nonempty) {g : α → ℝ} {x₀ : α} (hx₀ : x₀ ∈ D)
    (hgt : ∀ y ∈ D, y ≠ x₀ → g y < g x₀) :
    argmaxOnFinite D hD_fin hD_ne g = x₀ := by
  by_contra hne
  exact (hgt _ (argmaxOnFinite_mem D hD_fin hD_ne g) hne).not_ge
    (le_argmaxOnFinite hD_fin hD_ne g hx₀)

/-- Concrete MSP acquisition maximizer over a finite nonempty candidate domain `D` using the
power-exponential Kriging surrogate `mspAcquisition`. -/
noncomputable def pickMSPKriging {d : ℕ} (D : Set (Fin d → ℝ)) (hD_fin : D.Finite)
    (hD_ne : D.Nonempty) (θ : Fin d → ℝ) (p : ℝ) (xs : List (Fin d → ℝ)) (ys : List ℝ) :
    Fin d → ℝ :=
  argmaxOnFinite D hD_fin hD_ne
    (fun x ↦ mspAcquisition θ p xs.get (fun i ↦ ys.getD i.1 0) x)

lemma pickMSPKriging_def {d : ℕ} (D : Set (Fin d → ℝ)) (hD_fin : D.Finite)
    (hD_ne : D.Nonempty) (θ : Fin d → ℝ) (p : ℝ) (xs : List (Fin d → ℝ)) (ys : List ℝ) :
    pickMSPKriging D hD_fin hD_ne θ p xs ys =
      argmaxOnFinite D hD_fin hD_ne
        (fun x ↦ mspAcquisition θ p xs.get (fun i ↦ ys.getD i.1 0) x) := rfl

/-- Concrete Kriging MES evaluator `krigingMES` constructed from sample/value lists `(xs, ys)`. -/
noncomputable def evalMESKriging {d K : ℕ} (σ : ℝ) (θ : Fin d → ℝ) (p : ℝ)
    (yStars : Fin K → ℝ) (xs : List (Fin d → ℝ)) (ys : List ℝ) (x : Fin d → ℝ) : ℝ :=
  krigingMES σ θ p xs.get (fun i ↦ ys.getD i.1 0) yStars x

lemma evalMESKriging_def {d K : ℕ} (σ : ℝ) (θ : Fin d → ℝ) (p : ℝ)
    (yStars : Fin K → ℝ) (xs : List (Fin d → ℝ)) (ys : List ℝ) (x : Fin d → ℝ) :
    evalMESKriging σ θ p yStars xs ys x =
      krigingMES σ θ p xs.get (fun i ↦ ys.getD i.1 0) yStars x := rfl

/-- Concrete MES acquisition maximizer over a finite nonempty candidate domain `D` using
`evalMESKriging`. -/
noncomputable def pickMESKriging {d K : ℕ} (D : Set (Fin d → ℝ)) (hD_fin : D.Finite)
    (hD_ne : D.Nonempty) (σ : ℝ) (θ : Fin d → ℝ) (p : ℝ) (yStars : Fin K → ℝ)
    (xs : List (Fin d → ℝ)) (ys : List ℝ) : Fin d → ℝ :=
  argmaxOnFinite D hD_fin hD_ne (evalMESKriging σ θ p yStars xs ys)

lemma pickMESKriging_def {d K : ℕ} (D : Set (Fin d → ℝ)) (hD_fin : D.Finite)
    (hD_ne : D.Nonempty) (σ : ℝ) (θ : Fin d → ℝ) (p : ℝ) (yStars : Fin K → ℝ)
    (xs : List (Fin d → ℝ)) (ys : List ℝ) :
    pickMESKriging D hD_fin hD_ne σ θ p yStars xs ys =
      argmaxOnFinite D hD_fin hD_ne (evalMESKriging σ θ p yStars xs ys) := rfl

/-- Single iteration of the adaptive-switch BO loop coupled directly to `pickMSPKriging`,
`pickMESKriging`, and `evalMESKriging`. -/
noncomputable def krigingBOStep {d K : ℕ} (cfg : BOConfig) (D : Set (Fin d → ℝ))
    (hD_fin : D.Finite) (hD_ne : D.Nonempty) (f : (Fin d → ℝ) → ℝ) (σ : ℝ) (θ : Fin d → ℝ)
    (p : ℝ) (yStars : Fin K → ℝ) (st : BOIterate d) : BOIterate d :=
  boFrameworkStep cfg f (pickMSPKriging D hD_fin hD_ne θ p)
    (pickMESKriging D hD_fin hD_ne σ θ p yStars) (evalMESKriging σ θ p yStars) st

/-- Multi-step adaptive-switch BO trajectory coupled directly to `pickMSPKriging`,
`pickMESKriging`, and `evalMESKriging`. -/
noncomputable def krigingBORun {d K : ℕ} (cfg : BOConfig) (D : Set (Fin d → ℝ))
    (hD_fin : D.Finite) (hD_ne : D.Nonempty) (f : (Fin d → ℝ) → ℝ) (σ : ℝ) (θ : Fin d → ℝ)
    (p : ℝ) (yStars : Fin K → ℝ) (n : ℕ) (st : BOIterate d) : BOIterate d :=
  boFrameworkRun cfg f (pickMSPKriging D hD_fin hD_ne θ p)
    (pickMESKriging D hD_fin hD_ne σ θ p yStars) (evalMESKriging σ θ p yStars) n st

@[simp, grind =] theorem krigingBORun_zero {d K : ℕ} (cfg : BOConfig) (D : Set (Fin d → ℝ))
    (hD_fin : D.Finite) (hD_ne : D.Nonempty) (f : (Fin d → ℝ) → ℝ) (σ : ℝ) (θ : Fin d → ℝ)
    (p : ℝ) (yStars : Fin K → ℝ) (st : BOIterate d) :
    krigingBORun cfg D hD_fin hD_ne f σ θ p yStars 0 st = st := rfl

@[simp, grind =] theorem krigingBORun_succ {d K : ℕ} (cfg : BOConfig) (D : Set (Fin d → ℝ))
    (hD_fin : D.Finite) (hD_ne : D.Nonempty) (f : (Fin d → ℝ) → ℝ) (σ : ℝ) (θ : Fin d → ℝ)
    (p : ℝ) (yStars : Fin K → ℝ) (n : ℕ) (st : BOIterate d) :
    krigingBORun cfg D hD_fin hD_ne f σ θ p yStars (n + 1) st =
      krigingBOStep cfg D hD_fin hD_ne f σ θ p yStars
        (krigingBORun cfg D hD_fin hD_ne f σ θ p yStars n st) := rfl

/-- Active MSP transition of `krigingBOStep` when budget/diversity stopping do not fire and
`pickMSPKriging` does not trigger `mspSwitchTriggered`. -/
theorem krigingBOStep_active_msp {d K : ℕ} (cfg : BOConfig) (D : Set (Fin d → ℝ))
    (hD_fin : D.Finite) (hD_ne : D.Nonempty) (f : (Fin d → ℝ) → ℝ) (σ : ℝ) (θ : Fin d → ℝ)
    (p : ℝ) (yStars : Fin K → ℝ) {st : BOIterate d}
    (hact : st.status = .active) (hbud : st.evals < cfg.nMax)
    (hvar : cfg.epsVar ≤ topPopulationStdDev cfg.popSize st.values)
    (hsw : ¬ mspSwitchTriggered (pickMSPKriging D hD_fin hD_ne θ p st.samples st.values)
      st.samples.get cfg.epsSwitch) :
    let xMSP := pickMSPKriging D hD_fin hD_ne θ p st.samples st.values
    krigingBOStep cfg D hD_fin hD_ne f σ θ p yStars st =
      { samples := st.samples ++ [xMSP], values := st.values ++ [f xMSP]
        evals := st.evals + 1, status := .active, usedSwitch := false } := by
  have hdec_v := @decide_eq_false _ (Classical.propDecidable _) (not_lt.mpr hvar)
  have hdec_s := @decide_eq_false _ (Classical.propDecidable _) hsw
  simp [krigingBOStep, boFrameworkStep, hact, not_le.mpr hbud, hdec_v, hdec_s]

/-- Active MES transition of `krigingBOStep` when `pickMSPKriging` triggers `mspSwitchTriggered`
and `pickMESKriging` achieves at least `cfg.epsMES`. -/
theorem krigingBOStep_active_mes {d K : ℕ} (cfg : BOConfig) (D : Set (Fin d → ℝ))
    (hD_fin : D.Finite) (hD_ne : D.Nonempty) (f : (Fin d → ℝ) → ℝ) (σ : ℝ) (θ : Fin d → ℝ)
    (p : ℝ) (yStars : Fin K → ℝ) {st : BOIterate d}
    (hact : st.status = .active) (hbud : st.evals < cfg.nMax)
    (hvar : cfg.epsVar ≤ topPopulationStdDev cfg.popSize st.values)
    (hsw : mspSwitchTriggered (pickMSPKriging D hD_fin hD_ne θ p st.samples st.values)
      st.samples.get cfg.epsSwitch)
    (hmes : cfg.epsMES ≤ evalMESKriging σ θ p yStars st.samples st.values
      (pickMESKriging D hD_fin hD_ne σ θ p yStars st.samples st.values)) :
    let xMES := pickMESKriging D hD_fin hD_ne σ θ p yStars st.samples st.values
    krigingBOStep cfg D hD_fin hD_ne f σ θ p yStars st =
      { samples := st.samples ++ [xMES], values := st.values ++ [f xMES]
        evals := st.evals + 1, status := .active, usedSwitch := true } := by
  have hdec_v := @decide_eq_false _ (Classical.propDecidable _) (not_lt.mpr hvar)
  have hdec_s := @decide_eq_true _ (Classical.propDecidable _) hsw
  have hdec_m := @decide_eq_false _ (Classical.propDecidable _) (not_lt.mpr hmes)
  simp [krigingBOStep, boFrameworkStep, hact, not_le.mpr hbud, hdec_v, hdec_s, hdec_m]

/-- Active evaluation count of `krigingBORun` over `n` iterations. -/
noncomputable def krigingBOActiveSteps {d K : ℕ} (cfg : BOConfig) (D : Set (Fin d → ℝ))
    (hD_fin : D.Finite) (hD_ne : D.Nonempty) (f : (Fin d → ℝ) → ℝ) (σ : ℝ) (θ : Fin d → ℝ)
    (p : ℝ) (yStars : Fin K → ℝ) (n : ℕ) (st : BOIterate d) : ℕ :=
  boActiveSteps cfg f (pickMSPKriging D hD_fin hD_ne θ p)
    (pickMESKriging D hD_fin hD_ne σ θ p yStars) (evalMESKriging σ θ p yStars) n st

/-- **Freshness of `pickMESKriging`**: on any deduplicated training history `xs.Nodup` with
$0 < p \le 2$ and $\theta_k > 0$, if `pickMESKriging` achieves at least $\epsilon_{\mathrm{MES}}
> 0$, then the selected point lies in $D$ and strictly outside `xs` (because `krigingMES` vanishes
at every existing training site). -/
theorem pickMESKriging_mem_and_not_mem {d K : ℕ} {D : Set (Fin d → ℝ)} (hD_fin : D.Finite)
    (hD_ne : D.Nonempty) {epsMES σ p : ℝ} (heps : 0 < epsMES) (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    {θ : Fin d → ℝ} (hθ : ∀ k, 0 < θ k) (yStars : Fin K → ℝ) {xs : List (Fin d → ℝ)}
    (hnodup : xs.Nodup) (ys : List ℝ)
    (hge : epsMES ≤ evalMESKriging σ θ p yStars xs ys
      (pickMESKriging D hD_fin hD_ne σ θ p yStars xs ys)) :
    pickMESKriging D hD_fin hD_ne σ θ p yStars xs ys ∈ D ∧
      pickMESKriging D hD_fin hD_ne σ θ p yStars xs ys ∉ xs := by
  refine ⟨argmaxOnFinite_mem D hD_fin hD_ne _, fun hmem ↦ ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  have hzero : evalMESKriging σ θ p yStars xs ys (xs.get i) = 0 :=
    krigingMES_apply_sample σ hp₀ hp₂ hθ (List.nodup_iff_injective_get.mp hnodup) _ yStars i
  rw [← hi, hzero] at hge
  exact heps.not_ge hge

/-- **Kriging-Coupled Deduplication and Feasibility Invariant**: under $\epsilon = 0$,
$\epsilon_{\mathrm{MES}} > 0$, $0 < p \le 2$, and $\theta_k > 0$, `krigingBOStep` preserves
`samples.Nodup` and feasibility `∀ x ∈ samples, x ∈ D` with zero callback assumptions. -/
theorem nodup_and_feasible_krigingBOStep {d K : ℕ} {cfg : BOConfig} (hsw0 : cfg.epsSwitch = 0)
    (heps : 0 < cfg.epsMES) {D : Set (Fin d → ℝ)} (hD_fin : D.Finite) (hD_ne : D.Nonempty)
    (f : (Fin d → ℝ) → ℝ) (σ : ℝ) {θ : Fin d → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (hθ : ∀ k, 0 < θ k) (yStars : Fin K → ℝ) {st : BOIterate d} (hnodup : st.samples.Nodup)
    (hdom : ∀ x ∈ st.samples, x ∈ D) :
    (krigingBOStep cfg D hD_fin hD_ne f σ θ p yStars st).samples.Nodup ∧
      ∀ x ∈ (krigingBOStep cfg D hD_fin hD_ne f σ θ p yStars st).samples, x ∈ D :=
  nodup_and_feasible_boFrameworkStep_of_discrete_switch hsw0 D f
    (fun _ _ _ ↦ argmaxOnFinite_mem D hD_fin hD_ne _)
    (fun _ ys hnd _ _ hge ↦ pickMESKriging_mem_and_not_mem hD_fin hD_ne heps hp₀ hp₂ hθ yStars
      hnd ys hge) hnodup hdom

/-- **Kriging-Coupled Finite-Domain Discrete Convergence Theorem**: on any finite nonempty feasible
domain $D$, under $\epsilon = 0$, $\epsilon_{\mathrm{MES}} > 0$, $0 < p \le 2$, and $\theta_k > 0$,
`krigingBORun` executes at most `Nat.card D - st.samples.length` active evaluations over any
horizon `n` (independent of $N_{\max}$). -/
theorem krigingBOActiveSteps_le_card {d K : ℕ} {cfg : BOConfig} (hsw0 : cfg.epsSwitch = 0)
    (heps : 0 < cfg.epsMES) {D : Set (Fin d → ℝ)} (hD_fin : D.Finite) (hD_ne : D.Nonempty)
    (f : (Fin d → ℝ) → ℝ) (σ : ℝ) {θ : Fin d → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (hθ : ∀ k, 0 < θ k) (yStars : Fin K → ℝ) (n : ℕ) {st : BOIterate d}
    (hnodup : st.samples.Nodup) (hdom : ∀ x ∈ st.samples, x ∈ D) :
    let out := krigingBORun cfg D hD_fin hD_ne f σ θ p yStars n st
    out.samples.Nodup ∧ (∀ x ∈ out.samples, x ∈ D) ∧
      out.samples.length ≤ Nat.card D ∧
      krigingBOActiveSteps cfg D hD_fin hD_ne f σ θ p yStars n st ≤
        Nat.card D - st.samples.length :=
  boActiveSteps_le_card_of_discrete_switch hsw0 hD_fin f
    (fun _ _ _ ↦ argmaxOnFinite_mem D hD_fin hD_ne _)
    (fun _ ys hnd _ _ hge ↦ pickMESKriging_mem_and_not_mem hD_fin hD_ne heps hp₀ hp₂ hθ yStars
      hnd ys hge) n hnodup hdom

/-- **Automatic `.stoppedMES` Termination upon Finite-Domain Exhaustion**: when `st.samples` covers
$D$ with `st.samples.Nodup` and budget/diversity stopping have not yet fired, `krigingBOStep`
triggers `mspSwitchTriggered` at $\epsilon = 0$, observes `evalMESKriging = 0 < cfg.epsMES`, halts
with `.stoppedMES`, and attains `bestObservedValue = sSup (f '' D)`. -/
theorem krigingBOStep_stoppedMES_of_exhausted {d K : ℕ} {cfg : BOConfig}
    (hsw0 : cfg.epsSwitch = 0) (heps : 0 < cfg.epsMES) {D : Set (Fin d → ℝ)}
    (hD_fin : D.Finite) (hD_ne : D.Nonempty) (f : (Fin d → ℝ) → ℝ) (σ : ℝ)
    {θ : Fin d → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    (yStars : Fin K → ℝ) {st : BOIterate d}
    (hact : st.status = .active) (hbud : st.evals < cfg.nMax)
    (hvar : cfg.epsVar ≤ topPopulationStdDev cfg.popSize st.values)
    (hnodup : st.samples.Nodup) (hmap : st.values = st.samples.map f)
    (hdom : ∀ x ∈ st.samples, x ∈ D) (hexh : ∀ x ∈ D, x ∈ st.samples) :
    let next := krigingBOStep cfg D hD_fin hD_ne f σ θ p yStars st
    next.status = .stoppedMES ∧ next.usedSwitch = true ∧ next.evals = st.evals ∧
      bestObservedValue next.values = sSup (f '' D) := by
  have hmsp_mem : pickMSPKriging D hD_fin hD_ne θ p st.samples st.values ∈ st.samples :=
    hexh _ (argmaxOnFinite_mem D hD_fin hD_ne _)
  obtain ⟨imsp, himsp⟩ := List.mem_iff_get.mp hmsp_mem
  have htrig : mspSwitchTriggered (pickMSPKriging D hD_fin hD_ne θ p st.samples st.values)
      st.samples.get cfg.epsSwitch := by
    rw [hsw0, mspSwitchTriggered_zero_iff_mem_range]; exact ⟨imsp, himsp⟩
  have hmes_mem : pickMESKriging D hD_fin hD_ne σ θ p yStars st.samples st.values ∈ st.samples :=
    hexh _ (argmaxOnFinite_mem D hD_fin hD_ne _)
  obtain ⟨imes, himes⟩ := List.mem_iff_get.mp hmes_mem
  have hmes_lt : evalMESKriging σ θ p yStars st.samples st.values
      (pickMESKriging D hD_fin hD_ne σ θ p yStars st.samples st.values) < cfg.epsMES := by
    rw [← himes]
    have h0 : evalMESKriging σ θ p yStars st.samples st.values (st.samples.get imes) = 0 :=
      krigingMES_apply_sample σ hp₀ hp₂ hθ (List.nodup_iff_injective_get.mp hnodup) _ yStars imes
    rwa [h0]
  have hnext : krigingBOStep cfg D hD_fin hD_ne f σ θ p yStars st =
      { st with status := .stoppedMES, usedSwitch := true } :=
    boFrameworkStep_stoppedMES_of_lt cfg f _ _ _ hact hbud hvar htrig hmes_lt
  have hsSup := (bestObservedValue_eq_sSup_of_exhausted hD_ne f hmap hdom hexh).1
  dsimp only; rw [hnext]; exact ⟨rfl, rfl, rfl, hsSup⟩

end BOFramework

/-! ### Layout-vector flattening equivalence and Kriging standard-deviation scaling -/

section LayoutVectorEquiv

/-- Pairwise separation lower bound on `topPopulationStdDev`: when `ys.length ≤ m` and `u, v ∈ ys`
are distinct with `2 * ys.length * c ^ 2 ≤ (u - v) ^ 2` (`0 ≤ c`), `c ≤ topPopulationStdDev m ys`.
-/
theorem topPopulationStdDev_ge_of_two_mem {m : ℕ} {ys : List ℝ} (hlen : ys.length ≤ m)
    {u v c : ℝ} (hu : u ∈ ys) (hv : v ∈ ys) (huv : u ≠ v) (hc : 0 ≤ c)
    (hbound : 2 * (ys.length : ℝ) * c ^ 2 ≤ (u - v) ^ 2) :
    c ≤ topPopulationStdDev m ys := by
  let zs := topPopulationValues m ys
  have hzs_len : zs.length = ys.length := by simp [zs, topPopulationValues_length, hlen]
  have hcast : (zs.length : ℝ) = (ys.length : ℝ) := by exact_mod_cast hzs_len
  have hu_zs : u ∈ zs := by
    rw [show zs = (sortDesc ys).take m from rfl,
      List.take_of_length_le (length_sortDesc ys ▸ hlen)]
    exact mem_sortDesc.mpr hu
  have hv_zs : v ∈ zs := by
    rw [show zs = (sortDesc ys).take m from rfl,
      List.take_of_length_le (length_sortDesc ys ▸ hlen)]
    exact mem_sortDesc.mpr hv
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu_zs
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hv_zs
  have hij : i ≠ j := fun h ↦ huv (by rw [← hi, ← hj, h])
  have hpos : (0 : ℝ) < Fintype.card (Fin zs.length) := by
    rw [Fintype.card_fin]; exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  let μ := ProbabilityTheory.sampleMean zs.get
  have hpair : (u - μ) ^ 2 + (v - μ) ^ 2 ≤ ∑ k : Fin zs.length, (zs.get k - μ) ^ 2 := by
    classical
    have hsum_ij : ∑ k ∈ ({i, j} : Finset (Fin zs.length)), (zs.get k - μ) ^ 2 =
        (u - μ) ^ 2 + (v - μ) ^ 2 := by
      rw [Finset.sum_pair hij, hi, hj]
    rw [← hsum_ij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hvar : c ^ 2 ≤ ProbabilityTheory.sampleVariance zs.get := by
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
      le_div_iff₀ hpos, Fintype.card_fin]
    nlinarith [sq_nonneg (u + v - 2 * μ)]
  rw [topPopulationStdDev_def, ProbabilityTheory.sampleStdDev_def, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt hvar

/-- Reshape a flattened `2 N`-dimensional coordinate vector into an `N`-turbine planar layout. -/
def vecToLayout (N : ℕ) (x : Fin (2 * N) → ℝ) : TurbineLayout N :=
  fun i ↦ (x ⟨2 * i.1, by omega⟩, x ⟨2 * i.1 + 1, by omega⟩)

@[simp, grind =] lemma vecToLayout_apply (N : ℕ) (x : Fin (2 * N) → ℝ) (i : Fin N) :
    vecToLayout N x i = (x ⟨2 * i.1, by omega⟩, x ⟨2 * i.1 + 1, by omega⟩) := rfl

/-- Flatten an `N`-turbine planar layout into a `2 N`-dimensional coordinate vector. -/
def layoutToVec {N : ℕ} (L : TurbineLayout N) : Fin (2 * N) → ℝ :=
  fun k ↦ if k.1 % 2 = 0 then (L ⟨k.1 / 2, by omega⟩).1 else (L ⟨k.1 / 2, by omega⟩).2

/-- Canonical coordinate equivalence `(Fin (2 * N) → ℝ) ≃ TurbineLayout N`. -/
def layoutEquivVec (N : ℕ) : (Fin (2 * N) → ℝ) ≃ TurbineLayout N where
  toFun := vecToLayout N
  invFun := layoutToVec
  left_inv x := by
    ext k; simp only [vecToLayout, layoutToVec]
    rcases Nat.mod_two_eq_zero_or_one k.1 with h0 | h1
    · simp only [h0, ↓reduceIte]; congr 1; ext; dsimp; omega
    · simp only [h1, one_ne_zero, ↓reduceIte]; congr 1; ext; dsimp; omega
  right_inv L := by
    ext i <;> simp only [layoutToVec, vecToLayout]
    · simp [show (2 * i.1) % 2 = 0 by omega, show (2 * i.1) / 2 = i.1 by omega]
    · simp [show (2 * i.1 + 1) % 2 = 1 by omega, show (2 * i.1 + 1) / 2 = i.1 by omega]

/-- Positive homogeneity `krigingPredStd σ θ p X x = σ * krigingPredStd 1 θ p X x` for `0 ≤ σ`. -/
theorem krigingPredStd_nonneg_scale {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {σ : ℝ} (hσ : 0 ≤ σ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    krigingPredStd σ θ p X x = σ * krigingPredStd 1 θ p X x := by
  have hvar : krigingPredVar σ θ p X x = σ ^ 2 * krigingPredVar 1 θ p X x := by
    rw [krigingPredVar_eq_simpleKrigingVar_add, krigingPredVar_eq_simpleKrigingVar_add,
      krigingSimpleVar_def, krigingSimpleVar_def, ProbabilityTheory.simpleKrigingVar_def,
      ProbabilityTheory.simpleKrigingVar_def]
    ring
  rw [krigingPredStd_def, krigingPredStd_def, hvar, Real.sqrt_mul (sq_nonneg σ),
    Real.sqrt_sq hσ]

end LayoutVectorEquiv

end Papers.arxiv_2502_10778
