module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Carrizo Vergara, Marc Kéry, Trevor
   Hefley, "The evolving categories multinomial distribution: introduction with applications to
   movement ecology and vote transfer", arXiv:2505.20151 (v1), https://arxiv.org/abs/2505.20151v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Sampling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Core Definitions for the Evolving Categories Multinomial (ECM) and ECM-Poisson Distributions

This module defines the canonical index types, marginal and conditional probability simplices,
trajectory count maps, probability measures, Markov transition kernels, and discrete Fourier
uniqueness bridges for the evolving categories multinomial (ECM) and ECM-Poisson distributions.

## Main declarations

* `Papers.arxiv_2505_20151.FullPath`, `Papers.arxiv_2505_20151.ECMIndex`: full trajectory
  space `(k : Fin n) → Fin (m k)` and dependent time-category index `Σ k : Fin n, Fin (m k)`.
* `Papers.arxiv_2505_20151.timeSlice`, `Papers.arxiv_2505_20151.reducedTimeSlice`,
  `Papers.arxiv_2505_20151.initCategory`, `Papers.arxiv_2505_20151.lastCategory`: one-time and
  reduced one-time count vectors and category embeddings.
* `Papers.arxiv_2505_20151.oneTimeProb`, `Papers.arxiv_2505_20151.twoTimeProb`,
  `Papers.arxiv_2505_20151.condPathProb`, `Papers.arxiv_2505_20151.condTransitionSimplex`:
  one-time, two-time, and conditional transition simplices derived from full-path probabilities.
* `Papers.arxiv_2505_20151.ecmCountOfTraj`, `Papers.arxiv_2505_20151.pathCountMarginal`,
  `Papers.arxiv_2505_20151.ecmMeasure`: ECM arrangement count map, full-path multinomial
  marginalization, and ECM distribution measure.
* `Papers.arxiv_2505_20151.sumIndepMultinomial`,
  `Papers.arxiv_2505_20151.sumIndepMultinomialKernel`,
  `Papers.arxiv_2505_20151.ecmPoissonMeasure`: sum-of-independent-multinomials transition kernel
  and Poisson-mixed ECM-Poisson distribution measure.
* `Papers.arxiv_2505_20151.eq_of_charFun_multinomialToEuclidean`,
  `Papers.arxiv_2505_20151.eq_of_tsum_exp_mul_eq`,
  `Papers.arxiv_2505_20151.eq_of_sum_exp_mul_eq`: characteristic-function and multi-dimensional
  Fourier series uniqueness theorems on discrete count spaces.

## Source correspondence

* `arXiv:2505.20151v1`, Sections 2–3 and Appendix A (`Def:ECMDistribution`, `Eq:full-pathProbs`,
  `Eq:ProbSum1`, `Eq:DefQComponent`, `Eq:DefQArrangment`, `Eq:DefVectorQk`,
  `Eq:ConditionalPathProbs`, `Eq:ProbMargin1Time`, `Eq:ProbMargin2times`, `Eq:QmarginX`,
  `Sec:ECMPoisson`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_20151

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Index and Path Types -/

/-- A full trajectory assigning a category in `Fin (m k)` to each discrete time index
`k : Fin n`. -/
abbrev FullPath {n : ℕ} (m : Fin n → ℕ) : Type :=
  (k : Fin n) → Fin (m k)

/-- The dependent index type pairing a discrete time step `k : Fin n` with a category in
`Fin (m k)`. -/
abbrev ECMIndex {n : ℕ} (m : Fin n → ℕ) : Type :=
  Σ k : Fin n, Fin (m k)

/-- Any full-path probability simplex forces every time step to have at least one category. -/
theorem category_pos {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) :
    0 < m k := by
  obtain ⟨w⟩ := p.nonempty
  exact (w k).pos

/-- The count vector of categories at a single time step `k` extracted from an ECM arrangement. -/
def timeSlice {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ) (k : Fin n) : Fin (m k) → ℕ :=
  fun l ↦ q ⟨k, l⟩

/-- Evaluation of `timeSlice` at category `l` selects entry `⟨k, l⟩` of `q`. -/
@[simp]
theorem timeSlice_apply {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ) (k : Fin n)
    (l : Fin (m k)) :
    timeSlice q k l = q ⟨k, l⟩ :=
  (rfl)

/-- Unapplied defining equation for `timeSlice`. -/
theorem timeSlice_def {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ) (k : Fin n) :
    timeSlice q k = fun l ↦ q ⟨k, l⟩ :=
  (rfl)

/-- Extracting the one-time slice at time `k` is measurable. -/
@[fun_prop]
theorem measurable_timeSlice {n : ℕ} {m : Fin n → ℕ} (k : Fin n) :
    Measurable (fun q : ECMIndex m → ℕ ↦ timeSlice q k) :=
  Measurable.of_eval fun l ↦ measurable_pi_apply (⟨k, l⟩ : ECMIndex m)

/-- Embedding of the first `m k - 1` categories into `Fin (m k)`. -/
def initCategory {n : ℕ} {m : Fin n → ℕ} {k : Fin n} (l : Fin (m k - 1)) : Fin (m k) :=
  ⟨l.1, Nat.lt_of_lt_of_le l.2 (Nat.sub_le _ _)⟩

/-- Defining equation for `initCategory`. -/
theorem initCategory_def {n : ℕ} {m : Fin n → ℕ} {k : Fin n} (l : Fin (m k - 1)) :
    initCategory (m := m) (k := k) l = ⟨l.1, Nat.lt_of_lt_of_le l.2 (Nat.sub_le _ _)⟩ :=
  (rfl)

/-- Natural-number value of `initCategory l`. -/
@[simp]
theorem coe_initCategory {n : ℕ} {m : Fin n → ℕ} {k : Fin n} (l : Fin (m k - 1)) :
    ((initCategory l : Fin (m k)) : ℕ) = l :=
  (rfl)

/-- The embedding `initCategory` of the first `m k - 1` categories into `Fin (m k)` is
injective. -/
theorem initCategory_injective {n : ℕ} {m : Fin n → ℕ} {k : Fin n} :
    Function.Injective (initCategory (m := m) (k := k)) := by
  intro a b hab
  ext
  simpa using congr_arg Fin.val hab

/-- The reduced one-time count vector at time `k` retaining only the first `m k - 1` categories. -/
def reducedTimeSlice {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ) (k : Fin n) :
    Fin (m k - 1) → ℕ :=
  fun l ↦ q ⟨k, initCategory l⟩

/-- Evaluation of `reducedTimeSlice` at `l` selects `q ⟨k, initCategory l⟩`. -/
@[simp]
theorem reducedTimeSlice_apply {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ) (k : Fin n)
    (l : Fin (m k - 1)) :
    reducedTimeSlice q k l = q ⟨k, initCategory l⟩ :=
  (rfl)

/-- Unapplied defining equation for `reducedTimeSlice`. -/
theorem reducedTimeSlice_def {n : ℕ} {m : Fin n → ℕ} (q : ECMIndex m → ℕ) (k : Fin n) :
    reducedTimeSlice q k = fun l ↦ q ⟨k, initCategory l⟩ :=
  (rfl)

/-- Extracting the reduced one-time slice at time `k` is measurable. -/
@[fun_prop]
theorem measurable_reducedTimeSlice {n : ℕ} {m : Fin n → ℕ} (k : Fin n) :
    Measurable (fun q : ECMIndex m → ℕ ↦ reducedTimeSlice q k) :=
  Measurable.of_eval fun l ↦ measurable_pi_apply (⟨k, initCategory l⟩ : ECMIndex m)

/-- The final category `m k - 1` in `Fin (m k)`, well-defined whenever a full-path simplex `p`
witnesses `0 < m k`. -/
def lastCategory {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) :
    Fin (m k) :=
  ⟨m k - 1, Nat.sub_lt (category_pos p k) Nat.one_pos⟩

/-- Defining equation for `lastCategory`. -/
theorem lastCategory_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) :
    lastCategory p k = ⟨m k - 1, Nat.sub_lt (category_pos p k) Nat.one_pos⟩ :=
  (rfl)

/-- Natural-number value of `lastCategory p k`. -/
@[simp]
theorem coe_lastCategory {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) :
    (lastCategory p k : ℕ) = m k - 1 :=
  (rfl)

/-- No embedded initial category coincides with `lastCategory p k`. -/
theorem initCategory_ne_lastCategory {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) (l : Fin (m k - 1)) :
    initCategory l ≠ lastCategory p k := by
  intro h
  have hval : (l : ℕ) = m k - 1 := by simpa using congr_arg Fin.val h
  exact (Nat.ne_of_lt l.isLt) hval

/-- Any sum over `Fin (m k)` decomposes into the sum over the first `m k - 1` categories plus the
term at `lastCategory p k`. -/
theorem sum_univ_eq_sum_initCategory_add_lastCategory {n : ℕ} {m : Fin n → ℕ}
    {M : Type*} [AddCommMonoid M] (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n)
    (f : Fin (m k) → M) :
    ∑ l : Fin (m k), f l =
      (∑ l : Fin (m k - 1), f (initCategory l)) + f (lastCategory p k) := by
  classical
  let s : Finset (Fin (m k)) := Finset.univ.map ⟨initCategory, initCategory_injective⟩
  have hmem : ∀ x : Fin (m k), x ∈ insert (lastCategory p k) s := by
    intro x
    by_cases hx : (x : ℕ) = m k - 1
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      ext
      simpa using hx
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      have hlt : (x : ℕ) < m k - 1 := by
        have hpos := category_pos p k
        omega
      refine Finset.mem_map.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, ?_⟩
      ext
      simp
  have huniv : (Finset.univ : Finset (Fin (m k))) = insert (lastCategory p k) s := by
    ext x
    simp [hmem x]
  have hnotmem : lastCategory p k ∉ s := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨l, -, hl⟩
    exact initCategory_ne_lastCategory p k l hl
  rw [huniv, Finset.sum_insert hnotmem, Finset.sum_map, add_comm]
  rfl

/-! ### 2. Full-Path, One-Time, Two-Time, and Conditional Simplices -/

/-- The one-time marginal probability simplex at time `k`, obtained by pushing `p` forward along
evaluation at `k`. -/
def oneTimeProb {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) :
    StdSimplex ℝ≥0 (Fin (m k)) :=
  p.map (fun w ↦ w k)

/-- Unapplied defining equation for `oneTimeProb`. -/
theorem oneTimeProb_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) :
    oneTimeProb p k = p.map (fun w ↦ w k) :=
  (rfl)

/-- The one-time probability of category `l` at time `k` is the sum of full-path probabilities over
all trajectories passing through `l` at time `k`. -/
theorem oneTimeProb_weights {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k : Fin n) (l : Fin (m k)) :
    (oneTimeProb p k).weights l = ∑ w with w k = l, p.weights w :=
  StdSimplex.weights_map_apply (fun w : FullPath m ↦ w k) p l

/-- The one-time probabilities at any time `k` sum to `1`. -/
theorem sum_oneTimeProb_weights {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k : Fin n) :
    ∑ l : Fin (m k), (oneTimeProb p k).weights l = 1 :=
  (oneTimeProb p k).total_of_fintype

/-- The two-time joint marginal probability simplex at times `k` and `k'`, obtained by pushing `p`
forward along `w ↦ (w k, w k')`. -/
def twoTimeProb {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) :
    StdSimplex ℝ≥0 (Fin (m k) × Fin (m k')) :=
  p.map (fun w ↦ (w k, w k'))

/-- Unapplied defining equation for `twoTimeProb`. -/
theorem twoTimeProb_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) :
    twoTimeProb p k k' = p.map (fun w ↦ (w k, w k')) :=
  (rfl)

/-- The two-time joint probability of categories `(l, l')` at times `(k, k')` is the sum of
full-path probabilities over trajectories visiting `l` at `k` and `l'` at `k'`. -/
theorem twoTimeProb_weights {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    (twoTimeProb p k k').weights (l, l') = ∑ w with w k = l ∧ w k' = l', p.weights w := by
  rw [twoTimeProb]
  simpa only [Prod.mk.injEq] using
    StdSimplex.weights_map_apply (fun w : FullPath m ↦ (w k, w k')) p (l, l')

/-- Summing two-time probabilities over the second category recovers the first one-time
marginal. -/
@[simp]
theorem sum_snd_twoTimeProb_weights {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (l : Fin (m k)) :
    ∑ l' : Fin (m k'), (twoTimeProb p k k').weights (l, l') = (oneTimeProb p k).weights l := by
  simp_rw [twoTimeProb_weights, oneTimeProb_weights]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : FullPath m ↦ w k')
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  simp

/-- Summing two-time probabilities over the first category recovers the second one-time
marginal. -/
@[simp]
theorem sum_fst_twoTimeProb_weights {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (l' : Fin (m k')) :
    ∑ l : Fin (m k), (twoTimeProb p k k').weights (l, l') = (oneTimeProb p k').weights l' := by
  simp_rw [twoTimeProb_weights, oneTimeProb_weights]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : FullPath m ↦ w k)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  simp [and_comm]

/-- Swapping the order of the two time indices swaps the category pair in `twoTimeProb`. -/
theorem twoTimeProb_weights_swap {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    (twoTimeProb p k k').weights (l, l') = (twoTimeProb p k' k).weights (l', l) := by
  simp_rw [twoTimeProb_weights]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  simp [and_comm]

/-- Each two-time probability is bounded above by its first one-time marginal probability. -/
theorem twoTimeProb_weights_le_left {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    (twoTimeProb p k k').weights (l, l') ≤ (oneTimeProb p k).weights l := by
  rw [← sum_snd_twoTimeProb_weights p k k' l]
  exact Finset.single_le_sum (f := fun j ↦ (twoTimeProb p k k').weights (l, j))
    (fun _ _ ↦ zero_le) (Finset.mem_univ l')

/-- Each two-time probability is bounded above by its second one-time marginal probability. -/
theorem twoTimeProb_weights_le_right {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    (twoTimeProb p k k').weights (l, l') ≤ (oneTimeProb p k').weights l' := by
  rw [← sum_fst_twoTimeProb_weights p k k' l']
  exact Finset.single_le_sum (f := fun j ↦ (twoTimeProb p k k').weights (j, l'))
    (fun _ _ ↦ zero_le) (Finset.mem_univ l)

/-- Inclusion-exclusion Fréchet bound relating one-time and two-time marginal probabilities. -/
theorem oneTimeProb_add_le_one_add_twoTimeProb {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    (oneTimeProb p k).weights l + (oneTimeProb p k').weights l' ≤
      1 + (twoTimeProb p k k').weights (l, l') := by
  classical
  let A : Finset (FullPath m) := Finset.univ.filter fun w ↦ w k = l
  let B : Finset (FullPath m) := Finset.univ.filter fun w ↦ w k' = l'
  have hAB : A ∩ B = Finset.univ.filter fun w ↦ w k = l ∧ w k' = l' := by
    ext w
    simp [A, B]
  rw [oneTimeProb_weights, oneTimeProb_weights, twoTimeProb_weights, ← hAB,
    ← Finset.sum_union_inter]
  refine add_le_add_left ?_ _
  calc
    ∑ w ∈ A ∪ B, p.weights w ≤ ∑ w : FullPath m, p.weights w :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
    _ = 1 := p.total_of_fintype

/-- The conditional transition probability of belonging to category `l'` at time `k'` given
category `l` at time `k` (taking value `0` by `ℝ≥0` division when `(oneTimeProb p k).weights l`
is zero). -/
def condPathProb {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) : ℝ≥0 :=
  (twoTimeProb p k k').weights (l, l') / (oneTimeProb p k).weights l

/-- Defining equation for `condPathProb`. -/
theorem condPathProb_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    condPathProb p k k' l l' =
      (twoTimeProb p k k').weights (l, l') / (oneTimeProb p k).weights l :=
  (rfl)

/-- Conditional transition simplex on `Fin (m k')` given category `l` at time `k`, with weights
`condPathProb p k k' l` when `(oneTimeProb p k).weights l ≠ 0` and fallback `oneTimeProb p k'` on
null-probability conditioning categories (where `Q_l^{(k)} = 0` almost surely). -/
def condTransitionSimplex {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (l : Fin (m k)) : StdSimplex ℝ≥0 (Fin (m k')) := by
  classical
  exact if h : (oneTimeProb p k).weights l = 0 then
    oneTimeProb p k'
  else
    { weights := Finsupp.equivFunOnFinite.symm (condPathProb p k k' l)
      nonneg := fun _ ↦ zero_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, condPathProb]
        rw [← Finset.sum_div, sum_snd_twoTimeProb_weights, div_self h] }

/-- When category `l` at time `k` has positive probability, `condTransitionSimplex` has weights
`condPathProb p k k' l`. -/
theorem condTransitionSimplex_weights_of_ne_zero {n : ℕ} {m : Fin n → ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} {l : Fin (m k)}
    (h : (oneTimeProb p k).weights l ≠ 0) (l' : Fin (m k')) :
    (condTransitionSimplex p k k' l).weights l' = condPathProb p k k' l l' := by
  simp [condTransitionSimplex, h]

/-- When category `l` at time `k` has zero probability, `condTransitionSimplex` equals the fallback
simplex `oneTimeProb p k'`. -/
theorem condTransitionSimplex_of_eq_zero {n : ℕ} {m : Fin n → ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {k k' : Fin n} {l : Fin (m k)}
    (h : (oneTimeProb p k).weights l = 0) :
    condTransitionSimplex p k k' l = oneTimeProb p k' := by
  simp [condTransitionSimplex, h]

/-- Multiplying the conditional transition simplex weight by the conditioning one-time marginal
recovers the two-time joint probability unconditionally, including when the marginal vanishes. -/
@[simp]
theorem condTransitionSimplex_weights_mul_oneTimeProb {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    (condTransitionSimplex p k k' l).weights l' * (oneTimeProb p k).weights l =
      (twoTimeProb p k k').weights (l, l') := by
  by_cases h : (oneTimeProb p k).weights l = 0
  · have htwo : (twoTimeProb p k k').weights (l, l') = 0 :=
      le_antisymm (h ▸ twoTimeProb_weights_le_left p k k' l l') zero_le
    simp [h, htwo]
  · rw [condTransitionSimplex_weights_of_ne_zero h, condPathProb, div_mul_cancel₀ _ h]

/-! ### 3. ECM Distribution and Full-Path Multinomial Marginalization -/

/-- The ECM arrangement count vector recording, at each `i = ⟨k, l⟩`, how many of the `N`
trajectories belong to category `l` at time `k`. -/
def ecmCountOfTraj {n N : ℕ} {m : Fin n → ℕ} (y : Fin N → FullPath m) : ECMIndex m → ℕ :=
  fun i ↦ (Finset.univ.filter fun j : Fin N ↦ y j i.1 = i.2).card

/-- Evaluation of `ecmCountOfTraj` at `i = ⟨k, l⟩`. -/
@[simp]
theorem ecmCountOfTraj_apply {n N : ℕ} {m : Fin n → ℕ} (y : Fin N → FullPath m)
    (i : ECMIndex m) :
    ecmCountOfTraj y i = (Finset.univ.filter fun j : Fin N ↦ y j i.1 = i.2).card :=
  (rfl)

/-- Unapplied defining equation for `ecmCountOfTraj`. -/
theorem ecmCountOfTraj_def {n N : ℕ} {m : Fin n → ℕ} (y : Fin N → FullPath m) :
    ecmCountOfTraj y = fun i ↦ (Finset.univ.filter fun j : Fin N ↦ y j i.1 = i.2).card :=
  (rfl)

/-- Counting categories across trajectories is measurable. -/
@[fun_prop]
theorem measurable_ecmCountOfTraj {n N : ℕ} {m : Fin n → ℕ} :
    Measurable (ecmCountOfTraj (n := n) (N := N) (m := m)) :=
  measurable_of_countable _

/-- Marginalization map summing a full-path count array `x : FullPath m → ℕ` over all trajectories
passing through category `i.2` at time `i.1`. -/
def pathCountMarginal {n : ℕ} {m : Fin n → ℕ} (x : FullPath m → ℕ) : ECMIndex m → ℕ :=
  fun i ↦ ∑ w with w i.1 = i.2, x w

/-- Evaluation of `pathCountMarginal` at `i`. -/
@[simp]
theorem pathCountMarginal_apply {n : ℕ} {m : Fin n → ℕ} (x : FullPath m → ℕ) (i : ECMIndex m) :
    pathCountMarginal x i = ∑ w with w i.1 = i.2, x w :=
  (rfl)

/-- Unapplied defining equation for `pathCountMarginal`. -/
theorem pathCountMarginal_def {n : ℕ} {m : Fin n → ℕ} (x : FullPath m → ℕ) :
    pathCountMarginal x = fun i ↦ ∑ w with w i.1 = i.2, x w :=
  (rfl)

/-- Marginalizing full-path counts to time-category counts is measurable. -/
@[fun_prop]
theorem measurable_pathCountMarginal {n : ℕ} {m : Fin n → ℕ} :
    Measurable (pathCountMarginal (n := n) (m := m)) :=
  Measurable.of_eval fun _ ↦ Finset.measurable_sum _ fun w _ ↦ measurable_pi_apply w

private theorem pathCountMarginal_card_filter {n : ℕ} {m : Fin n → ℕ} {J : Type*}
    (s : Finset J) (y : J → FullPath m) (i : ECMIndex m) :
    pathCountMarginal (fun w ↦ (s.filter fun j ↦ y j = w).card) i =
      (s.filter fun j ↦ y j i.1 = i.2).card := by
  classical
  simp only [pathCountMarginal_apply]
  let t : Finset (FullPath m) := Finset.univ.filter fun w ↦ w i.1 = i.2
  have hbij : (s.filter fun j ↦ y j i.1 = i.2) =
      t.biUnion (fun w ↦ s.filter fun j ↦ y j = w) := by
    ext j
    simp [t, and_comm]
  rw [hbij, Finset.card_biUnion]
  intro w₁ _ w₂ _ hne
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne ?_
  rw [← (Finset.mem_filter.mp hj₁).2, ← (Finset.mem_filter.mp hj₂).2]

/-- The evolving categories multinomial (ECM) distribution for `N` independent individuals following
full-path simplex `p`. -/
def ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) :
    Measure (ECMIndex m → ℕ) :=
  (Measure.pi fun _ : Fin N ↦ categoricalMeasure p).map ecmCountOfTraj

/-- Defining equation for `ecmMeasure`. -/
theorem ecmMeasure_def {n : ℕ} {m : Fin n → ℕ} (N : ℕ) (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmMeasure N p = (Measure.pi fun _ : Fin N ↦ categoricalMeasure p).map ecmCountOfTraj :=
  (rfl)

/-- Every ECM measure is a probability measure. -/
instance isProbabilityMeasure_ecmMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    IsProbabilityMeasure (ecmMeasure N p) :=
  isProbabilityMeasure_iff.mpr <| by
    rw [ecmMeasure, Measure.map_apply measurable_ecmCountOfTraj .univ, Set.preimage_univ,
      measure_univ]

/-- The ECM distribution equals the pushforward of the full-path multinomial distribution along
`pathCountMarginal`. -/
theorem ecmMeasure_eq_map_multinomialMeasure {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmMeasure N p = (multinomialMeasure N p).map pathCountMarginal := by
  have hmult : multinomialMeasure N p =
      (Measure.pi fun _ : Fin N ↦ categoricalMeasure p).map
        (fun y w ↦ (Finset.univ.filter fun j : Fin N ↦ y j = w).card) := by
    simp
  rw [hmult, Measure.map_map measurable_pathCountMarginal (measurable_of_countable _), ecmMeasure]
  congr 1
  funext y
  ext i
  exact (pathCountMarginal_card_filter Finset.univ y i).symm

/-- With zero individuals, the ECM distribution is the point mass at the zero arrangement. -/
@[simp]
theorem ecmMeasure_zero {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmMeasure 0 p = Measure.dirac 0 := by
  rw [ecmMeasure_eq_map_multinomialMeasure, multinomialMeasure_zero,
    Measure.map_dirac' measurable_pathCountMarginal]
  congr 1
  ext i
  simp

/-- Counting `N` independent trajectories with common categorical law `p` yields
`ecmMeasure N p`. -/
theorem hasLaw_ecmCountOfTraj {n N : ℕ} {m : Fin n → ℕ} {p : StdSimplex ℝ≥0 (FullPath m)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin N → Ω → FullPath m}
    (hind : iIndepFun Y P) (hY : ∀ j, HasLaw (Y j) (categoricalMeasure p) P) :
    HasLaw (fun ω ↦ ecmCountOfTraj (fun j ↦ Y j ω)) (ecmMeasure N p) P := by
  have hmult := hind.hasLaw_card_filter_multinomialMeasure hY (Finset.univ : Finset (Fin N))
  rw [Finset.card_univ, Fintype.card_fin] at hmult
  have hcomp := (HasLaw.mk measurable_pathCountMarginal.aemeasurable rfl).comp hmult
  rw [← ecmMeasure_eq_map_multinomialMeasure] at hcomp
  convert hcomp using 1
  funext ω
  ext i
  exact (pathCountMarginal_card_filter Finset.univ (fun j ↦ Y j ω) i).symm

/-- Under `ecmMeasure N p`, the category counts at any fixed time `k` sum to `N` with probability
one. -/
theorem ecmMeasure_sum_timeSlice {n : ℕ} {m : Fin n → ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (FullPath m)) (k : Fin n) :
    ecmMeasure N p {q | ∑ l : Fin (m k), q ⟨k, l⟩ = N} = 1 := by
  have hmeas : MeasurableSet {q : ECMIndex m → ℕ | ∑ l : Fin (m k), q ⟨k, l⟩ = N} :=
    measurableSet_eq_fun
      (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply (⟨k, l⟩ : ECMIndex m))
      measurable_const
  rw [ecmMeasure_eq_map_multinomialMeasure, Measure.map_apply measurable_pathCountMarginal hmeas]
  have hpre : pathCountMarginal ⁻¹' {q : ECMIndex m → ℕ | ∑ l : Fin (m k), q ⟨k, l⟩ = N} =
      {x : FullPath m → ℕ | ∑ w, x w = N} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, pathCountMarginal_apply]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun w : FullPath m ↦ w k)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpre]
  exact multinomialMeasure_sum_eq N p

/-- Any arrangement `q` with positive singleton mass under `ecmMeasure N p` has total count `N` at
every time step `k`. -/
theorem sum_timeSlice_of_ecmMeasure_singleton_ne_zero {n N : ℕ} {m : Fin n → ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {q : ECMIndex m → ℕ}
    (hq : ecmMeasure N p {q} ≠ 0) (k : Fin n) :
    ∑ l : Fin (m k), q ⟨k, l⟩ = N := by
  by_contra hne
  apply hq
  have hmeas : MeasurableSet {q' : ECMIndex m → ℕ | ∑ l : Fin (m k), q' ⟨k, l⟩ = N} :=
    measurableSet_eq_fun
      (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply (⟨k, l⟩ : ECMIndex m))
      measurable_const
  have hcompl : ecmMeasure N p {q' : ECMIndex m → ℕ | ∑ l : Fin (m k), q' ⟨k, l⟩ = N}ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hmeas]
    exact ecmMeasure_sum_timeSlice N p k
  exact measure_mono_null (Set.singleton_subset_iff.mpr hne) hcompl

/-! ### 4. Sum-of-Independent-Multinomials Kernel and ECM-Poisson Distribution -/

/-- Distribution of the sum of `m k` independent multinomial vectors on `Fin (m k')` with trial
counts `q l` and transition probability simplices `condTransitionSimplex p k k' l`. -/
def sumIndepMultinomial {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (q : Fin (m k) → ℕ) : Measure (Fin (m k') → ℕ) :=
  (Measure.pi fun l : Fin (m k) ↦ multinomialMeasure (q l) (condTransitionSimplex p k k' l)).map
    (fun z ↦ ∑ l : Fin (m k), z l)

/-- Defining equation for `sumIndepMultinomial`. -/
theorem sumIndepMultinomial_def {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) (q : Fin (m k) → ℕ) :
    sumIndepMultinomial p k k' q =
      (Measure.pi fun l : Fin (m k) ↦
        multinomialMeasure (q l) (condTransitionSimplex p k k' l)).map
        (fun z ↦ ∑ l : Fin (m k), z l) :=
  (rfl)

/-- Every `sumIndepMultinomial` distribution is a probability measure. -/
instance isProbabilityMeasure_sumIndepMultinomial {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) (q : Fin (m k) → ℕ) :
    IsProbabilityMeasure (sumIndepMultinomial p k k' q) := by
  have (l : Fin (m k)) :
      IsProbabilityMeasure (multinomialMeasure (q l) (condTransitionSimplex p k k' l)) :=
    isProbabilityMeasure_multinomialMeasure _ _
  refine isProbabilityMeasure_iff.mpr ?_
  rw [sumIndepMultinomial,
    Measure.map_apply (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l) .univ,
    Set.preimage_univ, measure_univ]

/-- Markov kernel from `Fin (m k) → ℕ` to `Fin (m k') → ℕ` sending a conditioning count vector `q`
to `sumIndepMultinomial p k k' q`. -/
def sumIndepMultinomialKernel {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m))
    (k k' : Fin n) : Kernel (Fin (m k) → ℕ) (Fin (m k') → ℕ) :=
  Kernel.ofFunOfCountable (sumIndepMultinomial p k k')

/-- Evaluation of `sumIndepMultinomialKernel` at `q`. -/
@[simp]
theorem sumIndepMultinomialKernel_apply {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) (q : Fin (m k) → ℕ) :
    sumIndepMultinomialKernel p k k' q = sumIndepMultinomial p k k' q :=
  (rfl)

/-- Defining equation for `sumIndepMultinomialKernel`. -/
theorem sumIndepMultinomialKernel_def {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) :
    sumIndepMultinomialKernel p k k' = Kernel.ofFunOfCountable (sumIndepMultinomial p k k') :=
  (rfl)

/-- `sumIndepMultinomialKernel` is a Markov kernel. -/
instance isMarkovKernel_sumIndepMultinomialKernel {n : ℕ} {m : Fin n → ℕ}
    (p : StdSimplex ℝ≥0 (FullPath m)) (k k' : Fin n) :
    IsMarkovKernel (sumIndepMultinomialKernel p k k') :=
  ⟨fun q ↦ by rw [sumIndepMultinomialKernel_apply]; infer_instance⟩

/-- The ECM-Poisson distribution with Poisson size rate `lam` and full-path probability simplex `p`,
defined as the `poissonMeasure lam` mixture of `ecmMeasure N p`. -/
def ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0) (p : StdSimplex ℝ≥0 (FullPath m)) :
    Measure (ECMIndex m → ℕ) :=
  (poissonMeasure lam).bind (fun N ↦ ecmMeasure N p)

/-- Defining equation for `ecmPoissonMeasure`. -/
theorem ecmPoissonMeasure_def {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmPoissonMeasure lam p = (poissonMeasure lam).bind (fun N ↦ ecmMeasure N p) :=
  (rfl)

/-- Every ECM-Poisson measure is a probability measure. -/
instance isProbabilityMeasure_ecmPoissonMeasure {n : ℕ} {m : Fin n → ℕ} (lam : ℝ≥0)
    (p : StdSimplex ℝ≥0 (FullPath m)) :
    IsProbabilityMeasure (ecmPoissonMeasure lam p) := by
  have hmarkov : IsMarkovKernel (Kernel.ofFunOfCountable fun N ↦ ecmMeasure N p) :=
    ⟨fun N ↦ isProbabilityMeasure_ecmMeasure N p⟩
  change IsProbabilityMeasure (Kernel.ofFunOfCountable (fun N ↦ ecmMeasure N p) ∘ₘ
    poissonMeasure lam)
  infer_instance

/-- At zero Poisson rate, `ecmPoissonMeasure 0 p` is the Dirac measure at `0`. -/
@[simp]
theorem ecmPoissonMeasure_zero {n : ℕ} {m : Fin n → ℕ} (p : StdSimplex ℝ≥0 (FullPath m)) :
    ecmPoissonMeasure 0 p = Measure.dirac 0 := by
  rw [ecmPoissonMeasure_def, TauCeti.Probability.poissonMeasure_zero,
    Measure.dirac_bind (measurable_of_countable _), ecmMeasure_zero]

/-- Counting an i.i.d. sequence of trajectories with law `categoricalMeasure p` up to an independent
`poissonMeasure lam` random sample size `N` yields `ecmPoissonMeasure lam p`. -/
theorem hasLaw_ecmPoisson_of_poisson_size {n : ℕ} {m : Fin n → ℕ}
    {lam : ℝ≥0} {p : StdSimplex ℝ≥0 (FullPath m)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → FullPath m} {N : Ω → ℕ}
    (hind : iIndepFun Y P) (hY : ∀ j, HasLaw (Y j) (categoricalMeasure p) P)
    (hN : HasLaw N (poissonMeasure lam) P) (hNY : IndepFun N (fun ω j ↦ Y j ω) P) :
    HasLaw (fun ω i ↦ ((Finset.range (N ω)).filter fun j ↦ Y j ω i.1 = i.2).card)
      (ecmPoissonMeasure lam p) P := by
  have hmult := hind.hasLaw_card_filter_bind_multinomialMeasure hY hN hNY
  have hcomp := (HasLaw.mk measurable_pathCountMarginal.aemeasurable rfl).comp hmult
  have hbind : ((poissonMeasure lam).bind fun c ↦ multinomialMeasure c p).map pathCountMarginal =
      ecmPoissonMeasure lam p := by
    rw [Measure.map_bind (measurable_of_countable _).aemeasurable
      measurable_pathCountMarginal.aemeasurable, ecmPoissonMeasure_def]
    congr 1
    funext c
    exact (ecmMeasure_eq_map_multinomialMeasure c p).symm
  rw [hbind] at hcomp
  convert hcomp using 1
  funext ω
  ext i
  exact (pathCountMarginal_card_filter (Finset.range (N ω)) (fun j ↦ Y j ω) i).symm

/-- If `N` has law `poissonMeasure lam` and the regular conditional distribution of `Q` given `N`
agrees almost everywhere with `c ↦ ecmMeasure c p`, then `Q` has law `ecmPoissonMeasure lam p`. -/
theorem hasLaw_ecmPoisson_of_condDistrib {n : ℕ} {m : Fin n → ℕ}
    {lam : ℝ≥0} {p : StdSimplex ℝ≥0 (FullPath m)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {N : Ω → ℕ} {Q : Ω → ECMIndex m → ℕ}
    (hN : HasLaw N (poissonMeasure lam) P) (hQ : AEMeasurable Q P)
    (hcond : condDistrib Q N P =ᵐ[P.map N] Kernel.ofFunOfCountable (fun c ↦ ecmMeasure c p)) :
    HasLaw Q (ecmPoissonMeasure lam p) P where
  aemeasurable := hQ
  map_eq := by
    rw [← condDistrib_comp_map hN.aemeasurable hQ, Measure.comp_congr hcond, hN.map_eq]
    rfl

/-! ### 5. Characteristic-Function and Fourier Uniqueness on Discrete Count Spaces -/

/-- Pushforward along `multinomialToEuclidean` is injective on measures over finite-index count
spaces. -/
theorem eq_of_map_multinomialToEuclidean_eq {ι : Type*} [Finite ι]
    {μ ν : Measure (ι → ℕ)}
    (h : μ.map multinomialToEuclidean = ν.map multinomialToEuclidean) :
    μ = ν :=
  (measurableEmbedding_multinomialToEuclidean (ι := ι)).map_injective h

/-- Two finite measures on `ι → ℕ` are equal whenever their Euclidean pushforwards have identical
characteristic functions. -/
theorem eq_of_charFun_multinomialToEuclidean {ι : Type*} [Fintype ι]
    {μ ν : Measure (ι → ℕ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : charFun (μ.map multinomialToEuclidean) = charFun (ν.map multinomialToEuclidean)) :
    μ = ν :=
  eq_of_map_multinomialToEuclidean_eq (Measure.ext_of_charFun h)

private theorem integral_torus_exp_sub {d : ℕ} (q q₀ : Fin d → ℕ) :
    ∫ η : Fin d → ℝ,
      Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * ((q l : ℂ) - (q₀ l : ℂ)))
      ∂Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ioc (-Real.pi) Real.pi)) =
      if q = q₀ then (2 * (Real.pi : ℂ)) ^ d else 0 := by
  let f : Fin d → ℝ → ℂ := fun l t ↦
    Complex.exp ((((q l : ℤ) - (q₀ l : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I)
  have hrewrite : ∀ η : Fin d → ℝ,
      Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * ((q l : ℂ) - (q₀ l : ℂ))) =
        ∏ l : Fin d, f l (η l) := by
    intro η
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp only [f]
    push_cast
    ring_nf
  simp_rw [hrewrite]
  rw [integral_fintype_prod_eq_prod f]
  have h1d : ∀ l : Fin d,
      (∫ t : ℝ, f l t ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi)) =
        if q l = q₀ l then 2 * (Real.pi : ℂ) else 0 := by
    intro l
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hint := TauCeti.integral_cexp_intCast_mul_mul_I ((q l : ℤ) - (q₀ l : ℤ))
    rw [intervalIntegral.integral_of_le hle] at hint
    have hiff : ((q l : ℤ) - (q₀ l : ℤ) = 0) ↔ q l = q₀ l := by omega
    simpa only [f, hiff] using hint
  simp_rw [h1d]
  by_cases hqq : q = q₀
  · subst hqq
    simp
  · simp only [hqq, ↓reduceIte]
    have hex : ∃ l : Fin d, q l ≠ q₀ l := by
      by_contra hall
      push Not at hall
      exact hqq (funext hall)
    rcases hex with ⟨l, hl⟩
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

private theorem integral_torus_tsum_exp {d : ℕ} {c : (Fin d → ℕ) → ℂ}
    (hc : Summable fun q ↦ ‖c q‖) (q₀ : Fin d → ℕ) :
    ∫ η : Fin d → ℝ,
      (∑' q, c q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ))) *
        Complex.exp (-Complex.I * ∑ l : Fin d, (η l : ℂ) * (q₀ l : ℂ))
      ∂Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ioc (-Real.pi) Real.pi)) =
      c q₀ * (2 * (Real.pi : ℂ)) ^ d := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ μ₁
  let F : (Fin d → ℕ) → (Fin d → ℝ) → ℂ := fun q η ↦
    c q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * ((q l : ℂ) - (q₀ l : ℂ)))
  have hpoint : ∀ η : Fin d → ℝ,
      (∑' q, c q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ))) *
        Complex.exp (-Complex.I * ∑ l : Fin d, (η l : ℂ) * (q₀ l : ℂ)) =
        ∑' q, F q η := by
    intro η
    rw [← tsum_mul_right]
    congr 1
    funext q
    simp only [F, mul_assoc, ← Complex.exp_add]
    congr 2
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hnorm : ∀ q η, ‖F q η‖ = ‖c q‖ := by
    intro q η
    have hreal : Complex.I * (∑ l : Fin d, (η l : ℂ) * ((q l : ℂ) - (q₀ l : ℂ))) =
        ((∑ l : Fin d, η l * ((q l : ℝ) - (q₀ l : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, hreal, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_int : ∀ q, Integrable (F q) ν := by
    intro q
    have hcont : Continuous (F q) := by fun_prop
    refine (integrable_const ‖c q‖).mono' hcont.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun η ↦ (hnorm q η).le
  have hF_sum : Summable fun q ↦ ∫ η, ‖F q η‖ ∂ν := by
    simp_rw [hnorm, integral_const, smul_eq_mul]
    exact hc.mul_left _
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ q, ∫ η, F q η ∂ν = if q = q₀ then c q * (2 * (Real.pi : ℂ)) ^ d else 0 := by
    intro q
    simp only [F, integral_const_mul, ν, μ₁, integral_torus_exp_sub q q₀, mul_ite, mul_zero]
  simp_rw [hterm, tsum_ite_eq]

/-- Uniqueness of absolutely summable multi-dimensional Fourier series coefficients indexed by
`Fin d → ℕ`. -/
theorem eq_of_tsum_exp_mul_eq {d : ℕ} {a b : (Fin d → ℕ) → ℂ}
    (ha : Summable fun q ↦ ‖a q‖) (hb : Summable fun q ↦ ‖b q‖)
    (h : ∀ η : Fin d → ℝ,
      (∑' q, a q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ))) =
        ∑' q, b q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ))) :
    a = b := by
  funext q₀
  have hint :
      a q₀ * (2 * (Real.pi : ℂ)) ^ d = b q₀ * (2 * (Real.pi : ℂ)) ^ d := by
    rw [← integral_torus_tsum_exp ha q₀, ← integral_torus_tsum_exp hb q₀]
    congr 1
    funext η
    rw [h η]
  have hpi : (2 * (Real.pi : ℂ)) ^ d ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact mul_right_cancel₀ hpi hint

/-- Uniqueness of finite trigonometric polynomial coefficients indexed by
`s : Finset (Fin d → ℕ)`. -/
theorem eq_of_sum_exp_mul_eq {d : ℕ} (s : Finset (Fin d → ℕ)) {a b : (Fin d → ℕ) → ℂ}
    (h : ∀ η : Fin d → ℝ,
      (∑ q ∈ s, a q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ))) =
        ∑ q ∈ s, b q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ)))
    {q₀ : Fin d → ℕ} (hq₀ : q₀ ∈ s) :
    a q₀ = b q₀ := by
  classical
  let a' : (Fin d → ℕ) → ℂ := fun q ↦ if q ∈ s then a q else 0
  let b' : (Fin d → ℕ) → ℂ := fun q ↦ if q ∈ s then b q else 0
  have ha' : Summable fun q ↦ ‖a' q‖ :=
    summable_of_ne_finset_zero (s := s) fun q hq ↦ by simp [a', hq]
  have hb' : Summable fun q ↦ ‖b' q‖ :=
    summable_of_ne_finset_zero (s := s) fun q hq ↦ by simp [b', hq]
  have htsum : ∀ η : Fin d → ℝ,
      (∑' q, a' q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ))) =
        ∑' q, b' q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ)) := by
    intro η
    have hsa : (∑' q, a' q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ))) =
        ∑ q ∈ s, a q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ)) := by
      rw [tsum_eq_sum (s := s) fun q hq ↦ by simp [a', hq]]
      exact Finset.sum_congr rfl fun q hq ↦ by simp [a', hq]
    have hsb : (∑' q, b' q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ))) =
        ∑ q ∈ s, b q * Complex.exp (Complex.I * ∑ l : Fin d, (η l : ℂ) * (q l : ℂ)) := by
      rw [tsum_eq_sum (s := s) fun q hq ↦ by simp [b', hq]]
      exact Finset.sum_congr rfl fun q hq ↦ by simp [b', hq]
    rw [hsa, hsb, h η]
  have hab := congr_fun (eq_of_tsum_exp_mul_eq ha' hb' htsum) q₀
  simpa [a', b', hq₀] using hab

end Papers.arxiv_2505_20151

end

end
