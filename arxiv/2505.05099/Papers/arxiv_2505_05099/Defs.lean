module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Balancing
   Client Participation in Federated Learning Using AoI", arXiv:2505.05099 (v1),
   https://arxiv.org/abs/2505.05099. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for AoI-Based Client Participation in Federated Learning

Core definitions and definitional APIs for arXiv:2505.05099v1 (*Balancing Client Participation
in Federated Learning Using AoI*, Alireza Javani and Zhiying Wang), formalized under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2505_05099.aoiNext`, `Papers.arxiv_2505_05099.aoiNextIndicator`,
  `Papers.arxiv_2505_05099.aoiSeq`: Age-of-Information (AoI) recurrence and trajectory.
- `Papers.arxiv_2505_05099.aoiTransitionMatrix`, `Papers.arxiv_2505_05099.aoiStationaryDist`,
  `Papers.arxiv_2505_05099.aoiAvgSelectionProb`,
  `Papers.arxiv_2505_05099.IsStrictMonoMarkovPolicy`: the `(m' + 1)`-state Markov chain for
  age-based selection, its stationary distribution, its steady-state selection probability, and
  monotonically increasing non-optimal Markov policies.
- `Papers.arxiv_2505_05099.optMarkovProbsCase1`,
  `Papers.arxiv_2505_05099.optMarkovProbsCase2`,
  `Papers.arxiv_2505_05099.optMarkovMinVarCase1`,
  `Papers.arxiv_2505_05099.optMarkovMinVarCase2`:
  optimal transition probabilities and minimum load-metric variances.
- `Papers.arxiv_2505_05099.shiftedGeomMeasure`, `Papers.arxiv_2505_05099.aoiReturnTimeMass`:
  shifted geometric inter-selection law and Markov AoI return-time distribution on `ℕ`.
- `Papers.arxiv_2505_05099.dataSizeWeights`, `Papers.arxiv_2505_05099.globalLoss`,
  `Papers.arxiv_2505_05099.globalGrad`, `Papers.arxiv_2505_05099.globalAggregate`,
  `Papers.arxiv_2505_05099.localAvgGrad`, `Papers.arxiv_2505_05099.localModelUpdate`,
  `Papers.arxiv_2505_05099.localSgdStep`: federated objective, aggregation, and `K`-epoch
  local SGD updates.
- `Papers.arxiv_2505_05099.localGlobalGap`, `Papers.arxiv_2505_05099.selectionSkew`,
  `Papers.arxiv_2505_05099.weightSecondMoment`,
  `Papers.arxiv_2505_05099.totalWeightVariance`,
  `Papers.arxiv_2505_05099.gammaConst`, `Papers.arxiv_2505_05099.decayStepsize`,
  `Papers.arxiv_2505_05099.convergeBound`: heterogeneity gap, selection skew, weight variance,
  stepsize schedule, and convergence upper bound.
- `Papers.arxiv_2505_05099.randomPolicyWeight`, `Papers.arxiv_2505_05099.probPolicyWeight`,
  `Papers.arxiv_2505_05099.markovPolicyWeight`: client aggregation weights for Policies 1–3.

## Source correspondence

Compiled `main.tex` (`arXiv:2505.05099v1`):
- System model, data-size objective (`main.tex:165`), AoI recurrence (`main.tex:192-201`),
  Policies 1–3 (`\label{policy:random}`, `\label{policy:markov}`
  at `main.tex:216-236`), Markov diagram (`\label{markov}` at `238-265`), geometric load
  (`305-314`), steady-state equations (`325-332`), and `\label{thm:optimal_general}` (`337-360`).
- Federated learning setup (`main.tex:410-468`), `\label{eq:gamma}` (`436`), `\label{eq:sigma}`
  (`437`), `\label{eq:global}` (`445`), `\label{eq:K_epochs}` (`459`), `\label{eq:local}` (`465`),
  `\label{def1}` (`518-544`), `\label{th1}` (`668-676`), `\label{eq:weight-datasize}` (`702`),
  and `\label{eq:weight-markov}` (`812`).

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies identified in Assumptions
2–4 (with respect to `\label{th1}`), and `\label{lem2}`.
-/

public section

namespace Papers.arxiv_2505_05099

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators RealInnerProductSpace

/-! ### Age of Information (AoI) Evolution and Markov Chain Model -/

/-- One-step Age of Information (AoI) transition: resets to `0` when selected (`selected = true`),
and increments to `a + 1` otherwise. -/
def aoiNext (a : ℕ) (selected : Bool) : ℕ :=
  if selected then 0 else a + 1

/-- Definitional equality for `aoiNext`. -/
theorem aoiNext_def (a : ℕ) (selected : Bool) :
    aoiNext a selected = if selected then 0 else a + 1 := by rfl

@[simp]
theorem aoiNext_true (a : ℕ) : aoiNext a true = 0 := by rfl

@[simp]
theorem aoiNext_false (a : ℕ) : aoiNext a false = a + 1 := by rfl

/-- Binary-indicator form `(a + 1) * (1 - s)` of `aoiNext` for `s ∈ {0, 1}`. -/
def aoiNextIndicator (a s : ℕ) : ℕ :=
  (a + 1) * (1 - s)

/-- Definitional equality for `aoiNextIndicator`. -/
theorem aoiNextIndicator_def (a s : ℕ) :
    aoiNextIndicator a s = (a + 1) * (1 - s) := by rfl

@[simp]
theorem aoiNextIndicator_zero (a : ℕ) : aoiNextIndicator a 0 = a + 1 := by
  simp [aoiNextIndicator]

@[simp]
theorem aoiNextIndicator_one (a : ℕ) : aoiNextIndicator a 1 = 0 := by
  simp [aoiNextIndicator]

@[simp]
theorem aoiNextIndicator_ite (a : ℕ) (selected : Bool) :
    aoiNextIndicator a (if selected then 1 else 0) = aoiNext a selected := by
  cases selected <;> simp [aoiNextIndicator, aoiNext]

/-- AoI sequence `A_i^{(t)}` initialized at `0` under binary selection sequence `sel : ℕ → Bool`. -/
def aoiSeq (sel : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => aoiNext (aoiSeq sel t) (sel t)

@[simp]
theorem aoiSeq_zero (sel : ℕ → Bool) : aoiSeq sel 0 = 0 := by rfl

@[simp]
theorem aoiSeq_succ (sel : ℕ → Bool) (t : ℕ) :
    aoiSeq sel (t + 1) = aoiNext (aoiSeq sel t) (sel t) := by rfl

/-- Real-valued algebraic form `A^{(t+1)} = (A^{(t)} + 1) * (1 - S^{(t)})` free of natural-number
truncated subtraction. -/
theorem aoiSeq_succ_real (sel : ℕ → Bool) (t : ℕ) :
    ((aoiSeq sel (t + 1) : ℕ) : ℝ) =
      ((aoiSeq sel t : ℝ) + 1) * (1 - if sel t then (1 : ℝ) else 0) := by
  cases h : sel t <;> simp [h]

/-- If a client is unselected during the first `k` rounds (`0, ..., k - 1`), its age at round `k`
equals `k`. -/
theorem aoiSeq_eq_of_forall_false {sel : ℕ → Bool} {k : ℕ}
    (h : ∀ t < k, sel t = false) :
    aoiSeq sel k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [aoiSeq_succ, ih (fun t ht ↦ h t (Nat.lt_succ_of_lt ht)),
      h k (Nat.lt_succ_self k), aoiNext_false]

/-- Peak-age and reset characterization: if a client is first selected at round `k` (`k + 1`
elapsed rounds), its peak age immediately before selection is `k` and its age at round `k + 1`
resets to `0`. -/
theorem aoiSeq_return_reset {sel : ℕ → Bool} {k : ℕ}
    (hfalse : ∀ t < k, sel t = false) (htrue : sel k = true) :
    aoiSeq sel k = k ∧ aoiSeq sel (k + 1) = 0 := by
  refine ⟨aoiSeq_eq_of_forall_false hfalse, ?_⟩
  rw [aoiSeq_succ, htrue, aoiNext_true]

/-- Transition matrix on `Fin (m' + 1)` for the `(m' + 1)`-state AoI Markov chain: from age `i`,
move to `0` with probability `p i`, and move to `i + 1` (if `i < m'`) or stay at `m'` (if
`i = m'`) with probability `1 - p i`. -/
def aoiTransitionMatrix (m' : ℕ) (p : Fin (m' + 1) → ℝ) :
    Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ :=
  Matrix.of fun i j ↦
    (if j.val = 0 then p i else 0) +
      (if (i.val < m' ∧ j.val = i.val + 1) ∨ (i.val = m' ∧ j.val = m') then 1 - p i else 0)

/-- Definitional equality for `aoiTransitionMatrix`. -/
theorem aoiTransitionMatrix_def (m' : ℕ) (p : Fin (m' + 1) → ℝ) :
    aoiTransitionMatrix m' p =
      Matrix.of fun i j ↦
        (if j.val = 0 then p i else 0) +
          (if (i.val < m' ∧ j.val = i.val + 1) ∨ (i.val = m' ∧ j.val = m')
            then 1 - p i else 0) := by rfl

@[simp]
theorem aoiTransitionMatrix_apply (m' : ℕ) (p : Fin (m' + 1) → ℝ) (i j : Fin (m' + 1)) :
    aoiTransitionMatrix m' p i j =
      (if j.val = 0 then p i else 0) +
        (if (i.val < m' ∧ j.val = i.val + 1) ∨ (i.val = m' ∧ j.val = m')
          then 1 - p i else 0) := by rfl

/-- Predicate characterizing a monotonically increasing age-based Markov selection policy with
`p_0 < p_1 < ... < p_{m'}` in `[0, 1]`. -/
def IsStrictMonoMarkovPolicy (m' : ℕ) (p : Fin (m' + 1) → ℝ) : Prop :=
  (∀ a, p a ∈ Set.Icc 0 1) ∧ StrictMono p

/-- Definitional equality for `IsStrictMonoMarkovPolicy`. -/
theorem isStrictMonoMarkovPolicy_def (m' : ℕ) (p : Fin (m' + 1) → ℝ) :
    IsStrictMonoMarkovPolicy m' p = ((∀ a, p a ∈ Set.Icc 0 1) ∧ StrictMono p) := by rfl

@[simp]
theorem isStrictMonoMarkovPolicy_iff {m' : ℕ} {p : Fin (m' + 1) → ℝ} :
    IsStrictMonoMarkovPolicy m' p ↔ (∀ a, p a ∈ Set.Icc 0 1) ∧ StrictMono p := Iff.rfl

/-- Survival probability `∏_{j < k} (1 - p_j)` of staying unselected through `k` consecutive
age states starting from age `0`. -/
def aoiSurvival (m' : ℕ) (p : Fin (m' + 1) → ℝ) (k : ℕ) : ℝ :=
  ∏ j : Fin (m' + 1), if j.val < k then 1 - p j else 1

/-- Definitional equality for `aoiSurvival`. -/
theorem aoiSurvival_def (m' : ℕ) (p : Fin (m' + 1) → ℝ) (k : ℕ) :
    aoiSurvival m' p k = ∏ j : Fin (m' + 1), if j.val < k then 1 - p j else 1 := by rfl

@[simp]
theorem aoiSurvival_zero (m' : ℕ) (p : Fin (m' + 1) → ℝ) :
    aoiSurvival m' p 0 = 1 := by
  simp [aoiSurvival]

/-- Step recurrence for `aoiSurvival` when `k ≤ m'`. -/
theorem aoiSurvival_succ (m' : ℕ) (p : Fin (m' + 1) → ℝ) {k : ℕ} (hk : k ≤ m') :
    aoiSurvival m' p (k + 1) = aoiSurvival m' p k * (1 - p ⟨k, Nat.lt_succ_of_le hk⟩) := by
  classical
  let kFin : Fin (m' + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  rw [aoiSurvival_def, aoiSurvival_def]
  calc
    ∏ j : Fin (m' + 1), (if j.val < k + 1 then 1 - p j else 1)
      = (if kFin.val < k + 1 then 1 - p kFin else 1) *
          ∏ j ∈ Finset.univ.erase kFin, (if j.val < k + 1 then 1 - p j else 1) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kFin)]
    _ = (1 - p kFin) *
          ∏ j ∈ Finset.univ.erase kFin, (if j.val < k then 1 - p j else 1) := by
          have hklt : kFin.val < k + 1 := Nat.lt_succ_self k
          simp only [hklt, ↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ kFin := (Finset.mem_erase.mp hj).1
          have hval : j.val ≠ k := fun h ↦ hne (Fin.ext h)
          have hiff : j.val < k + 1 ↔ j.val < k := by omega
          simp [hiff]
    _ = (1 - p kFin) *
          ((if kFin.val < k then 1 - p kFin else 1) *
            ∏ j ∈ Finset.univ.erase kFin, (if j.val < k then 1 - p j else 1)) := by
          have hknot : ¬ kFin.val < k := Nat.lt_irrefl k
          simp [hknot]
    _ = (∏ j : Fin (m' + 1), (if j.val < k then 1 - p j else 1)) * (1 - p kFin) := by
          let f : Fin (m' + 1) → ℝ := fun j ↦ if j.val < k then 1 - p j else 1
          rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ kFin), mul_comm]

/-- Unnormalized stationary weights for the `(m' + 1)`-state AoI Markov chain. -/
noncomputable def aoiStationaryUnnorm (m' : ℕ) (p : Fin (m' + 1) → ℝ)
    (a : Fin (m' + 1)) : ℝ :=
  if a.val < m' then aoiSurvival m' p a.val
  else (1 / p ⟨m', Nat.lt_succ_self m'⟩) * aoiSurvival m' p m'

/-- Definitional equality for `aoiStationaryUnnorm`. -/
theorem aoiStationaryUnnorm_def (m' : ℕ) (p : Fin (m' + 1) → ℝ) (a : Fin (m' + 1)) :
    aoiStationaryUnnorm m' p a =
      if a.val < m' then aoiSurvival m' p a.val
      else (1 / p ⟨m', Nat.lt_succ_self m'⟩) * aoiSurvival m' p m' := by rfl

/-- Normalization constant `∑ a, aoiStationaryUnnorm m' p a` for the AoI stationary distribution. -/
noncomputable def aoiNormConst (m' : ℕ) (p : Fin (m' + 1) → ℝ) : ℝ :=
  ∑ a : Fin (m' + 1), aoiStationaryUnnorm m' p a

/-- Definitional equality for `aoiNormConst`. -/
theorem aoiNormConst_def (m' : ℕ) (p : Fin (m' + 1) → ℝ) :
    aoiNormConst m' p = ∑ a : Fin (m' + 1), aoiStationaryUnnorm m' p a := by rfl

/-- Stationary distribution `π_a` of the `(m' + 1)`-state AoI Markov chain when `p_{m'} > 0`. -/
noncomputable def aoiStationaryDist (m' : ℕ) (p : Fin (m' + 1) → ℝ)
    (a : Fin (m' + 1)) : ℝ :=
  aoiStationaryUnnorm m' p a / aoiNormConst m' p

/-- Definitional equality for `aoiStationaryDist`. -/
theorem aoiStationaryDist_def (m' : ℕ) (p : Fin (m' + 1) → ℝ) (a : Fin (m' + 1)) :
    aoiStationaryDist m' p a = aoiStationaryUnnorm m' p a / aoiNormConst m' p := by rfl

/-- Steady-state average selection probability `∑_{a=0}^{m'} π_a p_a`. -/
def aoiAvgSelectionProb (m' : ℕ) (p π : Fin (m' + 1) → ℝ) : ℝ :=
  ∑ a : Fin (m' + 1), π a * p a

/-- Definitional equality for `aoiAvgSelectionProb`. -/
theorem aoiAvgSelectionProb_def (m' : ℕ) (p π : Fin (m' + 1) → ℝ) :
    aoiAvgSelectionProb m' p π = ∑ a : Fin (m' + 1), π a * p a := by rfl

/-- Shifted geometric distribution on `ℕ` supported on `{1, 2, ...}` with point mass
`r * (1 - r)^(x - 1)` for `x ≥ 1`. -/
noncomputable def shiftedGeomMeasure (r : unitInterval) : Measure ℕ :=
  (geometricMeasure r).map (· + 1)

/-- Definitional equality for `shiftedGeomMeasure`. -/
theorem shiftedGeomMeasure_def (r : unitInterval) :
    shiftedGeomMeasure r = (geometricMeasure r).map (· + 1) := by rfl

/-- Probability mass function on `ℕ` of the inter-selection return time `X ≥ 1` starting from
age `0` under transition probabilities `p : Fin (m' + 1) → ℝ`. -/
noncomputable def aoiReturnTimeMass (m' : ℕ) (p : Fin (m' + 1) → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      if h : k < m' then aoiSurvival m' p k * p ⟨k, Nat.lt_succ_of_lt h⟩
      else aoiSurvival m' p m' * (1 - p ⟨m', Nat.lt_succ_self m'⟩) ^ (k - m') *
        p ⟨m', Nat.lt_succ_self m'⟩

@[simp]
theorem aoiReturnTimeMass_zero (m' : ℕ) (p : Fin (m' + 1) → ℝ) :
    aoiReturnTimeMass m' p 0 = 0 := by rfl

/-- Positive-index evaluation formula for `aoiReturnTimeMass`. -/
theorem aoiReturnTimeMass_succ (m' : ℕ) (p : Fin (m' + 1) → ℝ) (k : ℕ) :
    aoiReturnTimeMass m' p (k + 1) =
      if h : k < m' then aoiSurvival m' p k * p ⟨k, Nat.lt_succ_of_lt h⟩
      else aoiSurvival m' p m' * (1 - p ⟨m', Nat.lt_succ_self m'⟩) ^ (k - m') *
        p ⟨m', Nat.lt_succ_self m'⟩ := by rfl

/-- Optimal age-based transition probabilities `[0, ..., 0, 1 / (n/m - m')]` when
`m' + 1 ≤ n / m`. -/
noncomputable def optMarkovProbsCase1 (n m m' : ℕ) (a : Fin (m' + 1)) : ℝ :=
  if a.val < m' then 0 else 1 / ((n : ℝ) / m - m')

/-- Definitional equality for `optMarkovProbsCase1`. -/
theorem optMarkovProbsCase1_def (n m m' : ℕ) (a : Fin (m' + 1)) :
    optMarkovProbsCase1 n m m' a =
      if a.val < m' then 0 else 1 / ((n : ℝ) / m - m') := by rfl

/-- Minimum load-metric variance `(n/m - m') * (n/m - (m' + 1))` when `m' + 1 ≤ n / m`. -/
noncomputable def optMarkovMinVarCase1 (n m m' : ℕ) : ℝ :=
  ((n : ℝ) / m - m') * ((n : ℝ) / m - (m' + 1))

/-- Definitional equality for `optMarkovMinVarCase1`. -/
theorem optMarkovMinVarCase1_def (n m m' : ℕ) :
    optMarkovMinVarCase1 n m m' = ((n : ℝ) / m - m') * ((n : ℝ) / m - (m' + 1)) := by rfl

/-- Optimal age-based transition probabilities `[0, ..., 0, ⌊n/m⌋ + 1 - n/m, 1, ..., 1]` when
`n / m ≤ m'`. -/
noncomputable def optMarkovProbsCase2 (n m m' : ℕ) (a : Fin (m' + 1)) : ℝ :=
  if a.val + 1 < n / m then 0
  else if a.val + 1 = n / m then ((n / m : ℕ) : ℝ) + 1 - (n : ℝ) / m
  else 1

/-- Definitional equality for `optMarkovProbsCase2`. -/
theorem optMarkovProbsCase2_def (n m m' : ℕ) (a : Fin (m' + 1)) :
    optMarkovProbsCase2 n m m' a =
      if a.val + 1 < n / m then 0
      else if a.val + 1 = n / m then ((n / m : ℕ) : ℝ) + 1 - (n : ℝ) / m
      else 1 := by rfl

/-- Minimum load-metric variance `c * (1 - c)` with `c = n/m - ⌊n/m⌋` when `n / m ≤ m'`. -/
noncomputable def optMarkovMinVarCase2 (n m : ℕ) : ℝ :=
  ((n : ℝ) / m - (n / m : ℕ)) * (1 - ((n : ℝ) / m - (n / m : ℕ)))

/-- Definitional equality for `optMarkovMinVarCase2`. -/
theorem optMarkovMinVarCase2_def (n m : ℕ) :
    optMarkovMinVarCase2 n m =
      ((n : ℝ) / m - (n / m : ℕ)) * (1 - ((n : ℝ) / m - (n / m : ℕ))) := by rfl

/-! ### Federated Learning Objectives, Local SGD, Skew, Variance, and Policy Weights -/

section FederatedSetup

variable {E Ω : Type*}

/-- Normalized client importance weights `q_i = d_i / ∑_j d_j` proportional to dataset sizes
`d : Fin n → ℝ`. -/
noncomputable def dataSizeWeights {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  d i / ∑ j : Fin n, d j

/-- Definitional equality for `dataSizeWeights`. -/
theorem dataSizeWeights_def {n : ℕ} (d : Fin n → ℝ) :
    dataSizeWeights d = fun i ↦ d i / ∑ j : Fin n, d j := by rfl

@[simp]
theorem dataSizeWeights_apply {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    dataSizeWeights d i = d i / ∑ j : Fin n, d j := by rfl

/-- Global federated loss function `F(θ) = ∑_{i=1}^n q_i F_i(θ)`. -/
def globalLoss {n : ℕ} (F : Fin n → E → ℝ) (q : Fin n → ℝ) (θ : E) : ℝ :=
  ∑ i : Fin n, q i * F i θ

/-- Pointwise definitional equality for `globalLoss`. -/
theorem globalLoss_def {n : ℕ} (F : Fin n → E → ℝ) (q : Fin n → ℝ) (θ : E) :
    globalLoss F q θ = ∑ i : Fin n, q i * F i θ := by rfl

/-- Unapplied function equality for `globalLoss`. -/
theorem globalLoss_eq {n : ℕ} (F : Fin n → E → ℝ) (q : Fin n → ℝ) :
    globalLoss F q = fun θ ↦ ∑ i : Fin n, q i * F i θ := by rfl

/-- Global gradient `∇F(θ) = ∑_{i=1}^n q_i ∇F_i(θ)` corresponding to `globalLoss`. -/
def globalGrad [AddCommMonoid E] [Module ℝ E] {n : ℕ} (gradF : Fin n → E → E)
    (q : Fin n → ℝ) (θ : E) : E :=
  ∑ i : Fin n, q i • gradF i θ

/-- Pointwise definitional equality for `globalGrad`. -/
theorem globalGrad_def [AddCommMonoid E] [Module ℝ E] {n : ℕ} (gradF : Fin n → E → E)
    (q : Fin n → ℝ) (θ : E) :
    globalGrad gradF q θ = ∑ i : Fin n, q i • gradF i θ := by rfl

/-- Unapplied function equality for `globalGrad`. -/
theorem globalGrad_eq [AddCommMonoid E] [Module ℝ E] {n : ℕ} (gradF : Fin n → E → E)
    (q : Fin n → ℝ) :
    globalGrad gradF q = fun θ ↦ ∑ i : Fin n, q i • gradF i θ := by rfl

/-- Global aggregation `∑_{i ∈ S} w_i θ_i` of local client parameters over a selected subset `S`. -/
def globalAggregate [AddCommMonoid E] [Module ℝ E] {n : ℕ} (S : Finset (Fin n))
    (w : Fin n → ℝ) (θLocal : Fin n → E) : E :=
  ∑ i ∈ S, w i • θLocal i

/-- Definitional equality for `globalAggregate`. -/
theorem globalAggregate_def [AddCommMonoid E] [Module ℝ E] {n : ℕ} (S : Finset (Fin n))
    (w : Fin n → ℝ) (θLocal : Fin n → E) :
    globalAggregate S w θLocal = ∑ i ∈ S, w i • θLocal i := by rfl

/-- Average stochastic gradient `(1 / K) • ∑_{k=0}^{K-1} g_k` over `K` local SGD epochs. -/
noncomputable def localAvgGrad [AddCommMonoid E] [Module ℝ E] {K : ℕ} (g : Fin K → E) : E :=
  (1 / (K : ℝ)) • ∑ k : Fin K, g k

/-- Definitional equality for `localAvgGrad`. -/
theorem localAvgGrad_def [AddCommMonoid E] [Module ℝ E] {K : ℕ} (g : Fin K → E) :
    localAvgGrad g = (1 / (K : ℝ)) • ∑ k : Fin K, g k := by rfl

/-- One-round local model update `θ - (η * K) • d` from initial model `θ`, stepsize `η`, local
epoch count `K`, and average gradient `d`. -/
def localModelUpdate [AddCommGroup E] [Module ℝ E] (θ : E) (η : ℝ) (K : ℕ) (d : E) : E :=
  θ - (η * (K : ℝ)) • d

/-- Definitional equality for `localModelUpdate`. -/
theorem localModelUpdate_def [AddCommGroup E] [Module ℝ E] (θ : E) (η : ℝ) (K : ℕ) (d : E) :
    localModelUpdate θ η K d = θ - (η * (K : ℝ)) • d := by rfl

/-- Sequential `K`-epoch local SGD trajectory `y_0, y_1, ..., y_K` initialized at `y_0 = θ` with
per-epoch step `y_{k+1} = y_k - η • g_k` for `k < K`. -/
def localSgdStep [AddCommGroup E] [Module ℝ E] {K : ℕ} (θ : E) (η : ℝ)
    (g : Fin K → E) : ℕ → E
  | 0 => θ
  | k + 1 =>
      if hk : k < K then localSgdStep θ η g k - η • g ⟨k, hk⟩
      else localSgdStep θ η g k

@[simp]
theorem localSgdStep_zero [AddCommGroup E] [Module ℝ E] {K : ℕ} (θ : E) (η : ℝ)
    (g : Fin K → E) :
    localSgdStep θ η g 0 = θ := by rfl

/-- Recursive step of `localSgdStep` for `k < K`. -/
theorem localSgdStep_succ_of_lt [AddCommGroup E] [Module ℝ E] {K : ℕ} (θ : E) (η : ℝ)
    (g : Fin K → E) {k : ℕ} (hk : k < K) :
    localSgdStep θ η g (k + 1) = localSgdStep θ η g k - η • g ⟨k, hk⟩ := by
  simp [localSgdStep, hk]

/-- Explicit partial-sum representation of `localSgdStep` for `k ≤ K`. -/
theorem localSgdStep_eq_sub_sum [AddCommGroup E] [Module ℝ E] {K : ℕ} (θ : E) (η : ℝ)
    (g : Fin K → E) {k : ℕ} (hk : k ≤ K) :
    localSgdStep θ η g k = θ - η • ∑ r : Fin K, if r.val < k then g r else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    rw [localSgdStep_succ_of_lt θ η g hk_lt, ih hk_lt.le]
    let kFin : Fin K := ⟨k, hk_lt⟩
    have hsum :
        (∑ r : Fin K, if r.val < k + 1 then g r else 0) =
          (∑ r : Fin K, if r.val < k then g r else 0) + g kFin := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kFin),
        ← Finset.add_sum_erase Finset.univ (fun r : Fin K ↦ if r.val < k then g r else 0)
          (Finset.mem_univ kFin)]
      have hk1 : kFin.val < k + 1 := Nat.lt_succ_self k
      have hk0 : ¬ kFin.val < k := Nat.lt_irrefl k
      simp only [hk1, ↓reduceIte, hk0, zero_add]
      have hrest :
          ∑ r ∈ Finset.univ.erase kFin, (if r.val < k + 1 then g r else 0) =
            ∑ r ∈ Finset.univ.erase kFin, (if r.val < k then g r else 0) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hne : r ≠ kFin := (Finset.mem_erase.mp hr).1
        have hval : r.val ≠ k := fun h ↦ hne (Fin.ext h)
        have hiff : r.val < k + 1 ↔ r.val < k := by omega
        simp [hiff]
      rw [hrest, add_comm]
    rw [hsum, smul_add, sub_sub]

/-- Terminal local iterate identity: for `0 < K`, `K` steps of `localSgdStep` equal
`localModelUpdate θ η K (localAvgGrad g)`. -/
theorem localSgdStep_last_eq_localModelUpdate [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (hK : 0 < K) (θ : E) (η : ℝ) (g : Fin K → E) :
    localSgdStep θ η g K = localModelUpdate θ η K (localAvgGrad g) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [localSgdStep_eq_sub_sum θ η g le_rfl, localModelUpdate_def, localAvgGrad_def, smul_smul]
  have hmul : η * (K : ℝ) * (1 / (K : ℝ)) = η := by field_simp [hK_ne]
  rw [hmul]
  congr 2
  exact Finset.sum_congr rfl fun r _ ↦ by simp [r.isLt]

/-- Local-global objective gap `Γ = F(θ^*) - ∑_{k=1}^n q_k F_k(θ_k^*)`. -/
def localGlobalGap {n : ℕ} (F : Fin n → E → ℝ) (q : Fin n → ℝ) (θStar : E)
    (θLocalStar : Fin n → E) : ℝ :=
  globalLoss F q θStar - ∑ k : Fin n, q k * F k (θLocalStar k)

/-- Definitional equality for `localGlobalGap`. -/
theorem localGlobalGap_def {n : ℕ} (F : Fin n → E → ℝ) (q : Fin n → ℝ) (θStar : E)
    (θLocalStar : Fin n → E) :
    localGlobalGap F q θStar θLocalStar =
      globalLoss F q θStar - ∑ k : Fin n, q k * F k (θLocalStar k) := by rfl

/-- Second moment `E[ω_i^2]` of a client's random aggregation weight `w`. -/
noncomputable def weightSecondMoment [MeasurableSpace Ω] (P : Measure Ω) (w : Ω → ℝ) : ℝ :=
  ∫ ω, (w ω) ^ 2 ∂P

/-- Definitional equality for `weightSecondMoment`. -/
theorem weightSecondMoment_def [MeasurableSpace Ω] (P : Measure Ω) (w : Ω → ℝ) :
    weightSecondMoment P w = ∫ ω, (w ω) ^ 2 ∂P := by rfl

/-- Total variance `Σ = ∑_{i=1}^n Var[ω_i]` of client aggregation weights across all `n` clients. -/
noncomputable def totalWeightVariance [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (w : Fin n → Ω → ℝ) : ℝ :=
  ∑ i : Fin n, ProbabilityTheory.variance (w i) P

/-- Definitional equality for `totalWeightVariance`. -/
theorem totalWeightVariance_def [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (w : Fin n → Ω → ℝ) :
    totalWeightVariance P w = ∑ i : Fin n, ProbabilityTheory.variance (w i) P := by rfl

/-- Selection skew ratio `E[∑_{k ∈ S} ω_k (F_k(θ') - F_k(θ_k^*))] / (F(θ') - ∑_k q_k F_k(θ_k^*))`
at evaluation point `θ'` under policy law `P` (well-defined with positive denominator whenever
`0 < localGlobalGap F q θStar θLocalStar` and `θStar` minimizes `globalLoss F q`). -/
noncomputable def selectionSkew [MeasurableSpace Ω] {n : ℕ} (F : Fin n → E → ℝ)
    (q : Fin n → ℝ) (θLocalStar : Fin n → E) (P : Measure Ω)
    (S : Ω → Finset (Fin n)) (w : Ω → Fin n → ℝ) (θ' : E) : ℝ :=
  (∫ ω, ∑ k ∈ S ω, w ω k * (F k θ' - F k (θLocalStar k)) ∂P) /
    (globalLoss F q θ' - ∑ k : Fin n, q k * F k (θLocalStar k))

/-- Definitional equality for `selectionSkew`. -/
theorem selectionSkew_def [MeasurableSpace Ω] {n : ℕ} (F : Fin n → E → ℝ)
    (q : Fin n → ℝ) (θLocalStar : Fin n → E) (P : Measure Ω)
    (S : Ω → Finset (Fin n)) (w : Ω → Fin n → ℝ) (θ' : E) :
    selectionSkew F q θLocalStar P S w θ' =
      (∫ ω, ∑ k ∈ S ω, w ω k * (F k θ' - F k (θLocalStar k)) ∂P) /
        (globalLoss F q θ' - ∑ k : Fin n, q k * F k (θLocalStar k)) := by rfl

/-- Stepsize offset constant `γ = 4 K (K + 1) L / μ`. -/
noncomputable def gammaConst (μ L : ℝ) (K : ℕ) : ℝ :=
  4 * (K : ℝ) * ((K : ℝ) + 1) * L / μ

/-- Definitional equality for `gammaConst`. -/
theorem gammaConst_def (μ L : ℝ) (K : ℕ) :
    gammaConst μ L K = 4 * (K : ℝ) * ((K : ℝ) + 1) * L / μ := by rfl

/-- Decaying learning rate `η_t = 1 / (μ (t + γ))` with `γ = gammaConst μ L K`. -/
noncomputable def decayStepsize (μ L : ℝ) (K t : ℕ) : ℝ :=
  1 / (μ * ((t : ℝ) + gammaConst μ L K))

/-- Definitional equality for `decayStepsize`. -/
theorem decayStepsize_def (μ L : ℝ) (K t : ℕ) :
    decayStepsize μ L K t = 1 / (μ * ((t : ℝ) + gammaConst μ L K)) := by rfl

/-- Convergence error upper bound after `T` federated averaging rounds with decaying stepsize
`decayStepsize μ L K`. -/
noncomputable def convergeBound (L μ : ℝ) (K m T : ℕ)
    (G σ Γ Sigma rhoMin rhoMax distSq0 : ℝ) : ℝ :=
  (1 / ((T : ℝ) + gammaConst μ L K)) * (L / 2) *
      (gammaConst μ L K * distSq0 +
        (1 / (rhoMin * ((K : ℝ) - 1) * μ ^ 2)) *
          (16 * G ^ 2 * (K : ℝ) * (m : ℝ) ^ 2 * ((K : ℝ) + 1) * (Sigma + 1) +
            (m : ℝ) * (K : ℝ) * σ ^ 2) +
        6 * L * Γ / (((K : ℝ) - 1) * μ ^ 2)) +
    (K : ℝ) * L / (((K : ℝ) - 1) * μ) * Γ * (rhoMax / rhoMin - 1)

/-- Definitional equality for `convergeBound`. -/
theorem convergeBound_def (L μ : ℝ) (K m T : ℕ)
    (G σ Γ Sigma rhoMin rhoMax distSq0 : ℝ) :
    convergeBound L μ K m T G σ Γ Sigma rhoMin rhoMax distSq0 =
      (1 / ((T : ℝ) + gammaConst μ L K)) * (L / 2) *
          (gammaConst μ L K * distSq0 +
            (1 / (rhoMin * ((K : ℝ) - 1) * μ ^ 2)) *
              (16 * G ^ 2 * (K : ℝ) * (m : ℝ) ^ 2 * ((K : ℝ) + 1) * (Sigma + 1) +
                (m : ℝ) * (K : ℝ) * σ ^ 2) +
            6 * L * Γ / (((K : ℝ) - 1) * μ ^ 2)) +
        (K : ℝ) * L / (((K : ℝ) - 1) * μ) * Γ * (rhoMax / rhoMin - 1) := by rfl

/-- Data-size-proportional aggregation weight `d_i / ∑_{j ∈ S} d_j` for `i ∈ S` (and `0` outside
`S`) under subset sampling without replacement. -/
noncomputable def randomPolicyWeight {n : ℕ} (d : Fin n → ℝ) (S : Finset (Fin n))
    (i : Fin n) : ℝ :=
  if i ∈ S then d i / ∑ j ∈ S, d j else 0

/-- Definitional equality for `randomPolicyWeight`. -/
theorem randomPolicyWeight_def {n : ℕ} (d : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) :
    randomPolicyWeight d S i = if i ∈ S then d i / ∑ j ∈ S, d j else 0 := by rfl

@[simp]
theorem randomPolicyWeight_of_mem {n : ℕ} (d : Fin n → ℝ) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) :
    randomPolicyWeight d S i = d i / ∑ j ∈ S, d j := by
  simp [randomPolicyWeight, hi]

@[simp]
theorem randomPolicyWeight_of_notMem {n : ℕ} (d : Fin n → ℝ) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ S) :
    randomPolicyWeight d S i = 0 := by
  simp [randomPolicyWeight, hi]

/-- Aggregation weight `counts i / m` for client `i` selected `counts i` times in `m` draws with
replacement. -/
noncomputable def probPolicyWeight {n : ℕ} (m : ℕ) (counts : Fin n → ℕ) (i : Fin n) : ℝ :=
  (counts i : ℝ) / m

/-- Definitional equality for `probPolicyWeight`. -/
theorem probPolicyWeight_def {n : ℕ} (m : ℕ) (counts : Fin n → ℕ) (i : Fin n) :
    probPolicyWeight m counts i = (counts i : ℝ) / m := by rfl

/-- Uniform aggregation weight `1 / |S|` on selected clients `i ∈ S` (and `0` outside `S`) for
age-based Markov selection. -/
noncomputable def markovPolicyWeight {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then (1 : ℝ) / S.card else 0

/-- Definitional equality for `markovPolicyWeight`. -/
theorem markovPolicyWeight_def {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    markovPolicyWeight S i = if i ∈ S then (1 : ℝ) / S.card else 0 := by rfl

@[simp]
theorem markovPolicyWeight_of_mem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    markovPolicyWeight S i = (1 : ℝ) / S.card := by
  simp [markovPolicyWeight, hi]

@[simp]
theorem markovPolicyWeight_of_notMem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    markovPolicyWeight S i = 0 := by
  simp [markovPolicyWeight, hi]

end FederatedSetup

end Papers.arxiv_2505_05099
