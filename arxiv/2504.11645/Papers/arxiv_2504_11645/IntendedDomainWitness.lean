module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Aritra Mitra, Robert W. Heath,
   "Achieving Tighter Finite-Time Rates for Heterogeneous Federated Stochastic Approximation
   under Markovian Sampling", arXiv:2504.11645 (v1), https://arxiv.org/abs/2504.11645v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11645.BasicResults

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Intended-Domain Joint Non-Vacuity Witnesses for `FedHSA`

Concrete 2-agent, 2D heterogeneous `FedHSA` witnesses ($M = 2$, $H = 2$, $d = 2$,
$S = \mathrm{Fin}\,2$, $L = 1$, $\mu = 1$, $\sigma_i = 3$) verifying joint satisfiability of
Assumptions 1–4, $\bar G(\theta^\star) = 0$, $\bar G_0(\theta^\star) \ne \bar G_1(\theta^\star)$,
distinct non-i.i.d. Markov chains, step-size/horizon regimes, `IsMarkovChainSampling`, and
`IsIIDStationarySampling` for Zhu, Heath, and Mitra (`arXiv:2504.11645v1`) under standard axioms.

## Main declarations

* `witnessTransition`, `witnessTransition_isIrreducibleAperiodic`,
  `stationaryDist_witnessTransition_zero`, `stationaryDist_witnessTransition_one`,
  `witnessTransition_zero_ne_one`, `witnessTransition_rows_ne`.
* `witnessBasisZero`, `witnessOp`, `witnessOp_isSmoothNoisyOp`, `witnessOp_avgTrueOp`,
  `witnessOp_avgTrueOp_zero`, `witnessOp_heterogeneous`, `witnessOp_isOnePointStronglyMonotone`.
* `witnessObs`, `witnessMarkovMeasure`, `witnessObs_areAgentsIndependent`,
  `witnessMarkovMeasure_isNonstationary`, `witnessObs_isMarkovChainSampling`, `witnessIIDMeasure`,
  `witnessObs_areAgentsIndependent_iid`, `witnessObs_isIIDStationarySampling`.
* `exists_markov_coro_horizon`, `exists_markov_stepSize_le_inv_slowestMixingTime`,
  `exists_nondegenerate_markov_fedhsa_system`, `exists_nondegenerate_iid_fedhsa_system`.

## Source correspondence & errata
`arxiv_v1.tex` (Sec. 2.1, 3–4). Errata: None.
-/

public section

namespace Papers.arxiv_2504_11645

open scoped BigOperators Matrix NNReal ENNReal Topology InnerProductSpace
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 1. Distinct non-i.i.d. irreducible aperiodic transition matrices on `Fin 2` -/

section TransitionMatrices

/-- Two distinct non-i.i.d. irreducible aperiodic chains on `Fin 2`: $(3/4, 1/4; 1/4, 3/4)$ with
stationary dist $(1/2, 1/2)$ and $(2/3, 1/3; 1/6, 5/6)$ with stationary dist $(1/3, 2/3)$. -/
noncomputable def witnessTransition (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if i = 0 then (if a = b then 3 / 4 else 1 / 4)
    else if a = 0 then (if b = 0 then 2 / 3 else 1 / 3) else (if b = 0 then 1 / 6 else 5 / 6)

@[simp]
theorem witnessTransition_apply (i a b : Fin 2) : witnessTransition i a b =
    if i = 0 then (if a = b then 3 / 4 else 1 / 4)
    else if a = 0 then (if b = 0 then 2 / 3 else 1 / 3)
    else (if b = 0 then 1 / 6 else 5 / 6) := by rfl

theorem witnessTransition_pos (i a b : Fin 2) : 0 < witnessTransition i a b := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [witnessTransition_apply]

theorem witnessTransition_isStochasticMatrix (i : Fin 2) :
    IsStochasticMatrix (witnessTransition i) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun a b ↦ (witnessTransition_pos i a b).le, fun a ↦ ?_⟩
  rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases a <;> norm_num

theorem witnessTransition_isPrimitive (i : Fin 2) : (witnessTransition i).IsPrimitive := by
  refine ⟨(witnessTransition_isStochasticMatrix i).nonneg, 1, one_pos, fun a b ↦ ?_⟩
  rw [pow_one]; exact witnessTransition_pos i a b

/-- Working Assumption 3 holds for `witnessTransition`. -/
theorem witnessTransition_isIrreducibleAperiodic :
    IsIrreducibleAperiodicFamily witnessTransition := by
  rw [isIrreducibleAperiodicFamily_iff]; intro i
  have h := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (witnessTransition i)).mp
    (witnessTransition_isPrimitive i)
  exact ⟨witnessTransition_isStochasticMatrix i, h.1, h.2⟩

private lemma witnessStat_eq {i : Fin 2} (π : Fin 2 → ℝ) (hnn : ∀ x, 0 ≤ π x)
    (hsum : π 0 + π 1 = 1)
    (hstat : ∀ b, π 0 * witnessTransition i 0 b + π 1 * witnessTransition i 1 b = π b)
    (s : Fin 2) : witnessTransition_isIrreducibleAperiodic.stationaryDist i s = π s := by
  rw [IsIrreducibleAperiodicFamily.stationaryDist_def,
    ← (witnessTransition_isIrreducibleAperiodic.isUnichain i).eq_stationary
      (isProbDist_iff.mpr ⟨hnn, by rwa [Fin.sum_univ_two]⟩)
      ((isStationaryMeasure_iff _ _).mpr (funext fun b ↦ by
        fin_cases i <;> simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hstat b))]

/-- Agent $0$'s unique stationary distribution is $(1/2, 1/2)$. -/
theorem stationaryDist_witnessTransition_zero (s : Fin 2) :
    witnessTransition_isIrreducibleAperiodic.stationaryDist 0 s = 1 / 2 :=
  witnessStat_eq (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by norm_num)
    (fun b ↦ by fin_cases b <;> norm_num) s

/-- Agent $1$'s unique stationary distribution is $(1/3, 2/3)$. -/
theorem stationaryDist_witnessTransition_one (s : Fin 2) :
    witnessTransition_isIrreducibleAperiodic.stationaryDist 1 s =
      if s = 0 then 1 / 3 else 2 / 3 :=
  witnessStat_eq (fun x ↦ if x = 0 then 1 / 3 else 2 / 3) (fun x ↦ by fin_cases x <;> norm_num)
    (by norm_num) (fun b ↦ by fin_cases b <;> norm_num) s

theorem witnessTransition_zero_ne_one : witnessTransition 0 ≠ witnessTransition 1 := by
  intro h; have h0 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num at h0

theorem witnessTransition_rows_ne (i : Fin 2) :
    witnessTransition i 0 ≠ witnessTransition i 1 := by
  intro h; have h0 := congr_fun h 0; fin_cases i <;> norm_num at h0

end TransitionMatrices

/-! ### 2. Heterogeneous 2D noisy operators (`d = 2, L = 1, σ = 3, μ = 1`) -/

section Operators

/-- First standard basis vector $e_0 = (1, 0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def witnessBasisZero : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0)

theorem norm_witnessBasisZero : ‖witnessBasisZero‖ = 1 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [witnessBasisZero]

theorem witnessBasisZero_ne_zero : witnessBasisZero ≠ 0 := by
  intro h; have h0 := norm_witnessBasisZero; rw [h, norm_zero] at h0; exact zero_ne_one h0

/-- Heterogeneous local operators: $G_0(\theta, s) = -\theta + 2 \mathbf{1}_{s=0} e_0$,
$G_1(\theta, s) = -\theta - 3 \mathbf{1}_{s=0} e_0$. -/
def witnessOp (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) (s : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then (-1 : ℝ) • θ + (if s = 0 then (2 : ℝ) • witnessBasisZero else 0)
  else (-1 : ℝ) • θ + (if s = 0 then (-3 : ℝ) • witnessBasisZero else 0)

@[simp]
theorem witnessOp_apply (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) (s : Fin 2) :
    witnessOp i θ s =
      if i = 0 then (-1 : ℝ) • θ + (if s = 0 then (2 : ℝ) • witnessBasisZero else 0)
      else (-1 : ℝ) • θ + (if s = 0 then (-3 : ℝ) • witnessBasisZero else 0) := by rfl

/-- Working Assumption 1 holds for `witnessOp` with $L = 1$ and $\sigma_i = 3$. -/
theorem witnessOp_isSmoothNoisyOp : IsSmoothNoisyOp witnessOp 1 (fun _ ↦ 3) := by
  rw [isSmoothNoisyOp_iff]; refine ⟨le_rfl, fun _ ↦ by norm_num, fun i o θ₁ θ₂ ↦ ?_, ?_⟩
  · have hid : witnessOp i θ₁ o - witnessOp i θ₂ o = -(θ₁ - θ₂) := by
      simp only [witnessOp_apply]; split_ifs <;> module
    rw [one_mul, hid, norm_neg]
  · intro i o θ
    have hc : ‖witnessOp i θ o - (-1 : ℝ) • θ‖ ≤ 3 := by
      fin_cases i <;> fin_cases o <;> simp [witnessOp_apply, norm_smul, norm_witnessBasisZero]
      norm_num
    rw [one_mul, show witnessOp i θ o = (-1 : ℝ) • θ + (witnessOp i θ o - (-1 : ℝ) • θ) by abel]
    exact (norm_add_le _ _).trans (by linarith [show ‖(-1 : ℝ) • θ‖ = ‖θ‖ by simp])

/-- Agent $0$'s stationary expected operator is $\bar G_0(\theta) = -\theta + e_0$. -/
theorem witnessOp_localTrueOp_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    localTrueOp witnessOp witnessTransition_isIrreducibleAperiodic.stationaryDist 0 θ =
      -θ + witnessBasisZero := by
  rw [localTrueOp_apply, Fin.sum_univ_two, stationaryDist_witnessTransition_zero,
    stationaryDist_witnessTransition_zero, witnessOp_apply, witnessOp_apply]
  simp [show (1 : Fin 2) ≠ 0 by decide]; module

/-- Agent $1$'s stationary expected operator is $\bar G_1(\theta) = -\theta - e_0$. -/
theorem witnessOp_localTrueOp_one (θ : EuclideanSpace ℝ (Fin 2)) :
    localTrueOp witnessOp witnessTransition_isIrreducibleAperiodic.stationaryDist 1 θ =
      -θ - witnessBasisZero := by
  rw [localTrueOp_apply, Fin.sum_univ_two, stationaryDist_witnessTransition_one,
    stationaryDist_witnessTransition_one, witnessOp_apply, witnessOp_apply]
  simp [show (1 : Fin 2) ≠ 0 by decide]; module

/-- The average global true operator is $\bar G(\theta) = -\theta$. -/
theorem witnessOp_avgTrueOp (θ : EuclideanSpace ℝ (Fin 2)) :
    avgTrueOp witnessOp witnessTransition_isIrreducibleAperiodic.stationaryDist θ = -θ := by
  rw [avgTrueOp_apply, Fin.sum_univ_two, witnessOp_localTrueOp_zero, witnessOp_localTrueOp_one]
  module

theorem witnessOp_avgTrueOp_zero :
    avgTrueOp witnessOp witnessTransition_isIrreducibleAperiodic.stationaryDist 0 = 0 := by
  rw [witnessOp_avgTrueOp, neg_zero]

/-- The local operators are genuinely heterogeneous at $\theta^\star = 0$. -/
theorem witnessOp_heterogeneous :
    localTrueOp witnessOp witnessTransition_isIrreducibleAperiodic.stationaryDist 0 0 ≠ 0 ∧
      localTrueOp witnessOp witnessTransition_isIrreducibleAperiodic.stationaryDist 0 0 ≠
        localTrueOp witnessOp witnessTransition_isIrreducibleAperiodic.stationaryDist 1 0 := by
  rw [witnessOp_localTrueOp_zero, witnessOp_localTrueOp_one, neg_zero, zero_add, zero_sub]
  refine ⟨witnessBasisZero_ne_zero, fun h ↦ witnessBasisZero_ne_zero ?_⟩
  exact (smul_eq_zero.mp (show (2 : ℝ) • witnessBasisZero = 0 by
    rw [two_smul]; nth_rw 2 [h]; simp)).resolve_left (by norm_num)

/-- Working Assumption 2 holds for $\bar G$ with root $\theta^\star = 0$ and $\mu = 1$. -/
theorem witnessOp_isOnePointStronglyMonotone :
    IsOnePointStronglyMonotone
      (avgTrueOp witnessOp witnessTransition_isIrreducibleAperiodic.stationaryDist) 0 1 := by
  rw [isOnePointStronglyMonotone_iff]; refine ⟨zero_lt_one, le_rfl, fun θ ↦ ?_⟩
  rw [sub_zero, witnessOp_avgTrueOp, witnessOp_avgTrueOp_zero, sub_zero, inner_neg_right,
    real_inner_self_eq_norm_sq]; simp

end Operators

/-! ### 3. Canonical product-trajectory Markovian and i.i.d. probability spaces -/

section ProbabilitySpaces

/-- Canonical observation process on `Fin 2 → ℕ → Fin 2`: agent $i$'s state at time $t$. -/
def witnessObs (i : Fin 2) (t : ℕ) (ω : Fin 2 → ℕ → Fin 2) : Fin 2 := ω i t

@[simp]
theorem witnessObs_apply (i : Fin 2) (t : ℕ) (ω : Fin 2 → ℕ → Fin 2) :
    witnessObs i t ω = ω i t := by rfl

theorem witnessObs_measurable (i : Fin 2) (t : ℕ) : Measurable (witnessObs i t) :=
  (measurable_pi_apply t).comp (measurable_pi_apply i)

private lemma witnessObs_areAgentsIndependent_pi (f : Fin 2 → Measure (ℕ → Fin 2))
    [∀ i, IsProbabilityMeasure (f i)] : AreAgentsIndependent witnessObs (Measure.pi f) := by
  rw [areAgentsIndependent_iff]; refine ⟨witnessObs_measurable, ?_⟩
  change ProbabilityTheory.iIndepFun (fun (i : Fin 2) ω (t : ℕ) ↦ ω i t) (Measure.pi f)
  exact ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin 2) (x : ℕ → Fin 2) ↦ x)
    fun _ ↦ measurable_id.aemeasurable

private lemma witnessObs_map_eval_pi (f : Fin 2 → Measure (ℕ → Fin 2))
    [∀ j, IsProbabilityMeasure (f j)] (i : Fin 2) (t : ℕ) :
    (Measure.pi f).map (witnessObs i t) = (f i).map (fun x : ℕ → Fin 2 ↦ x t) := by
  have heq : witnessObs i t = (fun x : ℕ → Fin 2 ↦ x t) ∘ (Function.eval i) := rfl
  rw [heq, ← Measure.map_map (measurable_pi_apply (X := fun _ : ℕ ↦ Fin 2) t)
    (measurable_pi_apply (X := fun _ : Fin 2 ↦ ℕ → Fin 2) i), (measurePreserving_eval f i).map_eq]

private noncomputable def witnessMarkovFamily : Fin 2 → Measure (ℕ → Fin 2) := fun i ↦
  TauCeti.Probability.markovChainLaw (Measure.dirac (0 : Fin 2))
    (witnessTransition_isIrreducibleAperiodic.markovKernel i)

private instance instIsProbMeasureWitnessMarkovFamily (i : Fin 2) :
    IsProbabilityMeasure (witnessMarkovFamily i) := by
  dsimp only [witnessMarkovFamily]; infer_instance

/-- Canonical product-trajectory Markovian measure on `Fin 2 → ℕ → Fin 2` starting at $0$. -/
noncomputable def witnessMarkovMeasure : Measure (Fin 2 → ℕ → Fin 2) :=
  Measure.pi witnessMarkovFamily

theorem witnessMarkovMeasure_def : witnessMarkovMeasure = Measure.pi fun i : Fin 2 ↦
    TauCeti.Probability.markovChainLaw (Measure.dirac (0 : Fin 2))
      (witnessTransition_isIrreducibleAperiodic.markovKernel i) := by rfl

instance instIsProbabilityMeasureWitnessMarkovMeasure :
    IsProbabilityMeasure witnessMarkovMeasure := by rw [witnessMarkovMeasure_def]; infer_instance

/-- Working Assumption 4 holds under `witnessMarkovMeasure`. -/
theorem witnessObs_areAgentsIndependent : AreAgentsIndependent witnessObs witnessMarkovMeasure :=
  witnessObs_areAgentsIndependent_pi witnessMarkovFamily

/-- Under `witnessMarkovMeasure`, each agent starts deterministically at state $0$. -/
theorem witnessObs_map_zero_markov (i : Fin 2) :
    witnessMarkovMeasure.map (witnessObs i 0) = Measure.dirac (0 : Fin 2) := by
  change (Measure.pi witnessMarkovFamily).map (witnessObs i 0) = Measure.dirac (0 : Fin 2)
  rw [witnessObs_map_eval_pi]
  exact TauCeti.Probability.markovChainLaw_map_eval_zero (ν := Measure.dirac (0 : Fin 2))
    (κ := witnessTransition_isIrreducibleAperiodic.markovKernel i)

/-- The Markovian witness starts non-stationarily: time-zero marginals differ from $\mu_i$. -/
theorem witnessMarkovMeasure_isNonstationary (i : Fin 2) :
    witnessMarkovMeasure.map (witnessObs i 0) ≠
      (witnessTransition_isIrreducibleAperiodic.isProbDist_stationaryDist i).toPMF.toMeasure := by
  rw [witnessObs_map_zero_markov i]; intro heq
  have h0 := congrArg (fun ν : Measure (Fin 2) ↦ ENNReal.toReal (ν {0})) heq
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_mem rfl, Pi.one_apply,
    ENNReal.toReal_one, PMF.toMeasure_apply_singleton _ 0 (measurableSet_singleton 0),
    IsProbDist.toPMF_apply, ENNReal.toReal_ofReal
      ((witnessTransition_isIrreducibleAperiodic.isProbDist_stationaryDist i).nonneg 0)] at h0
  fin_cases i
  · change 1 = witnessTransition_isIrreducibleAperiodic.stationaryDist 0 0 at h0
    rw [stationaryDist_witnessTransition_zero] at h0; norm_num at h0
  · change 1 = witnessTransition_isIrreducibleAperiodic.stationaryDist 1 0 at h0
    rw [stationaryDist_witnessTransition_one] at h0; norm_num at h0

/-- Each agent's trajectory under `witnessMarkovMeasure` follows `markovChainLaw`. -/
theorem witnessObs_isMarkovChainSampling :
    IsMarkovChainSampling witnessTransition_isIrreducibleAperiodic witnessObs
      witnessMarkovMeasure := by
  rw [isMarkovChainSampling_def]; intro i; rw [witnessObs_map_zero_markov i]
  exact (measurePreserving_eval witnessMarkovFamily i).hasLaw

private noncomputable def witnessIIDFamily : Fin 2 → Measure (ℕ → Fin 2) := fun i ↦
  Measure.infinitePi fun _ : ℕ ↦
    (witnessTransition_isIrreducibleAperiodic.isProbDist_stationaryDist i).toPMF.toMeasure

private instance instIsProbMeasureWitnessIIDFamily (i : Fin 2) :
    IsProbabilityMeasure (witnessIIDFamily i) := by dsimp only [witnessIIDFamily]; infer_instance

/-- Canonical product-trajectory i.i.d. stationary measure on `Fin 2 → ℕ → Fin 2`. -/
noncomputable def witnessIIDMeasure : Measure (Fin 2 → ℕ → Fin 2) := Measure.pi witnessIIDFamily

theorem witnessIIDMeasure_def : witnessIIDMeasure = Measure.pi fun i : Fin 2 ↦
    Measure.infinitePi fun _ : ℕ ↦
      (witnessTransition_isIrreducibleAperiodic.isProbDist_stationaryDist i).toPMF.toMeasure := by
  rfl

instance instIsProbabilityMeasureWitnessIIDMeasure : IsProbabilityMeasure witnessIIDMeasure := by
  rw [witnessIIDMeasure_def]; infer_instance

/-- Working Assumption 4 holds under `witnessIIDMeasure`. -/
theorem witnessObs_areAgentsIndependent_iid :
    AreAgentsIndependent witnessObs witnessIIDMeasure :=
  witnessObs_areAgentsIndependent_pi witnessIIDFamily

/-- The i.i.d. stationary sampling condition holds under `witnessIIDMeasure`. -/
theorem witnessObs_isIIDStationarySampling :
    IsIIDStationarySampling witnessTransition_isIrreducibleAperiodic witnessObs
      witnessIIDMeasure := by
  rw [isIIDStationarySampling_def]; intro i
  let μ_stat : Measure (Fin 2) :=
    (witnessTransition_isIrreducibleAperiodic.isProbDist_stationaryDist i).toPMF.toMeasure
  have hmp_i := measurePreserving_eval witnessIIDFamily i
  refine ⟨?_, fun t ↦ ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ_stat) t).comp
    hmp_i).hasLaw⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun t ↦ witnessObs_measurable i t)]
  change (Measure.pi witnessIIDFamily).map (Function.eval i) = Measure.infinitePi _
  rw [hmp_i.map_eq]; dsimp only [witnessIIDFamily]; congr 1; funext t
  change μ_stat = (Measure.pi witnessIIDFamily).map (witnessObs i t)
  rw [witnessObs_map_eval_pi]; exact (Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ_stat) t).symm

end ProbabilitySpaces

/-! ### 4. Step-size / horizon compatibility and packaged joint non-vacuity theorems -/

section JointWitnesses

private lemma add_fourteen_cube_le_two_pow (a : ℕ) : (a + 14) ^ 3 ≤ 2 ^ (a + 12) := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    have hstep : (a + 15) ^ 3 ≤ 2 * (a + 14) ^ 3 := by
      have hpos : 0 ≤ ((a : ℤ) + 14 - 4) * (((a : ℤ) + 14) ^ 2 + ((a : ℤ) + 14) + 1) + 3 := by
        nlinarith [show (4 : ℤ) ≤ (a : ℤ) + 14 by omega]
      exact_mod_cast (by linarith : ((a : ℤ) + 15) ^ 3 ≤ 2 * ((a : ℤ) + 14) ^ 3)
    calc (a + 1 + 14) ^ 3 = (a + 15) ^ 3 := by ring
      _ ≤ 2 * 2 ^ (a + 12) := hstep.trans (Nat.mul_le_mul_left 2 ih)
      _ = 2 ^ (a + 1 + 12) := by ring

private lemma log_two_pow_bounds (k : ℕ) :
    (k : ℝ) / 2 ≤ Real.log ((2 : ℝ) ^ k) ∧ Real.log ((2 : ℝ) ^ k) ≤ (k : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
    exact ((le_inv_comm₀ (by norm_num) (Real.exp_pos (1 / 2 : ℝ))).mp h1).trans (by norm_num)
  have h4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add, ← sq]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog4 : 1 ≤ Real.log ((2 : ℝ) ^ 2) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h4
  rw [Real.log_pow] at hlog4 ⊢; norm_num at hlog4
  have hlog_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨by nlinarith only [Nat.cast_nonneg (α := ℝ) k, hlog4],
    by nlinarith only [Nat.cast_nonneg (α := ℝ) k, hlog_le]⟩

private lemma exists_maxMixingRate_pow_le_quarter : ∃ m : ℕ, 1 ≤ m ∧
    witnessTransition_isIrreducibleAperiodic.maxMixingRate (by decide : 0 < 2) ^ m ≤ 1 / 4 := by
  have hρ := witnessTransition_isIrreducibleAperiodic.maxMixingRate_mem_Ioo (by decide : 0 < 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2)).2 (1 / 4) (by norm_num))
  exact ⟨max N 1, le_max_right N 1, (hN (max N 1) (le_max_left N 1)).le⟩

private lemma slowestMixingTime_le_mul_of_le (m k : ℕ)
    (hm : witnessTransition_isIrreducibleAperiodic.maxMixingRate (by decide : 0 < 2) ^ m ≤ 1 / 4)
    {ε : ℝ} (hε : 1 / (4 ^ k : ℝ) ≤ ε) :
    witnessTransition_isIrreducibleAperiodic.slowestMixingTime (by decide : 0 < 2) ε ≤
      m * (k + 1) := by
  have hP := witnessTransition_isIrreducibleAperiodic
  rw [IsIrreducibleAperiodicFamily.slowestMixingTime_def]; refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [agentMixingTime_def]; refine Nat.sInf_le ?_
  have hrate : hP.mixingRate i ^ (m * (k + 1)) ≤ (1 / 4 : ℝ) ^ (k + 1) :=
    (pow_le_pow_left₀ (hP.mixingRate_mem_Ioo i).1.le
      (hP.mixingRate_le_maxMixingRate (by decide : 0 < 2) i) _).trans (by
      rw [pow_mul]; exact pow_le_pow_left₀
        (pow_nonneg (hP.maxMixingRate_mem_Ioo (by decide : 0 < 2)).1.le m) hm (k + 1))
  calc hP.mixingConst i * hP.mixingRate i ^ (m * (k + 1)) ≤ 2 * (1 / 4 : ℝ) ^ (k + 1) := by
        rw [hP.mixingConst_apply]; exact mul_le_mul_of_nonneg_left hrate zero_le_two
    _ = (1 / 2 : ℝ) * (1 / (4 ^ k : ℝ)) := by rw [pow_succ', one_div, inv_pow]; ring
    _ ≤ ε := by linarith [show (0 : ℝ) ≤ 1 / (4 ^ k : ℝ) by positivity]

private lemma markov_coro_horizon_alg {C ρ : ℝ} {m a T τ : ℕ}
    (hC : 1 ≤ C) (ha : 4 * C * (m : ℝ) ≤ (a : ℝ)) (hT_ge4 : 4 ≤ T)
    (hcube : (a + 14) ^ 3 ≤ T) (hlog1 : 1 ≤ Real.log (4 * (T : ℝ)))
    (hlog_le : Real.log (4 * (T : ℝ)) ≤ (a : ℝ) + 14) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hτ1 : 1 ≤ τ) (hτ_le : τ ≤ m * (a + 13)) :
    2 * τ ≤ T ∧ max (4 * C * (τ : ℝ) * Real.log (4 * (T : ℝ))) (4 * (1 - ρ) / (τ : ℝ)) ≤
      (T : ℝ) ∧ (4 * Real.log (4 * (T : ℝ)) / (2 * (T : ℝ))) ≤ 1 / (C * (τ : ℝ) * 1 ^ 2 * 2) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast hτ1
  have hτ_r : (τ : ℝ) ≤ (m : ℝ) * ((a : ℝ) + 13) := by exact_mod_cast hτ_le
  have hmain : 4 * C * (τ : ℝ) * Real.log (4 * (T : ℝ)) ≤ (T : ℝ) := calc
    4 * C * (τ : ℝ) * Real.log (4 * (T : ℝ))
      ≤ 4 * C * ((m : ℝ) * ((a : ℝ) + 13)) * ((a : ℝ) + 14) := by gcongr
    _ = (4 * C * (m : ℝ)) * ((a : ℝ) + 13) * ((a : ℝ) + 14) := by ring
    _ ≤ (a : ℝ) * ((a : ℝ) + 13) * ((a : ℝ) + 14) := by gcongr
    _ ≤ ((a : ℝ) + 14) ^ 3 := by nlinarith only [Nat.cast_nonneg (α := ℝ) a]
    _ ≤ (T : ℝ) := by exact_mod_cast hcube
  have h2τ : 2 * τ ≤ T := by
    have hle : 2 ≤ 4 * C * Real.log (4 * (T : ℝ)) := by nlinarith only [hC, hlog1]
    exact_mod_cast (by nlinarith only [hmain, hle, hτ_pos] : (2 : ℝ) * (τ : ℝ) ≤ (T : ℝ))
  have hmix : 4 * (1 - ρ) / (τ : ℝ) ≤ (T : ℝ) := calc
    4 * (1 - ρ) / (τ : ℝ) ≤ 4 * 1 / 1 :=
      div_le_div₀ (by linarith) (by linarith) zero_lt_one (by exact_mod_cast hτ1)
    _ ≤ (T : ℝ) := by norm_num; exact hT_ge4
  refine ⟨h2τ, max_le hmain hmix, (le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [show (4 * Real.log (4 * (T : ℝ)) / (2 * (T : ℝ))) * (C * (τ : ℝ) * 1 ^ 2 * 2) =
    (4 * C * (τ : ℝ) * Real.log (4 * (T : ℝ))) / (T : ℝ) by field_simp [hT_pos.ne']]
  exact (div_le_one hT_pos).mpr hmain

/-- For any $C \ge 1$, there exists a horizon $T \ge 2$ and step-size
$\eta = \frac{4 \log(4 T)}{2 T}$ satisfying all horizon and step-size hypotheses of Corollary 1
and Theorem 2 simultaneously. -/
theorem exists_markov_coro_horizon {C : ℝ} (hC : 1 ≤ C) :
    ∃ (T : ℕ) (η : ℝ), 2 ≤ T ∧ 0 < η ∧ η = 4 * Real.log (4 * (T : ℝ)) / (2 * (T : ℝ)) ∧
      1 ≤ witnessTransition_isIrreducibleAperiodic.slowestMixingTime
        (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) ∧
      2 * witnessTransition_isIrreducibleAperiodic.slowestMixingTime
        (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) ≤ T ∧
      max (4 * C * (witnessTransition_isIrreducibleAperiodic.slowestMixingTime (by decide : 0 < 2)
            (effectiveStepSize 2 η 1 ^ 2) : ℝ) * Real.log (4 * (T : ℝ)))
        (4 * (1 - witnessTransition_isIrreducibleAperiodic.maxMixingRate (by decide : 0 < 2)) /
          (witnessTransition_isIrreducibleAperiodic.slowestMixingTime (by decide : 0 < 2)
            (effectiveStepSize 2 η 1 ^ 2) : ℝ)) ≤ (T : ℝ) ∧
      η ≤ 1 / (C * (witnessTransition_isIrreducibleAperiodic.slowestMixingTime
        (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) : ℝ) * 1 ^ 2 * 2) := by
  have hP := witnessTransition_isIrreducibleAperiodic
  obtain ⟨m, _, hm⟩ := exists_maxMixingRate_pow_le_quarter
  obtain ⟨a, ha⟩ := exists_nat_ge (4 * C * (m : ℝ))
  let T : ℕ := 2 ^ (a + 12); let η : ℝ := 4 * Real.log (4 * (T : ℝ)) / (2 * (T : ℝ))
  set α : ℝ := effectiveStepSize 2 η 1
  have hT_ge4 : 4 ≤ T :=
    (by norm_num : 4 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hT_pos : (0 : ℝ) < T := by positivity
  have h4T_eq : (4 : ℝ) * (T : ℝ) = (2 : ℝ) ^ (a + 14) := by
    dsimp [T]; push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (a + 12) = a + 14 by omega]
  obtain ⟨hlog_ge, hlog_le⟩ := log_two_pow_bounds (a + 14)
  rw [← h4T_eq] at hlog_ge hlog_le; push_cast at hlog_ge hlog_le
  have hlog1 : 1 ≤ Real.log (4 * (T : ℝ)) := by
    linarith only [hlog_ge, show (0 : ℝ) ≤ a by positivity]
  have hα_eq : α = 4 * Real.log (4 * (T : ℝ)) / (T : ℝ) := by
    simp only [α, effectiveStepSize_apply, η, mul_one]; push_cast; field_simp [hT_pos.ne']
  have hcube : (a + 14) ^ 3 ≤ T := add_fourteen_cube_le_two_pow a
  have h4a14 : (4 : ℝ) * ((a : ℝ) + 14) ≤ (T : ℝ) := by
    exact_mod_cast ((Nat.mul_le_mul_right (a + 14) (by nlinarith only [Nat.zero_le a] :
      4 ≤ (a + 14) ^ 2)).trans_eq (by ring)).trans hcube
  have hα_le_one : α ≤ 1 := by rw [hα_eq, div_le_one hT_pos]; linarith only [h4a14, hlog_le]
  have hα_ge : 1 / (T : ℝ) ≤ α := by rw [hα_eq]; gcongr; linarith only [hlog1]
  have hτ1 : 1 ≤ hP.slowestMixingTime (by decide : 0 < 2) (α ^ 2) :=
    hP.one_le_slowestMixingTime_of_le_one (by decide : 0 < 2)
      (sq_pos_of_pos (lt_of_lt_of_le (by positivity) hα_ge))
      (by nlinarith only [lt_of_lt_of_le (by positivity) hα_ge, hα_le_one])
  have hα2_ge : 1 / (4 ^ (a + 12) : ℝ) ≤ α ^ 2 := by
    have hT2_eq : (T : ℝ) ^ 2 = (4 : ℝ) ^ (a + 12) := by
      dsimp [T]; push_cast; rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        show (a + 12) * 2 = 2 * (a + 12) by ring]
    rw [← hT2_eq, ← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hα_ge 2
  have hρ := hP.maxMixingRate_mem_Ioo (by decide : 0 < 2)
  obtain ⟨h2τ, hmax, hη_le⟩ := markov_coro_horizon_alg hC ha hT_ge4 hcube hlog1 hlog_le hρ.1 hρ.2
    hτ1 (slowestMixingTime_le_mul_of_le m (a + 12) hm hα2_ge)
  exact ⟨T, η, by omega, by dsimp [η]; positivity, rfl, hτ1, h2τ, hmax, hη_le⟩

/-- For any $C \ge 1$, there exists a step-size $\eta > 0$ satisfying
$\eta \le \frac{1}{C \, \tau((2 \eta)^2) \cdot 1^2 \cdot 2}$ and $1 \le \tau((2 \eta)^2)$. -/
theorem exists_markov_stepSize_le_inv_slowestMixingTime {C : ℝ} (hC : 1 ≤ C) :
    ∃ η : ℝ, 0 < η ∧
      1 ≤ witnessTransition_isIrreducibleAperiodic.slowestMixingTime
        (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) ∧
      η ≤ 1 / (C * (witnessTransition_isIrreducibleAperiodic.slowestMixingTime
        (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) : ℝ) * 1 ^ 2 * 2) := by
  obtain ⟨_, η, _, hη0, _, hτ1, _, _, hη_le⟩ := exists_markov_coro_horizon hC
  exact ⟨η, hη0, hτ1, hη_le⟩

/-- Joint intended-domain non-vacuity for Markovian `FedHSA` (Lemmas 3–7, Theorem 2, Corollary 1)
on a non-degenerate heterogeneous 2-agent 2D system with distinct non-i.i.d. Markov chains. -/
theorem exists_nondegenerate_markov_fedhsa_system :
    ∃ (H : ℕ) (L μ : ℝ) (σ_vec : Fin 2 → ℝ) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (G : Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (θ_star : EuclideanSpace ℝ (Fin 2)) (o : Fin 2 → ℕ → (Fin 2 → ℕ → Fin 2) → Fin 2)
      (P_meas : Measure (Fin 2 → ℕ → Fin 2)) (hP : IsIrreducibleAperiodicFamily P),
      1 < H ∧ IsProbabilityMeasure P_meas ∧ IsSmoothNoisyOp G L σ_vec ∧
      avgTrueOp G hP.stationaryDist θ_star = 0 ∧
      IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ ∧
      AreAgentsIndependent o P_meas ∧ IsMarkovChainSampling hP o P_meas ∧
      localTrueOp G hP.stationaryDist 0 θ_star ≠ 0 ∧
      localTrueOp G hP.stationaryDist 0 θ_star ≠ localTrueOp G hP.stationaryDist 1 θ_star ∧
      P 0 ≠ P 1 ∧ (∀ i : Fin 2, P i 0 ≠ P i 1) ∧
      (∀ i : Fin 2, P_meas.map (o i 0) ≠ (hP.isProbDist_stationaryDist i).toPMF.toMeasure) ∧
      (∀ C : ℝ, 1 ≤ C → ∃ η : ℝ, 0 < η ∧
        1 ≤ hP.slowestMixingTime (by decide : 0 < 2) (effectiveStepSize H η 1 ^ 2) ∧
        η ≤ μ / (C * (hP.slowestMixingTime (by decide : 0 < 2)
          (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 * (H : ℝ))) ∧
      (∀ C : ℝ, 1 ≤ C → ∃ (T : ℕ) (η : ℝ), 2 ≤ T ∧ 0 < η ∧
        η = 4 * Real.log (4 * (T : ℝ)) / (μ * (H : ℝ) * (T : ℝ)) ∧
        2 * hP.slowestMixingTime (by decide : 0 < 2) (effectiveStepSize H η 1 ^ 2) ≤ T ∧
        (L ^ 2 / μ ^ 2) * max (4 * C * (hP.slowestMixingTime (by decide : 0 < 2)
            (effectiveStepSize H η 1 ^ 2) : ℝ) * Real.log (4 * (T : ℝ)))
          (2 * (H : ℝ) * (1 - hP.maxMixingRate (by decide : 0 < 2)) / (hP.slowestMixingTime
            (by decide : 0 < 2) (effectiveStepSize H η 1 ^ 2) : ℝ)) ≤ (T : ℝ) ∧
        η ≤ μ / (C * (hP.slowestMixingTime (by decide : 0 < 2)
          (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 * (H : ℝ))) := by
  refine ⟨2, 1, 1, (fun _ ↦ 3), witnessTransition, witnessOp, 0, witnessObs,
    witnessMarkovMeasure, witnessTransition_isIrreducibleAperiodic, by decide,
    instIsProbabilityMeasureWitnessMarkovMeasure, witnessOp_isSmoothNoisyOp,
    witnessOp_avgTrueOp_zero, witnessOp_isOnePointStronglyMonotone,
    witnessObs_areAgentsIndependent, witnessObs_isMarkovChainSampling,
    witnessOp_heterogeneous.1, witnessOp_heterogeneous.2, witnessTransition_zero_ne_one,
    witnessTransition_rows_ne, witnessMarkovMeasure_isNonstationary, ?_, ?_⟩
  · intro C hC; obtain ⟨η, hη0, hτ1, hη_le⟩ := exists_markov_stepSize_le_inv_slowestMixingTime hC
    exact ⟨η, hη0, hτ1, by simpa using hη_le⟩
  · intro C hC; obtain ⟨T, η, hT2, hη0, hη_eq, _, h2τ, hmax, hη_le⟩ := exists_markov_coro_horizon hC
    refine ⟨T, η, hT2, hη0, by simpa using hη_eq, h2τ, ?_, by simpa using hη_le⟩
    norm_num at hmax ⊢; exact hmax

/-- Joint intended-domain non-vacuity for i.i.d. stationary `FedHSA` (Lemma 2, Theorem 1)
on the same heterogeneous 2-agent 2D system over `witnessIIDMeasure` for every $C \ge 1$. -/
theorem exists_nondegenerate_iid_fedhsa_system :
    ∃ (H : ℕ) (L μ : ℝ) (σ_vec : Fin 2 → ℝ) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (G : Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (θ_star : EuclideanSpace ℝ (Fin 2)) (o : Fin 2 → ℕ → (Fin 2 → ℕ → Fin 2) → Fin 2)
      (P_meas : Measure (Fin 2 → ℕ → Fin 2)) (hP : IsIrreducibleAperiodicFamily P),
      1 < H ∧ IsProbabilityMeasure P_meas ∧ IsSmoothNoisyOp G L σ_vec ∧
      avgTrueOp G hP.stationaryDist θ_star = 0 ∧
      IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ ∧
      AreAgentsIndependent o P_meas ∧ IsIIDStationarySampling hP o P_meas ∧
      localTrueOp G hP.stationaryDist 0 θ_star ≠ 0 ∧
      localTrueOp G hP.stationaryDist 0 θ_star ≠ localTrueOp G hP.stationaryDist 1 θ_star ∧
      P 0 ≠ P 1 ∧ (∀ i : Fin 2, P i 0 ≠ P i 1) ∧
      (∀ C : ℝ, 1 ≤ C → ∃ η : ℝ, 0 < η ∧
        0 ≤ effectiveStepSize H η 1 ∧ η ≤ μ / (2 * C * L ^ 2 * (H : ℝ))) := by
  refine ⟨2, 1, 1, (fun _ ↦ 3), witnessTransition, witnessOp, 0, witnessObs,
    witnessIIDMeasure, witnessTransition_isIrreducibleAperiodic, by decide,
    instIsProbabilityMeasureWitnessIIDMeasure, witnessOp_isSmoothNoisyOp,
    witnessOp_avgTrueOp_zero, witnessOp_isOnePointStronglyMonotone,
    witnessObs_areAgentsIndependent_iid, witnessObs_isIIDStationarySampling,
    witnessOp_heterogeneous.1, witnessOp_heterogeneous.2, witnessTransition_zero_ne_one,
    witnessTransition_rows_ne, fun C hC ↦ ?_⟩
  refine ⟨1 / (4 * C), by positivity, by rw [effectiveStepSize_apply, mul_one]; positivity,
    le_of_eq (by norm_num; ring)⟩

end JointWitnesses

end Papers.arxiv_2504_11645
