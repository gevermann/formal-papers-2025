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

public import PaperLib.Probability.MarkovChain.GeometricMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Problem Setting, Working Assumptions, and the `FedHSA` Algorithm

Core definitions, canonical carriers, standing assumptions, mixing-time quantities, vanilla
`Local SA`, and the proposed `FedHSA` algorithm for Feng Zhu, Robert W. Heath Jr., and Aritra
Mitra, *"Achieving Tighter Finite-Time Rates for Heterogeneous Federated Stochastic Approximation
under Markovian Sampling"*, `arXiv:2504.11645v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11645`:
  * `localTrueOp`, `avgTrueOp`, `localTrueOp_eq_integral`: local and global operators on
    `EuclideanSpace ℝ (Fin d)`.
  * `IsSmoothNoisyOp`, `IsOnePointStronglyMonotone`, `IsIrreducibleAperiodicFamily`,
    `AreAgentsIndependent`: Working Assumptions 1–4.
  * `IsIrreducibleAperiodicFamily.stationaryDist`, `IsIrreducibleAperiodicFamily.mixingConst`,
    `IsIrreducibleAperiodicFamily.mixingRate`, `IsIrreducibleAperiodicFamily.eqn_tv_vec`,
    `IsIrreducibleAperiodicFamily.eqn_tv_measure`, `agentMixingTime`,
    `IsIrreducibleAperiodicFamily.slowestMixingTime`, `IsIrreducibleAperiodicFamily.maxMixingRate`.
  * `IsIIDStationarySampling`, `IsMarkovChainSampling`, `noiseParam`.
  * `affineLocalOp`, `vanillaLocalStep`, `vanillaGlobal`, `avgMatrix`, `avgSqMatrix`, `avgVec`,
    `localAffineRoot`, `globalAffineRoot`, `hetBiasVec`: noiseless affine `Local SA` model.
  * `noisyGlobalOp`, `fedhsaLocalStep`, `fedhsaDelta`, `fedhsaGlobal`, `fedhsaLocal`,
    `fedhsaMSE`, `effectiveStepSize`, `fedhsaGlobal_succ_sub`, `historyTuple`,
    `exists_fedhsaGlobal_eq_comp_historyTuple`, `exists_fedhsaLocal_eq_comp_historyTuple`,
    `noiselessFedHSALocalStep`, `noiselessFedHSAGlobal`, `noiselessFedHSAGlobal_eq_root`.

## Source correspondence

`arxiv_v1.tex`:
* `\label{prob::average_operator}` (L140–143, L229): `localTrueOp`, `avgTrueOp`,
  `localTrueOp_eq_integral`.
* `\label{ass::smoothness}`, `\label{eqn::uniform_bound}` (L233–242): `IsSmoothNoisyOp`.
* `\label{ass::strong_monotonicity}` (L267–272): `IsOnePointStronglyMonotone`.
* `\label{ass::irreducible}`, `\label{eqn::tv}` (L278–289): `IsIrreducibleAperiodicFamily`,
  `IsIrreducibleAperiodicFamily.eqn_tv_vec`, `IsIrreducibleAperiodicFamily.eqn_tv_measure`,
  `agentMixingTime`, `IsIrreducibleAperiodicFamily.slowestMixingTime`,
  `IsIrreducibleAperiodicFamily.maxMixingRate`.
* `\label{ass::independence}` (L292–295): `AreAgentsIndependent`, `IsIIDStationarySampling`,
  `IsMarkovChainSampling`.
* `\label{eqn:localSA}` (L302–312): `affineLocalOp`, `vanillaLocalStep`, `vanillaGlobal`,
  `hetBiasVec`.
* `\label{algo:FedHSA}`, `\label{eqn::simple_average}` (L316–358,
  L928–931): `noisyGlobalOp`, `fedhsaLocalStep`, `fedhsaDelta`, `fedhsaGlobal`, `fedhsaLocal`,
  `fedhsaMSE`, `fedhsaGlobal_succ_sub`, `noiselessFedHSAGlobal_eq_root`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11645

open scoped BigOperators Matrix NNReal ENNReal Topology InnerProductSpace
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 1. Local and global stochastic approximation operators -/

section Operators

variable {d M : ℕ} {S : Type*} [Fintype S]

/-- Local true operator $\bar G_i(\theta) = \mathbb{E}_{o \sim \mu_i}[G_i(\theta, o)]
= \sum_{o \in \mathcal{S}} \mu_i(o) G_i(\theta, o)$ for agent $i \in [M]$. -/
noncomputable def localTrueOp
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (μ_dist : Fin M → S → ℝ) (i : Fin M) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ s : S, μ_dist i s • G i θ s

theorem localTrueOp_def
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (μ_dist : Fin M → S → ℝ) :
    localTrueOp G μ_dist = fun i θ ↦ ∑ s : S, μ_dist i s • G i θ s := by rfl

@[simp]
theorem localTrueOp_apply
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (μ_dist : Fin M → S → ℝ) (i : Fin M) (θ : EuclideanSpace ℝ (Fin d)) :
    localTrueOp G μ_dist i θ = ∑ s : S, μ_dist i s • G i θ s := by rfl

/-- Average global true operator $\bar G(\theta) = \frac{1}{M} \sum_{i=1}^M \bar G_i(\theta)$. -/
noncomputable def avgTrueOp
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (μ_dist : Fin M → S → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (M : ℝ)) • ∑ i : Fin M, localTrueOp G μ_dist i θ

theorem avgTrueOp_def
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (μ_dist : Fin M → S → ℝ) :
    avgTrueOp G μ_dist = fun θ ↦ (1 / (M : ℝ)) • ∑ i : Fin M, localTrueOp G μ_dist i θ := by rfl

@[simp]
theorem avgTrueOp_apply
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (μ_dist : Fin M → S → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    avgTrueOp G μ_dist θ = (1 / (M : ℝ)) • ∑ i : Fin M, localTrueOp G μ_dist i θ := by rfl

/-- Bridge identifying `localTrueOp` with the Bochner integral
$\int_S G_i(\theta, s)\, d\mu_i(s)$ over the probability measure induced by `μ_dist i`. -/
theorem localTrueOp_eq_integral [MeasurableSpace S] [MeasurableSingletonClass S]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {μ_dist : Fin M → S → ℝ} {i : Fin M} (hμ : IsProbDist (μ_dist i))
    (θ : EuclideanSpace ℝ (Fin d)) :
    localTrueOp G μ_dist i θ = ∫ s : S, G i θ s ∂hμ.toPMF.toMeasure := by
  rw [integral_fintype Integrable.of_finite, localTrueOp_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  have hmeas : hμ.toPMF.toMeasure.real {s} = μ_dist i s := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s),
      hμ.toReal_toPMF_apply]
  rw [hmeas]

end Operators

/-! ### 2. Working Assumptions 1–4 and geometric mixing times -/

section Assumptions

/-- Working Assumption 1 (Lipschitzness and linear growth): there exist $L \ge 1$ and
$\sigma_i \ge 1$ for each agent $i \in [M]$ such that $G_i(\cdot, o)$ is $L$-Lipschitz and
$\|G_i(\theta, o)\|_2 \le L(\|\theta\|_2 + \sigma_i)$ for all $\theta \in \mathbb{R}^d$ and
$o \in \mathcal{S}$. -/
def IsSmoothNoisyOp {d M : ℕ} {S : Type*}
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (L : ℝ) (σ_vec : Fin M → ℝ) : Prop :=
  1 ≤ L ∧ (∀ i : Fin M, 1 ≤ σ_vec i) ∧
    (∀ (i : Fin M) (o : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)),
      ‖G i θ₁ o - G i θ₂ o‖ ≤ L * ‖θ₁ - θ₂‖) ∧
    (∀ (i : Fin M) (o : S) (θ : EuclideanSpace ℝ (Fin d)),
      ‖G i θ o‖ ≤ L * (‖θ‖ + σ_vec i))

theorem isSmoothNoisyOp_def {d M : ℕ} {S : Type*}
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (L : ℝ) (σ_vec : Fin M → ℝ) :
    IsSmoothNoisyOp G L σ_vec =
      (1 ≤ L ∧ (∀ i : Fin M, 1 ≤ σ_vec i) ∧
        (∀ (i : Fin M) (o : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)),
          ‖G i θ₁ o - G i θ₂ o‖ ≤ L * ‖θ₁ - θ₂‖) ∧
        (∀ (i : Fin M) (o : S) (θ : EuclideanSpace ℝ (Fin d)),
          ‖G i θ o‖ ≤ L * (‖θ‖ + σ_vec i))) := by rfl

@[simp]
theorem isSmoothNoisyOp_iff {d M : ℕ} {S : Type*}
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} :
    IsSmoothNoisyOp G L σ_vec ↔
      1 ≤ L ∧ (∀ i : Fin M, 1 ≤ σ_vec i) ∧
        (∀ (i : Fin M) (o : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)),
          ‖G i θ₁ o - G i θ₂ o‖ ≤ L * ‖θ₁ - θ₂‖) ∧
        (∀ (i : Fin M) (o : S) (θ : EuclideanSpace ℝ (Fin d)),
          ‖G i θ o‖ ≤ L * (‖θ‖ + σ_vec i)) := Iff.rfl

theorem IsSmoothNoisyOp.one_le_L {d M : ℕ} {S : Type*}
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (h : IsSmoothNoisyOp G L σ_vec) : 1 ≤ L := h.1

theorem IsSmoothNoisyOp.one_le_sigma {d M : ℕ} {S : Type*}
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (h : IsSmoothNoisyOp G L σ_vec) (i : Fin M) :
    1 ≤ σ_vec i := h.2.1 i

theorem IsSmoothNoisyOp.lipschitz {d M : ℕ} {S : Type*}
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (h : IsSmoothNoisyOp G L σ_vec)
    (i : Fin M) (o : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖G i θ₁ o - G i θ₂ o‖ ≤ L * ‖θ₁ - θ₂‖ := h.2.2.1 i o θ₁ θ₂

theorem IsSmoothNoisyOp.growth {d M : ℕ} {S : Type*}
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (h : IsSmoothNoisyOp G L σ_vec)
    (i : Fin M) (o : S) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖G i θ o‖ ≤ L * (‖θ‖ + σ_vec i) := h.2.2.2 i o θ

/-- Working Assumption 2 (1-point strong monotonicity): $\mu \in (0, 1]$ and
$\langle \theta - \theta^\star, \bar G(\theta) - \bar G(\theta^\star) \rangle \le
-\mu \|\theta - \theta^\star\|_2^2$ for all $\theta \in \mathbb{R}^d$. -/
def IsOnePointStronglyMonotone {d : ℕ}
    (barG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ_star : EuclideanSpace ℝ (Fin d)) (μ_mono : ℝ) : Prop :=
  0 < μ_mono ∧ μ_mono ≤ 1 ∧
    ∀ θ : EuclideanSpace ℝ (Fin d),
      ⟪θ - θ_star, barG θ - barG θ_star⟫_ℝ ≤ -μ_mono * ‖θ - θ_star‖ ^ 2

theorem isOnePointStronglyMonotone_def {d : ℕ}
    (barG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ_star : EuclideanSpace ℝ (Fin d)) (μ_mono : ℝ) :
    IsOnePointStronglyMonotone barG θ_star μ_mono =
      (0 < μ_mono ∧ μ_mono ≤ 1 ∧
        ∀ θ : EuclideanSpace ℝ (Fin d),
          ⟪θ - θ_star, barG θ - barG θ_star⟫_ℝ ≤ -μ_mono * ‖θ - θ_star‖ ^ 2) := by rfl

@[simp]
theorem isOnePointStronglyMonotone_iff {d : ℕ}
    {barG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ} :
    IsOnePointStronglyMonotone barG θ_star μ_mono ↔
      0 < μ_mono ∧ μ_mono ≤ 1 ∧
        ∀ θ : EuclideanSpace ℝ (Fin d),
          ⟪θ - θ_star, barG θ - barG θ_star⟫_ℝ ≤ -μ_mono * ‖θ - θ_star‖ ^ 2 := Iff.rfl

theorem IsOnePointStronglyMonotone.mu_pos {d : ℕ}
    {barG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (h : IsOnePointStronglyMonotone barG θ_star μ_mono) : 0 < μ_mono := h.1

theorem IsOnePointStronglyMonotone.mu_le_one {d : ℕ}
    {barG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (h : IsOnePointStronglyMonotone barG θ_star μ_mono) : μ_mono ≤ 1 := h.2.1

theorem IsOnePointStronglyMonotone.inner_le {d : ℕ}
    {barG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (h : IsOnePointStronglyMonotone barG θ_star μ_mono) (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪θ - θ_star, barG θ - barG θ_star⟫_ℝ ≤ -μ_mono * ‖θ - θ_star‖ ^ 2 := h.2.2 θ

theorem IsOnePointStronglyMonotone.inner_le_of_root {d : ℕ}
    {barG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (h : IsOnePointStronglyMonotone barG θ_star μ_mono) (hroot : barG θ_star = 0)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪θ - θ_star, barG θ⟫_ℝ ≤ -μ_mono * ‖θ - θ_star‖ ^ 2 := by
  simpa [hroot] using h.inner_le θ

/-- Working Assumption 3: each agent $i \in [M]$ has a time-homogeneous Markov chain on the common
finite state space $\mathcal{S}$ whose transition matrix $P_i$ is row-stochastic, irreducible, and
aperiodic. -/
def IsIrreducibleAperiodicFamily {M : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (P : Fin M → Matrix S S ℝ) : Prop :=
  ∀ i : Fin M, IsStochasticMatrix (P i) ∧ (P i).IsIrreducible ∧ (P i).IsAperiodic

theorem isIrreducibleAperiodicFamily_def {M : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (P : Fin M → Matrix S S ℝ) :
    IsIrreducibleAperiodicFamily P =
      ∀ i : Fin M, IsStochasticMatrix (P i) ∧ (P i).IsIrreducible ∧ (P i).IsAperiodic := by rfl

@[simp]
theorem isIrreducibleAperiodicFamily_iff {M : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {P : Fin M → Matrix S S ℝ} :
    IsIrreducibleAperiodicFamily P ↔
      ∀ i : Fin M, IsStochasticMatrix (P i) ∧ (P i).IsIrreducible ∧ (P i).IsAperiodic := Iff.rfl

section ChainProperties

variable {M : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {P : Fin M → Matrix S S ℝ}

theorem IsIrreducibleAperiodicFamily.isStochasticMatrix
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) : IsStochasticMatrix (P i) := (hP i).1

theorem IsIrreducibleAperiodicFamily.isIrreducible
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) : (P i).IsIrreducible := (hP i).2.1

theorem IsIrreducibleAperiodicFamily.isAperiodic
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) : (P i).IsAperiodic := (hP i).2.2

theorem IsIrreducibleAperiodicFamily.isPrimitive
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) : (P i).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (P i)).mpr ⟨(hP i).2.1, (hP i).2.2⟩

theorem IsIrreducibleAperiodicFamily.isUnichain [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) : (P i).IsUnichain :=
  (hP.isIrreducible i).isUnichain (hP.isStochasticMatrix i)

/-- Unique stationary probability distribution $\mu_i$ of agent $i$'s Markov chain
$\mathcal{M}_i$. -/
noncomputable def IsIrreducibleAperiodicFamily.stationaryDist [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) : S → ℝ :=
  (hP.isUnichain i).stationary

theorem IsIrreducibleAperiodicFamily.stationaryDist_def [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) :
    hP.stationaryDist i = (hP.isUnichain i).stationary := by rfl

theorem IsIrreducibleAperiodicFamily.isProbDist_stationaryDist [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) :
    IsProbDist (hP.stationaryDist i) :=
  (hP.isUnichain i).isProbDist_stationary

theorem IsIrreducibleAperiodicFamily.isStationaryMeasure_stationaryDist [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) :
    IsStationaryMeasure (P i) (hP.stationaryDist i) :=
  (hP.isUnichain i).isStationaryMeasure_stationary

/-- Markov transition kernel $\kappa_i$ on $\mathcal{S}$ induced by $P_i$. -/
noncomputable def IsIrreducibleAperiodicFamily.markovKernel
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) : Kernel S S :=
  Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic (hP.isStochasticMatrix i))

theorem IsIrreducibleAperiodicFamily.markovKernel_def
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) :
    hP.markovKernel i =
      Matrix.rowStochastic.toKernel
        (IsStochasticMatrix.toRowStochastic (hP.isStochasticMatrix i)) := by rfl

instance instIsMarkovKernelAgent [MeasurableSpace S] [MeasurableSingletonClass S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) :
    IsMarkovKernel (hP.markovKernel i) := by
  rw [IsIrreducibleAperiodicFamily.markovKernel_def]
  infer_instance

theorem IsIrreducibleAperiodicFamily.markovKernel_pow_apply_singleton
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) (t : ℕ) (s y : S) :
    ((hP.markovKernel i ^ t) s) {y} = ENNReal.ofReal ((P i ^ t) s y) := by
  rw [IsIrreducibleAperiodicFamily.markovKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow]
  have hval : (IsStochasticMatrix.toRowStochastic (hP.isStochasticMatrix i)).val =
      (P i).map Real.toNNReal := rfl
  have hpow_map : ∀ (n : ℕ) (a b : S),
      (((P i).map Real.toNNReal ^ n) a b : ℝ) = (P i ^ n) a b := by
    intro n
    induction n with
    | zero =>
      intro a b
      by_cases hab : a = b <;> simp [hab]
    | succ n ih =>
      intro a b
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [NNReal.coe_mul, ih a z, Matrix.map_apply,
        Real.coe_toNNReal _ ((hP.isStochasticMatrix i).nonneg z b)]
  have hnn : 0 ≤ (P i ^ t) s y := ((hP.isStochasticMatrix i).pow t).nonneg s y
  rw [hval, ENNReal.ofReal_eq_coe_nnreal hnn]
  congr 1
  ext
  exact hpow_map t s y

/-- Canonical geometric mixing constant $c_i = 2 \ge 1$ for agent $i$. -/
def IsIrreducibleAperiodicFamily.mixingConst
    (_hP : IsIrreducibleAperiodicFamily P) (_i : Fin M) : ℝ := 2

@[simp]
theorem IsIrreducibleAperiodicFamily.mixingConst_apply
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) : hP.mixingConst i = 2 := by rfl

theorem IsIrreducibleAperiodicFamily.one_le_mixingConst
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) : 1 ≤ hP.mixingConst i := by
  simp

/-- Canonical geometric mixing rate $\rho_i \in (0, 1)$ for agent $i$. -/
noncomputable def IsIrreducibleAperiodicFamily.mixingRate [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) : ℝ :=
  (hP.isPrimitive i).geomMixingRate (hP.isStochasticMatrix i)

theorem IsIrreducibleAperiodicFamily.mixingRate_def [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) :
    hP.mixingRate i = (hP.isPrimitive i).geomMixingRate (hP.isStochasticMatrix i) := by rfl

theorem IsIrreducibleAperiodicFamily.mixingRate_mem_Ioo [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) :
    hP.mixingRate i ∈ Set.Ioo (0 : ℝ) 1 :=
  (hP.isPrimitive i).geomMixingRate_mem_Ioo (hP.isStochasticMatrix i)

/-- Geometric mixing bound (Eq. (3) in vector TV form) implied by Assumption 3: for every agent
$i \in [M]$, initial state $s \in \mathcal{S}$, and $t \in \mathbb{N}$,
$d_{\mathrm{TV}}((P_i^t)_{s, \cdot}, \mu_i) \le c_i \rho_i^t$. -/
theorem IsIrreducibleAperiodicFamily.eqn_tv_vec [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) (s : S) (t : ℕ) :
    tvDistVec ((P i ^ t) s) (hP.stationaryDist i) ≤
      hP.mixingConst i * (hP.mixingRate i) ^ t := by
  rw [hP.mixingConst_apply, hP.mixingRate_def]
  exact (hP.isPrimitive i).tvDistVec_pow_row_le_two_mul_geomMixingRate_pow
    (hP.isStochasticMatrix i) (hP.isStationaryMeasure_stationaryDist i)
    (hP.isProbDist_stationaryDist i) t s

/-- Measure-theoretic version of Eq. (3) in terms of normalized `MeasureTheory.tvDist`. -/
theorem IsIrreducibleAperiodicFamily.eqn_tv_measure [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (hP : IsIrreducibleAperiodicFamily P) (i : Fin M) (s : S) (t : ℕ) :
    (1 / 2 : ℝ) *
      MeasureTheory.tvDist (((hP.markovKernel i) ^ t) s)
        (hP.isProbDist_stationaryDist i).toPMF.toMeasure ≤
      hP.mixingConst i * (hP.mixingRate i) ^ t := by
  classical
  have hrow_prob : IsProbDist ((P i ^ t) s) := by
    rw [isProbDist_iff]
    exact ⟨fun y ↦ ((hP.isStochasticMatrix i).pow t).nonneg s y,
      ((hP.isStochasticMatrix i).pow t).row_sum s⟩
  have hmeas_eq : (((hP.markovKernel i) ^ t) s) = hrow_prob.toPMF.toMeasure := by
    ext A _hA
    let FA : Finset S := univ.filter (· ∈ A)
    have hU : (⋃ y ∈ FA, ({y} : Set S)) = A := by
      ext y; simp [FA]
    rw [← hU, MeasureTheory.measure_biUnion_finset
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun y _ ↦ measurableSet_singleton y),
      MeasureTheory.measure_biUnion_finset
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun y _ ↦ measurableSet_singleton y)]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hP.markovKernel_pow_apply_singleton, PMF.toMeasure_apply_singleton _ y
      (measurableSet_singleton y), hrow_prob.toPMF_apply]
  rw [hmeas_eq, ← two_mul_tvDistVec_eq_tvDist hrow_prob (hP.isProbDist_stationaryDist i)]
  linarith [hP.eqn_tv_vec i s t]

/-- Precision-$\varepsilon$ mixing time $\tau_i(\varepsilon) = \min\{t \in \mathbb{N} :
c_i \rho_i^t \le \varepsilon\}$. -/
noncomputable def agentMixingTime (c ρ ε : ℝ) : ℕ :=
  sInf {t : ℕ | c * ρ ^ t ≤ ε}

theorem agentMixingTime_def (c ρ ε : ℝ) :
    agentMixingTime c ρ ε = sInf {t : ℕ | c * ρ ^ t ≤ ε} := by rfl

/-- Slowest mixing time across agents $\tau(\varepsilon) = \max_{i \in [M]} \tau_i(\varepsilon)$. -/
noncomputable def IsIrreducibleAperiodicFamily.slowestMixingTime [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (hM : 0 < M) (ε : ℝ) : ℕ :=
  (@univ (Fin M) _).sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) fun i ↦
    agentMixingTime (hP.mixingConst i) (hP.mixingRate i) ε

theorem IsIrreducibleAperiodicFamily.slowestMixingTime_def [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (hM : 0 < M) (ε : ℝ) :
    hP.slowestMixingTime hM ε =
      (@univ (Fin M) _).sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) fun i ↦
        agentMixingTime (hP.mixingConst i) (hP.mixingRate i) ε := by rfl

/-- Slowest contraction factor across agents $\rho = \max_{i \in [M]} \rho_i$. -/
noncomputable def IsIrreducibleAperiodicFamily.maxMixingRate [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (hM : 0 < M) : ℝ :=
  (@univ (Fin M) _).sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) hP.mixingRate

theorem IsIrreducibleAperiodicFamily.maxMixingRate_def [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (hM : 0 < M) :
    hP.maxMixingRate hM =
      (@univ (Fin M) _).sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
        hP.mixingRate := by rfl

theorem IsIrreducibleAperiodicFamily.mixingRate_le_maxMixingRate [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (hM : 0 < M) (i : Fin M) :
    hP.mixingRate i ≤ hP.maxMixingRate hM := by
  rw [hP.maxMixingRate_def]
  exact le_sup' hP.mixingRate (mem_univ i)

theorem IsIrreducibleAperiodicFamily.maxMixingRate_mem_Ioo [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (hM : 0 < M) :
    hP.maxMixingRate hM ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [hP.maxMixingRate_def]
  have hne := univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  refine ⟨?_, ?_⟩
  · exact (hP.mixingRate_mem_Ioo ⟨0, hM⟩).1.trans_le (le_sup' hP.mixingRate (mem_univ ⟨0, hM⟩))
  · rw [sup'_lt_iff hne]
    exact fun i _ ↦ (hP.mixingRate_mem_Ioo i).2

theorem IsIrreducibleAperiodicFamily.agentMixingTime_le_slowestMixingTime [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (hM : 0 < M) (i : Fin M) (ε : ℝ) :
    agentMixingTime (hP.mixingConst i) (hP.mixingRate i) ε ≤ hP.slowestMixingTime hM ε := by
  rw [hP.slowestMixingTime_def]
  exact le_sup' (fun j ↦ agentMixingTime (hP.mixingConst j) (hP.mixingRate j) ε) (mem_univ i)

private lemma exists_mixingConst_mul_pow_le {c ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) : ∃ t : ℕ, c * ρ ^ t ≤ ε := by
  have htend : Tendsto (fun t : ℕ ↦ c * ρ ^ t) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
  obtain ⟨t, ht⟩ := ((tendsto_order.mp htend).2 ε hε).exists
  exact ⟨t, ht.le⟩

/-- For any $\varepsilon > 0$ and $t \ge \tau(\varepsilon)$, $c_i \rho_i^t \le \varepsilon$ for
every agent $i \in [M]$. -/
theorem IsIrreducibleAperiodicFamily.mixingConst_mul_mixingRate_pow_le_of_ge_slowestMixingTime
    [Nonempty S] (hP : IsIrreducibleAperiodicFamily P) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε)
    (i : Fin M) {t : ℕ} (ht : hP.slowestMixingTime hM ε ≤ t) :
    hP.mixingConst i * (hP.mixingRate i) ^ t ≤ ε := by
  have hρ := hP.mixingRate_mem_Ioo i
  set τ_i := agentMixingTime (hP.mixingConst i) (hP.mixingRate i) ε
  have hτ_le : τ_i ≤ t := (hP.agentMixingTime_le_slowestMixingTime hM i ε).trans ht
  have hne : {n : ℕ | hP.mixingConst i * (hP.mixingRate i) ^ n ≤ ε}.Nonempty :=
    exists_mixingConst_mul_pow_le hρ.1.le hρ.2 hε
  have hmem : hP.mixingConst i * (hP.mixingRate i) ^ τ_i ≤ ε := Nat.sInf_mem hne
  have hpow : (hP.mixingRate i) ^ t ≤ (hP.mixingRate i) ^ τ_i :=
    pow_le_pow_of_le_one hρ.1.le hρ.2.le hτ_le
  have hc_nn : 0 ≤ hP.mixingConst i := by simp
  exact (mul_le_mul_of_nonneg_left hpow hc_nn).trans hmem

/-- Whenever $0 < \varepsilon \le 1$, the slowest mixing time satisfies $1 \le \tau(\varepsilon)$
because $c_i \rho_i^0 = 2 > 1 \ge \varepsilon$. -/
theorem IsIrreducibleAperiodicFamily.one_le_slowestMixingTime_of_le_one [Nonempty S]
    (hP : IsIrreducibleAperiodicFamily P) (hM : 0 < M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ hP.slowestMixingTime hM ε := by
  let i₀ : Fin M := ⟨0, hM⟩
  have hρ := hP.mixingRate_mem_Ioo i₀
  have hne : {n : ℕ | hP.mixingConst i₀ * (hP.mixingRate i₀) ^ n ≤ ε}.Nonempty :=
    exists_mixingConst_mul_pow_le hρ.1.le hρ.2 hε0
  have hmem : hP.mixingConst i₀ * (hP.mixingRate i₀) ^
      agentMixingTime (hP.mixingConst i₀) (hP.mixingRate i₀) ε ≤ ε :=
    Nat.sInf_mem hne
  have hne_zero : agentMixingTime (hP.mixingConst i₀) (hP.mixingRate i₀) ε ≠ 0 := by
    intro h0
    rw [h0, pow_zero, mul_one, hP.mixingConst_apply] at hmem
    linarith
  exact (Nat.one_le_iff_ne_zero.mpr hne_zero).trans
    (hP.agentMixingTime_le_slowestMixingTime hM i₀ ε)

end ChainProperties

/-- Working Assumption 4 (Cross-agent statistical independence): the observation processes
$\{o_{i, t}\}_{t \in \mathbb{N}}$ across agents $i \in [M]$ are measurable and mutually
statistically independent under $\mathbb{P}$. -/
def AreAgentsIndependent {M : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (o : Fin M → ℕ → Ω → S) (P_meas : Measure Ω) : Prop :=
  (∀ (i : Fin M) (t : ℕ), Measurable (o i t)) ∧
    ProbabilityTheory.iIndepFun (fun (i : Fin M) ω (t : ℕ) ↦ o i t ω) P_meas

theorem areAgentsIndependent_def {M : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (o : Fin M → ℕ → Ω → S) (P_meas : Measure Ω) :
    AreAgentsIndependent o P_meas =
      ((∀ (i : Fin M) (t : ℕ), Measurable (o i t)) ∧
        ProbabilityTheory.iIndepFun (fun (i : Fin M) ω (t : ℕ) ↦ o i t ω) P_meas) := by rfl

@[simp]
theorem areAgentsIndependent_iff {M : ℕ} {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {o : Fin M → ℕ → Ω → S} {P_meas : Measure Ω} :
    AreAgentsIndependent o P_meas ↔
      (∀ (i : Fin M) (t : ℕ), Measurable (o i t)) ∧
        ProbabilityTheory.iIndepFun (fun (i : Fin M) ω (t : ℕ) ↦ o i t ω) P_meas := Iff.rfl

theorem AreAgentsIndependent.measurable {M : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {o : Fin M → ℕ → Ω → S} {P_meas : Measure Ω}
    (h : AreAgentsIndependent o P_meas) (i : Fin M) (t : ℕ) : Measurable (o i t) := h.1 i t

theorem AreAgentsIndependent.iIndepFun {M : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {o : Fin M → ℕ → Ω → S} {P_meas : Measure Ω}
    (h : AreAgentsIndependent o P_meas) :
    ProbabilityTheory.iIndepFun (fun (i : Fin M) ω (t : ℕ) ↦ o i t ω) P_meas := h.2

/-- Pairwise statistical independence between any two distinct agents $i \neq j \in [M]$. -/
theorem AreAgentsIndependent.indepFun_pair {M : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {o : Fin M → ℕ → Ω → S} {P_meas : Measure Ω}
    (h : AreAgentsIndependent o P_meas) {i j : Fin M} (hij : i ≠ j) :
    ProbabilityTheory.IndepFun (fun ω (t : ℕ) ↦ o i t ω) (fun ω (t : ℕ) ↦ o j t ω) P_meas :=
  h.2.indepFun hij

/-- I.i.d. stationary sampling model: for each agent $i \in [M]$, the observations
$\{o_{i, t}\}_{t \in \mathbb{N}}$ are i.i.d. with law equal to the stationary distribution $\mu_i$
of $\mathcal{M}_i$. -/
def IsIIDStationarySampling {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (o : Fin M → ℕ → Ω → S) (P_meas : Measure Ω) : Prop :=
  ∀ i : Fin M, ProbabilityTheory.iIndepFun (fun (t : ℕ) ω ↦ o i t ω) P_meas ∧
    ∀ t : ℕ, ProbabilityTheory.HasLaw (o i t)
      (hP.isProbDist_stationaryDist i).toPMF.toMeasure P_meas

theorem isIIDStationarySampling_def {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (o : Fin M → ℕ → Ω → S) (P_meas : Measure Ω) :
    IsIIDStationarySampling hP o P_meas =
      ∀ i : Fin M, ProbabilityTheory.iIndepFun (fun (t : ℕ) ω ↦ o i t ω) P_meas ∧
        ∀ t : ℕ, ProbabilityTheory.HasLaw (o i t)
          (hP.isProbDist_stationaryDist i).toPMF.toMeasure P_meas := by rfl

/-- Markovian trajectory sampling model: for each agent $i \in [M]$, the observation sequence
$\{o_{i, t}\}_{t \in \mathbb{N}}$ is generated sequentially from the time-homogeneous Markov chain
$\mathcal{M}_i$ (`TauCeti.Probability.markovChainLaw`). -/
def IsMarkovChainSampling {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (o : Fin M → ℕ → Ω → S) (P_meas : Measure Ω) : Prop :=
  ∀ i : Fin M,
    ProbabilityTheory.HasLaw (fun ω (t : ℕ) ↦ o i t ω)
      (TauCeti.Probability.markovChainLaw (P_meas.map (o i 0)) (hP.markovKernel i)) P_meas

theorem isMarkovChainSampling_def {M : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (o : Fin M → ℕ → Ω → S) (P_meas : Measure Ω) :
    IsMarkovChainSampling hP o P_meas =
      ∀ i : Fin M,
        ProbabilityTheory.HasLaw (fun ω (t : ℕ) ↦ o i t ω)
          (TauCeti.Probability.markovChainLaw (P_meas.map (o i 0))
            (hP.markovKernel i)) P_meas := by rfl

/-- Combined noise and root scale parameter
$\sigma = \max\{\max_{i \in [M]} \sigma_i, \|\theta^\star\|_2, 1\}$. -/
noncomputable def noiseParam {d M : ℕ} (hM : 0 < M) (σ_vec : Fin M → ℝ)
    (θ_star : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max ((@univ (Fin M) _).sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) σ_vec)
    (max ‖θ_star‖ 1)

theorem noiseParam_def {d M : ℕ} (hM : 0 < M) (σ_vec : Fin M → ℝ)
    (θ_star : EuclideanSpace ℝ (Fin d)) :
    noiseParam hM σ_vec θ_star =
      max ((@univ (Fin M) _).sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) σ_vec)
        (max ‖θ_star‖ 1) := by rfl

theorem one_le_noiseParam {d M : ℕ} (hM : 0 < M) (σ_vec : Fin M → ℝ)
    (θ_star : EuclideanSpace ℝ (Fin d)) :
    1 ≤ noiseParam hM σ_vec θ_star := by
  rw [noiseParam_def]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem norm_root_le_noiseParam {d M : ℕ} (hM : 0 < M) (σ_vec : Fin M → ℝ)
    (θ_star : EuclideanSpace ℝ (Fin d)) :
    ‖θ_star‖ ≤ noiseParam hM σ_vec θ_star := by
  rw [noiseParam_def]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem sigma_le_noiseParam {d M : ℕ} (hM : 0 < M) (σ_vec : Fin M → ℝ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    σ_vec i ≤ noiseParam hM σ_vec θ_star := by
  rw [noiseParam_def]
  exact (le_sup' σ_vec (mem_univ i)).trans (le_max_left _ _)

end Assumptions

/-! ### 3. Vanilla `Local SA` affine linear model (Section 2.2) -/

section VanillaLocalSA

variable {d M : ℕ}

/-- Affine local true operator $\bar G_i(\theta) = \bar A_i \theta - \bar b_i$ on
`EuclideanSpace ℝ (Fin d)`. -/
def affineLocalOp (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (barA i *ᵥ θ.ofLp - (barB i).ofLp)

@[simp]
theorem affineLocalOp_apply (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) (θ : EuclideanSpace ℝ (Fin d)) :
    affineLocalOp barA barB i θ = WithLp.toLp 2 (barA i *ᵥ θ.ofLp - (barB i).ofLp) := by rfl

/-- Local iteration
$\theta_{i, \ell+1}^{(t)} = \theta_{i, \ell}^{(t)} + \eta \bar G_i(\theta_{i, \ell}^{(t)})$
of vanilla noiseless `Local SA` starting from $\theta_{i, 0}^{(t)} = \bar\theta$. -/
def vanillaLocalStep (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (η : ℝ) (θ_bar : EuclideanSpace ℝ (Fin d))
    (i : Fin M) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ_bar
  | ℓ + 1 =>
    let θ := vanillaLocalStep barA barB η θ_bar i ℓ
    θ + η • affineLocalOp barA barB i θ

@[simp]
theorem vanillaLocalStep_zero (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (η : ℝ) (θ_bar : EuclideanSpace ℝ (Fin d))
    (i : Fin M) : vanillaLocalStep barA barB η θ_bar i 0 = θ_bar := by rfl

@[simp]
theorem vanillaLocalStep_succ (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (η : ℝ) (θ_bar : EuclideanSpace ℝ (Fin d))
    (i : Fin M) (ℓ : ℕ) :
    vanillaLocalStep barA barB η θ_bar i (ℓ + 1) =
      vanillaLocalStep barA barB η θ_bar i ℓ +
        η • affineLocalOp barA barB i (vanillaLocalStep barA barB η θ_bar i ℓ) := by rfl

/-- Server-averaged global iterate
$\bar\theta^{(t+1)} = \frac{1}{M} \sum_{i \in [M]} \theta_{i, H}^{(t)}$
for vanilla noiseless `Local SA`. -/
noncomputable def vanillaGlobal (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (H : ℕ) (η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 =>
    (1 / (M : ℝ)) • ∑ i : Fin M, vanillaLocalStep barA barB η (vanillaGlobal barA barB H η θ₀ t) i H

@[simp]
theorem vanillaGlobal_zero (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (H : ℕ) (η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) : vanillaGlobal barA barB H η θ₀ 0 = θ₀ := by rfl

@[simp]
theorem vanillaGlobal_succ (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (H : ℕ) (η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    vanillaGlobal barA barB H η θ₀ (t + 1) =
      (1 / (M : ℝ)) •
        ∑ i : Fin M, vanillaLocalStep barA barB η (vanillaGlobal barA barB H η θ₀ t) i H := by rfl

/-- Average matrix $\bar A = \frac{1}{M} \sum_{i \in [M]} \bar A_i$. -/
noncomputable def avgMatrix (barA : Fin M → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (M : ℝ)) • ∑ i : Fin M, barA i

@[simp]
theorem avgMatrix_apply_eq (barA : Fin M → Matrix (Fin d) (Fin d) ℝ) :
    avgMatrix barA = (1 / (M : ℝ)) • ∑ i : Fin M, barA i := by rfl

/-- Average squared matrix $\bar A' = \frac{1}{M} \sum_{i \in [M]} \bar A_i^2$. -/
noncomputable def avgSqMatrix (barA : Fin M → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / (M : ℝ)) • ∑ i : Fin M, barA i ^ 2

@[simp]
theorem avgSqMatrix_apply_eq (barA : Fin M → Matrix (Fin d) (Fin d) ℝ) :
    avgSqMatrix barA = (1 / (M : ℝ)) • ∑ i : Fin M, barA i ^ 2 := by rfl

/-- Average vector $\bar b = \frac{1}{M} \sum_{i \in [M]} \bar b_i$. -/
noncomputable def avgVec (barB : Fin M → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (M : ℝ)) • ∑ i : Fin M, barB i

@[simp]
theorem avgVec_apply_eq (barB : Fin M → EuclideanSpace ℝ (Fin d)) :
    avgVec barB = (1 / (M : ℝ)) • ∑ i : Fin M, barB i := by rfl

/-- Local operator root $\theta_i^\star = \bar A_i^{-1} \bar b_i$. -/
noncomputable def localAffineRoot (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((barA i)⁻¹ *ᵥ (barB i).ofLp)

@[simp]
theorem localAffineRoot_apply (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    localAffineRoot barA barB i = WithLp.toLp 2 ((barA i)⁻¹ *ᵥ (barB i).ofLp) := by rfl

/-- Global operator root $\theta^\star = \bar A^{-1} \bar b$. -/
noncomputable def globalAffineRoot (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((avgMatrix barA)⁻¹ *ᵥ (avgVec barB).ofLp)

@[simp]
theorem globalAffineRoot_apply (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) :
    globalAffineRoot barA barB = WithLp.toLp 2 ((avgMatrix barA)⁻¹ *ᵥ (avgVec barB).ofLp) := by rfl

/-- Asymptotic heterogeneity-bias direction
$v = \frac{1}{M}(2\bar A + \eta \bar A')^{-1}
\sum_{i \in [M]} \bar A_i^2(\theta_i^\star - \theta^\star)$
in Proposition 1. -/
noncomputable def hetBiasVec (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (η : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (M : ℝ)) • WithLp.toLp 2
    ((2 • avgMatrix barA + η • avgSqMatrix barA)⁻¹ *ᵥ
      ∑ i : Fin M, (barA i ^ 2) *ᵥ
        ((localAffineRoot barA barB i).ofLp - (globalAffineRoot barA barB).ofLp))

theorem hetBiasVec_def (barA : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (barB : Fin M → EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    hetBiasVec barA barB η =
      (1 / (M : ℝ)) • WithLp.toLp 2
        ((2 • avgMatrix barA + η • avgSqMatrix barA)⁻¹ *ᵥ
          ∑ i : Fin M, (barA i ^ 2) *ᵥ
            ((localAffineRoot barA barB i).ofLp - (globalAffineRoot barA barB).ofLp)) := by rfl

end VanillaLocalSA

/-! ### 4. Proposed `FedHSA` Algorithm (Algorithm 1, Section 3) -/

section FedHSA

variable {d M : ℕ} {S Ω : Type*}

/-- Effective per-round step-size $\alpha = H \eta \alpha_g$. -/
def effectiveStepSize (H : ℕ) (η α_g : ℝ) : ℝ := (H : ℝ) * η * α_g

@[simp]
theorem effectiveStepSize_apply (H : ℕ) (η α_g : ℝ) :
    effectiveStepSize H η α_g = (H : ℝ) * η * α_g := by rfl

/-- Server-broadcast noisy global operator at the start of communication round $t$:
$G(\bar\theta^{(t)}) = \frac{1}{M} \sum_{i \in [M]} G_i(\bar\theta^{(t)}, o_{i, 0}^{(t)})$ with
$o_{i, 0}^{(t)} = o_{i, t H}$. -/
noncomputable def noisyGlobalOp
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (M : ℝ)) • ∑ i : Fin M, G i θ (o i (t * H) ω)

@[simp]
theorem noisyGlobalOp_apply
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    noisyGlobalOp G o H θ t ω = (1 / (M : ℝ)) • ∑ i : Fin M, G i θ (o i (t * H) ω) := by rfl

/-- Local `FedHSA` parameter update within round $t$ from broadcast iterate $\bar\theta$:
$\theta_{i, \ell+1}^{(t)} = \theta_{i, \ell}^{(t)} + \eta \bigl(G_i(\theta_{i, \ell}^{(t)},
o_{i, tH+\ell}) + G(\bar\theta^{(t)}) - G_i(\bar\theta^{(t)}, o_{i, tH})\bigr)$. -/
noncomputable def fedhsaLocalStep
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η : ℝ) (t : ℕ) (θ_bar : EuclideanSpace ℝ (Fin d))
    (i : Fin M) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => θ_bar
  | ℓ + 1, ω =>
    let θ_cur := fedhsaLocalStep G o H η t θ_bar i ℓ ω
    θ_cur + η • (G i θ_cur (o i (t * H + ℓ) ω) + noisyGlobalOp G o H θ_bar t ω -
      G i θ_bar (o i (t * H) ω))

@[simp]
theorem fedhsaLocalStep_zero
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η : ℝ) (t : ℕ) (θ_bar : EuclideanSpace ℝ (Fin d))
    (i : Fin M) (ω : Ω) :
    fedhsaLocalStep G o H η t θ_bar i 0 ω = θ_bar := by rfl

@[simp]
theorem fedhsaLocalStep_succ
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η : ℝ) (t : ℕ) (θ_bar : EuclideanSpace ℝ (Fin d))
    (i : Fin M) (ℓ : ℕ) (ω : Ω) :
    fedhsaLocalStep G o H η t θ_bar i (ℓ + 1) ω =
      fedhsaLocalStep G o H η t θ_bar i ℓ ω +
        η • (G i (fedhsaLocalStep G o H η t θ_bar i ℓ ω) (o i (t * H + ℓ) ω) +
          noisyGlobalOp G o H θ_bar t ω - G i θ_bar (o i (t * H) ω)) := by rfl

/-- Local parameter change $\Delta_{i, H}^{(t)} = \theta_{i, H}^{(t)} - \bar\theta^{(t)}$
transmitted by agent $i$ at the end of round $t$. -/
noncomputable def fedhsaDelta
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η : ℝ) (t : ℕ) (θ_bar : EuclideanSpace ℝ (Fin d))
    (i : Fin M) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  fedhsaLocalStep G o H η t θ_bar i H ω - θ_bar

@[simp]
theorem fedhsaDelta_apply
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η : ℝ) (t : ℕ) (θ_bar : EuclideanSpace ℝ (Fin d))
    (i : Fin M) (ω : Ω) :
    fedhsaDelta G o H η t θ_bar i ω = fedhsaLocalStep G o H η t θ_bar i H ω - θ_bar := by rfl

/-- Global `FedHSA` parameter sequence $\bar\theta^{(t)}$ across communication rounds
$\bar\theta^{(t+1)} = \bar\theta^{(t)} + \frac{\alpha_g}{M} \sum_{i \in [M]}
\Delta_{i, H}^{(t)}$. -/
noncomputable def fedhsaGlobal
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => θ₀
  | t + 1, ω =>
    let θ_t := fedhsaGlobal G o H η α_g θ₀ t ω
    θ_t + (α_g / (M : ℝ)) • ∑ i : Fin M, fedhsaDelta G o H η t θ_t i ω

@[simp]
theorem fedhsaGlobal_zero
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    fedhsaGlobal G o H η α_g θ₀ 0 ω = θ₀ := by rfl

@[simp]
theorem fedhsaGlobal_succ
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    fedhsaGlobal G o H η α_g θ₀ (t + 1) ω =
      fedhsaGlobal G o H η α_g θ₀ t ω +
        (α_g / (M : ℝ)) •
          ∑ i : Fin M, fedhsaDelta G o H η t (fedhsaGlobal G o H η α_g θ₀ t ω) i ω := by rfl

/-- Local `FedHSA` iterate $\theta_{i, \ell}^{(t)}$ initialized from $\bar\theta^{(t)}$. -/
noncomputable def fedhsaLocal
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin M) (ℓ : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  fedhsaLocalStep G o H η t (fedhsaGlobal G o H η α_g θ₀ t ω) i ℓ ω

@[simp]
theorem fedhsaLocal_zero
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin M) (ω : Ω) :
    fedhsaLocal G o H η α_g θ₀ t i 0 ω = fedhsaGlobal G o H η α_g θ₀ t ω := by rfl

@[simp]
theorem fedhsaLocal_succ
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin M) (ℓ : ℕ) (ω : Ω) :
    fedhsaLocal G o H η α_g θ₀ t i (ℓ + 1) ω =
      fedhsaLocal G o H η α_g θ₀ t i ℓ ω +
        η • (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) +
          noisyGlobalOp G o H (fedhsaGlobal G o H η α_g θ₀ t ω) t ω -
          G i (fedhsaGlobal G o H η α_g θ₀ t ω) (o i (t * H) ω)) := by rfl

/-- Mean-squared error $d_t = \mathbb{E}[\|\bar\theta^{(t)} - \theta^\star\|_2^2]$ at round $t$. -/
noncomputable def fedhsaMSE [MeasurableSpace Ω]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d))
    (P_meas : Measure Ω) (t : ℕ) : ℝ :=
  ∫ ω : Ω, ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 ∂P_meas

theorem fedhsaMSE_def [MeasurableSpace Ω]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d))
    (P_meas : Measure Ω) (t : ℕ) :
    fedhsaMSE G o H η α_g θ₀ θ_star P_meas t =
      ∫ ω : Ω, ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 ∂P_meas := by rfl

@[simp]
theorem fedhsaMSE_zero [MeasurableSpace Ω]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d))
    (P_meas : Measure Ω) [IsProbabilityMeasure P_meas] :
    fedhsaMSE G o H η α_g θ₀ θ_star P_meas 0 = ‖θ₀ - θ_star‖ ^ 2 := by
  simp [fedhsaMSE_def]

theorem fedhsaMSE_nonneg [MeasurableSpace Ω]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d))
    (P_meas : Measure Ω) (t : ℕ) :
    0 ≤ fedhsaMSE G o H η α_g θ₀ θ_star P_meas t :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma fedhsaLocalStep_sub_eq_sum
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η : ℝ) (t : ℕ) (θ_bar : EuclideanSpace ℝ (Fin d))
    (i : Fin M) (K : ℕ) (ω : Ω) :
    fedhsaLocalStep G o H η t θ_bar i K ω - θ_bar =
      η • ∑ ℓ ∈ range K,
        (G i (fedhsaLocalStep G o H η t θ_bar i ℓ ω) (o i (t * H + ℓ) ω) +
          noisyGlobalOp G o H θ_bar t ω - G i θ_bar (o i (t * H) ω)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [fedhsaLocalStep_succ, add_sub_right_comm, ih, sum_range_succ, smul_add]

/-- Cancellation of the drift-correction terms upon server averaging (Eq. (17), L928–930):
$\bar\theta^{(t+1)} - \bar\theta^{(t)} = \frac{\alpha_g \eta}{M} \sum_{i=1}^M \sum_{\ell=0}^{H-1}
G_i(\theta_{i, \ell}^{(t)}, o_{i, tH+\ell})$. -/
theorem fedhsaGlobal_succ_sub (hM : 0 < M)
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    fedhsaGlobal G o H η α_g θ₀ (t + 1) ω - fedhsaGlobal G o H η α_g θ₀ t ω =
      ((α_g * η) / (M : ℝ)) •
        ∑ i : Fin M, ∑ ℓ ∈ range H,
          G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [fedhsaGlobal_succ, add_sub_cancel_left]
  set θ_t := fedhsaGlobal G o H η α_g θ₀ t ω
  have hdelta (i : Fin M) :
      fedhsaDelta G o H η t θ_t i ω =
        η • ∑ ℓ ∈ range H,
          (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) +
            noisyGlobalOp G o H θ_t t ω - G i θ_t (o i (t * H) ω)) :=
    fedhsaLocalStep_sub_eq_sum G o H η t θ_t i H ω
  simp_rw [hdelta]
  rw [← smul_sum, smul_smul, ← div_mul_eq_mul_div]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  have hcancel :
      ∑ i : Fin M, (noisyGlobalOp G o H θ_t t ω - G i θ_t (o i (t * H) ω)) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, noisyGlobalOp_apply,
      ← Nat.cast_smul_eq_nsmul ℝ M, smul_smul, mul_one_div_cancel hM_ne, one_smul, sub_self]
  calc ∑ i : Fin M,
        (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) +
          noisyGlobalOp G o H θ_t t ω - G i θ_t (o i (t * H) ω))
      = ∑ i : Fin M, G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) +
          ∑ i : Fin M, (noisyGlobalOp G o H θ_t t ω - G i θ_t (o i (t * H) ω)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ add_sub_assoc _ _ _
    _ = ∑ i : Fin M, G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) := by
        rw [hcancel, add_zero]

/-- Effective-stepsize form of the global round update:
$\bar\theta^{(t+1)} - \bar\theta^{(t)} = \frac{\alpha}{M H} \sum_{i=1}^M \sum_{\ell=0}^{H-1}
G_i(\theta_{i, \ell}^{(t)}, o_{i, tH+\ell})$ where $\alpha = H \eta \alpha_g$. -/
theorem fedhsaGlobal_succ_sub_effective {H : ℕ} (hM : 0 < M) (hH : 0 < H)
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    fedhsaGlobal G o H η α_g θ₀ (t + 1) ω - fedhsaGlobal G o H η α_g θ₀ t ω =
      (effectiveStepSize H η α_g / ((M : ℝ) * (H : ℝ))) •
        ∑ i : Fin M, ∑ ℓ ∈ range H,
          G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) := by
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  rw [fedhsaGlobal_succ_sub hM]
  congr 1
  rw [effectiveStepSize_apply]
  field_simp [hH_ne]

/-! ### 5. Finite-history measurability and boundedness of `FedHSA` iterates -/

/-- Joint observation prefix up to global time $N$: $(o_{i, s}(\omega))_{i \in [M], s < N}$. -/
def historyTuple (o : Fin M → ℕ → Ω → S) (N : ℕ) (ω : Ω) : Fin M → Fin N → S :=
  fun i s ↦ o i s.1 ω

@[simp]
theorem historyTuple_apply (o : Fin M → ℕ → Ω → S) (N : ℕ) (ω : Ω) (i : Fin M) (s : Fin N) :
    historyTuple o N ω i s = o i s.1 ω := by rfl

theorem measurable_historyTuple [MeasurableSpace S] [MeasurableSpace Ω]
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i t, Measurable (o i t)) (N : ℕ) :
    Measurable (historyTuple o N) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun s ↦ ho i s.1

private lemma exists_fedhsaLocalStep_eq_comp_historyTuple
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η : ℝ) (t : ℕ)
    {θ_rv : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : ∃ F₀ : (Fin M → Fin (t * H) → S) → EuclideanSpace ℝ (Fin d),
      ∀ ω, θ_rv ω = F₀ (historyTuple o (t * H) ω))
    (i : Fin M) (ℓ : ℕ) :
    ∃ F : (Fin M → Fin (t * H + ℓ) → S) → EuclideanSpace ℝ (Fin d),
      ∀ ω, fedhsaLocalStep G o H η t (θ_rv ω) i ℓ ω = F (historyTuple o (t * H + ℓ) ω) := by
  induction ℓ with
  | zero =>
    obtain ⟨F₀, hF₀⟩ := hθ
    exact ⟨F₀, fun ω ↦ by simp [hF₀ ω]⟩
  | succ ℓ ih =>
    obtain ⟨F₀, hF₀⟩ := hθ
    obtain ⟨Fℓ, hFℓ⟩ := ih
    have ht0 : t * H < t * H + (ℓ + 1) := by omega
    have htℓ : t * H + ℓ < t * H + (ℓ + 1) := by omega
    refine ⟨fun w ↦
      let w0 : Fin M → Fin (t * H) → S := fun j s ↦ w j ⟨s.1, by omega⟩
      let wℓ : Fin M → Fin (t * H + ℓ) → S := fun j s ↦ w j ⟨s.1, by omega⟩
      let θ_bar := F₀ w0
      let θ_cur := Fℓ wℓ
      let g_bar := (1 / (M : ℝ)) • ∑ j : Fin M, G j θ_bar (w j ⟨t * H, ht0⟩)
      θ_cur + η • (G i θ_cur (w i ⟨t * H + ℓ, htℓ⟩) + g_bar - G i θ_bar (w i ⟨t * H, ht0⟩)),
      fun ω ↦ ?_⟩
    rw [fedhsaLocalStep_succ, noisyGlobalOp_apply, hFℓ ω, hF₀ ω]
    rfl

/-- At communication round $t$, $\bar\theta^{(t)}$ is a deterministic function of the observations
strictly prior to round $t$, `(historyTuple o (t * H) ω)`. -/
theorem exists_fedhsaGlobal_eq_comp_historyTuple
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ F : (Fin M → Fin (t * H) → S) → EuclideanSpace ℝ (Fin d),
      ∀ ω, fedhsaGlobal G o H η α_g θ₀ t ω = F (historyTuple o (t * H) ω) := by
  induction t with
  | zero => exact ⟨fun _ ↦ θ₀, fun _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨Ft, hFt⟩ := ih
    have hloc (i : Fin M) :=
      exists_fedhsaLocalStep_eq_comp_historyTuple G o H η t ⟨Ft, hFt⟩ i H
    choose Floc hFloc using hloc
    have hlt0 (s : Fin (t * H)) : s.1 < (t + 1) * H :=
      (s.2.trans_le (Nat.le_add_right (t * H) H)).trans_eq (Nat.succ_mul t H).symm
    have hltH (s : Fin (t * H + H)) : s.1 < (t + 1) * H :=
      s.2.trans_eq (Nat.succ_mul t H).symm
    refine ⟨fun w ↦
      let w0 : Fin M → Fin (t * H) → S := fun j s ↦ w j ⟨s.1, hlt0 s⟩
      let wH : Fin M → Fin (t * H + H) → S := fun j s ↦ w j ⟨s.1, hltH s⟩
      Ft w0 + (α_g / (M : ℝ)) • ∑ i : Fin M, (Floc i wH - Ft w0), fun ω ↦ ?_⟩
    rw [fedhsaGlobal_succ]
    simp_rw [fedhsaDelta_apply, hFloc _ ω, hFt ω]
    rfl

/-- At round $t$ and local step $\ell$, $\theta_{i, \ell}^{(t)}$ is a deterministic function of
the observations strictly prior to step $t H + \ell$, `(historyTuple o (t * H + ℓ) ω)`. -/
theorem exists_fedhsaLocal_eq_comp_historyTuple
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin M) (ℓ : ℕ) :
    ∃ F : (Fin M → Fin (t * H + ℓ) → S) → EuclideanSpace ℝ (Fin d),
      ∀ ω, fedhsaLocal G o H η α_g θ₀ t i ℓ ω = F (historyTuple o (t * H + ℓ) ω) :=
  exists_fedhsaLocalStep_eq_comp_historyTuple G o H η t
    (exists_fedhsaGlobal_eq_comp_historyTuple G o H η α_g θ₀ t) i ℓ

/-- Every composition with `historyTuple o N` on a finite state space is measurable and bounded,
hence Bochner integrable with respect to any finite measure. -/
theorem integrable_comp_historyTuple {E : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω] [NormedAddCommGroup E]
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i t, Measurable (o i t))
    (P_meas : Measure Ω) [IsFiniteMeasure P_meas] (N : ℕ)
    (F : (Fin M → Fin N → S) → E) :
    Integrable (fun ω ↦ F (historyTuple o N ω)) P_meas := by
  have hm : Measurable (historyTuple o N) := measurable_historyTuple ho N
  have : IsFiniteMeasure (Measure.map (historyTuple o N) P_meas) :=
    Measure.isFiniteMeasure_map P_meas (historyTuple o N)
  exact Integrable.of_finite.comp_measurable hm

/-! ### 6. Noiseless `FedHSA` equilibrium property at $\theta^\star$ (Section 3, L355–356) -/

/-- Noiseless local `FedHSA` iteration
$\theta_{i, \ell+1}^{(t)} = \theta_{i, \ell}^{(t)} + \eta(\bar G_i(\theta_{i, \ell}^{(t)}) +
\bar G(\bar\theta^{(t)}) - \bar G_i(\bar\theta^{(t)}))$. -/
noncomputable def noiselessFedHSALocalStep
    (barG_loc : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (θ_bar : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ_bar
  | ℓ + 1 =>
    let θ_cur := noiselessFedHSALocalStep barG_loc η θ_bar i ℓ
    let barG_avg := (1 / (M : ℝ)) • ∑ j : Fin M, barG_loc j θ_bar
    θ_cur + η • (barG_loc i θ_cur + barG_avg - barG_loc i θ_bar)

/-- Noiseless global `FedHSA` sequence across communication rounds. -/
noncomputable def noiselessFedHSAGlobal
    (barG_loc : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 =>
    let θ_t := noiselessFedHSAGlobal barG_loc H η α_g θ₀ t
    θ_t + (α_g / (M : ℝ)) • ∑ i : Fin M, (noiselessFedHSALocalStep barG_loc η θ_t i H - θ_t)

/-- Equilibrium property (Section 3, L355–356): if noiseless `FedHSA` is initialized at a root
$\theta^\star$ of the average operator $\frac{1}{M} \sum_{i=1}^M \bar G_i(\theta^\star) = 0$, all
local and global iterates remain identically at $\theta^\star$. -/
theorem noiselessFedHSAGlobal_eq_root
    (barG_loc : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : ℕ) (η α_g : ℝ) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hroot : (1 / (M : ℝ)) • ∑ j : Fin M, barG_loc j θ_star = 0) :
    (∀ (i : Fin M) (ℓ : ℕ), noiselessFedHSALocalStep barG_loc η θ_star i ℓ = θ_star) ∧
      (∀ t : ℕ, noiselessFedHSAGlobal barG_loc H η α_g θ_star t = θ_star) := by
  have hloc : ∀ (i : Fin M) (ℓ : ℕ), noiselessFedHSALocalStep barG_loc η θ_star i ℓ = θ_star := by
    intro i ℓ
    induction ℓ with
    | zero => rfl
    | succ ℓ ih =>
      dsimp only [noiselessFedHSALocalStep]
      rw [ih, hroot]
      simp
  refine ⟨hloc, fun t ↦ ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [noiselessFedHSAGlobal]
    simp [ih, hloc]

end FedHSA

end Papers.arxiv_2504_11645
