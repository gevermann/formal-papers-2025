module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loaie Solyman, Aamir Ahmad, Ayman
   El-Badawy, "A Lyapunov-based MPC for Distributed Multi Agent Systems with Time Delays and
   Packet Dropouts using Hidden Markov Models", arXiv:2512.03708 (arXiv:2512.03708v1),
   https://arxiv.org/abs/2512.03708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Semi-Continuous Hidden Markov Models, Incremental EM Updates, and Adapted Viterbi Prediction

This module formalizes (inside `namespace Papers.«arxiv-2512.03708»`) the semi-continuous hidden
Markov model (SCHMM), hybrid Gaussian-plus-Dirac emission measures, delay mismatch estimation,
forward-backward evaluation recurrences, online incremental Expectation-Maximization (EM) parameter
updates, and adapted Viterbi delay prediction from `arXiv:2512.03708` (`arXiv:2512.03708v1`,
Sections III.C, IV.A, and V.A):

1. **Measure-theoretic semi-continuous HMM**: `SemiContinuousHMM` parameterizes
   $\lambda = (N_\lambda, M_\lambda + 1, A, B, \pi, \mu, \sigma^2, \Gamma)$ over hidden network
   states $\mathrm{Fin}\,N$ and $K$ continuous Gaussian delay distributions paired with one
   discrete Dirac-delta dropout distribution at masking value $\Gamma$. Under
   `SemiContinuousHMM.IsStochastic`, each state emission mixture
   `SemiContinuousHMM.stateEmissionMeasure` is a genuine Borel probability measure on $\mathbb{R}$
   (`SemiContinuousHMM.isProbabilityMeasure_stateEmissionMeasure`) whose Radon-Nikodym density with
   respect to $\mathrm{volume} + \delta_\Gamma$ (`SemiContinuousHMM.referenceMeasure`) is given by
   the hybrid likelihood `SemiContinuousHMM.emissionLikelihood`
   (`SemiContinuousHMM.withDensity_emissionLikelihood_eq_stateEmissionMeasure`).
2. **Superposed error and delay mismatch estimator**: `SemiContinuousHMM.superposedError` models the
   additive decomposition $E_\lambda(k) = E_i(k) + E_{ij}(k)$ with zero-limit preservation
   (`SemiContinuousHMM.tendsto_superposedError_zero`), and `SemiContinuousHMM.estimatePrevDelay`
   selects the candidate delay minimizing Euclidean $L^2$ prediction mismatch
   (`SemiContinuousHMM.norm_sub_estimatePrevDelay_le`,
   `SemiContinuousHMM.estimatePrevDelay_eq_true_delay_of_unique_match`).
3. **Forward-backward variables and evaluation invariant**: `SemiContinuousHMM.forwardVar` and
   `SemiContinuousHMM.backwardVar` implement the forward and backward recurrences $\alpha_t(i)$ and
   $\beta_t(i)$ and satisfy the time-invariant evaluation identity
   $\sum_i \alpha_t(i)\beta_t(i) = \sum_i \alpha_T(i)$
   (`SemiContinuousHMM.sum_forwardVar_mul_backwardVar_eq`).
4. **Online incremental EM analysis and row-normalized update**: we formalize both the literal
   joint-normalized transition update (`SemiContinuousHMM.literalUpdatedTransMatrix`) and the
   conditional row-normalized transition update (`SemiContinuousHMM.repairedUpdatedTransMatrix`,
   `SemiContinuousHMM.repairedIncrementalEMStep`), together with the calibrated Section V.A offline
   and online Agent 3 parameters (`SemiContinuousHMM.sectionFiveOfflineSCHMM`,
   `SemiContinuousHMM.sectionFiveOnlineAgent3SCHMM`).
5. **Adapted Viterbi decoding and Gaussian mode delay prediction**:
   `SemiContinuousHMM.viterbiPosteriorState`, `SemiContinuousHMM.predictNextHiddenState`,
   `SemiContinuousHMM.gaussianPDFReal_le_self_mean`,
   `SemiContinuousHMM.gaussianPDFReal_lt_self_mean_of_ne`,
   `SemiContinuousHMM.candidateDelayModes`, `SemiContinuousHMM.predictNextDelay`, and the
   composed pipeline `SemiContinuousHMM.adaptedViterbiPredictDelay` formalize online state decoding
   and maximum-likelihood delay forecasting, including global optimality over all
   $\tau \in \mathbb{R}$ when a state concentrates its Gaussian mass on a single component
   (`SemiContinuousHMM.emissionLikelihood_le_at_gaussianMean_of_single_gaussian`).

## Main declarations

- `SemiContinuousHMM`, `SemiContinuousHMM.IsStochastic`, `SemiContinuousHMM.componentMeasure`,
  `SemiContinuousHMM.stateEmissionMeasure`, `SemiContinuousHMM.referenceMeasure`,
  `SemiContinuousHMM.emissionLikelihood`,
  `SemiContinuousHMM.isProbabilityMeasure_stateEmissionMeasure`,
  `SemiContinuousHMM.withDensity_emissionLikelihood_eq_stateEmissionMeasure`.
- `SemiContinuousHMM.superposedError`, `SemiContinuousHMM.superposedError_eq_zero_of_eq_zero`,
  `SemiContinuousHMM.tendsto_superposedError_zero`, `SemiContinuousHMM.estimatePrevDelay`,
  `SemiContinuousHMM.norm_sub_estimatePrevDelay_le`,
  `SemiContinuousHMM.estimatePrevDelay_eq_true_delay_of_unique_match`.
- `SemiContinuousHMM.forwardVar`, `SemiContinuousHMM.backwardVar`,
  `SemiContinuousHMM.forwardVar_nonneg`, `SemiContinuousHMM.backwardVar_nonneg`,
  `SemiContinuousHMM.sum_forwardVar_mul_backwardVar_eq`.
- `SemiContinuousHMM.stateResponsibility`, `SemiContinuousHMM.stateResponsibility_mem_stdSimplex`,
  `SemiContinuousHMM.literalTransResponsibility`, `SemiContinuousHMM.updatedInitProb`,
  `SemiContinuousHMM.updatedInitProb_mem_stdSimplex`,
  `SemiContinuousHMM.literalUpdatedTransMatrix`, `SemiContinuousHMM.sum_literalUpdatedTransMatrix`,
  `SemiContinuousHMM.not_rowStochastic_literalUpdatedTransMatrix`,
  `SemiContinuousHMM.sectionFiveOfflineSCHMM`, `SemiContinuousHMM.sectionFiveOnlineAgent3SCHMM`,
  `SemiContinuousHMM.not_rowStochastic_sectionFiveOfflineSCHMM`,
  `SemiContinuousHMM.repairedTransResponsibility`,
  `SemiContinuousHMM.repairedUpdatedTransMatrix`,
  `SemiContinuousHMM.rowStochastic_repairedUpdatedTransMatrix`,
  `SemiContinuousHMM.repairedIncrementalEMStep`,
  `SemiContinuousHMM.isStochastic_repairedIncrementalEMStep`,
  `SemiContinuousHMM.isStochastic_repairedIncrementalEMStep_sectionFiveOfflineSCHMM`.
- `SemiContinuousHMM.viterbiPosteriorState`, `SemiContinuousHMM.forall_le_viterbiPosteriorState`,
  `SemiContinuousHMM.predictNextHiddenState`, `SemiContinuousHMM.forall_le_predictNextHiddenState`,
  `SemiContinuousHMM.gaussianPDFReal_le_self_mean`,
  `SemiContinuousHMM.gaussianPDFReal_lt_self_mean_of_ne`,
  `SemiContinuousHMM.candidateDelayModes`, `SemiContinuousHMM.predictNextDelay`,
  `SemiContinuousHMM.adaptedViterbiPredictDelay`,
  `SemiContinuousHMM.forall_candidateDelayModes_le_predictNextDelay`,
  `SemiContinuousHMM.emissionLikelihood_le_at_gaussianMean_of_single_gaussian`,
  `SemiContinuousHMM.predictNextDelay_eq_gaussianMean_of_single_gaussian`.

## Source correspondence

Corresponds to `arXiv:2512.03708` (`arXiv:2512.03708v1`, `bare_jrnl_new_sample4.tex`):

- Section III.C (`\label{fig6}`, `\eqref{eq6}`): `SemiContinuousHMM`,
  `SemiContinuousHMM.IsStochastic`, `SemiContinuousHMM.componentMeasure`,
  `SemiContinuousHMM.stateEmissionMeasure`, `SemiContinuousHMM.referenceMeasure`,
  `SemiContinuousHMM.emissionLikelihood`,
  `SemiContinuousHMM.isProbabilityMeasure_stateEmissionMeasure`,
  `SemiContinuousHMM.withDensity_emissionLikelihood_eq_stateEmissionMeasure`.
- Section III.C (`\eqref{eq1002}`, `\eqref{eq1003}`): `SemiContinuousHMM.superposedError`,
  `SemiContinuousHMM.superposedError_eq_zero_of_eq_zero`,
  `SemiContinuousHMM.tendsto_superposedError_zero`.
- Section IV.A (`\label{sec3}`): `SemiContinuousHMM.forwardVar`, `SemiContinuousHMM.backwardVar`,
  `SemiContinuousHMM.forwardVar_nonneg`, `SemiContinuousHMM.backwardVar_nonneg`,
  `SemiContinuousHMM.sum_forwardVar_mul_backwardVar_eq`.
- Algorithm 1 (`\label{alg1}`): `SemiContinuousHMM.estimatePrevDelay`,
  `SemiContinuousHMM.stateResponsibility`, `SemiContinuousHMM.literalTransResponsibility`,
  `SemiContinuousHMM.updatedInitProb`, `SemiContinuousHMM.literalUpdatedTransMatrix`,
  `SemiContinuousHMM.sum_literalUpdatedTransMatrix`,
  `SemiContinuousHMM.not_rowStochastic_literalUpdatedTransMatrix`,
  `SemiContinuousHMM.repairedTransResponsibility`,
  `SemiContinuousHMM.repairedUpdatedTransMatrix`,
  `SemiContinuousHMM.rowStochastic_repairedUpdatedTransMatrix`,
  `SemiContinuousHMM.repairedIncrementalEMStep`,
  `SemiContinuousHMM.isStochastic_repairedIncrementalEMStep`.
- Algorithm 2 (`\label{alg2}`): `SemiContinuousHMM.viterbiPosteriorState`,
  `SemiContinuousHMM.forall_le_viterbiPosteriorState`,
  `SemiContinuousHMM.predictNextHiddenState`,
  `SemiContinuousHMM.forall_le_predictNextHiddenState`,
  `SemiContinuousHMM.gaussianPDFReal_le_self_mean`,
  `SemiContinuousHMM.gaussianPDFReal_lt_self_mean_of_ne`,
  `SemiContinuousHMM.candidateDelayModes`, `SemiContinuousHMM.predictNextDelay`,
  `SemiContinuousHMM.adaptedViterbiPredictDelay`,
  `SemiContinuousHMM.forall_candidateDelayModes_le_predictNextDelay`,
  `SemiContinuousHMM.emissionLikelihood_le_at_gaussianMean_of_single_gaussian`,
  `SemiContinuousHMM.predictNextDelay_eq_gaussianMean_of_single_gaussian`.
- Section V.A (`\label{fignetw}`): `SemiContinuousHMM.sectionFiveOfflineSCHMM`,
  `SemiContinuousHMM.sectionFiveOnlineAgent3SCHMM`,
  `SemiContinuousHMM.sectionFiveOfflineSCHMM_isStochastic`,
  `SemiContinuousHMM.sectionFiveOnlineAgent3SCHMM_isStochastic`,
  `SemiContinuousHMM.sectionFiveOfflineSCHMM_ne_onlineAgent3`,
  `SemiContinuousHMM.not_rowStochastic_sectionFiveOfflineSCHMM`,
  `SemiContinuousHMM.isStochastic_repairedIncrementalEMStep_sectionFiveOfflineSCHMM`.
-/

namespace Papers.arxiv_2512_03708

@[expose] public section

open scoped BigOperators ENNReal NNReal Real

/-- Parameters $\lambda = (N, K + 1, A, B, \pi, \mu, \sigma^2, \Gamma)$ of a semi-continuous hidden
Markov model with $N$ hidden network states and $K + 1$ emission distributions consisting of $K$
continuous Gaussian delay distributions and one discrete Dirac-delta packet-dropout distribution at
the masking value $\Gamma$. -/
@[ext]
structure SemiContinuousHMM (N K : ℕ) where
  /-- Initial hidden-state probability vector $\pi \in \mathbb{R}^N$ at $k = 0$. -/
  initProb : Fin N → ℝ
  /-- Hidden-state transition probability matrix
  $A = [a_{ij}^\lambda] \in \mathbb{R}^{N \times N}$. -/
  transMatrix : Matrix (Fin N) (Fin N) ℝ
  /-- Emission mixture weight matrix
  $B = [b_{id}^\lambda] \in \mathbb{R}^{N \times (K + 1)}$ over the $K$ Gaussian delay components
  (`Fin.castSucc g`) and the Dirac dropout component (`Fin.last K`). -/
  emissionWeights : Matrix (Fin N) (Fin (K + 1)) ℝ
  /-- Mean vector $\mu \in \mathbb{R}^K$ of the Gaussian delay components. -/
  gaussianMean : Fin K → ℝ
  /-- Variance vector $\sigma^2 \in \mathbb{R}^K$ of the Gaussian delay components. -/
  gaussianVar : Fin K → ℝ
  /-- Scalar masking value $\Gamma \in \mathbb{R}$ encoding discrete packet dropouts. -/
  dropoutMask : ℝ

namespace SemiContinuousHMM

/-! ### 1. Measure-Theoretic Semi-Continuous HMM & Hybrid Radon–Nikodym Likelihood -/

section MeasureModel

variable {N K : ℕ}

/-- Stochastic well-formedness of a semi-continuous hidden Markov model: $\pi$ is a probability
distribution on $\mathrm{Fin}\,N$, $A$ is row-stochastic, each row $B_{i,\cdot}$ is a probability
distribution on $\mathrm{Fin}\,(K + 1)$, and every Gaussian component variance $\sigma_g^2$ is
strictly positive. -/
def IsStochastic (M : SemiContinuousHMM N K) : Prop :=
  ProbabilityTheory.IsProbDist M.initProb ∧
    M.transMatrix ∈ Matrix.rowStochastic ℝ (Fin N) ∧
    (∀ i : Fin N, ProbabilityTheory.IsProbDist (M.emissionWeights i)) ∧
    (∀ g : Fin K, 0 < M.gaussianVar g)

/-- Unfolding formula for `SemiContinuousHMM.IsStochastic`. -/
lemma isStochastic_def (M : SemiContinuousHMM N K) :
    M.IsStochastic =
      (ProbabilityTheory.IsProbDist M.initProb ∧
        M.transMatrix ∈ Matrix.rowStochastic ℝ (Fin N) ∧
        (∀ i : Fin N, ProbabilityTheory.IsProbDist (M.emissionWeights i)) ∧
        (∀ g : Fin K, 0 < M.gaussianVar g)) :=
  rfl

@[simp, grind =]
lemma isStochastic_iff {M : SemiContinuousHMM N K} :
    M.IsStochastic ↔
      ProbabilityTheory.IsProbDist M.initProb ∧
        M.transMatrix ∈ Matrix.rowStochastic ℝ (Fin N) ∧
        (∀ i : Fin N, ProbabilityTheory.IsProbDist (M.emissionWeights i)) ∧
        (∀ g : Fin K, 0 < M.gaussianVar g) :=
  Iff.rfl

/-- Characterization of `SemiContinuousHMM.IsStochastic` in terms of weight vectors of
`Convexity.StdSimplex`. -/
lemma isStochastic_iff_mem_stdSimplex {M : SemiContinuousHMM N K} :
    M.IsStochastic ↔
      M.initProb ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ (t.weights : _ → ℝ)) ∧
        M.transMatrix ∈ Matrix.rowStochastic ℝ (Fin N) ∧
        (∀ i : Fin N, M.emissionWeights i ∈
          Set.range (fun t : Convexity.StdSimplex ℝ (Fin (K + 1)) ↦ (t.weights : _ → ℝ))) ∧
        (∀ g : Fin K, 0 < M.gaussianVar g) := by
  simp_rw [isStochastic_iff, ProbabilityTheory.isProbDist_iff_mem_stdSimplex]

/-- Initial distribution $\pi$ of a stochastic SCHMM is a probability distribution. -/
lemma IsStochastic.isProbDist_initProb {M : SemiContinuousHMM N K} (hM : M.IsStochastic) :
    ProbabilityTheory.IsProbDist M.initProb :=
  hM.1

/-- Initial state probabilities of a stochastic SCHMM are nonnegative. -/
lemma IsStochastic.initProb_nonneg {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    (i : Fin N) : 0 ≤ M.initProb i :=
  hM.1.nonneg i

/-- Initial state probabilities of a stochastic SCHMM sum to $1$. -/
lemma IsStochastic.sum_initProb {M : SemiContinuousHMM N K} (hM : M.IsStochastic) :
    ∑ i : Fin N, M.initProb i = 1 :=
  hM.1.sum_eq_one

/-- Transition matrix $A$ of a stochastic SCHMM is row-stochastic. -/
lemma IsStochastic.transMatrix_mem_rowStochastic {M : SemiContinuousHMM N K}
    (hM : M.IsStochastic) : M.transMatrix ∈ Matrix.rowStochastic ℝ (Fin N) :=
  hM.2.1

/-- Transition probabilities of a stochastic SCHMM are nonnegative. -/
lemma IsStochastic.transMatrix_nonneg {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    (i j : Fin N) : 0 ≤ M.transMatrix i j :=
  Matrix.nonneg_of_mem_rowStochastic hM.2.1

/-- Each row of the transition matrix $A$ of a stochastic SCHMM sums to $1$. -/
lemma IsStochastic.sum_transMatrix_row {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    (i : Fin N) : ∑ j : Fin N, M.transMatrix i j = 1 :=
  Matrix.sum_row_of_mem_rowStochastic hM.2.1 i

/-- Each emission weight row $B_{i,\cdot}$ of a stochastic SCHMM is a probability distribution. -/
lemma IsStochastic.isProbDist_emissionWeights {M : SemiContinuousHMM N K}
    (hM : M.IsStochastic) (i : Fin N) :
    ProbabilityTheory.IsProbDist (M.emissionWeights i) :=
  hM.2.2.1 i

/-- Emission mixture weights of a stochastic SCHMM are nonnegative. -/
lemma IsStochastic.emissionWeights_nonneg {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    (i : Fin N) (d : Fin (K + 1)) : 0 ≤ M.emissionWeights i d :=
  (hM.2.2.1 i).nonneg d

/-- Each emission mixture weight row of a stochastic SCHMM sums to $1$. -/
lemma IsStochastic.sum_emissionWeights_row {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    (i : Fin N) : ∑ d : Fin (K + 1), M.emissionWeights i d = 1 :=
  (hM.2.2.1 i).sum_eq_one

/-- Every Gaussian delay variance $\sigma_g^2$ of a stochastic SCHMM is strictly positive. -/
lemma IsStochastic.gaussianVar_pos {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    (g : Fin K) : 0 < M.gaussianVar g :=
  hM.2.2.2 g

/-- Coerced `NNReal` Gaussian variance of a stochastic SCHMM is nonzero. -/
lemma IsStochastic.toNNReal_gaussianVar_ne_zero {M : SemiContinuousHMM N K}
    (hM : M.IsStochastic) (g : Fin K) : Real.toNNReal (M.gaussianVar g) ≠ 0 :=
  (Real.toNNReal_pos.mpr (hM.gaussianVar_pos g)).ne'

/-- Individual emission component Borel measure on $\mathbb{R}$: `Fin.castSucc g` is the Gaussian
delay distribution $\mathcal{N}(\mu_g, \sigma_g^2)$ and `Fin.last K` is the Dirac dropout measure
$\delta_\Gamma$ concentrated at `M.dropoutMask`. -/
noncomputable def componentMeasure (M : SemiContinuousHMM N K)
    (d : Fin (K + 1)) : MeasureTheory.Measure ℝ :=
  Fin.lastCases (MeasureTheory.Measure.dirac M.dropoutMask)
    (fun g ↦ ProbabilityTheory.gaussianReal (M.gaussianMean g) (Real.toNNReal (M.gaussianVar g))) d

/-- Unfolding formula for `SemiContinuousHMM.componentMeasure`. -/
lemma componentMeasure_def (M : SemiContinuousHMM N K) (d : Fin (K + 1)) :
    M.componentMeasure d =
      Fin.lastCases (MeasureTheory.Measure.dirac M.dropoutMask)
        (fun g ↦ ProbabilityTheory.gaussianReal (M.gaussianMean g)
          (Real.toNNReal (M.gaussianVar g))) d :=
  rfl

@[simp, grind =]
lemma componentMeasure_castSucc (M : SemiContinuousHMM N K) (g : Fin K) :
    M.componentMeasure (Fin.castSucc g) =
      ProbabilityTheory.gaussianReal (M.gaussianMean g) (Real.toNNReal (M.gaussianVar g)) := by
  simp [componentMeasure]

@[simp, grind =]
lemma componentMeasure_last (M : SemiContinuousHMM N K) :
    M.componentMeasure (Fin.last K) = MeasureTheory.Measure.dirac M.dropoutMask := by
  simp [componentMeasure]

/-- Every emission component measure (Gaussian or Dirac dropout) is a Borel probability measure on
$\mathbb{R}$. -/
instance instIsProbabilityMeasureComponentMeasure (M : SemiContinuousHMM N K)
    (d : Fin (K + 1)) : MeasureTheory.IsProbabilityMeasure (M.componentMeasure d) := by
  refine Fin.lastCases ?_ (fun g ↦ ?_) d
  · rw [componentMeasure_last]
    infer_instance
  · rw [componentMeasure_castSucc]
    infer_instance

/-- Borel mixture emission measure $\sum_{d=0}^K b_{id}^\lambda\,\nu_d$ emitted by hidden state
$i \in \mathrm{Fin}\,N$ on $\mathbb{R}$. -/
noncomputable def stateEmissionMeasure (M : SemiContinuousHMM N K)
    (i : Fin N) : MeasureTheory.Measure ℝ :=
  ∑ d : Fin (K + 1), ENNReal.ofReal (M.emissionWeights i d) • M.componentMeasure d

/-- Unfolding formula for `SemiContinuousHMM.stateEmissionMeasure`. -/
lemma stateEmissionMeasure_def (M : SemiContinuousHMM N K) (i : Fin N) :
    M.stateEmissionMeasure i =
      ∑ d : Fin (K + 1), ENNReal.ofReal (M.emissionWeights i d) • M.componentMeasure d :=
  rfl

/-- Decomposition of `SemiContinuousHMM.stateEmissionMeasure` into the continuous Gaussian delay
mixture plus the atomic Dirac dropout component at `M.dropoutMask`. -/
lemma stateEmissionMeasure_eq_add_dirac (M : SemiContinuousHMM N K) (i : Fin N) :
    M.stateEmissionMeasure i =
      (∑ g : Fin K,
        ENNReal.ofReal (M.emissionWeights i (Fin.castSucc g)) •
          ProbabilityTheory.gaussianReal (M.gaussianMean g) (Real.toNNReal (M.gaussianVar g))) +
      ENNReal.ofReal (M.emissionWeights i (Fin.last K)) •
        MeasureTheory.Measure.dirac M.dropoutMask := by
  rw [stateEmissionMeasure_def, Fin.sum_univ_castSucc]
  simp

/-- For any stochastic SCHMM, the hybrid Gaussian-plus-Dirac state emission measure of every hidden
state $i$ is a genuine Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_stateEmissionMeasure {M : SemiContinuousHMM N K}
    (hM : M.IsStochastic) (i : Fin N) :
    MeasureTheory.IsProbabilityMeasure (M.stateEmissionMeasure i) := by
  refine ⟨?_⟩
  rw [stateEmissionMeasure_def, sum_apply]
  simp only [smul_apply, MeasureTheory.measure_univ, smul_eq_mul, mul_one]
  exact (hM.isProbDist_emissionWeights i).sum_ofReal

/-- Dominant hybrid reference measure $\mathrm{volume} + \delta_\Gamma$ on $\mathbb{R}$ supporting
both Lebesgue-continuous delay observations and atomic packet-dropout observations at $\Gamma$. -/
noncomputable def referenceMeasure (Γ : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume + MeasureTheory.Measure.dirac Γ

/-- Unfolding formula for `SemiContinuousHMM.referenceMeasure`. -/
lemma referenceMeasure_def (Γ : ℝ) :
    referenceMeasure Γ = MeasureTheory.volume + MeasureTheory.Measure.dirac Γ :=
  rfl

@[simp, grind =]
lemma referenceMeasure_apply (Γ : ℝ) (s : Set ℝ) :
    referenceMeasure Γ s = MeasureTheory.volume s + MeasureTheory.Measure.dirac Γ s :=
  rfl

/-- Hybrid emission likelihood $b_i^\lambda(\tau)$ in hidden state $i$: evaluates to the discrete
dropout weight $b_{i, K}^\lambda$ at the dropout mask $\tau = \Gamma$ and to the continuous Gaussian
mixture density $\sum_{g=0}^{K - 1} b_{ig}^\lambda \mathcal{N}(\tau; \mu_g, \sigma_g^2)$ for
$\tau \ne \Gamma$. -/
noncomputable def emissionLikelihood (M : SemiContinuousHMM N K)
    (i : Fin N) (τ : ℝ) : ℝ :=
  if τ = M.dropoutMask then
    M.emissionWeights i (Fin.last K)
  else
    ∑ g : Fin K,
      M.emissionWeights i (Fin.castSucc g) *
        ProbabilityTheory.gaussianPDFReal (M.gaussianMean g) (Real.toNNReal (M.gaussianVar g)) τ

/-- Unfolding formula for `SemiContinuousHMM.emissionLikelihood`. -/
lemma emissionLikelihood_def (M : SemiContinuousHMM N K) (i : Fin N) (τ : ℝ) :
    M.emissionLikelihood i τ =
      if τ = M.dropoutMask then
        M.emissionWeights i (Fin.last K)
      else
        ∑ g : Fin K,
          M.emissionWeights i (Fin.castSucc g) *
            ProbabilityTheory.gaussianPDFReal (M.gaussianMean g)
              (Real.toNNReal (M.gaussianVar g)) τ :=
  rfl

@[simp, grind =]
lemma emissionLikelihood_dropoutMask (M : SemiContinuousHMM N K) (i : Fin N) :
    M.emissionLikelihood i M.dropoutMask = M.emissionWeights i (Fin.last K) := by
  simp [emissionLikelihood]

/-- Away from the dropout mask $\Gamma$, `SemiContinuousHMM.emissionLikelihood` equals the weighted
sum of Gaussian probability densities. -/
lemma emissionLikelihood_of_ne_dropoutMask (M : SemiContinuousHMM N K) (i : Fin N)
    {τ : ℝ} (hτ : τ ≠ M.dropoutMask) :
    M.emissionLikelihood i τ =
      ∑ g : Fin K,
        M.emissionWeights i (Fin.castSucc g) *
          ProbabilityTheory.gaussianPDFReal (M.gaussianMean g)
            (Real.toNNReal (M.gaussianVar g)) τ :=
  ite_eq_right hτ

/-- The hybrid emission likelihood $b_i^\lambda$ is Borel measurable on $\mathbb{R}$. -/
@[fun_prop]
lemma measurable_emissionLikelihood (M : SemiContinuousHMM N K) (i : Fin N) :
    Measurable (M.emissionLikelihood i) := by
  refine Measurable.ite (measurableSet_singleton M.dropoutMask) measurable_const ?_
  exact Finset.measurable_sum Finset.univ fun g _ ↦
    measurable_const.mul (ProbabilityTheory.measurable_gaussianPDFReal _ _)

/-- For any stochastic SCHMM, the hybrid emission likelihood $b_i^\lambda(\tau)$ is nonnegative at
every hidden state $i$ and observation $\tau \in \mathbb{R}$. -/
theorem emissionLikelihood_nonneg {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    (i : Fin N) (τ : ℝ) : 0 ≤ M.emissionLikelihood i τ := by
  rw [emissionLikelihood_def]
  split_ifs
  · exact hM.emissionWeights_nonneg i (Fin.last K)
  · exact Finset.sum_nonneg fun g _ ↦ mul_nonneg (hM.emissionWeights_nonneg i (Fin.castSucc g))
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)

/-- Strict positivity of the hybrid emission likelihood $b_i^\lambda(\tau)$ whenever either
$\tau = \Gamma$ has positive dropout weight or $\tau \ne \Gamma$ and at least one Gaussian delay
component has positive mixture weight. -/
theorem emissionLikelihood_pos {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    {i : Fin N} {τ : ℝ}
    (h : (τ = M.dropoutMask ∧ 0 < M.emissionWeights i (Fin.last K)) ∨
      (τ ≠ M.dropoutMask ∧ ∃ g : Fin K, 0 < M.emissionWeights i (Fin.castSucc g))) :
    0 < M.emissionLikelihood i τ := by
  rcases h with ⟨rfl, hw⟩ | ⟨hτ, g, hg⟩
  · simpa using hw
  · rw [M.emissionLikelihood_of_ne_dropoutMask i hτ]
    refine Finset.sum_pos' (fun g' _ ↦ mul_nonneg (hM.emissionWeights_nonneg i (Fin.castSucc g'))
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)) ⟨g, Finset.mem_univ g, ?_⟩
    exact mul_pos hg (ProbabilityTheory.gaussianPDFReal_pos _ _ _
      (hM.toNNReal_gaussianVar_ne_zero g))

/-- Radon-Nikodym density theorem for semi-continuous HMMs: integrating the hybrid likelihood
`SemiContinuousHMM.emissionLikelihood` against $\mathrm{volume} + \delta_\Gamma$ recovers the exact
Borel mixture measure `SemiContinuousHMM.stateEmissionMeasure`. -/
theorem withDensity_emissionLikelihood_eq_stateEmissionMeasure
    {M : SemiContinuousHMM N K} (hM : M.IsStochastic) (i : Fin N) :
    (referenceMeasure M.dropoutMask).withDensity
        (fun τ ↦ ENNReal.ofReal (M.emissionLikelihood i τ)) =
      M.stateEmissionMeasure i := by
  rw [referenceMeasure_def, MeasureTheory.withDensity_add_measure,
    stateEmissionMeasure_eq_add_dirac]
  congr 1
  · have hae :
        (fun τ ↦ ENNReal.ofReal (M.emissionLikelihood i τ)) =ᵐ[MeasureTheory.volume]
          fun τ ↦ ∑ g : Fin K,
            ENNReal.ofReal (M.emissionWeights i (Fin.castSucc g)) *
              ProbabilityTheory.gaussianPDF (M.gaussianMean g)
                (Real.toNNReal (M.gaussianVar g)) τ := by
      refine Filter.eventuallyEq_of_mem
        (MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton M.dropoutMask)) ?_
      intro τ hτ
      have hne : τ ≠ M.dropoutMask := by simpa using hτ
      dsimp only
      rw [M.emissionLikelihood_of_ne_dropoutMask i hne, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [ENNReal.ofReal_mul (hM.emissionWeights_nonneg i (Fin.castSucc g)),
          ProbabilityTheory.gaussianPDF_def]
      · exact fun g _ ↦ mul_nonneg (hM.emissionWeights_nonneg i (Fin.castSucc g))
          (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
    rw [MeasureTheory.withDensity_congr_ae hae]
    refine MeasureTheory.Measure.ext fun s hs ↦ ?_
    rw [MeasureTheory.withDensity_apply _ hs, sum_apply,
      MeasureTheory.lintegral_finsetSum _ fun g _ ↦
        (ProbabilityTheory.measurable_gaussianPDF _ _).const_mul _]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [MeasureTheory.lintegral_const_mul _ (ProbabilityTheory.measurable_gaussianPDF _ _),
      smul_apply, smul_eq_mul,
      ProbabilityTheory.gaussianReal_apply _ (hM.toNNReal_gaussianVar_ne_zero g) s]
  · rw [MeasureTheory.withDensity_congr_ae (MeasureTheory.ae_eq_dirac _)]
    change (MeasureTheory.Measure.dirac M.dropoutMask).withDensity
        (fun _ ↦ ENNReal.ofReal (M.emissionLikelihood i M.dropoutMask)) = _
    rw [MeasureTheory.withDensity_const, emissionLikelihood_dropoutMask]

end MeasureModel

end SemiContinuousHMM

end

/-! ### 2. Superposed Error & Delay Mismatch Estimator -/

public section

namespace SemiContinuousHMM

section DelayEstimator

/-- Superposed error $E_\lambda(k) = E_{\mathrm{topo}}(k) + E_{\mathrm{net}}(k)$ combining
distributed-topology error and network delay/dropout prediction error. -/
def superposedError {α : Type*} [Add α] (eTopo eNet : α) : α :=
  eTopo + eNet

/-- Unfolding formula for `SemiContinuousHMM.superposedError`. -/
lemma superposedError_def {α : Type*} [Add α] (eTopo eNet : α) :
    superposedError eTopo eNet = eTopo + eNet := by
  rfl

@[simp, grind =]
lemma superposedError_apply {α : Type*} [Add α] (eTopo eNet : α) :
    superposedError eTopo eNet = eTopo + eNet := by
  rfl

/-- If both the topological error and network prediction error vanish, their superposed error
vanishes. -/
theorem superposedError_eq_zero_of_eq_zero {α : Type*} [AddZeroClass α] {eTopo eNet : α}
    (hTopo : eTopo = 0) (hNet : eNet = 0) :
    superposedError eTopo eNet = 0 := by
  rw [superposedError_def, hTopo, hNet, add_zero]

/-- If both the topological error $E_{\mathrm{topo}}$ and network error $E_{\mathrm{net}}$ converge
to $0$ along a filter $l$, then the superposed error $E_\lambda$ also converges to $0$ along $l$. -/
theorem tendsto_superposedError_zero {ι α : Type*} [AddZeroClass α] [TopologicalSpace α]
    [ContinuousAdd α] {l : Filter ι} {eTopo eNet : ι → α}
    (hTopo : Filter.Tendsto eTopo l (nhds 0)) (hNet : Filter.Tendsto eNet l (nhds 0)) :
    Filter.Tendsto (fun k ↦ superposedError (eTopo k) (eNet k)) l (nhds 0) := by
  simpa [superposedError_def] using hTopo.add hNet

private noncomputable def finArgmin {k : ℕ} [NeZero k] (f : Fin k → ℝ) : Fin k :=
  let hEx : ∃ m : Fin k, ∀ j : Fin k, f m ≤ f j := by
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨m, fun j ↦ hm j (Finset.mem_univ j)⟩
  @Fin.find k (fun m ↦ ∀ j : Fin k, f m ≤ f j) (Classical.decPred _) hEx

private lemma finArgmin_le {k : ℕ} [NeZero k] (f : Fin k → ℝ) (j : Fin k) :
    f (finArgmin f) ≤ f j := by
  let hEx : ∃ m : Fin k, ∀ j' : Fin k, f m ≤ f j' := by
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨m, fun j' ↦ hm j' (Finset.mem_univ j')⟩
  exact @Fin.find_spec k (fun m ↦ ∀ j' : Fin k, f m ≤ f j') (Classical.decPred _) hEx j

private noncomputable def finArgmax {k : ℕ} [NeZero k] (f : Fin k → ℝ) : Fin k :=
  finArgmin (fun i ↦ -f i)

private lemma le_finArgmax {k : ℕ} [NeZero k] (f : Fin k → ℝ) (j : Fin k) :
    f j ≤ f (finArgmax f) :=
  neg_le_neg_iff.mp (finArgmin_le (fun i ↦ -f i) j)

/-- Packet delay mismatch estimator $\tau_{\mathrm{prev}} = \mathrm{arg\,min}_{\tau}
\|x_{\mathrm{rx}} - \hat{x}(\tau)\|_2$ over the finite candidate delay window
$\mathrm{Fin}\,(\tau_{\max} + 1)$, breaking ties canonically by least delay index. -/
noncomputable def estimatePrevDelay {n : Type*} [Fintype n] {τMax : ℕ}
    (xRx : n → ℝ) (xPred : Fin (τMax + 1) → n → ℝ) : Fin (τMax + 1) :=
  finArgmin fun τ ↦ ‖WithLp.toLp 2 (xRx - xPred τ)‖

/-- Unfolding formula for `SemiContinuousHMM.estimatePrevDelay` via its Euclidean $L^2$ mismatch
objective. -/
lemma estimatePrevDelay_def {n : Type*} [Fintype n] {τMax : ℕ}
    (xRx : n → ℝ) (xPred : Fin (τMax + 1) → n → ℝ) :
    ∃ τ₀ : Fin (τMax + 1), estimatePrevDelay xRx xPred = τ₀ ∧
      ∀ τ : Fin (τMax + 1),
        ‖WithLp.toLp 2 (xRx - xPred τ₀)‖ ≤ ‖WithLp.toLp 2 (xRx - xPred τ)‖ := by
  refine ⟨estimatePrevDelay xRx xPred, rfl, fun τ ↦ ?_⟩
  rw [estimatePrevDelay]
  exact finArgmin_le (fun τ' ↦ ‖WithLp.toLp 2 (xRx - xPred τ')‖) τ

/-- `SemiContinuousHMM.estimatePrevDelay` achieves the minimum Euclidean $L^2$ state-prediction
mismatch across all candidate delays $\tau \in \mathrm{Fin}\,(\tau_{\max} + 1)$. -/
theorem norm_sub_estimatePrevDelay_le {n : Type*} [Fintype n] {τMax : ℕ}
    (xRx : n → ℝ) (xPred : Fin (τMax + 1) → n → ℝ) (τ : Fin (τMax + 1)) :
    ‖WithLp.toLp 2 (xRx - xPred (estimatePrevDelay xRx xPred))‖ ≤
      ‖WithLp.toLp 2 (xRx - xPred τ)‖ := by
  rw [estimatePrevDelay]
  exact finArgmin_le (fun τ' ↦ ‖WithLp.toLp 2 (xRx - xPred τ')‖) τ

/-- Exact delay recovery: if the received state $x_{\mathrm{rx}}$ matches the predicted trajectory
at $\tau_{\mathrm{true}}$ and no other candidate delay produces the same state vector, then
`SemiContinuousHMM.estimatePrevDelay` uniquely recovers $\tau_{\mathrm{true}}$. -/
theorem estimatePrevDelay_eq_true_delay_of_unique_match {n : Type*} [Fintype n] {τMax : ℕ}
    {xRx : n → ℝ} {xPred : Fin (τMax + 1) → n → ℝ} {τTrue : Fin (τMax + 1)}
    (hMatch : xRx = xPred τTrue) (hUnique : ∀ τ : Fin (τMax + 1), τ ≠ τTrue → xPred τ ≠ xRx) :
    estimatePrevDelay xRx xPred = τTrue := by
  by_contra hne
  have hle : ‖WithLp.toLp 2 (xRx - xPred (estimatePrevDelay xRx xPred))‖ ≤ 0 := by
    calc
      ‖WithLp.toLp 2 (xRx - xPred (estimatePrevDelay xRx xPred))‖ ≤
          ‖WithLp.toLp 2 (xRx - xPred τTrue)‖ :=
        norm_sub_estimatePrevDelay_le xRx xPred τTrue
      _ = 0 := by rw [hMatch, sub_self, WithLp.toLp_zero, norm_zero]
  have hzero : WithLp.toLp 2 (xRx - xPred (estimatePrevDelay xRx xPred)) = 0 :=
    norm_le_zero_iff.mp hle
  have hsub : xRx - xPred (estimatePrevDelay xRx xPred) = 0 := by
    simpa using congrArg (WithLp.ofLp (p := 2)) hzero
  exact hUnique (estimatePrevDelay xRx xPred) hne (sub_eq_zero.mp hsub).symm

end DelayEstimator

end SemiContinuousHMM

end

/-! ### 3. Forward–Backward Variables & Evaluation Likelihood Invariant -/

@[expose] public section

namespace SemiContinuousHMM

section ForwardBackward

variable {N K : ℕ}

/-- Forward evaluation variable $\alpha_t(i)$ for an observation sequence
$\tau_{\mathrm{seq}} : \mathrm{Fin}\,(T + 1) \to \mathbb{R}$, defined recursively from
$\alpha_0(i) = \pi_i b_i^\lambda(\tau_0)$ and
$\alpha_{t+1}(i) = (\sum_j \alpha_t(j) a_{ji}^\lambda) b_i^\lambda(\tau_{t+1})$. -/
noncomputable def forwardVar (M : SemiContinuousHMM N K) {T : ℕ}
    (τSeq : Fin (T + 1) → ℝ) : Fin (T + 1) → Fin N → ℝ :=
  Fin.induction
    (fun i ↦ M.initProb i * M.emissionLikelihood i (τSeq 0))
    (fun t prev i ↦
      (∑ j : Fin N, prev j * M.transMatrix j i) * M.emissionLikelihood i (τSeq t.succ))

/-- Unfolding formula for `SemiContinuousHMM.forwardVar`. -/
lemma forwardVar_def (M : SemiContinuousHMM N K) {T : ℕ} (τSeq : Fin (T + 1) → ℝ) :
    M.forwardVar τSeq =
      Fin.induction
        (fun i ↦ M.initProb i * M.emissionLikelihood i (τSeq 0))
        (fun t prev i ↦
          (∑ j : Fin N, prev j * M.transMatrix j i) * M.emissionLikelihood i (τSeq t.succ)) :=
  rfl

@[simp, grind =]
lemma forwardVar_zero (M : SemiContinuousHMM N K) {T : ℕ}
    (τSeq : Fin (T + 1) → ℝ) (i : Fin N) :
    M.forwardVar τSeq 0 i = M.initProb i * M.emissionLikelihood i (τSeq 0) := by
  simp [forwardVar]

@[simp, grind =]
lemma forwardVar_succ (M : SemiContinuousHMM N K) {T : ℕ}
    (τSeq : Fin (T + 1) → ℝ) (t : Fin T) (i : Fin N) :
    M.forwardVar τSeq t.succ i =
      (∑ j : Fin N, M.forwardVar τSeq t.castSucc j * M.transMatrix j i) *
        M.emissionLikelihood i (τSeq t.succ) := by
  simp [forwardVar]

/-- Backward evaluation variable $\beta_t(i)$ for an observation sequence
$\tau_{\mathrm{seq}} : \mathrm{Fin}\,(T + 1) \to \mathbb{R}$, defined by reverse recursion from
$\beta_T(i) = 1$ and $\beta_t(i) = \sum_j a_{ij}^\lambda b_j^\lambda(\tau_{t+1}) \beta_{t+1}(j)$. -/
noncomputable def backwardVar (M : SemiContinuousHMM N K) {T : ℕ}
    (τSeq : Fin (T + 1) → ℝ) : Fin (T + 1) → Fin N → ℝ :=
  Fin.reverseInduction
    (fun _ ↦ 1)
    (fun t next i ↦
      ∑ j : Fin N, M.transMatrix i j * M.emissionLikelihood j (τSeq t.succ) * next j)

/-- Unfolding formula for `SemiContinuousHMM.backwardVar`. -/
lemma backwardVar_def (M : SemiContinuousHMM N K) {T : ℕ} (τSeq : Fin (T + 1) → ℝ) :
    M.backwardVar τSeq =
      Fin.reverseInduction
        (fun _ ↦ 1)
        (fun t next i ↦
          ∑ j : Fin N, M.transMatrix i j * M.emissionLikelihood j (τSeq t.succ) * next j) :=
  rfl

@[simp, grind =]
lemma backwardVar_last (M : SemiContinuousHMM N K) {T : ℕ}
    (τSeq : Fin (T + 1) → ℝ) (i : Fin N) :
    M.backwardVar τSeq (Fin.last T) i = 1 := by
  simp [backwardVar]

@[simp, grind =]
lemma backwardVar_castSucc (M : SemiContinuousHMM N K) {T : ℕ}
    (τSeq : Fin (T + 1) → ℝ) (t : Fin T) (i : Fin N) :
    M.backwardVar τSeq t.castSucc i =
      ∑ j : Fin N,
        M.transMatrix i j * M.emissionLikelihood j (τSeq t.succ) *
          M.backwardVar τSeq t.succ j := by
  simp [backwardVar]

/-- Forward variables $\alpha_t(i)$ are nonnegative for every stochastic SCHMM. -/
theorem forwardVar_nonneg {M : SemiContinuousHMM N K} (hM : M.IsStochastic) {T : ℕ}
    (τSeq : Fin (T + 1) → ℝ) (t : Fin (T + 1)) (i : Fin N) :
    0 ≤ M.forwardVar τSeq t i := by
  induction t using Fin.induction generalizing i with
  | zero =>
    rw [forwardVar_zero]
    exact mul_nonneg (hM.initProb_nonneg i) (M.emissionLikelihood_nonneg hM i (τSeq 0))
  | succ t ih =>
    rw [forwardVar_succ]
    exact mul_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ih j) (hM.transMatrix_nonneg j i))
      (M.emissionLikelihood_nonneg hM i (τSeq t.succ))

/-- Backward variables $\beta_t(i)$ are nonnegative for every stochastic SCHMM. -/
theorem backwardVar_nonneg {M : SemiContinuousHMM N K} (hM : M.IsStochastic) {T : ℕ}
    (τSeq : Fin (T + 1) → ℝ) (t : Fin (T + 1)) (i : Fin N) :
    0 ≤ M.backwardVar τSeq t i := by
  induction t using Fin.reverseInduction generalizing i with
  | last =>
    rw [backwardVar_last]
    exact zero_le_one
  | cast t ih =>
    rw [backwardVar_castSucc]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (ih j)
    exact mul_nonneg (hM.transMatrix_nonneg i j) (M.emissionLikelihood_nonneg hM j (τSeq t.succ))

private lemma sum_forwardVar_mul_backwardVar_castSucc (M : SemiContinuousHMM N K) {T : ℕ}
    (τSeq : Fin (T + 1) → ℝ) (t : Fin T) :
    (∑ i : Fin N, M.forwardVar τSeq t.castSucc i * M.backwardVar τSeq t.castSucc i) =
      ∑ j : Fin N, M.forwardVar τSeq t.succ j * M.backwardVar τSeq t.succ j := by
  simp_rw [backwardVar_castSucc, Finset.mul_sum, forwardVar_succ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Fundamental forward-backward evaluation invariant: at every time step $t \in \mathrm{Fin}\,(T +
1)$, the inner product $\sum_{i=0}^{N - 1} \alpha_t(i)\beta_t(i)$ equals the terminal
observation-sequence likelihood $\sum_{i=0}^{N - 1} \alpha_T(i)$. -/
theorem sum_forwardVar_mul_backwardVar_eq (M : SemiContinuousHMM N K) {T : ℕ}
    (τSeq : Fin (T + 1) → ℝ) (t : Fin (T + 1)) :
    (∑ i : Fin N, M.forwardVar τSeq t i * M.backwardVar τSeq t i) =
      ∑ i : Fin N, M.forwardVar τSeq (Fin.last T) i := by
  induction t using Fin.reverseInduction with
  | last => simp
  | cast t ih => rw [sum_forwardVar_mul_backwardVar_castSucc, ih]

end ForwardBackward

/-! ### 4. Incremental EM Updates, Transition Normalization Discrepancy, & Repaired Update -/

section IncrementalEM

variable {N K : ℕ}

/-- Posterior state responsibility $\gamma_t(i) = \frac{\pi_i b_i^\lambda(\tau_{\mathrm{prev}})}
{\sum_j \pi_j b_j^\lambda(\tau_{\mathrm{prev}})}$ in the incremental EM step. -/
noncomputable def stateResponsibility (M : SemiContinuousHMM N K)
    (τPrev : ℝ) (i : Fin N) : ℝ :=
  M.initProb i * M.emissionLikelihood i τPrev /
    ∑ j : Fin N, M.initProb j * M.emissionLikelihood j τPrev

/-- Unfolding formula for `SemiContinuousHMM.stateResponsibility`. -/
lemma stateResponsibility_def (M : SemiContinuousHMM N K) (τPrev : ℝ) :
    M.stateResponsibility τPrev = fun i ↦
      M.initProb i * M.emissionLikelihood i τPrev /
        ∑ j : Fin N, M.initProb j * M.emissionLikelihood j τPrev :=
  rfl

@[simp, grind =]
lemma stateResponsibility_apply (M : SemiContinuousHMM N K) (τPrev : ℝ) (i : Fin N) :
    M.stateResponsibility τPrev i =
      M.initProb i * M.emissionLikelihood i τPrev /
        ∑ j : Fin N, M.initProb j * M.emissionLikelihood j τPrev :=
  rfl

/-- State responsibilities $\gamma_t(i)$ are nonnegative for any stochastic SCHMM. -/
lemma stateResponsibility_nonneg {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    (τPrev : ℝ) (i : Fin N) : 0 ≤ M.stateResponsibility τPrev i := by
  rw [stateResponsibility_apply]
  exact div_nonneg (mul_nonneg (hM.initProb_nonneg i) (M.emissionLikelihood_nonneg hM i τPrev))
    (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hM.initProb_nonneg j) (M.emissionLikelihood_nonneg hM j τPrev))

/-- When the observation marginal $\sum_j \pi_j b_j^\lambda(\tau_{\mathrm{prev}})$ is strictly
positive, the state responsibilities sum to $1$. -/
lemma sum_stateResponsibility (M : SemiContinuousHMM N K) {τPrev : ℝ}
    (hPos : 0 < ∑ j : Fin N, M.initProb j * M.emissionLikelihood j τPrev) :
    ∑ i : Fin N, M.stateResponsibility τPrev i = 1 := by
  simp_rw [stateResponsibility_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hPos.ne'

/-- When `M.IsStochastic` and the observation marginal is strictly positive, the posterior state
responsibility vector $\gamma_t$ is a probability distribution on $\mathrm{Fin}\,N$. -/
theorem isProbDist_stateResponsibility {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    {τPrev : ℝ} (hPos : 0 < ∑ j : Fin N, M.initProb j * M.emissionLikelihood j τPrev) :
    ProbabilityTheory.IsProbDist (M.stateResponsibility τPrev) :=
  ⟨M.stateResponsibility_nonneg hM τPrev, M.sum_stateResponsibility hPos⟩

/-- When `M.IsStochastic` and the observation marginal is strictly positive, the posterior state
responsibility vector $\gamma_t$ belongs to the standard simplex on $\mathrm{Fin}\,N$. -/
theorem stateResponsibility_mem_stdSimplex {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    {τPrev : ℝ} (hPos : 0 < ∑ j : Fin N, M.initProb j * M.emissionLikelihood j τPrev) :
    M.stateResponsibility τPrev ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ (t.weights : Fin N → ℝ)) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mp (M.isProbDist_stateResponsibility hM hPos)

/-- Literal joint-normalized transition responsibility
$\gamma_t(i, j) = \frac{\pi_i a_{ij}^\lambda b_j^\lambda(\tau_{\mathrm{prev}})}
{\sum_{p,q} \pi_p a_{pq}^\lambda b_q^\lambda(\tau_{\mathrm{prev}})}$ across all state pairs
$(i, j) \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N$. -/
noncomputable def literalTransResponsibility (M : SemiContinuousHMM N K)
    (τPrev : ℝ) (i j : Fin N) : ℝ :=
  (M.initProb i * M.transMatrix i j * M.emissionLikelihood j τPrev) /
    ∑ p : Fin N, ∑ q : Fin N,
      (M.initProb p * M.transMatrix p q * M.emissionLikelihood q τPrev)

/-- Unfolding formula for `SemiContinuousHMM.literalTransResponsibility`. -/
lemma literalTransResponsibility_def (M : SemiContinuousHMM N K) (τPrev : ℝ) :
    M.literalTransResponsibility τPrev = fun i j ↦
      (M.initProb i * M.transMatrix i j * M.emissionLikelihood j τPrev) /
        ∑ p : Fin N, ∑ q : Fin N,
          (M.initProb p * M.transMatrix p q * M.emissionLikelihood q τPrev) :=
  rfl

@[simp, grind =]
lemma literalTransResponsibility_apply (M : SemiContinuousHMM N K)
    (τPrev : ℝ) (i j : Fin N) :
    M.literalTransResponsibility τPrev i j =
      (M.initProb i * M.transMatrix i j * M.emissionLikelihood j τPrev) /
        ∑ p : Fin N, ∑ q : Fin N,
          (M.initProb p * M.transMatrix p q * M.emissionLikelihood q τPrev) :=
  rfl

/-- When the joint normalizer is strictly positive, the literal joint transition responsibilities
sum to $1$ across the entire $N \times N$ table. -/
lemma sum_literalTransResponsibility (M : SemiContinuousHMM N K) {τPrev : ℝ}
    (hPos : 0 < ∑ p : Fin N, ∑ q : Fin N,
      (M.initProb p * M.transMatrix p q * M.emissionLikelihood q τPrev)) :
    ∑ i : Fin N, ∑ j : Fin N, M.literalTransResponsibility τPrev i j = 1 := by
  simp_rw [literalTransResponsibility_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hPos.ne'

/-- Updated initial probability vector $\pi_i \leftarrow (1 - \eta)\pi_i + \eta\,\gamma_t(i)$ in
the incremental EM update with learning rate $\eta \in \mathbb{R}$. -/
noncomputable def updatedInitProb (M : SemiContinuousHMM N K) (η τPrev : ℝ) : Fin N → ℝ :=
  fun i ↦ (1 - η) * M.initProb i + η * M.stateResponsibility τPrev i

/-- Unfolding formula for `SemiContinuousHMM.updatedInitProb`. -/
lemma updatedInitProb_def (M : SemiContinuousHMM N K) (η τPrev : ℝ) :
    M.updatedInitProb η τPrev =
      fun i ↦ (1 - η) * M.initProb i + η * M.stateResponsibility τPrev i :=
  rfl

@[simp, grind =]
lemma updatedInitProb_apply (M : SemiContinuousHMM N K) (η τPrev : ℝ) (i : Fin N) :
    M.updatedInitProb η τPrev i =
      (1 - η) * M.initProb i + η * M.stateResponsibility τPrev i :=
  rfl

/-- For $\eta \in [0, 1]$, positive observation marginal, and `M.IsStochastic`, the updated initial
state distribution remains a valid probability distribution on $\mathrm{Fin}\,N$. -/
theorem isProbDist_updatedInitProb {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    {η τPrev : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hPos : 0 < ∑ j : Fin N, M.initProb j * M.emissionLikelihood j τPrev) :
    ProbabilityTheory.IsProbDist (M.updatedInitProb η τPrev) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [updatedInitProb_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hη₁) (hM.initProb_nonneg i))
      (mul_nonneg hη₀ (M.stateResponsibility_nonneg hM τPrev i))
  · simp_rw [updatedInitProb_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM.sum_initProb,
      M.sum_stateResponsibility hPos]
    ring

/-- For $\eta \in [0, 1]$, positive observation marginal, and `M.IsStochastic`, the updated initial
state distribution belongs to the standard simplex on $\mathrm{Fin}\,N$. -/
theorem updatedInitProb_mem_stdSimplex {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    {η τPrev : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hPos : 0 < ∑ j : Fin N, M.initProb j * M.emissionLikelihood j τPrev) :
    M.updatedInitProb η τPrev ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ (t.weights : Fin N → ℝ)) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mp (M.isProbDist_updatedInitProb hM hη₀ hη₁ hPos)

/-- Literal incremental transition matrix update
$a_{ij}^\lambda \leftarrow (1 - \eta)a_{ij}^\lambda + \eta\,\gamma_t(i, j)$ using the
joint-normalized transition responsibilities `SemiContinuousHMM.literalTransResponsibility`. -/
noncomputable def literalUpdatedTransMatrix (M : SemiContinuousHMM N K)
    (η τPrev : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (1 - η) * M.transMatrix i j + η * M.literalTransResponsibility τPrev i j

/-- Unfolding formula for `SemiContinuousHMM.literalUpdatedTransMatrix`. -/
lemma literalUpdatedTransMatrix_def (M : SemiContinuousHMM N K) (η τPrev : ℝ) :
    M.literalUpdatedTransMatrix η τPrev =
      Matrix.of fun i j ↦
        (1 - η) * M.transMatrix i j + η * M.literalTransResponsibility τPrev i j :=
  rfl

@[simp, grind =]
lemma literalUpdatedTransMatrix_apply (M : SemiContinuousHMM N K)
    (η τPrev : ℝ) (i j : Fin N) :
    M.literalUpdatedTransMatrix η τPrev i j =
      (1 - η) * M.transMatrix i j + η * M.literalTransResponsibility τPrev i j :=
  rfl

/-- Total entry sum of `SemiContinuousHMM.literalUpdatedTransMatrix`: when `M.IsStochastic` and the
joint normalizer is strictly positive, summing across all $N$ rows yields $N - \eta(N - 1)$ instead
of $N$. -/
theorem sum_literalUpdatedTransMatrix {M : SemiContinuousHMM N K} (hM : M.IsStochastic)
    (η : ℝ) {τPrev : ℝ}
    (hPos : 0 < ∑ p : Fin N, ∑ q : Fin N,
      (M.initProb p * M.transMatrix p q * M.emissionLikelihood q τPrev)) :
    ∑ i : Fin N, ∑ j : Fin N, M.literalUpdatedTransMatrix η τPrev i j =
      (N : ℝ) - η * ((N : ℝ) - 1) := by
  have hSumA : (∑ i : Fin N, ∑ j : Fin N, M.transMatrix i j) = (N : ℝ) := by
    simp [hM.sum_transMatrix_row]
  have hSplit :
      (∑ i : Fin N, ∑ j : Fin N, M.literalUpdatedTransMatrix η τPrev i j) =
        (1 - η) * (∑ i : Fin N, ∑ j : Fin N, M.transMatrix i j) +
          η * (∑ i : Fin N, ∑ j : Fin N, M.literalTransResponsibility τPrev i j) := by
    simp_rw [literalUpdatedTransMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hSplit, hSumA, M.sum_literalTransResponsibility hPos]
  ring

/-- Whenever $N \ge 2$, $\eta > 0$, `M.IsStochastic`, and the joint normalizer is positive, the
literal joint-normalized transition update fails to be row-stochastic. -/
theorem not_rowStochastic_literalUpdatedTransMatrix {M : SemiContinuousHMM N K}
    (hN : 2 ≤ N) {η τPrev : ℝ} (hη : 0 < η) (hM : M.IsStochastic)
    (hPos : 0 < ∑ p : Fin N, ∑ q : Fin N,
      (M.initProb p * M.transMatrix p q * M.emissionLikelihood q τPrev)) :
    M.literalUpdatedTransMatrix η τPrev ∉ Matrix.rowStochastic ℝ (Fin N) := by
  intro hStoch
  have hRowSum :
      (∑ i : Fin N, ∑ j : Fin N, M.literalUpdatedTransMatrix η τPrev i j) = (N : ℝ) := by
    simp_rw [Matrix.sum_row_of_mem_rowStochastic hStoch]
    simp
  have hTotal := M.sum_literalUpdatedTransMatrix hM η hPos
  have hNReal : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  nlinarith

/-- Calibrated offline-trained 3-state, 4-distribution SCHMM parameters $\lambda^*$ from Section V.A
with three Gaussian delay distributions (means $46.00, 49.85, 58.17$ ms) and one Dirac dropout
distribution masked at $\Gamma = 10^5$ ms. -/
noncomputable def sectionFiveOfflineSCHMM : SemiContinuousHMM 3 3 where
  initProb := ![4215 / 10000, 4572 / 10000, 1213 / 10000]
  transMatrix := Matrix.of
    ![![6832 / 10000, 2079 / 10000, 1089 / 10000],
      ![2894 / 10000, 5538 / 10000, 1568 / 10000],
      ![1245 / 10000, 3761 / 10000, 4994 / 10000]]
  emissionWeights := Matrix.of
    ![![221 / 10000, 4528 / 10000, 3647 / 10000, 1604 / 10000],
      ![213 / 10000, 5327 / 10000, 2934 / 10000, 1526 / 10000],
      ![198 / 10000, 5021 / 10000, 3504 / 10000, 1277 / 10000]]
  gaussianMean := ![46, 4985 / 100, 5817 / 100]
  gaussianVar := ![(4149 / 10000) ^ 2, (10733 / 10000) ^ 2, (29872 / 10000) ^ 2]
  dropoutMask := 100000

/-- Online-adapted SCHMM parameters of Agent 3 after $10$ seconds of distributed simulation in
Section V.A. -/
noncomputable def sectionFiveOnlineAgent3SCHMM : SemiContinuousHMM 3 3 where
  initProb := ![4585 / 10000, 4452 / 10000, 963 / 10000]
  transMatrix := Matrix.of
    ![![6735 / 10000, 2170 / 10000, 1095 / 10000],
      ![2950 / 10000, 5477 / 10000, 1573 / 10000],
      ![1301 / 10000, 3704 / 10000, 4995 / 10000]]
  emissionWeights := Matrix.of
    ![![250 / 10000, 4480 / 10000, 3680 / 10000, 1590 / 10000],
      ![251 / 10000, 5279 / 10000, 2973 / 10000, 1497 / 10000],
      ![198 / 10000, 5111 / 10000, 3415 / 10000, 1276 / 10000]]
  gaussianMean := ![4666 / 100, 4829 / 100, 5587 / 100]
  gaussianVar := ![(4094 / 10000) ^ 2, (14031 / 10000) ^ 2, (28222 / 10000) ^ 2]
  dropoutMask := 100000

/-- The Section V.A offline-calibrated SCHMM satisfies `SemiContinuousHMM.IsStochastic`. -/
theorem sectionFiveOfflineSCHMM_isStochastic : sectionFiveOfflineSCHMM.IsStochastic := by
  rw [isStochastic_iff, Matrix.mem_rowStochastic_iff_sum]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ⟨fun d ↦ ?_, ?_⟩, fun g ↦ ?_⟩
  · fin_cases i <;> norm_num [sectionFiveOfflineSCHMM]
  · simp [Fin.sum_univ_three, sectionFiveOfflineSCHMM]
    norm_num
  · fin_cases i <;> fin_cases j <;> norm_num [sectionFiveOfflineSCHMM]
  · fin_cases i <;> simp [Fin.sum_univ_three, sectionFiveOfflineSCHMM] <;> norm_num
  · fin_cases i <;> fin_cases d <;> norm_num [sectionFiveOfflineSCHMM]
  · fin_cases i <;> simp [Fin.sum_univ_four, sectionFiveOfflineSCHMM] <;> norm_num
  · fin_cases g <;> norm_num [sectionFiveOfflineSCHMM]

/-- The Section V.A online-adapted Agent 3 SCHMM satisfies `SemiContinuousHMM.IsStochastic`. -/
theorem sectionFiveOnlineAgent3SCHMM_isStochastic : sectionFiveOnlineAgent3SCHMM.IsStochastic := by
  rw [isStochastic_iff, Matrix.mem_rowStochastic_iff_sum]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ⟨fun d ↦ ?_, ?_⟩, fun g ↦ ?_⟩
  · fin_cases i <;> norm_num [sectionFiveOnlineAgent3SCHMM]
  · simp [Fin.sum_univ_three, sectionFiveOnlineAgent3SCHMM]
    norm_num
  · fin_cases i <;> fin_cases j <;> norm_num [sectionFiveOnlineAgent3SCHMM]
  · fin_cases i <;> simp [Fin.sum_univ_three, sectionFiveOnlineAgent3SCHMM] <;> norm_num
  · fin_cases i <;> fin_cases d <;> norm_num [sectionFiveOnlineAgent3SCHMM]
  · fin_cases i <;> simp [Fin.sum_univ_four, sectionFiveOnlineAgent3SCHMM] <;> norm_num
  · fin_cases g <;> norm_num [sectionFiveOnlineAgent3SCHMM]

/-- Online adaptation in Section V.A strictly modifies the offline SCHMM parameters. -/
theorem sectionFiveOfflineSCHMM_ne_onlineAgent3 :
    sectionFiveOfflineSCHMM ≠ sectionFiveOnlineAgent3SCHMM := by
  intro hEq
  have h0 : sectionFiveOfflineSCHMM.initProb 0 = sectionFiveOnlineAgent3SCHMM.initProb 0 :=
    congrArg (fun M ↦ M.initProb 0) hEq
  norm_num [sectionFiveOfflineSCHMM, sectionFiveOnlineAgent3SCHMM] at h0

private lemma sectionFiveOfflineSCHMM_emissionLikelihood_pos {τ : ℝ}
    (hτ : τ ≠ sectionFiveOfflineSCHMM.dropoutMask) (j : Fin 3) :
    0 < sectionFiveOfflineSCHMM.emissionLikelihood j τ := by
  refine sectionFiveOfflineSCHMM.emissionLikelihood_pos sectionFiveOfflineSCHMM_isStochastic
    (Or.inr ⟨hτ, 0, ?_⟩)
  fin_cases j <;> norm_num [sectionFiveOfflineSCHMM]

private lemma sectionFiveOfflineSCHMM_initNormalizer_pos {τ : ℝ}
    (hτ : τ ≠ sectionFiveOfflineSCHMM.dropoutMask) :
    0 < ∑ j : Fin 3,
      sectionFiveOfflineSCHMM.initProb j * sectionFiveOfflineSCHMM.emissionLikelihood j τ := by
  refine Finset.sum_pos (fun j _ ↦ mul_pos ?_
    (sectionFiveOfflineSCHMM_emissionLikelihood_pos hτ j)) Finset.univ_nonempty
  fin_cases j <;> norm_num [sectionFiveOfflineSCHMM]

private lemma sectionFiveOfflineSCHMM_rowNormalizer_pos {τ : ℝ}
    (hτ : τ ≠ sectionFiveOfflineSCHMM.dropoutMask) (i : Fin 3) :
    0 < ∑ q : Fin 3,
      sectionFiveOfflineSCHMM.transMatrix i q * sectionFiveOfflineSCHMM.emissionLikelihood q τ := by
  refine Finset.sum_pos (fun q _ ↦ mul_pos ?_
    (sectionFiveOfflineSCHMM_emissionLikelihood_pos hτ q)) Finset.univ_nonempty
  fin_cases i <;> fin_cases q <;> norm_num [sectionFiveOfflineSCHMM]

private lemma sectionFiveOfflineSCHMM_jointNormalizer_pos {τ : ℝ}
    (hτ : τ ≠ sectionFiveOfflineSCHMM.dropoutMask) :
    0 < ∑ p : Fin 3, ∑ q : Fin 3,
      (sectionFiveOfflineSCHMM.initProb p * sectionFiveOfflineSCHMM.transMatrix p q *
        sectionFiveOfflineSCHMM.emissionLikelihood q τ) := by
  refine Finset.sum_pos (fun p _ ↦ ?_) Finset.univ_nonempty
  simp_rw [mul_assoc, ← Finset.mul_sum]
  refine mul_pos ?_ (sectionFiveOfflineSCHMM_rowNormalizer_pos hτ p)
  fin_cases p <;> norm_num [sectionFiveOfflineSCHMM]

/-- Concrete benchmark disproof on the calibrated Section V.A model: one literal incremental EM step
at learning rate $\eta = 0.1$ and delay observation $\tau_{\mathrm{prev}} = 49.85$ ms produces a
non-row-stochastic transition matrix. -/
theorem not_rowStochastic_sectionFiveOfflineSCHMM :
    sectionFiveOfflineSCHMM.literalUpdatedTransMatrix (1 / 10) (4985 / 100) ∉
      Matrix.rowStochastic ℝ (Fin 3) := by
  refine sectionFiveOfflineSCHMM.not_rowStochastic_literalUpdatedTransMatrix (by decide)
    (by norm_num) sectionFiveOfflineSCHMM_isStochastic
    (sectionFiveOfflineSCHMM_jointNormalizer_pos ?_)
  norm_num [sectionFiveOfflineSCHMM]

/-- Row-normalized conditional transition responsibility
$\xi_t(i, j) = \frac{a_{ij}^\lambda b_j^\lambda(\tau_{\mathrm{prev}})}
{\sum_q a_{iq}^\lambda b_q^\lambda(\tau_{\mathrm{prev}})}$, conditioning the joint transition
posterior on the source state $i$. -/
noncomputable def repairedTransResponsibility (M : SemiContinuousHMM N K)
    (τPrev : ℝ) (i j : Fin N) : ℝ :=
  (M.transMatrix i j * M.emissionLikelihood j τPrev) /
    ∑ q : Fin N, (M.transMatrix i q * M.emissionLikelihood q τPrev)

/-- Unfolding formula for `SemiContinuousHMM.repairedTransResponsibility`. -/
lemma repairedTransResponsibility_def (M : SemiContinuousHMM N K) (τPrev : ℝ) :
    M.repairedTransResponsibility τPrev = fun i j ↦
      (M.transMatrix i j * M.emissionLikelihood j τPrev) /
        ∑ q : Fin N, (M.transMatrix i q * M.emissionLikelihood q τPrev) :=
  rfl

@[simp, grind =]
lemma repairedTransResponsibility_apply (M : SemiContinuousHMM N K)
    (τPrev : ℝ) (i j : Fin N) :
    M.repairedTransResponsibility τPrev i j =
      (M.transMatrix i j * M.emissionLikelihood j τPrev) /
        ∑ q : Fin N, (M.transMatrix i q * M.emissionLikelihood q τPrev) :=
  rfl

/-- Conditional Bayes relation between `SemiContinuousHMM.repairedTransResponsibility` and
`SemiContinuousHMM.literalTransResponsibility`: for any state $i$ with $\pi_i > 0$ and positive row
and joint normalizers, $\xi_t(i, j) = \gamma_t(i, j) / \sum_q \gamma_t(i, q)$. -/
theorem repairedTransResponsibility_eq_div_sum_literalTransResponsibility
    (M : SemiContinuousHMM N K) {τPrev : ℝ} {i : Fin N} (hπ : 0 < M.initProb i)
    (hRow : 0 < ∑ q : Fin N, M.transMatrix i q * M.emissionLikelihood q τPrev)
    (hJoint : 0 < ∑ p : Fin N, ∑ q : Fin N,
      (M.initProb p * M.transMatrix p q * M.emissionLikelihood q τPrev))
    (j : Fin N) :
    M.repairedTransResponsibility τPrev i j =
      M.literalTransResponsibility τPrev i j /
        ∑ q : Fin N, M.literalTransResponsibility τPrev i q := by
  let Z := ∑ p : Fin N, ∑ q : Fin N,
    (M.initProb p * M.transMatrix p q * M.emissionLikelihood q τPrev)
  let R := ∑ q : Fin N, M.transMatrix i q * M.emissionLikelihood q τPrev
  have hSumRow :
      (∑ q : Fin N, M.literalTransResponsibility τPrev i q) = M.initProb i * R / Z := by
    calc
      (∑ q : Fin N, M.literalTransResponsibility τPrev i q) =
          ∑ q : Fin N,
            (M.initProb i * (M.transMatrix i q * M.emissionLikelihood q τPrev)) * Z⁻¹ :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [literalTransResponsibility_apply, div_eq_mul_inv]
          dsimp only [Z]
          ring
      _ = (∑ q : Fin N,
            M.initProb i * (M.transMatrix i q * M.emissionLikelihood q τPrev)) * Z⁻¹ :=
        (Finset.sum_mul _ _ _).symm
      _ = (M.initProb i * R) * Z⁻¹ := by rw [← Finset.mul_sum]
      _ = M.initProb i * R / Z := (div_eq_mul_inv _ _).symm
  rw [hSumRow]
  change (M.transMatrix i j * M.emissionLikelihood j τPrev) / R =
    (M.initProb i * M.transMatrix i j * M.emissionLikelihood j τPrev / Z) /
      (M.initProb i * R / Z)
  have hπNe : M.initProb i ≠ 0 := hπ.ne'
  have hRowNe : R ≠ 0 := hRow.ne'
  have hJointNe : Z ≠ 0 := hJoint.ne'
  field_simp

/-- Row-normalized incremental transition matrix update
$a_{ij}^\lambda \leftarrow (1 - \eta)a_{ij}^\lambda + \eta\,\xi_t(i, j)$. -/
noncomputable def repairedUpdatedTransMatrix (M : SemiContinuousHMM N K)
    (η τPrev : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (1 - η) * M.transMatrix i j + η * M.repairedTransResponsibility τPrev i j

/-- Unfolding formula for `SemiContinuousHMM.repairedUpdatedTransMatrix`. -/
lemma repairedUpdatedTransMatrix_def (M : SemiContinuousHMM N K) (η τPrev : ℝ) :
    M.repairedUpdatedTransMatrix η τPrev =
      Matrix.of fun i j ↦
        (1 - η) * M.transMatrix i j + η * M.repairedTransResponsibility τPrev i j :=
  rfl

@[simp, grind =]
lemma repairedUpdatedTransMatrix_apply (M : SemiContinuousHMM N K)
    (η τPrev : ℝ) (i j : Fin N) :
    M.repairedUpdatedTransMatrix η τPrev i j =
      (1 - η) * M.transMatrix i j + η * M.repairedTransResponsibility τPrev i j :=
  rfl

/-- When `M.IsStochastic`, $\eta \in [0, 1]$, and every row normalizer is strictly positive, the
repaired incremental transition matrix update preserves `Matrix.rowStochastic`. -/
theorem rowStochastic_repairedUpdatedTransMatrix {M : SemiContinuousHMM N K}
    (hM : M.IsStochastic) {η τPrev : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hRow : ∀ i : Fin N, 0 < ∑ q : Fin N, M.transMatrix i q * M.emissionLikelihood q τPrev) :
    M.repairedUpdatedTransMatrix η τPrev ∈ Matrix.rowStochastic ℝ (Fin N) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [repairedUpdatedTransMatrix_apply, repairedTransResponsibility_apply]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr hη₁) (hM.transMatrix_nonneg i j))
      (mul_nonneg hη₀ (div_nonneg ?_ (hRow i).le))
    exact mul_nonneg (hM.transMatrix_nonneg i j) (M.emissionLikelihood_nonneg hM j τPrev)
  · have hRowSum : ∑ j : Fin N, M.repairedTransResponsibility τPrev i j = 1 := by
      simp_rw [repairedTransResponsibility_apply, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (hRow i).ne'
    simp_rw [repairedUpdatedTransMatrix_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM.sum_transMatrix_row i,
      hRowSum]
    ring

/-- Repaired single-observation incremental EM parameter update on a semi-continuous HMM with $N$
hidden states and $N$ state-indexed Gaussian delay components plus one Dirac dropout component. -/
noncomputable def repairedIncrementalEMStep (M : SemiContinuousHMM N N)
    (η τPrev : ℝ) : SemiContinuousHMM N N where
  initProb := M.updatedInitProb η τPrev
  transMatrix := M.repairedUpdatedTransMatrix η τPrev
  emissionWeights := M.emissionWeights
  gaussianMean := fun i ↦ (1 - η) * M.gaussianMean i + η * M.stateResponsibility τPrev i * τPrev
  gaussianVar := fun i ↦
    (1 - η) * M.gaussianVar i + η * M.stateResponsibility τPrev i * (τPrev - M.gaussianMean i) ^ 2
  dropoutMask := M.dropoutMask

/-- Unfolding formula for `SemiContinuousHMM.repairedIncrementalEMStep`. -/
lemma repairedIncrementalEMStep_def (M : SemiContinuousHMM N N) (η τPrev : ℝ) :
    M.repairedIncrementalEMStep η τPrev =
      { initProb := M.updatedInitProb η τPrev
        transMatrix := M.repairedUpdatedTransMatrix η τPrev
        emissionWeights := M.emissionWeights
        gaussianMean := fun i ↦
          (1 - η) * M.gaussianMean i + η * M.stateResponsibility τPrev i * τPrev
        gaussianVar := fun i ↦
          (1 - η) * M.gaussianVar i +
            η * M.stateResponsibility τPrev i * (τPrev - M.gaussianMean i) ^ 2
        dropoutMask := M.dropoutMask } :=
  rfl

@[simp, grind =]
lemma repairedIncrementalEMStep_initProb (M : SemiContinuousHMM N N) (η τPrev : ℝ) :
    (M.repairedIncrementalEMStep η τPrev).initProb = M.updatedInitProb η τPrev :=
  rfl

@[simp, grind =]
lemma repairedIncrementalEMStep_transMatrix (M : SemiContinuousHMM N N) (η τPrev : ℝ) :
    (M.repairedIncrementalEMStep η τPrev).transMatrix = M.repairedUpdatedTransMatrix η τPrev :=
  rfl

@[simp, grind =]
lemma repairedIncrementalEMStep_emissionWeights (M : SemiContinuousHMM N N) (η τPrev : ℝ) :
    (M.repairedIncrementalEMStep η τPrev).emissionWeights = M.emissionWeights :=
  rfl

@[simp, grind =]
lemma repairedIncrementalEMStep_gaussianMean (M : SemiContinuousHMM N N)
    (η τPrev : ℝ) (i : Fin N) :
    (M.repairedIncrementalEMStep η τPrev).gaussianMean i =
      (1 - η) * M.gaussianMean i + η * M.stateResponsibility τPrev i * τPrev :=
  rfl

@[simp, grind =]
lemma repairedIncrementalEMStep_gaussianVar (M : SemiContinuousHMM N N)
    (η τPrev : ℝ) (i : Fin N) :
    (M.repairedIncrementalEMStep η τPrev).gaussianVar i =
      (1 - η) * M.gaussianVar i +
        η * M.stateResponsibility τPrev i * (τPrev - M.gaussianMean i) ^ 2 :=
  rfl

@[simp, grind =]
lemma repairedIncrementalEMStep_dropoutMask (M : SemiContinuousHMM N N) (η τPrev : ℝ) :
    (M.repairedIncrementalEMStep η τPrev).dropoutMask = M.dropoutMask :=
  rfl

/-- Full stochasticity preservation of `SemiContinuousHMM.repairedIncrementalEMStep`: for any
stochastic SCHMM, learning rate $\eta \in [0, 1)$, positive initial observation marginal, and
positive row observation marginals, the updated SCHMM remains stochastic with strictly positive
Gaussian variances. -/
theorem isStochastic_repairedIncrementalEMStep {M : SemiContinuousHMM N N}
    (hM : M.IsStochastic) {η τPrev : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hInitPos : 0 < ∑ j : Fin N, M.initProb j * M.emissionLikelihood j τPrev)
    (hRowPos : ∀ i : Fin N, 0 < ∑ q : Fin N, M.transMatrix i q * M.emissionLikelihood q τPrev) :
    (M.repairedIncrementalEMStep η τPrev).IsStochastic := by
  refine ⟨M.isProbDist_updatedInitProb hM hη₀ hη₁.le hInitPos,
    M.rowStochastic_repairedUpdatedTransMatrix hM hη₀ hη₁.le hRowPos,
    hM.isProbDist_emissionWeights, fun i ↦ ?_⟩
  rw [repairedIncrementalEMStep_gaussianVar]
  have hFirst : 0 < (1 - η) * M.gaussianVar i :=
    mul_pos (sub_pos.mpr hη₁) (hM.gaussianVar_pos i)
  have hSecond : 0 ≤ η * M.stateResponsibility τPrev i * (τPrev - M.gaussianMean i) ^ 2 :=
    mul_nonneg (mul_nonneg hη₀ (M.stateResponsibility_nonneg hM τPrev i)) (sq_nonneg _)
  linarith

/-- Concrete instantiation on the calibrated Section V.A model: the repaired incremental EM step at
$\eta = 0.1$ and $\tau_{\mathrm{prev}} = 49.85$ ms preserves `SemiContinuousHMM.IsStochastic`. -/
theorem isStochastic_repairedIncrementalEMStep_sectionFiveOfflineSCHMM :
    (sectionFiveOfflineSCHMM.repairedIncrementalEMStep (1 / 10) (4985 / 100)).IsStochastic := by
  have hne : (4985 / 100 : ℝ) ≠ sectionFiveOfflineSCHMM.dropoutMask := by
    norm_num [sectionFiveOfflineSCHMM]
  exact sectionFiveOfflineSCHMM.isStochastic_repairedIncrementalEMStep
    sectionFiveOfflineSCHMM_isStochastic (by norm_num) (by norm_num)
    (sectionFiveOfflineSCHMM_initNormalizer_pos hne)
    (sectionFiveOfflineSCHMM_rowNormalizer_pos hne)

end IncrementalEM

end SemiContinuousHMM

end

/-! ### 5. Adapted Viterbi State Decoding & Gaussian Mode Delay Prediction -/

public section

open scoped BigOperators ENNReal NNReal Real

namespace SemiContinuousHMM

section AdaptedViterbi

variable {N K : ℕ}

/-- Posterior state decoding step $s_{k-1} = \mathrm{arg\,max}_s \alpha_{k-1}(s)\beta_{k-1}(s)$
from the forward and backward variables, breaking ties canonically by least state index. -/
noncomputable def viterbiPosteriorState [NeZero N] (α β : Fin N → ℝ) : Fin N :=
  finArgmax fun s ↦ α s * β s

/-- Characterization of `SemiContinuousHMM.viterbiPosteriorState` as a global maximizer of
$\alpha(s)\beta(s)$. -/
lemma viterbiPosteriorState_def [NeZero N] (α β : Fin N → ℝ) :
    ∃ s₀ : Fin N, viterbiPosteriorState α β = s₀ ∧
      ∀ s : Fin N, α s * β s ≤ α s₀ * β s₀ := by
  refine ⟨viterbiPosteriorState α β, rfl, fun s ↦ ?_⟩
  rw [viterbiPosteriorState]
  exact le_finArgmax (fun s' ↦ α s' * β s') s

/-- `SemiContinuousHMM.viterbiPosteriorState` maximizes the forward-backward product
$\alpha(s)\beta(s)$ over all hidden states $s \in \mathrm{Fin}\,N$. -/
theorem forall_le_viterbiPosteriorState [NeZero N] (α β : Fin N → ℝ) (s : Fin N) :
    α s * β s ≤ α (viterbiPosteriorState α β) * β (viterbiPosteriorState α β) := by
  rw [viterbiPosteriorState]
  exact le_finArgmax (fun s' ↦ α s' * β s') s

/-- One-step hidden-state prediction $s_k = \mathrm{arg\,max}_j a_{s_{k-1}, j}^\lambda$ selecting
the most likely successor hidden state from `sPrev`. -/
noncomputable def predictNextHiddenState [NeZero N] (M : SemiContinuousHMM N K)
    (sPrev : Fin N) : Fin N :=
  finArgmax fun j ↦ M.transMatrix sPrev j

/-- Characterization of `SemiContinuousHMM.predictNextHiddenState` as a row-transition maximizer. -/
lemma predictNextHiddenState_def [NeZero N] (M : SemiContinuousHMM N K) (sPrev : Fin N) :
    ∃ sNext : Fin N, M.predictNextHiddenState sPrev = sNext ∧
      ∀ j : Fin N, M.transMatrix sPrev j ≤ M.transMatrix sPrev sNext := by
  refine ⟨M.predictNextHiddenState sPrev, rfl, fun j ↦ ?_⟩
  rw [predictNextHiddenState]
  exact le_finArgmax (fun j' ↦ M.transMatrix sPrev j') j

/-- `SemiContinuousHMM.predictNextHiddenState` maximizes the transition probability
$a_{s_{\mathrm{prev}}, j}^\lambda$ across all target states $j \in \mathrm{Fin}\,N$. -/
theorem forall_le_predictNextHiddenState [NeZero N] (M : SemiContinuousHMM N K)
    (sPrev j : Fin N) :
    M.transMatrix sPrev j ≤ M.transMatrix sPrev (M.predictNextHiddenState sPrev) := by
  rw [predictNextHiddenState]
  exact le_finArgmax (fun j' ↦ M.transMatrix sPrev j') j

/-- Every univariate Gaussian density $\mathcal{N}(\tau; \mu, v)$ attains its global maximum at its
mean $\tau = \mu$. -/
theorem gaussianPDFReal_le_self_mean (μ : ℝ) (v : ℝ≥0) (τ : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ v τ ≤ ProbabilityTheory.gaussianPDFReal μ v μ := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hnum : -((τ - μ) ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  have hden : (0 : ℝ) ≤ 2 * (v : ℝ) := by positivity
  simpa using div_nonpos_of_nonpos_of_nonneg hnum hden

/-- For strictly positive variance $v > 0$, the Gaussian density $\mathcal{N}(\tau; \mu, v)$ is
strictly maximized at its unique mode $\tau = \mu$. -/
theorem gaussianPDFReal_lt_self_mean_of_ne {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) {τ : ℝ}
    (hτ : τ ≠ μ) :
    ProbabilityTheory.gaussianPDFReal μ v τ < ProbabilityTheory.gaussianPDFReal μ v μ := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  have hvReal : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hScale : 0 < (√(2 * π * (v : ℝ)))⁻¹ := by positivity
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hScale
  have hsq : 0 < (τ - μ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hτ)
  have hneg : -((τ - μ) ^ 2) / (2 * (v : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hsq) (by positivity)
  simpa using hneg

/-- Finite tuple of the $K + 1$ component modes $(\mu_0, \dots, \mu_{K - 1}, \Gamma)$ formed by the
$K$ Gaussian delay means and the Dirac dropout mask $\Gamma$. -/
def candidateDelayModes (M : SemiContinuousHMM N K) : Fin (K + 1) → ℝ :=
  Fin.snoc M.gaussianMean M.dropoutMask

/-- Unfolding formula for `SemiContinuousHMM.candidateDelayModes`. -/
lemma candidateDelayModes_def (M : SemiContinuousHMM N K) :
    M.candidateDelayModes = Fin.snoc M.gaussianMean M.dropoutMask := by
  rfl

@[simp, grind =]
lemma candidateDelayModes_castSucc (M : SemiContinuousHMM N K) (g : Fin K) :
    M.candidateDelayModes (Fin.castSucc g) = M.gaussianMean g := by
  simp [candidateDelayModes]

@[simp, grind =]
lemma candidateDelayModes_last (M : SemiContinuousHMM N K) :
    M.candidateDelayModes (Fin.last K) = M.dropoutMask := by
  simp [candidateDelayModes]

/-- Next-step delay prediction $\tau_{\mathrm{next}}$ in predicted hidden state `sNext`, selecting
the component mode from `SemiContinuousHMM.candidateDelayModes` that maximizes the hybrid emission
likelihood $b_{s_{\mathrm{next}}}^\lambda$. -/
noncomputable def predictNextDelay (M : SemiContinuousHMM N K) (sNext : Fin N) : ℝ :=
  M.candidateDelayModes
    (finArgmax fun d : Fin (K + 1) ↦ M.emissionLikelihood sNext (M.candidateDelayModes d))

/-- Characterization of `SemiContinuousHMM.predictNextDelay` as a mode-set maximizer of
`SemiContinuousHMM.emissionLikelihood`. -/
lemma predictNextDelay_def (M : SemiContinuousHMM N K) (sNext : Fin N) :
    ∃ d₀ : Fin (K + 1), M.predictNextDelay sNext = M.candidateDelayModes d₀ ∧
      ∀ d : Fin (K + 1),
        M.emissionLikelihood sNext (M.candidateDelayModes d) ≤
          M.emissionLikelihood sNext (M.candidateDelayModes d₀) :=
  ⟨finArgmax fun d : Fin (K + 1) ↦ M.emissionLikelihood sNext (M.candidateDelayModes d), rfl,
    fun d ↦ le_finArgmax
      (fun d' : Fin (K + 1) ↦ M.emissionLikelihood sNext (M.candidateDelayModes d')) d⟩

/-- `SemiContinuousHMM.predictNextDelay` maximizes the hybrid emission likelihood across all
$K + 1$ candidate component modes $(\mu_0, \dots, \mu_{K - 1}, \Gamma)$. -/
theorem forall_candidateDelayModes_le_predictNextDelay (M : SemiContinuousHMM N K)
    (sNext : Fin N) (d : Fin (K + 1)) :
    M.emissionLikelihood sNext (M.candidateDelayModes d) ≤
      M.emissionLikelihood sNext (M.predictNextDelay sNext) := by
  rw [predictNextDelay]
  exact le_finArgmax
    (fun d' : Fin (K + 1) ↦ M.emissionLikelihood sNext (M.candidateDelayModes d')) d

/-- Global mode optimality over $\mathbb{R}$: when hidden state `sNext` concentrates its Gaussian
delay weights on a single component $g_0$ with positive weight and variance, $\mu_{g_0} \ne \Gamma$,
and the dropout mass does not exceed the Gaussian peak at $\mu_{g_0}$, the mean $\mu_{g_0}$ is a
global maximizer of $b_{s_{\mathrm{next}}}^\lambda(\tau)$ across every $\tau \in \mathbb{R}$. -/
theorem emissionLikelihood_le_at_gaussianMean_of_single_gaussian
    (M : SemiContinuousHMM N K) {sNext : Fin N} {g₀ : Fin K}
    (hZero : ∀ g : Fin K, g ≠ g₀ → M.emissionWeights sNext (Fin.castSucc g) = 0)
    (hw₀ : 0 < M.emissionWeights sNext (Fin.castSucc g₀))
    (hVar : 0 < M.gaussianVar g₀)
    (hMask : M.gaussianMean g₀ ≠ M.dropoutMask)
    (hDrop : M.emissionWeights sNext (Fin.last K) ≤
      M.emissionLikelihood sNext (M.gaussianMean g₀))
    (τ : ℝ) :
    M.emissionLikelihood sNext τ ≤ M.emissionLikelihood sNext (M.gaussianMean g₀) := by
  by_cases hτMask : τ = M.dropoutMask
  · rw [hτMask, emissionLikelihood_dropoutMask]
    exact hDrop
  · by_cases hτMean : τ = M.gaussianMean g₀
    · rw [hτMean]
    · rw [M.emissionLikelihood_of_ne_dropoutMask sNext hτMask,
        M.emissionLikelihood_of_ne_dropoutMask sNext hMask,
        Finset.sum_eq_single g₀
          (fun g _ hg ↦ by rw [hZero g hg, zero_mul])
          (fun hg₀ ↦ absurd (Finset.mem_univ g₀) hg₀),
        Finset.sum_eq_single g₀
          (fun g _ hg ↦ by rw [hZero g hg, zero_mul])
          (fun hg₀ ↦ absurd (Finset.mem_univ g₀) hg₀)]
      exact (mul_lt_mul_of_pos_left
        (gaussianPDFReal_lt_self_mean_of_ne (Real.toNNReal_pos.mpr hVar) hτMean) hw₀).le

/-- When hidden state `sNext` concentrates its Gaussian delay weights on a single component $g_0$
with positive weight and variance, $\mu_{g_0} \ne \Gamma$, and the dropout weight is strictly below
the Gaussian peak at $\mu_{g_0}$, `SemiContinuousHMM.predictNextDelay` uniquely selects the
Gaussian mode $\mu_{g_0}$. -/
theorem predictNextDelay_eq_gaussianMean_of_single_gaussian
    (M : SemiContinuousHMM N K) {sNext : Fin N} {g₀ : Fin K}
    (hZero : ∀ g : Fin K, g ≠ g₀ → M.emissionWeights sNext (Fin.castSucc g) = 0)
    (hw₀ : 0 < M.emissionWeights sNext (Fin.castSucc g₀))
    (hVar : 0 < M.gaussianVar g₀)
    (hMask : M.gaussianMean g₀ ≠ M.dropoutMask)
    (hDrop : M.emissionWeights sNext (Fin.last K) <
      M.emissionLikelihood sNext (M.gaussianMean g₀)) :
    M.predictNextDelay sNext = M.gaussianMean g₀ := by
  by_contra hNe
  have hGe : M.emissionLikelihood sNext (M.gaussianMean g₀) ≤
      M.emissionLikelihood sNext (M.predictNextDelay sNext) := by
    simpa [candidateDelayModes_castSucc] using
      M.forall_candidateDelayModes_le_predictNextDelay sNext (Fin.castSucc g₀)
  by_cases hPredMask : M.predictNextDelay sNext = M.dropoutMask
  · rw [hPredMask, emissionLikelihood_dropoutMask] at hGe
    exact not_lt_of_ge hGe hDrop
  · have hLt : M.emissionLikelihood sNext (M.predictNextDelay sNext) <
        M.emissionLikelihood sNext (M.gaussianMean g₀) := by
      rw [M.emissionLikelihood_of_ne_dropoutMask sNext hPredMask,
        M.emissionLikelihood_of_ne_dropoutMask sNext hMask,
        Finset.sum_eq_single g₀
          (fun g _ hg ↦ by rw [hZero g hg, zero_mul])
          (fun hg₀ ↦ absurd (Finset.mem_univ g₀) hg₀),
        Finset.sum_eq_single g₀
          (fun g _ hg ↦ by rw [hZero g hg, zero_mul])
          (fun hg₀ ↦ absurd (Finset.mem_univ g₀) hg₀)]
      exact mul_lt_mul_of_pos_left
        (gaussianPDFReal_lt_self_mean_of_ne (Real.toNNReal_pos.mpr hVar) hNe) hw₀
    exact not_lt_of_ge hGe hLt

/-- Full online adapted Viterbi prediction pipeline (`\label{alg2}` Steps 1–3): decode the
posterior hidden state `s_{k-1}` from `(α, β)`, transition to the most likely successor state
`s_k`, and output the maximum-likelihood mode delay `τ_next` from `candidateDelayModes`. -/
noncomputable def adaptedViterbiPredictDelay [NeZero N] (M : SemiContinuousHMM N K)
    (α β : Fin N → ℝ) : ℝ :=
  M.predictNextDelay (M.predictNextHiddenState (viterbiPosteriorState α β))

/-- Unfolding formula for `SemiContinuousHMM.adaptedViterbiPredictDelay`. -/
lemma adaptedViterbiPredictDelay_def [NeZero N] (M : SemiContinuousHMM N K) (α β : Fin N → ℝ) :
    M.adaptedViterbiPredictDelay α β =
      M.predictNextDelay (M.predictNextHiddenState (viterbiPosteriorState α β)) := by
  rfl

/-- `SemiContinuousHMM.adaptedViterbiPredictDelay` maximizes the hybrid emission likelihood at the
predicted next hidden state over all $K + 1$ candidate component modes. -/
theorem forall_candidateDelayModes_le_adaptedViterbiPredictDelay [NeZero N]
    (M : SemiContinuousHMM N K) (α β : Fin N → ℝ) (d : Fin (K + 1)) :
    M.emissionLikelihood (M.predictNextHiddenState (viterbiPosteriorState α β))
        (M.candidateDelayModes d) ≤
      M.emissionLikelihood (M.predictNextHiddenState (viterbiPosteriorState α β))
        (M.adaptedViterbiPredictDelay α β) :=
  M.forall_candidateDelayModes_le_predictNextDelay _ d

/-- When the predicted next hidden state `M.predictNextHiddenState (viterbiPosteriorState α β)`
concentrates its Gaussian mass on component `g₀` with positive weight and variance, `μ_{g₀} ≠ Γ`,
and dropout weight strictly below the Gaussian peak, `adaptedViterbiPredictDelay` uniquely returns
the Gaussian mode `μ_{g₀}`. -/
theorem adaptedViterbiPredictDelay_eq_gaussianMean_of_single_gaussian [NeZero N]
    (M : SemiContinuousHMM N K) (α β : Fin N → ℝ) {g₀ : Fin K}
    (hZero : ∀ g : Fin K, g ≠ g₀ →
      M.emissionWeights (M.predictNextHiddenState (viterbiPosteriorState α β))
        (Fin.castSucc g) = 0)
    (hw₀ : 0 < M.emissionWeights (M.predictNextHiddenState (viterbiPosteriorState α β))
      (Fin.castSucc g₀))
    (hVar : 0 < M.gaussianVar g₀)
    (hMask : M.gaussianMean g₀ ≠ M.dropoutMask)
    (hDrop : M.emissionWeights (M.predictNextHiddenState (viterbiPosteriorState α β)) (Fin.last K) <
      M.emissionLikelihood (M.predictNextHiddenState (viterbiPosteriorState α β))
        (M.gaussianMean g₀)) :
    M.adaptedViterbiPredictDelay α β = M.gaussianMean g₀ :=
  M.predictNextDelay_eq_gaussianMean_of_single_gaussian hZero hw₀ hVar hMask hDrop

end AdaptedViterbi

end SemiContinuousHMM

end

end Papers.arxiv_2512_03708
