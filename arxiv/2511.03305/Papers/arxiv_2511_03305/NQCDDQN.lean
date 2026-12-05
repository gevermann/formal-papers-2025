module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoqin Zhao, Zan Li, Jiangbo Si, Rui Huang,
   Hang Hu, Tony Q. S. Quek, Naofal Al-Dhahir, "DRL-Based Robust Multi-Timescale Anti-Jamming
   Approaches under State Uncertainty", arXiv:2511.03305 (v1), https://arxiv.org/abs/2511.03305.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.IntervalBoundPropagation
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Q-Compression DDQN (NQC-DDQN), Interval Bound Propagation, and Decision Invariance

Formalizes Section IV (Interval Bound Propagation, Nonlinear Q-Compression, Misleading Action Set,
Q-Separation Regularization, and Decision Invariance), Appendix C (Output Boundedness), and
Section V-C Eq. (31) (Decision Accuracy) of Haoqin Zhao, Zan Li, Jiangbo Si, Rui Huang, Hang Hu,
Tony Q. S. Quek, and Naofal Al-Dhahir,
"DRL-Based Robust Multi-Timescale Anti-Jamming Approaches under State Uncertainty"
(`arXiv:2511.03305v1`).

## Main declarations

- `Papers.arxiv_2511_03305.stateBoxLower`, `Papers.arxiv_2511_03305.stateBoxUpper`,
  `Papers.arxiv_2511_03305.qLowerBound`, `Papers.arxiv_2511_03305.qUpperBound`:
  input perturbation interval box $[s_i - \varepsilon', s_i + \varepsilon']$ and propagated Q-value
  output bounds $[\underline{Q}_y, \bar{Q}_y]$ via `NeuralNetwork.ibpANNLower` and
  `NeuralNetwork.ibpANNUpper` (Section IV-A, Appendix C).
- `Papers.arxiv_2511_03305.appendixC_output_boundedness`,
  `Papers.arxiv_2511_03305.appendixC_output_containment`,
  `Papers.arxiv_2511_03305.appendixC_nonneg_weights_formula`,
  `Papers.arxiv_2511_03305.appendixC_negative_weight_counterexample`:
  output boundedness $\underline{Q}_y \le \bar{Q}_y$, containment of perturbed Q-values,
  non-negative weight specialization to Eq. (C.1)–(C.2), and counterexample for signed weights
  (see `README.md#formalization-notes`).
- `Papers.arxiv_2511_03305.qIntervalCenter`, `Papers.arxiv_2511_03305.nonlinearQCompress`,
  `Papers.arxiv_2511_03305.compressedQLower`, `Papers.arxiv_2511_03305.compressedQUpper`:
  nonlinear Q-compression function $g(Q; c, \psi) = c + (Q - c) e^{-\psi |Q - c|}$ around the
  midpoint $c = (\underline{Q} + \bar{Q})/2$ (Eq. (25), Fig. 6), with contraction and interval
  width shrinking proofs.
- `Papers.arxiv_2511_03305.misleadingActions`, `Papers.arxiv_2511_03305.qsrLoss`,
  `Papers.arxiv_2511_03305.nqcTotalLoss`: misleading action set $\mathcal{A}_{\mathrm{mislead}}$,
  Q-Separation Regularization (QSR) loss $(L^f)'$, and NQC-DDQN objective $\mathcal{L}_2^f$
  (Eq. (26)–(30)).
- `Papers.arxiv_2511_03305.nqc_action_optimality_of_qsr_zero`,
  `Papers.arxiv_2511_03305.nqc_strict_decision_invariance`: decision invariance under bounded
  state uncertainty (Section IV-B, Fig. 5(c)).
- `Papers.arxiv_2511_03305.decisionAccuracy`: quantitative decision accuracy metric (Eq. (31)).

## Source correspondence

- `arXiv:2511.03305`:
  `DRL-Based_Robust_Multi-Timescale_Anti-Jamming_Approaches_under_State_Uncertainty.tex`:
  - Section IV-A & Appendix C (Eq. (C.1)–(C.4)): `stateBoxLower`, `stateBoxUpper`, `qLowerBound`,
    `qUpperBound`, `appendixC_output_boundedness`, `appendixC_output_containment`,
    `appendixC_nonneg_weights_formula`, `appendixC_negative_weight_counterexample`.
  - Section IV-B (Eq. (25)–(30), Fig. 5, Fig. 6): `qIntervalCenter`, `nonlinearQCompress`,
    `compressedQLower`, `compressedQUpper`, `misleadingActions`, `qsrLoss`, `nqcTotalLoss`,
    `nqc_action_optimality_of_qsr_zero`, `nqc_strict_decision_invariance`.
  - Section V-C (Eq. (31)): `decisionAccuracy`.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_03305

/-! ### Section IV-A & Appendix C: Interval Bound Propagation and Output Boundedness -/

section OutputBoundedness

/-- Lower endpoint vector $\underline{s}_i = s_i - \varepsilon'$ of the input perturbation box
$\mathbf{S}_{\varepsilon'}$ (Section IV-A). -/
def stateBoxLower {n : ℕ} (s : Fin n → ℝ) (ε' : ℝ) : Fin n → ℝ :=
  fun i ↦ s i - ε'

/-- Upper endpoint vector $\bar{s}_i = s_i + \varepsilon'$ of the input perturbation box
$\mathbf{S}_{\varepsilon'}$ (Section IV-A). -/
def stateBoxUpper {n : ℕ} (s : Fin n → ℝ) (ε' : ℝ) : Fin n → ℝ :=
  fun i ↦ s i + ε'

lemma stateBoxLower_apply {n : ℕ} (s : Fin n → ℝ) (ε' : ℝ) (i : Fin n) :
    stateBoxLower s ε' i = s i - ε' := by
  unfold stateBoxLower; rfl

lemma stateBoxUpper_apply {n : ℕ} (s : Fin n → ℝ) (ε' : ℝ) (i : Fin n) :
    stateBoxUpper s ε' i = s i + ε' := by
  unfold stateBoxUpper; rfl

/-- When $0 \le \varepsilon'$, the input box satisfies $\underline{s} \le \bar{s}$
(Appendix C input hypothesis). -/
theorem stateBoxLower_le_stateBoxUpper {n : ℕ} (s : Fin n → ℝ) {ε' : ℝ} (hε : 0 ≤ ε') :
    stateBoxLower s ε' ≤ stateBoxUpper s ε' := by
  intro i
  rw [stateBoxLower_apply, stateBoxUpper_apply]
  linarith

/-- Every state perturbation $\tilde{s}$ with supremum distance
$\|\tilde{s} - s\|_\infty \le \varepsilon'$ lies coordinatewise inside
$[s - \varepsilon', s + \varepsilon']$. -/
theorem mem_stateBox_of_pi_norm_le {n : ℕ} {s sTilde : Fin n → ℝ} {ε' : ℝ}
    (hdist : ‖sTilde - s‖ ≤ ε') :
    stateBoxLower s ε' ≤ sTilde ∧ sTilde ≤ stateBoxUpper s ε' := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi : |sTilde i - s i| ≤ ε' := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (sTilde - s) i).trans hdist
    rw [stateBoxLower_apply]
    linarith [(abs_le.mp hi).1]
  · have hi : |sTilde i - s i| ≤ ε' := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (sTilde - s) i).trans hdist
    rw [stateBoxUpper_apply]
    linarith [(abs_le.mp hi).2]

/-- Lower Q-value output bound vector $\underline{Q}$ propagated across a feedforward ReLU
network `Φ : NeuralNetwork.ANN` over input perturbation radius $\varepsilon'$ (Section IV-A,
Appendix C). -/
def qLowerBound (Φ : NeuralNetwork.ANN) (s : Fin Φ.inDim → ℝ) (ε' : ℝ) : Fin Φ.outDim → ℝ :=
  NeuralNetwork.ibpANNLower Φ NeuralNetwork.relu (stateBoxLower s ε') (stateBoxUpper s ε')

/-- Upper Q-value output bound vector $\bar{Q}$ propagated across a feedforward ReLU
network `Φ : NeuralNetwork.ANN` over input perturbation radius $\varepsilon'$ (Section IV-A,
Appendix C). -/
def qUpperBound (Φ : NeuralNetwork.ANN) (s : Fin Φ.inDim → ℝ) (ε' : ℝ) : Fin Φ.outDim → ℝ :=
  NeuralNetwork.ibpANNUpper Φ NeuralNetwork.relu (stateBoxLower s ε') (stateBoxUpper s ε')

/-- **Appendix C Output Boundedness Theorem**: for any feedforward ReLU neural network `Φ`
(including the 3-hidden-layer 32-neuron ReLU networks of Section V) and perturbation radius
$\varepsilon' \ge 0$, every action dimension $y$ satisfies $\underline{Q}_y \le \bar{Q}_y$. -/
theorem appendixC_output_boundedness (Φ : NeuralNetwork.ANN) (s : Fin Φ.inDim → ℝ)
    {ε' : ℝ} (hε : 0 ≤ ε') :
    qLowerBound Φ s ε' ≤ qUpperBound Φ s ε' := by
  unfold qLowerBound qUpperBound
  exact NeuralNetwork.ibpANNLower_relu_le_ibpANNUpper Φ (stateBoxLower_le_stateBoxUpper s hε)

/-- **Interval Soundness for Perturbed Q-Values**: for every perturbed state $\tilde{s}$ within
supremum radius $\varepsilon'$ of $s$, the network output $Q(\tilde{s}, a)$ lies inside
$[\underline{Q}(s, a), \bar{Q}(s, a)]$ for all actions $a$. -/
theorem appendixC_output_containment (Φ : NeuralNetwork.ANN)
    {s sTilde : Fin Φ.inDim → ℝ} {ε' : ℝ} (hdist : ‖sTilde - s‖ ≤ ε') :
    qLowerBound Φ s ε' ≤ Φ.realize NeuralNetwork.relu sTilde ∧
      Φ.realize NeuralNetwork.relu sTilde ≤ qUpperBound Φ s ε' := by
  obtain ⟨hlo, hhi⟩ := mem_stateBox_of_pi_norm_le hdist
  unfold qLowerBound qUpperBound
  exact ⟨NeuralNetwork.ibpANNLower_relu_le_realize Φ hlo hhi,
    NeuralNetwork.realize_le_ibpANNUpper_relu Φ hlo hhi⟩

/-- **Appendix C Non-Negative Weight Specialization**: when all layer weights $W_{ji}^{(\chi)}$
of `Φ` are non-negative, `qLowerBound` and `qUpperBound` reduce literally to the endpoint
propagation formulas (C.1)–(C.2) of Appendix C (`naiveANNLower` and `naiveANNUpper`). -/
theorem appendixC_nonneg_weights_formula (Φ : NeuralNetwork.ANN) (hw : Φ.HasNonnegWeights)
    (s : Fin Φ.inDim → ℝ) (ε' : ℝ) :
    qLowerBound Φ s ε' =
        NeuralNetwork.naiveANNLower Φ NeuralNetwork.relu (stateBoxLower s ε') ∧
      qUpperBound Φ s ε' =
        NeuralNetwork.naiveANNUpper Φ NeuralNetwork.relu (stateBoxUpper s ε') := by
  unfold qLowerBound qUpperBound
  exact ⟨NeuralNetwork.ibpANNLower_eq_naiveANNLower_of_nonneg Φ hw _ _ _,
    NeuralNetwork.ibpANNUpper_eq_naiveANNUpper_of_nonneg Φ hw _ _ _⟩

private def negWeightLayer : NeuralNetwork.AffineLayer 1 1 where
  weight := Matrix.of fun _ _ ↦ (-1 : ℝ)
  bias := 0

private def negWeightANN : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 1 1 (NeuralNetwork.ANNChain.single negWeightLayer)

private def negWeightNominalState : Fin 1 → ℝ := fun _ ↦ 0

private def negWeightPerturbedState : Fin 1 → ℝ := fun _ ↦ 1

/-- **Appendix C Signed-Weight Counterexample**: there exists a ReLU neural network `Φ` with
negative weights, a state $s$, and perturbation radius $\varepsilon' > 0$ such that the naive
endpoint formula (C.1)–(C.2) fails to bound the true perturbed output from below, whereas
signed-weight IBP (`qLowerBound`, `qUpperBound`) validly encloses it. -/
theorem appendixC_negative_weight_counterexample :
    ∃ (Φ : NeuralNetwork.ANN) (s sTilde : Fin Φ.inDim → ℝ) (ε' : ℝ),
      0 < ε' ∧ ‖sTilde - s‖ ≤ ε' ∧
      qLowerBound Φ s ε' ≤ Φ.realize NeuralNetwork.relu sTilde ∧
      Φ.realize NeuralNetwork.relu sTilde ≤ qUpperBound Φ s ε' ∧
      ∃ y : Fin Φ.outDim,
        Φ.realize NeuralNetwork.relu sTilde y <
          NeuralNetwork.naiveANNLower Φ NeuralNetwork.relu (stateBoxLower s ε') y := by
  have hdist : ‖negWeightPerturbedState - negWeightNominalState‖ ≤ (1 : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i
    simp [negWeightNominalState, negWeightPerturbedState]
  refine ⟨negWeightANN, negWeightNominalState, negWeightPerturbedState, 1,
    zero_lt_one, hdist, (appendixC_output_containment negWeightANN hdist).1,
    (appendixC_output_containment negWeightANN hdist).2, (0 : Fin 1), ?_⟩
  rw [NeuralNetwork.naiveANNLower_eq_realize]
  unfold negWeightANN negWeightLayer negWeightNominalState negWeightPerturbedState stateBoxLower
  simp only [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, Pi.zero_apply]
  norm_num

end OutputBoundedness

/-! ### Section IV-B & Fig. 6: Nonlinear Q-Compression Operator -/

section NonlinearCompression

/-- Interval midpoint $c = (\underline{Q}(f_n) + \bar{Q}(f_n)) / 2$ used as compression center
in Fig. 6. -/
def qIntervalCenter (qLo qHi : ℝ) : ℝ := (qLo + qHi) / 2

lemma qIntervalCenter_def (qLo qHi : ℝ) :
    qIntervalCenter qLo qHi = (qLo + qHi) / 2 := by
  unfold qIntervalCenter; rfl

/-- Nonlinear Q-compression mapping $g(Q; c, \psi) = c + (Q - c) e^{-\psi |Q - c|}$ (Eq. (25)),
contracting Q-values exponentially toward the interval center $c$ with compression coefficient
$\psi \ge 0$. -/
def nonlinearQCompress (q c ψ : ℝ) : ℝ :=
  c + (q - c) * Real.exp (-ψ * |q - c|)

lemma nonlinearQCompress_def (q c ψ : ℝ) :
    nonlinearQCompress q c ψ = c + (q - c) * Real.exp (-ψ * |q - c|) := by
  unfold nonlinearQCompress; rfl

/-- Evaluating $g$ at the center $c$ fixes $c$. -/
@[simp]
theorem nonlinearQCompress_center (c ψ : ℝ) : nonlinearQCompress c c ψ = c := by
  rw [nonlinearQCompress_def]; ring

/-- At compression coefficient $\psi = 0$, $g(Q; c, 0) = Q$ reduces to the identity map. -/
@[simp]
theorem nonlinearQCompress_zero_coeff (q c : ℝ) : nonlinearQCompress q c 0 = q := by
  rw [nonlinearQCompress_def]; simp

/-- Deviation from center transforms as $g(q; c, \psi) - c = (q - c) e^{-\psi |q - c|}$. -/
theorem nonlinearQCompress_sub_center (q c ψ : ℝ) :
    nonlinearQCompress q c ψ - c = (q - c) * Real.exp (-ψ * |q - c|) := by
  rw [nonlinearQCompress_def]; ring

/-- For $\psi \ge 0$, nonlinear compression never increases distance from the center $c$:
$|g(q; c, \psi) - c| \le |q - c|$. -/
theorem abs_nonlinearQCompress_sub_center_le (q c : ℝ) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    |nonlinearQCompress q c ψ - c| ≤ |q - c| := by
  rw [nonlinearQCompress_sub_center, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-ψ * |q - c|) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [abs_nonneg (q - c)]
  nlinarith [abs_nonneg (q - c)]

/-- For strictly positive compression coefficient $\psi > 0$ and any off-center value $q \ne c$,
nonlinear compression strictly contracts distance to the center:
$|g(q; c, \psi) - c| < |q - c|$. -/
theorem abs_nonlinearQCompress_sub_center_lt {q c ψ : ℝ} (hqc : q ≠ c) (hψ : 0 < ψ) :
    |nonlinearQCompress q c ψ - c| < |q - c| := by
  rw [nonlinearQCompress_sub_center, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs : 0 < |q - c| := abs_pos.mpr (sub_ne_zero.mpr hqc)
  have hexp : Real.exp (-ψ * |q - c|) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  nlinarith

/-- Nonlinear compression with $\psi \ge 0$ maps every $q \in [\underline{Q}, \bar{Q}]$ back
into $[\underline{Q}, \bar{Q}]$ when centered at the midpoint
$c = (\underline{Q} + \bar{Q}) / 2$. -/
theorem nonlinearQCompress_mem_Icc {qLo q qHi ψ : ℝ}
    (hlo : qLo ≤ q) (hhi : q ≤ qHi) (hψ : 0 ≤ ψ) :
    qLo ≤ nonlinearQCompress q (qIntervalCenter qLo qHi) ψ ∧
      nonlinearQCompress q (qIntervalCenter qLo qHi) ψ ≤ qHi := by
  have hc : qIntervalCenter qLo qHi = (qLo + qHi) / 2 := qIntervalCenter_def qLo qHi
  have hrad : |q - qIntervalCenter qLo qHi| ≤ (qHi - qLo) / 2 := by
    rw [hc, abs_le]
    constructor <;> linarith
  have hcomp := (abs_nonlinearQCompress_sub_center_le q (qIntervalCenter qLo qHi) hψ).trans hrad
  rw [hc, abs_le] at hcomp
  rw [hc]
  constructor <;> linarith

/-- Compressed lower interval endpoint $g(\underline{Q}; c, \psi)$ with
$c = (\underline{Q} + \bar{Q})/2$ (Fig. 6). -/
def compressedQLower (qLo qHi ψ : ℝ) : ℝ :=
  nonlinearQCompress qLo (qIntervalCenter qLo qHi) ψ

/-- Compressed upper interval endpoint $g(\bar{Q}; c, \psi)$ with
$c = (\underline{Q} + \bar{Q})/2$ (Fig. 6). -/
def compressedQUpper (qLo qHi ψ : ℝ) : ℝ :=
  nonlinearQCompress qHi (qIntervalCenter qLo qHi) ψ

/-- Exact compressed interval width identity: for $\underline{Q} \le \bar{Q}$,
$$g(\bar{Q}; c, \psi) - g(\underline{Q}; c, \psi)
  = (\bar{Q} - \underline{Q}) e^{-\psi (\bar{Q} - \underline{Q}) / 2}.$$ -/
theorem compressedQ_width_eq {qLo qHi : ℝ} (hlu : qLo ≤ qHi) (ψ : ℝ) :
    compressedQUpper qLo qHi ψ - compressedQLower qLo qHi ψ =
      (qHi - qLo) * Real.exp (-ψ * ((qHi - qLo) / 2)) := by
  unfold compressedQUpper compressedQLower
  rw [nonlinearQCompress_def, nonlinearQCompress_def, qIntervalCenter_def]
  have hhi_sub : qHi - (qLo + qHi) / 2 = (qHi - qLo) / 2 := by ring
  have hlo_sub : qLo - (qLo + qHi) / 2 = -((qHi - qLo) / 2) := by ring
  have hnonneg : 0 ≤ (qHi - qLo) / 2 := by linarith
  rw [hhi_sub, hlo_sub, abs_neg, abs_of_nonneg hnonneg]
  ring

/-- For $\psi > 0$ and any non-degenerate Q-value interval $\underline{Q} < \bar{Q}$,
nonlinear compression strictly shrinks the interval width:
$0 < g(\bar{Q}; c, \psi) - g(\underline{Q}; c, \psi) < \bar{Q} - \underline{Q}$. -/
theorem compressedQ_width_lt {qLo qHi ψ : ℝ} (hlu : qLo < qHi) (hψ : 0 < ψ) :
    0 < compressedQUpper qLo qHi ψ - compressedQLower qLo qHi ψ ∧
      compressedQUpper qLo qHi ψ - compressedQLower qLo qHi ψ < qHi - qLo := by
  rw [compressedQ_width_eq (le_of_lt hlu) ψ]
  have hdiff : 0 < qHi - qLo := sub_pos.mpr hlu
  have hexp_pos : 0 < Real.exp (-ψ * ((qHi - qLo) / 2)) := Real.exp_pos _
  have hexp_lt : Real.exp (-ψ * ((qHi - qLo) / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  exact ⟨mul_pos hdiff hexp_pos, by nlinarith⟩

end NonlinearCompression

/-! ### Section IV-B & Fig. 5: Misleading Action Set, QSR Loss, and Decision Invariance -/

section DecisionInvariance

/-- Misleading action set $\mathcal{A}_{\mathrm{mislead}} := \{ a' \in \mathcal{A} \mid
\bar{Q}(s, a') > \underline{Q}(s, a^*) \text{ and } a' \ne a^* \}$ (Eq. (26)). -/
def misleadingActions {n : ℕ} (qLo qHi : Fin n → ℝ) (aStar : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun a' ↦ a' ≠ aStar ∧ qLo aStar < qHi a'

lemma mem_misleadingActions_iff {n : ℕ} (qLo qHi : Fin n → ℝ) (aStar a' : Fin n) :
    a' ∈ misleadingActions qLo qHi aStar ↔ a' ≠ aStar ∧ qLo aStar < qHi a' := by
  unfold misleadingActions
  simp

/-- Q-Separation Regularization (QSR) loss
$(L)' = \sum_{a' \in \mathcal{A}_{\mathrm{mislead}}} (\bar{Q}(s, a') - \underline{Q}(s, a^*))$
(Eq. (27)). -/
def qsrLoss {n : ℕ} (qLo qHi : Fin n → ℝ) (aStar : Fin n) : ℝ :=
  ∑ a' ∈ misleadingActions qLo qHi aStar, (qHi a' - qLo aStar)

lemma qsrLoss_def {n : ℕ} (qLo qHi : Fin n → ℝ) (aStar : Fin n) :
    qsrLoss qLo qHi aStar =
      ∑ a' ∈ misleadingActions qLo qHi aStar, (qHi a' - qLo aStar) := by
  unfold qsrLoss; rfl

/-- The Q-Separation Regularization loss is always non-negative. -/
theorem qsrLoss_nonneg {n : ℕ} (qLo qHi : Fin n → ℝ) (aStar : Fin n) :
    0 ≤ qsrLoss qLo qHi aStar := by
  rw [qsrLoss_def]
  refine Finset.sum_nonneg fun a' ha' ↦ ?_
  have hlt : qLo aStar < qHi a' := ((mem_misleadingActions_iff qLo qHi aStar a').mp ha').2
  linarith

/-- Vanishing of the QSR loss characterizes emptiness of the misleading action set:
$(L)' = 0 \iff \mathcal{A}_{\mathrm{mislead}} = \emptyset$ (Section IV-B). -/
theorem qsrLoss_eq_zero_iff {n : ℕ} (qLo qHi : Fin n → ℝ) (aStar : Fin n) :
    qsrLoss qLo qHi aStar = 0 ↔ misleadingActions qLo qHi aStar = ∅ := by
  rw [qsrLoss_def]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a' ha' ↦ by
    have hlt : qLo aStar < qHi a' := ((mem_misleadingActions_iff qLo qHi aStar a').mp ha').2
    linarith)]
  constructor
  · intro h
    ext a'
    simp only [Finset.notMem_empty, iff_false]
    intro ha'
    have hlt : qLo aStar < qHi a' := ((mem_misleadingActions_iff qLo qHi aStar a').mp ha').2
    have heq : qHi a' - qLo aStar = 0 := h a' ha'
    linarith
  · intro hemp a' ha'
    rw [hemp] at ha'
    exact absurd ha' (Finset.notMem_empty a')

/-- Composite NQC-DDQN training loss $\mathcal{L}_2 = \omega_2 \mathcal{L}_{\mathrm{true}} +
(1 - \omega_2) (L)'$ for frequency, power, and modulation networks (Eq. (28)–(30)). -/
def nqcTotalLoss (ω₂ lTrue lQSR : ℝ) : ℝ :=
  ω₂ * lTrue + (1 - ω₂) * lQSR

/-- **NQC-DDQN Action Optimality Guarantee**: when the QSR loss vanishes (equivalently
$\mathcal{A}_{\mathrm{mislead}} = \emptyset$), for every perturbed state $\tilde{s}$ within
radius $\varepsilon'$ of $s$, the true-state optimal action $a^*$ achieves a Q-value at least as
large as every alternative action $a'$. -/
theorem nqc_action_optimality_of_qsr_zero (Φ : NeuralNetwork.ANN)
    {s sTilde : Fin Φ.inDim → ℝ} {ε' : ℝ} (hdist : ‖sTilde - s‖ ≤ ε')
    {aStar : Fin Φ.outDim}
    (hqsr : qsrLoss (qLowerBound Φ s ε') (qUpperBound Φ s ε') aStar = 0) :
    ∀ a' : Fin Φ.outDim,
      Φ.realize NeuralNetwork.relu sTilde a' ≤ Φ.realize NeuralNetwork.relu sTilde aStar := by
  intro a'
  by_cases ha' : a' = aStar
  · rw [ha']
  · have hemp : misleadingActions (qLowerBound Φ s ε') (qUpperBound Φ s ε') aStar = ∅ :=
      (qsrLoss_eq_zero_iff _ _ _).mp hqsr
    have hnotmem : a' ∉ misleadingActions (qLowerBound Φ s ε') (qUpperBound Φ s ε') aStar := by
      rw [hemp]; exact Finset.notMem_empty a'
    rw [mem_misleadingActions_iff, not_and_or] at hnotmem
    have hsep : qUpperBound Φ s ε' a' ≤ qLowerBound Φ s ε' aStar := by
      rcases hnotmem with hneq | hle
      · exact absurd ha' hneq
      · exact not_lt.mp hle
    obtain ⟨hlo, hhi⟩ := appendixC_output_containment Φ hdist
    exact (hhi a').trans (hsep.trans (hlo aStar))

/-- **Strict Decision Invariance Theorem (Fig. 5(c))**: when
$\underline{Q}(s, a^*) > \bar{Q}(s, a')$ for all $a' \ne a^*$, $a^*$ is the unique strict argmax
action of the network across the entire perturbation ball
$\|\tilde{s} - s\|_\infty \le \varepsilon'$. -/
theorem nqc_strict_decision_invariance (Φ : NeuralNetwork.ANN)
    {s sTilde : Fin Φ.inDim → ℝ} {ε' : ℝ} (hdist : ‖sTilde - s‖ ≤ ε')
    {aStar : Fin Φ.outDim}
    (hsep : ∀ a', a' ≠ aStar → qUpperBound Φ s ε' a' < qLowerBound Φ s ε' aStar) :
    ∀ a' : Fin Φ.outDim, a' ≠ aStar →
      Φ.realize NeuralNetwork.relu sTilde a' < Φ.realize NeuralNetwork.relu sTilde aStar := by
  obtain ⟨hlo, hhi⟩ := appendixC_output_containment Φ hdist
  exact NeuralNetwork.unique_max_of_interval_separation hlo hhi hsep

end DecisionInvariance

/-! ### Section V-C Eq. (31): Quantitative Decision Accuracy Metric -/

section EvaluationMetric

/-- Decision accuracy percentage across $\kappa$ test episodes of length $L$ against the
perfect-sensing baseline policy actions $a_{MT}^*$ (Eq. (31)). -/
def decisionAccuracy {κ L : ℕ} {α : Type*} [DecidableEq α]
    (aTest aOpt : Fin κ → Fin L → α) : ℝ :=
  (1 / (κ : ℝ)) *
    (∑ i : Fin κ,
      ((Finset.univ.filter fun j : Fin L ↦ aTest i j = aOpt i j).card : ℝ) / (L : ℝ)) * 100

/-- Decision accuracy is non-negative. -/
theorem decisionAccuracy_nonneg {κ L : ℕ} {α : Type*} [DecidableEq α]
    (aTest aOpt : Fin κ → Fin L → α) :
    0 ≤ decisionAccuracy aTest aOpt := by
  unfold decisionAccuracy
  positivity

/-- Decision accuracy never exceeds $100\%$ when $0 < \kappa$ and $0 < L$. -/
theorem decisionAccuracy_le_hundred {κ L : ℕ} {α : Type*} [DecidableEq α]
    (hκ : 0 < κ) (hL : 0 < L) (aTest aOpt : Fin κ → Fin L → α) :
    decisionAccuracy aTest aOpt ≤ 100 := by
  unfold decisionAccuracy
  have hκpos : (0 : ℝ) < κ := Nat.cast_pos.mpr hκ
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsum : (∑ i : Fin κ,
      ((Finset.univ.filter fun j : Fin L ↦ aTest i j = aOpt i j).card : ℝ) / (L : ℝ)) ≤
      (κ : ℝ) := by
    calc
      (∑ i : Fin κ,
          ((Finset.univ.filter fun j : Fin L ↦ aTest i j = aOpt i j).card : ℝ) / (L : ℝ))
        ≤ ∑ _i : Fin κ, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [div_le_one hLpos]
          have hcard : (Finset.univ.filter fun j : Fin L ↦ aTest i j = aOpt i j).card ≤ L := by
            simpa only [Finset.card_univ, Fintype.card_fin] using
              Finset.card_filter_le Finset.univ (fun j : Fin L ↦ aTest i j = aOpt i j)
          exact Nat.cast_le.mpr hcard
      _ = (κ : ℝ) := by simp
  have havg : (1 / (κ : ℝ)) * (∑ i : Fin κ,
      ((Finset.univ.filter fun j : Fin L ↦ aTest i j = aOpt i j).card : ℝ) / (L : ℝ)) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hκpos]
    simpa only [mul_one] using hsum
  linarith

end EvaluationMetric

end Papers.arxiv_2511_03305
