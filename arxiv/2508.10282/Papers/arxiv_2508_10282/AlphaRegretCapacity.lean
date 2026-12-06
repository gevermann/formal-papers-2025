module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Michael Gastpar, "The
   Conditional Regret-Capacity Theorem for Batch Universal Prediction", arXiv:2508.10282 (v1),
   https://arxiv.org/abs/2508.10282. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10282.ConditionalRegretCapacity
public import Papers.arxiv_2508_10282.ConditionalSibson
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section V (Part 2): The Conditional $\alpha$-Regret-Capacity Theorem (Theorem 4)

This module formalizes the second half of Section V (lines 291–354, Eqs. (54)–(68)) of Marco
Bondaschi and Michael Gastpar, *"The Conditional Regret-Capacity Theorem for Batch Universal
Prediction"* (`arXiv:2508.10282v1`):

* Boundedness of batch $\alpha$-moments and batch $\alpha$-regret, and minimax weak duality
  $I_\alpha^w(\theta, Y \mid X^n) \le D_\alpha(Y \Vert \hat{Y} \mid \theta, X^n) \le
  \sup_{\theta \in \Theta} R_\alpha(\hat{p}, \theta)$ (Eqs. (58)–(62)).
* Support dominance of an optimal prior (`priorAlphaJointWeight_pos_of_isMax`), closed-form
  perturbation function $f_\alpha(t)$ (`perturbedCondSibsonClosedForm`, Eqs. (63)–(65)),
  normalization factor $Z_\alpha(t) = (\alpha - 1) \exp((\alpha - 1) f_\alpha(t))$ (Eq. (67)),
  derivative formula for $f'_\alpha(t)$ on $[0, 1]$ (Eq. (66)), and support-general evaluation at
  $t = 0$ with the exact $(\alpha - 1)^{-1}$ prefactor
  (`hasDerivWithinAt_perturbedCondSibsonClosedForm_zero`,
  `hasDerivWithinAt_perturbedCondSibsonMutualInfo_zero`, Eq. (68)).
* **Theorem 4 (`alpha_regret_capacity`)**: when $w^*$ achieves
  $\sup_w I_\alpha^w(\theta, Y \mid X^n)$ and assigns positive marginal probability to observable
  training batches, the canonical `ℝ≥0∞` minimax batch $\alpha$-regret over all conditional
  predictors $\hat{p} : X^n \to \mathrm{PMF}(X)$ equals $I_\alpha^{w^*}(\theta, Y \mid X^n)$
  (Eqs. (54)–(55)) and is achieved by the conditional $\alpha$-NML predictor $\hat{p}_\alpha^*$
  with prior $w^*$ (Eqs. (56)–(57)).
* See `Papers.arxiv_2508_10282.AlphaRegretExamples` for the counterexample to the missing
  $(\alpha - 1)^{-1}$ prefactor in Eq. (68) (`eq68_missing_prefactor_counterexample`) and the
  domain-authentic non-vacuity witnesses for Theorem 4 (`exists_alpha_regret_capacity_witness`,
  `exists_alpha_regret_capacity_boundary_witness`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2508_10282

variable {Θ X : Type*} [MeasurableSpace Θ]

/-! ### Boundedness, weak duality (Eqs. (58)–(62)), perturbation derivative (Eqs. (63)–(68)),
and Theorem 4 -/

section AlphaRegretCapacityTheorem

variable [Fintype X] [Nonempty X]

omit [MeasurableSpace Θ] [Nonempty X] in
/-- Boundedness above of $\theta \mapsto \mathrm{batchAlphaMoment}\ \alpha\ p\ \hat{p}\ \theta$
for $\alpha > 0$ and any positive conditional predictor $\hat{p}$. -/
theorem bddAbove_range_batchAlphaMoment {n : ℕ} {α : ℝ} (hα : 0 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    BddAbove (Set.range fun θ ↦ batchAlphaMoment α p pHat θ) := by
  refine ⟨∑ x : Fin n → X, ∑ y : X, (pHat x y).toReal ^ (1 - α), ?_⟩
  rintro _ ⟨θ, rfl⟩
  dsimp only
  rw [batchAlphaMoment_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [pmfRenyiSum_eq_sum_rpow hα (p θ) (pHat x) (hpHat x)]
  have hinner : ∑ y : X, (p θ y).toReal ^ α * (pHat x y).toReal ^ (1 - α) ≤
      ∑ y : X, (pHat x y).toReal ^ (1 - α) := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hy1 : (p θ y).toReal ^ α ≤ 1 :=
      (Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top ((p θ).coe_le_one y)) hα.le).trans_eq
        (Real.one_rpow α)
    exact (mul_le_mul_of_nonneg_right hy1 (Real.rpow_nonneg (hpHat x y).le _)).trans_eq (one_mul _)
  exact (mul_le_mul_of_nonneg_left hinner (iidBatchPMF_toReal_nonneg n (p θ) x)).trans
    ((mul_le_mul_of_nonneg_right (iidBatchPMF_toReal_le_one n (p θ) x)
      (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hpHat x y).le _)).trans_eq (one_mul _))

omit [MeasurableSpace Θ] [Nonempty X] in
/-- Boundedness above of $\theta \mapsto R_\alpha(\hat{p}, \theta)$ for $\alpha > 1$ and any
positive conditional predictor $\hat{p}$. -/
theorem bddAbove_range_batchAlphaRegret {n : ℕ} {α : ℝ} (hα : 1 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    BddAbove (Set.range fun θ ↦ batchAlphaRegret α p pHat θ) := by
  obtain ⟨M, hM⟩ := bddAbove_range_batchAlphaMoment (zero_lt_one.trans hα) p pHat hpHat
  refine ⟨(α - 1)⁻¹ * Real.log M, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (batchAlphaMoment_pos α p pHat θ hpHat) (hM ⟨θ, rfl⟩))
    (inv_nonneg.2 (sub_nonneg.2 hα.le))

omit [MeasurableSpace Θ] [Nonempty X] in
/-- Exponential representation of the batch $\alpha$-moment:
$\exp((\alpha - 1) R_\alpha(\hat{p}, \theta)) =
  \mathrm{batchAlphaMoment}\ \alpha\ p\ \hat{p}\ \theta$. -/
theorem exp_mul_batchAlphaRegret {n : ℕ} {α : ℝ} (hα : 1 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    Real.exp ((α - 1) * batchAlphaRegret α p pHat θ) = batchAlphaMoment α p pHat θ := by
  rw [batchAlphaRegret_def, mul_inv_cancel_left₀ (sub_ne_zero.2 hα.ne'),
    Real.exp_log (batchAlphaMoment_pos α p pHat θ hpHat)]

/-- Positivity of the total Sibson partition sum
$\sum_{x^n \in X^n} S_\alpha(x^n)^\alpha > 0$. -/
theorem sum_condSibsonPartition_rpow_pos {α : ℝ} (hα : 0 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    0 < ∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α := by
  obtain ⟨y₀⟩ := ‹Nonempty X›
  let x₀ : Fin n → X := fun _ ↦ y₀
  exact (Real.rpow_pos_of_pos (condSibsonPartition_pos hα hp_meas hp_pos w x₀) α).trans_le
    (Finset.single_le_sum
      (fun x _ ↦ Real.rpow_nonneg (condSibsonPartition_nonneg α n p w x) α)
      (Finset.mem_univ x₀))

/-- Exponential representation of the conditional Sibson mutual information:
$\exp((\alpha - 1) I_\alpha^w(\theta, Y \mid X^n)) = \sum_{x^n} S_\alpha(x^n)^\alpha$. -/
theorem exp_mul_condSibsonMutualInfo {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    Real.exp ((α - 1) * condSibsonMutualInfo α n p w) =
      ∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α := by
  rw [condSibsonMutualInfo_eq_closedForm hα hp_meas hp_pos w,
    mul_inv_cancel_left₀ (sub_ne_zero.2 hα.ne'),
    Real.exp_log (sum_condSibsonPartition_rpow_pos (zero_lt_one.trans hα) hp_meas hp_pos w)]

omit [Nonempty X] in
/-- For $\alpha > 1$, the prior-averaged batch $\alpha$-moment is at least $1$. -/
theorem one_le_integral_batchAlphaMoment {n : ℕ} {α : ℝ} (hα : 1 < α) {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w]
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    1 ≤ ∫ θ, batchAlphaMoment α p pHat θ ∂w := by
  calc (1 : ℝ)
      = ∫ _ : Θ, (1 : ℝ) ∂w := by
        rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ ≤ ∫ θ, batchAlphaMoment α p pHat θ ∂w :=
        integral_mono_ae (integrable_const 1)
          (integrable_batchAlphaMoment (zero_lt_one.trans hα) hp_meas pHat hpHat w)
          (Eventually.of_forall fun θ ↦ one_le_batchAlphaMoment hα p pHat θ hpHat)

omit [Nonempty X] in
/-- Non-negativity of `condRenyiDiv` for $\alpha > 1$ and positive $\hat{p}$. -/
theorem condRenyiDiv_nonneg {n : ℕ} {α : ℝ} (hα : 1 < α) {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w]
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    0 ≤ condRenyiDiv α n p w pHat :=
  mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hα.le))
    (Real.log_nonneg (one_le_integral_batchAlphaMoment hα hp_meas w pHat hpHat))

/-- Non-negativity of conditional Sibson mutual information $I_\alpha^w(\theta, Y \mid X^n) \ge 0$
for $\alpha > 1$. -/
theorem condSibsonMutualInfo_nonneg {n : ℕ} {α : ℝ} (hα : 1 < α) {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    0 ≤ condSibsonMutualInfo α n p w := by
  rw [condSibsonMutualInfo_eq_condRenyiDiv_condAlphaNMLPredictor hα hp_meas hp_pos w]
  exact condRenyiDiv_nonneg hα hp_meas w (condAlphaNMLPredictor α n p w)
    (condAlphaNMLPredictor_toReal_pos (zero_lt_one.trans hα) hp_meas hp_pos w)

/-- Variational lower bound $I_\alpha^w(\theta, Y \mid X^n) \le
D_\alpha(Y \Vert \hat{Y} \mid \theta, X^n)$ for any positive conditional predictor $\hat{p}$
(Eq. (62) in the proof of Theorem 4). -/
theorem condSibsonMutualInfo_le_condRenyiDiv {n : ℕ} {α : ℝ} (hα : 1 < α) {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w]
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    condSibsonMutualInfo α n p w ≤ condRenyiDiv α n p w pHat := by
  rw [condSibsonMutualInfo_eq_condRenyiDiv_condAlphaNMLPredictor hα hp_meas hp_pos w]
  exact condRenyiDiv_condAlphaNMLPredictor_le hα hp_meas hp_pos w pHat hpHat

omit [Nonempty X] in
/-- Prior-averaging bound $D_\alpha(Y \Vert \hat{Y} \mid \theta, X^n) \le
\sup_{\theta \in \Theta} R_\alpha(\hat{p}, \theta)$ (Eqs. (58)–(61) in Theorem 4's proof). -/
theorem condRenyiDiv_le_maxBatchAlphaRegret {n : ℕ} {α : ℝ} (hα : 1 < α) {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w]
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    condRenyiDiv α n p w pHat ≤ maxBatchAlphaRegret α p pHat := by
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have hmom_le : ∀ θ : Θ, batchAlphaMoment α p pHat θ ≤
      Real.exp ((α - 1) * maxBatchAlphaRegret α p pHat) := fun θ ↦ by
    rw [← exp_mul_batchAlphaRegret hα p pHat θ hpHat]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (le_ciSup (bddAbove_range_batchAlphaRegret hα p pHat hpHat) θ) hα1.le)
  have hint_pos : 0 < ∫ θ, batchAlphaMoment α p pHat θ ∂w :=
    zero_lt_one.trans_le (one_le_integral_batchAlphaMoment hα hp_meas w pHat hpHat)
  have hint_le : (∫ θ, batchAlphaMoment α p pHat θ ∂w) ≤
      Real.exp ((α - 1) * maxBatchAlphaRegret α p pHat) :=
    (integral_mono_ae
      (integrable_batchAlphaMoment (zero_lt_one.trans hα) hp_meas pHat hpHat w)
      (integrable_const _) (Eventually.of_forall hmom_le)).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  rw [condRenyiDiv_def]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log hint_pos hint_le)
    (inv_nonneg.2 hα1.le)).trans_eq (by rw [Real.log_exp, inv_mul_cancel_left₀ hα1.ne'])

/-- **Weak duality / minimax lower bound for batch $\alpha$-regret**
(Eqs. (58)–(62) in the proof of Theorem 4):
For $\alpha > 1$, any prior probability distribution $w$ on $\Theta$, and any positive conditional
predictor $\hat{p}$,
$I_\alpha^w(\theta, Y \mid X^n) \le \sup_{\theta \in \Theta} R_\alpha(\hat{p}, \theta)$. -/
theorem condSibsonMutualInfo_le_maxBatchAlphaRegret {n : ℕ} {α : ℝ} (hα : 1 < α)
    {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w]
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    condSibsonMutualInfo α n p w ≤ maxBatchAlphaRegret α p pHat :=
  (condSibsonMutualInfo_le_condRenyiDiv hα hp_meas hp_pos w pHat hpHat).trans
    (condRenyiDiv_le_maxBatchAlphaRegret hα hp_meas w pHat hpHat)

omit [Nonempty X] in
/-- Expansion of `priorAlphaJointWeight` under the perturbed prior
$w_t = (1 - t) w^* + t \delta_{\tilde{\theta}}$ for $t \in [0, 1]$. -/
theorem priorAlphaJointWeight_perturbedPrior {α : ℝ} (hα : 0 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsFiniteMeasure wStar] (θTilde : Θ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : Fin n → X) (y : X) :
    priorAlphaJointWeight α n p (perturbedPrior wStar θTilde t) x y =
      (1 - t) * priorAlphaJointWeight α n p wStar x y +
        t * ((iidBatchPMF n (p θTilde) x).toReal * (p θTilde y).toReal ^ α) :=
  integral_perturbedPrior θTilde ht0 ht1
    ((measurable_iidBatchPMF_toReal hp_meas x).mul ((hp_meas y).pow_const α))
    (integrable_iidBatchPMF_mul_rpow hα hp_meas wStar x y)

omit [Nonempty X] in
/-- Real-valued closed-form expression of conditional Sibson mutual information (Eq. (51)):
$(\alpha - 1)^{-1} \log \sum_{x^n \in X^n} S_\alpha(x^n)^\alpha$. -/
def condSibsonClosedForm (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) : ℝ :=
  (α - 1)⁻¹ * Real.log (∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α)

omit [Nonempty X] in
theorem condSibsonClosedForm_def (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) :
    condSibsonClosedForm α n p w =
      (α - 1)⁻¹ * Real.log (∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α) := by rfl

omit [Nonempty X] in
/-- Closed-form perturbation function
$f_\alpha(t) = (\alpha - 1)^{-1} \log \sum_{x^n} S_{\alpha, w_t}(x^n)^\alpha$ (Eqs. (64)–(65)),
agreeing with `(condSibsonMutualInfoENN α n p (perturbedPrior wStar θTilde t)).toReal` on
$t \in [0, 1]$ without strict-positivity assumptions. -/
def perturbedCondSibsonClosedForm (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (wStar : Measure Θ) (θTilde : Θ) (t : ℝ) : ℝ :=
  condSibsonClosedForm α n p (perturbedPrior wStar θTilde t)

omit [Nonempty X] in
theorem perturbedCondSibsonClosedForm_def (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (wStar : Measure Θ) (θTilde : Θ) (t : ℝ) :
    perturbedCondSibsonClosedForm α n p wStar θTilde t =
      condSibsonClosedForm α n p (perturbedPrior wStar θTilde t) := by rfl

omit [Nonempty X] in
@[simp]
theorem perturbedCondSibsonClosedForm_zero (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (wStar : Measure Θ) (θTilde : Θ) :
    perturbedCondSibsonClosedForm α n p wStar θTilde 0 =
      condSibsonClosedForm α n p wStar := by
  rw [perturbedCondSibsonClosedForm_def, perturbedPrior_zero]

theorem condSibsonClosedForm_nonneg [MeasurableSpace X] [MeasurableSingletonClass X]
    {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    0 ≤ condSibsonClosedForm α n p w := by
  rw [condSibsonClosedForm_def]
  exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hα.le))
    (Real.log_nonneg (one_le_sum_condSibsonPartition_rpow hα hp_meas w))

theorem condSibsonMutualInfoENN_eq_ofReal_condSibsonClosedForm [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    condSibsonMutualInfoENN α n p w = ENNReal.ofReal (condSibsonClosedForm α n p w) :=
  condSibsonMutualInfoENN_eq_closedForm hα hp_meas w

theorem perturbedCondSibsonClosedForm_eq_toReal_condSibsonMutualInfoENN [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar] (θTilde : Θ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    perturbedCondSibsonClosedForm α n p wStar θTilde t =
      (condSibsonMutualInfoENN α n p (perturbedPrior wStar θTilde t)).toReal := by
  have _ := isProbabilityMeasure_perturbedPrior wStar θTilde ht0 ht1
  rw [perturbedCondSibsonClosedForm_def,
    condSibsonMutualInfoENN_eq_ofReal_condSibsonClosedForm hα hp_meas,
    ENNReal.toReal_ofReal (condSibsonClosedForm_nonneg hα hp_meas _)]

omit [Nonempty X] in
/-- Perturbation function $f_\alpha(t) = I_\alpha^{w_t}(\theta, Y \mid X^n)$ (Eq. (64)). -/
def perturbedCondSibsonMutualInfo (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (wStar : Measure Θ) (θTilde : Θ) (t : ℝ) : ℝ :=
  condSibsonMutualInfo α n p (perturbedPrior wStar θTilde t)

omit [Nonempty X] in
theorem perturbedCondSibsonMutualInfo_def (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (wStar : Measure Θ) (θTilde : Θ) (t : ℝ) :
    perturbedCondSibsonMutualInfo α n p wStar θTilde t =
      condSibsonMutualInfo α n p (perturbedPrior wStar θTilde t) := by rfl

/-- **Closed-form expansion of $f_\alpha(t) = I_\alpha^{w_t}(\theta, Y \mid X^n)$** for
$\alpha > 1$ and $t \in [0, 1]$ (Eq. (65)):
$$f_\alpha(t) = \frac{1}{\alpha - 1} \log \sum_{x^n} \left\{\sum_y \left(
  t p_{\tilde{\theta}}(x^n) p_{\tilde{\theta}}(y)^\alpha +
  (1 - t) \int_\Theta w^*(\theta) p_\theta(x^n) p_\theta(y)^\alpha d\theta
  \right)^{1/\alpha}\right\}^\alpha.$$ -/
theorem perturbedCondSibsonMutualInfo_eq_closedForm {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar] (θTilde : Θ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    perturbedCondSibsonMutualInfo α n p wStar θTilde t =
      (α - 1)⁻¹ * Real.log (∑ x : Fin n → X,
        (∑ y : X,
          (t * ((iidBatchPMF n (p θTilde) x).toReal * (p θTilde y).toReal ^ α) +
            (1 - t) * priorAlphaJointWeight α n p wStar x y) ^ α⁻¹) ^ α) := by
  have _ := isProbabilityMeasure_perturbedPrior wStar θTilde ht0 ht1
  rw [perturbedCondSibsonMutualInfo_def,
    condSibsonMutualInfo_eq_closedForm hα hp_meas hp_pos (perturbedPrior wStar θTilde t)]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [condSibsonPartition_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [priorAlphaJointWeight_perturbedPrior (zero_lt_one.trans hα) hp_meas wStar θTilde ht0 ht1 x y,
    add_comm]

omit [Nonempty X] in
/-- Normalization factor $Z_\alpha(t) = (\alpha - 1) \exp((\alpha - 1) f_\alpha(t))$
(Eq. (67)). -/
def perturbedCondSibsonNorm (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (wStar : Measure Θ) (θTilde : Θ) (t : ℝ) : ℝ :=
  (α - 1) * Real.exp ((α - 1) * perturbedCondSibsonMutualInfo α n p wStar θTilde t)

omit [Nonempty X] in
theorem perturbedCondSibsonNorm_def (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (wStar : Measure Θ) (θTilde : Θ) (t : ℝ) :
    perturbedCondSibsonNorm α n p wStar θTilde t =
      (α - 1) * Real.exp ((α - 1) * perturbedCondSibsonMutualInfo α n p wStar θTilde t) := by rfl

/-- Evaluation of $Z_\alpha(t)$ for $t \in [0, 1]$ in terms of the perturbed partition sums. -/
theorem perturbedCondSibsonNorm_eq {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar] (θTilde : Θ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    perturbedCondSibsonNorm α n p wStar θTilde t =
      (α - 1) * ∑ x : Fin n → X,
        (condSibsonPartition α n p (perturbedPrior wStar θTilde t) x) ^ α := by
  have _ := isProbabilityMeasure_perturbedPrior wStar θTilde ht0 ht1
  rw [perturbedCondSibsonNorm_def, perturbedCondSibsonMutualInfo_def,
    exp_mul_condSibsonMutualInfo hα hp_meas hp_pos (perturbedPrior wStar θTilde t)]

omit [Nonempty X] in
/-- At $t = 0$, $f_\alpha(0) = I_\alpha^{w^*}(\theta, Y \mid X^n)$. -/
@[simp]
theorem perturbedCondSibsonMutualInfo_zero (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (wStar : Measure Θ) (θTilde : Θ) :
    perturbedCondSibsonMutualInfo α n p wStar θTilde 0 =
      condSibsonMutualInfo α n p wStar := by
  rw [perturbedCondSibsonMutualInfo_def, perturbedPrior_zero]

omit [Nonempty X] in
/-- At $t = 0$,
$Z_\alpha(0) = (\alpha - 1) \exp((\alpha - 1) I_\alpha^{w^*}(\theta, Y \mid X^n))$. -/
theorem perturbedCondSibsonNorm_zero (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (wStar : Measure Θ) (θTilde : Θ) :
    perturbedCondSibsonNorm α n p wStar θTilde 0 =
      (α - 1) * Real.exp ((α - 1) * condSibsonMutualInfo α n p wStar) := by
  rw [perturbedCondSibsonNorm_def, perturbedCondSibsonMutualInfo_zero]

/-- **Derivative formula for $f_\alpha(t) = I_\alpha^{w_t}(\theta, Y \mid X^n)$ on $[0, 1]$**
(Eq. (66) in the proof of Theorem 4). -/
theorem hasDerivWithinAt_perturbedCondSibsonMutualInfo {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar] (θTilde : Θ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivWithinAt (perturbedCondSibsonMutualInfo α n p wStar θTilde)
      ((perturbedCondSibsonNorm α n p wStar θTilde t)⁻¹ *
        ∑ x : Fin n → X,
          (condSibsonPartition α n p (perturbedPrior wStar θTilde t) x) ^ (α - 1) *
            ∑ y : X,
              (priorAlphaJointWeight α n p (perturbedPrior wStar θTilde t) x y) ^
                ((1 - α) / α) *
                ((iidBatchPMF n (p θTilde) x).toReal * (p θTilde y).toReal ^ α -
                  priorAlphaJointWeight α n p wStar x y))
      (Set.Icc 0 1) t := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have _ := isProbabilityMeasure_perturbedPrior wStar θTilde ht0 ht1
  let A : (Fin n → X) → X → ℝ := priorAlphaJointWeight α n p wStar
  let a : (Fin n → X) → X → ℝ := fun x y ↦
    (iidBatchPMF n (p θTilde) x).toReal * (p θTilde y).toReal ^ α
  let u : (Fin n → X) → X → ℝ → ℝ := fun x y s ↦ (1 - s) * A x y + s * a x y
  let S : (Fin n → X) → ℝ → ℝ := fun x s ↦ ∑ y : X, (u x y s) ^ α⁻¹
  let G : ℝ → ℝ := fun s ↦ ∑ x : Fin n → X, (S x s) ^ α
  let F : ℝ → ℝ := fun s ↦ (α - 1)⁻¹ * Real.log (G s)
  have hu_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x y,
      priorAlphaJointWeight α n p (perturbedPrior wStar θTilde s) x y = u x y s :=
    fun s hs x y ↦ priorAlphaJointWeight_perturbedPrior hα0 hp_meas wStar θTilde hs.1 hs.2 x y
  have hS_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      condSibsonPartition α n p (perturbedPrior wStar θTilde s) x = S x s := fun s hs x ↦ by
    rw [condSibsonPartition_def]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hu_eq s hs x y]
  have hF_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      perturbedCondSibsonMutualInfo α n p wStar θTilde s = F s := fun s hs ↦ by
    have _ := isProbabilityMeasure_perturbedPrior wStar θTilde hs.1 hs.2
    rw [perturbedCondSibsonMutualInfo_def,
      condSibsonMutualInfo_eq_closedForm hα hp_meas hp_pos (perturbedPrior wStar θTilde s)]
    dsimp [F, G]; congr 2
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hS_eq s hs x]
  have hu_pos : ∀ x y, 0 < u x y t := fun x y ↦ by
    rw [← hu_eq t ⟨ht0, ht1⟩ x y]
    exact priorAlphaJointWeight_pos hα0 hp_meas hp_pos (perturbedPrior wStar θTilde t) x y
  have hS_pos : ∀ x, 0 < S x t := fun x ↦ by
    rw [← hS_eq t ⟨ht0, ht1⟩ x]
    exact condSibsonPartition_pos hα0 hp_meas hp_pos (perturbedPrior wStar θTilde t) x
  have hG_pos : 0 < G t := by
    dsimp [G]; simp_rw [← hS_eq t ⟨ht0, ht1⟩]
    exact sum_condSibsonPartition_rpow_pos hα0 hp_meas hp_pos (perturbedPrior wStar θTilde t)
  have h1mt : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hu_d : ∀ x y, HasDerivAt (u x y) (a x y - A x y) t := fun x y ↦
    (((h1mt.mul_const (A x y)).add ((hasDerivAt_id t).mul_const (a x y))).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hexp : α⁻¹ - 1 = (1 - α) / α := by field_simp [hα0.ne']
  have hu_rpow_d : ∀ x y, HasDerivAt (fun s ↦ (u x y s) ^ α⁻¹)
      (α⁻¹ * ((u x y t) ^ ((1 - α) / α) * (a x y - A x y))) t := fun x y ↦ by
    convert (hu_d x y).rpow_const (Or.inl (hu_pos x y).ne') using 1; rw [hexp]; ring
  have hS_d : ∀ x, HasDerivAt (S x)
      (α⁻¹ * ∑ y : X, (u x y t) ^ ((1 - α) / α) * (a x y - A x y)) t := fun x ↦ by
    dsimp [S]; rw [Finset.mul_sum]; exact HasDerivAt.fun_sum fun y _ ↦ hu_rpow_d x y
  have hG_d : HasDerivAt G
      (∑ x : Fin n → X, (S x t) ^ (α - 1) *
        ∑ y : X, (u x y t) ^ ((1 - α) / α) * (a x y - A x y)) t := by
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    convert (hS_d x).rpow_const (Or.inl (hS_pos x).ne') using 1
    have hcancel : α⁻¹ * α = 1 := inv_mul_cancel₀ hα0.ne'
    calc (S x t) ^ (α - 1) * ∑ y : X, (u x y t) ^ ((1 - α) / α) * (a x y - A x y)
        = (α⁻¹ * α) * (S x t) ^ (α - 1) *
            ∑ y : X, (u x y t) ^ ((1 - α) / α) * (a x y - A x y) := by rw [hcancel, one_mul]
      _ = _ := by ring
  have hF_d : HasDerivAt F
      ((perturbedCondSibsonNorm α n p wStar θTilde t)⁻¹ *
        ∑ x : Fin n → X,
          (condSibsonPartition α n p (perturbedPrior wStar θTilde t) x) ^ (α - 1) *
            ∑ y : X,
              (priorAlphaJointWeight α n p (perturbedPrior wStar θTilde t) x y) ^
                ((1 - α) / α) * (a x y - A x y)) t := by
    convert (hG_d.log hG_pos.ne').const_mul (α - 1)⁻¹ using 1
    rw [perturbedCondSibsonNorm_eq hα hp_meas hp_pos wStar θTilde ht0 ht1]
    simp_rw [hS_eq t ⟨ht0, ht1⟩, hu_eq t ⟨ht0, ht1⟩]
    change ((α - 1) * G t)⁻¹ * _ = (α - 1)⁻¹ * (_ / G t)
    rw [mul_inv, div_eq_mul_inv]; ring
  exact hF_d.hasDerivWithinAt.congr hF_eq (hF_eq t ⟨ht0, ht1⟩)

omit [MeasurableSpace Θ] [Fintype X] [Nonempty X] in
private theorem rpow_add_ge_linear {α u v : ℝ} (hα : 1 < α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ α + α * u ^ (α - 1) * v ≤ (u + v) ^ α := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp
  · have hcont : ContinuousOn (fun s : ℝ ↦ s ^ α) (Set.Icc u (u + v)) :=
      fun s _ ↦
        (Real.continuousAt_rpow_const s α (Or.inr (zero_lt_one.trans hα).le)).continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo u (u + v),
        HasDerivAt (fun s : ℝ ↦ s ^ α) (α * s ^ (α - 1)) s :=
      fun s _ ↦ Real.hasDerivAt_rpow_const (Or.inr hα.le)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ s ^ α)
      (fun s ↦ α * s ^ (α - 1)) (by linarith) hcont hderiv
    rw [add_sub_cancel_left] at hslope
    have hmono : α * u ^ (α - 1) ≤ α * c ^ (α - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu hc.1.le (sub_nonneg.2 hα.le)) (zero_lt_one.trans hα).le
    have hmul : α * u ^ (α - 1) * v ≤ (u + v) ^ α - u ^ α := by
      have h1 := mul_le_mul_of_nonneg_right (hmono.trans_eq hslope) hv_pos.le
      rwa [div_mul_cancel₀ _ hv_pos.ne'] at h1
    linarith

omit [MeasurableSpace Θ] [Fintype X] [Nonempty X] in
private theorem tendsto_rpow_nhdsGT_zero_atTop {q : ℝ} (hq : q < 0) :
    Tendsto (fun t : ℝ ↦ t ^ q) (𝓝[>] (0 : ℝ)) atTop := by
  have hr : 0 < -q := neg_pos.2 hq
  have ht_r : Tendsto (fun t : ℝ ↦ t ^ (-q)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc := (Real.continuousAt_rpow_const (0 : ℝ) (-q) (Or.inr hr.le)).tendsto
      rw [Real.zero_rpow hr.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Real.rpow_pos_of_pos ht (-q)
  refine (tendsto_inv_nhdsGT_zero.comp ht_r).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, ← Real.rpow_neg ht.le, neg_neg]

private theorem condSibsonClosedForm_le_of_isMax_enn [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condSibsonMutualInfoENN α n p w ≤ condSibsonMutualInfoENN α n p wStar)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    condSibsonClosedForm α n p w ≤ condSibsonClosedForm α n p wStar := by
  have hle := hmax w ‹IsProbabilityMeasure w›
  rw [condSibsonMutualInfoENN_eq_ofReal_condSibsonClosedForm hα hp_meas w,
    condSibsonMutualInfoENN_eq_ofReal_condSibsonClosedForm hα hp_meas wStar] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (condSibsonClosedForm_nonneg hα hp_meas wStar)).1 hle

private theorem sum_condSibsonPartition_rpow_le_of_isMax_enn [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condSibsonMutualInfoENN α n p w ≤ condSibsonMutualInfoENN α n p wStar)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    ∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α ≤
      ∑ x : Fin n → X, (condSibsonPartition α n p wStar x) ^ α := by
  have hcf := condSibsonClosedForm_le_of_isMax_enn hα hp_meas wStar hmax w
  rw [condSibsonClosedForm_def, condSibsonClosedForm_def] at hcf
  have hlog : Real.log (∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α) ≤
      Real.log (∑ x : Fin n → X, (condSibsonPartition α n p wStar x) ^ α) :=
    le_of_mul_le_mul_left hcf (inv_pos.2 (sub_pos.2 hα))
  have hpos_w : 0 < ∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α :=
    zero_lt_one.trans_le (one_le_sum_condSibsonPartition_rpow hα hp_meas w)
  have hpos_s : 0 < ∑ x : Fin n → X, (condSibsonPartition α n p wStar x) ^ α :=
    zero_lt_one.trans_le (one_le_sum_condSibsonPartition_rpow hα hp_meas wStar)
  exact (Real.log_le_log_iff hpos_w hpos_s).1 hlog

/-- **Support dominance of a Sibson capacity-achieving prior**:
If $w^*$ maximizes $I_\alpha^w(\theta, Y \mid X^n)$ over all probability priors on $\Theta$ and
assigns positive marginal batch probability $p_{w^*}(x^n) > 0$ to every observable training batch
$x^n$, then `priorAlphaJointWeight α n p wStar x y > 0` for every $\tilde{\theta} \in \Theta$ and
every pair $(x^n, y)$ with $p_{\tilde{\theta}}(x^n) > 0$ and $p_{\tilde{\theta}}(y) > 0$. -/
theorem priorAlphaJointWeight_pos_of_isMax [MeasurableSpace X] [MeasurableSingletonClass X]
    {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condSibsonMutualInfoENN α n p w ≤ condSibsonMutualInfoENN α n p wStar)
    (hbatch_pos : ∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x) :
    ∀ θTilde x y, iidBatchPMF n (p θTilde) x ≠ 0 → p θTilde y ≠ 0 →
      0 < priorAlphaJointWeight α n p wStar x y := by
  classical
  intro θTilde x₀ y₀ hx₀ hy₀
  by_contra hnotpos
  have hα0 : 0 < α := zero_lt_one.trans hα
  let A : (Fin n → X) → X → ℝ := priorAlphaJointWeight α n p wStar
  let a : (Fin n → X) → X → ℝ := fun x y ↦
    (iidBatchPMF n (p θTilde) x).toReal * (p θTilde y).toReal ^ α
  let S₀ : (Fin n → X) → ℝ := condSibsonPartition α n p wStar
  have hA0 : A x₀ y₀ = 0 :=
    le_antisymm (not_lt.1 hnotpos) (priorAlphaJointWeight_nonneg α n p wStar x₀ y₀)
  have ha_nonneg : ∀ x y, 0 ≤ a x y := fun x y ↦
    mul_nonneg (iidBatchPMF_toReal_nonneg n (p θTilde) x)
      (Real.rpow_nonneg ENNReal.toReal_nonneg α)
  have ha₀_pos : 0 < a x₀ y₀ :=
    mul_pos (ENNReal.toReal_pos hx₀ ((iidBatchPMF n (p θTilde)).apply_ne_top x₀))
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos hy₀ ((p θTilde).apply_ne_top y₀)) α)
  have hS₀_x₀ : 0 < S₀ x₀ :=
    condSibsonPartition_pos_of_priorBatchProb_pos hα0 hp_meas wStar (hbatch_pos θTilde x₀ hx₀)
  let P : (Fin n → X) → Finset X := fun x ↦ Finset.univ.filter (fun y : X ↦ 0 < A x y)
  let Q : Finset (Fin n → X) := Finset.univ.filter (fun x : Fin n → X ↦ 0 < S₀ x)
  let u : (Fin n → X) → X → ℝ → ℝ := fun x y t ↦ (1 - t) * A x y + t * a x y
  let Spos : (Fin n → X) → ℝ → ℝ := fun x t ↦ ∑ y ∈ P x, (u x y t) ^ α⁻¹
  let Szero : (Fin n → X) → ℝ → ℝ :=
    fun x t ↦ ∑ y ∈ Finset.univ.filter (fun y : X ↦ ¬ 0 < A x y), (u x y t) ^ α⁻¹
  have hSpos0 : ∀ x, Spos x 0 = S₀ x := fun x ↦ by
    dsimp [S₀]
    rw [condSibsonPartition_def]
    dsimp [Spos, u, P]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hAy
    · simp [A]
    · have h0 : A x y = 0 :=
        le_antisymm (not_lt.1 hAy) (priorAlphaJointWeight_nonneg α n p wStar x y)
      dsimp [A] at h0
      rw [h0, Real.zero_rpow (inv_ne_zero hα0.ne')]
  have hSpos_deriv : ∀ x, ∃ d : ℝ, HasDerivAt (Spos x) d 0 := fun x ↦ by
    have hterm : ∀ y ∈ P x, ∃ dy : ℝ, HasDerivAt (fun t ↦ (u x y t) ^ α⁻¹) dy 0 := fun y hy ↦ by
      have hAy : 0 < A x y := (Finset.mem_filter.1 hy).2
      have h1m : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
      have hu_d : HasDerivAt (u x y) (a x y - A x y) 0 :=
        (((h1m.mul_const (A x y)).add ((hasDerivAt_id (0 : ℝ)).mul_const (a x y))).congr_deriv
          (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hu0 : u x y 0 = A x y := by dsimp [u]; ring
      exact ⟨_, hu_d.rpow_const (Or.inl (by rw [hu0]; exact hAy.ne'))⟩
    choose dy hdy using hterm
    refine ⟨∑ y ∈ (P x).attach, dy y.1 y.2, ?_⟩
    have hsum_eq : (fun t : ℝ ↦ ∑ y ∈ P x, (u x y t) ^ α⁻¹) =
        fun t : ℝ ↦ ∑ y ∈ (P x).attach, (u x y.1 t) ^ α⁻¹ :=
      funext fun t ↦ (Finset.sum_attach (P x) (fun y ↦ (u x y t) ^ α⁻¹)).symm
    dsimp [Spos]
    rw [hsum_eq]
    exact HasDerivAt.fun_sum fun y _ ↦ hdy y.1 y.2
  have hQ_deriv : ∀ x ∈ Q, ∃ dx : ℝ, HasDerivAt (fun t ↦ (Spos x t) ^ α) dx 0 := fun x hx ↦ by
    obtain ⟨d, hd⟩ := hSpos_deriv x
    have hSx : 0 < Spos x 0 := by rw [hSpos0 x]; exact (Finset.mem_filter.1 hx).2
    exact ⟨_, hd.rpow_const (Or.inl hSx.ne')⟩
  choose dx hdx using hQ_deriv
  let L : ℝ := ∑ x ∈ Q.attach, dx x.1 x.2
  have hmain_tendsto :
      Tendsto (fun t : ℝ ↦ ∑ x ∈ Q, ((Spos x t) ^ α - (Spos x 0) ^ α) / t) (𝓝[>] 0) (𝓝 L) := by
    have hsum_eq : (fun t : ℝ ↦ ∑ x ∈ Q, ((Spos x t) ^ α - (Spos x 0) ^ α) / t) =
        fun t : ℝ ↦ ∑ x ∈ Q.attach, ((Spos x.1 t) ^ α - (Spos x.1 0) ^ α) / t :=
      funext fun t ↦ (Finset.sum_attach Q (fun x ↦ ((Spos x t) ^ α - (Spos x 0) ^ α) / t)).symm
    dsimp [L]
    rw [hsum_eq]
    induction Q.attach using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      refine Tendsto.add ?_ ih
      refine (hdx x.1 x.2).tendsto_slope_zero_right.congr fun t ↦ ?_
      simp [zero_add, inv_mul_eq_div]
  obtain ⟨d₀, hd₀⟩ := hSpos_deriv x₀
  have hSpos_x₀_cont : Tendsto (Spos x₀) (𝓝[>] 0) (𝓝 (S₀ x₀)) := by
    rw [← hSpos0 x₀]
    exact hd₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let c : ℝ := α * (S₀ x₀) ^ (α - 1) * (a x₀ y₀) ^ α⁻¹
  have hc_pos : 0 < c :=
    mul_pos (mul_pos hα0 (Real.rpow_pos_of_pos hS₀_x₀ _)) (Real.rpow_pos_of_pos ha₀_pos _)
  have hcoeff_tendsto :
      Tendsto (fun t : ℝ ↦ α * (Spos x₀ t) ^ (α - 1) * (a x₀ y₀) ^ α⁻¹) (𝓝[>] 0) (𝓝 c) :=
    ((tendsto_const_nhds.mul
      ((Real.continuousAt_rpow_const (S₀ x₀) (α - 1) (Or.inl hS₀_x₀.ne')).tendsto.comp
        hSpos_x₀_cont)).mul tendsto_const_nhds)
  have hpow_neg : α⁻¹ - 1 < 0 := sub_neg.2 (inv_lt_one_of_one_lt₀ hα)
  have hblow_tendsto :
      Tendsto (fun t : ℝ ↦
        (∑ x ∈ Q, ((Spos x t) ^ α - (Spos x 0) ^ α) / t) +
        (α * (Spos x₀ t) ^ (α - 1) * (a x₀ y₀) ^ α⁻¹) * t ^ (α⁻¹ - 1)) (𝓝[>] 0) atTop :=
    hmain_tendsto.add_atTop (hcoeff_tendsto.pos_mul_atTop hc_pos
      (tendsto_rpow_nhdsGT_zero_atTop hpow_neg))
  have hioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)
  have hev := hioo.and (hblow_tendsto.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  obtain ⟨t, ⟨ht0, ht1⟩, hge1⟩ := hev.exists
  have _ := isProbabilityMeasure_perturbedPrior wStar θTilde ht0.le ht1.le
  have hS_split : ∀ x, condSibsonPartition α n p (perturbedPrior wStar θTilde t) x =
      Spos x t + Szero x t := fun x ↦ by
    rw [condSibsonPartition_def]
    have hcongr : ∑ y : X, (priorAlphaJointWeight α n p (perturbedPrior wStar θTilde t) x y) ^ α⁻¹ =
        ∑ y : X, (u x y t) ^ α⁻¹ :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [priorAlphaJointWeight_perturbedPrior hα0 hp_meas wStar θTilde ht0.le ht1.le x y]
    rw [hcongr]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : X ↦ 0 < A x y)
      (fun y ↦ (u x y t) ^ α⁻¹)).symm
  have hu_nn : ∀ x y, 0 ≤ u x y t := fun x y ↦
    add_nonneg (mul_nonneg (sub_nonneg.2 ht1.le) (priorAlphaJointWeight_nonneg α n p wStar x y))
      (mul_nonneg ht0.le (ha_nonneg x y))
  have hSpos_nn : ∀ x, 0 ≤ Spos x t := fun x ↦
    Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hu_nn x y) α⁻¹
  have hSzero_nn : ∀ x, 0 ≤ Szero x t := fun x ↦
    Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hu_nn x y) α⁻¹
  have hSzero_x₀ : t ^ α⁻¹ * (a x₀ y₀) ^ α⁻¹ ≤ Szero x₀ t := by
    have hmem : y₀ ∈ Finset.univ.filter (fun y : X ↦ ¬ 0 < A x₀ y) := by
      simp [hA0]
    have hterm : (u x₀ y₀ t) ^ α⁻¹ = t ^ α⁻¹ * (a x₀ y₀) ^ α⁻¹ := by
      dsimp [u]; rw [hA0, mul_zero, zero_add, Real.mul_rpow ht0.le (ha_nonneg x₀ y₀)]
    rw [← hterm]
    exact Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (hu_nn x₀ y) α⁻¹) hmem
  have hdiff_le :
      (∑ x ∈ Q, ((Spos x t) ^ α - (Spos x 0) ^ α)) +
        α * (Spos x₀ t) ^ (α - 1) * (t ^ α⁻¹ * (a x₀ y₀) ^ α⁻¹) ≤
      (∑ x : Fin n → X, (condSibsonPartition α n p (perturbedPrior wStar θTilde t) x) ^ α) -
        ∑ x : Fin n → X, (S₀ x) ^ α := by
    rw [← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → X ↦ 0 < S₀ x)]
    have hrest_nn : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → X ↦ ¬ 0 < S₀ x),
        ((condSibsonPartition α n p (perturbedPrior wStar θTilde t) x) ^ α - (S₀ x) ^ α) :=
      Finset.sum_nonneg fun x hx ↦ by
        have h0 : S₀ x = 0 :=
          le_antisymm (not_lt.1 (Finset.mem_filter.1 hx).2)
            (condSibsonPartition_nonneg α n p wStar x)
        rw [h0, Real.zero_rpow hα0.ne', sub_zero]
        exact Real.rpow_nonneg (condSibsonPartition_nonneg α n p _ x) α
    have hx₀_mem : x₀ ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₀_x₀⟩
    have hQ_le :
        (∑ x ∈ Q, ((Spos x t) ^ α - (Spos x 0) ^ α)) +
          α * (Spos x₀ t) ^ (α - 1) * (t ^ α⁻¹ * (a x₀ y₀) ^ α⁻¹) ≤
        ∑ x ∈ Q, ((condSibsonPartition α n p (perturbedPrior wStar θTilde t) x) ^ α -
          (S₀ x) ^ α) := by
      rw [← Finset.add_sum_erase _ _ hx₀_mem, ← Finset.add_sum_erase _ _ hx₀_mem]
      have hx₀_ineq :
          ((Spos x₀ t) ^ α - (Spos x₀ 0) ^ α) +
            α * (Spos x₀ t) ^ (α - 1) * (t ^ α⁻¹ * (a x₀ y₀) ^ α⁻¹) ≤
          (condSibsonPartition α n p (perturbedPrior wStar θTilde t) x₀) ^ α - (S₀ x₀) ^ α := by
        rw [hS_split x₀, hSpos0 x₀]
        have hconv := rpow_add_ge_linear hα (hSpos_nn x₀) (hSzero_nn x₀)
        have hmul := mul_le_mul_of_nonneg_left hSzero_x₀
          (mul_nonneg hα0.le (Real.rpow_nonneg (hSpos_nn x₀) (α - 1)))
        linarith
      have hother_le :
          ∑ x ∈ Q.erase x₀, ((Spos x t) ^ α - (Spos x 0) ^ α) ≤
          ∑ x ∈ Q.erase x₀,
            ((condSibsonPartition α n p (perturbedPrior wStar θTilde t) x) ^ α - (S₀ x) ^ α) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [hS_split x, hSpos0 x]
        have hle := Real.rpow_le_rpow (hSpos_nn x) (le_add_of_nonneg_right (hSzero_nn x)) hα0.le
        linarith
      linarith
    exact hQ_le.trans (le_add_of_nonneg_right hrest_nn)
  have hdiv_ge :
      1 ≤ ((∑ x : Fin n → X, (condSibsonPartition α n p (perturbedPrior wStar θTilde t) x) ^ α) -
        ∑ x : Fin n → X, (S₀ x) ^ α) / t := by
    have hrew :
        (∑ x ∈ Q, ((Spos x t) ^ α - (Spos x 0) ^ α) / t) +
          (α * (Spos x₀ t) ^ (α - 1) * (a x₀ y₀) ^ α⁻¹) * t ^ (α⁻¹ - 1) =
        ((∑ x ∈ Q, ((Spos x t) ^ α - (Spos x 0) ^ α)) +
          α * (Spos x₀ t) ^ (α - 1) * (t ^ α⁻¹ * (a x₀ y₀) ^ α⁻¹)) / t := by
      rw [← Finset.sum_div, add_div, Real.rpow_sub ht0, Real.rpow_one]
      ring
    exact hge1.trans (hrew.le.trans (div_le_div_of_nonneg_right hdiff_le ht0.le))
  have hG_le := sum_condSibsonPartition_rpow_le_of_isMax_enn hα hp_meas wStar hmax
    (perturbedPrior wStar θTilde t)
  have hdiv_np :
      ((∑ x : Fin n → X, (condSibsonPartition α n p (perturbedPrior wStar θTilde t) x) ^ α) -
        ∑ x : Fin n → X, (S₀ x) ^ α) / t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hG_le) ht0.le
  linarith

/-- **Support-general derivative of $f_\alpha(t)$ at $t = 0$** (Eq. (68) in the proof of
Theorem 4, with exact prefactor $(\alpha - 1)^{-1}$ and without strict-positivity assumptions):
Under support dominance of $p_{w^*}$ over $p_{\tilde{\theta}}$ (automatically guaranteed for an
optimal prior $w^*$ by `priorAlphaJointWeight_pos_of_isMax`),
$$f'_\alpha(0) = \frac{1}{\alpha - 1} \left(
  \frac{\exp\left\{(\alpha - 1) R_\alpha(\hat{p}_\alpha^*, \tilde{\theta})\right\}}
       {\exp\left\{(\alpha - 1) I_\alpha^{w^*}(\theta, Y \mid X^n)\right\}} - 1\right).$$ -/
theorem hasDerivWithinAt_perturbedCondSibsonClosedForm_zero {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar] (θTilde : Θ)
    (hdom : ∀ x y, iidBatchPMF n (p θTilde) x ≠ 0 → p θTilde y ≠ 0 →
      0 < priorAlphaJointWeight α n p wStar x y) :
    HasDerivWithinAt (perturbedCondSibsonClosedForm α n p wStar θTilde)
      ((α - 1)⁻¹ *
        (Real.exp ((α - 1) *
            batchAlphaRegret α p (condAlphaNMLPredictor α n p wStar) θTilde) /
          Real.exp ((α - 1) * condSibsonClosedForm α n p wStar) - 1))
      (Set.Icc 0 1) 0 := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  let A : (Fin n → X) → X → ℝ := priorAlphaJointWeight α n p wStar
  let a : (Fin n → X) → X → ℝ := fun x y ↦
    (iidBatchPMF n (p θTilde) x).toReal * (p θTilde y).toReal ^ α
  let S₀ : (Fin n → X) → ℝ := condSibsonPartition α n p wStar
  let pHatStar := condAlphaNMLPredictor α n p wStar
  let P : (Fin n → X) → Finset X := fun x ↦ Finset.univ.filter (fun y : X ↦ 0 < A x y)
  let Q : Finset (Fin n → X) := Finset.univ.filter (fun x : Fin n → X ↦ 0 < S₀ x)
  have ha_zero : ∀ x y, A x y = 0 → a x y = 0 := fun x y hA0 ↦ by
    by_contra hne
    have hx : iidBatchPMF n (p θTilde) x ≠ 0 := fun h0 ↦ hne (by dsimp [a]; rw [h0]; simp)
    have hy : p θTilde y ≠ 0 := fun h0 ↦ hne (by dsimp [a]; rw [h0]; simp [Real.zero_rpow hα0.ne'])
    exact (hdom x y hx hy).ne' hA0
  have hS₀_zero_A : ∀ x, S₀ x = 0 → ∀ y, A x y = 0 := fun x hSx y ↦ by
    dsimp [S₀] at hSx
    rw [condSibsonPartition_def, Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
      Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p wStar x y') α⁻¹] at hSx
    exact (Real.rpow_eq_zero (priorAlphaJointWeight_nonneg α n p wStar x y)
      (inv_ne_zero hα0.ne')).1 (hSx y (Finset.mem_univ y))
  let u : (Fin n → X) → X → ℝ → ℝ := fun x y s ↦ (1 - s) * A x y + s * a x y
  let Spos : (Fin n → X) → ℝ → ℝ := fun x s ↦ ∑ y ∈ P x, (u x y s) ^ α⁻¹
  let Gpos : ℝ → ℝ := fun s ↦ ∑ x ∈ Q, (Spos x s) ^ α
  let Fpos : ℝ → ℝ := fun s ↦ (α - 1)⁻¹ * Real.log (Gpos s)
  have hSpos_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      condSibsonPartition α n p (perturbedPrior wStar θTilde s) x = Spos x s := fun s hs x ↦ by
    rw [condSibsonPartition_def]
    dsimp [Spos, P]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [priorAlphaJointWeight_perturbedPrior hα0 hp_meas wStar θTilde hs.1 hs.2 x y]
    split_ifs with hAy
    · rfl
    · have hA0 : A x y = 0 :=
        le_antisymm (not_lt.1 hAy) (priorAlphaJointWeight_nonneg α n p wStar x y)
      have ha0 : a x y = 0 := ha_zero x y hA0
      change ((1 - s) * A x y + s * a x y) ^ α⁻¹ = 0
      rw [hA0, ha0, mul_zero, mul_zero, add_zero, Real.zero_rpow (inv_ne_zero hα0.ne')]
  have hGpos_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∑ x : Fin n → X, (condSibsonPartition α n p (perturbedPrior wStar θTilde s) x) ^ α =
        Gpos s := fun s hs ↦ by
    dsimp [Gpos, Q]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hSpos_eq s hs x]
    split_ifs with hSx
    · rfl
    · have hS0 : S₀ x = 0 :=
        le_antisymm (not_lt.1 hSx) (condSibsonPartition_nonneg α n p wStar x)
      have hPempty : P x = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun y hy ↦
        (Finset.mem_filter.1 hy).2.ne' (hS₀_zero_A x hS0 y)
      simp [Spos, hPempty, Real.zero_rpow hα0.ne']
  have hF_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      perturbedCondSibsonClosedForm α n p wStar θTilde s = Fpos s := fun s hs ↦ by
    rw [perturbedCondSibsonClosedForm_def, condSibsonClosedForm_def, hGpos_eq s hs]
  have hSpos0 : ∀ x, Spos x 0 = S₀ x := fun x ↦ by
    have := hSpos_eq 0 ⟨le_rfl, zero_le_one⟩ x
    rw [perturbedPrior_zero] at this
    exact this.symm
  have hGpos0 : Gpos 0 = ∑ x : Fin n → X, (S₀ x) ^ α := by
    have := hGpos_eq 0 ⟨le_rfl, zero_le_one⟩
    rw [perturbedPrior_zero] at this
    exact this.symm
  have hG0_pos : 0 < Gpos 0 := by
    rw [hGpos0]
    exact sum_condSibsonPartition_rpow_pos_of_measurable hα0 hp_meas wStar
  have h1m0 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
  have hu_d : ∀ x y, HasDerivAt (u x y) (a x y - A x y) 0 := fun x y ↦
    (((h1m0.mul_const (A x y)).add ((hasDerivAt_id (0 : ℝ)).mul_const (a x y))).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hexp : α⁻¹ - 1 = (1 - α) / α := by field_simp [hα0.ne']
  have hu_rpow_d : ∀ x, ∀ y ∈ P x, HasDerivAt (fun s ↦ (u x y s) ^ α⁻¹)
      (α⁻¹ * ((A x y) ^ ((1 - α) / α) * (a x y - A x y))) 0 := fun x y hy ↦ by
    have hAy : 0 < A x y := (Finset.mem_filter.1 hy).2
    have hu0 : u x y 0 = A x y := by dsimp [u]; ring
    convert (hu_d x y).rpow_const (Or.inl (by rw [hu0]; exact hAy.ne')) using 1
    rw [hu0, hexp]; ring
  have hS_d : ∀ x, HasDerivAt (Spos x)
      (α⁻¹ * ∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * (a x y - A x y)) 0 := fun x ↦ by
    dsimp [Spos]; rw [Finset.mul_sum]; exact HasDerivAt.fun_sum fun y hy ↦ hu_rpow_d x y hy
  have hG_d : HasDerivAt Gpos
      (∑ x ∈ Q, (S₀ x) ^ (α - 1) *
        ∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * (a x y - A x y)) 0 := by
    refine HasDerivAt.fun_sum fun x hx ↦ ?_
    have hSx : 0 < S₀ x := (Finset.mem_filter.1 hx).2
    convert (hS_d x).rpow_const (p := α) (Or.inl (by rw [hSpos0 x]; exact hSx.ne')) using 1
    rw [hSpos0 x]
    have hcancel : α⁻¹ * α = 1 := inv_mul_cancel₀ hα0.ne'
    calc (S₀ x) ^ (α - 1) * ∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * (a x y - A x y)
        = (α⁻¹ * α) * (S₀ x) ^ (α - 1) *
            ∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * (a x y - A x y) := by rw [hcancel, one_mul]
      _ = _ := by ring
  have hterm1 : ∑ x ∈ Q, (S₀ x) ^ (α - 1) * ∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * a x y =
      batchAlphaMoment α p pHatStar θTilde := by
    rw [batchAlphaMoment_def]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hSx
    · by_cases hbx : iidBatchPMF n (p θTilde) x = 0
      · have ha0 : ∀ y, a x y = 0 := fun y ↦ by dsimp [a]; rw [hbx]; simp
        rw [hbx]; simp [ha0]
      · have hsupp_x : ∀ y : X, (p θTilde y).toReal ≠ 0 → 0 < (pHatStar x y).toReal := fun y hy ↦ by
          have hy' : p θTilde y ≠ 0 := fun h0 ↦ hy (by simp [h0])
          rw [condAlphaNMLPredictor_toReal_of_pos α n p wStar x y hSx]
          exact div_pos (Real.rpow_pos_of_pos (hdom x y hbx hy') α⁻¹) hSx
        rw [pmfRenyiSum_eq_sum_rpow_of_support hα0 (p θTilde) (pHatStar x) hsupp_x,
          Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with hAy
        · have hpHat_xy : (pHatStar x y).toReal ^ (1 - α) =
              (S₀ x) ^ (α - 1) * (A x y) ^ ((1 - α) / α) := by
            dsimp [pHatStar]
            rw [condAlphaNMLPredictor_toReal_of_pos α n p wStar x y hSx,
              Real.div_rpow (Real.rpow_nonneg hAy.le α⁻¹) hSx.le,
              ← Real.rpow_mul hAy.le, show α⁻¹ * (1 - α) = (1 - α) / α by ring,
              div_eq_mul_inv, ← Real.rpow_neg hSx.le, neg_sub, mul_comm]
          rw [hpHat_xy]; dsimp [a]; ring
        · have hA0 : A x y = 0 :=
            le_antisymm (not_lt.1 hAy) (priorAlphaJointWeight_nonneg α n p wStar x y)
          have ha0 : a x y = 0 := ha_zero x y hA0
          dsimp [a] at ha0
          have hbx_pos : 0 < (iidBatchPMF n (p θTilde) x).toReal :=
            ENNReal.toReal_pos hbx ((iidBatchPMF n (p θTilde)).apply_ne_top x)
          have hy_rpow : (p θTilde y).toReal ^ α = 0 := (mul_eq_zero.1 ha0).resolve_left hbx_pos.ne'
          rw [hy_rpow, zero_mul, mul_zero]
    · have hS0 : S₀ x = 0 :=
        le_antisymm (not_lt.1 hSx) (condSibsonPartition_nonneg α n p wStar x)
      obtain ⟨y₁, hy₁⟩ := (p θTilde).support_nonempty
      have hy₁_pos : 0 < (p θTilde y₁).toReal ^ α :=
        Real.rpow_pos_of_pos
          (ENNReal.toReal_pos (((p θTilde).mem_support_iff y₁).1 hy₁)
            ((p θTilde).apply_ne_top y₁)) α
      have ha0 : a x y₁ = 0 := ha_zero x y₁ (hS₀_zero_A x hS0 y₁)
      have hbx0 : (iidBatchPMF n (p θTilde) x).toReal = 0 :=
        (mul_eq_zero.1 ha0).resolve_right hy₁_pos.ne'
      rw [hbx0, zero_mul]
  have hterm2 : ∑ x ∈ Q, (S₀ x) ^ (α - 1) * ∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * A x y =
      Gpos 0 := by
    rw [hGpos0]
    dsimp [Q]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hSx
    · have hinner : ∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * A x y = S₀ x := by
        dsimp [S₀]
        rw [condSibsonPartition_def]; dsimp [P]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with hAy
        · nth_rw 2 [← Real.rpow_one (A x y)]
          rw [← Real.rpow_add hAy]
          congr 1; field_simp [hα0.ne']; ring
        · have hA0 : A x y = 0 :=
            le_antisymm (not_lt.1 hAy) (priorAlphaJointWeight_nonneg α n p wStar x y)
          dsimp [A] at hA0
          rw [hA0, Real.zero_rpow (inv_ne_zero hα0.ne')]
      rw [hinner]
      nth_rw 2 [← Real.rpow_one (S₀ x)]
      rw [← Real.rpow_add hSx, sub_add_cancel]
    · have hS0 : S₀ x = 0 :=
        le_antisymm (not_lt.1 hSx) (condSibsonPartition_nonneg α n p wStar x)
      rw [hS0, Real.zero_rpow hα0.ne']
  have hnum : (∑ x ∈ Q, (S₀ x) ^ (α - 1) *
      ∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * (a x y - A x y)) =
      batchAlphaMoment α p pHatStar θTilde - Gpos 0 := by
    have hsplit : ∀ x ∈ Q, (S₀ x) ^ (α - 1) *
        ∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * (a x y - A x y) =
        (S₀ x) ^ (α - 1) * (∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * a x y) -
        (S₀ x) ^ (α - 1) * (∑ y ∈ P x, (A x y) ^ ((1 - α) / α) * A x y) := fun x _ ↦ by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hterm1, hterm2]
  have hmom_pos : 0 < batchAlphaMoment α p pHatStar θTilde := by
    have hge1 : 1 ≤ batchAlphaMoment α p pHatStar θTilde := by
      rw [batchAlphaMoment_def, ← PMF.sum_toReal_eq_one (iidBatchPMF n (p θTilde))]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hbx : iidBatchPMF n (p θTilde) x = 0
      · simp [hbx]
      · have hsupp_x : ∀ y : X, (p θTilde y).toReal ≠ 0 → 0 < (pHatStar x y).toReal := fun y hy ↦ by
          have hy' : p θTilde y ≠ 0 := fun h0 ↦ hy (by simp [h0])
          have hAy := hdom x y hbx hy'
          have hSx : 0 < S₀ x := by
            dsimp [S₀]
            rw [condSibsonPartition_def]
            exact (Real.rpow_pos_of_pos hAy α⁻¹).trans_le (Finset.single_le_sum
              (fun y' _ ↦ Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p wStar x y') α⁻¹)
              (Finset.mem_univ y))
          rw [condAlphaNMLPredictor_toReal_of_pos α n p wStar x y hSx]
          exact div_pos (Real.rpow_pos_of_pos hAy α⁻¹) hSx
        calc (iidBatchPMF n (p θTilde) x).toReal
            = (iidBatchPMF n (p θTilde) x).toReal * 1 := (mul_one _).symm
          _ ≤ (iidBatchPMF n (p θTilde) x).toReal * pmfRenyiSum α (p θTilde) (pHatStar x) :=
            mul_le_mul_of_nonneg_left (one_le_pmfRenyiSum_of_support hα _ _ hsupp_x)
              (iidBatchPMF_toReal_nonneg n (p θTilde) x)
    exact zero_lt_one.trans_le hge1
  have hexp_reg : Real.exp ((α - 1) * batchAlphaRegret α p pHatStar θTilde) =
      batchAlphaMoment α p pHatStar θTilde := by
    rw [batchAlphaRegret_def, mul_inv_cancel_left₀ (sub_ne_zero.2 hα.ne'), Real.exp_log hmom_pos]
  have hexp_cf : Real.exp ((α - 1) * condSibsonClosedForm α n p wStar) = Gpos 0 := by
    rw [condSibsonClosedForm_def, mul_inv_cancel_left₀ (sub_ne_zero.2 hα.ne'), ← hGpos0,
      Real.exp_log hG0_pos]
  have hF_d : HasDerivAt Fpos
      ((α - 1)⁻¹ *
        (Real.exp ((α - 1) * batchAlphaRegret α p pHatStar θTilde) /
          Real.exp ((α - 1) * condSibsonClosedForm α n p wStar) - 1)) 0 := by
    convert (hG_d.log hG0_pos.ne').const_mul (α - 1)⁻¹ using 1
    rw [hnum, hexp_reg, hexp_cf, div_sub_one hG0_pos.ne']
  exact hF_d.hasDerivWithinAt.congr hF_eq (hF_eq 0 ⟨le_rfl, zero_le_one⟩)

/-- **Derivative of $f_\alpha(t) = I_\alpha^{w_t}(\theta, Y \mid X^n)$ at $t = 0$**
(Eq. (68) in the proof of Theorem 4):
$$f'_\alpha(0) = \frac{1}{\alpha - 1} \left(
  \frac{\exp\left\{(\alpha - 1) R_\alpha(\hat{p}_\alpha^*, \tilde{\theta})\right\}}
       {\exp\left\{(\alpha - 1) I_\alpha^{w^*}(\theta, Y \mid X^n)\right\}} - 1\right).$$ -/
theorem hasDerivWithinAt_perturbedCondSibsonMutualInfo_zero {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar] (θTilde : Θ) :
    HasDerivWithinAt (perturbedCondSibsonMutualInfo α n p wStar θTilde)
      ((α - 1)⁻¹ *
        (Real.exp ((α - 1) *
            batchAlphaRegret α p (condAlphaNMLPredictor α n p wStar) θTilde) /
          Real.exp ((α - 1) * condSibsonMutualInfo α n p wStar) - 1))
      (Set.Icc 0 1) 0 := by
  have hdom : ∀ x y, iidBatchPMF n (p θTilde) x ≠ 0 → p θTilde y ≠ 0 →
      0 < priorAlphaJointWeight α n p wStar x y := fun x y _ _ ↦
    priorAlphaJointWeight_pos (zero_lt_one.trans hα) hp_meas hp_pos wStar x y
  have hd := hasDerivWithinAt_perturbedCondSibsonClosedForm_zero hα hp_meas wStar θTilde hdom
  rw [condSibsonClosedForm_def,
    ← condSibsonMutualInfo_eq_closedForm hα hp_meas hp_pos wStar] at hd
  have hcongr : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      perturbedCondSibsonMutualInfo α n p wStar θTilde s =
        perturbedCondSibsonClosedForm α n p wStar θTilde s := fun s hs ↦ by
    have _ := isProbabilityMeasure_perturbedPrior wStar θTilde hs.1 hs.2
    rw [perturbedCondSibsonMutualInfo_def, perturbedCondSibsonClosedForm_def,
      condSibsonClosedForm_def, condSibsonMutualInfo_eq_closedForm hα hp_meas hp_pos]
  exact hd.congr hcongr (hcongr 0 ⟨le_rfl, zero_le_one⟩)

/-- Moment-quotient form of $f'_\alpha(0)$ (Eq. (68)):
$$f'_\alpha(0) = \frac{1}{\alpha - 1} \left(
  \frac{\mathrm{batchAlphaMoment}\ \alpha\ p\ \hat{p}_\alpha^*\ \tilde{\theta}}
       {\sum_{x^n} S_\alpha(x^n)^\alpha} - 1\right).$$ -/
theorem hasDerivWithinAt_perturbedCondSibsonMutualInfo_zero_moment {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar] (θTilde : Θ) :
    HasDerivWithinAt (perturbedCondSibsonMutualInfo α n p wStar θTilde)
      ((α - 1)⁻¹ *
        (batchAlphaMoment α p (condAlphaNMLPredictor α n p wStar) θTilde /
          (∑ x : Fin n → X, (condSibsonPartition α n p wStar x) ^ α) - 1))
      (Set.Icc 0 1) 0 := by
  have hd := hasDerivWithinAt_perturbedCondSibsonMutualInfo_zero (n := n) hα hp_meas hp_pos
    wStar θTilde
  have hpHatStar : ∀ x y, 0 < (condAlphaNMLPredictor α n p wStar x y).toReal :=
    condAlphaNMLPredictor_toReal_pos (zero_lt_one.trans hα) hp_meas hp_pos wStar
  rwa [exp_mul_batchAlphaRegret hα p (condAlphaNMLPredictor α n p wStar) θTilde hpHatStar,
    exp_mul_condSibsonMutualInfo hα hp_meas hp_pos wStar] at hd

/-- Ratio-of-moments form of $f'_\alpha(0)$ (Eqs. (67)–(68)):
$$f'_\alpha(0) = \frac{\mathrm{batchAlphaMoment}\ \alpha\ p\ \hat{p}_\alpha^*\ \tilde{\theta} -
  \sum_{x^n} S_\alpha(x^n)^\alpha}{Z_\alpha(0)}.$$ -/
theorem hasDerivWithinAt_perturbedCondSibsonMutualInfo_zero_div_norm {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar] (θTilde : Θ) :
    HasDerivWithinAt (perturbedCondSibsonMutualInfo α n p wStar θTilde)
      ((Real.exp ((α - 1) *
          batchAlphaRegret α p (condAlphaNMLPredictor α n p wStar) θTilde) -
        Real.exp ((α - 1) * condSibsonMutualInfo α n p wStar)) /
        perturbedCondSibsonNorm α n p wStar θTilde 0)
      (Set.Icc 0 1) 0 := by
  have hd := hasDerivWithinAt_perturbedCondSibsonMutualInfo_zero (n := n) hα hp_meas hp_pos
    wStar θTilde
  convert hd using 1
  rw [perturbedCondSibsonNorm_zero]
  field_simp [sub_ne_zero.2 hα.ne', (Real.exp_pos _).ne']

/-- **Pointwise Kuhn–Tucker upper bound for batch $\alpha$-regret** (real-valued version under
strict positivity). -/
theorem batchAlphaRegret_condAlphaNMLPredictor_le_of_isMax {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condSibsonMutualInfo α n p w ≤ condSibsonMutualInfo α n p wStar)
    (θTilde : Θ) :
    batchAlphaRegret α p (condAlphaNMLPredictor α n p wStar) θTilde ≤
      condSibsonMutualInfo α n p wStar := by
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have hd := hasDerivWithinAt_perturbedCondSibsonMutualInfo_zero (n := n) hα hp_meas hp_pos
    wStar θTilde
  have hmax_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      perturbedCondSibsonMutualInfo α n p wStar θTilde t ≤
        perturbedCondSibsonMutualInfo α n p wStar θTilde 0 := by
    rintro t ⟨ht0, ht1⟩
    rw [perturbedCondSibsonMutualInfo_zero]
    exact hmax (perturbedPrior wStar θTilde t)
      (isProbabilityMeasure_perturbedPrior wStar θTilde ht0 ht1)
  have hnp := nonpos_of_hasDerivWithinAt_Icc_zero hd hmax_on
  have hquot_le :
      Real.exp ((α - 1) * batchAlphaRegret α p (condAlphaNMLPredictor α n p wStar) θTilde) /
        Real.exp ((α - 1) * condSibsonMutualInfo α n p wStar) - 1 ≤ 0 := by
    have hmul := mul_nonpos_of_nonneg_of_nonpos hα1.le hnp
    rwa [← mul_assoc, mul_inv_cancel₀ hα1.ne', one_mul] at hmul
  have hexp_le :
      Real.exp ((α - 1) * batchAlphaRegret α p (condAlphaNMLPredictor α n p wStar) θTilde) ≤
        Real.exp ((α - 1) * condSibsonMutualInfo α n p wStar) :=
    (div_le_one (Real.exp_pos _)).1 (by linarith)
  exact le_of_mul_le_mul_left (Real.exp_le_exp.1 hexp_le) hα1

/-- Real-valued attainment of maximal batch $\alpha$-regret under strict positivity. -/
theorem maxBatchAlphaRegret_condAlphaNMLPredictor_eq [Nonempty Θ] {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condSibsonMutualInfo α n p w ≤ condSibsonMutualInfo α n p wStar) :
    maxBatchAlphaRegret α p (condAlphaNMLPredictor α n p wStar) =
      condSibsonMutualInfo α n p wStar :=
  le_antisymm
    (ciSup_le (batchAlphaRegret_condAlphaNMLPredictor_le_of_isMax hα hp_meas hp_pos wStar hmax))
    (condSibsonMutualInfo_le_maxBatchAlphaRegret hα hp_meas hp_pos wStar
      (condAlphaNMLPredictor α n p wStar)
      (condAlphaNMLPredictor_toReal_pos (zero_lt_one.trans hα) hp_meas hp_pos wStar))

/-- **Pointwise Kuhn–Tucker upper bound for `batchAlphaRegretENN`** (second part of the proof of
Theorem 4, Eqs. (63)–(68), without strict-positivity assumptions):
If $w^*$ maximizes $I_\alpha^w(\theta, Y \mid X^n)$ over all prior probability distributions $w$
on $\Theta$ and assigns positive marginal batch probability $p_{w^*}(x^n) > 0$ on observable
training batches, then for every $\tilde{\theta} \in \Theta$,
$R_\alpha(\hat{p}_\alpha^*, \tilde{\theta}) \le I_\alpha^{w^*}(\theta, Y \mid X^n)$ in `ℝ≥0∞`. -/
theorem batchAlphaRegretENN_condAlphaNMLPredictor_le_of_isMax [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condSibsonMutualInfoENN α n p w ≤ condSibsonMutualInfoENN α n p wStar)
    (hbatch_pos : ∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x)
    (θTilde : Θ) :
    batchAlphaRegretENN α p (condAlphaNMLPredictor α n p wStar) θTilde ≤
      condSibsonMutualInfoENN α n p wStar := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have hdom := priorAlphaJointWeight_pos_of_isMax hα hp_meas wStar hmax hbatch_pos θTilde
  have hsupp : ∀ x y, iidBatchPMF n (p θTilde) x ≠ 0 → p θTilde y ≠ 0 →
      condAlphaNMLPredictor α n p wStar x y ≠ 0 := fun x y hx hy h0 ↦ by
    have hAy := hdom x y hx hy
    have hSx : 0 < condSibsonPartition α n p wStar x := by
      rw [condSibsonPartition_def]
      exact (Real.rpow_pos_of_pos hAy α⁻¹).trans_le (Finset.single_le_sum
        (fun y' _ ↦ Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p wStar x y') α⁻¹)
        (Finset.mem_univ y))
    have hpos : 0 < (condAlphaNMLPredictor α n p wStar x y).toReal := by
      rw [condAlphaNMLPredictor_toReal_of_pos α n p wStar x y hSx]
      exact div_pos (Real.rpow_pos_of_pos hAy α⁻¹) hSx
    simp [h0] at hpos
  have hd := hasDerivWithinAt_perturbedCondSibsonClosedForm_zero hα hp_meas wStar θTilde hdom
  have hmax_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      perturbedCondSibsonClosedForm α n p wStar θTilde t ≤
        perturbedCondSibsonClosedForm α n p wStar θTilde 0 := by
    rintro t ⟨ht0, ht1⟩
    have _ := isProbabilityMeasure_perturbedPrior wStar θTilde ht0 ht1
    rw [perturbedCondSibsonClosedForm_def, perturbedCondSibsonClosedForm_zero]
    exact condSibsonClosedForm_le_of_isMax_enn hα hp_meas wStar hmax
      (perturbedPrior wStar θTilde t)
  have hnp := nonpos_of_hasDerivWithinAt_Icc_zero hd hmax_on
  have hquot_le :
      Real.exp ((α - 1) * batchAlphaRegret α p (condAlphaNMLPredictor α n p wStar) θTilde) /
        Real.exp ((α - 1) * condSibsonClosedForm α n p wStar) - 1 ≤ 0 := by
    have hmul := mul_nonpos_of_nonneg_of_nonpos hα1.le hnp
    rwa [← mul_assoc, mul_inv_cancel₀ hα1.ne', one_mul] at hmul
  have hreg_le : batchAlphaRegret α p (condAlphaNMLPredictor α n p wStar) θTilde ≤
      condSibsonClosedForm α n p wStar :=
    le_of_mul_le_mul_left (Real.exp_le_exp.1 ((div_le_one (Real.exp_pos _)).1 (by linarith))) hα1
  rw [batchAlphaRegretENN_eq_ofReal_of_support hα p (condAlphaNMLPredictor α n p wStar) θTilde
      hsupp,
    condSibsonMutualInfoENN_eq_ofReal_condSibsonClosedForm hα hp_meas wStar]
  exact ENNReal.ofReal_le_ofReal hreg_le

/-- For a capacity-achieving prior $w^*$ with positive marginal probability on observable batches,
the maximal `ℝ≥0∞`-valued batch $\alpha$-regret of the conditional $\alpha$-NML predictor
$\hat{p}_\alpha^*$ equals $I_\alpha^{w^*}(\theta, Y \mid X^n)$ (Theorem 4, Eqs. (55)–(56)). -/
theorem maxBatchAlphaRegretENN_condAlphaNMLPredictor_eq [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condSibsonMutualInfoENN α n p w ≤ condSibsonMutualInfoENN α n p wStar)
    (hbatch_pos : ∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x) :
    maxBatchAlphaRegretENN α p (condAlphaNMLPredictor α n p wStar) =
      condSibsonMutualInfoENN α n p wStar := by
  refine le_antisymm ?_ ?_
  · rw [maxBatchAlphaRegretENN_def]
    exact iSup_le (batchAlphaRegretENN_condAlphaNMLPredictor_le_of_isMax hα hp_meas wStar hmax
      hbatch_pos)
  · exact condSibsonMutualInfoENN_le_maxBatchAlphaRegretENN hα p wStar
      (condAlphaNMLPredictor α n p wStar)

/-- **Theorem 4 (The Conditional $\alpha$-Regret-Capacity Theorem, Eqs. (54)–(57))**:
Let $X$ be a finite discrete alphabet, $\mathcal{P} = \{p_\theta : \theta \in \Theta\}$ a
measurable parametric class of distributions on $X$, $\alpha > 1$, and $w^*$ a prior probability
distribution on $\Theta$ achieving the maximal conditional Sibson mutual information
$I_\alpha^{w^*}(\theta, Y \mid X^n) = \sup_w I_\alpha^w(\theta, Y \mid X^n)$ (Eq. (54)) with
positive marginal batch probability $p_{w^*}(x^n) > 0$ on every observable training batch $x^n$.
Then:
1. The conditional $\alpha$-NML predictor
   $\hat{p}_\alpha^* = \mathrm{condAlphaNMLPredictor}\ \alpha\ n\ p\ w^*$
   (Eqs. (56)–(57)) achieves maximal batch $\alpha$-regret
   $\sup_{\theta \in \Theta} R_\alpha(\hat{p}_\alpha^*, \theta) =
   I_\alpha^{w^*}(\theta, Y \mid X^n)$;
2. For every conditional predictor $\hat{p} : X^n \to \mathrm{PMF}(X)$ (without positivity
   restrictions),
   $\sup_{\theta \in \Theta} R_\alpha(\hat{p}, \theta) \ge I_\alpha^{w^*}(\theta, Y \mid X^n)$;
3. The minimax batch $\alpha$-regret `minimaxBatchAlphaRegret n α p` over all conditional
   predictors equals $I_\alpha^{w^*}(\theta, Y \mid X^n)$ (Eq. (55)) and is achieved by
   $\hat{p}_\alpha^*$.

See `minimaxBatchAlphaRegret_eq_condSibsonMutualInfoENN` (`MinimaxDuality.lean`) for the
unconditional minimax equality Eq. (55) without `hbatch_pos`, and
`thm4_condAlphaNML_fails_without_hbatch_pos` (`BoundaryCounterexamples.lean`) for a
positive-capacity counterexample showing `hbatch_pos` is necessary for the Bayes-posterior
predictor optimality in Eqs. (56)–(57). -/
theorem alpha_regret_capacity [MeasurableSpace X] [MeasurableSingletonClass X]
    {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condSibsonMutualInfoENN α n p w ≤ condSibsonMutualInfoENN α n p wStar)
    (hbatch_pos : ∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x) :
    maxBatchAlphaRegretENN α p (condAlphaNMLPredictor α n p wStar) =
        condSibsonMutualInfoENN α n p wStar ∧
      (∀ pHat : (Fin n → X) → PMF X,
        condSibsonMutualInfoENN α n p wStar ≤ maxBatchAlphaRegretENN α p pHat) ∧
      minimaxBatchAlphaRegret n α p = condSibsonMutualInfoENN α n p wStar := by
  have h1 := maxBatchAlphaRegretENN_condAlphaNMLPredictor_eq hα hp_meas wStar hmax hbatch_pos
  have h2 : ∀ pHat : (Fin n → X) → PMF X,
      condSibsonMutualInfoENN α n p wStar ≤ maxBatchAlphaRegretENN α p pHat :=
    fun pHat ↦ condSibsonMutualInfoENN_le_maxBatchAlphaRegretENN hα p wStar pHat
  refine ⟨h1, h2, ?_⟩
  rw [minimaxBatchAlphaRegret_def]
  exact le_antisymm ((iInf_le _ (condAlphaNMLPredictor α n p wStar)).trans_eq h1) (le_iInf h2)

end AlphaRegretCapacityTheorem

end Papers.arxiv_2508_10282
