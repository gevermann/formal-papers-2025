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

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2508_10282.Defs
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section III (Part 1): Prior Marginals, Conditional Mixture Estimator, and Pythagorean Identity

This module formalizes the Bayesian mixture constructions and variational decomposition in
Section III of Marco Bondaschi and Michael Gastpar, *"The Conditional Regret-Capacity Theorem for
Batch Universal Prediction"* (`arXiv:2508.10282v1`):

* Prior batch marginal $p_w(x^n) = \int_\Theta w(\theta) p_\theta(x^n) d\theta$, joint batch-test
  marginal $p_w(x^n, y) = \int_\Theta w(\theta) p_\theta(x^n) p_\theta(y) d\theta$, posterior Bayes
  density $w(\theta \mid x^n) = \frac{w(\theta) p_\theta(x^n)}{\int_\Theta w(\theta')
  p_{\theta'}(x^n) d\theta'}$ (Eq. (11)), and posterior probability measure `posteriorMeasure`.
* Conditional mixture estimator $\hat{p}_w(y \mid x^n) = \int_\Theta w(\theta \mid x^n)
  p_\theta(y) d\theta$ (Eq. (10)) as a family of probability mass functions
  `(Fin n → X) → PMF X`.
* Canonical `ℝ≥0∞`-valued conditional mutual information `condMutualInfoENN`, its bridge to
  `InformationTheory.channelMutualInfo` on the posterior measure, its `ℝ`-valued counterpart
  `condMutualInfo`, and the exact Pythagorean decomposition and weak duality over all conditional
  predictors $\hat{p} : X^n \to \mathrm{PMF}(X)$ without artificial positivity restrictions
  (Eqs. (12)–(18)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2508_10282

variable {Θ X : Type*} [MeasurableSpace Θ]

/-! ### Boundedness and integrability helpers for parametric PMF families -/

section IntegrabilityHelpers

variable [Fintype X]

theorem measurable_iidBatchPMF_toReal {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (x : Fin n → X) :
    Measurable fun θ ↦ (iidBatchPMF n (p θ) x).toReal := by
  simp_rw [iidBatchPMF_toReal]
  exact Finset.measurable_prod Finset.univ fun i _ ↦ hp (x i)

omit [MeasurableSpace Θ] [Fintype X] in
private theorem abs_mul_log_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u * Real.log u| ≤ 1 := by
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · simp
  · have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hupos.le hu1
    have hinv : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hupos)
    rw [Real.log_inv] at hinv
    have hneg : -Real.log u ≤ u⁻¹ := by linarith
    have hmul : u * (-Real.log u) ≤ 1 := by
      calc u * (-Real.log u) ≤ u * u⁻¹ := mul_le_mul_of_nonneg_left hneg hupos.le
        _ = 1 := mul_inv_cancel₀ hupos.ne'
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hupos.le hlog_np)]
    linarith

theorem integrable_iidBatchPMF_toReal {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X) :
    Integrable (fun θ ↦ (iidBatchPMF n (p θ) x).toReal) w := by
  refine Integrable.of_bound (measurable_iidBatchPMF_toReal hp x).aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x)]
  exact iidBatchPMF_toReal_le_one n (p θ) x

theorem integrable_iidBatchPMF_mul_toReal {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X) (y : X) :
    Integrable (fun θ ↦ (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal) w := by
  refine Integrable.of_bound
    ((measurable_iidBatchPMF_toReal hp x).mul (hp y)).aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ ?_)
  have h1 : 0 ≤ (iidBatchPMF n (p θ) x).toReal := iidBatchPMF_toReal_nonneg n (p θ) x
  have h2 : (iidBatchPMF n (p θ) x).toReal ≤ 1 := iidBatchPMF_toReal_le_one n (p θ) x
  have h3 : 0 ≤ (p θ y).toReal := ENNReal.toReal_nonneg
  have h4 : (p θ y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((p θ).coe_le_one y)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h3)]
  nlinarith

theorem integrable_joint_mul_log_self {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X) (y : X) :
    Integrable (fun θ ↦
      (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal)) w := by
  have hm : Measurable fun θ ↦
      (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) :=
    (measurable_iidBatchPMF_toReal hp x).mul ((hp y).mul (hp y).log)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ ?_)
  have h1 : 0 ≤ (iidBatchPMF n (p θ) x).toReal := iidBatchPMF_toReal_nonneg n (p θ) x
  have h2 : (iidBatchPMF n (p θ) x).toReal ≤ 1 := iidBatchPMF_toReal_le_one n (p θ) x
  have h3 : 0 ≤ (p θ y).toReal := ENNReal.toReal_nonneg
  have h4 : (p θ y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((p θ).coe_le_one y)
  have h5 : |(p θ y).toReal * Real.log (p θ y).toReal| ≤ 1 := abs_mul_log_le_one h3 h4
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  nlinarith [abs_nonneg ((p θ y).toReal * Real.log (p θ y).toReal)]

theorem integrable_batchRegret {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] :
    Integrable (fun θ ↦ batchRegret p pHat θ) w := by
  simp_rw [batchRegret_def]
  refine integrable_finsetSum Finset.univ fun x _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum Finset.univ fun y _ ↦ ?_
  have hdecomp : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal *
      ((p θ y).toReal * Real.log ((p θ y).toReal / (pHat x y).toReal))) =
      fun θ ↦ (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) -
        Real.log (pHat x y).toReal * ((iidBatchPMF n (p θ) x).toReal * (p θ y).toReal) := by
    ext θ
    by_cases h0 : (p θ y).toReal = 0
    · simp [h0]
    · rw [Real.log_div h0 (hpHat x y).ne']
      ring
  rw [hdecomp]
  exact (integrable_joint_mul_log_self hp w x y).sub
    ((integrable_iidBatchPMF_mul_toReal hp w x y).const_mul _)

end IntegrabilityHelpers

/-! ### Prior marginals, posterior density Eq. (11), and conditional mixture estimator Eq. (10) -/

section ConditionalMixture

variable [Fintype X]

/-- Prior marginal probability of observing training batches $x^n \in X^n$:
$p_w(x^n) = \int_\Theta w(\theta) p_\theta(x^n) d\theta$ (denominator of Eq. (11)). -/
def priorBatchProb (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) : ℝ :=
  ∫ θ, (iidBatchPMF n (p θ) x).toReal ∂w

theorem priorBatchProb_def (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) :
    priorBatchProb n p w x = ∫ θ, (iidBatchPMF n (p θ) x).toReal ∂w := by
  rfl

/-- Prior joint marginal probability of observing training batches $x^n \in X^n$ and test batch
$y \in X$: $p_w(x^n, y) = \int_\Theta w(\theta) p_\theta(x^n) p_\theta(y) d\theta$. -/
def priorJointProb (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) (y : X) : ℝ :=
  ∫ θ, (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ∂w

theorem priorJointProb_def (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) (y : X) :
    priorJointProb n p w x y = ∫ θ, (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ∂w := by
  rfl

/-- Bayes posterior density ratio with respect to prior $w$ given training batches $x^n \in X^n$
(Eq. (11)):
$\frac{w(\theta \mid x^n)}{w(\theta)} = \frac{p_\theta(x^n)}{\int_\Theta w(\theta') p_{\theta'}(x^n)
  d\theta'}$. -/
def posteriorDensity (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) (θ : Θ) : ℝ :=
  (iidBatchPMF n (p θ) x).toReal / priorBatchProb n p w x

theorem posteriorDensity_def (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) (θ : Θ) :
    posteriorDensity n p w x θ = (iidBatchPMF n (p θ) x).toReal / priorBatchProb n p w x := by
  rfl

/-- Posterior measure $w(\cdot \mid x^n)$ on $\Theta$ conditioned on $x^n \in X^n$ (Eq. (11)). -/
def posteriorMeasure (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) : Measure Θ :=
  w.withDensity fun θ ↦ ENNReal.ofReal (posteriorDensity n p w x θ)

theorem priorBatchProb_nonneg (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) :
    0 ≤ priorBatchProb n p w x :=
  integral_nonneg fun θ ↦ iidBatchPMF_toReal_nonneg n (p θ) x

theorem priorJointProb_nonneg (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) (y : X) :
    0 ≤ priorJointProb n p w x y :=
  integral_nonneg fun θ ↦ mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x) ENNReal.toReal_nonneg

theorem sum_priorJointProb_eq_priorBatchProb {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X) :
    ∑ y : X, priorJointProb n p w x y = priorBatchProb n p w x := by
  dsimp [priorJointProb, priorBatchProb]
  rw [← integral_finsetSum Finset.univ fun y _ ↦ integrable_iidBatchPMF_mul_toReal hp w x y]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

theorem sum_priorBatchProb_eq_one {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    ∑ x : Fin n → X, priorBatchProb n p w x = 1 := by
  dsimp [priorBatchProb]
  rw [← integral_finsetSum Finset.univ fun x _ ↦ integrable_iidBatchPMF_toReal hp w x]
  have h1 : ∀ θ : Θ, ∑ x : Fin n → X, (iidBatchPMF n (p θ) x).toReal = 1 := fun θ ↦
    PMF.sum_toReal_eq_one (iidBatchPMF n (p θ))
  simp_rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]

theorem priorJointProb_pos {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] (x : Fin n → X) (y : X) :
    0 < priorJointProb n p w x y := by
  rw [priorJointProb, integral_pos_iff_support_of_nonneg
    (fun θ ↦ mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x) ENNReal.toReal_nonneg)
    (integrable_iidBatchPMF_mul_toReal hp_meas w x y)]
  have hsupp : Function.support (fun θ ↦ (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal) =
      Set.univ := by
    ext θ
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (mul_pos (iidBatchPMF_toReal_pos (hp_pos θ) x) (hp_pos θ y)).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

theorem priorBatchProb_pos {n : ℕ} {p : Θ → PMF X} [Nonempty X]
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] (x : Fin n → X) :
    0 < priorBatchProb n p w x := by
  obtain ⟨y₀⟩ := ‹Nonempty X›
  rw [← sum_priorJointProb_eq_priorBatchProb hp_meas w x]
  exact (priorJointProb_pos hp_meas hp_pos w x y₀).trans_le
    (Finset.single_le_sum (fun y _ ↦ priorJointProb_nonneg n p w x y) (Finset.mem_univ y₀))

theorem integral_posteriorDensity_mul_eq {n : ℕ} (p : Θ → PMF X) (w : Measure Θ)
    (x : Fin n → X) (y : X) :
    ∫ θ, posteriorDensity n p w x θ * (p θ y).toReal ∂w =
      priorJointProb n p w x y / priorBatchProb n p w x := by
  dsimp [posteriorDensity, priorJointProb]
  simp_rw [div_mul_eq_mul_div, div_eq_inv_mul]
  rw [integral_const_mul]

/-- When $p_w(x^n) > 0$, the posterior measure $w(\cdot \mid x^n)$ is a probability measure on
$\Theta$. -/
theorem isProbabilityMeasure_posteriorMeasure {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X)
    (hpos : 0 < priorBatchProb n p w x) :
    IsProbabilityMeasure (posteriorMeasure n p w x) := by
  constructor
  rw [posteriorMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_int := integrable_iidBatchPMF_toReal hp_meas w x
  have h_nn : ∀ θ, 0 ≤ posteriorDensity n p w x θ := fun θ ↦
    div_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x) hpos.le
  have hlint := ofReal_integral_eq_lintegral_ofReal (h_int.div_const (priorBatchProb n p w x))
    (Eventually.of_forall h_nn)
  dsimp [posteriorDensity] at hlint ⊢
  rw [← hlint, integral_div, ← priorBatchProb, div_self hpos.ne', ENNReal.ofReal_one]

/-- Conditional mixture weight $\hat{p}_w(y \mid x^n) = \int_\Theta w(\theta \mid x^n) p_\theta(y)
  d\theta$ (Eq. (10)), falling back to the uniform distribution on $X$ if the total joint weight
  vanishes. -/
def condMixtureWeight (n : ℕ) (p : Θ → PMF X) (w : Measure Θ)
    (x : Fin n → X) (y : X) : ℝ≥0∞ :=
  let S := ∑ y' : X, priorJointProb n p w x y'
  if 0 < S then
    ENNReal.ofReal (priorJointProb n p w x y / S)
  else
    (Fintype.card X : ℝ≥0∞)⁻¹

theorem sum_condMixtureWeight_eq_one [Nonempty X] (n : ℕ) (p : Θ → PMF X)
    (w : Measure Θ) (x : Fin n → X) :
    ∑ y : X, condMixtureWeight n p w x y = 1 := by
  dsimp [condMixtureWeight]
  split_ifs with hpos
  · rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      div_nonneg (priorJointProb_nonneg n p w x y) hpos.le,
      ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]

/-- **Conditional mixture estimator** (Eq. (10)):
$\hat{p}_w(y \mid x^n) = \int_\Theta w(\theta \mid x^n) p_\theta(y) d\theta$, packaged as a
family of probability mass functions `(Fin n → X) → PMF X`. -/
def condMixturePredictor [Nonempty X] (n : ℕ) (p : Θ → PMF X)
    (w : Measure Θ) (x : Fin n → X) : PMF X :=
  ⟨condMixtureWeight n p w x,
    sum_condMixtureWeight_eq_one n p w x ▸ hasSum_fintype _⟩

theorem condMixturePredictor_toReal_of_pos [Nonempty X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X) (y : X)
    (hpos : 0 < priorBatchProb n p w x) :
    (condMixturePredictor n p w x y).toReal =
      priorJointProb n p w x y / priorBatchProb n p w x := by
  change (condMixtureWeight n p w x y).toReal = _
  dsimp [condMixtureWeight]
  rw [sum_priorJointProb_eq_priorBatchProb hp w x, ite_eq_left_iff.2 fun h ↦ (h hpos).elim,
    ENNReal.toReal_ofReal (div_nonneg (priorJointProb_nonneg n p w x y) hpos.le)]

theorem condMixturePredictor_of_nonpos [Nonempty X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X) (y : X)
    (hnonpos : priorBatchProb n p w x ≤ 0) :
    condMixturePredictor n p w x y = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  change condMixtureWeight n p w x y = _
  dsimp [condMixtureWeight]
  rw [sum_priorJointProb_eq_priorBatchProb hp w x,
    ite_eq_right_iff.2 fun h ↦ (hnonpos.not_gt h).elim]

/-- Equation (10) in terms of the Bayes posterior density Eq. (11):
$\hat{p}_w(y \mid x^n) = \int_\Theta w(\theta \mid x^n) p_\theta(y) d\theta$. -/
theorem condMixturePredictor_toReal_eq_integral_posterior [Nonempty X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X) (y : X)
    (hpos : 0 < priorBatchProb n p w x) :
    (condMixturePredictor n p w x y).toReal =
      ∫ θ, posteriorDensity n p w x θ * (p θ y).toReal ∂w := by
  rw [condMixturePredictor_toReal_of_pos hp w x y hpos, integral_posteriorDensity_mul_eq]

theorem condMixturePredictor_toReal_pos [Nonempty X] {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] (x : Fin n → X) (y : X) :
    0 < (condMixturePredictor n p w x y).toReal := by
  have hbx : 0 < priorBatchProb n p w x := priorBatchProb_pos hp_meas hp_pos w x
  rw [condMixturePredictor_toReal_of_pos hp_meas w x y hbx]
  exact div_pos (priorJointProb_pos hp_meas hp_pos w x y) hbx

end ConditionalMixture

/-! ### Conditional mutual information $I_w(\theta; Y \mid X^n)$ and Pythagorean identity -/

section ConditionalMutualInfo

variable [Fintype X] [Nonempty X]

/-- **Conditional mutual information** $I_w(\theta; Y \mid X^n)$ when $\theta \sim w$ and
$(X^n, Y) \mid \theta \sim p_\theta^{\otimes n} \times p_\theta$ (Theorem 1, Eqs. (15)–(18)):
$I_w(\theta; Y \mid X^n) = \mathbb{E}_{\theta \sim w}[R(\hat{p}_w, \theta)]
  = \int_\Theta \sum_{x^n, y} p_\theta(x^n) p_\theta(y)
  \log \frac{p_\theta(y)}{\hat{p}_w(y \mid x^n)} dw(\theta)$. -/
def condMutualInfo (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) : ℝ :=
  ∫ θ, batchRegret p (condMixturePredictor n p w) θ ∂w

theorem condMutualInfo_def (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) :
    condMutualInfo n p w = ∫ θ, batchRegret p (condMixturePredictor n p w) θ ∂w := by
  rfl

omit [Nonempty X] in
/-- Expansion of expected batch regret $\mathbb{E}_{\theta \sim w}[R(\hat{p}, \theta)]$ for any
positive predictor $\hat{p}$ in terms of prior joint probabilities `priorJointProb`. -/
theorem integral_batchRegret_eq_sum {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] :
    (∫ θ, batchRegret p pHat θ ∂w) =
      ∑ x : Fin n → X, ∑ y : X,
        ((∫ θ, (iidBatchPMF n (p θ) x).toReal *
            ((p θ y).toReal * Real.log (p θ y).toReal) ∂w) -
          priorJointProb n p w x y * Real.log (pHat x y).toReal) := by
  simp_rw [batchRegret_def, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun x _ ↦
    integrable_finsetSum Finset.univ fun y _ ↦ by
      have hdecomp : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal *
          ((p θ y).toReal * Real.log ((p θ y).toReal / (pHat x y).toReal))) =
          fun θ ↦ (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) -
            Real.log (pHat x y).toReal * ((iidBatchPMF n (p θ) x).toReal * (p θ y).toReal) := by
        ext θ
        by_cases h0 : (p θ y).toReal = 0
        · simp [h0]
        · rw [Real.log_div h0 (hpHat x y).ne']; ring
      rw [hdecomp]
      exact (integrable_joint_mul_log_self hp w x y).sub
        ((integrable_iidBatchPMF_mul_toReal hp w x y).const_mul _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun y _ ↦ by
    have hdecomp : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal *
        ((p θ y).toReal * Real.log ((p θ y).toReal / (pHat x y).toReal))) =
        fun θ ↦ (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) -
          Real.log (pHat x y).toReal * ((iidBatchPMF n (p θ) x).toReal * (p θ y).toReal) := by
      ext θ
      by_cases h0 : (p θ y).toReal = 0
      · simp [h0]
      · rw [Real.log_div h0 (hpHat x y).ne']; ring
    rw [hdecomp]
    exact (integrable_joint_mul_log_self hp w x y).sub
      ((integrable_iidBatchPMF_mul_toReal hp w x y).const_mul _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hdecomp : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal *
      ((p θ y).toReal * Real.log ((p θ y).toReal / (pHat x y).toReal))) =
      fun θ ↦ (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) -
        ((iidBatchPMF n (p θ) x).toReal * (p θ y).toReal) * Real.log (pHat x y).toReal := by
    ext θ
    by_cases h0 : (p θ y).toReal = 0
    · simp [h0]
    · rw [Real.log_div h0 (hpHat x y).ne']; ring
  rw [hdecomp, integral_sub (integrable_joint_mul_log_self hp w x y)
    ((integrable_iidBatchPMF_mul_toReal hp w x y).mul_const _),
    integral_mul_const, priorJointProb]

/-- **Pythagorean / Variational Decomposition** (Eqs. (16)–(18) in the proof of Theorem 1):
For any prior $w$ with $p_w(x^n) > 0$ and any positive conditional predictor $\hat{p}$,
$\mathbb{E}_w[D_\theta(Y \Vert \hat{Y} \mid X^n)] =
  I_w(\theta; Y \mid X^n) + \sum_{x^n} p_w(x^n) D_{\mathrm{KL}}(\hat{p}_w(\cdot \mid x^n)
  \Vert \hat{p}(\cdot \mid x^n))$. -/
theorem integral_batchRegret_eq_condMutualInfo_add_klDiv {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w]
    (hjoint_pos : ∀ x y, 0 < priorJointProb n p w x y)
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    (∫ θ, batchRegret p pHat θ ∂w) =
      condMutualInfo n p w +
        ∑ x : Fin n → X, priorBatchProb n p w x *
          pmfKLDiv (condMixturePredictor n p w x) (pHat x) := by
  have hbatch_pos : ∀ x : Fin n → X, 0 < priorBatchProb n p w x := fun x ↦ by
    obtain ⟨y₀⟩ := ‹Nonempty X›
    rw [← sum_priorJointProb_eq_priorBatchProb hp_meas w x]
    exact (hjoint_pos x y₀).trans_le
      (Finset.single_le_sum (fun y _ ↦ priorJointProb_nonneg n p w x y) (Finset.mem_univ y₀))
  have hmix_pos : ∀ x y, 0 < (condMixturePredictor n p w x y).toReal := fun x y ↦ by
    rw [condMixturePredictor_toReal_of_pos hp_meas w x y (hbatch_pos x)]
    exact div_pos (hjoint_pos x y) (hbatch_pos x)
  rw [condMutualInfo_def,
    integral_batchRegret_eq_sum hp_meas pHat hpHat w,
    integral_batchRegret_eq_sum hp_meas (condMixturePredictor n p w) hmix_pos w,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmfKLDiv_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hmix_eq := condMixturePredictor_toReal_of_pos hp_meas w x y (hbatch_pos x)
  rw [hmix_eq, Real.log_div (div_pos (hjoint_pos x y) (hbatch_pos x)).ne' (hpHat x y).ne',
    ← hmix_eq]
  have hprod : priorBatchProb n p w x * (condMixturePredictor n p w x y).toReal =
      priorJointProb n p w x y := by
    rw [hmix_eq, mul_div_cancel₀ _ (hbatch_pos x).ne']
  calc
    (∫ θ, (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) ∂w) -
        priorJointProb n p w x y * Real.log (pHat x y).toReal
      = ((∫ θ, (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) ∂w) -
          priorJointProb n p w x y * Real.log (condMixturePredictor n p w x y).toReal) +
        priorJointProb n p w x y *
          (Real.log (condMixturePredictor n p w x y).toReal -
            Real.log (pHat x y).toReal) := by ring
    _ = ((∫ θ, (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) ∂w) -
          priorJointProb n p w x y * Real.log (condMixturePredictor n p w x y).toReal) +
        priorBatchProb n p w x * ((condMixturePredictor n p w x y).toReal *
          (Real.log (condMixturePredictor n p w x y).toReal -
            Real.log (pHat x y).toReal)) := by
      rw [← mul_assoc, hprod]

/-- **Variational optimality of the conditional mixture predictor** (Eq. (15) in the proof of
Theorem 1):
For every positive conditional predictor $\hat{p}$,
$I_w(\theta; Y \mid X^n) \le \mathbb{E}_{\theta \sim w}[R(\hat{p}, \theta)]$. -/
theorem condMutualInfo_le_integral_batchRegret {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w]
    (hjoint_pos : ∀ x y, 0 < priorJointProb n p w x y)
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    condMutualInfo n p w ≤ ∫ θ, batchRegret p pHat θ ∂w := by
  rw [integral_batchRegret_eq_condMutualInfo_add_klDiv hp_meas w hjoint_pos pHat hpHat]
  have hsum_nn : 0 ≤ ∑ x : Fin n → X, priorBatchProb n p w x *
      pmfKLDiv (condMixturePredictor n p w x) (pHat x) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (priorBatchProb_nonneg n p w x)
      (pmfKLDiv_nonneg _ _ fun y _ ↦ hpHat x y)
  linarith

/-- Non-negativity of conditional mutual information $I_w(\theta; Y \mid X^n) \ge 0$. -/
theorem condMutualInfo_nonneg {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    0 ≤ condMutualInfo n p w := by
  rw [condMutualInfo_def]
  exact integral_nonneg fun θ ↦
    batchRegret_nonneg p (condMixturePredictor n p w) θ fun x y _ _ ↦
      condMixturePredictor_toReal_pos hp_meas hp_pos w x y

/-! ### Canonical `ℝ≥0∞`-valued conditional mutual information, `channelMutualInfo` bridge,
and general Pythagorean identity without positivity assumptions -/

omit [Nonempty X] in
theorem ae_eq_zero_of_priorBatchProb_eq_zero {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X)
    (hx0 : priorBatchProb n p w x = 0) :
    ∀ᵐ θ ∂w, iidBatchPMF n (p θ) x = 0 := by
  have hae : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal) =ᵐ[w] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun θ ↦ iidBatchPMF_toReal_nonneg n (p θ) x)
      (integrable_iidBatchPMF_toReal hp w x)).1 hx0
  filter_upwards [hae] with θ hθ
  exact (ENNReal.toReal_eq_zero_iff _).1 hθ |>.resolve_right
    ((iidBatchPMF n (p θ)).apply_ne_top x)

omit [Nonempty X] in
theorem ae_eq_zero_of_priorJointProb_eq_zero {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X) (y : X)
    (hxy0 : priorJointProb n p w x y = 0) :
    ∀ᵐ θ ∂w, iidBatchPMF n (p θ) x = 0 ∨ p θ y = 0 := by
  have hae : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal) =ᵐ[w] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun θ ↦ mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x) ENNReal.toReal_nonneg)
      (integrable_iidBatchPMF_mul_toReal hp w x y)).1 hxy0
  filter_upwards [hae] with θ hθ
  rcases mul_eq_zero.1 hθ with hx | hy
  · exact Or.inl ((ENNReal.toReal_eq_zero_iff _).1 hx |>.resolve_right
      ((iidBatchPMF n (p θ)).apply_ne_top x))
  · exact Or.inr ((ENNReal.toReal_eq_zero_iff _).1 hy |>.resolve_right
      ((p θ).apply_ne_top y))

omit [Nonempty X] in
private theorem priorBatchProb_pos_of_priorJointProb_ne_zero {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] {x : Fin n → X} {y : X}
    (hxy : priorJointProb n p w x y ≠ 0) :
    0 < priorJointProb n p w x y ∧ 0 < priorBatchProb n p w x := by
  have hxy_pos : 0 < priorJointProb n p w x y :=
    lt_of_le_of_ne (priorJointProb_nonneg n p w x y) (Ne.symm hxy)
  have hbx_pos : 0 < priorBatchProb n p w x := by
    rw [← sum_priorJointProb_eq_priorBatchProb hp w x]
    exact hxy_pos.trans_le
      (Finset.single_le_sum (fun y' _ ↦ priorJointProb_nonneg n p w x y') (Finset.mem_univ y))
  exact ⟨hxy_pos, hbx_pos⟩

/-- Under any finite prior $w$, for $w$-almost every $\theta$, the conditional mixture predictor
$\hat{p}_w(\cdot \mid x^n)$ dominates $p_\theta$ on every training batch $x^n$ with
$p_\theta(x^n) > 0$. -/
theorem ae_condMixturePredictor_ne_zero {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] :
    ∀ᵐ θ ∂w, ∀ x y, iidBatchPMF n (p θ) x ≠ 0 → p θ y ≠ 0 →
      condMixturePredictor n p w x y ≠ 0 := by
  rw [ae_all_iff]
  intro x
  rw [ae_all_iff]
  intro y
  by_cases hxy : priorJointProb n p w x y = 0
  · filter_upwards [ae_eq_zero_of_priorJointProb_eq_zero hp w x y hxy] with θ hθ hx hy
    rcases hθ with hx0 | hy0
    · exact absurd hx0 hx
    · exact absurd hy0 hy
  · refine Eventually.of_forall fun θ _ _ ↦ ?_
    obtain ⟨hxy_pos, hbx_pos⟩ := priorBatchProb_pos_of_priorJointProb_ne_zero hp w hxy
    have hpos : 0 < (condMixturePredictor n p w x y).toReal := by
      rw [condMixturePredictor_toReal_of_pos hp w x y hbx_pos]
      exact div_pos hxy_pos hbx_pos
    intro h0
    simp [h0] at hpos

/-- For any measurable parametric family $p : \Theta \to \mathrm{PMF}(X)$ and any finite prior $w$,
the `ℝ`-valued conditional mutual information admits the exact finite-sum expansion
without any positivity hypothesis on $p$ or $w$. -/
theorem condMutualInfo_eq_sum {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] :
    condMutualInfo n p w =
      ∑ x : Fin n → X, ∑ y : X,
        ((∫ θ, (iidBatchPMF n (p θ) x).toReal *
            ((p θ y).toReal * Real.log (p θ y).toReal) ∂w) -
          priorJointProb n p w x y *
            Real.log (priorJointProb n p w x y / priorBatchProb n p w x)) := by
  have hterm_eq : ∀ x y,
      (fun θ ↦ (iidBatchPMF n (p θ) x).toReal *
        ((p θ y).toReal *
          Real.log ((p θ y).toReal / (condMixturePredictor n p w x y).toReal))) =ᵐ[w]
      fun θ ↦ (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) -
        ((iidBatchPMF n (p θ) x).toReal * (p θ y).toReal) *
          Real.log (priorJointProb n p w x y / priorBatchProb n p w x) := by
    intro x y
    by_cases hxy : priorJointProb n p w x y = 0
    · filter_upwards [ae_eq_zero_of_priorJointProb_eq_zero hp w x y hxy] with θ hθ
      rcases hθ with hx0 | hy0
      · simp [hx0]
      · simp [hy0]
    · obtain ⟨hxy_pos, hbx_pos⟩ := priorBatchProb_pos_of_priorJointProb_ne_zero hp w hxy
      refine Eventually.of_forall fun θ ↦ ?_
      dsimp only
      rw [condMixturePredictor_toReal_of_pos hp w x y hbx_pos]
      by_cases hy0 : (p θ y).toReal = 0
      · simp [hy0]
      · rw [Real.log_div hy0 (div_pos hxy_pos hbx_pos).ne']
        ring
  have hterm_int : ∀ x y,
      Integrable (fun θ ↦ (iidBatchPMF n (p θ) x).toReal *
        ((p θ y).toReal *
          Real.log ((p θ y).toReal / (condMixturePredictor n p w x y).toReal))) w := fun x y ↦
    ((integrable_joint_mul_log_self hp w x y).sub
      ((integrable_iidBatchPMF_mul_toReal hp w x y).mul_const _)).congr (hterm_eq x y).symm
  rw [condMutualInfo_def]
  simp_rw [batchRegret_def, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun x _ ↦
    integrable_finsetSum Finset.univ fun y _ ↦ hterm_int x y]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun y _ ↦ hterm_int x y]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_congr_ae (hterm_eq x y),
    integral_sub (integrable_joint_mul_log_self hp w x y)
      ((integrable_iidBatchPMF_mul_toReal hp w x y).mul_const _),
    integral_mul_const, priorJointProb]

/-- Integrability of $\theta \mapsto R(\hat{p}_w, \theta)$ with respect to any finite prior $w$,
without positivity assumptions on $p$. -/
theorem integrable_batchRegret_condMixturePredictor {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] :
    Integrable (fun θ ↦ batchRegret p (condMixturePredictor n p w) θ) w := by
  simp_rw [batchRegret_def, Finset.mul_sum]
  refine integrable_finsetSum Finset.univ fun x _ ↦
    integrable_finsetSum Finset.univ fun y _ ↦ ?_
  by_cases hxy : priorJointProb n p w x y = 0
  · refine (integrable_zero Θ ℝ w).congr ?_
    filter_upwards [ae_eq_zero_of_priorJointProb_eq_zero hp w x y hxy] with θ hθ
    rcases hθ with hx0 | hy0
    · simp [hx0]
    · simp [hy0]
  · obtain ⟨hxy_pos, hbx_pos⟩ := priorBatchProb_pos_of_priorJointProb_ne_zero hp w hxy
    have hmix_pos : 0 < (condMixturePredictor n p w x y).toReal := by
      rw [condMixturePredictor_toReal_of_pos hp w x y hbx_pos]
      exact div_pos hxy_pos hbx_pos
    have hdecomp : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal *
        ((p θ y).toReal *
          Real.log ((p θ y).toReal / (condMixturePredictor n p w x y).toReal))) =
        fun θ ↦ (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) -
          ((iidBatchPMF n (p θ) x).toReal * (p θ y).toReal) *
            Real.log (condMixturePredictor n p w x y).toReal := by
      ext θ
      by_cases hy0 : (p θ y).toReal = 0
      · simp [hy0]
      · rw [Real.log_div hy0 hmix_pos.ne']
        ring
    rw [hdecomp]
    exact (integrable_joint_mul_log_self hp w x y).sub
      ((integrable_iidBatchPMF_mul_toReal hp w x y).mul_const _)

/-- Non-negativity of `condMutualInfo n p w` for any measurable family $p$ and finite prior $w$,
without positivity assumptions. -/
theorem condMutualInfo_nonneg_of_measurable {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] :
    0 ≤ condMutualInfo n p w := by
  rw [condMutualInfo_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_condMixturePredictor_ne_zero hp w] with θ hθ
  refine batchRegret_nonneg p (condMixturePredictor n p w) θ fun x y hx hy ↦ ?_
  have hx' : iidBatchPMF n (p θ) x ≠ 0 := by
    intro h0
    simp [h0] at hx
  have hy' : p θ y ≠ 0 := by
    intro h0
    simp [h0] at hy
  exact ENNReal.toReal_pos (hθ x y hx' hy') ((condMixturePredictor n p w x).apply_ne_top y)

omit [Nonempty X] in
private theorem measurable_ofReal_posteriorDensity {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) (x : Fin n → X) :
    Measurable fun θ ↦ ENNReal.ofReal (posteriorDensity n p w x θ) :=
  ((measurable_iidBatchPMF_toReal hp x).div_const (priorBatchProb n p w x)).ennreal_ofReal

omit [Nonempty X] in
private theorem measurable_iidBatchPMF_mul_klDiv [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (q : PMF X) (x : Fin n → X) :
    Measurable fun θ ↦ iidBatchPMF n (p θ) x * klDiv (p θ).toMeasure q.toMeasure := by
  have h1 : Measurable fun θ ↦ iidBatchPMF n (p θ) x := by
    have hEq : (fun θ ↦ iidBatchPMF n (p θ) x) =
        fun θ ↦ ENNReal.ofReal (iidBatchPMF n (p θ) x).toReal := by
      ext θ
      exact (ENNReal.ofReal_toReal ((iidBatchPMF n (p θ)).apply_ne_top x)).symm
    rw [hEq]
    exact (measurable_iidBatchPMF_toReal hp x).ennreal_ofReal
  have h2 : Measurable fun θ ↦ klDiv (p θ).toMeasure q.toMeasure := by
    simpa [pmfKernel_apply] using
      ProbabilityTheory.Kernel.measurable_klDiv (pmfKernel p hp)
        (ProbabilityTheory.Kernel.const Θ q.toMeasure)
  exact h1.mul h2

/-- Pushforward of the posterior measure `posteriorMeasure n p w x` through the channel kernel
`pmfKernel p hp` equals the conditional mixture predictor `(condMixturePredictor n p w x).toMeasure`
whenever $p_w(x^n) > 0$. -/
theorem comp_posteriorMeasure_eq_condMixturePredictor [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X)
    (hpos : 0 < priorBatchProb n p w x) :
    (pmfKernel p hp) ∘ₘ (posteriorMeasure n p w x) =
      (condMixturePredictor n p w x).toMeasure := by
  have : IsProbabilityMeasure (posteriorMeasure n p w x) :=
    isProbabilityMeasure_posteriorMeasure hp w x hpos
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (pmfKernel p hp).aemeasurable,
    posteriorMeasure, lintegral_withDensity_eq_lintegral_mul _
      (measurable_ofReal_posteriorDensity hp w x)
      ((pmfKernel p hp).measurable_coe (measurableSet_singleton y))]
  simp_rw [pmfKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  have hmul : ∀ θ, ((fun θ ↦ ENNReal.ofReal (posteriorDensity n p w x θ)) *
      fun a ↦ p a y) θ = ENNReal.ofReal (posteriorDensity n p w x θ * (p θ y).toReal) := by
    intro θ
    have hnn : 0 ≤ posteriorDensity n p w x θ :=
      div_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x) hpos.le
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul hnn, ENNReal.ofReal_toReal ((p θ).apply_ne_top y)]
  simp_rw [hmul]
  have hint : Integrable (fun θ ↦ posteriorDensity n p w x θ * (p θ y).toReal) w := by
    have hEq : (fun θ ↦ posteriorDensity n p w x θ * (p θ y).toReal) =
        fun θ ↦ (priorBatchProb n p w x)⁻¹ *
          ((iidBatchPMF n (p θ) x).toReal * (p θ y).toReal) := by
      ext θ
      simp [posteriorDensity, div_eq_inv_mul, mul_assoc]
    rw [hEq]
    exact (integrable_iidBatchPMF_mul_toReal hp w x y).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun θ ↦
      mul_nonneg (div_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x) hpos.le)
        ENNReal.toReal_nonneg),
    integral_posteriorDensity_mul_eq,
    ← condMixturePredictor_toReal_of_pos hp w x y hpos,
    ENNReal.ofReal_toReal ((condMixturePredictor n p w x).apply_ne_top y)]

/-- **Canonical `ℝ≥0∞`-valued conditional mutual information** $I_w(\theta; Y \mid X^n)$:
$I_w(\theta; Y \mid X^n) = \int_\Theta R(\hat{p}_w, \theta)\,dw(\theta)$ computed in `ℝ≥0∞`
using `InformationTheory.klDiv`. -/
def condMutualInfoENN [MeasurableSpace X] [MeasurableSingletonClass X]
    (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) : ℝ≥0∞ :=
  ∫⁻ θ, batchRegretENN p (condMixturePredictor n p w) θ ∂w

theorem condMutualInfoENN_def [MeasurableSpace X] [MeasurableSingletonClass X]
    (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) :
    condMutualInfoENN n p w = ∫⁻ θ, batchRegretENN p (condMixturePredictor n p w) θ ∂w := by
  rfl

omit [Nonempty X] in
theorem measurable_batchRegretENN [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (pHat : (Fin n → X) → PMF X) :
    Measurable fun θ ↦ batchRegretENN p pHat θ := by
  simp_rw [batchRegretENN_eq_sum_klDiv]
  exact Finset.measurable_sum Finset.univ fun x _ ↦
    measurable_iidBatchPMF_mul_klDiv hp (pHat x) x

omit [Nonempty X] in
private theorem lintegral_iidBatchPMF_mul_klDiv_eq [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) (x : Fin n → X) (q : PMF X)
    (hbx_pos : 0 < priorBatchProb n p w x) :
    (∫⁻ θ, iidBatchPMF n (p θ) x * klDiv (p θ).toMeasure q.toMeasure ∂w) =
      ENNReal.ofReal (priorBatchProb n p w x) *
        ∫⁻ θ, klDiv (pmfKernel p hp θ) q.toMeasure ∂(posteriorMeasure n p w x) := by
  have hmeas_kl : Measurable fun θ ↦ klDiv (pmfKernel p hp θ) q.toMeasure :=
    ProbabilityTheory.Kernel.measurable_klDiv (pmfKernel p hp)
      (ProbabilityTheory.Kernel.const Θ q.toMeasure)
  rw [posteriorMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_posteriorDensity hp w x) hmeas_kl,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ ↦ ?_
  simp only [Pi.mul_apply, pmfKernel_apply, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul hbx_pos.le, posteriorDensity,
    mul_div_cancel₀ _ hbx_pos.ne',
    ENNReal.ofReal_toReal ((iidBatchPMF n (p θ)).apply_ne_top x)]

/-- Bridge between `condMutualInfoENN` and `InformationTheory.channelMutualInfo` applied to the
Bayes posterior `posteriorMeasure n p w x` and the channel `pmfKernel p hp`:
$I_w(\theta; Y \mid X^n) = \sum_{x^n} p_w(x^n) I_{\mathrm{posterior}(x^n)}(\theta; Y)$. -/
theorem condMutualInfoENN_eq_sum_channelMutualInfo [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] :
    condMutualInfoENN n p w =
      ∑ x : Fin n → X, ENNReal.ofReal (priorBatchProb n p w x) *
        channelMutualInfo (posteriorMeasure n p w x) (pmfKernel p hp) := by
  rw [condMutualInfoENN_def]
  simp_rw [batchRegretENN_eq_sum_klDiv]
  rw [lintegral_finsetSum Finset.univ fun x _ ↦
    measurable_iidBatchPMF_mul_klDiv hp (condMixturePredictor n p w x) x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hbx : priorBatchProb n p w x = 0
  · rw [hbx, ENNReal.ofReal_zero, zero_mul]
    have hae := ae_eq_zero_of_priorBatchProb_eq_zero hp w x hbx
    have hae0 : (fun θ ↦ iidBatchPMF n (p θ) x *
        klDiv (p θ).toMeasure (condMixturePredictor n p w x).toMeasure) =ᵐ[w] 0 :=
      hae.mono fun θ hθ ↦ by simp [hθ]
    rw [lintegral_congr_ae hae0]
    simp
  · have hbx_pos : 0 < priorBatchProb n p w x :=
      lt_of_le_of_ne (priorBatchProb_nonneg n p w x) (Ne.symm hbx)
    have : IsProbabilityMeasure (posteriorMeasure n p w x) :=
      isProbabilityMeasure_posteriorMeasure hp w x hbx_pos
    rw [lintegral_iidBatchPMF_mul_klDiv_eq hp w x (condMixturePredictor n p w x) hbx_pos,
      channelMutualInfo_eq_lintegral_klDiv,
      comp_posteriorMeasure_eq_condMixturePredictor hp w x hbx_pos]

/-- **Exact `ℝ≥0∞` Pythagorean / Variational Decomposition** (Eqs. (15)–(18)) holding for **every**
measurable parametric family $p : \Theta \to \mathrm{PMF}(X)$, **every** finite prior $w$, and
**every** conditional predictor $\hat{p} : X^n \to \mathrm{PMF}(X)$ without positivity
restrictions:
$$\int_\Theta R(\hat{p}, \theta)\,dw(\theta) = I_w(\theta; Y \mid X^n) +
  \sum_{x^n \in X^n} p_w(x^n)\,D_{\mathrm{KL}}(\hat{p}_w(\cdot \mid x^n) \Vert
    \hat{p}(\cdot \mid x^n)).$$ -/
theorem lintegral_batchRegretENN_eq_condMutualInfoENN_add_klDiv [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w]
    (pHat : (Fin n → X) → PMF X) :
    (∫⁻ θ, batchRegretENN p pHat θ ∂w) =
      condMutualInfoENN n p w +
        ∑ x : Fin n → X, ENNReal.ofReal (priorBatchProb n p w x) *
          klDiv (condMixturePredictor n p w x).toMeasure (pHat x).toMeasure := by
  rw [condMutualInfoENN_eq_sum_channelMutualInfo hp w, ← Finset.sum_add_distrib]
  simp_rw [batchRegretENN_eq_sum_klDiv]
  rw [lintegral_finsetSum Finset.univ fun x _ ↦
    measurable_iidBatchPMF_mul_klDiv hp (pHat x) x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hbx : priorBatchProb n p w x = 0
  · rw [hbx, ENNReal.ofReal_zero, zero_mul, zero_mul, add_zero]
    have hae := ae_eq_zero_of_priorBatchProb_eq_zero hp w x hbx
    have hae0 : (fun θ ↦ iidBatchPMF n (p θ) x *
        klDiv (p θ).toMeasure (pHat x).toMeasure) =ᵐ[w] 0 :=
      hae.mono fun θ hθ ↦ by simp [hθ]
    rw [lintegral_congr_ae hae0]
    simp
  · have hbx_pos : 0 < priorBatchProb n p w x :=
      lt_of_le_of_ne (priorBatchProb_nonneg n p w x) (Ne.symm hbx)
    have : IsProbabilityMeasure (posteriorMeasure n p w x) :=
      isProbabilityMeasure_posteriorMeasure hp w x hbx_pos
    rw [lintegral_iidBatchPMF_mul_klDiv_eq hp w x (pHat x) hbx_pos, ← mul_add,
      ← comp_posteriorMeasure_eq_condMixturePredictor hp w x hbx_pos,
      channelMutualInfo_add_klDiv_comp (posteriorMeasure n p w x) (pmfKernel p hp)
        (pHat x).toMeasure]

/-- **Variational optimality of the conditional mixture predictor** in `ℝ≥0∞` (Eq. (15)) over
**all** conditional predictors $\hat{p} : X^n \to \mathrm{PMF}(X)$. -/
theorem condMutualInfoENN_le_lintegral_batchRegretENN [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w]
    (pHat : (Fin n → X) → PMF X) :
    condMutualInfoENN n p w ≤ ∫⁻ θ, batchRegretENN p pHat θ ∂w := by
  rw [lintegral_batchRegretENN_eq_condMutualInfoENN_add_klDiv hp w pHat]
  exact le_self_add

/-- **Weak duality / minimax lower bound** (Eqs. (12)–(14) in Theorem 1's proof) in `ℝ≥0∞`,
holding for **every** measurable family $p : \Theta \to \mathrm{PMF}(X)$, **every** prior
probability measure $w$ on $\Theta$, and **every** conditional predictor
$\hat{p} : X^n \to \mathrm{PMF}(X)$:
$$I_w(\theta; Y \mid X^n) \le \sup_{\theta \in \Theta} R(\hat{p}, \theta).$$ -/
theorem condMutualInfoENN_le_maxBatchRegretENN [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w]
    (pHat : (Fin n → X) → PMF X) :
    condMutualInfoENN n p w ≤ maxBatchRegretENN p pHat := by
  refine (condMutualInfoENN_le_lintegral_batchRegretENN hp w pHat).trans ?_
  calc (∫⁻ θ, batchRegretENN p pHat θ ∂w)
      ≤ ∫⁻ _ : Θ, maxBatchRegretENN p pHat ∂w :=
        lintegral_mono fun θ ↦ by
          rw [maxBatchRegretENN_def]; exact le_iSup (fun θ' ↦ batchRegretENN p pHat θ') θ
    _ = maxBatchRegretENN p pHat := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Exact equality between the canonical `ℝ≥0∞`-valued conditional mutual information
`condMutualInfoENN` and `ENNReal.ofReal (condMutualInfo n p w)` for every measurable family $p$
and finite prior $w$. -/
theorem condMutualInfoENN_eq_ofReal_condMutualInfo [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] :
    condMutualInfoENN n p w = ENNReal.ofReal (condMutualInfo n p w) := by
  rw [condMutualInfoENN_def, condMutualInfo_def,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_batchRegret_condMixturePredictor hp w)
      (by
        filter_upwards [ae_condMixturePredictor_ne_zero hp w] with θ hθ
        refine batchRegret_nonneg p (condMixturePredictor n p w) θ fun x y hx hy ↦ ?_
        have hx' : iidBatchPMF n (p θ) x ≠ 0 := by intro h0; simp [h0] at hx
        have hy' : p θ y ≠ 0 := by intro h0; simp [h0] at hy
        exact ENNReal.toReal_pos (hθ x y hx' hy')
          ((condMixturePredictor n p w x).apply_ne_top y))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_condMixturePredictor_ne_zero hp w] with θ hθ
  exact batchRegretENN_eq_ofReal_batchRegret p (condMixturePredictor n p w) θ hθ

/-- Finiteness of `condMutualInfoENN n p w` for any measurable family $p$ and finite prior $w$. -/
theorem condMutualInfoENN_ne_top [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] :
    condMutualInfoENN n p w ≠ ⊤ := by
  rw [condMutualInfoENN_eq_ofReal_condMutualInfo hp w]
  exact ENNReal.ofReal_ne_top

end ConditionalMutualInfo

end Papers.arxiv_2508_10282
