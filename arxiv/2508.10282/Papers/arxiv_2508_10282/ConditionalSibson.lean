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

public import PaperLib.InformationTheory.Renyi.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2508_10282.BatchAlphaRegret

/-!
# Section V (Part 1b): Conditional Sibson Mutual Information (Definition 2) and Theorem 3

This module formalizes **Definition 2** and **Theorem 3** (Eqs. (50)–(53), `\label{eq:cond-sibson}`,
`\label{eq:cond-sibson2}`, `\label{eq:opt-alpha}`) of Marco Bondaschi and Michael Gastpar, *"The
Conditional Regret-Capacity Theorem for Batch Universal Prediction"* (`arXiv:2508.10282v1`):

* Real-valued `priorAlphaJointWeight`, `condSibsonPartition`, `condAlphaNMLPredictor`
  (Eqs. (52)–(53)), and `condRenyiDiv` / `condSibsonMutualInfo`.
* General **Definition 2** (`genCondSibsonMutualInfo`, Eq. (50)) on arbitrary measurable spaces
  `Θ, X, Y` via `InformationTheory.renyiDiv` over all Markov kernels `κHat : Kernel X Y`.
* Canonical `ℝ≥0∞`-valued `condRenyiDivENN` and `condSibsonMutualInfoENN` over **all** conditional
  predictors $\hat{p} : X^n \to \mathrm{PMF}(X)$, with **Theorem 3**
  (`condSibsonMutualInfoENN_eq_closedForm`,
  `condSibsonMutualInfoENN_eq_condRenyiDivENN_condAlphaNMLPredictor`), weak duality
  (`condSibsonMutualInfoENN_le_maxBatchAlphaRegretENN`), and exact measure-theoretic bridges
  (`condRenyiDivENN_eq_renyiDiv_compProd`, `genCondSibsonMutualInfo_eq_condSibsonMutualInfoENN`)
  identifying `condRenyiDivENN` and `condSibsonMutualInfoENN` with **Definition 2**
  (`genCondSibsonMutualInfo`) without strict-positivity assumptions.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2508_10282

variable {Θ X : Type*}

/-! ### Real-valued conditional Sibson quantities and $\alpha$-NML predictor (Eqs. (50)–(53)) -/

section ConditionalSibson

variable [MeasurableSpace Θ] [Fintype X]

theorem integrable_iidBatchPMF_mul_rpow {n : ℕ} {p : Θ → PMF X} {α : ℝ} (hα : 0 < α)
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (x : Fin n → X) (y : X) :
    Integrable (fun θ ↦ (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ^ α) w := by
  refine Integrable.of_bound
    ((measurable_iidBatchPMF_toReal hp x).mul ((hp y).pow_const α)).aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ ?_)
  have h1 := iidBatchPMF_toReal_nonneg n (p θ) x; have h2 := iidBatchPMF_toReal_le_one n (p θ) x
  have h5 : 0 ≤ (p θ y).toReal ^ α := Real.rpow_nonneg ENNReal.toReal_nonneg α
  have h6 : (p θ y).toReal ^ α ≤ 1 := (Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono ENNReal.one_ne_top ((p θ).coe_le_one y)) hα.le).trans_eq (Real.one_rpow α)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h5)]; nlinarith

omit [MeasurableSpace Θ] in
private theorem batchAlphaMoment_eq_double_sum {n : ℕ} {p : Θ → PMF X} {α : ℝ} (hα : 0 < α)
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    (fun θ ↦ batchAlphaMoment α p pHat θ) = fun θ ↦ ∑ x : Fin n → X, ∑ y : X,
      ((iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ^ α) * (pHat x y).toReal ^ (1 - α) := by
  ext θ; rw [batchAlphaMoment_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmfRenyiSum_eq_sum_rpow hα (p θ) (pHat x) (hpHat x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

theorem integrable_batchAlphaMoment {n : ℕ} {p : Θ → PMF X} {α : ℝ} (hα : 0 < α)
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (pHat : (Fin n → X) → PMF X)
    (hpHat : ∀ x y, 0 < (pHat x y).toReal) (w : Measure Θ) [IsFiniteMeasure w] :
    Integrable (fun θ ↦ batchAlphaMoment α p pHat θ) w := by
  rw [batchAlphaMoment_eq_double_sum hα pHat hpHat]
  exact integrable_finsetSum Finset.univ fun x _ ↦ integrable_finsetSum Finset.univ fun y _ ↦
    (integrable_iidBatchPMF_mul_rpow hα hp w x y).mul_const _

/-- Prior $\alpha$-tilted joint weight (inner integral of Eq. (51), `\label{eq:cond-sibson2}`):
$\int_\Theta w(\theta) p_\theta(x^n) p_\theta(y)^\alpha d\theta$. -/
@[expose] def priorAlphaJointWeight (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ)
    (x : Fin n → X) (y : X) : ℝ :=
  ∫ θ, (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ^ α ∂w

theorem priorAlphaJointWeight_def (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ)
    (x : Fin n → X) (y : X) : priorAlphaJointWeight α n p w x y =
      ∫ θ, (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ^ α ∂w := by rfl

theorem priorAlphaJointWeight_nonneg (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ)
    (x : Fin n → X) (y : X) : 0 ≤ priorAlphaJointWeight α n p w x y := by
  rw [priorAlphaJointWeight_def]; exact integral_nonneg fun θ ↦
    mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x) (Real.rpow_nonneg ENNReal.toReal_nonneg α)

theorem priorAlphaJointWeight_pos {α : ℝ} (hα : 0 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] (x : Fin n → X) (y : X) :
    0 < priorAlphaJointWeight α n p w x y := by
  rw [priorAlphaJointWeight_def, integral_pos_iff_support_of_nonneg
    (fun θ ↦ mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x)
      (Real.rpow_nonneg ENNReal.toReal_nonneg α))
    (integrable_iidBatchPMF_mul_rpow hα hp_meas w x y)]
  have hsupp : Function.support
      (fun θ ↦ (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ^ α) = Set.univ := by
    ext θ; simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (mul_pos (iidBatchPMF_toReal_pos (hp_pos θ) x)
      (Real.rpow_pos_of_pos (hp_pos θ y) α)).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Real-valued conditional Rényi divergence $D_\alpha(Y \Vert \hat{Y} \mid \theta, X^n)$ under
prior $\theta \sim w$ (objective in Definition 2, Eq. (50)). -/
@[expose] def condRenyiDiv (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ)
    (pHat : (Fin n → X) → PMF X) : ℝ :=
  (α - 1)⁻¹ * Real.log (∫ θ, batchAlphaMoment α p pHat θ ∂w)

theorem condRenyiDiv_def (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ)
    (pHat : (Fin n → X) → PMF X) :
    condRenyiDiv α n p w pHat = (α - 1)⁻¹ * Real.log (∫ θ, batchAlphaMoment α p pHat θ ∂w) := by
  rfl

/-- Expansion of the prior-averaged batch $\alpha$-moment in terms of `priorAlphaJointWeight`. -/
theorem integral_batchAlphaMoment_eq_sum {α : ℝ} (hα : 0 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (pHat : (Fin n → X) → PMF X)
    (hpHat : ∀ x y, 0 < (pHat x y).toReal) (w : Measure Θ) [IsFiniteMeasure w] :
    (∫ θ, batchAlphaMoment α p pHat θ ∂w) = ∑ x : Fin n → X, ∑ y : X,
      priorAlphaJointWeight α n p w x y * (pHat x y).toReal ^ (1 - α) := by
  rw [batchAlphaMoment_eq_double_sum hα pHat hpHat,
    integral_finsetSum Finset.univ fun x _ ↦ integrable_finsetSum Finset.univ fun y _ ↦
      (integrable_iidBatchPMF_mul_rpow hα hp_meas w x y).mul_const _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun y _ ↦
    (integrable_iidBatchPMF_mul_rpow hα hp_meas w x y).mul_const _]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [integral_mul_const, priorAlphaJointWeight_def]

/-- Real-valued conditional Sibson mutual information over strictly positive predictors
(restricted version of Eq. (50)); see `condSibsonMutualInfoENN` and `genCondSibsonMutualInfo`. -/
def condSibsonMutualInfo (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) : ℝ :=
  ⨅ (pHat : {q : (Fin n → X) → PMF X // ∀ x y, 0 < (q x y).toReal}), condRenyiDiv α n p w pHat.1

theorem condSibsonMutualInfo_def (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) :
    condSibsonMutualInfo α n p w =
      ⨅ (pHat : {q : (Fin n → X) → PMF X // ∀ x y, 0 < (q x y).toReal}),
        condRenyiDiv α n p w pHat.1 := by rfl

/-- Conditional Sibson partition sum for batch $x^n \in X^n$ (inner curly brace of Eq. (51)). -/
def condSibsonPartition (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) : ℝ :=
  ∑ y : X, (priorAlphaJointWeight α n p w x y) ^ α⁻¹

theorem condSibsonPartition_def (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) :
    condSibsonPartition α n p w x = ∑ y : X, (priorAlphaJointWeight α n p w x y) ^ α⁻¹ := by rfl

theorem condSibsonPartition_nonneg (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) :
    0 ≤ condSibsonPartition α n p w x := by
  rw [condSibsonPartition_def]
  exact Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p w x y) α⁻¹

theorem condSibsonPartition_pos [Nonempty X] {α : ℝ} (hα : 0 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] (x : Fin n → X) :
    0 < condSibsonPartition α n p w x := by
  obtain ⟨y₀⟩ := ‹Nonempty X›; rw [condSibsonPartition_def]
  exact (Real.rpow_pos_of_pos (priorAlphaJointWeight_pos hα hp_meas hp_pos w x y₀) α⁻¹).trans_le
    (Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p w x y)
      α⁻¹) (Finset.mem_univ y₀))

/-- Weight of the conditional $\alpha$-NML predictor $\hat{p}_\alpha(y \mid x^n)$ (Eq. (52),
`\label{eq:opt-alpha}`), falling back to uniform on $X$ if $S_\alpha(x^n) = 0$. -/
def condAlphaNMLWeight (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) (y : X) :
    ℝ≥0∞ :=
  let S := condSibsonPartition α n p w x
  if 0 < S then ENNReal.ofReal ((priorAlphaJointWeight α n p w x y) ^ α⁻¹ / S)
  else (Fintype.card X : ℝ≥0∞)⁻¹

theorem sum_condAlphaNMLWeight_eq_one [Nonempty X] (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ)
    (x : Fin n → X) : ∑ y : X, condAlphaNMLWeight α n p w x y = 1 := by
  dsimp [condAlphaNMLWeight]; split_ifs with hpos
  · rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      div_nonneg (Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p w x y) α⁻¹) hpos.le,
      ← Finset.sum_div, ← condSibsonPartition_def, div_self hpos.ne', ENNReal.ofReal_one]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

/-- **Conditional $\alpha$-NML predictor** $\hat{p}_\alpha(y \mid x^n)$ (Eq. (52)). -/
def condAlphaNMLPredictor [Nonempty X] (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ)
    (x : Fin n → X) : PMF X :=
  ⟨condAlphaNMLWeight α n p w x, sum_condAlphaNMLWeight_eq_one α n p w x ▸ hasSum_fintype _⟩

theorem condAlphaNMLPredictor_toReal_of_pos [Nonempty X] (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (w : Measure Θ) (x : Fin n → X) (y : X) (hpos : 0 < condSibsonPartition α n p w x) :
    (condAlphaNMLPredictor α n p w x y).toReal =
      (priorAlphaJointWeight α n p w x y) ^ α⁻¹ / condSibsonPartition α n p w x := by
  change (condAlphaNMLWeight α n p w x y).toReal = _; dsimp [condAlphaNMLWeight]
  rw [ite_eq_left_iff.2 fun h ↦ (h hpos).elim, ENNReal.toReal_ofReal
    (div_nonneg (Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p w x y) α⁻¹) hpos.le)]

theorem condAlphaNMLPredictor_toReal_of_nonpos [Nonempty X] (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (w : Measure Θ) (x : Fin n → X) (y : X) (hnonpos : condSibsonPartition α n p w x ≤ 0) :
    (condAlphaNMLPredictor α n p w x y).toReal = (Fintype.card X : ℝ)⁻¹ := by
  change (condAlphaNMLWeight α n p w x y).toReal = _; dsimp [condAlphaNMLWeight]
  rw [ite_eq_right_iff.2 fun h ↦ (hnonpos.not_gt h).elim,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem condAlphaNMLPredictor_toReal_pos [Nonempty X] {α : ℝ} (hα : 0 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (hp_pos : ∀ θ y, 0 < (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] (x : Fin n → X) (y : X) :
    0 < (condAlphaNMLPredictor α n p w x y).toReal := by
  have hS := condSibsonPartition_pos hα hp_meas hp_pos w x
  rw [condAlphaNMLPredictor_toReal_of_pos α n p w x y hS]
  exact div_pos (Real.rpow_pos_of_pos (priorAlphaJointWeight_pos hα hp_meas hp_pos w x y) α⁻¹) hS

theorem integral_posteriorDensity_mul_rpow_eq (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (w : Measure Θ) (x : Fin n → X) (y : X) :
    ∫ θ, posteriorDensity n p w x θ * (p θ y).toReal ^ α ∂w =
      priorAlphaJointWeight α n p w x y / priorBatchProb n p w x := by
  simp_rw [posteriorDensity_def, div_mul_eq_mul_div, div_eq_inv_mul]
  rw [integral_const_mul, priorAlphaJointWeight_def]

/-- **Posterior-density representation of the conditional $\alpha$-NML predictor**
(Eqs. (52)–(53), `\label{eq:opt-alpha}`). -/
theorem condAlphaNMLPredictor_toReal_eq_posterior [Nonempty X] (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (w : Measure Θ) (x : Fin n → X) (y : X) (hbatch : 0 < priorBatchProb n p w x)
    (hpart : 0 < condSibsonPartition α n p w x) :
    (condAlphaNMLPredictor α n p w x y).toReal =
      (∫ θ, posteriorDensity n p w x θ * (p θ y).toReal ^ α ∂w) ^ α⁻¹ /
        ∑ y' : X, (∫ θ, posteriorDensity n p w x θ * (p θ y').toReal ^ α ∂w) ^ α⁻¹ := by
  rw [condAlphaNMLPredictor_toReal_of_pos α n p w x y hpart]
  have hterm : ∀ y' : X, (∫ θ, posteriorDensity n p w x θ * (p θ y').toReal ^ α ∂w) ^ α⁻¹ =
      (priorAlphaJointWeight α n p w x y') ^ α⁻¹ * ((priorBatchProb n p w x) ^ α⁻¹)⁻¹ := fun y' ↦ by
    rw [integral_posteriorDensity_mul_rpow_eq,
      Real.div_rpow (priorAlphaJointWeight_nonneg α n p w x y') hbatch.le, div_eq_mul_inv]
  simp_rw [hterm]; rw [← Finset.sum_mul, ← condSibsonPartition_def]
  exact (mul_div_mul_right _ _ (inv_ne_zero (Real.rpow_pos_of_pos hbatch α⁻¹).ne')).symm

private theorem sum_priorAlphaJointWeight_filter_eq [Nonempty X] {α : ℝ} (hα : 0 < α) {n : ℕ}
    (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X) (hSpos : 0 < condSibsonPartition α n p w x)
    (q : PMF X) (hdom : ∀ y : X, q y = 0 → priorAlphaJointWeight α n p w x y = 0) :
    ∑ y ∈ Finset.univ.filter (fun y : X ↦ q y ≠ 0),
        priorAlphaJointWeight α n p w x y * (q y).toReal ^ (1 - α) =
      (condSibsonPartition α n p w x) ^ α *
        pmfRenyiSum α (condAlphaNMLPredictor α n p w x) q := by
  classical
  have hsupp : ∀ y : X, (condAlphaNMLPredictor α n p w x y).toReal ≠ 0 → 0 < (q y).toReal :=
    fun y hy ↦ by
      rw [condAlphaNMLPredictor_toReal_of_pos α n p w x y hSpos] at hy
      exact ENNReal.toReal_pos
        (fun h0 ↦ by simp [hdom y h0, Real.zero_rpow (inv_ne_zero hα.ne')] at hy)
        (q.apply_ne_top y)
  rw [pmfRenyiSum_eq_sum_rpow_of_support hα _ _ hsupp, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs with hne
  · rw [condAlphaNMLPredictor_toReal_of_pos α n p w x y hSpos,
      Real.div_rpow (Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p w x y) α⁻¹) hSpos.le,
      ← Real.rpow_mul (priorAlphaJointWeight_nonneg α n p w x y), inv_mul_cancel₀ hα.ne',
      Real.rpow_one, ← mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hSpos α).ne']
  · push Not at hne
    rw [condAlphaNMLPredictor_toReal_of_pos α n p w x y hSpos, hdom y hne,
      Real.zero_rpow (inv_ne_zero hα.ne'), zero_div, Real.zero_rpow hα.ne', zero_mul, mul_zero]

/-- **Pointwise Sibson–Pythagorean factoring identity** for a fixed training batch $x^n \in X^n$. -/
theorem sum_priorAlphaJointWeight_mul_rpow_eq [Nonempty X] {α : ℝ} (hα : 0 < α)
    (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) (x : Fin n → X)
    (hpart : 0 < condSibsonPartition α n p w x)
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ y : X, 0 < (pHat x y).toReal) :
    ∑ y : X, priorAlphaJointWeight α n p w x y * (pHat x y).toReal ^ (1 - α) =
      (condSibsonPartition α n p w x) ^ α *
        pmfRenyiSum α (condAlphaNMLPredictor α n p w x) (pHat x) := by
  classical
  have hne : ∀ y : X, pHat x y ≠ 0 := fun y h ↦ (hpHat y).ne' (by simp [h])
  simpa [Finset.filter_true_of_mem fun y _ ↦ hne y] using
    sum_priorAlphaJointWeight_filter_eq hα p w x hpart (pHat x) fun y h ↦ (hne y h).elim

theorem integral_batchAlphaMoment_condAlphaNMLPredictor [Nonempty X] {α : ℝ} (hα : 0 < α)
    {n : ℕ} {p : Θ → PMF X} (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal) (w : Measure Θ) [IsProbabilityMeasure w] :
    (∫ θ, batchAlphaMoment α p (condAlphaNMLPredictor α n p w) θ ∂w) =
      ∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α := by
  have hpred_pos := condAlphaNMLPredictor_toReal_pos (n := n) hα hp_meas hp_pos w
  rw [integral_batchAlphaMoment_eq_sum hα hp_meas (condAlphaNMLPredictor α n p w) hpred_pos w]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_priorAlphaJointWeight_mul_rpow_eq hα n p w x
    (condSibsonPartition_pos hα hp_meas hp_pos w x) (condAlphaNMLPredictor α n p w) (hpred_pos x),
    pmfRenyiSum_self, mul_one]

theorem condRenyiDiv_condAlphaNMLPredictor_eq [Nonempty X] {α : ℝ} (hα : 0 < α)
    {n : ℕ} {p : Θ → PMF X} (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal) (w : Measure Θ) [IsProbabilityMeasure w] :
    condRenyiDiv α n p w (condAlphaNMLPredictor α n p w) =
      (α - 1)⁻¹ * Real.log (∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α) := by
  rw [condRenyiDiv_def, integral_batchAlphaMoment_condAlphaNMLPredictor hα hp_meas hp_pos w]

theorem condRenyiDiv_condAlphaNMLPredictor_le [Nonempty X] {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X} (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal) (w : Measure Θ) [IsProbabilityMeasure w]
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    condRenyiDiv α n p w (condAlphaNMLPredictor α n p w) ≤ condRenyiDiv α n p w pHat := by
  have hα0 : 0 < α := zero_lt_one.trans hα; obtain ⟨y₀⟩ := ‹Nonempty X›
  rw [condRenyiDiv_condAlphaNMLPredictor_eq hα0 hp_meas hp_pos w, condRenyiDiv_def,
    integral_batchAlphaMoment_eq_sum hα0 hp_meas pHat hpHat w]
  have hsum_pos : 0 < ∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α :=
    (Real.rpow_pos_of_pos (condSibsonPartition_pos hα0 hp_meas hp_pos w (fun _ ↦ y₀)) α).trans_le
      (Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg (condSibsonPartition_nonneg α n p w x) α)
        (Finset.mem_univ _))
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hsum_pos (Finset.sum_le_sum fun x _ ↦ ?_))
    (inv_nonneg.2 (sub_nonneg.2 hα.le))
  have hpart := condSibsonPartition_pos hα0 hp_meas hp_pos w x
  rw [sum_priorAlphaJointWeight_mul_rpow_eq hα0 n p w x hpart pHat (hpHat x)]
  exact le_mul_of_one_le_right (Real.rpow_nonneg hpart.le α)
    (one_le_pmfRenyiSum hα (condAlphaNMLPredictor α n p w x) (pHat x) (hpHat x))

/-- Real-valued closed form for `condSibsonMutualInfo` under strict positivity. -/
theorem condSibsonMutualInfo_eq_closedForm [Nonempty X] {α : ℝ} (hα : 1 < α) {n : ℕ}
    {p : Θ → PMF X} (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal) (w : Measure Θ) [IsProbabilityMeasure w] :
    condSibsonMutualInfo α n p w =
      (α - 1)⁻¹ * Real.log (∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let qStar : {q : (Fin n → X) → PMF X // ∀ x y, 0 < (q x y).toReal} :=
    ⟨condAlphaNMLPredictor α n p w, condAlphaNMLPredictor_toReal_pos hα0 hp_meas hp_pos w⟩
  have h2 : ∀ pHat : {q : (Fin n → X) → PMF X // ∀ x y, 0 < (q x y).toReal},
      condRenyiDiv α n p w qStar.1 ≤ condRenyiDiv α n p w pHat.1 :=
    fun pHat ↦ condRenyiDiv_condAlphaNMLPredictor_le hα hp_meas hp_pos w pHat.1 pHat.2
  have : Nonempty {q : (Fin n → X) → PMF X // ∀ x y, 0 < (q x y).toReal} := ⟨qStar⟩
  rw [condSibsonMutualInfo_def,
    ← condRenyiDiv_condAlphaNMLPredictor_eq (n := n) hα0 hp_meas hp_pos w]
  exact le_antisymm (ciInf_le ⟨_, by rintro _ ⟨pHat, rfl⟩; exact h2 pHat⟩ qStar) (le_ciInf h2)

theorem condSibsonMutualInfo_eq_condRenyiDiv_condAlphaNMLPredictor [Nonempty X] {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X} (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (hp_pos : ∀ θ y, 0 < (p θ y).toReal) (w : Measure Θ) [IsProbabilityMeasure w] :
    condSibsonMutualInfo α n p w = condRenyiDiv α n p w (condAlphaNMLPredictor α n p w) := by
  rw [condSibsonMutualInfo_eq_closedForm hα hp_meas hp_pos w,
    condRenyiDiv_condAlphaNMLPredictor_eq (zero_lt_one.trans hα) hp_meas hp_pos w]

end ConditionalSibson

/-! ### General Definition 2 and canonical `ℝ≥0∞` Theorem 3 without positivity assumptions -/

section GeneralDefinition2

/-- **Definition 2 (General conditional Sibson mutual information, Eq. (50),
`\label{eq:cond-sibson}`)**: for arbitrary measurable spaces $\Theta, X, Y$, a joint distribution
$\mu_{\Theta, X}$ on $\Theta \times X$, and a conditional kernel $\kappa_Y : \Theta \times X
\rightsquigarrow Y$, $I_\alpha(\theta, Y \mid X) \triangleq \inf_{\hat{\kappa}}
D_\alpha(Y \Vert \hat{Y} \mid \theta, X)$ over all Markov kernels $\hat{\kappa} : X
\rightsquigarrow Y$ (implementing $(\theta, Y) - X - \hat{Y}$). -/
def genCondSibsonMutualInfo {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ≥0∞) (μΘX : Measure (Θ × X)) (κY : Kernel (Θ × X) Y) : ℝ≥0∞ :=
  ⨅ (κHat : Kernel X Y) (_ : IsMarkovKernel κHat),
    renyiDiv α (μΘX ⊗ₘ κY) (μΘX ⊗ₘ (κHat.comp (Kernel.deterministic Prod.snd measurable_snd)))

theorem genCondSibsonMutualInfo_def {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ≥0∞) (μΘX : Measure (Θ × X)) (κY : Kernel (Θ × X) Y) :
    genCondSibsonMutualInfo α μΘX κY = ⨅ (κHat : Kernel X Y) (_ : IsMarkovKernel κHat),
      renyiDiv α (μΘX ⊗ₘ κY)
        (μΘX ⊗ₘ (κHat.comp (Kernel.deterministic Prod.snd measurable_snd))) := by rfl

theorem genCondSibsonMutualInfo_le_of_isMarkovKernel {Θ X Y : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace Y] (α : ℝ≥0∞) (μΘX : Measure (Θ × X))
    (κY : Kernel (Θ × X) Y) (κHat : Kernel X Y) [hκ : IsMarkovKernel κHat] :
    genCondSibsonMutualInfo α μΘX κY ≤ renyiDiv α (μΘX ⊗ₘ κY)
      (μΘX ⊗ₘ (κHat.comp (Kernel.deterministic Prod.snd measurable_snd))) :=
  iInf₂_le κHat hκ

end GeneralDefinition2

section MeasurabilityHelpers

private theorem measurable_hellingerIntegral_pmf [MeasurableSpace Θ] [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : Θ → PMF X} {α : ℝ} (hα : 1 < α)
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (q : PMF X) :
    Measurable fun θ ↦ hellingerIntegral α (p θ).toMeasure q.toMeasure := by
  classical
  let _ := Fintype.ofFinite X; have hα0 : 0 < α := zero_lt_one.trans hα
  have heq : (fun θ ↦ hellingerIntegral α (p θ).toMeasure q.toMeasure) = fun θ ↦
      if ∀ y : X, q y = 0 → (p θ y).toReal = 0 then
        ∑ y ∈ Finset.univ.filter (fun y : X ↦ 0 < q y),
          ENNReal.ofReal ((p θ y).toReal ^ α) * q y ^ (1 - α)
      else ⊤ := by
    ext θ; rw [hellingerIntegral_fintype_of_one_lt _ hα]
    have hiff : (∀ y : X, q.toMeasure {y} = 0 → (p θ).toMeasure {y} = 0) ↔
        (∀ y : X, q y = 0 → (p θ y).toReal = 0) := forall_congr' fun y ↦ by
      simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        ENNReal.toReal_eq_zero_iff]
      exact ⟨fun h hq ↦ Or.inl (h hq), fun h hq ↦ (h hq).resolve_right ((p θ).apply_ne_top y)⟩
    by_cases h : ∀ y : X, q y = 0 → (p θ y).toReal = 0
    · have h' := hiff.2 h; split_ifs; refine Finset.sum_congr (by ext y; simp) fun y _ ↦ ?_
      simp [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le,
        ENNReal.ofReal_toReal ((p θ).apply_ne_top y)]
    · have h' := mt hiff.1 h; split_ifs; rfl
  rw [heq]
  have hset : MeasurableSet {θ : Θ | ∀ y : X, q y = 0 → (p θ y).toReal = 0} := by
    rw [show {θ : Θ | ∀ y : X, q y = 0 → (p θ y).toReal = 0} =
        ⋂ y : X, {θ : Θ | q y = 0 → (p θ y).toReal = 0} by ext θ; simp]
    refine MeasurableSet.iInter fun y ↦ ?_; by_cases hqy : q y = 0
    · rw [show {θ : Θ | q y = 0 → (p θ y).toReal = 0} = (fun θ ↦ (p θ y).toReal) ⁻¹' {0} by
        ext θ; simp [hqy]]; exact (hp y) (measurableSet_singleton (0 : ℝ))
    · simp [hqy]
  exact Measurable.ite hset (Finset.measurable_sum _ fun y _ ↦
    ((hp y).pow_const α).ennreal_ofReal.mul measurable_const) measurable_const

private theorem measurable_batch_mul_hellinger [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {p : Θ → PMF X} {α : ℝ} (hα : 1 < α)
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (x : Fin n → X) (q : PMF X) :
    Measurable fun θ ↦ iidBatchPMF n (p θ) x * hellingerIntegral α (p θ).toMeasure q.toMeasure := by
  have h1 : Measurable fun θ ↦ iidBatchPMF n (p θ) x := by
    rw [show (fun θ ↦ iidBatchPMF n (p θ) x) =
        fun θ ↦ ENNReal.ofReal (iidBatchPMF n (p θ) x).toReal from
      funext fun θ ↦ (ENNReal.ofReal_toReal ((iidBatchPMF n (p θ)).apply_ne_top x)).symm]
    exact (measurable_iidBatchPMF_toReal hp x).ennreal_ofReal
  exact h1.mul (measurable_hellingerIntegral_pmf hα hp q)

end MeasurabilityHelpers

section ConditionalSibsonENN

variable [MeasurableSpace Θ] [Fintype X]

/-- If `priorAlphaJointWeight α n p w x y = 0` for $\alpha > 0$, then $w$-almost surely either
$p_\theta(x^n) = 0$ or $p_\theta(y) = 0$. -/
theorem ae_eq_zero_of_priorAlphaJointWeight_eq_zero {α : ℝ} (hα : 0 < α) {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (w : Measure Θ) [IsFiniteMeasure w]
    (x : Fin n → X) (y : X) (hxy0 : priorAlphaJointWeight α n p w x y = 0) :
    ∀ᵐ θ ∂w, iidBatchPMF n (p θ) x = 0 ∨ p θ y = 0 := by
  have hae : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ^ α) =ᵐ[w] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun θ ↦ mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x)
      (Real.rpow_nonneg ENNReal.toReal_nonneg α))
      (integrable_iidBatchPMF_mul_rpow hα hp w x y)).1 hxy0
  filter_upwards [hae] with θ hθ
  rcases mul_eq_zero.1 hθ with hx | hy
  · exact Or.inl ((ENNReal.toReal_eq_zero_iff _).1 hx |>.resolve_right
      ((iidBatchPMF n (p θ)).apply_ne_top x))
  · exact Or.inr ((ENNReal.toReal_eq_zero_iff _).1
      ((Real.rpow_eq_zero ENNReal.toReal_nonneg hα.ne').1 hy) |>.resolve_right
      ((p θ).apply_ne_top y))

/-- For $\alpha > 0$ and any measurable family $p$, positivity of the prior batch probability
$p_w(x^n) > 0$ implies positivity of the Sibson partition sum $S_\alpha(x^n) > 0$. -/
theorem condSibsonPartition_pos_of_priorBatchProb_pos {α : ℝ} (hα : 0 < α) {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (w : Measure Θ) [IsFiniteMeasure w]
    {x : Fin n → X} (hbx : 0 < priorBatchProb n p w x) : 0 < condSibsonPartition α n p w x := by
  by_contra hle
  have hS0 := le_antisymm (not_lt.1 hle) (condSibsonPartition_nonneg α n p w x)
  rw [condSibsonPartition_def, Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p w x y) α⁻¹] at hS0
  have hae : ∀ᵐ θ ∂w, ∀ y : X, iidBatchPMF n (p θ) x = 0 ∨ p θ y = 0 :=
    ae_all_iff.2 fun y ↦ ae_eq_zero_of_priorAlphaJointWeight_eq_zero hα hp w x y
      ((Real.rpow_eq_zero (priorAlphaJointWeight_nonneg α n p w x y) (inv_ne_zero hα.ne')).1
        (hS0 y (Finset.mem_univ y)))
  have hx_ae : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal) =ᵐ[w] 0 := by
    filter_upwards [hae] with θ hθ; obtain ⟨y₀, hy₀⟩ := (p θ).support_nonempty
    simp [(hθ y₀).resolve_right (((p θ).mem_support_iff y₀).1 hy₀)]
  exact hbx.ne' (by rw [priorBatchProb_def, integral_congr_ae hx_ae]; simp)

/-- Positivity of $\sum_{x^n \in X^n} S_\alpha(x^n)^\alpha$ for any measurable family $p$ and
probability prior $w$ (without strict-positivity assumptions on $p$). -/
theorem sum_condSibsonPartition_rpow_pos_of_measurable {α : ℝ} (hα : 0 < α)
    {n : ℕ} {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    0 < ∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α := by
  have hsum1 := sum_priorBatchProb_eq_one (n := n) hp w
  have hex : ∃ x : Fin n → X, 0 < priorBatchProb n p w x := by
    by_contra hall; push Not at hall
    have h0 : ∑ x : Fin n → X, priorBatchProb n p w x = 0 :=
      Finset.sum_eq_zero fun x _ ↦ le_antisymm (hall x) (priorBatchProb_nonneg n p w x)
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  have hSx₀ := condSibsonPartition_pos_of_priorBatchProb_pos hα hp w hx₀
  exact (Real.rpow_pos_of_pos hSx₀ α).trans_le (Finset.single_le_sum
    (fun x _ ↦ Real.rpow_nonneg (condSibsonPartition_nonneg α n p w x) α) (Finset.mem_univ x₀))

section ENN

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Canonical `ℝ≥0∞`-valued batch conditional Rényi divergence**
$D_\alpha(Y \Vert \hat{Y} \mid \theta, X^n) \in [0, \infty]$ under prior $\theta \sim w$. -/
def condRenyiDivENN (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ)
    (pHat : (Fin n → X) → PMF X) : ℝ≥0∞ :=
  (((α - 1)⁻¹ : ℝ) * ENNReal.log (∫⁻ θ, batchAlphaMomentENN α p pHat θ ∂w)).toENNReal

theorem condRenyiDivENN_def (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ)
    (pHat : (Fin n → X) → PMF X) : condRenyiDivENN α n p w pHat =
      (((α - 1)⁻¹ : ℝ) * ENNReal.log (∫⁻ θ, batchAlphaMomentENN α p pHat θ ∂w)).toENNReal := by rfl

/-- **Canonical `ℝ≥0∞`-valued conditional Sibson mutual information** (Definition 2, Eq. (50))
over **all** conditional predictors $\hat{p} : X^n \to \mathrm{PMF}(X)$. -/
def condSibsonMutualInfoENN (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) : ℝ≥0∞ :=
  ⨅ pHat : (Fin n → X) → PMF X, condRenyiDivENN α n p w pHat

theorem condSibsonMutualInfoENN_def (α : ℝ) (n : ℕ) (p : Θ → PMF X) (w : Measure Θ) :
    condSibsonMutualInfoENN α n p w =
      ⨅ pHat : (Fin n → X) → PMF X, condRenyiDivENN α n p w pHat := by rfl

/-- Measurability of `θ ↦ batchAlphaMomentENN α p pHat θ` for any $\alpha > 1$, measurable
parametric family $p$, and arbitrary conditional predictor $\hat{p}$. -/
theorem measurable_batchAlphaMomentENN {n : ℕ} {p : Θ → PMF X} {α : ℝ} (hα : 1 < α)
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (pHat : (Fin n → X) → PMF X) :
    Measurable fun θ ↦ batchAlphaMomentENN α p pHat θ := by
  simp_rw [batchAlphaMomentENN_eq_sum_hellingerIntegral hα]
  exact Finset.measurable_sum Finset.univ fun x _ ↦ measurable_batch_mul_hellinger hα hp x (pHat x)

private theorem lintegral_term_eq_of_dom {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (w : Measure Θ) [IsFiniteMeasure w]
    (x : Fin n → X) (q : PMF X)
    (hdom : ∀ y : X, q y = 0 → priorAlphaJointWeight α n p w x y = 0) :
    (∫⁻ θ, iidBatchPMF n (p θ) x * hellingerIntegral α (p θ).toMeasure q.toMeasure ∂w) =
      ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y : X ↦ q y ≠ 0),
        priorAlphaJointWeight α n p w x y * (q y).toReal ^ (1 - α)) := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hae_zero : ∀ᵐ θ ∂w, ∀ y : X, q y = 0 → iidBatchPMF n (p θ) x = 0 ∨ p θ y = 0 := by
    rw [ae_all_iff]; intro y; by_cases hqy : q y = 0
    · filter_upwards [ae_eq_zero_of_priorAlphaJointWeight_eq_zero hα0 hp w x y (hdom y hqy)]
        with θ hθ _ using hθ
    · exact Eventually.of_forall fun _ h ↦ (hqy h).elim
  have hae_eq : (fun θ ↦ iidBatchPMF n (p θ) x * hellingerIntegral α (p θ).toMeasure q.toMeasure)
      =ᵐ[w] fun θ ↦ ∑ y ∈ Finset.univ.filter (fun y : X ↦ q y ≠ 0), ENNReal.ofReal
        (((iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ^ α) * (q y).toReal ^ (1 - α)) := by
    filter_upwards [hae_zero] with θ hθ; by_cases hx0 : iidBatchPMF n (p θ) x = 0
    · simp [hx0]
    · have hdom_θ : ∀ y : X, q.toMeasure {y} = 0 → (p θ).toMeasure {y} = 0 := fun y hy ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at hy ⊢
        exact (hθ y hy).resolve_left hx0
      rw [hellingerIntegral_fintype_of_one_lt _ hα]; split_ifs; rw [Finset.mul_sum]
      refine Finset.sum_congr (by ext y; simp [pos_iff_ne_zero]) fun y hy ↦ ?_
      have hqy_pos := ENNReal.toReal_pos (Finset.mem_filter.1 hy).2 (q.apply_ne_top y)
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        ENNReal.ofReal_mul (mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x)
          (Real.rpow_nonneg ENNReal.toReal_nonneg α)),
        ENNReal.ofReal_mul (iidBatchPMF_toReal_nonneg n (p θ) x),
        ENNReal.ofReal_toReal ((iidBatchPMF n (p θ)).apply_ne_top x),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le,
        ENNReal.ofReal_toReal ((p θ).apply_ne_top y),
        ← ENNReal.ofReal_rpow_of_pos hqy_pos, ENNReal.ofReal_toReal (q.apply_ne_top y), mul_assoc]
  rw [lintegral_congr_ae hae_eq, lintegral_finsetSum _ (fun y _ ↦ show Measurable (fun θ ↦
      ENNReal.ofReal (((iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ^ α) *
        (q y).toReal ^ (1 - α))) from
      (((measurable_iidBatchPMF_toReal hp x).mul ((hp y).pow_const α)).mul measurable_const)
        |>.ennreal_ofReal),
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (priorAlphaJointWeight_nonneg α n p w x y)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_iidBatchPMF_mul_rpow hα0 hp w x y).mul_const _)
    (Eventually.of_forall fun θ ↦ mul_nonneg (mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x)
      (Real.rpow_nonneg ENNReal.toReal_nonneg α)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
    integral_mul_const, priorAlphaJointWeight_def]

private theorem lintegral_term_eq_top_of_not_dom {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (w : Measure Θ)
    (x : Fin n → X) (q : PMF X) {y : X}
    (hpos : 0 < priorAlphaJointWeight α n p w x y) (hq0 : q y = 0) :
    (∫⁻ θ, iidBatchPMF n (p θ) x * hellingerIntegral α (p θ).toMeasure q.toMeasure ∂w) = ⊤ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let S : Set Θ := {θ | (iidBatchPMF n (p θ) x).toReal ≠ 0 ∧ (p θ y).toReal ≠ 0}
  have hS_meas : MeasurableSet S :=
    ((measurable_iidBatchPMF_toReal hp x) (measurableSet_singleton (0 : ℝ))).compl.inter
      ((hp y) (measurableSet_singleton (0 : ℝ))).compl
  have hwS : w S ≠ 0 := fun h0 ↦ by
    have hae : ∀ᵐ θ ∂w, θ ∉ S := by rwa [ae_iff, show {a | ¬a ∉ S} = S by ext; simp]
    have hae0 : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal ^ α) =ᵐ[w] 0 := by
      filter_upwards [hae] with θ hθ; by_cases hx : (iidBatchPMF n (p θ) x).toReal = 0
      · simp only [Pi.zero_apply, hx, zero_mul]
      · have hy : (p θ y).toReal = 0 := by by_contra hne; exact hθ ⟨hx, hne⟩
        simp only [Pi.zero_apply, hy, Real.zero_rpow hα0.ne', mul_zero]
    exact hpos.ne' (by rw [priorAlphaJointWeight_def, integral_congr_ae hae0]; simp)
  have htop_S : ∀ θ ∈ S, iidBatchPMF n (p θ) x *
      hellingerIntegral α (p θ).toMeasure q.toMeasure = ⊤ := fun θ hθ ↦ by
    have hhell : hellingerIntegral α (p θ).toMeasure q.toMeasure = ⊤ := by
      rw [hellingerIntegral_fintype_of_one_lt _ hα]; split_ifs with hall
      · have h0 : p θ y = 0 := by
          simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] using
            hall y (by simp [hq0])
        exact (hθ.2 (by simp [h0])).elim
      · rfl
    rw [hhell, ENNReal.mul_top (fun h ↦ hθ.1 (by simp [h]))]
  exact eq_top_iff.2 <| calc (⊤ : ℝ≥0∞) = ⊤ * w S := (ENNReal.top_mul hwS).symm
    _ = ∫⁻ _ in S, (⊤ : ℝ≥0∞) ∂w := (setLIntegral_const S ⊤).symm
    _ = ∫⁻ θ in S, iidBatchPMF n (p θ) x * hellingerIntegral α (p θ).toMeasure q.toMeasure ∂w :=
        setLIntegral_congr_fun hS_meas fun θ hθ ↦ (htop_S θ hθ).symm
    _ ≤ ∫⁻ θ, iidBatchPMF n (p θ) x * hellingerIntegral α (p θ).toMeasure q.toMeasure ∂w :=
        setLIntegral_le_lintegral S _

/-- Exact evaluation of the prior-averaged `batchAlphaMomentENN` at the conditional $\alpha$-NML
predictor $\hat{p}_\alpha$, holding without strict-positivity assumptions on $p$. -/
theorem lintegral_batchAlphaMomentENN_condAlphaNMLPredictor [Nonempty X] {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] :
    (∫⁻ θ, batchAlphaMomentENN α p (condAlphaNMLPredictor α n p w) θ ∂w) =
      ENNReal.ofReal (∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α) := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  simp_rw [batchAlphaMomentENN_eq_sum_hellingerIntegral hα]
  rw [lintegral_finsetSum Finset.univ fun x _ ↦
      measurable_batch_mul_hellinger hα hp x (condAlphaNMLPredictor α n p w x),
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      Real.rpow_nonneg (condSibsonPartition_nonneg α n p w x) α]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdom : ∀ y : X, condAlphaNMLPredictor α n p w x y = 0 →
      priorAlphaJointWeight α n p w x y = 0 := fun y hy ↦ by
    by_contra hne
    have hpos := lt_of_le_of_ne (priorAlphaJointWeight_nonneg α n p w x y) (Ne.symm hne)
    have hS : 0 < condSibsonPartition α n p w x := by
      rw [condSibsonPartition_def]
      exact (Real.rpow_pos_of_pos hpos α⁻¹).trans_le (Finset.single_le_sum (fun y' _ ↦
        Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p w x y') α⁻¹) (Finset.mem_univ y))
    have hqpos := div_pos (Real.rpow_pos_of_pos hpos α⁻¹) hS
    rw [← condAlphaNMLPredictor_toReal_of_pos α n p w x y hS, hy] at hqpos; simp at hqpos
  rw [lintegral_term_eq_of_dom hα hp w x (condAlphaNMLPredictor α n p w x) hdom]; congr 1
  by_cases hS : condSibsonPartition α n p w x = 0
  · rw [hS, Real.zero_rpow hα0.ne']
    rw [condSibsonPartition_def, Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p w x y) α⁻¹] at hS
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hw0 := (Real.rpow_eq_zero (priorAlphaJointWeight_nonneg α n p w x y)
        (inv_ne_zero hα0.ne')).1 (hS y (Finset.mem_univ y)); simp [hw0]
  · have hSpos := lt_of_le_of_ne (condSibsonPartition_nonneg α n p w x) (Ne.symm hS)
    rw [sum_priorAlphaJointWeight_filter_eq hα0 p w x hSpos (condAlphaNMLPredictor α n p w x) hdom,
      pmfRenyiSum_self, mul_one]

/-- For $\alpha > 1$, any measurable family $p$, and any probability prior $w$,
$1 \le \sum_{x^n \in X^n} S_\alpha(x^n)^\alpha$. -/
theorem one_le_sum_condSibsonPartition_rpow [Nonempty X] {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    1 ≤ ∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α := by
  have h1 : (1 : ℝ≥0∞) ≤
      ENNReal.ofReal (∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α) := by
    rw [← lintegral_batchAlphaMomentENN_condAlphaNMLPredictor hα hp w]
    exact (by rw [lintegral_const, measure_univ, one_mul] : (1 : ℝ≥0∞) = ∫⁻ _ : Θ, 1 ∂w).trans_le
      (lintegral_mono fun θ ↦ one_le_batchAlphaMomentENN hα p _ θ)
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun x _ ↦
    Real.rpow_nonneg (condSibsonPartition_nonneg α n p w x) α)] at h1

/-- Variational lower bound on `∫⁻ θ, batchAlphaMomentENN α p pHat θ ∂w` over **all** conditional
predictors $\hat{p} : X^n \to \mathrm{PMF}(X)$ without positivity assumptions. -/
theorem lintegral_batchAlphaMomentENN_condAlphaNMLPredictor_le [Nonempty X] {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] (pHat : (Fin n → X) → PMF X) :
    (∫⁻ θ, batchAlphaMomentENN α p (condAlphaNMLPredictor α n p w) θ ∂w) ≤
      ∫⁻ θ, batchAlphaMomentENN α p pHat θ ∂w := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [lintegral_batchAlphaMomentENN_condAlphaNMLPredictor hα hp w, ENNReal.ofReal_sum_of_nonneg
    fun x _ ↦ Real.rpow_nonneg (condSibsonPartition_nonneg α n p w x) α]
  simp_rw [batchAlphaMomentENN_eq_sum_hellingerIntegral hα]
  rw [lintegral_finsetSum Finset.univ fun x _ ↦ measurable_batch_mul_hellinger hα hp x (pHat x)]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hdom : ∀ y : X, pHat x y = 0 → priorAlphaJointWeight α n p w x y = 0
  · rw [lintegral_term_eq_of_dom hα hp w x (pHat x) hdom]; refine ENNReal.ofReal_le_ofReal ?_
    by_cases hS : condSibsonPartition α n p w x = 0
    · rw [hS, Real.zero_rpow hα0.ne']; exact Finset.sum_nonneg fun y _ ↦
        mul_nonneg (priorAlphaJointWeight_nonneg α n p w x y)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    · have hSpos := lt_of_le_of_ne (condSibsonPartition_nonneg α n p w x) (Ne.symm hS)
      have hsupp : ∀ y : X, (condAlphaNMLPredictor α n p w x y).toReal ≠ 0 →
          0 < (pHat x y).toReal := fun y hy ↦ by
        rw [condAlphaNMLPredictor_toReal_of_pos α n p w x y hSpos] at hy
        exact ENNReal.toReal_pos (fun h0 ↦ by
          simp [hdom y h0, Real.zero_rpow (inv_ne_zero hα0.ne')] at hy) ((pHat x).apply_ne_top y)
      rw [sum_priorAlphaJointWeight_filter_eq hα0 p w x hSpos (pHat x) hdom]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hSpos.le α)
        (one_le_pmfRenyiSum_of_support hα _ _ hsupp)
  · push Not at hdom; rcases hdom with ⟨y, hqy0, hwne⟩
    have hpos := lt_of_le_of_ne (priorAlphaJointWeight_nonneg α n p w x y) (Ne.symm hwne)
    rw [lintegral_term_eq_top_of_not_dom hα hp w x (pHat x) hpos hqy0]; exact le_top

/-- Evaluation of `condRenyiDivENN` at `condAlphaNMLPredictor` without positivity assumptions. -/
theorem condRenyiDivENN_condAlphaNMLPredictor_eq [Nonempty X] {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    condRenyiDivENN α n p w (condAlphaNMLPredictor α n p w) = ENNReal.ofReal
      ((α - 1)⁻¹ * Real.log (∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α)) := by
  rw [condRenyiDivENN_def, lintegral_batchAlphaMomentENN_condAlphaNMLPredictor hα hp w,
    ENNReal.log_ofReal_of_pos (sum_condSibsonPartition_rpow_pos_of_measurable
      (zero_lt_one.trans hα) hp w), ← EReal.coe_mul, EReal.real_coe_toENNReal]

/-- **Theorem 3 (Closed-form conditional Sibson mutual information in `ℝ≥0∞`, Eqs. (51)–(53),
`\label{eq:cond-sibson2}`, `\label{eq:opt-alpha}`)** over **all** conditional predictors
$\hat{p} : X^n \to \mathrm{PMF}(X)$ without strict-positivity assumptions. -/
theorem condSibsonMutualInfoENN_eq_closedForm [Nonempty X] {α : ℝ} (hα : 1 < α) {n : ℕ}
    {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    condSibsonMutualInfoENN α n p w = ENNReal.ofReal
      ((α - 1)⁻¹ * Real.log (∑ x : Fin n → X, (condSibsonPartition α n p w x) ^ α)) := by
  rw [← condRenyiDivENN_condAlphaNMLPredictor_eq hα hp w, condSibsonMutualInfoENN_def]
  refine le_antisymm (iInf_le _ (condAlphaNMLPredictor α n p w)) (le_iInf fun pHat ↦ ?_)
  rw [condRenyiDivENN_def, condRenyiDivENN_def]
  exact EReal.toENNReal_le_toENNReal (mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (lintegral_batchAlphaMomentENN_condAlphaNMLPredictor_le hα hp w pHat))
    (EReal.coe_nonneg.2 (inv_nonneg.2 (sub_nonneg.2 hα.le))))

/-- Attainment of `condSibsonMutualInfoENN` by `condAlphaNMLPredictor` (Theorem 3, Eq. (52)). -/
theorem condSibsonMutualInfoENN_eq_condRenyiDivENN_condAlphaNMLPredictor [Nonempty X] {α : ℝ}
    (hα : 1 < α) {n : ℕ} {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    condSibsonMutualInfoENN α n p w = condRenyiDivENN α n p w (condAlphaNMLPredictor α n p w) := by
  rw [condSibsonMutualInfoENN_eq_closedForm hα hp w,
    condRenyiDivENN_condAlphaNMLPredictor_eq hα hp w]

/-- Variational lower bound for **every** predictor $\hat{p} : X^n \to \mathrm{PMF}(X)$. -/
theorem condSibsonMutualInfoENN_le_condRenyiDivENN (α : ℝ) (n : ℕ) (p : Θ → PMF X)
    (w : Measure Θ) (pHat : (Fin n → X) → PMF X) :
    condSibsonMutualInfoENN α n p w ≤ condRenyiDivENN α n p w pHat := iInf_le _ pHat

/-- Finiteness of `condSibsonMutualInfoENN α n p w` for $\alpha > 1$ and measurable $p$. -/
theorem condSibsonMutualInfoENN_ne_top [Nonempty X] {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (w : Measure Θ) [IsProbabilityMeasure w] :
    condSibsonMutualInfoENN α n p w ≠ ⊤ := by
  rw [condSibsonMutualInfoENN_eq_closedForm hα hp w]; exact ENNReal.ofReal_ne_top

/-- **Weak duality / minimax lower bound in `ℝ≥0∞`** (Eqs. (58)–(62)) for **every** family $p$,
probability prior $w$, and conditional predictor $\hat{p} : X^n \to \mathrm{PMF}(X)$. -/
theorem condSibsonMutualInfoENN_le_maxBatchAlphaRegretENN {α : ℝ} (hα : 1 < α) {n : ℕ}
    (p : Θ → PMF X) (w : Measure Θ) [IsProbabilityMeasure w] (pHat : (Fin n → X) → PMF X) :
    condSibsonMutualInfoENN α n p w ≤ maxBatchAlphaRegretENN α p pHat := by
  refine (condSibsonMutualInfoENN_le_condRenyiDivENN α n p w pHat).trans ?_
  set M := maxBatchAlphaRegretENN α p pHat with hM_def
  rcases eq_or_ne M ⊤ with hM | hM
  · rw [hM]; exact le_top
  · have hα0 : 0 < α := zero_lt_one.trans hα
    have hα0' : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα0).ne'
    have hα1' : ENNReal.ofReal α ≠ 1 := fun h ↦
      hα.ne' (by simpa [hα0.le] using congrArg ENNReal.toReal h)
    have hmom_le : ∀ θ : Θ, batchAlphaMomentENN α p pHat θ ≤
        EReal.exp (((α - 1 : ℝ) : EReal) * (M : EReal)) := fun θ ↦ by
      have hexp := exp_mul_renyiDiv (μ := (iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
        (ν := (iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat) hα0' hα1' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hα0.le, ← batchAlphaRegretENN_def, ← batchAlphaMomentENN_def]
        at hexp
      have hθM : batchAlphaRegretENN α p pHat θ ≤ M := by
        rw [hM_def, maxBatchAlphaRegretENN_def]; exact le_iSup _ θ
      rw [← hexp]; exact EReal.exp_monotone (mul_le_mul_of_nonneg_left
        (EReal.coe_ennreal_le_coe_ennreal_iff.2 hθM) (EReal.coe_nonneg.2 (sub_nonneg.2 hα.le)))
    have hMcoe : (M : EReal) = (M.toReal : EReal) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hM]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have hlog_le : ENNReal.log (∫⁻ θ, batchAlphaMomentENN α p pHat θ ∂w) ≤
        (((α - 1) * M.toReal : ℝ) : EReal) :=
      (ENNReal.log_monotone ((lintegral_mono hmom_le).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one]))).trans_eq
        (by rw [EReal.log_exp, hMcoe, EReal.coe_mul])
    rw [condRenyiDivENN_def]
    exact (EReal.toENNReal_le_toENNReal (mul_le_mul_of_nonneg_left hlog_le
      (EReal.coe_nonneg.2 (inv_nonneg.2 (sub_nonneg.2 hα.le))))).trans_eq (by
        rw [← EReal.coe_mul, inv_mul_cancel_left₀ (sub_ne_zero.2 hα.ne'),
          EReal.real_coe_toENNReal, ENNReal.ofReal_toReal hM])

private theorem lintegral_compProd_batchPMF {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w]
    (κ : Kernel (Θ × (Fin n → X)) X) [IsSFiniteKernel κ]
    (q : Θ → (Fin n → X) → PMF X) (hκ : ∀ θ x, κ (θ, x) = (q θ x).toMeasure)
    {g : (Θ × (Fin n → X)) × X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂((w ⊗ₘ pmfKernel (fun θ ↦ iidBatchPMF n (p θ))
        (measurable_iidBatchPMF_toReal hp)) ⊗ₘ κ) =
      ∫⁻ θ, ∑ x : Fin n → X, ∑ y : X,
        iidBatchPMF n (p θ) x * q θ x y * g ((θ, x), y) ∂w := by
  rw [Measure.lintegral_compProd hg,
    Measure.lintegral_compProd (Measurable.lintegral_kernel_prod_right' hg)]
  refine lintegral_congr fun θ ↦ ?_
  rw [pmfKernel_apply, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hκ θ x, lintegral_fintype,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  ring

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem measurable_pmf_apply {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (y : X) :
    Measurable fun θ ↦ p θ y := by
  have heq : (fun θ ↦ p θ y) = fun θ ↦ ENNReal.ofReal (p θ y).toReal :=
    funext fun θ ↦ (ENNReal.ofReal_toReal ((p θ).apply_ne_top y)).symm
  rw [heq]
  exact (hp y).ennreal_ofReal

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem measurable_iidBatchPMF_apply {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (x : Fin n → X) :
    Measurable fun θ ↦ iidBatchPMF n (p θ) x := by
  have heq : (fun θ ↦ iidBatchPMF n (p θ) x) =
      fun θ ↦ ENNReal.ofReal (iidBatchPMF n (p θ) x).toReal :=
    funext fun θ ↦ (ENNReal.ofReal_toReal ((iidBatchPMF n (p θ)).apply_ne_top x)).symm
  rw [heq]
  exact (measurable_iidBatchPMF_toReal hp x).ennreal_ofReal

omit [Fintype X] in
private theorem measurable_likelihoodRatio [Finite X] {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (pHat : (Fin n → X) → PMF X) :
    Measurable fun z : (Θ × (Fin n → X)) × X ↦ p z.1.1 z.2 / pHat z.1.2 z.2 := by
  classical
  let _ := Fintype.ofFinite X
  have heq : (fun z : (Θ × (Fin n → X)) × X ↦ p z.1.1 z.2 / pHat z.1.2 z.2) =
      fun z ↦ ∑ x : Fin n → X, ∑ y : X,
        ({z' : (Θ × (Fin n → X)) × X | z'.1.2 = x ∧ z'.2 = y}).indicator
          (fun z' ↦ p z'.1.1 y / pHat x y) z := by
    ext ⟨⟨θ, x₀⟩, y₀⟩
    rw [Finset.sum_eq_single x₀
      (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦
        Set.indicator_of_notMem (by simp [Ne.symm hx]) _)
      (fun h ↦ absurd (Finset.mem_univ x₀) h),
      Finset.sum_eq_single y₀
        (fun y _ hy ↦ Set.indicator_of_notMem (by simp [Ne.symm hy]) _)
        (fun h ↦ absurd (Finset.mem_univ y₀) h)]
    simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ Finset.measurable_sum Finset.univ fun y _ ↦ ?_
  have hset : MeasurableSet {z' : (Θ × (Fin n → X)) × X | z'.1.2 = x ∧ z'.2 = y} :=
    ((measurable_snd.comp measurable_fst) (measurableSet_singleton x)).inter
      (measurable_snd (measurableSet_singleton y))
  exact (((measurable_pmf_apply hp y).comp (measurable_fst.comp measurable_fst)).div_const
    (pHat x y)).indicator hset

private theorem hellingerIntegral_compProd_eq_lintegral_batchAlphaMomentENN {α : ℝ} (hα : 1 < α)
    {n : ℕ} {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] (pHat : (Fin n → X) → PMF X) :
    hellingerIntegral α
        ((w ⊗ₘ pmfKernel (fun θ ↦ iidBatchPMF n (p θ)) (measurable_iidBatchPMF_toReal hp)) ⊗ₘ
          ((pmfKernel p hp).comp (Kernel.deterministic Prod.fst measurable_fst)))
        ((w ⊗ₘ pmfKernel (fun θ ↦ iidBatchPMF n (p θ)) (measurable_iidBatchPMF_toReal hp)) ⊗ₘ
          ((Kernel.ofPMF pHat).comp (Kernel.deterministic Prod.snd measurable_snd))) =
      ∫⁻ θ, batchAlphaMomentENN α p pHat θ ∂w := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  set κX := pmfKernel (fun θ ↦ iidBatchPMF n (p θ)) (measurable_iidBatchPMF_toReal hp)
  set μΘX := w ⊗ₘ κX
  set κY := (pmfKernel p hp).comp (Kernel.deterministic Prod.fst measurable_fst)
  set κHat' := (Kernel.ofPMF pHat).comp (Kernel.deterministic Prod.snd measurable_snd)
  set μ := μΘX ⊗ₘ κY
  set ν := μΘX ⊗ₘ κHat'
  have hκY : ∀ θ x, κY (θ, x) = (p θ).toMeasure := fun θ x ↦ by
    simp [κY, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
  have hκHat : ∀ θ x, κHat' (θ, x) = (pHat x).toMeasure := fun θ x ↦ by
    simp [κHat', Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, Kernel.ofPMF_apply]
  by_cases hdom : ∀ᵐ θ ∂w, ∀ x y, pHat x y = 0 → iidBatchPMF n (p θ) x = 0 ∨ p θ y = 0
  · let f : (Θ × (Fin n → X)) × X → ℝ≥0∞ := fun z ↦ p z.1.1 z.2 / pHat z.1.2 z.2
    have hf : Measurable f := measurable_likelihoodRatio hp pHat
    have hμ_eq : μ = ν.withDensity f := by
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, ← lintegral_indicator_one hs, ← lintegral_indicator hs]
      dsimp only [μ, ν, μΘX, κX]
      rw [lintegral_compProd_batchPMF hp w κY (fun θ _ ↦ p θ) hκY (measurable_one.indicator hs),
        lintegral_compProd_batchPMF hp w κHat' (fun _ x ↦ pHat x) hκHat (hf.indicator hs)]
      refine lintegral_congr_ae ?_
      filter_upwards [hdom] with θ hθ
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hmem : ((θ, x), y) ∈ s
      · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, f]
        by_cases hq : pHat x y = 0
        · rcases hθ x y hq with hx0 | hy0
          · simp [hq, hx0]
          · simp [hq, hy0]
        · rw [mul_assoc, ENNReal.mul_div_cancel hq ((pHat x).apply_ne_top y)]
      · simp [Set.indicator_of_notMem hmem]
    rw [hμ_eq, hellingerIntegral_withDensity hf.aemeasurable hα0]
    dsimp only [ν, μΘX, κX]
    rw [lintegral_compProd_batchPMF hp w κHat' (fun _ x ↦ pHat x) hκHat (hf.pow_const α)]
    refine lintegral_congr_ae ?_
    filter_upwards [hdom] with θ hθ
    rw [batchAlphaMomentENN_eq_sum_hellingerIntegral hα]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx0 : iidBatchPMF n (p θ) x = 0
    · simp [hx0]
    · have hdom_x : ∀ y : X, (pHat x).toMeasure {y} = 0 → (p θ).toMeasure {y} = 0 := fun y hy ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at hy ⊢
        exact (hθ x y hy).resolve_left hx0
      rw [hellingerIntegral_fintype_of_one_lt _ hα]; split_ifs
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
      by_cases hq : pHat x y = 0
      · simp [hq]
      · have hq_pos : 0 < pHat x y := pos_iff_ne_zero.2 hq
        split_ifs
        rw [mul_assoc]
        congr 1
        dsimp only [f]
        rw [ENNReal.div_rpow_of_nonneg _ _ hα0.le, div_eq_mul_inv, ← ENNReal.rpow_neg,
          show pHat x y * (p θ y ^ α * pHat x y ^ (-α)) =
            p θ y ^ α * (pHat x y ^ (1 : ℝ) * pHat x y ^ (-α)) by
              rw [ENNReal.rpow_one]; ring,
          ← ENNReal.rpow_add _ _ hq ((pHat x).apply_ne_top y), ← sub_eq_add_neg]
  · have hnot_ac : ¬ μ ≪ ν := by
      intro hac
      let E : Set ((Θ × (Fin n → X)) × X) := {z | pHat z.1.2 z.2 = 0}
      have hE_meas : MeasurableSet E := by
        have hEq : E = ⋃ x : Fin n → X, ⋃ y : X,
            if pHat x y = 0 then {z : (Θ × (Fin n → X)) × X | z.1.2 = x ∧ z.2 = y} else ∅ := by
          ext ⟨⟨θ, x₀⟩, y₀⟩
          simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
          refine ⟨fun h ↦ ⟨x₀, y₀, by simp [h]⟩, ?_⟩
          rintro ⟨x, y, hmem⟩
          split_ifs at hmem with hq
          · rcases hmem with ⟨rfl, rfl⟩; exact hq
          · exact hmem.elim
        rw [hEq]
        refine MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun y ↦ ?_
        split_ifs
        · exact ((measurable_snd.comp measurable_fst) (measurableSet_singleton x)).inter
            (measurable_snd (measurableSet_singleton y))
        · exact MeasurableSet.empty
      have hνE : ν E = 0 := by
        rw [← lintegral_indicator_one hE_meas]
        dsimp only [ν, μΘX, κX]
        rw [lintegral_compProd_batchPMF hp w κHat' (fun _ x ↦ pHat x) hκHat
          (measurable_one.indicator hE_meas)]
        have hzero : ∀ θ : Θ, ∑ x : Fin n → X, ∑ y : X,
            iidBatchPMF n (p θ) x * pHat x y * E.indicator 1 ((θ, x), y) = 0 := fun θ ↦
          Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
            by_cases hq : pHat x y = 0
            · simp [hq]
            · simp [Set.indicator_of_notMem (show ((θ, x), y) ∉ E from hq)]
        simp_rw [hzero]; simp
      have hμE : μ E = 0 := hac hνE
      rw [← lintegral_indicator_one hE_meas] at hμE
      dsimp only [μ, μΘX, κX] at hμE
      rw [lintegral_compProd_batchPMF hp w κY (fun θ _ ↦ p θ) hκY
        (measurable_one.indicator hE_meas)] at hμE
      have hg_meas : Measurable fun θ : Θ ↦ ∑ x : Fin n → X, ∑ y : X,
          iidBatchPMF n (p θ) x * p θ y * E.indicator 1 ((θ, x), y) := by
        refine Finset.measurable_sum Finset.univ fun x _ ↦
          Finset.measurable_sum Finset.univ fun y _ ↦ ?_
        have hconst : (fun θ : Θ ↦ E.indicator (1 : (Θ × (Fin n → X)) × X → ℝ≥0∞) ((θ, x), y)) =
            fun _ ↦ if pHat x y = 0 then 1 else 0 := by
          ext θ; by_cases hq : pHat x y = 0 <;> simp [E, hq]
        rw [show (fun θ : Θ ↦ iidBatchPMF n (p θ) x * p θ y * E.indicator 1 ((θ, x), y)) =
            fun θ ↦ iidBatchPMF n (p θ) x * p θ y * (if pHat x y = 0 then 1 else 0) from
          funext fun θ ↦ by rw [congrFun hconst θ]]
        exact ((measurable_iidBatchPMF_apply hp x).mul (measurable_pmf_apply hp y)).mul
          measurable_const
      have hae0 := (lintegral_eq_zero_iff hg_meas).1 hμE
      apply hdom
      filter_upwards [hae0] with θ hθ x y hq
      have hx0 := Finset.sum_eq_zero_iff.1 hθ x (Finset.mem_univ x)
      have hy0 := Finset.sum_eq_zero_iff.1 hx0 y (Finset.mem_univ y)
      rw [Set.indicator_of_mem (show ((θ, x), y) ∈ E from hq), Pi.one_apply, mul_one,
        mul_eq_zero] at hy0
      exact hy0
    let S : Set Θ := {θ | ∃ x y, iidBatchPMF n (p θ) x ≠ 0 ∧ p θ y ≠ 0 ∧ pHat x y = 0}
    have hS_eq : S = {θ | ¬ ∀ x y, pHat x y = 0 → iidBatchPMF n (p θ) x = 0 ∨ p θ y = 0} := by
      ext θ; simp only [S, Set.mem_ofPred_eq, not_forall, not_or]; tauto
    have hwS : w S ≠ 0 := by
      intro h0
      exact hdom (ae_iff.2 (hS_eq ▸ h0))
    have hS_meas : MeasurableSet S := by
      have hU : S = ⋃ x : Fin n → X, ⋃ y : X,
          if pHat x y = 0 then {θ : Θ | iidBatchPMF n (p θ) x ≠ 0 ∧ p θ y ≠ 0} else ∅ := by
        ext θ; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
        refine ⟨fun ⟨x, y, hx, hy, hq⟩ ↦ ⟨x, y, ?_⟩, ?_⟩
        · simp only [hq, ↓reduceIte, Set.mem_ofPred_eq]; exact ⟨hx, hy⟩
        · rintro ⟨x, y, hmem⟩; split_ifs at hmem with hq
          · exact ⟨x, y, hmem.1, hmem.2, hq⟩
          · exact hmem.elim
      rw [hU]
      refine MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun y ↦ ?_
      split_ifs
      · exact ((measurable_iidBatchPMF_apply hp x) (measurableSet_singleton 0)).compl.inter
          ((measurable_pmf_apply hp y) (measurableSet_singleton 0)).compl
      · exact MeasurableSet.empty
    have hRHS_top : (∫⁻ θ, batchAlphaMomentENN α p pHat θ ∂w) = ⊤ := eq_top_iff.2 <| calc
      (⊤ : ℝ≥0∞) = ⊤ * w S := (ENNReal.top_mul hwS).symm
      _ = ∫⁻ _ in S, (⊤ : ℝ≥0∞) ∂w := (setLIntegral_const S ⊤).symm
      _ = ∫⁻ θ in S, batchAlphaMomentENN α p pHat θ ∂w :=
          setLIntegral_congr_fun hS_meas fun θ hθ ↦
            (batchAlphaMomentENN_eq_top_of_exists_zero hα p pHat θ hθ).symm
      _ ≤ ∫⁻ θ, batchAlphaMomentENN α p pHat θ ∂w := setLIntegral_le_lintegral S _
    rw [hellingerIntegral_of_one_lt_of_not_ac hα hnot_ac, hRHS_top]

/-- Exact measure-theoretic bridge identifying `condRenyiDivENN` with `InformationTheory.renyiDiv`
between the conditional-predictor joint compositions $(\theta, X^n, Y)$ and
$(\theta, X^n, \hat{Y})$ for all $\alpha > 1$ without strict-positivity assumptions. -/
theorem condRenyiDivENN_eq_renyiDiv_compProd {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] (pHat : (Fin n → X) → PMF X) :
    condRenyiDivENN α n p w pHat =
      renyiDiv (ENNReal.ofReal α)
        ((w ⊗ₘ pmfKernel (fun θ ↦ iidBatchPMF n (p θ)) (measurable_iidBatchPMF_toReal hp)) ⊗ₘ
          ((pmfKernel p hp).comp (Kernel.deterministic Prod.fst measurable_fst)))
        ((w ⊗ₘ pmfKernel (fun θ ↦ iidBatchPMF n (p θ)) (measurable_iidBatchPMF_toReal hp)) ⊗ₘ
          ((Kernel.ofPMF pHat).comp (Kernel.deterministic Prod.snd measurable_snd))) := by
  rw [condRenyiDivENN_def, renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne',
    hellingerIntegral_compProd_eq_lintegral_batchAlphaMomentENN hα hp w pHat]

/-- Exact measure-theoretic bridge identifying general conditional Sibson mutual information
`genCondSibsonMutualInfo` with `condSibsonMutualInfoENN` for all $\alpha > 1$ and arbitrary
measurable parametric PMF families on a finite alphabet. -/
theorem genCondSibsonMutualInfo_eq_condSibsonMutualInfoENN {α : ℝ} (hα : 1 < α) {n : ℕ}
    {p : Θ → PMF X} (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    genCondSibsonMutualInfo (ENNReal.ofReal α)
        (w ⊗ₘ pmfKernel (fun θ ↦ iidBatchPMF n (p θ)) (measurable_iidBatchPMF_toReal hp))
        ((pmfKernel p hp).comp (Kernel.deterministic Prod.fst measurable_fst)) =
      condSibsonMutualInfoENN α n p w := by
  refine le_antisymm ?_ ?_
  · rw [condSibsonMutualInfoENN_def]
    refine le_iInf fun pHat ↦ ?_
    rw [condRenyiDivENN_eq_renyiDiv_compProd hα hp w pHat]
    exact genCondSibsonMutualInfo_le_of_isMarkovKernel _ _ _ (Kernel.ofPMF pHat)
  · rw [genCondSibsonMutualInfo_def]
    refine le_iInf₂ fun κHat hκ ↦ ?_
    rw [← Kernel.ofPMF_toPMF κHat, ← condRenyiDivENN_eq_renyiDiv_compProd hα hp w κHat.toPMF]
    exact condSibsonMutualInfoENN_le_condRenyiDivENN α n p w κHat.toPMF

end ENN

end ConditionalSibsonENN

end Papers.arxiv_2508_10282
