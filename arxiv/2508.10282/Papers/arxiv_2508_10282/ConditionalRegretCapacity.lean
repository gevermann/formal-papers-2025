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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2508_10282.ConditionalMixture
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section III (Part 2): The Conditional Regret-Capacity Theorem (Theorem 1)

This module formalizes the support-dominance lemma, perturbation derivative, and **Theorem 1**
of Marco Bondaschi and Michael Gastpar, *"The Conditional Regret-Capacity Theorem for Batch
Universal Prediction"* (`arXiv:2508.10282v1`):

* Perturbed prior $\tilde{w}_t = (1-t)w^* + t\delta_{\tilde{\theta}}$ (Eq. (19)), perturbation
  function $f(t) = I_{\tilde{w}_t}(\theta; Y \mid X^n)$ (Eq. (20)), support dominance of the
  optimal mixture prior (`priorJointProb_pos_of_isMax`), and the exact derivative at $t = 0$,
  $f'(0) = D_{\tilde{\theta}}(Y \Vert \hat{Y}^* \mid X^n) - I_{w^*}(\theta; Y \mid X^n)$
  (Eq. (21)) without global positivity restrictions.
* **Theorem 1 (`cond_regret_capacity`)**: when $w^*$ achieves $\sup_w I_w(\theta; Y \mid X^n)$ and
  the Bayes posterior Eq. (11) is well-defined on observable training batches, the minimax batch
  regret over all conditional predictors $\hat{p} : X^n \to \mathrm{PMF}(X)$ equals
  $I_{w^*}(\theta; Y \mid X^n)$ and is achieved by the conditional mixture estimator $\hat{p}^*$.
* Non-vacuity witnesses on binary source families (including the non-degenerate two-point
  asymmetric Bernoulli family $p_{\mathrm{true}} = \mathrm{Bernoulli}(1/4)$,
  $p_{\mathrm{false}} = \mathrm{Bernoulli}(3/4)$ with strictly positive capacity
  $I_{w^*}(\theta; Y \mid X^n) > 0$, and a boundary-zero point-mass family witnessing Theorem 1
  outside strictly positive families).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2508_10282

variable {Θ X : Type*} [MeasurableSpace Θ]

/-! ### Perturbation expansion, support dominance, derivative Eq. (21), and Theorem 1 -/

section RegretCapacityTheorem

variable [Fintype X] [Nonempty X]

omit [MeasurableSpace Θ] [Nonempty X] in
/-- Boundedness above of $\theta \mapsto R(\hat{p}, \theta)$ for any positive predictor
$\hat{p}$. -/
theorem bddAbove_range_batchRegret {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    BddAbove (Set.range fun θ ↦ batchRegret p pHat θ) := by
  refine ⟨∑ x : Fin n → X, ∑ y : X, |Real.log (pHat x y).toReal|, ?_⟩
  rintro _ ⟨θ, rfl⟩
  dsimp only; rw [batchRegret_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hinner : ∑ y : X, (p θ y).toReal * Real.log ((p θ y).toReal / (pHat x y).toReal) ≤
      ∑ y : X, |Real.log (pHat x y).toReal| := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases h0 : (p θ y).toReal = 0
    · simp [h0]
    · have hy_pos : 0 < (p θ y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hy1 : (p θ y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((p θ).coe_le_one y)
      rw [Real.log_div h0 (hpHat x y).ne', mul_sub]
      have hlog_np := mul_nonpos_of_nonneg_of_nonpos hy_pos.le (Real.log_nonpos hy_pos.le hy1)
      have h2 : -(p θ y).toReal * Real.log (pHat x y).toReal ≤ |Real.log (pHat x y).toReal| := by
        have h1 : -(p θ y).toReal * Real.log (pHat x y).toReal ≤
            (p θ y).toReal * |Real.log (pHat x y).toReal| := by
          rw [neg_mul]; exact (neg_le_abs _).trans_eq (by rw [abs_mul, abs_of_pos hy_pos])
        nlinarith [abs_nonneg (Real.log (pHat x y).toReal)]
      linarith
  exact (mul_le_mul_of_nonneg_left hinner (iidBatchPMF_toReal_nonneg n (p θ) x)).trans
    (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (iidBatchPMF_toReal_le_one n (p θ) x))

/-- Perturbed prior distribution $\tilde{w}_t = (1-t)w^* + t\delta_{\tilde{\theta}}$ (Eq. (19)). -/
def perturbedPrior (wStar : Measure Θ) (θTilde : Θ) (t : ℝ) : Measure Θ :=
  ENNReal.ofReal (1 - t) • wStar + ENNReal.ofReal t • Measure.dirac θTilde

theorem perturbedPrior_def (wStar : Measure Θ) (θTilde : Θ) (t : ℝ) :
    perturbedPrior wStar θTilde t =
      ENNReal.ofReal (1 - t) • wStar + ENNReal.ofReal t • Measure.dirac θTilde := by rfl

omit [Fintype X] [Nonempty X] in
@[simp]
theorem perturbedPrior_zero (wStar : Measure Θ) (θTilde : Θ) :
    perturbedPrior wStar θTilde 0 = wStar := by
  simp [perturbedPrior]

/-- For $t \in [0, 1]$, the perturbed prior $\tilde{w}_t$ is a probability measure on $\Theta$. -/
theorem isProbabilityMeasure_perturbedPrior (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (θTilde : Θ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsProbabilityMeasure (perturbedPrior wStar θTilde t) := by
  constructor
  simp only [perturbedPrior, _root_.add_apply, _root_.smul_apply, measure_univ,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 ht1) ht0,
    sub_add_cancel, ENNReal.ofReal_one]

/-- Integration against the perturbed prior $\tilde{w}_t = (1-t)w^* + t\delta_{\tilde{\theta}}$
for $t \in [0, 1]$. -/
theorem integral_perturbedPrior {wStar : Measure Θ} (θTilde : Θ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {g : Θ → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g wStar) :
    (∫ θ, g θ ∂perturbedPrior wStar θTilde t) =
      (1 - t) * (∫ θ, g θ ∂wStar) + t * g θTilde := by
  have hg_dirac : Integrable g (Measure.dirac θTilde) :=
    integrable_dirac' hg_meas.stronglyMeasurable (by simp)
  dsimp [perturbedPrior]
  rw [integral_add_measure (hg_int.smul_measure ENNReal.ofReal_ne_top)
    (hg_dirac.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' g θTilde hg_meas.stronglyMeasurable,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht1), ENNReal.toReal_ofReal ht0,
    smul_eq_mul, smul_eq_mul]

/-- Perturbation function $f(t) = I_{\tilde{w}_t}(\theta; Y \mid X^n)$ (Eq. (20)). -/
def perturbedCondMutualInfo (n : ℕ) (p : Θ → PMF X)
    (wStar : Measure Θ) (θTilde : Θ) (t : ℝ) : ℝ :=
  condMutualInfo n p (perturbedPrior wStar θTilde t)

private theorem condMutualInfo_le_of_isMax_enn [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} {p : Θ → PMF X} (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condMutualInfoENN n p w ≤ condMutualInfoENN n p wStar)
    (w : Measure Θ) [IsProbabilityMeasure w] :
    condMutualInfo n p w ≤ condMutualInfo n p wStar := by
  have hle := hmax w ‹IsProbabilityMeasure w›
  rw [condMutualInfoENN_eq_ofReal_condMutualInfo hp_meas w,
    condMutualInfoENN_eq_ofReal_condMutualInfo hp_meas wStar] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (condMutualInfo_nonneg_of_measurable hp_meas wStar)).1 hle

omit [Nonempty X] in
private theorem priorBatchProb_pos_of_priorJointProb_pos {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] {x : Fin n → X} {y : X}
    (hA : 0 < priorJointProb n p w x y) : 0 < priorBatchProb n p w x := by
  rw [← sum_priorJointProb_eq_priorBatchProb hp_meas w x]
  exact hA.trans_le
    (Finset.single_le_sum (fun y' _ ↦ priorJointProb_nonneg n p w x y') (Finset.mem_univ y))

omit [Nonempty X] in
private theorem integral_joint_mul_log_self_eq_zero_of_priorJointProb_eq_zero
    {n : ℕ} {p : Θ → PMF X} (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (w : Measure Θ) [IsFiniteMeasure w] {x : Fin n → X} {y : X}
    (hA0 : priorJointProb n p w x y = 0) :
    (∫ θ, (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) ∂w) = 0 := by
  have hae : (fun θ ↦ (iidBatchPMF n (p θ) x).toReal *
      ((p θ y).toReal * Real.log (p θ y).toReal)) =ᵐ[w] fun _ ↦ 0 := by
    filter_upwards [ae_eq_zero_of_priorJointProb_eq_zero hp_meas w x y hA0] with θ hθ
    rcases hθ with h0 | h0 <;> simp [h0]
  rw [integral_congr_ae hae, integral_zero]

private def pertTerm (HStar hTilde A a B b t : ℝ) : ℝ :=
  ((1 - t) * HStar + t * hTilde) -
    ((1 - t) * A + t * a) * Real.log (((1 - t) * A + t * a) / ((1 - t) * B + t * b))

private theorem perturbedCondMutualInfo_eq_sum {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar] (θTilde : Θ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    perturbedCondMutualInfo n p wStar θTilde t =
      ∑ x : Fin n → X, ∑ y : X,
        pertTerm
          (∫ θ, (iidBatchPMF n (p θ) x).toReal *
            ((p θ y).toReal * Real.log (p θ y).toReal) ∂wStar)
          ((iidBatchPMF n (p θTilde) x).toReal * (p θTilde y).toReal *
            Real.log (p θTilde y).toReal)
          (priorJointProb n p wStar x y)
          ((iidBatchPMF n (p θTilde) x).toReal * (p θTilde y).toReal)
          (priorBatchProb n p wStar x)
          (iidBatchPMF n (p θTilde) x).toReal t := by
  have _ := isProbabilityMeasure_perturbedPrior wStar θTilde ht.1 ht.2
  rw [perturbedCondMutualInfo, condMutualInfo_eq_sum hp_meas (perturbedPrior wStar θTilde t)]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hA_t := integral_perturbedPrior (wStar := wStar) θTilde ht.1 ht.2
    ((measurable_iidBatchPMF_toReal hp_meas x).mul (hp_meas y))
    (integrable_iidBatchPMF_mul_toReal hp_meas wStar x y)
  have hB_t := integral_perturbedPrior (wStar := wStar) θTilde ht.1 ht.2
    (measurable_iidBatchPMF_toReal hp_meas x) (integrable_iidBatchPMF_toReal hp_meas wStar x)
  have hH_t := integral_perturbedPrior (wStar := wStar) θTilde ht.1 ht.2
    ((measurable_iidBatchPMF_toReal hp_meas x).mul ((hp_meas y).mul (hp_meas y).log))
    (integrable_joint_mul_log_self hp_meas wStar x y)
  dsimp only [Pi.mul_apply] at hA_t hH_t
  dsimp only [pertTerm]
  rw [priorJointProb_def, priorJointProb_def, priorBatchProb_def, priorBatchProb_def,
    hA_t, hB_t, hH_t]
  ring_nf

omit [MeasurableSpace Θ] [Fintype X] [Nonempty X] in
private theorem hasDerivAt_pertTerm_of_pos {HStar hTilde A a B b : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (pertTerm HStar hTilde A a B b)
      ((hTilde - HStar) - ((a - A) * Real.log (A / B) + (a - A * (b / B)))) 0 := by
  have h1m0 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
  have ht0 : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hlin : ∀ c₀ c₁ : ℝ, HasDerivAt (fun t : ℝ ↦ (1 - t) * c₀ + t * c₁) (c₁ - c₀) 0 :=
    fun c₀ c₁ ↦ by convert (h1m0.mul_const c₀).add (ht0.mul_const c₁) using 1; ring
  have hA0 : (1 - (0 : ℝ)) * A + 0 * a = A := by ring
  have hB0 : (1 - (0 : ℝ)) * B + 0 * b = B := by ring
  have hquot_d : HasDerivAt (fun t : ℝ ↦ ((1 - t) * A + t * a) / ((1 - t) * B + t * b))
      (((a - A) * B - A * (b - B)) / B ^ 2) 0 := by
    have := (hlin A a).div (hlin B b) (by rw [hB0]; exact hB.ne')
    rwa [hA0, hB0] at this
  have hlog_d : HasDerivAt
      (fun t : ℝ ↦ Real.log (((1 - t) * A + t * a) / ((1 - t) * B + t * b)))
      ((((a - A) * B - A * (b - B)) / B ^ 2) / (A / B)) 0 := by
    have := hquot_d.log (by rw [hA0, hB0]; exact (div_pos hA hB).ne')
    rwa [hA0, hB0] at this
  have hprod_d : HasDerivAt
      (fun t : ℝ ↦ ((1 - t) * A + t * a) *
        Real.log (((1 - t) * A + t * a) / ((1 - t) * B + t * b)))
      ((a - A) * Real.log (A / B) + (a - A * (b / B))) 0 := by
    have h1 := (hlin A a).mul hlog_d
    rw [hA0, hB0] at h1
    convert h1 using 1; field_simp [hA.ne', hB.ne']; ring
  exact (hlin HStar hTilde).sub hprod_d

omit [MeasurableSpace Θ] [Fintype X] [Nonempty X] in
private theorem tendsto_pertTerm_slope_atTop_of_zero_pos {hTilde a B b : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hb : 0 ≤ b) :
    Tendsto (fun t : ℝ ↦ (pertTerm 0 hTilde 0 a B b t - pertTerm 0 hTilde 0 a B b 0) / t)
      (𝓝[>] 0) atTop := by
  let f₁ : ℝ → ℝ := fun t ↦ hTilde - a * Real.log a + a * Real.log ((1 - t) * B + t * b)
  let f₂ : ℝ → ℝ := fun t ↦ a * (-Real.log t)
  have hlin_tendsto : Tendsto (fun t : ℝ ↦ (1 - t) * B + t * b) (𝓝[>] 0) (𝓝 B) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) * B + t * b) := by fun_prop
    have h0 : (1 - (0 : ℝ)) * B + 0 * b = B := by ring
    simpa [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hf₁ : Tendsto f₁ (𝓝[>] 0) (𝓝 (hTilde - a * Real.log a + a * Real.log B)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((Real.continuousAt_log hB.ne').tendsto.comp hlin_tendsto))
  have hf₂ : Tendsto f₂ (𝓝[>] 0) atTop :=
    (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop ha
  refine (hf₁.add_atTop hf₂).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
  have hdenom_pos : 0 < (1 - t) * B + t * b := by
    nlinarith [sub_pos.2 ht1, mul_nonneg ht0.le hb]
  have hlog : Real.log ((t * a) / ((1 - t) * B + t * b)) =
      Real.log t + Real.log a - Real.log ((1 - t) * B + t * b) := by
    rw [Real.log_div (mul_pos ht0 ha).ne' hdenom_pos.ne', Real.log_mul ht0.ne' ha.ne']
  dsimp [pertTerm, f₁, f₂]
  simp only [mul_zero, zero_add, sub_zero, zero_mul, zero_div, Real.log_zero, hlog]
  field_simp [ht0.ne']; ring

/-- **Support dominance of a capacity-achieving prior**:
If $w^*$ maximizes $I_w(\theta; Y \mid X^n)$ over all probability priors on $\Theta$ and assigns
positive marginal batch probability $p_{w^*}(x^n) > 0$ to every observable training batch $x^n$
(well-definedness of Eq. (11)), then $p_{w^*}(x^n, y) > 0$ for every $\tilde{\theta} \in \Theta$
and every pair $(x^n, y)$ with $p_{\tilde{\theta}}(x^n) > 0$ and $p_{\tilde{\theta}}(y) > 0$. -/
theorem priorJointProb_pos_of_isMax [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condMutualInfoENN n p w ≤ condMutualInfoENN n p wStar)
    (hbatch_pos : ∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x) :
    ∀ θTilde x y, iidBatchPMF n (p θTilde) x ≠ 0 → p θTilde y ≠ 0 →
      0 < priorJointProb n p wStar x y := by
  classical
  intro θTilde x₀ y₀ hx₀ hy₀
  by_contra hnotpos
  have hA0_xy : priorJointProb n p wStar x₀ y₀ = 0 :=
    le_antisymm (not_lt.1 hnotpos) (priorJointProb_nonneg n p wStar x₀ y₀)
  let A := priorJointProb n p wStar
  let B := priorBatchProb n p wStar
  let a : (Fin n → X) → X → ℝ :=
    fun x y ↦ (iidBatchPMF n (p θTilde) x).toReal * (p θTilde y).toReal
  let b : (Fin n → X) → ℝ := fun x ↦ (iidBatchPMF n (p θTilde) x).toReal
  let HStar : (Fin n → X) → X → ℝ := fun x y ↦
    ∫ θ, (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) ∂wStar
  let hTilde : (Fin n → X) → X → ℝ := fun x y ↦ a x y * Real.log (p θTilde y).toReal
  let g : (Fin n → X) → X → ℝ → ℝ :=
    fun x y ↦ pertTerm (HStar x y) (hTilde x y) (A x y) (a x y) (B x) (b x)
  let q : (Fin n → X) × X → ℝ → ℝ := fun z t ↦ (g z.1 z.2 t - g z.1 z.2 0) / t
  have hq_atTop : ∀ z : (Fin n → X) × X, A z.1 z.2 = 0 → 0 < a z.1 z.2 →
      Tendsto (q z) (𝓝[>] 0) atTop := by
    intro ⟨x, y⟩ hA0 ha_pos
    have hH0 : HStar x y = 0 :=
      integral_joint_mul_log_self_eq_zero_of_priorJointProb_eq_zero hp_meas wStar hA0
    have hx_ne : iidBatchPMF n (p θTilde) x ≠ 0 := fun h0 ↦ by
      have : a x y = 0 := by dsimp [a]; rw [h0]; simp
      linarith
    have hq_eq : q (x, y) = fun t ↦ (pertTerm 0 (hTilde x y) 0 (a x y) (B x) (b x) t -
        pertTerm 0 (hTilde x y) 0 (a x y) (B x) (b x) 0) / t := by
      ext t; dsimp [q, g]; rw [hA0, hH0]
    rw [hq_eq]
    exact tendsto_pertTerm_slope_atTop_of_zero_pos ha_pos (hbatch_pos θTilde x hx_ne)
      (iidBatchPMF_toReal_nonneg n (p θTilde) x)
  have hbdd_below : ∀ z : (Fin n → X) × X, ∃ C : ℝ, ∀ᶠ t in 𝓝[>] 0, C ≤ q z t := by
    intro ⟨x, y⟩
    rcases eq_or_lt_of_le (priorJointProb_nonneg n p wStar x y) with hA0 | hA_pos
    · have hA0' : A x y = 0 := hA0.symm
      rcases eq_or_lt_of_le (mul_nonneg (iidBatchPMF_toReal_nonneg n (p θTilde) x)
          ENNReal.toReal_nonneg) with ha0 | ha_pos
      · refine ⟨0, Eventually.of_forall fun t ↦ ?_⟩
        have hH0 : HStar x y = 0 :=
          integral_joint_mul_log_self_eq_zero_of_priorJointProb_eq_zero hp_meas wStar hA0'
        have ha0' : a x y = 0 := ha0.symm
        have hh0 : hTilde x y = 0 := by simp [hTilde, ha0']
        dsimp [q, g, pertTerm]; rw [hA0', ha0', hH0, hh0]; simp
      · exact ⟨0, (hq_atTop (x, y) hA0' ha_pos).eventually (Filter.eventually_ge_atTop 0)⟩
    · have hBx_pos := priorBatchProb_pos_of_priorJointProb_pos hp_meas wStar hA_pos
      have hd := hasDerivAt_pertTerm_of_pos (HStar := HStar x y) (hTilde := hTilde x y)
        (a := a x y) (b := b x) hA_pos hBx_pos
      have hq_tendsto : Tendsto (q (x, y)) (𝓝[>] 0)
          (𝓝 ((hTilde x y - HStar x y) -
            ((a x y - A x y) * Real.log (A x y / B x) + (a x y - A x y * (b x / B x))))) := by
        refine hd.tendsto_slope_zero_right.congr fun t ↦ ?_
        dsimp [q, g]; rw [zero_add, inv_mul_eq_div]
      exact ⟨_, hq_tendsto.eventually (Ici_mem_nhds (sub_one_lt _))⟩
  choose C hC using hbdd_below
  have ha₀_pos : 0 < a x₀ y₀ :=
    mul_pos (ENNReal.toReal_pos hx₀ ((iidBatchPMF n (p θTilde)).apply_ne_top x₀))
      (ENNReal.toReal_pos hy₀ ((p θTilde).apply_ne_top y₀))
  let z₀ : (Fin n → X) × X := (x₀, y₀)
  let M : ℝ := 1 - ∑ z ∈ Finset.univ.erase z₀, C z
  have hioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)
  have hev_all : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ M ≤ q z₀ t ∧ ∀ z ∈ Finset.univ.erase z₀, C z ≤ q z t :=
    hioo.and (((hq_atTop z₀ hA0_xy ha₀_pos).eventually (Filter.eventually_ge_atTop M)).and
      ((Filter.eventually_all_finset (I := Finset.univ.erase z₀)).2 fun z _ ↦ hC z))
  obtain ⟨t, ht_ioo, hqz₀, hq_rest⟩ := hev_all.exists
  have hsum_ge : 1 ≤ ∑ z : (Fin n → X) × X, q z t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
    linarith [Finset.sum_le_sum hq_rest]
  have hsum_eq : ∑ z : (Fin n → X) × X, q z t =
      (perturbedCondMutualInfo n p wStar θTilde t -
        perturbedCondMutualInfo n p wStar θTilde 0) / t := by
    rw [Fintype.sum_prod_type]; dsimp [q]
    simp_rw [← Finset.sum_div, Finset.sum_sub_distrib]
    rw [perturbedCondMutualInfo_eq_sum hp_meas wStar θTilde ⟨ht_ioo.1.le, ht_ioo.2.le⟩,
      perturbedCondMutualInfo_eq_sum hp_meas wStar θTilde ⟨le_rfl, zero_le_one⟩]
  have _ := isProbabilityMeasure_perturbedPrior wStar θTilde ht_ioo.1.le ht_ioo.2.le
  have hle0 : perturbedCondMutualInfo n p wStar θTilde t ≤
      perturbedCondMutualInfo n p wStar θTilde 0 := by
    dsimp [perturbedCondMutualInfo]; rw [perturbedPrior_zero]
    exact condMutualInfo_le_of_isMax_enn hp_meas wStar hmax (perturbedPrior wStar θTilde t)
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle0) ht_ioo.1.le]

/-- **Derivative of $f(t) = I_{\tilde{w}_t}(\theta; Y \mid X^n)$ at $t = 0$** (Eq. (21) in the
proof of Theorem 1):
Under support dominance of $p_{w^*}$ over $p_{\tilde{\theta}}$ (automatically guaranteed for an
optimal prior $w^*$ by `priorJointProb_pos_of_isMax`),
$f'(0) = D_{\tilde{\theta}}(Y \Vert \hat{Y}^* \mid X^n) - I_{w^*}(\theta; Y \mid X^n)
  = R(\hat{p}^*, \tilde{\theta}) - I_{w^*}(\theta; Y \mid X^n)$. -/
theorem hasDerivWithinAt_perturbedCondMutualInfo_zero {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar] (θTilde : Θ)
    (hdom : ∀ x y, iidBatchPMF n (p θTilde) x ≠ 0 → p θTilde y ≠ 0 →
      0 < priorJointProb n p wStar x y) :
    HasDerivWithinAt (perturbedCondMutualInfo n p wStar θTilde)
      (batchRegret p (condMixturePredictor n p wStar) θTilde -
        condMutualInfo n p wStar) (Set.Icc 0 1) 0 := by
  let A := priorJointProb n p wStar
  let B := priorBatchProb n p wStar
  let a : (Fin n → X) → X → ℝ :=
    fun x y ↦ (iidBatchPMF n (p θTilde) x).toReal * (p θTilde y).toReal
  let b : (Fin n → X) → ℝ := fun x ↦ (iidBatchPMF n (p θTilde) x).toReal
  let HStar : (Fin n → X) → X → ℝ := fun x y ↦
    ∫ θ, (iidBatchPMF n (p θ) x).toReal * ((p θ y).toReal * Real.log (p θ y).toReal) ∂wStar
  let hTilde : (Fin n → X) → X → ℝ := fun x y ↦ a x y * Real.log (p θTilde y).toReal
  have hsum_A : ∀ x, ∑ y : X, A x y = B x := sum_priorJointProb_eq_priorBatchProb hp_meas wStar
  have hsum_a : ∀ x, ∑ y : X, a x y = b x := fun x ↦ by
    dsimp [a, b]; rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  have ha_eq_zero : ∀ x y, A x y = 0 → a x y = 0 := fun x y hA0 ↦ by
    by_contra ha_ne
    have hx_ne : iidBatchPMF n (p θTilde) x ≠ 0 := fun h0 ↦ ha_ne (by dsimp [a]; rw [h0]; simp)
    have hy_ne : p θTilde y ≠ 0 := fun h0 ↦ ha_ne (by dsimp [a]; rw [h0]; simp)
    exact (hdom x y hx_ne hy_ne).ne' hA0
  let F : ℝ → ℝ := fun t ↦
    ∑ x : Fin n → X, ∑ y : X, pertTerm (HStar x y) (hTilde x y) (A x y) (a x y) (B x) (b x) t
  let D : (Fin n → X) → X → ℝ := fun x y ↦
    if A x y = 0 then 0
    else (hTilde x y - HStar x y) -
      ((a x y - A x y) * Real.log (A x y / B x) + (a x y - A x y * (b x / B x)))
  have hF_deriv : HasDerivAt F (∑ x : Fin n → X, ∑ y : X, D x y) 0 := by
    refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun y _ ↦ ?_
    dsimp [D]
    split_ifs with hA0
    · have ha0 : a x y = 0 := ha_eq_zero x y hA0
      have hh0 : hTilde x y = 0 := by simp [hTilde, ha0]
      have hH0 : HStar x y = 0 :=
        integral_joint_mul_log_self_eq_zero_of_priorJointProb_eq_zero hp_meas wStar hA0
      have hzero : pertTerm (HStar x y) (hTilde x y) (A x y) (a x y) (B x) (b x) = fun _ ↦ 0 := by
        ext t; dsimp [pertTerm]; rw [hA0, ha0, hh0, hH0]; simp
      rw [hzero]; exact hasDerivAt_const 0 0
    · have hA_pos : 0 < A x y := lt_of_le_of_ne (priorJointProb_nonneg n p wStar x y) (Ne.symm hA0)
      exact hasDerivAt_pertTerm_of_pos hA_pos
        (priorBatchProb_pos_of_priorJointProb_pos hp_meas wStar hA_pos)
  have hderiv_val : (∑ x : Fin n → X, ∑ y : X, D x y) =
      batchRegret p (condMixturePredictor n p wStar) θTilde - condMutualInfo n p wStar := by
    have hvanish : ∀ x : Fin n → X,
        ∑ y : X, (if A x y = 0 then 0 else a x y - A x y * (b x / B x)) = 0 := fun x ↦ by
      by_cases hBx : B x = 0
      · refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hle : A x y ≤ ∑ y' : X, A x y' :=
          Finset.single_le_sum (fun y' _ ↦ priorJointProb_nonneg n p wStar x y') (Finset.mem_univ y)
        rw [hsum_A x, hBx] at hle
        simp [le_antisymm hle (priorJointProb_nonneg n p wStar x y)]
      · have heq : ∀ y : X, (if A x y = 0 then 0 else a x y - A x y * (b x / B x)) =
            a x y - A x y * (b x / B x) := fun y ↦ by
          split_ifs with hA0
          · simp [hA0, ha_eq_zero x y hA0]
          · rfl
        simp_rw [heq]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_a x, hsum_A x,
          mul_div_cancel₀ _ hBx, sub_self]
    rw [condMutualInfo_eq_sum hp_meas wStar, batchRegret_def]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsplit : (∑ y : X, D x y) =
        (∑ y : X, if A x y = 0 then 0
          else (hTilde x y - HStar x y) - (a x y - A x y) * Real.log (A x y / B x)) -
        ∑ y : X, (if A x y = 0 then 0 else a x y - A x y * (b x / B x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by dsimp [D]; split_ifs <;> ring
    rw [hsplit, hvanish x, sub_zero]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hA0
    · have ha0 : a x y = 0 := ha_eq_zero x y hA0
      have hH0 : HStar x y = 0 :=
        integral_joint_mul_log_self_eq_zero_of_priorJointProb_eq_zero hp_meas wStar hA0
      rw [← mul_assoc]
      change 0 = a x y * Real.log ((p θTilde y).toReal /
          (condMixturePredictor n p wStar x y).toReal) -
          (HStar x y - A x y * Real.log (A x y / B x))
      simp [ha0, hH0, hA0]
    · have hA_pos : 0 < A x y := lt_of_le_of_ne (priorJointProb_nonneg n p wStar x y) (Ne.symm hA0)
      have hBx := priorBatchProb_pos_of_priorJointProb_pos hp_meas wStar hA_pos
      rw [condMixturePredictor_toReal_of_pos hp_meas wStar x y hBx]
      by_cases hy0 : (p θTilde y).toReal = 0
      · have ha0 : a x y = 0 := by simp [a, hy0]
        have hh0 : hTilde x y = 0 := by simp [hTilde, ha0]
        simp only [hy0, zero_mul, mul_zero, zero_sub, hh0, ha0]; dsimp [HStar, A, B]; ring
      · rw [Real.log_div hy0 (div_pos hA_pos hBx).ne']; dsimp [hTilde, HStar, a, A, B]; ring
  rw [← hderiv_val]
  exact hF_deriv.hasDerivWithinAt.congr
    (fun t ht ↦ perturbedCondMutualInfo_eq_sum hp_meas wStar θTilde ht)
    (perturbedCondMutualInfo_eq_sum hp_meas wStar θTilde ⟨le_rfl, zero_le_one⟩)

omit [MeasurableSpace Θ] [Fintype X] [Nonempty X] in
/-- If $f : \mathbb{R} \to \mathbb{R}$ has right-hand derivative $f'$ on $[0, 1]$ at $0$ and
$f(t) \le f(0)$ for all $t \in [0, 1]$, then $f' \le 0$. -/
theorem nonpos_of_hasDerivWithinAt_Icc_zero {f : ℝ → ℝ} {f' : ℝ}
    (hd : HasDerivWithinAt f f' (Set.Icc 0 1) 0)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ f 0) :
    f' ≤ 0 := by
  have hslope : Tendsto (slope f 0) (𝓝[Set.Ioc 0 1] 0) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (hd.mono Ioc_subset_Icc_self)
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hu_mem : ∀ k : ℕ, u k ∈ Set.Ioc (0 : ℝ) 1 := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨inv_pos.2 (zero_lt_one.trans hk), (inv_lt_one_of_one_lt₀ hk).le⟩
  have hu_tendsto : Tendsto u atTop (𝓝[Set.Ioc 0 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall hu_mem)
  refine le_of_tendsto (hslope.comp hu_tendsto) (Eventually.of_forall fun k ↦ ?_)
  dsimp [slope]; rw [sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hu_mem k).1.le)
    (sub_nonpos.2 (hmax (u k) (Ioc_subset_Icc_self (hu_mem k))))

/-- **Pointwise Kuhn–Tucker upper bound via perturbation derivative** (second part of the proof of
Theorem 1, Eqs. (19)–(21)):
If $w^*$ maximizes $I_w(\theta; Y \mid X^n)$ over all prior probability distributions $w$ on
$\Theta$ and assigns positive marginal batch probability $p_{w^*}(x^n) > 0$ whenever
$p_\theta(x^n) > 0$, then for every $\tilde{\theta} \in \Theta$,
$R(\hat{p}^*, \tilde{\theta}) \le I_{w^*}(\theta; Y \mid X^n)$ in `ℝ≥0∞`. -/
theorem batchRegretENN_condMixturePredictor_le_of_isMax [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condMutualInfoENN n p w ≤ condMutualInfoENN n p wStar)
    (hbatch_pos : ∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x)
    (θTilde : Θ) :
    batchRegretENN p (condMixturePredictor n p wStar) θTilde ≤
      condMutualInfoENN n p wStar := by
  have hdom := priorJointProb_pos_of_isMax hp_meas wStar hmax hbatch_pos θTilde
  have hsupp : ∀ x y, iidBatchPMF n (p θTilde) x ≠ 0 → p θTilde y ≠ 0 →
      condMixturePredictor n p wStar x y ≠ 0 := fun x y hx hy h0 ↦ by
    have hbx := hbatch_pos θTilde x hx
    have hpos : 0 < (condMixturePredictor n p wStar x y).toReal := by
      rw [condMixturePredictor_toReal_of_pos hp_meas wStar x y hbx]
      exact div_pos (hdom x y hx hy) hbx
    simp [h0] at hpos
  have hd := hasDerivWithinAt_perturbedCondMutualInfo_zero (n := n) hp_meas wStar θTilde hdom
  have hmax_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      perturbedCondMutualInfo n p wStar θTilde t ≤ perturbedCondMutualInfo n p wStar θTilde 0 := by
    rintro t ⟨ht0, ht1⟩
    have _ := isProbabilityMeasure_perturbedPrior wStar θTilde ht0 ht1
    dsimp [perturbedCondMutualInfo]; rw [perturbedPrior_zero]
    exact condMutualInfo_le_of_isMax_enn hp_meas wStar hmax (perturbedPrior wStar θTilde t)
  have hnp := nonpos_of_hasDerivWithinAt_Icc_zero hd hmax_on
  rw [batchRegretENN_eq_ofReal_batchRegret p (condMixturePredictor n p wStar) θTilde hsupp,
    condMutualInfoENN_eq_ofReal_condMutualInfo hp_meas wStar]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- For a capacity-achieving prior $w^*$ with positive marginal probability on observable batches,
the maximal `ℝ≥0∞`-valued batch regret of the conditional mixture estimator
$\hat{p}^* = \hat{p}_{w^*}$ equals $I_{w^*}(\theta; Y \mid X^n)$. -/
theorem maxBatchRegretENN_condMixturePredictor_eq [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condMutualInfoENN n p w ≤ condMutualInfoENN n p wStar)
    (hbatch_pos : ∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x) :
    maxBatchRegretENN p (condMixturePredictor n p wStar) = condMutualInfoENN n p wStar := by
  refine le_antisymm ?_ ?_
  · rw [maxBatchRegretENN_def]
    exact iSup_le
      (batchRegretENN_condMixturePredictor_le_of_isMax hp_meas wStar hmax hbatch_pos)
  · exact condMutualInfoENN_le_maxBatchRegretENN hp_meas wStar (condMixturePredictor n p wStar)

/-- **Theorem 1 (The Conditional Regret-Capacity Theorem)**:
Let $X$ be a finite discrete alphabet, $\mathcal{P} = \{p_\theta : \theta \in \Theta\}$ a
measurable parametric class of distributions on $X$, and $w^*$ a prior probability distribution on
$\Theta$ achieving the maximal conditional mutual information
$I_{w^*}(\theta; Y \mid X^n) = \sup_w I_w(\theta; Y \mid X^n)$ with positive marginal batch
probability $p_{w^*}(x^n) > 0$ on every observable training batch $x^n$ (well-definedness of
Eq. (11)).
Then:
1. The conditional mixture estimator $\hat{p}^* = \mathrm{condMixturePredictor}\ n\ p\ w^*$
   (Eq. (10)) achieves maximal batch regret $\sup_{\theta \in \Theta} R(\hat{p}^*, \theta) =
   I_{w^*}(\theta; Y \mid X^n)$;
2. For every conditional predictor $\hat{p} : X^n \to \mathrm{PMF}(X)$ (without positivity
   restrictions), $\sup_{\theta \in \Theta} R(\hat{p}, \theta) \ge I_{w^*}(\theta; Y \mid X^n)$;
3. The minimax batch regret `minimaxBatchRegret n p` over all conditional predictors equals
   $I_{w^*}(\theta; Y \mid X^n)$ and is achieved by $\hat{p}^*$.

See `minimaxBatchRegret_eq_condMutualInfoENN` (`MinimaxDuality.lean`) for the unconditional minimax
equality Eq. (9) without `hbatch_pos`, and `thm1_condMixture_fails_without_hbatch_pos`
(`BoundaryCounterexamples.lean`) for a positive-capacity counterexample showing `hbatch_pos` is
necessary for the Bayes-posterior predictor optimality in Eqs. (10)–(11). -/
theorem cond_regret_capacity [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condMutualInfoENN n p w ≤ condMutualInfoENN n p wStar)
    (hbatch_pos : ∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x) :
    maxBatchRegretENN p (condMixturePredictor n p wStar) = condMutualInfoENN n p wStar ∧
      (∀ pHat : (Fin n → X) → PMF X,
        condMutualInfoENN n p wStar ≤ maxBatchRegretENN p pHat) ∧
      minimaxBatchRegret n p = condMutualInfoENN n p wStar := by
  have h1 := maxBatchRegretENN_condMixturePredictor_eq hp_meas wStar hmax hbatch_pos
  have h2 : ∀ pHat : (Fin n → X) → PMF X,
      condMutualInfoENN n p wStar ≤ maxBatchRegretENN p pHat :=
    fun pHat ↦ condMutualInfoENN_le_maxBatchRegretENN hp_meas wStar pHat
  refine ⟨h1, h2, ?_⟩
  rw [minimaxBatchRegret_def]
  exact le_antisymm ((iInf_le _ (condMixturePredictor n p wStar)).trans_eq h1) (le_iInf h2)

end RegretCapacityTheorem

/-! ### Domain-authentic non-vacuity witnesses for Theorem 1 -/

section NonVacuityWitness

/-- Uniform binary PMF on `Bool`. -/
def uniformBoolPMF : PMF Bool :=
  ⟨fun _ ↦ 2⁻¹, by
    have h : ∑ _ : Bool, (2⁻¹ : ℝ≥0∞) = 1 := by
      rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
    exact h ▸ hasSum_fintype _⟩

@[simp]
theorem uniformBoolPMF_apply (b : Bool) : uniformBoolPMF b = 2⁻¹ := by rfl

theorem uniformBoolPMF_toReal (b : Bool) : (uniformBoolPMF b).toReal = 2⁻¹ := by
  simp [uniformBoolPMF_apply]

/-- Asymmetric binary PMF on `Bool` with parameter $q \in [0, 1]$, assigning mass $q$ to `true` and
$1 - q$ to `false`. -/
def bernoulliBoolPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q), by
    have h : ∑ b : Bool, (if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true,
        ← ENNReal.ofReal_add hq0 (sub_nonneg.2 hq1), add_sub_cancel, ENNReal.ofReal_one]
    exact h ▸ hasSum_fintype _⟩

theorem bernoulliBoolPMF_toReal (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    (bernoulliBoolPMF q hq0 hq1 b).toReal = if b then q else 1 - q := by
  change (if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)).toReal = _
  cases b <;> simp [ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.2 hq1)]

/-- Non-degenerate symmetric two-point binary family on $\Theta = \mathrm{Bool}, X = \mathrm{Bool}$:
$p_{\mathrm{true}} = \mathrm{Bernoulli}(1/4)$ and $p_{\mathrm{false}} = \mathrm{Bernoulli}(3/4)$. -/
def twoPointBinaryFamily (θ : Bool) : PMF Bool :=
  if θ then bernoulliBoolPMF (1 / 4) (by norm_num) (by norm_num)
  else bernoulliBoolPMF (3 / 4) (by norm_num) (by norm_num)

theorem twoPointBinaryFamily_def (θ : Bool) :
    twoPointBinaryFamily θ =
      if θ then bernoulliBoolPMF (1 / 4) (by norm_num) (by norm_num)
      else bernoulliBoolPMF (3 / 4) (by norm_num) (by norm_num) := by rfl

theorem twoPointBinaryFamily_pos (θ y : Bool) :
    0 < (twoPointBinaryFamily θ y).toReal := by
  cases θ <;> cases y <;>
    simp [twoPointBinaryFamily, bernoulliBoolPMF_toReal] <;> norm_num

@[simp]
theorem twoPointBinaryFamily_not_not_toReal (θ y : Bool) :
    (twoPointBinaryFamily (!θ) (!y)).toReal = (twoPointBinaryFamily θ y).toReal := by
  cases θ <;> cases y <;>
    simp [twoPointBinaryFamily, bernoulliBoolPMF_toReal] <;> norm_num

/-- Boolean negation as a self-inverse equivalence `Bool ≃ Bool`. -/
def boolNotEquiv : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

@[simp]
theorem boolNotEquiv_apply (b : Bool) : boolNotEquiv b = !b := by rfl

/-- Bitwise negation involution on $n$-tuples `Fin n → Bool`. -/
def flipBoolSeq (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  Equiv.piCongrRight fun _ ↦ boolNotEquiv

@[simp]
theorem flipBoolSeq_apply (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    flipBoolSeq n x i = !x i := by rfl

@[simp]
theorem flipBoolSeq_symm (n : ℕ) : (flipBoolSeq n).symm = flipBoolSeq n := by rfl

theorem iidBatchPMF_twoPointBinaryFamily_flip (n : ℕ) (θ : Bool) (x : Fin n → Bool) :
    (iidBatchPMF n (twoPointBinaryFamily (!θ)) (flipBoolSeq n x)).toReal =
      (iidBatchPMF n (twoPointBinaryFamily θ) x).toReal := by
  simp_rw [iidBatchPMF_toReal, flipBoolSeq_apply, twoPointBinaryFamily_not_not_toReal]

theorem integral_uniformBoolPMF_toMeasure (g : Bool → ℝ) :
    (∫ θ, g θ ∂uniformBoolPMF.toMeasure) = 2⁻¹ * g true + 2⁻¹ * g false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem priorJointProb_twoPointBinaryFamily_flip (n : ℕ) (x : Fin n → Bool) (y : Bool) :
    priorJointProb n twoPointBinaryFamily uniformBoolPMF.toMeasure (flipBoolSeq n x) (!y) =
      priorJointProb n twoPointBinaryFamily uniformBoolPMF.toMeasure x y := by
  rw [priorJointProb_def, priorJointProb_def,
    integral_uniformBoolPMF_toMeasure, integral_uniformBoolPMF_toMeasure]
  have h1 := iidBatchPMF_twoPointBinaryFamily_flip n false x
  have h2 := iidBatchPMF_twoPointBinaryFamily_flip n true x
  have h3 := twoPointBinaryFamily_not_not_toReal false y
  have h4 := twoPointBinaryFamily_not_not_toReal true y
  simp only [Bool.not_false, Bool.not_true] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring

theorem priorBatchProb_twoPointBinaryFamily_flip (n : ℕ) (x : Fin n → Bool) :
    priorBatchProb n twoPointBinaryFamily uniformBoolPMF.toMeasure (flipBoolSeq n x) =
      priorBatchProb n twoPointBinaryFamily uniformBoolPMF.toMeasure x := by
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  rw [← sum_priorJointProb_eq_priorBatchProb hm, ← sum_priorJointProb_eq_priorBatchProb hm,
    ← Equiv.sum_comp boolNotEquiv]
  exact Finset.sum_congr rfl fun y _ ↦ priorJointProb_twoPointBinaryFamily_flip n x y

theorem condMixturePredictor_twoPointBinaryFamily_flip (n : ℕ) (x : Fin n → Bool) (y : Bool) :
    (condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure
        (flipBoolSeq n x) (!y)).toReal =
      (condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure x y).toReal := by
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  rw [condMixturePredictor_toReal_of_pos hm _ _ _
      (priorBatchProb_pos hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure (flipBoolSeq n x)),
    condMixturePredictor_toReal_of_pos hm _ _ _
      (priorBatchProb_pos hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure x),
    priorJointProb_twoPointBinaryFamily_flip, priorBatchProb_twoPointBinaryFamily_flip]

theorem batchRegret_twoPointBinaryFamily_false_eq_true (n : ℕ) :
    batchRegret twoPointBinaryFamily
        (condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure) false =
      batchRegret twoPointBinaryFamily
        (condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure) true := by
  rw [batchRegret_def, batchRegret_def, ← Equiv.sum_comp (flipBoolSeq n)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := iidBatchPMF_twoPointBinaryFamily_flip n true x
  simp only [Bool.not_true] at hx; rw [hx]; congr 1
  rw [← Equiv.sum_comp boolNotEquiv]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy := twoPointBinaryFamily_not_not_toReal true y
  simp only [Bool.not_true] at hy
  dsimp [boolNotEquiv]; rw [hy, condMixturePredictor_twoPointBinaryFamily_flip]

private theorem batchRegret_twoPointBinaryFamily_const (n : ℕ) (θ : Bool) :
    batchRegret twoPointBinaryFamily
        (condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure) θ =
      batchRegret twoPointBinaryFamily
        (condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure) true := by
  cases θ with
  | false => exact batchRegret_twoPointBinaryFamily_false_eq_true n
  | true => rfl

private theorem condMutualInfo_twoPointBinaryFamily_eq (n : ℕ) :
    condMutualInfo n twoPointBinaryFamily uniformBoolPMF.toMeasure =
      batchRegret twoPointBinaryFamily
        (condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure) true := by
  rw [condMutualInfo_def]
  simp_rw [batchRegret_twoPointBinaryFamily_const, integral_const, probReal_univ, smul_eq_mul,
    one_mul]

/-- On the non-degenerate two-point binary family $p_{\mathrm{true}} = \mathrm{Bernoulli}(1/4)$,
$p_{\mathrm{false}} = \mathrm{Bernoulli}(3/4)$, the uniform prior on `Bool` maximizes
$I_w(\theta; Y \mid X^n)$ over all probability measures $w$ on `Bool`. -/
theorem condMutualInfo_twoPointBinaryFamily_le_uniform (n : ℕ)
    (w : Measure Bool) [IsProbabilityMeasure w] :
    condMutualInfo n twoPointBinaryFamily w ≤
      condMutualInfo n twoPointBinaryFamily uniformBoolPMF.toMeasure := by
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  have hw_int : (∫ θ, batchRegret twoPointBinaryFamily
      (condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure) θ ∂w) =
      batchRegret twoPointBinaryFamily
        (condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure) true := by
    simp_rw [batchRegret_twoPointBinaryFamily_const, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [condMutualInfo_twoPointBinaryFamily_eq, ← hw_int]
  exact condMutualInfo_le_integral_batchRegret hm w
    (priorJointProb_pos hm twoPointBinaryFamily_pos w)
    (condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure)
    (condMixturePredictor_toReal_pos hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure)

/-- The maximal conditional mutual information $I_{w^*}(\theta; Y \mid X^n)$ of the two-point
asymmetric binary family is strictly positive for every $n \in \mathbb{N}$. -/
theorem condMutualInfo_twoPointBinaryFamily_pos (n : ℕ) :
    0 < condMutualInfo n twoPointBinaryFamily uniformBoolPMF.toMeasure := by
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  let pHatStar := condMixturePredictor n twoPointBinaryFamily uniformBoolPMF.toMeasure
  have hpHatStar :=
    condMixturePredictor_toReal_pos (n := n) hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure
  rw [condMutualInfo_twoPointBinaryFamily_eq, batchRegret_eq_sum_pmfKLDiv]
  let x₀ : Fin n → Bool := fun _ ↦ true
  have hx₀_pos := iidBatchPMF_toReal_pos (twoPointBinaryFamily_pos true) x₀
  have hne : twoPointBinaryFamily true ≠ pHatStar x₀ := fun heq ↦ by
    have htr : (twoPointBinaryFamily true true).toReal = (pHatStar x₀ true).toReal := by rw [heq]
    have hbx := priorBatchProb_pos hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure x₀
    rw [condMixturePredictor_toReal_of_pos hm _ _ _ hbx, priorJointProb_def, priorBatchProb_def,
      integral_uniformBoolPMF_toMeasure, integral_uniformBoolPMF_toMeasure] at htr
    have hpt : (twoPointBinaryFamily true true).toReal = 1 / 4 := by
      simp [twoPointBinaryFamily, bernoulliBoolPMF_toReal]
    have hpf : (twoPointBinaryFamily false true).toReal = 3 / 4 := by
      simp [twoPointBinaryFamily, bernoulliBoolPMF_toReal]
    have hbf_pos := iidBatchPMF_toReal_pos (twoPointBinaryFamily_pos false) x₀
    rw [hpt, hpf] at htr
    have hdenom : 0 < 2⁻¹ * (iidBatchPMF n (twoPointBinaryFamily true) x₀).toReal +
        2⁻¹ * (iidBatchPMF n (twoPointBinaryFamily false) x₀).toReal := by linarith
    linarith [(div_eq_iff hdenom.ne').1 htr.symm]
  have hkl_pos : 0 < pmfKLDiv (twoPointBinaryFamily true) (pHatStar x₀) :=
    lt_of_le_of_ne (pmfKLDiv_nonneg _ _ fun y _ ↦ hpHatStar x₀ y)
      (by rwa [Ne, eq_comm, pmfKLDiv_eq_zero_iff _ _ (hpHatStar x₀)])
  exact (mul_pos hx₀_pos hkl_pos).trans_le
    (Finset.single_le_sum (fun x _ ↦ mul_nonneg (iidBatchPMF_toReal_nonneg _ _ x)
      (pmfKLDiv_nonneg _ _ fun y _ ↦ hpHatStar x y)) (Finset.mem_univ x₀))

/-- **Domain-authentic non-vacuity witness for Theorem 1 (`cond_regret_capacity`)**:
On $\Theta = \mathrm{Bool}$ and $X = \mathrm{Bool}$, `twoPointBinaryFamily` and the uniform prior
$w^*$ jointly satisfy all hypotheses of Theorem 1 with $I_{w^*}(\theta; Y \mid X^n) > 0$. -/
theorem exists_cond_regret_capacity_witness (n : ℕ) :
    ∃ (p : Bool → PMF Bool) (_ : ∀ y : Bool, Measurable fun θ ↦ (p θ y).toReal)
      (wStar : Measure Bool) (_ : IsProbabilityMeasure wStar),
      0 < condMutualInfoENN n p wStar ∧
      (∀ w : Measure Bool, IsProbabilityMeasure w →
        condMutualInfoENN n p w ≤ condMutualInfoENN n p wStar) ∧
      (∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x) ∧
      maxBatchRegretENN (n := n) p (condMixturePredictor n p wStar) =
        condMutualInfoENN n p wStar ∧
      minimaxBatchRegret n p = condMutualInfoENN n p wStar := by
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  have hmax : ∀ w : Measure Bool, IsProbabilityMeasure w →
      condMutualInfoENN n twoPointBinaryFamily w ≤
        condMutualInfoENN n twoPointBinaryFamily uniformBoolPMF.toMeasure := fun w _ ↦ by
    rw [condMutualInfoENN_eq_ofReal_condMutualInfo hm w,
      condMutualInfoENN_eq_ofReal_condMutualInfo hm uniformBoolPMF.toMeasure]
    exact ENNReal.ofReal_le_ofReal (condMutualInfo_twoPointBinaryFamily_le_uniform n w)
  have hpos : 0 < condMutualInfoENN n twoPointBinaryFamily uniformBoolPMF.toMeasure := by
    rw [condMutualInfoENN_eq_ofReal_condMutualInfo hm uniformBoolPMF.toMeasure]
    exact ENNReal.ofReal_pos.2 (condMutualInfo_twoPointBinaryFamily_pos n)
  have hbatch : ∀ θ x, iidBatchPMF n (twoPointBinaryFamily θ) x ≠ 0 →
      0 < priorBatchProb n twoPointBinaryFamily uniformBoolPMF.toMeasure x := fun _ x _ ↦
    priorBatchProb_pos hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure x
  have hrc := cond_regret_capacity hm uniformBoolPMF.toMeasure hmax hbatch
  exact ⟨twoPointBinaryFamily, hm, uniformBoolPMF.toMeasure, inferInstance,
    hpos, hmax, hbatch, hrc.1, hrc.2.2⟩

/-- **Boundary-zero non-vacuity witness for Theorem 1 (`cond_regret_capacity`)**:
On $\Theta = \mathrm{Bool}$, $X = \mathrm{Bool}$, and $n = 0$, the point-mass family
$p_\theta = \delta_\theta$ (`PMF.pure`) has boundary zeros yet satisfies all hypotheses of
Theorem 1 under the uniform prior $w^*$ with $I_{w^*}(\theta; Y \mid X^0) = \log 2 > 0$. -/
theorem exists_cond_regret_capacity_boundary_witness :
    ∃ (p : Bool → PMF Bool) (_ : ∀ y : Bool, Measurable fun θ ↦ (p θ y).toReal)
      (wStar : Measure Bool) (_ : IsProbabilityMeasure wStar),
      (∃ θ y, p θ y = 0) ∧
      0 < condMutualInfoENN 0 p wStar ∧
      (∀ w : Measure Bool, IsProbabilityMeasure w →
        condMutualInfoENN 0 p w ≤ condMutualInfoENN 0 p wStar) ∧
      (∀ θ x, iidBatchPMF 0 (p θ) x ≠ 0 → 0 < priorBatchProb 0 p wStar x) ∧
      minimaxBatchRegret 0 p = condMutualInfoENN 0 p wStar := by
  let p : Bool → PMF Bool := PMF.pure
  let wStar : Measure Bool := uniformBoolPMF.toMeasure
  have hm : ∀ y : Bool, Measurable fun θ : Bool ↦ (p θ y).toReal := fun _ ↦ Measurable.of_discrete
  have hbatch : ∀ (x : Fin 0 → Bool), priorBatchProb 0 p wStar x = 1 := fun x ↦ by
    rw [priorBatchProb_def, integral_uniformBoolPMF_toMeasure]; simp; norm_num
  have hmix : ∀ (x : Fin 0 → Bool) (y : Bool), (condMixturePredictor 0 p wStar x y).toReal = 2⁻¹ :=
    fun x y ↦ by
      rw [condMixturePredictor_toReal_of_pos hm wStar x y (by rw [hbatch x]; norm_num),
        priorJointProb_def, integral_uniformBoolPMF_toMeasure, hbatch x, div_one]
      cases y <;> simp [p]
  have hregENN : ∀ θ : Bool,
      batchRegretENN p (condMixturePredictor 0 p wStar) θ = ENNReal.ofReal (Real.log 2) :=
    fun θ ↦ by
      rw [batchRegretENN_eq_ofReal_batchRegret p (condMixturePredictor 0 p wStar) θ
        (fun x y _ _ h0 ↦ by have := hmix x y; simp [h0] at this), batchRegret_def,
        Fintype.sum_unique]
      simp only [iidBatchPMF_toReal, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        Fintype.sum_bool, hmix]
      cases θ <;> simp [p]
  have hI_star : condMutualInfoENN 0 p wStar = ENNReal.ofReal (Real.log 2) := by
    rw [condMutualInfoENN_def]; simp_rw [hregENN, lintegral_const, measure_univ, mul_one]
  have hmax : ∀ w : Measure Bool, IsProbabilityMeasure w →
      condMutualInfoENN 0 p w ≤ condMutualInfoENN 0 p wStar := fun w _ ↦
    (condMutualInfoENN_le_maxBatchRegretENN hm w _).trans
      (by rw [maxBatchRegretENN_def, hI_star]; exact iSup_le fun θ ↦ (hregENN θ).le)
  have hbatch_pos : ∀ θ (x : Fin 0 → Bool), iidBatchPMF 0 (p θ) x ≠ 0 →
      0 < priorBatchProb 0 p wStar x := fun _ x _ ↦ by rw [hbatch x]; norm_num
  exact ⟨p, hm, wStar, inferInstance, ⟨true, false, by simp [p]⟩,
    by rw [hI_star]; exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two),
    hmax, hbatch_pos, (cond_regret_capacity hm wStar hmax hbatch_pos).2.2⟩

end NonVacuityWitness

end Papers.arxiv_2508_10282
