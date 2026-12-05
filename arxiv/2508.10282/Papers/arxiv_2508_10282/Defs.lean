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

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Batch Universal Prediction: Definitions and KL-Divergence Representation

This module formalizes Section II and the KL-divergence bridge Eq. (7) of Section III from
Marco Bondaschi and Michael Gastpar, *"The Conditional Regret-Capacity Theorem for Batch
Universal Prediction"* (`arXiv:2508.10282v1`):

* Pointwise logarithmic (cross-entropy) loss $L(\hat{p}, y \mid x^i) = -\log \hat{p}(y \mid x^i)$
  (Eq. (1)).
* Online sequential predictors $\hat{p}(y^\ell \mid x^i) = \prod_{j=1}^\ell \hat{p}(y_j \mid x^i,
  y^{j-1})$ and cumulative logarithmic loss $L(\hat{p}, y^\ell \mid x^i)$ (Eq. (2)).
* Pointwise regret $R(\hat{p}, \theta, y^\ell \mid x^i)$ (Eq. (3)), average regret
  $R(\hat{p}, \theta)$ (Eqs. (4)–(5)), maximal average regret $R(\hat{p})$, and standard
  $n$-sequence average regret $R_n(\hat{p}, \theta)$.
* Independent product batch distribution $p_\theta(x^n) = \prod_{i=1}^n p_\theta(x_i)$ and
  **Definition 1** (batch regret $R(\hat{p}, \theta)$, Eq. (6)).
* Representation of batch regret as conditional Kullback–Leibler divergence
  $R(\hat{p}, \theta) = D(Y \Vert \hat{Y} \mid X^n)$ (Eq. (7)), bridging explicit finite sums to
  `InformationTheory.klDiv` and `ProbabilityTheory.Kernel.ofPMF`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_10282

variable {Θ X : Type*}

/-! ### Section II: Logarithmic loss, sequential prediction, and average regret -/

/-- **Pointwise logarithmic (cross-entropy) loss** (Eq. (1)):
$L(\hat{p}, y \mid x^i) = -\log \hat{p}(y \mid x^i)$ for a conditional predictor
$\hat{p} : X^i \to \mathrm{PMF}(X)$. -/
def pointwiseLogLoss {i : ℕ} (pHat : (Fin i → X) → PMF X) (x : Fin i → X) (y : X) : ℝ :=
  -Real.log ((pHat x y).toReal)

theorem pointwiseLogLoss_def {i : ℕ} (pHat : (Fin i → X) → PMF X) (x : Fin i → X) (y : X) :
    pointwiseLogLoss pHat x y = -Real.log ((pHat x y).toReal) := by
  rfl

/-- Prefix of a sequence $y \in X^\ell$ of length $j < \ell$. -/
def seqPrefix {ℓ : ℕ} (y : Fin ℓ → X) (j : Fin ℓ) : Fin j.1 → X :=
  fun k ↦ y (k.castLT (k.2.trans j.2))

/-- Product probability assigned to a sequence $y^\ell \in X^\ell$ given past $x^i \in X^i$ by a
stepwise online predictor $\hat{p}(y_j \mid x^i, y^{j-1})$ (Eq. (2), right). -/
def sequentialBatchWeight {i ℓ : ℕ}
    (pStep : ∀ j : Fin ℓ, (Fin i → X) → (Fin j.1 → X) → PMF X)
    (x : Fin i → X) (y : Fin ℓ → X) : ℝ≥0∞ :=
  ∏ j : Fin ℓ, pStep j x (seqPrefix y j) (y j)

theorem sum_sequentialBatchWeight_eq_one [Fintype X] {i ℓ : ℕ}
    (pStep : ∀ j : Fin ℓ, (Fin i → X) → (Fin j.1 → X) → PMF X) (x : Fin i → X) :
    ∑ y : Fin ℓ → X, sequentialBatchWeight pStep x y = 1 := by
  induction ℓ with
  | zero =>
    simp [sequentialBatchWeight]
  | succ ℓ ih =>
    let e : (Fin (ℓ + 1) → X) ≃ (Fin ℓ → X) × X :=
      { toFun := fun y ↦ (fun j ↦ y j.castSucc, y (Fin.last ℓ))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun y ↦ by
          ext j
          cases j using Fin.lastCases with
          | last => simp [Fin.snoc_last]
          | cast k => simp [Fin.snoc_castSucc]
        right_inv := fun ⟨y₀, y_last⟩ ↦ by
          ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hstep : ∀ (y₀ : Fin ℓ → X) (a : X),
        sequentialBatchWeight pStep x (e.symm (y₀, a)) =
          sequentialBatchWeight (fun j : Fin ℓ ↦ pStep j.castSucc) x y₀ *
            pStep (Fin.last ℓ) x y₀ a := by
      intro y₀ a
      dsimp [sequentialBatchWeight, e]
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hpref : seqPrefix (Fin.snoc y₀ a) j.castSucc = seqPrefix y₀ j := by
          ext k
          simp [seqPrefix, Fin.castLT, Fin.snoc, k.2.trans j.2]
        rw [hpref, Fin.snoc_castSucc]
      · have hpref : seqPrefix (Fin.snoc y₀ a) (Fin.last ℓ) = y₀ := by
          ext k
          simp [seqPrefix, Fin.castLT, Fin.snoc]
        rw [hpref, Fin.snoc_last]
    simp_rw [hstep, ← Finset.mul_sum]
    have hlast : ∀ y₀ : Fin ℓ → X, ∑ a : X, pStep (Fin.last ℓ) x y₀ a = 1 := fun y₀ ↦
      (tsum_fintype _).symm.trans (pStep (Fin.last ℓ) x y₀).tsum_coe
    simp_rw [hlast, mul_one]
    exact ih (fun j : Fin ℓ ↦ pStep j.castSucc)

/-- **Online sequential predictor** as a `PMF (Fin ℓ → X)` conditioned on $x^i \in X^i$
(Eq. (2), right): $\hat{p}(y^\ell \mid x^i) = \prod_{j=1}^\ell \hat{p}(y_j \mid x^i, y^{j-1})$. -/
def sequentialPredictor [Fintype X] {i ℓ : ℕ}
    (pStep : ∀ j : Fin ℓ, (Fin i → X) → (Fin j.1 → X) → PMF X)
    (x : Fin i → X) : PMF (Fin ℓ → X) :=
  ⟨sequentialBatchWeight pStep x,
    sum_sequentialBatchWeight_eq_one pStep x ▸ hasSum_fintype _⟩

@[simp]
theorem sequentialPredictor_apply [Fintype X] {i ℓ : ℕ}
    (pStep : ∀ j : Fin ℓ, (Fin i → X) → (Fin j.1 → X) → PMF X)
    (x : Fin i → X) (y : Fin ℓ → X) :
    sequentialPredictor pStep x y =
      ∏ j : Fin ℓ, pStep j x (seqPrefix y j) (y j) := by
  rfl

theorem sequentialPredictor_toReal [Fintype X] {i ℓ : ℕ}
    (pStep : ∀ j : Fin ℓ, (Fin i → X) → (Fin j.1 → X) → PMF X)
    (x : Fin i → X) (y : Fin ℓ → X) :
    (sequentialPredictor pStep x y).toReal =
      ∏ j : Fin ℓ, (pStep j x (seqPrefix y j) (y j)).toReal := by
  rw [sequentialPredictor_apply, ENNReal.toReal_prod]

/-- **Cumulative logarithmic loss** over a sequence $y^\ell \in X^\ell$ given past $x^i \in X^i$
(Eq. (2), left): $L(\hat{p}, y^\ell \mid x^i) = -\log \hat{p}(y^\ell \mid x^i)$. -/
def cumulativeLogLoss {i ℓ : ℕ} (pHat : (Fin i → X) → PMF (Fin ℓ → X))
    (x : Fin i → X) (y : Fin ℓ → X) : ℝ :=
  -Real.log ((pHat x y).toReal)

theorem cumulativeLogLoss_sequentialPredictor [Fintype X] {i ℓ : ℕ}
    (pStep : ∀ j : Fin ℓ, (Fin i → X) → (Fin j.1 → X) → PMF X)
    (x : Fin i → X) (y : Fin ℓ → X)
    (hpos : ∀ j : Fin ℓ, 0 < (pStep j x (seqPrefix y j) (y j)).toReal) :
    cumulativeLogLoss (sequentialPredictor pStep) x y =
      ∑ j : Fin ℓ, pointwiseLogLoss (fun x' ↦ pStep j x' (seqPrefix y j)) x (y j) := by
  rw [cumulativeLogLoss, sequentialPredictor_toReal,
    Real.log_prod fun j _ ↦ (hpos j).ne', ← Finset.sum_neg_distrib]
  rfl

/-- **Pointwise regret** (Eq. (3)):
$R(\hat{p}, \theta, y^\ell \mid x^i) = L(\hat{p}, y^\ell \mid x^i) - L(p_\theta, y^\ell \mid x^i)
  = \log \frac{p_\theta(y^\ell)}{\hat{p}(y^\ell \mid x^i)}$. -/
def pointwiseRegret {i ℓ : ℕ} (p : Θ → PMF (Fin ℓ → X))
    (pHat : (Fin i → X) → PMF (Fin ℓ → X)) (θ : Θ) (x : Fin i → X) (y : Fin ℓ → X) : ℝ :=
  cumulativeLogLoss pHat x y - cumulativeLogLoss (fun _ ↦ p θ) x y

theorem pointwiseRegret_eq_log_div {i ℓ : ℕ} (p : Θ → PMF (Fin ℓ → X))
    (pHat : (Fin i → X) → PMF (Fin ℓ → X)) (θ : Θ) (x : Fin i → X) (y : Fin ℓ → X)
    (hp : 0 < (p θ y).toReal) (hq : 0 < (pHat x y).toReal) :
    pointwiseRegret p pHat θ x y = Real.log ((p θ y).toReal / (pHat x y).toReal) := by
  dsimp [pointwiseRegret, cumulativeLogLoss]
  rw [Real.log_div hp.ne' hq.ne']
  ring

/-- **Average regret** (Eqs. (4)–(5), `\label{eq:avg-regret}`):
$R(\hat{p}, \theta) = \sum_{x^i} p_\theta(x^i) \sum_{y^\ell} p_\theta(y^\ell)
  \log \frac{p_\theta(y^\ell)}{\hat{p}(y^\ell \mid x^i)}$. -/
def avgRegret [Fintype X] {i ℓ : ℕ} (pPast : Θ → PMF (Fin i → X))
    (pFuture : Θ → PMF (Fin ℓ → X)) (pHat : (Fin i → X) → PMF (Fin ℓ → X)) (θ : Θ) : ℝ :=
  ∑ x : Fin i → X, (pPast θ x).toReal *
    ∑ y : Fin ℓ → X, (pFuture θ y).toReal *
      Real.log ((pFuture θ y).toReal / (pHat x y).toReal)

/-- **Maximal average regret** over $\theta \in \Theta$:
$R(\hat{p}) = \sup_{\theta \in \Theta} R(\hat{p}, \theta)$. -/
def maxAvgRegret [Fintype X] {i ℓ : ℕ} (pPast : Θ → PMF (Fin i → X))
    (pFuture : Θ → PMF (Fin ℓ → X)) (pHat : (Fin i → X) → PMF (Fin ℓ → X)) : ℝ :=
  ⨆ θ : Θ, avgRegret pPast pFuture pHat θ

/-- **Standard (non-batched) $n$-sequence average regret**:
$R_n(\hat{p}, \theta) = \sum_{y^n} p_\theta(y^n) \log \frac{p_\theta(y^n)}{\hat{p}(y^n)}$. -/
def seqAvgRegret [Fintype X] {n : ℕ} (pSeq : Θ → PMF (Fin n → X))
    (pHat : PMF (Fin n → X)) (θ : Θ) : ℝ :=
  ∑ y : Fin n → X, (pSeq θ y).toReal * Real.log ((pSeq θ y).toReal / (pHat y).toReal)

/-! ### Independent batch distributions and Definition 1 (Batch regret) -/

/-- Product probability mass function of $n$ independent identically distributed batches
$x^n = (x_1, \dots, x_n) \in X^n$ drawn from $q \in \mathrm{PMF}(X)$:
$q(x^n) = \prod_{i=1}^n q(x_i)$. -/
def iidBatchPMF [Fintype X] (n : ℕ) (q : PMF X) : PMF (Fin n → X) :=
  ⟨fun x ↦ ∏ i : Fin n, q (x i), by
    have hsum : ∑ x : Fin n → X, ∏ i : Fin n, q (x i) = 1 := by
      rw [← Fintype.prod_sum]
      have hq : ∑ a : X, q a = 1 := (tsum_fintype _).symm.trans q.tsum_coe
      simp [hq]
    exact hsum ▸ hasSum_fintype _⟩

@[simp]
theorem iidBatchPMF_apply [Fintype X] (n : ℕ) (q : PMF X) (x : Fin n → X) :
    iidBatchPMF n q x = ∏ i : Fin n, q (x i) := by
  rfl

theorem iidBatchPMF_toReal [Fintype X] (n : ℕ) (q : PMF X) (x : Fin n → X) :
    (iidBatchPMF n q x).toReal = ∏ i : Fin n, (q (x i)).toReal := by
  rw [iidBatchPMF_apply, ENNReal.toReal_prod]

theorem iidBatchPMF_toReal_pos [Fintype X] {n : ℕ} {q : PMF X}
    (hq : ∀ a : X, 0 < (q a).toReal) (x : Fin n → X) :
    0 < (iidBatchPMF n q x).toReal := by
  rw [iidBatchPMF_toReal]
  exact Finset.prod_pos fun i _ ↦ hq (x i)

theorem iidBatchPMF_toReal_nonneg [Fintype X] (n : ℕ) (q : PMF X) (x : Fin n → X) :
    0 ≤ (iidBatchPMF n q x).toReal :=
  ENNReal.toReal_nonneg

theorem iidBatchPMF_toReal_le_one [Fintype X] (n : ℕ) (q : PMF X) (x : Fin n → X) :
    (iidBatchPMF n q x).toReal ≤ 1 := by
  have h1 := (iidBatchPMF n q).coe_le_one x
  exact ENNReal.toReal_mono ENNReal.one_ne_top h1

/-- **Definition 1 (Batch regret)** (Eq. (6), `\label{eq:batch-regret}`):
Given $n$ i.i.d. training batches $x^n = (x_1, \dots, x_n) \in X^n$ and an independent fresh test
batch $y \in X$ drawn from $p_\theta \in \mathcal{P}$, the batch regret of a conditional predictor
$\hat{p}(y \mid x^n)$ is
$R(\hat{p}, \theta) = \sum_{x^n} p_\theta(x^n) \sum_y p_\theta(y)
  \log \frac{p_\theta(y)}{\hat{p}(y \mid x^n)}$. -/
def batchRegret [Fintype X] {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) : ℝ :=
  ∑ x : Fin n → X, (iidBatchPMF n (p θ) x).toReal *
    ∑ y : X, (p θ y).toReal * Real.log ((p θ y).toReal / (pHat x y).toReal)

theorem batchRegret_def [Fintype X] {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    batchRegret p pHat θ =
      ∑ x : Fin n → X, (iidBatchPMF n (p θ) x).toReal *
        ∑ y : X, (p θ y).toReal * Real.log ((p θ y).toReal / (pHat x y).toReal) := by
  rfl

/-- **Maximal batch regret** (real-valued, for predictors dominating the family) over $\Theta$:
$R(\hat{p}) = \sup_{\theta \in \Theta} R(\hat{p}, \theta)$. -/
def maxBatchRegret [Fintype X] {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) : ℝ :=
  ⨆ θ : Θ, batchRegret p pHat θ

/-! ### Section III, Eq. (7): Batch regret as conditional Kullback–Leibler divergence -/

/-- Discrete Kullback–Leibler divergence between two probability mass functions on a finite
alphabet $X$: $D_{\mathrm{KL}}(q \Vert r) = \sum_{y \in X} q(y) \log \frac{q(y)}{r(y)}$. -/
def pmfKLDiv [Fintype X] (q r : PMF X) : ℝ :=
  ∑ y : X, (q y).toReal * Real.log ((q y).toReal / (r y).toReal)

theorem pmfKLDiv_def [Fintype X] (q r : PMF X) :
    pmfKLDiv q r = ∑ y : X, (q y).toReal * Real.log ((q y).toReal / (r y).toReal) := by
  rfl

@[simp]
theorem pmfKLDiv_self [Fintype X] (q : PMF X) : pmfKLDiv q q = 0 := by
  dsimp [pmfKLDiv]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases h0 : (q y).toReal = 0
  · simp [h0]
  · simp [div_self h0]

/-- Batch regret decomposes as the expected conditional KL divergence over training batches
$X^n \sim p_\theta^{\otimes n}$ (Eq. (7), `\label{eq-batchregretasKL}`). -/
theorem batchRegret_eq_sum_pmfKLDiv [Fintype X] {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    batchRegret p pHat θ =
      ∑ x : Fin n → X, (iidBatchPMF n (p θ) x).toReal * pmfKLDiv (p θ) (pHat x) := by
  rfl

/-- Bridge between `pmfKLDiv q r` and `InformationTheory.klDiv q.toMeasure r.toMeasure` under
support dominance $\mathrm{supp}(q) \subseteq \mathrm{supp}(r)$. -/
theorem ofReal_pmfKLDiv_eq_klDiv_of_support [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (q r : PMF X) (hsupp : ∀ y : X, q y ≠ 0 → r y ≠ 0) :
    ENNReal.ofReal (pmfKLDiv q r) = klDiv q.toMeasure r.toMeasure := by
  have hac : q.toMeasure ≪ r.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    classical
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hr0 : r.toMeasure {y} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hy)) hs
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at hr0 ⊢
    by_contra hq0
    exact hsupp y hq0 hr0
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr q.toMeasure r.toMeasure) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  congr 1
  rw [pmfKLDiv_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [smul_eq_mul, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  by_cases hqy : q y = 0
  · simp [hqy]
  · have hry : r y ≠ 0 := hsupp y hqy
    have hr_sing : r.toMeasure {y} ≠ 0 := by
      rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    rw [llr_def]
    dsimp only
    rw [Measure.rnDeriv_eq_measure_singleton_div hr_sing (measure_ne_top _ _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      ENNReal.toReal_div]

/-- Bridge between `pmfKLDiv q r` and `InformationTheory.klDiv q.toMeasure r.toMeasure`. -/
theorem ofReal_pmfKLDiv_eq_klDiv [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (q r : PMF X) (hr : ∀ y : X, r y ≠ 0) :
    ENNReal.ofReal (pmfKLDiv q r) = klDiv q.toMeasure r.toMeasure :=
  ofReal_pmfKLDiv_eq_klDiv_of_support q r fun y _ ↦ hr y

/-- Non-negativity of discrete KL divergence `pmfKLDiv q r` when $r(y) > 0$ on the support of $q$
(Gibbs' inequality). -/
theorem pmfKLDiv_nonneg [Fintype X] (q r : PMF X)
    (hr : ∀ y : X, (q y).toReal ≠ 0 → 0 < (r y).toReal) :
    0 ≤ pmfKLDiv q r := by
  have hterm : ∀ y : X, (q y).toReal - (r y).toReal ≤
      (q y).toReal * Real.log ((q y).toReal / (r y).toReal) := fun y ↦ by
    by_cases hqy : (q y).toReal = 0
    · simp [hqy, ENNReal.toReal_nonneg]
    · have hqy_pos : 0 < (q y).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqy)
      have hry_pos : 0 < (r y).toReal := hr y hqy
      have hlog : Real.log ((r y).toReal / (q y).toReal) ≤
          (r y).toReal / (q y).toReal - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hry_pos hqy_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hqy_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hqy_pos.ne', mul_one] at hmul
      have hswap : Real.log ((q y).toReal / (r y).toReal) =
          -Real.log ((r y).toReal / (q y).toReal) := by
        rw [← Real.log_inv, inv_div]
      rw [hswap]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun y _ ↦ hterm y
  rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self] at hsum
  exact hsum

/-- Discrete KL divergence `pmfKLDiv q r` vanishes if and only if $q = r$. -/
theorem pmfKLDiv_eq_zero_iff [Fintype X] (q r : PMF X)
    (hr : ∀ y : X, 0 < (r y).toReal) :
    pmfKLDiv q r = 0 ↔ q = r := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hr_ne : ∀ y : X, r y ≠ 0 := fun y hy ↦ by
    have := hr y
    simp [hy] at this
  have hnn : 0 ≤ pmfKLDiv q r := pmfKLDiv_nonneg q r (fun y _ ↦ hr y)
  have hiff : pmfKLDiv q r = 0 ↔ ENNReal.ofReal (pmfKLDiv q r) = 0 := by
    rw [ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hnn⟩
  rw [hiff, ofReal_pmfKLDiv_eq_klDiv q r hr_ne, klDiv_eq_zero_iff]
  refine ⟨fun h ↦ PMF.ext fun y ↦ ?_, fun h ↦ by rw [h]⟩
  have := congrArg (fun μ : Measure X ↦ μ {y}) h
  simpa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] using this

/-- **Non-negativity of batch regret**: when $\hat{p}(y \mid x^n) > 0$ on the support of
$p_\theta$, $R(\hat{p}, \theta) \ge 0$ for all $\theta \in \Theta$. -/
theorem batchRegret_nonneg [Fintype X] {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hpHat : ∀ x y, (iidBatchPMF n (p θ) x).toReal ≠ 0 →
      (p θ y).toReal ≠ 0 → 0 < (pHat x y).toReal) :
    0 ≤ batchRegret p pHat θ := by
  rw [batchRegret_eq_sum_pmfKLDiv]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  by_cases hx : (iidBatchPMF n (p θ) x).toReal = 0
  · rw [hx, zero_mul]
  · exact mul_nonneg ENNReal.toReal_nonneg (pmfKLDiv_nonneg (p θ) (pHat x) (hpHat x · hx))

/-- **Canonical `ℝ≥0∞`-valued batch regret** (Definition 1, Eqs. (6)–(7), `\label{eq:batch-regret}`,
`\label{eq-batchregretasKL}`):
$R(\hat{p}, \theta) = D(Y \Vert \hat{Y} \mid X^n) \in [0, \infty]$, defined via
`InformationTheory.klDiv` between $(X^n, Y) \sim p_\theta^{\otimes n} \times p_\theta$ and
$(X^n, \hat{Y}) \sim p_\theta^{\otimes n} \otimes \hat{p}$. Evaluates to $\infty$ whenever
$\hat{p}(y \mid x^n) = 0$ on a pair with $p_\theta(x^n) p_\theta(y) > 0$. -/
def batchRegretENN [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] {n : ℕ}
    (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) (θ : Θ) : ℝ≥0∞ :=
  klDiv ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
    ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat)

theorem batchRegretENN_def [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] {n : ℕ}
    (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    batchRegretENN p pHat θ =
      klDiv ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
        ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat) := by
  rfl

/-- **Maximal `ℝ≥0∞`-valued batch regret** over $\theta \in \Theta$:
$R(\hat{p}) = \sup_{\theta \in \Theta} R(\hat{p}, \theta) \in [0, \infty]$. -/
def maxBatchRegretENN [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] {n : ℕ}
    (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) : ℝ≥0∞ :=
  ⨆ θ : Θ, batchRegretENN p pHat θ

theorem maxBatchRegretENN_def [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] {n : ℕ}
    (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) :
    maxBatchRegretENN p pHat = ⨆ θ : Θ, batchRegretENN p pHat θ := by
  rfl

/-- **Minimax batch regret** over **all** conditional predictors
$\hat{p} : X^n \to \mathrm{PMF}(X)$:
$\inf_{\hat{p}} \sup_{\theta \in \Theta} R(\hat{p}, \theta) \in [0, \infty]$. -/
def minimaxBatchRegret [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (n : ℕ) (p : Θ → PMF X) : ℝ≥0∞ :=
  ⨅ pHat : (Fin n → X) → PMF X, maxBatchRegretENN p pHat

theorem minimaxBatchRegret_def [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (n : ℕ) (p : Θ → PMF X) :
    minimaxBatchRegret n p = ⨅ pHat : (Fin n → X) → PMF X, maxBatchRegretENN p pHat := by
  rfl

/-- Chain-rule decomposition of `batchRegretENN` as expected conditional KL divergence
$\sum_{x^n} p_\theta(x^n) D_{\mathrm{KL}}(p_\theta \Vert \hat{p}(\cdot \mid x^n))$ (Eq. (7)). -/
theorem batchRegretENN_eq_sum_klDiv [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    batchRegretENN p pHat θ =
      ∑ x : Fin n → X, iidBatchPMF n (p θ) x * klDiv (p θ).toMeasure (pHat x).toMeasure := by
  rw [batchRegretENN_def]
  have hprod : (iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure =
      (iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.const (Fin n → X) (p θ).toMeasure := by
    rw [Measure.compProd_const]
  rw [hprod, TauCeti.klDiv_compProd_right, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    Kernel.const_apply, Kernel.ofPMF_apply, mul_comm]

/-- **Support-generalized bridge of batch regret to `InformationTheory.klDiv`** (Eq. (7),
`\label{eq-batchregretasKL}`): whenever $\hat{p}(y \mid x^n) > 0$ on the support of
$p_\theta^{\otimes n} \times p_\theta$,
`batchRegretENN p pHat θ = ENNReal.ofReal (batchRegret p pHat θ)`. -/
theorem batchRegretENN_eq_ofReal_batchRegret [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hsupp : ∀ x y, iidBatchPMF n (p θ) x ≠ 0 → p θ y ≠ 0 → pHat x y ≠ 0) :
    batchRegretENN p pHat θ = ENNReal.ofReal (batchRegret p pHat θ) := by
  rw [batchRegretENN_eq_sum_klDiv, batchRegret_eq_sum_pmfKLDiv]
  have hnn : ∀ x : Fin n → X,
      0 ≤ (iidBatchPMF n (p θ) x).toReal * pmfKLDiv (p θ) (pHat x) := fun x ↦ by
    by_cases hx : iidBatchPMF n (p θ) x = 0
    · simp [hx]
    · refine mul_nonneg ENNReal.toReal_nonneg (pmfKLDiv_nonneg (p θ) (pHat x) fun y hy ↦ ?_)
      have hpy : p θ y ≠ 0 := fun h ↦ by simp [h] at hy
      exact ENNReal.toReal_pos (hsupp x y hx hpy) ((pHat x).apply_ne_top y)
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : iidBatchPMF n (p θ) x = 0
  · simp [hx]
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((iidBatchPMF n (p θ)).apply_ne_top x),
      ofReal_pmfKLDiv_eq_klDiv_of_support (p θ) (pHat x) (hsupp x · hx)]

/-- Whenever $\hat{p}(y \mid x^n) = 0$ on a pair with $p_\theta(x^n) p_\theta(y) > 0$, the
`ℝ≥0∞`-valued batch regret `batchRegretENN p pHat θ` equals $\infty$. -/
theorem batchRegretENN_eq_top_of_exists_zero [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hzero : ∃ x y, iidBatchPMF n (p θ) x ≠ 0 ∧ p θ y ≠ 0 ∧ pHat x y = 0) :
    batchRegretENN p pHat θ = ⊤ := by
  rcases hzero with ⟨x, y, hx, hy, hhat⟩
  rw [batchRegretENN_eq_sum_klDiv]
  have hnotac : ¬ (p θ).toMeasure ≪ (pHat x).toMeasure := by
    intro hac
    have h0 : (pHat x).toMeasure {y} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), hhat]
    have hp0 : (p θ).toMeasure {y} = 0 := hac h0
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at hp0
    exact hy hp0
  have hkl_top : klDiv (p θ).toMeasure (pHat x).toMeasure = ⊤ := klDiv_of_not_ac hnotac
  have hterm : iidBatchPMF n (p θ) x * klDiv (p θ).toMeasure (pHat x).toMeasure = ⊤ := by
    rw [hkl_top, ENNReal.mul_top hx]
  have hle : iidBatchPMF n (p θ) x * klDiv (p θ).toMeasure (pHat x).toMeasure ≤
      ∑ x' : Fin n → X, iidBatchPMF n (p θ) x' * klDiv (p θ).toMeasure (pHat x').toMeasure :=
    Finset.single_le_sum (f := fun x' ↦
      iidBatchPMF n (p θ) x' * klDiv (p θ).toMeasure (pHat x').toMeasure)
      (fun _ _ ↦ bot_le) (Finset.mem_univ x)
  exact eq_top_iff.2 (hterm ▸ hle)

/-- **Bridge of batch regret to measure-theoretic conditional KL divergence** (Eq. (7),
`\label{eq-batchregretasKL}`):
$R(\hat{p}, \theta) = D(Y \Vert \hat{Y} \mid X^n)$, expressed via `InformationTheory.klDiv` on
the joint distributions $(X^n, Y) \sim p_\theta^{\otimes n} \times p_\theta$ and
$(X^n, \hat{Y}) \sim p_\theta^{\otimes n} \otimes \hat{p}$. -/
theorem ofReal_batchRegret_eq_klDiv [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hpHat : ∀ x y, pHat x y ≠ 0) :
    ENNReal.ofReal (batchRegret p pHat θ) =
      klDiv ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
        ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat) :=
  (batchRegretENN_eq_ofReal_batchRegret p pHat θ fun x y _ _ ↦ hpHat x y).symm

/-- Measurable Markov kernel $\Theta \rightsquigarrow X$ induced by a measurable parametric family
of probability mass functions $p : \Theta \to \mathrm{PMF}(X)$ on a finite alphabet $X$. -/
def pmfKernel [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Θ → PMF X) (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) : Kernel Θ X where
  toFun θ := (p θ).toMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    classical
    let S : Finset X := Finset.univ.filter (· ∈ s)
    have hS : (S : Set X) = s := by
      ext y
      simp [S]
    have hfun : (fun θ ↦ (p θ).toMeasure s) =
        fun θ ↦ ∑ y ∈ S, ENNReal.ofReal (p θ y).toReal := by
      ext θ
      rw [← hS, ← sum_measure_singleton]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        ENNReal.ofReal_toReal ((p θ).apply_ne_top y)]
    rw [hfun]
    exact Finset.measurable_sum _ fun y _ ↦ (hp y).ennreal_ofReal

@[simp]
theorem pmfKernel_apply [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : Θ → PMF X)
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) (θ : Θ) :
    pmfKernel p hp θ = (p θ).toMeasure := by
  rfl

instance isMarkovKernel_pmfKernel [MeasurableSpace Θ] [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : Θ → PMF X)
    (hp : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) :
    IsMarkovKernel (pmfKernel p hp) where
  isProbabilityMeasure θ := by
    rw [pmfKernel_apply]
    infer_instance

end Papers.arxiv_2508_10282
