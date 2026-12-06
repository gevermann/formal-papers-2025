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

public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2508_10282.ConditionalMixture
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section V (Part 1a): Batch $\alpha$-Regret and Limiting Regimes

This module formalizes the first part of Section V (Eqs. (44)–(49)) of Marco Bondaschi and Michael
Gastpar, *"The Conditional Regret-Capacity Theorem for Batch Universal Prediction"*
(`arXiv:2508.10282v1`):

* Discrete Rényi power sum `pmfRenyiSum`, discrete Rényi divergence `pmfRenyiDiv`, non-batched
  $\alpha$-regret $R_\alpha^{\mathrm{NB}}(\hat{p}, \theta)$ (Eqs. (44)–(45)), and support-general
  bridges to `InformationTheory.hellingerIntegral` and `InformationTheory.renyiDiv`.
* Real-valued `batchAlphaMoment` and `batchAlphaRegret` (Eqs. (46)–(47)) together with canonical
  `ℝ≥0∞`-valued `batchAlphaMomentENN`, `batchAlphaRegretENN`, `maxBatchAlphaRegretENN`, and
  `minimaxBatchAlphaRegret` over all conditional predictors.
* Support-general and unconditional `ℝ≥0∞` limits
  $\lim_{\alpha \to 1^+} R_\alpha(\hat{p}, \theta) = R(\hat{p}, \theta)$
  (`ITW25_final.tex:254`) and $\lim_{\alpha \to \infty} R_\alpha(\hat{p}, \theta)$ together
  with the canonical `ℝ≥0∞` worst-case batch/non-batched minimax equivalence (Eqs. (48)–(49))
  and a counterexample showing why common support `hsupp` is necessary in Eq. (49).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2508_10282

variable {Θ X : Type*}

/-! ### Discrete Rényi divergence and non-batched $\alpha$-regret (Eqs. (44)–(45)) -/

section DiscreteRenyi

variable [Fintype X]

/-- Discrete Rényi power sum $\sum_{y \in X} q(y) (q(y) / r(y))^{\alpha - 1}$ (Eq. (45)). -/
def pmfRenyiSum (α : ℝ) (q r : PMF X) : ℝ :=
  ∑ y : X, (q y).toReal * ((q y).toReal / (r y).toReal) ^ (α - 1)

theorem pmfRenyiSum_def (α : ℝ) (q r : PMF X) :
    pmfRenyiSum α q r = ∑ y : X, (q y).toReal * ((q y).toReal / (r y).toReal) ^ (α - 1) := by rfl

omit [Fintype X] in
/-- For $q(y) > 0$ and $r(y) > 0$,
$q(y) (q(y) / r(y))^{\alpha - 1} = q(y)^\alpha r(y)^{1 - \alpha}$. -/
theorem pmfRenyiTerm_eq_rpow_mul_rpow (α : ℝ) {qy ry : ℝ} (hq : 0 < qy) (hr : 0 < ry) :
    qy * (qy / ry) ^ (α - 1) = qy ^ α * ry ^ (1 - α) := by
  rw [Real.div_rpow hq.le hr.le, div_eq_mul_inv, ← mul_assoc]
  congr 1
  · nth_rw 1 [← Real.rpow_one qy]; rw [← Real.rpow_add hq, add_sub_cancel]
  · rw [← Real.rpow_neg hr.le, neg_sub]

/-- For $\alpha > 0$ and $r$ dominating the support of $q$,
`pmfRenyiSum α q r = ∑ y, (q y).toReal ^ α * (r y).toReal ^ (1 - α)`. -/
theorem pmfRenyiSum_eq_sum_rpow_of_support {α : ℝ} (hα : 0 < α) (q r : PMF X)
    (hr : ∀ y : X, (q y).toReal ≠ 0 → 0 < (r y).toReal) :
    pmfRenyiSum α q r = ∑ y : X, (q y).toReal ^ α * (r y).toReal ^ (1 - α) := by
  rw [pmfRenyiSum_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hq0 : (q y).toReal = 0
  · simp [hq0, Real.zero_rpow hα.ne']
  · exact pmfRenyiTerm_eq_rpow_mul_rpow α
      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)) (hr y hq0)

theorem pmfRenyiSum_eq_sum_rpow {α : ℝ} (hα : 0 < α) (q r : PMF X)
    (hr : ∀ y : X, 0 < (r y).toReal) :
    pmfRenyiSum α q r = ∑ y : X, (q y).toReal ^ α * (r y).toReal ^ (1 - α) :=
  pmfRenyiSum_eq_sum_rpow_of_support hα q r fun y _ ↦ hr y

@[simp]
theorem pmfRenyiSum_one (q r : PMF X) : pmfRenyiSum 1 q r = 1 := by
  simp [pmfRenyiSum_def, PMF.sum_toReal_eq_one]

@[simp]
theorem pmfRenyiSum_self (α : ℝ) (q : PMF X) : pmfRenyiSum α q q = 1 := by
  rw [pmfRenyiSum_def]
  have hterm : ∀ y : X,
      (q y).toReal * ((q y).toReal / (q y).toReal) ^ (α - 1) = (q y).toReal := fun y ↦ by
    by_cases h0 : (q y).toReal = 0 <;> simp [h0]
  simp_rw [hterm, PMF.sum_toReal_eq_one]

theorem pmfRenyiSum_nonneg (α : ℝ) (q r : PMF X) : 0 ≤ pmfRenyiSum α q r := by
  rw [pmfRenyiSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _)

theorem pmfRenyiSum_pos (α : ℝ) (q r : PMF X) (hr : ∀ y : X, 0 < (r y).toReal) :
    0 < pmfRenyiSum α q r := by
  rw [pmfRenyiSum_def]
  obtain ⟨y₀, hy₀⟩ := q.support_nonempty
  have hqy₀ : 0 < (q y₀).toReal :=
    ENNReal.toReal_pos ((q.mem_support_iff y₀).1 hy₀) (q.apply_ne_top y₀)
  exact (mul_pos hqy₀ (Real.rpow_pos_of_pos (div_pos hqy₀ (hr y₀)) _)).trans_le
    (Finset.single_le_sum (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))
      (Finset.mem_univ y₀))

/-- Discrete Rényi divergence $D_\alpha(q \Vert r)$ between PMFs $q, r$ on $X$ (Eq. (45)). -/
def pmfRenyiDiv (α : ℝ) (q r : PMF X) : ℝ :=
  (α - 1)⁻¹ * Real.log (pmfRenyiSum α q r)

theorem pmfRenyiDiv_def (α : ℝ) (q r : PMF X) :
    pmfRenyiDiv α q r = (α - 1)⁻¹ * Real.log (pmfRenyiSum α q r) := by rfl

@[simp]
theorem pmfRenyiDiv_self (α : ℝ) (q : PMF X) : pmfRenyiDiv α q q = 0 := by
  simp [pmfRenyiDiv_def]

/-- **Non-batched $\alpha$-regret** $R_\alpha^{\mathrm{NB}}(\hat{p}, \theta)$ (Eqs. (44)–(45)). -/
def nonBatchedAlphaRegret (α : ℝ) (p : Θ → PMF X) (pHat : PMF X) (θ : Θ) : ℝ :=
  pmfRenyiDiv α (p θ) pHat

theorem nonBatchedAlphaRegret_def (α : ℝ) (p : Θ → PMF X) (pHat : PMF X) (θ : Θ) :
    nonBatchedAlphaRegret α p pHat θ = pmfRenyiDiv α (p θ) pHat := by rfl

/-- Support-general bridge between `ENNReal.ofReal (pmfRenyiSum α q r)` and `hellingerIntegral`. -/
theorem ofReal_pmfRenyiSum_eq_hellingerIntegral_of_support [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 0 < α) (q r : PMF X)
    (hr : ∀ y : X, (q y).toReal ≠ 0 → 0 < (r y).toReal) :
    ENNReal.ofReal (pmfRenyiSum α q r) = hellingerIntegral α q.toMeasure r.toMeasure := by
  classical
  have hdom : ∀ y : X, r y = 0 → q y = 0 := fun y hy ↦ by
    by_contra hq
    have := hr y (ENNReal.toReal_pos hq (q.apply_ne_top y)).ne'; simp [hy] at this
  have hac : q.toMeasure ≪ r.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hrs ↦ by
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have h0 := measure_mono_null
      (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hy)) hrs
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at h0 ⊢; exact hdom y h0
  rw [hellingerIntegral_fintype_of_ac hα hac, pmfRenyiSum_eq_sum_rpow_of_support hα q r hr,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  split_ifs with hry
  · rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα.le,
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hry.ne' (r.apply_ne_top y)),
      ENNReal.ofReal_toReal (q.apply_ne_top y), ENNReal.ofReal_toReal (r.apply_ne_top y)]
  · simp [hdom y (le_antisymm (not_lt.1 hry) bot_le), Real.zero_rpow hα.ne']

theorem ofReal_pmfRenyiSum_eq_hellingerIntegral [MeasurableSpace X] [MeasurableSingletonClass X]
    {α : ℝ} (hα : 0 < α) (q r : PMF X) (hr : ∀ y : X, 0 < (r y).toReal) :
    ENNReal.ofReal (pmfRenyiSum α q r) = hellingerIntegral α q.toMeasure r.toMeasure :=
  ofReal_pmfRenyiSum_eq_hellingerIntegral_of_support hα q r fun y _ ↦ hr y

/-- Support-general Jensen/Hölder lower bound: $1 \le \mathrm{pmfRenyiSum}\ \alpha\ q\ r$. -/
theorem one_le_pmfRenyiSum_of_support {α : ℝ} (hα : 1 < α) (q r : PMF X)
    (hr : ∀ y : X, (q y).toReal ≠ 0 → 0 < (r y).toReal) : 1 ≤ pmfRenyiSum α q r := by
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (pmfRenyiSum α q r) :=
    (ofReal_pmfRenyiSum_eq_hellingerIntegral_of_support (zero_lt_one.trans hα) q r hr).symm ▸
      one_le_hellingerIntegral hα
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (pmfRenyiSum_nonneg α q r)] at h1

theorem one_le_pmfRenyiSum {α : ℝ} (hα : 1 < α) (q r : PMF X)
    (hr : ∀ y : X, 0 < (r y).toReal) : 1 ≤ pmfRenyiSum α q r :=
  one_le_pmfRenyiSum_of_support hα q r fun y _ ↦ hr y

theorem pmfRenyiDiv_nonneg {α : ℝ} (hα : 1 < α) (q r : PMF X)
    (hr : ∀ y : X, 0 < (r y).toReal) : 0 ≤ pmfRenyiDiv α q r :=
  mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hα.le))
    (Real.log_nonneg (one_le_pmfRenyiSum hα q r hr))

/-- **Bridge between `pmfRenyiDiv` and `InformationTheory.renyiDiv`** for $\alpha > 1$. -/
theorem ofReal_pmfRenyiDiv_eq_renyiDiv [MeasurableSpace X] [MeasurableSingletonClass X]
    {α : ℝ} (hα : 1 < α) (q r : PMF X) (hr : ∀ y : X, 0 < (r y).toReal) :
    ENNReal.ofReal (pmfRenyiDiv α q r) = renyiDiv (ENNReal.ofReal α) q.toMeasure r.toMeasure := by
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne',
    ← ofReal_pmfRenyiSum_eq_hellingerIntegral (zero_lt_one.trans hα) q r hr,
    ENNReal.log_ofReal_of_pos (pmfRenyiSum_pos α q r hr),
    ← EReal.coe_mul, EReal.real_coe_toENNReal, pmfRenyiDiv_def]

/-- Positive definiteness of `pmfRenyiDiv` for $\alpha > 1$: `pmfRenyiDiv α q r = 0 ↔ q = r`. -/
theorem pmfRenyiDiv_eq_zero_iff {α : ℝ} (hα : 1 < α) (q r : PMF X)
    (hr : ∀ y : X, 0 < (r y).toReal) : pmfRenyiDiv α q r = 0 ↔ q = r := by
  let _ : MeasurableSpace X := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hiff : pmfRenyiDiv α q r = 0 ↔ ENNReal.ofReal (pmfRenyiDiv α q r) = 0 := by
    rw [ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (pmfRenyiDiv_nonneg hα q r hr)⟩
  rw [hiff, ofReal_pmfRenyiDiv_eq_renyiDiv hα q r hr,
    renyiDiv_eq_zero_iff (ENNReal.ofReal_pos.2 (zero_lt_one.trans hα)).ne']
  refine ⟨fun h ↦ PMF.ext fun y ↦ ?_, fun h ↦ by rw [h]⟩
  simpa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] using
    congrArg (fun μ : Measure X ↦ μ {y}) h

theorem pmfRenyiSum_eq_one_iff {α : ℝ} (hα : 1 < α) (q r : PMF X)
    (hr : ∀ y : X, 0 < (r y).toReal) : pmfRenyiSum α q r = 1 ↔ q = r := by
  rw [← pmfRenyiDiv_eq_zero_iff hα q r hr, pmfRenyiDiv_def, mul_eq_zero,
    inv_eq_zero, sub_eq_zero, Real.log_eq_zero]
  have h1 : 1 ≤ pmfRenyiSum α q r := one_le_pmfRenyiSum hα q r hr
  refine ⟨fun h ↦ Or.inr (Or.inr (Or.inl h)), fun h ↦ ?_⟩
  rcases h with hα1 | h0 | h1' | hneg1
  · exact (hα.ne' hα1).elim
  · linarith
  · exact h1'
  · linarith

end DiscreteRenyi

/-! ### Batch $\alpha$-regret and canonical `ℝ≥0∞` definitions (Eqs. (46)–(47)) -/

section BatchAlphaRegret

variable [Fintype X]

/-- Exponential moment (Hellinger integral) inside the batch $\alpha$-regret (Eq. (47)). -/
def batchAlphaMoment {n : ℕ} (α : ℝ) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) : ℝ :=
  ∑ x : Fin n → X, (iidBatchPMF n (p θ) x).toReal * pmfRenyiSum α (p θ) (pHat x)

theorem batchAlphaMoment_def {n : ℕ} (α : ℝ) (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    batchAlphaMoment α p pHat θ =
      ∑ x : Fin n → X, (iidBatchPMF n (p θ) x).toReal * pmfRenyiSum α (p θ) (pHat x) := by rfl

@[simp]
theorem batchAlphaMoment_one {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) : batchAlphaMoment 1 p pHat θ = 1 := by
  simp only [batchAlphaMoment_def, pmfRenyiSum_one, mul_one, PMF.sum_toReal_eq_one]

theorem batchAlphaMoment_pos {n : ℕ} (α : ℝ) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    0 < batchAlphaMoment α p pHat θ := by
  rw [batchAlphaMoment_def]
  obtain ⟨x₀, hx₀⟩ := (iidBatchPMF n (p θ)).support_nonempty
  have hx₀_pos : 0 < (iidBatchPMF n (p θ) x₀).toReal :=
    ENNReal.toReal_pos (((iidBatchPMF n (p θ)).mem_support_iff x₀).1 hx₀)
      ((iidBatchPMF n (p θ)).apply_ne_top x₀)
  exact (mul_pos hx₀_pos (pmfRenyiSum_pos α (p θ) (pHat x₀) (hpHat x₀))).trans_le
    (Finset.single_le_sum (fun x _ ↦ mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x)
      (pmfRenyiSum_nonneg α (p θ) (pHat x))) (Finset.mem_univ x₀))

theorem one_le_batchAlphaMoment {n : ℕ} {α : ℝ} (hα : 1 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    1 ≤ batchAlphaMoment α p pHat θ := by
  rw [batchAlphaMoment_def, ← PMF.sum_toReal_eq_one (iidBatchPMF n (p θ))]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  calc (iidBatchPMF n (p θ) x).toReal = (iidBatchPMF n (p θ) x).toReal * 1 := (mul_one _).symm
    _ ≤ (iidBatchPMF n (p θ) x).toReal * pmfRenyiSum α (p θ) (pHat x) :=
      mul_le_mul_of_nonneg_left (one_le_pmfRenyiSum hα (p θ) (pHat x) (hpHat x))
        (iidBatchPMF_toReal_nonneg n (p θ) x)

/-- **Batch $\alpha$-regret** $R_\alpha(\hat{p}, \theta)$ (Eqs. (46)–(47)). -/
@[expose] def batchAlphaRegret {n : ℕ} (α : ℝ) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) : ℝ :=
  (α - 1)⁻¹ * Real.log (batchAlphaMoment α p pHat θ)

theorem batchAlphaRegret_def {n : ℕ} (α : ℝ) (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    batchAlphaRegret α p pHat θ = (α - 1)⁻¹ * Real.log (batchAlphaMoment α p pHat θ) := by rfl

/-- **Maximal real-valued batch $\alpha$-regret** over $\theta \in \Theta$. -/
@[expose] def maxBatchAlphaRegret {n : ℕ} (α : ℝ) (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) :
    ℝ :=
  ⨆ θ : Θ, batchAlphaRegret α p pHat θ

theorem maxBatchAlphaRegret_def {n : ℕ} (α : ℝ) (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) :
    maxBatchAlphaRegret α p pHat = ⨆ θ : Θ, batchAlphaRegret α p pHat θ := by rfl

theorem batchAlphaRegret_nonneg {n : ℕ} {α : ℝ} (hα : 1 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    0 ≤ batchAlphaRegret α p pHat θ :=
  mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hα.le))
    (Real.log_nonneg (one_le_batchAlphaMoment hα p pHat θ hpHat))

section ENN

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Canonical `ℝ≥0∞`-valued batch $\alpha$-moment** (Hellinger integral inside Eq. (47)):
$H_\alpha(p_\theta^{\otimes n} \times p_\theta \Vert p_\theta^{\otimes n} \otimes \hat{p})$. -/
def batchAlphaMomentENN {n : ℕ} (α : ℝ) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) : ℝ≥0∞ :=
  hellingerIntegral α ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
    ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat)

theorem batchAlphaMomentENN_def {n : ℕ} (α : ℝ) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    batchAlphaMomentENN α p pHat θ =
      hellingerIntegral α ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
        ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat) := by rfl

/-- **Canonical `ℝ≥0∞`-valued batch $\alpha$-regret** (Eqs. (46)–(47)):
$R_\alpha(\hat{p}, \theta) = D_\alpha(Y \Vert \hat{Y} \mid X^n) \in [0, \infty]$. -/
def batchAlphaRegretENN {n : ℕ} (α : ℝ) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) : ℝ≥0∞ :=
  renyiDiv (ENNReal.ofReal α) ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
    ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat)

theorem batchAlphaRegretENN_def {n : ℕ} (α : ℝ) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    batchAlphaRegretENN α p pHat θ =
      renyiDiv (ENNReal.ofReal α) ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
        ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat) := by rfl

/-- **Maximal `ℝ≥0∞`-valued batch $\alpha$-regret** over $\theta \in \Theta$. -/
def maxBatchAlphaRegretENN {n : ℕ} (α : ℝ) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) : ℝ≥0∞ :=
  ⨆ θ : Θ, batchAlphaRegretENN α p pHat θ

theorem maxBatchAlphaRegretENN_def {n : ℕ} (α : ℝ) (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) :
    maxBatchAlphaRegretENN α p pHat = ⨆ θ : Θ, batchAlphaRegretENN α p pHat θ := by rfl

/-- **Canonical minimax batch $\alpha$-regret** over **all** conditional predictors
$\hat{p} : X^n \to \mathrm{PMF}(X)$:
$\inf_{\hat{p}} \sup_{\theta \in \Theta} R_\alpha(\hat{p}, \theta) \in [0, \infty]$. -/
def minimaxBatchAlphaRegret (n : ℕ) (α : ℝ) (p : Θ → PMF X) : ℝ≥0∞ :=
  ⨅ pHat : (Fin n → X) → PMF X, maxBatchAlphaRegretENN α p pHat

theorem minimaxBatchAlphaRegret_def (n : ℕ) (α : ℝ) (p : Θ → PMF X) :
    minimaxBatchAlphaRegret n α p =
      ⨅ pHat : (Fin n → X) → PMF X, maxBatchAlphaRegretENN α p pHat := by rfl

/-- For $\alpha > 1$, $1 \le \mathrm{batchAlphaMomentENN}\ \alpha\ p\ \hat{p}\ \theta$. -/
theorem one_le_batchAlphaMomentENN {n : ℕ} {α : ℝ} (hα : 1 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) : 1 ≤ batchAlphaMomentENN α p pHat θ :=
  one_le_hellingerIntegral hα

private theorem prod_iidBatchPMF_singleton {n : ℕ} (q : PMF X) (xy : (Fin n → X) × X) :
    ((iidBatchPMF n q).toMeasure.prod q.toMeasure) {xy} = iidBatchPMF n q xy.1 * q xy.2 := by
  rcases xy with ⟨x, y⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]

private theorem compProd_iidBatchPMF_ofPMF_singleton {n : ℕ} (q : PMF X)
    (pHat : (Fin n → X) → PMF X) (xy : (Fin n → X) × X) :
    ((iidBatchPMF n q).toMeasure ⊗ₘ Kernel.ofPMF pHat) {xy} =
      iidBatchPMF n q xy.1 * pHat xy.1 xy.2 := by
  rcases xy with ⟨x, y⟩
  classical
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    ← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
    Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx]) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

omit [Fintype X] in
private theorem hellingerIntegral_eq_top_of_zero [Finite X] {α : ℝ} (hα : 1 < α)
    {q r : PMF X} {y : X} (hq : q y ≠ 0) (hr : r y = 0) :
    hellingerIntegral α q.toMeasure r.toMeasure = ⊤ := by
  have _ := Fintype.ofFinite X
  rw [hellingerIntegral_fintype_of_one_lt _ hα]
  split_ifs with hall
  · have := hall y (by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), hr])
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at this
    exact (hq this).elim
  · rfl

/-- Decomposition of `batchAlphaMomentENN` as the expected conditional Hellinger integral
$\sum_{x^n \in X^n} p_\theta(x^n) H_\alpha(p_\theta \Vert \hat{p}(\cdot \mid x^n))$ for all
$\alpha > 1$ and arbitrary predictors $\hat{p}$. -/
theorem batchAlphaMomentENN_eq_sum_hellingerIntegral {n : ℕ} {α : ℝ} (hα : 1 < α)
    (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    batchAlphaMomentENN α p pHat θ =
      ∑ x : Fin n → X, iidBatchPMF n (p θ) x *
        hellingerIntegral α (p θ).toMeasure (pHat x).toMeasure := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [batchAlphaMomentENN_def, hellingerIntegral_fintype_of_one_lt _ hα]
  split_ifs with hdom
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx0 : iidBatchPMF n (p θ) x = 0
    · simp [hx0, compProd_iidBatchPMF_ofPMF_singleton]
    · have hac_x : (p θ).toMeasure ≪ (pHat x).toMeasure :=
        Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
          rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have h0 := measure_mono_null
            (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hy)) hs
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] at h0 ⊢
          have := hdom (x, y) (by simp [compProd_iidBatchPMF_ofPMF_singleton, h0])
          rw [prod_iidBatchPMF_singleton, mul_eq_zero] at this; exact this.resolve_left hx0
      rw [hellingerIntegral_fintype_of_ac hα0 hac_x, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [compProd_iidBatchPMF_ofPMF_singleton, prod_iidBatchPMF_singleton,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
      by_cases hy0 : pHat x y = 0
      · simp [hy0]
      · simp only [ENNReal.mul_pos hx0 hy0, pos_iff_ne_zero.2 hy0, ↓reduceIte]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.mul_rpow_of_ne_zero hx0 hy0,
          show iidBatchPMF n (p θ) x ^ α * p θ y ^ α *
              (iidBatchPMF n (p θ) x ^ (1 - α) * pHat x y ^ (1 - α)) =
            (iidBatchPMF n (p θ) x ^ α * iidBatchPMF n (p θ) x ^ (1 - α)) *
              (p θ y ^ α * pHat x y ^ (1 - α)) by ring,
          ← ENNReal.rpow_add _ _ hx0 ((iidBatchPMF n (p θ)).apply_ne_top x),
          add_sub_cancel, ENNReal.rpow_one]
  · push Not at hdom; rcases hdom with ⟨⟨x, y⟩, hν0, hμne⟩
    rw [compProd_iidBatchPMF_ofPMF_singleton] at hν0; rw [prod_iidBatchPMF_singleton] at hμne
    have hx0 : iidBatchPMF n (p θ) x ≠ 0 := left_ne_zero_of_mul hμne
    have hterm : iidBatchPMF n (p θ) x *
        hellingerIntegral α (p θ).toMeasure (pHat x).toMeasure = ⊤ := by
      rw [hellingerIntegral_eq_top_of_zero hα (right_ne_zero_of_mul hμne)
        ((mul_eq_zero.1 hν0).resolve_left hx0), ENNReal.mul_top hx0]
    exact (eq_top_iff.2 (hterm ▸ Finset.single_le_sum
      (f := fun x' ↦ iidBatchPMF n (p θ) x' *
        hellingerIntegral α (p θ).toMeasure (pHat x').toMeasure)
      (fun _ _ ↦ bot_le) (Finset.mem_univ x))).symm

/-- Support-general bridge between `batchAlphaMomentENN` and `ENNReal.ofReal (batchAlphaMoment)`. -/
theorem batchAlphaMomentENN_eq_ofReal_of_support {n : ℕ} {α : ℝ} (hα : 1 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hsupp : ∀ x y, iidBatchPMF n (p θ) x ≠ 0 → p θ y ≠ 0 → pHat x y ≠ 0) :
    batchAlphaMomentENN α p pHat θ = ENNReal.ofReal (batchAlphaMoment α p pHat θ) := by
  rw [batchAlphaMomentENN_eq_sum_hellingerIntegral hα, batchAlphaMoment_def,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x) (pmfRenyiSum_nonneg α (p θ) (pHat x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : iidBatchPMF n (p θ) x = 0
  · simp [hx]
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((iidBatchPMF n (p θ)).apply_ne_top x),
      ofReal_pmfRenyiSum_eq_hellingerIntegral_of_support (zero_lt_one.trans hα) (p θ) (pHat x)]
    exact fun y hy ↦ ENNReal.toReal_pos (hsupp x y hx fun h ↦ by simp [h] at hy)
      ((pHat x).apply_ne_top y)

/-- Whenever $\hat{p}(y \mid x^n) = 0$ on a pair with $p_\theta(x^n) p_\theta(y) > 0$,
`batchAlphaMomentENN α p pHat θ = ⊤` for all $\alpha > 1$. -/
theorem batchAlphaMomentENN_eq_top_of_exists_zero {n : ℕ} {α : ℝ} (hα : 1 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hzero : ∃ x y, iidBatchPMF n (p θ) x ≠ 0 ∧ p θ y ≠ 0 ∧ pHat x y = 0) :
    batchAlphaMomentENN α p pHat θ = ⊤ := by
  rcases hzero with ⟨x, y, hx, hy, hhat⟩
  rw [batchAlphaMomentENN_eq_sum_hellingerIntegral hα]
  have hterm : iidBatchPMF n (p θ) x *
      hellingerIntegral α (p θ).toMeasure (pHat x).toMeasure = ⊤ := by
    rw [hellingerIntegral_eq_top_of_zero hα hy hhat, ENNReal.mul_top hx]
  exact eq_top_iff.2 (hterm ▸ Finset.single_le_sum (f := fun x' ↦ iidBatchPMF n (p θ) x' *
    hellingerIntegral α (p θ).toMeasure (pHat x').toMeasure) (fun _ _ ↦ bot_le) (Finset.mem_univ x))

/-- Support-general bridge between `batchAlphaRegretENN` and `ENNReal.ofReal (batchAlphaRegret)`. -/
theorem batchAlphaRegretENN_eq_ofReal_of_support {n : ℕ} {α : ℝ} (hα : 1 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hsupp : ∀ x y, iidBatchPMF n (p θ) x ≠ 0 → p θ y ≠ 0 → pHat x y ≠ 0) :
    batchAlphaRegretENN α p pHat θ = ENNReal.ofReal (batchAlphaRegret α p pHat θ) := by
  have hmom_eq := batchAlphaMomentENN_eq_ofReal_of_support hα p pHat θ hsupp
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (batchAlphaMoment α p pHat θ) :=
    hmom_eq ▸ one_le_batchAlphaMomentENN hα p pHat θ
  have hnn : 0 ≤ batchAlphaMoment α p pHat θ := by
    rw [batchAlphaMoment_def]; exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x) (pmfRenyiSum_nonneg α (p θ) (pHat x))
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hnn] at h1
  rw [batchAlphaRegretENN_def, renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne',
    ← batchAlphaMomentENN_def, hmom_eq, ENNReal.log_ofReal_of_pos (zero_lt_one.trans_le h1),
    ← EReal.coe_mul, EReal.real_coe_toENNReal, batchAlphaRegret_def]

/-- Whenever $\hat{p}(y \mid x^n) = 0$ on a pair with $p_\theta(x^n) p_\theta(y) > 0$,
`batchAlphaRegretENN α p pHat θ = ⊤` for all $\alpha > 1$. -/
theorem batchAlphaRegretENN_eq_top_of_exists_zero {n : ℕ} {α : ℝ} (hα : 1 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hzero : ∃ x y, iidBatchPMF n (p θ) x ≠ 0 ∧ p θ y ≠ 0 ∧ pHat x y = 0) :
    batchAlphaRegretENN α p pHat θ = ⊤ := by
  rw [batchAlphaRegretENN_def, renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne',
    ← batchAlphaMomentENN_def, batchAlphaMomentENN_eq_top_of_exists_zero hα p pHat θ hzero,
    ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.2 (sub_pos.2 hα)), EReal.toENNReal_top]

/-- **Bridge of batch $\alpha$-regret to conditional Rényi divergence** (Eqs. (46)–(47)). -/
theorem ofReal_batchAlphaRegret_eq_renyiDiv {n : ℕ} {α : ℝ} (hα : 1 < α) (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    ENNReal.ofReal (batchAlphaRegret α p pHat θ) =
      renyiDiv (ENNReal.ofReal α) ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
        ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat) := by
  rw [← batchAlphaRegretENN_def]
  exact (batchAlphaRegretENN_eq_ofReal_of_support hα p pHat θ fun x y _ _ h0 ↦ by
    have := hpHat x y; simp [h0] at this).symm

end ENN

end BatchAlphaRegret

/-! ### Limits of batch $\alpha$-regret as $\alpha \to 1^+$ and $\alpha \to \infty$ -/

section AlphaRegretLimits

variable [Fintype X]

/-- Support-general derivative of `α ↦ batchAlphaMoment α p pHat θ` at $\alpha = 1$ equals
`batchRegret p pHat θ`. -/
theorem hasDerivAt_batchAlphaMoment_one_of_support {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hsupp : ∀ x y, iidBatchPMF n (p θ) x ≠ 0 → p θ y ≠ 0 → pHat x y ≠ 0) :
    HasDerivAt (fun α : ℝ ↦ batchAlphaMoment α p pHat θ) (batchRegret p pHat θ) 1 := by
  rw [batchRegret_def]; simp_rw [batchAlphaMoment_def, pmfRenyiSum_def]
  refine HasDerivAt.fun_sum fun x _ ↦ ?_
  by_cases hx : iidBatchPMF n (p θ) x = 0
  · simp [hx, hasDerivAt_const]
  · refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun y _ ↦ ?_)
    by_cases hy : p θ y = 0
    · simp [hy, hasDerivAt_const]
    · have hp_pos : 0 < (p θ y).toReal :=
        ENNReal.toReal_pos hy ((p θ).apply_ne_top y)
      have hpHat_pos : 0 < (pHat x y).toReal :=
        ENNReal.toReal_pos (hsupp x y hx hy) ((pHat x).apply_ne_top y)
      have hsub : HasDerivAt (fun α : ℝ ↦ α - 1) 1 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)
      have hrpow : HasDerivAt (fun α : ℝ ↦ ((p θ y).toReal / (pHat x y).toReal) ^ (α - 1))
          (Real.log ((p θ y).toReal / (pHat x y).toReal)) 1 := by
        convert hsub.const_rpow (div_pos hp_pos hpHat_pos) using 1; simp
      exact hrpow.const_mul (p θ y).toReal

/-- Derivative of `α ↦ batchAlphaMoment α p pHat θ` at $\alpha = 1$ equals `batchRegret`. -/
theorem hasDerivAt_batchAlphaMoment_one {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (_hp : ∀ y : X, 0 < (p θ y).toReal) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    HasDerivAt (fun α : ℝ ↦ batchAlphaMoment α p pHat θ) (batchRegret p pHat θ) 1 :=
  hasDerivAt_batchAlphaMoment_one_of_support p pHat θ fun x y _ _ ↦ by
    intro h0; exact (hpHat x y).ne' (by simp [h0])

/-- **Support-general limit $\alpha \to 1$ of batch $\alpha$-regret**
(Section V, `ITW25_final.tex:254`). -/
theorem tendsto_batchAlphaRegret_nhdsNE_one_of_support {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hsupp : ∀ x y, iidBatchPMF n (p θ) x ≠ 0 → p θ y ≠ 0 → pHat x y ≠ 0) :
    Tendsto (fun α : ℝ ↦ batchAlphaRegret α p pHat θ) (𝓝[≠] 1) (𝓝 (batchRegret p pHat θ)) := by
  let g : ℝ → ℝ := fun α ↦ Real.log (batchAlphaMoment α p pHat θ)
  have hgd : HasDerivAt g (batchRegret p pHat θ) 1 := by
    simpa [g] using (hasDerivAt_batchAlphaMoment_one_of_support p pHat θ hsupp).log (by simp)
  have heq : slope g 1 = fun α : ℝ ↦ batchAlphaRegret α p pHat θ := by
    ext α; simp [slope, g, batchAlphaRegret_def]
  rw [← heq]; exact hasDerivAt_iff_tendsto_slope.1 hgd

/-- **Limit $\alpha \to 1$ of batch $\alpha$-regret** (Section V, `ITW25_final.tex:254`). -/
theorem tendsto_batchAlphaRegret_nhdsNE_one {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (_hp : ∀ y : X, 0 < (p θ y).toReal) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    Tendsto (fun α : ℝ ↦ batchAlphaRegret α p pHat θ) (𝓝[≠] 1) (𝓝 (batchRegret p pHat θ)) :=
  tendsto_batchAlphaRegret_nhdsNE_one_of_support p pHat θ fun x y _ _ ↦ by
    intro h0; exact (hpHat x y).ne' (by simp [h0])

/-- **Support-general right-hand limit $\alpha \to 1^+$ of batch $\alpha$-regret**
(Section V, `ITW25_final.tex:254`). -/
theorem tendsto_batchAlphaRegret_nhdsWithin_one_of_support {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hsupp : ∀ x y, iidBatchPMF n (p θ) x ≠ 0 → p θ y ≠ 0 → pHat x y ≠ 0) :
    Tendsto (fun α : ℝ ↦ batchAlphaRegret α p pHat θ) (𝓝[>] 1) (𝓝 (batchRegret p pHat θ)) :=
  (tendsto_batchAlphaRegret_nhdsNE_one_of_support p pHat θ hsupp).mono_left
    (nhdsWithin_mono 1 fun _ hα ↦ ne_of_gt hα)

/-- **Right-hand limit $\alpha \to 1^+$ of batch $\alpha$-regret**
(Section V, `ITW25_final.tex:254`). -/
theorem tendsto_batchAlphaRegret_nhdsWithin_one {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hp : ∀ y : X, 0 < (p θ y).toReal) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    Tendsto (fun α : ℝ ↦ batchAlphaRegret α p pHat θ) (𝓝[>] 1) (𝓝 (batchRegret p pHat θ)) :=
  (tendsto_batchAlphaRegret_nhdsNE_one p pHat θ hp hpHat).mono_left
    (nhdsWithin_mono 1 fun _ hα ↦ ne_of_gt hα)

/-- **Worst-case batch regret** (Eq. (48)). -/
def worstCaseBatchRegret [Nonempty X] {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun xy : (Fin n → X) × X ↦
    Real.log ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal)

/-- **Worst-case non-batched regret** (Eq. (49)). -/
def worstCaseNonBatchedRegret [Nonempty X] (p : Θ → PMF X) (qHat : PMF X) (θ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun y : X ↦
    Real.log ((p θ y).toReal / (qHat y).toReal)

theorem worstCaseBatchRegret_const [Nonempty X] {n : ℕ} (p : Θ → PMF X)
    (qHat : PMF X) (θ : Θ) :
    worstCaseBatchRegret p (fun _ : Fin n → X ↦ qHat) θ =
      worstCaseNonBatchedRegret p qHat θ := by
  dsimp [worstCaseBatchRegret, worstCaseNonBatchedRegret]
  refine le_antisymm (Finset.sup'_le _ _ fun xy _ ↦
    Finset.le_sup' (fun y : X ↦ Real.log ((p θ y).toReal / (qHat y).toReal))
      (Finset.mem_univ xy.2)) ?_
  obtain ⟨y₀⟩ := ‹Nonempty X›
  exact Finset.sup'_le _ _ fun y _ ↦
    Finset.le_sup' (fun xy : (Fin n → X) × X ↦ Real.log ((p θ xy.2).toReal / (qHat xy.2).toReal))
      (Finset.mem_univ ((fun _ ↦ y₀), y))

/-- **Limit $\alpha \to \infty$ of batch $\alpha$-regret** (Eq. (48)). -/
theorem tendsto_batchAlphaRegret_atTop [Nonempty X] {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ)
    (hp : ∀ y : X, 0 < (p θ y).toReal) (hpHat : ∀ x y, 0 < (pHat x y).toReal) :
    Tendsto (fun α : ℝ ↦ batchAlphaRegret α p pHat θ) atTop
      (𝓝 (worstCaseBatchRegret p pHat θ)) := by
  set W : ℝ := worstCaseBatchRegret p pHat θ
  set M : ℝ := Real.exp W
  have hM_pos : 0 < M := Real.exp_pos W
  obtain ⟨⟨x₀, y₀⟩, _, hxy₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun xy : (Fin n → X) × X ↦ Real.log ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal))
  have hM_eq : M = (p θ y₀).toReal / (pHat x₀ y₀).toReal := by
    rw [show M = Real.exp W from rfl, show W = Real.log _ from hxy₀,
      Real.exp_log (div_pos (hp y₀) (hpHat x₀ y₀))]
  have hratio_le : ∀ x y, (p θ y).toReal / (pHat x y).toReal ≤ M := fun x y ↦
    (Real.log_le_iff_le_exp (div_pos (hp y) (hpHat x y))).1 <|
      Finset.le_sup' (fun xy : (Fin n → X) × X ↦
        Real.log ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal)) (Finset.mem_univ (x, y))
  set c₀ : ℝ := (iidBatchPMF n (p θ) x₀).toReal * (p θ y₀).toReal
  have hc₀_pos : 0 < c₀ := mul_pos (iidBatchPMF_toReal_pos hp x₀) (hp y₀)
  have hupper : ∀ᶠ α : ℝ in atTop, batchAlphaRegret α p pHat θ ≤ W := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hα1 : 0 < α - 1 := sub_pos.2 hα
    have hmom_le : batchAlphaMoment α p pHat θ ≤ M ^ (α - 1) := by
      calc batchAlphaMoment α p pHat θ
          ≤ ∑ x : Fin n → X, (iidBatchPMF n (p θ) x).toReal *
              ∑ y : X, (p θ y).toReal * M ^ (α - 1) := by
            rw [batchAlphaMoment_def]
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (by
              rw [pmfRenyiSum_def]
              exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (div_nonneg (hp y).le (hpHat x y).le) (hratio_le x y) hα1.le)
                (hp y).le) (iidBatchPMF_toReal_nonneg n (p θ) x)
        _ = M ^ (α - 1) := by simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [batchAlphaRegret_def]
    calc (α - 1)⁻¹ * Real.log (batchAlphaMoment α p pHat θ)
        ≤ (α - 1)⁻¹ * Real.log (M ^ (α - 1)) := mul_le_mul_of_nonneg_left
          (Real.log_le_log (batchAlphaMoment_pos α p pHat θ hpHat) hmom_le) (inv_nonneg.2 hα1.le)
      _ = W := by rw [Real.log_rpow hM_pos, Real.log_exp, inv_mul_cancel_left₀ hα1.ne']
  have hlower : ∀ᶠ α : ℝ in atTop,
      (α - 1)⁻¹ * Real.log c₀ + W ≤ batchAlphaRegret α p pHat θ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hα1 : 0 < α - 1 := sub_pos.2 hα
    have hmom_ge : c₀ * M ^ (α - 1) ≤ batchAlphaMoment α p pHat θ := by
      have hy_ge : (p θ y₀).toReal * M ^ (α - 1) ≤ pmfRenyiSum α (p θ) (pHat x₀) := by
        rw [hM_eq, pmfRenyiSum_def]
        exact Finset.single_le_sum (fun y _ ↦ mul_nonneg (hp y).le
          (Real.rpow_nonneg (div_nonneg (hp y).le (hpHat x₀ y).le) _)) (Finset.mem_univ y₀)
      rw [batchAlphaMoment_def]
      refine (show c₀ * M ^ (α - 1) ≤ (iidBatchPMF n (p θ) x₀).toReal *
          pmfRenyiSum α (p θ) (pHat x₀) by
        dsimp [c₀]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hy_ge (iidBatchPMF_toReal_nonneg n (p θ) x₀)).trans ?_
      exact Finset.single_le_sum (fun x _ ↦ mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ) x)
        (pmfRenyiSum_nonneg α (p θ) (pHat x))) (Finset.mem_univ x₀)
    rw [batchAlphaRegret_def]
    calc (α - 1)⁻¹ * Real.log c₀ + W = (α - 1)⁻¹ * Real.log (c₀ * M ^ (α - 1)) := by
          rw [Real.log_mul hc₀_pos.ne' (Real.rpow_pos_of_pos hM_pos _).ne',
            Real.log_rpow hM_pos, Real.log_exp, mul_add, inv_mul_cancel_left₀ hα1.ne']
      _ ≤ (α - 1)⁻¹ * Real.log (batchAlphaMoment α p pHat θ) := mul_le_mul_of_nonneg_left
          (Real.log_le_log (mul_pos hc₀_pos (Real.rpow_pos_of_pos hM_pos _)) hmom_ge)
          (inv_nonneg.2 hα1.le)
  have hlim_low : Tendsto (fun α : ℝ ↦ (α - 1)⁻¹ * Real.log c₀ + W) atTop (𝓝 W) := by
    have hinv : Tendsto (fun α : ℝ ↦ (α - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using (hinv.mul_const (Real.log c₀)).add tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlower hupper

section WorstCaseENN

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Canonical `ℝ≥0∞`-valued worst-case batch regret** ($D_\infty(Y \Vert \hat{Y} \mid X^n)$,
Eqs. (48)–(49)) defined via `InformationTheory.renyiDiv ⊤`. -/
def worstCaseBatchRegretENN {n : ℕ} (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    ℝ≥0∞ :=
  renyiDiv ⊤ ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
    ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat)

theorem worstCaseBatchRegretENN_def {n : ℕ} (p : Θ → PMF X) (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    worstCaseBatchRegretENN p pHat θ =
      renyiDiv ⊤ ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
        ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat) := by rfl

omit [Fintype X] [MeasurableSingletonClass X] in
/-- **Canonical `ℝ≥0∞`-valued worst-case non-batched regret** ($D_\infty(Y \Vert \hat{Y})$,
Eqs. (48)–(49)) defined via `InformationTheory.renyiDiv ⊤`. -/
def worstCaseNonBatchedRegretENN (p : Θ → PMF X) (qHat : PMF X) (θ : Θ) : ℝ≥0∞ :=
  renyiDiv ⊤ (p θ).toMeasure qHat.toMeasure

omit [Fintype X] [MeasurableSingletonClass X] in
theorem worstCaseNonBatchedRegretENN_def (p : Θ → PMF X) (qHat : PMF X) (θ : Θ) :
    worstCaseNonBatchedRegretENN p qHat θ = renyiDiv ⊤ (p θ).toMeasure qHat.toMeasure := by rfl

private theorem prod_le_smul_compProd_iff {n : ℕ} (q : PMF X) (pHat : (Fin n → X) → PMF X)
    (M : ℝ≥0∞) :
    (iidBatchPMF n q).toMeasure.prod q.toMeasure ≤
      M • ((iidBatchPMF n q).toMeasure ⊗ₘ Kernel.ofPMF pHat) ↔
      ∀ x y, iidBatchPMF n q x ≠ 0 → q y ≤ M * pHat x y := by
  refine ⟨fun h x y hx ↦ ?_, fun h ↦ Measure.le_iff.2 fun s _ ↦ ?_⟩
  · have hxy := h {(x, y)}
    rw [smul_apply, smul_eq_mul, prod_iidBatchPMF_singleton,
      compProd_iidBatchPMF_ofPMF_singleton, ← mul_assoc, mul_comm M, mul_assoc] at hxy
    exact (ENNReal.mul_le_mul_iff_right hx ((iidBatchPMF n q).apply_ne_top x)).1 hxy
  · classical
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    refine Finset.sum_le_sum fun xy _ ↦ ?_
    rw [smul_apply, smul_eq_mul, prod_iidBatchPMF_singleton, compProd_iidBatchPMF_ofPMF_singleton]
    by_cases hx : iidBatchPMF n q xy.1 = 0
    · simp [hx]
    · calc iidBatchPMF n q xy.1 * q xy.2
          ≤ iidBatchPMF n q xy.1 * (M * pHat xy.1 xy.2) := mul_le_mul_right (h xy.1 xy.2 hx) _
        _ = M * (iidBatchPMF n q xy.1 * pHat xy.1 xy.2) := by ring

omit [Fintype X] in
private theorem pmf_toMeasure_le_smul_iff [Finite X] (q r : PMF X) (M : ℝ≥0∞) :
    q.toMeasure ≤ M • r.toMeasure ↔ ∀ y : X, q y ≤ M * r y := by
  refine ⟨fun h y ↦ ?_, fun h ↦ Measure.le_iff.2 fun s _ ↦ ?_⟩
  · simpa [smul_apply, smul_eq_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] using h {y}
  · classical
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    simpa [smul_apply, smul_eq_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] using h y

/-- A batch-independent predictor $\hat{p}(\cdot \mid x^n) = \hat{q}$ has identical `ℝ≥0∞`
worst-case batch and non-batched regret. -/
theorem worstCaseBatchRegretENN_const {n : ℕ} (p : Θ → PMF X) (qHat : PMF X) (θ : Θ) :
    worstCaseBatchRegretENN p (fun _ : Fin n → X ↦ qHat) θ =
      worstCaseNonBatchedRegretENN p qHat θ := by
  rw [worstCaseBatchRegretENN_def, worstCaseNonBatchedRegretENN_def, renyiDiv_top, renyiDiv_top]
  obtain ⟨x₀, hx₀⟩ := (iidBatchPMF n (p θ)).support_nonempty
  have hx₀' : iidBatchPMF n (p θ) x₀ ≠ 0 := ((iidBatchPMF n (p θ)).mem_support_iff x₀).1 hx₀
  set a := maxDiv ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
    ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF (fun _ : Fin n → X ↦ qHat))
  set b := maxDiv (p θ).toMeasure qHat.toMeasure
  have hiff : ∀ c ≠ ⊤, a ≤ c ↔ b ≤ c := fun c hc ↦ by
    rw [maxDiv_le_iff hc, maxDiv_le_iff hc, prod_le_smul_compProd_iff, pmf_toMeasure_le_smul_iff]
    exact ⟨fun h y ↦ h x₀ y hx₀', fun h _ y _ ↦ h y⟩
  exact le_antisymm
    ((eq_or_ne b ⊤).elim (fun h ↦ h ▸ le_top) fun h ↦ (hiff _ h).2 le_rfl)
    ((eq_or_ne a ⊤).elim (fun h ↦ h ▸ le_top) fun h ↦ (hiff _ h).1 le_rfl)

/-- For any batch $x_0 \in X^n$ in the support of $p_\theta^{\otimes n}$, the non-batched
worst-case regret of $\hat{p}(\cdot \mid x_0)$ is bounded above by the batch worst-case regret of
$\hat{p}$ at $\theta$. -/
theorem worstCaseNonBatchedRegretENN_le_worstCaseBatchRegretENN {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) {x₀ : Fin n → X} (hx₀ : iidBatchPMF n (p θ) x₀ ≠ 0) :
    worstCaseNonBatchedRegretENN p (pHat x₀) θ ≤ worstCaseBatchRegretENN p pHat θ := by
  rw [worstCaseNonBatchedRegretENN_def, worstCaseBatchRegretENN_def, renyiDiv_top, renyiDiv_top]
  set c := maxDiv ((iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure)
    ((iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat)
  rcases eq_or_ne c ⊤ with hc_top | hc_top
  · rw [hc_top]; exact le_top
  · rw [maxDiv_le_iff hc_top, pmf_toMeasure_le_smul_iff]
    exact fun y ↦ (prod_le_smul_compProd_iff (p θ) pHat _).1 ((maxDiv_le_iff hc_top).1 le_rfl)
      x₀ y hx₀

/-- **Minimax equivalence between worst-case batch regret and worst-case non-batched regret**
(Eq. (49)): whenever $\{p_\theta : \theta \in \Theta\}$ shares a common-support
training batch $x_0 \in X^n$,
$\inf_{\hat{p}} \sup_\theta D_\infty(Y \Vert \hat{Y} \mid X^n) =
  \inf_{\hat{q}} \sup_\theta D_\infty(Y \Vert \hat{Y})$. -/
theorem minimaxWorstCaseBatchRegret_eq_nonBatched {n : ℕ} (p : Θ → PMF X)
    (hsupp : ∃ x₀ : Fin n → X, ∀ θ : Θ, iidBatchPMF n (p θ) x₀ ≠ 0) :
    (⨅ pHat : (Fin n → X) → PMF X, ⨆ θ : Θ, worstCaseBatchRegretENN p pHat θ) =
      ⨅ qHat : PMF X, ⨆ θ : Θ, worstCaseNonBatchedRegretENN p qHat θ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun qHat ↦ iInf_le_of_le (fun _ : Fin n → X ↦ qHat) ?_
    simp_rw [worstCaseBatchRegretENN_const]; exact le_rfl
  · obtain ⟨x₀, hx₀⟩ := hsupp
    refine le_iInf fun pHat ↦ iInf_le_of_le (pHat x₀) ?_
    exact iSup_mono fun θ ↦
      worstCaseNonBatchedRegretENN_le_worstCaseBatchRegretENN p pHat θ (hx₀ θ)

/-- **Unconditional limit $\alpha \to 1^+$ of canonical `ℝ≥0∞`-valued batch $\alpha$-regret**
(Section V, `ITW25_final.tex:254`):
for every family $p$, arbitrary conditional predictor $\hat{p}$, and parameter $\theta$,
$\lim_{\alpha \to 1^+} R_\alpha(\hat{p}, \theta) = R(\hat{p}, \theta)$ in `[0, ∞]`. -/
theorem tendsto_batchAlphaRegretENN_nhdsWithin_one {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    Tendsto (fun α : ℝ ↦ batchAlphaRegretENN α p pHat θ) (𝓝[>] 1)
      (𝓝 (batchRegretENN p pHat θ)) := by
  by_cases hsupp : ∀ x y, iidBatchPMF n (p θ) x ≠ 0 → p θ y ≠ 0 → pHat x y ≠ 0
  · rw [batchRegretENN_eq_ofReal_batchRegret p pHat θ hsupp]
    have hcont : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (batchAlphaRegret α p pHat θ)) (𝓝[>] 1)
        (𝓝 (ENNReal.ofReal (batchRegret p pHat θ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_batchAlphaRegret_nhdsWithin_one_of_support p pHat θ hsupp)
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
    exact (batchAlphaRegretENN_eq_ofReal_of_support hα p pHat θ hsupp).symm
  · push Not at hsupp
    rw [batchRegretENN_eq_top_of_exists_zero p pHat θ hsupp]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
    exact (batchAlphaRegretENN_eq_top_of_exists_zero hα p pHat θ hsupp).symm

/-- **Unconditional limit $\alpha \to \infty$ of canonical `ℝ≥0∞`-valued batch $\alpha$-regret**
(Eq. (48), `ITW25_final.tex:258`):
for every family $p$, arbitrary conditional predictor $\hat{p}$, and parameter $\theta$,
$\lim_{\alpha \to \infty} R_\alpha(\hat{p}, \theta) = D_\infty(Y \Vert \hat{Y} \mid X^n)$
in `[0, ∞]`. -/
theorem tendsto_batchAlphaRegretENN_atTop {n : ℕ} (p : Θ → PMF X)
    (pHat : (Fin n → X) → PMF X) (θ : Θ) :
    Tendsto (fun α : ℝ ↦ batchAlphaRegretENN α p pHat θ) atTop
      (𝓝 (worstCaseBatchRegretENN p pHat θ)) := by
  by_cases hsupp : ∀ x y, iidBatchPMF n (p θ) x ≠ 0 → p θ y ≠ 0 → pHat x y ≠ 0
  · let S : Finset ((Fin n → X) × X) :=
      Finset.univ.filter fun xy ↦ iidBatchPMF n (p θ) xy.1 ≠ 0 ∧ p θ xy.2 ≠ 0
    obtain ⟨x_init, hx_init⟩ := (iidBatchPMF n (p θ)).support_nonempty
    obtain ⟨y_init, hy_init⟩ := (p θ).support_nonempty
    have hS : S.Nonempty := ⟨(x_init, y_init), Finset.mem_filter.2
      ⟨Finset.mem_univ _, ((iidBatchPMF n (p θ)).mem_support_iff x_init).1 hx_init,
        ((p θ).mem_support_iff y_init).1 hy_init⟩⟩
    let W : ℝ := S.sup' hS fun xy : (Fin n → X) × X ↦
      Real.log ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal)
    let M : ℝ := Real.exp W
    have hM_pos : 0 < M := Real.exp_pos W
    obtain ⟨⟨x₀, y₀⟩, hxy₀S, hxy₀⟩ := Finset.exists_mem_eq_sup' hS
      (fun xy : (Fin n → X) × X ↦ Real.log ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal))
    have hx₀_ne : iidBatchPMF n (p θ) x₀ ≠ 0 := (Finset.mem_filter.1 hxy₀S).2.1
    have hy₀_ne : p θ y₀ ≠ 0 := (Finset.mem_filter.1 hxy₀S).2.2
    have hx₀_pos : 0 < (iidBatchPMF n (p θ) x₀).toReal :=
      ENNReal.toReal_pos hx₀_ne ((iidBatchPMF n (p θ)).apply_ne_top x₀)
    have hy₀_pos : 0 < (p θ y₀).toReal :=
      ENNReal.toReal_pos hy₀_ne ((p θ).apply_ne_top y₀)
    have hpHat₀_pos : 0 < (pHat x₀ y₀).toReal :=
      ENNReal.toReal_pos (hsupp x₀ y₀ hx₀_ne hy₀_ne) ((pHat x₀).apply_ne_top y₀)
    have hM_eq : M = (p θ y₀).toReal / (pHat x₀ y₀).toReal := by
      rw [show M = Real.exp W from rfl, show W = Real.log _ from hxy₀,
        Real.exp_log (div_pos hy₀_pos hpHat₀_pos)]
    have hratio_le : ∀ xy ∈ S, (p θ xy.2).toReal / (pHat xy.1 xy.2).toReal ≤ M :=
      fun xy hxy ↦ by
        have hx_ne : iidBatchPMF n (p θ) xy.1 ≠ 0 := (Finset.mem_filter.1 hxy).2.1
        have hy_ne : p θ xy.2 ≠ 0 := (Finset.mem_filter.1 hxy).2.2
        have hy_pos : 0 < (p θ xy.2).toReal :=
          ENNReal.toReal_pos hy_ne ((p θ).apply_ne_top xy.2)
        have hq_pos : 0 < (pHat xy.1 xy.2).toReal :=
          ENNReal.toReal_pos (hsupp xy.1 xy.2 hx_ne hy_ne) ((pHat xy.1).apply_ne_top xy.2)
        exact (Real.log_le_iff_le_exp (div_pos hy_pos hq_pos)).1 <|
          Finset.le_sup' (fun z : (Fin n → X) × X ↦
            Real.log ((p θ z.2).toReal / (pHat z.1 z.2).toReal)) hxy
    have hsum_S_p :
        ∑ xy ∈ S, (iidBatchPMF n (p θ) xy.1).toReal * (p θ xy.2).toReal = 1 := by
      calc ∑ xy ∈ S, (iidBatchPMF n (p θ) xy.1).toReal * (p θ xy.2).toReal
          = ∑ xy : (Fin n → X) × X,
              (iidBatchPMF n (p θ) xy.1).toReal * (p θ xy.2).toReal := by
            refine Finset.sum_subset (Finset.subset_univ _) fun xy _ hnot ↦ ?_
            have h' : iidBatchPMF n (p θ) xy.1 = 0 ∨ p θ xy.2 = 0 := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
                not_and_or, not_not] at hnot
              exact hnot
            rcases h' with hx | hy
            · simp [hx]
            · simp [hy]
        _ = ∑ x : Fin n → X, ∑ y : X,
              (iidBatchPMF n (p θ) x).toReal * (p θ y).toReal := Fintype.sum_prod_type _
        _ = 1 := by
            simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
    have hW_nonneg : 0 ≤ W := by
      by_contra hW_neg
      have hM_lt : M < 1 := Real.exp_lt_one_iff.2 (not_le.1 hW_neg)
      have hlt : ∑ xy ∈ S, (iidBatchPMF n (p θ) xy.1).toReal * (p θ xy.2).toReal <
          ∑ xy ∈ S, (iidBatchPMF n (p θ) xy.1).toReal * (pHat xy.1 xy.2).toReal := by
        refine Finset.sum_lt_sum (fun xy hxy ↦ ?_) ⟨(x₀, y₀), hxy₀S, ?_⟩
        · have hx_ne : iidBatchPMF n (p θ) xy.1 ≠ 0 := (Finset.mem_filter.1 hxy).2.1
          have hy_ne : p θ xy.2 ≠ 0 := (Finset.mem_filter.1 hxy).2.2
          have hq_pos : 0 < (pHat xy.1 xy.2).toReal :=
            ENNReal.toReal_pos (hsupp xy.1 xy.2 hx_ne hy_ne) ((pHat xy.1).apply_ne_top xy.2)
          have hle : (p θ xy.2).toReal ≤ M * (pHat xy.1 xy.2).toReal :=
            (div_le_iff₀ hq_pos).1 (hratio_le xy hxy)
          have hle' : (p θ xy.2).toReal ≤ (pHat xy.1 xy.2).toReal :=
            hle.trans (mul_le_of_le_one_left hq_pos.le hM_lt.le)
          exact mul_le_mul_of_nonneg_left hle' (iidBatchPMF_toReal_nonneg n (p θ) xy.1)
        · have hle : (p θ y₀).toReal ≤ M * (pHat x₀ y₀).toReal :=
            (div_le_iff₀ hpHat₀_pos).1 (hratio_le (x₀, y₀) hxy₀S)
          have hlt' : (p θ y₀).toReal < (pHat x₀ y₀).toReal :=
            hle.trans_lt (mul_lt_of_lt_one_left hpHat₀_pos hM_lt)
          exact mul_lt_mul_of_pos_left hlt' hx₀_pos
      have hle_one :
          ∑ xy ∈ S, (iidBatchPMF n (p θ) xy.1).toReal * (pHat xy.1 xy.2).toReal ≤ 1 := by
        calc ∑ xy ∈ S, (iidBatchPMF n (p θ) xy.1).toReal * (pHat xy.1 xy.2).toReal
            ≤ ∑ xy : (Fin n → X) × X,
                (iidBatchPMF n (p θ) xy.1).toReal * (pHat xy.1 xy.2).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                mul_nonneg (iidBatchPMF_toReal_nonneg _ _ _) ENNReal.toReal_nonneg
          _ = ∑ x : Fin n → X, ∑ y : X,
                (iidBatchPMF n (p θ) x).toReal * (pHat x y).toReal := Fintype.sum_prod_type _
          _ = 1 := by
              simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
      linarith
    have hworst_eq : worstCaseBatchRegretENN p pHat θ = ENNReal.ofReal W := by
      rw [worstCaseBatchRegretENN_def, renyiDiv_top]
      set μ := (iidBatchPMF n (p θ)).toMeasure.prod (p θ).toMeasure
      set ν := (iidBatchPMF n (p θ)).toMeasure ⊗ₘ Kernel.ofPMF pHat
      have hiff : ∀ c : ℝ, 0 ≤ c → (maxDiv μ ν ≤ ENNReal.ofReal c ↔ W ≤ c) := fun c hc ↦ by
        rw [maxDiv_le_ofReal_iff hc, prod_le_smul_compProd_iff]
        refine ⟨fun h ↦ Finset.sup'_le _ _ fun xy hxy ↦ ?_, fun h x y hx ↦ ?_⟩
        · have hx_ne : iidBatchPMF n (p θ) xy.1 ≠ 0 := (Finset.mem_filter.1 hxy).2.1
          have hy_ne : p θ xy.2 ≠ 0 := (Finset.mem_filter.1 hxy).2.2
          have hy_pos : 0 < (p θ xy.2).toReal :=
            ENNReal.toReal_pos hy_ne ((p θ).apply_ne_top xy.2)
          have hq_pos : 0 < (pHat xy.1 xy.2).toReal :=
            ENNReal.toReal_pos (hsupp xy.1 xy.2 hx_ne hy_ne) ((pHat xy.1).apply_ne_top xy.2)
          have hxy' : (p θ xy.2).toReal ≤ Real.exp c * (pHat xy.1 xy.2).toReal := by
            have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ((pHat xy.1).apply_ne_top xy.2)) (h xy.1 xy.2 hx_ne)
            simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le] using hle
          exact (Real.log_le_iff_le_exp (div_pos hy_pos hq_pos)).2 ((div_le_iff₀ hq_pos).2 hxy')
        · by_cases hy : p θ y = 0
          · simp [hy]
          · have hxy_S : (x, y) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, hy⟩
            have hy_pos : 0 < (p θ y).toReal :=
              ENNReal.toReal_pos hy ((p θ).apply_ne_top y)
            have hq_pos : 0 < (pHat x y).toReal :=
              ENNReal.toReal_pos (hsupp x y hx hy) ((pHat x).apply_ne_top y)
            have hlog : Real.log ((p θ y).toReal / (pHat x y).toReal) ≤ c :=
              (Finset.le_sup' (fun z : (Fin n → X) × X ↦
                Real.log ((p θ z.2).toReal / (pHat z.1 z.2).toReal)) hxy_S).trans h
            have hreal : (p θ y).toReal ≤ Real.exp c * (pHat x y).toReal :=
              (div_le_iff₀ hq_pos).1 ((Real.log_le_iff_le_exp (div_pos hy_pos hq_pos)).1 hlog)
            have hofReal := ENNReal.ofReal_le_ofReal hreal
            rw [ENNReal.ofReal_mul (Real.exp_pos c).le,
              ENNReal.ofReal_toReal ((p θ).apply_ne_top y),
              ENNReal.ofReal_toReal ((pHat x).apply_ne_top y)] at hofReal
            exact hofReal
      have hle : maxDiv μ ν ≤ ENNReal.ofReal W := (hiff W hW_nonneg).2 le_rfl
      have hne_top : maxDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      have hW_le : W ≤ (maxDiv μ ν).toReal :=
        (hiff _ ENNReal.toReal_nonneg).1 (by simp [ENNReal.ofReal_toReal hne_top])
      exact le_antisymm hle
        (by simpa [ENNReal.ofReal_toReal hne_top] using ENNReal.ofReal_le_ofReal hW_le)
    have hmom_eq_sum : ∀ α : ℝ, batchAlphaMoment α p pHat θ =
        ∑ xy ∈ S, (iidBatchPMF n (p θ) xy.1).toReal * (p θ xy.2).toReal *
          ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal) ^ (α - 1) := fun α ↦ by
      rw [batchAlphaMoment_def]
      calc ∑ x : Fin n → X, (iidBatchPMF n (p θ) x).toReal * pmfRenyiSum α (p θ) (pHat x)
          = ∑ x : Fin n → X, ∑ y : X, (iidBatchPMF n (p θ) x).toReal *
              ((p θ y).toReal * ((p θ y).toReal / (pHat x y).toReal) ^ (α - 1)) := by
            refine Finset.sum_congr rfl fun x _ ↦ by rw [pmfRenyiSum_def, Finset.mul_sum]
        _ = ∑ xy : (Fin n → X) × X, (iidBatchPMF n (p θ) xy.1).toReal *
              ((p θ xy.2).toReal * ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal) ^ (α - 1)) :=
            (Fintype.sum_prod_type fun xy : (Fin n → X) × X ↦
              (iidBatchPMF n (p θ) xy.1).toReal * ((p θ xy.2).toReal *
                ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal) ^ (α - 1))).symm
        _ = ∑ xy ∈ S, (iidBatchPMF n (p θ) xy.1).toReal * (p θ xy.2).toReal *
              ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal) ^ (α - 1) := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun xy _ ↦ by ring
            · intro xy _ hnot
              have h' : iidBatchPMF n (p θ) xy.1 = 0 ∨ p θ xy.2 = 0 := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_and_or, not_not] at hnot
                exact hnot
              rcases h' with hx | hy
              · simp [hx]
              · simp [hy]
    set c₀ : ℝ := (iidBatchPMF n (p θ) x₀).toReal * (p θ y₀).toReal
    have hc₀_pos : 0 < c₀ := mul_pos hx₀_pos hy₀_pos
    have hupper : ∀ᶠ α : ℝ in atTop, batchAlphaRegret α p pHat θ ≤ W := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      have hα1 : 0 < α - 1 := sub_pos.2 hα
      have hmom_le : batchAlphaMoment α p pHat θ ≤ M ^ (α - 1) := by
        rw [hmom_eq_sum]
        calc ∑ xy ∈ S, (iidBatchPMF n (p θ) xy.1).toReal * (p θ xy.2).toReal *
                ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal) ^ (α - 1)
            ≤ ∑ xy ∈ S, (iidBatchPMF n (p θ) xy.1).toReal * (p θ xy.2).toReal * M ^ (α - 1) :=
              Finset.sum_le_sum fun xy hxy ↦ mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                  (hratio_le xy hxy) hα1.le)
                (mul_nonneg (iidBatchPMF_toReal_nonneg _ _ _) ENNReal.toReal_nonneg)
          _ = M ^ (α - 1) := by rw [← Finset.sum_mul, hsum_S_p, one_mul]
      have hmom_pos : 0 < batchAlphaMoment α p pHat θ := by
        have hterm_pos : 0 < c₀ * M ^ (α - 1) := mul_pos hc₀_pos (Real.rpow_pos_of_pos hM_pos _)
        have hterm_le : c₀ * M ^ (α - 1) ≤ batchAlphaMoment α p pHat θ := by
          rw [hmom_eq_sum]
          refine (show c₀ * M ^ (α - 1) ≤ (iidBatchPMF n (p θ) x₀).toReal * (p θ y₀).toReal *
              ((p θ y₀).toReal / (pHat x₀ y₀).toReal) ^ (α - 1) by
            rw [hM_eq]) |>.trans ?_
          exact Finset.single_le_sum
            (f := fun xy : (Fin n → X) × X ↦
              (iidBatchPMF n (p θ) xy.1).toReal * (p θ xy.2).toReal *
                ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal) ^ (α - 1))
            (fun xy _ ↦ mul_nonneg
              (mul_nonneg (iidBatchPMF_toReal_nonneg _ _ _) ENNReal.toReal_nonneg)
              (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))
            hxy₀S
        exact hterm_pos.trans_le hterm_le
      rw [batchAlphaRegret_def]
      calc (α - 1)⁻¹ * Real.log (batchAlphaMoment α p pHat θ)
          ≤ (α - 1)⁻¹ * Real.log (M ^ (α - 1)) := mul_le_mul_of_nonneg_left
            (Real.log_le_log hmom_pos hmom_le) (inv_nonneg.2 hα1.le)
        _ = W := by rw [Real.log_rpow hM_pos, Real.log_exp, inv_mul_cancel_left₀ hα1.ne']
    have hlower : ∀ᶠ α : ℝ in atTop,
        (α - 1)⁻¹ * Real.log c₀ + W ≤ batchAlphaRegret α p pHat θ := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      have hα1 : 0 < α - 1 := sub_pos.2 hα
      have hmom_ge : c₀ * M ^ (α - 1) ≤ batchAlphaMoment α p pHat θ := by
        rw [hmom_eq_sum]
        refine (show c₀ * M ^ (α - 1) ≤ (iidBatchPMF n (p θ) x₀).toReal * (p θ y₀).toReal *
            ((p θ y₀).toReal / (pHat x₀ y₀).toReal) ^ (α - 1) by
          rw [hM_eq]) |>.trans ?_
        exact Finset.single_le_sum
          (f := fun xy : (Fin n → X) × X ↦
            (iidBatchPMF n (p θ) xy.1).toReal * (p θ xy.2).toReal *
              ((p θ xy.2).toReal / (pHat xy.1 xy.2).toReal) ^ (α - 1))
          (fun xy _ ↦ mul_nonneg
            (mul_nonneg (iidBatchPMF_toReal_nonneg _ _ _) ENNReal.toReal_nonneg)
            (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))
          hxy₀S
      rw [batchAlphaRegret_def]
      calc (α - 1)⁻¹ * Real.log c₀ + W = (α - 1)⁻¹ * Real.log (c₀ * M ^ (α - 1)) := by
            rw [Real.log_mul hc₀_pos.ne' (Real.rpow_pos_of_pos hM_pos _).ne',
              Real.log_rpow hM_pos, Real.log_exp, mul_add, inv_mul_cancel_left₀ hα1.ne']
        _ ≤ (α - 1)⁻¹ * Real.log (batchAlphaMoment α p pHat θ) := mul_le_mul_of_nonneg_left
            (Real.log_le_log (mul_pos hc₀_pos (Real.rpow_pos_of_pos hM_pos _)) hmom_ge)
            (inv_nonneg.2 hα1.le)
    have hlim_low : Tendsto (fun α : ℝ ↦ (α - 1)⁻¹ * Real.log c₀ + W) atTop (𝓝 W) := by
      have hinv : Tendsto (fun α : ℝ ↦ (α - 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using (hinv.mul_const (Real.log c₀)).add tendsto_const_nhds
    have hlim_real : Tendsto (fun α : ℝ ↦ batchAlphaRegret α p pHat θ) atTop (𝓝 W) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlower hupper
    rw [hworst_eq]
    have hcont : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (batchAlphaRegret α p pHat θ)) atTop
        (𝓝 (ENNReal.ofReal W)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hlim_real
    refine hcont.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact (batchAlphaRegretENN_eq_ofReal_of_support hα p pHat θ hsupp).symm
  · push Not at hsupp
    obtain ⟨x, y, hx, hy, hq0⟩ := hsupp
    have htop : worstCaseBatchRegretENN p pHat θ = ⊤ := by
      rw [worstCaseBatchRegretENN_def, renyiDiv_top]
      by_contra hne
      have hle := (maxDiv_le_iff hne).1 le_rfl
      have hxy := (prod_le_smul_compProd_iff (p θ) pHat _).1 hle x y hx
      rw [hq0, mul_zero] at hxy
      exact hy (le_antisymm hxy zero_le)
    rw [htop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact (batchAlphaRegretENN_eq_top_of_exists_zero hα p pHat θ ⟨x, y, hx, hy, hq0⟩).symm

/-- **Counterexample showing `hsupp` is necessary in
`minimaxWorstCaseBatchRegret_eq_nonBatched`** (Eq. (49), `ITW25_final.tex:259`):
on $\Theta = \mathrm{Bool}$, $X = \mathrm{Bool}$, $n = 1$, and $p_\theta = \delta_\theta$,
the family has no common-support training batch $x_0$, and the minimax worst-case batch regret
equals $0$ while the minimax worst-case non-batched regret is at least $\log 2 > 0$. -/
theorem minimaxWorstCaseBatchRegret_eq_nonBatched_fails_without_hsupp :
    ∃ (p : Bool → PMF Bool),
      ¬ (∃ x₀ : Fin 1 → Bool, ∀ θ : Bool, iidBatchPMF 1 (p θ) x₀ ≠ 0) ∧
      (⨅ pHat : (Fin 1 → Bool) → PMF Bool, ⨆ θ : Bool, worstCaseBatchRegretENN p pHat θ) <
        ⨅ qHat : PMF Bool, ⨆ θ : Bool, worstCaseNonBatchedRegretENN p qHat θ := by
  refine ⟨PMF.pure, ?_, ?_⟩
  · rintro ⟨x₀, hx₀⟩
    have h1 := hx₀ (!(x₀ 0))
    simp [iidBatchPMF_apply, PMF.pure_apply] at h1
  · let pHatStar : (Fin 1 → Bool) → PMF Bool := fun x ↦ PMF.pure (x 0)
    have hbatch_zero :
        (⨅ pHat : (Fin 1 → Bool) → PMF Bool,
            ⨆ θ : Bool, worstCaseBatchRegretENN PMF.pure pHat θ) = 0 := by
      refine le_antisymm (iInf_le_of_le pHatStar ?_) zero_le
      refine iSup_le fun θ ↦ ?_
      rw [worstCaseBatchRegretENN_def, renyiDiv_top]
      have hle : maxDiv ((iidBatchPMF 1 (PMF.pure θ)).toMeasure.prod (PMF.pure θ).toMeasure)
          ((iidBatchPMF 1 (PMF.pure θ)).toMeasure ⊗ₘ Kernel.ofPMF pHatStar) ≤
          ENNReal.ofReal 0 := by
        rw [maxDiv_le_ofReal_iff le_rfl, prod_le_smul_compProd_iff]
        intro x y hx
        have hx0 : x 0 = θ := by
          by_contra hne
          apply hx
          simp [iidBatchPMF_apply, PMF.pure_apply, hne]
        dsimp [pHatStar]
        rw [hx0, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      simpa using hle
    have hnon_ge : ENNReal.ofReal (Real.log 2) ≤
        ⨅ qHat : PMF Bool, ⨆ θ : Bool, worstCaseNonBatchedRegretENN PMF.pure qHat θ := by
      refine le_iInf fun qHat ↦ ?_
      have hsum : (qHat true).toReal + (qHat false).toReal = 1 := by
        simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one qHat
      have hcases : (qHat true).toReal ≤ 1 / 2 ∨ (qHat false).toReal ≤ 1 / 2 := by
        by_contra h
        push Not at h
        linarith
      suffices h : ∃ θ : Bool,
          ENNReal.ofReal (Real.log 2) ≤ worstCaseNonBatchedRegretENN PMF.pure qHat θ by
        obtain ⟨θ, hθ⟩ := h
        exact hθ.trans (le_iSup (fun θ' ↦ worstCaseNonBatchedRegretENN PMF.pure qHat θ') θ)
      have hbound : ∀ θ : Bool, (qHat θ).toReal ≤ 1 / 2 →
          ENNReal.ofReal (Real.log 2) ≤ worstCaseNonBatchedRegretENN PMF.pure qHat θ := by
        intro θ hqθ
        rw [worstCaseNonBatchedRegretENN_def, renyiDiv_top]
        by_contra hlt
        push Not at hlt
        have hne : maxDiv (PMF.pure θ).toMeasure qHat.toMeasure ≠ ⊤ := hlt.ne_top
        set c : ℝ := (maxDiv (PMF.pure θ).toMeasure qHat.toMeasure).toReal
        have hc_lt : c < Real.log 2 := by
          rw [← ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)]
          simpa [c, ENNReal.ofReal_toReal hne] using hlt
        have hle := (maxDiv_le_ofReal_iff ENNReal.toReal_nonneg).1
          (ENNReal.ofReal_toReal hne).ge
        have hθ_le := (pmf_toMeasure_le_smul_iff (PMF.pure θ) qHat _).1 hle θ
        have h1 : (1 : ℝ) ≤ Real.exp c * (qHat θ).toReal := by
          have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (qHat.apply_ne_top θ)) hθ_le
          simpa [c, PMF.pure_apply, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (Real.exp_pos _).le] using htoReal
        have hexp : Real.exp c < 2 := by
          simpa [Real.exp_log two_pos] using Real.exp_lt_exp.2 hc_lt
        nlinarith [Real.exp_pos c]
      rcases hcases with hT | hF
      · exact ⟨true, hbound true hT⟩
      · exact ⟨false, hbound false hF⟩
    rw [hbatch_zero]
    exact (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).trans_le hnon_ge

end WorstCaseENN

end AlphaRegretLimits

end Papers.arxiv_2508_10282
