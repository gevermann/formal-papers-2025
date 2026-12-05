module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_22701.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.HasLaw
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.IncompleteBeta
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Resampling Companion and Difference-Quotient Bounds for Bulk Martingale Differences

Uncentered variance-proxy companion $\widetilde{V}_{n,k}$, mutual independence of linear
combinations $V_{n,k} + c\,\widetilde{V}_{n,k}$, self-contained resampling integral
representation for the bulk martingale differences $\widehat{\Delta}_{n,k}$, mean-value
difference-quotient bounds, and tail-sum $L^1$ estimates under standard Lean axioms
(`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.varianceProxyAux`,
  `Papers.arxiv_2510_22701.varianceProxyAux_nonneg`,
  `Papers.arxiv_2510_22701.varianceProxy_le_two_mul_varianceProxyAux`,
  `Papers.arxiv_2510_22701.measurable_varianceProxyAux`,
  `Papers.arxiv_2510_22701.integrable_varianceProxyAux`,
  `Papers.arxiv_2510_22701.integrable_varianceProxy_all`,
  `Papers.arxiv_2510_22701.integral_varianceProxyAux_eq_three_mul`,
  `Papers.arxiv_2510_22701.iIndepFun_varianceProxy_add_aux`: uncentered quadratic-variation
  companion $\widetilde{V}_{n,k} = (\Xi_k^2 / d^2)(X_k^2 + (\mathbb{E} X_k)^2)$, exact moment
  identity $\mathbb{E}\widetilde{V}_{n,k} = 3\,\mathbb{E}V_{n,k}$, and independence of
  $V_{n,k} + c\,\widetilde{V}_{n,k}$.
* `Papers.arxiv_2510_22701.expTailSum`, `Papers.arxiv_2510_22701.rpowDiffQuot`,
  `Papers.arxiv_2510_22701.rpowDiffQuot_bounds`,
  `Papers.arxiv_2510_22701.integrable_tail_rpow_diff`,
  `Papers.arxiv_2510_22701.martingaleDiff_eq_sum_integral_tail`: tail-sum decomposition of
  $\widehat{\Delta}_{n,k}$ and mean-value bounds on the $(1/d)$-th power difference quotient.
* `Papers.arxiv_2510_22701.abs_add_rpow_sub_le`, `Papers.arxiv_2510_22701.rpow_le_one_add`,
  `Papers.arxiv_2510_22701.abs_integral_tail_eq_k_le`,
  `Papers.arxiv_2510_22701.abs_integral_tail_gt_k_le`: $L^1$ resampling tail-difference
  estimates for $i = k$ and $i > k$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
* Section 3: definitions `\label{DXi}`, and
  Proposition 3.3.
* Section 7: resampling identity, difference-quotient bounds, and tail-sum
  $L^1$ estimates in the proof of Proposition 3.3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Uncentered Variance-Proxy Companion $\widetilde{V}_{n,k}$ -/

/-- Uncentered quadratic-variation companion
$\widetilde{V}_{n,k} = (\Xi_k^2 / d^2)(X_k^2 + (\mathbb{E} X_k)^2)$ controlling the additive
cross-term error in the martingale difference square approximation, satisfying
$\mathbb{E}\widetilde{V}_{n,k} = 3\,\mathbb{E}V_{n,k}$ for $1 \le k \le n$. -/
noncomputable def varianceProxyAux {n : ℕ} (d : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) : ℝ :=
  (xiSum n κ d k) ^ 2 / d ^ 2 * ((expStep k ω) ^ 2 + (expStepMean n k) ^ 2)

/-- Definitional unfolding of `varianceProxyAux`. -/
theorem varianceProxyAux_def {n : ℕ} (d : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) :
    varianceProxyAux d κ k ω =
      (xiSum n κ d k) ^ 2 / d ^ 2 * ((expStep k ω) ^ 2 + (expStepMean n k) ^ 2) := by rfl

/-- Pointwise non-negativity of `varianceProxyAux`. -/
theorem varianceProxyAux_nonneg {n : ℕ} (d : ℝ) (κ k : ℕ) (ω : ExpResampleSample n) :
    0 ≤ varianceProxyAux d κ k ω := by rw [varianceProxyAux_def]; positivity

/-- Pointwise domination $V_{n,k} \le 2\,\widetilde{V}_{n,k}$. -/
theorem varianceProxy_le_two_mul_varianceProxyAux {n : ℕ} (d : ℝ) (κ k : ℕ)
    (ω : ExpResampleSample n) :
    varianceProxy d κ k ω ≤ 2 * varianceProxyAux d κ k ω := by
  rw [varianceProxy_def, varianceProxyAux_def]
  have hsq : (expStep k ω - expStepMean n k) ^ 2 ≤
      2 * ((expStep k ω) ^ 2 + (expStepMean n k) ^ 2) := by
    nlinarith [sq_nonneg (expStep k ω + expStepMean n k)]
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)

/-- Measurability of `varianceProxyAux d κ k`. -/
theorem measurable_varianceProxyAux {n : ℕ} (d : ℝ) (κ k : ℕ) :
    Measurable (varianceProxyAux (n := n) d κ k) := by
  rw [show varianceProxyAux (n := n) d κ k = fun ω ↦
      (xiSum n κ d k) ^ 2 / d ^ 2 * ((expStep k ω) ^ 2 + (expStepMean n k) ^ 2) from
    funext (varianceProxyAux_def d κ k)]
  exact measurable_const.mul (((measurable_expStep k).pow_const 2).add measurable_const)

/-- Integrability of `varianceProxyAux` under `expResampleMeasure n`. -/
theorem integrable_varianceProxyAux (n κ k : ℕ) (d : ℝ) :
    Integrable (varianceProxyAux (n := n) d κ k) (expResampleMeasure n) := by
  rw [show varianceProxyAux (n := n) d κ k = fun ω ↦
      (xiSum n κ d k) ^ 2 / d ^ 2 * ((expStep k ω) ^ 2 + (expStepMean n k) ^ 2) from
    funext (varianceProxyAux_def d κ k)]
  exact ((integrable_pow_expStep n k 2).add (integrable_const _)).const_mul _

/-- Integrability of `varianceProxy d κ k` for all $n, \kappa, k \in \mathbb{N}$ under
`expResampleMeasure n`. -/
theorem integrable_varianceProxy_all (n κ k : ℕ) (d : ℝ) :
    Integrable (varianceProxy (n := n) d κ k) (expResampleMeasure n) := by
  have hmeas : Measurable (varianceProxy (n := n) d κ k) := by
    rw [show varianceProxy (n := n) d κ k = fun ω ↦
        (xiSum n κ d k) ^ 2 / d ^ 2 * (expStep k ω - expStepMean n k) ^ 2 from
      funext (varianceProxy_def d κ k)]
    exact measurable_const.mul (((measurable_expStep k).sub measurable_const).pow_const 2)
  refine ((integrable_varianceProxyAux n κ k d).const_mul 2).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by rw [varianceProxy_def]; positivity)]
  exact varianceProxy_le_two_mul_varianceProxyAux d κ k ω

/-- Exact expectation identity $\mathbb{E}\widetilde{V}_{n,k} = 3\,\mathbb{E}V_{n,k}$ for
$1 \le k \le n$. -/
theorem integral_varianceProxyAux_eq_three_mul {n κ k : ℕ} (d : ℝ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∫ ω, varianceProxyAux d κ k ω ∂expResampleMeasure n =
      3 * ∫ ω, varianceProxy d κ k ω ∂expResampleMeasure n := by
  rw [integral_varianceProxy d hk1 hkn]; simp_rw [varianceProxyAux_def]
  rw [integral_const_mul, integral_add (integrable_pow_expStep n k 2) (integrable_const _),
    integral_pow_expStep 2 hk1 hkn, integral_const, probReal_univ, one_smul,
    show expStepMean n k = (((n - k + 1 : ℕ) : ℝ) ^ 2)⁻¹ by simp [expStepMean_def, hk1, hkn],
    show (Nat.factorial 2 : ℝ) = 2 by norm_num]
  have ha : ((n - k + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  field_simp [ha]; ring

/-- Mutual independence of the linear combinations $V_{n,k} + c\,\widetilde{V}_{n,k}$ for
$k \in \{1, \dots, n\}$ under `expResampleMeasure n`. -/
theorem iIndepFun_varianceProxy_add_aux (n κ : ℕ) (d c : ℝ) :
    iIndepFun (fun k : Fin n ↦ fun ω ↦
      varianceProxy d κ (k.1 + 1) ω + c * varianceProxyAux d κ (k.1 + 1) ω)
      (expResampleMeasure n) := by
  let g : Fin n → ℝ → ℝ := fun k x ↦
    (xiSum n κ d (k.1 + 1)) ^ 2 / d ^ 2 * (x - expStepMean n (k.1 + 1)) ^ 2 +
      c * ((xiSum n κ d (k.1 + 1)) ^ 2 / d ^ 2 * (x ^ 2 + (expStepMean n (k.1 + 1)) ^ 2))
  have hg : ∀ k : Fin n, Measurable (g k) := fun k ↦
    (measurable_const.mul ((measurable_id.sub measurable_const).pow_const 2)).add
      (measurable_const.mul (measurable_const.mul ((measurable_id.pow_const 2).add
        measurable_const)))
  have hfun : (fun k : Fin n ↦ fun ω ↦
      varianceProxy d κ (k.1 + 1) ω + c * varianceProxyAux d κ (k.1 + 1) ω) =
      fun k ω ↦ g k (expStep (n := n) (k.1 + 1) ω) := by
    ext k ω; simp [g, varianceProxy_def, varianceProxyAux_def]
  rw [hfun]
  exact (iIndepFun_expStep n).comp g hg

/-! ### Section 2: Resampling Integral Representation and Difference Quotients -/

/-- Integrability of the pointwise difference of two integrable real-valued functions. -/
theorem integrable_fun_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun z ↦ f z - g z) μ := hf.sub hg

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun z ↦ ∑ i ∈ Finset.cons a s ha, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ z, (∑ i ∈ s, f i z) ∂μ = ∑ i ∈ s, ∫ z, f i z ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun z ↦ ∑ i ∈ Finset.cons a s ha, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z from
      funext fun _ ↦ Finset.sum_cons _, Finset.sum_cons,
      integral_add (hf a (Finset.mem_cons_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- First-coordinate realization of the $k$-th exponential increment $X_k$ on `ExpSample n`. -/
def expStepSample {n : ℕ} (k : ℕ) (x : ExpSample n) : ℝ := expStep k (x, x)

/-- Definitional unfolding of `expStepSample`. -/
theorem expStepSample_def {n : ℕ} (k : ℕ) (x : ExpSample n) :
    expStepSample k x = expStep k (x, x) := by rfl

/-- Tail increment sum $\sum_{j = k + 1}^i X_j$ on `ExpResampleSample n`. -/
def expTailSum {n : ℕ} (k i : ℕ) (z : ExpResampleSample n) : ℝ :=
  ∑ j ∈ Finset.Icc (k + 1) i, expStep j z

/-- Definitional unfolding of `expTailSum`. -/
theorem expTailSum_def {n : ℕ} (k i : ℕ) (z : ExpResampleSample n) :
    expTailSum k i z = ∑ j ∈ Finset.Icc (k + 1) i, expStep j z := by rfl

/-- Vanishing of the empty diagonal tail sum `expTailSum k k z`. -/
@[simp]
theorem expTailSum_self {n : ℕ} (k : ℕ) (z : ExpResampleSample n) : expTailSum k k z = 0 := by
  simp [expTailSum]

/-- First-coordinate realization of the tail increment sum $\sum_{j = k + 1}^i X_j$ on
`ExpSample n`. -/
def expTailSumSample {n : ℕ} (k i : ℕ) (x : ExpSample n) : ℝ := expTailSum k i (x, x)

/-- Definitional unfolding of `expTailSumSample`. -/
theorem expTailSumSample_def {n : ℕ} (k i : ℕ) (x : ExpSample n) :
    expTailSumSample k i x = expTailSum k i (x, x) := by rfl

/-- Identification of the resampled increment $X_k'$ with `expStepSample k z.2`. -/
theorem expStepCopy_eq_sample {n : ℕ} (k : ℕ) (z : ExpResampleSample n) :
    expStepCopy k z = expStepSample k z.2 := by simp [expStepSample, expStepCopy_def, expStep_def]

/-- Identification of the tail sum `expTailSum k i z` with `expTailSumSample k i z.1`. -/
theorem expTailSum_eq_sample {n : ℕ} (k i : ℕ) (z : ExpResampleSample n) :
    expTailSum k i z = expTailSumSample k i z.1 := by
  simp [expTailSum, expTailSumSample, expStep_def]

/-- Difference identity $Y_i - Y_k = \sum_{j = k + 1}^i X_j$ for $k \le i$. -/
theorem expTailSum_eq_sub {n k i : ℕ} (hki : k ≤ i) (z : ExpResampleSample n) :
    expTailSum k i z = expMatchedCost i z - expMatchedCost k z := by
  rw [expMatchedCost_def, expMatchedCost_def, expTailSum]
  have hunion : Finset.Icc 1 i = Finset.Icc 1 k ∪ Finset.Icc (k + 1) i := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) i) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]; ring

/-- Measurability of `expTailSum k i`. -/
theorem measurable_expTailSum {n : ℕ} (k i : ℕ) : Measurable (expTailSum (n := n) k i) :=
  Finset.measurable_sum _ fun j _ ↦ measurable_expStep j

/-- Measurability of `expTailSumSample k i`. -/
theorem measurable_expTailSumSample {n : ℕ} (k i : ℕ) :
    Measurable (expTailSumSample (n := n) k i) :=
  (measurable_expTailSum k i).comp (measurable_id.prodMk measurable_id)

/-- Measurability of `expStepSample k`. -/
theorem measurable_expStepSample {n : ℕ} (k : ℕ) : Measurable (expStepSample (n := n) k) :=
  (measurable_expStep k).comp (measurable_id.prodMk measurable_id)

/-- Almost-sure non-negativity of `expTailSum k i` under `expResampleMeasure n`. -/
theorem ae_nonneg_expTailSum {n : ℕ} (k i : ℕ) :
    ∀ᵐ z ∂expResampleMeasure n, 0 ≤ expTailSum k i z := by
  have h1 : ∀ᵐ z ∂expResampleMeasure n, ∀ j ∈ Finset.Icc (k + 1) i, 0 ≤ expStep j z :=
    (ae_all_iff.mpr fun j ↦ ae_nonneg_expStep (n := n) j).mono fun z hz j _ ↦ hz j
  filter_upwards [h1] with z hz using Finset.sum_nonneg hz

/-- Integrability of $(X_k')^r$ under `expResampleMeasure n`. -/
theorem integrable_pow_expStepCopy (n k r : ℕ) :
    Integrable (fun z ↦ (expStepCopy k z) ^ r) (expResampleMeasure n) := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · have hr : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    exact (hasLaw_expStepCopy hk.1 hk.2).integrable_comp
      (TauCeti.Probability.integrable_pow_expMeasure hr r)
  · rw [show (fun z : ExpResampleSample n ↦ (expStepCopy k z) ^ r) = fun _ ↦ (0 : ℝ) ^ r from
      funext fun _ ↦ by simp [expStepCopy_def, hk]]
    exact integrable_const _

/-- Integrability of the resampled increment $X_k'$ under `expResampleMeasure n`. -/
theorem integrable_expStepCopy (n k : ℕ) :
    Integrable (expStepCopy (n := n) k) (expResampleMeasure n) := by
  simpa using integrable_pow_expStepCopy n k 1

/-- Expectation identity $\mathbb{E} X_k' = \mathbb{E} X_k$. -/
theorem integral_expStepCopy (n k : ℕ) :
    ∫ z, expStepCopy k z ∂expResampleMeasure n = expStepMean n k := by
  rw [expStepMean_def]; split_ifs with hk
  · have hr : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    rw [(hasLaw_expStepCopy hk.1 hk.2).integral_eq, TauCeti.Probability.integral_id_expMeasure hr]
  · simp [expStepCopy_def, hk]

private lemma bulkCost_eq_of_fst_eq {n : ℕ} (d α : ℝ) (κ : ℕ) {u v : ExpResampleSample n}
    (h : u.1 = v.1) : bulkCost d α κ u = bulkCost d α κ v := by
  have hstep : ∀ i, expStep i u = expStep i v := fun i ↦ by simp [expStep_def, h]
  have hm : ∀ j, expMatchedCost j u = expMatchedCost j v := fun j ↦ by
    simp [expMatchedCost_def, hstep]
  simp [bulkCost_def, weibullMatchedCost_def, hm]

private lemma integrable_weibull_splice_inc {n : ℕ} {d : ℝ} (hd : 0 < d) (k j : ℕ)
    (x : ExpSample n) :
    Integrable (fun z : ExpSample n ↦ weibullMatchedCost d j (spliceExp k x z, z))
      (expIncrementMeasure n) := by
  have hq : 0 < 1 / d := div_pos one_pos hd
  have hmp : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]; exact measurePreserving_fst
  have hm_sp : Measurable (fun z : ExpSample n ↦ (spliceExp k x z, z)) :=
    (Measurable.of_eval fun i : Fin n ↦ by
      by_cases hi : i.1 < k
      · simp [spliceExp_apply, hi]
      · simpa [spliceExp_apply, hi] using measurable_pi_apply i).prodMk measurable_id
  let C : ℝ := ∑ i ∈ Finset.Icc 1 j, |expStep i (x, x)|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hint_w : Integrable (fun z : ExpSample n ↦ (expMatchedCost j (z, z)) ^ (1 / d))
      (expIncrementMeasure n) := by
    have hf_m : Measurable (fun z : ExpSample n ↦ (expMatchedCost j (z, z)) ^ (1 / d)) :=
      ((measurable_expMatchedCost j).comp (measurable_id.prodMk measurable_id)).pow_const (1 / d)
    have hcomp : (fun ω : ExpResampleSample n ↦ (expMatchedCost j ω) ^ (1 / d)) =
        (fun z : ExpSample n ↦ (expMatchedCost j (z, z)) ^ (1 / d)) ∘ Prod.fst := by
      funext ω; simp only [Function.comp_apply, expMatchedCost_def]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [expStep_def]
    rw [← hmp.map_eq]
    exact (integrable_map_measure hf_m.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      (hcomp ▸ integrable_expMatchedCost_rpow hq j)
  have hdom : Integrable (fun z : ExpSample n ↦
      (2 : ℝ) ^ (1 / d) * (C ^ (1 / d) + (expMatchedCost j (z, z)) ^ (1 / d)))
      (expIncrementMeasure n) := ((integrable_const _).add hint_w).const_mul _
  have hae_nn : ∀ᵐ z ∂expIncrementMeasure n, ∀ i ∈ Finset.Icc 1 j, 0 ≤ expStep i (z, z) := by
    refine (ae_all_iff.mpr fun i ↦ ?_).mono fun z hz i _ ↦ hz i
    have hm_f : Measurable (fun z : ExpSample n ↦ expStep i (z, z)) :=
      (measurable_expStep i).comp (measurable_id.prodMk measurable_id)
    rw [← hmp.map_eq]
    exact (ae_map_iff hmp.measurable.aemeasurable (measurableSet_Ici.preimage hm_f)).mpr
      ((ae_nonneg_expStep (n := n) i).mono fun ω hω ↦ by
        change 0 ≤ expStep i (ω.1, ω.1); simpa [expStep_def] using hω)
  refine hdom.mono' ((measurable_weibullMatchedCost d j).comp hm_sp).aestronglyMeasurable ?_
  filter_upwards [hae_nn] with z hz
  rw [Real.norm_eq_abs, weibullMatchedCost_def]
  have habs_rpow : ∀ t : ℝ, |t ^ (1 / d)| ≤ |t| ^ (1 / d) := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Real.rpow_def_of_neg ht, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_neg ht,
        Real.rpow_def_of_pos (neg_pos.mpr ht), Real.log_neg_eq_log]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    · rw [abs_zero, Real.zero_rpow hq.ne', abs_zero]
    · rw [abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos ht]
  have habs_le : |expMatchedCost j (spliceExp k x z, z)| ≤ C + expMatchedCost j (z, z) := by
    rw [expMatchedCost_def, expMatchedCost_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
      Finset.sum_add_distrib)
    have hzi := hz i hi
    by_cases hik : 1 ≤ i ∧ i ≤ n
    · have hzi' : 0 ≤ z ⟨i - 1, by omega⟩ := by simpa [expStep_def, hik] using hzi
      by_cases hlt : i - 1 < k
      · simp only [expStep_def, hik, and_self, dite_true, spliceExp_apply, hlt, ite_true]
        linarith
      · simp only [expStep_def, hik, and_self, dite_true, spliceExp_apply, hlt, ite_false,
          abs_of_nonneg hzi']
        linarith [abs_nonneg (x ⟨i - 1, by omega⟩)]
    · simp [expStep_def, hik]
  have hmc_nn : 0 ≤ expMatchedCost j (z, z) := by
    rw [expMatchedCost_def]; exact Finset.sum_nonneg hz
  have hadd_rpow : (C + expMatchedCost j (z, z)) ^ (1 / d) ≤
      (2 : ℝ) ^ (1 / d) * (C ^ (1 / d) + (expMatchedCost j (z, z)) ^ (1 / d)) := by
    rcases le_total C (expMatchedCost j (z, z)) with hle | hle
    · calc (C + expMatchedCost j (z, z)) ^ (1 / d)
          ≤ (2 * expMatchedCost j (z, z)) ^ (1 / d) :=
            Real.rpow_le_rpow (by positivity) (by linarith) hq.le
        _ = (2 : ℝ) ^ (1 / d) * (expMatchedCost j (z, z)) ^ (1 / d) :=
            Real.mul_rpow (by norm_num) hmc_nn
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · calc (C + expMatchedCost j (z, z)) ^ (1 / d)
          ≤ (2 * C) ^ (1 / d) := Real.rpow_le_rpow (by positivity) (by linarith) hq.le
        _ = (2 : ℝ) ^ (1 / d) * C ^ (1 / d) := Real.mul_rpow (by norm_num) hC_nn
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
            (by positivity)
  exact (habs_rpow _).trans ((Real.rpow_le_rpow (abs_nonneg _) habs_le hq.le).trans hadd_rpow)

private lemma swap_matched_eq_resampled {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (j : ℕ)
    (u : ExpResampleSample n) :
    expMatchedCost j (expSwap n k u) = expMatchedCostResampled k j u := by
  have hk : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
  have hstep : ∀ m : ℕ, expStep m (expSwap n k u) =
      if m = k then expStepCopy k u else expStep m u := fun m ↦ by
    by_cases hmk : m = k
    · subst hmk; simp [expStep_def, expStepCopy_def, expSwap_def, hk]
    · by_cases hm : 1 ≤ m ∧ m ≤ n
      · have hne : (⟨m - 1, by omega⟩ : Fin n) ≠ ⟨k - 1, by omega⟩ := by
          intro heq; have hval : m - 1 = k - 1 := congrArg Fin.val heq; omega
        simp [expStep_def, expSwap_def, hmk, hm, hk, hne]
      · simp [expStep_def, hmk, hm]
  rw [expMatchedCost_def, expMatchedCostResampled_def]
  by_cases hjk : j < k
  · simp only [hjk, ite_true, expMatchedCost_def]
    exact Finset.sum_congr rfl fun m hm ↦ by
      simp [hstep m, show m ≠ k by have := (Finset.mem_Icc.mp hm).2; omega]
  · simp only [hjk, ite_false]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨hk1, by omega⟩),
      show expStep k (expSwap n k u) = expStepCopy k u by simp [hstep k]]
    congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by simp [hstep m, Finset.ne_of_mem_erase hm]

private lemma splice_swap_fst_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ω z : ExpResampleSample n) :
    spliceExp (k - 1) ω.1 (expSwap n k z).1 = (expSwap n k (spliceExp k ω.1 z.1, z.2)).1 := by
  have hk : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
  ext i; rw [expSwap_def, expSwap_def]; simp only [hk, spliceExp_apply]
  by_cases hi1 : i.1 < k - 1
  · have hne : i ≠ ⟨k - 1, by omega⟩ := by
      intro heq; have hval : i.1 = k - 1 := congrArg Fin.val heq; omega
    simp [hi1, show i.1 < k by omega, hne]
  · by_cases heq : i = ⟨k - 1, by omega⟩
    · rw [heq]; simp
    · have hik : ¬ i.1 < k := by have : i.1 ≠ k - 1 := fun hv ↦ heq (Fin.ext hv); omega
      simp [hi1, hik, heq]

private lemma martingaleDiff_eq_integral_sub {n : ℕ} {d : ℝ} (hd : 0 < d) (α : ℝ) {κ k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : ExpResampleSample n) :
    martingaleDiff d α κ k ω =
      ∫ z, (bulkCost d α κ (spliceExp k ω.1 z.1, z.2) -
        bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2)) ∂expResampleMeasure n := by
  have hmp_fst : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]; exact measurePreserving_fst
  have hmp_sw := measurePreserving_expSwap n k
  have hint_inc : ∀ m, Integrable (fun z ↦ bulkCost d α κ (spliceExp m ω.1 z, z))
      (expIncrementMeasure n) := fun m ↦ by
    rw [show (fun z ↦ bulkCost d α κ (spliceExp m ω.1 z, z)) =
        fun z ↦ ∑ i ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ),
          weibullMatchedCost d i (spliceExp m ω.1 z, z) from funext fun _ ↦ bulkCost_def _ _ _ _]
    exact integrable_finset_sum_fun _ fun i _ ↦ integrable_weibull_splice_inc hd m i ω.1
  have hint1 : Integrable (fun z : ExpResampleSample n ↦
      bulkCost d α κ (spliceExp k ω.1 z.1, z.2)) (expResampleMeasure n) :=
    (hmp_fst.integrable_comp_of_integrable (hint_inc k)).congr
      (Filter.Eventually.of_forall fun _ ↦ bulkCost_eq_of_fst_eq d α κ rfl)
  have hint2_raw : Integrable (fun z : ExpResampleSample n ↦
      bulkCost d α κ (spliceExp (k - 1) ω.1 z.1, z.2)) (expResampleMeasure n) :=
    (hmp_fst.integrable_comp_of_integrable (hint_inc (k - 1))).congr
      (Filter.Eventually.of_forall fun _ ↦ bulkCost_eq_of_fst_eq d α κ rfl)
  have hswap_eq : ∀ z : ExpResampleSample n,
      bulkCost d α κ (spliceExp (k - 1) ω.1 (expSwap n k z).1, (expSwap n k z).2) =
        bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2) := fun z ↦ by
    rw [bulkCost_eq_of_fst_eq d α κ (splice_swap_fst_eq hk1 hkn ω z),
      bulkCost_def, bulkCostResampled_def]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [weibullMatchedCost_def, weibullMatchedCostResampled_def,
        swap_matched_eq_resampled hk1 hkn j]
  have hint2 : Integrable (fun z : ExpResampleSample n ↦
      bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2)) (expResampleMeasure n) :=
    (hmp_sw.integrable_comp_of_integrable hint2_raw).congr (Filter.Eventually.of_forall hswap_eq)
  have hi1 : bulkCondExp d α κ k ω =
      ∫ z, bulkCost d α κ (spliceExp k ω.1 z.1, z.2) ∂expResampleMeasure n := by
    rw [bulkCondExp_def, ← hmp_fst.map_eq,
      integral_map hmp_fst.measurable.aemeasurable
        (hmp_fst.map_eq ▸ (hint_inc k).aestronglyMeasurable)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ bulkCost_eq_of_fst_eq d α κ rfl)
  have hi2 : bulkCondExp d α κ (k - 1) ω =
      ∫ z, bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2) ∂expResampleMeasure n := by
    rw [bulkCondExp_def, ← hmp_fst.map_eq,
      integral_map hmp_fst.measurable.aemeasurable
        (hmp_fst.map_eq ▸ (hint_inc (k - 1)).aestronglyMeasurable)]
    have hraw := integral_congr_ae (μ := expResampleMeasure n)
      (f := fun z ↦ bulkCost d α κ (spliceExp (k - 1) ω.1 z.1, z.1))
      (g := fun z ↦ bulkCost d α κ (spliceExp (k - 1) ω.1 z.1, z.2))
      (Filter.Eventually.of_forall fun _ ↦ bulkCost_eq_of_fst_eq d α κ rfl)
    have hmap : ∫ a, bulkCost d α κ (spliceExp (k - 1) ω.1 a.1, a.2)
        ∂((expResampleMeasure n).map (expSwap n k)) =
      ∫ z, bulkCost d α κ (spliceExp (k - 1) ω.1 (expSwap n k z).1, (expSwap n k z).2)
        ∂expResampleMeasure n :=
      integral_map hmp_sw.measurable.aemeasurable
        (by rw [hmp_sw.map_eq]; exact hint2_raw.aestronglyMeasurable)
    rw [hmp_sw.map_eq] at hmap
    rw [hraw, hmap]
    exact integral_congr_ae (Filter.Eventually.of_forall hswap_eq)
  rw [martingaleDiff_def, hi1, hi2, ← integral_sub hint1 hint2]

/-- Difference quotient of $t \mapsto (A + t)^{1/d}$ between $u$ and $v$, equal to the
derivative $(1/d)(A + u)^{1/d - 1}$ when $u = v$. -/
noncomputable def rpowDiffQuot (d A u v : ℝ) : ℝ :=
  if u = v then (1 / d) * (A + u) ^ (1 / d - 1)
  else ((A + u) ^ (1 / d) - (A + v) ^ (1 / d)) / (u - v)

/-- Definitional unfolding of `rpowDiffQuot`. -/
theorem rpowDiffQuot_def (d A u v : ℝ) :
    rpowDiffQuot d A u v =
      if u = v then (1 / d) * (A + u) ^ (1 / d - 1)
      else ((A + u) ^ (1 / d) - (A + v) ^ (1 / d)) / (u - v) := by rfl

/-- Exact factorization
$(A + u)^{1/d} - (A + v)^{1/d} = (u - v)\, \mathrm{rpowDiffQuot}\,d\,A\,u\,v$. -/
theorem rpow_sub_eq_mul_rpowDiffQuot (d A u v : ℝ) :
    (A + u) ^ (1 / d) - (A + v) ^ (1 / d) = (u - v) * rpowDiffQuot d A u v := by
  unfold rpowDiffQuot
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, mul_div_cancel₀ _ (sub_ne_zero.mpr huv)]

/-- Two-sided mean-value bounds on `rpowDiffQuot d A u v` for $d > 1$, $A > 0$, $u, v \ge 0$. -/
theorem rpowDiffQuot_bounds {d A u v : ℝ} (hd : 1 < d) (hA : 0 < A) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 / d) * (A + u + v) ^ (1 / d - 1) ≤ rpowDiffQuot d A u v ∧
      rpowDiffQuot d A u v ≤ (1 / d) * A ^ (1 / d - 1) := by
  have hd_pos : 0 < d := by linarith
  have h1d_pos : 0 < 1 / d := div_pos one_pos hd_pos
  have h1d_sub : 1 / d - 1 ≤ 0 := by linarith [(div_lt_one hd_pos).mpr hd]
  unfold rpowDiffQuot
  by_cases huv : u = v
  · subst huv; simp only [ite_true]
    exact ⟨mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) (by linarith) (by linarith) h1d_sub)
        h1d_pos.le,
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) hA (by linarith) h1d_sub) h1d_pos.le⟩
  · simp only [huv, ite_false]
    set a := min (A + u) (A + v); set b := max (A + u) (A + v)
    have ha_ge : A ≤ a := le_min (by linarith) (by linarith)
    have hb_le : b ≤ A + u + v := max_le (by linarith) (by linarith)
    have hab : a < b := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hle : A + u ≤ A + v := by linarith
        rw [show a = A + u from min_eq_left hle, show b = A + v from max_eq_right hle]; linarith
      · have hle : A + v ≤ A + u := by linarith
        rw [show a = A + v from min_eq_right hle, show b = A + u from max_eq_left hle]; linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / d)) _ hab
      (fun t ht ↦ (Real.continuousAt_rpow_const t (1 / d)
        (Or.inl (by linarith [ht.1]))).continuousWithinAt)
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0)))
    have hquot : ((A + u) ^ (1 / d) - (A + v) ^ (1 / d)) / (u - v) =
        (b ^ (1 / d) - a ^ (1 / d)) / (b - a) := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hle : A + u ≤ A + v := by linarith
        rw [show a = A + u from min_eq_left hle, show b = A + v from max_eq_right hle,
          show A + v - (A + u) = -(u - v) by ring,
          show (A + v) ^ (1 / d) - (A + u) ^ (1 / d) =
            -((A + u) ^ (1 / d) - (A + v) ^ (1 / d)) by ring, neg_div_neg_eq]
      · have hle : A + v ≤ A + u := by linarith
        rw [show a = A + v from min_eq_right hle, show b = A + u from max_eq_left hle]
        congr 1; ring
    rw [hquot, ← hslope]
    exact ⟨mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) (by linarith [hξ.1])
        (le_trans hξ.2.le hb_le) h1d_sub) h1d_pos.le,
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) hA (le_trans ha_ge hξ.1.le) h1d_sub)
        h1d_pos.le⟩

/-- Integrability of the resampled $(1/d)$-th power difference across the tail sum
`expTailSum k i`. -/
theorem integrable_tail_rpow_diff {n : ℕ} {d : ℝ} (hd : 1 < d) (A u : ℝ) (hA : 0 < A)
    (hu : 0 ≤ u) (k i : ℕ) :
    Integrable (fun z : ExpResampleSample n ↦
      (A + expTailSum k i z + u) ^ (1 / d) - (A + expTailSum k i z + expStepCopy k z) ^ (1 / d))
      (expResampleMeasure n) := by
  have hd_pos : 0 < d := by linarith
  have hq0 : 0 < 1 / d := div_pos one_pos hd_pos
  have hm : Measurable (fun z : ExpResampleSample n ↦
      (A + expTailSum k i z + u) ^ (1 / d) -
        (A + expTailSum k i z + expStepCopy k z) ^ (1 / d)) :=
    (((measurable_const.add (measurable_expTailSum k i)).add measurable_const).pow_const _).sub
      (((measurable_const.add (measurable_expTailSum k i)).add
        (measurable_expStepCopy k)).pow_const _)
  have hdom : Integrable (fun z : ExpResampleSample n ↦
      ((1 / d) * A ^ (1 / d - 1)) * (u + expStepCopy k z)) (expResampleMeasure n) :=
    ((integrable_const u).add (integrable_expStepCopy n k)).const_mul _
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_expTailSum (n := n) k i, ae_nonneg_expStepCopy (n := n) k]
    with z hz hc
  rw [Real.norm_eq_abs, rpow_sub_eq_mul_rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z)]
  have hbds := rpowDiffQuot_bounds hd (by linarith : 0 < A + expTailSum k i z) hu hc
  have hq_nn : 0 ≤ rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z) :=
    le_trans (mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _)) hbds.1
  have hub : rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z) ≤
      (1 / d) * A ^ (1 / d - 1) := hbds.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) hA (by linarith)
      (by linarith [(div_lt_one hd_pos).mpr hd])) hq0.le)
  rw [abs_mul, abs_of_nonneg hq_nn, mul_comm]
  exact mul_le_mul hub (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)

/-- Tail-sum decomposition of $\widehat{\Delta}_{n,k}$ as a sum over $i \in [k, m_n]$ of
resampled difference integrals against `expResampleMeasure n`. -/
theorem martingaleDiff_eq_sum_integral_tail {n : ℕ} {d : ℝ} (hd : 1 < d) (α : ℝ)
    {κ k : ℕ} (hk1 : 1 ≤ k) (hkl : lambdaCutoff α n ≤ k) (hkm : k ≤ bulkCutoff n κ)
    {ω : ExpResampleSample n} (hA : 0 < expMatchedCost (k - 1) ω) (hu : 0 ≤ expStep k ω) :
    martingaleDiff d α κ k ω =
      ∑ i ∈ Finset.Icc k (bulkCutoff n κ),
        ∫ z, ((expMatchedCost (k - 1) ω + expTailSum k i z + expStep k ω) ^ (1 / d) -
          (expMatchedCost (k - 1) ω + expTailSum k i z + expStepCopy k z) ^ (1 / d))
          ∂expResampleMeasure n := by
  have hkn : k ≤ n := le_trans hkm (by simp [bulkCutoff_def])
  rw [martingaleDiff_eq_integral_sub (by linarith) α hk1 hkn ω]
  have hstep_sp : ∀ j ≤ n, 1 ≤ j → ∀ z : ExpResampleSample n,
      expStep j (spliceExp k ω.1 z.1, z.2) = if j ≤ k then expStep j ω else expStep j z :=
    fun j hjn hj1 z ↦ by
      by_cases hjk : j ≤ k
      · simp [expStep_def, hj1, hjn, spliceExp_apply, hjk, show j - 1 < k by omega]
      · simp [expStep_def, hj1, hjn, spliceExp_apply, hjk, show ¬ j - 1 < k by omega]
  have hsum_eq : ∀ z : ExpResampleSample n,
      bulkCost d α κ (spliceExp k ω.1 z.1, z.2) -
        bulkCostResampled d α κ k (spliceExp k ω.1 z.1, z.2) =
      ∑ i ∈ Finset.Icc k (bulkCutoff n κ),
        ((expMatchedCost (k - 1) ω + expTailSum k i z + expStep k ω) ^ (1 / d) -
          (expMatchedCost (k - 1) ω + expTailSum k i z + expStepCopy k z) ^ (1 / d)) := fun z ↦ by
    rw [bulkCost_def, bulkCostResampled_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.Icc_subset_Icc_left hkl)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨hki, him⟩
      have hin : i ≤ n := le_trans him (by simp [bulkCutoff_def])
      rw [weibullMatchedCost_def, weibullMatchedCostResampled_def]
      have hs_pre : ∑ j ∈ Finset.Icc 1 (k - 1), expStep j (spliceExp k ω.1 z.1, z.2) =
          ∑ j ∈ Finset.Icc 1 (k - 1), expStep j ω :=
        Finset.sum_congr rfl fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
          rw [hstep_sp j (by omega) hj1 z, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]
      have hs_tail : ∑ j ∈ Finset.Icc (k + 1) i, expStep j (spliceExp k ω.1 z.1, z.2) =
          ∑ j ∈ Finset.Icc (k + 1) i, expStep j z :=
        Finset.sum_congr rfl fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨hjk, hji⟩
          rw [hstep_sp j (le_trans hji hin) (by omega) z,
            ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
      have hd1 : Disjoint (Finset.Icc 1 (k - 1)) (Finset.Icc (k + 1) i) := by
        rw [Finset.disjoint_left]; intro j a b; simp only [Finset.mem_Icc] at a b; omega
      have h1 : expMatchedCost i (spliceExp k ω.1 z.1, z.2) =
          expMatchedCost (k - 1) ω + expTailSum k i z + expStep k ω := by
        rw [expMatchedCost_def, expMatchedCost_def, expTailSum]
        have hu1 : Finset.Icc 1 i = insert k (Finset.Icc 1 (k - 1) ∪ Finset.Icc (k + 1) i) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
        rw [hu1, Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
          Finset.sum_union hd1, hstep_sp k hkn hk1 z,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl), hs_pre, hs_tail]; ring
      have h2 : expMatchedCostResampled k i (spliceExp k ω.1 z.1, z.2) =
          expMatchedCost (k - 1) ω + expTailSum k i z + expStepCopy k z := by
        rw [expMatchedCostResampled_def, ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
          expMatchedCost_def, expTailSum]
        have her : (Finset.Icc 1 i).erase k = Finset.Icc 1 (k - 1) ∪ Finset.Icc (k + 1) i := by
          ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
        rw [her, Finset.sum_union hd1, hs_pre, hs_tail,
          show expStepCopy k (spliceExp k ω.1 z.1, z.2) = expStepCopy k z by
            simp [expStepCopy_def]]
      rw [h1, h2]
    · intro i hi hni
      have hik : i < k := by simp only [Finset.mem_Icc] at hi hni; omega
      rw [weibullMatchedCost_def, weibullMatchedCostResampled_def, expMatchedCostResampled_def,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hik), sub_self]
  simp_rw [hsum_eq]
  exact integral_finset_sum_fun _ fun i _ ↦ integrable_tail_rpow_diff hd _ _ hA hu k i

/-- Strict positivity of `expStepMean n j` for $1 \le j \le n$. -/
theorem expStepMean_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 < expStepMean n j := by
  simp only [expStepMean_def, show 1 ≤ j ∧ j ≤ n from ⟨hj1, hjn⟩, and_self, ite_true]
  have : (0 : ℝ) < ((n - j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Lower bound $\mathbb{E} X_1 \le \mathbb{E} X_j$ for $1 \le j \le n$. -/
theorem expStepMean_one_le {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    expStepMean n 1 ≤ expStepMean n j := by
  have hn1 : 1 ≤ n := le_trans hj1 hjn
  simp only [expStepMean_def, show 1 ≤ 1 ∧ 1 ≤ n from ⟨le_rfl, hn1⟩,
    show 1 ≤ j ∧ j ≤ n from ⟨hj1, hjn⟩, and_self, ite_true]
  rw [show n - 1 + 1 = n by omega]
  have hpos : (0 : ℝ) < ((n - j + 1 : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < ((n - j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  exact inv_anti₀ hpos (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) 2)

/-- Lipschitz bound $|u^{1/d} - v^{1/d}| \le \frac{1}{d} a^{1/d - 1} |u - v|$ on $[a, \infty)$ for
$d > 1$ and $a > 0$. -/
theorem rpow_lipschitz_of_ge {d a u v : ℝ} (hd : 1 < d) (ha : 0 < a) (hu : a ≤ u) (hv : a ≤ v) :
    |u ^ (1 / d) - v ^ (1 / d)| ≤ (1 / d) * a ^ (1 / d - 1) * |u - v| := by
  have hq0 : 0 < 1 / d := div_pos one_pos (by linarith)
  have hrew : u ^ (1 / d) - v ^ (1 / d) = (u - v) * rpowDiffQuot d a (u - a) (v - a) := by
    simpa [add_sub_cancel] using rpow_sub_eq_mul_rpowDiffQuot d a (u - a) (v - a)
  have hbds := rpowDiffQuot_bounds hd ha (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  have hq_nn : 0 ≤ rpowDiffQuot d a (u - a) (v - a) :=
    le_trans (mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _)) hbds.1
  rw [hrew, abs_mul, abs_of_nonneg hq_nn, mul_comm]
  exact mul_le_mul_of_nonneg_right hbds.2 (abs_nonneg _)

/-! ### Section 3: Tail-Sum Moment and Resampling Difference Bounds -/

private lemma add_rpow_le_rpow_add {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq0 : 0 < q)
    (hq1 : q ≤ 1) : (x + y) ^ q ≤ x ^ q + y ^ q := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hq0.ne']
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [Real.zero_rpow hq0.ne']
    · set s := x + y
      have hs : 0 < s := by positivity
      have hdiv : ∀ a, 0 < a → a ≤ s → a / s ≤ a ^ q / s ^ q := fun a ha has ↦ by
        have := Real.rpow_le_rpow_of_exponent_ge (div_pos ha hs) ((div_le_one hs).mpr has) hq1
        rwa [Real.rpow_one, Real.div_rpow ha.le hs.le] at this
      have hsum : 1 ≤ (x ^ q + y ^ q) / s ^ q := by
        rw [add_div]
        linarith [hdiv x hx_pos (by linarith), hdiv y hy_pos (by linarith),
          show x / s + y / s = 1 by rw [← add_div, div_self hs.ne']]
      exact (one_le_div (Real.rpow_pos_of_pos hs q)).mp hsum

/-- Subadditivity difference bound $|(B + u)^q - (B + v)^q| \le u^q + v^q$ for $B, u, v \ge 0$
and $q \in (0, 1]$. -/
theorem abs_add_rpow_sub_le {B u v q : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : |(B + u) ^ q - (B + v) ^ q| ≤ u ^ q + v ^ q := by
  have h1 := add_rpow_le_rpow_add hB hu hq0 hq1
  have h2 := add_rpow_le_rpow_add hB hv hq0 hq1
  have hB1 := Real.rpow_le_rpow hB (by linarith : B ≤ B + v) hq0.le
  have hB2 := Real.rpow_le_rpow hB (by linarith : B ≤ B + u) hq0.le
  exact abs_le.mpr ⟨by linarith [Real.rpow_nonneg hu q], by linarith [Real.rpow_nonneg hv q]⟩

/-- Elementary domination $t^q \le 1 + t$ for $t \ge 0$ and $q \in [0, 1]$. -/
theorem rpow_le_one_add {t q : ℝ} (ht : 0 ≤ t) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : t ^ q ≤ 1 + t := by
  rcases le_or_gt t 1 with ht1 | ht1
  · linarith [Real.rpow_le_one ht ht1 hq0]
  · linarith [(Real.rpow_le_rpow_of_exponent_le ht1.le hq1).trans_eq (Real.rpow_one t)]

private lemma integral_expTailSum_rpow_le {d : ℝ} (hd : 1 < d) :
    ∃ C > 0, ∀ {n k i : ℕ}, 1 ≤ k → k < i → i ≤ n →
      Integrable (fun z ↦ (expTailSum k i z) ^ (1 / d - 1)) (expResampleMeasure n) ∧
        ∫ z, (expTailSum k i z) ^ (1 / d - 1) ∂expResampleMeasure n ≤
          C * (n : ℝ) ^ (2 - 2 / d) * ((i - k : ℕ) : ℝ) ^ (1 / d - 1) := by
  have hd_pos : 0 < d := by linarith
  have hq0 : 0 < 1 / d := div_pos one_pos hd_pos
  obtain ⟨Cγ, hCγ_pos, hγ⟩ := gamma_ratio_le hq0
  set C : ℝ := max (Real.Gamma (1 / d)) (2 * (1 + Cγ))
  refine ⟨C, lt_of_lt_of_le (Real.Gamma_pos_of_pos hq0) (le_max_left _ _), ?_⟩
  intro n k i hk1 hki hin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Z : Fin n → ExpResampleSample n → ℝ := fun j z ↦
    (((n - (j.1 + 1) + 1 : ℕ) : ℝ) ^ 2) * expStep (j.1 + 1) z
  have hindepZ : iIndepFun Z (expResampleMeasure n) :=
    (iIndepFun_expStep n).comp
      (fun j x ↦ (((n - (j.1 + 1) + 1 : ℕ) : ℝ) ^ 2) * x) fun _ ↦ measurable_const_mul _
  have hlawZ : ∀ j : Fin n, HasLaw (Z j) (gammaMeasure 1 1) (expResampleMeasure n) := fun j ↦ by
    set r : ℝ := ((n - (j.1 + 1) + 1 : ℕ) : ℝ) ^ 2
    have hr : 0 < r := by
      have : (0 : ℝ) < ((n - (j.1 + 1) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    have hsc : HasLaw (fun x : ℝ ↦ r * x) (gammaMeasure 1 1) (expMeasure r) :=
      ⟨(measurable_const_mul r).aemeasurable, by
        rw [TauCeti.Probability.expMeasure_map_const_mul hr, div_self hr.ne', expMeasure]⟩
    exact hsc.comp (hasLaw_expStep (by omega) (by omega))
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k ≤ j.1 ∧ j.1 < i
  have hsum_s : ∀ f : ℕ → ℝ, ∑ m' ∈ Finset.Icc (k + 1) i, f m' = ∑ j ∈ s, f (j.1 + 1) :=
    fun f ↦ Finset.sum_bij (fun m' hm' ↦ ⟨m' - 1, by simp only [Finset.mem_Icc] at hm'; omega⟩)
      (fun m' hm' ↦ by simp only [Finset.mem_Icc] at hm'; simp [s]; omega)
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        have hv : m₁ - 1 = m₂ - 1 := by simpa using congrArg Fin.val heq
        simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun j hj ↦ ⟨j.1 + 1, by simp [s] at hj; simp [Finset.mem_Icc]; omega, by ext; simp⟩)
      fun m' hm' ↦ by simp only [Finset.mem_Icc] at hm'; rw [show m' - 1 + 1 = m' by omega]
  have hs_sum1 : ∑ _ ∈ s, (1 : ℝ) = ((i - k : ℕ) : ℝ) := by
    have h := (hsum_s fun _ ↦ (1 : ℝ)).symm
    simpa [Nat.card_Icc, show i + 1 - (k + 1) = i - k by omega] using h
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by
    have hcard_R : (s.card : ℝ) = ((i - k : ℕ) : ℝ) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using hs_sum1
    have hcard : s.card = i - k := by exact_mod_cast hcard_R
    omega)
  have hlaw_sum : HasLaw (fun z ↦ ∑ j ∈ s, Z j z) (gammaMeasure ((i - k : ℕ) : ℝ) 1)
      (expResampleMeasure n) := by
    simpa [hs_sum1] using hindepZ.hasLaw_sum_gammaMeasure one_pos hs_ne (fun _ _ ↦ one_pos)
      (fun j _ ↦ hlawZ j)
  set m : ℕ := i - k
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmq : -(m : ℝ) < 1 / d - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega); linarith
  have hint_Z : Integrable (fun z ↦ (∑ j ∈ s, Z j z) ^ (1 / d - 1)) (expResampleMeasure n) :=
    hlaw_sum.integrable_comp
      ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff hm_pos one_pos _).mpr hmq)
  have hae_Z : ∀ᵐ z ∂expResampleMeasure n,
      0 < ∑ j ∈ s, Z j z ∧ ∑ j ∈ s, Z j z ≤ (n : ℝ) ^ 2 * expTailSum k i z := by
    have hall : ∀ᵐ z ∂expResampleMeasure n, ∀ j : Fin n, 0 < expStep (j.1 + 1) z :=
      ae_all_iff.mpr fun j : Fin n ↦ ae_pos_expStep (n := n) (k := j.1 + 1) (by omega) (by omega)
    filter_upwards [hall] with z hz
    refine ⟨Finset.sum_pos (fun j _ ↦ by
      have : (0 : ℝ) < ((n - (j.1 + 1) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [Z]; exact mul_pos (by positivity) (hz j)) hs_ne, ?_⟩
    rw [expTailSum_def, Finset.mul_sum, hsum_s fun m' ↦ (n : ℝ) ^ 2 * expStep m' z]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) 2) (hz j).le
  have hae_rpow : ∀ᵐ z ∂expResampleMeasure n, 0 ≤ (expTailSum k i z) ^ (1 / d - 1) ∧
      (expTailSum k i z) ^ (1 / d - 1) ≤
        (n : ℝ) ^ (2 - 2 / d) * (∑ j ∈ s, Z j z) ^ (1 / d - 1) := by
    filter_upwards [hae_Z] with z ⟨hZ_pos, hZ_le⟩
    have htail_pos : 0 < expTailSum k i z := by nlinarith [pow_pos hn_pos 2]
    refine ⟨Real.rpow_nonneg htail_pos.le _, ?_⟩
    have hdiv : ((n : ℝ) ^ 2)⁻¹ * ∑ j ∈ s, Z j z ≤ expTailSum k i z := by
      rwa [inv_mul_le_iff₀ (pow_pos hn_pos 2)]
    calc (expTailSum k i z) ^ (1 / d - 1)
        ≤ (((n : ℝ) ^ 2)⁻¹ * ∑ j ∈ s, Z j z) ^ (1 / d - 1) :=
          Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) (by positivity) hdiv
            (by linarith [(div_lt_one hd_pos).mpr hd])
      _ = (n : ℝ) ^ (2 - 2 / d) * (∑ j ∈ s, Z j z) ^ (1 / d - 1) := by
          rw [Real.mul_rpow (by positivity) hZ_pos.le, Real.inv_rpow (by positivity),
            ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
          congr 2; push_cast; ring
  have hint_tail : Integrable (fun z ↦ (expTailSum k i z) ^ (1 / d - 1)) (expResampleMeasure n) :=
    (hint_Z.const_mul _).mono' ((measurable_expTailSum k i).pow_const _).aestronglyMeasurable
      (hae_rpow.mono fun z hz ↦ by rw [Real.norm_of_nonneg hz.1]; exact hz.2)
  refine ⟨hint_tail, ?_⟩
  have hint_eq : ∫ z, (∑ j ∈ s, Z j z) ^ (1 / d - 1) ∂expResampleMeasure n =
      Real.Gamma ((m : ℝ) + (1 / d - 1)) / Real.Gamma (m : ℝ) := by
    have hc := hlaw_sum.integral_comp (f := fun x : ℝ ↦ x ^ (1 / d - 1))
      (measurable_id.pow_const _).aestronglyMeasurable
    change ∫ z, (∑ j ∈ s, Z j z) ^ (1 / d - 1) ∂expResampleMeasure n = _ at hc
    rw [hc, TauCeti.Probability.integral_rpow_gammaMeasure hm_pos one_pos hmq, Real.one_rpow,
      one_mul]
  have hgamma_bd : Real.Gamma ((m : ℝ) + (1 / d - 1)) / Real.Gamma (m : ℝ) ≤
      C * (m : ℝ) ^ (1 / d - 1) := by
    rcases eq_or_lt_of_le (show 1 ≤ m by omega) with hm1 | hm2
    · rw [← hm1]; simp only [Nat.cast_one, Real.Gamma_one, div_one, Real.one_rpow, mul_one]
      rw [show (1 : ℝ) + (1 / d - 1) = 1 / d by ring]; exact le_max_left _ _
    · set l : ℕ := m - 1
      have hl1 : 1 ≤ l := by omega
      have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
      have hm_eq : (m : ℝ) = (l : ℝ) + 1 := by exact_mod_cast (show m = l + 1 by omega)
      have hgl_pos : 0 < Real.Gamma (l : ℝ) := Real.Gamma_pos_of_pos hl_pos
      have hrat : Real.Gamma ((l : ℝ) + 1 / d) / ((l : ℝ) ^ (1 / d) * Real.Gamma (l : ℝ)) ≤
          1 + Cγ :=
        (hγ l hl1).trans (by linarith [div_le_self hCγ_pos.le (Nat.one_le_cast.mpr hl1)])
      rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hl_pos _) hgl_pos)] at hrat
      have hdiv_l : Real.Gamma ((m : ℝ) + (1 / d - 1)) / Real.Gamma (m : ℝ) ≤
          (1 + Cγ) * (l : ℝ) ^ (1 / d - 1) := by
        rw [hm_eq, show (l : ℝ) + 1 + (1 / d - 1) = (l : ℝ) + 1 / d by ring,
          Real.Gamma_add_one hl_pos.ne', div_le_iff₀ (mul_pos hl_pos hgl_pos)]
        have hp : (l : ℝ) ^ (1 / d - 1) * (l : ℝ) = (l : ℝ) ^ (1 / d) := by
          calc (l : ℝ) ^ (1 / d - 1) * (l : ℝ)
              = (l : ℝ) ^ (1 / d - 1) * (l : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (l : ℝ) ^ ((1 / d - 1) + 1) := (Real.rpow_add hl_pos _ _).symm
            _ = (l : ℝ) ^ (1 / d) := by congr 1; ring
        calc Real.Gamma ((l : ℝ) + 1 / d) ≤ (1 + Cγ) * ((l : ℝ) ^ (1 / d) * Real.Gamma (l : ℝ)) :=
              hrat
          _ = (1 + Cγ) * (l : ℝ) ^ (1 / d - 1) * ((l : ℝ) * Real.Gamma (l : ℝ)) := by
              rw [← hp]; ring
      have hl_ge : (m : ℝ) / 2 ≤ (l : ℝ) := by
        have : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl1; rw [hm_eq]; linarith
      have hrp_l : (l : ℝ) ^ (1 / d - 1) ≤ 2 * (m : ℝ) ^ (1 / d - 1) := by
        have h2p : (2 : ℝ) ^ (1 - 1 / d) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - 1 / d ≤ 1)).trans_eq (Real.rpow_one _)
        calc (l : ℝ) ^ (1 / d - 1)
            ≤ ((m : ℝ) / 2) ^ (1 / d - 1) := Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1)
              (by positivity) hl_ge (by linarith [(div_lt_one hd_pos).mpr hd])
          _ = (2 : ℝ) ^ (1 - 1 / d) * (m : ℝ) ^ (1 / d - 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow hm_pos.le (by norm_num),
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm]
              congr 2; ring
          _ ≤ 2 * (m : ℝ) ^ (1 / d - 1) :=
              mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hm_pos.le _)
      calc Real.Gamma ((m : ℝ) + (1 / d - 1)) / Real.Gamma (m : ℝ)
          ≤ (1 + Cγ) * (2 * (m : ℝ) ^ (1 / d - 1)) :=
            hdiv_l.trans (mul_le_mul_of_nonneg_left hrp_l (by positivity))
        _ = (2 * (1 + Cγ)) * (m : ℝ) ^ (1 / d - 1) := by ring
        _ ≤ C * (m : ℝ) ^ (1 / d - 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hm_pos.le _)
  calc ∫ z, (expTailSum k i z) ^ (1 / d - 1) ∂expResampleMeasure n
      ≤ ∫ z, (n : ℝ) ^ (2 - 2 / d) * (∑ j ∈ s, Z j z) ^ (1 / d - 1) ∂expResampleMeasure n :=
        integral_mono_ae hint_tail (hint_Z.const_mul _) (hae_rpow.mono fun _ h ↦ h.2)
    _ = (n : ℝ) ^ (2 - 2 / d) * (Real.Gamma ((m : ℝ) + (1 / d - 1)) / Real.Gamma (m : ℝ)) := by
        rw [integral_const_mul, hint_eq]
    _ ≤ (n : ℝ) ^ (2 - 2 / d) * (C * (m : ℝ) ^ (1 / d - 1)) :=
        mul_le_mul_of_nonneg_left hgamma_bd (Real.rpow_nonneg hn_pos.le _)
    _ = C * (n : ℝ) ^ (2 - 2 / d) * (m : ℝ) ^ (1 / d - 1) := by ring

/-- $L^1$ resampling difference bound for the diagonal term $i = k$. -/
theorem abs_integral_tail_eq_k_le {n k : ℕ} {d : ℝ} (hd : 1 < d) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A u : ℝ} (hA : 0 < A) (hu : 0 ≤ u) :
    |∫ z, ((A + expTailSum k k z + u) ^ (1 / d) -
        (A + expTailSum k k z + expStepCopy k z) ^ (1 / d)) ∂expResampleMeasure n| ≤
      3 * (n : ℝ) ^ (2 - 2 / d) * (u + expStepMean n k) := by
  have hd_pos : 0 < d := by linarith
  have hq0 : 0 < 1 / d := div_pos one_pos hd_pos
  have hq1 : 1 / d ≤ 1 := (div_le_one hd_pos).mpr hd.le
  set μk : ℝ := expStepMean n k
  have hμk_pos : 0 < μk := expStepMean_pos hk1 hkn
  have hpow_le : ∀ x : ℝ, 0 ≤ x → x ^ (1 / d) ≤ μk ^ (1 / d - 1) * (μk + x) := fun x hx ↦ by
    have hmul := mul_le_mul_of_nonneg_left (rpow_le_one_add (div_nonneg hx hμk_pos.le) hq0.le hq1)
      (Real.rpow_nonneg hμk_pos.le (1 / d))
    rw [← Real.mul_rpow hμk_pos.le (div_nonneg hx hμk_pos.le),
      mul_div_cancel₀ x hμk_pos.ne'] at hmul
    have hpow_eq : μk ^ (1 / d) = μk ^ (1 / d - 1) * μk := by
      calc μk ^ (1 / d) = μk ^ ((1 / d - 1) + 1) := by congr 1; ring
        _ = μk ^ (1 / d - 1) * μk ^ (1 : ℝ) := Real.rpow_add hμk_pos _ _
        _ = μk ^ (1 / d - 1) * μk := by rw [Real.rpow_one]
    calc x ^ (1 / d) ≤ μk ^ (1 / d) * (1 + x / μk) := hmul
      _ = μk ^ (1 / d - 1) * (μk * (1 + x / μk)) := by rw [hpow_eq, mul_assoc]
      _ = μk ^ (1 / d - 1) * (μk + x) := by congr 1; field_simp [hμk_pos.ne']
  have hint1 : Integrable (fun _ : ExpResampleSample n ↦ μk ^ (1 / d - 1) * (μk + u))
      (expResampleMeasure n) := integrable_const _
  have hint2 : Integrable
      (fun z : ExpResampleSample n ↦ μk ^ (1 / d - 1) * (μk + expStepCopy k z))
      (expResampleMeasure n) :=
    ((integrable_const μk).add (integrable_expStepCopy n k)).const_mul _
  have hae_bd : ∀ᵐ z ∂expResampleMeasure n,
      ‖(A + expTailSum k k z + u) ^ (1 / d) -
          (A + expTailSum k k z + expStepCopy k z) ^ (1 / d)‖ ≤
        μk ^ (1 / d - 1) * (μk + u) + μk ^ (1 / d - 1) * (μk + expStepCopy k z) := by
    filter_upwards [ae_nonneg_expStepCopy (n := n) k] with z hc
    rw [Real.norm_eq_abs, expTailSum_self, add_zero]
    exact (abs_add_rpow_sub_le hA.le hu hc hq0 hq1).trans
      (add_le_add (hpow_le u hu) (hpow_le (expStepCopy k z) hc))
  have hrhs_eq : ∫ z, (μk ^ (1 / d - 1) * (μk + u) +
        μk ^ (1 / d - 1) * (μk + expStepCopy k z)) ∂expResampleMeasure n =
      μk ^ (1 / d - 1) * (u + 3 * μk) := by
    rw [integral_add hint1 hint2, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_add (integrable_const μk) (integrable_expStepCopy n k), integral_const,
      probReal_univ, one_smul, integral_expStepCopy n k]
    ring
  have hμk_pow : μk ^ (1 / d - 1) ≤ (n : ℝ) ^ (2 - 2 / d) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1 : expStepMean n 1 = ((n : ℝ) ^ 2)⁻¹ := by
      simp [expStepMean_def, show 1 ≤ n by omega, show n - 1 + 1 = n by omega]
    calc μk ^ (1 / d - 1)
        ≤ (((n : ℝ) ^ 2)⁻¹) ^ (1 / d - 1) := Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1)
          (by positivity) (hm1 ▸ expStepMean_one_le hk1 hkn) (by linarith)
      _ = (n : ℝ) ^ (2 - 2 / d) := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (n : ℝ) 2,
            ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]; congr 2; push_cast; ring
  calc |∫ z, ((A + expTailSum k k z + u) ^ (1 / d) -
          (A + expTailSum k k z + expStepCopy k z) ^ (1 / d)) ∂expResampleMeasure n|
      = ‖∫ z, ((A + expTailSum k k z + u) ^ (1 / d) -
          (A + expTailSum k k z + expStepCopy k z) ^ (1 / d)) ∂expResampleMeasure n‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖(A + expTailSum k k z + u) ^ (1 / d) -
          (A + expTailSum k k z + expStepCopy k z) ^ (1 / d)‖ ∂expResampleMeasure n :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, (μk ^ (1 / d - 1) * (μk + u) +
          μk ^ (1 / d - 1) * (μk + expStepCopy k z)) ∂expResampleMeasure n :=
        integral_mono_ae (integrable_tail_rpow_diff (n := n) hd A u hA hu k k).norm
          (hint1.add hint2) hae_bd
    _ = μk ^ (1 / d - 1) * (u + 3 * μk) := hrhs_eq
    _ ≤ (n : ℝ) ^ (2 - 2 / d) * (3 * (u + μk)) :=
        mul_le_mul hμk_pow (by linarith) (by positivity) (by positivity)
    _ = 3 * (n : ℝ) ^ (2 - 2 / d) * (u + μk) := by ring

/-- $L^1$ resampling difference bound for off-diagonal terms $i > k$. -/
theorem abs_integral_tail_gt_k_le {d : ℝ} (hd : 1 < d) :
    ∃ C > 0, ∀ {n k i : ℕ}, 1 ≤ k → k < i → i ≤ n → ∀ {A u : ℝ}, 0 < A → 0 ≤ u →
      |∫ z, ((A + expTailSum k i z + u) ^ (1 / d) -
          (A + expTailSum k i z + expStepCopy k z) ^ (1 / d)) ∂expResampleMeasure n| ≤
        C * (n : ℝ) ^ (2 - 2 / d) * ((i - k : ℕ) : ℝ) ^ (1 / d - 1) * (u + expStepMean n k) := by
  have hd_pos : 0 < d := by linarith
  have h1d_sub : 1 / d - 1 ≤ 0 := by linarith [(div_lt_one hd_pos).mpr hd]
  obtain ⟨C₀, hC₀_pos, htail⟩ := integral_expTailSum_rpow_le hd
  refine ⟨C₀ / d, div_pos hC₀_pos hd_pos, fun {n k i} hk1 hki hin {A u} hA hu ↦ ?_⟩
  obtain ⟨hint_tail, htail_bd⟩ := htail hk1 hki hin
  have hmp1 : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]; exact measurePreserving_fst
  have hmp2 : MeasurePreserving Prod.snd (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]; exact measurePreserving_snd
  let f : ExpSample n → ℝ := fun x ↦ (expTailSumSample k i x) ^ (1 / d - 1)
  let g : ExpSample n → ℝ := fun y ↦ u + expStepSample k y
  have hint_f : Integrable f (expIncrementMeasure n) := by
    rw [← hmp1.map_eq]
    exact (integrable_map_measure
      ((measurable_expTailSumSample k i).pow_const _).aestronglyMeasurable
      hmp1.measurable.aemeasurable).mpr (by
        simpa only [Function.comp_def, f, ← expTailSum_eq_sample] using hint_tail)
  have hint_g : Integrable g (expIncrementMeasure n) := by
    have hg_m : Measurable g := measurable_const.add (measurable_expStepSample k)
    have hint_uc : Integrable (fun z : ExpResampleSample n ↦ u + expStepCopy k z)
        (expResampleMeasure n) := by
      simpa using (integrable_const u).add (integrable_expStepCopy n k)
    rw [← hmp2.map_eq]
    exact (integrable_map_measure hg_m.aestronglyMeasurable hmp2.measurable.aemeasurable).mpr
      (by simpa only [Function.comp_def, g, ← expStepCopy_eq_sample] using hint_uc)
  have hint_prod : Integrable (fun z : ExpResampleSample n ↦ (1 / d) * (f z.1 * g z.2))
      (expResampleMeasure n) := by
    rw [expResampleMeasure_def]; exact (hint_f.mul_prod hint_g).const_mul (1 / d)
  have hae_tail_pos : ∀ᵐ z ∂expResampleMeasure n, 0 < expTailSum k i z := by
    filter_upwards [ae_pos_expStep (n := n) (k := k + 1) (by omega) (by omega),
      ae_all_iff.mpr fun j ↦ ae_nonneg_expStep (n := n) j] with z hk1_pos hnn
    rw [expTailSum_def]
    exact Finset.sum_pos' (fun j _ ↦ hnn j) ⟨k + 1, Finset.mem_Icc.mpr ⟨le_rfl, hki⟩, hk1_pos⟩
  have hae_bd : ∀ᵐ z ∂expResampleMeasure n,
      ‖(A + expTailSum k i z + u) ^ (1 / d) -
          (A + expTailSum k i z + expStepCopy k z) ^ (1 / d)‖ ≤
        (1 / d) * (f z.1 * g z.2) := by
    filter_upwards [hae_tail_pos, ae_nonneg_expStepCopy (n := n) k] with z htail_pos hc
    rw [Real.norm_eq_abs, rpow_sub_eq_mul_rpowDiffQuot d (A + expTailSum k i z) u
      (expStepCopy k z), abs_mul]
    have hb := rpowDiffQuot_bounds hd (A := A + expTailSum k i z) (by linarith) hu hc
    have hq_nn : 0 ≤ rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z) :=
      le_trans (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)) hb.1
    have hq_ub := hb.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos htail_pos (by linarith) h1d_sub) (by positivity))
    rw [abs_of_nonneg hq_nn]
    calc |u - expStepCopy k z| * rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z)
        ≤ g z.2 * ((1 / d) * (expTailSum k i z) ^ (1 / d - 1)) :=
          mul_le_mul (by
            dsimp [g]; rw [← expStepCopy_eq_sample]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
            hq_ub hq_nn (by dsimp [g]; rw [← expStepCopy_eq_sample]; linarith)
      _ = (1 / d) * (f z.1 * g z.2) := by dsimp [f]; rw [← expTailSum_eq_sample]; ring
  have hf_int : ∫ x, f x ∂expIncrementMeasure n =
      ∫ z, (expTailSum k i z) ^ (1 / d - 1) ∂expResampleMeasure n := by
    rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable
      (hmp1.map_eq ▸ hint_f.aestronglyMeasurable)]
    simp only [f, ← expTailSum_eq_sample]
  have hg_int : ∫ y, g y ∂expIncrementMeasure n = u + expStepMean n k := by
    rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable
      (hmp2.map_eq ▸ hint_g.aestronglyMeasurable)]
    simp only [g, ← expStepCopy_eq_sample]
    rw [integral_add (integrable_const u) (integrable_expStepCopy n k), integral_const,
      probReal_univ, one_smul, integral_expStepCopy n k]
  have hprod_eq : ∫ z, (1 / d) * (f z.1 * g z.2) ∂expResampleMeasure n =
      (1 / d) * ((∫ z, (expTailSum k i z) ^ (1 / d - 1) ∂expResampleMeasure n) *
        (u + expStepMean n k)) := by
    rw [integral_const_mul]
    have hp : ∫ z : ExpSample n × ExpSample n, f z.1 * g z.2 ∂expResampleMeasure n =
        (∫ x, f x ∂expIncrementMeasure n) * ∫ y, g y ∂expIncrementMeasure n := by
      rw [expResampleMeasure_def, integral_prod_mul f g]
    rw [hp, hf_int, hg_int]
  calc |∫ z, ((A + expTailSum k i z + u) ^ (1 / d) -
          (A + expTailSum k i z + expStepCopy k z) ^ (1 / d)) ∂expResampleMeasure n|
      = ‖∫ z, ((A + expTailSum k i z + u) ^ (1 / d) -
          (A + expTailSum k i z + expStepCopy k z) ^ (1 / d)) ∂expResampleMeasure n‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖(A + expTailSum k i z + u) ^ (1 / d) -
          (A + expTailSum k i z + expStepCopy k z) ^ (1 / d)‖ ∂expResampleMeasure n :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, (1 / d) * (f z.1 * g z.2) ∂expResampleMeasure n :=
        integral_mono_ae (integrable_tail_rpow_diff (n := n) hd A u hA hu k i).norm
          hint_prod hae_bd
    _ = (1 / d) * ((∫ z, (expTailSum k i z) ^ (1 / d - 1) ∂expResampleMeasure n) *
          (u + expStepMean n k)) := hprod_eq
    _ ≤ (1 / d) * ((C₀ * (n : ℝ) ^ (2 - 2 / d) * ((i - k : ℕ) : ℝ) ^ (1 / d - 1)) *
          (u + expStepMean n k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htail_bd
          (by linarith [expStepMean_pos hk1 (by omega : k ≤ n)])) (by positivity)
    _ = (C₀ / d) * (n : ℝ) ^ (2 - 2 / d) * ((i - k : ℕ) : ℝ) ^ (1 / d - 1) *
          (u + expStepMean n k) := by ring

end Papers.arxiv_2510_22701
