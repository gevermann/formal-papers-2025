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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_22701.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.HasLaw
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.IncompleteBeta
import Papers.arxiv_2510_22701.VarianceProxyResampling
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Sharpness of the Additive Term in Proposition 3.3

Sharpness result on `expResampleMeasure n` showing that the purely multiplicative upper bound
$\mathbf{1}[\mathcal{A}_{n,k}] \widehat{\Delta}_{n,k}^2 \le (1 + o(1)) V_{n,k}$ fails on a
positive-measure cylinder neighborhood of $\{X_1 = \mathbb{E} X_1, \dots, X_k = \mathbb{E} X_k\}$
under standard Lean axioms (`arXiv:2510.22701v2`), confirming why Proposition 3.3 includes the
additive $\mathbb{E} V_{n,k}$ error term.

## Main declarations

* `Papers.arxiv_2510_22701.not_ae_indicator_concEvent_martingaleDiff_sq_le_mul_varianceProxy`:
  non-asymptotic sharpness bound showing $\mathbf{1}[\mathcal{A}_{n,k}] \widehat{\Delta}_{n,k}^2
  \le M V_{n,k}$ fails on a set of positive measure for every $d > 1$, $\kappa \ge 1$,
  $2 \le k$, $\lambda_n \le k \le m_n$, and $M \in \mathbb{R}$.
* `not_exists_tendsto_zero_ae_martingaleDiff_sq_le_one_add_mul_varianceProxy`:
  asymptotic sequence-form sharpness bound showing no $\varepsilon_n \to 0$ can satisfy
  $\mathbf{1}[\mathcal{A}_{n,k}] \widehat{\Delta}_{n,k}^2 \le (1 + \varepsilon_n) V_{n,k}$
  almost surely across $k \in [\lambda_n, m_n]$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
* Section 3: Proposition 3.3 (`\label{Ldel}`, equation `\label{Du}`).
* Section 7: proof of Proposition 3.3 (equations `\label{d1}`–`\label{d7}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Concavity Excess and Positive-Measure Cylinder Counterexample -/

private noncomputable def concaveExcess (q a μ u : ℝ) : ℝ :=
  (a + μ) ^ q + q * (a + μ) ^ (q - 1) * (u - μ) - (a + u) ^ q

private lemma hasDerivAt_concaveExcess {q a μ u : ℝ} (hau : 0 < a + u) :
    HasDerivAt (concaveExcess q a μ) (q * (a + μ) ^ (q - 1) - q * (a + u) ^ (q - 1)) u := by
  unfold concaveExcess
  have hlin : HasDerivAt (fun x : ℝ ↦ (a + μ) ^ q + q * (a + μ) ^ (q - 1) * (x - μ))
      (q * (a + μ) ^ (q - 1)) u := by
    simpa using (((hasDerivAt_id u).sub_const μ).const_mul
      (q * (a + μ) ^ (q - 1))).const_add ((a + μ) ^ q)
  have hrpow : HasDerivAt (fun x : ℝ ↦ (a + x) ^ q) (q * (a + u) ^ (q - 1)) u := by
    simpa using ((hasDerivAt_id u).const_add a).rpow_const (Or.inl hau.ne')
  exact hlin.sub hrpow

private lemma concaveExcess_nonneg_and_two_mul {q a μ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hμ : 0 < μ) :
    (∀ u, 0 ≤ u → 0 ≤ concaveExcess q a μ u) ∧ 0 < concaveExcess q a μ (2 * μ) ∧
      ∀ u, 2 * μ ≤ u → concaveExcess q a μ (2 * μ) ≤ concaveExcess q a μ u := by
  have hzero : concaveExcess q a μ μ = 0 := by simp [concaveExcess]
  have hmono : MonotoneOn (concaveExcess q a μ) (Ici μ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici μ)
      (fun x hx ↦ (hasDerivAt_concaveExcess
        (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_concaveExcess
        (by linarith [mem_Ici.mp (interior_subset hx)])).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx' : μ ≤ x := mem_Ici.mp (interior_subset hx)
    rw [(hasDerivAt_concaveExcess (by linarith)).deriv]
    have hle := Real.rpow_le_rpow_of_nonpos (z := q - 1) (by linarith)
      (by linarith : a + μ ≤ a + x) (by linarith)
    nlinarith
  have hanti : AntitoneOn (concaveExcess q a μ) (Icc 0 μ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 μ)
      (fun x hx ↦ (hasDerivAt_concaveExcess (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_concaveExcess
        (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx' := interior_subset hx
    rw [(hasDerivAt_concaveExcess (by linarith [hx'.1])).deriv]
    have hle := Real.rpow_le_rpow_of_nonpos (z := q - 1) (by linarith [hx'.1])
      (by linarith [hx'.2] : a + x ≤ a + μ) (by linarith)
    nlinarith
  refine ⟨fun u hu ↦ ?_, ?_, fun u hu ↦
    hmono (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hu⟩
  · rw [← hzero]
    rcases le_total u μ with huμ | hμu
    · exact hanti ⟨hu, huμ⟩ ⟨hμ.le, le_rfl⟩ huμ
    · exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hμu) hμu
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (concaveExcess q a μ) _
      (by linarith : μ < 2 * μ)
      (fun x hx ↦ (hasDerivAt_concaveExcess (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_concaveExcess (by linarith [hx.1]))
    have hstrict := Real.rpow_lt_rpow_of_neg (z := q - 1) (by linarith)
      (by linarith [hξ.1] : a + μ < a + ξ) (by linarith)
    have hd_pos : 0 < q * (a + μ) ^ (q - 1) - q * (a + ξ) ^ (q - 1) := by nlinarith
    have hmul_pos : 0 < (q * (a + μ) ^ (q - 1) - q * (a + ξ) ^ (q - 1)) * μ := mul_pos hd_pos hμ
    rw [hzero, sub_zero, show 2 * μ - μ = μ by ring, eq_div_iff hμ.ne'] at hslope
    linarith

private noncomputable def counterexamplePoint (n k : ℕ) : ExpResampleSample n :=
  (fun i ↦ if i.1 < k then expStepMean n (i.1 + 1) else 0, 0)

private lemma expStep_counterexamplePoint {n k j : ℕ} (hkn : k ≤ n) (hj : j ∈ Finset.Icc 1 k) :
    expStep j (counterexamplePoint n k) = expStepMean n j := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
  simp [counterexamplePoint, expStep_def, show 1 ≤ j ∧ j ≤ n from ⟨hj1, le_trans hjk hkn⟩,
    show j - 1 < k by omega, show j - 1 + 1 = j by omega]

private lemma martingaleDiff_counterexamplePoint_pos {d α : ℝ} (hd : 1 < d) {n κ k : ℕ}
    (hk2 : 2 ≤ k) (hkl : lambdaCutoff α n ≤ k) (hkm : k ≤ bulkCutoff n κ) :
    0 < martingaleDiff d α κ k (counterexamplePoint n k) := by
  have hkn : k ≤ n := le_trans hkm (by simp [bulkCutoff_def])
  have hk1 : 1 ≤ k := by omega
  have hq0 : 0 < 1 / d := div_pos one_pos (by linarith)
  have hq1 : 1 / d < 1 := (div_lt_one (by linarith)).mpr hd
  let ωStar := counterexamplePoint n k
  have hmc_k1 : expMatchedCost (k - 1) ωStar = expMean n (k - 1) := by
    rw [expMatchedCost_def, expMean_def]
    exact Finset.sum_congr rfl fun j hj ↦
      expStep_counterexamplePoint hkn (Finset.Icc_subset_Icc_right (by omega) hj)
  have hstep_k : expStep k ωStar = expStepMean n k :=
    expStep_counterexamplePoint hkn (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)
  set Ak : ℝ := expMean n (k - 1); set μk : ℝ := expStepMean n k
  have hμk_pos : 0 < μk := expStepMean_pos hk1 hkn
  have hAk_pos : 0 < Ak := lt_of_lt_of_le (expStepMean_pos (n := n) le_rfl (by omega)) (by
    dsimp [Ak]; rw [expMean_def]
    exact Finset.single_le_sum (f := fun j ↦ expStepMean n j)
      (fun j _ ↦ by rw [expStepMean_def]; split_ifs <;> positivity)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  rw [martingaleDiff_eq_sum_integral_tail hd α hk1 hkl hkm (hmc_k1 ▸ hAk_pos)
      (hstep_k ▸ hμk_pos.le), hmc_k1, hstep_k]
  have hterm_eq : ∀ i ∈ Finset.Icc k (bulkCutoff n κ),
      ∫ z, ((Ak + expTailSum k i z + μk) ^ (1 / d) -
        (Ak + expTailSum k i z + expStepCopy k z) ^ (1 / d)) ∂expResampleMeasure n =
      ∫ z, concaveExcess (1 / d) (Ak + expTailSum k i z) μk (expStepCopy k z)
        ∂expResampleMeasure n := fun i _ ↦ by
    have hint_sub := integrable_tail_rpow_diff (n := n) hd Ak μk hAk_pos hμk_pos.le k i
    let slopeFn : ExpSample n → ℝ := fun x ↦
      (1 / d) * (Ak + expTailSumSample k i x + μk) ^ (1 / d - 1)
    let centFn : ExpSample n → ℝ := fun y ↦ expStepSample k y - μk
    have hlin_zero : ∫ z, slopeFn z.1 * centFn z.2 ∂expResampleMeasure n = 0 := by
      rw [expResampleMeasure_def, integral_prod_mul slopeFn centFn]
      have hmp2 : MeasurePreserving Prod.snd (expResampleMeasure n) (expIncrementMeasure n) := by
        rw [expResampleMeasure_def]; exact measurePreserving_snd
      have hm_cent : Measurable centFn := (measurable_expStepSample k).sub measurable_const
      have hm2 : ∫ y, centFn y ∂expIncrementMeasure n = 0 := by
        rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable hm_cent.aestronglyMeasurable,
          show (fun z : ExpResampleSample n ↦ centFn z.2) = fun z ↦ expStepCopy k z - μk from
            funext fun z ↦ by simp [centFn, expStepCopy_eq_sample],
          integral_sub (integrable_expStepCopy n k) (integrable_const _),
          integral_expStepCopy n k, integral_const, probReal_univ, one_smul, sub_self]
      rw [hm2, mul_zero]
    have hint_lin : Integrable (fun z : ExpResampleSample n ↦ slopeFn z.1 * centFn z.2)
        (expResampleMeasure n) := by
      have hdom : Integrable (fun z : ExpResampleSample n ↦
          ((1 / d) * (Ak + μk) ^ (1 / d - 1)) * |expStepCopy k z - μk|) (expResampleMeasure n) :=
        ((integrable_fun_sub (integrable_expStepCopy n k) (integrable_const _)).norm).const_mul _
      have hm : Measurable (fun z : ExpResampleSample n ↦ slopeFn z.1 * centFn z.2) :=
        ((measurable_const.mul (((measurable_const.add (measurable_expTailSumSample k i)).add
          measurable_const).pow_const _)).comp measurable_fst).mul
          (((measurable_expStepSample k).sub measurable_const).comp measurable_snd)
      refine hdom.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_nonneg_expTailSum (n := n) k i] with z hz
      rw [Real.norm_eq_abs]
      dsimp [slopeFn, centFn]
      rw [← expTailSum_eq_sample, ← expStepCopy_eq_sample, abs_mul,
        abs_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) (by linarith) (by linarith) (by linarith))
        hq0.le) (abs_nonneg _)
    have hcongr : (fun z : ExpResampleSample n ↦
        concaveExcess (1 / d) (Ak + expTailSum k i z) μk (expStepCopy k z)) =
        fun z ↦ ((Ak + expTailSum k i z + μk) ^ (1 / d) -
          (Ak + expTailSum k i z + expStepCopy k z) ^ (1 / d)) + slopeFn z.1 * centFn z.2 := by
      funext z; unfold concaveExcess; dsimp [slopeFn, centFn]
      rw [← expTailSum_eq_sample, ← expStepCopy_eq_sample]; ring
    rw [hcongr, integral_add hint_sub hint_lin, hlin_zero, add_zero]
  have hnonneg : ∀ i ∈ Finset.Icc k (bulkCutoff n κ),
      0 ≤ ∫ z, ((Ak + expTailSum k i z + μk) ^ (1 / d) -
        (Ak + expTailSum k i z + expStepCopy k z) ^ (1 / d)) ∂expResampleMeasure n :=
      fun i hi ↦ by
    rw [hterm_eq i hi]; refine integral_nonneg_of_ae ?_
    filter_upwards [ae_nonneg_expTailSum (n := n) k i, ae_nonneg_expStepCopy (n := n) k]
      with z hz hc
    exact (concaveExcess_nonneg_and_two_mul hq0 hq1 (by linarith) hμk_pos).1 _ hc
  refine Finset.sum_pos' hnonneg ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkm⟩, ?_⟩
  rw [hterm_eq k (Finset.mem_Icc.mpr ⟨le_rfl, hkm⟩)]
  have htail0 : ∀ z : ExpResampleSample n, expTailSum k k z = 0 := fun z ↦ expTailSum_self k z
  simp_rw [htail0, add_zero]
  obtain ⟨hc_nn, hc0_pos, hc0_le⟩ := concaveExcess_nonneg_and_two_mul hq0 hq1 hAk_pos hμk_pos
  let E : Set (ExpResampleSample n) := {z | 2 * μk ≤ expStepCopy k z}
  have hE_m : MeasurableSet E := measurableSet_Ici.preimage (measurable_expStepCopy k)
  have hint_ce : Integrable (fun z : ExpResampleSample n ↦
      concaveExcess (1 / d) Ak μk (expStepCopy k z)) (expResampleMeasure n) := by
    have h1 := integrable_tail_rpow_diff (n := n) hd Ak μk hAk_pos hμk_pos.le k k
    have h2 := (integrable_fun_sub (integrable_expStepCopy n k) (integrable_const μk)).const_mul
      ((1 / d) * (Ak + μk) ^ (1 / d - 1))
    refine (h1.add h2).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, htail0, add_zero, concaveExcess]; ring
  have hprob_pos : 0 < (expResampleMeasure n).real E := by
    have hr : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    have hmap : (expResampleMeasure n).real ((expStepCopy k) ⁻¹' Ioi (2 * μk)) =
        (expMeasure (((n - k + 1 : ℕ) : ℝ) ^ 2)).real (Ioi (2 * μk)) := by
      rw [← map_measureReal_apply (measurable_expStepCopy k) measurableSet_Ioi,
        (hasLaw_expStepCopy hk1 hkn).map_eq]
    have hval : (expResampleMeasure n).real {z | 2 * μk < expStepCopy k z} =
        Real.exp (-((((n - k + 1 : ℕ) : ℝ) ^ 2) * (2 * μk))) := by
      simpa [Set.preimage, show 0 ≤ 2 * μk by positivity] using
        hmap.trans (TauCeti.Probability.measureReal_Ioi_expMeasure hr (2 * μk))
    exact lt_of_lt_of_le (by rw [hval]; exact Real.exp_pos _)
      (measureReal_mono fun _ hz ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hz)))
  calc 0 < concaveExcess (1 / d) Ak μk (2 * μk) * (expResampleMeasure n).real E :=
        mul_pos hc0_pos hprob_pos
    _ = ∫ z, E.indicator (fun _ ↦ concaveExcess (1 / d) Ak μk (2 * μk)) z ∂expResampleMeasure n :=
        by rw [integral_indicator_const _ hE_m, smul_eq_mul, mul_comm]
    _ ≤ ∫ z, concaveExcess (1 / d) Ak μk (expStepCopy k z) ∂expResampleMeasure n := by
        refine integral_mono_ae ((integrable_const _).indicator hE_m) hint_ce ?_
        filter_upwards [ae_nonneg_expStepCopy (n := n) k] with z hcopy
        by_cases hz : z ∈ E
        · rw [indicator_of_mem hz]; exact hc0_le _ (mem_ofPred_eq.mp hz)
        · rw [indicator_of_notMem hz]; exact hc_nn _ hcopy

private lemma sum_abs_sub_le_mul {n k m : ℕ} {η : ℝ} (hη : 0 ≤ η) (hmk : m ≤ k)
    {ω : ExpResampleSample n}
    (hbox : ∀ j ∈ Finset.Icc 1 k, |expStep j ω - expStepMean n j| ≤ η / 2) :
    |expMatchedCost m ω - expMean n m| ≤ (k : ℝ) * η := by
  rw [expMatchedCost_def, expMean_def, ← Finset.sum_sub_distrib]
  have h1 := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ η) fun j hj ↦
      le_trans (hbox j (Finset.Icc_subset_Icc_right hmk hj)) (by linarith))
  refine h1.trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hη

private lemma abs_martingaleDiff_sub_counterexamplePoint_le {d α : ℝ} (hd : 1 < d) {n κ k : ℕ}
    (hk2 : 2 ≤ k) (hkl : lambdaCutoff α n ≤ k) (hkm : k ≤ bulkCutoff n κ) {η : ℝ}
    (hη0 : 0 < η) (hη_μ1 : η ≤ expStepMean n 1 / 4) {ω : ExpResampleSample n}
    (hbox : ∀ j ∈ Finset.Icc 1 k, |expStep j ω - expStepMean n j| ≤ η / 2) :
    |martingaleDiff d α κ k ω - martingaleDiff d α κ k (counterexamplePoint n k)| ≤
      2 * (n : ℝ) * ((1 / d) * (expStepMean n 1 / 2) ^ (1 / d - 1)) * (k : ℝ) * η := by
  have hkn : k ≤ n := le_trans hkm (by simp [bulkCutoff_def])
  have hk1 : 1 ≤ k := by omega
  set μ1 := expStepMean n 1
  have hμ1_pos : 0 < μ1 := expStepMean_pos le_rfl (by omega)
  set L : ℝ := (1 / d) * (μ1 / 2) ^ (1 / d - 1)
  have hL_pos : 0 < L := mul_pos (div_pos one_pos (by linarith))
    (Real.rpow_pos_of_pos (by linarith) _)
  let ωStar := counterexamplePoint n k
  have hmc_star_k1 : expMatchedCost (k - 1) ωStar = expMean n (k - 1) := by
    rw [expMatchedCost_def, expMean_def]
    exact Finset.sum_congr rfl fun j hj ↦
      expStep_counterexamplePoint hkn (Finset.Icc_subset_Icc_right (by omega) hj)
  have hstep_star_k : expStep k ωStar = expStepMean n k :=
    expStep_counterexamplePoint hkn (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)
  have hAk_ge : μ1 ≤ expMean n (k - 1) := by
    rw [expMean_def]
    exact Finset.single_le_sum (f := fun j ↦ expStepMean n j)
      (fun j _ ↦ by rw [expStepMean_def]; split_ifs <;> positivity)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hstep_pos : ∀ j ∈ Finset.Icc 1 k, μ1 / 2 ≤ expStep j ω := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    linarith [(abs_le.mp (hbox j hj)).1, expStepMean_one_le hj1 (le_trans hjk hkn)]
  have hmc_k1_ge : μ1 / 2 ≤ expMatchedCost (k - 1) ω := by
    rw [expMatchedCost_def]
    exact le_trans (hstep_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩))
      (Finset.single_le_sum (fun j hj ↦ le_trans (by positivity)
        (hstep_pos j (Finset.Icc_subset_Icc_right (by omega) hj)))
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hstep_k_nn : 0 ≤ expStep k ω :=
    le_trans (by positivity) (hstep_pos k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩))
  have hμk_pos : 0 < expStepMean n k := expStepMean_pos hk1 hkn
  have hdiff_k1 : |expMatchedCost (k - 1) ω - expMatchedCost (k - 1) ωStar| ≤ (k : ℝ) * η := by
    rw [hmc_star_k1]; exact sum_abs_sub_le_mul hη0.le (by omega) hbox
  have hIcc_k : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hdiff_k : |(expMatchedCost (k - 1) ω + expStep k ω) -
      (expMatchedCost (k - 1) ωStar + expStep k ωStar)| ≤ (k : ℝ) * η := by
    have h1 : expMatchedCost (k - 1) ω + expStep k ω = expMatchedCost k ω := by
      rw [expMatchedCost_def, expMatchedCost_def, hIcc_k, Finset.sum_insert (by simp; omega)]
      ring
    have h2 : expMatchedCost (k - 1) ωStar + expStep k ωStar = expMean n k := by
      rw [hmc_star_k1, hstep_star_k, expMean_def, expMean_def, hIcc_k,
        Finset.sum_insert (by simp; omega)]; ring
    rw [h1, h2]; exact sum_abs_sub_le_mul hη0.le le_rfl hbox
  rw [martingaleDiff_eq_sum_integral_tail hd α hk1 hkl hkm (by linarith) hstep_k_nn,
    martingaleDiff_eq_sum_integral_tail hd α hk1 hkl hkm
      (by linarith [hmc_star_k1]) (by rw [hstep_star_k]; exact hμk_pos.le),
    ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.Icc k (bulkCutoff n κ),
      |∫ z, ((expMatchedCost (k - 1) ω + expTailSum k i z + expStep k ω) ^ (1 / d) -
          (expMatchedCost (k - 1) ω + expTailSum k i z + expStepCopy k z) ^ (1 / d))
          ∂expResampleMeasure n -
        ∫ z, ((expMatchedCost (k - 1) ωStar + expTailSum k i z + expStep k ωStar) ^ (1 / d) -
          (expMatchedCost (k - 1) ωStar + expTailSum k i z + expStepCopy k z) ^ (1 / d))
          ∂expResampleMeasure n| ≤ 2 * L * (k : ℝ) * η := fun i _ ↦ by
    have hint_a := integrable_tail_rpow_diff (n := n) hd (expMatchedCost (k - 1) ω) (expStep k ω)
      (by linarith) hstep_k_nn k i
    have hint_b := integrable_tail_rpow_diff (n := n) hd (expMatchedCost (k - 1) ωStar)
      (expStep k ωStar) (by linarith [hmc_star_k1]) (by rw [hstep_star_k]; exact hμk_pos.le) k i
    rw [← integral_sub hint_a hint_b, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hae_bd : ∀ᵐ z ∂expResampleMeasure n,
        ‖((expMatchedCost (k - 1) ω + expTailSum k i z + expStep k ω) ^ (1 / d) -
            (expMatchedCost (k - 1) ω + expTailSum k i z + expStepCopy k z) ^ (1 / d)) -
          ((expMatchedCost (k - 1) ωStar + expTailSum k i z + expStep k ωStar) ^ (1 / d) -
            (expMatchedCost (k - 1) ωStar + expTailSum k i z + expStepCopy k z) ^ (1 / d))‖ ≤
          2 * L * (k : ℝ) * η := by
      filter_upwards [ae_nonneg_expTailSum (n := n) k i, ae_nonneg_expStepCopy (n := n) k]
        with z hz hcopy
      have hl1 := rpow_lipschitz_of_ge hd (by linarith : 0 < μ1 / 2)
        (by linarith : μ1 / 2 ≤ expMatchedCost (k - 1) ω + expTailSum k i z + expStep k ω)
        (by linarith [hmc_star_k1, hstep_star_k] :
          μ1 / 2 ≤ expMatchedCost (k - 1) ωStar + expTailSum k i z + expStep k ωStar)
      have hl2 := rpow_lipschitz_of_ge hd (by linarith : 0 < μ1 / 2)
        (by linarith : μ1 / 2 ≤ expMatchedCost (k - 1) ω + expTailSum k i z + expStepCopy k z)
        (by linarith [hmc_star_k1] :
          μ1 / 2 ≤ expMatchedCost (k - 1) ωStar + expTailSum k i z + expStepCopy k z)
      rw [show (expMatchedCost (k - 1) ω + expTailSum k i z + expStep k ω) -
        (expMatchedCost (k - 1) ωStar + expTailSum k i z + expStep k ωStar) =
        (expMatchedCost (k - 1) ω + expStep k ω) -
        (expMatchedCost (k - 1) ωStar + expStep k ωStar) by ring] at hl1
      rw [show (expMatchedCost (k - 1) ω + expTailSum k i z + expStepCopy k z) -
        (expMatchedCost (k - 1) ωStar + expTailSum k i z + expStepCopy k z) =
        expMatchedCost (k - 1) ω - expMatchedCost (k - 1) ωStar by ring] at hl2
      have hb1 := hl1.trans (mul_le_mul_of_nonneg_left hdiff_k hL_pos.le)
      have hb2 := hl2.trans (mul_le_mul_of_nonneg_left hdiff_k1 hL_pos.le)
      rw [Real.norm_eq_abs, show
        ((expMatchedCost (k - 1) ω + expTailSum k i z + expStep k ω) ^ (1 / d) -
          (expMatchedCost (k - 1) ω + expTailSum k i z + expStepCopy k z) ^ (1 / d)) -
        ((expMatchedCost (k - 1) ωStar + expTailSum k i z + expStep k ωStar) ^ (1 / d) -
          (expMatchedCost (k - 1) ωStar + expTailSum k i z + expStepCopy k z) ^ (1 / d)) =
        ((expMatchedCost (k - 1) ω + expTailSum k i z + expStep k ω) ^ (1 / d) -
          (expMatchedCost (k - 1) ωStar + expTailSum k i z + expStep k ωStar) ^ (1 / d)) -
        ((expMatchedCost (k - 1) ω + expTailSum k i z + expStepCopy k z) ^ (1 / d) -
          (expMatchedCost (k - 1) ωStar + expTailSum k i z + expStepCopy k z) ^ (1 / d)) by ring]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).2],
        by linarith [(abs_le.mp hb1).2, (abs_le.mp hb2).1]⟩
    exact (integral_mono_ae (integrable_fun_sub hint_a hint_b).norm
      (integrable_const _) hae_bd).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have hbm_n : bulkCutoff n κ ≤ n := by simp [bulkCutoff_def]
  calc |∑ i ∈ Finset.Icc k (bulkCutoff n κ), _|
      ≤ ∑ i ∈ Finset.Icc k (bulkCutoff n κ), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Icc k (bulkCutoff n κ), (2 * L * (k : ℝ) * η) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc k (bulkCutoff n κ)).card : ℝ) * (2 * L * (k : ℝ) * η) := by
        simp [nsmul_eq_mul]
    _ ≤ (n : ℝ) * (2 * L * (k : ℝ) * η) :=
        mul_le_mul_of_nonneg_right (by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : bulkCutoff n κ + 1 - k ≤ n))
          (by positivity)
    _ = 2 * (n : ℝ) * L * (k : ℝ) * η := by ring

private lemma measure_prefixCylinder_ne_zero {n : ℕ} (k : ℕ) {η : ℝ} (hη0 : 0 < η)
    (hη_μ1 : η ≤ expStepMean n 1 / 4) :
    (expResampleMeasure n)
      (⋂ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k),
        (expStep (n := n) (j.1 + 1)) ⁻¹'
          Ioc (expStepMean n (j.1 + 1) - η / 2) (expStepMean n (j.1 + 1) + η / 2)) ≠ 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_expStep n) S
    (fun _ _ ↦ measurableSet_Ioc)]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  have hj1 : 1 ≤ j.1 + 1 := by omega
  have hjn : j.1 + 1 ≤ n := by omega
  set a := expStepMean n (j.1 + 1) - η / 2
  set b := expStepMean n (j.1 + 1) + η / 2
  have ha_nn : 0 ≤ a := by dsimp [a]; linarith [expStepMean_one_le hj1 hjn]
  have hab : a < b := by dsimp [a, b]; linarith
  set r : ℝ := ((n - (j.1 + 1) + 1 : ℕ) : ℝ) ^ 2
  have hr : 0 < r := by
    have : (0 : ℝ) < ((n - (j.1 + 1) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hlaw := hasLaw_expStep (n := n) hj1 hjn
  intro hzero
  have hreal_zero : (expMeasure r).real (Ioc a b) = 0 := by
    rw [← hlaw.map_eq, map_measureReal_apply (measurable_expStep (j.1 + 1)) measurableSet_Ioc]
    simp [Measure.real, a, b, hzero]
  have hdisj : Disjoint (Ioc a b) (Ioi b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 (mem_Ioi.mp hx2)
  have hadd : (expMeasure r).real (Ioi a) =
      (expMeasure r).real (Ioc a b) + (expMeasure r).real (Ioi b) := by
    rw [← Ioc_union_Ioi_eq_Ioi hab.le, measureReal_union hdisj measurableSet_Ioi]
  rw [hreal_zero, zero_add, TauCeti.Probability.measureReal_Ioi_expMeasure hr a,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr b,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ha_nn),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h (by linarith))] at hadd
  linarith [Real.exp_lt_exp.mpr (by nlinarith : -(r * b) < -(r * a))]

/-- Genuine-carrier counterexample showing that for every $d > 1$, $\kappa \ge 1$, $2 \le k$,
$\lambda_n \le k \le m_n$, and $M \in \mathbb{R}$, the multiplicative bound
$\mathbf{1}[\mathcal{A}_{n,k}] \widehat{\Delta}_{n,k}^2 \le M V_{n,k}$ fails on a set of strictly
positive `expResampleMeasure n` measure. -/
theorem not_ae_indicator_concEvent_martingaleDiff_sq_le_mul_varianceProxy
    {d α : ℝ} (hd : 1 < d) {n κ k : ℕ} (hκ : 1 ≤ κ) (hk2 : 2 ≤ k)
    (hkl : lambdaCutoff α n ≤ k) (hkm : k ≤ bulkCutoff n κ) (M : ℝ) :
    ¬ (∀ᵐ ω ∂expResampleMeasure n,
        (concEvent n κ k).indicator (fun ω' ↦ (martingaleDiff d α κ k ω') ^ 2) ω ≤
          M * varianceProxy d κ k ω) := by
  have hkn : k ≤ n := le_trans hkm (by simp [bulkCutoff_def])
  have hk1 : 1 ≤ k := by omega
  set cStar : ℝ := martingaleDiff d α κ k (counterexamplePoint n k)
  have hcStar_pos : 0 < cStar := martingaleDiff_counterexamplePoint_pos hd hk2 hkl hkm
  set μ1 : ℝ := expStepMean n 1
  have hμ1_pos : 0 < μ1 := expStepMean_pos le_rfl (by omega)
  set L : ℝ := (1 / d) * (μ1 / 2) ^ (1 / d - 1)
  have hL_pos : 0 < L := mul_pos (div_pos one_pos (by linarith))
    (Real.rpow_pos_of_pos (by linarith) _)
  have hrad_pos : ∀ j ≤ n, 0 < concRadius n κ j := fun j hjn ↦ by
    rw [concRadius_def]
    have h1 : (0 : ℝ) < (n : ℝ) - (j : ℝ) + 1 := by
      have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hjn; linarith
    have h2 : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
    positivity
  have hrad_k_pos := hrad_pos k hkn
  have hrad_k1_pos := hrad_pos (k - 1) (by omega)
  set Kcoef : ℝ := max (|M|) 1 * ((xiSum n κ d k) ^ 2 / d ^ 2 + 1)
  have hK_pos : 0 < Kcoef := by positivity
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set η1 : ℝ := min (μ1 / 4) 1
  set η2 : ℝ := min (concRadius n κ k / (k : ℝ)) (concRadius n κ (k - 1) / (k : ℝ))
  set η3 : ℝ := min (cStar / (4 * (n : ℝ) * L * (k : ℝ))) (cStar ^ 2 / (8 * Kcoef))
  set η : ℝ := min η1 (min η2 η3)
  have hη_pos : 0 < η := by
    refine lt_min (lt_min (by linarith) one_pos) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) <;>
      positivity
  have hη_μ1 : η ≤ μ1 / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη_one : η ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη_rk : (k : ℝ) * η ≤ concRadius n κ k := by
    have h : η ≤ concRadius n κ k / (k : ℝ) :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    rwa [le_div_iff₀ hkR_pos, mul_comm] at h
  have hη_rk1 : (k : ℝ) * η ≤ concRadius n κ (k - 1) := by
    have h : η ≤ concRadius n κ (k - 1) / (k : ℝ) :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    rwa [le_div_iff₀ hkR_pos, mul_comm] at h
  have hη_lip : 2 * (n : ℝ) * L * (k : ℝ) * η ≤ cStar / 2 := by
    have h : η ≤ cStar / (4 * (n : ℝ) * L * (k : ℝ)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hη_var : Kcoef * η < cStar ^ 2 / 4 := by
    have h : η ≤ cStar ^ 2 / (8 * Kcoef) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h; linarith [sq_pos_of_pos hcStar_pos]
  intro hae
  refine measure_prefixCylinder_ne_zero k hη_pos hη_μ1
    (measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae))
  rw [mem_ofPred_eq, not_le]
  have hbox : ∀ j ∈ Finset.Icc 1 k, |expStep j ω - expStepMean n j| ≤ η / 2 := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    have hmem := Set.mem_iInter₂.mp hω ⟨j - 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩)
    simp only [mem_preimage, show j - 1 + 1 = j by omega, mem_Ioc] at hmem
    exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hconc : ω ∈ concEvent n κ k :=
    mem_concEvent_iff.mpr ⟨le_trans (sum_abs_sub_le_mul hη_pos.le le_rfl hbox) hη_rk,
      le_trans (sum_abs_sub_le_mul hη_pos.le (by omega) hbox) hη_rk1⟩
  have hmd_ge : cStar / 2 ≤ martingaleDiff d α κ k ω := by
    have hlip := (abs_martingaleDiff_sub_counterexamplePoint_le hd hk2 hkl hkm hη_pos
      hη_μ1 hbox).trans hη_lip
    linarith [(abs_le.mp hlip).1]
  have hsq_ge : cStar ^ 2 / 4 ≤ (martingaleDiff d α κ k ω) ^ 2 := by nlinarith
  have hvar_lt : M * varianceProxy d κ k ω < cStar ^ 2 / 4 := by
    have hstep_sq : (expStep k ω - expStepMean n k) ^ 2 ≤ η ^ 2 := by
      have habs := le_trans (hbox k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)) (by linarith : η / 2 ≤ η)
      exact sq_le_sq.mpr (by rwa [abs_of_pos hη_pos])
    have hvp_nn : 0 ≤ varianceProxy d κ k ω := by rw [varianceProxy_def]; positivity
    calc M * varianceProxy d κ k ω
        ≤ |M| * varianceProxy d κ k ω := mul_le_mul_of_nonneg_right (le_abs_self M) hvp_nn
      _ ≤ max (|M|) 1 * (((xiSum n κ d k) ^ 2 / d ^ 2 + 1) * η ^ 2) := by
          rw [varianceProxy_def]
          refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity)
          calc (xiSum n κ d k) ^ 2 / d ^ 2 * (expStep k ω - expStepMean n k) ^ 2
              ≤ (xiSum n κ d k) ^ 2 / d ^ 2 * η ^ 2 :=
                mul_le_mul_of_nonneg_left hstep_sq (by positivity)
            _ ≤ ((xiSum n κ d k) ^ 2 / d ^ 2 + 1) * η ^ 2 := by nlinarith [sq_nonneg η]
      _ = Kcoef * η ^ 2 := by dsimp [Kcoef]; ring
      _ ≤ Kcoef * η := mul_le_mul_of_nonneg_left (by nlinarith [hη_pos, hη_one]) hK_pos.le
      _ < cStar ^ 2 / 4 := hη_var
  rw [indicator_of_mem hconc]; linarith

/-- Asymptotic sequence-form counterexample: for any $d > 1$, $0 < \alpha < 1/2$, and sequence
$\kappa_n$ with $(\log n)^4 \le \kappa_n$ eventually and $\kappa_n / n \to 0$, there is no
sequence $\varepsilon_n \to 0$ satisfying $\mathbf{1}[\mathcal{A}_{n,k}]
\widehat{\Delta}_{n,k}^2 \le (1 + \varepsilon_n) V_{n,k}$ almost surely across
$k \in [\lambda_n, m_n]$. -/
theorem not_exists_tendsto_zero_ae_martingaleDiff_sq_le_one_add_mul_varianceProxy
    {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α) (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∀ᵐ ω ∂expResampleMeasure n,
          (concEvent n (κ n) k).indicator (fun ω' ↦ (martingaleDiff d α (κ n) k ω') ^ 2) ω ≤
            (1 + ε n) * varianceProxy d (κ n) k ω := by
  rintro ⟨ε, -, h_ev⟩
  have hpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1 / 2)) atTop (𝓝 0) := by
    rw [show α - 1 / 2 = -(1 / 2 - α) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - α)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, ⟨⟨⟨⟨hlog, hplt⟩, hκlt⟩, hn16⟩, hall⟩⟩ :=
    ((((hκ_log.and (hpow_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
      (hκ_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
      (eventually_ge_atTop 16)).and h_ev).exists
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn16R : (16 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn16
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hnR_pos]; linarith [Real.exp_one_lt_d9]
  have hκ1 : 1 ≤ κ n := by
    have : 1 < κ n := by exact_mod_cast lt_of_lt_of_le (one_lt_pow₀ hlog_gt1 (by norm_num)) hlog
    omega
  have hlam2 : 2 ≤ lambdaCutoff α n := by
    rw [lambdaCutoff_def]
    have hpow2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α) := by
      calc (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hα0])
    exact_mod_cast le_trans hpow2 (Nat.le_ceil _)
  have hlam_le_bulk : lambdaCutoff α n ≤ bulkCutoff n (κ n) := by
    rw [lambdaCutoff_def, bulkCutoff_def]
    have hpow_n : (n : ℝ) ^ ((1 : ℝ) / 2 + α) < (n : ℝ) / 4 := by
      rw [show (n : ℝ) ^ ((1 : ℝ) / 2 + α) = (n : ℝ) * (n : ℝ) ^ (α - 1 / 2) by
        rw [← Real.rpow_one_add' hnR_pos.le (by linarith)]; congr 1; ring]
      nlinarith
    have hceil_lt : (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 + α)) : ℝ) < (n : ℝ) / 4 + 1 :=
      lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity)) (by linarith)
    have hκ_lt_n : (κ n : ℝ) < (n : ℝ) / 4 := by
      rwa [div_lt_iff₀ hnR_pos, show (1 / 4 : ℝ) * (n : ℝ) = (n : ℝ) / 4 by ring] at hκlt
    have hnat : Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 + α)) + κ n ≤ n := by
      exact_mod_cast (by linarith :
        (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 + α)) : ℝ) + (κ n : ℝ) ≤ (n : ℝ))
    omega
  exact not_ae_indicator_concEvent_martingaleDiff_sq_le_mul_varianceProxy hd hκ1 hlam2 le_rfl
    hlam_le_bulk (1 + ε n) (hall (lambdaCutoff α n) (Finset.mem_Icc.mpr ⟨le_rfl, hlam_le_bulk⟩))

end Papers.arxiv_2510_22701
