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

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2510_22701.BulkVarianceProxy
import Papers.arxiv_2510_22701.BulkVarianceProxyCrit
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.ExpTailBounds
import Papers.arxiv_2510_22701.MartingaleDecomp
import Papers.arxiv_2510_22701.MartingaleDiffBounds
import Papers.arxiv_2510_22701.VarianceProxyApprox
import Papers.arxiv_2510_22701.VarianceProxyResampling
import Papers.arxiv_2510_22701.WeibullBulkMeanVar

/-!
# Optional Quadratic Variation Stabilization for Weibull Bulk Matching Cost

Variance decay $\mathrm{Var}(\sum_{k=1}^{m_n} \widehat{\Delta}_{n,k}^2) = o(n^{2(1 - 2/d)})$
for $d > 2$ and $\mathrm{Var}(\sum_{k=1}^{m_n} \widehat{\Delta}_{n,k}^2) = o((\log n)^2)$ for
$d = 2$ from Theorem 5.3 (`\label{Tclt1}`, equations `\label{vaR1}`) for $0 < \alpha < 1/2$ and
$\log^4 n \le \kappa_n \ll n^{(d - 2)/(2(d - 1))}$ ($d > 2$) or
$\kappa_n / n \to 0$, $\log \kappa_n / \log n \to 0$ ($d = 2$), proved under standard Lean axioms
(`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.tendsto_variance_sum_martingaleDiff_sq_div`: proof for $d > 2$ that
  $\mathrm{Var}(\sum_{k=1}^{m_n} \widehat{\Delta}_{n,k}^2) / n^{2(1 - 2/d)} \to 0$.
* `Papers.arxiv_2510_22701.tendsto_variance_sum_martingaleDiff_sq_div_two`: proof for $d = 2$
  that $\mathrm{Var}(\sum_{k=1}^{m_n} \widehat{\Delta}_{n,k}^2) / (\log n)^2 \to 0$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 5: verification of McLeish condition (3) via `\label{vaR1}`, and `\label{S3}` for $d >
2$ and $d = 2$.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Cauchy–Schwarz and Covariance Decomposition Helpers -/

private lemma integral_mul_le_sqrt_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  let A : ℝ := ∫ ω, (f ω) ^ 2 ∂μ
  let B : ℝ := ∫ ω, (g ω) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have h2ab : ∀ t : ℝ, 0 ≤ t →
      2 * t * ∫ ω, f ω * g ω ∂μ ≤ t ^ 2 * A + B := fun t ht ↦ by
    have hnn : 0 ≤ ∫ ω, (t ^ 2 * (f ω) ^ 2 - 2 * t * (f ω * g ω) + (g ω) ^ 2) ∂μ :=
      integral_nonneg fun ω ↦ show (0 : ℝ) ≤ t ^ 2 * (f ω) ^ 2 - 2 * t * (f ω * g ω) + (g ω) ^ 2 by
        nlinarith [sq_nonneg (t * f ω - g ω)]
    have hint1 : Integrable (fun ω ↦ t ^ 2 * (f ω) ^ 2 - 2 * t * (f ω * g ω)) μ :=
      (hf2.const_mul _).sub (hfg.const_mul _)
    rw [integral_add hint1 hg2, integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    dsimp [A, B]; linarith
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hstep : ∀ M : ℝ, 0 ≤ M → M * ∫ ω, f ω * g ω ∂μ ≤ B := fun M hM ↦ by
      have h := h2ab (M / 2) (by positivity)
      rw [← hA0, mul_zero, zero_add, show 2 * (M / 2) = M by ring] at h
      exact h
    have hle0 : ∫ ω, f ω * g ω ∂μ ≤ 0 := by
      by_contra! hpos
      have := hstep ((B + 1) / ∫ ω, f ω * g ω ∂μ) (by positivity)
      rw [div_mul_cancel₀ _ hpos.ne'] at this; linarith
    exact hle0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · let t : ℝ := Real.sqrt (B / A)
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 * A = B := by
      rw [Real.sq_sqrt (div_nonneg hB hA), div_mul_cancel₀ _ hA_pos.ne']
    have h := h2ab t ht
    rw [ht2, show B + B = 2 * B by ring] at h
    rcases eq_or_lt_of_le hB with hB0 | hB_pos
    · have hstep : ∀ M : ℝ, 0 < M → M * ∫ ω, f ω * g ω ∂μ ≤ A := fun M hM ↦ by
        have h' := h2ab (2 / M) (by positivity)
        rw [← hB0, add_zero] at h'
        have hmul := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ M ^ 2 / 4)
        have hl : 2 * (2 / M) * (∫ ω, f ω * g ω ∂μ) * (M ^ 2 / 4) =
            M * ∫ ω, f ω * g ω ∂μ := by field_simp [hM.ne']; ring
        have hr : (2 / M) ^ 2 * A * (M ^ 2 / 4) = A := by field_simp [hM.ne']; ring
        linarith
      have hle0 : ∫ ω, f ω * g ω ∂μ ≤ 0 := by
        by_contra! hpos
        have := hstep ((A + 1) / ∫ ω, f ω * g ω ∂μ) (by positivity)
        rw [div_mul_cancel₀ _ hpos.ne'] at this; linarith
      exact hle0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have hmul : ∫ ω, f ω * g ω ∂μ ≤ B / t := by
        rw [le_div_iff₀ ht_pos]; linarith
      refine hmul.trans_eq ?_
      dsimp [t]
      rw [Real.sqrt_div hB, div_div_eq_mul_div]
      calc B * Real.sqrt A / Real.sqrt B
          = (Real.sqrt B * Real.sqrt B) * Real.sqrt A / Real.sqrt B := by
            rw [Real.mul_self_sqrt hB_pos.le]
        _ = Real.sqrt A * Real.sqrt B := by
            rw [mul_assoc (Real.sqrt B), mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hB_pos).ne',
              mul_comm]

private lemma prod_sub_le_mul_of_nonneg {A B p₁ p₂ q₁ q₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h1 : p₁ - q₁ ≤ A) (h2 : p₂ - q₂ ≤ B) :
    p₁ * p₂ - (p₁ * q₂ + p₂ * q₁) ≤ A * B := by
  by_cases hA' : p₁ - q₁ ≤ 0
  · have hle : p₁ ≤ q₁ := by linarith
    have h3 : p₁ * p₂ - p₂ * q₁ ≤ 0 := by nlinarith
    have h4 : 0 ≤ p₁ * q₂ := mul_nonneg hp₁ hq₂
    have h5 : 0 ≤ A * B := mul_nonneg hA hB
    linarith
  · by_cases hB' : p₂ - q₂ ≤ 0
    · have hle : p₂ ≤ q₂ := by linarith
      have h3 : p₁ * p₂ - p₁ * q₂ ≤ 0 := by nlinarith
      have h4 : 0 ≤ p₂ * q₁ := mul_nonneg hp₂ hq₁
      have h5 : 0 ≤ A * B := mul_nonneg hA hB
      linarith
    · push Not at hA' hB'
      have hmul : (p₁ - q₁) * (p₂ - q₂) ≤ A * B :=
        mul_le_mul h1 h2 hB'.le hA
      have hq : 0 ≤ q₁ * q₂ := mul_nonneg hq₁ hq₂
      linarith

private lemma measurableSet_concEvent_local {n : ℕ} (κ k : ℕ) :
    MeasurableSet (concEvent n κ k) := by
  have hm : ∀ j, Measurable (fun ω : ExpResampleSample n ↦ |expMatchedCost j ω - expMean n j|) :=
    fun j ↦ ((measurable_expMatchedCost j).sub measurable_const).norm
  have hset : concEvent n κ k = {ω | |expMatchedCost k ω - expMean n k| ≤ concRadius n κ k} ∩
      {ω | |expMatchedCost (k - 1) ω - expMean n (k - 1)| ≤ concRadius n κ (k - 1)} := by
    ext ω; simp [concEvent_def]
  exact hset ▸ (measurableSet_Iic.preimage (hm k)).inter (measurableSet_Iic.preimage (hm (k - 1)))

/-! ### Off-Diagonal Covariance and Variance -/

private lemma offdiag_cov_martingaleDiff_sq_le {d α : ℝ} (hd1 : 1 < d) (hα0 : 0 < α)
    (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop)
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ (ε η : ℕ → ℝ), (∀ n, 0 ≤ ε n) ∧ (∀ n, 0 ≤ η n) ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ j ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∀ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)), j ≠ k →
          cov[(fun ω ↦ (martingaleDiff d α (κ n) j ω) ^ 2),
              (fun ω ↦ (martingaleDiff d α (κ n) k ω) ^ 2); expResampleMeasure n] ≤
            ε n * (∫ ω, varianceProxy d (κ n) j ω ∂expResampleMeasure n) *
                (∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n) +
              η n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) *
                ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) := by
  obtain ⟨δ, hδ_nn, hδ_tend, hδ_ev⟩ :=
    exists_tendsto_zero_martingaleDiff_sq_approx hd1 hα0 hκ_log hκ_div
  obtain ⟨CA, hCA_pos, hAc⟩ := measureReal_compl_concEvent_le
  obtain ⟨CV₁, _, hV1⟩ := integral_pow_varianceProxy_le hd1 1
  obtain ⟨CV₂, hCV₂_pos, hV2⟩ := integral_pow_varianceProxy_le hd1 2
  obtain ⟨_, _, hΔ4⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 4
  obtain ⟨C₈, hC₈_pos, hΔ8⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 8
  let rtail : ℕ → ℝ := fun n ↦ Real.exp (-(3 / 4 : ℝ) * (κ n : ℝ) ^ ((2 : ℝ) / 7))
  have hrtail_nn : ∀ n, 0 ≤ rtail n := fun n ↦ (Real.exp_pos _).le
  have hrtail_tend : Tendsto rtail atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (κ n : ℝ) ^ ((2 : ℝ) / 7)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 7)).comp hκ_top
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds (x := -(3 / 4 : ℝ))).neg_mul_atTop (by norm_num) hpow)
  let K : ℝ := Real.sqrt (2 * CA * C₈) + 2 * CV₁ * Real.sqrt (CA * CV₂)
  let ε : ℕ → ℝ := fun n ↦ 12 * δ n
  let η : ℕ → ℝ := fun n ↦ K * rtail n
  refine ⟨ε, η, fun n ↦ by positivity [hδ_nn n], fun n ↦ by positivity [hrtail_nn n],
    by simpa using hδ_tend.const_mul 12, by simpa using hrtail_tend.const_mul K, ?_⟩
  filter_upwards [eventually_cutoff_bounds hα hκ_div, hκ_top.eventually_ge_atTop 1,
    hκ_log, hδ_ev, hδ_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with
    n ⟨_, hlam1, _, hbn, _⟩ hκ1_r hlog hδk hδ_third
  have hκ1 : 1 ≤ κ n := Nat.one_le_cast.mp hκ1_r
  have h13 : 0 ≤ 1 - 3 * δ n := by linarith
  intro j hj k hk hjk
  have hj_mem := Finset.mem_Icc.mp hj
  have hk_mem := Finset.mem_Icc.mp hk
  have hj1 : 1 ≤ j := le_trans hlam1 hj_mem.1
  have hk1 : 1 ≤ k := le_trans hlam1 hk_mem.1
  have hjn : j ≤ n := le_trans hj_mem.2 hbn
  have hkn : k ≤ n := le_trans hk_mem.2 hbn
  let P := expResampleMeasure n
  let S : ℕ → ExpResampleSample n → ℝ := fun i ω ↦ (martingaleDiff d α (κ n) i ω) ^ 2
  let V : ℕ → ExpResampleSample n → ℝ := fun i ω ↦ varianceProxy d (κ n) i ω
  let Vt : ℕ → ExpResampleSample n → ℝ := fun i ω ↦ varianceProxyAux d (κ n) i ω
  let A : ℕ → Set (ExpResampleSample n) := fun i ↦ concEvent n (κ n) i
  have hS_mem_all : ∀ i, 1 ≤ i → i ≤ bulkCutoff n (κ n) → MemLp (S i) 2 P := fun i hi1 him ↦
    (memLp_two_iff_integrable_sq
      (((stronglyMeasurable_martingaleDiff_ambient d α (κ n) i).pow 2).aestronglyMeasurable)).mpr
      ((hΔ4 n (κ n) i hlog hi1 him).1.congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp [S]; ring))
  have hSj_mem := hS_mem_all j hj1 hj_mem.2
  have hSk_mem := hS_mem_all k hk1 hk_mem.2
  have hprod_int : Integrable (fun ω ↦ S j ω * S k ω) P := hSj_mem.integrable_mul hSk_mem
  have hprod_sq_int : Integrable (fun ω ↦ (S j ω * S k ω) ^ 2) P := by
    have hmem4 : ∀ i, 1 ≤ i → i ≤ bulkCutoff n (κ n) →
        MemLp (fun ω ↦ (S i ω) ^ 2) 2 P := fun i hi1 him ↦
      (memLp_two_iff_integrable_sq
        (((stronglyMeasurable_martingaleDiff_ambient d α (κ n) i).pow 4).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun _ ↦ by dsimp [S]; ring))).mpr
        ((hΔ8 n (κ n) i hlog hi1 him).1.congr
          (Filter.Eventually.of_forall fun _ ↦ by dsimp [S]; ring))
    exact ((hmem4 j hj1 hj_mem.2).integrable_mul (hmem4 k hk1 hk_mem.2)).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)
  let U : Set (ExpResampleSample n) := (A j ∩ A k)ᶜ
  have hU_m : MeasurableSet U :=
    ((measurableSet_concEvent_local (κ n) j).inter (measurableSet_concEvent_local (κ n) k)).compl
  have hU_prob : P.real U ≤ 2 * CA * (rtail n) ^ 2 := by
    have hsub : U ⊆ (A j)ᶜ ∪ (A k)ᶜ := fun ω hω ↦ by
      simp only [U, mem_compl_iff, mem_inter_iff, mem_union, not_and_or] at hω ⊢; exact hω
    have hrt : Real.exp (-(3 / 2 : ℝ) * (κ n : ℝ) ^ ((2 : ℝ) / 7)) = (rtail n) ^ 2 := by
      dsimp [rtail]; rw [← Real.exp_nat_mul]; congr 1; ring
    have h1 := hAc n (κ n) j hκ1 hj1 hj_mem.2
    have h2 := hAc n (κ n) k hκ1 hk1 hk_mem.2
    rw [hrt] at h1 h2
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
  have hbad_prod : ∫ ω in U, S j ω * S k ω ∂P ≤
      Real.sqrt (2 * CA * C₈) * rtail n *
        (((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) := by
    have h1 : Integrable (fun ω ↦ (U.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) P :=
      (integrable_const (1 : ℝ)).indicator hU_m |>.congr (Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ U <;> simp [hω])
    have h2 : Integrable (fun ω ↦ U.indicator (fun _ ↦ (1 : ℝ)) ω * (S j ω * S k ω)) P :=
      (hprod_int.indicator hU_m).congr (Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ U <;> simp [hω])
    have hcs1 := integral_mul_le_sqrt_mul_integral_sq h1 hprod_sq_int h2
    have hind_eq : ∫ ω, U.indicator (fun _ ↦ (1 : ℝ)) ω * (S j ω * S k ω) ∂P =
        ∫ ω in U, S j ω * S k ω ∂P := by
      rw [← integral_indicator hU_m]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ U <;> simp [hω]
    have hP_eq : ∫ ω, (U.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P = P.real U := by
      rw [show (fun ω ↦ (U.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) = U.indicator (fun _ ↦ (1 : ℝ)) from
        funext fun ω ↦ by by_cases hω : ω ∈ U <;> simp [hω],
        integral_indicator hU_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hcs2 := integral_mul_le_sqrt_mul_integral_sq (f := fun ω ↦ (S j ω) ^ 2)
      (g := fun ω ↦ (S k ω) ^ 2)
      ((hΔ8 n (κ n) j hlog hj1 hj_mem.2).1.congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp [S]; ring))
      ((hΔ8 n (κ n) k hlog hk1 hk_mem.2).1.congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp [S]; ring))
      (hprod_sq_int.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp [S]; ring))
    have hprod_eq8 : ∫ ω, (S j ω * S k ω) ^ 2 ∂P =
        ∫ ω, (S j ω) ^ 2 * (S k ω) ^ 2 ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have h8_le : Real.sqrt (∫ ω, (S j ω * S k ω) ^ 2 ∂P) ≤
        Real.sqrt C₈ * (((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) *
          ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) := by
      have h8j := (hΔ8 n (κ n) j hlog hj1 hj_mem.2).2
      have h8k := (hΔ8 n (κ n) k hlog hk1 hk_mem.2).2
      have hpow_le : (∫ ω, (S j ω) ^ 2 * (S k ω) ^ 2 ∂P) ≤
          C₈ * (((n - j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d) *
            ((n - k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d)) := by
        have hsqrt_j : Real.sqrt (∫ ω, ((S j ω) ^ 2) ^ 2 ∂P) ≤
            Real.sqrt C₈ * ((n - j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d) := by
          have hj_bd : ∫ ω, ((S j ω) ^ 2) ^ 2 ∂P ≤
              C₈ * ((n - j + 1 : ℕ) : ℝ) ^ (-(8 : ℝ) / d) := by
            calc ∫ ω, ((S j ω) ^ 2) ^ 2 ∂P
                = ∫ ω, (martingaleDiff d α (κ n) j ω) ^ 8 ∂expResampleMeasure n :=
                  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp [S]; ring)
              _ ≤ C₈ * ((n - j + 1 : ℕ) : ℝ) ^ (-(8 : ℝ) / d) := by
                  simpa only [Nat.cast_ofNat] using h8j
          refine (Real.sqrt_le_sqrt hj_bd).trans_eq ?_
          rw [Real.sqrt_mul hC₈_pos.le,
            Real.sqrt_eq_rpow (((n - j + 1 : ℕ) : ℝ) ^ (-(8 : ℝ) / d)),
            ← Real.rpow_mul (Nat.cast_nonneg _),
            show (-(8 : ℝ) / d) * (1 / 2) = -(4 : ℝ) / d by ring]
        have hsqrt_k : Real.sqrt (∫ ω, ((S k ω) ^ 2) ^ 2 ∂P) ≤
            Real.sqrt C₈ * ((n - k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d) := by
          have hk_bd : ∫ ω, ((S k ω) ^ 2) ^ 2 ∂P ≤
              C₈ * ((n - k + 1 : ℕ) : ℝ) ^ (-(8 : ℝ) / d) := by
            calc ∫ ω, ((S k ω) ^ 2) ^ 2 ∂P
                = ∫ ω, (martingaleDiff d α (κ n) k ω) ^ 8 ∂expResampleMeasure n :=
                  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp [S]; ring)
              _ ≤ C₈ * ((n - k + 1 : ℕ) : ℝ) ^ (-(8 : ℝ) / d) := by
                  simpa only [Nat.cast_ofNat] using h8k
          refine (Real.sqrt_le_sqrt hk_bd).trans_eq ?_
          rw [Real.sqrt_mul hC₈_pos.le,
            Real.sqrt_eq_rpow (((n - k + 1 : ℕ) : ℝ) ^ (-(8 : ℝ) / d)),
            ← Real.rpow_mul (Nat.cast_nonneg _),
            show (-(8 : ℝ) / d) * (1 / 2) = -(4 : ℝ) / d by ring]
        exact hcs2.trans ((mul_le_mul hsqrt_j hsqrt_k (Real.sqrt_nonneg _) (by positivity)).trans_eq
          (by rw [mul_mul_mul_comm, Real.mul_self_sqrt hC₈_pos.le]))
      refine (Real.sqrt_le_sqrt (hprod_eq8 ▸ hpow_le)).trans_eq ?_
      rw [Real.sqrt_mul hC₈_pos.le, Real.sqrt_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        Real.sqrt_eq_rpow (((n - j + 1 : ℕ) : ℝ) ^ _),
        Real.sqrt_eq_rpow (((n - k + 1 : ℕ) : ℝ) ^ _),
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
        show (-(4 : ℝ) / d) * (1 / 2) = -(2 : ℝ) / d by ring]
    have hP_sqrt : Real.sqrt (P.real U) ≤ Real.sqrt (2 * CA) * rtail n := by
      refine (Real.sqrt_le_sqrt hU_prob).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hrtail_nn n)]
    rw [hind_eq, hP_eq] at hcs1
    refine hcs1.trans ((mul_le_mul hP_sqrt h8_le (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
    rw [← mul_assoc, ← mul_assoc, mul_right_comm (Real.sqrt (2 * CA)) (rtail n) (Real.sqrt C₈),
      ← Real.sqrt_mul (by positivity) C₈]; ring
  have hgood_prod : ∫ ω in A j ∩ A k, S j ω * S k ω ∂P ≤
      (1 + 3 * δ n) ^ 2 * (∫ ω, V j ω ∂P) * (∫ ω, V k ω ∂P) := by
    let Yj : ExpResampleSample n → ℝ := fun ω ↦ V j ω + δ n * Vt j ω
    let Yk : ExpResampleSample n → ℝ := fun ω ↦ V k ω + δ n * Vt k ω
    have hYj_int : Integrable Yj P :=
      (integrable_varianceProxy_all n (κ n) j d).add
        ((integrable_varianceProxyAux n (κ n) j d).const_mul _)
    have hYk_int : Integrable Yk P :=
      (integrable_varianceProxy_all n (κ n) k d).add
        ((integrable_varianceProxyAux n (κ n) k d).const_mul _)
    have hne : (⟨j - 1, by omega⟩ : Fin n) ≠ ⟨k - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hind : IndepFun Yj Yk P := by
      have hi := (iIndepFun_varianceProxy_add_aux n (κ n) d (δ n)).indepFun hne
      simpa only [Yj, Yk, V, Vt, show j - 1 + 1 = j by omega, show k - 1 + 1 = k by omega] using hi
    have hY_prod_int : Integrable (fun ω ↦ Yj ω * Yk ω) P :=
      hind.integrable_mul hYj_int hYk_int
    have hY_prod_eq : ∫ ω, Yj ω * Yk ω ∂P = (∫ ω, Yj ω ∂P) * ∫ ω, Yk ω ∂P :=
      hind.integral_fun_mul_eq_mul_integral hYj_int.aestronglyMeasurable
        hYk_int.aestronglyMeasurable
    have hYj_eq : ∫ ω, Yj ω ∂P = (1 + 3 * δ n) * ∫ ω, V j ω ∂P := by
      dsimp [Yj]
      rw [integral_add (integrable_varianceProxy_all n (κ n) j d)
        ((integrable_varianceProxyAux n (κ n) j d).const_mul _),
        integral_const_mul, integral_varianceProxyAux_eq_three_mul d hj1 hjn]
      ring
    have hYk_eq : ∫ ω, Yk ω ∂P = (1 + 3 * δ n) * ∫ ω, V k ω ∂P := by
      dsimp [Yk]
      rw [integral_add (integrable_varianceProxy_all n (κ n) k d)
        ((integrable_varianceProxyAux n (κ n) k d).const_mul _),
        integral_const_mul, integral_varianceProxyAux_eq_three_mul d hk1 hkn]
      ring
    have hae_le : (fun ω ↦ S j ω * S k ω) ≤ᵐ[P.restrict (A j ∩ A k)] fun ω ↦ Yj ω * Yk ω := by
      rw [Filter.EventuallyLE, ae_restrict_iff'
        ((measurableSet_concEvent_local (κ n) j).inter (measurableSet_concEvent_local (κ n) k))]
      filter_upwards [hδk j hj, hδk k hk] with ω hωj hωk ⟨hAj, hAk⟩
      have hj_le : S j ω ≤ Yj ω := by
        dsimp [S, V, Vt, Yj]; linarith [(abs_le.mp (hωj hAj)).2]
      have hk_le : S k ω ≤ Yk ω := by
        dsimp [S, V, Vt, Yk]; linarith [(abs_le.mp (hωk hAk)).2]
      exact mul_le_mul hj_le hk_le (sq_nonneg _)
        (add_nonneg (by dsimp [V]; rw [varianceProxy_def]; positivity)
          (mul_nonneg (hδ_nn n) (varianceProxyAux_nonneg _ _ _ _)))
    calc ∫ ω in A j ∩ A k, S j ω * S k ω ∂P
        ≤ ∫ ω in A j ∩ A k, Yj ω * Yk ω ∂P :=
          setIntegral_mono_ae_restrict hprod_int.integrableOn hY_prod_int.integrableOn hae_le
      _ ≤ ∫ ω, Yj ω * Yk ω ∂P :=
          setIntegral_le_integral hY_prod_int (Filter.Eventually.of_forall fun ω ↦ mul_nonneg
            (add_nonneg (by dsimp [V]; rw [varianceProxy_def]; positivity)
              (mul_nonneg (hδ_nn n) (varianceProxyAux_nonneg _ _ _ _)))
            (add_nonneg (by dsimp [V]; rw [varianceProxy_def]; positivity)
              (mul_nonneg (hδ_nn n) (varianceProxyAux_nonneg _ _ _ _))))
      _ = (1 + 3 * δ n) ^ 2 * (∫ ω, V j ω ∂P) * (∫ ω, V k ω ∂P) := by
          rw [hY_prod_eq, hYj_eq, hYk_eq]; ring
  have hupper : ∫ ω, S j ω * S k ω ∂P ≤
      (1 + 3 * δ n) ^ 2 * (∫ ω, V j ω ∂P) * (∫ ω, V k ω ∂P) +
        Real.sqrt (2 * CA * C₈) * rtail n *
          (((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) := by
    rw [← integral_add_compl ((measurableSet_concEvent_local (κ n) j).inter
      (measurableSet_concEvent_local (κ n) k)) hprod_int]
    exact add_le_add hgood_prod hbad_prod
  have hlow_one : ∀ i ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
      (1 - 3 * δ n) * (∫ ω, V i ω ∂P) -
        Real.sqrt (CA * CV₂) * rtail n * ((n - i + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) ≤
      ∫ ω, S i ω ∂P := by
    intro i hi
    have hi_mem := Finset.mem_Icc.mp hi
    have hi1 : 1 ≤ i := le_trans hlam1 hi_mem.1
    have hin : i ≤ n := le_trans hi_mem.2 hbn
    have hAi_m : MeasurableSet (A i) := measurableSet_concEvent_local (κ n) i
    have hVi_int : Integrable (V i) P := integrable_varianceProxy_all n (κ n) i d
    have hSi_int : Integrable (S i) P := (hS_mem_all i hi1 hi_mem.2).integrable one_le_two
    have hgood_i : ∫ ω in A i, (V i ω - δ n * Vt i ω) ∂P ≤ ∫ ω, S i ω ∂P := by
      have hae_i : (fun ω ↦ V i ω - δ n * Vt i ω) ≤ᵐ[P.restrict (A i)] S i := by
        rw [Filter.EventuallyLE, ae_restrict_iff' hAi_m]
        filter_upwards [hδk i hi] with ω hωi hAi
        dsimp [S, V, Vt]; linarith [(abs_le.mp (hωi hAi)).1]
      exact (setIntegral_mono_ae_restrict
        ((hVi_int.sub ((integrable_varianceProxyAux n (κ n) i d).const_mul _)).integrableOn)
        hSi_int.integrableOn hae_i).trans (setIntegral_le_integral hSi_int
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _))
    have hVi_compl : ∫ ω in (A i)ᶜ, V i ω ∂P ≤
        Real.sqrt (CA * CV₂) * rtail n * ((n - i + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) := by
      have h1 : Integrable (fun ω ↦ ((A i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) P :=
        ((integrable_const (1 : ℝ)).indicator hAi_m.compl).congr
          (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ (A i)ᶜ <;> simp [hω])
      have h2 : Integrable (fun ω ↦ (A i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * V i ω) P :=
        (hVi_int.indicator hAi_m.compl).congr (Filter.Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ (A i)ᶜ <;> simp [hω])
      have hcs := integral_mul_le_sqrt_mul_integral_sq h1 (hV2 n (κ n) i hκ1 hi1 hin).1 h2
      have hP_eq : ∫ ω, ((A i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P = P.real (A i)ᶜ := by
        rw [show (fun ω ↦ ((A i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
            (A i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) from funext fun ω ↦ by
              by_cases hω : ω ∈ (A i)ᶜ <;> simp [hω],
          integral_indicator hAi_m.compl, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have hind_eq : ∫ ω, (A i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * V i ω ∂P =
          ∫ ω in (A i)ᶜ, V i ω ∂P := by
        rw [← integral_indicator hAi_m.compl]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ (A i)ᶜ <;> simp [hω]
      have hrt : Real.exp (-(3 / 2 : ℝ) * (κ n : ℝ) ^ ((2 : ℝ) / 7)) = (rtail n) ^ 2 := by
        dsimp [rtail]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hAc_le := hAc n (κ n) i hκ1 hi1 hi_mem.2
      rw [hrt] at hAc_le
      have hP_sqrt : Real.sqrt (P.real (A i)ᶜ) ≤ Real.sqrt CA * rtail n :=
        (Real.sqrt_le_sqrt hAc_le).trans_eq
          (by rw [Real.sqrt_mul hCA_pos.le, Real.sqrt_sq (hrtail_nn n)])
      have hV_sqrt : Real.sqrt (∫ ω, (V i ω) ^ 2 ∂P) ≤
          Real.sqrt CV₂ * ((n - i + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) := by
        refine (Real.sqrt_le_sqrt (hV2 n (κ n) i hκ1 hi1 hin).2).trans_eq ?_
        rw [Real.sqrt_mul hCV₂_pos.le, Real.sqrt_eq_rpow (((n - i + 1 : ℕ) : ℝ) ^ _),
          ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; push_cast; ring
      rw [hP_eq, hind_eq] at hcs
      refine hcs.trans
        ((mul_le_mul hP_sqrt hV_sqrt (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
      calc (Real.sqrt CA * rtail n) * (Real.sqrt CV₂ * ((n - i + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d))
          = (Real.sqrt CA * Real.sqrt CV₂) * rtail n *
              ((n - i + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) := by ring
        _ = Real.sqrt (CA * CV₂) * rtail n * ((n - i + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) := by
            rw [← Real.sqrt_mul hCA_pos.le CV₂]
    have hsplit : ∫ ω in A i, (V i ω - δ n * Vt i ω) ∂P =
        (∫ ω in A i, V i ω ∂P) - δ n * ∫ ω in A i, Vt i ω ∂P := by
      rw [integral_sub hVi_int.integrableOn
        ((integrable_varianceProxyAux n (κ n) i d).const_mul _).integrableOn,
        integral_const_mul]
    have hVi_good : (∫ ω, V i ω ∂P) - ∫ ω in (A i)ᶜ, V i ω ∂P = ∫ ω in A i, V i ω ∂P := by
      linarith [integral_add_compl hAi_m hVi_int]
    have hVt_le : ∫ ω in A i, Vt i ω ∂P ≤ 3 * ∫ ω, V i ω ∂P :=
      (setIntegral_le_integral (integrable_varianceProxyAux n (κ n) i d)
        (Filter.Eventually.of_forall fun _ ↦ varianceProxyAux_nonneg _ _ _ _)).trans_eq
        (integral_varianceProxyAux_eq_three_mul d hi1 hin)
    rw [hsplit, ← hVi_good] at hgood_i
    nlinarith [hδ_nn n]
  have hEV_nn : ∀ i, 0 ≤ ∫ ω, V i ω ∂P := fun i ↦
    integral_nonneg fun _ ↦ show (0 : ℝ) ≤ V i _ by dsimp [V]; rw [varianceProxy_def]; positivity
  have hpj_nn : 0 ≤ (1 - 3 * δ n) * ∫ ω, V j ω ∂P := mul_nonneg h13 (hEV_nn j)
  have hpk_nn : 0 ≤ (1 - 3 * δ n) * ∫ ω, V k ω ∂P := mul_nonneg h13 (hEV_nn k)
  have hSj_nn : 0 ≤ ∫ ω, S j ω ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hSk_nn : 0 ≤ ∫ ω, S k ω ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hlow_prod := prod_sub_le_mul_of_nonneg hSj_nn hSk_nn hpj_nn hpk_nn
    (by positivity) (by positivity) (hlow_one j hj) (hlow_one k hk)
  have hVj_le : ∫ ω, V j ω ∂P ≤ CV₁ * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) := by
    simpa using (hV1 n (κ n) j hκ1 hj1 hjn).2
  have hVk_le : ∫ ω, V k ω ∂P ≤ CV₁ * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) := by
    simpa using (hV1 n (κ n) k hκ1 hk1 hkn).2
  have hcross :
      ((1 - 3 * δ n) * ∫ ω, V j ω ∂P) *
          (Real.sqrt (CA * CV₂) * rtail n * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) +
        ((1 - 3 * δ n) * ∫ ω, V k ω ∂P) *
          (Real.sqrt (CA * CV₂) * rtail n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) ≤
      2 * CV₁ * Real.sqrt (CA * CV₂) * rtail n *
        (((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) := by
    have h13_le1 : 1 - 3 * δ n ≤ 1 := by linarith [hδ_nn n]
    have h1 : (1 - 3 * δ n) * ∫ ω, V j ω ∂P ≤
        CV₁ * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) :=
      (mul_le_of_le_one_left (hEV_nn j) h13_le1).trans hVj_le
    have h2 : (1 - 3 * δ n) * ∫ ω, V k ω ∂P ≤
        CV₁ * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) :=
      (mul_le_of_le_one_left (hEV_nn k) h13_le1).trans hVk_le
    have ha := mul_le_mul_of_nonneg_right h1 (by positivity :
      0 ≤ Real.sqrt (CA * CV₂) * rtail n * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d))
    have hb := mul_le_mul_of_nonneg_right h2 (by positivity :
      0 ≤ Real.sqrt (CA * CV₂) * rtail n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d))
    have hsum :
        (CV₁ * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) *
            (Real.sqrt (CA * CV₂) * rtail n * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) +
          (CV₁ * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) *
            (Real.sqrt (CA * CV₂) * rtail n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) =
        2 * CV₁ * Real.sqrt (CA * CV₂) * rtail n *
          (((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) := by
      ring
    linarith [ha, hb, hsum]
  rw [covariance_eq_sub hSj_mem hSk_mem]
  change (∫ ω, S j ω * S k ω ∂P) - (∫ ω, S j ω ∂P) * (∫ ω, S k ω ∂P) ≤ _
  have hsub := sub_le_sub hupper hlow_prod
  have h12 : (1 + 3 * δ n) ^ 2 * (∫ ω, V j ω ∂P) * (∫ ω, V k ω ∂P) -
      ((1 - 3 * δ n) * ∫ ω, V j ω ∂P) * ((1 - 3 * δ n) * ∫ ω, V k ω ∂P) =
      12 * δ n * (∫ ω, V j ω ∂P) * (∫ ω, V k ω ∂P) := by ring
  have halg :
      12 * δ n * (∫ ω, V j ω ∂P) * (∫ ω, V k ω ∂P) +
        (Real.sqrt (2 * CA * C₈) * rtail n *
            (((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) +
          2 * CV₁ * Real.sqrt (CA * CV₂) * rtail n *
            (((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) *
              ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d))) =
      ε n * (∫ ω, V j ω ∂P) * (∫ ω, V k ω ∂P) +
        η n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) *
          ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) := by
    dsimp [ε, η, K]; ring
  linarith [hsub, h12, hcross, halg]

/-- Vanishing scaled variance of $\sum_{k=1}^{m_n} \widehat{\Delta}_{n,k}^2$ for McLeish's
optional quadratic variation condition (3) in **Theorem 5.3**. -/
theorem tendsto_variance_sum_martingaleDiff_sq_div {d α : ℝ} (hd : 2 < d)
    (hα0 : 0 < α) (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop)
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (bulkCutoff n (κ n)),
        (martingaleDiff d α (κ n) k ω) ^ 2; expResampleMeasure n] / (n : ℝ) ^ (2 * (1 - 2 / d)))
      atTop (𝓝 0) := by
  have hd1 : 1 < d := by linarith
  obtain ⟨C₄, hC₄_pos, hΔ4⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 4
  obtain ⟨ε, η, hε_nn, hη_nn, hε_tend, hη_tend, hoff_ev⟩ :=
    offdiag_cov_martingaleDiff_sq_le hd1 hα0 hα hκ_top hκ_log hκ_div
  have hproxy := tendsto_sum_integral_varianceProxy hd hα0 hα hκ_top hκ_div
  let KH : ℝ := 4 * C₄ * (2 : ℝ) ^ (4 / d)
  let upperH : ℕ → ℝ := fun n ↦ KH * (n : ℝ) ^ (2 * α - 1)
  have hupperH_tend : Tendsto upperH atTop (𝓝 0) := by
    simpa [upperH, mul_zero] using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * α)).comp
      tendsto_natCast_atTop_atTop).congr (fun n ↦ by dsimp [Function.comp_def]; congr 1; ring)
      |>.const_mul KH
  let diagU : ℕ → ℝ := fun n ↦
    C₄ * ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d)) / (n : ℝ) ^ (2 * (1 - 2 / d)))
  have hdiagU_tend : Tendsto diagU atTop (𝓝 0) := by
    simpa [diagU, mul_zero] using (tendsto_sum_Icc_rpow_neg_four_div_zero hd).const_mul C₄
  let offU : ℕ → ℝ := fun n ↦
    ε n * ((∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 2 / d)) ^ 2 +
      η n * (1 / (1 - 2 / d)) ^ 2
  have hoffU_tend : Tendsto offU atTop (𝓝 0) := by
    have h1 := hε_tend.mul (hproxy.pow 2)
    have h2 := hη_tend.mul_const ((1 / (1 - 2 / d)) ^ 2)
    simpa [offU, zero_mul, add_zero] using h1.add h2
  have htot_tend : Tendsto (fun n ↦ 2 * upperH n + 2 * (diagU n + offU n)) atTop (𝓝 0) := by
    simpa using (hupperH_tend.const_mul 2).add ((hdiagU_tend.add hoffU_tend).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot_tend
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (variance_nonneg _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_cutoff_bounds hα hκ_div, hκ_log, hoff_ev] with
    n ⟨_, hlam1, hlam_b, hbn, hlam_q⟩ hlog hoff
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr_pow_pos : 0 < (n : ℝ) ^ (2 * (1 - 2 / d)) := Real.rpow_pos_of_pos hnr _
  let P := expResampleMeasure n
  let S : ℕ → ExpResampleSample n → ℝ := fun k ω ↦ (martingaleDiff d α (κ n) k ω) ^ 2
  let I₁ := Finset.Icc 1 (lambdaCutoff α n - 1)
  let I₂ := Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n))
  let H : ExpResampleSample n → ℝ := fun ω ↦ ∑ k ∈ I₁, S k ω
  let T : ExpResampleSample n → ℝ := fun ω ↦ ∑ k ∈ I₂, S k ω
  have hmem : ∀ k ∈ Finset.Icc 1 (bulkCutoff n (κ n)), MemLp (S k) 2 P := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    exact (memLp_two_iff_integrable_sq
      (((stronglyMeasurable_martingaleDiff_ambient d α (κ n) k).pow 2).aestronglyMeasurable)).mpr
      ((hΔ4 n (κ n) k hlog hk_mem.1 hk_mem.2).1.congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp [S]; ring))
  have hH_mem : MemLp H 2 P :=
    memLp_finsetSum I₁ fun k hk ↦ hmem k (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 (by omega)⟩)
  have hT_mem : MemLp T 2 P :=
    memLp_finsetSum I₂ fun k hk ↦ hmem k (Finset.mem_Icc.mpr
      ⟨le_trans hlam1 (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩)
  have hsplit_fun : (fun ω ↦ ∑ k ∈ Finset.Icc 1 (bulkCutoff n (κ n)), S k ω) = H + T := by
    funext ω; dsimp [H, T, Pi.add_apply]
    have hu : Finset.Icc 1 (bulkCutoff n (κ n)) = I₁ ∪ I₂ := by
      ext k; simp only [I₁, I₂, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [I₁, I₂, Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.sum_union hdisj]
  have hvar_HT : Var[H + T; P] ≤ 2 * Var[H; P] + 2 * Var[T; P] := by
    rw [variance_add hH_mem hT_mem]
    have hcov := (le_abs_self _).trans (abs_covariance_le_sqrt_variance_mul hH_mem hT_mem)
    have h2 : 2 * (Real.sqrt (Var[H; P]) * Real.sqrt (Var[T; P])) ≤ Var[H; P] + Var[T; P] := by
      nlinarith [sq_nonneg (Real.sqrt (Var[H; P]) - Real.sqrt (Var[T; P])),
        Real.sq_sqrt (variance_nonneg H P), Real.sq_sqrt (variance_nonneg T P)]
    linarith
  have hlam_lt : (lambdaCutoff α n : ℝ) < (n : ℝ) / 4 := by
    linarith [(div_lt_iff₀ hnr).mp hlam_q]
  have hlam_le : (lambdaCutoff α n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 + α) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    rw [lambdaCutoff_def]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α))]
  have hH_bound : Var[H; P] / (n : ℝ) ^ (2 * (1 - 2 / d)) ≤ upperH n := by
    have hH_sq : Var[H; P] ≤ ∫ ω, (H ω) ^ 2 ∂P :=
      variance_le_expectation_sq hH_mem.aestronglyMeasurable
    have hH_exp : ∫ ω, (H ω) ^ 2 ∂P ≤ (∑ k ∈ I₁, Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P)) ^ 2 := by
      have hsq_eq : (fun ω ↦ (H ω) ^ 2) =
          fun ω ↦ ∑ j ∈ I₁, ∑ k ∈ I₁, S j ω * S k ω := by
        funext ω; dsimp [H]; rw [sq, Finset.sum_mul_sum]
      have hint_jk : ∀ j ∈ I₁, ∀ k ∈ I₁, Integrable (fun ω ↦ S j ω * S k ω) P := fun j hj k hk ↦
        (hmem j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
          have := (Finset.mem_Icc.mp hj).2; omega⟩)).integrable_mul
          (hmem k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
            have := (Finset.mem_Icc.mp hk).2; omega⟩))
      rw [hsq_eq, integral_finsetSum I₁ fun j hj ↦ integrable_finsetSum I₁ fun k hk ↦
        hint_jk j hj k hk]
      calc ∑ j ∈ I₁, ∫ ω, ∑ k ∈ I₁, S j ω * S k ω ∂P
          = ∑ j ∈ I₁, ∑ k ∈ I₁, ∫ ω, S j ω * S k ω ∂P :=
            Finset.sum_congr rfl fun j hj ↦ integral_finsetSum I₁ fun k hk ↦ hint_jk j hj k hk
        _ ≤ ∑ j ∈ I₁, ∑ k ∈ I₁, Real.sqrt (∫ ω, (S j ω) ^ 2 ∂P) *
              Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P) :=
            Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ by
              have hmj := hmem j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
                have := (Finset.mem_Icc.mp hj).2; omega⟩)
              have hmk := hmem k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
                have := (Finset.mem_Icc.mp hk).2; omega⟩)
              exact integral_mul_le_sqrt_mul_integral_sq hmj.integrable_sq hmk.integrable_sq
                (hint_jk j hj k hk)
        _ = (∑ k ∈ I₁, Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P)) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
    have hsqrt_k : ∀ k ∈ I₁, Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P) ≤
        Real.sqrt C₄ * (2 : ℝ) ^ (2 / d) * (n : ℝ) ^ (-(2 : ℝ) / d) := fun k hk ↦ by
      have hk_mem := Finset.mem_Icc.mp hk
      have hkm : k ≤ bulkCutoff n (κ n) := by omega
      have hnk_ge : (n : ℝ) / 2 ≤ ((n - k + 1 : ℕ) : ℝ) := by
        have hk_lt : (k : ℝ) < (n : ℝ) / 4 :=
          lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hlam_lt
        rw [Nat.cast_add, Nat.cast_sub (le_trans hkm hbn), Nat.cast_one]; linarith
      have hrp : ((n - k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d) ≤
          (2 : ℝ) ^ (4 / d) * (n : ℝ) ^ (-(4 : ℝ) / d) := by
        calc ((n - k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d)
            ≤ ((n : ℝ) / 2) ^ (-(4 : ℝ) / d) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hnk_ge
                (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          _ = (2 : ℝ) ^ (4 / d) * (n : ℝ) ^ (-(4 : ℝ) / d) := by
              rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hnr.le,
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
      have hint4 : ∫ ω, (S k ω) ^ 2 ∂P ≤
          C₄ * (2 : ℝ) ^ (4 / d) * (n : ℝ) ^ (-(4 : ℝ) / d) := by
        have h4 := (hΔ4 n (κ n) k hlog hk_mem.1 hkm).2
        have heq : ∫ ω, (S k ω) ^ 2 ∂P = ∫ ω, (martingaleDiff d α (κ n) k ω) ^ 4 ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp [S]; ring)
        rw [heq]; exact h4.trans ((mul_le_mul_of_nonneg_left hrp hC₄_pos.le).trans_eq (by ring))
      refine (Real.sqrt_le_sqrt hint4).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₄_pos.le,
        Real.sqrt_eq_rpow ((2 : ℝ) ^ (4 / d)), Real.sqrt_eq_rpow ((n : ℝ) ^ (-(4 : ℝ) / d)),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hnr.le,
        show (4 : ℝ) / d * (1 / 2) = 2 / d by ring,
        show (-(4 : ℝ) / d) * (1 / 2) = -(2 : ℝ) / d by ring]
    have hsum_I₁ : ∑ k ∈ I₁, Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P) ≤
        2 * Real.sqrt C₄ * (2 : ℝ) ^ (2 / d) * (n : ℝ) ^ ((1 : ℝ) / 2 + α - 2 / d) := by
      have hcard : (I₁.card : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 + α) := by
        have h1 : (I₁.card : ℝ) ≤ (lambdaCutoff α n : ℝ) := by
          dsimp [I₁]; rw [Nat.card_Icc]; exact_mod_cast (by omega : lambdaCutoff α n - 1 + 1 - 1 ≤
            lambdaCutoff α n)
        exact h1.trans hlam_le
      calc ∑ k ∈ I₁, Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P)
          ≤ (I₁.card : ℝ) * (Real.sqrt C₄ * (2 : ℝ) ^ (2 / d) * (n : ℝ) ^ (-(2 : ℝ) / d)) := by
            simpa [nsmul_eq_mul] using Finset.sum_le_sum hsqrt_k
        _ ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2 + α)) *
              (Real.sqrt C₄ * (2 : ℝ) ^ (2 / d) * (n : ℝ) ^ (-(2 : ℝ) / d)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * Real.sqrt C₄ * (2 : ℝ) ^ (2 / d) *
              ((n : ℝ) ^ ((1 : ℝ) / 2 + α) * (n : ℝ) ^ (-(2 : ℝ) / d)) := by ring
        _ = 2 * Real.sqrt C₄ * (2 : ℝ) ^ (2 / d) * (n : ℝ) ^ ((1 : ℝ) / 2 + α - 2 / d) := by
            rw [← Real.rpow_add hnr]; congr 2; ring
    have hsq_sum := pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_I₁ 2
    have hsq_alg :
        (2 * Real.sqrt C₄ * (2 : ℝ) ^ (2 / d) * (n : ℝ) ^ ((1 : ℝ) / 2 + α - 2 / d)) ^ 2 =
        KH * (n : ℝ) ^ (1 + 2 * α - 4 / d) := by
      have h2pow : ((2 : ℝ) ^ (2 / d)) ^ 2 = (2 : ℝ) ^ (4 / d) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; congr 1; ring
      have hnpow : ((n : ℝ) ^ ((1 : ℝ) / 2 + α - 2 / d)) ^ 2 = (n : ℝ) ^ (1 + 2 * α - 4 / d) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnr.le]; congr 1; ring
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₄_pos.le, h2pow, hnpow]
      dsimp [KH]; ring
    have hdiv_alg : (n : ℝ) ^ (1 + 2 * α - 4 / d) / (n : ℝ) ^ (2 * (1 - 2 / d)) =
        (n : ℝ) ^ (2 * α - 1) := by
      rw [← Real.rpow_sub hnr]; congr 1; ring
    exact (div_le_div_of_nonneg_right ((hH_sq.trans hH_exp).trans (hsq_sum.trans_eq hsq_alg))
      hnr_pow_pos.le).trans_eq (by rw [mul_div_assoc, hdiv_alg])
  have hT_bound : Var[T; P] / (n : ℝ) ^ (2 * (1 - 2 / d)) ≤ diagU n + offU n := by
    have hcov_sum : Var[T; P] =
        ∑ k ∈ I₂, Var[S k; P] + ∑ j ∈ I₂, ∑ k ∈ I₂.erase j, cov[S j, S k; P] := by
      rw [show T = fun ω ↦ ∑ k ∈ I₂, S k ω from rfl,
        variance_fun_sum' fun k hk ↦ hmem k (Finset.mem_Icc.mpr
          ⟨le_trans hlam1 (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.add_sum_erase I₂ (fun k ↦ cov[S j, S k; P]) hj,
        covariance_self (hmem j (Finset.mem_Icc.mpr
          ⟨le_trans hlam1 (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩)).aemeasurable]
    have hdiag_le : ∑ k ∈ I₂, Var[S k; P] ≤
        C₄ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d) := by
      calc ∑ k ∈ I₂, Var[S k; P]
          ≤ ∑ k ∈ I₂, C₄ * ((n - k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk_mem := Finset.mem_Icc.mp hk
              have hmk := hmem k (Finset.mem_Icc.mpr ⟨le_trans hlam1 hk_mem.1, hk_mem.2⟩)
              have h4 := (hΔ4 n (κ n) k hlog (le_trans hlam1 hk_mem.1) hk_mem.2).2
              refine (variance_le_expectation_sq hmk.aestronglyMeasurable).trans ?_
              exact (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
                dsimp [S]; ring)).le.trans h4
        _ = C₄ * ∑ k ∈ I₂, ((n - k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / d) := (Finset.mul_sum _ _ _).symm
        _ ≤ C₄ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₄_pos.le
            refine Finset.sum_le_sum_of_injOn (fun k ↦ n - k + 1)
              (fun k₁ hk₁ k₂ hk₂ h ↦ by
                dsimp only at h
                simp only [Finset.mem_coe, I₂, Finset.mem_Icc] at hk₁ hk₂; omega)
              (fun m hm ↦ by
                rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
                dsimp only [I₂] at hk
                rw [Finset.mem_Icc] at hk ⊢; omega)
              (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
    have hoff_le : ∑ j ∈ I₂, ∑ k ∈ I₂.erase j, cov[S j, S k; P] ≤
        ε n * (∑ k ∈ I₂, ∫ ω, varianceProxy d (κ n) k ω ∂P) ^ 2 +
          η n * (1 / (1 - 2 / d) * (n : ℝ) ^ (1 - 2 / d)) ^ 2 := by
      have hterm : ∀ j ∈ I₂, ∀ k ∈ I₂.erase j,
          cov[S j, S k; P] ≤
            ε n * (∫ ω, varianceProxy d (κ n) j ω ∂P) *
                (∫ ω, varianceProxy d (κ n) k ω ∂P) +
              η n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) *
                ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) := fun j hj k hk ↦
        hoff j hj k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
      have h1 : ∑ j ∈ I₂, ∑ k ∈ I₂.erase j, cov[S j, S k; P] ≤
          ∑ j ∈ I₂, ∑ k ∈ I₂,
            (ε n * (∫ ω, varianceProxy d (κ n) j ω ∂P) *
                (∫ ω, varianceProxy d (κ n) k ω ∂P) +
              η n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) *
                ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact (Finset.sum_le_sum fun k hk ↦ hterm j hj k hk).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j I₂) fun k _ _ ↦ by
            have hV_nn : ∀ i, 0 ≤ ∫ ω, varianceProxy d (κ n) i ω ∂P := fun i ↦
              integral_nonneg fun _ ↦ by rw [varianceProxy_def]; positivity
            exact add_nonneg (mul_nonneg (mul_nonneg (hε_nn n) (hV_nn j)) (hV_nn k))
              (mul_nonneg (mul_nonneg (hη_nn n) (by positivity)) (by positivity)))
      have h2 : ∑ j ∈ I₂, ∑ k ∈ I₂,
            (ε n * (∫ ω, varianceProxy d (κ n) j ω ∂P) *
                (∫ ω, varianceProxy d (κ n) k ω ∂P) +
              η n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) *
                ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) =
          ε n * (∑ k ∈ I₂, ∫ ω, varianceProxy d (κ n) k ω ∂P) ^ 2 +
            η n * (∑ k ∈ I₂, ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d)) ^ 2 := by
        simp_rw [Finset.sum_add_distrib, sq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      have hr_sum : ∑ k ∈ I₂, ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / d) ≤
          1 / (1 - 2 / d) * (n : ℝ) ^ (1 - 2 / d) := by
        refine le_trans ?_ (sum_Icc_rpow_neg_two_div_le hd n)
        refine Finset.sum_le_sum_of_injOn (fun k ↦ n - k + 1)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            dsimp only at h
            simp only [Finset.mem_coe, I₂, Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
            dsimp only [I₂] at hk
            rw [Finset.mem_Icc] at hk ⊢; omega)
          (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
      have hr_sq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hr_sum 2
      exact h1.trans (h2 ▸ add_le_add le_rfl (mul_le_mul_of_nonneg_left hr_sq (hη_nn n)))
    have hpow2 : (n : ℝ) ^ (2 * (1 - 2 / d)) = ((n : ℝ) ^ (1 - 2 / d)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnr.le]; congr 1; ring
    have hoff_div : (∑ j ∈ I₂, ∑ k ∈ I₂.erase j, cov[S j, S k; P]) /
        (n : ℝ) ^ (2 * (1 - 2 / d)) ≤ offU n := by
      refine (div_le_div_of_nonneg_right hoff_le hnr_pow_pos.le).trans_eq ?_
      rw [hpow2, add_div, mul_div_assoc, ← div_pow, mul_div_assoc, ← div_pow,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hnr _).ne']
    rw [hcov_sum, add_div]
    exact add_le_add
      ((div_le_div_of_nonneg_right hdiag_le hnr_pow_pos.le).trans_eq (by dsimp [diagU]; ring))
      hoff_div
  rw [hsplit_fun]
  exact (div_le_div_of_nonneg_right hvar_HT hnr_pow_pos.le).trans_eq (by rw [add_div]) |>.trans
    (add_le_add (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hH_bound zero_le_two)
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hT_bound zero_le_two))

private lemma sum_Icc_succ_le_sub {a b : ℕ} (hab : a ≤ b) (f g : ℕ → ℝ)
    (hterm : ∀ j : ℕ, a ≤ j → j < b → f (j + 1) ≤ g j - g (j + 1)) :
    ∑ j ∈ Finset.Icc (a + 1) b, f j ≤ g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    linarith [ih fun j hj1 hj2 ↦ hterm j hj1 (by omega), hterm b hab (Nat.lt_succ_self b)]

private lemma sum_Icc_rpow_neg_two_le {n : ℕ} (hn1 : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / 2) ≤ 2 := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
  have htail := sum_Icc_succ_le_sub hn1
    (fun j ↦ (j : ℝ) ^ (-(4 : ℝ) / 2)) (fun j ↦ (j : ℝ)⁻¹) fun j hj _ ↦ by
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hterm : ((j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2) =
          (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))⁻¹ := by
        rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hj1_pos.le,
          Real.rpow_natCast, sq]
      have hsub : (j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹ =
          ((j : ℝ) * ((j + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp; ring
      have hmul_le :
          (j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
        have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
        exact mul_le_mul_of_nonneg_right hle hj1_pos.le
      rw [hterm, hsub]
      exact inv_anti₀ (mul_pos hj_pos hj1_pos) hmul_le
  have h1 : ((1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ ≤ 1 := by
    have : 0 ≤ (n : ℝ)⁻¹ := by positivity
    rw [Nat.cast_one, inv_one]; linarith
  linarith

private lemma sum_Icc_rpow_neg_one_le {n : ℕ} (hn1 : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(2 : ℝ) / 2) ≤ 1 + Real.log (n : ℝ) := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
  have htail := sum_Icc_succ_le_sub hn1
    (fun j ↦ (j : ℝ) ^ (-(2 : ℝ) / 2)) (fun j ↦ -Real.log (j : ℝ)) fun j hj _ ↦ by
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
      rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog
      have hinv : ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2) =
          1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) := by
        rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
        push_cast; field_simp; ring
      linarith
  simp only [Nat.cast_one, Real.log_one, neg_zero, sub_neg_eq_add, zero_add] at htail
  linarith

/-- Vanishing scaled variance of $\sum_{k=1}^{m_n} \widehat{\Delta}_{n,k}^2$ in the critical
dimension $d = 2$ for McLeish's optional quadratic variation condition (3) in **Theorem 5.3**. -/
theorem tendsto_variance_sum_martingaleDiff_sq_div_two {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    {κ : ℕ → ℕ} (hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop)
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hκ_log_div : Tendsto (fun n ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 (bulkCutoff n (κ n)),
        (martingaleDiff 2 α (κ n) k ω) ^ 2; expResampleMeasure n] / (Real.log (n : ℝ)) ^ 2)
      atTop (𝓝 0) := by
  have hd1 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨C₄, hC₄_pos, hΔ4⟩ := integral_martingaleDiff_pow_le hd1 hα0 hα 4
  obtain ⟨ε, η, hε_nn, hη_nn, hε_tend, hη_tend, hoff_ev⟩ :=
    offdiag_cov_martingaleDiff_sq_le hd1 hα0 hα hκ_top hκ_log hκ_div
  have hproxy := tendsto_sum_integral_varianceProxy_two hα0 hα hκ_top hκ_div hκ_log_div
  let KH : ℝ := 4 * C₄ * (2 : ℝ) ^ ((4 : ℝ) / 2)
  let upperH : ℕ → ℝ := fun n ↦ KH * (n : ℝ) ^ (2 * α - 1)
  have hupperH_tend : Tendsto upperH atTop (𝓝 0) := by
    simpa [upperH, mul_zero] using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * α)).comp
      tendsto_natCast_atTop_atTop).congr (fun n ↦ by dsimp [Function.comp_def]; congr 1; ring)
      |>.const_mul KH
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlog_top
  let diagU : ℕ → ℝ := fun n ↦ (2 * C₄) / (Real.log (n : ℝ)) ^ 2
  have hdiagU_tend : Tendsto diagU atTop (𝓝 0) := by
    have hinv2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hlog_inv.pow 2
    simpa [diagU, mul_zero, div_eq_mul_inv, one_div] using hinv2.const_mul (2 * C₄)
  let offU : ℕ → ℝ := fun n ↦
    ε n * ((∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω, varianceProxy 2 (κ n) k ω ∂expResampleMeasure n) / Real.log (n : ℝ)) ^ 2 +
      η n * ((1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) ^ 2
  have hoffU_tend : Tendsto offU atTop (𝓝 0) := by
    have h1 := hε_tend.mul (hproxy.pow 2)
    have hlog_ratio : Tendsto (fun n : ℕ ↦ (1 + Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 1) := by
      have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ) + 1) atTop (𝓝 1) := by
        simpa only [zero_add] using hlog_inv.add tendsto_const_nhds
      refine hadd.congr' ?_
      filter_upwards [hlog_top.eventually_ge_atTop 1] with n hn_log
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
      rw [add_div, div_self hlog_ne]
    have h2 := hη_tend.mul (hlog_ratio.pow 2)
    simpa [offU, zero_mul, add_zero] using h1.add h2
  have htot_tend : Tendsto (fun n ↦ 2 * upperH n + 2 * (diagU n + offU n)) atTop (𝓝 0) := by
    simpa using (hupperH_tend.const_mul 2).add ((hdiagU_tend.add hoffU_tend).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot_tend
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
  filter_upwards [eventually_cutoff_bounds hα hκ_div, hκ_log, hoff_ev,
    hlog_top.eventually_ge_atTop 1] with
    n ⟨_, hlam1, hlam_b, hbn, hlam_q⟩ hlog hoff hlog_ge1
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_sq_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hlog_sq_pos : 0 < (Real.log (n : ℝ)) ^ 2 := by positivity
  let P := expResampleMeasure n
  let S : ℕ → ExpResampleSample n → ℝ := fun k ω ↦ (martingaleDiff 2 α (κ n) k ω) ^ 2
  let I₁ := Finset.Icc 1 (lambdaCutoff α n - 1)
  let I₂ := Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n))
  let H : ExpResampleSample n → ℝ := fun ω ↦ ∑ k ∈ I₁, S k ω
  let T : ExpResampleSample n → ℝ := fun ω ↦ ∑ k ∈ I₂, S k ω
  have hmem : ∀ k ∈ Finset.Icc 1 (bulkCutoff n (κ n)), MemLp (S k) 2 P := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    exact (memLp_two_iff_integrable_sq
      (((stronglyMeasurable_martingaleDiff_ambient 2 α (κ n) k).pow 2).aestronglyMeasurable)).mpr
      ((hΔ4 n (κ n) k hlog hk_mem.1 hk_mem.2).1.congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp [S]; ring))
  have hH_mem : MemLp H 2 P :=
    memLp_finsetSum I₁ fun k hk ↦ hmem k (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 (by omega)⟩)
  have hT_mem : MemLp T 2 P :=
    memLp_finsetSum I₂ fun k hk ↦ hmem k (Finset.mem_Icc.mpr
      ⟨le_trans hlam1 (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩)
  have hsplit_fun : (fun ω ↦ ∑ k ∈ Finset.Icc 1 (bulkCutoff n (κ n)), S k ω) = H + T := by
    funext ω; dsimp [H, T, Pi.add_apply]
    have hu : Finset.Icc 1 (bulkCutoff n (κ n)) = I₁ ∪ I₂ := by
      ext k; simp only [I₁, I₂, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [I₁, I₂, Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.sum_union hdisj]
  have hvar_HT : Var[H + T; P] ≤ 2 * Var[H; P] + 2 * Var[T; P] := by
    rw [variance_add hH_mem hT_mem]
    have hcov := (le_abs_self _).trans (abs_covariance_le_sqrt_variance_mul hH_mem hT_mem)
    have h2 : 2 * (Real.sqrt (Var[H; P]) * Real.sqrt (Var[T; P])) ≤ Var[H; P] + Var[T; P] := by
      nlinarith [sq_nonneg (Real.sqrt (Var[H; P]) - Real.sqrt (Var[T; P])),
        Real.sq_sqrt (variance_nonneg H P), Real.sq_sqrt (variance_nonneg T P)]
    linarith
  have hlam_lt : (lambdaCutoff α n : ℝ) < (n : ℝ) / 4 := by
    linarith [(div_lt_iff₀ hnr).mp hlam_q]
  have hlam_le : (lambdaCutoff α n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 + α) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    rw [lambdaCutoff_def]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α))]
  have hH_bound : Var[H; P] / (Real.log (n : ℝ)) ^ 2 ≤ upperH n := by
    have hH_sq : Var[H; P] ≤ ∫ ω, (H ω) ^ 2 ∂P :=
      variance_le_expectation_sq hH_mem.aestronglyMeasurable
    have hH_exp : ∫ ω, (H ω) ^ 2 ∂P ≤ (∑ k ∈ I₁, Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P)) ^ 2 := by
      have hsq_eq : (fun ω ↦ (H ω) ^ 2) =
          fun ω ↦ ∑ j ∈ I₁, ∑ k ∈ I₁, S j ω * S k ω := by
        funext ω; dsimp [H]; rw [sq, Finset.sum_mul_sum]
      have hint_jk : ∀ j ∈ I₁, ∀ k ∈ I₁, Integrable (fun ω ↦ S j ω * S k ω) P := fun j hj k hk ↦
        (hmem j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
          have := (Finset.mem_Icc.mp hj).2; omega⟩)).integrable_mul
          (hmem k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
            have := (Finset.mem_Icc.mp hk).2; omega⟩))
      rw [hsq_eq, integral_finsetSum I₁ fun j hj ↦ integrable_finsetSum I₁ fun k hk ↦
        hint_jk j hj k hk]
      calc ∑ j ∈ I₁, ∫ ω, ∑ k ∈ I₁, S j ω * S k ω ∂P
          = ∑ j ∈ I₁, ∑ k ∈ I₁, ∫ ω, S j ω * S k ω ∂P :=
            Finset.sum_congr rfl fun j hj ↦ integral_finsetSum I₁ fun k hk ↦ hint_jk j hj k hk
        _ ≤ ∑ j ∈ I₁, ∑ k ∈ I₁, Real.sqrt (∫ ω, (S j ω) ^ 2 ∂P) *
              Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P) :=
            Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ by
              have hmj := hmem j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
                have := (Finset.mem_Icc.mp hj).2; omega⟩)
              have hmk := hmem k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
                have := (Finset.mem_Icc.mp hk).2; omega⟩)
              exact integral_mul_le_sqrt_mul_integral_sq hmj.integrable_sq hmk.integrable_sq
                (hint_jk j hj k hk)
        _ = (∑ k ∈ I₁, Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P)) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
    have hsqrt_k : ∀ k ∈ I₁, Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P) ≤
        Real.sqrt C₄ * (2 : ℝ) ^ ((2 : ℝ) / 2) * (n : ℝ) ^ (-(2 : ℝ) / 2) := fun k hk ↦ by
      have hk_mem := Finset.mem_Icc.mp hk
      have hkm : k ≤ bulkCutoff n (κ n) := by omega
      have hnk_ge : (n : ℝ) / 2 ≤ ((n - k + 1 : ℕ) : ℝ) := by
        have hk_lt : (k : ℝ) < (n : ℝ) / 4 :=
          lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hlam_lt
        rw [Nat.cast_add, Nat.cast_sub (le_trans hkm hbn), Nat.cast_one]; linarith
      have hrp : ((n - k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2) ≤
          (2 : ℝ) ^ ((4 : ℝ) / 2) * (n : ℝ) ^ (-(4 : ℝ) / 2) := by
        calc ((n - k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2)
            ≤ ((n : ℝ) / 2) ^ (-(4 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hnk_ge
                (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          _ = (2 : ℝ) ^ ((4 : ℝ) / 2) * (n : ℝ) ^ (-(4 : ℝ) / 2) := by
              rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hnr.le,
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
      have hint4 : ∫ ω, (S k ω) ^ 2 ∂P ≤
          C₄ * (2 : ℝ) ^ ((4 : ℝ) / 2) * (n : ℝ) ^ (-(4 : ℝ) / 2) := by
        have h4 := (hΔ4 n (κ n) k hlog hk_mem.1 hkm).2
        have heq : ∫ ω, (S k ω) ^ 2 ∂P = ∫ ω, (martingaleDiff 2 α (κ n) k ω) ^ 4 ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp [S]; ring)
        rw [heq]; exact h4.trans ((mul_le_mul_of_nonneg_left hrp hC₄_pos.le).trans_eq (by ring))
      refine (Real.sqrt_le_sqrt hint4).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₄_pos.le,
        Real.sqrt_eq_rpow ((2 : ℝ) ^ ((4 : ℝ) / 2)),
        Real.sqrt_eq_rpow ((n : ℝ) ^ (-(4 : ℝ) / 2)),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hnr.le,
        show ((4 : ℝ) / 2) * (1 / 2) = (2 : ℝ) / 2 by ring,
        show (-(4 : ℝ) / 2) * (1 / 2) = -(2 : ℝ) / 2 by ring]
    have hsum_I₁ : ∑ k ∈ I₁, Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P) ≤
        2 * Real.sqrt C₄ * (2 : ℝ) ^ ((2 : ℝ) / 2) *
          (n : ℝ) ^ ((1 : ℝ) / 2 + α - (2 : ℝ) / 2) := by
      have hcard : (I₁.card : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 + α) := by
        have h1 : (I₁.card : ℝ) ≤ (lambdaCutoff α n : ℝ) := by
          dsimp [I₁]; rw [Nat.card_Icc]; exact_mod_cast (by omega : lambdaCutoff α n - 1 + 1 - 1 ≤
            lambdaCutoff α n)
        exact h1.trans hlam_le
      calc ∑ k ∈ I₁, Real.sqrt (∫ ω, (S k ω) ^ 2 ∂P)
          ≤ (I₁.card : ℝ) *
              (Real.sqrt C₄ * (2 : ℝ) ^ ((2 : ℝ) / 2) * (n : ℝ) ^ (-(2 : ℝ) / 2)) := by
            simpa [nsmul_eq_mul] using Finset.sum_le_sum hsqrt_k
        _ ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2 + α)) *
              (Real.sqrt C₄ * (2 : ℝ) ^ ((2 : ℝ) / 2) * (n : ℝ) ^ (-(2 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * Real.sqrt C₄ * (2 : ℝ) ^ ((2 : ℝ) / 2) *
              ((n : ℝ) ^ ((1 : ℝ) / 2 + α) * (n : ℝ) ^ (-(2 : ℝ) / 2)) := by ring
        _ = 2 * Real.sqrt C₄ * (2 : ℝ) ^ ((2 : ℝ) / 2) *
              (n : ℝ) ^ ((1 : ℝ) / 2 + α - (2 : ℝ) / 2) := by
            rw [← Real.rpow_add hnr]; congr 2; ring
    have hsq_sum := pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_I₁ 2
    have hsq_alg :
        (2 * Real.sqrt C₄ * (2 : ℝ) ^ ((2 : ℝ) / 2) *
            (n : ℝ) ^ ((1 : ℝ) / 2 + α - (2 : ℝ) / 2)) ^ 2 =
        upperH n := by
      have h2pow : ((2 : ℝ) ^ ((2 : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ ((4 : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; congr 1; ring
      have hnpow : ((n : ℝ) ^ ((1 : ℝ) / 2 + α - (2 : ℝ) / 2)) ^ 2 =
          (n : ℝ) ^ (2 * α - 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnr.le]; congr 1; ring
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₄_pos.le, h2pow, hnpow]
      dsimp [upperH, KH]; ring
    exact (div_le_self (variance_nonneg H P) hlog_sq_ge1).trans
      ((hH_sq.trans hH_exp).trans (hsq_sum.trans_eq hsq_alg))
  have hT_bound : Var[T; P] / (Real.log (n : ℝ)) ^ 2 ≤ diagU n + offU n := by
    have hcov_sum : Var[T; P] =
        ∑ k ∈ I₂, Var[S k; P] + ∑ j ∈ I₂, ∑ k ∈ I₂.erase j, cov[S j, S k; P] := by
      rw [show T = fun ω ↦ ∑ k ∈ I₂, S k ω from rfl,
        variance_fun_sum' fun k hk ↦ hmem k (Finset.mem_Icc.mpr
          ⟨le_trans hlam1 (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.add_sum_erase I₂ (fun k ↦ cov[S j, S k; P]) hj,
        covariance_self (hmem j (Finset.mem_Icc.mpr
          ⟨le_trans hlam1 (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩)).aemeasurable]
    have hdiag_le : ∑ k ∈ I₂, Var[S k; P] ≤ 2 * C₄ := by
      calc ∑ k ∈ I₂, Var[S k; P]
          ≤ ∑ k ∈ I₂, C₄ * ((n - k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk_mem := Finset.mem_Icc.mp hk
              have hmk := hmem k (Finset.mem_Icc.mpr ⟨le_trans hlam1 hk_mem.1, hk_mem.2⟩)
              have h4 := (hΔ4 n (κ n) k hlog (le_trans hlam1 hk_mem.1) hk_mem.2).2
              refine (variance_le_expectation_sq hmk.aestronglyMeasurable).trans ?_
              exact (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
                dsimp [S]; ring)).le.trans h4
        _ = C₄ * ∑ k ∈ I₂, ((n - k + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ C₄ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₄_pos.le
            refine Finset.sum_le_sum_of_injOn (fun k ↦ n - k + 1)
              (fun k₁ hk₁ k₂ hk₂ h ↦ by
                dsimp only at h
                simp only [Finset.mem_coe, I₂, Finset.mem_Icc] at hk₁ hk₂; omega)
              (fun m hm ↦ by
                rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
                dsimp only [I₂] at hk
                rw [Finset.mem_Icc] at hk ⊢; omega)
              (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
        _ ≤ C₄ * 2 := mul_le_mul_of_nonneg_left
            (sum_Icc_rpow_neg_two_le (by omega : 1 ≤ n)) hC₄_pos.le
        _ = 2 * C₄ := by ring
    have hoff_le : ∑ j ∈ I₂, ∑ k ∈ I₂.erase j, cov[S j, S k; P] ≤
        ε n * (∑ k ∈ I₂, ∫ ω, varianceProxy 2 (κ n) k ω ∂P) ^ 2 +
          η n * (1 + Real.log (n : ℝ)) ^ 2 := by
      have hterm : ∀ j ∈ I₂, ∀ k ∈ I₂.erase j,
          cov[S j, S k; P] ≤
            ε n * (∫ ω, varianceProxy 2 (κ n) j ω ∂P) *
                (∫ ω, varianceProxy 2 (κ n) k ω ∂P) +
              η n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2) *
                ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2) := fun j hj k hk ↦
        hoff j hj k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
      have h1 : ∑ j ∈ I₂, ∑ k ∈ I₂.erase j, cov[S j, S k; P] ≤
          ∑ j ∈ I₂, ∑ k ∈ I₂,
            (ε n * (∫ ω, varianceProxy 2 (κ n) j ω ∂P) *
                (∫ ω, varianceProxy 2 (κ n) k ω ∂P) +
              η n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2) *
                ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact (Finset.sum_le_sum fun k hk ↦ hterm j hj k hk).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j I₂) fun k _ _ ↦ by
            have hV_nn : ∀ i, 0 ≤ ∫ ω, varianceProxy 2 (κ n) i ω ∂P := fun i ↦
              integral_nonneg fun _ ↦ by rw [varianceProxy_def]; positivity
            exact add_nonneg (mul_nonneg (mul_nonneg (hε_nn n) (hV_nn j)) (hV_nn k))
              (mul_nonneg (mul_nonneg (hη_nn n) (by positivity)) (by positivity)))
      have h2 : ∑ j ∈ I₂, ∑ k ∈ I₂,
            (ε n * (∫ ω, varianceProxy 2 (κ n) j ω ∂P) *
                (∫ ω, varianceProxy 2 (κ n) k ω ∂P) +
              η n * ((n - j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2) *
                ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2)) =
          ε n * (∑ k ∈ I₂, ∫ ω, varianceProxy 2 (κ n) k ω ∂P) ^ 2 +
            η n * (∑ k ∈ I₂, ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2)) ^ 2 := by
        simp_rw [Finset.sum_add_distrib, sq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      have hr_sum : ∑ k ∈ I₂, ((n - k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 2) ≤
          1 + Real.log (n : ℝ) := by
        refine le_trans ?_ (sum_Icc_rpow_neg_one_le (by omega : 1 ≤ n))
        refine Finset.sum_le_sum_of_injOn (fun k ↦ n - k + 1)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            dsimp only at h
            simp only [Finset.mem_coe, I₂, Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
            dsimp only [I₂] at hk
            rw [Finset.mem_Icc] at hk ⊢; omega)
          (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
      have hr_sq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hr_sum 2
      exact h1.trans (h2 ▸ add_le_add le_rfl (mul_le_mul_of_nonneg_left hr_sq (hη_nn n)))
    have hoff_div : (∑ j ∈ I₂, ∑ k ∈ I₂.erase j, cov[S j, S k; P]) /
        (Real.log (n : ℝ)) ^ 2 ≤ offU n := by
      refine (div_le_div_of_nonneg_right hoff_le hlog_sq_pos.le).trans_eq ?_
      dsimp [offU]
      rw [add_div, mul_div_assoc, ← div_pow, mul_div_assoc, ← div_pow]
    rw [hcov_sum, add_div]
    exact add_le_add (div_le_div_of_nonneg_right hdiag_le hlog_sq_pos.le) hoff_div
  rw [hsplit_fun]
  exact (div_le_div_of_nonneg_right hvar_HT hlog_sq_pos.le).trans_eq (by rw [add_div]) |>.trans
    (add_le_add (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hH_bound zero_le_two)
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hT_bound zero_le_two))

end Papers.arxiv_2510_22701
