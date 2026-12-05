module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.Lemma1Outer

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence of the Online Mean Estimate and Segment Stationarity

Formalizes Lemma 2 (`lem:mean_estimate_error`, Section 4.1) and the stationarity invariance of
the expected segment outer product from Zheng and Lamperski (`arXiv:2504.00217v2`):
- `Papers.arxiv_2504_00217.overlapCount`: multiplicity $p[\ell]$ with which sample index $\ell$
  appears across the first $k$ length-$M$ segments with stride $K$.
- `Papers.arxiv_2504_00217.overlapCount_le`: uniform overlap bound
  $p[\ell] \le \lfloor (M - 1) / K \rfloor + 1$.
- `Papers.arxiv_2504_00217.runningMean_sub_processMean_eq_sum`: weighted-sum representation
  $\hat{\boldsymbol{\mu}}_k - \mu = \frac{1}{Mk} \sum_{\ell=0}^{N-1}
  p[\ell](\mathbf{y}[\ell] - \mu)$.
- `Papers.arxiv_2504_00217.lemma_mean_estimate_error`: $L^{2q}$ mean estimation error bound
  $\|\hat{\boldsymbol{\mu}}_k - \mu\|_{L_{2q}} \le c_q / (\sqrt{M}\sqrt{k})$
  (`lem:mean_estimate_error`).
- `Papers.arxiv_2504_00217.integral_outerComplex_centeredSegmentFourier_eq`: stationarity
  invariance $\mathbb{E}[\tilde{\mathbf{y}}_i(s)\tilde{\mathbf{y}}_i(s)^\star] = \bar{\Phi}(s)$.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00217

section MeanEstimate

variable {n : ℕ}

/-- Multiplicity $p[\ell]$ with which sample index $\ell$ appears across the first $k$
length-$M$ segments with stride $K$. -/
def overlapCount (M K k l : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i ↦ i * K ≤ l ∧ l < i * K + M)).card

lemma overlapCount_def (M K k l : ℕ) :
    overlapCount M K k l =
      ((Finset.range k).filter (fun i ↦ i * K ≤ l ∧ l < i * K + M)).card := by rfl

/-- Uniform overlap multiplicity bound $p[\ell] \le \lfloor (M - 1) / K \rfloor + 1$ for
$K \ge 1$. -/
theorem overlapCount_le {M K k l : ℕ} (hK : 1 ≤ K) :
    overlapCount M K k l ≤ (M - 1) / K + 1 := by
  rw [overlapCount_def]
  set S := (Finset.range k).filter (fun i ↦ i * K ≤ l ∧ l < i * K + M)
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · set i₀ := S.min' hS
    have hi₀ : i₀ ∈ S := S.min'_mem hS
    have hi₀_prop : i₀ * K ≤ l ∧ l < i₀ * K + M := (Finset.mem_filter.mp hi₀).2
    have hsub : S ⊆ Finset.Icc i₀ (i₀ + (M - 1) / K) := by
      intro i hi
      rw [Finset.mem_Icc]
      have hi₀_le : i₀ ≤ i := S.min'_le i hi
      have hi_prop : i * K ≤ l ∧ l < i * K + M := (Finset.mem_filter.mp hi).2
      have hmul : (i - i₀) * K ≤ M - 1 := by
        rw [Nat.sub_mul]
        omega
      have hdiv : i - i₀ ≤ (M - 1) / K := (Nat.le_div_iff_mul_le hK).mpr hmul
      exact ⟨hi₀_le, by omega⟩
    calc S.card
        ≤ (Finset.Icc i₀ (i₀ + (M - 1) / K)).card := Finset.card_le_card hsub
      _ = i₀ + (M - 1) / K + 1 - i₀ := Nat.card_Icc i₀ (i₀ + (M - 1) / K)
      _ = (M - 1) / K + 1 := Nat.add_sub_cancel_left i₀ ((M - 1) / K + 1)

private lemma sum_range_sum_range_eq_overlapCount {E : Type*} [AddCommMonoid E]
    (M K k : ℕ) (hk : 1 ≤ k) (f : ℕ → E) :
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range M, f (i * K + j) =
      ∑ l ∈ Finset.range ((k - 1) * K + M), overlapCount M K k l • f l := by
  set N := (k - 1) * K + M
  have hinner : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range M,
      f (i * K + j) = ∑ l ∈ Finset.range N, if i * K + j = l then f l else 0 := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    have hlt : i * K + j < N := by
      have hik : i ≤ k - 1 := by omega
      have hmul : i * K ≤ (k - 1) * K := Nat.mul_le_mul_right K hik
      omega
    rw [Finset.sum_ite_eq (Finset.range N) (i * K + j) f,
      ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hlt)))]
  calc ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range M, f (i * K + j)
      = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range N,
          if i * K + j = l then f l else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          exact hinner i hi j hj
    _ = ∑ i ∈ Finset.range k, ∑ l ∈ Finset.range N, ∑ j ∈ Finset.range M,
          if i * K + j = l then f l else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Finset.sum_comm
    _ = ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range M,
          if i * K + j = l then f l else 0 := Finset.sum_comm
    _ = ∑ l ∈ Finset.range N,
          ∑ i ∈ (Finset.range k).filter (fun i ↦ i * K ≤ l ∧ l < i * K + M), f l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : i * K ≤ l ∧ l < i * K + M
          · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot h))]
            have hmem : l - i * K ∈ Finset.range M := Finset.mem_range.mpr (by omega)
            have hiff : ∀ j ∈ Finset.range M, (i * K + j = l) ↔ j = l - i * K := fun j _ ↦ by
              omega
            have hcongr : (∑ j ∈ Finset.range M, if i * K + j = l then f l else 0) =
                ∑ j ∈ Finset.range M, if j = l - i * K then f l else 0 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              by_cases hjl : i * K + j = l
              · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hjl)),
                  ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot ((hiff j hj).mp hjl)))]
              · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hjl h')),
                  ite_eq_right_iff.mpr (fun h' ↦ False.elim (hjl ((hiff j hj).mpr h')))]
            rw [hcongr, Finset.sum_ite_eq' (Finset.range M) (l - i * K) (fun _ ↦ f l),
              ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hmem))]
          · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h'))]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact ite_eq_right_iff.mpr (fun hjl ↦ by omega)
    _ = ∑ l ∈ Finset.range N, overlapCount M K k l • f l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_const, overlapCount_def]

/-- Weighted-sum representation of the running mean error:
$\hat{\boldsymbol{\mu}}_k - \mu = \frac{1}{Mk} \sum_{\ell=0}^{N-1} p[\ell](\mathbf{y}[\ell] - \mu)$
with $N = (k - 1)K + M$. -/
theorem runningMean_sub_processMean_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M K : ℕ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (ω : Ω) :
    runningMean M K Y k ω - processMean μ Y =
      ((M * k : ℝ))⁻¹ • ∑ l ∈ Finset.range ((k - 1) * K + M),
        (overlapCount M K k l : ℝ) • (Y l ω - processMean μ Y) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean_k : (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, processMean μ Y = processMean μ Y := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hk0, one_smul]
  have hmean_M : (M : ℝ)⁻¹ • ∑ _j ∈ Finset.range M, processMean μ Y = processMean μ Y := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hM0, one_smul]
  have hseg : ∀ i : ℕ, segmentMean M K Y i ω - processMean μ Y =
      (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, (Y (i * K + j) ω - processMean μ Y) := fun i ↦ by
    calc segmentMean M K Y i ω - processMean μ Y
        = (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, Y (i * K + j) ω -
            (M : ℝ)⁻¹ • ∑ _j ∈ Finset.range M, processMean μ Y := by
            rw [segmentMean_def, hmean_M]
      _ = (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, (Y (i * K + j) ω - processMean μ Y) := by
            rw [← smul_sub, Finset.sum_sub_distrib]
  calc runningMean M K Y k ω - processMean μ Y
      = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, segmentMean M K Y i ω -
          (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, processMean μ Y := by
          rw [runningMean_def, hmean_k]
    _ = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, (segmentMean M K Y i ω - processMean μ Y) := by
          rw [← smul_sub, Finset.sum_sub_distrib]
    _ = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
          (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, (Y (i * K + j) ω - processMean μ Y) := by
          refine congrArg ((k : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ hseg i)
    _ = ((k : ℝ)⁻¹ * (M : ℝ)⁻¹) • ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range M,
          (Y (i * K + j) ω - processMean μ Y) := by
          rw [← Finset.smul_sum, smul_smul]
    _ = ((M * k : ℝ))⁻¹ • ∑ l ∈ Finset.range ((k - 1) * K + M),
          (overlapCount M K k l : ℝ) • (Y l ω - processMean μ Y) := by
          rw [← mul_inv, mul_comm (k : ℝ) (M : ℝ)]
          congr 1
          rw [sum_range_sum_range_eq_overlapCount M K k hk (fun l ↦ Y l ω - processMean μ Y)]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          exact (Nat.cast_smul_eq_nsmul ℝ (overlapCount M K k l) _).symm

/-- Lemma 2 (`lem:mean_estimate_error`, Section 4.1):
$\|\hat{\boldsymbol{\mu}}_k - \mu\|_{L_{2q}} \le c_q / (\sqrt{M}\sqrt{k})$ for $1 \le K \le M$,
$k \ge 1$, and $q \ge 1$. -/
theorem lemma_mean_estimate_error {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} (hK : 1 ≤ K) (hKM : K ≤ M) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (eLpNorm (fun ω ↦ onlineMeanEst M K Y k ω - processMean μ Y)
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      constMeanC μ 𝒢 Y M K q / (Real.sqrt M * Real.sqrt k) := by
  have hM : 1 ≤ M := hK.trans hKM
  set N : ℕ := (k - 1) * K + M
  have h2q : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  let Yc : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun l ω ↦ Y l ω - processMean μ Y
  have hYc_mix : IsDiscreteLMixing μ ℱ 𝒢 Yc := hY.sub_const (processMean μ Y)
  let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n) := fun l ω ↦ toComplexVec (Yc l ω)
  have hZ_mix : IsDiscreteLMixing μ ℱ 𝒢 Z := isDiscreteLMixing_toComplexVec hYc_mix
  have hZ_zero : ∀ l : ℕ, ∫ ω, Z l ω ∂μ = 0 := fun l ↦ by
    have h1 : ∫ ω, toComplexVecL (Yc l ω) ∂μ = toComplexVecL (∫ ω, Yc l ω ∂μ) :=
      toComplexVecL.integral_comp_comm (hYc_mix.integrable l)
    simp only [Z, ← toComplexVecL_apply]
    rw [h1, integral_sub (hY.integrable l) (integrable_const _), integral_const,
      probReal_univ, one_smul, ((isSecondOrderStationary_def μ Y).mp hstat).1 l,
      sub_self, map_zero]
  have hMZ : momentBound μ Z (2 * q) ≤ 2 * momentBound μ Y (2 * q) := by
    rw [momentBound_toComplexVec hYc_mix h2q]
    have hsub := momentBound_sub_mean_le hY h2q
    have heq : (fun l ω ↦ Y l ω - ∫ ω', Y 0 ω' ∂μ) = Yc := by
      ext l ω; simp only [Yc, processMean_def]
    rwa [heq] at hsub
  have hGZ : mixingSum μ 𝒢 Z (2 * q) = mixingSum μ 𝒢 Y (2 * q) := by
    rw [mixingSum_toComplexVec hYc_mix h2q]
    exact mixingSum_sub_const hY (processMean μ Y) (2 * q)
  let w : ℕ → ℂ := fun l ↦ (((overlapCount M K k l : ℝ) / (M * k : ℝ) : ℝ) : ℂ)
  have hdiff_eq : (fun ω ↦ onlineMeanEst M K Y k ω - processMean μ Y) =
      fun ω ↦ ((M * k : ℝ))⁻¹ • ∑ l ∈ Finset.range N,
        (overlapCount M K k l : ℝ) • Yc l ω :=
    funext fun ω ↦ by
      rw [onlineMeanEst_eq_runningMean M K Y hk ω]
      exact runningMean_sub_processMean_eq_sum μ M K Y hk hM ω
  have hdiff_meas : AEStronglyMeasurable
      (fun ω ↦ onlineMeanEst M K Y k ω - processMean μ Y) μ := by
    rw [hdiff_eq]
    have hsum_meas : AEStronglyMeasurable
        (fun ω ↦ ∑ l ∈ Finset.range N, (overlapCount M K k l : ℝ) • Yc l ω) μ := by
      have h1 : AEStronglyMeasurable
          (∑ l ∈ Finset.range N, fun ω ↦ (overlapCount M K k l : ℝ) • Yc l ω) μ :=
        Finset.aestronglyMeasurable_sum (Finset.range N) fun l _ ↦
          ((hYc_mix.memLp h2q l).aestronglyMeasurable.const_smul (overlapCount M K k l : ℝ))
      have hfn : (fun ω ↦ ∑ l ∈ Finset.range N, (overlapCount M K k l : ℝ) • Yc l ω) =
          ∑ l ∈ Finset.range N, fun ω ↦ (overlapCount M K k l : ℝ) • Yc l ω := by
        ext ω; simp only [Finset.sum_apply]
      rw [hfn]
      exact h1
    exact hsum_meas.const_smul ((M * k : ℝ))⁻¹
  have hcx_eq : (fun ω ↦ toComplexVec (onlineMeanEst M K Y k ω - processMean μ Y)) =
      fun ω ↦ ∑ l ∈ Finset.range N, w l • Z l ω := by
    funext ω
    rw [congrFun hdiff_eq ω, toComplexVec_smul, toComplexVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul]
    congr 1
    simp only [w, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  have heLp_eq : eLpNorm (fun ω ↦ onlineMeanEst M K Y k ω - processMean μ Y)
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ =
      eLpNorm (fun ω ↦ ∑ l ∈ Finset.range N, w l • Z l ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    rw [← eLpNorm_toComplexVec _ hdiff_meas, hcx_eq]
  have hZL_bound := theorem_L_mixing_sum hZ_mix hZ_zero w N q hq
  let Cov : ℝ := (((M - 1) / K : ℕ) + 1 : ℝ)
  have hMk_pos : (0 : ℝ) < (M : ℝ) * (k : ℝ) := by positivity
  have hw_sq_le : ∀ l : ℕ, ‖w l‖ ^ 2 ≤ Cov ^ 2 / ((M : ℝ) * (k : ℝ)) ^ 2 := fun l ↦ by
    have hw_norm : ‖w l‖ = (overlapCount M K k l : ℝ) / ((M : ℝ) * (k : ℝ)) := by
      simp only [w, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hMk_pos.le)
    have hov_le : (overlapCount M K k l : ℝ) ≤ Cov := by
      dsimp only [Cov]
      exact_mod_cast overlapCount_le hK
    have hdiv_le : (overlapCount M K k l : ℝ) / ((M : ℝ) * (k : ℝ)) ≤
        Cov / ((M : ℝ) * (k : ℝ)) :=
      div_le_div_of_nonneg_right hov_le hMk_pos.le
    rw [hw_norm, ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hMk_pos.le) hdiv_le 2
  have hN_le : (N : ℝ) ≤ (M : ℝ) * (k : ℝ) := by
    have hN_nat : N ≤ M * k := by
      have h1 : (k - 1) * K ≤ (k - 1) * M := Nat.mul_le_mul_left (k - 1) hKM
      have h2 : (k - 1) * M + M = k * M := by
        calc (k - 1) * M + M = (k - 1 + 1) * M := by ring
          _ = k * M := by rw [Nat.sub_add_cancel hk]
      have h3 : k * M = M * k := Nat.mul_comm k M
      omega
    exact_mod_cast hN_nat
  have hsum_w_sq : ∑ l ∈ Finset.range N, ‖w l‖ ^ 2 ≤ Cov ^ 2 / ((M : ℝ) * (k : ℝ)) := by
    calc ∑ l ∈ Finset.range N, ‖w l‖ ^ 2
        ≤ ∑ _l ∈ Finset.range N, (Cov ^ 2 / ((M : ℝ) * (k : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun l _ ↦ hw_sq_le l
      _ = (N : ℝ) * (Cov ^ 2 / ((M : ℝ) * (k : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((M : ℝ) * (k : ℝ)) * (Cov ^ 2 / ((M : ℝ) * (k : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = Cov ^ 2 / ((M : ℝ) * (k : ℝ)) := by
          field_simp [hMk_pos.ne']
  have h2q1 : (0 : ℝ) ≤ 2 * (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hrad_le : 2 * (2 * (q : ℝ) - 1) * momentBound μ Z (2 * q) * mixingSum μ 𝒢 Z (2 * q) *
      ∑ l ∈ Finset.range N, ‖w l‖ ^ 2 ≤
      (4 * ((2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * mixingSum μ 𝒢 Y (2 * q))) *
        (Cov / (Real.sqrt M * Real.sqrt k)) ^ 2 := by
    have hstep1 : 2 * (2 * (q : ℝ) - 1) * momentBound μ Z (2 * q) * mixingSum μ 𝒢 Z (2 * q) ≤
        2 * (2 * (q : ℝ) - 1) * (2 * momentBound μ Y (2 * q)) * mixingSum μ 𝒢 Y (2 * q) := by
      have hm1 := mul_le_mul_of_nonneg_left hMZ (by positivity : 0 ≤ 2 * (2 * (q : ℝ) - 1))
      rw [hGZ]
      exact mul_le_mul_of_nonneg_right hm1 (mixingSum_nonneg μ 𝒢 Y _)
    have h0' : 0 ≤ 2 * (2 * (q : ℝ) - 1) * (2 * momentBound μ Y (2 * q)) *
        mixingSum μ 𝒢 Y (2 * q) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (momentBound_nonneg μ Y _)))
        (mixingSum_nonneg μ 𝒢 Y _)
    have hstep2 := mul_le_mul hstep1 hsum_w_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h0'
    have hsq_eq : Cov ^ 2 / ((M : ℝ) * (k : ℝ)) = (Cov / (Real.sqrt M * Real.sqrt k)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg k)]
    rw [hsq_eq] at hstep2
    refine hstep2.trans_eq ?_
    ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase_nn : 0 ≤ 4 * ((2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
      mixingSum μ 𝒢 Y (2 * q)) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h2q1 (momentBound_nonneg μ Y _))
      (mixingSum_nonneg μ 𝒢 Y _))
  have hratio_nn : 0 ≤ Cov / (Real.sqrt M * Real.sqrt k) := by positivity
  calc (eLpNorm (fun ω ↦ onlineMeanEst M K Y k ω - processMean μ Y)
          ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
      = (eLpNorm (fun ω ↦ ∑ l ∈ Finset.range N, w l • Z l ω)
          ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
          rw [heLp_eq]
    _ ≤ 2 * Real.sqrt (2 * (2 * (q : ℝ) - 1) * momentBound μ Z (2 * q) *
          mixingSum μ 𝒢 Z (2 * q) * ∑ l ∈ Finset.range N, ‖w l‖ ^ 2) := hZL_bound
    _ ≤ 2 * Real.sqrt ((4 * ((2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
          mixingSum μ 𝒢 Y (2 * q))) * (Cov / (Real.sqrt M * Real.sqrt k)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_le) (by norm_num)
    _ = 2 * (Real.sqrt (4 * ((2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
          mixingSum μ 𝒢 Y (2 * q))) * (Cov / (Real.sqrt M * Real.sqrt k))) := by
          rw [Real.sqrt_mul hbase_nn, Real.sqrt_sq hratio_nn]
    _ = 2 * ((2 * Real.sqrt ((2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
          mixingSum μ 𝒢 Y (2 * q))) * (Cov / (Real.sqrt M * Real.sqrt k))) := by
          rw [Real.sqrt_mul (by norm_num), hsqrt4]
    _ = constMeanC μ 𝒢 Y M K q / (Real.sqrt M * Real.sqrt k) := by
          rw [constMeanC_def, constC1_def]
          dsimp only [Cov]
          ring

end MeanEstimate

section SegmentStationarity

variable {n : ℕ}

private noncomputable def fromEuclidToMatC :
    EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Matrix.of fun a b ↦ v (a, b)
      map_add' := fun u v ↦ by ext a b; rfl
      map_smul' := fun c u ↦ by ext a b; rfl }

private noncomputable def fromEuclidToMatR :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Matrix.of fun a b ↦ v (a, b)
      map_add' := fun u v ↦ by ext a b; rfl
      map_smul' := fun c u ↦ by ext a b; rfl }

private lemma outerComplex_centeredSegmentFourier_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (i : ℕ) (s : ℝ) (ω : Ω) (a b : Fin n) :
    outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω) a b =
      ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
        (w k₁ s * star (w k₂ s)) *
          (((Y (i * K + k₁) ω - processMean μ Y) a *
            (Y (i * K + k₂) ω - processMean μ Y) b : ℝ) : ℂ) := by
  rw [outerComplex_apply, centeredSegmentFourier_eq_sum]
  have heval : ∀ c : Fin n,
      (∑ k ∈ Finset.range M, w k s • toComplexVec (Y (i * K + k) ω - processMean μ Y)) c =
        ∑ k ∈ Finset.range M, w k s * ((Y (i * K + k) ω - processMean μ Y) c : ℂ) := by
    intro c
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, toComplexVec_apply]
  rw [heval a, heval b, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- Stationarity invariance of the expected segment outer product:
$\mathbb{E}[\tilde{\mathbf{y}}_i(s)\tilde{\mathbf{y}}_i(s)^\star] = \bar{\Phi}(s)$
for every segment index $i \ge 0$. -/
theorem integral_outerComplex_centeredSegmentFourier_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (M K : ℕ) (w : ℕ → ℝ → ℂ) (i : ℕ) (s : ℝ) :
    ∫ ω, outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω) ∂μ =
      expectedSegmentSpectrum μ M K w Y s := by
  let Yc : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun l ω ↦ Y l ω - processMean μ Y
  have hYc_mix : IsDiscreteLMixing μ ℱ 𝒢 Yc := hY.sub_const (processMean μ Y)
  have hYc_mem2 : ∀ l : ℕ, MemLp (Yc l) 2 μ := fun l ↦
    hYc_mix.memLp (by norm_num : (1 : ℝ≥0) ≤ 2) l
  have hcoord_mem2 : ∀ (l : ℕ) (c : Fin n), MemLp (fun ω ↦ Yc l ω c) 2 μ := fun l c ↦ by
    have hae : AEStronglyMeasurable (fun ω ↦ Yc l ω c) μ :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) c).comp_aestronglyMeasurable
        (hYc_mem2 l).aestronglyMeasurable
    exact (hYc_mem2 l).of_le hae (Eventually.of_forall fun ω ↦
      (Real.norm_eq_abs _).trans_le (PiLp.norm_apply_le (Yc l ω) c))
  have hcoord_sq_lt : ∀ (l : ℕ) (c : Fin n),
      (∫⁻ ω, ‖Yc l ω c‖ₑ ^ (2 : ℝ) ∂μ) < ⊤ := fun l c ↦ by
    have hm := hcoord_mem2 l c
    have hlt := hm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
      at hlt
    simp only [ENNReal.toReal_ofNat] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
  have hprod_int : ∀ (l₁ l₂ : ℕ) (a b : Fin n),
      Integrable (fun ω ↦ Yc l₁ ω a * Yc l₂ ω b) μ := fun l₁ l₂ a b ↦ by
    have hae := (hcoord_mem2 l₁ a).aestronglyMeasurable.mul (hcoord_mem2 l₂ b).aestronglyMeasurable
    refine ⟨hae, ?_⟩
    rw [HasFiniteIntegral]
    have hpt : ∀ ω : Ω, ‖Yc l₁ ω a * Yc l₂ ω b‖ₑ ≤
        ‖Yc l₁ ω a‖ₑ ^ (2 : ℝ) + ‖Yc l₂ ω b‖ₑ ^ (2 : ℝ) := fun ω ↦ by
      have hreal : |Yc l₁ ω a * Yc l₂ ω b| ≤ |Yc l₁ ω a| ^ 2 + |Yc l₂ ω b| ^ 2 := by
        have h2ab : 2 * |Yc l₁ ω a| * |Yc l₂ ω b| ≤ |Yc l₁ ω a| ^ 2 + |Yc l₂ ω b| ^ 2 :=
          two_mul_le_add_sq _ _
        have hnonneg : 0 ≤ |Yc l₁ ω a| * |Yc l₂ ω b| :=
          mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [abs_mul]
        linarith
      have hof : ENNReal.ofReal |Yc l₁ ω a * Yc l₂ ω b| ≤
          ENNReal.ofReal (|Yc l₁ ω a| ^ 2) + ENNReal.ofReal (|Yc l₂ ω b| ^ 2) :=
        (ENNReal.ofReal_le_ofReal hreal).trans (ENNReal.ofReal_add_le)
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _),
        ENNReal.rpow_two] using hof
    have hsum_lt : (∫⁻ ω, (‖Yc l₁ ω a‖ₑ ^ (2 : ℝ) + ‖Yc l₂ ω b‖ₑ ^ (2 : ℝ)) ∂μ) < ⊤ := by
      rw [lintegral_add_left' ((hcoord_mem2 l₁ a).aestronglyMeasurable.eNorm.pow_const 2)]
      exact ENNReal.add_lt_top.mpr ⟨hcoord_sq_lt l₁ a, hcoord_sq_lt l₂ b⟩
    exact (lintegral_mono hpt).trans_lt hsum_lt
  let gC : ℕ → Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun j ω ↦
    WithLp.toLp 2 fun p : Fin n × Fin n ↦
      outerComplex (centeredSegmentFourier μ M K w Y j s ω)
        (centeredSegmentFourier μ M K w Y j s ω) p.1 p.2
  have hgC_int : ∀ j : ℕ, Integrable (gC j) μ := by
    intro j
    have heq : gC j = fun ω ↦ ∑ p : Fin n × Fin n,
        (outerComplex (centeredSegmentFourier μ M K w Y j s ω)
          (centeredSegmentFourier μ M K w Y j s ω) p.1 p.2) •
          EuclideanSpace.single p (1 : ℂ) := by
      funext ω
      ext q
      simp [gC, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun p _ ↦ ?_
    have hentry_int : Integrable (fun ω ↦ outerComplex (centeredSegmentFourier μ M K w Y j s ω)
        (centeredSegmentFourier μ M K w Y j s ω) p.1 p.2) μ := by
      have hfun : (fun ω ↦ outerComplex (centeredSegmentFourier μ M K w Y j s ω)
          (centeredSegmentFourier μ M K w Y j s ω) p.1 p.2) =
          fun ω ↦ ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
            (w k₁ s * star (w k₂ s)) *
              ((Yc (j * K + k₁) ω p.1 * Yc (j * K + k₂) ω p.2 : ℝ) : ℂ) :=
        funext fun ω ↦ outerComplex_centeredSegmentFourier_apply μ M K w Y j s ω p.1 p.2
      rw [hfun]
      refine integrable_finsetSum (Finset.range M) fun k₁ _ ↦ ?_
      refine integrable_finsetSum (Finset.range M) fun k₂ _ ↦ ?_
      exact ((Complex.ofRealCLM.integrable_comp (hprod_int _ _ p.1 p.2)).const_mul _)
    exact hentry_int.smul_const _
  let gR : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin n × Fin n) := fun l₁ l₂ ω ↦
    WithLp.toLp 2 fun p : Fin n × Fin n ↦ Yc l₁ ω p.1 * Yc l₂ ω p.2
  have hgR_int : ∀ l₁ l₂ : ℕ, Integrable (gR l₁ l₂) μ := by
    intro l₁ l₂
    have heq : gR l₁ l₂ = fun ω ↦ ∑ p : Fin n × Fin n,
        (Yc l₁ ω p.1 * Yc l₂ ω p.2) • EuclideanSpace.single p (1 : ℝ) := by
      funext ω
      ext q
      simp [gR, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun p _ ↦ ?_
    exact (hprod_int l₁ l₂ p.1 p.2).smul_const _
  have hEntry_eq : ∀ (j : ℕ) (a b : Fin n),
      (∫ ω, gC j ω ∂μ) (a, b) =
      ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
        (w k₁ s * star (w k₂ s)) *
          ((∫ ω, Yc (j * K + k₁) ω a * Yc (j * K + k₂) ω b ∂μ : ℝ) : ℂ) := by
    intro j a b
    let projC : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] ℂ :=
      EuclideanSpace.proj (a, b)
    have hproj : (∫ ω, gC j ω ∂μ) (a, b) = ∫ ω, gC j ω (a, b) ∂μ :=
      (projC.integral_comp_comm (hgC_int j)).symm
    rw [hproj]
    have hfun : (fun ω ↦ gC j ω (a, b)) =
        fun ω ↦ ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
          (w k₁ s * star (w k₂ s)) *
            ((Yc (j * K + k₁) ω a * Yc (j * K + k₂) ω b : ℝ) : ℂ) :=
      funext fun ω ↦ outerComplex_centeredSegmentFourier_apply μ M K w Y j s ω a b
    have hint_k₁ : ∀ k₁ ∈ Finset.range M, Integrable (fun ω ↦ ∑ k₂ ∈ Finset.range M,
        (w k₁ s * star (w k₂ s)) *
          ((Yc (j * K + k₁) ω a * Yc (j * K + k₂) ω b : ℝ) : ℂ)) μ := fun k₁ _ ↦
      integrable_finsetSum (Finset.range M) fun k₂ _ ↦
        ((Complex.ofRealCLM.integrable_comp (hprod_int _ _ a b)).const_mul _)
    rw [hfun, integral_finsetSum (Finset.range M) hint_k₁]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    have hint_k₂ : ∀ k₂ ∈ Finset.range M, Integrable (fun ω ↦
        (w k₁ s * star (w k₂ s)) *
          ((Yc (j * K + k₁) ω a * Yc (j * K + k₂) ω b : ℝ) : ℂ)) μ := fun k₂ _ ↦
      ((Complex.ofRealCLM.integrable_comp (hprod_int _ _ a b)).const_mul _)
    rw [integral_finsetSum (Finset.range M) hint_k₂]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [integral_const_mul]
    change w k₁ s * star (w k₂ s) *
      ∫ ω, Complex.ofRealCLM (Yc (j * K + k₁) ω a * Yc (j * K + k₂) ω b) ∂μ = _
    rw [Complex.ofRealCLM.integral_comp_comm (hprod_int _ _ a b)]
    rfl
  have hcov_shift : ∀ (k₁ k₂ : ℕ) (a b : Fin n),
      ∫ ω, Yc (i * K + k₁) ω a * Yc (i * K + k₂) ω b ∂μ =
      ∫ ω, Yc (0 * K + k₁) ω a * Yc (0 * K + k₂) ω b ∂μ := by
    intro k₁ k₂ a b
    let lag : ℤ := (k₁ : ℤ) - (k₂ : ℤ)
    have h0_i : 0 ≤ ((i * K + k₂ : ℕ) : ℤ) + lag := by dsimp only [lag]; omega
    have h0_0 : 0 ≤ ((0 * K + k₂ : ℕ) : ℤ) + lag := by dsimp only [lag]; omega
    have hidx_i : (((i * K + k₂ : ℕ) : ℤ) + lag).toNat = i * K + k₁ := by
      dsimp only [lag]; omega
    have hidx_0 : (((0 * K + k₂ : ℕ) : ℤ) + lag).toNat = 0 * K + k₁ := by
      dsimp only [lag]; omega
    have hstat_cov := ((isSecondOrderStationary_def μ Y).mp hstat).2
      (i * K + k₂) (0 * K + k₂) lag h0_i h0_0
    rw [hidx_i, hidx_0] at hstat_cov
    have hmat_i : ∫ ω, outerReal (Yc (i * K + k₁) ω) (Yc (i * K + k₂) ω) ∂μ =
        fromEuclidToMatR (∫ ω, gR (i * K + k₁) (i * K + k₂) ω ∂μ) := by
      have hcomp : (fun ω ↦ outerReal (Yc (i * K + k₁) ω) (Yc (i * K + k₂) ω)) =
          fun ω ↦ fromEuclidToMatR (gR (i * K + k₁) (i * K + k₂) ω) := by
        funext ω; ext r c; rw [outerReal_apply]; rfl
      rw [hcomp]
      exact fromEuclidToMatR.integral_comp_comm (hgR_int (i * K + k₁) (i * K + k₂))
    have hmat_0 : ∫ ω, outerReal (Yc (0 * K + k₁) ω) (Yc (0 * K + k₂) ω) ∂μ =
        fromEuclidToMatR (∫ ω, gR (0 * K + k₁) (0 * K + k₂) ω ∂μ) := by
      have hcomp : (fun ω ↦ outerReal (Yc (0 * K + k₁) ω) (Yc (0 * K + k₂) ω)) =
          fun ω ↦ fromEuclidToMatR (gR (0 * K + k₁) (0 * K + k₂) ω) := by
        funext ω; ext r c; rw [outerReal_apply]; rfl
      rw [hcomp]
      exact fromEuclidToMatR.integral_comp_comm (hgR_int (0 * K + k₁) (0 * K + k₂))
    rw [hmat_i, hmat_0] at hstat_cov
    let projR : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (a, b)
    have hp1 : (∫ ω, gR (i * K + k₁) (i * K + k₂) ω ∂μ) (a, b) =
        ∫ ω, Yc (i * K + k₁) ω a * Yc (i * K + k₂) ω b ∂μ :=
      (projR.integral_comp_comm (hgR_int (i * K + k₁) (i * K + k₂))).symm
    have hp2 : (∫ ω, gR (0 * K + k₁) (0 * K + k₂) ω ∂μ) (a, b) =
        ∫ ω, Yc (0 * K + k₁) ω a * Yc (0 * K + k₂) ω b ∂μ :=
      (projR.integral_comp_comm (hgR_int (0 * K + k₁) (0 * K + k₂))).symm
    have hentry_eq : (fromEuclidToMatR (∫ ω, gR (i * K + k₁) (i * K + k₂) ω ∂μ)) a b =
        (fromEuclidToMatR (∫ ω, gR (0 * K + k₁) (0 * K + k₂) ω ∂μ)) a b :=
      congrFun (congrFun hstat_cov a) b
    change (∫ ω, gR (i * K + k₁) (i * K + k₂) ω ∂μ) (a, b) =
      (∫ ω, gR (0 * K + k₁) (0 * K + k₂) ω ∂μ) (a, b) at hentry_eq
    rw [← hp1, ← hp2, hentry_eq]
  have hint_i : ∫ ω, outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω) ∂μ =
      fromEuclidToMatC (∫ ω, gC i ω ∂μ) := by
    have hcomp : (fun ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) =
        fun ω ↦ fromEuclidToMatC (gC i ω) := by
      funext ω; ext a b; rfl
    rw [hcomp]
    exact fromEuclidToMatC.integral_comp_comm (hgC_int i)
  have hint_0 : ∫ ω, outerComplex (centeredSegmentFourier μ M K w Y 0 s ω)
      (centeredSegmentFourier μ M K w Y 0 s ω) ∂μ =
      fromEuclidToMatC (∫ ω, gC 0 ω ∂μ) := by
    have hcomp : (fun ω ↦ outerComplex (centeredSegmentFourier μ M K w Y 0 s ω)
        (centeredSegmentFourier μ M K w Y 0 s ω)) =
        fun ω ↦ fromEuclidToMatC (gC 0 ω) := by
      funext ω; ext a b; rfl
    rw [hcomp]
    exact fromEuclidToMatC.integral_comp_comm (hgC_int 0)
  rw [expectedSegmentSpectrum_def, hint_i, hint_0]
  ext a b
  change (∫ ω, gC i ω ∂μ) (a, b) = (∫ ω, gC 0 ω ∂μ) (a, b)
  rw [hEntry_eq i a b, hEntry_eq 0 a b]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [hcov_shift k₁ k₂ a b]

end SegmentStationarity

end Papers.arxiv_2504_00217
