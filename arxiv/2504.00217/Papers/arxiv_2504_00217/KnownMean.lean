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

public import Papers.arxiv_2504_00217.BatchAnalysis
public import Papers.arxiv_2504_00217.OnlineAndHighProb
public import Papers.arxiv_2504_00217.BiasAndCounterexample

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Known-Mean, Zero-Mean, High-Probability, and $M_2(\mathbf{y})$ Bias Results (`v2`)

Formalizes the `v2` additions in Sections 2.3 and 3.2 of Zheng and Lamperski
(`arXiv:2504.00217v2`): zero-mean Lemma 1 constants (`constC1ZeroMean`, `constC2ZeroMean`,
`lemma_L_mixing_constant_collection_zeroMean`), Corollary 1 (`knownMeanSpectrumEst`,
`knownMeanOnlineSpectrumEst`, `corollary_known_mean_batch`, `corollary_known_mean_online`, and
`_zeroMean` variants), Theorem 4 (`thm:highProb`) companions for `theorem_main_batch` and
`cor:known_mean`, and exact $M_2(\mathbf{y})$ (`q = 2`) Proposition 2 bounds.
-/

public section

namespace Papers.arxiv_2504_00217

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

section KnownMeanDefinitions

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Zero-mean Lemma 1 constant
$\tilde{c}_{1,q} = 2\sqrt{2(2q-1)M_{2q}(\mathbf{y})\Gamma_{d,2q}(\mathbf{y})}$. -/
noncomputable def constC1ZeroMean (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (q : ℝ≥0) : ℝ :=
  2 * Real.sqrt (2 * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * mixingSum μ 𝒢 Y (2 * q))

lemma constC1ZeroMean_def (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (q : ℝ≥0) :
    constC1ZeroMean μ 𝒢 Y q = 2 * Real.sqrt
      (2 * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * mixingSum μ 𝒢 Y (2 * q)) := by rfl

/-- Zero-mean Lemma 1 constant $\tilde{c}_{2,q}$. -/
noncomputable def constC2ZeroMean (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (q : ℝ≥0) : ℝ :=
  2 * (((M - 1) / K : ℕ) + 1 : ℝ) * constC1ZeroMean μ 𝒢 Y q +
    (((M - 1) / K : ℕ) + 1 : ℝ) * mixingSum μ 𝒢 Y (2 * q)

lemma constC2ZeroMean_def (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (q : ℝ≥0) :
    constC2ZeroMean μ 𝒢 Y M K q =
      2 * (((M - 1) / K : ℕ) + 1 : ℝ) * constC1ZeroMean μ 𝒢 Y q +
        (((M - 1) / K : ℕ) + 1 : ℝ) * mixingSum μ 𝒢 Y (2 * q) := by rfl

/-- When $\mu = 0$, $\tilde{\mathbf{y}}_i(s) = \hat{\mathbf{y}}_i(s)$. -/
lemma centeredSegmentFourier_eq_segmentFourier_of_zeroMean (μ : Measure Ω) (M K : ℕ)
    (w : ℕ → ℝ → ℂ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hzero : processMean μ Y = 0) (i : ℕ) (s : ℝ) (ω : Ω) :
    centeredSegmentFourier μ M K w Y i s ω = segmentFourier M K w Y i s ω := by
  rw [centeredSegmentFourier_def, hzero, ← toComplexVecL_apply, map_zero, smul_zero, sub_zero]

/-- Known-mean batch spectrum estimator
$\frac{1}{k}\sum_{i=0}^{k-1}\tilde{\mathbf{y}}_i(s)\tilde{\mathbf{y}}_i(s)^\star$. -/
noncomputable def knownMeanSpectrumEst (M K : ℕ) (w : ℕ → ℝ → ℂ) (μ : Measure Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (s : ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
    outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω)

lemma knownMeanSpectrumEst_def (M K : ℕ) (w : ℕ → ℝ → ℂ) (μ : Measure Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (s : ℝ) (ω : Ω) :
    knownMeanSpectrumEst M K w μ Y k s ω = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
      outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω) := by rfl

/-- Known-mean online spectrum estimator (`eq:alg_online` with exact mean $\mu$). -/
noncomputable def knownMeanOnlineSpectrumEst (M K : ℕ) (w : ℕ → ℝ → ℂ) (μ : Measure Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : ℕ → ℝ → Ω → Matrix (Fin n) (Fin n) ℂ
  | 0, _, _ => 0
  | k + 1, s, ω =>
      let Φk := knownMeanOnlineSpectrumEst M K w μ Y k s ω
      Φk + ((k + 1 : ℝ))⁻¹ •
        (outerComplex (centeredSegmentFourier μ M K w Y k s ω)
          (centeredSegmentFourier μ M K w Y k s ω) - Φk)

@[simp]
lemma knownMeanOnlineSpectrumEst_zero (M K : ℕ) (w : ℕ → ℝ → ℂ) (μ : Measure Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (s : ℝ) (ω : Ω) :
    knownMeanOnlineSpectrumEst M K w μ Y 0 s ω = 0 := by rfl

lemma knownMeanOnlineSpectrumEst_succ (M K : ℕ) (w : ℕ → ℝ → ℂ) (μ : Measure Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (s : ℝ) (ω : Ω) :
    knownMeanOnlineSpectrumEst M K w μ Y (k + 1) s ω =
      knownMeanOnlineSpectrumEst M K w μ Y k s ω + ((k + 1 : ℝ))⁻¹ •
        (outerComplex (centeredSegmentFourier μ M K w Y k s ω)
          (centeredSegmentFourier μ M K w Y k s ω) -
          knownMeanOnlineSpectrumEst M K w μ Y k s ω) := by rfl

/-- Closed-form equivalence between online and batch known-mean estimators for $k \ge 1$. -/
lemma knownMeanOnlineSpectrumEst_eq_knownMeanSpectrumEst (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (μ : Measure Ω) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k)
    (s : ℝ) (ω : Ω) :
    knownMeanOnlineSpectrumEst M K w μ Y k s ω = knownMeanSpectrumEst M K w μ Y k s ω := by
  induction k, hk using Nat.le_induction with
  | base => simp [knownMeanOnlineSpectrumEst_succ, knownMeanSpectrumEst_def]
  | succ m hm ih =>
      rw [knownMeanOnlineSpectrumEst_succ, ih, knownMeanSpectrumEst_def,
        knownMeanSpectrumEst_def, Finset.sum_range_succ]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc : (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (m : ℝ)⁻¹ = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hm0]; ring
      set S := ∑ i ∈ Finset.range m, outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)
      set D := outerComplex (centeredSegmentFourier μ M K w Y m s ω)
        (centeredSegmentFourier μ M K w Y m s ω)
      calc (m : ℝ)⁻¹ • S + ((m + 1 : ℝ))⁻¹ • (D - (m : ℝ)⁻¹ • S)
          = ((1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (m : ℝ)⁻¹) • S + ((m + 1 : ℕ) : ℝ)⁻¹ • D := by
              push_cast; module
        _ = ((m + 1 : ℕ) : ℝ)⁻¹ • (S + D) := by rw [hc, smul_add]

end KnownMeanDefinitions

section ZeroMeanLemma1

variable {n : ℕ}

private lemma momentBound_centeredSegmentFourier_le_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (hzero : processMean μ Y = 0)
    {M K : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hq : 1 ≤ q) (s : ℝ) :
    momentBound μ (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) (2 * q) ≤
      constC1ZeroMean μ 𝒢 Y q := by
  have hw' := (isValidWindow_def M K w).mp hw
  have h2q : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n) := fun k ω ↦ toComplexVec (Y k ω)
  have hZ_mix := isDiscreteLMixing_toComplexVec hY
  have hZ_zero : ∀ k : ℕ, ∫ ω, Z k ω ∂μ = 0 := fun k ↦ by
    simp only [Z, ← toComplexVecL_apply]
    rw [toComplexVecL.integral_comp_comm (hY.integrable k),
      ((isSecondOrderStationary_def μ Y).mp hstat).1 k, hzero, map_zero]
  have hC1_nn : 0 ≤ constC1ZeroMean μ 𝒢 Y q := by rw [constC1ZeroMean_def]; positivity
  have hYtilde_mix := (lemma_L_mixing_constant_collection hY hstat hw hq s).1
  refine momentBound_le_of_bound hC1_nn (fun i ↦ ?_) (fun i ↦ hYtilde_mix.eLpNorm_ne_top h2q i)
  let Zi : ℕ → Ω → EuclideanSpace ℂ (Fin n) := fun k ω ↦ Z (i * K + k) ω
  let Fi : ℕ → MeasurableSpace Ω := fun k ↦ ℱ (i * K + k)
  let Gi : ℕ → MeasurableSpace Ω := fun k ↦ 𝒢 (i * K + k)
  have hZi_mix : IsDiscreteLMixing μ Fi Gi Zi := by
    rw [isDiscreteLMixing_def]; refine ⟨?_, fun k ↦ hZ_mix.stronglyMeasurable _,
      fun r hr ↦ (iSup_le fun k ↦ le_iSup (fun j ↦ eLpNorm (Z j) r μ) (i * K + k)).trans_lt
        (hZ_mix.moment_lt_top hr), fun r hr ↦ ?_⟩
    · rw [isDiscretePastFuturePair_def]
      exact ⟨fun k ↦ hZ_mix.pastFuture.past_le _, fun k ↦ hZ_mix.pastFuture.future_le _,
        fun _ _ hab ↦ hZ_mix.pastFuture.mono_past (by omega),
        fun _ _ hab ↦ hZ_mix.pastFuture.anti_future (by omega),
        fun k ↦ hZ_mix.pastFuture.indep _⟩
    · refine (tsum_le_tsum fun τ ↦ iSup₂_le fun k hk ↦ ?_).trans_lt (hZ_mix.mixingSum_lt_top hr)
      have hidx : i * K + (k - τ) = i * K + k - τ := by omega
      dsimp only [Zi, Gi]; rw [hidx]
      exact le_iSup₂ (f := fun j (_ : τ ≤ j) ↦
        eLpNorm (fun ω ↦ Z j ω - (μ[Z j | 𝒢 (j - τ)]) ω) r μ) (i * K + k) (by omega)
  have hMZi : momentBound μ Zi (2 * q) ≤ momentBound μ Y (2 * q) :=
    (momentBound_le_of_bound (momentBound_nonneg μ Z (2 * q))
      (fun k ↦ hZ_mix.eLpNorm_le_momentBound h2q (i * K + k))
      (fun k ↦ hZ_mix.eLpNorm_ne_top h2q (i * K + k))).trans_eq (momentBound_toComplexVec hY h2q)
  have hGZi : mixingSum μ Gi Zi (2 * q) ≤ mixingSum μ 𝒢 Y (2 * q) := by
    rw [mixingSum_def, mixingSum_def]
    refine ((hZi_mix.summable_mixingCoeff h2q).tsum_le_tsum (fun τ ↦ ?_)
      (hZ_mix.summable_mixingCoeff h2q)).trans_eq
      (by rw [← mixingSum_def, ← mixingSum_def]; exact mixingSum_toComplexVec hY h2q)
    refine mixingCoeff_le_of_bound (mixingCoeff_nonneg μ 𝒢 Z (2 * q) τ) (fun k hk ↦ ?_)
      (fun k _ ↦ hZi_mix.eLpNorm_sub_condExp_ne_top h2q τ k)
    have hidx : i * K + (k - τ) = i * K + k - τ := by omega
    dsimp only [Zi, Gi]; rw [hidx]; exact hZ_mix.eLpNorm_sub_condExp_le_mixingCoeff h2q (by omega)
  have hsum_eq : (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω) =
      fun ω ↦ ∑ k ∈ Finset.range M, w k s • Zi k ω := funext fun ω ↦ by
    rw [centeredSegmentFourier_eq_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hzero, sub_zero]
  rw [hsum_eq]
  have hbound := theorem_L_mixing_sum hZi_mix (fun k ↦ hZ_zero (i * K + k)) (fun k ↦ w k s) M q hq
  rw [hw'.2.2 s, mul_one] at hbound
  have h2q1 : (0 : ℝ) ≤ 2 * (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hrad : 2 * (2 * (q : ℝ) - 1) * momentBound μ Zi (2 * q) * mixingSum μ Gi Zi (2 * q) ≤
      2 * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * mixingSum μ 𝒢 Y (2 * q) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hMZi (by positivity)) hGZi
      (mixingSum_nonneg μ Gi Zi (2 * q)) (mul_nonneg (by positivity) (momentBound_nonneg μ Y _))
  exact (hbound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) zero_le_two)).trans_eq
    (constC1ZeroMean_def μ 𝒢 Y q).symm

private lemma mixingSum_centeredSegmentFourier_le_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (hzero : processMean μ Y = 0)
    {M K : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hq : 1 ≤ q) (s : ℝ) :
    mixingSum μ (segmentFuture 𝒢 M K)
      (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) (2 * q) ≤
      constC2ZeroMean μ 𝒢 Y M K q := by
  have hw' := (isValidWindow_def M K w).mp hw
  have h2q : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  let Ytilde : ℕ → Ω → EuclideanSpace ℂ (Fin n) :=
    fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω
  have hYtilde_mix := (lemma_L_mixing_constant_collection hY hstat hw hq s).1
  have hM_le := momentBound_centeredSegmentFourier_le_zeroMean hY hstat hzero hw hq s
  let L0 : ℕ := (M - 1) / K
  have hhead_coeff : ∀ l : ℕ, mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l ≤
      2 * momentBound μ Ytilde (2 * q) := fun l ↦
    mixingCoeff_le_of_bound (mul_nonneg zero_le_two (momentBound_nonneg μ Ytilde _))
      (fun i _ ↦ ((ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hYtilde_mix.eLpNorm_ne_top h2q i))
        (eLpNorm_sub_condExp_le_two_mul h2q)).trans_eq (by simp)).trans
        (mul_le_mul_of_nonneg_left (hYtilde_mix.eLpNorm_le_momentBound h2q i) zero_le_two))
      (fun i _ ↦ hYtilde_mix.eLpNorm_sub_condExp_ne_top h2q l i)
  have hhead_sum : ∑ l ∈ Finset.range (L0 + 1),
      mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l ≤
      2 * ((L0 + 1 : ℕ) : ℝ) * constC1ZeroMean μ 𝒢 Y q := by
    calc ∑ l ∈ Finset.range (L0 + 1), mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l
        ≤ ∑ _l ∈ Finset.range (L0 + 1), 2 * momentBound μ Ytilde (2 * q) :=
          Finset.sum_le_sum fun l _ ↦ hhead_coeff l
      _ = ((L0 + 1 : ℕ) : ℝ) * (2 * momentBound μ Ytilde (2 * q)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((L0 + 1 : ℕ) : ℝ) * (2 * constC1ZeroMean μ 𝒢 Y q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le zero_le_two)
            (Nat.cast_nonneg _)
      _ = 2 * ((L0 + 1 : ℕ) : ℝ) * constC1ZeroMean μ 𝒢 Y q := by ring
  have htail_sum : (∑' l : ℕ,
      mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) (l + (L0 + 1))) ≤
      ((L0 + 1 : ℕ) : ℝ) * mixingSum μ 𝒢 Y (2 * q) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ mixingCoeff_nonneg _ _ _ _ _) fun N ↦ ?_
    by_cases hN : N = 0
    · subst hN; simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (mixingSum_nonneg μ 𝒢 Y _)
    · have hshift : ∑ l ∈ Finset.range N,
          mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) (l + (L0 + 1)) =
          ∑ l ∈ Finset.Icc (L0 + 1) (L0 + 1 + (N - 1)),
            mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l :=
        Finset.sum_bij (fun l _ ↦ l + (L0 + 1))
          (fun l hl ↦ Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hl; omega⟩)
          (fun _ _ _ _ hab ↦ by omega)
          (fun b hb ↦ ⟨b - (L0 + 1),
            Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hb; omega),
            by simp only [Finset.mem_Icc] at hb; omega⟩) (fun _ _ ↦ rfl)
      rw [hshift]
      calc ∑ l ∈ Finset.Icc (L0 + 1) (L0 + 1 + (N - 1)),
              mixingCoeff μ (segmentFuture 𝒢 M K) Ytilde (2 * q) l
          ≤ ∑ l ∈ Finset.Icc (L0 + 1) (L0 + 1 + (N - 1)),
              ∑ k ∈ Finset.range M, mixingCoeff μ 𝒢 Y (2 * q) (l * K + k - (M - 1)) :=
            Finset.sum_le_sum fun l hl ↦
              mixingCoeff_centeredSegmentFourier_tail_le hY hw h2q s (Finset.mem_Icc.mp hl).1
        _ ≤ ((L0 + 1 : ℕ) : ℝ) * mixingSum μ 𝒢 Y (2 * q) := by
            rw [mixingSum_def]
            exact sum_Icc_range_mixingCoeff_le (mixingCoeff_nonneg μ 𝒢 Y _)
              (hY.summable_mixingCoeff h2q) hw'.1 (N - 1)
  change mixingSum μ (segmentFuture 𝒢 M K) Ytilde (2 * q) ≤ constC2ZeroMean μ 𝒢 Y M K q
  rw [mixingSum_def, ← (hYtilde_mix.summable_mixingCoeff h2q).sum_add_tsum_nat_add (L0 + 1),
    constC2ZeroMean_def]
  have hL0_cast : (((M - 1) / K : ℕ) + 1 : ℝ) = ((L0 + 1 : ℕ) : ℝ) := by
    dsimp only [L0]; push_cast; rfl
  rw [hL0_cast]; linarith

private lemma momentBound_outerCenteredSegmentFourier_le_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (hzero : processMean μ Y = 0)
    {M K : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hq : 1 ≤ q) (s : ℝ) :
    momentBound μ (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω)) (2 * q) ≤
      (constC1ZeroMean μ 𝒢 Y (2 * q)) ^ 2 := by
  have h2q_ge1 : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  have h4q_nn : (1 : ℝ≥0) ≤ 4 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have hU_mix := (lemma_L_mixing_constant_collection hY hstat hw h2q_ge1 s).1
  have hW_mix := (lemma_L_mixing_constant_collection hY hstat hw hq s).2.1
  have hM4q : momentBound μ (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) (4 * q) ≤
      constC1ZeroMean μ 𝒢 Y (2 * q) := by
    rw [show (4 * q : ℝ≥0) = 2 * (2 * q) by ring]
    exact momentBound_centeredSegmentFourier_le_zeroMean hY hstat hzero hw h2q_ge1 s
  refine momentBound_le_of_bound (sq_nonneg _) (fun i ↦ ?_)
    (fun i ↦ hW_mix.eLpNorm_ne_top h2q_ge1 i)
  let U := fun ω ↦ centeredSegmentFourier μ M K w Y i s ω
  let W := fun ω ↦ outerComplex (U ω) (U ω)
  have heLp_eq : eLpNorm W ((2 * q : ℝ≥0) : ℝ≥0∞) μ =
      eLpNorm (fun ω ↦ ‖U ω‖ ^ 2) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
    (eLpNorm_norm W (hW_mix.memLp h2q_ge1 i).aestronglyMeasurable).symm.trans
      (congrArg (fun f ↦ eLpNorm f ((2 * q : ℝ≥0) : ℝ≥0∞) μ)
        (funext fun ω ↦ (norm_outerComplex (U ω) (U ω)).trans (sq _).symm))
  change (eLpNorm W ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ _
  rw [heLp_eq]
  exact (eLpNorm_norm_sq_le hq (hU_mix.memLp h4q_nn i)).trans
    (pow_le_pow_left₀ ENNReal.toReal_nonneg ((hU_mix.eLpNorm_le_momentBound h4q_nn i).trans hM4q) 2)

private lemma mixingCoeff_outer_le_four_mul {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {U : ℕ → Ω → EuclideanSpace ℂ (Fin n)}
    (hU : IsDiscreteLMixing μ ℱ 𝒢 U)
    (hW : IsDiscreteLMixing μ ℱ 𝒢 (fun i ω ↦ outerComplex (U i ω) (U i ω)))
    {q : ℝ≥0} (hq : 1 ≤ q) (l : ℕ) :
    mixingCoeff μ 𝒢 (fun i ω ↦ outerComplex (U i ω) (U i ω)) (2 * q) l ≤
      4 * momentBound μ U (4 * q) * mixingCoeff μ 𝒢 U (4 * q) l := by
  have h2q_nn : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  have h4q_nn : (1 : ℝ≥0) ≤ 4 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have h4q_inf : (1 : ℝ≥0∞) ≤ ((4 * q : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h4q_nn
  let W : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun i ω ↦ outerComplex (U i ω) (U i ω)
  refine mixingCoeff_le_of_bound (mul_nonneg (mul_nonneg (by norm_num) (momentBound_nonneg μ U _))
      (mixingCoeff_nonneg μ 𝒢 U _ _)) (fun i hli ↦ ?_)
    (fun i _ ↦ hW.eLpNorm_sub_condExp_ne_top h2q_nn l i)
  let V : Ω → EuclideanSpace ℂ (Fin n) := μ[U i | 𝒢 (i - l)]
  let What : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦ outerComplex (V ω) (V ω)
  have hUi := hU.memLp h4q_nn i
  have hVi : MemLp V ((4 * q : ℝ≥0) : ℝ≥0∞) μ := hUi.condExp h4q_inf
  have hWhat_meas : StronglyMeasurable[𝒢 (i - l)] What :=
    continuous_outerComplex.comp_stronglyMeasurable
      (stronglyMeasurable_condExp.prodMk stronglyMeasurable_condExp)
  have hWhat_mem : MemLp What ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    have hsq := memLp_mul_of_memLp_four hq hVi.norm hVi.norm
    have hnw : eLpNorm What ((2 * q : ℝ≥0) : ℝ≥0∞) μ =
        eLpNorm (fun ω ↦ ‖V ω‖ * ‖V ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      (eLpNorm_norm What (hWhat_meas.mono
        (hU.pastFuture.future_le (i - l))).aestronglyMeasurable).symm.trans
        (congrArg (fun f ↦ eLpNorm f ((2 * q : ℝ≥0) : ℝ≥0∞) μ)
          (funext fun ω ↦ norm_outerComplex (V ω) (V ω)))
    rw [memLp_iff, hnw]; exact hsq.eLpNorm_lt_top
  have hWi := hW.memLp h2q_nn i
  have hne_rhs : 2 * eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hWi.sub hWhat_mem).eLpNorm_ne_top
  have hstep1 : (eLpNorm (fun ω ↦ W i ω - (μ[W i | 𝒢 (i - l)]) ω)
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      2 * (eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
    (ENNReal.toReal_mono hne_rhs (eLpNorm_sub_condExp_le_two_mul_sub (μ := μ)
      (hU.pastFuture.future_le (i - l)) h2q_nn hWi hWhat_mem hWhat_meas)).trans_eq (by simp)
  have hdom : eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≤
      eLpNorm (fun ω ↦ ‖U i ω - V ω‖ * (‖U i ω‖ + ‖V ω‖)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
    eLpNorm_mono_ae (hWi.sub hWhat_mem).aestronglyMeasurable (Eventually.of_forall fun ω ↦
      (norm_outerComplex_sub_outerComplex_le (U i ω) (V ω)).trans (le_of_eq (Real.norm_of_nonneg
        (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))).symm))
  have hhol := eLpNorm_mul_le_holder hq (hUi.sub hVi).norm (hUi.norm.add hVi.norm)
  have hsum_norm : (eLpNorm (fun ω ↦ ‖U i ω‖ + ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      (eLpNorm (fun ω ↦ ‖U i ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
        (eLpNorm (fun ω ↦ ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hUi.norm.eLpNorm_ne_top, hVi.norm.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (f := fun ω ↦ ‖U i ω‖) (g := fun ω ↦ ‖V ω‖) h4q_inf)).trans_eq
      (ENNReal.toReal_add hUi.norm.eLpNorm_ne_top hVi.norm.eLpNorm_ne_top)
  have hV_le_U : (eLpNorm (fun ω ↦ ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      (eLpNorm (fun ω ↦ ‖U i ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
    rw [eLpNorm_norm _ hVi.aestronglyMeasurable, eLpNorm_norm _ hUi.aestronglyMeasurable]
    exact ENNReal.toReal_mono hUi.eLpNorm_ne_top (eLpNorm_condExp_le_eLpNorm (U i) h4q_inf)
  have hU_le_M : (eLpNorm (fun ω ↦ ‖U i ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      momentBound μ U (4 * q) := by
    rw [eLpNorm_norm _ hUi.aestronglyMeasurable]; exact hU.eLpNorm_le_momentBound h4q_nn i
  have hdiff_le_G : (eLpNorm (fun ω ↦ ‖U i ω - V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      mixingCoeff μ 𝒢 U (4 * q) l := by
    change (eLpNorm (fun ω ↦ ‖(U i - V) ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ _
    rw [eLpNorm_norm _ (hUi.sub hVi).aestronglyMeasurable]
    exact hU.eLpNorm_sub_condExp_le_mixingCoeff h4q_nn hli
  have hstep2 : (eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      mixingCoeff μ 𝒢 U (4 * q) l * (2 * momentBound μ U (4 * q)) := by
    calc (eLpNorm (fun ω ↦ W i ω - What ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
        ≤ (eLpNorm (fun ω ↦ ‖U i ω - V ω‖ * (‖U i ω‖ + ‖V ω‖))
            ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
          ENNReal.toReal_mono (memLp_mul_of_memLp_four hq (hUi.sub hVi).norm
            (hUi.norm.add hVi.norm)).eLpNorm_ne_top hdom
      _ ≤ (eLpNorm (fun ω ↦ ‖U i ω - V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
            (eLpNorm (fun ω ↦ ‖U i ω‖ + ‖V ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := hhol
      _ ≤ mixingCoeff μ 𝒢 U (4 * q) l * (2 * momentBound μ U (4 * q)) :=
          mul_le_mul hdiff_le_G (by linarith) ENNReal.toReal_nonneg (mixingCoeff_nonneg μ 𝒢 U _ _)
  change (eLpNorm (fun ω ↦ W i ω - (μ[W i | 𝒢 (i - l)]) ω)
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ _
  linarith

private lemma mixingSum_outerCenteredSegmentFourier_le_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (hzero : processMean μ Y = 0)
    {M K : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hq : 1 ≤ q) (s : ℝ) :
    mixingSum μ (segmentFuture 𝒢 M K)
      (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) (2 * q) ≤
      6 * constC1ZeroMean μ 𝒢 Y (2 * q) * constC2ZeroMean μ 𝒢 Y M K (2 * q) := by
  have h2q_ge1 : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  have h4q_nn : (1 : ℝ≥0) ≤ 4 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have hlem1 := lemma_L_mixing_constant_collection hY hstat hw hq s
  let U := fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω
  let W := fun i ω ↦ outerComplex (U i ω) (U i ω)
  have hM4q : momentBound μ U (4 * q) ≤ constC1ZeroMean μ 𝒢 Y (2 * q) := by
    rw [show (4 * q : ℝ≥0) = 2 * (2 * q) by ring]
    exact momentBound_centeredSegmentFourier_le_zeroMean hY hstat hzero hw h2q_ge1 s
  have hG4q : mixingSum μ (segmentFuture 𝒢 M K) U (4 * q) ≤
      constC2ZeroMean μ 𝒢 Y M K (2 * q) := by
    rw [show (4 * q : ℝ≥0) = 2 * (2 * q) by ring]
    exact mixingSum_centeredSegmentFourier_le_zeroMean hY hstat hzero hw h2q_ge1 s
  have hC1_nn : 0 ≤ constC1ZeroMean μ 𝒢 Y (2 * q) := by rw [constC1ZeroMean_def]; positivity
  have hC2_nn : 0 ≤ constC2ZeroMean μ 𝒢 Y M K (2 * q) := by
    rw [constC2ZeroMean_def]
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hC1_nn)
      (mul_nonneg (by positivity) (mixingSum_nonneg μ _ _ _))
  change mixingSum μ (segmentFuture 𝒢 M K) W (2 * q) ≤
    6 * constC1ZeroMean μ 𝒢 Y (2 * q) * constC2ZeroMean μ 𝒢 Y M K (2 * q)
  rw [mixingSum_def]
  calc ∑' l : ℕ, mixingCoeff μ (segmentFuture 𝒢 M K) W (2 * q) l
      ≤ ∑' l : ℕ, (4 * momentBound μ U (4 * q)) *
          mixingCoeff μ (segmentFuture 𝒢 M K) U (4 * q) l :=
        (hlem1.2.1.summable_mixingCoeff h2q_ge1).tsum_le_tsum
          (fun l ↦ mixingCoeff_outer_le_four_mul hlem1.1 hlem1.2.1 hq l)
          ((hlem1.1.summable_mixingCoeff h4q_nn).mul_left _)
    _ = (4 * momentBound μ U (4 * q)) * mixingSum μ (segmentFuture 𝒢 M K) U (4 * q) := by
        rw [tsum_mul_left, mixingSum_def]
    _ ≤ (4 * constC1ZeroMean μ 𝒢 Y (2 * q)) * constC2ZeroMean μ 𝒢 Y M K (2 * q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM4q (by norm_num)) hG4q
          (mixingSum_nonneg μ _ _ _) (mul_nonneg zero_le_four hC1_nn)
    _ ≤ 6 * constC1ZeroMean μ 𝒢 Y (2 * q) * constC2ZeroMean μ 𝒢 Y M K (2 * q) := by
        nlinarith [mul_nonneg hC1_nn hC2_nn]

/-- Tighter zero-mean bounds in Lemma 1 (`lem:L-mixing_constant_collection`,
`main_journal.tex:362-370`) when $\mu = \mathbb{E}[\mathbf{y}[0]] = 0$. -/
theorem lemma_L_mixing_constant_collection_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (hzero : processMean μ Y = 0)
    {M K : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hq : 1 ≤ q)
    (s : ℝ) :
    momentBound μ (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) (2 * q) ≤
      constC1ZeroMean μ 𝒢 Y q ∧
    mixingSum μ (segmentFuture 𝒢 M K)
      (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) (2 * q) ≤
      constC2ZeroMean μ 𝒢 Y M K q ∧
    momentBound μ (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω)) (2 * q) ≤
      (constC1ZeroMean μ 𝒢 Y (2 * q)) ^ 2 ∧
    mixingSum μ (segmentFuture 𝒢 M K)
      (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) (2 * q) ≤
      6 * constC1ZeroMean μ 𝒢 Y (2 * q) * constC2ZeroMean μ 𝒢 Y M K (2 * q) :=
  ⟨momentBound_centeredSegmentFourier_le_zeroMean hY hstat hzero hw hq s,
   mixingSum_centeredSegmentFourier_le_zeroMean hY hstat hzero hw hq s,
   momentBound_outerCenteredSegmentFourier_le_zeroMean hY hstat hzero hw hq s,
   mixingSum_outerCenteredSegmentFourier_le_zeroMean hY hstat hzero hw hq s⟩

end ZeroMeanLemma1

section KnownMeanCorollaries

variable {n : ℕ}

private lemma memLp_and_knownMean_bound_of_outer_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hMW : momentBound μ (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω)) (2 * q) ≤ C1 ^ 2)
    (hGW : mixingSum μ (segmentFuture 𝒢 M K)
      (fun i ω ↦ outerComplex (centeredSegmentFourier μ M K w Y i s ω)
        (centeredSegmentFourier μ M K w Y i s ω)) (2 * q) ≤ 6 * C1 * C2) :
    MemLp (fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ ∧
    (eLpNorm (fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) * C1 ^ 3 * C2) / Real.sqrt k := by
  have h2q : (1 : ℝ≥0) ≤ 2 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let W : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun i ω ↦
    outerComplex (centeredSegmentFourier μ M K w Y i s ω)
      (centeredSegmentFourier μ M K w Y i s ω)
  let Φbar := expectedSegmentSpectrum μ M K w Y s
  let Wc : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun i ω ↦ W i ω - Φbar
  have hW_mix := (lemma_L_mixing_constant_collection hY hstat hw hq s).2.1
  have hWc_mix := hW_mix.sub_const Φbar
  have hWc_zero : ∀ i : ℕ, ∫ ω, Wc i ω ∂μ = 0 := fun i ↦ by
    dsimp only [Wc, W, Φbar]
    rw [integral_sub (hW_mix.integrable i) (integrable_const Φbar), integral_const Φbar,
      probReal_univ, one_smul, integral_outerComplex_centeredSegmentFourier_eq hY hstat M K w i s,
      sub_self]
  let f : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun i ω ↦ (((k : ℝ)⁻¹ : ℝ) : ℂ) • Wc i ω
  let D : Ω → Matrix (Fin n) (Fin n) ℂ := fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω - Φbar
  have hD_w : ∀ ω, D ω = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, Wc i ω := fun ω ↦ by
    have hexp_avg : Φbar = (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, Φbar := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hk0, one_smul]
    dsimp only [D]; rw [knownMeanSpectrumEst_def, hexp_avg, ← smul_sub, ← Finset.sum_sub_distrib]
  have hD_eq : D = fun ω ↦ ∑ i ∈ Finset.range k, f i ω := funext fun ω ↦ by
    rw [hD_w ω, Finset.smul_sum]
    exact Finset.sum_congr (s₁ := Finset.range k) rfl fun i _ ↦ by
      ext a b; simp [f, Complex.real_smul]
  have hD_mem2q : MemLp D ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    have hD_meas : AEStronglyMeasurable D μ := by
      rw [show D = fun ω ↦ (k : ℝ)⁻¹ • (∑ i ∈ Finset.range k, Wc i) ω from
        funext fun ω ↦ by rw [hD_w ω, Finset.sum_apply]]
      exact (Finset.aestronglyMeasurable_sum (Finset.range k) fun i _ ↦
        (hWc_mix.memLp h2q i).aestronglyMeasurable).const_smul (k : ℝ)⁻¹
    refine ((memLp_finsetSum (Finset.range k) fun i _ ↦
      (hWc_mix.memLp h2q i).norm).const_mul |(k : ℝ)⁻¹|).of_le hD_meas
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)),
      hD_w ω, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
  have hq_le_2q : (q : ℝ≥0∞) ≤ ((2 * q : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (le_mul_of_one_le_left' (a := q) (by norm_num : (1 : ℝ≥0) ≤ 2))
  have hD_norm_q : eLpNorm D q μ = eLpNorm (fun ω ↦ ‖D ω‖) q μ :=
    (eLpNorm_norm D hD_mem2q.aestronglyMeasurable).symm
  have hD_norm_2q : eLpNorm D ((2 * q : ℝ≥0) : ℝ≥0∞) μ =
      eLpNorm (fun ω ↦ ‖D ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
    (eLpNorm_norm D hD_mem2q.aestronglyMeasurable).symm
  refine ⟨by rw [memLp_iff, hD_norm_q]; exact (eLpNorm_le_eLpNorm_of_exponent_le
    (f := fun ω ↦ ‖D ω‖) hq_le_2q).trans_lt hD_mem2q.norm.eLpNorm_lt_top, ?_⟩
  have hMWc : momentBound μ Wc (2 * q) ≤ 2 * C1 ^ 2 := by
    have hsub := momentBound_sub_mean_le hW_mix h2q
    have heq : (fun i ω ↦ W i ω - ∫ ω', W 0 ω' ∂μ) = Wc := by
      ext i ω; dsimp only [Wc, W, Φbar]
      rw [integral_outerComplex_centeredSegmentFourier_eq hY hstat M K w 0 s]
    rw [heq] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_left hMW zero_le_two)
  have hGWc : mixingSum μ (segmentFuture 𝒢 M K) Wc (2 * q) ≤ 6 * C1 * C2 :=
    (mixingSum_sub_const hW_mix Φbar (2 * q)).trans_le hGW
  have hbound := theorem_L_mixing_sum_matrix hWc_mix hWc_zero
    (fun _ ↦ (((k : ℝ)⁻¹ : ℝ) : ℂ)) k q hq
  change (eLpNorm (fun ω ↦ ∑ i ∈ Finset.range k, f i ω)
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ _ at hbound
  rw [← hD_eq] at hbound
  have hw_sum : ∑ _i ∈ Finset.range k, ‖(((k : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (k : ℝ)⁻¹ := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
  rw [hw_sum] at hbound
  have h2q1 : (0 : ℝ) ≤ 2 * (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  let A : ℝ := 6 * (2 * (q : ℝ) - 1) * C1 ^ 3 * C2
  have hA_nn : 0 ≤ A :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2q1) (pow_nonneg hC1 3)) hC2
  have hrad : 2 * (2 * (q : ℝ) - 1) * momentBound μ Wc (2 * q) *
      mixingSum μ (segmentFuture 𝒢 M K) Wc (2 * q) * (k : ℝ)⁻¹ ≤ (4 * A) * (k : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right ((mul_le_mul (mul_le_mul_of_nonneg_left hMWc (by positivity))
      hGWc (mixingSum_nonneg μ _ _ _) (mul_nonneg (by positivity)
        (mul_nonneg zero_le_two (sq_nonneg _)))).trans_eq (by dsimp only [A]; ring)) (by positivity)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmon : (eLpNorm D q μ).toReal ≤ (eLpNorm D ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
    rw [hD_norm_q, hD_norm_2q]
    exact ENNReal.toReal_mono hD_mem2q.norm.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (f := fun ω ↦ ‖D ω‖) hq_le_2q)
  calc (eLpNorm D q μ).toReal
      ≤ (eLpNorm D ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := hmon
    _ ≤ 2 * Real.sqrt (2 * (2 * (q : ℝ) - 1) * momentBound μ Wc (2 * q) *
          mixingSum μ (segmentFuture 𝒢 M K) Wc (2 * q) * (k : ℝ)⁻¹) := hbound
    _ ≤ 2 * Real.sqrt ((4 * A) * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) zero_le_two
    _ = 4 * Real.sqrt A / Real.sqrt k := by
          rw [Real.sqrt_mul (mul_nonneg (by norm_num) hA_nn), Real.sqrt_mul (by norm_num),
            hsqrt4, Real.sqrt_inv, div_eq_mul_inv]; ring

private lemma memLp_and_corollary_known_mean_batch {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    MemLp (fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ ∧
    (eLpNorm (fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) / Real.sqrt k := by
  have hlem1 := lemma_L_mixing_constant_collection hY hstat hw hq s
  have hC1_nn : 0 ≤ constC1 μ 𝒢 Y (2 * q) := by rw [constC1_def]; positivity
  have hC2_nn : 0 ≤ constC2 μ 𝒢 Y M K (2 * q) := by
    rw [constC2_def]
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hC1_nn)
      (mul_nonneg (by positivity) (mixingSum_nonneg μ _ _ _))
  exact memLp_and_knownMean_bound_of_outer_bounds hY hstat hw hk hq s hC1_nn hC2_nn
    hlem1.2.2.2.2.1 hlem1.2.2.2.2.2

/-- Corollary 1 (`cor:known_mean`, batch estimator, `main_journal.tex:447-453`). -/
theorem corollary_known_mean_batch {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    (eLpNorm (fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) / Real.sqrt k :=
  (memLp_and_corollary_known_mean_batch hY hstat hw hk hq s).2

/-- Corollary 1 (`cor:known_mean`, online estimator, `main_journal.tex:447-453`). -/
theorem corollary_known_mean_online {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    (eLpNorm (fun ω ↦ knownMeanOnlineSpectrumEst M K w μ Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) / Real.sqrt k := by
  simp_rw [knownMeanOnlineSpectrumEst_eq_knownMeanSpectrumEst M K w μ Y hk s]
  exact corollary_known_mean_batch hY hstat hw hk hq s

private lemma memLp_and_corollary_known_mean_batch_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (hzero : processMean μ Y = 0)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    MemLp (fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ ∧
    (eLpNorm (fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1ZeroMean μ 𝒢 Y (2 * q)) ^ 3 * constC2ZeroMean μ 𝒢 Y M K (2 * q)) / Real.sqrt k := by
  have hlem1 := lemma_L_mixing_constant_collection_zeroMean hY hstat hzero hw hq s
  have hC1_nn : 0 ≤ constC1ZeroMean μ 𝒢 Y (2 * q) := by rw [constC1ZeroMean_def]; positivity
  have hC2_nn : 0 ≤ constC2ZeroMean μ 𝒢 Y M K (2 * q) := by
    rw [constC2ZeroMean_def]
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hC1_nn)
      (mul_nonneg (by positivity) (mixingSum_nonneg μ _ _ _))
  exact memLp_and_knownMean_bound_of_outer_bounds hY hstat hw hk hq s hC1_nn hC2_nn
    hlem1.2.2.1 hlem1.2.2.2

/-- Corollary 1 (`cor:known_mean`, batch estimator with $\mu = 0$,
`main_journal.tex:454-459`). -/
theorem corollary_known_mean_batch_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (hzero : processMean μ Y = 0)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    (eLpNorm (fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1ZeroMean μ 𝒢 Y (2 * q)) ^ 3 * constC2ZeroMean μ 𝒢 Y M K (2 * q)) / Real.sqrt k :=
  (memLp_and_corollary_known_mean_batch_zeroMean hY hstat hzero hw hk hq s).2

/-- Corollary 1 (`cor:known_mean`, online estimator with $\mu = 0$,
`main_journal.tex:454-459`). -/
theorem corollary_known_mean_online_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (hzero : processMean μ Y = 0)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    (eLpNorm (fun ω ↦ knownMeanOnlineSpectrumEst M K w μ Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1ZeroMean μ 𝒢 Y (2 * q)) ^ 3 * constC2ZeroMean μ 𝒢 Y M K (2 * q)) / Real.sqrt k := by
  simp_rw [knownMeanOnlineSpectrumEst_eq_knownMeanSpectrumEst M K w μ Y hk s]
  exact corollary_known_mean_batch_zeroMean hY hstat hzero hw hk hq s

end KnownMeanCorollaries

section HighProbabilityCompanions

variable {n : ℕ}

/-- Direct Theorem 2-to-Theorem 4 corollary (`theorem_main_batch` to `thm:highProb`). -/
theorem theorem_highProb_of_theorem_main_batch {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (s : ℝ)
    {a₁ r : ℝ} (hr : 0 < r)
    (hpoly : ∀ q : ℝ≥0, 1 ≤ q →
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) +
        2 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) +
        (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 ≤ a₁ * (q : ℝ) ^ r)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    μ.real {ω | (a₁ / Real.sqrt k) * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
      ‖batchSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s‖} ≤ ν := by
  refine theorem_highProb_batch Y M K k w s hr (fun q hq ↦ ?_) hν0 hν1
  let qnn : ℝ≥0 := ⟨q, zero_le_one.trans hq⟩
  have hqnn : (1 : ℝ≥0) ≤ qnn := hq
  have hofReal : ENNReal.ofReal q = (qnn : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hofReal]
  exact ⟨memLp_batchSpectrumEst_sub_expected hY hstat hw hk hqnn s,
    (theorem_main_batch hY hstat hw hk hqnn s).trans
      ((div_le_div_of_nonneg_right (hpoly qnn hqnn) (Real.sqrt_nonneg k)).trans_eq
        (mul_div_right_comm a₁ ((qnn : ℝ) ^ r) (Real.sqrt k)))⟩

/-- Direct Corollary 1-to-Theorem 4 corollary (`cor:known_mean` to `thm:highProb`). -/
theorem theorem_highProb_of_corollary_known_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (s : ℝ)
    {a₁ r : ℝ} (hr : 0 < r)
    (hpoly : ∀ q : ℝ≥0, 1 ≤ q →
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) ≤ a₁ * (q : ℝ) ^ r)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    μ.real {ω | (a₁ / Real.sqrt k) * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
      ‖knownMeanSpectrumEst M K w μ Y k s ω - expectedSegmentSpectrum μ M K w Y s‖} ≤ ν := by
  refine theorem_highProb
    (fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω - expectedSegmentSpectrum μ M K w Y s)
    hr (fun q hq ↦ ?_) hν0 hν1
  let qnn : ℝ≥0 := ⟨q, zero_le_one.trans hq⟩
  have hqnn : (1 : ℝ≥0) ≤ qnn := hq
  have hmem := memLp_and_corollary_known_mean_batch hY hstat hw hk hqnn s
  have hofReal : ENNReal.ofReal q = (qnn : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hofReal]
  exact ⟨hmem.1, hmem.2.trans ((div_le_div_of_nonneg_right (hpoly qnn hqnn)
    (Real.sqrt_nonneg k)).trans_eq (mul_div_right_comm a₁ ((qnn : ℝ) ^ r) (Real.sqrt k)))⟩

/-- Direct zero-mean Corollary 1-to-Theorem 4 corollary (`cor:known_mean` to `thm:highProb`). -/
theorem theorem_highProb_of_corollary_known_mean_zeroMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    (hzero : processMean μ Y = 0)
    {M K k : ℕ} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 1 ≤ k) (s : ℝ)
    {a₁ r : ℝ} (hr : 0 < r)
    (hpoly : ∀ q : ℝ≥0, 1 ≤ q →
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1ZeroMean μ 𝒢 Y (2 * q)) ^ 3 * constC2ZeroMean μ 𝒢 Y M K (2 * q)) ≤
        a₁ * (q : ℝ) ^ r)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    μ.real {ω | (a₁ / Real.sqrt k) * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
      ‖knownMeanSpectrumEst M K w μ Y k s ω - expectedSegmentSpectrum μ M K w Y s‖} ≤ ν := by
  refine theorem_highProb
    (fun ω ↦ knownMeanSpectrumEst M K w μ Y k s ω - expectedSegmentSpectrum μ M K w Y s)
    hr (fun q hq ↦ ?_) hν0 hν1
  let qnn : ℝ≥0 := ⟨q, zero_le_one.trans hq⟩
  have hqnn : (1 : ℝ≥0) ≤ qnn := hq
  have hmem := memLp_and_corollary_known_mean_batch_zeroMean hY hstat hzero hw hk hqnn s
  have hofReal : ENNReal.ofReal q = (qnn : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hofReal]
  exact ⟨hmem.1, hmem.2.trans ((div_le_div_of_nonneg_right (hpoly qnn hqnn)
    (Real.sqrt_nonneg k)).trans_eq (mul_div_right_comm a₁ ((qnn : ℝ) ^ r) (Real.sqrt k)))⟩

end HighProbabilityCompanions

section BiasM2Bounds

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Exact `v2` Proposition 2 (`prop:bias`, Bullet 1): Bartlett bias bound with $M_2(\mathbf{y})$
in Frobenius norm. -/
theorem proposition_bias_bartlett_m2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M : ℕ} (hM : 1 ≤ M) (s : ℝ) :
    ‖powerSpectralDensity μ Y s - expectedSegmentSpectrum μ M M (bartlettWindow M) Y s‖ ≤
      2 * momentBound μ Y 2 *
        (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
      (2 * momentBound μ Y 2 / M) *
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          (k.natAbs : ℝ) * mixingCoeff μ 𝒢 Y 2 k.natAbs :=
  proposition_bias_bartlett hY hstat hM le_rfl s

/-- Exact `v2` Proposition 2 (`prop:bias`, Bullet 1): Bartlett bias bound with $M_2(\mathbf{y})$
in $\ell_2 \to \ell_2$ operator norm. -/
theorem proposition_bias_bartlett_m2_opNorm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M : ℕ} (hM : 1 ≤ M) (s : ℝ) :
    ‖(Matrix.toEuclideanLin
      (powerSpectralDensity μ Y s -
        expectedSegmentSpectrum μ M M (bartlettWindow M) Y s)).toContinuousLinearMap‖ ≤
      2 * momentBound μ Y 2 *
        (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
      (2 * momentBound μ Y 2 / M) *
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          (k.natAbs : ℝ) * mixingCoeff μ 𝒢 Y 2 k.natAbs :=
  proposition_bias_bartlett_opNorm hY hstat hM le_rfl s

/-- Exact `v2` Proposition 2 (`prop:bias`, Bullet 2): Welch bias bound with $M_2(\mathbf{y})$
in Frobenius norm. -/
theorem proposition_bias_welch_m2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K : ℕ} (v : EuclideanSpace ℝ (Fin M)) (hv : v ≠ 0) (s : ℝ) :
    ‖powerSpectralDensity μ Y s - expectedSegmentSpectrum μ M K (welchWindow M v) Y s‖ ≤
      2 * momentBound μ Y 2 *
        (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
      2 * momentBound μ Y 2 *
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          mixingCoeff μ 𝒢 Y 2 k.natAbs *
            (1 - ∑ i ∈ Finset.Ico k.natAbs M,
              (if h1 : i - k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0) *
                (if h2 : i < M then v ⟨i, h2⟩ else 0) / ‖v‖ ^ 2) :=
  proposition_bias_welch_repaired hY hstat v hv le_rfl s

/-- Exact `v2` Proposition 2 (`prop:bias`, Bullet 2): Welch bias bound with $M_2(\mathbf{y})$
in $\ell_2 \to \ell_2$ operator norm. -/
theorem proposition_bias_welch_m2_opNorm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K : ℕ} (v : EuclideanSpace ℝ (Fin M)) (hv : v ≠ 0) (s : ℝ) :
    ‖(Matrix.toEuclideanLin
      (powerSpectralDensity μ Y s -
        expectedSegmentSpectrum μ M K (welchWindow M v) Y s)).toContinuousLinearMap‖ ≤
      2 * momentBound μ Y 2 *
        (∑' k : ℤ, if M ≤ k.natAbs then mixingCoeff μ 𝒢 Y 2 k.natAbs else 0) +
      2 * momentBound μ Y 2 *
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          mixingCoeff μ 𝒢 Y 2 k.natAbs *
            (1 - ∑ i ∈ Finset.Ico k.natAbs M,
              (if h1 : i - k.natAbs < M then v ⟨i - k.natAbs, h1⟩ else 0) *
                (if h2 : i < M then v ⟨i, h2⟩ else 0) / ‖v‖ ^ 2) :=
  proposition_bias_welch_repaired_opNorm hY hstat v hv le_rfl s

end BiasM2Bounds

end Papers.arxiv_2504_00217
