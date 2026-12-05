module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Y. Chen, "Rate-Distortion Limits for
   Multimodal Retrieval: Theory, Optimal Codes, and Finite-Sample Guarantees", arXiv:2509.11054
   (v1), https://arxiv.org/abs/2509.11054v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.Control.TeamControl.EmpiricalFiber
public import Papers.arxiv_2509_11054.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.InfinitePi
import PaperLib.Analysis.SpecialFunctions.Softmax
import PaperLib.InformationTheory.Entropy.EmpiricalBias
import TauCeti.Probability.McDiarmid.Basic

/-!
# Achievability Schedules, Bias-Variance Tradeoff, and Perturbation Bounds

Formalization of the entropy-weighted bit allocation bounds, Blahut–Arimoto fixed-point adaptive
temperature properties, the bias-variance temperature lemma (`lem:bias-var`), and the four-step
finite-sample perturbation and concentration analysis under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_11054.sum_entropyBitAllocation_ge`,
  `Papers.arxiv_2509_11054.sum_entropyBitAllocation_lt_add_card`.
- `Papers.arxiv_2509_11054.adaptiveTemperature_pos`,
  `Papers.arxiv_2509_11054.adaptiveTemperature_eq_one_of_balanced`,
  `Papers.arxiv_2509_11054.adaptiveTemperature_sqrt_antitone`,
  `Papers.arxiv_2509_11054.adaptiveTemperature_antitone`.
- `Papers.arxiv_2509_11054.regularizedTemperature_optimal_tuning_bound`,
  `Papers.arxiv_2509_11054.sum_sq_regularizedTemperature_eq`,
  `Papers.arxiv_2509_11054.sum_log_cellCount_le_balancedEntropy`,
  `Papers.arxiv_2509_11054.sum_log_cellCount_eq_balancedEntropy`,
  `Papers.arxiv_2509_11054.effect_of_entropy_weighted_temperature`,
  `Papers.arxiv_2509_11054.regularizedTemperature_optimal_tuning_bound_of_measure`,
  `Papers.arxiv_2509_11054.sum_log_cellCount_le_optimal_tuning`,
  `Papers.arxiv_2509_11054.sum_log_cellCount_of_proof_cellProb`.
- `Papers.arxiv_2509_11054.empiricalShannonEntropy`,
  `Papers.arxiv_2509_11054.empiricalEntropy_bounded_differences`,
  `Papers.arxiv_2509_11054.empiricalEntropy_hasSubgaussianMGF`,
  `Papers.arxiv_2509_11054.empiricalEntropy_concentration`,
  `Papers.arxiv_2509_11054.empiricalEntropy_population_concentration`.
- `Papers.arxiv_2509_11054.simplex_weight_perturbation`,
  `Papers.arxiv_2509_11054.bitAllocation_perturbation`,
  `Papers.arxiv_2509_11054.adaptiveTemperature_lipschitz`,
  `Papers.arxiv_2509_11054.empiricalEntropy_adaptiveTemperature_lipschitz`,
  `Papers.arxiv_2509_11054.softmaxScoreDist`,
  `Papers.arxiv_2509_11054.softmaxScoreDist_nonneg`,
  `Papers.arxiv_2509_11054.softmaxScoreDist_pos`,
  `Papers.arxiv_2509_11054.sum_softmaxScoreDist`,
  `Papers.arxiv_2509_11054.isSimplexWeightOn_softmaxScoreDist`,
  `Papers.arxiv_2509_11054.adaptiveDecoderScore_sub_le`,
  `Papers.arxiv_2509_11054.softmaxScoreDist_lipschitz_in_temperature`,
  `Papers.arxiv_2509_11054.softmaxScoreDist_lipschitz_of_empiricalEntropy`,
  `Papers.arxiv_2509_11054.adaptiveRankingDecoder_eq_of_temperature_margin`,
  `Papers.arxiv_2509_11054.retrievalExpectedDistortion_sub_le_encoder_tv`,
  `Papers.arxiv_2509_11054.retrievalExpectedDistortion_sub_le_of_agree_on`,
  `Papers.arxiv_2509_11054.retrievalExpectedDistortion_sub_le_decoder_agree`,
  `Papers.arxiv_2509_11054.expectedDistortion_three_way_decomposition`,
  `Papers.arxiv_2509_11054.abs_retrievalExpectedDistortion_sub_le`,
  `Papers.arxiv_2509_11054.abs_expectedDistortion_sub_le`.

## Source correspondence

Corresponds to `sec/2_formatting.tex` and
`sec/X_suppl.tex` (`\label{app:excess-proof}`, Steps S1–S4).

## Formalization notes

See `Papers/arxiv_2509_11054/README.md` (`## Formalization Notes`) for the discrepancies in the
paper's ceiling bit-allocation sum, the sign-reversed cell-probability step in
`\label{lem:bias-var}`, and the Step S4 Lipschitz and expectation-cancellation claims.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory
open PaperLib

namespace Papers.arxiv_2509_11054

/-! ### Entropy-weighted bit allocation bounds -/

section BitAllocation

private lemma sum_entropyWeight_mul_eq {M : ℕ} {H : Fin M → ℝ}
    (hH_pos : 0 < ∑ j : Fin M, H j) (R : ℝ) :
    (∑ m : Fin M, (H m / ∑ j : Fin M, H j) * R) = R := by
  rw [← Finset.sum_mul, ← Finset.sum_div, div_self hH_pos.ne', one_mul]

/-- The ceiling-rounded entropy-weighted bit allocation sums to at least the target budget `R`. -/
theorem sum_entropyBitAllocation_ge {M : ℕ} {H : Fin M → ℝ}
    (hH_pos : 0 < ∑ j : Fin M, H j) (R : ℝ) :
    R ≤ ∑ m : Fin M, (entropyBitAllocation H R m : ℝ) := by
  calc
    R = ∑ m : Fin M, (H m / ∑ j : Fin M, H j) * R := (sum_entropyWeight_mul_eq hH_pos R).symm
    _ ≤ ∑ m : Fin M, (entropyBitAllocation H R m : ℝ) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [entropyBitAllocation_def]
      exact Int.le_ceil _

/-- The ceiling-rounded entropy-weighted bit allocation sums to strictly less than `R + M`. -/
theorem sum_entropyBitAllocation_lt_add_card {M : ℕ} {H : Fin M → ℝ}
    (hH_pos : 0 < ∑ j : Fin M, H j) (R : ℝ) :
    ∑ m : Fin M, (entropyBitAllocation H R m : ℝ) < R + (M : ℝ) := by
  have hM : M ≠ 0 := by
    rintro rfl
    simp at hH_pos
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
  calc
    ∑ m : Fin M, (entropyBitAllocation H R m : ℝ) <
        ∑ m : Fin M, ((H m / ∑ j : Fin M, H j) * R + 1) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun m _ ↦ ?_
      rw [entropyBitAllocation_def]
      exact Int.ceil_lt_add_one _
    _ = (∑ m : Fin M, (H m / ∑ j : Fin M, H j) * R) + (M : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    _ = R + (M : ℝ) := by rw [sum_entropyWeight_mul_eq hH_pos R]

end BitAllocation

/-! ### Adaptive temperature schedule properties -/

section AdaptiveTemperature

/-- The Blahut–Arimoto fixed-point temperature `τ_m⋆` is strictly positive whenever the total
marginal entropy and modality `m`'s marginal entropy are strictly positive. -/
theorem adaptiveTemperature_pos {M : ℕ} {H : Fin M → ℝ}
    (hH_pos : 0 < ∑ j : Fin M, H j) {m : Fin M} (hm : 0 < H m) :
    0 < adaptiveTemperature H m := by
  rw [adaptiveTemperature_def]
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast m.pos
  exact Real.sqrt_pos.mpr (div_pos hH_pos (mul_pos hM hm))

/-- When all modalities have the same positive entropy `h`, every adaptive temperature equals
`1`. -/
theorem adaptiveTemperature_eq_one_of_balanced {M : ℕ} {H : Fin M → ℝ} {h : ℝ}
    (hh : 0 < h) (hbal : ∀ m : Fin M, H m = h) (m : Fin M) :
    adaptiveTemperature H m = 1 := by
  rw [adaptiveTemperature_def]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.pos.ne'
  have hsum : (∑ j : Fin M, H j) = (M : ℝ) * h := by
    simp [hbal]
  rw [hsum, hbal m, div_self (mul_ne_zero hM hh.ne'), Real.sqrt_one]

/-- Square-root inverse temperature scaling `√(S / (M H_m))` is antitone in `H_m`. -/
theorem adaptiveTemperature_sqrt_antitone (M : ℕ) {S H₁ H₂ : ℝ}
    (hS : 0 ≤ S) (hH₁ : 0 < H₁) (hH₁₂ : H₁ ≤ H₂) :
    Real.sqrt (S / ((M : ℝ) * H₂)) ≤ Real.sqrt (S / ((M : ℝ) * H₁)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    refine Real.sqrt_le_sqrt ?_
    exact div_le_div_of_nonneg_left hS (mul_pos hMR hH₁)
      (mul_le_mul_of_nonneg_left hH₁₂ hMR.le)

/-- Higher-entropy modalities receive smaller (or equal) adaptive temperatures. -/
theorem adaptiveTemperature_antitone {M : ℕ} {H : Fin M → ℝ}
    (hS : 0 ≤ ∑ j : Fin M, H j) {m₁ m₂ : Fin M} (hm₁ : 0 < H m₁) (h12 : H m₁ ≤ H m₂) :
    adaptiveTemperature H m₂ ≤ adaptiveTemperature H m₁ := by
  rw [adaptiveTemperature_def, adaptiveTemperature_def]
  exact adaptiveTemperature_sqrt_antitone M hS hm₁ h12

end AdaptiveTemperature

/-! ### Effect of entropy-weighted temperature (bias-variance bound) -/

section BiasVarianceTradeoff

private lemma sum_mean_eq_sum {M : ℕ} (H : Fin M → ℝ) :
    (∑ _ : Fin M, (∑ j : Fin M, H j) / (M : ℝ)) = ∑ m : Fin M, H m := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hMR]

private lemma sum_balancedEntropy_eq_sum {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)] (PX : Measure (∀ m, 𝒳 m)) :
    (∑ _ : Fin M, balancedEntropy PX) = ∑ m : Fin M, modalityMarginalEntropy PX m := by
  rw [balancedEntropy_def]
  exact sum_mean_eq_sum (modalityMarginalEntropy PX)

private lemma sum_partition_real_eq_measureReal_iUnion {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] (PX : Measure (∀ m, 𝒳 m)) [IsFiniteMeasure PX]
    {K : Fin M → ℕ} {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_meas : ∀ m k, MeasurableSet (B m k))
    (hB_disj : ∀ m, Pairwise (Function.onFun Disjoint (B m))) (m : Fin M) :
    ∑ k : Fin (K m), PX.real ((fun x ↦ x m) ⁻¹' B m k) =
      PX.real (⋃ k : Fin (K m), (fun x ↦ x m) ⁻¹' B m k) := by
  have hmeas : ∀ k : Fin (K m), MeasurableSet ((fun x : ∀ j, 𝒳 j ↦ x m) ⁻¹' B m k) :=
    fun k ↦ (measurable_pi_apply m) (hB_meas m k)
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin (K m) ↦
      (fun x : ∀ j, 𝒳 j ↦ x m) ⁻¹' B m k) :=
    fun i j hij ↦ (hB_disj m hij).preimage (fun x : ∀ j, 𝒳 j ↦ x m)
  rw [Measure.real, measure_iUnion hdisj hmeas, tsum_fintype,
    ENNReal.toReal_sum fun k _ ↦ measure_ne_top PX _]
  rfl

private lemma sum_partition_real_le_one {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] (PX : Measure (∀ m, 𝒳 m)) [IsProbabilityMeasure PX]
    {K : Fin M → ℕ} {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_meas : ∀ m k, MeasurableSet (B m k))
    (hB_disj : ∀ m, Pairwise (Function.onFun Disjoint (B m))) (m : Fin M) :
    ∑ k : Fin (K m), PX.real ((fun x ↦ x m) ⁻¹' B m k) ≤ 1 := by
  rw [sum_partition_real_eq_measureReal_iUnion PX hB_meas hB_disj m]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma sum_partition_real_eq_one {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] (PX : Measure (∀ m, 𝒳 m)) [IsProbabilityMeasure PX]
    {K : Fin M → ℕ} {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_meas : ∀ m k, MeasurableSet (B m k))
    (hB_disj : ∀ m, Pairwise (Function.onFun Disjoint (B m)))
    (hB_cov : ∀ m, (⋃ k, B m k) = Set.univ) (m : Fin M) :
    ∑ k : Fin (K m), PX.real ((fun x ↦ x m) ⁻¹' B m k) = 1 := by
  rw [sum_partition_real_eq_measureReal_iUnion PX hB_meas hB_disj m,
    ← Set.preimage_iUnion, hB_cov m, Set.preimage_univ, probReal_univ]

/-- Optimal tuning identity bound: when `γ² = 1 / (M + ΔH)` with `ΔH ≥ 0`, `γ² ΔH ≤ 1`. -/
theorem regularizedTemperature_optimal_tuning_bound {M : ℕ} {ΔH γ : ℝ}
    (hΔH : 0 ≤ ΔH) (hγ : γ ^ 2 = 1 / ((M : ℝ) + ΔH)) :
    γ ^ 2 * ΔH ≤ 1 := by
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  rw [hγ, one_div_mul_eq_div]
  exact div_le_one_of_le₀ (le_add_of_nonneg_left hM) (add_nonneg hM hΔH)

/-- Sum of squared regularised temperatures:
`∑ m, τ_m² = γ² ΔH + M γ² ε` for `ε ≥ 0`. -/
theorem sum_sq_regularizedTemperature_eq {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) (γ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ m : Fin M, regularizedTemperature (modalityMarginalEntropy PX) γ ε m ^ 2 =
      γ ^ 2 * entropyImbalance PX + (M : ℝ) * γ ^ 2 * ε := by
  have hterm : ∀ m : Fin M,
      regularizedTemperature (modalityMarginalEntropy PX) γ ε m ^ 2 =
        γ ^ 2 * |modalityMarginalEntropy PX m - balancedEntropy PX| + γ ^ 2 * ε := by
    intro m
    have hnn : 0 ≤ |modalityMarginalEntropy PX m - balancedEntropy PX| + ε :=
      add_nonneg (abs_nonneg _) hε
    rw [regularizedTemperature_def, ← balancedEntropy_def, mul_pow, Real.sq_sqrt hnn, mul_add]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← entropyImbalance_def,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Cell-count bound under the equiprobable lower design
`exp (- H_m) ≤ PX.real ((fun x ↦ x m) ⁻¹' B m k)`: `∑_m log K_m ≤ ∑_m H̄`. -/
theorem sum_log_cellCount_le_balancedEntropy {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) [IsProbabilityMeasure PX]
    {K : Fin M → ℕ} (hK : ∀ m, 1 ≤ K m)
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_meas : ∀ m k, MeasurableSet (B m k))
    (hB_disj : ∀ m, Pairwise (Function.onFun Disjoint (B m)))
    (hB_mass : ∀ m k,
      Real.exp (- modalityMarginalEntropy PX m) ≤ PX.real ((fun x ↦ x m) ⁻¹' B m k)) :
    ∑ m : Fin M, Real.log (K m : ℝ) ≤ ∑ _ : Fin M, balancedEntropy PX := by
  have hlog : ∀ m : Fin M, Real.log (K m : ℝ) ≤ modalityMarginalEntropy PX m := by
    intro m
    have hsum :
        (K m : ℝ) * Real.exp (- modalityMarginalEntropy PX m) ≤ 1 := by
      calc
        (K m : ℝ) * Real.exp (- modalityMarginalEntropy PX m) =
            ∑ _ : Fin (K m), Real.exp (- modalityMarginalEntropy PX m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ k : Fin (K m), PX.real ((fun x ↦ x m) ⁻¹' B m k) :=
          Finset.sum_le_sum fun k _ ↦ hB_mass m k
        _ ≤ 1 := sum_partition_real_le_one PX hB_meas hB_disj m
    have hK_le : (K m : ℝ) ≤ Real.exp (modalityMarginalEntropy PX m) := by
      rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hsum
    have hK_pos : (0 : ℝ) < (K m : ℝ) := by exact_mod_cast hK m
    calc
      Real.log (K m : ℝ) ≤ Real.log (Real.exp (modalityMarginalEntropy PX m)) :=
        Real.log_le_log hK_pos hK_le
      _ = modalityMarginalEntropy PX m := Real.log_exp _
  calc
    ∑ m : Fin M, Real.log (K m : ℝ) ≤ ∑ m : Fin M, modalityMarginalEntropy PX m :=
      Finset.sum_le_sum fun m _ ↦ hlog m
    _ = ∑ _ : Fin M, balancedEntropy PX := (sum_balancedEntropy_eq_sum PX).symm

/-- Exact cell-count identity for a covering partition with cell mass `exp (- H_m)`:
`∑_m log K_m = ∑_m H̄`. -/
theorem sum_log_cellCount_eq_balancedEntropy {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) [IsProbabilityMeasure PX]
    {K : Fin M → ℕ} {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_meas : ∀ m k, MeasurableSet (B m k))
    (hB_disj : ∀ m, Pairwise (Function.onFun Disjoint (B m)))
    (hB_cov : ∀ m, (⋃ k, B m k) = Set.univ)
    (hB_mass : ∀ m k,
      PX.real ((fun x ↦ x m) ⁻¹' B m k) = Real.exp (- modalityMarginalEntropy PX m)) :
    ∑ m : Fin M, Real.log (K m : ℝ) = ∑ _ : Fin M, balancedEntropy PX := by
  have hlog : ∀ m : Fin M, Real.log (K m : ℝ) = modalityMarginalEntropy PX m := by
    intro m
    have hsum :
        (K m : ℝ) * Real.exp (- modalityMarginalEntropy PX m) = 1 := by
      calc
        (K m : ℝ) * Real.exp (- modalityMarginalEntropy PX m) =
            ∑ _ : Fin (K m), Real.exp (- modalityMarginalEntropy PX m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ k : Fin (K m), PX.real ((fun x ↦ x m) ⁻¹' B m k) := by
          refine Finset.sum_congr rfl fun k _ ↦ (hB_mass m k).symm
        _ = 1 := sum_partition_real_eq_one PX hB_meas hB_disj hB_cov m
    have hK_eq : (K m : ℝ) = Real.exp (modalityMarginalEntropy PX m) := by
      rwa [Real.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Real.exp_pos _).ne'] at hsum
    rw [hK_eq, Real.log_exp]
  rw [Finset.sum_congr rfl fun m _ ↦ hlog m, sum_balancedEntropy_eq_sum]

/-- **Lemma 6.3 (`lem:bias-var`, Effect of Entropy-Weighted Temperature)**:
under a measurable disjoint cell partition `B` satisfying
`exp (- H_m) ≤ PX.real ((fun x ↦ x m) ⁻¹' B m k)` with `1 ≤ K m`,
`∑_m log K_m ≤ ∑_m H̄ + γ² ΔH` for every `γ : ℝ`. -/
theorem effect_of_entropy_weighted_temperature {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) [IsProbabilityMeasure PX]
    {K : Fin M → ℕ} (hK : ∀ m, 1 ≤ K m)
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_meas : ∀ m k, MeasurableSet (B m k))
    (hB_disj : ∀ m, Pairwise (Function.onFun Disjoint (B m)))
    (hB_mass : ∀ m k,
      Real.exp (- modalityMarginalEntropy PX m) ≤ PX.real ((fun x ↦ x m) ⁻¹' B m k))
    (γ : ℝ) :
    ∑ m : Fin M, Real.log (K m : ℝ) ≤
      (∑ _ : Fin M, balancedEntropy PX) + γ ^ 2 * entropyImbalance PX := by
  have hle := sum_log_cellCount_le_balancedEntropy PX hK hB_meas hB_disj hB_mass
  have himb : 0 ≤ entropyImbalance PX := by
    rw [entropyImbalance_def]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnonneg : 0 ≤ γ ^ 2 * entropyImbalance PX := mul_nonneg (sq_nonneg γ) himb
  linarith

/-- Optimal tuning identity bound on a product query measure `PX`:
when `γ² = 1 / (M + ΔH)`, `γ² ΔH ≤ 1`. -/
theorem regularizedTemperature_optimal_tuning_bound_of_measure {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) {γ : ℝ}
    (hγ : γ ^ 2 = 1 / ((M : ℝ) + entropyImbalance PX)) :
    γ ^ 2 * entropyImbalance PX ≤ 1 := by
  have himb : 0 ≤ entropyImbalance PX := by
    rw [entropyImbalance_def]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact regularizedTemperature_optimal_tuning_bound himb hγ

/-- Optimal tuning corollary for cell counts: when `γ² = 1 / (M + ΔH)` and
`exp (- H_m) ≤ PX.real ((fun x ↦ x m) ⁻¹' B m k)` with `1 ≤ K m`,
`∑_m log K_m ≤ ∑_m H̄ + 1`. -/
theorem sum_log_cellCount_le_optimal_tuning {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) [IsProbabilityMeasure PX]
    {K : Fin M → ℕ} (hK : ∀ m, 1 ≤ K m)
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_meas : ∀ m k, MeasurableSet (B m k))
    (hB_disj : ∀ m, Pairwise (Function.onFun Disjoint (B m)))
    (hB_mass : ∀ m k,
      Real.exp (- modalityMarginalEntropy PX m) ≤ PX.real ((fun x ↦ x m) ⁻¹' B m k))
    {γ : ℝ} (hγ : γ ^ 2 = 1 / ((M : ℝ) + entropyImbalance PX)) :
    ∑ m : Fin M, Real.log (K m : ℝ) ≤ (∑ _ : Fin M, balancedEntropy PX) + 1 := by
  have heff := effect_of_entropy_weighted_temperature PX hK hB_meas hB_disj hB_mass γ
  have hopt := regularizedTemperature_optimal_tuning_bound_of_measure PX hγ
  linarith

/-- Exact cell-count normalization identity under the Gaussian cell-probability formula from the
proof of `lem:bias-var` (`sec/2_formatting.tex:347-349`, in nats): on a covering measurable disjoint
partition `B` with cell mass `exp (- H_m) * exp (- τ_m ^ 2)`, normalization yields
`∑_m log K_m = ∑_m H̄ + γ ^ 2 * ΔH + M * γ ^ 2 * ε` (with `+ τ_m ^ 2`, not `- τ_m ^ 2`). -/
theorem sum_log_cellCount_of_proof_cellProb {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) [IsProbabilityMeasure PX]
    {K : Fin M → ℕ} {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_meas : ∀ m k, MeasurableSet (B m k))
    (hB_disj : ∀ m, Pairwise (Function.onFun Disjoint (B m)))
    (hB_cov : ∀ m, (⋃ k, B m k) = Set.univ)
    (γ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hB_mass : ∀ m k,
      PX.real ((fun x ↦ x m) ⁻¹' B m k) =
        Real.exp (- modalityMarginalEntropy PX m) *
          Real.exp (- regularizedTemperature (modalityMarginalEntropy PX) γ ε m ^ 2)) :
    ∑ m : Fin M, Real.log (K m : ℝ) =
      (∑ _ : Fin M, balancedEntropy PX) + γ ^ 2 * entropyImbalance PX + (M : ℝ) * γ ^ 2 * ε := by
  have hlog : ∀ m : Fin M, Real.log (K m : ℝ) = modalityMarginalEntropy PX m +
      regularizedTemperature (modalityMarginalEntropy PX) γ ε m ^ 2 := by
    intro m
    have hsum : (K m : ℝ) * (Real.exp (- modalityMarginalEntropy PX m) *
        Real.exp (- regularizedTemperature (modalityMarginalEntropy PX) γ ε m ^ 2)) = 1 := by
      calc (K m : ℝ) * (Real.exp (- modalityMarginalEntropy PX m) *
            Real.exp (- regularizedTemperature (modalityMarginalEntropy PX) γ ε m ^ 2))
          = ∑ _ : Fin (K m), Real.exp (- modalityMarginalEntropy PX m) *
              Real.exp (- regularizedTemperature (modalityMarginalEntropy PX) γ ε m ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ k : Fin (K m), PX.real ((fun x ↦ x m) ⁻¹' B m k) :=
            Finset.sum_congr rfl fun k _ ↦ (hB_mass m k).symm
        _ = 1 := sum_partition_real_eq_one PX hB_meas hB_disj hB_cov m
    have hK_eq : (K m : ℝ) = Real.exp (modalityMarginalEntropy PX m +
        regularizedTemperature (modalityMarginalEntropy PX) γ ε m ^ 2) := by
      rwa [← Real.exp_add, ← neg_add, Real.exp_neg, ← div_eq_mul_inv,
        div_eq_one_iff_eq (Real.exp_pos _).ne'] at hsum
    rw [hK_eq, Real.log_exp]
  calc ∑ m : Fin M, Real.log (K m : ℝ)
      = ∑ m : Fin M, (modalityMarginalEntropy PX m +
          regularizedTemperature (modalityMarginalEntropy PX) γ ε m ^ 2) :=
        Finset.sum_congr rfl fun m _ ↦ hlog m
    _ = (∑ m : Fin M, modalityMarginalEntropy PX m) +
          ∑ m : Fin M, regularizedTemperature (modalityMarginalEntropy PX) γ ε m ^ 2 :=
        Finset.sum_add_distrib
    _ = (∑ _ : Fin M, balancedEntropy PX) +
          (γ ^ 2 * entropyImbalance PX + (M : ℝ) * γ ^ 2 * ε) := by
        rw [sum_balancedEntropy_eq_sum, sum_sq_regularizedTemperature_eq PX γ hε]
    _ = (∑ _ : Fin M, balancedEntropy PX) + γ ^ 2 * entropyImbalance PX +
          (M : ℝ) * γ ^ 2 * ε := by ring

end BiasVarianceTradeoff

/-! ### Step S1: Empirical entropy bounded differences and concentration -/

section EmpiricalEntropyConcentration

/-- Empirical Shannon entropy `H(p̂_x)` (in nats) of a nonempty sample `x : Fin n → α`. -/
@[expose] def empiricalShannonEntropy {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] (x : Fin n → α) : ℝ :=
  pmfShannonEntropyReal (ProbabilityTheory.empiricalPMF x)

/-- Definitional unfolding of `empiricalShannonEntropy`. -/
lemma empiricalShannonEntropy_def {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) :
    empiricalShannonEntropy x = pmfShannonEntropyReal (ProbabilityTheory.empiricalPMF x) := rfl

/-- Explicit finite-sum formula for `empiricalShannonEntropy`. -/
theorem empiricalShannonEntropy_eq_sum {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] (x : Fin n → α) :
    empiricalShannonEntropy x =
      ∑ a : α,
        Real.negMulLog (((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / (n : ℝ)) := by
  rw [empiricalShannonEntropy_def, pmfShannonEntropyReal_def]
  simp_rw [ProbabilityTheory.toReal_empiricalPMF_apply, ProbabilityTheory.empiricalDist_apply,
    ProbabilityTheory.empiricalCount_def]

private lemma hasDerivAt_negMulLog {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.negMulLog (-Real.log x - 1) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  have hmul : HasDerivAt (fun y : ℝ ↦ (-y) * Real.log y) ((-1) * Real.log x + (-x) * x⁻¹) x :=
    h1.mul h2
  have hval : (-1) * Real.log x + (-x) * x⁻¹ = -Real.log x - 1 := by
    rw [neg_mul, one_mul, neg_mul, mul_inv_cancel₀ hx, sub_eq_add_neg]
  rw [hval] at hmul
  exact hmul

private lemma abs_negMulLog_succ_div_sub_le {n k : ℕ} (hn : 0 < n) (hk : k + 1 ≤ n) :
    |Real.negMulLog (((k + 1 : ℕ) : ℝ) / (n : ℝ)) - Real.negMulLog ((k : ℝ) / (n : ℝ))| ≤
      (Real.log (n : ℝ) + 1) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1n
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.cast_zero, zero_add, Nat.cast_one, zero_div, Real.negMulLog_zero, sub_zero]
    rw [Real.negMulLog, one_div, Real.log_inv, neg_mul, mul_neg, neg_neg, inv_mul_eq_div,
      abs_of_nonneg (div_nonneg hlogn hnR.le)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnR.le
  · set a : ℝ := (k : ℝ) / (n : ℝ)
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / (n : ℝ)
    have ha_ge : 1 / (n : ℝ) ≤ a :=
      div_le_div_of_nonneg_right (by exact_mod_cast hkpos) hnR.le
    have hab : a ≤ b :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hnR.le
    have hb_le : b ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hk)
    have hdiff : b - a = 1 / (n : ℝ) := by
      dsimp [a, b]
      push_cast
      ring
    have hbound : ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt Real.negMulLog (-Real.log x - 1) (Set.Icc a b) x ∧
          ‖-Real.log x - 1‖ ≤ Real.log (n : ℝ) + 1 := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (div_pos zero_lt_one hnR) (le_trans ha_ge hx.1)
      have hx_le_one : x ≤ 1 := le_trans hx.2 hb_le
      refine ⟨(hasDerivAt_negMulLog hx_pos.ne').hasDerivWithinAt, ?_⟩
      rw [Real.norm_eq_abs, abs_le]
      have hlog_lo : -Real.log (n : ℝ) ≤ Real.log x := by
        have := Real.log_le_log (div_pos zero_lt_one hnR) (le_trans ha_ge hx.1)
        rwa [one_div, Real.log_inv] at this
      have hlog_hi : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx_le_one
      constructor <;> linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hbound x hx).1) (fun x hx ↦ (hbound x hx).2) (convex_Icc a b)
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_of_pos (div_pos zero_lt_one hnR)] at hmvt
    calc
      |Real.negMulLog b - Real.negMulLog a| ≤ (Real.log (n : ℝ) + 1) * (1 / (n : ℝ)) := hmvt
      _ = (Real.log (n : ℝ) + 1) / (n : ℝ) := by ring

private lemma empCount_update_eq_of_ne {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) (i : Fin n) {b a : α} (hax : a ≠ x i) (hab : a ≠ b) :
    (Finset.univ.filter fun j : Fin n ↦ Function.update x i b j = a).card =
      (Finset.univ.filter fun j : Fin n ↦ x j = a).card := by
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j = i
  · subst hj
    simp [Ne.symm hab, Ne.symm hax]
  · simp [Function.update_of_ne hj]

private lemma empCount_update_self_add_one {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) (i : Fin n) {b : α} (hb : b ≠ x i) :
    (Finset.univ.filter fun j : Fin n ↦ Function.update x i b j = x i).card + 1 =
      (Finset.univ.filter fun j : Fin n ↦ x j = x i).card := by
  have hset : (Finset.univ.filter fun j : Fin n ↦ x j = x i) =
      insert i (Finset.univ.filter fun j : Fin n ↦ Function.update x i b j = x i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ Function.update x i b j = x i) := by
    simp [hb]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private lemma empCount_update_new_eq {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) (i : Fin n) {b : α} (hb : b ≠ x i) :
    (Finset.univ.filter fun j : Fin n ↦ Function.update x i b j = b).card =
      (Finset.univ.filter fun j : Fin n ↦ x j = b).card + 1 := by
  have hset : (Finset.univ.filter fun j : Fin n ↦ Function.update x i b j = b) =
      insert i (Finset.univ.filter fun j : Fin n ↦ x j = b) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ x j = b) := by
    simp [Ne.symm hb]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Bounded-differences oscillation of empirical Shannon entropy: replacing a single sample `x i`
with `b` changes `empiricalShannonEntropy` by at most `2 (log n + 1) / n`. -/
theorem empiricalEntropy_bounded_differences {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] (x : Fin n → α) (i : Fin n) (b : α) :
    |empiricalShannonEntropy (Function.update x i b) - empiricalShannonEntropy x| ≤
      2 * (Real.log (n : ℝ) + 1) / (n : ℝ) := by
  have hn : 0 < n := NeZero.pos n
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  by_cases hb : b = x i
  · subst hb
    simp only [Function.update_eq_self, sub_self, abs_zero]
    positivity
  · set c : (Fin n → α) → α → ℕ :=
      fun y a ↦ (Finset.univ.filter fun j : Fin n ↦ y j = a).card
    rw [empiricalShannonEntropy_eq_sum, empiricalShannonEntropy_eq_sum, ← Finset.sum_sub_distrib]
    have hsplit :
        (∑ a : α,
          (Real.negMulLog ((c (Function.update x i b) a : ℝ) / (n : ℝ)) -
            Real.negMulLog ((c x a : ℝ) / (n : ℝ)))) =
        (Real.negMulLog ((c (Function.update x i b) (x i) : ℝ) / (n : ℝ)) -
          Real.negMulLog ((c x (x i) : ℝ) / (n : ℝ))) +
        (Real.negMulLog ((c (Function.update x i b) b : ℝ) / (n : ℝ)) -
          Real.negMulLog ((c x b : ℝ) / (n : ℝ))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x i))]
      have hb_mem : b ∈ Finset.univ.erase (x i) := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ hb_mem, ← add_assoc]
      have hrest :
          (∑ a ∈ (Finset.univ.erase (x i)).erase b,
            (Real.negMulLog ((c (Function.update x i b) a : ℝ) / (n : ℝ)) -
              Real.negMulLog ((c x a : ℝ) / (n : ℝ)))) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hab : a ≠ b := (Finset.mem_erase.mp ha).1
        have hax : a ≠ x i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        have hc_eq : c (Function.update x i b) a = c x a :=
          empCount_update_eq_of_ne x i hax hab
        simp [hc_eq]
      rw [hrest, add_zero]
    rw [hsplit]
    have hk1 : c (Function.update x i b) (x i) + 1 ≤ n := by
      have hle : c x (x i) ≤ n := by
        simpa [c] using Finset.card_filter_le Finset.univ (fun j : Fin n ↦ x j = x i)
      have heq := empCount_update_self_add_one x i hb
      dsimp [c] at hle heq ⊢
      omega
    have hk2 : c x b + 1 ≤ n := by
      have hle : c (Function.update x i b) b ≤ n := by
        simpa [c] using
          Finset.card_filter_le Finset.univ (fun j : Fin n ↦ Function.update x i b j = b)
      have heq := empCount_update_new_eq x i hb
      dsimp [c] at hle heq ⊢
      omega
    have hterm1 :
        |Real.negMulLog ((c (Function.update x i b) (x i) : ℝ) / (n : ℝ)) -
          Real.negMulLog ((c x (x i) : ℝ) / (n : ℝ))| ≤ (Real.log (n : ℝ) + 1) / (n : ℝ) := by
      have heq : c x (x i) = c (Function.update x i b) (x i) + 1 :=
        (empCount_update_self_add_one x i hb).symm
      rw [heq, abs_sub_comm]
      exact abs_negMulLog_succ_div_sub_le hn hk1
    have hterm2 :
        |Real.negMulLog ((c (Function.update x i b) b : ℝ) / (n : ℝ)) -
          Real.negMulLog ((c x b : ℝ) / (n : ℝ))| ≤ (Real.log (n : ℝ) + 1) / (n : ℝ) := by
      have heq : c (Function.update x i b) b = c x b + 1 := empCount_update_new_eq x i hb
      rw [heq]
      exact abs_negMulLog_succ_div_sub_le hn hk2
    calc
      |(Real.negMulLog ((c (Function.update x i b) (x i) : ℝ) / (n : ℝ)) -
          Real.negMulLog ((c x (x i) : ℝ) / (n : ℝ))) +
        (Real.negMulLog ((c (Function.update x i b) b : ℝ) / (n : ℝ)) -
          Real.negMulLog ((c x b : ℝ) / (n : ℝ)))| ≤
          |Real.negMulLog ((c (Function.update x i b) (x i) : ℝ) / (n : ℝ)) -
            Real.negMulLog ((c x (x i) : ℝ) / (n : ℝ))| +
          |Real.negMulLog ((c (Function.update x i b) b : ℝ) / (n : ℝ)) -
            Real.negMulLog ((c x b : ℝ) / (n : ℝ))| := abs_add_le _ _
      _ ≤ (Real.log (n : ℝ) + 1) / (n : ℝ) + (Real.log (n : ℝ) + 1) / (n : ℝ) :=
        add_le_add hterm1 hterm2
      _ = 2 * (Real.log (n : ℝ) + 1) / (n : ℝ) := by ring

/-- Empirical Shannon entropy is measurable on a finite alphabet with measurable singletons. -/
theorem empiricalEntropy_measurable {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    Measurable (empiricalShannonEntropy (n := n) (α := α)) :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

/-- Centered empirical Shannon entropy has sub-Gaussian moment-generating function with
variance proxy `n * ((log n + 1) / n)²` under i.i.d. product sampling. -/
theorem empiricalEntropy_hasSubgaussianMGF {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] :
    HasSubgaussianMGF
      (fun x : Fin n → α ↦
        empiricalShannonEntropy x -
          ∫ y, empiricalShannonEntropy y ∂Measure.pi (fun _ : Fin n ↦ P))
      ((n : ℝ≥0) * ((2 * (Real.log (n : ℝ) + 1) / (n : ℝ)).toNNReal / 2) ^ 2)
      (Measure.pi fun _ : Fin n ↦ P) :=
  TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin (fun _ : Fin n ↦ P)
    empiricalShannonEntropy empiricalEntropy_measurable
    (2 * (Real.log (n : ℝ) + 1) / (n : ℝ)) empiricalEntropy_bounded_differences

/-- Two-sided McDiarmid exponential concentration bound for empirical Shannon entropy around its
expectation under i.i.d. sampling from `P`. -/
theorem empiricalEntropy_concentration {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α |
          t ≤ |empiricalShannonEntropy x -
            ∫ y, empiricalShannonEntropy y ∂Measure.pi (fun _ : Fin n ↦ P)|} ≤
      2 * Real.exp (-(t ^ 2 * (n : ℝ)) / (2 * (Real.log (n : ℝ) + 1) ^ 2)) := by
  have hn : 0 < n := NeZero.pos n
  set μ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  set c : ℝ := 2 * (Real.log (n : ℝ) + 1) / (n : ℝ)
  set v : ℝ≥0 := (n : ℝ≥0) * (c.toNNReal / 2) ^ 2
  set Z : (Fin n → α) → ℝ :=
    fun x ↦ empiricalShannonEntropy x - ∫ y, empiricalShannonEntropy y ∂μ
  have hsg : HasSubgaussianMGF Z v μ := empiricalEntropy_hasSubgaussianMGF P
  have hright : μ.real {x | t ≤ Z x} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := hsg.measure_ge_le ht
  have hleft : μ.real {x | t ≤ -Z x} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := hsg.neg.measure_ge_le ht
  have hsub : {x | t ≤ |Z x|} ⊆ {x | t ≤ Z x} ∪ {x | t ≤ -Z x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_abs.mp hx with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hexp_eq :
      -t ^ 2 / (2 * (v : ℝ)) = -(t ^ 2 * (n : ℝ)) / (2 * (Real.log (n : ℝ) + 1) ^ 2) := by
    dsimp [v, c]
    rw [max_eq_left (by positivity), NNReal.coe_natCast]
    field_simp
  calc
    μ.real {x | t ≤ |Z x|} ≤ μ.real ({x | t ≤ Z x} ∪ {x | t ≤ -Z x}) := measureReal_mono hsub
    _ ≤ μ.real {x | t ≤ Z x} + μ.real {x | t ≤ -Z x} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) + Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
      add_le_add hright hleft
    _ = 2 * Real.exp (-(t ^ 2 * (n : ℝ)) / (2 * (Real.log (n : ℝ) + 1) ^ 2)) := by
      rw [hexp_eq, ← two_mul]

/-- Two-sided finite-sample exponential concentration of empirical Shannon entropy around the
population Shannon entropy `pmfShannonEntropyReal p`, combining McDiarmid concentration around the
expectation with the Miller–Madow finite-sample bias bound. -/
theorem empiricalEntropy_population_concentration {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] {t : ℝ}, 0 ≤ t →
      (Measure.pi fun _ : Fin n ↦ p.toMeasure).real
          {x : Fin n → α |
            t + (|((p.support.ncard : ℝ) - 1)| / (2 * (n : ℝ)) + C / (n : ℝ) ^ 2) ≤
              |empiricalShannonEntropy x - pmfShannonEntropyReal p|} ≤
        2 * Real.exp (-(t ^ 2 * (n : ℝ)) / (2 * (Real.log (n : ℝ) + 1) ^ 2)) := by
  let P : Measure (ℕ → α) := Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
  obtain ⟨C, hC_nn, hC⟩ :=
    InformationTheory.exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub (P := P) p
  refine ⟨C, hC_nn, fun n _ t ht ↦ ?_⟩
  let Z : Fin n → (ℕ → α) → α := fun k ω ↦ ω k.val
  have hindep : iIndepFun Z P :=
    (ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : α) ↦ x)
      (fun _ ↦ measurable_id)).precomp Fin.val_injective
  have hZ : ∀ k : Fin n, HasLaw (Z k) p.toMeasure P := fun k ↦
    { aemeasurable := (measurable_pi_apply k.val).aemeasurable
      map_eq := Measure.infinitePi_map_eval _ k.val }
  have hbias := hC n Z hindep hZ
  have hmap :
      P.map (fun ω (k : Fin n) ↦ ω k.val) = Measure.pi (fun _ : Fin n ↦ p.toMeasure) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hZ_meas : AEMeasurable (fun (ω : ℕ → α) (k : Fin n) ↦ ω k.val) P :=
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val).aemeasurable
  have hint_eq :
      ∫ x : Fin n → α, empiricalShannonEntropy x ∂(Measure.pi fun _ : Fin n ↦ p.toMeasure) =
        ∫ ω : ℕ → α,
          pmfShannonEntropyReal (ProbabilityTheory.empiricalPMF fun k ↦ Z k ω) ∂P := by
    rw [← hmap,
      integral_map hZ_meas (empiricalEntropy_measurable (n := n) (α := α)).aestronglyMeasurable]
    simp_rw [empiricalShannonEntropy_def]
    rfl
  rw [← hint_eq] at hbias
  set μ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ p.toMeasure
  set E : ℝ := ∫ y : Fin n → α, empiricalShannonEntropy y ∂μ
  have hE_diff :
      |E - pmfShannonEntropyReal p| ≤
        |((p.support.ncard : ℝ) - 1)| / (2 * (n : ℝ)) + C / (n : ℝ) ^ 2 := by
    have hsplit : E - pmfShannonEntropyReal p =
        (E - (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))) -
          ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)) := by ring
    have hdiv_abs :
        |((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ))| =
          |((p.support.ncard : ℝ) - 1)| / (2 * (n : ℝ)) := by
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))]
    calc
      |E - pmfShannonEntropyReal p|
          ≤ |E - (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))| +
              |((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ))| := by
            rw [hsplit]; exact abs_sub _ _
      _ ≤ C / (n : ℝ) ^ 2 + |((p.support.ncard : ℝ) - 1)| / (2 * (n : ℝ)) := by
            rw [hdiv_abs]; exact add_le_add hbias le_rfl
      _ = |((p.support.ncard : ℝ) - 1)| / (2 * (n : ℝ)) + C / (n : ℝ) ^ 2 := add_comm _ _
  have hsub :
      {x : Fin n → α |
          t + (|((p.support.ncard : ℝ) - 1)| / (2 * (n : ℝ)) + C / (n : ℝ) ^ 2) ≤
            |empiricalShannonEntropy x - pmfShannonEntropyReal p|} ⊆
        {x : Fin n → α | t ≤ |empiricalShannonEntropy x - E|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have htri :
        |empiricalShannonEntropy x - pmfShannonEntropyReal p| ≤
          |empiricalShannonEntropy x - E| + |E - pmfShannonEntropyReal p| :=
      abs_sub_le (empiricalShannonEntropy x) E (pmfShannonEntropyReal p)
    linarith
  exact (measureReal_mono hsub).trans (empiricalEntropy_concentration p.toMeasure ht)

end EmpiricalEntropyConcentration

/-! ### Steps S2–S4: Perturbation bounds and three-way distortion decomposition -/

section PerturbationAndDecomposition

private lemma abs_sum_sub_sum_le {M : ℕ} {H Hhat : Fin M → ℝ} {εH : ℝ}
    (hdiff : ∀ j, |Hhat j - H j| ≤ εH) :
    |(∑ j : Fin M, Hhat j) - (∑ j : Fin M, H j)| ≤ (M : ℝ) * εH := by
  calc
    |(∑ j : Fin M, Hhat j) - (∑ j : Fin M, H j)| = |∑ j : Fin M, (Hhat j - H j)| := by
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ j : Fin M, |Hhat j - H j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin M, εH := Finset.sum_le_sum fun j _ ↦ hdiff j
    _ = (M : ℝ) * εH := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Step S2 (weight perturbation): if `|Ĥ_m - H_m| ≤ ε_H` for every modality `m` with
`M ε_H < ∑_j H_j`, then the normalised simplex weights satisfy
`|Ĥ_m / ∑_j Ĥ_j - H_m / ∑_j H_j| ≤ 2 M ε_H / ∑_j H_j`. -/
theorem simplex_weight_perturbation {M : ℕ} {H Hhat : Fin M → ℝ} {εH : ℝ}
    (hHhat_nn : ∀ m, 0 ≤ Hhat m)
    (hdiff : ∀ m, |Hhat m - H m| ≤ εH) (hεS : (M : ℝ) * εH < ∑ j : Fin M, H j) (m : Fin M) :
    |Hhat m / (∑ j : Fin M, Hhat j) - H m / (∑ j : Fin M, H j)| ≤
      2 * (M : ℝ) * εH / (∑ j : Fin M, H j) := by
  set S : ℝ := ∑ j : Fin M, H j
  set Shat : ℝ := ∑ j : Fin M, Hhat j
  have hεH : 0 ≤ εH := le_trans (abs_nonneg _) (hdiff m)
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast m.pos
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := by linarith
  have hS_pos : 0 < S := lt_of_le_of_lt (mul_nonneg hM_nn hεH) hεS
  have hsum_diff : |Shat - S| ≤ (M : ℝ) * εH := abs_sum_sub_sum_le hdiff
  have hShat_pos : 0 < Shat := by
    have hlo : S - (M : ℝ) * εH ≤ Shat := by
      linarith [(abs_le.mp hsum_diff).1]
    linarith
  have hw_nn : 0 ≤ Hhat m / Shat := div_nonneg (hHhat_nn m) hShat_pos.le
  have hw_le_one : Hhat m / Shat ≤ 1 :=
    (div_le_one hShat_pos).mpr (Finset.single_le_sum (fun j _ ↦ hHhat_nn j) (Finset.mem_univ m))
  have hid : Hhat m / Shat - H m / S =
      ((Hhat m - H m) + (Hhat m / Shat) * (S - Shat)) / S := by
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hShat0 : Shat ≠ 0 := hShat_pos.ne'
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hS_pos]
  refine div_le_div_of_nonneg_right ?_ hS_pos.le
  calc
    |(Hhat m - H m) + (Hhat m / Shat) * (S - Shat)| ≤
        |Hhat m - H m| + |(Hhat m / Shat) * (S - Shat)| := abs_add_le _ _
    _ = |Hhat m - H m| + (Hhat m / Shat) * |S - Shat| := by
      rw [abs_mul, abs_of_nonneg hw_nn]
    _ ≤ εH + 1 * ((M : ℝ) * εH) := by
      refine add_le_add (hdiff m) ?_
      have hsum_diff' : |S - Shat| ≤ (M : ℝ) * εH := by rwa [abs_sub_comm]
      exact mul_le_mul hw_le_one hsum_diff' (abs_nonneg _) zero_le_one
    _ = (1 + (M : ℝ)) * εH := by ring
    _ ≤ 2 * (M : ℝ) * εH := by
      nlinarith

/-- Step S2 (bit allocation stability): the ceiling-rounded empirical bit allocation deviates from
the ideal fractional allocation `(H_m / ∑_j H_j) R` by at most `1 + |R| (2 M ε_H / ∑_j H_j)`. -/
theorem bitAllocation_perturbation {M : ℕ} {H Hhat : Fin M → ℝ} {εH : ℝ}
    (hHhat_nn : ∀ m, 0 ≤ Hhat m)
    (hdiff : ∀ m, |Hhat m - H m| ≤ εH) (hεS : (M : ℝ) * εH < ∑ j : Fin M, H j)
    (R : ℝ) (m : Fin M) :
    |(entropyBitAllocation Hhat R m : ℝ) - (H m / (∑ j : Fin M, H j)) * R| ≤
      1 + |R| * (2 * (M : ℝ) * εH / (∑ j : Fin M, H j)) := by
  set S : ℝ := ∑ j : Fin M, H j
  set Shat : ℝ := ∑ j : Fin M, Hhat j
  have hceil : |(entropyBitAllocation Hhat R m : ℝ) - (Hhat m / Shat) * R| ≤ 1 := by
    rw [entropyBitAllocation_def, abs_le]
    constructor
    · linarith [Int.le_ceil ((Hhat m / Shat) * R)]
    · linarith [Int.ceil_lt_add_one ((Hhat m / Shat) * R)]
  have hw := simplex_weight_perturbation hHhat_nn hdiff hεS m
  calc
    |(entropyBitAllocation Hhat R m : ℝ) - (H m / S) * R| ≤
        |(entropyBitAllocation Hhat R m : ℝ) - (Hhat m / Shat) * R| +
          |(Hhat m / Shat) * R - (H m / S) * R| := abs_sub_le _ _ _
    _ = |(entropyBitAllocation Hhat R m : ℝ) - (Hhat m / Shat) * R| +
          |R| * |Hhat m / Shat - H m / S| := by
      rw [← sub_mul, abs_mul, mul_comm _ (|R|)]
    _ ≤ 1 + |R| * (2 * (M : ℝ) * εH / S) :=
      add_le_add hceil (mul_le_mul_of_nonneg_left hw (abs_nonneg R))

private lemma adaptiveTemperature_ge_sqrt_bound {M : ℕ} {H Hhat : Fin M → ℝ} {hmin εH : ℝ}
    (hhmin : 0 < hmin) (hH_ge : ∀ j, hmin ≤ H j) (hHhat_ge : ∀ j, hmin ≤ Hhat j)
    (hdiff : ∀ j, |Hhat j - H j| ≤ εH) (m : Fin M) :
    Real.sqrt (hmin / ((∑ j : Fin M, H j) + (M : ℝ) * εH)) ≤ adaptiveTemperature H m ∧
      Real.sqrt (hmin / ((∑ j : Fin M, H j) + (M : ℝ) * εH)) ≤ adaptiveTemperature Hhat m := by
  set S : ℝ := ∑ j : Fin M, H j
  set Shat : ℝ := ∑ j : Fin M, Hhat j
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast m.pos
  have hεH : 0 ≤ εH := le_trans (abs_nonneg _) (hdiff m)
  have hS_ge : (M : ℝ) * hmin ≤ S := by
    calc
      (M : ℝ) * hmin = ∑ _ : Fin M, hmin := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ S := Finset.sum_le_sum fun j _ ↦ hH_ge j
  have hShat_ge : (M : ℝ) * hmin ≤ Shat := by
    calc
      (M : ℝ) * hmin = ∑ _ : Fin M, hmin := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Shat := Finset.sum_le_sum fun j _ ↦ hHhat_ge j
  have hS_pos : 0 < S := lt_of_lt_of_le (mul_pos hM_pos hhmin) hS_ge
  have hShat_pos : 0 < Shat := lt_of_lt_of_le (mul_pos hM_pos hhmin) hShat_ge
  have hsum_diff : |Shat - S| ≤ (M : ℝ) * εH := abs_sum_sub_sum_le hdiff
  have hShat_le : Shat ≤ S + (M : ℝ) * εH := by linarith [(abs_le.mp hsum_diff).2]
  have hH_le_S : H m ≤ S :=
    Finset.single_le_sum (fun j _ ↦ le_trans hhmin.le (hH_ge j)) (Finset.mem_univ m)
  have hHhat_le_Shat : Hhat m ≤ Shat :=
    Finset.single_le_sum (fun j _ ↦ le_trans hhmin.le (hHhat_ge j)) (Finset.mem_univ m)
  have h1 : hmin / (S + (M : ℝ) * εH) = ((M : ℝ) * hmin) / ((M : ℝ) * (S + (M : ℝ) * εH)) :=
    (mul_div_mul_left hmin (S + (M : ℝ) * εH) hM_pos.ne').symm
  rw [adaptiveTemperature_def, adaptiveTemperature_def]
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · rw [h1]
    exact div_le_div₀ hS_pos.le hS_ge (mul_pos hM_pos (lt_of_lt_of_le hhmin (hH_ge m)))
      (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg hH_le_S (mul_nonneg hM_pos.le hεH))
        hM_pos.le)
  · rw [h1]
    exact div_le_div₀ hShat_pos.le hShat_ge (mul_pos hM_pos (lt_of_lt_of_le hhmin (hHhat_ge m)))
      (mul_le_mul_of_nonneg_left (le_trans hHhat_le_Shat hShat_le) hM_pos.le)

/-- Step S3 (adaptive temperature perturbation): when all marginal entropies are bounded below by
`h_min > 0` and `|Ĥ_j - H_j| ≤ ε_H`, the Blahut–Arimoto fixed-point temperatures satisfy an
explicit `O(ε_H)` Lipschitz bound. -/
theorem adaptiveTemperature_lipschitz {M : ℕ} {H Hhat : Fin M → ℝ} {hmin εH : ℝ}
    (hhmin : 0 < hmin) (hH_ge : ∀ j, hmin ≤ H j) (hHhat_ge : ∀ j, hmin ≤ Hhat j)
    (hdiff : ∀ j, |Hhat j - H j| ≤ εH) (m : Fin M) :
    |adaptiveTemperature Hhat m - adaptiveTemperature H m| ≤
      ((∑ j : Fin M, H j) * εH) /
        ((M : ℝ) * hmin ^ 2 * Real.sqrt (hmin / ((∑ j : Fin M, H j) + (M : ℝ) * εH))) := by
  set S : ℝ := ∑ j : Fin M, H j
  set Shat : ℝ := ∑ j : Fin M, Hhat j
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast m.pos
  have hεH : 0 ≤ εH := le_trans (abs_nonneg _) (hdiff m)
  have hS_ge : (M : ℝ) * hmin ≤ S := by
    calc
      (M : ℝ) * hmin = ∑ _ : Fin M, hmin := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ S := Finset.sum_le_sum fun j _ ↦ hH_ge j
  have hS_pos : 0 < S := lt_of_lt_of_le (mul_pos hM_pos hhmin) hS_ge
  have hsum_diff : |Shat - S| ≤ (M : ℝ) * εH := abs_sum_sub_sum_le hdiff
  set a : ℝ := Shat / ((M : ℝ) * Hhat m)
  set b : ℝ := S / ((M : ℝ) * H m)
  have hHm_pos : 0 < H m := lt_of_lt_of_le hhmin (hH_ge m)
  have hHhatm_pos : 0 < Hhat m := lt_of_lt_of_le hhmin (hHhat_ge m)
  have hdenom_pos : 0 < S + (M : ℝ) * εH :=
    add_pos_of_pos_of_nonneg hS_pos (mul_nonneg hM_pos.le hεH)
  have hab_diff : |a - b| ≤ (2 * S * εH) / ((M : ℝ) * hmin ^ 2) := by
    have hid : a - b = ((Shat - S) * H m + S * (H m - Hhat m)) / ((M : ℝ) * Hhat m * H m) := by
      dsimp [a, b]
      have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
      have hHm0 : H m ≠ 0 := hHm_pos.ne'
      have hHhatm0 : Hhat m ≠ 0 := hHhatm_pos.ne'
      field_simp
      ring
    have hden_pos : 0 < (M : ℝ) * Hhat m * H m := mul_pos (mul_pos hM_pos hHhatm_pos) hHm_pos
    rw [hid, abs_div, abs_of_pos hden_pos]
    have hnum : |(Shat - S) * H m + S * (H m - Hhat m)| ≤
        ((M : ℝ) * εH) * H m + S * εH := by
      calc
        |(Shat - S) * H m + S * (H m - Hhat m)| ≤
            |(Shat - S) * H m| + |S * (H m - Hhat m)| := abs_add_le _ _
        _ = |Shat - S| * H m + S * |H m - Hhat m| := by
          rw [abs_mul, abs_mul, abs_of_pos hHm_pos, abs_of_pos hS_pos]
        _ ≤ ((M : ℝ) * εH) * H m + S * εH := by
          rw [abs_sub_comm (H m) (Hhat m)]
          exact add_le_add (mul_le_mul_of_nonneg_right hsum_diff hHm_pos.le)
            (mul_le_mul_of_nonneg_left (hdiff m) hS_pos.le)
    have hterm1 :
        (((M : ℝ) * εH) * H m) / ((M : ℝ) * Hhat m * H m) ≤ S * εH / ((M : ℝ) * hmin ^ 2) := by
      have hcancel : (((M : ℝ) * εH) * H m) / ((M : ℝ) * Hhat m * H m) = εH / Hhat m := by
        have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
        have hHm0 : H m ≠ 0 := hHm_pos.ne'
        have hHhatm0 : Hhat m ≠ 0 := hHhatm_pos.ne'
        field_simp
      rw [hcancel]
      calc
        εH / Hhat m ≤ εH / hmin := div_le_div_of_nonneg_left hεH hhmin (hHhat_ge m)
        _ = ((M : ℝ) * hmin) * εH / ((M : ℝ) * hmin ^ 2) := by
          have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
          have hh0 : hmin ≠ 0 := hhmin.ne'
          field_simp
        _ ≤ S * εH / ((M : ℝ) * hmin ^ 2) := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hS_ge hεH) (by positivity)
    have hterm2 : (S * εH) / ((M : ℝ) * Hhat m * H m) ≤ S * εH / ((M : ℝ) * hmin ^ 2) := by
      refine div_le_div_of_nonneg_left (mul_nonneg hS_pos.le hεH) (by positivity) ?_
      have hsq : (M : ℝ) * hmin ^ 2 = (M : ℝ) * hmin * hmin := by ring
      rw [hsq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hHhat_ge m) hM_pos.le) (hH_ge m) hhmin.le
        (mul_nonneg hM_pos.le hHhatm_pos.le)
    calc
      |(Shat - S) * H m + S * (H m - Hhat m)| / ((M : ℝ) * Hhat m * H m) ≤
          (((M : ℝ) * εH) * H m + S * εH) / ((M : ℝ) * Hhat m * H m) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
      _ = (((M : ℝ) * εH) * H m) / ((M : ℝ) * Hhat m * H m) +
            (S * εH) / ((M : ℝ) * Hhat m * H m) := add_div _ _ _
      _ ≤ S * εH / ((M : ℝ) * hmin ^ 2) + S * εH / ((M : ℝ) * hmin ^ 2) :=
        add_le_add hterm1 hterm2
      _ = (2 * S * εH) / ((M : ℝ) * hmin ^ 2) := by ring
  set r₀ : ℝ := Real.sqrt (hmin / (S + (M : ℝ) * εH))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos hhmin hdenom_pos)
  obtain ⟨hb_r, ha_r⟩ := adaptiveTemperature_ge_sqrt_bound hhmin hH_ge hHhat_ge hdiff m
  rw [adaptiveTemperature_def] at ha_r hb_r
  have hsqrt_sum_ge : 2 * r₀ ≤ Real.sqrt a + Real.sqrt b := by linarith
  have hsqrt_sum_pos : 0 < Real.sqrt a + Real.sqrt b := lt_of_lt_of_le (by positivity) hsqrt_sum_ge
  have ha_nn : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun j _ ↦ le_trans hhmin.le (hHhat_ge j))
    (mul_nonneg hM_pos.le hHhatm_pos.le)
  have hb_nn : 0 ≤ b := div_nonneg hS_pos.le (mul_nonneg hM_pos.le hHm_pos.le)
  have hsqrt_id : Real.sqrt a - Real.sqrt b = (a - b) / (Real.sqrt a + Real.sqrt b) := by
    rw [eq_div_iff hsqrt_sum_pos.ne']
    nlinarith [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
  rw [adaptiveTemperature_def, adaptiveTemperature_def]
  change |Real.sqrt a - Real.sqrt b| ≤ (S * εH) / ((M : ℝ) * hmin ^ 2 * r₀)
  rw [hsqrt_id, abs_div, abs_of_pos hsqrt_sum_pos]
  calc
    |a - b| / (Real.sqrt a + Real.sqrt b) ≤
        ((2 * S * εH) / ((M : ℝ) * hmin ^ 2)) / (2 * r₀) :=
      div_le_div₀ (by positivity) hab_diff (by positivity) hsqrt_sum_ge
    _ = (S * εH) / ((M : ℝ) * hmin ^ 2 * r₀) := by
      have hr0 : r₀ ≠ 0 := hr₀_pos.ne'
      field_simp

/-- Step S3 instantiated on empirical Shannon entropies `empiricalShannonEntropy` versus the
population marginal entropies `modalityMarginalEntropy PX`. -/
theorem empiricalEntropy_adaptiveTemperature_lipschitz {M n : ℕ} [NeZero n]
    {𝒳 : Fin M → Type*} [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    [∀ m, DecidableEq (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) (S : Fin n → ∀ m, 𝒳 m) {hmin εH : ℝ} (hhmin : 0 < hmin)
    (hH_ge : ∀ m, hmin ≤ modalityMarginalEntropy PX m)
    (hHhat_ge : ∀ m, hmin ≤ empiricalShannonEntropy (fun i ↦ S i m))
    (hdiff : ∀ m,
      |empiricalShannonEntropy (fun i ↦ S i m) - modalityMarginalEntropy PX m| ≤ εH)
    (m : Fin M) :
    |adaptiveTemperature (fun m' ↦ empiricalShannonEntropy (fun i ↦ S i m')) m -
        adaptiveTemperature (modalityMarginalEntropy PX) m| ≤
      ((∑ j : Fin M, modalityMarginalEntropy PX j) * εH) /
        ((M : ℝ) * hmin ^ 2 *
          Real.sqrt (hmin / ((∑ j : Fin M, modalityMarginalEntropy PX j) + (M : ℝ) * εH))) :=
  adaptiveTemperature_lipschitz hhmin hH_ge hHhat_ge hdiff m

/-- Gibbs–Boltzmann softmax document distribution induced by `adaptiveDecoderScore`:
`q_k(τ) = exp(⟨c, E(Y^(k))⟩ / τ_{m(k)}) / Z`. -/
@[expose] def softmaxScoreDist {M N d : ℕ} (E : Fin N → (Fin d → ℝ))
    (modOf : Fin N → Fin M) (τ : Fin M → ℝ) (c : Fin d → ℝ) : Fin N → ℝ :=
  (Finset.univ : Finset (Fin N)).softmax (adaptiveDecoderScore E modOf τ c)

/-- Softmax score weights are everywhere nonnegative. -/
theorem softmaxScoreDist_nonneg {M N d : ℕ} (E : Fin N → (Fin d → ℝ))
    (modOf : Fin N → Fin M) (τ : Fin M → ℝ) (c : Fin d → ℝ) (k : Fin N) :
    0 ≤ softmaxScoreDist E modOf τ c k :=
  Finset.softmax_nonneg Finset.univ (adaptiveDecoderScore E modOf τ c) k

/-- Softmax score weights are everywhere strictly positive on a nonempty corpus (`[NeZero N]`). -/
theorem softmaxScoreDist_pos {M N d : ℕ} [NeZero N] (E : Fin N → (Fin d → ℝ))
    (modOf : Fin N → Fin M) (τ : Fin M → ℝ) (c : Fin d → ℝ) (k : Fin N) :
    0 < softmaxScoreDist E modOf τ c k :=
  Finset.softmax_pos Finset.univ_nonempty (adaptiveDecoderScore E modOf τ c) k

/-- Softmax score weights sum to `1` over the corpus `Fin N`. -/
@[simp]
theorem sum_softmaxScoreDist {M N d : ℕ} [NeZero N] (E : Fin N → (Fin d → ℝ))
    (modOf : Fin N → Fin M) (τ : Fin M → ℝ) (c : Fin d → ℝ) :
    ∑ k : Fin N, softmaxScoreDist E modOf τ c k = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (adaptiveDecoderScore E modOf τ c)

/-- Softmax score weights form a probability simplex weight on `Finset.univ : Finset (Fin N)`. -/
theorem isSimplexWeightOn_softmaxScoreDist {M N d : ℕ} [NeZero N] (E : Fin N → (Fin d → ℝ))
    (modOf : Fin N → Fin M) (τ : Fin M → ℝ) (c : Fin d → ℝ) :
    (Finset.univ : Finset (Fin N)).IsSimplexWeightOn (softmaxScoreDist E modOf τ c) :=
  Finset.isSimplexWeightOn_softmax Finset.univ_nonempty (adaptiveDecoderScore E modOf τ c)

/-- Coordinatewise score perturbation bound under temperature drift:
when `|⟨c, E k⟩| ≤ B`, `τmin ≤ τ₁ m`, `τmin ≤ τ₂ m`, and `|τ₂ m - τ₁ m| ≤ ετ`,
`|score₂ k - score₁ k| ≤ (B / τmin²) * ετ`. -/
theorem adaptiveDecoderScore_sub_le {M N d : ℕ} (E : Fin N → (Fin d → ℝ))
    (modOf : Fin N → Fin M) {τ₁ τ₂ : Fin M → ℝ} (c : Fin d → ℝ) (k : Fin N)
    {B τmin ετ : ℝ} (hdot : |∑ i : Fin d, c i * E k i| ≤ B) (hτmin : 0 < τmin)
    (hτ_ge : ∀ m, τmin ≤ τ₁ m ∧ τmin ≤ τ₂ m) (hτ_diff : ∀ m, |τ₂ m - τ₁ m| ≤ ετ) :
    |adaptiveDecoderScore E modOf τ₂ c k - adaptiveDecoderScore E modOf τ₁ c k| ≤
      (B / τmin ^ 2) * ετ := by
  set m : Fin M := modOf k
  set s : ℝ := ∑ i : Fin d, c i * E k i
  have hτ₁ : τmin ≤ τ₁ m := (hτ_ge m).1
  have hτ₂ : τmin ≤ τ₂ m := (hτ_ge m).2
  have hτ₁_pos : 0 < τ₁ m := lt_of_lt_of_le hτmin hτ₁
  have hτ₂_pos : 0 < τ₂ m := lt_of_lt_of_le hτmin hτ₂
  have hid : adaptiveDecoderScore E modOf τ₂ c k - adaptiveDecoderScore E modOf τ₁ c k =
      s * (τ₁ m - τ₂ m) / (τ₂ m * τ₁ m) := by
    change s / τ₂ m - s / τ₁ m = s * (τ₁ m - τ₂ m) / (τ₂ m * τ₁ m)
    have h1 : τ₁ m ≠ 0 := hτ₁_pos.ne'
    have h2 : τ₂ m ≠ 0 := hτ₂_pos.ne'
    field_simp
  rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hτ₂_pos hτ₁_pos)]
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) hdot
  have hετ_nn : 0 ≤ ετ := le_trans (abs_nonneg _) (hτ_diff m)
  have hnum : |s| * |τ₁ m - τ₂ m| ≤ B * ετ := by
    rw [abs_sub_comm]
    exact mul_le_mul hdot (hτ_diff m) (abs_nonneg _) hB_nn
  have hden : τmin ^ 2 ≤ τ₂ m * τ₁ m := by
    rw [sq]
    exact mul_le_mul hτ₂ hτ₁ hτmin.le hτ₂_pos.le
  calc
    |s| * |τ₁ m - τ₂ m| / (τ₂ m * τ₁ m) ≤ (B * ετ) / (τmin ^ 2) :=
      div_le_div₀ (mul_nonneg hB_nn hετ_nn) hnum (sq_pos_of_pos hτmin) hden
    _ = (B / τmin ^ 2) * ετ := by ring

/-- Softmax distribution Lipschitz stability in temperature via `Finset.lipschitzWith_softmax`:
`|q_k(τ₂) - q_k(τ₁)| ≤ (B / (2 τmin²)) * ετ`. -/
theorem softmaxScoreDist_lipschitz_in_temperature {M N d : ℕ}
    (E : Fin N → (Fin d → ℝ)) (modOf : Fin N → Fin M) {τ₁ τ₂ : Fin M → ℝ}
    (c : Fin d → ℝ) (k : Fin N) {B τmin ετ : ℝ}
    (hdot : ∀ j : Fin N, |∑ i : Fin d, c i * E j i| ≤ B)
    (hB : 0 ≤ B) (hτmin : 0 < τmin)
    (hτ_ge : ∀ m, τmin ≤ τ₁ m ∧ τmin ≤ τ₂ m) (hτ_diff : ∀ m, |τ₂ m - τ₁ m| ≤ ετ) :
    |softmaxScoreDist E modOf τ₂ c k - softmaxScoreDist E modOf τ₁ c k| ≤
      (B / (2 * τmin ^ 2)) * ετ := by
  have hετ : 0 ≤ ετ := le_trans (abs_nonneg _) (hτ_diff (modOf k))
  have hbound_nn : 0 ≤ (B / τmin ^ 2) * ετ := mul_nonneg (div_nonneg hB (sq_nonneg _)) hετ
  set s₁ : Fin N → ℝ := adaptiveDecoderScore E modOf τ₁ c
  set s₂ : Fin N → ℝ := adaptiveDecoderScore E modOf τ₂ c
  have hdist : dist s₂ s₁ ≤ (B / τmin ^ 2) * ετ := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hbound_nn]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact adaptiveDecoderScore_sub_le E modOf c j (hdot j) hτmin hτ_ge hτ_diff
  calc
    |softmaxScoreDist E modOf τ₂ c k - softmaxScoreDist E modOf τ₁ c k| =
        dist (softmaxScoreDist E modOf τ₂ c k) (softmaxScoreDist E modOf τ₁ c k) :=
      (Real.dist_eq _ _).symm
    _ ≤ dist (softmaxScoreDist E modOf τ₂ c) (softmaxScoreDist E modOf τ₁ c) :=
      dist_le_pi_dist _ _ k
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist s₂ s₁ := Finset.lipschitzWith_softmax.dist_le_mul s₂ s₁
    _ ≤ (1 / 2 : ℝ) * ((B / τmin ^ 2) * ετ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hdist (by norm_num)
    _ = (B / (2 * τmin ^ 2)) * ετ := by ring

/-- Softmax distribution stability under empirical entropy estimation error, combining
`softmaxScoreDist_lipschitz_in_temperature` with `adaptiveTemperature_lipschitz`. -/
theorem softmaxScoreDist_lipschitz_of_empiricalEntropy {M N d n : ℕ} [NeZero n]
    {𝒳 : Fin M → Type*} [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)]
    [∀ m, DecidableEq (𝒳 m)]
    (PX : Measure (∀ m, 𝒳 m)) (S : Fin n → ∀ m, 𝒳 m)
    (E : Fin N → (Fin d → ℝ)) (modOf : Fin N → Fin M) (c : Fin d → ℝ) (k : Fin N)
    {B hmin εH : ℝ} (hdot : ∀ j : Fin N, |∑ i : Fin d, c i * E j i| ≤ B)
    (hB : 0 ≤ B) (hhmin : 0 < hmin)
    (hH_ge : ∀ m, hmin ≤ modalityMarginalEntropy PX m)
    (hHhat_ge : ∀ m, hmin ≤ empiricalShannonEntropy (fun i ↦ S i m))
    (hdiff : ∀ m,
      |empiricalShannonEntropy (fun i ↦ S i m) - modalityMarginalEntropy PX m| ≤ εH) :
    |softmaxScoreDist E modOf
        (adaptiveTemperature (fun m' ↦ empiricalShannonEntropy (fun i ↦ S i m'))) c k -
      softmaxScoreDist E modOf (adaptiveTemperature (modalityMarginalEntropy PX)) c k| ≤
      (B * (∑ j : Fin M, modalityMarginalEntropy PX j) *
          ((∑ j : Fin M, modalityMarginalEntropy PX j) + (M : ℝ) * εH) * εH) /
        (2 * (M : ℝ) * hmin ^ 3 *
          Real.sqrt (hmin / ((∑ j : Fin M, modalityMarginalEntropy PX j) + (M : ℝ) * εH))) := by
  set H : Fin M → ℝ := modalityMarginalEntropy PX
  set Hhat : Fin M → ℝ := fun m' ↦ empiricalShannonEntropy (fun i ↦ S i m')
  set SumH : ℝ := ∑ j : Fin M, H j
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (modOf k).pos
  have hεH : 0 ≤ εH := le_trans (abs_nonneg _) (hdiff (modOf k))
  have hS_ge : (M : ℝ) * hmin ≤ SumH := by
    calc
      (M : ℝ) * hmin = ∑ _ : Fin M, hmin := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ SumH := Finset.sum_le_sum fun j _ ↦ hH_ge j
  have hS_pos : 0 < SumH := lt_of_lt_of_le (mul_pos hM_pos hhmin) hS_ge
  have hdenom_pos : 0 < SumH + (M : ℝ) * εH :=
    add_pos_of_pos_of_nonneg hS_pos (mul_nonneg hM_pos.le hεH)
  set r₀ : ℝ := Real.sqrt (hmin / (SumH + (M : ℝ) * εH))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos hhmin hdenom_pos)
  set ετ : ℝ := (SumH * εH) / ((M : ℝ) * hmin ^ 2 * r₀)
  have hτ_ge : ∀ m, r₀ ≤ adaptiveTemperature H m ∧ r₀ ≤ adaptiveTemperature Hhat m :=
    fun m ↦ adaptiveTemperature_ge_sqrt_bound hhmin hH_ge hHhat_ge hdiff m
  have hτ_diff : ∀ m, |adaptiveTemperature Hhat m - adaptiveTemperature H m| ≤ ετ :=
    fun m ↦ empiricalEntropy_adaptiveTemperature_lipschitz PX S hhmin hH_ge hHhat_ge hdiff m
  have hsoft :=
    softmaxScoreDist_lipschitz_in_temperature E modOf c k hdot hB hr₀_pos hτ_ge hτ_diff
  have hr₀_sq : r₀ ^ 2 = hmin / (SumH + (M : ℝ) * εH) := Real.sq_sqrt (div_pos hhmin hdenom_pos).le
  have hrhs_eq :
      (B / (2 * r₀ ^ 2)) * ετ =
        (B * SumH * (SumH + (M : ℝ) * εH) * εH) / (2 * (M : ℝ) * hmin ^ 3 * r₀) := by
    dsimp [ετ]
    rw [hr₀_sq]
    have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hh0 : hmin ≠ 0 := hhmin.ne'
    have hr0 : r₀ ≠ 0 := hr₀_pos.ne'
    have hd0 : SumH + (M : ℝ) * εH ≠ 0 := hdenom_pos.ne'
    field_simp
  exact hsoft.trans_eq hrhs_eq

/-- Under a score separation margin strictly exceeding `2 (B / τmin²) ετ`, temperature
perturbations of size `≤ ετ` leave the discrete ranking permutation `adaptiveRankingDecoder`
invariant. -/
theorem adaptiveRankingDecoder_eq_of_temperature_margin {M N d : ℕ}
    (E : Fin N → (Fin d → ℝ)) (modOf : Fin N → Fin M) {τ₁ τ₂ : Fin M → ℝ}
    (c : Fin d → ℝ) {B τmin ετ : ℝ}
    (hdot : ∀ k : Fin N, |∑ i : Fin d, c i * E k i| ≤ B) (hτmin : 0 < τmin)
    (hτ_ge : ∀ m, τmin ≤ τ₁ m ∧ τmin ≤ τ₂ m) (hτ_diff : ∀ m, |τ₂ m - τ₁ m| ≤ ετ)
    (hgap : ∀ j k : Fin N, j ≠ k →
      2 * (B / τmin ^ 2 * ετ) <
        |adaptiveDecoderScore E modOf τ₁ c j - adaptiveDecoderScore E modOf τ₁ c k|) :
    adaptiveRankingDecoder E modOf τ₂ c = adaptiveRankingDecoder E modOf τ₁ c :=
  scoreRankingPerm_eq_of_margin hgap fun k ↦
    adaptiveDecoderScore_sub_le E modOf c k (hdot k) hτmin hτ_ge hτ_diff

private lemma pmf_sum_toReal_eq_one {C : Type*} [Fintype C] (p : PMF C) :
    ∑ c : C, (p c).toReal = 1 := by
  have hsum : ∑ c : C, p c = 1 := by
    have ht := p.tsum_coe
    rwa [tsum_fintype] at ht
  rw [← ENNReal.toReal_sum fun c _ ↦ p.apply_ne_top c, hsum, ENNReal.toReal_one]

private lemma integrable_retrievalExpectedDistortion_integrand {𝒳 : Type*} [MeasurableSpace 𝒳]
    {N : ℕ} {C : Type*} [Fintype C] (P : Measure (𝒳 × Fin N)) [IsFiniteMeasure P]
    {f : 𝒳 → PMF C} (hf : ∀ c : C, Measurable (fun x : 𝒳 ↦ (f x c).toReal))
    (g : C → Equiv.Perm (Fin N)) :
    Integrable (fun z : 𝒳 × Fin N ↦
      ∑ c : C, (f z.1 c).toReal * rankingDistortion (g c) z.2) P := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun z ↦ ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact Finset.measurable_sum Finset.univ fun c _ ↦
      ((hf c).comp measurable_fst).mul (Measurable.of_discrete.comp measurable_snd)
  · have hnn : 0 ≤ ∑ c : C, (f z.1 c).toReal * rankingDistortion (g c) z.2 :=
      Finset.sum_nonneg fun c _ ↦
        mul_nonneg ENNReal.toReal_nonneg (rankingDistortion_nonneg (g c) z.2)
    have hle : ∑ c : C, (f z.1 c).toReal * rankingDistortion (g c) z.2 ≤ 1 := by
      calc
        ∑ c : C, (f z.1 c).toReal * rankingDistortion (g c) z.2 ≤
            ∑ c : C, (f z.1 c).toReal * 1 :=
          Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (rankingDistortion_le_one (g c) z.2) ENNReal.toReal_nonneg
        _ = 1 := by simp only [mul_one, pmf_sum_toReal_eq_one]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle

private lemma encoder_tv_pointwise_le_one {C : Type*} [Fintype C] (p q : PMF C) :
    (1 / 2 : ℝ) * ∑ c : C, |(p c).toReal - (q c).toReal| ≤ 1 := by
  have hsum : ∑ c : C, |(p c).toReal - (q c).toReal| ≤
      ∑ c : C, ((p c).toReal + (q c).toReal) :=
    Finset.sum_le_sum fun c _ ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
        abs_sub (p c).toReal (q c).toReal
  rw [Finset.sum_add_distrib, pmf_sum_toReal_eq_one, pmf_sum_toReal_eq_one] at hsum
  linarith

private lemma integrable_encoder_tv {𝒳 : Type*} [MeasurableSpace 𝒳] {N : ℕ} {C : Type*}
    [Fintype C] (P : Measure (𝒳 × Fin N)) [IsFiniteMeasure P] {f₁ f₂ : 𝒳 → PMF C}
    (hf₁ : ∀ c : C, Measurable (fun x : 𝒳 ↦ (f₁ x c).toReal))
    (hf₂ : ∀ c : C, Measurable (fun x : 𝒳 ↦ (f₂ x c).toReal)) :
    Integrable (fun z : 𝒳 × Fin N ↦
      (1 / 2 : ℝ) * ∑ c : C, |(f₂ z.1 c).toReal - (f₁ z.1 c).toReal|) P := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun z ↦ ?_)
  · refine Measurable.aestronglyMeasurable ?_
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun c _ ↦ ?_)
    exact continuous_abs.measurable.comp (((hf₂ c).comp measurable_fst).sub
      ((hf₁ c).comp measurable_fst))
  · have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ c : C, |(f₂ z.1 c).toReal - (f₁ z.1 c).toReal| :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact encoder_tv_pointwise_le_one (f₂ z.1) (f₁ z.1)

private lemma abs_sum_pmf_sub_mul_le {C : Type*} [Fintype C] (p q : PMF C)
    {d : C → ℝ} (hd0 : ∀ c, 0 ≤ d c) (hd1 : ∀ c, d c ≤ 1) :
    |∑ c : C, ((p c).toReal - (q c).toReal) * d c| ≤
      (1 / 2 : ℝ) * ∑ c : C, |(p c).toReal - (q c).toReal| := by
  set a : C → ℝ := fun c ↦ (p c).toReal - (q c).toReal
  have ha_sum : ∑ c : C, a c = 0 := by
    simp only [a, Finset.sum_sub_distrib, pmf_sum_toReal_eq_one, sub_self]
  have hpos_neg : ∑ c : C, max (a c) 0 = ∑ c : C, max (-a c) 0 := by
    have hdiff : ∑ c : C, (max (a c) 0 - max (-a c) 0) = 0 := by
      calc
        ∑ c : C, (max (a c) 0 - max (-a c) 0) = ∑ c : C, a c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rcases le_total (a c) 0 with h | h <;> simp [h]
        _ = 0 := ha_sum
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
    exact hdiff
  have hpos_eq : ∑ c : C, max (a c) 0 = (1 / 2 : ℝ) * ∑ c : C, |a c| := by
    have habs : ∀ c : C, |a c| = max (a c) 0 + max (-a c) 0 := fun c ↦ by
      rcases le_total (a c) 0 with h | h <;> simp [h]
    simp_rw [habs, Finset.sum_add_distrib, ← hpos_neg]
    ring
  have hneg_eq : ∑ c : C, max (-a c) 0 = (1 / 2 : ℝ) * ∑ c : C, |a c| := by
    rw [← hpos_neg, hpos_eq]
  rw [abs_le]
  constructor
  · have hneg_le : ∑ c : C, (-a c) * d c ≤ ∑ c : C, max (-a c) 0 := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rcases le_total (-a c) 0 with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg h (hd0 c)).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_right h (hd1 c)).trans (le_max_left _ _)
    have hsum_neg : -∑ c : C, a c * d c = ∑ c : C, (-a c) * d c := by
      rw [← Finset.sum_neg_distrib]
      simp_rw [neg_mul]
    linarith [hneg_le.trans_eq hneg_eq]
  · have hpos_le : ∑ c : C, a c * d c ≤ ∑ c : C, max (a c) 0 := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rcases le_total (a c) 0 with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg h (hd0 c)).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_right h (hd1 c)).trans (le_max_left _ _)
    exact hpos_le.trans_eq hpos_eq

/-- Expected ranking distortion difference under an encoder change is bounded by the expected
total-variation distance between the two randomised encoders. -/
theorem retrievalExpectedDistortion_sub_le_encoder_tv {𝒳 : Type*} [MeasurableSpace 𝒳]
    {N : ℕ} {C : Type*} [Fintype C] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {f₁ f₂ : 𝒳 → PMF C}
    (hf₁ : ∀ c : C, Measurable (fun x : 𝒳 ↦ (f₁ x c).toReal))
    (hf₂ : ∀ c : C, Measurable (fun x : 𝒳 ↦ (f₂ x c).toReal))
    (g : C → Equiv.Perm (Fin N)) :
    |retrievalExpectedDistortion P f₂ g - retrievalExpectedDistortion P f₁ g| ≤
      ∫ z : 𝒳 × Fin N,
        (1 / 2 : ℝ) * ∑ c : C, |(f₂ z.1 c).toReal - (f₁ z.1 c).toReal| ∂P := by
  have hint₁ := integrable_retrievalExpectedDistortion_integrand P hf₁ g
  have hint₂ := integrable_retrievalExpectedDistortion_integrand P hf₂ g
  have htv_int := integrable_encoder_tv P hf₁ hf₂
  rw [retrievalExpectedDistortion_def, retrievalExpectedDistortion_def,
    ← integral_sub hint₂ hint₁]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono (hint₂.sub hint₁).abs htv_int fun z ↦ ?_
  dsimp only
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  exact abs_sum_pmf_sub_mul_le (f₂ z.1) (f₁ z.1)
    (fun c ↦ rankingDistortion_nonneg (g c) z.2)
    (fun c ↦ rankingDistortion_le_one (g c) z.2)

/-- Expected ranking distortion difference between two encoders agreeing on a measurable query set
`A : Set 𝒳` is bounded by the disagreement probability `P.real (Prod.fst ⁻¹' Aᶜ)`. -/
theorem retrievalExpectedDistortion_sub_le_of_agree_on {𝒳 : Type*} [MeasurableSpace 𝒳]
    {N : ℕ} {C : Type*} [Fintype C] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {f₁ f₂ : 𝒳 → PMF C}
    (hf₁ : ∀ c : C, Measurable (fun x : 𝒳 ↦ (f₁ x c).toReal))
    (hf₂ : ∀ c : C, Measurable (fun x : 𝒳 ↦ (f₂ x c).toReal))
    (g : C → Equiv.Perm (Fin N))
    {A : Set 𝒳} (hA_meas : MeasurableSet A) (hagree : ∀ x ∈ A, f₁ x = f₂ x) :
    |retrievalExpectedDistortion P f₂ g - retrievalExpectedDistortion P f₁ g| ≤
      P.real (Prod.fst ⁻¹' Aᶜ) := by
  have htv := retrievalExpectedDistortion_sub_le_encoder_tv P hf₁ hf₂ g
  have hS_meas : MeasurableSet (Prod.fst ⁻¹' Aᶜ : Set (𝒳 × Fin N)) :=
    hA_meas.compl.preimage measurable_fst
  have htv_int := integrable_encoder_tv P hf₁ hf₂
  have hind_int :
      Integrable ((Prod.fst ⁻¹' Aᶜ : Set (𝒳 × Fin N)).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hmono :
      ∫ z : 𝒳 × Fin N,
          (1 / 2 : ℝ) * ∑ c : C, |(f₂ z.1 c).toReal - (f₁ z.1 c).toReal| ∂P ≤
        ∫ z : 𝒳 × Fin N,
          (Prod.fst ⁻¹' Aᶜ : Set (𝒳 × Fin N)).indicator (fun _ ↦ (1 : ℝ)) z ∂P := by
    refine integral_mono htv_int hind_int fun z ↦ ?_
    by_cases hz : z.1 ∈ A
    · have heq : f₁ z.1 = f₂ z.1 := hagree z.1 hz
      rw [Set.indicator_of_notMem (by simp [hz]), heq]
      simp
    · rw [Set.indicator_of_mem (by simp [hz])]
      exact encoder_tv_pointwise_le_one (f₂ z.1) (f₁ z.1)
  have hind_eq :
      ∫ z : 𝒳 × Fin N,
          (Prod.fst ⁻¹' Aᶜ : Set (𝒳 × Fin N)).indicator (fun _ ↦ (1 : ℝ)) z ∂P =
        P.real (Prod.fst ⁻¹' Aᶜ) := by
    change ∫ z : 𝒳 × Fin N, (Prod.fst ⁻¹' Aᶜ : Set (𝒳 × Fin N)).indicator 1 z ∂P = _
    rw [integral_indicator_one hS_meas, Measure.real]
  exact htv.trans (hmono.trans_eq hind_eq)

/-- Expected ranking distortion difference between two decoders agreeing on a codebook set
`G : Set C` is bounded by the expected encoder probability mass outside `G`. -/
theorem retrievalExpectedDistortion_sub_le_decoder_agree {𝒳 : Type*} [MeasurableSpace 𝒳]
    {N : ℕ} {C : Type*} [Fintype C] (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    (f : 𝒳 → PMF C) (hf : ∀ c : C, Measurable (fun x : 𝒳 ↦ (f x c).toReal))
    {g₁ g₂ : C → Equiv.Perm (Fin N)} {G : Set C} [DecidablePred (· ∈ G)]
    (hagree : ∀ c ∈ G, g₁ c = g₂ c) :
    |retrievalExpectedDistortion P f g₂ - retrievalExpectedDistortion P f g₁| ≤
      ∫ z : 𝒳 × Fin N, ∑ c : C, (if c ∈ G then 0 else (f z.1 c).toReal) ∂P := by
  have hint₁ := integrable_retrievalExpectedDistortion_integrand P hf g₁
  have hint₂ := integrable_retrievalExpectedDistortion_integrand P hf g₂
  have hbad_int :
      Integrable (fun z : 𝒳 × Fin N ↦
        ∑ c : C, (if c ∈ G then 0 else (f z.1 c).toReal)) P := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun z ↦ ?_)
    · refine Measurable.aestronglyMeasurable ?_
      refine Finset.measurable_sum Finset.univ fun c _ ↦ ?_
      by_cases hc : c ∈ G
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        exact (hf c).comp measurable_fst
    · have hnn : 0 ≤ ∑ c : C, (if c ∈ G then 0 else (f z.1 c).toReal) :=
        Finset.sum_nonneg fun c _ ↦ by
          split_ifs
          · exact le_rfl
          · exact ENNReal.toReal_nonneg
      have hle : ∑ c : C, (if c ∈ G then 0 else (f z.1 c).toReal) ≤ 1 := by
        calc
          ∑ c : C, (if c ∈ G then 0 else (f z.1 c).toReal) ≤ ∑ c : C, (f z.1 c).toReal :=
            Finset.sum_le_sum fun c _ ↦ by
              split_ifs
              · exact ENNReal.toReal_nonneg
              · exact le_rfl
          _ = 1 := pmf_sum_toReal_eq_one (f z.1)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
  rw [retrievalExpectedDistortion_def, retrievalExpectedDistortion_def,
    ← integral_sub hint₂ hint₁]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono (hint₂.sub hint₁).abs hbad_int fun z ↦ ?_
  dsimp only
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ c : C, ((f z.1 c).toReal * rankingDistortion (g₂ c) z.2 -
        (f z.1 c).toReal * rankingDistortion (g₁ c) z.2)| ≤
        ∑ c : C, |(f z.1 c).toReal * rankingDistortion (g₂ c) z.2 -
          (f z.1 c).toReal * rankingDistortion (g₁ c) z.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : C, (if c ∈ G then 0 else (f z.1 c).toReal) := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hc : c ∈ G
      · simp [hc, hagree c hc]
      · simp only [hc, ↓reduceIte]
        have h01_2 := rankingDistortion_nonneg (g₂ c) z.2
        have h11_2 := rankingDistortion_le_one (g₂ c) z.2
        have h01_1 := rankingDistortion_nonneg (g₁ c) z.2
        have h11_1 := rankingDistortion_le_one (g₁ c) z.2
        have hd_le : |rankingDistortion (g₂ c) z.2 - rankingDistortion (g₁ c) z.2| ≤ 1 :=
          abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hd_le

/-- Step S4 (telescopic distortion decomposition): excess expected ranking distortion over four
staged encoder–decoder pairs splits into bit-allocation drift, quantiser cell-shift drift, and
adaptive-temperature drift. -/
theorem expectedDistortion_three_way_decomposition {𝒳 : Type*} [MeasurableSpace 𝒳]
    {N : ℕ} {C₀ C₁ C₂ C₃ : Type*}
    [Fintype C₀] [Fintype C₁] [Fintype C₂] [Fintype C₃]
    (P : Measure (𝒳 × Fin N))
    (f_ideal : 𝒳 → PMF C₀) (g_ideal : C₀ → Equiv.Perm (Fin N))
    (f_alloc : 𝒳 → PMF C₁) (g_alloc : C₁ → Equiv.Perm (Fin N))
    (f_quant : 𝒳 → PMF C₂) (g_quant : C₂ → Equiv.Perm (Fin N))
    (f_final : 𝒳 → PMF C₃) (g_final : C₃ → Equiv.Perm (Fin N)) :
    retrievalExpectedDistortion P f_final g_final - retrievalExpectedDistortion P f_ideal g_ideal =
      (retrievalExpectedDistortion P f_alloc g_alloc -
          retrievalExpectedDistortion P f_ideal g_ideal) +
        (retrievalExpectedDistortion P f_quant g_quant -
          retrievalExpectedDistortion P f_alloc g_alloc) +
        (retrievalExpectedDistortion P f_final g_final -
          retrievalExpectedDistortion P f_quant g_quant) := by
  ring

/-- Triangle-inequality upper bound accompanying `expectedDistortion_three_way_decomposition`. -/
theorem abs_retrievalExpectedDistortion_sub_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {N : ℕ} {C₀ C₁ C₂ C₃ : Type*}
    [Fintype C₀] [Fintype C₁] [Fintype C₂] [Fintype C₃]
    (P : Measure (𝒳 × Fin N))
    (f_ideal : 𝒳 → PMF C₀) (g_ideal : C₀ → Equiv.Perm (Fin N))
    (f_alloc : 𝒳 → PMF C₁) (g_alloc : C₁ → Equiv.Perm (Fin N))
    (f_quant : 𝒳 → PMF C₂) (g_quant : C₂ → Equiv.Perm (Fin N))
    (f_final : 𝒳 → PMF C₃) (g_final : C₃ → Equiv.Perm (Fin N)) :
    |retrievalExpectedDistortion P f_final g_final -
      retrievalExpectedDistortion P f_ideal g_ideal| ≤
      |retrievalExpectedDistortion P f_alloc g_alloc -
          retrievalExpectedDistortion P f_ideal g_ideal| +
        |retrievalExpectedDistortion P f_quant g_quant -
          retrievalExpectedDistortion P f_alloc g_alloc| +
        |retrievalExpectedDistortion P f_final g_final -
          retrievalExpectedDistortion P f_quant g_quant| := by
  rw [expectedDistortion_three_way_decomposition P f_ideal g_ideal f_alloc g_alloc f_quant g_quant
    f_final g_final]
  exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

/-- Full Step S4 perturbation bound on `retrievalExpectedDistortion`: combines bit-allocation
drift (`≤ ε_alloc`), cell-shift disagreement probability `P.real (Prod.fst ⁻¹' Aᶜ)`, and the
off-margin probability mass outside `G : Finset C₁` under `adaptiveRankingDecoder`. -/
theorem abs_expectedDistortion_sub_le {𝒳 : Type*} [MeasurableSpace 𝒳] {M N d : ℕ}
    {C₀ C₁ : Type*} [Fintype C₀] [Fintype C₁] [DecidableEq C₁]
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    (f_ideal : 𝒳 → PMF C₀) (g_ideal : C₀ → Equiv.Perm (Fin N))
    (f_alloc f_quant : 𝒳 → PMF C₁)
    (codeVec : C₁ → (Fin d → ℝ)) (E : Fin N → (Fin d → ℝ)) (modOf : Fin N → Fin M)
    (τ_ideal τ_hat : Fin M → ℝ) {ε_alloc B τmin ετ : ℝ}
    (hf_alloc : ∀ c : C₁, Measurable (fun x : 𝒳 ↦ (f_alloc x c).toReal))
    (hf_quant : ∀ c : C₁, Measurable (fun x : 𝒳 ↦ (f_quant x c).toReal))
    (h_alloc : |retrievalExpectedDistortion P f_alloc
        (adaptiveRankingDecoder E modOf τ_ideal ∘ codeVec) -
      retrievalExpectedDistortion P f_ideal g_ideal| ≤ ε_alloc)
    {A : Set 𝒳} (hA_meas : MeasurableSet A) (h_agree : ∀ x ∈ A, f_alloc x = f_quant x)
    (G : Finset C₁) (hτmin : 0 < τmin)
    (hτ_ge : ∀ m, τmin ≤ τ_ideal m ∧ τmin ≤ τ_hat m)
    (hτ_diff : ∀ m, |τ_hat m - τ_ideal m| ≤ ετ)
    (hdot : ∀ c ∈ G, ∀ k : Fin N, |∑ i : Fin d, codeVec c i * E k i| ≤ B)
    (hgap : ∀ c ∈ G, ∀ j k : Fin N, j ≠ k →
      2 * (B / τmin ^ 2 * ετ) <
        |adaptiveDecoderScore E modOf τ_ideal (codeVec c) j -
          adaptiveDecoderScore E modOf τ_ideal (codeVec c) k|) :
    |retrievalExpectedDistortion P f_quant (adaptiveRankingDecoder E modOf τ_hat ∘ codeVec) -
        retrievalExpectedDistortion P f_ideal g_ideal| ≤
      ε_alloc + P.real (Prod.fst ⁻¹' Aᶜ) +
        ∫ z : 𝒳 × Fin N, ∑ c : C₁, (if c ∈ G then 0 else (f_quant z.1 c).toReal) ∂P := by
  let g_ideal_tau : C₁ → Equiv.Perm (Fin N) := adaptiveRankingDecoder E modOf τ_ideal ∘ codeVec
  let g_hat_tau : C₁ → Equiv.Perm (Fin N) := adaptiveRankingDecoder E modOf τ_hat ∘ codeVec
  have htri := abs_retrievalExpectedDistortion_sub_le P f_ideal g_ideal f_alloc g_ideal_tau
    f_quant g_ideal_tau f_quant g_hat_tau
  have hquant :
      |retrievalExpectedDistortion P f_quant g_ideal_tau -
          retrievalExpectedDistortion P f_alloc g_ideal_tau| ≤
        P.real (Prod.fst ⁻¹' Aᶜ) :=
    retrievalExpectedDistortion_sub_le_of_agree_on P hf_alloc hf_quant g_ideal_tau hA_meas h_agree
  have hdec_agree : ∀ c ∈ (G : Set C₁), g_ideal_tau c = g_hat_tau c := by
    intro c hc
    have hcG : c ∈ G := Finset.mem_coe.mp hc
    exact (adaptiveRankingDecoder_eq_of_temperature_margin E modOf (codeVec c)
      (hdot c hcG) hτmin hτ_ge hτ_diff (hgap c hcG)).symm
  let _ : DecidablePred (· ∈ (G : Set C₁)) := fun c ↦ inferInstanceAs (Decidable (c ∈ G))
  have htemp :=
    retrievalExpectedDistortion_sub_le_decoder_agree P f_quant hf_quant hdec_agree
  simp only [Finset.mem_coe] at htemp
  linarith

end PerturbationAndDecomposition

end Papers.arxiv_2509_11054

end
