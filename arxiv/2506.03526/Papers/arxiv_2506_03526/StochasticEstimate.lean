module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2506_03526.SpectralFilter

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Stochastic Error Estimate and Optimal Regularization Parameter (Section 5)

This module completes the formalization of Section 5 of Cen, Zhang, and Zhong, *A randomized
progressive iterative regularization method for data fitting problems* (`arXiv:2506.03526`),
building on `TikhonovTransform` and `SpectralFilter`:

1. **Main stochastic error estimates (`Theorem \ref{Th-sto-1}`)**:
   `stochastic_error_estimate` (explicit `n`-independent bound for `1 < α`),
   `stochastic_error_estimate_iid` (i.i.d. specialization via `iIndepFun`), and
   `stochastic_error_estimate_of_pos_alpha` (existential bound across all `0 < α`).
2. **Remark 5.1 (unnormalized and normalized MSE, optimal parameter balance)**:
   `remark_unnormalized_mse_bound`, `remark_normalized_mse_bound`,
   `optimalRegParamBalance_pow`, and `remark_optimalRegParam_mse_bound`.
3. **Intended-domain witness (`exists_nontrivial_stochasticEstimate_witness`)**:
   instantiates `stochastic_error_estimate_iid` on `Fin 2 → Bool` with genuine i.i.d. Rademacher
   noise, nonzero bias `eps`, `Q = diag(1, 1/4)`, and `lam = 1 / 4`.

## Main declarations

- `Papers.arxiv_2506_03526.stochastic_error_estimate`
- `Papers.arxiv_2506_03526.stochastic_error_estimate_iid`
- `Papers.arxiv_2506_03526.stochastic_error_estimate_of_pos_alpha`
- `Papers.arxiv_2506_03526.remark_unnormalized_mse_bound`
- `Papers.arxiv_2506_03526.remark_normalized_mse_bound`
- `Papers.arxiv_2506_03526.optimalRegParamBalance_pow`
- `Papers.arxiv_2506_03526.remark_optimalRegParam_mse_bound`
- `Papers.arxiv_2506_03526.exists_nontrivial_stochasticEstimate_witness`

## Source correspondence

- `2025_data_fitting_01.tex`, Section 5 (`Theorem \ref{Th-sto-1}`, lines 451–541;
  `Remark`, lines 543–553, eqs. `(546)`, `(550)`, `(552)`).

## Formalization Notes

- `Assumption \ref{ass-1}` omits `0 < α`; `stochastic_error_estimate_of_pos_alpha` adds `0 < α`
  (`stochastic_error_estimate` adds `1 < α` for the explicit `n`-independent constant), and all
  MSE bounds use the full `m`-dimensional bias sum `euclidNormSq eps`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_03526

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ComplexOrder Matrix

/-! ### 1. Main stochastic error estimates (`1 < α` and general `0 < α`) -/

section MainEstimates

/-- Explicit mean-squared prediction error bound under polynomial spectral decay with `1 < α`
and zero-mean uncorrelated noise `noise : Ω → m → ℝ` in `L²(μ)` with `𝔼[(noise i)^2] ≤ σSq`:
for all `0 < lam ≤ C`,
`𝔼[‖Q *ᵥ (pHat - pBar)‖₂²] ≤ 2 * lam * ‖pBar‖₂² + 4 * C_tot * ((σSq + ‖eps‖₂²) / lam ^ (1 / α))`,
where `C_tot = C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1))`. -/
theorem stochastic_error_estimate {Ω m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Q : Matrix m n ℝ) {C α : ℝ} (hAssump : SpectralDecayAssumption Q C α) (hα : 1 < α)
    (pBar : n → ℝ) (eps : m → ℝ) (noise : Ω → m → ℝ) (σSq : ℝ) (hσ : 0 ≤ σSq)
    (hmem : ∀ i : m, MemLp (fun ω ↦ noise ω i) 2 μ)
    (hvar : ∀ i : m, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ σSq)
    (huncorr : ∀ i j : m, i ≠ j → ∫ ω, noise ω i * noise ω j ∂μ = 0)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ C) :
    let C_tot := C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1))
    ∫ ω, euclidNormSq
        (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) ∂μ ≤
      2 * lam * euclidNormSq pBar +
        4 * C_tot * ((σSq + euclidNormSq eps) / lam ^ (1 / α)) := by
  intro C_tot
  have hfilter := spectralFilterSum_le_rpow Q hAssump hα hlam hlam1
  have hbound := integral_euclidNormSq_tikhonov_sub_le_of_filter Q pBar eps noise σSq hσ hmem hvar
    huncorr hlam hfilter
  refine hbound.trans_eq ?_
  rw [Real.rpow_neg hlam.le]
  ring

/-- Specialization of `stochastic_error_estimate` to independent zero-mean noise variables
`iIndepFun (fun i ω ↦ noise ω i) μ`. -/
theorem stochastic_error_estimate_iid {Ω m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Q : Matrix m n ℝ) {C α : ℝ} (hAssump : SpectralDecayAssumption Q C α) (hα : 1 < α)
    (pBar : n → ℝ) (eps : m → ℝ) (noise : Ω → m → ℝ) (σSq : ℝ) (hσ : 0 ≤ σSq)
    (hindep : iIndepFun (fun i ω ↦ noise ω i) μ)
    (hmeas : ∀ i : m, Measurable (fun ω ↦ noise ω i))
    (hmean : ∀ i : m, ∫ ω, noise ω i ∂μ = 0)
    (hmem : ∀ i : m, MemLp (fun ω ↦ noise ω i) 2 μ)
    (hvar : ∀ i : m, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ σSq)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ C) :
    let C_tot := C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1))
    ∫ ω, euclidNormSq
        (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) ∂μ ≤
      2 * lam * euclidNormSq pBar +
        4 * C_tot * ((σSq + euclidNormSq eps) / lam ^ (1 / α)) := by
  have huncorr : ∀ i j : m, i ≠ j → ∫ ω, noise ω i * noise ω j ∂μ = 0 := by
    intro i j hij
    have hind := hindep.indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral (hmeas i).aestronglyMeasurable
      (hmeas j).aestronglyMeasurable, hmean i, hmean j, mul_zero]
  exact stochastic_error_estimate Q hAssump hα pBar eps noise σSq hσ hmem hvar huncorr hlam hlam1

/-- Existential stochastic error estimate across all `α > 0`: under
`SpectralDecayAssumption Q C α` with `0 < α`, there exist constants `lam₀ > 0` and `C' > 0`
(independent of `pBar`, `eps`, `noise`, `σSq`, and `lam`) such that for all `0 < lam ≤ lam₀` and
zero-mean uncorrelated `L²` noise with coordinate variances `≤ σSq`,
`𝔼[‖Q *ᵥ (pHat - pBar)‖₂²] ≤ C' * lam * ‖pBar‖₂² + C' * ((σSq + ‖eps‖₂²) / lam ^ (1 / α))`.
-/
theorem stochastic_error_estimate_of_pos_alpha {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℝ) {C α : ℝ} (hAssump : SpectralDecayAssumption Q C α)
    (hα : 0 < α) :
    ∃ lam₀ > 0, ∃ C' > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (pBar : n → ℝ) (eps : m → ℝ) (noise : Ω → m → ℝ) (σSq : ℝ), 0 ≤ σSq →
        (∀ i : m, MemLp (fun ω ↦ noise ω i) 2 μ) →
        (∀ i : m, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ σSq) →
        (∀ i j : m, i ≠ j → ∫ ω, noise ω i * noise ω j ∂μ = 0) →
        ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
          ∫ ω, euclidNormSq
              (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) ∂μ ≤
            C' * lam * euclidNormSq pBar + C' * ((σSq + euclidNormSq eps) / lam ^ (1 / α)) := by
  rcases (spectralDecayAssumption_def Q C α).mp hAssump with ⟨hC, hdecay⟩
  by_cases hα1 : 1 < α
  · let C_tot : ℝ := C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1))
    let C' : ℝ := max 2 (4 * C_tot)
    refine ⟨C, hC, C', by positivity, fun {Ω} _ {μ} _ pBar eps noise σSq hσ hmem hvar
        huncorr {lam} hlam hlamC ↦ ?_⟩
    have hest := stochastic_error_estimate Q hAssump hα1 pBar eps noise σSq hσ hmem hvar huncorr
      hlam hlamC
    have hpb : 0 ≤ lam * euclidNormSq pBar := mul_nonneg hlam.le (euclidNormSq_nonneg pBar)
    have hvn : 0 ≤ (σSq + euclidNormSq eps) / lam ^ (1 / α) :=
      div_nonneg (add_nonneg hσ (euclidNormSq_nonneg eps)) (Real.rpow_nonneg hlam.le _)
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left 2 (4 * C_tot)) hpb,
      mul_le_mul_of_nonneg_right (le_max_right 2 (4 * C_tot)) hvn]
  · have hα_le : α ≤ 1 := not_lt.mp hα1
    let S : ℝ := ∑ k : Fin (Fintype.card n), ((k : ℕ) + 1 : ℝ) ^ (-α)
    let C' : ℝ := max 2 (4 * C * S)
    refine ⟨min C 1, lt_min hC zero_lt_one, C', by positivity,
        fun {Ω} _ {μ} _ pBar eps noise σSq hσ hmem hvar huncorr {lam} hlam hlam_le ↦ ?_⟩
    have hpow_le : lam⁻¹ ≤ lam ^ (-(1 / α)) := by
      rw [← Real.rpow_neg_one lam]
      exact Real.rpow_le_rpow_of_exponent_ge hlam (hlam_le.trans (min_le_right _ _))
        (by have := (one_le_div hα).mpr hα_le; linarith)
    have hfilter : ∑ k : Fin (Fintype.card n),
          spectralEigenvalue Q k / (spectralEigenvalue Q k + lam) ≤
        (C * S) * lam ^ (-(1 / α)) := by
      have hsum : ∑ k : Fin (Fintype.card n),
            spectralEigenvalue Q k / (spectralEigenvalue Q k + lam) ≤ (C * S) * lam⁻¹ := by
        calc ∑ k : Fin (Fintype.card n),
              spectralEigenvalue Q k / (spectralEigenvalue Q k + lam)
            ≤ ∑ k : Fin (Fintype.card n), C * ((k : ℕ) + 1 : ℝ) ^ (-α) * lam⁻¹ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have h1 : spectralEigenvalue Q k / (spectralEigenvalue Q k + lam) ≤
                  spectralEigenvalue Q k / lam :=
                div_le_div_of_nonneg_left (spectralEigenvalue_nonneg Q k) hlam
                  (le_add_of_nonneg_left (spectralEigenvalue_nonneg Q k))
              exact (h1.trans (div_le_div_of_nonneg_right (hdecay k) hlam.le)).trans_eq
                (div_eq_mul_inv _ _)
          _ = (C * S) * lam⁻¹ := by simp only [S, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have hCS_nn : 0 ≤ C * S := mul_nonneg hC.le
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      exact hsum.trans (mul_le_mul_of_nonneg_left hpow_le hCS_nn)
    have hbound := integral_euclidNormSq_tikhonov_sub_le_of_filter Q pBar eps noise σSq hσ hmem hvar
      huncorr hlam hfilter
    have hbound' :
        ∫ ω, euclidNormSq
            (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) lam - pBar)) ∂μ ≤
          2 * lam * euclidNormSq pBar +
            (4 * C * S) * ((σSq + euclidNormSq eps) / lam ^ (1 / α)) := by
      refine hbound.trans_eq ?_
      rw [Real.rpow_neg hlam.le]
      ring
    have hpb : 0 ≤ lam * euclidNormSq pBar := mul_nonneg hlam.le (euclidNormSq_nonneg pBar)
    have hvn : 0 ≤ (σSq + euclidNormSq eps) / lam ^ (1 / α) :=
      div_nonneg (add_nonneg hσ (euclidNormSq_nonneg eps)) (Real.rpow_nonneg hlam.le _)
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left 2 (4 * C * S)) hpb,
      mul_le_mul_of_nonneg_right (le_max_right 2 (4 * C * S)) hvn]

end MainEstimates

/-! ### 2. Unnormalized and normalized MSE bounds and optimal regularization balance -/

section OptimalRegularization

/-- Unnormalized mean-squared fitting error bound under the preconditioning change of variables
`Γ * B = 1`, `Q = A * B`, `1 < α`:
`𝔼[‖A *ᵥ pStar - A *ᵥ pBar‖₂²] ≤`
`2 * lam * ‖Γ *ᵥ pBar‖₂² + 4 * C_tot * ((σSq + ‖eps‖₂²) / lam ^ (1 / α))`. -/
theorem remark_unnormalized_mse_bound {Ω m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix m n ℝ) (Γ B : Matrix n n ℝ) (hΓB : Γ * B = 1) (hB : IsUnit B)
    {C α : ℝ} (hAssump : SpectralDecayAssumption (A * B) C α) (hα : 1 < α)
    (pBar : n → ℝ) (eps : m → ℝ) (noise : Ω → m → ℝ) (σSq : ℝ) (hσ : 0 ≤ σSq)
    (hmem : ∀ i : m, MemLp (fun ω ↦ noise ω i) 2 μ)
    (hvar : ∀ i : m, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ σSq)
    (huncorr : ∀ i j : m, i ≠ j → ∫ ω, noise ω i * noise ω j ∂μ = 0)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ C) :
    let C_tot := C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1))
    let pStar := fun ω ↦ curveTikhonovSol A Γ (A *ᵥ pBar + eps + noise ω) lam
    ∫ ω, euclidNormSq (A *ᵥ pStar ω - A *ᵥ pBar) ∂μ ≤
      2 * lam * euclidNormSq (Γ *ᵥ pBar) +
        4 * C_tot * ((σSq + euclidNormSq eps) / lam ^ (1 / α)) := by
  intro C_tot pStar
  have hBΓ : B * Γ = 1 := mul_eq_one_comm.mp hΓB
  let pBarHat : n → ℝ := Γ *ᵥ pBar
  have hApBar : (A * B) *ᵥ pBarHat = A *ᵥ pBar := by
    dsimp only [pBarHat]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hBΓ, Matrix.mul_one]
  have hsol : ∀ ω, A *ᵥ pStar ω - A *ᵥ pBar =
      (A * B) *ᵥ (tikhonovTransformedSol (A * B) ((A * B) *ᵥ pBarHat + eps + noise ω) lam -
        pBarHat) := by
    intro ω
    dsimp only [pStar]
    rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec,
      tikhonovTransformedSol_mulVec_eq A Γ B hΓB hB _ hlam, hApBar]
  simp_rw [hsol]
  exact stochastic_error_estimate (A * B) hAssump hα pBarHat eps noise σSq hσ hmem hvar
    huncorr hlam hlam1

/-- Normalized mean-squared fitting error bound under `Γ * B = 1`, `B` invertible, `Q = A * B`,
`1 < α`:
`𝔼[‖A *ᵥ pStar - A *ᵥ pBar‖_m²] ≤`
`2 * (n * lam / m) * ‖Γ *ᵥ pBar‖_n² + 4 * C_tot * ((σSq + ‖eps‖₂²) / (m * lam ^ (1 / α)))`. -/
theorem remark_normalized_mse_bound {Ω : Type*} {m n : ℕ} (hm : 0 < m)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin n) ℝ) (Γ B : Matrix (Fin n) (Fin n) ℝ)
    (hΓB : Γ * B = 1) (hB : IsUnit B)
    {C α : ℝ} (hAssump : SpectralDecayAssumption (A * B) C α) (hα : 1 < α)
    (pBar : Fin n → ℝ) (eps : Fin m → ℝ) (noise : Ω → Fin m → ℝ) (σSq : ℝ) (hσ : 0 ≤ σSq)
    (hmem : ∀ i : Fin m, MemLp (fun ω ↦ noise ω i) 2 μ)
    (hvar : ∀ i : Fin m, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ σSq)
    (huncorr : ∀ i j : Fin m, i ≠ j → ∫ ω, noise ω i * noise ω j ∂μ = 0)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ C) :
    let C_tot := C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1))
    let pStar := fun ω ↦ curveTikhonovSol A Γ (A *ᵥ pBar + eps + noise ω) lam
    ∫ ω, scaledVecNormSq (A *ᵥ pStar ω - A *ᵥ pBar) ∂μ ≤
      2 * ((n : ℝ) * lam / (m : ℝ)) * scaledVecNormSq (Γ *ᵥ pBar) +
        4 * C_tot * ((σSq + euclidNormSq eps) / ((m : ℝ) * lam ^ (1 / α))) := by
  intro C_tot pStar
  have hscaled : ∀ ω, scaledVecNormSq (A *ᵥ pStar ω - A *ᵥ pBar) =
      (m : ℝ)⁻¹ * euclidNormSq (A *ᵥ pStar ω - A *ᵥ pBar) :=
    fun ω ↦ scaledVecNormSq_eq_mul_euclidNormSq _
  simp_rw [hscaled, integral_const_mul]
  have hest := remark_unnormalized_mse_bound A Γ B hΓB hB hAssump hα pBar eps noise σSq hσ hmem
    hvar huncorr hlam hlam1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmul : (m : ℝ)⁻¹ * ∫ ω, euclidNormSq (A *ᵥ pStar ω - A *ᵥ pBar) ∂μ ≤
      (m : ℝ)⁻¹ * (2 * lam * euclidNormSq (Γ *ᵥ pBar) +
        4 * C_tot * ((σSq + euclidNormSq eps) / lam ^ (1 / α))) :=
    mul_le_mul_of_nonneg_left hest (inv_nonneg.mpr hm_pos.le)
  refine hmul.trans_eq ?_
  have hn_eq : euclidNormSq (Γ *ᵥ pBar) = (n : ℝ) * scaledVecNormSq (Γ *ᵥ pBar) := by
    rw [scaledVecNormSq_def, euclidNormSq_def]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      field_simp [hn_pos.ne']
  rw [hn_eq]
  field_simp [hm_pos.ne']

/-- Asymptotic optimal balance identity:
if `lamOpt = ((σSq / n) / gNormSq) ^ (α / (α + 1))` with `α > 0`, `σSq > 0`, `n > 0`, and
`gNormSq > 0`, then `lamOpt ^ (1 + 1 / α) = (σSq / n) / gNormSq`. -/
theorem optimalRegParamBalance_pow {n : ℕ} (hn : 0 < n) {α σSq gNormSq : ℝ}
    (hα : 0 < α) (hσ : 0 < σSq) (hg : 0 < gNormSq) :
    let lamOpt := ((σSq * (n : ℝ)⁻¹) / gNormSq) ^ (α / (α + 1))
    lamOpt ^ (1 + 1 / α) = (σSq * (n : ℝ)⁻¹) / gNormSq := by
  intro lamOpt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbase : 0 < (σSq * (n : ℝ)⁻¹) / gNormSq := by positivity
  rw [← Real.rpow_mul hbase.le]
  have hexp : (α / (α + 1)) * (1 + 1 / α) = 1 := by
    have hα0 : α ≠ 0 := hα.ne'
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp
  rw [hexp, Real.rpow_one]

/-- Optimal parameter MSE bound: when `0 < m`, `0 < n`, `1 < α`, `0 < σSq`,
`0 < scaledVecNormSq (Γ *ᵥ pBar)`, `euclidNormSq eps ≤ σSq`, and
`lamOpt = ((σSq * (n : ℝ)⁻¹) / scaledVecNormSq (Γ *ᵥ pBar)) ^ (α / (α + 1)) ≤ C`, plugging
`lamOpt` into `remark_normalized_mse_bound` yields
`𝔼[‖A *ᵥ pStar - A *ᵥ pBar‖_m²] ≤`
`(2 + 8 * C_tot) * ((σSq ^ (α / (α + 1)) * ((n : ℝ) * scaledVecNormSq (Γ *ᵥ pBar)) ^`
`(1 / (α + 1))) / (m : ℝ))`. -/
theorem remark_optimalRegParam_mse_bound {Ω : Type*} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin n) ℝ) (Γ B : Matrix (Fin n) (Fin n) ℝ)
    (hΓB : Γ * B = 1) (hB : IsUnit B)
    {C α : ℝ} (hAssump : SpectralDecayAssumption (A * B) C α) (hα : 1 < α)
    (pBar : Fin n → ℝ) (hg : 0 < scaledVecNormSq (Γ *ᵥ pBar))
    (eps : Fin m → ℝ) (noise : Ω → Fin m → ℝ) (σSq : ℝ) (hσ : 0 < σSq)
    (heps : euclidNormSq eps ≤ σSq)
    (hmem : ∀ i : Fin m, MemLp (fun ω ↦ noise ω i) 2 μ)
    (hvar : ∀ i : Fin m, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ σSq)
    (huncorr : ∀ i j : Fin m, i ≠ j → ∫ ω, noise ω i * noise ω j ∂μ = 0)
    (hlamC :
      ((σSq * (n : ℝ)⁻¹) / scaledVecNormSq (Γ *ᵥ pBar)) ^ (α / (α + 1)) ≤ C) :
    let g := scaledVecNormSq (Γ *ᵥ pBar)
    let lamOpt := ((σSq * (n : ℝ)⁻¹) / g) ^ (α / (α + 1))
    let C_tot := C ^ (1 / α) * (1 + 2 ^ (α - 1) / (α - 1))
    let pStar := fun ω ↦ curveTikhonovSol A Γ (A *ᵥ pBar + eps + noise ω) lamOpt
    ∫ ω, scaledVecNormSq (A *ᵥ pStar ω - A *ᵥ pBar) ∂μ ≤
      (2 + 8 * C_tot) *
        ((σSq ^ (α / (α + 1)) * ((n : ℝ) * g) ^ (1 / (α + 1))) / (m : ℝ)) := by
  intro g lamOpt C_tot pStar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hbase : 0 < (σSq * (n : ℝ)⁻¹) / g := by positivity
  have hlamOpt_pos : 0 < lamOpt := Real.rpow_pos_of_pos hbase _
  have hr_pos : 0 < lamOpt ^ (1 / α) := Real.rpow_pos_of_pos hlamOpt_pos _
  have hm_bound := remark_normalized_mse_bound hm A Γ B hΓB hB hAssump hα pBar eps noise σSq
    hσ.le hmem hvar huncorr hlamOpt_pos hlamC
  have hbias_eq : ((n : ℝ) * lamOpt / (m : ℝ)) * g = σSq / ((m : ℝ) * lamOpt ^ (1 / α)) := by
    have hbal := optimalRegParamBalance_pow hn hα0 hσ hg
    have hpow_split : lamOpt * lamOpt ^ (1 / α) = lamOpt ^ (1 + 1 / α) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one lamOpt]
      rw [← Real.rpow_add hlamOpt_pos]
    have h1 : lamOpt * lamOpt ^ (1 / α) * ((n : ℝ) * g) = σSq := by
      rw [hpow_split]
      have hbal' : lamOpt ^ (1 + 1 / α) = (σSq * (n : ℝ)⁻¹) / g := hbal
      rw [hbal']
      calc (σSq * (n : ℝ)⁻¹ / g) * ((n : ℝ) * g)
          = σSq * ((n : ℝ)⁻¹ * (n : ℝ)) * (g⁻¹ * g) := by ring
        _ = σSq := by rw [inv_mul_cancel₀ hn_pos.ne', inv_mul_cancel₀ hg.ne', mul_one, mul_one]
    field_simp [hm_pos.ne', hr_pos.ne']
    linarith
  have hCtot_nn : 0 ≤ C_tot := by
    dsimp only [C_tot]
    have hCpos : 0 < C := ((spectralDecayAssumption_def (A * B) C α).mp hAssump).1
    have h2 : 0 ≤ (2 : ℝ) ^ (α - 1) / (α - 1) :=
      div_nonneg (Real.rpow_nonneg (by norm_num) (α - 1)) (by linarith)
    exact mul_nonneg (Real.rpow_nonneg hCpos.le _) (by linarith)
  have hvar_le : 4 * C_tot * ((σSq + euclidNormSq eps) / ((m : ℝ) * lamOpt ^ (1 / α))) ≤
      8 * C_tot * (σSq / ((m : ℝ) * lamOpt ^ (1 / α))) := by
    have hdiv : (σSq + euclidNormSq eps) / ((m : ℝ) * lamOpt ^ (1 / α)) ≤
        (2 * σSq) / ((m : ℝ) * lamOpt ^ (1 / α)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 4 * C_tot)).trans_eq (by ring)
  have hrate_eq : σSq / ((m : ℝ) * lamOpt ^ (1 / α)) =
      (σSq ^ (α / (α + 1)) * ((n : ℝ) * g) ^ (1 / (α + 1))) / (m : ℝ) := by
    have hng_pos : 0 < (n : ℝ) * g := mul_pos hn_pos hg
    have hlam_rpow : lamOpt ^ (1 / α) =
        σSq ^ (1 / (α + 1)) * (((n : ℝ) * g) ^ (1 / (α + 1)))⁻¹ := by
      have hexp : (α / (α + 1)) * (1 / α) = 1 / (α + 1) := by
        have hα_ne : α ≠ 0 := hα0.ne'
        field_simp
      calc lamOpt ^ (1 / α)
          = ((σSq * (n : ℝ)⁻¹) / g) ^ ((α / (α + 1)) * (1 / α)) := by
              dsimp only [lamOpt]; rw [← Real.rpow_mul hbase.le]
        _ = (σSq * ((n : ℝ) * g)⁻¹) ^ (1 / (α + 1)) := by
              rw [hexp, show (σSq * (n : ℝ)⁻¹) / g = σSq * ((n : ℝ) * g)⁻¹ by
                field_simp [hn_pos.ne', hg.ne']]
        _ = σSq ^ (1 / (α + 1)) * (((n : ℝ) * g) ^ (1 / (α + 1)))⁻¹ := by
              rw [Real.mul_rpow hσ.le (inv_nonneg.mpr hng_pos.le), Real.inv_rpow hng_pos.le]
    have hprod : (σSq ^ (α / (α + 1)) * ((n : ℝ) * g) ^ (1 / (α + 1))) * lamOpt ^ (1 / α) =
        σSq := by
      rw [hlam_rpow]
      have hsum_exp : α / (α + 1) + 1 / (α + 1) = 1 := by
        have hα1 : α + 1 ≠ 0 := by linarith
        field_simp
      have hσ_exp : σSq ^ (α / (α + 1)) * σSq ^ (1 / (α + 1)) = σSq := by
        rw [← Real.rpow_add hσ, hsum_exp, Real.rpow_one]
      have hne : ((n : ℝ) * g) ^ (1 / (α + 1)) ≠ 0 := (Real.rpow_pos_of_pos hng_pos _).ne'
      calc (σSq ^ (α / (α + 1)) * ((n : ℝ) * g) ^ (1 / (α + 1))) *
              (σSq ^ (1 / (α + 1)) * (((n : ℝ) * g) ^ (1 / (α + 1)))⁻¹)
          = (σSq ^ (α / (α + 1)) * σSq ^ (1 / (α + 1))) *
              (((n : ℝ) * g) ^ (1 / (α + 1)) * (((n : ℝ) * g) ^ (1 / (α + 1)))⁻¹) := by ring
        _ = σSq := by rw [hσ_exp, mul_inv_cancel₀ hne, mul_one]
    calc σSq / ((m : ℝ) * lamOpt ^ (1 / α))
        = ((σSq ^ (α / (α + 1)) * ((n : ℝ) * g) ^ (1 / (α + 1))) * lamOpt ^ (1 / α)) /
            ((m : ℝ) * lamOpt ^ (1 / α)) := by rw [hprod]
      _ = (σSq ^ (α / (α + 1)) * ((n : ℝ) * g) ^ (1 / (α + 1))) / (m : ℝ) := by
            field_simp [hm_pos.ne', hr_pos.ne']
  have hm_bound' :
      ∫ ω, scaledVecNormSq (A *ᵥ pStar ω - A *ᵥ pBar) ∂μ ≤
        2 * (((n : ℝ) * lamOpt / (m : ℝ)) * g) +
          4 * C_tot * ((σSq + euclidNormSq eps) / ((m : ℝ) * lamOpt ^ (1 / α))) :=
    hm_bound.trans_eq (by dsimp only [C_tot, g]; ring)
  calc ∫ ω, scaledVecNormSq (A *ᵥ pStar ω - A *ᵥ pBar) ∂μ
      ≤ 2 * (((n : ℝ) * lamOpt / (m : ℝ)) * g) +
          4 * C_tot * ((σSq + euclidNormSq eps) / ((m : ℝ) * lamOpt ^ (1 / α))) := hm_bound'
    _ ≤ 2 * (σSq / ((m : ℝ) * lamOpt ^ (1 / α))) +
          8 * C_tot * (σSq / ((m : ℝ) * lamOpt ^ (1 / α))) := by rw [hbias_eq]; linarith
    _ = (2 + 8 * C_tot) * ((σSq ^ (α / (α + 1)) * ((n : ℝ) * g) ^ (1 / (α + 1))) / (m : ℝ)) := by
          rw [← add_mul, hrate_eq]

end OptimalRegularization

/-! ### 3. Intended-domain nontrivial witness -/

section Witness

private lemma diag2_eigenvalues₀_le :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 4]
    spectralEigenvalue D 0 ≤ 1 ∧ spectralEigenvalue D 1 ≤ 1 / 4 := by
  intro D
  have hH : (Dᴴ * D).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self D
  have htr : (Dᴴ * D).trace = (17 / 16 : ℝ) := by
    simp [D, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hdet : (Dᴴ * D).det = (1 / 16 : ℝ) := by simp [D]; norm_num
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
    (Fin.castOrderIso (Fintype.card_fin 2).symm).toEquiv
  have he0 : e 0 = 0 := Fin.ext (by simp [e])
  have he1 : e 1 = 1 := Fin.ext (by simp [e])
  have hev_sum : (∑ i : Fin 2, hH.eigenvalues i) =
      spectralEigenvalue D 0 + spectralEigenvalue D 1 := by
    have heq : (∑ i : Fin 2, hH.eigenvalues i) =
        ∑ j : Fin (Fintype.card (Fin 2)), hH.eigenvalues₀ j := by
      simp only [Matrix.IsHermitian.eigenvalues]
      exact Equiv.sum_comp
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm hH.eigenvalues₀
    rw [heq, (Equiv.sum_comp e hH.eigenvalues₀).symm, Fin.sum_univ_two, he0, he1,
      spectralEigenvalue_def, spectralEigenvalue_def]
  have hev_prod : (∏ i : Fin 2, hH.eigenvalues i) =
      spectralEigenvalue D 0 * spectralEigenvalue D 1 := by
    have heq : (∏ i : Fin 2, hH.eigenvalues i) =
        ∏ j : Fin (Fintype.card (Fin 2)), hH.eigenvalues₀ j := by
      simp only [Matrix.IsHermitian.eigenvalues]
      exact Equiv.prod_comp
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm hH.eigenvalues₀
    rw [heq, (Equiv.prod_comp e hH.eigenvalues₀).symm, Fin.prod_univ_two, he0, he1,
      spectralEigenvalue_def, spectralEigenvalue_def]
  have htr_eigs : spectralEigenvalue D 0 + spectralEigenvalue D 1 = 17 / 16 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [htr, RCLike.ofReal_real_eq_id] at ht
    change (17 / 16 : ℝ) = ∑ i : Fin 2, hH.eigenvalues i at ht
    rw [hev_sum] at ht; exact ht.symm
  have hdet_eigs : spectralEigenvalue D 0 * spectralEigenvalue D 1 = 1 / 16 := by
    have hd := hH.det_eq_prod_eigenvalues
    rw [hdet, RCLike.ofReal_real_eq_id] at hd
    change (1 / 16 : ℝ) = ∏ i : Fin 2, hH.eigenvalues i at hd
    rw [hev_prod] at hd; exact hd.symm
  have hanti : spectralEigenvalue D 1 ≤ spectralEigenvalue D 0 :=
    spectralEigenvalue_antitone D (by decide)
  have hpoly : (spectralEigenvalue D 0 - 1) * (spectralEigenvalue D 0 - 1 / 16) = 0 := by nlinarith
  rcases mul_eq_zero.mp hpoly with h0 | h0
  · exact ⟨by linarith, by linarith⟩
  · exfalso; linarith

/-- Concrete intended-domain witness jointly satisfying every hypothesis of
`stochastic_error_estimate_iid` on a genuine product probability space: `m = n = 2`, diagonal
design `Q = diag(1, 1/4)` (satisfying `SpectralDecayAssumption Q 1 2`), nontrivial exact control
`pBar = ![1, 2]`, nonzero deterministic bias `eps = ![1/10, -1/10]`, i.i.d. Rademacher noise on
`Fin 2 → Bool` (`σ² = 1`), and `lam = 1 / 4`. -/
theorem exists_nontrivial_stochasticEstimate_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Q : Matrix (Fin 2) (Fin 2) ℝ) (pBar eps : Fin 2 → ℝ) (noise : Ω → Fin 2 → ℝ),
      SpectralDecayAssumption Q 1 2 ∧
      eps ≠ 0 ∧
      iIndepFun (fun i ω ↦ noise ω i) μ ∧
      (∀ i, Measurable (fun ω ↦ noise ω i)) ∧
      (∀ i, ∫ ω, noise ω i ∂μ = 0) ∧
      (∀ i, MemLp (fun ω ↦ noise ω i) 2 μ) ∧
      (∀ i, ∫ ω, (noise ω i) ^ 2 ∂μ ≤ 1) ∧
      ∫ ω, euclidNormSq
          (Q *ᵥ (tikhonovTransformedSol Q (Q *ᵥ pBar + eps + noise ω) (1 / 4) - pBar)) ∂μ ≤
        2 * (1 / 4 : ℝ) * euclidNormSq pBar +
          4 * ((1 : ℝ) ^ (1 / 2 : ℝ) * (1 + (2 : ℝ) ^ ((2 : ℝ) - 1) / (2 - 1))) *
            ((1 + euclidNormSq eps) / (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) := by
  let _ : MeasurableSpace Bool := ⊤
  let p : Measure Bool := (1 / 2 : ENNReal) • Measure.count
  have hp : IsProbabilityMeasure p := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]
    simp [ENNReal.inv_mul_cancel]⟩
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ p)
  have hμ : IsProbabilityMeasure μ := inferInstance
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 4]
  let pBar : Fin 2 → ℝ := ![1, 2]
  let eps : Fin 2 → ℝ := ![1 / 10, -(1 / 10)]
  let noise : (Fin 2 → Bool) → Fin 2 → ℝ := fun ω i ↦ if ω i = true then 1 else -1
  have hAssump : SpectralDecayAssumption Q 1 2 := by
    refine (spectralDecayAssumption_def Q 1 2).mpr ⟨zero_lt_one, fun k ↦ ?_⟩
    have hdiag := diag2_eigenvalues₀_le
    fin_cases k
    · simpa [Q] using hdiag.1
    · exact hdiag.2.trans (by norm_num)
  have heps : eps ≠ 0 := by
    intro h0; exact absurd (congr_fun h0 0) (by norm_num [eps])
  have hind : iIndepFun (fun i (ω : Fin 2 → Bool) ↦ noise ω i) μ :=
    (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
      (fun _ b ↦ if b = true then (1 : ℝ) else -1) (fun _ ↦ measurable_of_finite _)
  have hmeas : ∀ i : Fin 2, Measurable (fun ω : Fin 2 → Bool ↦ noise ω i) :=
    fun _ ↦ measurable_of_finite _
  have hmean : ∀ i : Fin 2, ∫ ω : Fin 2 → Bool, noise ω i ∂μ = 0 := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) μ p := measurePreserving_eval (fun _ ↦ p) i
    have hint_map := integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
      (measurable_of_finite (fun b : Bool ↦ if b = true then (1 : ℝ) else -1)).aestronglyMeasurable
    rw [hmp.map_eq] at hint_map
    change ∫ ω : Fin 2 → Bool,
      (fun b : Bool ↦ if b = true then (1 : ℝ) else -1) (Function.eval i ω) ∂μ = 0
    have hp_real : ∀ b : Bool, p.real {b} = 1 / 2 := fun b ↦ by
      simp [Measure.real, p, smul_apply]
    rw [← hint_map, integral_fintype Integrable.of_finite]
    simp [hp_real]
  have hmem : ∀ i : Fin 2, MemLp (fun ω : Fin 2 → Bool ↦ noise ω i) 2 μ := fun i ↦
    MemLp.of_bound (hmeas i).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by by_cases hb : ω i = true <;> simp [noise, hb])
  have hvar : ∀ i : Fin 2, ∫ ω : Fin 2 → Bool, (noise ω i) ^ 2 ∂μ ≤ 1 := by
    intro i
    have h1 : ∀ ω : Fin 2 → Bool, (noise ω i) ^ 2 = 1 := fun ω ↦ by
      dsimp only [noise]; by_cases hb : ω i = true <;> simp [hb]
    simp_rw [h1]
    rw [integral_const, probReal_univ, one_smul]
  have hest := stochastic_error_estimate_iid Q hAssump (by norm_num : (1 : ℝ) < 2) pBar eps noise 1
    zero_le_one hind hmeas hmean hmem hvar (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1)
  exact ⟨Fin 2 → Bool, inferInstance, μ, hμ, Q, pBar, eps, noise, hAssump, heps, hind, hmeas,
    hmean, hmem, hvar, hest⟩

end Witness

end Papers.arxiv_2506_03526
