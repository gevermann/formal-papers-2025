module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   Jixian Li, Timbwaoga A. J. Ouermi, Chris R. Johnson, "Hyper-differential sensitivity analysis
   with respect to model discrepancy: Prior distributions", arXiv:2504.19812,
   https://arxiv.org/abs/2504.19812. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Probability.Moments.StudentStatistic
public import PaperLib.Statistics.Clustering.Standardization
public import Papers.arxiv_2504_19812.Calibration
public import Papers.arxiv_2504_19812.SpectralHyperparams

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Smoothness & Temporal Hyperparameters, Perturbation Directions, and Correlation Length Estimation

This module formalizes smoothness and temporal variance-weighting hyperparameters
(Sections 4.1–4.2), generalized eigenpair perturbation-direction analysis for prior visualization
(Section 4.5 and Appendix F), empirical correlation length estimation (Appendix E), and a unified
non-diagonal intended-domain witness across Theorems 1, 3, and 4 and Appendices E–F in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for Joseph Hart, Bart van
Bloemen Waanders, Jixian Li, Timbwaoga A. J. Ouermi, and Chris R. Johnson, *Hyper-differential
sensitivity analysis with respect to model discrepancy: Prior distributions* (`arXiv:2504.19812`,
`main.tex`).

## Main declarations

* `Papers.arxiv-2504.19812.smoothnessConstant`, `Papers.arxiv-2504.19812.avgCorrelationLength`,
  `Papers.arxiv-2504.19812.initBetaU`, `Papers.arxiv-2504.19812.initBetaT`,
  `Papers.arxiv-2504.19812.initBetaT_ne_initBetaU_dim1`,
  `Papers.arxiv-2504.19812.temporalWeighting`,
  `Papers.arxiv-2504.19812.temporalWeighting_mem_Icc`,
  `Papers.arxiv-2504.19812.temporalWeighting_pos`,
  `Papers.arxiv-2504.19812.exists_temporalWeighting_eq_one_add`.
* `Papers.arxiv-2504.19812.genEigenpair_of_decomposition`,
  `Papers.arxiv-2504.19812.perturbationEnergy_eq_spectral`,
  `Papers.arxiv-2504.19812.perturbationEnergy_le_inv_sq_mul_weightedNormSq`,
  `Papers.arxiv-2504.19812.perturbationEnergy_eigenvector`,
  `Papers.arxiv-2504.19812.retainedPerturbationModes`.
* `Papers.arxiv-2504.19812.shiftedSampleCovariance`,
  `Papers.arxiv-2504.19812.shiftedAutocorrelation`,
  `Papers.arxiv-2504.19812.shiftedAutocorrelation_self`,
  `Papers.arxiv-2504.19812.abs_shiftedAutocorrelation_comp_equiv_le_one`,
  `Papers.arxiv-2504.19812.subsetShiftedCovariance`,
  `Papers.arxiv-2504.19812.subsetShiftedAutocorrelation`,
  `Papers.arxiv-2504.19812.subsetShiftedCovariance_self_eq_besselSampleVariance_add`,
  `Papers.arxiv-2504.19812.abs_subsetShiftedCovariance_le`,
  `Papers.arxiv-2504.19812.estimatedCorrelationLength`,
  `Papers.arxiv-2504.19812.estimatedCorrelationLength_spec`,
  `Papers.arxiv-2504.19812.inDomainNodes`,
  `Papers.arxiv-2504.19812.nodalAutocorrelationStep`,
  `Papers.arxiv-2504.19812.nodalAutocorrelationStep_zero`,
  `Papers.arxiv-2504.19812.nodalCorrelationLength`,
  `Papers.arxiv-2504.19812.nodalCorrelationLength_spec`,
  `Papers.arxiv-2504.19812.joint_main_theorems_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19812`):
* Sections 4.1–4.2 (`ssec:time_weighting`, lines 380–391): `smoothnessConstant`,
  `avgCorrelationLength`, `initBetaU`, `initBetaT`, `initBetaT_ne_initBetaU_dim1`,
  `temporalWeighting`, `temporalWeighting_mem_Icc`, `temporalWeighting_pos`,
  `exists_temporalWeighting_eq_one_add`.
* Section 4.5 (`ssec:viz_framework`, lines 508–514) and Appendix F (`appendix_z_pert`,
  lines 859–872): `genEigenpair_of_decomposition`, `perturbationEnergy_eq_spectral`,
  `perturbationEnergy_le_inv_sq_mul_weightedNormSq`, `perturbationEnergy_eigenvector`,
  `retainedPerturbationModes`, `perturbationEnergy_ge_of_mem_retainedPerturbationModes`.
* Appendix E (`appendix_corr_length`, `alg:correlation_length_estimation`, lines 828–857):
  `shiftedSampleCovariance`, `shiftedAutocorrelation`, `shiftedAutocorrelation_self`,
  `abs_shiftedAutocorrelation_comp_equiv_le_one`, `subsetShiftedCovariance`,
  `subsetShiftedAutocorrelation`, `subsetShiftedAutocorrelation_univ`,
  `subsetShiftedCovariance_self_eq_besselSampleVariance_add`, `abs_subsetShiftedCovariance_le`,
  `estimatedCorrelationLength`, `estimatedCorrelationLength_spec`, `inDomainNodes`,
  `nodalAutocorrelationStep`, `nodalAutocorrelationStep_zero`, `nodalCorrelationLength`,
  `nodalCorrelationLength_spec`.
* Joint non-diagonal intended-domain verification across Sections 3–4 and Appendices A–F:
  `joint_main_theorems_witness`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2504_19812/Errata.lean`:
* Appendix E (`alg:correlation_length_estimation`, `main.tex:850, 855`): Line 10 evaluates `f̂`
  at `x_i + Δκ` instead of `x_i + κ` inside `while ρ > 0.1`, and Line 15 refers to
  `x_i ± Δκ ∉ Ω` and Line 12 instead of Line 11; `nodalAutocorrelationStep` uses `x_i + k * Δκ`.
* Appendix F (`appendix_z_pert`, `main.tex:864–870`): writes `T_z = E_z⁻¹ M_z^{1/2}` (omitting
  `√α_z` from `main.tex:370`); `perturbationEnergy_*` retains the exact `α_z` scaling factor.
-/

public section

namespace Papers.arxiv_2504_19812

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace MatrixOrder

/-! ### 1. Smoothness and temporal variance weighting hyperparameters -/

section SmoothnessAndTemporalWeighting

/-- Spatial-dimension smoothness scaling constant `C_s` mapping `0, 1, 2 : Fin 3` (representing
spatial dimensions `1, 2, 3`) to `12, 8, 4`. -/
def smoothnessConstant : Fin 3 → ℝ
  | ⟨0, _⟩ => 12
  | ⟨1, _⟩ => 8
  | ⟨2, _⟩ => 4

@[simp, grind =] theorem smoothnessConstant_zero : smoothnessConstant 0 = 12 := by rfl
@[simp, grind =] theorem smoothnessConstant_one : smoothnessConstant 1 = 8 := by rfl
@[simp, grind =] theorem smoothnessConstant_two : smoothnessConstant 2 = 4 := by rfl

/-- Strict positivity of `smoothnessConstant s` for every spatial dimension index `s : Fin 3`. -/
theorem smoothnessConstant_pos (s : Fin 3) : 0 < smoothnessConstant s := by
  fin_cases s <;> norm_num [smoothnessConstant_zero, smoothnessConstant_one, smoothnessConstant_two]

/-- Snapshot-averaged empirical correlation length `(1 / |ι|) ∑ i, κ i` across a finite index
family `ι`, defined via `ProbabilityTheory.sampleMean`. -/
noncomputable def avgCorrelationLength {ι : Type*} [Fintype ι] (κ : ι → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean κ

theorem avgCorrelationLength_def {ι : Type*} [Fintype ι] (κ : ι → ℝ) :
    avgCorrelationLength κ = ProbabilityTheory.sampleMean κ := by rfl

/-- Product-index decomposition `avgCorrelationLength (Function.uncurry κ) =
(∑ i, ∑ ℓ, κ i ℓ) / (|ι₁| * |ι₂|)` for snapshot-by-replicate correlation lengths. -/
theorem avgCorrelationLength_uncurry {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (κ : ι₁ → ι₂ → ℝ) :
    avgCorrelationLength (Function.uncurry κ) =
      (∑ i : ι₁, ∑ ℓ : ι₂, κ i ℓ) / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := by
  rw [avgCorrelationLength_def, ProbabilityTheory.sampleMean_apply, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul]; rfl

/-- Strict positivity of `avgCorrelationLength κ` on a nonempty index set when all `κ i > 0`. -/
theorem avgCorrelationLength_pos {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → ℝ}
    (hκ : ∀ i, 0 < κ i) : 0 < avgCorrelationLength κ := by
  rw [avgCorrelationLength_def, ProbabilityTheory.sampleMean_apply]
  exact div_pos (Finset.sum_pos (fun i _ ↦ hκ i) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- Spatial smoothness hyperparameter `β_u = κ_u² / C_s` from correlation length `κ_u`. -/
noncomputable def initBetaU (s : Fin 3) (κ_u : ℝ) : ℝ := κ_u ^ 2 / smoothnessConstant s

theorem initBetaU_def (s : Fin 3) (κ_u : ℝ) :
    initBetaU s κ_u = κ_u ^ 2 / smoothnessConstant s := by rfl

/-- Nonnegativity of `initBetaU s κ_u`. -/
theorem initBetaU_nonneg (s : Fin 3) (κ_u : ℝ) : 0 ≤ initBetaU s κ_u :=
  div_nonneg (sq_nonneg κ_u) (smoothnessConstant_pos s).le

/-- Strict positivity of `initBetaU s κ_u` whenever `κ_u ≠ 0`. -/
theorem initBetaU_pos (s : Fin 3) {κ_u : ℝ} (hκ : κ_u ≠ 0) : 0 < initBetaU s κ_u :=
  div_pos (sq_pos_of_ne_zero hκ) (smoothnessConstant_pos s)

/-- Temporal smoothness hyperparameter `β_t = κ_t² / 4` from temporal correlation length `κ_t`. -/
noncomputable def initBetaT (κ_t : ℝ) : ℝ := κ_t ^ 2 / 4

theorem initBetaT_def (κ_t : ℝ) : initBetaT κ_t = κ_t ^ 2 / 4 := by rfl

/-- Nonnegativity of `initBetaT κ_t`. -/
theorem initBetaT_nonneg (κ_t : ℝ) : 0 ≤ initBetaT κ_t := by rw [initBetaT_def]; positivity

/-- Strict positivity of `initBetaT κ_t` whenever `κ_t ≠ 0`. -/
theorem initBetaT_pos {κ_t : ℝ} (hκ : κ_t ≠ 0) : 0 < initBetaT κ_t :=
  div_pos (sq_pos_of_ne_zero hκ) (by norm_num)

/-- Distinctness `initBetaT κ ≠ initBetaU 0 κ` (`κ² / 4 ≠ κ² / 12`) for every `κ ≠ 0`. -/
theorem initBetaT_ne_initBetaU_dim1 {κ : ℝ} (hκ : κ ≠ 0) : initBetaT κ ≠ initBetaU 0 κ := by
  rw [initBetaT_def, initBetaU_def, smoothnessConstant_zero]
  exact fun heq ↦ hκ (sq_eq_zero_iff.mp (by linarith))

/-- Temporal variance weighting vector `α_t = α̂_t + ε_t e`, normalizing the sample mean of squared
`M_s`-weighted spatial norms across calibration snapshots by its infinity norm. -/
noncomputable def temporalWeighting {ι_t ι_s ι_N : Type*} [Fintype ι_t] [Nonempty ι_t]
    [Fintype ι_s] [Fintype ι_N] (M_s : Matrix ι_s ι_s ℝ) (d : ι_N → ι_t → ι_s → ℝ) (ε_t : ℝ) :
    ι_t → ℝ :=
  let avg : ι_t → ℝ := fun i ↦
    ProbabilityTheory.sampleMean (fun ℓ : ι_N ↦ weightedNormSq M_s (d ℓ i))
  let maxAvg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |avg i|)
  fun i ↦ avg i / maxAvg + ε_t

theorem temporalWeighting_def {ι_t ι_s ι_N : Type*} [Fintype ι_t] [Nonempty ι_t]
    [Fintype ι_s] [Fintype ι_N] (M_s : Matrix ι_s ι_s ℝ) (d : ι_N → ι_t → ι_s → ℝ) (ε_t : ℝ) :
    temporalWeighting M_s d ε_t =
      let avg : ι_t → ℝ := fun i ↦
        ProbabilityTheory.sampleMean (fun ℓ : ι_N ↦ weightedNormSq M_s (d ℓ i))
      let maxAvg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |avg i|)
      fun i ↦ avg i / maxAvg + ε_t := by rfl

private lemma temporalWeighting_avg_bounds {ι_t ι_s ι_N : Type*} [Fintype ι_t] [Nonempty ι_t]
    [Fintype ι_s] [Fintype ι_N] [Nonempty ι_N] {M_s : Matrix ι_s ι_s ℝ} (hMs : M_s.PosDef)
    {d : ι_N → ι_t → ι_s → ℝ} (hd : ∃ ℓ i, d ℓ i ≠ 0) :
    let avg : ι_t → ℝ := fun j ↦
      ProbabilityTheory.sampleMean (fun ℓ : ι_N ↦ weightedNormSq M_s (d ℓ j))
    let maxAvg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |avg j|)
    (∀ j, 0 ≤ avg j) ∧ 0 < maxAvg := by
  intro avg maxAvg
  have havg_nn : ∀ j, 0 ≤ avg j := fun j ↦ by
    dsimp only [avg]; rw [ProbabilityTheory.sampleMean_apply]
    exact div_nonneg (Finset.sum_nonneg fun ℓ _ ↦ weightedNormSq_nonneg hMs.posSemidef (d ℓ j))
      (Nat.cast_nonneg _)
  rcases hd with ⟨ℓ₀, i₀, hd₀⟩
  have hsum_pos : 0 < ∑ ℓ : ι_N, weightedNormSq M_s (d ℓ i₀) :=
    Finset.sum_pos' (fun ℓ _ ↦ weightedNormSq_nonneg hMs.posSemidef (d ℓ i₀))
      ⟨ℓ₀, Finset.mem_univ ℓ₀, weightedNormSq_pos hMs hd₀⟩
  have havg_pos : 0 < avg i₀ := by
    dsimp only [avg]; rw [ProbabilityTheory.sampleMean_apply]
    exact div_pos hsum_pos (Nat.cast_pos.mpr Fintype.card_pos)
  exact ⟨havg_nn, lt_of_lt_of_le havg_pos
    ((le_abs_self _).trans (Finset.le_sup' (f := fun j ↦ |avg j|) (Finset.mem_univ i₀)))⟩

/-- When `ι_N` is nonempty, `M_s` is positive definite, and some snapshot `d ℓ i` is nonzero (so
the normalization denominator is strictly positive), `temporalWeighting M_s d ε_t i` lies in
`[ε_t, 1 + ε_t]`. -/
theorem temporalWeighting_mem_Icc {ι_t ι_s ι_N : Type*} [Fintype ι_t] [Nonempty ι_t]
    [Fintype ι_s] [Fintype ι_N] [Nonempty ι_N] {M_s : Matrix ι_s ι_s ℝ} (hMs : M_s.PosDef)
    {d : ι_N → ι_t → ι_s → ℝ} (hd : ∃ ℓ i, d ℓ i ≠ 0) (ε_t : ℝ) (i : ι_t) :
    temporalWeighting M_s d ε_t i ∈ Set.Icc ε_t (1 + ε_t) := by
  obtain ⟨havg_nn, hmax_pos⟩ := temporalWeighting_avg_bounds hMs hd
  rw [temporalWeighting_def]; dsimp only
  set avg : ι_t → ℝ := fun j ↦
    ProbabilityTheory.sampleMean (fun ℓ : ι_N ↦ weightedNormSq M_s (d ℓ j))
  set maxAvg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |avg j|)
  have hle_max : avg i ≤ maxAvg :=
    (le_abs_self _).trans (Finset.le_sup' (f := fun j ↦ |avg j|) (Finset.mem_univ i))
  exact ⟨by linarith [div_nonneg (havg_nn i) hmax_pos.le],
    by linarith [(div_le_one hmax_pos).mpr hle_max]⟩

/-- Strict positivity of `temporalWeighting M_s d ε_t i` when `ι_N` is nonempty, `M_s` is positive
definite, some snapshot `d ℓ i` is nonzero, and `0 < ε_t`. -/
theorem temporalWeighting_pos {ι_t ι_s ι_N : Type*} [Fintype ι_t] [Nonempty ι_t]
    [Fintype ι_s] [Fintype ι_N] [Nonempty ι_N] {M_s : Matrix ι_s ι_s ℝ} (hMs : M_s.PosDef)
    {d : ι_N → ι_t → ι_s → ℝ} (hd : ∃ ℓ i, d ℓ i ≠ 0) {ε_t : ℝ} (hε : 0 < ε_t) (i : ι_t) :
    0 < temporalWeighting M_s d ε_t i :=
  lt_of_lt_of_le hε (temporalWeighting_mem_Icc hMs hd ε_t i).1

/-- Attainment of `1 + ε_t` by `temporalWeighting M_s d ε_t` at the maximizing time node when `ι_N`
is nonempty, `M_s` is positive definite, and some snapshot `d ℓ i` is nonzero. -/
theorem exists_temporalWeighting_eq_one_add {ι_t ι_s ι_N : Type*} [Fintype ι_t] [Nonempty ι_t]
    [Fintype ι_s] [Fintype ι_N] [Nonempty ι_N] {M_s : Matrix ι_s ι_s ℝ} (hMs : M_s.PosDef)
    {d : ι_N → ι_t → ι_s → ℝ} (hd : ∃ ℓ i, d ℓ i ≠ 0) (ε_t : ℝ) :
    ∃ i_max : ι_t, temporalWeighting M_s d ε_t i_max = 1 + ε_t := by
  obtain ⟨havg_nn, hmax_pos⟩ := temporalWeighting_avg_bounds hMs hd
  set avg : ι_t → ℝ := fun j ↦
    ProbabilityTheory.sampleMean (fun ℓ : ι_N ↦ weightedNormSq M_s (d ℓ j))
  set maxAvg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |avg j|)
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : ι_t ↦ |avg j|)
  refine ⟨i_max, ?_⟩
  rw [temporalWeighting_def]; dsimp only; change avg i_max / maxAvg + ε_t = 1 + ε_t
  rw [(abs_of_nonneg (havg_nn i_max)).symm.trans hi_max.symm, div_self hmax_pos.ne']

end SmoothnessAndTemporalWeighting

/-! ### 2. Generalized eigenpairs and maximum perturbation directions -/

section MaximumPerturbationDirections

section RetainedModes

variable {ι_z : Type*} [Fintype ι_z]

private lemma quadForm_conj_eigVec_local {M_z V D : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm)
    (x : ι_z → ℝ) :
    x ⬝ᵥ (M_z * V * D * Vᵀ * M_z).mulVec x =
      ((Vᵀ * M_z).mulVec x) ⬝ᵥ D.mulVec ((Vᵀ * M_z).mulVec x) := by
  simp only [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_mul, hMz_symm.eq, Matrix.mul_assoc]

/-- Finset of retained perturbation mode indices `{k | 1 / 10 ≤ (lam k)⁻¹}` whose inverse
generalized eigenvalue is within one order of magnitude of a unit leading eigenvalue. -/
noncomputable def retainedPerturbationModes (lam : ι_z → ℝ) : Finset ι_z :=
  Finset.univ.filter fun k ↦ (1 / 10 : ℝ) ≤ (lam k)⁻¹

@[simp, grind =]
theorem mem_retainedPerturbationModes_iff (lam : ι_z → ℝ) (k : ι_z) :
    k ∈ retainedPerturbationModes lam ↔ (1 / 10 : ℝ) ≤ (lam k)⁻¹ := by
  simp [retainedPerturbationModes]

end RetainedModes

section SpectralPerturbationBounds

variable {ι_z : Type*} [Fintype ι_z] [DecidableEq ι_z]

private lemma dotProduct_diagonal_mulVec_local (d ω : ι_z → ℝ) :
    ω ⬝ᵥ (Matrix.diagonal d).mulVec ω = ∑ i : ι_z, (ω i) ^ 2 * d i := by
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Generalized eigenpair identities for each column `v_k = fun j ↦ V j k` when `Vᵀ M_z V = 1` and
`E_z = M_z V Λ Vᵀ M_z`: `E_z v_k = λ_k M_z v_k` and `(E_z⁻¹ M_z) v_k = λ_k⁻¹ v_k`. -/
theorem genEigenpair_of_decomposition
    {M_z E_z V : Matrix ι_z ι_z ℝ} {lam : ι_z → ℝ}
    (hMz_unit : IsUnit M_z.det) (hV_orth : Vᵀ * M_z * V = 1) (hlam : ∀ i, lam i ≠ 0)
    (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z) (k : ι_z) :
    let v_k : ι_z → ℝ := fun j ↦ V j k
    E_z.mulVec v_k = lam k • M_z.mulVec v_k ∧ (E_z⁻¹ * M_z).mulVec v_k = (lam k)⁻¹ • v_k := by
  intro v_k
  have hvk_eq : v_k = V.mulVec (Pi.single k 1) := by ext j; simp [v_k, Matrix.mulVec_single]
  have hVtM_vk : (Vᵀ * M_z).mulVec v_k = Pi.single k 1 := by
    rw [hvk_eq, Matrix.mulVec_mulVec, hV_orth, Matrix.one_mulVec]
  have hdiag_single (d : ι_z → ℝ) :
      (Matrix.diagonal d).mulVec (Pi.single k 1) = d k • Pi.single k 1 := by
    ext i; by_cases hik : i = k <;> simp [Matrix.mulVec_diagonal, hik]
  refine ⟨?_, ?_⟩
  · calc E_z.mulVec v_k
        = (M_z * V).mulVec ((Matrix.diagonal lam).mulVec ((Vᵀ * M_z).mulVec v_k)) := by
          rw [hEz]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = lam k • M_z.mulVec v_k := by
          rw [hVtM_vk, hdiag_single, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← hvk_eq]
  · calc (E_z⁻¹ * M_z).mulVec v_k
        = V.mulVec ((Matrix.diagonal (fun i ↦ (lam i)⁻¹)).mulVec ((Vᵀ * M_z).mulVec v_k)) := by
          rw [genEigDecomposition_inv hMz_unit hV_orth hlam hEz]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (lam k)⁻¹ • v_k := by rw [hVtM_vk, hdiag_single, Matrix.mulVec_smul, ← hvk_eq]

/-- Spectral expression `‖T_zᵀ M_z Δz‖₂² = α_z * Δzᵀ (M_z V Λ⁻² Vᵀ M_z) Δz` for
`T_z = ellipticFactor α_z E_z M_z` (`α_z ≥ 0`) when `E_z = M_z V Λ Vᵀ M_z` with `Vᵀ M_z V = 1`. -/
theorem perturbationEnergy_eq_spectral
    {α_z : ℝ} (hα_z : 0 ≤ α_z) {M_z E_z V : Matrix ι_z ι_z ℝ} {lam : ι_z → ℝ}
    (hMz : M_z.PosDef) (hV_orth : Vᵀ * M_z * V = 1) (hlam : ∀ i, lam i ≠ 0)
    (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z) (Δz : ι_z → ℝ) :
    let T_z := ellipticFactor α_z E_z M_z
    (T_zᵀ.mulVec (M_z.mulVec Δz)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec Δz)) =
      α_z *
        (Δz ⬝ᵥ (M_z * V * Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ)) * Vᵀ * M_z).mulVec Δz) := by
  intro T_z
  have hMz_unit : IsUnit M_z.det := Matrix.isUnit_iff_isUnit_det _ |>.1 hMz.isUnit
  have hMz_symm : M_z.IsSymm := hMz.isHermitian.isSymm
  have hEz_symm : E_z.IsSymm := by
    rw [Matrix.IsSymm, hEz]
    simp [Matrix.transpose_mul, hMz_symm.eq, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hTz : T_z * T_zᵀ = α_z • (E_z⁻¹ * M_z * E_z⁻¹) := by
    simpa [ellipticCov_def] using ellipticFactor_mul_transpose hα_z hEz_symm hMz.posSemidef
  calc (T_zᵀ.mulVec (M_z.mulVec Δz)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec Δz))
      = ((M_z.mulVec Δz) ᵥ* T_z) ⬝ᵥ T_zᵀ.mulVec (M_z.mulVec Δz) := by rw [← Matrix.mulVec_transpose]
    _ = (M_z.mulVec Δz) ⬝ᵥ T_z.mulVec (T_zᵀ.mulVec (M_z.mulVec Δz)) :=
        (Matrix.dotProduct_mulVec _ T_z _).symm
    _ = (Δz ᵥ* M_z) ⬝ᵥ (T_z * T_zᵀ).mulVec (M_z.mulVec Δz) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose, hMz_symm.eq]
    _ = Δz ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec Δz := by
        rw [← Matrix.dotProduct_mulVec Δz M_z, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = α_z * (Δz ⬝ᵥ
          (M_z * V * Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ)) * Vᵀ * M_z).mulVec Δz) := by
        rw [hTz, (genEigDecomposition_inv_powers hMz_unit hV_orth hlam hEz).1, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        simp only [Matrix.mul_assoc]

/-- Sharp spectral upper bound `‖T_zᵀ M_z Δz‖₂² ≤ α_z * lam_min⁻² * ‖Δz‖_{M_z}²` for
`T_z = ellipticFactor α_z E_z M_z` (`α_z ≥ 0`) when `0 < lam_min` and `∀ i, lam_min ≤ lam i`. -/
theorem perturbationEnergy_le_inv_sq_mul_weightedNormSq
    {α_z : ℝ} (hα_z : 0 ≤ α_z) {M_z E_z V : Matrix ι_z ι_z ℝ} {lam : ι_z → ℝ} {lam_min : ℝ}
    (hMz : M_z.PosDef) (hV_orth : Vᵀ * M_z * V = 1)
    (hlam_min_pos : 0 < lam_min) (hlam_ge : ∀ i, lam_min ≤ lam i)
    (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z) (Δz : ι_z → ℝ) :
    let T_z := ellipticFactor α_z E_z M_z
    (T_zᵀ.mulVec (M_z.mulVec Δz)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec Δz)) ≤
      α_z * lam_min ^ (-2 : ℤ) * weightedNormSq M_z Δz := by
  intro T_z
  have hlam : ∀ i, lam i ≠ 0 := fun i ↦ (lt_of_lt_of_le hlam_min_pos (hlam_ge i)).ne'
  have hMz_symm : M_z.IsSymm := hMz.isHermitian.isSymm
  rw [perturbationEnergy_eq_spectral hα_z hMz hV_orth hlam hEz Δz,
    quadForm_conj_eigVec_local hMz_symm, dotProduct_diagonal_mulVec_local]
  set c : ι_z → ℝ := (Vᵀ * M_z).mulVec Δz
  have hrhs : weightedNormSq M_z Δz = ∑ i : ι_z, (c i) ^ 2 := by
    have hM_eq : M_z = M_z * V * (1 : Matrix ι_z ι_z ℝ) * Vᵀ * M_z := by
      calc M_z = M_z * (V * (Vᵀ * M_z)) := by rw [mul_eq_one_comm.1 hV_orth, Matrix.mul_one]
        _ = M_z * V * 1 * Vᵀ * M_z := by rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h1 : weightedNormSq M_z Δz = c ⬝ᵥ c := by
      rw [weightedNormSq_def]; conv_lhs => rw [hM_eq]
      simpa using quadForm_conj_eigVec_local (V := V) (D := 1) hMz_symm Δz
    simpa [dotProduct, sq] using h1
  rw [hrhs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hα_z
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm (lam_min ^ (-2 : ℤ))]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simpa [zpow_neg] using
    inv_anti₀ (sq_pos_of_pos hlam_min_pos) (pow_le_pow_left₀ hlam_min_pos.le (hlam_ge i) 2)

/-- Attainment on `v_k = fun j ↦ V j k`: `‖v_k‖_{M_z}² = 1` and
`‖T_zᵀ M_z v_k‖₂² = α_z * (lam k)⁻²` for `T_z = ellipticFactor α_z E_z M_z` (`α_z ≥ 0`). -/
theorem perturbationEnergy_eigenvector
    {α_z : ℝ} (hα_z : 0 ≤ α_z) {M_z E_z V : Matrix ι_z ι_z ℝ} {lam : ι_z → ℝ}
    (hMz : M_z.PosDef) (hV_orth : Vᵀ * M_z * V = 1) (hlam : ∀ i, lam i ≠ 0)
    (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z) (k : ι_z) :
    let v_k : ι_z → ℝ := fun j ↦ V j k
    let T_z := ellipticFactor α_z E_z M_z
    weightedNormSq M_z v_k = 1 ∧
      (T_zᵀ.mulVec (M_z.mulVec v_k)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec v_k)) =
        α_z * (lam k) ^ (-2 : ℤ) := by
  intro v_k T_z
  have hvk_eq : v_k = V.mulVec (Pi.single k 1) := by ext j; simp [v_k, Matrix.mulVec_single]
  have hVtM_vk : (Vᵀ * M_z).mulVec v_k = Pi.single k 1 := by
    rw [hvk_eq, Matrix.mulVec_mulVec, hV_orth, Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · calc weightedNormSq M_z v_k
        = ((Pi.single k 1) ᵥ* Vᵀ) ⬝ᵥ M_z.mulVec (V.mulVec (Pi.single k 1)) := by
          rw [weightedNormSq_def, hvk_eq, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = (Pi.single k 1) ⬝ᵥ (Vᵀ * M_z * V).mulVec (Pi.single k 1) := by
          rw [← Matrix.dotProduct_mulVec (Pi.single k 1) Vᵀ, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec]
      _ = 1 := by rw [hV_orth, Matrix.one_mulVec]; simp [dotProduct_single]
  · rw [perturbationEnergy_eq_spectral hα_z hMz hV_orth hlam hEz v_k,
      quadForm_conj_eigVec_local hMz.isHermitian.isSymm, hVtM_vk]
    simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]

/-- Every retained mode `k ∈ retainedPerturbationModes lam` has perturbation energy
`≥ α_z * (1 / 100)` for `T_z = ellipticFactor α_z E_z M_z` (`α_z ≥ 0`). -/
theorem perturbationEnergy_ge_of_mem_retainedPerturbationModes
    {α_z : ℝ} (hα_z : 0 ≤ α_z) {M_z E_z V : Matrix ι_z ι_z ℝ} {lam : ι_z → ℝ}
    (hMz : M_z.PosDef) (hV_orth : Vᵀ * M_z * V = 1) (hlam : ∀ i, lam i ≠ 0)
    (hEz : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z)
    {k : ι_z} (hk : k ∈ retainedPerturbationModes lam) :
    let v_k : ι_z → ℝ := fun j ↦ V j k
    let T_z := ellipticFactor α_z E_z M_z
    α_z * (1 / 100 : ℝ) ≤ (T_zᵀ.mulVec (M_z.mulVec v_k)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec v_k)) := by
  intro v_k T_z
  rw [(perturbationEnergy_eigenvector hα_z hMz hV_orth hlam hEz k).2]
  refine mul_le_mul_of_nonneg_left ?_ hα_z
  have hk_ge : (1 / 10 : ℝ) ≤ (lam k)⁻¹ := (mem_retainedPerturbationModes_iff lam k).mp hk
  calc (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 := by norm_num
    _ ≤ ((lam k)⁻¹) ^ 2 := pow_le_pow_left₀ (by norm_num) hk_ge 2
    _ = (lam k) ^ (-2 : ℤ) := by simp [zpow_neg, inv_pow]

end SpectralPerturbationBounds

end MaximumPerturbationDirections

/-! ### 3. Empirical correlation length estimation -/

section EmpiricalCorrelationLength

private lemma abs_sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |∑ i ∈ s, a i * b i| ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hlagrange : 2 * ((∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 := by
    have h1 : ∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2 =
        (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i ∈ s, ∑ j ∈ s, a j ^ 2 * b i ^ 2 =
        (∑ j ∈ s, a j ^ 2) * (∑ i ∈ s, b i ^ 2) := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h3 : ∑ i ∈ s, ∑ j ∈ s, 2 * ((a i * b i) * (a j * b j)) =
        2 * (∑ i ∈ s, a i * b i) ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hexp : ∀ i j : ι, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j)) := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]; ring
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Empirical shifted sample covariance `(1 / (|ι| - 1)) ∑ i, (f i - f̄) (f_shift i - f̄)` centered
at `f̄ = ProbabilityTheory.sampleMean f`. -/
noncomputable def shiftedSampleCovariance {ι : Type*} [Fintype ι] (f f_shift : ι → ℝ) : ℝ :=
  (∑ i : ι, (f i - ProbabilityTheory.sampleMean f) *
    (f_shift i - ProbabilityTheory.sampleMean f)) / ((Fintype.card ι : ℝ) - 1)

theorem shiftedSampleCovariance_def {ι : Type*} [Fintype ι] (f f_shift : ι → ℝ) :
    shiftedSampleCovariance f f_shift =
      (∑ i : ι, (f i - ProbabilityTheory.sampleMean f) *
        (f_shift i - ProbabilityTheory.sampleMean f)) / ((Fintype.card ι : ℝ) - 1) := by rfl

/-- At zero shift, `shiftedSampleCovariance f f = ProbabilityTheory.unbiasedSampleVariance f`. -/
@[simp, grind =]
theorem shiftedSampleCovariance_self {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    shiftedSampleCovariance f f = ProbabilityTheory.unbiasedSampleVariance f := by
  rw [shiftedSampleCovariance_def, ProbabilityTheory.unbiasedSampleVariance_def]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ ↦ (sq _).symm)

/-- Empirical shifted autocorrelation `shiftedSampleCovariance f f_shift / unbiasedSampleVariance f`
normalizing the shifted covariance by the unbiased sample variance. -/
noncomputable def shiftedAutocorrelation {ι : Type*} [Fintype ι] (f f_shift : ι → ℝ) : ℝ :=
  shiftedSampleCovariance f f_shift / ProbabilityTheory.unbiasedSampleVariance f

theorem shiftedAutocorrelation_def {ι : Type*} [Fintype ι] (f f_shift : ι → ℝ) :
    shiftedAutocorrelation f f_shift =
      shiftedSampleCovariance f f_shift / ProbabilityTheory.unbiasedSampleVariance f := by rfl

/-- For `2 ≤ Fintype.card ι` and non-constant `f`, `0 < unbiasedSampleVariance f` and
`shiftedAutocorrelation f f = 1`. -/
theorem shiftedAutocorrelation_self {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {f : ι → ℝ} (hf : ∃ i j, f i ≠ f j) :
    0 < ProbabilityTheory.unbiasedSampleVariance f ∧ shiftedAutocorrelation f f = 1 := by
  have hne : ProbabilityTheory.unbiasedSampleVariance f ≠ 0 := fun h0 ↦ by
    rcases hf with ⟨i, j, hij⟩
    exact hij ((ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff hcard f).mp h0 i j)
  have hpos : 0 < ProbabilityTheory.unbiasedSampleVariance f :=
    lt_of_le_of_ne (ProbabilityTheory.unbiasedSampleVariance_nonneg f) hne.symm
  exact ⟨hpos, by rw [shiftedAutocorrelation_def, shiftedSampleCovariance_self, div_self hpos.ne']⟩

/-- Cauchy–Schwarz bound `|shiftedAutocorrelation f (f ∘ e)| ≤ 1` for any permutation `e : ι ≃ ι`
when `2 ≤ Fintype.card ι` and `f` is non-constant. -/
theorem abs_shiftedAutocorrelation_comp_equiv_le_one {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {f : ι → ℝ} (hf : ∃ i j, f i ≠ f j) (e : ι ≃ ι) :
    |shiftedAutocorrelation f (f ∘ e)| ≤ 1 := by
  have hvar_pos := (shiftedAutocorrelation_self hcard hf).1
  have hden_pos : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hcard; linarith
  set m : ℝ := ProbabilityTheory.sampleMean f
  have hcs := abs_sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ f i - m) (fun i ↦ f (e i) - m)
  rw [e.sum_comp fun j ↦ (f j - m) ^ 2,
    Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hcs
  have hcov_le : |shiftedSampleCovariance f (f ∘ e)| ≤
      ProbabilityTheory.unbiasedSampleVariance f := by
    rw [shiftedSampleCovariance_def, ProbabilityTheory.unbiasedSampleVariance_def, abs_div,
      abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right hcs hden_pos.le
  rw [shiftedAutocorrelation_def, abs_div, abs_of_pos hvar_pos]
  exact (div_le_one hvar_pos).mpr hcov_le

/-- In-domain subset shifted sample covariance over `s : Finset ι` centered at the global sample
mean `ProbabilityTheory.sampleMean f` with denominator `|s| - 1`. -/
noncomputable def subsetShiftedCovariance {ι : Type*} [Fintype ι] (s : Finset ι)
    (f f_shift : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (f i - ProbabilityTheory.sampleMean f) *
    (f_shift i - ProbabilityTheory.sampleMean f)) / ((s.card : ℝ) - 1)

theorem subsetShiftedCovariance_def {ι : Type*} [Fintype ι] (s : Finset ι) (f f_shift : ι → ℝ) :
    subsetShiftedCovariance s f f_shift =
      (∑ i ∈ s, (f i - ProbabilityTheory.sampleMean f) *
        (f_shift i - ProbabilityTheory.sampleMean f)) / ((s.card : ℝ) - 1) := by rfl

/-- In-domain subset shifted autocorrelation `subsetShiftedCovariance / unbiasedSampleVariance`. -/
noncomputable def subsetShiftedAutocorrelation {ι : Type*} [Fintype ι] (s : Finset ι)
    (f f_shift : ι → ℝ) : ℝ :=
  subsetShiftedCovariance s f f_shift / ProbabilityTheory.unbiasedSampleVariance f

theorem subsetShiftedAutocorrelation_def {ι : Type*} [Fintype ι] (s : Finset ι)
    (f f_shift : ι → ℝ) :
    subsetShiftedAutocorrelation s f f_shift =
      subsetShiftedCovariance s f f_shift / ProbabilityTheory.unbiasedSampleVariance f := by rfl

/-- On `s = Finset.univ`, `subsetShiftedAutocorrelation` recovers `shiftedAutocorrelation`. -/
@[simp, grind =]
theorem subsetShiftedAutocorrelation_univ {ι : Type*} [Fintype ι] (f f_shift : ι → ℝ) :
    subsetShiftedAutocorrelation Finset.univ f f_shift = shiftedAutocorrelation f f_shift := by
  simp [subsetShiftedAutocorrelation_def, subsetShiftedCovariance_def,
    shiftedAutocorrelation_def, shiftedSampleCovariance_def]

/-- Parallel-axis decomposition of `subsetShiftedCovariance s f f` (`2 ≤ s.card`) into
`ProbabilityTheory.besselSampleVariance s f` plus the squared subset-mean shift from
`ProbabilityTheory.finsetSampleMean s f` to `ProbabilityTheory.sampleMean f`. -/
theorem subsetShiftedCovariance_self_eq_besselSampleVariance_add {ι : Type*} [Fintype ι]
    {s : Finset ι} (hs : 2 ≤ s.card) (f : ι → ℝ) :
    subsetShiftedCovariance s f f =
      ProbabilityTheory.besselSampleVariance s f +
        ((s.card : ℝ) / ((s.card : ℝ) - 1)) *
          (ProbabilityTheory.finsetSampleMean s f - ProbabilityTheory.sampleMean f) ^ 2 := by
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  set m_s : ℝ := ProbabilityTheory.finsetSampleMean s f
  set m : ℝ := ProbabilityTheory.sampleMean f
  have hsum_zero : ∑ i ∈ s, (f i - m_s) = 0 :=
    ProbabilityTheory.sum_sub_finsetSampleMean_eq_zero hs_ne f
  have hnum : ∑ i ∈ s, (f i - m) * (f i - m) =
      (∑ i ∈ s, (f i - m_s) ^ 2) + (s.card : ℝ) * (m_s - m) ^ 2 := by
    have hexp : ∀ i : ι, (f i - m) * (f i - m) =
        (f i - m_s) ^ 2 + 2 * (m_s - m) * (f i - m_s) + (m_s - m) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  rw [subsetShiftedCovariance_def, ProbabilityTheory.besselSampleVariance_def, hnum, add_div,
    mul_div_right_comm]

/-- Cauchy–Schwarz bound on `|subsetShiftedCovariance s f f_shift|` whenever `2 ≤ s.card`. -/
theorem abs_subsetShiftedCovariance_le {ι : Type*} [Fintype ι] {s : Finset ι}
    (hs : 2 ≤ s.card) (f f_shift : ι → ℝ) :
    |subsetShiftedCovariance s f f_shift| ≤
      (Real.sqrt (∑ i ∈ s, (f i - ProbabilityTheory.sampleMean f) ^ 2) *
        Real.sqrt (∑ i ∈ s, (f_shift i - ProbabilityTheory.sampleMean f) ^ 2)) /
        ((s.card : ℝ) - 1) := by
  have hden_pos : 0 < (s.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s.card : ℝ) := Nat.cast_le.mpr hs; linarith
  rw [subsetShiftedCovariance_def, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right
    (abs_sum_mul_le_sqrt_mul_sqrt s (fun i ↦ f i - ProbabilityTheory.sampleMean f)
      (fun i ↦ f_shift i - ProbabilityTheory.sampleMean f))
    hden_pos.le

/-- Empirical correlation length `(Nat.find hcross : ℝ) * Δκ` at the first `0.1`-crossing step of a
stepwise autocorrelation sequence `ρ_step`. -/
noncomputable def estimatedCorrelationLength (Δκ : ℝ) (ρ_step : ℕ → ℝ)
    (hcross : ∃ k : ℕ, ρ_step k ≤ 1 / 10) : ℝ :=
  (Nat.find hcross : ℝ) * Δκ

theorem estimatedCorrelationLength_def (Δκ : ℝ) (ρ_step : ℕ → ℝ)
    (hcross : ∃ k : ℕ, ρ_step k ≤ 1 / 10) :
    estimatedCorrelationLength Δκ ρ_step hcross = (Nat.find hcross : ℝ) * Δκ := by rfl

/-- Stopping-time specification of `estimatedCorrelationLength`: when `0 < Δκ` and `ρ_step 0 = 1`,
`0 < Nat.find hcross`, `0 < estimatedCorrelationLength Δκ ρ_step hcross`,
`ρ_step (Nat.find hcross) ≤ 1 / 10`, and `∀ j < Nat.find hcross, 1 / 10 < ρ_step j`. -/
theorem estimatedCorrelationLength_spec {Δκ : ℝ} (hΔκ : 0 < Δκ) {ρ_step : ℕ → ℝ}
    (h0 : ρ_step 0 = 1) (hcross : ∃ k : ℕ, ρ_step k ≤ 1 / 10) :
    0 < Nat.find hcross ∧
      0 < estimatedCorrelationLength Δκ ρ_step hcross ∧
      ρ_step (Nat.find hcross) ≤ 1 / 10 ∧
      (∀ j < Nat.find hcross, 1 / 10 < ρ_step j) := by
  have hk_le : ρ_step (Nat.find hcross) ≤ 1 / 10 := Nat.find_spec hcross
  have hk_pos : 0 < Nat.find hcross := Nat.pos_of_ne_zero fun heq ↦ by
    rw [heq, h0] at hk_le; norm_num at hk_le
  exact ⟨hk_pos,
    by rw [estimatedCorrelationLength_def]; exact mul_pos (Nat.cast_pos.mpr hk_pos) hΔκ,
    hk_le, fun j hj ↦ lt_of_not_ge (Nat.find_min hcross hj)⟩

/-- Finset of nodal indices `{i | x i + κ ∈ Ω}` whose shifted evaluation point remains inside the
spatial/temporal domain `Ω` (omitting out-of-domain boundary shifts as in Algorithm 1). -/
noncomputable def inDomainNodes {ι : Type*} [Fintype ι] (Ω : Set ℝ) (x : ι → ℝ) (κ : ℝ) :
    Finset ι :=
  let _ : DecidablePred (fun i : ι ↦ x i + κ ∈ Ω) := Classical.decPred _
  Finset.univ.filter fun i ↦ x i + κ ∈ Ω

@[simp, grind =]
theorem mem_inDomainNodes_iff {ι : Type*} [Fintype ι] (Ω : Set ℝ) (x : ι → ℝ) (κ : ℝ) (i : ι) :
    i ∈ inDomainNodes Ω x κ ↔ x i + κ ∈ Ω := by
  classical simp [inDomainNodes]

/-- Step-`k` empirical autocorrelation of nodal data `(x, f)` with interpolant `f_hat` and distance
increment `Δκ` on domain `Ω`, evaluating `subsetShiftedAutocorrelation` over `inDomainNodes`. -/
noncomputable def nodalAutocorrelationStep {ι : Type*} [Fintype ι] (Ω : Set ℝ)
    (x f : ι → ℝ) (f_hat : ℝ → ℝ) (Δκ : ℝ) (k : ℕ) : ℝ :=
  subsetShiftedAutocorrelation (inDomainNodes Ω x ((k : ℝ) * Δκ)) f
    (fun i ↦ f_hat (x i + (k : ℝ) * Δκ))

theorem nodalAutocorrelationStep_def {ι : Type*} [Fintype ι] (Ω : Set ℝ)
    (x f : ι → ℝ) (f_hat : ℝ → ℝ) (Δκ : ℝ) (k : ℕ) :
    nodalAutocorrelationStep Ω x f f_hat Δκ k =
      subsetShiftedAutocorrelation (inDomainNodes Ω x ((k : ℝ) * Δκ)) f
        (fun i ↦ f_hat (x i + (k : ℝ) * Δκ)) := by rfl

/-- At `k = 0`, whenever `2 ≤ Fintype.card ι`, `f` is non-constant, all nodes lie in `Ω`, and
`f_hat` interpolates `(x, f)` (`∀ i, f_hat (x i) = f i`), `nodalAutocorrelationStep` equals `1`. -/
theorem nodalAutocorrelationStep_zero {ι : Type*} [Fintype ι] {Ω : Set ℝ} {x f : ι → ℝ}
    {f_hat : ℝ → ℝ} (hcard : 2 ≤ Fintype.card ι) (hf : ∃ i j, f i ≠ f j)
    (hx : ∀ i, x i ∈ Ω) (hinterp : ∀ i, f_hat (x i) = f i) (Δκ : ℝ) :
    nodalAutocorrelationStep Ω x f f_hat Δκ 0 = 1 := by
  have huniv : inDomainNodes Ω x ((0 : ℕ) * Δκ) = Finset.univ := by
    ext i; simp [hx i]
  have hf_eq : (fun i ↦ f_hat (x i + (0 : ℕ) * Δκ)) = f := funext fun i ↦ by simp [hinterp i]
  rw [nodalAutocorrelationStep_def, huniv, hf_eq, subsetShiftedAutocorrelation_univ,
    (shiftedAutocorrelation_self hcard hf).2]

/-- End-to-end empirical correlation length of nodal data `(x, f)` on domain `Ω` with interpolant
`f_hat` and step `Δκ` at the first step `k` retaining at least two in-domain shifted nodes
(`2 ≤ (inDomainNodes Ω x ((k : ℝ) * Δκ)).card`) with `nodalAutocorrelationStep ≤ 1 / 10`. -/
noncomputable def nodalCorrelationLength {ι : Type*} [Fintype ι] (Ω : Set ℝ)
    (x f : ι → ℝ) (f_hat : ℝ → ℝ) (Δκ : ℝ)
    (hcross : ∃ k : ℕ, 2 ≤ (inDomainNodes Ω x ((k : ℝ) * Δκ)).card ∧
      nodalAutocorrelationStep Ω x f f_hat Δκ k ≤ 1 / 10) : ℝ :=
  (Nat.find hcross : ℝ) * Δκ

theorem nodalCorrelationLength_def {ι : Type*} [Fintype ι] (Ω : Set ℝ)
    (x f : ι → ℝ) (f_hat : ℝ → ℝ) (Δκ : ℝ)
    (hcross : ∃ k : ℕ, 2 ≤ (inDomainNodes Ω x ((k : ℝ) * Δκ)).card ∧
      nodalAutocorrelationStep Ω x f f_hat Δκ k ≤ 1 / 10) :
    nodalCorrelationLength Ω x f f_hat Δκ hcross = (Nat.find hcross : ℝ) * Δκ := by rfl

/-- End-to-end specification of `nodalCorrelationLength`: for `2 ≤ Fintype.card ι`, non-constant
`f`, in-domain nodes `x i ∈ Ω`, exact nodal interpolant `f_hat (x i) = f i`, and `Δκ ∈ (0, 1)`, the
returned correlation length is strictly positive and realizes the first valid `0.1`-threshold
crossing with at least two in-domain shifted nodes (`2 ≤ card`). -/
theorem nodalCorrelationLength_spec {ι : Type*} [Fintype ι] {Ω : Set ℝ} {x f : ι → ℝ}
    {f_hat : ℝ → ℝ} (hcard : 2 ≤ Fintype.card ι) (hf : ∃ i j, f i ≠ f j)
    (hx : ∀ i, x i ∈ Ω) (hinterp : ∀ i, f_hat (x i) = f i)
    {Δκ : ℝ} (hΔκ : Δκ ∈ Set.Ioo (0 : ℝ) 1)
    (hcross : ∃ k : ℕ, 2 ≤ (inDomainNodes Ω x ((k : ℝ) * Δκ)).card ∧
      nodalAutocorrelationStep Ω x f f_hat Δκ k ≤ 1 / 10) :
    0 < Nat.find hcross ∧
      0 < nodalCorrelationLength Ω x f f_hat Δκ hcross ∧
      2 ≤ (inDomainNodes Ω x ((Nat.find hcross : ℝ) * Δκ)).card ∧
      nodalAutocorrelationStep Ω x f f_hat Δκ (Nat.find hcross) ≤ 1 / 10 ∧
      (∀ j < Nat.find hcross, 2 ≤ (inDomainNodes Ω x ((j : ℝ) * Δκ)).card →
        1 / 10 < nodalAutocorrelationStep Ω x f f_hat Δκ j) := by
  have hk_spec := Nat.find_spec hcross
  have hk_pos : 0 < Nat.find hcross := Nat.pos_of_ne_zero fun heq ↦ by
    have h0 : nodalAutocorrelationStep Ω x f f_hat Δκ 0 = 1 :=
      nodalAutocorrelationStep_zero hcard hf hx hinterp Δκ
    have hle := hk_spec.2
    rw [heq, h0] at hle
    norm_num at hle
  refine ⟨hk_pos, ?_, hk_spec.1, hk_spec.2, fun j hj hcardj ↦ ?_⟩
  · rw [nodalCorrelationLength_def]
    exact mul_pos (Nat.cast_pos.mpr hk_pos) hΔκ.1
  · by_contra hle
    exact Nat.find_min hcross hj ⟨hcardj, not_lt.mp hle⟩

end EmpiricalCorrelationLength

/-! ### 4. Unified non-diagonal intended-domain witness -/

section Witness

/-- Unified non-degenerate intended-domain witness on `ℝ²` (`ι_u = Fin 2`, `ι_z = Fin 2`) with
strictly non-diagonal positive-definite mass matrices `M_u = Matrix.of ![![2, 1], ![1, 2]]` and
`M_z = Matrix.of ![![2, 3], ![3, 5]]`, strictly non-diagonal positive-semidefinite stiffness matrix
`K_z = Matrix.of ![![19, 38], ![38, 76]]`, elliptic operators `E_u = Matrix.of ![![3, 1], ![1, 3]]`
and `E_z = stationaryOperator 1 K_z M_z`, `M_z`-orthonormal eigenvector matrix
`V = Matrix.of ![![2, -1], ![-1, 1]]` with distinct generalized eigenvalues `lam = ![1, 20]`,
`z̃ = ![1, 1]`, `d₁ = ![1, -1]`, transient snapshots `d_trans`, and nodal data on `(0, 1)`.
Verifies jointly on a single non-diagonal problem instance:
1. Interpolation null-space dimension `4` (`N = 1`) and Moore–Penrose interpolation,
2. Expected squared increment ratio identity and `α_u`, `α_z` nested calibration to `γ² = 3`,
3. Generalized eigendecomposition `E_z = M_z V Λ Vᵀ M_z`, spectral ratio expectation in `(0, 1)`,
   maximum perturbation energy attainment on `v₀`, and `0.1`-threshold mode filtering,
4. Temporal variance weighting bounds and end-to-end nodal correlation length estimation on
   `Ω = (0, 1)`. -/
theorem joint_main_theorems_witness :
    let M_u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let E_u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]
    let M_z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3], ![3, 5]]
    let K_z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![19, 38], ![38, 76]]
    let E_z : Matrix (Fin 2) (Fin 2) ℝ := stationaryOperator 1 K_z M_z
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 1]]
    let lam : Fin 2 → ℝ := ![1, 20]
    let z_tilde : Fin 2 → ℝ := ![1, 1]
    let d₁ : Fin 2 → ℝ := ![1, -1]
    let α_u := initAlphaU M_u E_u d₁
    let α_z := initAlphaZ M_u M_z E_z z_tilde d₁ 3
    let T_θ := priorFactor (ellipticFactor α_u E_u M_u) (ellipticFactor α_z E_z M_z) M_z z_tilde
    let d_trans : Fin 2 → Fin 2 → Fin 2 → ℝ := fun ℓ t _ ↦ if ℓ = 0 ∧ t = 1 then 1 else 0
    let x_nodal : Fin 3 → ℝ := ![1 / 6, 2 / 6, 3 / 6]
    let f_hat : ℝ → ℝ := fun t ↦ (6 * t - 1) * (6 * t - 2) * (4 - 6 * t)
    let f : Fin 3 → ℝ := ![0, 0, 2]
    M_u.PosDef ∧ M_z.PosDef ∧ K_z.PosSemidef ∧
      Vᵀ * M_z * V = 1 ∧
      E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z ∧
      Module.finrank ℝ (interpSubspace (ι_u := Fin 2) M_z (fun _ : Fin 1 ↦ z_tilde)) = 4 ∧
      0 < α_u ∧ 0 < α_z ∧
      (∫ ω : EuclideanSpace ℝ (Fin 2 ⊕ (Fin 2 × Fin 2)),
          weightedNormSq M_u
            (delta M_z (z_tilde + z_tilde) (T_θ.mulVec ω.ofLp) -
              delta M_z z_tilde (T_θ.mulVec ω.ofLp))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2 ⊕ (Fin 2 × Fin 2))))) /
        (∫ ω : EuclideanSpace ℝ (Fin 2 ⊕ (Fin 2 × Fin 2)),
          weightedNormSq M_u (delta M_z z_tilde (T_θ.mulVec ω.ofLp))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2 ⊕ (Fin 2 × Fin 2))))) =
        α_z * (z_tilde ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec z_tilde) ∧
      (∫ ω_z : EuclideanSpace ℝ (Fin 2),
          (∫ ω_θ : EuclideanSpace ℝ (Fin 2 ⊕ (Fin 2 × Fin 2)), weightedNormSq M_u
            (delta M_z (z_tilde + rescaledPerturbation M_z E_z z_tilde ω_z.ofLp)
                (T_θ.mulVec ω_θ.ofLp) -
              delta M_z z_tilde (T_θ.mulVec ω_θ.ofLp))
            ∂(stdGaussian (EuclideanSpace ℝ (Fin 2 ⊕ (Fin 2 × Fin 2)))))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = 3) ∧
      (∫ ω_z : EuclideanSpace ℝ (Fin 2),
          (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ω_z.ofLp) /
            (ω_z.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ω_z.ofLp)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2)))) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (((ellipticFactor α_z E_z M_z)ᵀ.mulVec (M_z.mulVec (fun j ↦ V j 0))) ⬝ᵥ
        ((ellipticFactor α_z E_z M_z)ᵀ.mulVec (M_z.mulVec (fun j ↦ V j 0))) = α_z) ∧
      (0 : Fin 2) ∈ retainedPerturbationModes lam ∧
      (1 : Fin 2) ∉ retainedPerturbationModes lam ∧
      (∀ t, temporalWeighting M_z d_trans (1 / 100) t ∈ Set.Icc (1 / 100) (1 + 1 / 100)) ∧
      (∃ hcross : ∃ k : ℕ,
          2 ≤ (inDomainNodes (Set.Ioo 0 1) x_nodal ((k : ℝ) * (1 / 6))).card ∧
          nodalAutocorrelationStep (Set.Ioo 0 1) x_nodal f f_hat (1 / 6) k ≤ 1 / 10,
        nodalCorrelationLength (Set.Ioo 0 1) x_nodal f f_hat (1 / 6) hcross = 1 / 6) ∧
      |shiftedAutocorrelation f (f ∘ Equiv.swap 0 2)| ≤ 1 := by
  intro M_u E_u M_z K_z E_z V lam z_tilde d₁ α_u α_z T_θ d_trans x_nodal f_hat f
  have hMu_pd : M_u.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [M_u]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, M_u, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : x 0 * (2 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 2 * x 1) =
          (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by ring
      rw [hsq]
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
        rw [hx0]; linarith [sq_pos_of_ne_zero hx1]
      · linarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  have hEu_pd : E_u.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [E_u]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, E_u, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : x 0 * (3 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 3 * x 1) =
          (x 0 + x 1) ^ 2 + 2 * x 0 ^ 2 + 2 * x 1 ^ 2 := by ring
      rw [hsq]
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
        rw [hx0]; linarith [sq_pos_of_ne_zero hx1]
      · linarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  have hMz_pd : M_z.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [M_z]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, M_z, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : x 0 * (2 * x 0 + 3 * x 1) + x 1 * (3 * x 0 + 5 * x 1) =
          (x 0 + x 1) ^ 2 + (x 0 + 2 * x 1) ^ 2 := by ring
      rw [hsq]
      by_cases hx1 : x 0 + x 1 = 0
      · have hx2 : x 0 + 2 * x 1 ≠ 0 :=
          fun h2 ↦ hx (by ext i; fin_cases i <;> simp <;> linarith)
        rw [hx1]; linarith [sq_pos_of_ne_zero hx2]
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx1) (sq_nonneg _)
  have hKz_psd : K_z.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [K_z]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, K_z, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : x 0 * (19 * x 0 + 38 * x 1) + x 1 * (38 * x 0 + 76 * x 1) =
          19 * (x 0 + 2 * x 1) ^ 2 := by ring
      rw [hsq]; positivity
  have hEz_pd : E_z.PosDef := posDef_stationaryOperator zero_le_one hKz_psd hMz_pd
  have hV_orth : Vᵀ * M_z * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, M_z, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hEz_eq : E_z = M_z * V * Matrix.diagonal lam * Vᵀ * M_z := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [E_z, stationaryOperator_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        K_z, M_z, V, lam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hEu_unit : IsUnit E_u.det := (Matrix.isUnit_iff_isUnit_det _).1 hEu_pd.isUnit
  have hEz_unit : IsUnit E_z.det := (Matrix.isUnit_iff_isUnit_det _).1 hEz_pd.isUnit
  have hMz_unit : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det _).1 hMz_pd.isUnit
  have hz_ne : z_tilde ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [z_tilde] at this
  have hd₁_ne : d₁ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [d₁] at this
  have hz_aff : AffineIndependent ℝ (fun _ : Fin 1 ↦ z_tilde) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
    intro g _ ⟨j, hj⟩; fin_cases j; exact absurd rfl hj
  have hfinrank :
      Module.finrank ℝ (interpSubspace (ι_u := Fin 2) M_z (fun _ : Fin 1 ↦ z_tilde)) = 4 := by
    simpa using (finrank_interpSubspace (ι_u := Fin 2) hMz_unit hz_aff).2
  have hαu_pos : 0 < α_u := initAlphaU_pos hMu_pd hEu_pd.isHermitian.isSymm hEu_unit hd₁_ne
  have hαz_pos : 0 < α_z :=
    initAlphaZ_pos hMu_pd hMz_pd hEz_pd.isHermitian.isSymm hEz_unit hz_ne hd₁_ne (by norm_num)
  have hthm3 := (ratio_expected_delta_diff_weightedNormSq hαu_pos hαz_pos.le hMu_pd
    hEu_pd.isHermitian.isSymm hEu_unit hMz_pd.posSemidef hEz_pd.isHermitian.isSymm
    z_tilde z_tilde).2
  have hcalib := integral_nested_delta_diff_eq_gammaSq hMu_pd hEu_pd.isHermitian.isSymm hEu_unit
    hMz_pd hEz_pd.isHermitian.isSymm hEz_unit hz_ne hd₁_ne (by norm_num : (0 : ℝ) ≤ 3)
  have hspec := integral_spectralRatio_mem_Ioo (lam := lam)
    (fun i : Fin 2 ↦ by fin_cases i <;> norm_num [lam]) ⟨1, by norm_num [lam]⟩
  have hpert0 :
      ((ellipticFactor α_z E_z M_z)ᵀ.mulVec (M_z.mulVec (fun j ↦ V j 0))) ⬝ᵥ
        ((ellipticFactor α_z E_z M_z)ᵀ.mulVec (M_z.mulVec (fun j ↦ V j 0))) = α_z := by
    simpa [lam] using (perturbationEnergy_eigenvector hαz_pos.le hMz_pd hV_orth
      (fun i ↦ by fin_cases i <;> norm_num [lam]) hEz_eq 0).2
  have hret0 : (0 : Fin 2) ∈ retainedPerturbationModes lam := by
    rw [mem_retainedPerturbationModes_iff]; norm_num [lam]
  have hret1 : (1 : Fin 2) ∉ retainedPerturbationModes lam := by
    rw [mem_retainedPerturbationModes_iff]; norm_num [lam]
  have hd_trans : ∃ ℓ t, d_trans ℓ t ≠ 0 :=
    ⟨0, 1, fun h ↦ by simpa [d_trans] using congrFun h 0⟩
  have hf_ne : ∃ i j : Fin 3, f i ≠ f j := ⟨0, 2, by norm_num [f]⟩
  have hcard3 : 2 ≤ Fintype.card (Fin 3) := by decide
  have hx_in (i : Fin 3) : x_nodal i ∈ Set.Ioo (0 : ℝ) 1 := by fin_cases i <;> norm_num [x_nodal]
  have hinterp (i : Fin 3) : f_hat (x_nodal i) = f i := by
    fin_cases i <;> norm_num [x_nodal, f_hat, f]
  have huniv1 : inDomainNodes (Set.Ioo 0 1) x_nodal ((1 : ℕ) * (1 / 6 : ℝ)) = Finset.univ := by
    ext i; simp only [mem_inDomainNodes_iff, Finset.mem_univ, iff_true]
    fin_cases i <;> norm_num [x_nodal]
  have hcard1 : 2 ≤ (inDomainNodes (Set.Ioo 0 1) x_nodal ((1 : ℕ) * (1 / 6 : ℝ))).card := by
    rw [huniv1]; decide
  have hstep1 : nodalAutocorrelationStep (Set.Ioo 0 1) x_nodal f f_hat (1 / 6) 1 ≤ 1 / 10 := by
    rw [nodalAutocorrelationStep_def, huniv1, subsetShiftedAutocorrelation_univ,
      shiftedAutocorrelation_def, shiftedSampleCovariance_def,
      ProbabilityTheory.unbiasedSampleVariance_def, ProbabilityTheory.sampleMean_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [x_nodal, f_hat, f]
  have hcross : ∃ k : ℕ,
      2 ≤ (inDomainNodes (Set.Ioo 0 1) x_nodal ((k : ℝ) * (1 / 6))).card ∧
      nodalAutocorrelationStep (Set.Ioo 0 1) x_nodal f f_hat (1 / 6) k ≤ 1 / 10 :=
    ⟨1, hcard1, hstep1⟩
  have hn_spec := nodalCorrelationLength_spec hcard3 hf_ne hx_in hinterp
    (by norm_num : (1 / 6 : ℝ) ∈ Set.Ioo 0 1) hcross
  have hfind_eq1 : Nat.find hcross = 1 :=
    le_antisymm (Nat.find_min' hcross ⟨hcard1, hstep1⟩) hn_spec.1
  have hcorr_len : nodalCorrelationLength (Set.Ioo 0 1) x_nodal f f_hat (1 / 6) hcross = 1 / 6 := by
    rw [nodalCorrelationLength_def, hfind_eq1]; norm_num
  exact ⟨hMu_pd, hMz_pd, hKz_psd, hV_orth, hEz_eq, hfinrank, hαu_pos, hαz_pos, hthm3, hcalib,
    hspec, hpert0, hret0, hret1, temporalWeighting_mem_Icc hMz_pd hd_trans (1 / 100),
    ⟨hcross, hcorr_len⟩,
    abs_shiftedAutocorrelation_comp_equiv_le_one hcard3 hf_ne (Equiv.swap 0 2)⟩

end Witness

end Papers.arxiv_2504_19812
