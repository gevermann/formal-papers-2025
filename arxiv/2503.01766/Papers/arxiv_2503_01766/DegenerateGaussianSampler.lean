module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2503_01766.DegenerateSubspaceRecovery
public import Papers.arxiv_2503_01766.DivergenceAndPrivacy
public import Papers.arxiv_2503_01766.EstimatorDefs
public import Papers.arxiv_2503_01766.MainTheorem
public import Papers.arxiv_2503_01766.PTRMechanism

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Rank-Deficient Gaussian Sampling via Private Subspace Identification (Remark 4.2)

This module formalizes Remark 4.2 (`sampling_algo.tex`, lines
69–76) of *Optimal Differentially Private Sampling of Unbounded Gaussians*
(`arXiv:2503.01766v1`) under standard Lean axioms, extending Theorem 4.1 (`main_thm_formal`) from
positive-definite covariances $\Sigma \succ 0$ to arbitrary positive-semidefinite covariances
$\Sigma \succeq 0$ (including rank-deficient and zero covariances). The preprocessing
affine-subspace identification machinery is imported from `DegenerateSubspaceRecovery`.

## Main declarations

- `mainCoreSamples`, `degenerateSamples`, `projectedRankSampler`, `degenerateGaussianSampler`,
  `C_deg_sample`, `degenerateGaussianSampler_priv`, `degenerateGaussianSampler_uti`,
  `degenerate_main_thm`, `degenerate_main_thm_nonvacuity_witness`.

## Source correspondence

- `sampling_algo.tex`: Remark 4.2 (lines 69–76).

## Formalization Notes

None.
-/

public section
noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2503_01766

section DegenerateSamplerDefs

/-- Total sample count $n_{\mathrm{core}}(d) = n_1(d) + 2 n_2(d)$ of `unboundedGaussianSampler`
in Theorem 4.1. -/
@[expose] def mainCoreSamples (d : ℕ) (α ε δ : ℝ) : ℕ := mainN1 d α ε δ + 2 * mainN2 d α ε δ
/-- Unfolding identity for `mainCoreSamples`. -/
theorem mainCoreSamples_def (d : ℕ) (α ε δ : ℝ) :
    mainCoreSamples d α ε δ = mainN1 d α ε δ + 2 * mainN2 d α ε δ := rfl

/-- Total sample count $n_{\mathrm{deg}} = n_0 + n_{\mathrm{core}}(d)$ of
`degenerateGaussianSampler` (Remark 4.2). -/
@[expose] def degenerateSamples (d : ℕ) (α ε δ : ℝ) : ℕ :=
  subspaceFinderSamples d ε δ + mainCoreSamples d α ε δ
/-- Unfolding identity for `degenerateSamples`. -/
theorem degenerateSamples_def (d : ℕ) (α ε δ : ℝ) :
    degenerateSamples d α ε δ = subspaceFinderSamples d ε δ + mainCoreSamples d α ε δ := rfl

/-- Stage-2 rank-$r$ projected sampler given a candidate affine subspace $A$ of dimension
$r \le d$: projects the first $n_{\mathrm{core}}(r)$ samples of `X_rest`, executes
`unboundedGaussianSampler` in $\mathbb{R}^r$, and embeds the output back into $\mathbb{R}^d$. -/
def projectedRankSampler {d : ℕ} (α ε δ : ℝ) (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (X_rest : Fin (mainCoreSamples d α ε δ) → EuclideanSpace ℝ (Fin d)) :
    Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  let r := subspaceRank A
  if h : mainCoreSamples r α ε δ ≤ mainCoreSamples d α ε δ then
    let X_proj : Fin (mainN1 r α ε δ + 2 * mainN2 r α ε δ) → EuclideanSpace ℝ (Fin r) :=
      fun i ↦ projectToSubspace A (X_rest ⟨i.1, lt_of_lt_of_le i.2 h⟩)
    (unboundedGaussianSampler (n₁ := mainN1 r α ε δ) (n₂ := mainN2 r α ε δ) (d := r)
      2 (mainLam0 r α ε δ) (mainK ε δ) (mainM r α ε δ) ε δ X_proj).map
        (Option.map (embedFromSubspace A))
  else Measure.dirac none

/-- **Degenerate-Covariance Unbounded Gaussian Sampler (Remark 4.2)**: uses the first
$n_0 = \mathrm{subspaceFinderSamples}(d, \varepsilon, \delta)$ samples to privately identify the
affine support $A^*$ via sensitivity-1 PTR, then runs `projectedRankSampler` on the remaining
$n_{\mathrm{core}}(d)$ samples (consuming only $n_{\mathrm{core}}(\mathrm{rank}(A^*))$ samples)
and lifts the result back to $\mathbb{R}^d$. -/
def degenerateGaussianSampler (d : ℕ) (α ε δ : ℝ)
    (X : Fin (degenerateSamples d α ε δ) → EuclideanSpace ℝ (Fin d)) :
    Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  let X₀ : Fin (subspaceFinderSamples d ε δ) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ X ⟨i.1, by rw [degenerateSamples_def]; omega⟩
  let X_rest : Fin (mainCoreSamples d α ε δ) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ X ⟨subspaceFinderSamples d ε δ + i.1, by rw [degenerateSamples_def]; omega⟩
  let p := ptrPassProb 1 ε δ (subspaceDisagreementScore X₀ : ℝ)
  ENNReal.ofReal p • projectedRankSampler α ε δ (modalAffineSubspace X₀) X_rest +
    ENNReal.ofReal (1 - p) • Measure.dirac none
/-- Unfolding identity for `degenerateGaussianSampler`. -/
theorem degenerateGaussianSampler_def (d : ℕ) (α ε δ : ℝ)
    (X : Fin (degenerateSamples d α ε δ) → EuclideanSpace ℝ (Fin d)) :
    degenerateGaussianSampler d α ε δ X =
      let X₀ : Fin (subspaceFinderSamples d ε δ) → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ X ⟨i.1, by rw [degenerateSamples_def]; omega⟩
      let X_rest : Fin (mainCoreSamples d α ε δ) → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ X ⟨subspaceFinderSamples d ε δ + i.1, by rw [degenerateSamples_def]; omega⟩
      let p := ptrPassProb 1 ε δ (subspaceDisagreementScore X₀ : ℝ)
      ENNReal.ofReal p • projectedRankSampler α ε δ (modalAffineSubspace X₀) X_rest +
        ENNReal.ofReal (1 - p) • Measure.dirac none := by
  unfold degenerateGaussianSampler; rfl

/-- Explicit universal sample-complexity constant $C_{\mathrm{deg}} = 28 + C_{\mathrm{sample}}$
for Remark 4.2 (`degenerate_main_thm`). -/
@[expose] def C_deg_sample : ℝ := 28 + C_sample
/-- Unfolding identity for `C_deg_sample`. -/
theorem C_deg_sample_def : C_deg_sample = 28 + C_sample := rfl
/-- Strict positivity of `C_deg_sample`. -/
theorem C_deg_sample_pos : 0 < C_deg_sample := by rw [C_deg_sample_def]; linarith [C_sample_pos]

end DegenerateSamplerDefs

/-! ### 2. End-to-End Privacy, Utility, and Remark 4.2 Main Theorem -/

section DegenerateSamplerMain

private lemma measurable_option_some_deg {α : Type*} [MeasurableSpace α] :
    Measurable (@Option.some α) := fun _ h ↦ h

private lemma measurable_option_map_deg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) : Measurable (Option.map f) := fun _ hS ↦ hf hS

private lemma measurable_embedFromSubspace {d : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    Measurable (embedFromSubspace A) := by
  have h : embedFromSubspace A = fun z ↦ (subspaceBasisMatrix A).toEuclideanLin z +
      subspaceBasepoint A := funext (embedFromSubspace_def A)
  rw [h]
  exact ((subspaceBasisMatrix A).toEuclideanLin).continuous_of_finiteDimensional.measurable.add
    measurable_const

private lemma mainN2_pos (r : ℕ) {α ε δ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    0 < mainN2 r α ε δ := by
  have hC₂_pos : 0 < C₂_priv := by rw [C₂_priv_def]; linarith [C₂_full_pos]
  have hlog2 : 2 ≤ Real.log (1 / δ) := (log_one_div_bounds_of_le_tenth hδ0 (by linarith)).1
  have hT2 : 2 ≤ Real.log (1 / δ) / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
  have hTα : 2 ≤ (Real.log (1 / δ) / ε) / α := (le_div_iff₀ hα0).mpr (by nlinarith)
  have hlogTα : 0 < Real.log (Real.log (1 / δ) / (α * ε)) := by
    rw [show Real.log (1 / δ) / (α * ε) = (Real.log (1 / δ) / ε) / α by rw [div_div, mul_comm]]
    exact (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two hTα)
  have hlam_pos : 0 < mainLam0 r α ε δ := by
    rw [mainLam0_def]
    exact mul_pos C_lam_pos (by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _; linarith)
  rw [mainN2_def]
  exact Nat.ceil_pos.mpr (mul_pos hC₂_pos (div_pos (mul_pos hlam_pos (by linarith)) hε0))

private lemma mainCoreSamples_mono {r d : ℕ} (hrd : r ≤ d) {α ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    mainCoreSamples r α ε δ ≤ mainCoreSamples d α ε δ := by
  have hC₁_pos : 0 < C₁_priv := by rw [C₁_priv_def]; linarith [C₁_full_pos]
  have hC₂_pos : 0 < C₂_priv := by rw [C₂_priv_def]; linarith [C₂_full_pos]
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    by linarith [(log_one_div_bounds_of_le_tenth hδ0 (by linarith)).1]
  have hlam : mainLam0 r α ε δ ≤ mainLam0 d α ε δ := by
    rw [mainLam0_def, mainLam0_def]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr hrd) _) C_lam_pos.le
  have hn₁ : mainN1 r α ε δ ≤ mainN1 d α ε δ := by
    rw [mainN1_def, mainN1_def]
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ hC₁_pos.le)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlam) hlog_nn) hε0.le
  have hn₂ : mainN2 r α ε δ ≤ mainN2 d α ε δ := by
    rw [mainN2_def, mainN2_def]
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ hC₂_pos.le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam hlog_nn) hε0.le
  rw [mainCoreSamples_def, mainCoreSamples_def]; omega

private lemma isProbabilityMeasure_projectedRankSampler {d : ℕ} {α ε δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (X_rest : Fin (mainCoreSamples d α ε δ) → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (projectedRankSampler α ε δ A X_rest) := by
  dsimp [projectedRankSampler]
  split_ifs with h
  · have _ := isProbabilityMeasure_unboundedGaussianSampler (n₁ := mainN1 (subspaceRank A) α ε δ)
      (n₂ := mainN2 (subspaceRank A) α ε δ) (d := subspaceRank A)
      (mainN2_pos _ hα0 hα1 hε0 hε1 hδ0 hδε) 2 (mainLam0 (subspaceRank A) α ε δ)
      (mainK ε δ) (mainM (subspaceRank A) α ε δ) ε δ
      (fun i ↦ projectToSubspace A (X_rest ⟨i.1, lt_of_lt_of_le i.2 h⟩))
    have hmeas := measurable_option_map_deg (measurable_embedFromSubspace A)
    exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  · infer_instance

private lemma isProbabilityMeasure_degenerateGaussianSampler {d : ℕ} {α ε δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (X : Fin (degenerateSamples d α ε δ) → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (degenerateGaussianSampler d α ε δ X) := by
  let X₀ : Fin (subspaceFinderSamples d ε δ) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ X ⟨i.1, by rw [degenerateSamples_def]; omega⟩
  let X_rest : Fin (mainCoreSamples d α ε δ) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ X ⟨subspaceFinderSamples d ε δ + i.1, by rw [degenerateSamples_def]; omega⟩
  have hp := ptrPassProb_mem_Icc 1 ε δ (subspaceDisagreementScore X₀ : ℝ)
  have _ := isProbabilityMeasure_projectedRankSampler hα0 hα1 hε0 hε1 hδ0 hδε
    (modalAffineSubspace X₀) X_rest
  refine ⟨?_⟩
  rw [degenerateGaussianSampler_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Privacy of `degenerateGaussianSampler` (Remark 4.2): $(\varepsilon, \delta)$-DP on
arbitrary adjacent datasets in $\mathbb{R}^d$. -/
theorem degenerateGaussianSampler_priv {d : ℕ} {α ε δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    IsDifferentiallyPrivate (degenerateGaussianSampler d α ε δ) ε δ := by
  have _ := fun X ↦ isProbabilityMeasure_degenerateGaussianSampler (d := d)
    hα0 hα1 hε0 hε1 hδ0 hδε X
  rw [isDifferentiallyPrivate_iff_forall_adjacent_event]
  intro X X' hAdj S hS_meas
  rw [adjacentDatasets_iff] at hAdj; rcases hAdj with ⟨i_diff, hi_diff⟩
  let n₀ := subspaceFinderSamples d ε δ
  let X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ X ⟨i.1, by rw [degenerateSamples_def]; omega⟩
  let X₀' : Fin n₀ → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ X' ⟨i.1, by rw [degenerateSamples_def]; omega⟩
  let X_rest : Fin (mainCoreSamples d α ε δ) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ X ⟨n₀ + i.1, by rw [degenerateSamples_def]; omega⟩
  let X_rest' : Fin (mainCoreSamples d α ε δ) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ X' ⟨n₀ + i.1, by rw [degenerateSamples_def]; omega⟩
  let p := ptrPassProb 1 ε δ (subspaceDisagreementScore X₀ : ℝ)
  let p' := ptrPassProb 1 ε δ (subspaceDisagreementScore X₀' : ℝ)
  have hp := ptrPassProb_mem_Icc 1 ε δ (subspaceDisagreementScore X₀ : ℝ)
  have hp' := ptrPassProb_mem_Icc 1 ε δ (subspaceDisagreementScore X₀' : ℝ)
  have _ := isProbabilityMeasure_projectedRankSampler hα0 hα1 hε0 hε1 hδ0 hδε
    (modalAffineSubspace X₀) X_rest
  have _ := isProbabilityMeasure_projectedRankSampler hα0 hα1 hε0 hε1 hδ0 hδε
    (modalAffineSubspace X₀') X_rest'
  have hreal_eval : ∀ (q : ℝ) (μ : Measure (Option (EuclideanSpace ℝ (Fin d))))
      [IsProbabilityMeasure μ] (hq : q ∈ Set.Icc (0 : ℝ) 1),
      (ENNReal.ofReal q • μ + ENNReal.ofReal (1 - q) • Measure.dirac none).real S =
        q * μ.real S +
          (1 - q) * (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S := by
    intro q μ _ hq
    rw [Measure.real_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2), Measure.real_def, Measure.real_def]
  have hevalX : (degenerateGaussianSampler d α ε δ X).real S =
      p * (projectedRankSampler α ε δ (modalAffineSubspace X₀) X_rest).real S +
        (1 - p) * (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S := by
    rw [degenerateGaussianSampler_def]; exact hreal_eval p _ hp
  have hevalX' : (degenerateGaussianSampler d α ε δ X').real S =
      p' * (projectedRankSampler α ε δ (modalAffineSubspace X₀') X_rest').real S +
        (1 - p') * (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S := by
    rw [degenerateGaussianSampler_def]; exact hreal_eval p' _ hp'
  rw [hevalX, hevalX']
  by_cases hlt : i_diff.1 < n₀
  · have hrest_eq : X_rest = X_rest' := by
      funext i; exact hi_diff ⟨n₀ + i.1, by rw [degenerateSamples_def]; omega⟩
        (Fin.ne_of_val_ne (by dsimp; omega))
    have hAdj0 : AdjacentDatasets X₀ X₀' := by
      rw [adjacentDatasets_iff]; refine ⟨⟨i_diff.1, hlt⟩, fun j hj ↦ ?_⟩
      exact hi_diff ⟨j.1, by rw [degenerateSamples_def]; omega⟩
        (Fin.ne_of_val_ne fun hv ↦ hj (Fin.ext hv))
    have hsens := subspaceDisagreementScore_sensitivity hAdj0
    have hdp_step := ptrPassProb_dp_step zero_lt_one hε0 hδ0 hsens
    have h2B := two_mul_ptrHalfWidth_le zero_lt_one hε0 hε1 hδ0 hδε
    have hk_fail : ∀ (Y₀ : Fin n₀ → EuclideanSpace ℝ (Fin d)),
        subspaceFinderK ε δ ≤ subspaceDisagreementScore Y₀ →
        ptrPassProb 1 ε δ (subspaceDisagreementScore Y₀ : ℝ) = 0 := fun Y₀ hge ↦ by
      have h1 : 2 * Real.log (1 / δ) / ε + 4 ≤ (subspaceFinderK ε δ : ℝ) := by
        rw [subspaceFinderK_def]; push_cast; linarith [Nat.le_ceil (2 * Real.log (1 / δ) / ε)]
      exact ptrPassProb_of_ge_two_mul_halfWidth zero_lt_one hε0 hδ0
        (by linarith [h1.trans (Nat.cast_le.mpr hge)])
    rw [← hrest_eq]
    have hnone_le : (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hnone_nn : 0 ≤ (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S :=
      measureReal_nonneg
    have hpr_le : (projectedRankSampler α ε δ (modalAffineSubspace X₀) X_rest).real S ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hpr'_nn : 0 ≤ (projectedRankSampler α ε δ (modalAffineSubspace X₀') X_rest).real S :=
      measureReal_nonneg
    have hq1 : p ≤ Real.exp ε * p' + δ := hdp_step.1
    have hq2 : 1 - p ≤ Real.exp ε * (1 - p') + δ := hdp_step.2
    by_cases h1 : subspaceDisagreementScore X₀ < subspaceFinderK ε δ
    · by_cases h2 : subspaceDisagreementScore X₀' < subspaceFinderK ε δ
      · have hA_eq : modalAffineSubspace X₀ = modalAffineSubspace X₀' :=
          modalAffineSubspace_eq_of_adjacent_of_score_lt
            (by rw [subspaceFinderNumBlocks_def]) hAdj0 h1 h2
        rw [hA_eq]
        set a := (projectedRankSampler α ε δ (modalAffineSubspace X₀') X_rest).real S
        set b := (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S
        have ha_le : a ≤ 1 := by simp [a, ← hA_eq, hpr_le]
        have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε0.le
        by_cases hab : b ≤ a
        · have hstep := mul_le_mul_of_nonneg_left hq1 (sub_nonneg.mpr hab)
          have hdelta : (a - b) * δ ≤ δ := mul_le_of_le_one_left hδ0.le (by linarith)
          nlinarith
        · push Not at hab
          have hstep := mul_le_mul_of_nonneg_left hq2 (sub_nonneg.mpr hab.le)
          have hdelta : (b - a) * δ ≤ δ := mul_le_of_le_one_left hδ0.le (by linarith)
          nlinarith
      · push Not at h2
        have hp'0 : p' = 0 := hk_fail X₀' h2
        rw [hp'0] at hq1 hq2 ⊢
        simp only [mul_zero, zero_add, sub_zero, one_mul] at hq1 hq2 ⊢
        have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε0.le
        nlinarith [mul_le_of_le_one_right hp.1 hpr_le]
    · push Not at h1
      have hp0 : p = 0 := hk_fail X₀ h1
      rw [hp0] at hq2 ⊢
      simp only [zero_mul, zero_add, sub_zero, one_mul] at hq2 ⊢
      have := mul_le_mul_of_nonneg_left hq2 hnone_nn
      have hd : (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S * δ ≤ δ :=
        mul_le_of_le_one_left hδ0.le hnone_le
      have hnonneg : 0 ≤ Real.exp ε * (p' *
          (projectedRankSampler α ε δ (modalAffineSubspace X₀') X_rest).real S) :=
        mul_nonneg (Real.exp_pos ε).le (mul_nonneg hp'.1 hpr'_nn)
      linarith
  · push Not at hlt
    have h0_eq : X₀ = X₀' := by
      funext i; exact hi_diff ⟨i.1, by rw [degenerateSamples_def]; omega⟩
        (Fin.ne_of_val_ne (by dsimp; omega))
    have hi_lt : i_diff.1 < n₀ + mainCoreSamples d α ε δ := by
      dsimp [n₀]; rw [← degenerateSamples_def]; exact i_diff.2
    have hrest_adj : AdjacentDatasets X_rest X_rest' := by
      rw [adjacentDatasets_iff]
      refine ⟨⟨i_diff.1 - n₀, by omega⟩, fun j hj ↦ ?_⟩
      exact hi_diff ⟨n₀ + j.1, by rw [degenerateSamples_def]; omega⟩
        (Fin.ne_of_val_ne fun hv ↦ hj (Fin.ext (by dsimp at hv ⊢; omega)))
    let A := modalAffineSubspace X₀
    have hpr_S : (projectedRankSampler α ε δ A X_rest).real S ≤
        Real.exp ε * (projectedRankSampler α ε δ A X_rest').real S + δ := by
      dsimp [projectedRankSampler]
      split_ifs with hle
      · let r := subspaceRank A
        let X_p : Fin (mainN1 r α ε δ + 2 * mainN2 r α ε δ) → EuclideanSpace ℝ (Fin r) :=
          fun i ↦ projectToSubspace A (X_rest ⟨i.1, lt_of_lt_of_le i.2 hle⟩)
        let X_p' : Fin (mainN1 r α ε δ + 2 * mainN2 r α ε δ) → EuclideanSpace ℝ (Fin r) :=
          fun i ↦ projectToSubspace A (X_rest' ⟨i.1, lt_of_lt_of_le i.2 hle⟩)
        have hAdj_p : AdjacentDatasets X_p X_p' := by
          rw [adjacentDatasets_iff] at hrest_adj ⊢; rcases hrest_adj with ⟨k_diff, hk_diff⟩
          by_cases hk : k_diff.1 < mainN1 r α ε δ + 2 * mainN2 r α ε δ
          · refine ⟨⟨k_diff.1, hk⟩, fun j hj ↦ ?_⟩
            dsimp [X_p, X_p']; congr 1
            exact hk_diff ⟨j.1, lt_of_lt_of_le j.2 hle⟩ (Fin.ne_of_val_ne fun hv ↦ hj (Fin.ext hv))
          · have heq_p : X_p = X_p' := by
              funext j; dsimp [X_p, X_p']; congr 1
              exact hk_diff ⟨j.1, lt_of_lt_of_le j.2 hle⟩
                (Fin.ne_of_val_ne (by dsimp; omega))
            rw [heq_p]
            exact ⟨⟨0, (main_thm_formal (d := r) hα0 hα1 hε0 hε1 hδ0 hδε).1⟩, fun _ _ ↦ rfl⟩
        have hmeas_emb := measurable_option_map_deg (measurable_embedFromSubspace A)
        have _ := fun Y ↦ isProbabilityMeasure_unboundedGaussianSampler (n₁ := mainN1 r α ε δ)
          (n₂ := mainN2 r α ε δ) (d := r) (mainN2_pos r hα0 hα1 hε0 hε1 hδ0 hδε)
          2 (mainLam0 r α ε δ) (mainK ε δ) (mainM r α ε δ) ε δ Y
        have hdp_r := (isDifferentiallyPrivate_iff_forall_adjacent_event _ ε δ).mp
          (main_thm_formal (d := r) hα0 hα1 hε0 hε1 hδ0 hδε).2.2.1 X_p X_p' hAdj_p
          (Option.map (embedFromSubspace A) ⁻¹' S) (hmeas_emb hS_meas)
        simpa only [Measure.real_def, Measure.map_apply hmeas_emb hS_meas] using hdp_r
      · have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε0.le
        have hnn : 0 ≤ (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S :=
          measureReal_nonneg
        nlinarith
    have hp_eq : p' = p := by dsimp [p, p']; rw [h0_eq]
    have hA_eq : modalAffineSubspace X₀' = A := by dsimp [A]; rw [h0_eq]
    rw [hp_eq, hA_eq]
    change p * (projectedRankSampler α ε δ A X_rest).real S + _ ≤ _
    have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε0.le
    have hnone_nn : 0 ≤ (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S :=
      measureReal_nonneg
    have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have hnone_exp : (1 - p) * (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S ≤
        Real.exp ε * ((1 - p) *
          (Measure.dirac (none : Option (EuclideanSpace ℝ (Fin d)))).real S) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hexp_ge (mul_nonneg h1p_nn hnone_nn)
    have hp_d : p * δ ≤ δ := mul_le_of_le_one_left hδ0.le hp.2
    linarith [mul_le_mul_of_nonneg_left hpr_S hp.1]

/-- Utility of `degenerateGaussianSampler` (Remark 4.2): achieves total variation distance at most
$\alpha$ to $\mathcal{N}(\mu, \Sigma)$ for every $\mu \in \mathbb{R}^d$ and every
positive-semidefinite covariance $\Sigma \succeq 0$ (including rank-deficient and zero matrices). -/
theorem degenerateGaussianSampler_uti {d : ℕ} {α ε δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (μ : EuclideanSpace ℝ (Fin d)) {S_cov : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosSemidef) :
    dTV ((gaussianDatasetMeasure (degenerateSamples d α ε δ) d μ S_cov).bind
          (degenerateGaussianSampler d α ε δ))
        ((multivariateGaussian μ S_cov).map Option.some) ≤ α := by
  let A := AffineSubspace.mk' μ (LinearMap.range S_cov.toEuclideanLin)
  let r := subspaceRank A
  have hr_le : r ≤ d := by
    dsimp [r]; rw [subspaceRank_def]
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le A.direction
  have hcore_le : mainCoreSamples r α ε δ ≤ mainCoreSamples d α ε δ :=
    mainCoreSamples_mono hr_le hε0 hε1 hδ0 hδε
  let n₀ := subspaceFinderSamples d ε δ
  let μ_r := projectToSubspace A μ
  let S_r := (subspaceBasisMatrix A)ᵀ * S_cov * subspaceBasisMatrix A
  have hproj := proj_cov_posDef (μ := μ) hS
  let π_stage2 : (Fin (degenerateSamples d α ε δ) → EuclideanSpace ℝ (Fin d)) →
      (Fin (mainN1 r α ε δ + 2 * mainN2 r α ε δ) → EuclideanSpace ℝ (Fin r)) := fun X i ↦
    projectToSubspace A (X ⟨n₀ + i.1, by
      have hi : i.1 < mainCoreSamples r α ε δ := i.2; rw [degenerateSamples_def]; omega⟩)
  let M_r : (Fin (mainN1 r α ε δ + 2 * mainN2 r α ε δ) → EuclideanSpace ℝ (Fin r)) →
      Measure (Option (EuclideanSpace ℝ (Fin r))) :=
    unboundedGaussianSampler (n₁ := mainN1 r α ε δ) (n₂ := mainN2 r α ε δ) (d := r)
      2 (mainLam0 r α ε δ) (mainK ε δ) (mainM r α ε δ) ε δ
  have hmeas_emb := measurable_option_map_deg (measurable_embedFromSubspace A)
  let idealKernel : (Fin (degenerateSamples d α ε δ) → EuclideanSpace ℝ (Fin d)) →
      Measure (Option (EuclideanSpace ℝ (Fin d))) := fun X ↦
    (M_r (π_stage2 X)).map (Option.map (embedFromSubspace A))
  have hπ0_mp : MeasurePreserving
      (fun X : Fin (degenerateSamples d α ε δ) → EuclideanSpace ℝ (Fin d) ↦
        fun i : Fin n₀ ↦ X ⟨i.1, by rw [degenerateSamples_def]; omega⟩)
      (gaussianDatasetMeasure (degenerateSamples d α ε δ) d μ S_cov)
      (gaussianDatasetMeasure n₀ d μ S_cov) := by
    rw [gaussianDatasetMeasure_def, gaussianDatasetMeasure_def]
    exact TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin (degenerateSamples d α ε δ) ↦ multivariateGaussian μ S_cov)
      ⟨fun i : Fin n₀ ↦ ⟨i.1, by rw [degenerateSamples_def]; omega⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hae_rec : ∀ᵐ X ∂gaussianDatasetMeasure (degenerateSamples d α ε δ) d μ S_cov,
      degenerateGaussianSampler d α ε δ X = idealKernel X := by
    have hrec0 := (subspaceFinder_dp_and_exact_recovery (d := d) hε0 hε1 hδ0 hδε).2.2.2.2.2
      μ S_cov hS
    filter_upwards [hπ0_mp.quasiMeasurePreserving.ae hrec0] with X ⟨hscore0, hmodal⟩
    rw [degenerateGaussianSampler_def]; dsimp only
    rw [hscore0, Nat.cast_zero, ptrPassProb_zero, ENNReal.ofReal_one, one_smul, sub_self,
      ENNReal.ofReal_zero, zero_smul, add_zero, hmodal]
    unfold projectedRankSampler; dsimp only; split_ifs with h
    · rfl
    · exact absurd hcore_le h
  have hπ2_meas : Measurable π_stage2 :=
    measurable_pi_iff.mpr fun _ ↦ (measurable_projectToSubspace A).comp (measurable_pi_apply _)
  have hπ2_map : (gaussianDatasetMeasure (degenerateSamples d α ε δ) d μ S_cov).map π_stage2 =
      gaussianDatasetMeasure (mainN1 r α ε δ + 2 * mainN2 r α ε δ) r μ_r S_r := by
    let f : Fin (mainN1 r α ε δ + 2 * mainN2 r α ε δ) ↪ Fin (degenerateSamples d α ε δ) :=
      ⟨fun i ↦ ⟨n₀ + i.1, by
        have hi : i.1 < mainCoreSamples r α ε δ := i.2; rw [degenerateSamples_def]; omega⟩,
        fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have h1 : (gaussianDatasetMeasure (degenerateSamples d α ε δ) d μ S_cov).map
        (fun X i ↦ X (f i)) =
        gaussianDatasetMeasure (mainN1 r α ε δ + 2 * mainN2 r α ε δ) d μ S_cov := by
      rw [gaussianDatasetMeasure_def, gaussianDatasetMeasure_def]
      exact (TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin (degenerateSamples d α ε δ) ↦ multivariateGaussian μ S_cov) f).map_eq
    have hp_meas := measurable_projectToSubspace A
    have hg : Measurable (fun Y : Fin (mainN1 r α ε δ + 2 * mainN2 r α ε δ) →
        EuclideanSpace ℝ (Fin d) ↦ fun i ↦ projectToSubspace A (Y i)) :=
      measurable_pi_iff.mpr fun i ↦ hp_meas.comp (measurable_pi_apply i)
    have hf : Measurable (fun X : Fin (degenerateSamples d α ε δ) → EuclideanSpace ℝ (Fin d) ↦
        fun i ↦ X (f i)) := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f i)
    have hcomp : π_stage2 = (fun Y i ↦ projectToSubspace A (Y i)) ∘ (fun X i ↦ X (f i)) := rfl
    rw [hcomp, ← Measure.map_map hg hf, h1, gaussianDatasetMeasure_def, gaussianDatasetMeasure_def,
      Measure.pi_map_pi fun _ ↦ hp_meas.aemeasurable]
    congr 1; funext _; exact map_projectToSubspace_multivariateGaussian hS
  have hM_r_aem : AEMeasurable M_r
      (gaussianDatasetMeasure (mainN1 r α ε δ + 2 * mainN2 r α ε δ) r μ_r S_r) :=
    (measurable_unboundedGaussianSampler 2 (mainLam0 r α ε δ) (mainK ε δ)
      (mainM r α ε δ) ε δ).aemeasurable
  have hbind_eq :
      (gaussianDatasetMeasure (degenerateSamples d α ε δ) d μ S_cov).bind
        (degenerateGaussianSampler d α ε δ) =
      ((gaussianDatasetMeasure (mainN1 r α ε δ + 2 * mainN2 r α ε δ) r μ_r S_r).bind M_r).map
        (Option.map (embedFromSubspace A)) := by
    rw [Measure.bind_congr_right hae_rec, Measure.map_bind hM_r_aem hmeas_emb.aemeasurable,
      ← hπ2_map]
    exact (Measure.bind_map hπ2_meas.aemeasurable
      ((Measure.measurable_map _ hmeas_emb).comp_aemeasurable (hπ2_map ▸ hM_r_aem))).symm
  rw [hbind_eq]
  have htarget_eq : (multivariateGaussian μ S_cov).map Option.some =
      ((multivariateGaussian μ_r S_r).map Option.some).map (Option.map (embedFromSubspace A)) := by
    rw [Measure.map_map hmeas_emb measurable_option_some_deg]
    have hcomp : Option.map (embedFromSubspace A) ∘ Option.some =
        Option.some ∘ embedFromSubspace A := rfl
    rw [hcomp, ← Measure.map_map measurable_option_some_deg (measurable_embedFromSubspace A),
      map_embedFromSubspace_multivariateGaussian hS]
  rw [htarget_eq]
  have _ : ∀ Y, IsProbabilityMeasure (M_r Y) := fun Y ↦
    isProbabilityMeasure_unboundedGaussianSampler (mainN2_pos r hα0 hα1 hε0 hε1 hδ0 hδε)
      2 (mainLam0 r α ε δ) (mainK ε δ) (mainM r α ε δ) ε δ Y
  have _ : IsProbabilityMeasure
      ((gaussianDatasetMeasure (mainN1 r α ε δ + 2 * mainN2 r α ε δ) r μ_r S_r).bind M_r) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hM_r_aem]; simp_rw [measure_univ]
        rw [lintegral_one, gaussianDatasetMeasure_def, measure_univ]⟩
  exact (dTV_map_le _ _ hmeas_emb).trans
    ((main_thm_formal (d := r) hα0 hα1 hε0 hε1 hδ0 hδε).2.2.2 μ_r S_r hproj.1)

/-- **Remark 4.2 (`sampling_algo.tex`, lines 69–76)**: extension of
Theorem 4.1 (`main_thm_formal`) from full-rank $\Sigma \succ 0$ to arbitrary positive-semidefinite
covariances $\Sigma \succeq 0$ via private affine-subspace identification ($n_0 \le 11 (d + 1)
\frac{\log(1/\delta)}{\varepsilon}$) followed by projection onto the rank-$r$ affine support.
Achieves $(\varepsilon, \delta)$-DP, total variation distance $\le \alpha$ for all $\mu \in
\mathbb{R}^d$ and $\Sigma \succeq 0$, and total sample complexity at most
$C_{\mathrm{deg}} \frac{\log(1/\delta)}{\varepsilon} \bigl(d + \log\frac{\log(1/\delta)}{\alpha
\varepsilon}\bigr)$. -/
theorem degenerate_main_thm {α ε δ : ℝ} {d : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    0 < degenerateSamples d α ε δ ∧
      (subspaceFinderSamples d ε δ : ℝ) ≤ 11 * ((d : ℝ) + 1) * (Real.log (1 / δ) / ε) ∧
      (degenerateSamples d α ε δ : ℝ) ≤
        C_deg_sample * ((Real.log (1 / δ) / ε) *
          ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) ∧
      IsDifferentiallyPrivate (degenerateGaussianSampler d α ε δ) ε δ ∧
      ∀ (μ : EuclideanSpace ℝ (Fin d)) (S_cov : Matrix (Fin d) (Fin d) ℝ),
        S_cov.PosSemidef →
        dTV ((gaussianDatasetMeasure (degenerateSamples d α ε δ) d μ S_cov).bind
              (degenerateGaussianSampler d α ε δ))
            ((multivariateGaussian μ S_cov).map Option.some) ≤ α := by
  have hmain := main_thm_formal (d := d) hα0 hα1 hε0 hε1 hδ0 hδε
  have hsub := subspaceFinder_dp_and_exact_recovery (d := d) hε0 hε1 hδ0 hδε
  have hlog2 : 2 ≤ Real.log (1 / δ) := (log_one_div_bounds_of_le_tenth hδ0 (by linarith)).1
  have hT2 : 2 ≤ Real.log (1 / δ) / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
  have hTα : 2 ≤ (Real.log (1 / δ) / ε) / α := (le_div_iff₀ hα0).mpr (by nlinarith)
  have hlogTα : 1 / 2 ≤ Real.log (Real.log (1 / δ) / (α * ε)) := by
    rw [show Real.log (1 / δ) / (α * ε) = (Real.log (1 / δ) / ε) / α by rw [div_div, mul_comm]]
    exact (by linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)] :
      (1 / 2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log zero_lt_two hTα)
  have hndeg_ub : (degenerateSamples d α ε δ : ℝ) ≤
      C_deg_sample * ((Real.log (1 / δ) / ε) *
        ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) := by
    have hsplit : (degenerateSamples d α ε δ : ℝ) =
        (subspaceFinderSamples d ε δ : ℝ) + ((mainN1 d α ε δ + 2 * mainN2 d α ε δ : ℕ) : ℝ) := by
      rw [degenerateSamples_def, mainCoreSamples_def]; push_cast; ring
    have hd1 : (d : ℝ) + 1 ≤ 2 * ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε))) := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
    have hn0_le : (subspaceFinderSamples d ε δ : ℝ) ≤
        28 * ((Real.log (1 / δ) / ε) * ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) := by
      have h1 : (subspaceFinderSamples d ε δ : ℝ) ≤
          22 * ((Real.log (1 / δ) / ε) * ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) := by
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 11))
          (by linarith : 0 ≤ Real.log (1 / δ) / ε)
        linarith [hsub.2.1]
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith
    rw [hsplit, C_deg_sample_def]; linarith [hmain.2.1]
  refine ⟨by rw [degenerateSamples_def, mainCoreSamples_def]; omega, hsub.2.1, hndeg_ub,
    degenerateGaussianSampler_priv hα0 hα1 hε0 hε1 hδ0 hδε,
    fun μ S_cov hS ↦ degenerateGaussianSampler_uti hα0 hα1 hε0 hε1 hδ0 hδε μ hS⟩

/-- Joint non-vacuity witness for `degenerate_main_thm` (Remark 4.2) on a strictly rank-deficient
rank-1 Gaussian in $\mathbb{R}^2$ with $\mu = (1, -2)^\top \ne 0$ and $\Sigma = \mathrm{diag}(3,
0) \succeq 0$ ($\Sigma \not\succ 0$). -/
theorem degenerate_main_thm_nonvacuity_witness :
    let α : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 20
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    let S_cov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
    (0 < α ∧ α ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ ε / 10) ∧
      μ ≠ 0 ∧ S_cov.PosSemidef ∧ ¬ S_cov.PosDef ∧
      0 < degenerateSamples 2 α ε δ ∧
      IsDifferentiallyPrivate (degenerateGaussianSampler 2 α ε δ) ε δ ∧
      dTV ((gaussianDatasetMeasure (degenerateSamples 2 α ε δ) 2 μ S_cov).bind
            (degenerateGaussianSampler 2 α ε δ))
          ((multivariateGaussian μ S_cov).map Option.some) ≤ α := by
  dsimp only
  have hparams : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      (0 : ℝ) < 1 / 20 ∧ (1 / 20 : ℝ) ≤ (1 / 2 : ℝ) / 10 := by norm_num
  have hμ_ne : WithLp.toLp 2 (![1, -2] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; norm_num at h0
  have hS_psd : (Matrix.diagonal (![3, 0] : Fin 2 → ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hS_not_pd : ¬ (Matrix.diagonal (![3, 0] : Fin 2 → ℝ)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; push Not; exact ⟨1, by norm_num⟩
  have hthm := degenerate_main_thm (d := 2) hparams.1 hparams.2.1 hparams.2.2.1 hparams.2.2.2.1
    hparams.2.2.2.2.1 hparams.2.2.2.2.2
  exact ⟨hparams, hμ_ne, hS_psd, hS_not_pd, hthm.1, hthm.2.2.2.1, hthm.2.2.2.2 _ _ hS_psd⟩

end DegenerateSamplerMain

end Papers.arxiv_2503_01766
end
