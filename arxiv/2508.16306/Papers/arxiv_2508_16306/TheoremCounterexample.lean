module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.Defs

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2508_16306.GaussianSmoothing
import Papers.arxiv_2508_16306.KLDecomposition
import Papers.arxiv_2508_16306.ScheduleCalculus

/-!
# `d = 1` Counterexample to the Literal Statement of Theorem 3.1 (`arXiv:2508.16306v1`)

This module proves that Theorem 3.1 (`main.tex`, lines 206–216)
fails as literally stated when `d = 1`, including under its existential quantifier over the
step-size schedule `(c, t)`, for every constant `C : ℝ` and every score-estimation error level
`εScore > 0`. Because `K > 1 * (log(1 / δ) + T)` only enforces `c < 1` rather than `c ≤ 1 / 2`
and uniquely determines `(c, t)` on `{0, ..., K + 1}`, choosing parameters whose unique schedule
has `c = 1 - η → 1⁻` with `pData = Measure.dirac 0` (`m₂ = 0`) and a single-step score
perturbation at `t_2` collapses the empirical midpoint into a constant shift at `t_1` whose
relative entropy scales as `Ω(T εScore^2 / η)` while the literal upper bound scales as
`O(T (1 + εScore^2))`.

## Main declarations

* `Papers.arxiv_2508_16306.unique_stepSchedule_of_validGrid`: for any `1 ≤ T` and
  `log(1 / δ) + T ≤ K`, any two valid discretization grids on `[δ, T]` satisfying `IsStepSchedule`
  have the same rate `c` and agree on all indices `j ≤ K + 1`.
* `Papers.arxiv_2508_16306.exists_counterexample_main_theorem_dim_one`: for every `C : ℝ` and
  `εScore > 0`, constructs `(δ, T, K)` satisfying the literal `d = 1` hypotheses of Theorem 3.1,
  proves existence and uniqueness on `{0, ..., K + 1}` of `(c, t)` with `0 < c < 1` and
  `c < (log(1 / δ) + T) / K`, and proves universally for every `(c, t)` satisfying `IsValidGrid`
  and `IsStepSchedule` that there exist `(pData, m₂, sHat)` violating the literal `d = 1` bound
  of Theorem 3.1 under standard Lean axioms.
* `Papers.arxiv_2508_16306.not_main_theorem_non_smooth_dim_one`: direct syntactic negation of the
  literal `d = 1` statement of Theorem 3.1 (including its existential quantifier over `(c, t)` and
  even when restricted to `0 < εScore`) under standard Lean axioms.

## Source correspondence

* `main.tex`, Theorem 3.1 (lines 206–216).

## Formalization Notes

* Discrepancy in Theorem 3.1 (`main.tex`, lines 206–216): the hypothesis
  `K > d (log(1 / δ) + T)` yields `c < 1` rather than `c ≤ 1 / 2`, allowing the unique schedule
  rate `c = 1 - η` to approach `1` and causing `klDiv (p_{t_1}) (p̂_{t_1})` to exceed any
  multiple `C` of the stated upper bound at `d = 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Explicit Counterexample Grid and Step Schedule -/

private def cxGrid (η : ℝ) : ℕ → ℝ
  | 0 => 2 * η ^ 2
  | 1 => 2 * η
  | k + 2 => 1 + η + (k : ℝ) * (1 - η)

private def cxT (η : ℝ) (K : ℕ) : ℝ :=
  1 + η + ((K - 1 : ℕ) : ℝ) * (1 - η)

private lemma cxGrid_last {η : ℝ} {K : ℕ} (hK : 1 ≤ K) :
    cxGrid η (K + 1) = cxT η K := by
  have hsub : K + 1 = (K - 1) + 2 := by omega
  rw [hsub, cxGrid, cxT]

private lemma cxT_eq {η : ℝ} {K : ℕ} (hK : 1 ≤ K) :
    cxT η K = 2 * η + (1 - η) * (K : ℝ) := by
  rw [cxT, Nat.cast_sub hK, Nat.cast_one]
  ring

private lemma cxT_ge_half {η : ℝ} {K : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 100) (hK : 1 ≤ K) :
    (K : ℝ) / 2 ≤ cxT η K := by
  rw [cxT_eq hK]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

private lemma cxGrid_isValidGrid {η : ℝ} {K : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 100)
    (hK : 1 ≤ K) :
    IsValidGrid (cxGrid η) K (2 * η ^ 2) (cxT η K) where
  delta_pos := by positivity
  t_zero := rfl
  t_last := cxGrid_last hK
  strict_mono k _ := by
    match k with
    | 0 =>
      simp only [cxGrid]
      nlinarith
    | 1 =>
      simp only [cxGrid, Nat.cast_zero, zero_mul, add_zero]
      linarith
    | m + 2 =>
      simp only [cxGrid]
      push_cast
      linarith

private lemma cxGrid_isStepSchedule {η : ℝ} {K : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 100) :
    IsStepSchedule (cxGrid η) K (1 - η) := by
  rw [isStepSchedule_iff]
  intro k hk1 _
  match k with
  | 0 => omega
  | 1 =>
    simp only [stepSize_apply, Nat.sub_self, cxGrid]
    rw [min_eq_right (by linarith)]
    ring
  | 2 =>
    simp only [stepSize_apply, show (2 - 1 : ℕ) = 1 by rfl, cxGrid, Nat.cast_zero, zero_mul,
      add_zero]
    rw [min_eq_left (by linarith)]
    ring
  | m + 3 =>
    simp only [stepSize_apply, show m + 3 - 1 = m + 2 by rfl, cxGrid]
    have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (1 - η) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [min_eq_left (by linarith)]
    push_cast
    ring

private lemma cxGrid_ne_two {η : ℝ} {K k : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 100)
    (hK : 1 ≤ K) (hkK : k ≤ K + 1) (hk2 : k ≠ 2) :
    cxGrid η k ≠ cxGrid η 2 := by
  rcases lt_or_gt_of_ne hk2 with hlt | hgt
  · exact ((cxGrid_isValidGrid hη0 hη1 hK).lt_of_lt hlt (by omega)).ne
  · exact ((cxGrid_isValidGrid hη0 hη1 hK).lt_of_lt hgt hkK).ne'

private lemma cxGrid_stepSize_one (η : ℝ) :
    stepSize (cxGrid η) 1 = 2 * η * (1 - η) := by
  simp only [stepSize_apply, Nat.sub_self, cxGrid]
  ring

private lemma cxGrid_stepSize_two (η : ℝ) :
    stepSize (cxGrid η) 2 = 1 - η := by
  simp only [stepSize_apply, show (2 - 1 : ℕ) = 1 by rfl, cxGrid, Nat.cast_zero, zero_mul,
    add_zero]
  ring

private lemma cxGrid_twoStepSize (η : ℝ) :
    stepSize (cxGrid η) 2 + stepSize (cxGrid η) 1 = 1 + η - 2 * η ^ 2 := by
  rw [cxGrid_stepSize_two, cxGrid_stepSize_one]
  ring

/-! ### Dirac Data Distribution `pData = δ_0` -/

private lemma hasSecondMoment_dirac_zero :
    HasSecondMoment (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) 0 where
  memLp_two := (memLp_congr_ae (ae_eq_dirac id)).mpr (memLp_const 0)
  second_moment_eq := by
    rw [integral_dirac]
    simp

private lemma ouMarginal_dirac_zero (τ : ℝ) :
    ouMarginal (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) τ =
      multivariateGaussian 0 (ouVariance τ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [ouMarginal_def, Measure.dirac_bind (Kernel.measurable _), forwardOUKernel_apply, smul_zero]

private lemma ouDensity_dirac_zero {τ : ℝ} (hτ : 0 < τ) (w : EuclideanSpace ℝ (Fin 1)) :
    ouDensity (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) τ w =
      (2 * Real.pi * ouVariance τ) ^ (-(1 : ℝ) / 2) *
        Real.exp (-‖w‖ ^ 2 / (2 * ouVariance τ)) := by
  rw [ouDensity_def, integral_dirac, smul_zero,
    isotropicGaussianPDFReal_eq (ouVariance_pos hτ), gaussPDF_def, sub_zero, Nat.cast_one]

private lemma score_dirac_zero {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin 1)) :
    score (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) τ x = -(ouVariance τ)⁻¹ • x := by
  have hv : 0 < ouVariance τ := ouVariance_pos hτ
  let c₀ : ℝ := Real.log ((2 * Real.pi * ouVariance τ) ^ (-(1 : ℝ) / 2))
  have hlog : (fun w : EuclideanSpace ℝ (Fin 1) ↦
      Real.log (ouDensity (Measure.dirac 0) τ w)) =
      fun w ↦ c₀ + (-(2 * ouVariance τ)⁻¹) * ‖w‖ ^ 2 := by
    ext w
    rw [ouDensity_dirac_zero hτ w, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp]
    dsimp only [c₀]
    ring
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦
      c₀ + (-(2 * ouVariance τ)⁻¹) * ‖w‖ ^ 2)
      ((-(ouVariance τ)⁻¹) • innerSL ℝ x) x := by
    have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul
      (-(2 * ouVariance τ)⁻¹)).const_add c₀
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hv.ne']
  rw [score_def, hlog, gradient, hd.fderiv]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
    ((-(ouVariance τ)⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) x) = _
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]

private lemma integral_norm_sq_multivariateGaussian_smul_one {v : ℝ} (hv : 0 < v) :
    ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2
      ∂multivariateGaussian 0 (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = v := by
  have h := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
    (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    IsGaussian.memLp_two_id Matrix.PosDef.one.isHermitian 0
  have hlhs : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ⟪x - 0, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (x - 0)⟫) =
      fun x ↦ ‖x‖ ^ 2 := by
    ext x
    simp [sub_zero]
  rw [hlhs, TauCeti.Probability.covMatrix_multivariateGaussian 0
      (Matrix.PosSemidef.one.smul hv.le),
    integral_id_multivariateGaussian] at h
  simpa [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] using h

/-! ### Perturbed Score Estimator, `ScoreEstimationBound`, and Algorithm 1 KL Lower Bound -/

private def cxE0 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma cxE0_norm : ‖cxE0‖ = 1 := by
  rw [cxE0, EuclideanSpace.norm_eq]
  simp

private def cxSHat (η μ τ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  let h' := stepSize (cxGrid η) 2 + stepSize (cxGrid η) 1
  if τ = cxGrid η 2 then
    -(Real.exp h' / (Real.exp h' - 1)) • x + μ • cxE0
  else
    score (Measure.dirac 0) τ x

private lemma cxSHat_measurable {η : ℝ} {K : ℕ} (μ : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 100)
    (hK : 1 ≤ K) {k : ℕ} (_hk1 : 1 ≤ k) (hkK : k ≤ K + 1) :
    Measurable (cxSHat η μ (cxGrid η k)) := by
  by_cases hk : k = 2
  · have hfn : cxSHat η μ (cxGrid η k) = fun x : EuclideanSpace ℝ (Fin 1) ↦
        -(Real.exp (stepSize (cxGrid η) 2 + stepSize (cxGrid η) 1) /
          (Real.exp (stepSize (cxGrid η) 2 + stepSize (cxGrid η) 1) - 1)) • x + μ • cxE0 := by
      ext x
      simp [cxSHat, hk]
    rw [hfn]
    exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ _).measurable
  · have hne := cxGrid_ne_two hη0 hη1 hK hkK hk
    have hτ : 0 < cxGrid η k := (cxGrid_isValidGrid hη0 hη1 hK).t_pos hkK
    have hfn : cxSHat η μ (cxGrid η k) = fun x : EuclideanSpace ℝ (Fin 1) ↦
        -(ouVariance (cxGrid η k))⁻¹ • x := by
      ext x
      simp [cxSHat, hne, score_dirac_zero hτ]
    rw [hfn]
    exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ _).measurable

private lemma cxSHat_scoreEstimationBound {η εScore : ℝ} {K : ℕ}
    (hε : 0 < εScore) (hη0 : 0 < η) (hη1 : η ≤ 1 / 100)
    (hK20 : 20 ≤ K) (hKε : 20 / εScore ^ 2 ≤ (K : ℝ)) :
    ScoreEstimationBound (Measure.dirac 0)
      (cxSHat η (εScore * Real.sqrt (cxT η K / 4))) (cxGrid η) K (cxT η K) εScore := by
  have hK1 : 1 ≤ K := by omega
  set T := cxT η K
  set μ := εScore * Real.sqrt (T / 4)
  set sHat := cxSHat η μ
  set h' := stepSize (cxGrid η) 2 + stepSize (cxGrid η) 1
  set α := (ouVariance (cxGrid η 2))⁻¹ - Real.exp h' / (Real.exp h' - 1)
  have hT_ge_half : (K : ℝ) / 2 ≤ T := cxT_ge_half hη0 hη1 hK1
  have hT_ge10 : 10 ≤ T := by
    have hK_ge20 : (20 : ℝ) ≤ K := by exact_mod_cast hK20
    linarith
  have hT_pos : 0 < T := by linarith
  have hTε : 10 ≤ T * εScore ^ 2 := by
    have h1 : 20 ≤ (K : ℝ) * εScore ^ 2 := by
      rwa [div_le_iff₀ (sq_pos_of_pos hε)] at hKε
    nlinarith
  have ht2_pos : 0 < cxGrid η 2 := (cxGrid_isValidGrid hη0 hη1 hK1).t_pos (by omega)
  have herr2 : ∀ x : EuclideanSpace ℝ (Fin 1),
      sHat (cxGrid η 2) x - score (Measure.dirac 0) (cxGrid η 2) x = α • x + μ • cxE0 := by
    intro x
    simp only [sHat, cxSHat, ↓reduceIte, score_dirac_zero ht2_pos]
    change -(Real.exp h' / (Real.exp h' - 1)) • x + μ • cxE0 -
        -(ouVariance (cxGrid η 2))⁻¹ • x = α • x + μ • cxE0
    dsimp only [α]
    simp only [sub_eq_add_neg, add_smul, neg_smul, neg_neg]
    abel
  have hmem2 : MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ α • x + μ • cxE0) 2
      (ouMarginal (Measure.dirac 0) (cxGrid η 2)) := by
    rw [ouMarginal_dirac_zero]
    exact (MemLp.const_smul IsGaussian.memLp_two_id α).add (memLp_const _)
  have hint2 : Integrable (fun x ↦
      ‖sHat (cxGrid η 2) x - score (Measure.dirac 0) (cxGrid η 2) x‖ ^ 2)
      (ouMarginal (Measure.dirac 0) (cxGrid η 2)) := by
    simp_rw [herr2]
    exact hmem2.integrable_norm_pow two_ne_zero
  refine ⟨fun k hk1 hkK ↦ cxSHat_measurable μ hη0 hη1 hK1 hk1 hkK, ?_, ?_⟩
  · intro k _hk1 hkK
    by_cases hk : k = 2
    · subst hk
      exact hint2
    · have hne := cxGrid_ne_two hη0 hη1 hK1 hkK hk
      have hzero : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          ‖sHat (cxGrid η k) x - score (Measure.dirac 0) (cxGrid η k) x‖ ^ 2) = 0 := by
        ext x
        simp [sHat, cxSHat, hne]
      rw [hzero]
      exact integrable_zero _ _ _
  · have h2_mem : (2 : ℕ) ∈ Finset.Icc 1 (K + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum : (∑ k ∈ Finset.Icc 1 (K + 1), stepSize (cxGrid η) k *
        ∫ x, ‖sHat (cxGrid η k) x - score (Measure.dirac 0) (cxGrid η k) x‖ ^ 2
          ∂ouMarginal (Measure.dirac 0) (cxGrid η k)) =
        stepSize (cxGrid η) 2 *
          ∫ x, ‖α • x + μ • cxE0‖ ^ 2 ∂ouMarginal (Measure.dirac 0) (cxGrid η 2) := by
      rw [Finset.sum_eq_single 2]
      · congr 1
        simp_rw [herr2]
      · intro k hk hk2
        have hkK : k ≤ K + 1 := (Finset.mem_Icc.mp hk).2
        have hne := cxGrid_ne_two hη0 hη1 hK1 hkK hk2
        have hzero : (fun x : EuclideanSpace ℝ (Fin 1) ↦
            ‖sHat (cxGrid η k) x - score (Measure.dirac 0) (cxGrid η k) x‖ ^ 2) = 0 := by
          ext x
          simp [sHat, cxSHat, hne]
        simp [hzero]
      · intro h2n
        exact absurd h2_mem h2n
    rw [hsum]
    have ht2_val : cxGrid η 2 = 1 + η := by
      simp [cxGrid]
    have hou2_lt : ouVariance (cxGrid η 2) < 1 := ouVariance_lt_one _
    have hou2_gt : 1 / 2 < ouVariance (cxGrid η 2) := by
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hexp_gt : 3 < Real.exp (2 * cxGrid η 2) :=
        hexp2.trans_lt (Real.exp_lt_exp.mpr (by rw [ht2_val]; linarith))
      have hexp_neg : Real.exp (-2 * cxGrid η 2) < 1 / 3 := by
        rw [show -2 * cxGrid η 2 = -(2 * cxGrid η 2) by ring, Real.exp_neg]
        exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
      rw [ouVariance_def]
      linarith
    have hinv_gt : 1 < (ouVariance (cxGrid η 2))⁻¹ :=
      one_lt_inv_iff₀.mpr ⟨by linarith, hou2_lt⟩
    have hinv_lt : (ouVariance (cxGrid η 2))⁻¹ < 2 :=
      inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    have hh'_gt : 1 < h' := by
      dsimp only [h']
      rw [cxGrid_twoStepSize]
      nlinarith
    have hexph'_gt : 2 < Real.exp h' := by
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h2_le.trans_lt (Real.exp_lt_exp.mpr hh'_gt)
    have hfrac_gt : 1 < Real.exp h' / (Real.exp h' - 1) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hfrac_lt : Real.exp h' / (Real.exp h' - 1) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hα_sq : α ^ 2 ≤ 1 := by
      dsimp only [α]
      nlinarith
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
        ‖α • x + μ • cxE0‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * μ ^ 2 := fun x ↦ by
      have htri : ‖α • x + μ • cxE0‖ ≤ ‖α • x‖ + ‖μ • cxE0‖ := norm_add_le _ _
      have h1 : ‖α • x‖ = |α| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      have h2 : ‖μ • cxE0‖ = |μ| := by rw [norm_smul, Real.norm_eq_abs, cxE0_norm, mul_one]
      have hsq1 : ‖α • x + μ • cxE0‖ ^ 2 ≤ 2 * ‖α • x‖ ^ 2 + 2 * ‖μ • cxE0‖ ^ 2 := by
        nlinarith [norm_nonneg (α • x + μ • cxE0), norm_nonneg (α • x), norm_nonneg (μ • cxE0),
          sq_nonneg (‖α • x‖ - ‖μ • cxE0‖)]
      have hsq2 : ‖α • x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [h1, mul_pow, sq_abs]
        nlinarith [sq_nonneg ‖x‖]
      have hsq3 : ‖μ • cxE0‖ ^ 2 = μ ^ 2 := by rw [h2, sq_abs]
      linarith
    have hint_x2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
        (ouMarginal (Measure.dirac 0) (cxGrid η 2)) := by
      rw [ouMarginal_dirac_zero]
      exact IsGaussian.memLp_two_id.integrable_norm_pow two_ne_zero
    have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ 2 * ‖x‖ ^ 2 + 2 * μ ^ 2)
        (ouMarginal (Measure.dirac 0) (cxGrid η 2)) :=
      (hint_x2.const_mul 2).add (integrable_const _)
    have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖α • x + μ • cxE0‖ ^ 2)
        (ouMarginal (Measure.dirac 0) (cxGrid η 2)) :=
      hmem2.integrable_norm_pow two_ne_zero
    have hint_le : (∫ x, ‖α • x + μ • cxE0‖ ^ 2 ∂ouMarginal (Measure.dirac 0) (cxGrid η 2)) ≤
        T * εScore ^ 2 := by
      refine (integral_mono hint_lhs hint_rhs hpt).trans ?_
      rw [integral_add (hint_x2.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul, ouMarginal_dirac_zero,
        integral_norm_sq_multivariateGaussian_smul_one (ouVariance_pos ht2_pos)]
      have hμ_sq : μ ^ 2 = εScore ^ 2 * (T / 4) := by
        dsimp only [μ]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [ouVariance_lt_one (cxGrid η 2)]
    have hs2_le1 : stepSize (cxGrid η) 2 ≤ 1 := by
      rw [cxGrid_stepSize_two]
      linarith
    have hmul_le : stepSize (cxGrid η) 2 *
        ∫ x, ‖α • x + μ • cxE0‖ ^ 2 ∂ouMarginal (Measure.dirac 0) (cxGrid η 2) ≤
        T * εScore ^ 2 := by
      calc stepSize (cxGrid η) 2 *
            ∫ x, ‖α • x + μ • cxE0‖ ^ 2 ∂ouMarginal (Measure.dirac 0) (cxGrid η 2)
          ≤ 1 * (T * εScore ^ 2) := mul_le_mul hs2_le1 hint_le
            (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_one
        _ = T * εScore ^ 2 := one_mul _
    calc T⁻¹ * (stepSize (cxGrid η) 2 *
          ∫ x, ‖α • x + μ • cxE0‖ ^ 2 ∂ouMarginal (Measure.dirac 0) (cxGrid η 2))
        ≤ T⁻¹ * (T * εScore ^ 2) := mul_le_mul_of_nonneg_left hmul_le (by positivity)
      _ = εScore ^ 2 := by field_simp [hT_pos.ne']

private lemma cx_empiricalMidpoint_two {η μ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 100)
    (x : EuclideanSpace ℝ (Fin 1)) :
    empiricalMidpoint (cxSHat η μ) (cxGrid η) 2 x =
      ((Real.exp (stepSize (cxGrid η) 2 + stepSize (cxGrid η) 1) - 1) * μ) • cxE0 := by
  set h' := stepSize (cxGrid η) 2 + stepSize (cxGrid η) 1
  have hh'_pos : 0 < h' := by
    dsimp only [h']
    rw [cxGrid_twoStepSize]
    nlinarith
  have hexp_ne : Real.exp h' - 1 ≠ 0 := by
    linarith [Real.add_one_le_exp h']
  rw [empiricalMidpoint_apply]
  simp only [cxSHat, ↓reduceIte]
  change Real.exp h' • x + (Real.exp h' - 1) • (-(Real.exp h' / (Real.exp h' - 1)) • x +
      μ • cxE0) = ((Real.exp h' - 1) * μ) • cxE0
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  have hcancel : Real.exp h' + (Real.exp h' - 1) * -(Real.exp h' / (Real.exp h' - 1)) = 0 := by
    field_simp [hexp_ne]
    ring
  rw [hcancel, zero_smul, zero_add]

private lemma cx_algMarginal_one {η μ : ℝ} {K : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 100)
    (hK : 1 ≤ K) :
    algMarginal (cxSHat η μ) (cxGrid η) K 1 =
      multivariateGaussian
        ((Real.exp (-stepSize (cxGrid η) 1) *
          (Real.exp (stepSize (cxGrid η) 2 + stepSize (cxGrid η) 1) - 1) * μ) • cxE0)
        (ouVariance (stepSize (cxGrid η) 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have : IsProbabilityMeasure (algMarginal (cxSHat η μ) (cxGrid η) K 2) :=
    isProbabilityMeasure_algMarginal (cxSHat η μ)
      (fun k hk2 hkK ↦ cxSHat_measurable μ hη0 hη1 hK (by omega) hkK) (by omega) (by omega)
  rw [algMarginal_step (cxSHat η μ) (cxGrid η) K (k := 2) (by omega) (by omega)]
  have hconst : empiricalStepMeasure (cxSHat η μ) (cxGrid η) 2 = fun _ ↦
      multivariateGaussian
        ((Real.exp (-stepSize (cxGrid η) 1) *
          (Real.exp (stepSize (cxGrid η) 2 + stepSize (cxGrid η) 1) - 1) * μ) • cxE0)
        (ouVariance (stepSize (cxGrid η) 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext x
    rw [empiricalStepMeasure_apply, show (2 - 1 : ℕ) = 1 by rfl,
      cx_empiricalMidpoint_two hη0 hη1 x, noisingStepMeasure_apply, smul_smul, mul_assoc]
  rw [hconst, Measure.bind_const, measure_univ, one_smul]

private lemma cx_klDiv_ge {η εScore : ℝ} {K : ℕ} (hε : 0 < εScore) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 100) (hK : 1 ≤ K) (hT_pos : 0 < cxT η K) :
    cxT η K * εScore ^ 2 / (128 * η) ≤
      (InformationTheory.klDiv (ouMarginal (Measure.dirac 0) (cxGrid η 1))
        (algMarginal (cxSHat η (εScore * Real.sqrt (cxT η K / 4))) (cxGrid η) K 1)).toReal := by
  set T := cxT η K
  set μ := εScore * Real.sqrt (T / 4)
  set h₁ := stepSize (cxGrid η) 1
  set h' := stepSize (cxGrid η) 2 + stepSize (cxGrid η) 1
  set mAlg := Real.exp (-h₁) * (Real.exp h' - 1) * μ
  set v₁ := ouVariance (cxGrid η 1)
  set v₂ := ouVariance h₁
  have ht1_pos : 0 < cxGrid η 1 := (cxGrid_isValidGrid hη0 hη1 hK).t_pos (by omega)
  have hh1_pos : 0 < h₁ := (cxGrid_isValidGrid hη0 hη1 hK).stepSize_pos le_rfl (by omega)
  have hv1_pos : 0 < v₁ := ouVariance_pos ht1_pos
  have hv2_pos : 0 < v₂ := ouVariance_pos hh1_pos
  have hS1 : (v₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hv1_pos
  have hS2 : (v₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hv2_pos
  rw [ouMarginal_dirac_zero, cx_algMarginal_one hη0 hη1 hK,
    InformationTheory.toReal_klDiv_multivariateGaussian 0 (mAlg • cxE0) hS1 hS2]
  have hdet1 : (v₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = v₁ := by
    rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
  have hdet2 : (v₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = v₂ := by
    rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
  have hinv2 : (v₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      v₂⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := inv_smul_one hv2_pos
  have htr : ((v₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *
      (v₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).trace = v₁ / v₂ := by
    rw [hinv2, smul_mul_smul_comm, one_mul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, Nat.cast_one, mul_one, inv_mul_eq_div]
  have hquad : ⟪mAlg • cxE0 - 0,
      (v₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin (mAlg • cxE0 - 0)⟫ =
      mAlg ^ 2 / v₂ := by
    rw [sub_zero, hinv2]
    have hlin : (v₂⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (mAlg • cxE0) =
        v₂⁻¹ • (mAlg • cxE0) := by
      simp [smul_smul, mul_comm]
    rw [hlin, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, cxE0_norm]
    ring
  rw [hdet1, hdet2, Fintype.card_fin, Nat.cast_one, htr, hquad]
  have hr_pos : 0 < v₁ / v₂ := div_pos hv1_pos hv2_pos
  have hlog_sub : 0 ≤ Real.log (v₂ / v₁) - 1 + v₁ / v₂ := by
    have h := Real.log_le_sub_one_of_pos hr_pos
    have hinv : Real.log (v₂ / v₁) = -Real.log (v₁ / v₂) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hkl_ge : mAlg ^ 2 / (2 * v₂) ≤
      2⁻¹ * (Real.log (v₂ / v₁) - 1 + v₁ / v₂ + mAlg ^ 2 / v₂) := by
    have hdiv_eq : mAlg ^ 2 / (2 * v₂) = 2⁻¹ * (mAlg ^ 2 / v₂) := by ring
    linarith
  refine le_trans ?_ hkl_ge
  have hh1_eq : h₁ = 2 * η * (1 - η) := cxGrid_stepSize_one η
  have hexp_neg_h1 : 1 / 2 ≤ Real.exp (-h₁) := by
    have h1 := Real.add_one_le_exp (-h₁)
    have hle : h₁ ≤ 1 / 2 := by rw [hh1_eq]; nlinarith
    linarith
  have hh'_gt : 1 < h' := by
    dsimp only [h']
    rw [cxGrid_twoStepSize]
    nlinarith
  have hexph'_sub : 1 ≤ Real.exp h' - 1 := by
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith [h2_le.trans_lt (Real.exp_lt_exp.mpr hh'_gt)]
  have hμ_nn : 0 ≤ μ := by positivity
  have hmAlg_ge : μ / 2 ≤ mAlg := by
    calc μ / 2 = (1 / 2) * 1 * μ := by ring
      _ ≤ Real.exp (-h₁) * (Real.exp h' - 1) * μ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_neg_h1 hexph'_sub zero_le_one (by positivity)) hμ_nn
  have hmAlg_sq : T * εScore ^ 2 / 16 ≤ mAlg ^ 2 := by
    have hsq : (μ / 2) ^ 2 ≤ mAlg ^ 2 := by nlinarith
    have hμ_sq : μ ^ 2 = εScore ^ 2 * (T / 4) := by
      dsimp only [μ]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hv2_le : v₂ ≤ 4 * η := by
    have h1 := Real.add_one_le_exp (-2 * h₁)
    have hv2_sub : v₂ ≤ 2 * h₁ := by
      dsimp only [v₂]
      rw [ouVariance_def]
      linarith
    have hh1_le : h₁ ≤ 2 * η := by
      rw [hh1_eq]
      nlinarith
    linarith
  calc T * εScore ^ 2 / (128 * η)
      = (T * εScore ^ 2 / 16) / (8 * η) := by ring
    _ ≤ mAlg ^ 2 / (2 * v₂) := div_le_div₀ (by positivity) hmAlg_sq (by positivity) (by linarith)

/-! ### Uniqueness of Step-Size Schedules and Grid-Congruence Helpers -/

private lemma validGrid_eq_scheduleGrid {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) :
    ∀ j ≤ K + 1, t j = scheduleGrid T c K j := by
  have haux : ∀ n ≤ K + 1, t (K + 1 - n) = (backwardStep c)^[n] T := by
    intro n hn
    induction n with
    | zero => simpa using ht.t_last
    | succ m ih =>
      have hk1 : 1 ≤ K + 1 - m := by omega
      have hkK : K + 1 - m ≤ K + 1 := by omega
      have hs := (isStepSchedule_iff t K c).mp hsched (K + 1 - m) hk1 hkK
      rw [stepSize_apply] at hs
      have hsub : K + 1 - (m + 1) = K + 1 - m - 1 := by omega
      rw [hsub, Function.iterate_succ_apply', ← ih (by omega), backwardStep_apply]
      linarith
  intro j hj
  have hidx : K + 1 - (K + 1 - j) = j := by omega
  rw [scheduleGrid_def, ← haux (K + 1 - j) (by omega), hidx]

/-- Uniqueness of the step-size rate `c` and discretization grid `t` on `{0, ..., K + 1}`: for
any `δ, T` and `K` with `1 ≤ T` and `log (1 / δ) + T ≤ K`, any two valid grids `t₁, t₂` on
`[δ, T]` satisfying `IsStepSchedule` with rates `c₁, c₂` must have `c₁ = c₂` and agree on every
grid index `j ≤ K + 1`. -/
theorem unique_stepSchedule_of_validGrid {t₁ t₂ : ℕ → ℝ} {K : ℕ} {δ T c₁ c₂ : ℝ}
    (hT : 1 ≤ T) (hK : Real.log (1 / δ) + T ≤ (K : ℝ))
    (ht₁ : IsValidGrid t₁ K δ T) (hsched₁ : IsStepSchedule t₁ K c₁)
    (ht₂ : IsValidGrid t₂ K δ T) (hsched₂ : IsStepSchedule t₂ K c₂) :
    c₁ = c₂ ∧ ∀ j ≤ K + 1, t₁ j = t₂ j := by
  have hc₁_pos : 0 < c₁ := stepSchedule_pos ht₁ hsched₁
  have hc₂_pos : 0 < c₂ := stepSchedule_pos ht₂ hsched₂
  have hc₁_lt : c₁ < 1 := stepSchedule_lt_one hT hK ht₁ hsched₁
  have hc₂_lt : c₂ < 1 := stepSchedule_lt_one hT hK ht₂ hsched₂
  have h1 := validGrid_eq_scheduleGrid ht₁ hsched₁
  have h2 := validGrid_eq_scheduleGrid ht₂ hsched₂
  have h0 : scheduleGrid T c₁ K 0 = scheduleGrid T c₂ K 0 := by
    rw [← h1 0 (Nat.zero_le _), ← h2 0 (Nat.zero_le _), ht₁.t_zero, ht₂.t_zero]
  have hc_eq : c₁ = c₂ :=
    (strictAntiOn_scheduleGrid_zero (by linarith) K).injOn
      ⟨hc₁_pos.le, hc₁_lt⟩ ⟨hc₂_pos.le, hc₂_lt⟩ h0
  refine ⟨hc_eq, fun j hj ↦ ?_⟩
  rw [h1 j hj, h2 j hj, hc_eq]

private lemma algMarginal_congr_grid {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t₁ t₂ : ℕ → ℝ} {K : ℕ} (ht_eq : ∀ j ≤ K + 1, t₁ j = t₂ j) :
    ∀ j ≤ K + 1, algMarginal sHat t₁ K j = algMarginal sHat t₂ K j := by
  have haux : ∀ n ≤ K + 1,
      algMarginal sHat t₁ K (K + 1 - n) = algMarginal sHat t₂ K (K + 1 - n) := by
    intro n hn
    induction n with
    | zero => simp [algMarginal_init]
    | succ m ih =>
      have hk1 : 1 ≤ K + 1 - m := by omega
      have hkK : K + 1 - m ≤ K + 1 := by omega
      have hsub : K + 1 - (m + 1) = K + 1 - m - 1 := by omega
      rw [hsub, algMarginal_step sHat t₁ K hk1 hkK, algMarginal_step sHat t₂ K hk1 hkK,
        ih (by omega)]
      congr 1
      funext x
      simp only [empiricalStepMeasure_apply, empiricalMidpoint_apply, stepSize_apply]
      rw [ht_eq (K + 1 - m) hkK, ht_eq (K + 1 - m - 1) (by omega),
        ht_eq (K + 1 - m - 1 - 1) (by omega)]
  intro j hj
  have hidx : K + 1 - (K + 1 - j) = j := by omega
  rw [← hidx]
  exact haux (K + 1 - j) (by omega)

private lemma scoreEstimationBound_congr_grid {d : ℕ}
    {pData : Measure (EuclideanSpace ℝ (Fin d))}
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℕ → ℝ} {K : ℕ} {T εScore : ℝ}
    (ht_eq : ∀ j ≤ K + 1, t₁ j = t₂ j) :
    ScoreEstimationBound pData sHat t₁ K T εScore ↔
      ScoreEstimationBound pData sHat t₂ K T εScore := by
  have himp : ∀ {u v : ℕ → ℝ}, (∀ j ≤ K + 1, u j = v j) →
      ScoreEstimationBound pData sHat u K T εScore →
      ScoreEstimationBound pData sHat v K T εScore := by
    intro u v huv h
    refine ⟨?_, ?_, ?_⟩
    · intro k hk1 hkK
      rw [← huv k hkK]
      exact h.measurable_sHat k hk1 hkK
    · intro k hk1 hkK
      rw [← huv k hkK]
      exact h.integrable_err k hk1 hkK
    · have hsum : (∑ k ∈ Finset.Icc 1 (K + 1), stepSize v k *
          ∫ x, ‖sHat (v k) x - score pData (v k) x‖ ^ 2 ∂ouMarginal pData (v k)) =
          ∑ k ∈ Finset.Icc 1 (K + 1), stepSize u k *
          ∫ x, ‖sHat (u k) x - score pData (u k) x‖ ^ 2 ∂ouMarginal pData (u k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkK : k ≤ K + 1 := (Finset.mem_Icc.mp hk).2
        simp only [stepSize_apply]
        rw [← huv k hkK, ← huv (k - 1) (by omega)]
      rw [hsum]
      exact h.bound
  exact ⟨himp ht_eq, himp fun j hj ↦ (ht_eq j hj).symm⟩

/-! ### Main Counterexample Theorems -/

/-- Counterexample to the literal `d = 1` case of Theorem 3.1 (`main.tex`, lines 206–216):
for every constant `C : ℝ` and every `εScore > 0`, there exist
`0 < δ < 1 ≤ T` (with `δ < T`) and `K : ℕ` with `1 * (log (1 / δ) + T) < K` such that:

1. there exist a rate `c` and valid grid `t` with `0 < c < 1`, `c < (log (1 / δ) + T) / K`,
   `IsValidGrid t K δ T`, and `IsStepSchedule t K c`, unique in `c` and on `{0, ..., K + 1}`; and
2. for every `c : ℝ` and every `t : ℕ → ℝ` satisfying `IsValidGrid t K δ T` and
   `IsStepSchedule t K c`, there exist a probability measure `pData` on `ℝ^1`, a finite second
   moment `m₂`, and a score estimator `sHat` satisfying `HasSecondMoment pData m₂` and
   `ScoreEstimationBound pData sHat t K T εScore`, such that
   `C * (((1 : ℕ) + m₂) * exp (-T) + 1^2 * c^3 * K + T * εScore^2) < KL(p_{t_1} ‖ p̂_{t_1})`. -/
theorem exists_counterexample_main_theorem_dim_one (C : ℝ) {εScore : ℝ} (hε : 0 < εScore) :
    ∃ (δ T : ℝ) (K : ℕ),
      0 < δ ∧ δ < 1 ∧ 1 ≤ T ∧ δ < T ∧
      ((1 : ℕ) : ℝ) * (Real.log (1 / δ) + T) < (K : ℝ) ∧
      (∃ (c : ℝ) (t : ℕ → ℝ),
        0 < c ∧ c < 1 ∧ c < (Real.log (1 / δ) + T) / (K : ℝ) ∧
        IsValidGrid t K δ T ∧ IsStepSchedule t K c ∧
        ∀ (c' : ℝ) (t' : ℕ → ℝ),
          IsValidGrid t' K δ T → IsStepSchedule t' K c' →
          c' = c ∧ ∀ j ≤ K + 1, t' j = t j) ∧
      (∀ (c : ℝ) (t : ℕ → ℝ),
        IsValidGrid t K δ T → IsStepSchedule t K c →
        ∃ (pData : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure pData)
          (m₂ : ℝ) (sHat : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
          HasSecondMoment pData m₂ ∧
          ScoreEstimationBound pData sHat t K T εScore ∧
          C * ((((1 : ℕ) : ℝ) + m₂) * Real.exp (-T) +
                ((1 : ℕ) : ℝ) ^ 2 * c ^ 3 * (K : ℝ) + T * εScore ^ 2) <
            (InformationTheory.klDiv (ouMarginal pData (t 1))
              (algMarginal sHat t K 1)).toReal) := by
  let C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right C 1
  have hCC' : C ≤ C' := le_max_left C 1
  let η : ℝ := min (1 / 100 : ℝ) (εScore ^ 2 / (400 * C' * (1 + εScore ^ 2)))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 100 := min_le_left _ _
  have hη_bound : η ≤ εScore ^ 2 / (400 * C' * (1 + εScore ^ 2)) := min_le_right _ _
  let δ : ℝ := 2 * η ^ 2
  let c : ℝ := 1 - η
  let K : ℕ := max 20 (max ⌈(Real.log (1 / δ) + 2 * η + 10) / η⌉₊ ⌈20 / εScore ^ 2⌉₊)
  have hK20 : 20 ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by omega
  have hKε : 20 / εScore ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 20 _))
  have hK_log : (Real.log (1 / δ) + 2 * η + 10) / η ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 20 _))
  let T : ℝ := cxT η K
  let t : ℕ → ℝ := cxGrid η
  let pData : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  let sHat := cxSHat η (εScore * Real.sqrt (T / 4))
  have hT_half : (K : ℝ) / 2 ≤ T := cxT_ge_half hη0 hη1 hK1
  have hT_ge10 : 10 ≤ T := by
    have hK_ge20 : (20 : ℝ) ≤ K := by exact_mod_cast hK20
    linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]
    nlinarith
  have hlog_lt_K : ((1 : ℕ) : ℝ) * (Real.log (1 / δ) + T) < (K : ℝ) := by
    rw [div_le_iff₀ hη0] at hK_log
    have hTeq : T = 2 * η + (1 - η) * (K : ℝ) := cxT_eq hK1
    simp only [Nat.cast_one, one_mul]
    linarith
  have hlog_le_K : Real.log (1 / δ) + T ≤ (K : ℝ) := by
    simpa only [Nat.cast_one, one_mul] using hlog_lt_K.le
  have hvalid : IsValidGrid t K δ T := cxGrid_isValidGrid hη0 hη1 hK1
  have hsched : IsStepSchedule t K c := cxGrid_isStepSchedule hη0 hη1
  have hc_ub : c < (Real.log (1 / δ) + T) / (K : ℝ) :=
    stepSchedule_upper_bound hT_ge1 hK1 hvalid hsched
  have hkl_lt : C * ((((1 : ℕ) : ℝ) + 0) * Real.exp (-T) +
        ((1 : ℕ) : ℝ) ^ 2 * c ^ 3 * (K : ℝ) + T * εScore ^ 2) <
      (InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1)).toReal := by
    let B : ℝ := (((1 : ℕ) : ℝ) + 0) * Real.exp (-T) +
      ((1 : ℕ) : ℝ) ^ 2 * c ^ 3 * (K : ℝ) + T * εScore ^ 2
    have hB_nn : 0 ≤ B := by
      have hc0 : 0 ≤ c := by linarith
      positivity
    have hexp_le : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hc3_le : c ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hK_le : (K : ℝ) ≤ 2 * T := by linarith
    have hB_le : B ≤ 3 * T * (1 + εScore ^ 2) := by
      dsimp only [B]
      simp only [Nat.cast_one, add_zero, one_mul, one_pow]
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith [sq_nonneg εScore]
    have hCB : C * B ≤ 3 * C' * T * (1 + εScore ^ 2) := by
      calc C * B ≤ C' * B := mul_le_mul_of_nonneg_right hCC' hB_nn
        _ ≤ C' * (3 * T * (1 + εScore ^ 2)) := mul_le_mul_of_nonneg_left hB_le (by linarith)
        _ = 3 * C' * T * (1 + εScore ^ 2) := by ring
    have hη_mul : 400 * C' * (1 + εScore ^ 2) * η ≤ εScore ^ 2 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hη_bound
    have hη_T : 400 * C' * T * (1 + εScore ^ 2) * η ≤ T * εScore ^ 2 := by
      nlinarith
    have hfrac_lt : 3 * C' * T * (1 + εScore ^ 2) < T * εScore ^ 2 / (128 * η) := by
      have hpos_term : 0 < C' * T * (1 + εScore ^ 2) := by positivity
      have h1 : 3 * C' * T * (1 + εScore ^ 2) < (25 / 8) * C' * T * (1 + εScore ^ 2) := by
        linarith
      have h2 : (25 / 8) * C' * T * (1 + εScore ^ 2) =
          (400 * C' * T * (1 + εScore ^ 2) * η) / (128 * η) := by
        field_simp [hη0.ne']
        ring
      have h3 : (400 * C' * T * (1 + εScore ^ 2) * η) / (128 * η) ≤
          T * εScore ^ 2 / (128 * η) :=
        div_le_div_of_nonneg_right hη_T (by positivity)
      linarith
    exact (hCB.trans_lt hfrac_lt).trans_le (cx_klDiv_ge hε hη0 hη1 hK1 hT_pos)
  refine ⟨δ, T, K, hδ_pos, hδ_lt1, hT_ge1, hδ_lt1.trans_le hT_ge1, hlog_lt_K,
    ⟨c, t, by linarith, by linarith, hc_ub, hvalid, hsched, fun c' t' ht' hsched' ↦
      unique_stepSchedule_of_validGrid hT_ge1 hlog_le_K ht' hsched' hvalid hsched⟩, ?_⟩
  intro c' t' ht' hsched'
  obtain ⟨hc_eq, ht_eq⟩ :=
    unique_stepSchedule_of_validGrid hT_ge1 hlog_le_K ht' hsched' hvalid hsched
  refine ⟨pData, inferInstance, 0, sHat, hasSecondMoment_dirac_zero,
    (scoreEstimationBound_congr_grid ht_eq).mpr (cxSHat_scoreEstimationBound hε hη0 hη1 hK20 hKε),
    ?_⟩
  rw [hc_eq, ht_eq 1 (by omega), algMarginal_congr_grid sHat ht_eq 1 (by omega)]
  exact hkl_lt

/-- Direct syntactic negation of the literal `d = 1` case of Theorem 3.1
(`main.tex`, lines 206–216): there is no constant `C > 0` such
that for every `K : ℕ` and `0 < δ ≤ 1 ≤ T` with `δ < T` and `1 * (log (1 / δ) + T) < K`, there
exist a rate `c : ℝ` and grid `t : ℕ → ℝ` satisfying `IsValidGrid t K δ T` and
`IsStepSchedule t K c` for which the literal Theorem 3.1 KL upper bound holds across all
probability distributions `pData` on `ℝ^1`, finite second moments `m₂`, score-error levels
`εScore > 0`, and score estimators `sHat` satisfying `HasSecondMoment` and
`ScoreEstimationBound`. -/
theorem not_main_theorem_non_smooth_dim_one :
    ¬ ∃ C > 0, ∀ {K : ℕ} {δ T : ℝ},
      0 < δ → δ ≤ 1 → 1 ≤ T → δ < T →
      ((1 : ℕ) : ℝ) * (Real.log (1 / δ) + T) < (K : ℝ) →
      ∃ c : ℝ, ∃ t : ℕ → ℝ,
        IsValidGrid t K δ T ∧
        IsStepSchedule t K c ∧
        ∀ (pData : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure pData]
          (m₂ : ℝ) (sHat : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (εScore : ℝ),
          0 < εScore →
          HasSecondMoment pData m₂ →
          ScoreEstimationBound pData sHat t K T εScore →
          (InformationTheory.klDiv (ouMarginal pData (t 1))
            (algMarginal sHat t K 1)).toReal ≤
            C * ((((1 : ℕ) : ℝ) + m₂) * Real.exp (-T) +
              ((1 : ℕ) : ℝ) ^ 2 * c ^ 3 * (K : ℝ) + T * εScore ^ 2) := by
  rintro ⟨C, _hC, hthm⟩
  obtain ⟨δ, T, K, hδ0, hδ1, hT1, hδT, hK, _, hcx⟩ :=
    exists_counterexample_main_theorem_dim_one C (εScore := 1) zero_lt_one
  obtain ⟨c, t, ht, hsched, hbound⟩ := hthm hδ0 hδ1.le hT1 hδT hK
  obtain ⟨pData, _, m₂, sHat, hm₂, hscore, hlt⟩ := hcx c t ht hsched
  exact not_le_of_gt hlt (hbound pData m₂ sHat 1 zero_lt_one hm₂ hscore)

end Papers.arxiv_2508_16306

end
