module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eray Can Elumar, Cem Tekin, Osman Yagan,
   "Cost-aware LLM-based Online Dataset Annotation", arXiv:2505.15101 (v1),
   https://arxiv.org/abs/2505.15101v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15101.MajorityVoting
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev

/-!
# Extension to Correlated Model Outputs and Gaussian Copula Sampling

This module formalizes the correlated-output extension of weighted majority voting via Welford's
online mean, variance, and pairwise correlation estimator, spectral positive-semidefinite
eigenvalue clamping, Gaussian copula binary thresholding with exact marginal preservation, Monte
Carlo subset confidence estimation, and the synthetic context-dependent correlated reward process
with canonical equicorrelated matrices `Matrix.equicorr`. All results are proved under standard Lean
axioms.

## Main declarations

* `clipSymmUnit`, `WelfordAccumulator`, `welfordInit`, `welfordStep`, `welfordRun`,
  `welfordRun_mean_eq`, `welfordRun_m2_eq`, `welfordRun_stdDev_sq`: univariate Welford statistics.
* `OnlineCorrelationEstimator`, `onlineCorrInit`, `onlineCorrUpdate`, `onlineCorrUpdate_isSymm`,
  `onlineCorrUpdate_diag_one`, `onlineCorrUpdate_entries_mem_Icc`: multivariate online correlation
  estimator and preservation of symmetry, unit diagonal, and `[-1, 1]` entry bounds.
* `symmetrizeMatrix`, `spectralPSDProjection`, `posSemidef_spectralPSDProjection`,
  `spectralPSDProjection_eq_self_of_posSemidef`: spectral clamping onto the PSD cone.
* `stdNormalCDF`, `copulaBinaryOutcome`, `prob_stdNormalCDF_lt_eq`,
  `multivariate_copula_marginal_prob`, `hasLaw_copulaBinaryOutcome`, `monteCarloSampleIndicator`,
  `monteCarloSubsetConfidence`, `integral_monteCarloSampleIndicator_eq_subsetConfidence`: Gaussian
  copula thresholding, marginal Bernoulli laws, and Monte Carlo subset confidence.
* `syntheticLatentScore`, `syntheticBinaryReward`, `prob_quantile_lt_stdNormal_eq`,
  `hasLaw_and_moments_syntheticLatentScore`, `dotProduct_equicorr_mulVec`,
  `posSemidef_equicorr_iff`, `posSemidef_equicorr_of_mem_Icc`, `posDef_equicorr_fin`,
  `concrete_onlineCorr_and_equicorr_check`: synthetic context-dependent latent scores,
  equicorrelated positive-semidefinite/positive-definite criteria on `Matrix.equicorr`, and concrete
  multi-round verification.

## Source correspondence

* Online correlation estimator, Gaussian copula binary sampling, and Monte Carlo subset confidence:
  `arxiv.tex`, Appendix `append:exp_correlation`, Algorithms
  `alg:append_corr_estimator` and `alg:append_sample_correlated` (`arXiv:2505.15101v1`).
* Synthetic context-dependent correlated data generation and equicorrelated correlation matrices:
  `arxiv.tex`, Appendix `append:exp_sensitivity`, Algorithm
  `alg:synthetic_generation`, and Equation `eq:corr_matrix_example` (`arXiv:2505.15101v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_15101

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval RealInnerProductSpace Matrix

/-! ### Symmetric clipping and univariate Welford online statistics -/

/-- Clamping of a real scalar to the symmetric unit interval `[-1, 1]`. -/
def clipSymmUnit (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- Unfolding equation for `clipSymmUnit`. -/
theorem clipSymmUnit_def (x : ℝ) : clipSymmUnit x = max (-1) (min 1 x) := by rfl

/-- `clipSymmUnit x` always lies in `[-1, 1]`. -/
theorem clipSymmUnit_mem_Icc (x : ℝ) : clipSymmUnit x ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `clipSymmUnit` commutes with negation. -/
@[simp] theorem clipSymmUnit_neg (x : ℝ) : clipSymmUnit (-x) = -clipSymmUnit x := by
  rw [clipSymmUnit_def, clipSymmUnit_def]
  rcases le_total x (-1) with hx1 | hx1
  · rw [min_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by norm_num),
      max_eq_left hx1]; norm_num
  · rcases le_total x 1 with hx2 | hx2
    · rw [min_eq_right (by linarith), min_eq_right hx2, max_eq_right (by linarith),
        max_eq_right hx1]
    · rw [min_eq_right (by linarith), min_eq_left hx2, max_eq_left (by linarith),
        max_eq_right (by norm_num)]

/-- `clipSymmUnit` acts as the identity on `[-1, 1]`. -/
theorem clipSymmUnit_self_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    clipSymmUnit x = x := by rw [clipSymmUnit_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Univariate Welford accumulator storing observation count, running sample mean, centered sum of
squares, and unbiased sample standard deviation (`0` when `count ≤ 1`). -/
structure WelfordAccumulator where
  /-- Number of observations incorporated so far. -/
  count : ℕ
  /-- Running empirical mean of incorporated observations. -/
  mean : ℝ
  /-- Running sum of squared deviations from the current mean. -/
  m2 : ℝ
  /-- Running unbiased sample standard deviation (`0` when `count ≤ 1`). -/
  stdDev : ℝ

/-- Initial empty Welford accumulator. -/
def welfordInit : WelfordAccumulator := ⟨0, 0, 0, 0⟩

/-- Unfolding equation for `welfordInit`. -/
theorem welfordInit_def : welfordInit = ⟨0, 0, 0, 0⟩ := by rfl

/-- Single-observation Welford update incorporating scalar observation `r`. -/
noncomputable def welfordStep (acc : WelfordAccumulator) (r : ℝ) : WelfordAccumulator :=
  let n' := acc.count + 1; let delta := r - acc.mean
  let mu' := acc.mean + delta / (n' : ℝ); let m2' := acc.m2 + (r - mu') * (r - acc.mean)
  ⟨n', mu', m2', if 1 < n' then Real.sqrt (m2' / ((n' : ℝ) - 1)) else 0⟩

/-- Unfolding equation for `welfordStep`. -/
theorem welfordStep_def (acc : WelfordAccumulator) (r : ℝ) :
    welfordStep acc r =
      let n' := acc.count + 1; let delta := r - acc.mean
      let mu' := acc.mean + delta / (n' : ℝ); let m2' := acc.m2 + (r - mu') * (r - acc.mean)
      ⟨n', mu', m2', if 1 < n' then Real.sqrt (m2' / ((n' : ℝ) - 1)) else 0⟩ := by rfl

private theorem welfordStep_count (acc : WelfordAccumulator) (r : ℝ) :
    (welfordStep acc r).count = acc.count + 1 := rfl

private theorem welfordStep_mul_mean (acc : WelfordAccumulator) (r : ℝ) :
    ((acc.count + 1 : ℕ) : ℝ) * (welfordStep acc r).mean = (acc.count : ℝ) * acc.mean + r := by
  have hn : ((acc.count + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp [welfordStep]; field_simp [hn]; push_cast; ring

/-- `welfordStep` preserves nonnegativity of the centered sum-of-squares accumulator `m2`. -/
theorem welfordStep_m2_nonneg {acc : WelfordAccumulator} (h : 0 ≤ acc.m2) (r : ℝ) :
    0 ≤ (welfordStep acc r).m2 := by
  have hn : (0 : ℝ) < ((acc.count + 1 : ℕ) : ℝ) := by positivity
  have hprod : (r - (acc.mean + (r - acc.mean) / ((acc.count + 1 : ℕ) : ℝ))) * (r - acc.mean) =
      ((acc.count : ℝ) / ((acc.count + 1 : ℕ) : ℝ)) * (r - acc.mean) ^ 2 := by
    field_simp [hn.ne']; push_cast; ring
  dsimp [welfordStep]; rw [hprod]
  exact add_nonneg h (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le) (sq_nonneg _))

/-- Batch Welford execution folding `welfordStep` from `welfordInit` across `rs`. -/
noncomputable def welfordRun (rs : List ℝ) : WelfordAccumulator := rs.foldl welfordStep welfordInit

/-- Unfolding equation for `welfordRun`. -/
theorem welfordRun_def (rs : List ℝ) : welfordRun rs = rs.foldl welfordStep welfordInit := by rfl

private theorem welfordRun_concat (rs : List ℝ) (r : ℝ) :
    welfordRun (rs ++ [r]) = welfordStep (welfordRun rs) r := by simp [welfordRun_def]

/-- The observation count of `welfordRun rs` equals `rs.length`. -/
@[simp] theorem welfordRun_count (rs : List ℝ) : (welfordRun rs).count = rs.length := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [welfordRun_concat, welfordStep_count, ih, List.length_append]; rfl

private theorem welfordRun_length_mul_mean (rs : List ℝ) :
    (rs.length : ℝ) * (welfordRun rs).mean = rs.sum := by
  induction rs using List.reverseRecOn with
  | nil => simp [welfordRun_def, welfordInit_def]
  | append_singleton xs x ih =>
    rw [welfordRun_concat, List.length_append, List.length_singleton, List.sum_append,
      List.sum_singleton, ← welfordRun_count xs, welfordStep_mul_mean, welfordRun_count, ih]

/-- For `rs ≠ []`, `(welfordRun rs).mean` equals the exact arithmetic mean `rs.sum / rs.length`. -/
theorem welfordRun_mean_eq {rs : List ℝ} (hrs : rs ≠ []) :
    (welfordRun rs).mean = rs.sum / (rs.length : ℝ) := by
  have hlen : (rs.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff_ne_nil.mpr hrs).ne'
  rw [eq_div_iff hlen, mul_comm, welfordRun_length_mul_mean]

private theorem sum_map_sq_sub_const (ys : List ℝ) (c : ℝ) :
    (ys.map (fun x ↦ (x - c) ^ 2)).sum =
      (ys.map (fun x ↦ x ^ 2)).sum - 2 * c * ys.sum + (ys.length : ℝ) * c ^ 2 := by
  induction ys with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]; ring

private theorem sum_map_sq_sub_mean_append (xs : List ℝ) (r : ℝ) :
    ((xs ++ [r]).map (fun x ↦ (x - (welfordStep (welfordRun xs) r).mean) ^ 2)).sum =
      (xs.map (fun x ↦ (x - (welfordRun xs).mean) ^ 2)).sum +
        (r - (welfordStep (welfordRun xs) r).mean) * (r - (welfordRun xs).mean) := by
  let μ := (welfordRun xs).mean; let μ' := (welfordStep (welfordRun xs) r).mean
  have hxs_sum : xs.sum = (xs.length : ℝ) * μ := (welfordRun_length_mul_mean xs).symm
  have hstep : ((xs.length + 1 : ℕ) : ℝ) * μ' = (xs.length : ℝ) * μ + r := by
    simpa [μ, μ', welfordRun_count] using welfordStep_mul_mean (welfordRun xs) r
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  change (xs.map (fun x ↦ (x - μ') ^ 2)).sum + (r - μ') ^ 2 =
    (xs.map (fun x ↦ (x - μ) ^ 2)).sum + (r - μ') * (r - μ)
  rw [sum_map_sq_sub_const xs μ', sum_map_sq_sub_const xs μ, hxs_sum,
    show r = ((xs.length + 1 : ℕ) : ℝ) * μ' - (xs.length : ℝ) * μ by linarith]
  push_cast; ring

/-- Exact Welford centered sum-of-squares identity: `(welfordRun rs).m2` equals
`∑_{x ∈ rs} (x - (welfordRun rs).mean)^2`. -/
theorem welfordRun_m2_eq (rs : List ℝ) :
    (welfordRun rs).m2 = (rs.map (fun x ↦ (x - (welfordRun rs).mean) ^ 2)).sum := by
  induction rs using List.reverseRecOn with
  | nil => simp [welfordRun_def, welfordInit_def]
  | append_singleton xs r ih => rw [welfordRun_concat, sum_map_sq_sub_mean_append, ← ih]; rfl

private theorem welfordRun_m2_nonneg (rs : List ℝ) : 0 ≤ (welfordRun rs).m2 := by
  rw [welfordRun_m2_eq]
  exact List.sum_nonneg fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact sq_nonneg _

/-- For `1 < rs.length`, `((welfordRun rs).stdDev) ^ 2` equals the exact unbiased sample variance
`∑_{x ∈ rs} (x - mean)^2 / (rs.length - 1)`. -/
theorem welfordRun_stdDev_sq {rs : List ℝ} (hlen : 1 < rs.length) :
    ((welfordRun rs).stdDev) ^ 2 =
      (rs.map (fun x ↦ (x - (welfordRun rs).mean) ^ 2)).sum / ((rs.length : ℝ) - 1) := by
  induction rs using List.reverseRecOn with
  | nil => simp at hlen
  | append_singleton xs r _ =>
    have hlen' : 1 < xs.length + 1 := by simpa using hlen
    have hdenom : 0 ≤ ((xs.length + 1 : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((xs.length + 1 : ℕ) : ℝ) := by exact_mod_cast hlen'.le
      linarith
    have hstd : (welfordRun (xs ++ [r])).stdDev =
        Real.sqrt ((welfordRun (xs ++ [r])).m2 / (((xs.length + 1 : ℕ) : ℝ) - 1)) := by
      rw [welfordRun_concat]; simp [welfordStep, hlen']
    rw [hstd, List.length_append, List.length_singleton,
      Real.sq_sqrt (div_nonneg (welfordRun_m2_nonneg _) hdenom), welfordRun_m2_eq]

/-! ### Multivariate online correlation estimator -/

/-- State of the incremental pairwise correlation estimator across `K` models. -/
structure OnlineCorrelationEstimator (K : ℕ) where
  /-- Per-model univariate Welford statistics. -/
  uni : Fin K → WelfordAccumulator
  /-- Pairwise co-occurrence count matrix `N_{i, j}`. -/
  coCount : Matrix (Fin K) (Fin K) ℕ
  /-- Pairwise accumulated deviation matrix `M_{i, j}`. -/
  coDev : Matrix (Fin K) (Fin K) ℝ
  /-- Estimated correlation matrix `C_{i, j}`. -/
  corrMatrix : Matrix (Fin K) (Fin K) ℝ

/-- Initial `OnlineCorrelationEstimator` with identity correlation matrix `1`. -/
def onlineCorrInit (K : ℕ) : OnlineCorrelationEstimator K := ⟨fun _ ↦ welfordInit, 0, 0, 1⟩

/-- Unfolding equation for `onlineCorrInit`. -/
theorem onlineCorrInit_def (K : ℕ) : onlineCorrInit K = ⟨fun _ ↦ welfordInit, 0, 0, 1⟩ := by rfl

/-- Single-round update of `OnlineCorrelationEstimator` given reward vector `r` on subset `A`. -/
noncomputable def onlineCorrUpdate {K : ℕ} (est : OnlineCorrelationEstimator K)
    (r : Fin K → ℝ) (A : Finset (Fin K)) : OnlineCorrelationEstimator K :=
  let u := fun i ↦ if i ∈ A then welfordStep (est.uni i) (r i) else est.uni i
  let n := Matrix.of fun i j ↦
    if i ≠ j ∧ i ∈ A ∧ j ∈ A then est.coCount i j + 1 else est.coCount i j
  let m := Matrix.of fun i j ↦
    if i ≠ j ∧ i ∈ A ∧ j ∈ A then est.coDev i j + (r i - (u i).mean) * (r j - (u j).mean)
    else est.coDev i j
  ⟨u, n, m, Matrix.of fun i j ↦ if i ≠ j ∧ i ∈ A ∧ j ∈ A ∧ 1 < n i j then
    clipSymmUnit ((m i j / (((n i j : ℕ) : ℝ) - 1)) / ((u i).stdDev * (u j).stdDev))
    else est.corrMatrix i j⟩

/-- Unfolding equation for `onlineCorrUpdate`. -/
theorem onlineCorrUpdate_def {K : ℕ} (est : OnlineCorrelationEstimator K)
    (r : Fin K → ℝ) (A : Finset (Fin K)) :
    onlineCorrUpdate est r A =
      let u := fun i ↦ if i ∈ A then welfordStep (est.uni i) (r i) else est.uni i
      let n := Matrix.of fun i j ↦
        if i ≠ j ∧ i ∈ A ∧ j ∈ A then est.coCount i j + 1 else est.coCount i j
      let m := Matrix.of fun i j ↦
        if i ≠ j ∧ i ∈ A ∧ j ∈ A then est.coDev i j + (r i - (u i).mean) * (r j - (u j).mean)
        else est.coDev i j
      ⟨u, n, m, Matrix.of fun i j ↦ if i ≠ j ∧ i ∈ A ∧ j ∈ A ∧ 1 < n i j then
        clipSymmUnit ((m i j / (((n i j : ℕ) : ℝ) - 1)) / ((u i).stdDev * (u j).stdDev))
        else est.corrMatrix i j⟩ := by rfl

/-- `onlineCorrUpdate` preserves symmetry of `coCount`. -/
theorem onlineCorrUpdate_coCount_isSymm {K : ℕ} {est : OnlineCorrelationEstimator K}
    (hCount : est.coCount.IsSymm) (r : Fin K → ℝ) (A : Finset (Fin K)) :
    (onlineCorrUpdate est r A).coCount.IsSymm := by
  ext i j; rw [onlineCorrUpdate_def]; simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j <;> by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [hij, Ne.symm, hi, hj, hCount.apply i j]

/-- `onlineCorrUpdate` preserves symmetry of `coDev`. -/
theorem onlineCorrUpdate_coDev_isSymm {K : ℕ} {est : OnlineCorrelationEstimator K}
    (hDev : est.coDev.IsSymm) (r : Fin K → ℝ) (A : Finset (Fin K)) :
    (onlineCorrUpdate est r A).coDev.IsSymm := by
  ext i j; rw [onlineCorrUpdate_def]; simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
      simp [hij, hji, hi, hj, hDev.apply i j, mul_comm]

/-- `onlineCorrUpdate` preserves symmetry of `corrMatrix` whenever `coCount`, `coDev`, and
`corrMatrix` are symmetric. -/
theorem onlineCorrUpdate_isSymm {K : ℕ} {est : OnlineCorrelationEstimator K}
    (hCount : est.coCount.IsSymm) (hDev : est.coDev.IsSymm) (hCorr : est.corrMatrix.IsSymm)
    (r : Fin K → ℝ) (A : Finset (Fin K)) :
    (onlineCorrUpdate est r A).corrMatrix.IsSymm := by
  ext i j; rw [onlineCorrUpdate_def]; simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp only [ne_eq, hij, hji, hi, hj, not_false_eq_true, true_and, and_self, ↓reduceIte]
      rw [hCount.apply i j, hDev.apply i j, hCorr.apply i j, mul_comm (r j - _) (r i - _),
        mul_comm (welfordStep (est.uni j) (r j)).stdDev (welfordStep (est.uni i) (r i)).stdDev]
    all_goals simp [hi, hj, hCorr.apply i j]

/-- `onlineCorrUpdate` preserves unit diagonal entries of `corrMatrix`. -/
theorem onlineCorrUpdate_diag_one {K : ℕ} {est : OnlineCorrelationEstimator K}
    (hDiag : ∀ i, est.corrMatrix i i = 1) (r : Fin K → ℝ) (A : Finset (Fin K)) (i : Fin K) :
    (onlineCorrUpdate est r A).corrMatrix i i = 1 := by rw [onlineCorrUpdate_def]; simp [hDiag i]

/-- `onlineCorrUpdate` preserves membership of all `corrMatrix` entries in `[-1, 1]`. -/
theorem onlineCorrUpdate_entries_mem_Icc {K : ℕ} {est : OnlineCorrelationEstimator K}
    (hMem : ∀ i j, est.corrMatrix i j ∈ Set.Icc (-1 : ℝ) 1)
    (r : Fin K → ℝ) (A : Finset (Fin K)) (i j : Fin K) :
    (onlineCorrUpdate est r A).corrMatrix i j ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [onlineCorrUpdate_def]; dsimp only [Matrix.of_apply]
  split_ifs <;> first | exact clipSymmUnit_mem_Icc _ | exact hMem i j

/-! ### Spectral positive-semidefinite projection -/

/-- Symmetrization `(1 / 2) • (C + Cᵀ)` of a real `K × K` matrix. -/
noncomputable def symmetrizeMatrix {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ := (1 / 2 : ℝ) • (C + Cᵀ)

/-- Unfolding equation for `symmetrizeMatrix`. -/
theorem symmetrizeMatrix_def {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    symmetrizeMatrix C = (1 / 2 : ℝ) • (C + Cᵀ) := by rfl

/-- `symmetrizeMatrix C` is Hermitian (symmetric) for every real matrix `C`. -/
theorem isHermitian_symmetrizeMatrix {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    (symmetrizeMatrix C).IsHermitian := by
  ext i j; rw [symmetrizeMatrix_def]
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]; ring

private theorem symmetrizeMatrix_eq_self {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ} (hC : C.IsSymm) :
    symmetrizeMatrix C = C := by
  ext i j; rw [symmetrizeMatrix_def]; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have ht : Cᵀ i j = C i j := hC.apply i j; linarith

/-- Spectral projection of a real `K × K` matrix onto the positive-semidefinite cone via
symmetrization and clamping negative eigenvalues to `0`. -/
noncomputable def spectralPSDProjection {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  let hS := isHermitian_symmetrizeMatrix C
  let U : Matrix (Fin K) (Fin K) ℝ := (hS.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
  U * Matrix.diagonal (fun i ↦ max 0 (hS.eigenvalues i)) * Uᴴ

/-- Unfolding equation for `spectralPSDProjection`. -/
theorem spectralPSDProjection_def {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    spectralPSDProjection C =
      let hS := isHermitian_symmetrizeMatrix C
      let U : Matrix (Fin K) (Fin K) ℝ := (hS.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
      U * Matrix.diagonal (fun i ↦ max 0 (hS.eigenvalues i)) * Uᴴ := by rfl

/-- For every real `K × K` matrix `C`, `spectralPSDProjection C` is positive semidefinite. -/
theorem posSemidef_spectralPSDProjection {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    (spectralPSDProjection C).PosSemidef := by
  rw [spectralPSDProjection_def]
  exact (Matrix.PosSemidef.diagonal (fun i ↦ le_max_left 0 _)).mul_mul_conjTranspose_same _

/-- `spectralPSDProjection` fixes every positive-semidefinite matrix `C`. -/
theorem spectralPSDProjection_eq_self_of_posSemidef {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.PosSemidef) : spectralPSDProjection C = C := by
  have hSymm : symmetrizeMatrix C = C := symmetrizeMatrix_eq_self hC.isHermitian
  have hPSD_symm : (symmetrizeMatrix C).PosSemidef := hSymm.symm ▸ hC
  let hS := isHermitian_symmetrizeMatrix C
  have hmax : (fun i ↦ max 0 (hS.eigenvalues i)) = hS.eigenvalues :=
    funext fun i ↦ max_eq_right (hPSD_symm.eigenvalues_nonneg i)
  have hspec := hS.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [spectralPSDProjection_def]; dsimp only; rw [hmax]; exact hspec.symm.trans hSymm

/-! ### Gaussian copula binary thresholding and Monte Carlo subset confidence -/

/-- Standard normal cumulative distribution function `Φ(z) = cdf (gaussianReal 0 1) z`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ := cdf (gaussianReal 0 1) z

/-- Unfolding equation for `stdNormalCDF`. -/
theorem stdNormalCDF_def (z : ℝ) : stdNormalCDF z = cdf (gaussianReal 0 1) z := by rfl

private theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF := fun _ _ hab ↦ by
  rw [stdNormalCDF_def, stdNormalCDF_def]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hab

private theorem continuous_stdNormalCDF : Continuous stdNormalCDF := by
  rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_def]
  exact continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private theorem stdNormalCDF_quantile_eq {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormalCDF ((gaussianReal 0 1).quantile m) = m := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) := by
    simpa [funext stdNormalCDF_def] using continuous_stdNormalCDF
  rw [stdNormalCDF_def]
  exact Measure.cdf_quantile (gaussianReal 0 1) hcont hm.1 hm.2

/-- Exact probability integral transform identity for standard normal thresholding: for
`Z ~ N(0, 1)` and `m ∈ [0, 1]`, `P.real {ω | stdNormalCDF (Z ω) < m} = m`. -/
theorem prob_stdNormalCDF_lt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | stdNormalCDF (Z ω) < m} = m := by
  rw [hZ.measureReal_eq (p := fun z ↦ stdNormalCDF z < m)
    (measurableSet_lt continuous_stdNormalCDF.measurable measurable_const)]
  rcases eq_or_lt_of_le hm.1 with rfl | hm0
  · have hemp : {z : ℝ | stdNormalCDF z < 0} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        stdNormalCDF_def]
      exact (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
    simp [hemp]
  · rcases eq_or_lt_of_le hm.2 with rfl | hm1
    · have huniv : {z : ℝ | stdNormalCDF z < 1} = Set.univ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, stdNormalCDF_def]
        exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z
      simp [huniv]
    · let q := (gaussianReal 0 1).quantile m
      have hcq : stdNormalCDF q = m := stdNormalCDF_quantile_eq ⟨hm0, hm1⟩
      have hset : {z : ℝ | stdNormalCDF z < m} = Set.Iio q := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_Iio, ← hcq]
        exact strictMono_stdNormalCDF.lt_iff_lt
      have hsing : (gaussianReal 0 1).real {q} = 0 := by
        simpa using TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
          (le_refl q) (by simp) (Set.singleton_subset_iff.mpr ⟨le_refl q, le_refl q⟩)
      have hsing_enn : gaussianReal 0 1 {q} = 0 :=
        (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hsing
      have hprob : (gaussianReal 0 1).real (Set.Iic q) = (gaussianReal 0 1).real (Set.Iio q) := by
        rw [← Set.Iio_union_right, measureReal_def,
          measure_union' (Set.disjoint_singleton_right.mpr (by simp)) measurableSet_Iio,
          hsing_enn, add_zero, ← measureReal_def]
      rw [hset, ← hprob, ← cdf_eq_real, ← stdNormalCDF_def, hcq]

/-- Binary correctness sample `1{Φ(z_j) < μ_j}` obtained by coordinatewise Gaussian copula
thresholding of latent vector `z` at target marginals `mu`. -/
noncomputable def copulaBinaryOutcome {K : ℕ} (mu : Fin K → ℝ)
    (z : EuclideanSpace ℝ (Fin K)) (j : Fin K) : ℝ := if stdNormalCDF (z j) < mu j then 1 else 0

/-- Unfolding equation for `copulaBinaryOutcome`. -/
theorem copulaBinaryOutcome_def {K : ℕ} (mu : Fin K → ℝ)
    (z : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    copulaBinaryOutcome mu z j = if stdNormalCDF (z j) < mu j then 1 else 0 := by rfl

/-- Each coordinate `Z ω j` of `Z ~ N(0, C_psd)` with positive-semidefinite unit-diagonal `C_psd`
has standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_eval_multivariateGaussian_unit_diag {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} {C_psd : Matrix (Fin K) (Fin K) ℝ} (hPSD : C_psd.PosSemidef)
    (hDiag : ∀ j, C_psd j j = 1) {Z : Ω → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 C_psd) P) (j : Fin K) :
    HasLaw (fun ω ↦ Z ω j) (gaussianReal 0 1) P := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin K))) hPSD (i := j)
  have h0 : (0 : EuclideanSpace ℝ (Fin K)) j = 0 := rfl
  have h1 : (C_psd j j).toNNReal = 1 := by rw [hDiag j]; exact Real.toNNReal_one
  rw [h0, h1] at hmp; exact hmp.fun_comp_hasLaw hZ

/-- Marginal correctness probability preservation for Gaussian copula sampling: for
`Z ~ N(0, C_psd)` with positive-semidefinite unit-diagonal `C_psd`,
`P.real {ω | Φ(Z ω j) < mu j} = mu j`. -/
theorem multivariate_copula_marginal_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ}
    {C_psd : Matrix (Fin K) (Fin K) ℝ} (hPSD : C_psd.PosSemidef) (hDiag : ∀ j, C_psd j j = 1)
    {Z : Ω → EuclideanSpace ℝ (Fin K)} (hZ : HasLaw Z (multivariateGaussian 0 C_psd) P)
    (mu : Fin K → unitInterval) (j : Fin K) :
    P.real {ω | stdNormalCDF (Z ω j) < (mu j : ℝ)} = (mu j : ℝ) :=
  prob_stdNormalCDF_lt_eq (hasLaw_eval_multivariateGaussian_unit_diag hPSD hDiag hZ j)
    ⟨(mu j).2.1, (mu j).2.2⟩

/-- Exact Bernoulli marginal law of `copulaBinaryOutcome`: each coordinate `j` has law
`bernoulliMeasure 1 0 (mu j)`. -/
theorem hasLaw_copulaBinaryOutcome {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ}
    {C_psd : Matrix (Fin K) (Fin K) ℝ} (hPSD : C_psd.PosSemidef) (hDiag : ∀ j, C_psd j j = 1)
    {Z : Ω → EuclideanSpace ℝ (Fin K)} (hZ : HasLaw Z (multivariateGaussian 0 C_psd) P)
    (mu : Fin K → unitInterval) (j : Fin K) :
    HasLaw (fun ω ↦ copulaBinaryOutcome (fun k ↦ (mu k : ℝ)) (Z ω) j)
      (bernoulliMeasure (1 : ℝ) 0 (mu j)) P := by
  have hZj := hasLaw_eval_multivariateGaussian_unit_diag hPSD hDiag hZ j
  let E : Set ℝ := {x : ℝ | stdNormalCDF x < (mu j : ℝ)}
  have hprob : (gaussianReal 0 1).real E = (mu j : ℝ) :=
    prob_stdNormalCDF_lt_eq HasLaw.id ⟨(mu j).2.1, (mu j).2.2⟩
  have hE_meas : MeasurableSet E := measurableSet_lt continuous_stdNormalCDF.measurable
    measurable_const
  have hind := hasLaw_indicator_one_bernoulliMeasure (M := ℝ)
    (P := gaussianReal 0 1) hE_meas.nullMeasurableSet
  have hmu_eq : (⟨(gaussianReal 0 1).real E, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ :
      unitInterval) = mu j := Subtype.ext hprob
  rw [hmu_eq] at hind
  refine (hind.fun_comp hZj).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [copulaBinaryOutcome_def]
  by_cases h : stdNormalCDF (Z ω j) < (mu j : ℝ) <;> simp [E, Set.indicator, h]

/-- Indicator `1{W_A / 2 < ∑_{i ∈ A} w_i x_i}` of strict weighted-half correctness. -/
noncomputable def monteCarloSampleIndicator {K : ℕ} (A : Finset (Fin K)) (w x : Fin K → ℝ) : ℝ :=
  if totalWeight A w / 2 < ∑ i ∈ A, w i * x i then 1 else 0

/-- Unfolding equation for `monteCarloSampleIndicator`. -/
theorem monteCarloSampleIndicator_def {K : ℕ} (A : Finset (Fin K)) (w x : Fin K → ℝ) :
    monteCarloSampleIndicator A w x =
      if totalWeight A w / 2 < ∑ i ∈ A, w i * x i then 1 else 0 := by rfl

/-- Monte Carlo subset confidence estimator averaging `monteCarloSampleIndicator A w` across
`samples` (`0` when `samples = []`). -/
noncomputable def monteCarloSubsetConfidence {K : ℕ} (samples : List (Fin K → ℝ))
    (A : Finset (Fin K)) (w : Fin K → ℝ) : ℝ :=
  if samples.isEmpty then 0
  else (samples.map (monteCarloSampleIndicator A w)).sum / (samples.length : ℝ)

/-- Unfolding equation for `monteCarloSubsetConfidence`. -/
theorem monteCarloSubsetConfidence_def {K : ℕ} (samples : List (Fin K → ℝ))
    (A : Finset (Fin K)) (w : Fin K → ℝ) :
    monteCarloSubsetConfidence samples A w =
      if samples.isEmpty then 0
      else (samples.map (monteCarloSampleIndicator A w)).sum / (samples.length : ℝ) := by rfl

/-- `monteCarloSubsetConfidence` always takes values in `[0, 1]`. -/
theorem monteCarloSubsetConfidence_mem_Icc {K : ℕ} (samples : List (Fin K → ℝ))
    (A : Finset (Fin K)) (w : Fin K → ℝ) :
    monteCarloSubsetConfidence samples A w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [monteCarloSubsetConfidence_def]
  cases samples with
  | nil => simp
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
    have hlen_pos : (0 : ℝ) < ((x :: xs).length : ℝ) := by simp only [List.length_cons]; positivity
    have hsum : ∀ ys : List (Fin K → ℝ), 0 ≤ (ys.map (monteCarloSampleIndicator A w)).sum ∧
        (ys.map (monteCarloSampleIndicator A w)).sum ≤ (ys.length : ℝ) := fun ys ↦ by
      induction ys with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hy : 0 ≤ monteCarloSampleIndicator A w y ∧ monteCarloSampleIndicator A w y ≤ 1 := by
          rw [monteCarloSampleIndicator_def]; split_ifs <;> constructor <;> norm_num
        exact ⟨by linarith, by linarith⟩
    exact ⟨div_nonneg (hsum _).1 hlen_pos.le, (div_le_one hlen_pos).mpr (hsum _).2⟩

/-- Under conditional independence `X_i ~ Bernoulli(L_i)` on `A`, the expected value of
`monteCarloSampleIndicator A w (fun i ↦ X i ω)` equals `subsetConfidence A L w`. -/
theorem integral_monteCarloSampleIndicator_eq_subsetConfidence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} (A : Finset (Fin K)) (w : Fin K → ℝ) (L : Fin K → unitInterval)
    (X : Fin K → Ω → ℝ) (hIndep : iIndepFun (fun i : A ↦ X i.1) P)
    (hLaw : ∀ i ∈ A, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (L i)) P) :
    (∫ ω, monteCarloSampleIndicator A w (fun i ↦ X i ω) ∂P) =
      subsetConfidence A (fun i ↦ (L i : ℝ)) w := by
  let μ : A → Measure ℝ := fun i ↦ bernoulliMeasure (1 : ℝ) 0 (L i.1)
  have hPi : HasLaw (fun ω (i : A) ↦ X i.1 ω) (Measure.pi μ) P :=
    hIndep.hasLaw_pi fun i ↦ hLaw i.1 i.2
  let G : Set (A → ℝ) := {z | totalWeight A w / 2 < ∑ i : A, w i.1 * z i}
  have hG_meas : MeasurableSet G := measurableSet_lt measurable_const
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  let g : (A → ℝ) → ℝ := G.indicator 1
  have hg_meas : Measurable g := measurable_const.indicator hG_meas
  have hfn_eq : (fun ω ↦ monteCarloSampleIndicator A w (fun i ↦ X i ω)) =
      g ∘ (fun ω (i : A) ↦ X i.1 ω) := by
    ext ω
    simp only [Function.comp_apply, g, G, monteCarloSampleIndicator_def, ← Finset.sum_attach A]
    by_cases h : totalWeight A w / 2 < ∑ x ∈ A.attach, w x.1 * X x.1 ω <;> simp [Set.indicator, h]
  rw [hfn_eq, hPi.integral_comp hg_meas.aestronglyMeasurable]
  change (∫ z, G.indicator 1 z ∂Measure.pi μ) = _
  have hmeas_eq : (Measure.pi μ).real G = P.real {ω | (fun i : A ↦ X i.1 ω) ∈ G} :=
    (hPi.measureReal_eq (p := (· ∈ G)) hG_meas).symm
  have hEvent : {ω | (fun i : A ↦ X i.1 ω) ∈ G} =
      {ω | totalWeight A w / 2 < ∑ i ∈ A, w i * X i ω} := by
    ext ω; dsimp [G]; rw [← Finset.sum_attach A]
  rw [integral_indicator_one hG_meas, hmeas_eq, hEvent,
    prob_weightedCorrectSum_gt_half_eq_subsetConfidence A w L X hIndep hLaw]

/-! ### Synthetic context-dependent correlated model and equicorrelated matrices -/

/-- Context-dependent latent Gaussian score `z = ⟨θ, x⟩ + σ ε`. -/
noncomputable def syntheticLatentScore {d : ℕ} (theta x : EuclideanSpace ℝ (Fin d))
    (sigma eps : ℝ) : ℝ := inner ℝ theta x + sigma * eps

/-- Unfolding equation for `syntheticLatentScore`. -/
theorem syntheticLatentScore_def {d : ℕ} (theta x : EuclideanSpace ℝ (Fin d)) (sigma eps : ℝ) :
    syntheticLatentScore theta x sigma eps = inner ℝ theta x + sigma * eps := by rfl

/-- Thresholded binary reward `1{Φ⁻¹(1 - μ) < ⟨θ, x⟩ + σ ε}` in the synthetic correlated model. -/
noncomputable def syntheticBinaryReward {d : ℕ} (mu : ℝ) (theta x : EuclideanSpace ℝ (Fin d))
    (sigma eps : ℝ) : ℝ :=
  if (gaussianReal 0 1).quantile (1 - mu) < syntheticLatentScore theta x sigma eps then 1 else 0

/-- Unfolding equation for `syntheticBinaryReward`. -/
theorem syntheticBinaryReward_def {d : ℕ} (mu : ℝ) (theta x : EuclideanSpace ℝ (Fin d))
    (sigma eps : ℝ) :
    syntheticBinaryReward mu theta x sigma eps =
      if (gaussianReal 0 1).quantile (1 - mu) < syntheticLatentScore theta x sigma eps
      then 1 else 0 := by rfl

/-- Pure Gaussian copula marginal calibration: for `mu ∈ (0, 1)` and `eps ~ N(0, 1)`,
`P.real {ω | Φ⁻¹(1 - μ) < eps ω} = μ`. -/
theorem prob_quantile_lt_stdNormal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {eps : Ω → ℝ} (heps : HasLaw eps (gaussianReal 0 1) P) {mu : ℝ} (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | (gaussianReal 0 1).quantile (1 - mu) < eps ω} = mu := by
  let q := (gaussianReal 0 1).quantile (1 - mu)
  have h1mu : 1 - mu ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hmu.2], by linarith [hmu.1]⟩
  rw [heps.measureReal_eq (p := fun z ↦ q < z) measurableSet_Ioi]
  change (gaussianReal 0 1).real (Set.Ioi q) = mu
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero q]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hcq : cdf (gaussianReal 0 1) q = 1 - mu := by
    rw [← stdNormalCDF_def]; exact stdNormalCDF_quantile_eq h1mu
  linarith

/-- In the pure Gaussian copula regime (`theta = 0`, `sigma = 1`), `syntheticBinaryReward` equals
`1` with probability `mu` for any `mu ∈ (0, 1)` and `eps ~ N(0, 1)`. -/
theorem prob_syntheticBinaryReward_zero_theta_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (x : Ω → EuclideanSpace ℝ (Fin d))
    {eps : Ω → ℝ} (heps : HasLaw eps (gaussianReal 0 1) P) {mu : ℝ} (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | syntheticBinaryReward mu 0 (x ω) 1 (eps ω) = 1} = mu := by
  have hev : {ω | syntheticBinaryReward mu 0 (x ω) 1 (eps ω) = 1} =
      {ω | (gaussianReal 0 1).quantile (1 - mu) < eps ω} := by
    ext ω; simp [syntheticBinaryReward_def, syntheticLatentScore_def]
  rw [hev]; exact prob_quantile_lt_stdNormal_eq heps hmu

/-- Exact Gaussian law, zero mean, and variance `‖theta‖ ^ 2 + sigma ^ 2` of
`syntheticLatentScore theta (X ω) sigma (eps ω)` when `X ~ N(0, I_d)` is independent of
`eps ~ N(0, 1)`. -/
theorem hasLaw_and_moments_syntheticLatentScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (theta : EuclideanSpace ℝ (Fin d)) (sigma : ℝ) {X : Ω → EuclideanSpace ℝ (Fin d)}
    {eps : Ω → ℝ} (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (heps : HasLaw eps (gaussianReal 0 1) P) (hIndep : IndepFun X eps P) :
    HasLaw (fun ω ↦ syntheticLatentScore theta (X ω) sigma (eps ω))
      (gaussianReal 0 (‖theta‖ ^ 2 + sigma ^ 2).toNNReal) P ∧
    (∫ ω, syntheticLatentScore theta (X ω) sigma (eps ω) ∂P) = 0 ∧
    Var[fun ω ↦ syntheticLatentScore theta (X ω) sigma (eps ω); P] = ‖theta‖ ^ 2 + sigma ^ 2 := by
  have hf_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ theta x) :=
    (continuous_const.inner continuous_id).measurable
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) theta (Matrix.PosSemidef.one (n := Fin d) (R := ℝ))
  have h1 : inner ℝ theta ((Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)) theta) =
      ‖theta‖ ^ 2 := by simp
  rw [inner_zero_right theta, h1] at hmap
  let v1 : NNReal := (‖theta‖ ^ 2).toNNReal; let v2 : NNReal := (sigma ^ 2).toNNReal
  have hInnerLaw : HasLaw (fun ω ↦ inner ℝ theta (X ω)) (gaussianReal 0 v1) P :=
    (⟨hf_meas, hmap⟩ : MeasurePreserving _ _ _).fun_comp_hasLaw hX
  have hNoiseLaw : HasLaw (fun ω ↦ sigma * eps ω) (gaussianReal 0 v2) P := by
    have hv2 : NNReal.mk (sigma ^ 2) (sq_nonneg sigma) = v2 := by
      ext; simp [v2, Real.coe_toNNReal _ (sq_nonneg sigma)]
    simpa [hv2] using gaussianReal_const_mul heps sigma
  have hIndepTerms : IndepFun (fun ω ↦ inner ℝ theta (X ω)) (fun ω ↦ sigma * eps ω) P :=
    hIndep.comp hf_meas (measurable_const.mul measurable_id)
  have hSumMap := gaussianReal_add_gaussianReal_of_indepFun hIndepTerms hInnerLaw hNoiseLaw
  have hv_nonneg : 0 ≤ ‖theta‖ ^ 2 + sigma ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv_eq : v1 + v2 = (‖theta‖ ^ 2 + sigma ^ 2).toNNReal := by
    ext; simp [v1, v2, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ hv_nonneg]
  have hSumEq : ((fun ω ↦ inner ℝ theta (X ω)) + (fun ω ↦ sigma * eps ω)) =
      fun ω ↦ syntheticLatentScore theta (X ω) sigma (eps ω) := funext fun _ ↦ rfl
  rw [zero_add, hv_eq, hSumEq] at hSumMap
  have hScoreLaw : HasLaw (fun ω ↦ syntheticLatentScore theta (X ω) sigma (eps ω))
      (gaussianReal 0 (‖theta‖ ^ 2 + sigma ^ 2).toNNReal) P :=
    ⟨hInnerLaw.aemeasurable.add hNoiseLaw.aemeasurable, hSumMap⟩
  refine ⟨hScoreLaw, ?_, ?_⟩
  · rw [hScoreLaw.integral_eq, integral_id_gaussianReal]
  · rw [hScoreLaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hv_nonneg]

/-- Quadratic form identity for the canonical equicorrelated matrix `Matrix.equicorr (Fin K) gamma`:
`x ⬝ᵥ (Matrix.equicorr (Fin K) gamma *ᵥ x) = (1 - gamma) * ∑ i, x_i^2 + gamma * (∑ i, x_i)^2`. -/
theorem dotProduct_equicorr_mulVec {K : ℕ} (gamma : ℝ) (x : Fin K → ℝ) :
    x ⬝ᵥ (Matrix.equicorr (Fin K) gamma *ᵥ x) =
      (1 - gamma) * (∑ i : Fin K, x i ^ 2) + gamma * (∑ i : Fin K, x i) ^ 2 := by
  rw [Matrix.equicorr_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  · congr 1; simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · congr 1; simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]

private theorem equicorr_quad_lower_of_neg {K : ℕ} (hK2 : 2 ≤ K) {gamma : ℝ}
    (hgamma : gamma < 0) (x : Fin K → ℝ) :
    (1 + ((K : ℝ) - 1) * gamma) * (∑ i : Fin K, x i ^ 2) ≤
      (1 - gamma) * (∑ i : Fin K, x i ^ 2) + gamma * (∑ i : Fin K, x i) ^ 2 ∧
      0 < (K : ℝ) - 1 := by
  have hcs : (∑ i : Fin K, x i) ^ 2 ≤ (K : ℝ) * ∑ i : Fin K, x i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K))) (f := x)
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    linarith
  have hstep := mul_le_mul_of_nonpos_left hcs hgamma.le
  have hcomb : (1 - gamma) * (∑ i : Fin K, x i ^ 2) + gamma * ((K : ℝ) * ∑ i : Fin K, x i ^ 2) =
      (1 + ((K : ℝ) - 1) * gamma) * (∑ i : Fin K, x i ^ 2) := by ring
  exact ⟨by linarith, hKm1⟩

/-- Exact division-free positive-semidefiniteness characterization of
`Matrix.equicorr (Fin K) gamma` for `0 < K`: positive semidefinite iff `K = 1` or both `gamma ≤ 1`
and `0 ≤ 1 + (K - 1) * gamma`. -/
theorem posSemidef_equicorr_iff {K : ℕ} (hK : 0 < K) (gamma : ℝ) :
    (Matrix.equicorr (Fin K) gamma).PosSemidef ↔
      K = 1 ∨ (gamma ≤ 1 ∧ 0 ≤ 1 + ((K : ℝ) - 1) * gamma) := by
  constructor
  · intro hpsd
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK) with hK1 | hK2
    · exact Or.inl hK1.symm
    · right
      refine ⟨?_, ?_⟩
      · let e01 : Fin K → ℝ := fun i ↦ if i = ⟨0, hK⟩ then 1 else if i = ⟨1, hK2⟩ then -1 else 0
        have hq := hpsd.dotProduct_mulVec_nonneg e01
        change 0 ≤ e01 ⬝ᵥ (Matrix.equicorr (Fin K) gamma *ᵥ e01) at hq
        rw [dotProduct_equicorr_mulVec] at hq
        have hne01 : (⟨0, hK⟩ : Fin K) ≠ ⟨1, hK2⟩ := by intro h; cases h
        have hsum0 : ∑ i : Fin K, e01 i = 0 := by
          have hsub : ({⟨0, hK⟩, ⟨1, hK2⟩} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [e01, hi.1, hi.2]), Finset.sum_pair hne01]
          simp [e01, hne01.symm]
        have hsq2 : ∑ i : Fin K, e01 i ^ 2 = 2 := by
          have hsub : ({⟨0, hK⟩, ⟨1, hK2⟩} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [e01, hi.1, hi.2]), Finset.sum_pair hne01]
          simp [e01, hne01.symm]; norm_num
        rw [hsum0, hsq2] at hq; linarith
      · have hq := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin K ↦ (1 : ℝ))
        change 0 ≤ (fun _ : Fin K ↦ (1 : ℝ)) ⬝ᵥ
          (Matrix.equicorr (Fin K) gamma *ᵥ fun _ : Fin K ↦ (1 : ℝ)) at hq
        rw [dotProduct_equicorr_mulVec] at hq
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at hq
        have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
        nlinarith
  · rintro (rfl | ⟨hhigh, hlow⟩)
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_equicorr _ _)
        fun x ↦ ?_
      change 0 ≤ x ⬝ᵥ (Matrix.equicorr (Fin 1) gamma *ᵥ x)
      rw [dotProduct_equicorr_mulVec]; simp only [Fin.sum_univ_one]; ring_nf; exact sq_nonneg (x 0)
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_equicorr _ _)
        fun x ↦ ?_
      change 0 ≤ x ⬝ᵥ (Matrix.equicorr (Fin K) gamma *ᵥ x); rw [dotProduct_equicorr_mulVec]
      rcases le_or_gt 0 gamma with hgamma | hgamma
      · exact add_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)))
          (mul_nonneg hgamma (sq_nonneg _))
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK) with hK1 | hK2
        · subst hK1; simp only [Fin.sum_univ_one]; ring_nf; exact sq_nonneg (x 0)
        · obtain ⟨hquad, _⟩ := equicorr_quad_lower_of_neg hK2 hgamma x
          exact (mul_nonneg hlow (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))).trans hquad

/-- Positive-semidefiniteness of `Matrix.equicorr (Fin K) gamma` for `2 ≤ K` and
`gamma ∈ [-1 / (K - 1), 1]`. -/
theorem posSemidef_equicorr_of_mem_Icc {K : ℕ} (hK : 2 ≤ K) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Icc (-1 / ((K : ℝ) - 1)) 1) :
    (Matrix.equicorr (Fin K) gamma).PosSemidef := by
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  rw [posSemidef_equicorr_iff (by omega) gamma]
  exact Or.inr ⟨hgamma.2, by linarith [(div_le_iff₀ hKm1).mp hgamma.1]⟩

/-- Strict positive-definiteness of `Matrix.equicorr (Fin K) gamma` for `2 ≤ K` and
`gamma ∈ (-1 / (K - 1), 1)`. -/
theorem posDef_equicorr_fin {K : ℕ} (hK : 2 ≤ K) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (-1 / ((K : ℝ) - 1)) 1) :
    (Matrix.equicorr (Fin K) gamma).PosDef :=
  Matrix.posDef_equicorr_of_mem_Ioo (by simpa using hK) (by simpa using hgamma)

/-! ### Concrete multi-round correlation trace and seven-model equicorrelated check -/

private theorem onlineCorrUpdate_invariants {K : ℕ} {est : OnlineCorrelationEstimator K}
    (h : est.coCount.IsSymm ∧ est.coDev.IsSymm ∧ est.corrMatrix.IsSymm ∧
      (∀ i, est.corrMatrix i i = 1) ∧ ∀ i j, est.corrMatrix i j ∈ Set.Icc (-1 : ℝ) 1)
    (r : Fin K → ℝ) (A : Finset (Fin K)) :
    (onlineCorrUpdate est r A).coCount.IsSymm ∧ (onlineCorrUpdate est r A).coDev.IsSymm ∧
      (onlineCorrUpdate est r A).corrMatrix.IsSymm ∧
      (∀ i, (onlineCorrUpdate est r A).corrMatrix i i = 1) ∧
      ∀ i j, (onlineCorrUpdate est r A).corrMatrix i j ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨onlineCorrUpdate_coCount_isSymm h.1 r A, onlineCorrUpdate_coDev_isSymm h.2.1 r A,
    onlineCorrUpdate_isSymm h.1 h.2.1 h.2.2.1 r A, onlineCorrUpdate_diag_one h.2.2.2.1 r A,
    onlineCorrUpdate_entries_mem_Icc h.2.2.2.2 r A⟩

/-- Concrete three-observation univariate Welford trace on `[1, 0, 1]`, three-round two-model
(`K = 2`) `OnlineCorrelationEstimator` trace on aligned rewards `(1, 1)`, `(0, 0)`, `(1, 1)`, and
positive-definiteness and `spectralPSDProjection` fixed-point check on
`Matrix.equicorr (Fin 7) (1 / 5)`. -/
theorem concrete_onlineCorr_and_equicorr_check :
    (welfordRun [1, 0, 1]).count = 3 ∧ (welfordRun [1, 0, 1]).mean = 2 / 3 ∧
    (welfordRun [1, 0, 1]).m2 = 2 / 3 ∧ ((welfordRun [1, 0, 1]).stdDev) ^ 2 = 1 / 3 ∧
    (let e1 := onlineCorrUpdate (onlineCorrInit 2) (fun _ ↦ 1) Finset.univ
     let e2 := onlineCorrUpdate e1 (fun _ ↦ 0) Finset.univ
     let e3 := onlineCorrUpdate e2 (fun _ ↦ 1) Finset.univ
     e3.coCount 0 1 = 3 ∧ e3.corrMatrix 0 0 = 1 ∧
       e3.corrMatrix.IsSymm ∧ e3.corrMatrix 0 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
       0 < e3.corrMatrix 0 1) ∧
    (Matrix.equicorr (Fin 7) (1 / 5 : ℝ)).PosDef ∧
    (Matrix.equicorr (Fin 7) (1 / 5 : ℝ)).PosSemidef ∧
    spectralPSDProjection (Matrix.equicorr (Fin 7) (1 / 5 : ℝ)) =
      Matrix.equicorr (Fin 7) (1 / 5 : ℝ) := by
  have hpd7 : (Matrix.equicorr (Fin 7) (1 / 5 : ℝ)).PosDef :=
    posDef_equicorr_fin (by decide) ⟨by norm_num, by norm_num⟩
  refine ⟨by simp, by rw [welfordRun_mean_eq (by simp)]; norm_num,
    by rw [welfordRun_m2_eq, welfordRun_mean_eq (by simp)]; norm_num,
    by rw [welfordRun_stdDev_sq (by decide), welfordRun_mean_eq (by simp)]; norm_num,
    ?_, hpd7, hpd7.posSemidef, spectralPSDProjection_eq_self_of_posSemidef hpd7.posSemidef⟩
  dsimp only
  have h0 : (onlineCorrInit 2).coCount.IsSymm ∧ (onlineCorrInit 2).coDev.IsSymm ∧
      (onlineCorrInit 2).corrMatrix.IsSymm ∧ (∀ i, (onlineCorrInit 2).corrMatrix i i = 1) ∧
      ∀ i j, (onlineCorrInit 2).corrMatrix i j ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [onlineCorrInit_def]
    refine ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, Matrix.isSymm_one, fun i ↦ by simp,
      fun i j ↦ ?_⟩
    dsimp; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h3 := onlineCorrUpdate_invariants (onlineCorrUpdate_invariants
    (onlineCorrUpdate_invariants h0 (fun _ ↦ 1) Finset.univ) (fun _ ↦ 0) Finset.univ)
    (fun _ ↦ 1) Finset.univ
  refine ⟨by simp [onlineCorrUpdate_def, onlineCorrInit_def], h3.2.2.2.1 0, h3.2.2.1,
    h3.2.2.2.2 0 1, ?_⟩
  simp only [onlineCorrUpdate_def, onlineCorrInit_def, welfordStep_def, welfordInit_def,
    clipSymmUnit_def, Finset.mem_univ, Matrix.of_apply, ne_eq, zero_ne_one, not_false_eq_true,
    and_self, ↓reduceIte]
  norm_num

end Papers.arxiv_2505_15101
