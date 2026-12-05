module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-fan Wang, Yu Tu, Kai Zhang, Dai Zhou,
   Onur Bilgen, "An adaptive switch strategy for acquisition functions in Bayesian optimization
   of wind farm layout", arXiv:2502.10778 (v1), https://arxiv.org/abs/2502.10778v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Kriging Surrogate and Constrained Latin Hypercube Sampling

This module formalizes the constant-trend anisotropic power-exponential Kriging surrogate and the
constrained Latin hypercube sampling (LHS) initialization procedure for wind farm layout design in
standard Lean axioms:

1. **Power-exponential correlation and covariance kernels (`powerExpDist`, `powerExpCorr`,
   `krigingCov`, `powerExpGram`, `powerExpCrossVec`)**: coordinatewise weighted distance exponent
   $\sum_{k=1}^m \theta_k |x_k - y_k|^p$, correlation kernel
   $R(x, y) = \exp(-\sum_{k=1}^m \theta_k |x_k - y_k|^p)$, process covariance $\sigma^2 R(x, y)$,
   training-site Gram matrix, and cross-correlation vector.
2. **Schoenberg and Wendland positive-definiteness theorems (`isConditionallyNegDef_powerExpDist`,
   `posSemidef_powerExpCorr`, `isStrictlyPosDef_powerExpCorr`,
   `posDef_powerExpGram_of_injective`, `not_posSemidef_powerExpCorr_four`)**: conditional negative
   definiteness of `powerExpDist` and positive semidefiniteness of `powerExpCorr` for $p \in (0, 2]$
   and $\theta_k \ge 0$, strict positive definiteness via Wendland's $L^1$ criterion for
   $p \in (0, 2]$ and $\theta_k > 0$, positive definiteness and positive determinant of every
   injective training Gram matrix, and sharpness of the $p \le 2$ threshold at $p = 4$.
3. **Constant-trend Kriging emulator and zero-uncertainty interpolation (`krigingEmulator`,
   `krigingPredVar`, `krigingPredStd`, `krigingSimpleVar`, `krigingSimpleStd`)**: identification
   with ordinary-mean simple Kriging, exact training-site interpolation $\hat{f}(X_i) = Y_i$,
   vanishing predictive variance and standard deviation at every training point, and strict
   positivity of predictive variance and standard deviation off the training set.
4. **Standard and constrained Latin hypercube sampling (`rectBox`, `lhsStratum`,
   `IsLatinHypercubeSample`, `mkLatinHypercubeSample`, `constrainedDomain`, `constrainedLHSStep`,
   `constrainedLHS`)**: equal-measure marginal strata partitioning $[\mathrm{lo}_j, \mathrm{hi}_j]$,
   explicit permutation-and-offset LHS construction with injectivity and positive-definite Gram
   matrices on interior offsets, and iterative constrained LHS filtering and deficit expansion on
   irregular feasible domains $D = D_0 \cap F$.

## Main declarations

* `Papers.arxiv_2502_10778.powerExpDist`, `Papers.arxiv_2502_10778.powerExpCorr`,
  `Papers.arxiv_2502_10778.krigingCov`, `Papers.arxiv_2502_10778.powerExpGram`,
  `Papers.arxiv_2502_10778.powerExpCrossVec`: power-exponential correlation and covariance
  kernels, training Gram matrix, and cross-correlation vector.
* `Papers.arxiv_2502_10778.isConditionallyNegDef_powerExpDist`,
  `Papers.arxiv_2502_10778.posSemidef_powerExpCorr`,
  `Papers.arxiv_2502_10778.isStrictlyPosDef_powerExpCorr`,
  `Papers.arxiv_2502_10778.posDef_powerExpGram_of_injective`,
  `Papers.arxiv_2502_10778.not_posSemidef_powerExpCorr_four`: positive-definiteness and exponent
  sharpness theorems.
* `Papers.arxiv_2502_10778.krigingEmulator`, `Papers.arxiv_2502_10778.krigingPredVar`,
  `Papers.arxiv_2502_10778.krigingPredStd`, `Papers.arxiv_2502_10778.krigingSimpleStd`,
  `Papers.arxiv_2502_10778.krigingEmulator_apply_sample`,
  `Papers.arxiv_2502_10778.krigingPredVar_apply_sample`,
  `Papers.arxiv_2502_10778.krigingPredVar_pos_of_forall_ne`: constant-trend Kriging predictor,
  exact interpolation, zero training uncertainty, and off-sample uncertainty positivity.
* `Papers.arxiv_2502_10778.rectBox`, `Papers.arxiv_2502_10778.lhsStratum`,
  `Papers.arxiv_2502_10778.IsLatinHypercubeSample`,
  `Papers.arxiv_2502_10778.mkLatinHypercubeSample`,
  `Papers.arxiv_2502_10778.constrainedDomain`, `Papers.arxiv_2502_10778.constrainedLHSStep`,
  `Papers.arxiv_2502_10778.constrainedLHS`: standard and constrained Latin hypercube sampling.

## Source correspondence

* `\label{sec:kriging}` and `\label{equ:KG}` in `main.tex`
  (lines 159–181): `powerExpDist`, `powerExpCorr`, `krigingCov`, `powerExpGram`,
  `powerExpCrossVec`, `isConditionallyNegDef_powerExpDist`, `posSemidef_powerExpCorr`,
  `isStrictlyPosDef_powerExpCorr`, `posDef_powerExpGram_of_injective`, `krigingEmulator`,
  `krigingPredVar`, `krigingPredStd`, `krigingSimpleStd`, `krigingEmulator_eq_simpleKrigingMean`,
  `krigingEmulator_apply_sample`, `krigingPredVar_apply_sample`, `krigingPredStd_apply_sample`,
  `krigingPredVar_pos_of_forall_ne`, `krigingPredStd_pos_of_forall_ne`.
* `\label{sec:lhs}` and `\label{algo:lhs}` in `main.tex`
  (lines 183–220): `rectBox`, `lhsStratum`, `lhsStratum_subset_Icc`, `iUnion_lhsStratum_eq_Icc`,
  `volume_lhsStratum`, `IsLatinHypercubeSample`, `mkLatinHypercubeSample`,
  `isLatinHypercubeSample_mkLatinHypercubeSample`, `injective_mkLatinHypercubeSample`,
  `posDef_powerExpGram_mkLatinHypercubeSample`, `constrainedDomain`, `filterFeasible`,
  `filterFeasibleApart`, `lhsDeficit`, `constrainedLHSStep`, `constrainedLHS`,
  `mem_constrainedDomain_of_mem_constrainedLHS`, `nodup_constrainedLHS`,
  `lhsDeficit_constrainedLHSStep_le`, `le_length_constrainedLHS_of_step_progress`,
  `le_length_constrainedLHS_of_sufficient_batch`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexOrder Matrix ENNReal

namespace Papers.arxiv_2502_10778

/-! ### Power-exponential correlation and covariance kernels -/

section PowerExponentialKernels

/-- Coordinatewise weighted power-exponential distance exponent
$\sum_{k=1}^m \theta_k |x_k - y_k|^p$ on $\mathbb{R}^m$. -/
noncomputable def powerExpDist {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, θ k * |x k - y k| ^ p

lemma powerExpDist_def {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    powerExpDist θ p x y = ∑ k : Fin m, θ k * |x k - y k| ^ p := rfl

@[simp] theorem powerExpDist_self {m : ℕ} (θ : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (x : Fin m → ℝ) :
    powerExpDist θ p x x = 0 := by simp [powerExpDist_def, Real.zero_rpow hp.ne']

@[simp] theorem powerExpDist_zero_weights {m : ℕ} (p : ℝ) (x y : Fin m → ℝ) :
    powerExpDist (0 : Fin m → ℝ) p x y = 0 := by simp [powerExpDist_def]

/-- Symmetry of `powerExpDist` in its two spatial arguments. -/
theorem powerExpDist_comm {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    powerExpDist θ p x y = powerExpDist θ p y x := by simp_rw [powerExpDist_def, abs_sub_comm]

/-- Translation invariance of `powerExpDist`: the exponent on $(x, y)$ equals that on
$(x - y, 0)$. -/
theorem powerExpDist_sub_zero {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    powerExpDist θ p x y = powerExpDist θ p (x - y) 0 := by simp [powerExpDist_def]

/-- Nonnegativity of `powerExpDist` when all coordinate weights satisfy $\theta_k \ge 0$. -/
theorem powerExpDist_nonneg {m : ℕ} {θ : Fin m → ℝ} (hθ : ∀ k, 0 ≤ θ k) (p : ℝ)
    (x y : Fin m → ℝ) : 0 ≤ powerExpDist θ p x y :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hθ k) (Real.rpow_nonneg (abs_nonneg _) p)

/-- Separation characterization: for $p > 0$ and $\theta_k > 0$, `powerExpDist θ p x y = 0` iff
$x = y$. -/
theorem powerExpDist_eq_zero_iff {m : ℕ} {θ : Fin m → ℝ} {p : ℝ} (hp : 0 < p)
    (hθ : ∀ k, 0 < θ k) (x y : Fin m → ℝ) :
    powerExpDist θ p x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact powerExpDist_self θ hp x⟩
  rw [powerExpDist_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_nonneg (hθ k).le (Real.rpow_nonneg (abs_nonneg _) p))] at h0
  ext k
  rcases mul_eq_zero.mp (h0 k (Finset.mem_univ k)) with hθ0 | hrpow0
  · exact absurd hθ0 (hθ k).ne'
  · exact sub_eq_zero.mp (abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hrpow0))

/-- Anisotropic power-exponential correlation kernel
$R(x, y) = \exp\bigl(-\sum_{k=1}^m \theta_k |x_k - y_k|^p\bigr)$ on $\mathbb{R}^m$. -/
noncomputable def powerExpCorr {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) : ℝ :=
  Real.exp (-powerExpDist θ p x y)

lemma powerExpCorr_def {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    powerExpCorr θ p x y = Real.exp (-powerExpDist θ p x y) := rfl

@[simp] theorem powerExpCorr_self {m : ℕ} (θ : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (x : Fin m → ℝ) :
    powerExpCorr θ p x x = 1 := by simp [powerExpCorr_def, powerExpDist_self θ hp x]

/-- Symmetry of the power-exponential correlation kernel: $R(x, y) = R(y, x)$. -/
theorem powerExpCorr_comm {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    powerExpCorr θ p x y = powerExpCorr θ p y x := by
  rw [powerExpCorr_def, powerExpCorr_def, powerExpDist_comm]

/-- Translation invariance of the power-exponential correlation kernel: $R(x, y) = R(x - y, 0)$. -/
theorem powerExpCorr_sub_zero {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    powerExpCorr θ p x y = powerExpCorr θ p (x - y) 0 := by
  rw [powerExpCorr_def, powerExpCorr_def, powerExpDist_sub_zero]

/-- Strict positivity of the power-exponential correlation kernel: $0 < R(x, y)$. -/
theorem powerExpCorr_pos {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    0 < powerExpCorr θ p x y := Real.exp_pos _

/-- Upper bound $R(x, y) \le 1$ when all coordinate weights satisfy $\theta_k \ge 0$. -/
theorem powerExpCorr_le_one {m : ℕ} {θ : Fin m → ℝ} {p : ℝ} (hθ : ∀ k, 0 ≤ θ k)
    (x y : Fin m → ℝ) : powerExpCorr θ p x y ≤ 1 := by
  rw [powerExpCorr_def, Real.exp_le_one_iff]; linarith [powerExpDist_nonneg hθ p x y]

/-- For $p > 0$ and $\theta_k > 0$, $R(x, y) = 1$ if and only if $x = y$. -/
theorem powerExpCorr_eq_one_iff {m : ℕ} {θ : Fin m → ℝ} {p : ℝ} (hp : 0 < p)
    (hθ : ∀ k, 0 < θ k) (x y : Fin m → ℝ) :
    powerExpCorr θ p x y = 1 ↔ x = y := by
  rw [powerExpCorr_def, Real.exp_eq_one_iff, neg_eq_zero, powerExpDist_eq_zero_iff hp hθ]

/-- Gaussian process covariance kernel $\mathrm{Cov}[\epsilon(x), \epsilon(y)] = \sigma^2 R(x, y)$.
-/
noncomputable def krigingCov {m : ℕ} (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) : ℝ :=
  σ ^ 2 * powerExpCorr θ p x y

lemma krigingCov_def {m : ℕ} (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    krigingCov σ θ p x y = σ ^ 2 * powerExpCorr θ p x y := rfl

@[simp] theorem krigingCov_self {m : ℕ} (σ : ℝ) (θ : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (x : Fin m → ℝ) : krigingCov σ θ p x x = σ ^ 2 := by
  simp [krigingCov_def, powerExpCorr_self θ hp x]

@[simp] theorem krigingCov_zero_scale {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    krigingCov 0 θ p x y = 0 := by simp [krigingCov_def]

/-- Symmetry of the Kriging covariance kernel. -/
theorem krigingCov_comm {m : ℕ} (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    krigingCov σ θ p x y = krigingCov σ θ p y x := by
  rw [krigingCov_def, krigingCov_def, powerExpCorr_comm]

/-- Nonnegativity of the Kriging covariance kernel across all pairs $(x, y)$. -/
theorem krigingCov_nonneg {m : ℕ} (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (x y : Fin m → ℝ) :
    0 ≤ krigingCov σ θ p x y :=
  mul_nonneg (sq_nonneg σ) (powerExpCorr_pos θ p x y).le

/-- Strict positivity of the Kriging covariance kernel when $\sigma \ne 0$. -/
theorem krigingCov_pos {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (θ : Fin m → ℝ) (p : ℝ)
    (x y : Fin m → ℝ) : 0 < krigingCov σ θ p x y :=
  mul_pos (sq_pos_of_ne_zero hσ) (powerExpCorr_pos θ p x y)

/-- Power-exponential training-site correlation Gram matrix $R(X)_{i, j} = R(X_i, X_j)$. -/
noncomputable def powerExpGram {n : Type*} {m : ℕ} (θ : Fin m → ℝ) (p : ℝ)
    (X : n → Fin m → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ powerExpCorr θ p (X i) (X j)

lemma powerExpGram_def {n : Type*} {m : ℕ} (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) :
    powerExpGram θ p X = Matrix.of fun i j ↦ powerExpCorr θ p (X i) (X j) := rfl

@[simp, grind =] lemma powerExpGram_apply {n : Type*} {m : ℕ} (θ : Fin m → ℝ) (p : ℝ)
    (X : n → Fin m → ℝ) (i j : n) :
    powerExpGram θ p X i j = powerExpCorr θ p (X i) (X j) := rfl

/-- Symmetry of `powerExpGram`. -/
theorem isSymm_powerExpGram {n : Type*} {m : ℕ} (θ : Fin m → ℝ) (p : ℝ)
    (X : n → Fin m → ℝ) : (powerExpGram θ p X).IsSymm := by
  ext i j; exact powerExpCorr_comm θ p (X j) (X i)

/-- Unit diagonal of `powerExpGram` when $p > 0$. -/
theorem powerExpGram_diag {n : Type*} {m : ℕ} (θ : Fin m → ℝ) {p : ℝ} (hp : 0 < p)
    (X : n → Fin m → ℝ) (i : n) :
    powerExpGram θ p X i i = 1 := powerExpCorr_self θ hp (X i)

/-- Cross-correlation vector $r(X, x)_i = R(X_i, x)$ between training sites $X$ and query $x$. -/
noncomputable def powerExpCrossVec {n : Type*} {m : ℕ} (θ : Fin m → ℝ) (p : ℝ)
    (X : n → Fin m → ℝ) (x : Fin m → ℝ) : n → ℝ :=
  fun i ↦ powerExpCorr θ p (X i) x

lemma powerExpCrossVec_def {n : Type*} {m : ℕ} (θ : Fin m → ℝ) (p : ℝ)
    (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    powerExpCrossVec θ p X x = fun i ↦ powerExpCorr θ p (X i) x := rfl

@[simp, grind =] lemma powerExpCrossVec_apply {n : Type*} {m : ℕ} (θ : Fin m → ℝ) (p : ℝ)
    (X : n → Fin m → ℝ) (x : Fin m → ℝ) (i : n) :
    powerExpCrossVec θ p X x i = powerExpCorr θ p (X i) x := rfl

/-- Evaluating `powerExpCrossVec` at $X_i$ recovers the $i$-th column of `powerExpGram`. -/
theorem powerExpCrossVec_apply_sample {n : Type*} {m : ℕ} (θ : Fin m → ℝ) (p : ℝ)
    (X : n → Fin m → ℝ) (i : n) :
    powerExpCrossVec θ p X (X i) = (powerExpGram θ p X).col i := rfl

end PowerExponentialKernels

/-! ### Schoenberg and Wendland positive-definiteness theorems and exponent sharpness -/

section PositiveDefiniteness

/-- For $0 < p \le 2$ and $\theta_k \ge 0$, `powerExpDist θ p` is conditionally negative definite
on $\mathbb{R}^m$. -/
theorem isConditionallyNegDef_powerExpDist {m : ℕ} {θ : Fin m → ℝ} {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 ≤ θ k) :
    TauCeti.IsConditionallyNegDef (powerExpDist θ p) := by
  have h1d : TauCeti.IsConditionallyNegDef (fun a b : ℝ ↦ |a - b| ^ p) :=
    (TauCeti.isConditionallyNegDef_norm_sub_rpow (V := ℝ) hp₀ hp₂).congr fun a b ↦ by
      rw [Real.norm_eq_abs]
  have hcoord (k : Fin m) :
      TauCeti.IsConditionallyNegDef (fun x y : Fin m → ℝ ↦ θ k * |x k - y k| ^ p) :=
    (h1d.comp fun x : Fin m → ℝ ↦ x k).smul (hθ k)
  exact (TauCeti.IsConditionallyNegDef.sum (s := Finset.univ) fun k _ ↦ hcoord k).congr
    fun _ _ ↦ rfl

/-- By Schoenberg's exponential theorem, for $0 < p \le 2$ and $\theta_k \ge 0$, `powerExpCorr θ p`
is positive semidefinite on $\mathbb{R}^m$. -/
theorem posSemidef_powerExpCorr {m : ℕ} {θ : Fin m → ℝ} {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 ≤ θ k) :
    Matrix.PosSemidef (powerExpCorr θ p) := by
  have hexp := (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp
    (isConditionallyNegDef_powerExpDist hp₀ hp₂ hθ)) 1 zero_le_one
  have heq : (fun x y : Fin m → ℝ ↦ Real.exp (-(1 * powerExpDist θ p x y))) =
      powerExpCorr θ p := by ext x y; simp [powerExpCorr_def]
  exact heq ▸ hexp

/-- For $0 < p \le 2$ and $\theta_k \ge 0$, every Gram matrix `powerExpGram θ p X` is positive
semidefinite. -/
theorem posSemidef_powerExpGram {n : Type*} {m : ℕ} {θ : Fin m → ℝ} {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 ≤ θ k) (X : n → Fin m → ℝ) :
    (powerExpGram θ p X).PosSemidef :=
  (posSemidef_powerExpCorr hp₀ hp₂ hθ).submatrix X

private lemma continuous_powerExpCorr_euclidean_real {m : ℕ} (θ : Fin m → ℝ) {p : ℝ}
    (hp₀ : 0 < p) :
    Continuous fun z : EuclideanSpace ℝ (Fin m) ↦
      powerExpCorr θ p (EuclideanSpace.equiv (Fin m) ℝ z) 0 := by
  refine Real.continuous_exp.comp (Continuous.neg ?_)
  refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
  exact (continuous_abs.comp (((continuous_apply k).comp
    (EuclideanSpace.equiv (Fin m) ℝ).continuous).sub continuous_const)).rpow_const
      fun _ ↦ Or.inr hp₀.le

private lemma norm_rpow_le_powerExpDist_euclidean {m : ℕ} (hm : 0 < m) {θ : Fin m → ℝ} {p : ℝ}
    (hp₀ : 0 < p) (hθ : ∀ k, 0 < θ k) :
    ∃ c > 0, ∀ z : EuclideanSpace ℝ (Fin m),
      c * ‖z‖ ^ p ≤ powerExpDist θ p (EuclideanSpace.equiv (Fin m) ℝ z) 0 := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  let θ₀ : ℝ := (Finset.univ.image θ).min' (huniv.image θ)
  have hθ₀_pos : 0 < θ₀ := by
    obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (huniv.image θ))
    change 0 < (Finset.univ.image θ).min' (huniv.image θ)
    rw [← hk_eq]; exact hθ k
  have hθ₀_le : ∀ k, θ₀ ≤ θ k := fun k ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem θ (Finset.mem_univ k))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  refine ⟨θ₀ / (Real.sqrt (m : ℝ)) ^ p, div_pos hθ₀_pos (Real.rpow_pos_of_pos hsqrtm_pos p),
    fun z ↦ ?_⟩
  have hsum_sq : ∑ _k : Fin m, ‖z‖ ^ 2 / (m : ℝ) ≤ ∑ k : Fin m, (z k) ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq z, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_le_of_sum_le huniv hsum_sq
  have hcoord : ‖z‖ / Real.sqrt (m : ℝ) ≤ |z k₀| := by
    have hsq := Real.sqrt_le_sqrt hk₀
    rwa [Real.sqrt_div (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq_eq_abs] at hsq
  have hrpow := Real.rpow_le_rpow (div_nonneg (norm_nonneg z) hsqrtm_pos.le) hcoord hp₀.le
  rw [Real.div_rpow (norm_nonneg z) hsqrtm_pos.le] at hrpow
  let f : Fin m → ℝ := fun k ↦ θ k * |EuclideanSpace.equiv (Fin m) ℝ z k - (0 : Fin m → ℝ) k| ^ p
  have hf_k0 : f k₀ = θ k₀ * |z k₀| ^ p := by simp [f]
  have hf_le : f k₀ ≤ ∑ k : Fin m, f k := Finset.single_le_sum (f := f)
    (fun k _ ↦ mul_nonneg (hθ k).le (Real.rpow_nonneg (abs_nonneg _) p)) (Finset.mem_univ k₀)
  calc
    θ₀ / (Real.sqrt (m : ℝ)) ^ p * ‖z‖ ^ p = θ₀ * (‖z‖ ^ p / (Real.sqrt (m : ℝ)) ^ p) := by ring
    _ ≤ θ₀ * |z k₀| ^ p := mul_le_mul_of_nonneg_left hrpow hθ₀_pos.le
    _ ≤ θ k₀ * |z k₀| ^ p :=
      mul_le_mul_of_nonneg_right (hθ₀_le k₀) (Real.rpow_nonneg (abs_nonneg _) p)
    _ = f k₀ := hf_k0.symm
    _ ≤ powerExpDist θ p (EuclideanSpace.equiv (Fin m) ℝ z) 0 := hf_le

private lemma integrable_powerExpCorr_euclidean {m : ℕ} {θ : Fin m → ℝ} {p : ℝ}
    (hp₀ : 0 < p) (hθ : ∀ k, 0 < θ k) :
    Integrable fun z : EuclideanSpace ℝ (Fin m) ↦
      (powerExpCorr θ p (EuclideanSpace.equiv (Fin m) ℝ z) 0 : ℂ) := by
  have hcont_real := continuous_powerExpCorr_euclidean_real θ hp₀
  refine Integrable.ofReal ?_
  have hjap : Integrable fun z : EuclideanSpace ℝ (Fin m) ↦ (1 + ‖z‖) ^ (-((m : ℝ) + 1)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine hjap.mono' hcont_real.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have hz0 : z = 0 := Subsingleton.elim z 0
    subst hz0
    change ‖powerExpCorr θ p (EuclideanSpace.equiv (Fin 0) ℝ 0) 0‖ ≤ _
    rw [map_zero, powerExpCorr_self θ hp₀ 0]; norm_num
  · obtain ⟨c, hc_pos, hcdist⟩ := norm_rpow_le_powerExpDist_euclidean hm hp₀ hθ
    obtain ⟨K, hK⟩ := exists_nat_gt (((m : ℝ) + 1) / p)
    have hKp : (m : ℝ) + 1 < (K : ℝ) * p := (div_lt_iff₀ hp₀).mp hK
    let M : ℝ := max ((2 : ℝ) ^ (m + 1)) ((2 : ℝ) ^ (m + 1) * (K.factorial : ℝ) / c ^ K)
    refine (hjap.const_mul M).mono' hcont_real.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    change ‖powerExpCorr θ p (EuclideanSpace.equiv (Fin m) ℝ z) 0‖ ≤ _
    rw [Real.norm_of_nonneg (powerExpCorr_pos θ p _ _).le]
    have h1z_pos : 0 < 1 + ‖z‖ := by positivity
    have hpow2 : (2 : ℝ) ^ ((m : ℝ) + 1) = (2 : ℝ) ^ (m + 1) := by
      rw [← Nat.cast_add_one, Real.rpow_natCast]
    by_cases hz1 : ‖z‖ ≤ 1
    · have h1le : (1 + ‖z‖) ^ ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (m + 1) := by
        rw [← hpow2]; exact Real.rpow_le_rpow h1z_pos.le (by linarith) (by positivity)
      have hmul : (1 + ‖z‖) ^ ((m : ℝ) + 1) * (1 + ‖z‖) ^ (-((m : ℝ) + 1)) = 1 := by
        rw [← Real.rpow_add h1z_pos, add_neg_cancel, Real.rpow_zero]
      have hprod : 1 ≤ (2 : ℝ) ^ (m + 1) * (1 + ‖z‖) ^ (-((m : ℝ) + 1)) := by
        nlinarith [Real.rpow_pos_of_pos h1z_pos (-((m : ℝ) + 1))]
      exact (powerExpCorr_le_one (fun k ↦ (hθ k).le) _ _).trans
        (hprod.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · push Not at hz1
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
      have hgrow : (1 + ‖z‖) ^ ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (m + 1) * (‖z‖ ^ p) ^ K := calc
        (1 + ‖z‖) ^ ((m : ℝ) + 1) ≤ (2 * ‖z‖) ^ ((m : ℝ) + 1) :=
          Real.rpow_le_rpow h1z_pos.le (by linarith) (by positivity)
        _ = (2 : ℝ) ^ (m + 1) * ‖z‖ ^ ((m : ℝ) + 1) := by
          rw [Real.mul_rpow zero_le_two hz_pos.le, hpow2]
        _ ≤ (2 : ℝ) ^ (m + 1) * ‖z‖ ^ ((K : ℝ) * p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz1.le hKp.le) (by positivity)
        _ = (2 : ℝ) ^ (m + 1) * (‖z‖ ^ p) ^ K := by
          rw [mul_comm (K : ℝ) p, Real.rpow_mul hz_pos.le, Real.rpow_natCast]
      have hexp_lb := (Real.pow_div_factorial_le_exp (x := c * ‖z‖ ^ p) (by positivity) K).trans
        (Real.exp_le_exp.mpr (hcdist z))
      have hexp_ub : powerExpCorr θ p (EuclideanSpace.equiv (Fin m) ℝ z) 0 ≤
          (K.factorial : ℝ) / (c ^ K * (‖z‖ ^ p) ^ K) := by
        rw [powerExpCorr_def, Real.exp_neg]
        have hinv := inv_anti₀ (by positivity : 0 < (c * ‖z‖ ^ p) ^ K / (K.factorial : ℝ)) hexp_lb
        rwa [inv_div, mul_pow] at hinv
      have hrat : ((‖z‖ ^ p) ^ K)⁻¹ ≤ (2 : ℝ) ^ (m + 1) * (1 + ‖z‖) ^ (-((m : ℝ) + 1)) := by
        rw [Real.rpow_neg h1z_pos.le, ← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc
        powerExpCorr θ p (EuclideanSpace.equiv (Fin m) ℝ z) 0
            ≤ ((K.factorial : ℝ) / c ^ K) * ((‖z‖ ^ p) ^ K)⁻¹ := by
          simpa [div_mul_eq_div_mul_one_div, one_div] using hexp_ub
        _ ≤ ((K.factorial : ℝ) / c ^ K) * ((2 : ℝ) ^ (m + 1) * (1 + ‖z‖) ^ (-((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = ((2 : ℝ) ^ (m + 1) * (K.factorial : ℝ) / c ^ K) * (1 + ‖z‖) ^ (-((m : ℝ) + 1)) := by
          ring
        _ ≤ M * (1 + ‖z‖) ^ (-((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- By Schoenberg's theorem and Wendland's $L^1$ criterion, for $0 < p \le 2$ and strictly positive
coordinate length-scale weights $\theta_k > 0$, the anisotropic power-exponential correlation kernel
`powerExpCorr θ p` is strictly positive definite on $\mathbb{R}^m$. -/
theorem isStrictlyPosDef_powerExpCorr {m : ℕ} {θ : Fin m → ℝ} {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k) :
    Matrix.IsStrictlyPosDef (powerExpCorr θ p) := by
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  let F : EuclideanSpace ℝ (Fin m) → ℂ := fun z ↦ (powerExpCorr θ p (e z) 0 : ℂ)
  have hsub_eq : (fun a b : EuclideanSpace ℝ (Fin m) ↦ F (a - b)) =
      fun a b ↦ (powerExpCorr θ p (e a) (e b) : ℂ) := by
    ext a b; dsimp [F]; rw [map_sub, ← powerExpCorr_sub_zero]
  have hpsd : Matrix.PosSemidef (fun a b : EuclideanSpace ℝ (Fin m) ↦ F (a - b)) := by
    rw [hsub_eq]
    exact Matrix.posSemidef_ofReal_iff.mpr
      ((posSemidef_powerExpCorr hp₀ hp₂ (fun k ↦ (hθ k).le)).submatrix e)
  have hF_strict : TauCeti.IsStrictlyPositiveDefiniteSub F :=
    (TauCeti.IsPositiveDefiniteSub.of_posSemidef hpsd).isStrictlyPositiveDefiniteSub_of_integrable
      (Complex.continuous_ofReal.comp (continuous_powerExpCorr_euclidean_real θ hp₀))
      (integrable_powerExpCorr_euclidean hp₀ hθ)
      ⟨0, Complex.ofReal_ne_zero.mpr (powerExpCorr_pos θ p _ _).ne'⟩
  rw [TauCeti.isStrictlyPositiveDefiniteSub_iff, hsub_eq] at hF_strict
  have hpull := hF_strict.comp_injective e.symm.injective
  have heq : (fun x y : Fin m → ℝ ↦ (powerExpCorr θ p (e (e.symm x)) (e (e.symm y)) : ℂ)) =
      fun x y ↦ (powerExpCorr θ p x y : ℂ) := by ext x y; simp
  rw [heq] at hpull
  exact (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp hpull

/-- For any finite index type $n$, $0 < p \le 2$, strictly positive weights $\theta_k > 0$, and
injective training sites $X : n \to \mathrm{Fin}\, m \to \mathbb{R}$, `powerExpGram θ p X` is
symmetric positive definite. -/
theorem posDef_powerExpGram_of_injective {n : Type*} [Finite n] {m : ℕ}
    {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) :
    (powerExpGram θ p X).PosDef :=
  (isStrictlyPosDef_powerExpCorr hp₀ hp₂ hθ).posDef_submatrix hX

/-- Invertibility of `powerExpGram θ p X` on pairwise distinct training sites when $0 < p \le 2$
and $\theta_k > 0$. -/
theorem isUnit_powerExpGram_of_injective {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) :
    IsUnit (powerExpGram θ p X) :=
  (posDef_powerExpGram_of_injective hp₀ hp₂ hθ hX).isUnit

/-- Strict determinant positivity $0 < \det R(X)$ on pairwise distinct training sites when
$0 < p \le 2$ and $\theta_k > 0$. -/
theorem det_powerExpGram_pos_of_injective {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) :
    0 < (powerExpGram θ p X).det :=
  (posDef_powerExpGram_of_injective hp₀ hp₂ hθ hX).det_pos

/-- Sharpness of the $p \le 2$ Schoenberg exponent bound on a $3 \times 3$ Gram matrix: at $p = 4$,
$m = 1$, and $\theta = (1)$, the Gram matrix on $0, 1/2, 1$ is not positive semidefinite. -/
theorem not_posSemidef_powerExpGram_four :
    ¬ (powerExpGram (fun _ : Fin 1 ↦ (1 : ℝ)) 4
        ![fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ 1]).PosSemidef := by
  intro hpsd
  let X : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ 1]
  let c : Fin 3 → ℝ := ![1, -2, 1]
  have hnn : 0 ≤ star c ⬝ᵥ (powerExpGram (fun _ : Fin 1 ↦ (1 : ℝ)) 4 X *ᵥ c) :=
    hpsd.dotProduct_mulVec_nonneg c
  have hc : c 0 = 1 ∧ c 1 = -2 ∧ c 2 = 1 := ⟨rfl, rfl, rfl⟩
  have hd_diag : ∀ i : Fin 3, powerExpCorr (fun _ : Fin 1 ↦ (1 : ℝ)) 4 (X i) (X i) = 1 :=
    fun i ↦ powerExpCorr_self _ (by norm_num) _
  have hd01 : powerExpCorr (fun _ : Fin 1 ↦ (1 : ℝ)) 4 (X 0) (X 1) = Real.exp (-1 / 16) := by
    rw [powerExpCorr_def, powerExpDist_def, Fin.sum_univ_one]; congr 1; norm_num [X]
  have hd12 : powerExpCorr (fun _ : Fin 1 ↦ (1 : ℝ)) 4 (X 1) (X 2) = Real.exp (-1 / 16) := by
    rw [powerExpCorr_def, powerExpDist_def, Fin.sum_univ_one]; congr 1; norm_num [X]
  have hd02 : powerExpCorr (fun _ : Fin 1 ↦ (1 : ℝ)) 4 (X 0) (X 2) = Real.exp (-1) := by
    rw [powerExpCorr_def, powerExpDist_def, Fin.sum_univ_one]; congr 1; norm_num [X]
  have hd10 := (powerExpCorr_comm (fun _ : Fin 1 ↦ (1 : ℝ)) 4 (X 1) (X 0)).trans hd01
  have hd21 := (powerExpCorr_comm (fun _ : Fin 1 ↦ (1 : ℝ)) 4 (X 2) (X 1)).trans hd12
  have hd20 := (powerExpCorr_comm (fun _ : Fin 1 ↦ (1 : ℝ)) 4 (X 2) (X 0)).trans hd02
  have hquad : star c ⬝ᵥ (powerExpGram (fun _ : Fin 1 ↦ (1 : ℝ)) 4 X *ᵥ c) =
      6 - 8 * Real.exp (-1 / 16) + 2 * Real.exp (-1) := by
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, powerExpGram_apply, hc.1, hc.2.1,
      hc.2.2, hd_diag, hd01, hd10, hd12, hd21, hd02, hd20]
    ring
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)]
  linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]

/-- Sharpness of the $p \le 2$ Schoenberg exponent bound: at $p = 4$, $m = 1$, and $\theta = (1)$,
`powerExpCorr (fun _ ↦ 1) 4` is not positive semidefinite. -/
theorem not_posSemidef_powerExpCorr_four :
    ¬ Matrix.PosSemidef (powerExpCorr (fun _ : Fin 1 ↦ (1 : ℝ)) 4) := fun hpsd ↦
  not_posSemidef_powerExpGram_four
    (hpsd.submatrix ![fun _ : Fin 1 ↦ (0 : ℝ), fun _ ↦ 1 / 2, fun _ ↦ 1])

end PositiveDefiniteness

/-! ### Constant-trend Kriging emulator and zero-uncertainty interpolation -/

section KrigingEmulator

/-- Constant-trend Kriging surrogate predictor $\hat{f}(x)$ constructed from training sites $X$ and
observations $Y$ via universal Kriging with `ProbabilityTheory.constDesign n`. -/
noncomputable def krigingEmulator {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (Y : n → ℝ) (x : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.krigingMean (powerExpGram θ p X) (ProbabilityTheory.constDesign n) Y
    (fun _ ↦ 1) (powerExpCrossVec θ p X x)

lemma krigingEmulator_def {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (Y : n → ℝ) (x : Fin m → ℝ) :
    krigingEmulator θ p X Y x =
      ProbabilityTheory.krigingMean (powerExpGram θ p X) (ProbabilityTheory.constDesign n) Y
        (fun _ ↦ 1) (powerExpCrossVec θ p X x) := rfl

@[simp] theorem krigingEmulator_zero_obs {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    krigingEmulator θ p X 0 x = 0 := by simp [krigingEmulator_def]

/-- Constant-trend Kriging predictive variance $s^2(x)$ with process amplitude scale $\sigma$. -/
noncomputable def krigingPredVar {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.krigingVariance (powerExpGram θ p X) (ProbabilityTheory.constDesign n)
    (σ ^ 2) 1 (fun _ ↦ 1) (powerExpCrossVec θ p X x)

lemma krigingPredVar_def {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    krigingPredVar σ θ p X x =
      ProbabilityTheory.krigingVariance (powerExpGram θ p X) (ProbabilityTheory.constDesign n)
        (σ ^ 2) 1 (fun _ ↦ 1) (powerExpCrossVec θ p X x) := rfl

@[simp] theorem krigingPredVar_zero_scale {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    krigingPredVar 0 θ p X x = 0 := by simp [krigingPredVar_def]

/-- Constant-trend Kriging predictive standard deviation $s(x) = \sqrt{s^2(x)}$. -/
noncomputable def krigingPredStd {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  Real.sqrt (krigingPredVar σ θ p X x)

lemma krigingPredStd_def {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    krigingPredStd σ θ p X x = Real.sqrt (krigingPredVar σ θ p X x) := rfl

@[simp] theorem krigingPredStd_zero_scale {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    krigingPredStd 0 θ p X x = 0 := by simp [krigingPredStd_def]

/-- Known-mean simple Kriging predictive variance $s_{\mathrm{SK}}^2(x)$. -/
noncomputable def krigingSimpleVar {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.simpleKrigingVar (powerExpGram θ p X) (powerExpCrossVec θ p X x) (σ ^ 2)

lemma krigingSimpleVar_def {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    krigingSimpleVar σ θ p X x =
      ProbabilityTheory.simpleKrigingVar (powerExpGram θ p X) (powerExpCrossVec θ p X x) (σ ^ 2) :=
  rfl

/-- Known-mean simple Kriging predictive standard deviation $s_{\mathrm{SK}}(x)$. -/
noncomputable def krigingSimpleStd {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.simpleKrigingStd (powerExpGram θ p X) (powerExpCrossVec θ p X x) σ

lemma krigingSimpleStd_def {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    krigingSimpleStd σ θ p X x =
      ProbabilityTheory.simpleKrigingStd (powerExpGram θ p X) (powerExpCrossVec θ p X x) σ := rfl

@[simp] theorem krigingSimpleStd_zero_scale {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    krigingSimpleStd 0 θ p X x = 0 := by simp [krigingSimpleStd_def]

/-- Exact equivalence of `krigingEmulator` with simple Kriging centered at the generalized
least-squares ordinary Kriging mean. -/
theorem krigingEmulator_eq_simpleKrigingMean {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (Y : n → ℝ) (x : Fin m → ℝ) :
    krigingEmulator θ p X Y x =
      ProbabilityTheory.simpleKrigingMean (powerExpGram θ p X) (powerExpCrossVec θ p X x) Y
        (ProbabilityTheory.ordinaryKrigingMean (powerExpGram θ p X) Y) :=
  ProbabilityTheory.krigingMean_constDesign (isSymm_powerExpGram θ p X) Y
    (powerExpCrossVec θ p X x)

/-- Decomposition of `krigingPredVar` into simple Kriging variance plus the constant-mean
estimation penalty. -/
theorem krigingPredVar_eq_simpleKrigingVar_add {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) (θ : Fin m → ℝ) (p : ℝ) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    krigingPredVar σ θ p X x =
      krigingSimpleVar σ θ p X x +
        σ ^ 2 * (1 - dotProduct (fun _ ↦ 1)
          ((powerExpGram θ p X)⁻¹ *ᵥ powerExpCrossVec θ p X x)) ^ 2 /
          dotProduct (fun _ ↦ 1) ((powerExpGram θ p X)⁻¹ *ᵥ (fun _ ↦ 1)) :=
  ProbabilityTheory.krigingVariance_constDesign (powerExpGram θ p X)
    (powerExpCrossVec θ p X x) (σ ^ 2)

/-- Exact training-point interpolation of the constant-trend Kriging emulator: when $0 < p \le 2$,
$\theta_k > 0$, and $X$ is injective, $\hat{f}(X_i) = Y_i$ for every $i \in n$. -/
theorem krigingEmulator_apply_sample {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) (Y : n → ℝ) (i : n) :
    krigingEmulator θ p X Y (X i) = Y i :=
  ProbabilityTheory.krigingMean_col_eq (posDef_powerExpGram_of_injective hp₀ hp₂ hθ hX)
    (ProbabilityTheory.constDesign n) Y i

/-- Zero uncertainty at every training point for `krigingPredVar`: when $0 < p \le 2$,
$\theta_k > 0$, and $X$ is injective, $s^2(X_i) = 0$. -/
theorem krigingPredVar_apply_sample {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) (i : n) :
    krigingPredVar σ θ p X (X i) = 0 := by
  have hzero := ProbabilityTheory.krigingVariance_col_eq_zero
    (posDef_powerExpGram_of_injective hp₀ hp₂ hθ hX) (ProbabilityTheory.constDesign n) (σ ^ 2) i
  rwa [powerExpGram_diag θ hp₀ X i] at hzero

/-- Zero uncertainty at every training point for `krigingPredStd`: $s(X_i) = 0$. -/
theorem krigingPredStd_apply_sample {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) (i : n) :
    krigingPredStd σ θ p X (X i) = 0 := by
  rw [krigingPredStd_def, krigingPredVar_apply_sample σ hp₀ hp₂ hθ hX i, Real.sqrt_zero]

/-- Zero simple Kriging predictive standard deviation at every training point $X_i$. -/
theorem krigingSimpleStd_apply_sample {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (σ : ℝ) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) (i : n) :
    krigingSimpleStd σ θ p X (X i) = 0 :=
  ProbabilityTheory.simpleKrigingStd_col_eq_zero
    (det_powerExpGram_pos_of_injective hp₀ hp₂ hθ hX).ne' (powerExpGram_diag θ hp₀ X i) σ

private lemma bordered_powerExpGram_eq_fromBlocks {n : Type*} {m : ℕ}
    (θ : Fin m → ℝ) {p : ℝ} (hp₀ : 0 < p) (X : n → Fin m → ℝ) (x : Fin m → ℝ) :
    powerExpGram θ p (Sum.elim X (fun _ : Fin 1 ↦ x)) =
      Matrix.fromBlocks (powerExpGram θ p X)
        (Matrix.replicateCol (Fin 1) (powerExpCrossVec θ p X x))
        (Matrix.replicateRow (Fin 1) (powerExpCrossVec θ p X x))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext a b
  rcases a with i | u <;> rcases b with j | v
  · rfl
  · rfl
  · simp [powerExpGram_apply, powerExpCrossVec_apply, powerExpCorr_comm]
  · fin_cases u; fin_cases v; simp [powerExpGram_apply, powerExpCorr_self θ hp₀ x]

private lemma injective_sumElim_point {n α : Type*} {X : n → α} (hX : Function.Injective X)
    {x : α} (hx : ∀ i, x ≠ X i) :
    Function.Injective (Sum.elim X (fun _ : Fin 1 ↦ x)) := by
  intro a b hab
  rcases a with i | u <;> rcases b with j | v
  · exact congrArg Sum.inl (hX hab)
  · exact absurd hab.symm (hx i)
  · exact absurd hab (hx j)
  · exact congrArg Sum.inr (Subsingleton.elim u v)

/-- Nonnegativity of `krigingPredVar` everywhere on $\mathbb{R}^m$ when $0 < p \le 2$,
$\theta_k > 0$, $n$ is nonempty, and $X$ is injective. -/
theorem krigingPredVar_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {m : ℕ}
    (σ : ℝ) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) (x : Fin m → ℝ) :
    0 ≤ krigingPredVar σ θ p X x := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hΨ := posDef_powerExpGram_of_injective hp₀ hp₂ hθ hX
  have hF : Function.Injective (ProbabilityTheory.constDesign n).mulVec := by
    intro u v huv; ext j; fin_cases j
    simpa [Matrix.mulVec, dotProduct] using congrFun huv i₀
  have hpsd_aug : (powerExpGram θ p (Sum.elim X (fun _ : Fin 1 ↦ x))).PosSemidef :=
    posSemidef_powerExpGram hp₀ hp₂ (fun k ↦ (hθ k).le) _
  rw [bordered_powerExpGram_eq_fromBlocks θ hp₀ X x] at hpsd_aug
  have hblock : (Matrix.fromBlocks (powerExpGram θ p X)
      (Matrix.of fun i (_ : Fin 1) ↦ powerExpCrossVec θ p X x i)
      (Matrix.of fun (_ : Fin 1) j ↦ powerExpCrossVec θ p X x j)
      (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))).PosSemidef := by
    convert hpsd_aug using 1; ext a b
    rcases a with _ | u <;> rcases b with _ | v <;> try rfl
    fin_cases u; fin_cases v; rfl
  exact ProbabilityTheory.krigingVariance_nonneg_of_fromBlocks_posSemidef hΨ hF (sq_nonneg σ)
    hblock (fun _ ↦ 1)

/-- Squaring `krigingPredStd` recovers `krigingPredVar` when $0 < p \le 2$, $\theta_k > 0$, $n$ is
nonempty, and $X$ is injective. -/
theorem sq_krigingPredStd {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {m : ℕ}
    (σ : ℝ) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) (x : Fin m → ℝ) :
    krigingPredStd σ θ p X x ^ 2 = krigingPredVar σ θ p X x :=
  Real.sq_sqrt (krigingPredVar_nonneg σ hp₀ hp₂ hθ hX x)

/-- Strict positivity of `krigingSimpleVar` at any query point $x$ distinct from all training
points $X_i$ when $\sigma \ne 0$, $0 < p \le 2$, $\theta_k > 0$, and $X$ is injective. -/
theorem krigingSimpleVar_pos_of_forall_ne {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {σ : ℝ} (hσ : σ ≠ 0) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (hθ : ∀ k, 0 < θ k) {X : n → Fin m → ℝ} (hX : Function.Injective X)
    {x : Fin m → ℝ} (hx : ∀ i, x ≠ X i) :
    0 < krigingSimpleVar σ θ p X x := by
  have hB : (powerExpGram θ p (Sum.elim X (fun _ : Fin 1 ↦ x))).PosDef :=
    posDef_powerExpGram_of_injective hp₀ hp₂ hθ (injective_sumElim_point hX hx)
  rw [bordered_powerExpGram_eq_fromBlocks θ hp₀ X x] at hB
  exact ProbabilityTheory.simpleKrigingVar_pos_of_fromBlocks_posDef hB (sq_pos_of_ne_zero hσ)

/-- Strict positivity of `krigingSimpleStd` off the training set when $\sigma > 0$. -/
theorem krigingSimpleStd_pos_of_forall_ne {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {σ : ℝ} (hσ : 0 < σ) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (hθ : ∀ k, 0 < θ k) {X : n → Fin m → ℝ} (hX : Function.Injective X)
    {x : Fin m → ℝ} (hx : ∀ i, x ≠ X i) :
    0 < krigingSimpleStd σ θ p X x := by
  have hvar := krigingSimpleVar_pos_of_forall_ne hσ.ne' hp₀ hp₂ hθ hX hx
  rw [krigingSimpleVar_def, ProbabilityTheory.simpleKrigingVar_def] at hvar
  have h1 := (mul_pos_iff_of_pos_left (sq_pos_of_pos hσ)).mp hvar
  rw [krigingSimpleStd_def, ProbabilityTheory.simpleKrigingStd_def]
  exact mul_pos hσ (Real.sqrt_pos.mpr h1)

/-- Strict positivity of `krigingPredVar` at every query point $x$ distinct from all training
points $X_i$ when $\sigma \ne 0$, $0 < p \le 2$, $\theta_k > 0$, $n$ is nonempty, and $X$ is
injective. -/
theorem krigingPredVar_pos_of_forall_ne {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (hθ : ∀ k, 0 < θ k) {X : n → Fin m → ℝ} (hX : Function.Injective X)
    {x : Fin m → ℝ} (hx : ∀ i, x ≠ X i) :
    0 < krigingPredVar σ θ p X x := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hΨ := posDef_powerExpGram_of_injective hp₀ hp₂ hθ hX
  have hones_ne : (fun _ : n ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 i₀)
  have hden_pos : 0 < dotProduct (fun _ : n ↦ (1 : ℝ))
      ((powerExpGram θ p X)⁻¹ *ᵥ (fun _ : n ↦ (1 : ℝ))) := by
    simpa using hΨ.inv.dotProduct_mulVec_pos hones_ne
  rw [krigingPredVar_eq_simpleKrigingVar_add]
  exact add_pos_of_pos_of_nonneg (krigingSimpleVar_pos_of_forall_ne hσ hp₀ hp₂ hθ hX hx)
    (div_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg _)) hden_pos.le)

/-- Strict positivity of `krigingPredStd` at every query point $x$ distinct from all training
points $X_i$ when $\sigma \ne 0$, $0 < p \le 2$, $\theta_k > 0$, $n$ is nonempty, and $X$ is
injective. -/
theorem krigingPredStd_pos_of_forall_ne {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (hθ : ∀ k, 0 < θ k) {X : n → Fin m → ℝ} (hX : Function.Injective X)
    {x : Fin m → ℝ} (hx : ∀ i, x ≠ X i) :
    0 < krigingPredStd σ θ p X x :=
  Real.sqrt_pos.mpr (krigingPredVar_pos_of_forall_ne hσ hp₀ hp₂ hθ hX hx)

end KrigingEmulator

/-! ### Standard and constrained Latin hypercube sampling -/

section LatinHypercubeSampling

/-- Axis-aligned rectangular design box
$D_0 = \prod_{j=1}^k [\mathrm{lo}_j, \mathrm{hi}_j] \subseteq \mathbb{R}^k$. -/
def rectBox {k : ℕ} (lo hi : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ j, x j ∈ Set.Icc (lo j) (hi j)}

lemma rectBox_def {k : ℕ} (lo hi : Fin k → ℝ) :
    rectBox lo hi = {x | ∀ j, x j ∈ Set.Icc (lo j) (hi j)} := rfl

theorem mem_rectBox_iff {k : ℕ} {lo hi x : Fin k → ℝ} :
    x ∈ rectBox lo hi ↔ ∀ j, x j ∈ Set.Icc (lo j) (hi j) := Iff.rfl

@[simp, grind =] theorem mem_rectBox {k : ℕ} {lo hi x : Fin k → ℝ} :
    x ∈ rectBox lo hi ↔ ∀ j, lo j ≤ x j ∧ x j ≤ hi j := Iff.rfl

/-- Identification of `rectBox lo hi` with `Set.Icc lo hi` on $\mathrm{Fin}\, k \to \mathbb{R}$. -/
theorem rectBox_eq_Icc {k : ℕ} (lo hi : Fin k → ℝ) :
    rectBox lo hi = Set.Icc lo hi := by ext x; simp [Set.mem_Icc, Pi.le_def, forall_and]

/-- Lebesgue volume of `rectBox lo hi` on $\mathbb{R}^k$. -/
theorem volume_rectBox {k : ℕ} (lo hi : Fin k → ℝ) :
    volume (rectBox lo hi) = ∏ j : Fin k, ENNReal.ofReal (hi j - lo j) := by
  rw [rectBox_eq_Icc, Real.volume_Icc_pi]

/-- The $r$-th marginal Latin hypercube stratum along variable $j \in \mathrm{Fin}\, k$ when
dividing $[\mathrm{lo}_j, \mathrm{hi}_j]$ into $N$ equal-length subintervals. -/
noncomputable def lhsStratum {k : ℕ} (lo hi : Fin k → ℝ) (N : ℕ) (j : Fin k) (r : Fin N) :
    Set ℝ :=
  Set.Icc (lo j + (r : ℝ) * (hi j - lo j) / N) (lo j + ((r : ℝ) + 1) * (hi j - lo j) / N)

lemma lhsStratum_def {k : ℕ} (lo hi : Fin k → ℝ) (N : ℕ) (j : Fin k) (r : Fin N) :
    lhsStratum lo hi N j r =
      Set.Icc (lo j + (r : ℝ) * (hi j - lo j) / N)
        (lo j + ((r : ℝ) + 1) * (hi j - lo j) / N) := rfl

@[simp, grind =] theorem mem_lhsStratum {k : ℕ} {lo hi : Fin k → ℝ} {N : ℕ} {j : Fin k}
    {r : Fin N} {t : ℝ} :
    t ∈ lhsStratum lo hi N j r ↔
      lo j + (r : ℝ) * (hi j - lo j) / N ≤ t ∧
        t ≤ lo j + ((r : ℝ) + 1) * (hi j - lo j) / N := Iff.rfl

/-- Every marginal stratum `lhsStratum lo hi N j r` is nonempty when
$\mathrm{lo}_j \le \mathrm{hi}_j$. -/
theorem lhsStratum_nonempty {k : ℕ} {lo hi : Fin k → ℝ} {N : ℕ} {j : Fin k}
    (h : lo j ≤ hi j) (r : Fin N) :
    (lhsStratum lo hi N j r).Nonempty := by
  rw [lhsStratum_def, Set.nonempty_Icc]
  have hw : 0 ≤ hi j - lo j := sub_nonneg.mpr h
  have hle : (r : ℝ) * (hi j - lo j) / N ≤ ((r : ℝ) + 1) * (hi j - lo j) / N := by
    gcongr; linarith
  linarith

/-- Every marginal stratum `lhsStratum lo hi N j r` is contained in $[\mathrm{lo}_j, \mathrm{hi}_j]$
when $\mathrm{lo}_j \le \mathrm{hi}_j$. -/
theorem lhsStratum_subset_Icc {k : ℕ} {lo hi : Fin k → ℝ} {N : ℕ} {j : Fin k}
    (h : lo j ≤ hi j) (r : Fin N) :
    lhsStratum lo hi N j r ⊆ Set.Icc (lo j) (hi j) := by
  intro t ⟨ht_lo, ht_hi⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt r.isLt)
  have hw : 0 ≤ hi j - lo j := sub_nonneg.mpr h
  have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt r.isLt
  have hlo_le : lo j ≤ lo j + (r : ℝ) * (hi j - lo j) / N := by
    linarith [show 0 ≤ (r : ℝ) * (hi j - lo j) / N by positivity]
  have hhi_le : lo j + ((r : ℝ) + 1) * (hi j - lo j) / N ≤ hi j := by
    have hdiv : ((r : ℝ) + 1) * (hi j - lo j) / N ≤ (N : ℝ) * (hi j - lo j) / N := by gcongr
    rw [mul_div_cancel_left₀ _ hN_pos.ne'] at hdiv; linarith
  exact ⟨hlo_le.trans ht_lo, ht_hi.trans hhi_le⟩

/-- When $N > 0$ and $\mathrm{lo}_j \le \mathrm{hi}_j$, the $N$ marginal strata cover the entire
coordinate interval $[\mathrm{lo}_j, \mathrm{hi}_j]$. -/
theorem iUnion_lhsStratum_eq_Icc {k : ℕ} {lo hi : Fin k → ℝ} {N : ℕ} (hN : 0 < N)
    {j : Fin k} (h : lo j ≤ hi j) :
    (⋃ r : Fin N, lhsStratum lo hi N j r) = Set.Icc (lo j) (hi j) := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun r ↦ lhsStratum_subset_Icc h r) ?_
  intro t ⟨ht_lo, ht_hi⟩; rw [Set.mem_iUnion]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases h.eq_or_lt with heq | hlt
  · refine ⟨⟨0, hN⟩, ?_⟩; rw [lhsStratum_def, ← heq]; simp [le_antisymm (heq ▸ ht_hi) ht_lo]
  · have hw_pos : 0 < hi j - lo j := sub_pos.mpr hlt
    rcases ht_hi.eq_or_lt with rfl | ht_lt
    · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_⟩
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
      have hcast_le : ((N - 1 : ℕ) : ℝ) ≤ N := by linarith
      rw [mem_lhsStratum]; dsimp only; refine ⟨?_, ?_⟩
      · have hdiv : ((N - 1 : ℕ) : ℝ) * (hi j - lo j) / N ≤ (N : ℝ) * (hi j - lo j) / N := by
          gcongr
        rw [mul_div_cancel_left₀ _ hN_pos.ne'] at hdiv; linarith
      · rw [hcast, mul_div_cancel_left₀ _ hN_pos.ne']; linarith
    · let s : ℝ := (t - lo j) / (hi j - lo j) * N
      have hs_nonneg : 0 ≤ s := by
        dsimp [s]; have hsub : 0 ≤ t - lo j := sub_nonneg.mpr ht_lo; positivity
      have hs_lt : s < N := by
        dsimp [s]; nlinarith [(div_lt_one hw_pos).mpr (show t - lo j < hi j - lo j by linarith)]
      refine ⟨⟨⌊s⌋₊, (Nat.floor_lt hs_nonneg).mpr hs_lt⟩, ?_⟩
      rw [mem_lhsStratum]; dsimp only
      have hfloor_le : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs_nonneg
      have hlt_succ : (s : ℝ) ≤ (⌊s⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one s).le
      have hs_eq : lo j + s * (hi j - lo j) / N = t := by
        dsimp [s]; field_simp [hw_pos.ne', hN_pos.ne']; ring
      exact ⟨(by gcongr : lo j + (⌊s⌋₊ : ℝ) * (hi j - lo j) / N ≤ _).trans_eq hs_eq,
        hs_eq.symm.trans_le (by gcongr)⟩

/-- Equal Lebesgue length of every marginal LHS stratum:
$\mathrm{vol}(\mathrm{lhsStratum}_j(r)) = (\mathrm{hi}_j - \mathrm{lo}_j) / N$. -/
theorem volume_lhsStratum {k : ℕ} (lo hi : Fin k → ℝ) (N : ℕ) (j : Fin k) (r : Fin N) :
    volume (lhsStratum lo hi N j r) = ENNReal.ofReal ((hi j - lo j) / N) := by
  rw [lhsStratum_def, Real.volume_Icc]; congr 1; ring

/-- Pairwise disjointness of the open interiors of distinct marginal strata along coordinate $j$. -/
theorem disjoint_lhsStratum_interior {k : ℕ} (lo hi : Fin k → ℝ) (N : ℕ) (j : Fin k)
    {r₁ r₂ : Fin N} (hne : r₁ ≠ r₂) (h : lo j ≤ hi j) :
    Disjoint
      (Set.Ioo (lo j + (r₁ : ℝ) * (hi j - lo j) / N) (lo j + ((r₁ : ℝ) + 1) * (hi j - lo j) / N))
      (Set.Ioo (lo j + (r₂ : ℝ) * (hi j - lo j) / N)
        (lo j + ((r₂ : ℝ) + 1) * (hi j - lo j) / N)) := by
  rw [Set.disjoint_left]; intro t ht₁ ht₂
  have hw : 0 ≤ hi j - lo j := sub_nonneg.mpr h
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hr : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [ht₁.2, ht₂.1, show lo j + ((r₁ : ℝ) + 1) * (hi j - lo j) / N ≤
      lo j + (r₂ : ℝ) * (hi j - lo j) / N by gcongr]
  · have hr : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [ht₂.2, ht₁.1, show lo j + ((r₂ : ℝ) + 1) * (hi j - lo j) / N ≤
      lo j + (r₁ : ℝ) * (hi j - lo j) / N by gcongr]

/-- A sample configuration $X : \mathrm{Fin}\, N \to \mathrm{Fin}\, k \to \mathbb{R}$ is a Latin
hypercube sample on $[\mathrm{lo}, \mathrm{hi}]$ if every point lies in `rectBox lo hi` and along
each coordinate $j$ there exists a permutation $\sigma \in S_N$ placing the $i$-th sample into
stratum $\sigma(i)$. -/
def IsLatinHypercubeSample {k N : ℕ} (lo hi : Fin k → ℝ) (X : Fin N → Fin k → ℝ) : Prop :=
  (∀ i, X i ∈ rectBox lo hi) ∧
    ∀ j : Fin k, ∃ perm : Equiv.Perm (Fin N), ∀ i : Fin N, X i j ∈ lhsStratum lo hi N j (perm i)

lemma isLatinHypercubeSample_def {k N : ℕ} (lo hi : Fin k → ℝ) (X : Fin N → Fin k → ℝ) :
    IsLatinHypercubeSample lo hi X =
      ((∀ i, X i ∈ rectBox lo hi) ∧
        ∀ j : Fin k, ∃ perm : Equiv.Perm (Fin N),
          ∀ i : Fin N, X i j ∈ lhsStratum lo hi N j (perm i)) := rfl

@[grind =] theorem isLatinHypercubeSample_iff {k N : ℕ} {lo hi : Fin k → ℝ}
    {X : Fin N → Fin k → ℝ} :
    IsLatinHypercubeSample lo hi X ↔
      (∀ i, X i ∈ rectBox lo hi) ∧
        ∀ j : Fin k, ∃ perm : Equiv.Perm (Fin N),
          ∀ i : Fin N, X i j ∈ lhsStratum lo hi N j (perm i) := Iff.rfl

/-- Every point of a Latin hypercube sample belongs to `rectBox lo hi`. -/
theorem IsLatinHypercubeSample.mem_rectBox {k N : ℕ} {lo hi : Fin k → ℝ}
    {X : Fin N → Fin k → ℝ} (hX : IsLatinHypercubeSample lo hi X) (i : Fin N) :
    X i ∈ rectBox lo hi := hX.1 i

/-- Marginal stratification property: every interval `r : Fin N` along every variable `j : Fin k`
contains at least one sample coordinate `X i j`. -/
theorem IsLatinHypercubeSample.exists_mem_lhsStratum {k N : ℕ} {lo hi : Fin k → ℝ}
    {X : Fin N → Fin k → ℝ} (hX : IsLatinHypercubeSample lo hi X) (j : Fin k) (r : Fin N) :
    ∃ i : Fin N, X i j ∈ lhsStratum lo hi N j r := by
  obtain ⟨perm, hperm⟩ := hX.2 j
  exact ⟨perm.symm r, by simpa using hperm (perm.symm r)⟩

/-- Explicit Latin hypercube sample constructor combining within-stratum offsets
$u : \mathrm{Fin}\, N \to \mathrm{Fin}\, k \to \mathbb{R}$ and coordinatewise permutations
$\mathrm{perm} : \mathrm{Fin}\, k \to S_N$. -/
noncomputable def mkLatinHypercubeSample {k N : ℕ} (lo hi : Fin k → ℝ)
    (u : Fin N → Fin k → ℝ) (perm : Fin k → Equiv.Perm (Fin N)) : Fin N → Fin k → ℝ :=
  fun i j ↦ lo j + ((perm j i : ℝ) + u i j) * (hi j - lo j) / N

lemma mkLatinHypercubeSample_def {k N : ℕ} (lo hi : Fin k → ℝ)
    (u : Fin N → Fin k → ℝ) (perm : Fin k → Equiv.Perm (Fin N)) :
    mkLatinHypercubeSample lo hi u perm =
      fun i j ↦ lo j + ((perm j i : ℝ) + u i j) * (hi j - lo j) / N := rfl

@[simp, grind =] lemma mkLatinHypercubeSample_apply {k N : ℕ} (lo hi : Fin k → ℝ)
    (u : Fin N → Fin k → ℝ) (perm : Fin k → Equiv.Perm (Fin N)) (i : Fin N) (j : Fin k) :
    mkLatinHypercubeSample lo hi u perm i j =
      lo j + ((perm j i : ℝ) + u i j) * (hi j - lo j) / N := rfl

/-- When $\mathrm{lo}_j \le \mathrm{hi}_j$ and $u_{i, j} \in [0, 1]$, coordinate $j$ of
`mkLatinHypercubeSample lo hi u perm i` lies in stratum `perm j i`. -/
theorem mkLatinHypercubeSample_mem_lhsStratum {k N : ℕ} {lo hi : Fin k → ℝ}
    {u : Fin N → Fin k → ℝ} (perm : Fin k → Equiv.Perm (Fin N)) {i : Fin N} {j : Fin k}
    (hj : lo j ≤ hi j) (hu : u i j ∈ Set.Icc 0 1) :
    mkLatinHypercubeSample lo hi u perm i j ∈ lhsStratum lo hi N j (perm j i) := by
  rcases hu with ⟨hu0, hu1⟩
  have hw : 0 ≤ hi j - lo j := sub_nonneg.mpr hj
  rw [mem_lhsStratum, mkLatinHypercubeSample_apply]
  exact ⟨by gcongr; linarith, by gcongr⟩

/-- Whenever $\mathrm{lo}_j \le \mathrm{hi}_j$ for all $j$ and $u_{i, j} \in [0, 1]$,
`mkLatinHypercubeSample lo hi u perm` satisfies `IsLatinHypercubeSample`. -/
theorem isLatinHypercubeSample_mkLatinHypercubeSample {k N : ℕ} {lo hi : Fin k → ℝ}
    (hbox : ∀ j, lo j ≤ hi j) {u : Fin N → Fin k → ℝ} (hu : ∀ i j, u i j ∈ Set.Icc 0 1)
    (perm : Fin k → Equiv.Perm (Fin N)) :
    IsLatinHypercubeSample lo hi (mkLatinHypercubeSample lo hi u perm) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ⟨perm j, fun i ↦
    mkLatinHypercubeSample_mem_lhsStratum perm (hbox j) (hu i j)⟩⟩
  rw [mem_rectBox_iff]
  exact fun j ↦ lhsStratum_subset_Icc (hbox j) (perm j i)
    (mkLatinHypercubeSample_mem_lhsStratum perm (hbox j) (hu i j))

/-- Pairwise distinctness of Latin hypercube samples with interior within-stratum offsets
$u_{i, j} \in (0, 1)$ whenever at least one variable bound satisfies
$\mathrm{lo}_j < \mathrm{hi}_j$. -/
theorem injective_mkLatinHypercubeSample {k N : ℕ} {lo hi : Fin k → ℝ}
    (hlen : ∃ j, lo j < hi j) {u : Fin N → Fin k → ℝ} (hu : ∀ i j, u i j ∈ Set.Ioo 0 1)
    (perm : Fin k → Equiv.Perm (Fin N)) :
    Function.Injective (mkLatinHypercubeSample lo hi u perm) := by
  obtain ⟨j₀, hj₀⟩ := hlen
  have hw_pos : 0 < hi j₀ - lo j₀ := sub_pos.mpr hj₀
  intro i₁ i₂ heq
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₁.isLt)
  have hcoord := congrFun heq j₀
  simp only [mkLatinHypercubeSample_apply] at hcoord
  have hdiv : ((perm j₀ i₁ : ℝ) + u i₁ j₀) * (hi j₀ - lo j₀) / N =
      ((perm j₀ i₂ : ℝ) + u i₂ j₀) * (hi j₀ - lo j₀) / N := by linarith
  have hsum : (perm j₀ i₁ : ℝ) + u i₁ j₀ = (perm j₀ i₂ : ℝ) + u i₂ j₀ :=
    mul_right_cancel₀ hw_pos.ne' ((div_left_inj₀ hN_pos.ne').mp hdiv)
  rcases hu i₁ j₀ with ⟨hu1_lo, hu1_hi⟩; rcases hu i₂ j₀ with ⟨hu2_lo, hu2_hi⟩
  have hdiff_lo : (-1 : ℝ) < ((perm j₀ i₁ : ℕ) : ℝ) - ((perm j₀ i₂ : ℕ) : ℝ) := by linarith
  have hdiff_hi : ((perm j₀ i₁ : ℕ) : ℝ) - ((perm j₀ i₂ : ℕ) : ℝ) < 1 := by linarith
  have hint_lo : (-1 : ℤ) < (perm j₀ i₁ : ℕ) - (perm j₀ i₂ : ℕ) := by exact_mod_cast hdiff_lo
  have hint_hi : ((perm j₀ i₁ : ℕ) : ℤ) - (perm j₀ i₂ : ℕ) < 1 := by exact_mod_cast hdiff_hi
  exact (perm j₀).injective (Fin.ext (by omega))

/-- Every interior-offset Latin hypercube sample on a box with at least one nondegenerate variable
induces a symmetric positive-definite power-exponential correlation Gram matrix when $0 < p \le 2$
and $\theta_j > 0$. -/
theorem posDef_powerExpGram_mkLatinHypercubeSample {k N : ℕ} {θ lo hi : Fin k → ℝ} {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ j, 0 < θ j) (hlen : ∃ j, lo j < hi j)
    {u : Fin N → Fin k → ℝ} (hu : ∀ i j, u i j ∈ Set.Ioo 0 1)
    (perm : Fin k → Equiv.Perm (Fin N)) :
    (powerExpGram θ p (mkLatinHypercubeSample lo hi u perm)).PosDef :=
  posDef_powerExpGram_of_injective hp₀ hp₂ hθ (injective_mkLatinHypercubeSample hlen hu perm)

/-- Strict determinant positivity of the power-exponential Gram matrix on an interior-offset Latin
hypercube sample. -/
theorem det_powerExpGram_mkLatinHypercubeSample_pos {k N : ℕ} {θ lo hi : Fin k → ℝ} {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ j, 0 < θ j) (hlen : ∃ j, lo j < hi j)
    {u : Fin N → Fin k → ℝ} (hu : ∀ i j, u i j ∈ Set.Ioo 0 1)
    (perm : Fin k → Equiv.Perm (Fin N)) :
    0 < (powerExpGram θ p (mkLatinHypercubeSample lo hi u perm)).det :=
  (posDef_powerExpGram_mkLatinHypercubeSample hp₀ hp₂ hθ hlen hu perm).det_pos

/-- Irregular constrained design space $D = D_0 \cap F$ formed by intersecting `rectBox lo hi` with
the boundary constraint set $F \subseteq \mathbb{R}^k$. -/
def constrainedDomain {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  rectBox lo hi ∩ F

lemma constrainedDomain_def {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ)) :
    constrainedDomain lo hi F = rectBox lo hi ∩ F := rfl

@[simp, grind =] theorem mem_constrainedDomain {k : ℕ} {lo hi : Fin k → ℝ} {F : Set (Fin k → ℝ)}
    {x : Fin k → ℝ} :
    x ∈ constrainedDomain lo hi F ↔ x ∈ rectBox lo hi ∧ x ∈ F := Iff.rfl

/-- Filter a candidate sample list, retaining only points in `constrainedDomain lo hi F`. -/
noncomputable def filterFeasible {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (batch : List (Fin k → ℝ)) : List (Fin k → ℝ) :=
  batch.filter fun x ↦ @decide (x ∈ constrainedDomain lo hi F) (Classical.propDecidable _)

lemma filterFeasible_def {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (batch : List (Fin k → ℝ)) :
    filterFeasible lo hi F batch =
      batch.filter fun x ↦ @decide (x ∈ constrainedDomain lo hi F) (Classical.propDecidable _) :=
  rfl

@[simp] theorem mem_filterFeasible {k : ℕ} {lo hi : Fin k → ℝ} {F : Set (Fin k → ℝ)}
    {batch : List (Fin k → ℝ)} {x : Fin k → ℝ} :
    x ∈ filterFeasible lo hi F batch ↔ x ∈ batch ∧ x ∈ constrainedDomain lo hi F := by
  simp [filterFeasible_def, @decide_eq_true_iff _ (Classical.propDecidable _)]

/-- `filterFeasible` preserves `List.Nodup`. -/
theorem nodup_filterFeasible {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    {batch : List (Fin k → ℝ)} (h : batch.Nodup) :
    (filterFeasible lo hi F batch).Nodup := h.filter _

/-- Filter an expansion candidate batch to points lying in `constrainedDomain lo hi F` and apart
from the existing sample list `X`. -/
noncomputable def filterFeasibleApart {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (X batch : List (Fin k → ℝ)) : List (Fin k → ℝ) :=
  batch.filter fun x ↦
    @decide (x ∈ constrainedDomain lo hi F ∧ x ∉ X) (Classical.propDecidable _)

lemma filterFeasibleApart_def {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (X batch : List (Fin k → ℝ)) :
    filterFeasibleApart lo hi F X batch =
      batch.filter fun x ↦
        @decide (x ∈ constrainedDomain lo hi F ∧ x ∉ X) (Classical.propDecidable _) := rfl

@[simp] theorem mem_filterFeasibleApart {k : ℕ} {lo hi : Fin k → ℝ} {F : Set (Fin k → ℝ)}
    {X batch : List (Fin k → ℝ)} {x : Fin k → ℝ} :
    x ∈ filterFeasibleApart lo hi F X batch ↔
      x ∈ batch ∧ x ∈ constrainedDomain lo hi F ∧ x ∉ X := by
  simp [filterFeasibleApart_def, @decide_eq_true_iff _ (Classical.propDecidable _), and_assoc]

/-- Remaining sample deficit $n - |X|$ relative to the required sample count $n$. -/
def lhsDeficit {α : Type*} (n : ℕ) (X : List α) : ℕ := n - X.length

@[simp, grind =] lemma lhsDeficit_def {α : Type*} (n : ℕ) (X : List α) :
    lhsDeficit n X = n - X.length := rfl

/-- Single expansion round of the constrained Latin hypercube sampling procedure: while $|X| < n$,
expand $d = n - |X|$ candidate samples apart from $X$, select those inside
`constrainedDomain lo hi F`, and append them to $X$; once $|X| \ge n$, return $X$ unchanged. -/
noncomputable def constrainedLHSStep {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (n : ℕ) (expand : List (Fin k → ℝ) → ℕ → List (Fin k → ℝ))
    (X : List (Fin k → ℝ)) : List (Fin k → ℝ) :=
  if X.length < n then X ++ filterFeasibleApart lo hi F X (expand X (lhsDeficit n X)) else X

lemma constrainedLHSStep_def {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (n : ℕ) (expand : List (Fin k → ℝ) → ℕ → List (Fin k → ℝ))
    (X : List (Fin k → ℝ)) :
    constrainedLHSStep lo hi F n expand X =
      if X.length < n then
        X ++ filterFeasibleApart lo hi F X (expand X (lhsDeficit n X))
      else X := rfl

/-- Once $|X| \ge n$, `constrainedLHSStep` is a fixed point. -/
theorem constrainedLHSStep_of_le {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    {n : ℕ} (expand : List (Fin k → ℝ) → ℕ → List (Fin k → ℝ))
    {X : List (Fin k → ℝ)} (h : n ≤ X.length) :
    constrainedLHSStep lo hi F n expand X = X := by
  rw [constrainedLHSStep_def, ite_eq_right_iff]; omega

/-- When $|X| < n$, `constrainedLHSStep` appends the feasible non-duplicate candidates generated at
deficit count $n - |X|$. -/
theorem constrainedLHSStep_of_lt {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    {n : ℕ} (expand : List (Fin k → ℝ) → ℕ → List (Fin k → ℝ))
    {X : List (Fin k → ℝ)} (h : X.length < n) :
    constrainedLHSStep lo hi F n expand X =
      X ++ filterFeasibleApart lo hi F X (expand X (lhsDeficit n X)) := by
  rw [constrainedLHSStep_def]; split_ifs; rfl

/-- Iterated expansion loop executing `rounds` rounds of `constrainedLHSStep`. -/
noncomputable def constrainedLHSLoop {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (n : ℕ) (expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)) :
    ℕ → List (Fin k → ℝ) → List (Fin k → ℝ)
  | 0, X => X
  | t + 1, X => constrainedLHSStep lo hi F n (expand t) (constrainedLHSLoop lo hi F n expand t X)

@[simp] lemma constrainedLHSLoop_zero {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (n : ℕ) (expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)) (X : List (Fin k → ℝ)) :
    constrainedLHSLoop lo hi F n expand 0 X = X := rfl

@[simp] lemma constrainedLHSLoop_succ {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (n : ℕ) (expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)) (t : ℕ)
    (X : List (Fin k → ℝ)) :
    constrainedLHSLoop lo hi F n expand (t + 1) X =
      constrainedLHSStep lo hi F n (expand t) (constrainedLHSLoop lo hi F n expand t X) := rfl

/-- Complete constrained Latin hypercube sampling procedure: filter the initial standard LHS batch
`initSamples` to `constrainedDomain lo hi F`, then iteratively apply `rounds` deficit-guided
expansion rounds while the accepted sample count remains strictly below $n$. -/
noncomputable def constrainedLHS {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (n : ℕ) (initSamples : List (Fin k → ℝ)) (rounds : ℕ)
    (expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)) : List (Fin k → ℝ) :=
  constrainedLHSLoop lo hi F n expand rounds (filterFeasible lo hi F initSamples)

lemma constrainedLHS_def {k : ℕ} (lo hi : Fin k → ℝ) (F : Set (Fin k → ℝ))
    (n : ℕ) (initSamples : List (Fin k → ℝ)) (rounds : ℕ)
    (expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)) :
    constrainedLHS lo hi F n initSamples rounds expand =
      constrainedLHSLoop lo hi F n expand rounds (filterFeasible lo hi F initSamples) := rfl

/-- Feasibility preservation of `constrainedLHSStep`. -/
theorem mem_constrainedDomain_of_mem_constrainedLHSStep {k : ℕ} {lo hi : Fin k → ℝ}
    {F : Set (Fin k → ℝ)} {n : ℕ} {expand : List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)}
    {X : List (Fin k → ℝ)} (hX : ∀ x ∈ X, x ∈ constrainedDomain lo hi F)
    {x : Fin k → ℝ} (hx : x ∈ constrainedLHSStep lo hi F n expand X) :
    x ∈ constrainedDomain lo hi F := by
  rw [constrainedLHSStep_def] at hx; split_ifs at hx with hlt
  · rcases List.mem_append.mp hx with hxX | hxNew
    · exact hX x hxX
    · exact (mem_filterFeasibleApart.mp hxNew).2.1
  · exact hX x hx

/-- Every sample returned by `constrainedLHS` lies in `constrainedDomain lo hi F`. -/
theorem mem_constrainedDomain_of_mem_constrainedLHS {k : ℕ} {lo hi : Fin k → ℝ}
    {F : Set (Fin k → ℝ)} {n : ℕ} {initSamples : List (Fin k → ℝ)} {rounds : ℕ}
    {expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)} {x : Fin k → ℝ}
    (hx : x ∈ constrainedLHS lo hi F n initSamples rounds expand) :
    x ∈ constrainedDomain lo hi F := by
  rw [constrainedLHS_def] at hx
  induction rounds generalizing x with
  | zero => exact (mem_filterFeasible.mp hx).2
  | succ t ih => exact mem_constrainedDomain_of_mem_constrainedLHSStep (fun y hy ↦ ih hy) hx

/-- `List.Nodup` preservation across `constrainedLHSStep` when the expansion batch is `Nodup`. -/
theorem nodup_constrainedLHSStep {k : ℕ} {lo hi : Fin k → ℝ} {F : Set (Fin k → ℝ)}
    {n : ℕ} {expand : List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)}
    {X : List (Fin k → ℝ)} (hX : X.Nodup) (hexp : (expand X (lhsDeficit n X)).Nodup) :
    (constrainedLHSStep lo hi F n expand X).Nodup := by
  rw [constrainedLHSStep_def]; split_ifs with hlt
  · exact hX.append (hexp.filter _) fun x hxX hxNew ↦
      (mem_filterFeasibleApart.mp hxNew).2.2 hxX
  · exact hX

/-- `List.Nodup` preservation for `constrainedLHS` whenever the initial and expansion batches are
deduplicated. -/
theorem nodup_constrainedLHS {k : ℕ} {lo hi : Fin k → ℝ} {F : Set (Fin k → ℝ)}
    {n : ℕ} {initSamples : List (Fin k → ℝ)} (hinit : initSamples.Nodup)
    {rounds : ℕ} {expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)}
    (hexp : ∀ t X, (expand t X (lhsDeficit n X)).Nodup) :
    (constrainedLHS lo hi F n initSamples rounds expand).Nodup := by
  rw [constrainedLHS_def]
  induction rounds with
  | zero => exact nodup_filterFeasible lo hi F hinit
  | succ t ih => exact nodup_constrainedLHSStep ih (hexp t _)

/-- For $0 < p \le 2$ and $\theta_j > 0$, any deduplicated `constrainedLHS` output induces a
positive-definite power-exponential correlation Gram matrix on `List.get`. -/
theorem posDef_powerExpGram_constrainedLHS {k : ℕ} {θ lo hi : Fin k → ℝ} {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ j, 0 < θ j) {F : Set (Fin k → ℝ)}
    {n : ℕ} {initSamples : List (Fin k → ℝ)} (hinit : initSamples.Nodup)
    {rounds : ℕ} {expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)}
    (hexp : ∀ t X, (expand t X (lhsDeficit n X)).Nodup) :
    (powerExpGram θ p (constrainedLHS lo hi F n initSamples rounds expand).get).PosDef :=
  posDef_powerExpGram_of_injective hp₀ hp₂ hθ
    (List.nodup_iff_injective_get.mp (nodup_constrainedLHS hinit hexp))

/-- Sample count monotonicity across `constrainedLHSStep`: $|X| \le |\mathrm{step}(X)|$. -/
theorem length_le_length_constrainedLHSStep {k : ℕ} (lo hi : Fin k → ℝ)
    (F : Set (Fin k → ℝ)) (n : ℕ) (expand : List (Fin k → ℝ) → ℕ → List (Fin k → ℝ))
    (X : List (Fin k → ℝ)) :
    X.length ≤ (constrainedLHSStep lo hi F n expand X).length := by
  rw [constrainedLHSStep_def]; split_ifs <;> simp

/-- Deficit monotonicity across `constrainedLHSStep`: $n - |\mathrm{step}(X)| \le n - |X|$. -/
theorem lhsDeficit_constrainedLHSStep_le {k : ℕ} (lo hi : Fin k → ℝ)
    (F : Set (Fin k → ℝ)) (n : ℕ) (expand : List (Fin k → ℝ) → ℕ → List (Fin k → ℝ))
    (X : List (Fin k → ℝ)) :
    lhsDeficit n (constrainedLHSStep lo hi F n expand X) ≤ lhsDeficit n X :=
  Nat.sub_le_sub_left (length_le_length_constrainedLHSStep lo hi F n expand X) n

private lemma length_constrainedLHSLoop_mono {k : ℕ} (lo hi : Fin k → ℝ)
    (F : Set (Fin k → ℝ)) (n : ℕ) (expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ))
    {s t : ℕ} (hst : s ≤ t) (X : List (Fin k → ℝ)) :
    (constrainedLHSLoop lo hi F n expand s X).length ≤
      (constrainedLHSLoop lo hi F n expand t X).length := by
  induction hst with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (length_le_length_constrainedLHSStep lo hi F n _ _)

/-- Strict deficit reduction and target attainment across rounds: if every active round ($|X| < n$)
supplies at least one feasible expansion candidate apart from $X$, and `rounds` is at least the
initial deficit, then `constrainedLHS` attains at least $n$ feasible samples. -/
theorem le_length_constrainedLHS_of_step_progress {k : ℕ} {lo hi : Fin k → ℝ}
    {F : Set (Fin k → ℝ)} {n : ℕ} {initSamples : List (Fin k → ℝ)} {rounds : ℕ}
    {expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)}
    (hprog : ∀ t < rounds, ∀ X : List (Fin k → ℝ), X.length < n →
      ∃ x ∈ expand t X (lhsDeficit n X), x ∈ constrainedDomain lo hi F ∧ x ∉ X)
    (hrounds : lhsDeficit n (filterFeasible lo hi F initSamples) ≤ rounds) :
    n ≤ (constrainedLHS lo hi F n initSamples rounds expand).length := by
  rw [constrainedLHS_def]
  have hloop : ∀ r ≤ rounds,
      min n ((filterFeasible lo hi F initSamples).length + r) ≤
        (constrainedLHSLoop lo hi F n expand r (filterFeasible lo hi F initSamples)).length := by
    intro r hr
    induction r with
    | zero => simp
    | succ t ih =>
      have iht := ih (Nat.le_of_succ_le hr)
      rw [constrainedLHSLoop_succ]
      by_cases hlt :
          (constrainedLHSLoop lo hi F n expand t (filterFeasible lo hi F initSamples)).length < n
      · obtain ⟨x, hx_mem, hx_dom, hx_not⟩ := hprog t (Nat.lt_of_succ_le hr) _ hlt
        have hpos := List.length_pos_of_mem (mem_filterFeasibleApart.mpr ⟨hx_mem, hx_dom, hx_not⟩)
        rw [constrainedLHSStep_of_lt lo hi F (expand t) hlt, List.length_append]
        omega
      · have hle := length_le_length_constrainedLHSStep lo hi F n (expand t)
          (constrainedLHSLoop lo hi F n expand t (filterFeasible lo hi F initSamples))
        omega
  have hfinal := hloop rounds le_rfl
  rw [lhsDeficit_def] at hrounds; omega

/-- Target attainment from a single sufficient expansion round: if at some round
$t < \mathrm{rounds}$ the expansion batch supplies at least $n - |X_t|$ feasible candidates apart
from $X_t$, then `constrainedLHS` attains at least $n$ feasible samples. -/
theorem le_length_constrainedLHS_of_sufficient_batch {k : ℕ} {lo hi : Fin k → ℝ}
    {F : Set (Fin k → ℝ)} {n : ℕ} {initSamples : List (Fin k → ℝ)} {rounds : ℕ}
    {expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)} {t : ℕ} (ht : t < rounds)
    (hsuff :
      let Xt := constrainedLHSLoop lo hi F n expand t (filterFeasible lo hi F initSamples)
      lhsDeficit n Xt ≤
        (filterFeasibleApart lo hi F Xt (expand t Xt (lhsDeficit n Xt))).length) :
    n ≤ (constrainedLHS lo hi F n initSamples rounds expand).length := by
  dsimp only at hsuff
  let Xt := constrainedLHSLoop lo hi F n expand t (filterFeasible lo hi F initSamples)
  have hsuff' : n - Xt.length ≤
      (filterFeasibleApart lo hi F Xt (expand t Xt (lhsDeficit n Xt))).length := hsuff
  have ht1 : n ≤ (constrainedLHSLoop lo hi F n expand (t + 1)
      (filterFeasible lo hi F initSamples)).length := by
    rw [constrainedLHSLoop_succ]
    change n ≤ (constrainedLHSStep lo hi F n (expand t) Xt).length
    by_cases hlt : Xt.length < n
    · rw [constrainedLHSStep_of_lt lo hi F (expand t) hlt, List.length_append]; omega
    · have hle := length_le_length_constrainedLHSStep lo hi F n (expand t) Xt; omega
  rw [constrainedLHS_def]
  exact ht1.trans (length_constrainedLHSLoop_mono lo hi F n expand (Nat.succ_le_of_lt ht) _)

/-- Exact target count $|X| = n$: if the initial filtered batch has at most $n$ samples and the
first expansion round supplies exactly $n - |X_0|$ feasible samples apart from $X_0$, then
`constrainedLHS` stabilizes at exact length $n$ for every horizon `rounds ≥ 1`. -/
theorem length_constrainedLHS_eq_of_exact_batch {k : ℕ} {lo hi : Fin k → ℝ}
    {F : Set (Fin k → ℝ)} {n : ℕ} {initSamples : List (Fin k → ℝ)}
    (hinit_le : (filterFeasible lo hi F initSamples).length ≤ n)
    {rounds : ℕ} (hrounds : 1 ≤ rounds)
    {expand : ℕ → List (Fin k → ℝ) → ℕ → List (Fin k → ℝ)}
    (hexact :
      let X0 := filterFeasible lo hi F initSamples
      (filterFeasibleApart lo hi F X0 (expand 0 X0 (lhsDeficit n X0))).length =
        lhsDeficit n X0) :
    (constrainedLHS lo hi F n initSamples rounds expand).length = n := by
  dsimp only at hexact
  let X0 := filterFeasible lo hi F initSamples
  have h1 : (constrainedLHSLoop lo hi F n expand 1 X0).length = n := by
    rw [constrainedLHSLoop_succ, constrainedLHSLoop_zero]
    rcases hinit_le.eq_or_lt with heq | hlt
    · rw [constrainedLHSStep_of_le lo hi F (expand 0) heq.ge, heq]
    · rw [constrainedLHSStep_of_lt lo hi F (expand 0) hlt, List.length_append, hexact,
        lhsDeficit_def]; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrounds
  rw [constrainedLHS_def]
  change (constrainedLHSLoop lo hi F n expand (1 + d) X0).length = n
  clear hrounds
  induction d with
  | zero => exact h1
  | succ m ih =>
    have hstep_eq : constrainedLHSLoop lo hi F n expand (1 + (m + 1)) X0 =
        constrainedLHSLoop lo hi F n expand (1 + m) X0 :=
      constrainedLHSStep_of_le lo hi F (expand (1 + m)) ih.ge
    rw [hstep_eq, ih]

/-! ### Non-vacuous constrained 2D wind-farm layout and Kriging interpolation witness -/

/-- Joint intended-domain non-vacuity witness on a two-dimensional constrained wind-farm layout box
$[0, 10]^2$ intersected with the irregular boundary $x_0 + x_1 \le 12$: a standard 3-point
interior-offset Latin hypercube sample drops its infeasible upper-right point upon filtering, one
constrained LHS expansion round restores exact sample size $n = 3$ with pairwise distinct feasible
sites, and the resulting power-exponential Kriging surrogate has a positive-definite Gram matrix,
interpolates every sample with zero predictive uncertainty, and has strictly positive predictive
standard deviation at unsampled feasible layouts. -/
theorem exists_nontrivial_constrainedLHS_kriging_witness :
    ∃ (lo hi : Fin 2 → ℝ) (F : Set (Fin 2 → ℝ))
      (X_init : Fin 3 → Fin 2 → ℝ)
      (expand : ℕ → List (Fin 2 → ℝ) → ℕ → List (Fin 2 → ℝ)),
      let out := constrainedLHS lo hi F 3 (List.ofFn X_init) 1 expand
      IsLatinHypercubeSample lo hi X_init ∧
      (∃ i, X_init i ∉ constrainedDomain lo hi F) ∧
      out.length = 3 ∧
      out.Nodup ∧
      (∀ x ∈ out, x ∈ constrainedDomain lo hi F) ∧
      (powerExpGram (fun _ ↦ 1) 2 out.get).PosDef ∧
      (∀ (Y : Fin out.length → ℝ) (i : Fin out.length),
        krigingEmulator (fun _ ↦ 1) 2 out.get Y (out.get i) = Y i ∧
        krigingPredStd 1 (fun _ ↦ 1) 2 out.get (out.get i) = 0) ∧
      (∃ x_new ∈ constrainedDomain lo hi F,
        (∀ i : Fin out.length, x_new ≠ out.get i) ∧
        0 < krigingPredStd 1 (fun _ ↦ 1) 2 out.get x_new) := by
  let lo : Fin 2 → ℝ := fun _ ↦ 0
  let hi : Fin 2 → ℝ := fun _ ↦ 10
  let F : Set (Fin 2 → ℝ) := {x | x 0 + x 1 ≤ 12}
  let u : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let perm : Fin 2 → Equiv.Perm (Fin 3) := fun _ ↦ Equiv.refl (Fin 3)
  let X_init : Fin 3 → Fin 2 → ℝ := mkLatinHypercubeSample lo hi u perm
  let x_exp : Fin 2 → ℝ := ![2, 8]
  let expand : ℕ → List (Fin 2 → ℝ) → ℕ → List (Fin 2 → ℝ) := fun _ _ _ ↦ [x_exp]
  have hbox : ∀ j : Fin 2, lo j ≤ hi j := fun _ ↦ by norm_num [lo, hi]
  have hlen : ∃ j : Fin 2, lo j < hi j := ⟨0, by norm_num [lo, hi]⟩
  have hu_oo : ∀ (i : Fin 3) (j : Fin 2), u i j ∈ Set.Ioo 0 1 := fun _ _ ↦ by simp [u]; norm_num
  have hlhs : IsLatinHypercubeSample lo hi X_init :=
    isLatinHypercubeSample_mkLatinHypercubeSample hbox
      (fun i j ↦ Set.Ioo_subset_Icc_self (hu_oo i j)) perm
  have hinit_nodup : (List.ofFn X_init).Nodup :=
    List.nodup_ofFn.mpr (injective_mkLatinHypercubeSample hlen hu_oo perm)
  have hx0_mem : X_init 0 ∈ constrainedDomain lo hi F :=
    ⟨hlhs.mem_rectBox 0, by
      change X_init 0 0 + X_init 0 1 ≤ 12
      norm_num [X_init, mkLatinHypercubeSample_apply, lo, hi, u, perm]⟩
  have hx1_mem : X_init 1 ∈ constrainedDomain lo hi F :=
    ⟨hlhs.mem_rectBox 1, by
      change X_init 1 0 + X_init 1 1 ≤ 12
      norm_num [X_init, mkLatinHypercubeSample_apply, lo, hi, u, perm]⟩
  have hx2_not : X_init 2 ∉ constrainedDomain lo hi F := fun hmem ↦ by
    have hF : X_init 2 0 + X_init 2 1 ≤ 12 := hmem.2
    norm_num [X_init, mkLatinHypercubeSample_apply, lo, hi, u, perm] at hF
  have hofFn : List.ofFn X_init = [X_init 0, X_init 1, X_init 2] := rfl
  let p_dom : (Fin 2 → ℝ) → Bool := fun x ↦
    @decide (x ∈ constrainedDomain lo hi F) (Classical.propDecidable _)
  have hp0 : p_dom (X_init 0) = true := @decide_eq_true _ (Classical.propDecidable _) hx0_mem
  have hp1 : p_dom (X_init 1) = true := @decide_eq_true _ (Classical.propDecidable _) hx1_mem
  have hp2 : p_dom (X_init 2) = false := @decide_eq_false _ (Classical.propDecidable _) hx2_not
  have hfilt : filterFeasible lo hi F (List.ofFn X_init) = [X_init 0, X_init 1] := by
    rw [hofFn, filterFeasible_def]
    change [X_init 0, X_init 1, X_init 2].filter p_dom = [X_init 0, X_init 1]
    simp [hp0, hp1, hp2]
  have hxexp_dom : x_exp ∈ constrainedDomain lo hi F :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [x_exp, lo, hi],
      by change x_exp 0 + x_exp 1 ≤ 12; norm_num [x_exp]⟩
  have hxexp_ne0 : x_exp ≠ X_init 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [x_exp, X_init, mkLatinHypercubeSample_apply, lo, hi, u, perm] at h0
  have hxexp_ne1 : x_exp ≠ X_init 1 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [x_exp, X_init, mkLatinHypercubeSample_apply, lo, hi, u, perm] at h0
  have hxexp_apart : x_exp ∈ constrainedDomain lo hi F ∧ x_exp ∉ [X_init 0, X_init 1] :=
    ⟨hxexp_dom, by simp [hxexp_ne0, hxexp_ne1]⟩
  let q_apart : (Fin 2 → ℝ) → Bool := fun x ↦
    @decide (x ∈ constrainedDomain lo hi F ∧ x ∉ [X_init 0, X_init 1]) (Classical.propDecidable _)
  have hq_exp : q_apart x_exp = true := @decide_eq_true _ (Classical.propDecidable _) hxexp_apart
  have hout_eq : constrainedLHS lo hi F 3 (List.ofFn X_init) 1 expand =
      [X_init 0, X_init 1, x_exp] := by
    rw [constrainedLHS_def, constrainedLHSLoop_succ, constrainedLHSLoop_zero, hfilt,
      constrainedLHSStep_of_lt lo hi F (expand 0) (by decide), filterFeasibleApart_def]
    change [X_init 0, X_init 1] ++ [x_exp].filter q_apart = [X_init 0, X_init 1, x_exp]
    simp [hq_exp]
  let out := constrainedLHS lo hi F 3 (List.ofFn X_init) 1 expand
  have hout_len : out.length = 3 := by change (constrainedLHS ..).length = 3; rw [hout_eq]; rfl
  have hout_nodup : out.Nodup :=
    nodup_constrainedLHS hinit_nodup fun _ _ ↦ List.nodup_singleton x_exp
  have hp₀ : (0 : ℝ) < 2 := by norm_num
  have hp₂ : (2 : ℝ) ≤ 2 := le_rfl
  have hθ : ∀ _j : Fin 2, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hout_inj : Function.Injective out.get := List.nodup_iff_injective_get.mp hout_nodup
  have hne_out : Nonempty (Fin out.length) := ⟨⟨0, by omega⟩⟩
  let x_new : Fin 2 → ℝ := ![1, 1]
  have hxnew_dom : x_new ∈ constrainedDomain lo hi F :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [x_new, lo, hi],
      by change x_new 0 + x_new 1 ≤ 12; norm_num [x_new]⟩
  have hxnew_ne0 : x_new ≠ X_init 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [x_new, X_init, mkLatinHypercubeSample_apply, lo, hi, u, perm] at h0
  have hxnew_ne1 : x_new ≠ X_init 1 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [x_new, X_init, mkLatinHypercubeSample_apply, lo, hi, u, perm] at h0
  have hxnew_ne2 : x_new ≠ x_exp := fun h ↦ by
    have h0 := congrFun h 0; norm_num [x_new, x_exp] at h0
  have hxnew_forall : ∀ i : Fin out.length, x_new ≠ out.get i := fun i h ↦ by
    have hmem : x_new ∈ out := h ▸ List.get_mem out i
    change x_new ∈ constrainedLHS .. at hmem
    rw [hout_eq] at hmem; simp [hxnew_ne0, hxnew_ne1, hxnew_ne2] at hmem
  exact ⟨lo, hi, F, X_init, expand, hlhs, ⟨2, hx2_not⟩, hout_len, hout_nodup,
    fun x hx ↦ mem_constrainedDomain_of_mem_constrainedLHS hx,
    posDef_powerExpGram_constrainedLHS hp₀ hp₂ hθ hinit_nodup (fun _ _ ↦ List.nodup_singleton _),
    fun Y i ↦ ⟨krigingEmulator_apply_sample hp₀ hp₂ hθ hout_inj Y i,
      krigingPredStd_apply_sample 1 hp₀ hp₂ hθ hout_inj i⟩,
    x_new, hxnew_dom, hxnew_forall,
    krigingPredStd_pos_of_forall_ne one_ne_zero hp₀ hp₂ hθ hout_inj hxnew_forall⟩

end LatinHypercubeSampling

end Papers.arxiv_2502_10778
