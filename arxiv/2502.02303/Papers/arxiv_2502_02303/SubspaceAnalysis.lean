module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Onisk, Malena Sabaté Landman,
   "Iterative Refinement and Flexible Iteratively Reweighed Solvers for Linear Inverse Problems
   with Sparse Solutions", arXiv:2502.02303v1, https://arxiv.org/abs/2502.02303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02303.SmoothedMajorant
public import Papers.arxiv_2502_02303.ProjectedFKS

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Regularization Criteria, Subspace-MM Convergence Theory, and 1D Deblurring Operator

Formalization under standard Lean axioms of Sections 4.3, 5, and 6.1 of Onisk and Sabaté Landman
(`arXiv:2502.02303v1`): discrepancy/oracle/stabilization rules, 1D Gaussian deblurring, subspace
majorization-minimization convergence theory, and counterexamples for literal $T(x)$ and
$\lambda = 0$ restarts.

## Main declarations

- **Section 4.3**: `noiseLevel`, `SatisfiesDiscrepancyPrinciple`, `residual_update_eq`,
  `norm_residual_update_eq_projected`, `abs_discrepancy_le_of_unattainable`,
  `IsOptimalOracleParam`, `ShouldRestartByStabilization`.
- **Section 6.1**: `gaussianBlurMatrix`, `isSymm_gaussianBlurMatrix`, `gaussianBlurMatrix_pos`,
  `gaussianBlurMatrix_lt_diag_of_ne`, `spectraBlurMatrix`.
- **Section 5**: `irnWeightedObj_affine_subspace_min_iff`, `irnWeightedObj_sub_of_subspace_min`,
  `existsUnique_isMinOn_irnWeightedObj_submodule`, `IsIRNSubspaceDescentSeq`,
  `exists_tendsto_irnTrueSmoothedObj_of_descent`,
  `exists_subseq_tendsto_of_isIRNSubspaceDescentSeq`,
  `tendsto_norm_sub_succ_of_nested_subspace_min`, `iSup_eq_top_iff_exists_eq_top`,
  `isMin_irnTrueSmoothedObj_iff_irnExactStep_eq`,
  `tendsto_irnTrueSmoothedObj_minimizer_of_nested_subspace_min`,
  `exists_irnLiteralT_increase_fin_three`,
  `exists_irnLiteralT_nonOptimal_at_irnTrueSmoothedObj_min_fin_two`,
  `exists_unbounded_zero_lam_restarted_irn_fin_three`.

## Source correspondence

- `\label{sec:reg_parag}`, `\label{DP}`, `\label{opt}`, `\label{stop_crit}` (Section 4.3);
  Section 6.1 (`main_final.tex`, lines 652–655); `\label{sec:theory}`, `\label{eq:T}`,
  `\label{eq:Tk}`, `\label{prop1}`, Propositions 5.1, 5.3, 5.4, Corollary 5.2 (Section 5).

-/

@[expose] public section

open Bornology Filter Matrix Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2502_02303

/-! ### 1. Regularization parameter choice & restart stabilization criteria (Section 4.3) -/

section RegularizationCriteria

/-- Relative noise level $\mathrm{nl} = \|e\|_2 / \|b - e\|_2$ for noisy data $b$ and noise $e$. -/
noncomputable def noiseLevel {m : Type*} [Fintype m] (b e : EuclideanSpace ℝ m) : ℝ := ‖e‖ / ‖b - e‖

/-- Definitional unfolding of `noiseLevel`. -/
theorem noiseLevel_def {m : Type*} [Fintype m] (b e : EuclideanSpace ℝ m) :
    noiseLevel b e = ‖e‖ / ‖b - e‖ := rfl

/-- `noiseLevel b e` is nonnegative for all $b, e$. -/
theorem noiseLevel_nonneg {m : Type*} [Fintype m] (b e : EuclideanSpace ℝ m) :
    0 ≤ noiseLevel b e := div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp, grind =] theorem noiseLevel_zero_noise {m : Type*} [Fintype m] (b : EuclideanSpace ℝ m) :
    noiseLevel b 0 = 0 := by simp [noiseLevel]

/-- Morozov discrepancy principle: $b \ne 0$, $b \ne e$, and
$\|A x - b\|_2 / \|b\|_2 = \mathrm{nl} \cdot \tau_{\mathrm{DP}}$. -/
def SatisfiesDiscrepancyPrinciple {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b e : EuclideanSpace ℝ m) (tauDP : ℝ) (x : EuclideanSpace ℝ n) : Prop :=
  b ≠ 0 ∧ b ≠ e ∧ ‖A.toEuclideanLin x - b‖ / ‖b‖ = noiseLevel b e * tauDP

/-- Definitional unfolding of `SatisfiesDiscrepancyPrinciple`. -/
theorem satisfiesDiscrepancyPrinciple_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b e : EuclideanSpace ℝ m) (tauDP : ℝ) (x : EuclideanSpace ℝ n) :
    SatisfiesDiscrepancyPrinciple A b e tauDP x ↔
      b ≠ 0 ∧ b ≠ e ∧ ‖A.toEuclideanLin x - b‖ / ‖b‖ = noiseLevel b e * tauDP := Iff.rfl

@[simp, grind =] theorem satisfiesDiscrepancyPrinciple_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {b e : EuclideanSpace ℝ m} {tauDP : ℝ}
    {x : EuclideanSpace ℝ n} :
    SatisfiesDiscrepancyPrinciple A b e tauDP x ↔
      b ≠ 0 ∧ b ≠ e ∧ ‖A.toEuclideanLin x - b‖ / ‖b‖ = noiseLevel b e * tauDP := Iff.rfl

/-- Un-divided residual norm characterization of `SatisfiesDiscrepancyPrinciple`. -/
theorem satisfiesDiscrepancyPrinciple_iff_norm_residual {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {b e : EuclideanSpace ℝ m} {tauDP : ℝ}
    {x : EuclideanSpace ℝ n} :
    SatisfiesDiscrepancyPrinciple A b e tauDP x ↔
      b ≠ 0 ∧ b ≠ e ∧ ‖A.toEuclideanLin x - b‖ = ‖b‖ * (noiseLevel b e * tauDP) := by
  rw [satisfiesDiscrepancyPrinciple_iff]
  exact and_congr_right fun hb ↦ and_congr_right fun _ ↦ by
    rw [div_eq_iff (norm_ne_zero_iff.mpr hb), mul_comm]

/-- Residual update decomposition for $x_{\mathrm{prev}} + Z y$. -/
theorem residual_update_eq {m n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (xPrev : EuclideanSpace ℝ n) (Z : Matrix n k ℝ) (y : EuclideanSpace ℝ k) :
    A.toEuclideanLin (xPrev + Z.toEuclideanLin y) - b =
      (A * Z).toEuclideanLin y - (b - A.toEuclideanLin xPrev) := by
  simp only [map_add, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]; abel

/-- **Projected discrepancy residual norm identity.** Whenever $A Z = X T$ with `X.IsUnitaryCols`
and $b - A x_{\mathrm{prev}} \in \mathrm{range}(X)$,
$\|A(x_{\mathrm{prev}} + Z y) - b\|_2 = \|T y - X^\top (b - A x_{\mathrm{prev}})\|_2$. -/
theorem norm_residual_update_eq_projected {m n k q : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]
    {A : Matrix m n ℝ} {Z : Matrix n k ℝ} {X : Matrix m q ℝ} {T : Matrix q k ℝ}
    (hAZ : A * Z = X * T) (hX : X.IsUnitaryCols) {b : EuclideanSpace ℝ m}
    {xPrev : EuclideanSpace ℝ n}
    (hr : b - A.toEuclideanLin xPrev ∈ LinearMap.range X.toEuclideanLin)
    (y : EuclideanSpace ℝ k) :
    ‖A.toEuclideanLin (xPrev + Z.toEuclideanLin y) - b‖ =
      ‖T.toEuclideanLin y - Xᵀ.toEuclideanLin (b - A.toEuclideanLin xPrev)‖ := by
  rcases hr with ⟨c, hc⟩
  have hXtX : Xᵀ * X = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hX
  have hc_eq : Xᵀ.toEuclideanLin (b - A.toEuclideanLin xPrev) = c := by
    rw [← hc]
    calc Xᵀ.toEuclideanLin (X.toEuclideanLin c)
        = (Xᵀ * X).toEuclideanLin c := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = c := by simp [hXtX, Matrix.toEuclideanLin]
  have hvec : A.toEuclideanLin (xPrev + Z.toEuclideanLin y) - b =
      X.toEuclideanLin (T.toEuclideanLin y - c) := by
    rw [residual_update_eq, hAZ, ← hc, map_sub]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hvec, hc_eq, hX.norm_toEuclideanLin]

/-- **Unattainable discrepancy principle fallback ($\lambda_k = 0$ optimality).** If $b \ne 0$ and
every iterate $x_{\mathrm{prev}} + Z y$ has residual norm at least
$\|b\|_2 (\mathrm{nl} \cdot \tau_{\mathrm{DP}})$, any unregularized residual minimizer $y_0$
minimizes the absolute discrepancy gap. -/
theorem abs_discrepancy_le_of_unattainable {m n k : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {b : EuclideanSpace ℝ m} (hb : b ≠ 0) (e : EuclideanSpace ℝ m)
    (tauDP : ℝ) (xPrev : EuclideanSpace ℝ n) (Z : Matrix n k ℝ)
    (hunatt : ∀ y : EuclideanSpace ℝ k,
      ‖b‖ * (noiseLevel b e * tauDP) ≤ ‖A.toEuclideanLin (xPrev + Z.toEuclideanLin y) - b‖)
    {y₀ : EuclideanSpace ℝ k}
    (hy₀ : ∀ y : EuclideanSpace ℝ k,
      ‖A.toEuclideanLin (xPrev + Z.toEuclideanLin y₀) - b‖ ≤
        ‖A.toEuclideanLin (xPrev + Z.toEuclideanLin y) - b‖) (y : EuclideanSpace ℝ k) :
    |‖A.toEuclideanLin (xPrev + Z.toEuclideanLin y₀) - b‖ / ‖b‖ - noiseLevel b e * tauDP| ≤
      |‖A.toEuclideanLin (xPrev + Z.toEuclideanLin y) - b‖ / ‖b‖ - noiseLevel b e * tauDP| := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hnonneg : ∀ z : EuclideanSpace ℝ k,
      0 ≤ ‖A.toEuclideanLin (xPrev + Z.toEuclideanLin z) - b‖ / ‖b‖ - noiseLevel b e * tauDP := by
    intro z
    have hdiv : noiseLevel b e * tauDP ≤
        ‖A.toEuclideanLin (xPrev + Z.toEuclideanLin z) - b‖ / ‖b‖ := by
      rw [le_div_iff₀ hb_pos, mul_comm]; exact hunatt z
    linarith
  rw [abs_of_nonneg (hnonneg y₀), abs_of_nonneg (hnonneg y)]
  exact sub_le_sub_right (div_le_div_of_nonneg_right (hy₀ y) hb_pos.le) _

/-- Oracle optimal regularization parameter predicate minimizing
$\|x(\lambda) - x_{\mathrm{true}}\|_2$ over $\lambda \in S$. -/
def IsOptimalOracleParam {n : Type*} [Fintype n] (xOfLam : ℝ → EuclideanSpace ℝ n)
    (xTrue : EuclideanSpace ℝ n) (S : Set ℝ) (lamStar : ℝ) : Prop :=
  lamStar ∈ S ∧ ∀ lam ∈ S, ‖xOfLam lamStar - xTrue‖ ≤ ‖xOfLam lam - xTrue‖

/-- Definitional unfolding of `IsOptimalOracleParam`. -/
theorem isOptimalOracleParam_def {n : Type*} [Fintype n] (xOfLam : ℝ → EuclideanSpace ℝ n)
    (xTrue : EuclideanSpace ℝ n) (S : Set ℝ) (lamStar : ℝ) :
    IsOptimalOracleParam xOfLam xTrue S lamStar ↔
      lamStar ∈ S ∧ ∀ lam ∈ S, ‖xOfLam lamStar - xTrue‖ ≤ ‖xOfLam lam - xTrue‖ := Iff.rfl

@[simp, grind =] theorem isOptimalOracleParam_iff {n : Type*} [Fintype n]
    {xOfLam : ℝ → EuclideanSpace ℝ n} {xTrue : EuclideanSpace ℝ n} {S : Set ℝ} {lamStar : ℝ} :
    IsOptimalOracleParam xOfLam xTrue S lamStar ↔
      lamStar ∈ S ∧ ∀ lam ∈ S, ‖xOfLam lamStar - xTrue‖ ≤ ‖xOfLam lam - xTrue‖ := Iff.rfl

/-- Equivalence between `IsOptimalOracleParam` and `IsLeast` of the error image over $S$. -/
theorem isOptimalOracleParam_iff_isLeast {n : Type*} [Fintype n]
    (xOfLam : ℝ → EuclideanSpace ℝ n) (xTrue : EuclideanSpace ℝ n) (S : Set ℝ) (lamStar : ℝ) :
    IsOptimalOracleParam xOfLam xTrue S lamStar ↔
      lamStar ∈ S ∧ IsLeast ((fun lam ↦ ‖xOfLam lam - xTrue‖) '' S) ‖xOfLam lamStar - xTrue‖ := by
  rw [isOptimalOracleParam_iff]
  refine and_congr_right fun hmem ↦ ⟨fun hmin ↦ ⟨⟨lamStar, hmem, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨lam, hlam, rfl⟩; exact hmin lam hlam
  · rintro ⟨-, hle⟩ lam hlam; exact hle ⟨lam, hlam, rfl⟩

/-- Two-step parameter-stabilization restart predicate: both previous parameters are positive and
two consecutive relative parameter changes are bounded by `tol`. -/
def ShouldRestartByStabilization (tol lamCurr lamPrev lamPrev2 : ℝ) : Prop :=
  0 < lamPrev ∧ 0 < lamPrev2 ∧
    |lamCurr - lamPrev| / lamPrev ≤ tol ∧ |lamPrev - lamPrev2| / lamPrev2 ≤ tol

/-- Definitional unfolding of `ShouldRestartByStabilization`. -/
theorem shouldRestartByStabilization_def (tol lamCurr lamPrev lamPrev2 : ℝ) :
    ShouldRestartByStabilization tol lamCurr lamPrev lamPrev2 ↔
      0 < lamPrev ∧ 0 < lamPrev2 ∧
        |lamCurr - lamPrev| / lamPrev ≤ tol ∧ |lamPrev - lamPrev2| / lamPrev2 ≤ tol := Iff.rfl

@[simp, grind =] theorem shouldRestartByStabilization_iff {tol lamCurr lamPrev lamPrev2 : ℝ} :
    ShouldRestartByStabilization tol lamCurr lamPrev lamPrev2 ↔
      0 < lamPrev ∧ 0 < lamPrev2 ∧
        |lamCurr - lamPrev| / lamPrev ≤ tol ∧ |lamPrev - lamPrev2| / lamPrev2 ≤ tol := Iff.rfl

/-- Constant positive parameters satisfy `ShouldRestartByStabilization` for `0 ≤ tol`. -/
theorem shouldRestartByStabilization_const {tol lam : ℝ} (hlam : 0 < lam) (htol : 0 ≤ tol) :
    ShouldRestartByStabilization tol lam lam lam := by
  simp [ShouldRestartByStabilization, hlam, htol]

/-- Witness showing a single small relative step does not trigger `ShouldRestartByStabilization`
when the preceding relative step exceeded `tol`. -/
theorem exists_not_shouldRestartByStabilization_of_single_step :
    ∃ tol lamCurr lamPrev lamPrev2 : ℝ,
      0 < tol ∧ 0 < lamPrev ∧ 0 < lamPrev2 ∧ |lamCurr - lamPrev| / lamPrev ≤ tol ∧
        ¬ ShouldRestartByStabilization tol lamCurr lamPrev lamPrev2 :=
  ⟨1 / 10, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [shouldRestartByStabilization_iff]; norm_num⟩

end RegularizationCriteria

/-! ### 2. One-dimensional Gaussian deblurring operator (Section 6.1) -/

section GaussianBlur

/-- One-dimensional discrete Gaussian blur matrix $A \in \mathbb{R}^{N \times N}$ with entries
$A_{i,j} = \frac{1}{2\sqrt{2\pi}} \exp\!\big(- (i - j)^2 / 8\big)$. -/
noncomputable def gaussianBlurMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ (1 / (2 * Real.sqrt (2 * Real.pi))) *
    Real.exp (- ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) / 8)

/-- Definitional unfolding of `gaussianBlurMatrix`. -/
theorem gaussianBlurMatrix_def (N : ℕ) :
    gaussianBlurMatrix N = fun i j : Fin N ↦
      (1 / (2 * Real.sqrt (2 * Real.pi))) *
        Real.exp (- ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) / 8) := rfl

@[simp, grind =] theorem gaussianBlurMatrix_apply (N : ℕ) (i j : Fin N) :
    gaussianBlurMatrix N i j = (1 / (2 * Real.sqrt (2 * Real.pi))) *
      Real.exp (- ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) / 8) := rfl

/-- `gaussianBlurMatrix N` is symmetric for every $N$. -/
theorem isSymm_gaussianBlurMatrix (N : ℕ) : (gaussianBlurMatrix N).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gaussianBlurMatrix_apply]; congr 2; ring

/-- Every entry of `gaussianBlurMatrix N` is strictly positive. -/
theorem gaussianBlurMatrix_pos (N : ℕ) (i j : Fin N) : 0 < gaussianBlurMatrix N i j := by
  rw [gaussianBlurMatrix_apply]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  exact mul_pos (by positivity) (Real.exp_pos _)

/-- Diagonal entries of `gaussianBlurMatrix N` equal $1 / (2\sqrt{2\pi})$. -/
theorem gaussianBlurMatrix_diag (N : ℕ) (i : Fin N) :
    gaussianBlurMatrix N i i = 1 / (2 * Real.sqrt (2 * Real.pi)) := by
  simp [gaussianBlurMatrix_apply]

/-- Off-diagonal entries of `gaussianBlurMatrix N` are strictly smaller than the diagonal entry. -/
theorem gaussianBlurMatrix_lt_diag_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    gaussianBlurMatrix N i j < gaussianBlurMatrix N i i := by
  rw [gaussianBlurMatrix_diag, gaussianBlurMatrix_apply]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have hval_ne : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≠ 0 := fun hsub ↦
    hij (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hsub)))
  have hexp_lt : Real.exp (- ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2) / 8) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]; linarith [sq_pos_of_ne_zero hval_ne]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hexp_lt (by positivity)

/-- The $64 \times 64$ 1D X-ray `Spectra` Gaussian blur matrix from the numerical benchmark. -/
noncomputable def spectraBlurMatrix : Matrix (Fin 64) (Fin 64) ℝ := gaussianBlurMatrix 64

/-- Definitional unfolding of `spectraBlurMatrix`. -/
theorem spectraBlurMatrix_def : spectraBlurMatrix = gaussianBlurMatrix 64 := rfl

/-- Symmetry of `spectraBlurMatrix`. -/
theorem isSymm_spectraBlurMatrix : spectraBlurMatrix.IsSymm := isSymm_gaussianBlurMatrix 64

/-- Strict entrywise positivity of `spectraBlurMatrix`. -/
theorem spectraBlurMatrix_pos (i j : Fin 64) : 0 < spectraBlurMatrix i j :=
  gaussianBlurMatrix_pos 64 i j

end GaussianBlur

/-! ### 3. Subspace variational theory & sharp MM convergence (Section 5) -/

section SubspaceMMTheory

variable {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]

omit [DecidableEq s] in
private lemma irnWeightedObj_add_smul_sub (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) (x d : EuclideanSpace ℝ n) (t : ℝ) :
    irnWeightedObj A b W L lam (x + t • d) - irnWeightedObj A b W L lam x =
      2 * t * (⟪A.toEuclideanLin x - b, A.toEuclideanLin d⟫_ℝ +
        lam * ⟪(W * L).toEuclideanLin x, (W * L).toEuclideanLin d⟫_ℝ) +
      t ^ 2 * (‖A.toEuclideanLin d‖ ^ 2 + lam * ‖(W * L).toEuclideanLin d‖ ^ 2) := by
  have hlin : A.toEuclideanLin (x + t • d) - b =
      (A.toEuclideanLin x - b) + t • A.toEuclideanLin d := by
    rw [map_add, map_smul, add_sub_right_comm]
  have h1 : ‖A.toEuclideanLin (x + t • d) - b‖ ^ 2 =
      ‖A.toEuclideanLin x - b‖ ^ 2 + 2 * t * ⟪A.toEuclideanLin x - b, A.toEuclideanLin d⟫_ℝ +
        t ^ 2 * ‖A.toEuclideanLin d‖ ^ 2 := by
    rw [hlin, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]; ring
  have h2 : ‖(W * L).toEuclideanLin (x + t • d)‖ ^ 2 =
      ‖(W * L).toEuclideanLin x‖ ^ 2 +
        2 * t * ⟪(W * L).toEuclideanLin x, (W * L).toEuclideanLin d⟫_ℝ +
        t ^ 2 * ‖(W * L).toEuclideanLin d‖ ^ 2 := by
    rw [map_add, map_smul, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  rw [irnWeightedObj_def, irnWeightedObj_def, h1, h2]; ring

omit [DecidableEq s] in
private lemma exists_pos_mul_norm_sq_le_quad (A : Matrix m n ℝ) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) {lam : ℝ}
    (h : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin = ⊥) ∨
         (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥)) :
    ∃ c > 0, ∀ d : EuclideanSpace ℝ n,
      c * ‖d‖ ^ 2 ≤ ‖A.toEuclideanLin d‖ ^ 2 + lam * ‖(W * L).toEuclideanLin d‖ ^ 2 := by
  have hlam0 : 0 ≤ lam := h.elim (fun h1 ↦ h1.1.le) (fun h2 ↦ h2.1)
  by_cases hn : IsEmpty n
  · refine ⟨1, zero_lt_one, fun d ↦ ?_⟩
    rw [Subsingleton.elim d 0, norm_zero, sq, mul_zero, mul_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hlam0 (sq_nonneg _))
  · rw [not_isEmpty_iff] at hn
    let q : EuclideanSpace ℝ n → ℝ :=
      fun d ↦ ‖A.toEuclideanLin d‖ ^ 2 + lam * ‖(W * L).toEuclideanLin d‖ ^ 2
    have hq_cont : Continuous q := by dsimp [q]; fun_prop
    have hq_pos : ∀ d : EuclideanSpace ℝ n, d ≠ 0 → 0 < q d := fun d hd ↦ by
      have hv_ne : d.ofLp ≠ 0 := fun h0 ↦ hd (WithLp.ofLp_injective 2 (by simpa using h0))
      have hpos := (posDef_irnWeightedGram A W L h).dotProduct_mulVec_pos hv_ne
      have hdot : star d.ofLp ⬝ᵥ (irnWeightedGram A W L lam *ᵥ d.ofLp) =
          ⟪d, (irnWeightedGram A W L lam).toEuclideanLin d⟫_ℝ := by
        simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
      rwa [hdot, inner_irnWeightedGram_eq] at hpos
    let e0 : EuclideanSpace ℝ n := EuclideanSpace.single (Classical.arbitrary n) 1
    obtain ⟨uMin, huMin_mem, huMin_le⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn
        ⟨e0, by simp [e0, PiLp.norm_single]⟩ hq_cont.continuousOn
    refine ⟨q uMin, hq_pos uMin (fun h0 ↦ by simp [h0] at huMin_mem), fun d ↦ ?_⟩
    rcases eq_or_ne d 0 with rfl | hd
    · rw [norm_zero, sq, mul_zero, mul_zero]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hlam0 (sq_nonneg _))
    · have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
      have hmin : q uMin ≤ q (‖d‖⁻¹ • d) := huMin_le <| by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdn.le),
          inv_mul_cancel₀ hdn.ne']
      have hqu : q (‖d‖⁻¹ • d) = (‖d‖ ^ 2)⁻¹ * q d := by
        dsimp [q]; rw [map_smul, map_smul, norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hdn.le), mul_pow, mul_pow, inv_pow]; ring
      rw [hqu] at hmin; rwa [mul_comm, ← le_inv_mul_iff₀ (sq_pos_of_pos hdn)]

omit [DecidableEq s] in
/-- Residual-form rewrite of the affine update objective: for $r = b - A x_{\mathrm{prev}}$,
$\|A h - r\|_2^2 + \lambda \|(W L)(h + x_{\mathrm{prev}})\|_2^2 = T_k(x_{\mathrm{prev}} + h)$. -/
theorem irnWeightedObj_residual_update_eq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) (xPrev h : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin h - (b - A.toEuclideanLin xPrev)‖ ^ 2 +
      lam * ‖(W * L).toEuclideanLin (h + xPrev)‖ ^ 2 = irnWeightedObj A b W L lam (xPrev + h) := by
  rw [irnWeightedObj_def, add_comm h xPrev]; congr 2
  rw [map_add, sub_sub_eq_add_sub, add_comm (A.toEuclideanLin h)]

omit [DecidableEq s] in
/-- **Affine-to-linear subspace minimization equivalence.** Whenever $x_{\mathrm{prev}} \in S$ for a
submodule $S$, minimizing over $x_{\mathrm{prev}} + h$ ($h \in S$) is equivalent to minimizing over
$x \in S$. -/
theorem forall_irnWeightedObj_add_le_iff (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) {S : Submodule ℝ (EuclideanSpace ℝ n)}
    {xPrev : EuclideanSpace ℝ n} (hxPrev : xPrev ∈ S) (xNext : EuclideanSpace ℝ n) :
    (∀ h ∈ S, irnWeightedObj A b W L lam xNext ≤ irnWeightedObj A b W L lam (xPrev + h)) ↔
      (∀ x ∈ S, irnWeightedObj A b W L lam xNext ≤ irnWeightedObj A b W L lam x) :=
  ⟨fun hh x hx ↦ by simpa only [add_sub_cancel] using hh (x - xPrev) (S.sub_mem hx hxPrev),
   fun hx h hh ↦ hx (xPrev + h) (S.add_mem hxPrev hh)⟩

omit [DecidableEq s] in
/-- Specialization of `forall_irnWeightedObj_add_le_iff` to `xPrev + hStar` with `hStar ∈ S`. -/
theorem irnWeightedObj_affine_subspace_min_iff (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) {S : Submodule ℝ (EuclideanSpace ℝ n)}
    {xPrev hStar : EuclideanSpace ℝ n} (hxPrev : xPrev ∈ S) (hhStar : hStar ∈ S) :
    xPrev + hStar ∈ S ∧
      ((∀ h ∈ S,
          irnWeightedObj A b W L lam (xPrev + hStar) ≤ irnWeightedObj A b W L lam (xPrev + h)) ↔
        (∀ x ∈ S,
          irnWeightedObj A b W L lam (xPrev + hStar) ≤ irnWeightedObj A b W L lam x)) :=
  ⟨S.add_mem hxPrev hhStar, forall_irnWeightedObj_add_le_iff A b W L lam hxPrev (xPrev + hStar)⟩

omit [DecidableEq s] in
/-- **First-order subspace Galerkin orthogonality.** If $x_* \in S$ minimizes `irnWeightedObj` over
$S$, then $\langle A x_* - b, A d \rangle + \lambda \langle (W L) x_*, (W L) d \rangle = 0$ for all
$d \in S$. -/
theorem irnWeightedObj_subspace_orthogonality (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) {S : Submodule ℝ (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (hxStar_mem : xStar ∈ S)
    (hxStar_min : ∀ x ∈ S, irnWeightedObj A b W L lam xStar ≤ irnWeightedObj A b W L lam x)
    {d : EuclideanSpace ℝ n} (hd : d ∈ S) :
    ⟪A.toEuclideanLin xStar - b, A.toEuclideanLin d⟫_ℝ +
      lam * ⟪(W * L).toEuclideanLin xStar, (W * L).toEuclideanLin d⟫_ℝ = 0 := by
  set α := ⟪A.toEuclideanLin xStar - b, A.toEuclideanLin d⟫_ℝ +
    lam * ⟪(W * L).toEuclideanLin xStar, (W * L).toEuclideanLin d⟫_ℝ
  set β := ‖A.toEuclideanLin d‖ ^ 2 + lam * ‖(W * L).toEuclideanLin d‖ ^ 2
  have hpoly : ∀ t : ℝ, 0 ≤ 2 * t * α + t ^ 2 * β := fun t ↦ by
    have hle := hxStar_min (xStar + t • d) (S.add_mem hxStar_mem (S.smul_mem t hd))
    linarith [irnWeightedObj_add_smul_sub A b W L lam xStar d t]
  by_contra hα
  rcases le_or_gt β 0 with hβ | hβ
  · nlinarith [hpoly (-α), sq_pos_of_ne_zero hα, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (-α)) hβ]
  · have h1 := hpoly (-α / β)
    rw [(by field_simp [hβ.ne']; ring : 2 * (-α / β) * α + (-α / β) ^ 2 * β = -(α ^ 2 / β))] at h1
    linarith [div_pos (sq_pos_of_ne_zero hα) hβ]

omit [DecidableEq s] in
/-- **Exact subspace quadratic excess identity.** Whenever $x_* \in S$ minimizes `irnWeightedObj`
over $S$, every $y \in S$ satisfies
$T(y) - T(x_*) = \|A (y - x_*)\|_2^2 + \lambda \|W L (y - x_*)\|_2^2$. -/
theorem irnWeightedObj_sub_of_subspace_min (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) {S : Submodule ℝ (EuclideanSpace ℝ n)}
    {xStar : EuclideanSpace ℝ n} (hxStar_mem : xStar ∈ S)
    (hxStar_min : ∀ x ∈ S, irnWeightedObj A b W L lam xStar ≤ irnWeightedObj A b W L lam x)
    {y : EuclideanSpace ℝ n} (hy : y ∈ S) :
    irnWeightedObj A b W L lam y - irnWeightedObj A b W L lam xStar =
      ‖A.toEuclideanLin (y - xStar)‖ ^ 2 + lam * ‖(W * L).toEuclideanLin (y - xStar)‖ ^ 2 := by
  have horth := irnWeightedObj_subspace_orthogonality A b W L lam hxStar_mem hxStar_min
    (S.sub_mem hy hxStar_mem)
  have hexp := irnWeightedObj_add_smul_sub A b W L lam xStar (y - xStar) 1
  rw [one_smul, add_sub_cancel] at hexp; linarith

omit [DecidableEq s] in
/-- **Existence and uniqueness of the subspace minimizer of `irnWeightedObj`.** -/
theorem existsUnique_isMinOn_irnWeightedObj_submodule (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (W : Matrix s s ℝ) (L : Matrix s n ℝ) {lam : ℝ}
    (h : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin = ⊥) ∨
         (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥))
    (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    ∃! xStar : EuclideanSpace ℝ n,
      xStar ∈ S ∧ ∀ y ∈ S, irnWeightedObj A b W L lam xStar ≤ irnWeightedObj A b W L lam y := by
  classical
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_mul_norm_sq_le_quad A W L h
  set xFull := irnWeightedSol A b W L lam
  set M₀ := max (irnWeightedObj A b W L lam 0 - irnWeightedObj A b W L lam xFull) 0
  let R : ℝ := Real.sqrt (M₀ / c) + 1
  let K : Set (EuclideanSpace ℝ n) := (S : Set (EuclideanSpace ℝ n)) ∩ Metric.closedBall xFull R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall xFull R).inter_left S.isClosed_of_finiteDimensional
  have hm0 : irnWeightedObj A b W L lam 0 - irnWeightedObj A b W L lam xFull ≤ M₀ := le_max_left _ 0
  have h0_in_K : (0 : EuclideanSpace ℝ n) ∈ K := by
    refine ⟨S.zero_mem, ?_⟩
    rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
    have hex0 := irnWeightedObj_sub_irnWeightedSol A b W L h 0; dsimp only at hex0
    have hle_sq : ‖xFull‖ ^ 2 ≤ M₀ / c := by
      rw [le_div_iff₀ hc_pos, mul_comm]
      have hc_x := hcoerc (0 - xFull)
      rw [(by rw [zero_sub, norm_neg] : ‖(0 : EuclideanSpace ℝ n) - xFull‖ = ‖xFull‖)] at hc_x
      linarith
    have hle_sqrt : ‖xFull‖ ≤ Real.sqrt (M₀ / c) :=
      (Real.sqrt_sq (norm_nonneg xFull)).symm ▸ Real.sqrt_le_sqrt hle_sq
    dsimp [R]; linarith
  have hcont : Continuous (irnWeightedObj A b W L lam) := by
    rw [funext (irnWeightedObj_def A b W L lam)]; fun_prop
  obtain ⟨xStar, ⟨hxStar_S, _⟩, hxStar_minK⟩ :=
    hK_compact.exists_isMinOn ⟨0, h0_in_K⟩ hcont.continuousOn
  have hxStar_min : ∀ y ∈ S, irnWeightedObj A b W L lam xStar ≤ irnWeightedObj A b W L lam y := by
    intro y hyS
    by_cases hyB : y ∈ Metric.closedBall xFull R
    · exact hxStar_minK ⟨hyS, hyB⟩
    · rw [mem_closedBall, dist_eq_norm, not_le] at hyB
      have h0_ge : irnWeightedObj A b W L lam xStar ≤ irnWeightedObj A b W L lam 0 :=
        hxStar_minK h0_in_K
      have hR_ge : Real.sqrt (M₀ / c) < ‖y - xFull‖ := by dsimp [R] at hyB; linarith
      have hsq_gt : M₀ / c < ‖y - xFull‖ ^ 2 :=
        (Real.sq_sqrt (div_nonneg (le_max_right _ _) hc_pos.le)).symm ▸
          pow_lt_pow_left₀ hR_ge (Real.sqrt_nonneg _) (by decide)
      have hmul_gt : M₀ < ‖y - xFull‖ ^ 2 * c := (div_lt_iff₀ hc_pos).mp hsq_gt
      have hex_y := irnWeightedObj_sub_irnWeightedSol A b W L h y; dsimp only at hex_y
      have hc_y := hcoerc (y - xFull)
      linarith
  refine ⟨xStar, ⟨hxStar_S, hxStar_min⟩, fun y ⟨hyS, hy_min⟩ ↦ ?_⟩
  have hex := irnWeightedObj_sub_of_subspace_min A b W L lam hxStar_S hxStar_min hyS
  have hnorm0 : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith [hy_min xStar hxStar_S, hcoerc (y - xStar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- Subspace MM descent sequence predicate: each iterate does not increase $T_{k+1}$ vs $x_k$. -/
def IsIRNSubspaceDescentSeq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (lam p tau : ℝ) (x : ℕ → EuclideanSpace ℝ n) : Prop :=
  ∀ k : ℕ,
    irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam (x (k + 1)) ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam (x k)

/-- Definitional unfolding of `IsIRNSubspaceDescentSeq`. -/
theorem isIRNSubspaceDescentSeq_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (lam p tau : ℝ) (x : ℕ → EuclideanSpace ℝ n) :
    IsIRNSubspaceDescentSeq A b L lam p tau x ↔ ∀ k : ℕ,
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam (x (k + 1)) ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam (x k) :=
  Iff.rfl

@[simp, grind =] theorem isIRNSubspaceDescentSeq_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {L : Matrix s n ℝ} {lam p tau : ℝ} {x : ℕ → EuclideanSpace ℝ n} :
    IsIRNSubspaceDescentSeq A b L lam p tau x ↔ ∀ k : ℕ,
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam (x (k + 1)) ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam (x k) :=
  Iff.rfl

/-- Subspace minimization over $x_k + U_k$ yields `IsIRNSubspaceDescentSeq`. -/
theorem isIRNSubspaceDescentSeq_of_subspace_min (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (lam p tau : ℝ) {x : ℕ → EuclideanSpace ℝ n}
    (U : ℕ → Submodule ℝ (EuclideanSpace ℝ n))
    (hmin : ∀ k : ℕ, ∀ h ∈ U k,
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam (x (k + 1)) ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam (x k + h)) :
    IsIRNSubspaceDescentSeq A b L lam p tau x := fun k ↦ by
  simpa only [add_zero] using hmin k 0 (U k).zero_mem

/-- **Sharp monotonicity of the true smoothed Tikhonov objective.** -/
theorem irnTrueSmoothedObj_nonneg_and_le_of_descent (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) {lam p tau : ℝ}
    (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    {x : ℕ → EuclideanSpace ℝ n} (hdesc : IsIRNSubspaceDescentSeq A b L lam p tau x) (k : ℕ) :
    0 ≤ irnTrueSmoothedObj A b L lam p tau (x (k + 1)) ∧
      irnTrueSmoothedObj A b L lam p tau (x (k + 1)) ≤ irnTrueSmoothedObj A b L lam p tau (x k) :=
  ⟨irnTrueSmoothedObj_nonneg A b L hlam hp0.le tau (x (k + 1)),
    irnTrueSmoothedObj_le_of_irnWeightedObj_le A b L hlam hp0 hp2 htau (hdesc k)⟩

/-- `Antitone` formulation of smoothed objective descent along any `IsIRNSubspaceDescentSeq`. -/
theorem antitone_irnTrueSmoothedObj_of_descent (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) {lam p tau : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p ≤ 2)
    (htau : tau ≠ 0) {x : ℕ → EuclideanSpace ℝ n}
    (hdesc : IsIRNSubspaceDescentSeq A b L lam p tau x) :
    Antitone (fun k : ℕ ↦ irnTrueSmoothedObj A b L lam p tau (x k)) :=
  antitone_nat_of_succ_le fun k ↦
    (irnTrueSmoothedObj_nonneg_and_le_of_descent A b L hlam hp0 hp2 htau hdesc k).2

/-- **Objective convergence and vanishing successive objective differences** along any
`IsIRNSubspaceDescentSeq` ($0 \le \lambda$, $0 < p \le 2$, $\tau \ne 0$). -/
theorem exists_tendsto_irnTrueSmoothedObj_of_descent (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) {lam p tau : ℝ}
    (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    {x : ℕ → EuclideanSpace ℝ n} (hdesc : IsIRNSubspaceDescentSeq A b L lam p tau x) :
    ∃ J_inf ≥ 0,
      Tendsto (fun k : ℕ ↦ irnTrueSmoothedObj A b L lam p tau (x k)) atTop (nhds J_inf) ∧
      Tendsto (fun k : ℕ ↦ irnTrueSmoothedObj A b L lam p tau (x k) -
        irnTrueSmoothedObj A b L lam p tau (x (k + 1))) atTop (nhds 0) := by
  let J : ℕ → ℝ := fun k ↦ irnTrueSmoothedObj A b L lam p tau (x k)
  have hanti : Antitone J := antitone_irnTrueSmoothedObj_of_descent A b L hlam hp0 hp2 htau hdesc
  have hbdd : BddBelow (range J) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact irnTrueSmoothedObj_nonneg A b L hlam hp0.le tau (x k)⟩
  have hlim : Tendsto J atTop (nhds (⨅ k, J k)) := tendsto_atTop_ciInf hanti hbdd
  refine ⟨⨅ k, J k, le_ciInf fun k ↦ irnTrueSmoothedObj_nonneg A b L hlam hp0.le tau (x k),
    hlim, ?_⟩
  simpa only [sub_self] using hlim.sub ((tendsto_add_atTop_iff_nat 1).mpr hlim)

/-- **Uniform norm boundedness under arbitrary restarts when $\lambda > 0$.** -/
theorem exists_norm_le_of_isIRNSubspaceDescentSeq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) {lam p tau : ℝ} (hlam : 0 < lam) (hp0 : 0 < p) (hp2 : p ≤ 2)
    (htau : tau ≠ 0) (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    {x : ℕ → EuclideanSpace ℝ n} (hdesc : IsIRNSubspaceDescentSeq A b L lam p tau x) :
    ∃ C ≥ 0, ∀ k : ℕ, ‖x k‖ ≤ C := by
  by_cases hn : IsEmpty n
  · exact ⟨0, le_rfl, fun k ↦ by rw [Subsingleton.elim (x k) 0, norm_zero]⟩
  · rw [not_isEmpty_iff] at hn
    let M₀ : ℝ := irnTrueSmoothedObj A b L lam p tau (x 0)
    have hanti := antitone_irnTrueSmoothedObj_of_descent A b L hlam.le hp0 hp2 htau hdesc
    have hlp_le : ∀ k : ℕ, lpRegObjective A b L (lam * (2 / p)) p (x k) ≤ M₀ := fun k ↦
      (lpRegObjective_le_irnTrueSmoothedObj A b L hlam.le hp0 tau (x k)).trans
        (hanti (Nat.zero_le k))
    have hcoerc := tendsto_lpRegObjective_cocompact_atTop A b L
      (by positivity : 0 < lam * (2 / p)) hp0 hker
    obtain ⟨K, hK_compact, hK_compl⟩ :=
      Filter.mem_cocompact.mp (Filter.tendsto_atTop.mp hcoerc (M₀ + 1))
    obtain ⟨R, hKR⟩ := hK_compact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ n)
    refine ⟨max R 0, le_max_right R 0, fun k ↦ ?_⟩
    have hxk_K : x k ∈ K := by
      by_contra hnotK
      have hge : M₀ + 1 ≤ lpRegObjective A b L (lam * (2 / p)) p (x k) := hK_compl hnotK
      linarith [hlp_le k]
    exact (by simpa [mem_closedBall, dist_zero_right] using hKR hxk_K : ‖x k‖ ≤ R).trans
      (le_max_left R 0)

/-- **Bolzano–Weierstrass convergent subsequence under arbitrary restarts for $\lambda > 0$.** -/
theorem exists_subseq_tendsto_of_isIRNSubspaceDescentSeq (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) {lam p tau : ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    {x : ℕ → EuclideanSpace ℝ n} (hdesc : IsIRNSubspaceDescentSeq A b L lam p tau x) :
    ∃ x_inf : EuclideanSpace ℝ n, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds x_inf) := by
  obtain ⟨C, _, hC⟩ :=
    exists_norm_le_of_isIRNSubspaceDescentSeq A b L hlam hp0 hp2 htau hker hdesc
  have hmem : ∀ k : ℕ, x k ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) C := fun k ↦ by
    simpa [mem_closedBall, dist_zero_right] using hC k
  obtain ⟨x_inf, _, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  exact ⟨x_inf, φ, hφ_mono, hφ_lim⟩

/-- **Unrestarted nested-subspace step-difference convergence ($\|x_{k+1} - x_k\|_2 \to 0$).** -/
theorem tendsto_norm_sub_succ_of_nested_subspace_min (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) {lam p tau : ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    {S : ℕ → Submodule ℝ (EuclideanSpace ℝ n)} (hS_mono : Monotone S)
    {x : ℕ → EuclideanSpace ℝ n} (hx0 : x 0 ∈ S 0) (hx_mem : ∀ k : ℕ, x (k + 1) ∈ S (k + 1))
    (hx_min : ∀ k : ℕ, ∀ y ∈ S (k + 1),
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam (x (k + 1)) ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam y) :
    Tendsto (fun k : ℕ ↦ ‖x (k + 1) - x k‖) atTop (nhds 0) := by
  have hx_in_S : ∀ k : ℕ, x k ∈ S k | 0 => hx0 | k + 1 => hx_mem k
  have hxk_in_succ : ∀ k : ℕ, x k ∈ S (k + 1) := fun k ↦ hS_mono (Nat.le_succ k) (hx_in_S k)
  have hdesc : IsIRNSubspaceDescentSeq A b L lam p tau x := fun k ↦ hx_min k (x k) (hxk_in_succ k)
  obtain ⟨_, _, _, hJ_diff⟩ :=
    exists_tendsto_irnTrueSmoothedObj_of_descent A b L hlam.le hp0 hp2 htau hdesc
  obtain ⟨C, _, hC⟩ :=
    exists_norm_le_of_isIRNSubspaceDescentSeq A b L hlam hp0 hp2 htau hker hdesc
  let Lclm := L.toEuclideanLin.toContinuousLinearMap
  let B_sq : ℝ := (‖Lclm‖ * C) ^ 2 + tau ^ 2
  have hB_pos : 0 < B_sq := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau)
  let w_min_sq : ℝ := B_sq ^ ((p - 2) / 2)
  have hw_le : ∀ (k : ℕ) (i : s),
      w_min_sq ≤ irnSmoothWeightEntry p tau (L.toEuclideanLin (x k) i) ^ 2 := fun k i ↦ by
    rw [irnSmoothWeightEntry_sq p htau]
    set a_ki := (L.toEuclideanLin (x k) i) ^ 2 + tau ^ 2
    have ha_pos : 0 < a_ki := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau)
    have hcoord_le : |L.toEuclideanLin (x k) i| ≤ ‖Lclm‖ * C :=
      (Real.norm_eq_abs _).symm.trans_le <|
        (PiLp.norm_apply_le (L.toEuclideanLin (x k)) i).trans <|
          (Lclm.le_opNorm (x k)).trans (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _))
    have hsq_le : (L.toEuclideanLin (x k) i) ^ 2 ≤ (‖Lclm‖ * C) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcoord_le 2
    have ha_inv : a_ki ^ ((p - 2) / 2) = (a_ki ^ ((2 - p) / 2))⁻¹ := by
      rw [(by ring : (p - 2) / 2 = -((2 - p) / 2)), Real.rpow_neg ha_pos.le]
    have hB_inv : w_min_sq = (B_sq ^ ((2 - p) / 2))⁻¹ := by
      dsimp [w_min_sq]; rw [(by ring : (p - 2) / 2 = -((2 - p) / 2)), Real.rpow_neg hB_pos.le]
    rw [hB_inv, ha_inv]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _)
      (Real.rpow_le_rpow ha_pos.le (add_le_add hsq_le le_rfl) (by linarith))
  have hker1 : LinearMap.ker A.toEuclideanLin ⊓
      LinearMap.ker ((1 : Matrix s s ℝ) * L).toEuclideanLin = ⊥ := by simpa [Matrix.one_mul]
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_mul_norm_sq_le_quad A (1 : Matrix s s ℝ) L
    (lam := lam * w_min_sq) (Or.inl ⟨mul_pos hlam (Real.rpow_pos_of_pos hB_pos _), hker1⟩)
  have hstep_sq : ∀ k : ℕ,
      c * ‖x (k + 1) - x k‖ ^ 2 ≤
        irnTrueSmoothedObj A b L lam p tau (x k) -
          irnTrueSmoothedObj A b L lam p tau (x (k + 1)) := fun k ↦ by
    let Wk := irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))
    let d := x (k + 1) - x k
    have hexcess := irnWeightedObj_sub_of_subspace_min A b Wk L lam
      (hx_mem k) (hx_min k) (hxk_in_succ k)
    rw [(by dsimp [d]; abel : x k - x (k + 1) = -d), map_neg, map_neg, norm_neg,
      norm_neg] at hexcess
    have h1 := irnTrueSmoothedObj_le_irnTrueMajorantObj A b L hlam.le hp0 hp2 htau (x k) (x (k + 1))
    have h2 := irnTrueMajorantObj_self A b L lam p tau (x k)
    have h3 := irnTrueMajorantObj_eq_irnWeightedObj_add_const A b L lam p tau (x k) (x k)
    have h4 := irnTrueMajorantObj_eq_irnWeightedObj_add_const A b L lam p tau (x k) (x (k + 1))
    dsimp only at h3 h4
    have hWL_ge : w_min_sq * ‖((1 : Matrix s s ℝ) * L).toEuclideanLin d‖ ^ 2 ≤
        ‖(Wk * L).toEuclideanLin d‖ ^ 2 := by
      rw [Matrix.one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcomp_i : (Wk * L).toEuclideanLin d i =
          irnSmoothWeightEntry p tau (L.toEuclideanLin (x k) i) * (L.toEuclideanLin d i) := by
        change ((Wk * L) *ᵥ d.ofLp) i = _; rw [← Matrix.mulVec_mulVec]; dsimp [Wk]
        rw [irnSmoothWeightMatrix_def, Matrix.mulVec_diagonal]; rfl
      rw [hcomp_i, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (hw_le k i) (sq_nonneg _)
    nlinarith [hcoerc d, mul_le_mul_of_nonneg_left hWL_ge hlam.le]
  have hsq_lim : Tendsto (fun k : ℕ ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [zero_div] using hJ_diff.div_const c) (fun k ↦ sq_nonneg _)
      (fun k ↦ (le_div_iff₀ hc_pos).mpr (mul_comm c _ ▸ hstep_sq k))
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim

omit [Fintype m] [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s] in
/-- **Finite-dimensional ascending submodule chain stabilization.** -/
theorem iSup_eq_top_iff_exists_eq_top [Finite n]
    {S : ℕ → Submodule ℝ (EuclideanSpace ℝ n)} (hS_mono : Monotone S) :
    (⨆ k : ℕ, S k) = ⊤ ↔ ∃ K : ℕ, S K = ⊤ := by
  classical
  let _ := Fintype.ofFinite n
  refine ⟨fun htop ↦ ?_, fun ⟨K, hK⟩ ↦ top_unique (hK ▸ le_iSup S K)⟩
  have hbasis_mem : ∀ j : n, ∃ k : ℕ, EuclideanSpace.single j (1 : ℝ) ∈ S k := fun j ↦
    (Submodule.mem_iSup_of_directed S hS_mono.directed_le).mp (htop ▸ Submodule.mem_top)
  choose k_of hk_of using hbasis_mem
  let K : ℕ := Finset.univ.sup k_of
  refine ⟨K, eq_top_iff.mpr fun v _ ↦ ?_⟩
  have hv_sum : v = ∑ j : n, v j • EuclideanSpace.single j (1 : ℝ) := by
    apply WithLp.ofLp_injective 2; ext i
    change v.ofLp i = (WithLp.linearEquiv 2 ℝ (n → ℝ)
      (∑ j : n, v j • EuclideanSpace.single j (1 : ℝ))) i
    rw [map_sum, Finset.sum_apply]; simp [EuclideanSpace.single, Pi.single_apply]
  rw [hv_sum]
  exact (S K).sum_mem fun j _ ↦
    (S K).smul_mem (v j) (hS_mono (Finset.le_sup (Finset.mem_univ j)) (hk_of j))

/-- **Stationary / MM fixed-point characterization of the global minimizer of
`irnTrueSmoothedObj`.** -/
theorem isMin_irnTrueSmoothedObj_iff_isMin_irnWeightedObj
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p tau : ℝ} (hlam : 0 < lam) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    (xStar : EuclideanSpace ℝ n) :
    (∀ z : EuclideanSpace ℝ n,
      irnTrueSmoothedObj A b L lam p tau xStar ≤ irnTrueSmoothedObj A b L lam p tau z) ↔
    (∀ z : EuclideanSpace ℝ n,
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin xStar)) L lam xStar ≤
        irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin xStar)) L lam z) := by
  have hp0 : 0 < p := by linarith
  constructor
  · intro hmin z
    rw [← irnTrueMajorantObj_le_iff_irnWeightedObj_le A b L lam p tau xStar xStar z,
      irnTrueMajorantObj_self]
    exact (hmin z).trans
      (irnTrueSmoothedObj_le_irnTrueMajorantObj A b L hlam.le hp0 hp2 htau xStar z)
  · intro hmin_w z
    have hmin_maj : ∀ y : EuclideanSpace ℝ n,
        irnTrueMajorantObj A b L lam p tau xStar xStar ≤
          irnTrueMajorantObj A b L lam p tau xStar y := fun y ↦
      (irnTrueMajorantObj_le_iff_irnWeightedObj_le A b L lam p tau xStar xStar y).mpr (hmin_w y)
    let D : EuclideanSpace ℝ n → ℝ := fun y ↦
      irnTrueMajorantObj A b L lam p tau xStar y - irnTrueSmoothedObj A b L lam p tau y
    have hD_zero : D xStar = 0 := by simp [D]
    have hconv_J := (strictConvexOn_irnTrueSmoothedObj A b L hp1 htau hlam hker).convexOn
    have hγ' := ((hasDerivAt_id' (0 : ℝ)).smul_const (z - xStar)).const_add xStar
    rw [one_smul] at hγ'
    have hx0 : xStar = xStar + (0 : ℝ) • (z - xStar) := by simp
    have h1 := (hasFDerivAt_irnSmoothMajorant L p tau xStar xStar).comp_hasDerivAt_of_eq
      (0 : ℝ) hγ' hx0
    have h2 := (hasFDerivAt_irnSmoothFunctional L hp0.ne' htau xStar).comp_hasDerivAt_of_eq
      (0 : ℝ) hγ' hx0
    have hsub_d := (h1.sub h2).const_mul (2 * lam)
    rw [sub_self, mul_zero] at hsub_d
    have hline_deriv := hsub_d.congr_of_eventuallyEq
      (f₁ := fun t : ℝ ↦ D (xStar + t • (z - xStar)))
      (Eventually.of_forall fun t ↦ by
        change D (xStar + t • (z - xStar)) = (2 * lam) *
          (irnSmoothMajorant L p tau xStar (xStar + t • (z - xStar)) -
            irnSmoothFunctional L p tau (xStar + t • (z - xStar)))
        dsimp only [D]; rw [irnTrueMajorantObj_eq_add_two_irnSmoothMajorant,
          irnTrueSmoothedObj_eq_add_two_irnSmoothFunctional]; ring)
    have hslope_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (D (xStar + t • (z - xStar)) - D xStar))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hsub_ioi : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (ht : (0 : ℝ) < _) ↦ ne_of_gt ht
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hline_deriv).mono_left (nhdsWithin_mono 0 hsub_ioi)
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        irnTrueSmoothedObj A b L lam p tau xStar - irnTrueSmoothedObj A b L lam p tau z ≤
          t⁻¹ * (D (xStar + t • (z - xStar)) - D xStar) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
        with t (ht0 : 0 < t) (ht1 : t < 1)
      have hconv_step := hconv_J.2 (mem_univ xStar) (mem_univ z)
        (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
      simp only [smul_eq_mul] at hconv_step
      rw [(by rw [sub_smul, one_smul, smul_sub]; abel :
        (1 - t) • xStar + t • z = xStar + t • (z - xStar))] at hconv_step
      have hmaj_step := hmin_maj (xStar + t • (z - xStar))
      rw [irnTrueMajorantObj_self] at hmaj_step
      rw [← div_eq_inv_mul, le_div_iff₀ ht0, mul_comm, hD_zero, sub_zero]
      dsimp [D]; linarith
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hslope_lim hev]

/-- **Normal-equations equivalence for the global minimizer of `irnTrueSmoothedObj`.** -/
theorem isMin_irnTrueSmoothedObj_iff_normal_eq [DecidableEq m]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p tau : ℝ} (hlam : 0 < lam) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    (xStar : EuclideanSpace ℝ n) :
    (∀ z : EuclideanSpace ℝ n,
      irnTrueSmoothedObj A b L lam p tau xStar ≤ irnTrueSmoothedObj A b L lam p tau z) ↔
    (irnWeightedGram A (irnSmoothWeightMatrix p tau (L.toEuclideanLin xStar)) L lam).toEuclideanLin
        xStar = Aᵀ.toEuclideanLin b := by
  have hkerW := (ker_inf_irnSmoothWeightMatrix_mul_eq_bot_iff A L p htau
    (L.toEuclideanLin xStar)).mpr hker
  rw [isMin_irnTrueSmoothedObj_iff_isMin_irnWeightedObj A b L hlam hp1 hp2 htau hker xStar,
    isMin_irnWeightedObj_iff A b _ L (Or.inl ⟨hlam, hkerW⟩) xStar,
    normal_eq_irnWeightedGram_iff A b _ L (Or.inl ⟨hlam, hkerW⟩) xStar]

/-- **Exact IRN fixed-point equivalence for the global minimizer of `irnTrueSmoothedObj`.** -/
theorem isMin_irnTrueSmoothedObj_iff_irnExactStep_eq [DecidableEq m]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p tau : ℝ} (hlam : 0 < lam) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    (xStar : EuclideanSpace ℝ n) :
    (∀ z : EuclideanSpace ℝ n,
      irnTrueSmoothedObj A b L lam p tau xStar ≤ irnTrueSmoothedObj A b L lam p tau z) ↔
    irnExactStep A b L lam p tau xStar = xStar := by
  have hkerW := (ker_inf_irnSmoothWeightMatrix_mul_eq_bot_iff A L p htau
    (L.toEuclideanLin xStar)).mpr hker
  rw [isMin_irnTrueSmoothedObj_iff_isMin_irnWeightedObj A b L hlam hp1 hp2 htau hker xStar,
    isMin_irnWeightedObj_iff A b _ L (Or.inl ⟨hlam, hkerW⟩) xStar, irnExactStep_def, eq_comm]

/-- **Full-space convergence of unrestarted nested-subspace IRN iterations to the unique global
minimizer of `irnTrueSmoothedObj`.** -/
theorem tendsto_irnTrueSmoothedObj_minimizer_of_nested_subspace_min
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p tau : ℝ} (hlam : 0 < lam) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    {S : ℕ → Submodule ℝ (EuclideanSpace ℝ n)} (hS_mono : Monotone S)
    (hS_top : (⨆ k : ℕ, S k) = ⊤) {x : ℕ → EuclideanSpace ℝ n} (hx0 : x 0 ∈ S 0)
    (hx_mem : ∀ k : ℕ, x (k + 1) ∈ S (k + 1))
    (hx_min : ∀ k : ℕ, ∀ y ∈ S (k + 1),
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam (x (k + 1)) ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x k))) L lam y) :
    ∃! xStar : EuclideanSpace ℝ n,
      (∀ z : EuclideanSpace ℝ n,
        irnTrueSmoothedObj A b L lam p tau xStar ≤ irnTrueSmoothedObj A b L lam p tau z) ∧
      Tendsto x atTop (nhds xStar) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨xStar, hxStar_min, hxStar_uniq⟩ :=
    existsUnique_isMin_irnTrueSmoothedObj A b L hp1 htau hlam hker
  refine ⟨xStar, ⟨hxStar_min, ?_⟩, fun y hy ↦ hxStar_uniq y hy.1⟩
  have hstep_zero := tendsto_norm_sub_succ_of_nested_subspace_min A b L hlam hp0 hp2 htau hker
    hS_mono hx0 hx_mem hx_min
  have hx_in_S : ∀ k : ℕ, x k ∈ S k | 0 => hx0 | k + 1 => hx_mem k
  have hdesc : IsIRNSubspaceDescentSeq A b L lam p tau x := fun k ↦
    hx_min k (x k) (hS_mono (Nat.le_succ k) (hx_in_S k))
  obtain ⟨C, _, hC⟩ :=
    exists_norm_le_of_isIRNSubspaceDescentSeq A b L hlam hp0 hp2 htau hker hdesc
  obtain ⟨K, hSK⟩ := (iSup_eq_top_iff_exists_eq_top hS_mono).mp hS_top
  let F : EuclideanSpace ℝ n × EuclideanSpace ℝ n → ℝ := fun p_xy ↦
    irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin p_xy.1)) L lam p_xy.2
  have hF_cont : Continuous F := by
    have hF_eq : F = fun p_xy : EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦
        ‖A.toEuclideanLin p_xy.2 - b‖ ^ 2 +
          lam * ∑ i : s, ((L.toEuclideanLin p_xy.1).ofLp i ^ 2 + tau ^ 2) ^ ((p - 2) / 2) *
            (L.toEuclideanLin p_xy.2).ofLp i ^ 2 := by
      ext ⟨u, v⟩; dsimp only [F]
      let Wu := irnSmoothWeightMatrix p tau (L.toEuclideanLin u)
      rw [irnWeightedObj_def, EuclideanSpace.norm_sq_eq ((Wu * L).toEuclideanLin v)]
      have hsum_eq : (∑ i : s, ‖((Wu * L).toEuclideanLin v).ofLp i‖ ^ 2) =
          ∑ i : s, ((L.toEuclideanLin u).ofLp i ^ 2 + tau ^ 2) ^ ((p - 2) / 2) *
            (L.toEuclideanLin v).ofLp i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hcomp_i : ((Wu * L).toEuclideanLin v).ofLp i =
              irnSmoothWeightEntry p tau ((L.toEuclideanLin u).ofLp i) *
                ((L.toEuclideanLin v).ofLp i) := by
            change ((Wu * L) *ᵥ v.ofLp) i = _; dsimp [Wu]
            rw [← Matrix.mulVec_mulVec, irnSmoothWeightMatrix_def, Matrix.mulVec_diagonal]; rfl
          rw [hcomp_i, Real.norm_eq_abs, sq_abs, mul_pow, irnSmoothWeightEntry_sq p htau]
      rw [hsum_eq]
    rw [hF_eq]
    have hterm_cont : ∀ i : s, Continuous (fun p_xy : EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦
        ((L.toEuclideanLin p_xy.1).ofLp i ^ 2 + tau ^ 2) ^ ((p - 2) / 2) *
          (L.toEuclideanLin p_xy.2).ofLp i ^ 2) := fun i ↦ by
      have hpr := PiLp.continuous_apply (p := 2) (β := fun _ : s ↦ ℝ) i
      have hl1 : Continuous fun p_xy : EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦
          (L.toEuclideanLin p_xy.1).ofLp i :=
        hpr.comp (L.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst)
      have hl2 : Continuous fun p_xy : EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦
          (L.toEuclideanLin p_xy.2).ofLp i :=
        hpr.comp (L.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd)
      exact (((hl1.pow 2).add continuous_const).rpow_const fun _ ↦
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau)).ne').mul
          (hl2.pow 2)
    fun_prop
  have hsubseq_eq : ∀ (x_inf : EuclideanSpace ℝ n) (φ : ℕ → ℕ),
      StrictMono φ → Tendsto (x ∘ φ) atTop (nhds x_inf) → x_inf = xStar := by
    intro x_inf φ hφ_mono hφ_lim
    have hsub_zero : Tendsto (fun j ↦ x (φ j + 1) - x (φ j)) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hstep_zero.comp hφ_mono.tendsto_atTop)
    have hφ_succ_lim : Tendsto (fun j ↦ x (φ j + 1)) atTop (nhds x_inf) := by
      simpa only [Function.comp_def, add_sub_cancel, add_zero] using hφ_lim.add hsub_zero
    have hw_min : ∀ z : EuclideanSpace ℝ n, F (x_inf, x_inf) ≤ F (x_inf, z) := fun z ↦ by
      have hlhs := (hF_cont.tendsto (x_inf, x_inf)).comp (hφ_lim.prodMk_nhds hφ_succ_lim)
      have hrhs := (hF_cont.tendsto (x_inf, z)).comp (hφ_lim.prodMk_nhds tendsto_const_nhds)
      have hev : ∀ᶠ j in atTop, F (x (φ j), x (φ j + 1)) ≤ F (x (φ j), z) := by
        filter_upwards [eventually_ge_atTop K] with j hj
        have htop_j : S (φ j + 1) = ⊤ := top_unique
          (hSK ▸ hS_mono (hj.trans ((hφ_mono.id_le j).trans (Nat.le_succ _))))
        exact hx_min (φ j) z (htop_j ▸ Submodule.mem_top)
      exact le_of_tendsto_of_tendsto hlhs hrhs hev
    exact hxStar_uniq x_inf
      ((isMin_irnTrueSmoothedObj_iff_isMin_irnWeightedObj A b L hlam hp1 hp2 htau hker x_inf).mpr
        hw_min)
  by_contra hnot_conv
  rw [Metric.tendsto_atTop] at hnot_conv; push Not at hnot_conv
  obtain ⟨ε, hε_pos, hfar⟩ := hnot_conv
  choose idx_of hidx_ge hidx_dist using hfar
  let ψ : ℕ → ℕ := Nat.rec (idx_of 0) (fun _ prev ↦ idx_of (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (hidx_ge (ψ m + 1))
  have hψ_dist : ∀ m : ℕ, ε ≤ dist (x (ψ m)) xStar | 0 => hidx_dist 0 | m + 1 => hidx_dist (ψ m + 1)
  have hψ_mem : ∀ m : ℕ, (x ∘ ψ) m ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) C := fun m ↦ by
    simpa [mem_closedBall, dist_zero_right] using hC (ψ m)
  obtain ⟨x_inf, _, θ, hθ_mono, hθ_lim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hψ_mem
  rw [hsubseq_eq x_inf (ψ ∘ θ) (hψ_mono.comp hθ_mono) hθ_lim] at hθ_lim
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_iff_dist_tendsto_zero.mp hθ_lim) (Eventually.of_forall fun m ↦ hψ_dist (θ m))]

omit [Fintype m] [DecidableEq n] [Fintype s] [DecidableEq s] in
/-- **Dimension bound on Flexible Arnoldi iterations** ($k < \mathrm{Fintype.card}\;n$). -/
theorem isFlexibleArnoldi_lt_card {k : ℕ}
    {A : Matrix n n ℝ} {Z : Matrix n (Fin k) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ} (hFA : A.IsFlexibleArnoldi Z V H) :
    k < Fintype.card n := by
  have hcard := (Matrix.isFlexibleArnoldi_iff.mp hFA).1.card_le
  simp only [Fintype.card_fin] at hcard; exact Nat.lt_of_succ_le hcard

end SubspaceMMTheory

/-! ### 4. Compiling counterexamples on genuine carriers (Section 5 errata) -/

section Counterexamples

private lemma sq_rpow_neg_half {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (((1 : ℝ) - 2) / 2) = r⁻¹ := by
  calc (r ^ 2) ^ (((1 : ℝ) - 2) / 2)
      = (r ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) := by rw [Real.rpow_two]; norm_num
    _ = r ^ ((2 : ℝ) * (-1 / 2)) := (Real.rpow_mul hr.le _ _).symm
    _ = r ^ (-1 : ℝ) := by norm_num
    _ = r⁻¹ := Real.rpow_neg_one r

/-- **Counterexample 1 (Literal $T(x)$ increases along valid Flexible Arnoldi subspace-MM steps).**
On `Fin 3`, there exist an orthogonal matrix $A$, $L = I_3$, $b \in \mathbb{R}^3$, $p = 1$,
$\tau = 3/10$, and $\lambda = 13/20 > 0$ where consecutive subspace-MM steps strictly decrease
`irnTrueSmoothedObj` while strictly increasing `irnLiteralT` by $106 / 15125 > 0$. -/
theorem exists_irnLiteralT_increase_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b x₁ x₂ : EuclideanSpace ℝ (Fin 3)),
      let L : Matrix (Fin 3) (Fin 3) ℝ := 1
      let lam : ℝ := 13 / 20
      let p : ℝ := 1
      let tau : ℝ := 3 / 10
      let S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
        Submodule.span ℝ {EuclideanSpace.single 0 1}
      let S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
        Submodule.span ℝ {EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}
      let W₂ : Matrix (Fin 3) (Fin 3) ℝ := irnSmoothWeightMatrix p tau (L.toEuclideanLin x₁)
      Aᵀ * A = 1 ∧ LinearMap.ker A.toEuclideanLin = ⊥ ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), LinearMap.ker A.toEuclideanLin ⊓
        LinearMap.ker ((irnSmoothWeightMatrix p tau (L.toEuclideanLin x) * L).toEuclideanLin) = ⊥) ∧
      x₁ ∈ S₁ ∧ (∀ y ∈ S₁, irnWeightedObj A b 1 L lam x₁ ≤ irnWeightedObj A b 1 L lam y) ∧
      x₂ ∈ S₂ ∧ (∀ y ∈ S₂, irnWeightedObj A b W₂ L lam x₂ ≤ irnWeightedObj A b W₂ L lam y) ∧
      irnTrueSmoothedObj A b L lam p tau x₂ < irnTrueSmoothedObj A b L lam p tau x₁ ∧
      irnLiteralT A b L lam p tau x₂ - irnLiteralT A b L lam p tau x₁ = 106 / 15125 ∧
      irnLiteralT A b L lam p tau x₁ < irnLiteralT A b L lam p tau x₂ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![4 / 5, 0, 3 / 5], ![3 / 5, 0, -4 / 5], ![0, 1, 0]]
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![21 / 20, 0, 0]
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![28 / 55, 0, 0]
  let x₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 / 5, 0, 0]
  let L : Matrix (Fin 3) (Fin 3) ℝ := 1
  let lam : ℝ := 13 / 20; let p : ℝ := 1; let tau : ℝ := 3 / 10
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e₀}
  let S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e₀, e₁}
  have hAtA : Aᵀ * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hkerA : LinearMap.ker A.toEuclideanLin = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have h0 : (Aᵀ * A).toEuclideanLin x = 0 := by
      calc (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin (A.toEuclideanLin x) := by
            simp [Matrix.toEuclideanLin]
        _ = 0 := by rw [hx, map_zero]
    simpa [hAtA, Matrix.toEuclideanLin] using h0
  have hres_eval : ∀ y : EuclideanSpace ℝ (Fin 3), y.ofLp 2 = 0 → ‖A.toEuclideanLin y - b‖ ^ 2 =
      (y.ofLp 0) ^ 2 - (42 / 25) * y.ofLp 0 + (21 / 20) ^ 2 + (y.ofLp 1) ^ 2 := by
    intro y hy2; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hc0 : (A.toEuclideanLin y - b) 0 = (4 / 5) * y.ofLp 0 - 21 / 20 := by
      change (A *ᵥ y.ofLp) 0 - b.ofLp 0 = _
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hy2]
    have hc1 : (A.toEuclideanLin y - b) 1 = (3 / 5) * y.ofLp 0 := by
      change (A *ᵥ y.ofLp) 1 - b.ofLp 1 = _
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hy2]
    have hc2 : (A.toEuclideanLin y - b) 2 = y.ofLp 1 := by
      change (A *ᵥ y.ofLp) 2 - b.ofLp 2 = _
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hc0, hc1, hc2, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      sq_abs]; ring
  have hx₁_eq : x₁ = (28 / 55 : ℝ) • e₀ := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [x₁, e₀, EuclideanSpace.single]
  have hx₁_mem : x₁ ∈ S₁ := hx₁_eq ▸ S₁.smul_mem _ (Submodule.subset_span rfl)
  have hx₂_eq : x₂ = (2 / 5 : ℝ) • e₀ := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [x₂, e₀, EuclideanSpace.single]
  have hx₂_mem : x₂ ∈ S₂ := hx₂_eq ▸ S₂.smul_mem _ (Submodule.subset_span (Or.inl rfl))
  have hS₁_coords : ∀ y ∈ S₁, y.ofLp 1 = 0 ∧ y.ofLp 2 = 0 := by
    intro y hy; rcases Submodule.mem_span_singleton.mp hy with ⟨t, rfl⟩
    simp [e₀, EuclideanSpace.single]
  have hS₂_coord2 : ∀ y ∈ S₂, y.ofLp 2 = 0 := by
    intro y hy; rcases Submodule.mem_span_pair.mp hy with ⟨a, c, rfl⟩
    simp [e₀, e₁, EuclideanSpace.single]
  have hx₁_min : ∀ y ∈ S₁, irnWeightedObj A b 1 L lam x₁ ≤ irnWeightedObj A b 1 L lam y := by
    intro y hy; obtain ⟨hy1, hy2⟩ := hS₁_coords y hy
    have hnorm0 : ∀ z : EuclideanSpace ℝ (Fin 3), z.ofLp 1 = 0 → z.ofLp 2 = 0 →
        ‖((1 : Matrix (Fin 3) (Fin 3) ℝ) * L).toEuclideanLin z‖ ^ 2 = (z.ofLp 0) ^ 2 :=
      fun z h1 h2 ↦ by
        simp only [L, Matrix.one_mul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
          LinearMap.id_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
          sq_abs, h1, h2]; ring
    rw [irnWeightedObj_def, irnWeightedObj_def, hres_eval x₁ rfl, hres_eval y hy2,
      hnorm0 x₁ rfl rfl, hnorm0 y hy1 hy2, hy1]
    dsimp [x₁, lam]; nlinarith [sq_nonneg (y.ofLp 0 - 28 / 55)]
  have htau_ne : tau ≠ 0 := by dsimp [tau]; norm_num
  have hw2_0 : irnSmoothWeightEntry p tau (L.toEuclideanLin x₁ 0) ^ 2 = 22 / 13 := by
    rw [irnSmoothWeightEntry_sq p htau_ne,
      (by simp [L, x₁, Matrix.toEuclideanLin] : L.toEuclideanLin x₁ 0 = 28 / 55),
      (by dsimp [tau]; norm_num : (28 / 55 : ℝ) ^ 2 + tau ^ 2 = (13 / 22 : ℝ) ^ 2)]
    dsimp [p]; rw [sq_rpow_neg_half (by norm_num : (0 : ℝ) < 13 / 22)]; norm_num
  have hw2_zero : irnSmoothWeightEntry p tau 0 ^ 2 = 10 / 3 := by
    rw [irnSmoothWeightEntry_sq p htau_ne,
      (by dsimp [tau]; norm_num : (0 : ℝ) ^ 2 + tau ^ 2 = (3 / 10 : ℝ) ^ 2)]
    dsimp [p]; rw [sq_rpow_neg_half (by norm_num : (0 : ℝ) < 3 / 10)]; norm_num
  let W₂ := irnSmoothWeightMatrix p tau (L.toEuclideanLin x₁)
  have hx₂_min : ∀ y ∈ S₂, irnWeightedObj A b W₂ L lam x₂ ≤ irnWeightedObj A b W₂ L lam y := by
    intro y hy; have hy2 := hS₂_coord2 y hy
    have hW2_eval : ∀ z : EuclideanSpace ℝ (Fin 3), z.ofLp 2 = 0 →
        ‖(W₂ * L).toEuclideanLin z‖ ^ 2 =
          (22 / 13) * (z.ofLp 0) ^ 2 + (10 / 3) * (z.ofLp 1) ^ 2 := by
      intro z hz2; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hx1_1' : x₁.ofLp 1 = 0 := rfl
      have h0 : (W₂ * L).toEuclideanLin z 0 =
          irnSmoothWeightEntry p tau (L.toEuclideanLin x₁ 0) * z.ofLp 0 := by
        simp [W₂, L, irnSmoothWeightMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      have h1 : (W₂ * L).toEuclideanLin z 1 = irnSmoothWeightEntry p tau 0 * z.ofLp 1 := by
        simp [W₂, L, hx1_1', irnSmoothWeightMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      have h2 : (W₂ * L).toEuclideanLin z 2 = 0 := by
        simp [W₂, L, hz2, irnSmoothWeightMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      rw [h0, h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, sq_abs, mul_pow, mul_pow, hw2_0, hw2_zero]; ring
    rw [irnWeightedObj_def, irnWeightedObj_def, hres_eval x₂ rfl, hres_eval y hy2,
      hW2_eval x₂ rfl, hW2_eval y hy2]
    dsimp [x₂, lam]; nlinarith [sq_nonneg (y.ofLp 0 - 2 / 5), sq_nonneg (y.ofLp 1)]
  have hJ_lt : irnTrueSmoothedObj A b L lam p tau x₂ < irnTrueSmoothedObj A b L lam p tau x₁ := by
    have hsqrt_rpow : ∀ {r : ℝ}, 0 < r → (r ^ 2) ^ (p / 2) = r := fun {r} hr ↦ by
      dsimp [p]
      calc (r ^ 2) ^ ((1 : ℝ) / 2) = (r ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_two]
        _ = r ^ ((2 : ℝ) * (1 / 2)) := (Real.rpow_mul hr.le _ _).symm
        _ = r := by norm_num
    rw [irnTrueSmoothedObj_def, irnTrueSmoothedObj_def,
      hres_eval x₂ rfl, hres_eval x₁ rfl, Fin.sum_univ_three, Fin.sum_univ_three,
      (by simp [L, Matrix.toEuclideanLin] : L.toEuclideanLin x₁ = x₁),
      (by simp [L, Matrix.toEuclideanLin] : L.toEuclideanLin x₂ = x₂),
      (by dsimp [x₁, tau]; norm_num : (x₁.ofLp 0) ^ 2 + tau ^ 2 = (13 / 22 : ℝ) ^ 2),
      (by dsimp [x₂, tau]; norm_num : (x₂.ofLp 0) ^ 2 + tau ^ 2 = (1 / 2 : ℝ) ^ 2),
      (by dsimp [x₁, tau]; norm_num : (x₁.ofLp 1) ^ 2 + tau ^ 2 = (3 / 10 : ℝ) ^ 2),
      (by dsimp [x₁, tau]; norm_num : (x₁.ofLp 2) ^ 2 + tau ^ 2 = (3 / 10 : ℝ) ^ 2),
      (by dsimp [x₂, tau]; norm_num : (x₂.ofLp 1) ^ 2 + tau ^ 2 = (3 / 10 : ℝ) ^ 2),
      (by dsimp [x₂, tau]; norm_num : (x₂.ofLp 2) ^ 2 + tau ^ 2 = (3 / 10 : ℝ) ^ 2),
      hsqrt_rpow (by norm_num), hsqrt_rpow (by norm_num), hsqrt_rpow (by norm_num)]
    dsimp [x₁, x₂, lam, p]; norm_num
  have hT_eval : ∀ (u : EuclideanSpace ℝ (Fin 3)) {r : ℝ}, 0 < r →
      (u.ofLp 0) ^ 2 + tau ^ 2 = r ^ 2 → u.ofLp 1 = 0 → u.ofLp 2 = 0 →
      irnLiteralT A b L lam p tau u =
        (u.ofLp 0) ^ 2 - (42 / 25) * u.ofLp 0 + (21 / 20) ^ 2 + lam * (r⁻¹ * (u.ofLp 0) ^ 2) := by
    intro u r hr hpyth hu1 hu2
    rw [irnLiteralT_eq_sum A b L lam p htau_ne u, hres_eval u hu2, Fin.sum_univ_three,
      (by simp [L, Matrix.toEuclideanLin] : L.toEuclideanLin u = u), hpyth, hu1, hu2]
    dsimp [p]; rw [sq_rpow_neg_half hr]; ring
  have hT_x1 := hT_eval x₁ (by norm_num : (0 : ℝ) < 13 / 22) (by dsimp [x₁, tau]; norm_num) rfl rfl
  have hT_x2 := hT_eval x₂ (by norm_num : (0 : ℝ) < 1 / 2) (by dsimp [x₂, tau]; norm_num) rfl rfl
  refine ⟨A, b, x₁, x₂, hAtA, hkerA, fun _ ↦ by simp [hkerA],
    hx₁_mem, hx₁_min, hx₂_mem, hx₂_min, hJ_lt, ?_, ?_⟩ <;>
    (rw [hT_x2, hT_x1]; dsimp [x₁, x₂, lam]; norm_num)

/-- **Counterexample 2 (Unique global minimizer and IRN fixed point of `irnTrueSmoothedObj` is not a
minimizer of literal $T(x)$).** -/
theorem exists_irnLiteralT_nonOptimal_at_irnTrueSmoothedObj_min_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b xStar xAlt : EuclideanSpace ℝ (Fin 2)),
      let L : Matrix (Fin 2) (Fin 2) ℝ := 1; let lam : ℝ := 13 / 20
      let p : ℝ := 1; let tau : ℝ := 3 / 10
      LinearMap.ker A.toEuclideanLin = ⊥ ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        irnTrueSmoothedObj A b L lam p tau xStar ≤ irnTrueSmoothedObj A b L lam p tau z) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        (∀ z : EuclideanSpace ℝ (Fin 2),
          irnTrueSmoothedObj A b L lam p tau y ≤ irnTrueSmoothedObj A b L lam p tau z) →
          y = xStar) ∧
      irnExactStep A b L lam p tau xStar = xStar ∧
      irnLiteralT A b L lam p tau xAlt < irnLiteralT A b L lam p tau xStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![23 / 25, 0]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, 0]
  let xAlt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![18 / 25, 0]
  let lam : ℝ := 13 / 20; let p : ℝ := 1; let tau : ℝ := 3 / 10
  have hkerA : LinearMap.ker A.toEuclideanLin = ⊥ := by simp [A, Matrix.toEuclideanLin]
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by simp [hkerA]
  have htau_ne : tau ≠ 0 := by dsimp [tau]; norm_num
  have hlam_pos : 0 < lam := by dsimp [lam]; norm_num
  have hw_star0 : irnSmoothWeightEntry p tau (2 / 5) ^ 2 = 2 := by
    rw [irnSmoothWeightEntry_sq p htau_ne,
      (by dsimp [tau]; norm_num : (2 / 5 : ℝ) ^ 2 + tau ^ 2 = (1 / 2 : ℝ) ^ 2)]
    dsimp [p]; rw [sq_rpow_neg_half (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  let W_star := irnSmoothWeightMatrix p tau (L.toEuclideanLin xStar)
  have hnorm_eq : (irnWeightedGram A W_star L lam).toEuclideanLin xStar = Aᵀ.toEuclideanLin b := by
    have hW_eq : W_star = irnSmoothWeightMatrix p tau xStar := by
      simp [W_star, L, Matrix.toEuclideanLin]
    have hG_eq : irnWeightedGram A W_star L lam = 1 + lam • (Matrix.diagonal fun j : Fin 2 ↦
        irnSmoothWeightEntry p tau (xStar j) * irnSmoothWeightEntry p tau (xStar j)) := by
      dsimp only [A, L]; rw [irnWeightedGram_def, hW_eq, irnSmoothWeightMatrix_def,
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_transpose,
        Matrix.diagonal_mul_diagonal]
    apply WithLp.ofLp_injective 2; ext i
    change ((irnWeightedGram A W_star L lam) *ᵥ xStar.ofLp) i = (Aᵀ *ᵥ b.ofLp) i; dsimp only [A]
    rw [hG_eq, Matrix.transpose_one, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
    change xStar.ofLp i + lam * ((Matrix.diagonal fun j : Fin 2 ↦
      irnSmoothWeightEntry p tau (xStar j) * irnSmoothWeightEntry p tau (xStar j)) *ᵥ
        xStar.ofLp) i = b.ofLp i
    rw [Matrix.mulVec_diagonal]; fin_cases i
    · dsimp [xStar, b, lam]; rw [← sq, hw_star0]; norm_num
    · dsimp [xStar, b, lam]; ring
  have hxStar_min : ∀ z : EuclideanSpace ℝ (Fin 2),
      irnTrueSmoothedObj A b L lam p tau xStar ≤ irnTrueSmoothedObj A b L lam p tau z :=
    (isMin_irnTrueSmoothedObj_iff_normal_eq A b L hlam_pos (by dsimp [p]; norm_num)
      (by dsimp [p]; norm_num) htau_ne hker xStar).mpr hnorm_eq
  have hxStar_fp : irnExactStep A b L lam p tau xStar = xStar :=
    (isMin_irnTrueSmoothedObj_iff_irnExactStep_eq A b L hlam_pos (by dsimp [p]; norm_num)
      (by dsimp [p]; norm_num) htau_ne hker xStar).mp hxStar_min
  obtain ⟨_, _, huniq_min⟩ := existsUnique_isMin_irnTrueSmoothedObj A b L
    (p := p) (by dsimp [p]; norm_num) htau_ne hlam_pos hker
  have hxStar_uniq : ∀ y : EuclideanSpace ℝ (Fin 2),
      (∀ z : EuclideanSpace ℝ (Fin 2),
        irnTrueSmoothedObj A b L lam p tau y ≤ irnTrueSmoothedObj A b L lam p tau z) →
        y = xStar := fun y hy ↦ (huniq_min y hy).trans (huniq_min xStar hxStar_min).symm
  have hT_eval : ∀ (u : EuclideanSpace ℝ (Fin 2)) {r : ℝ}, 0 < r →
      (u.ofLp 0) ^ 2 + tau ^ 2 = r ^ 2 → u.ofLp 1 = 0 → irnLiteralT A b L lam p tau u =
        (u.ofLp 0 - 23 / 25) ^ 2 + lam * (r⁻¹ * (u.ofLp 0) ^ 2) := by
    intro u r hr hpyth hu1; rw [irnLiteralT_eq_sum A b L lam p htau_ne u]
    have hId : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin u = u := by
      simp [Matrix.toEuclideanLin]
    dsimp only [A, L]; rw [hId, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have hres0 : (u - b) 0 = u.ofLp 0 - 23 / 25 := rfl
    have hres1 : (u - b) 1 = 0 := by change u.ofLp 1 - 0 = 0; rw [hu1, sub_zero]
    rw [hres0, hres1, hpyth, hu1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    dsimp [p]; rw [sq_rpow_neg_half hr]; ring
  have hT_star := hT_eval xStar (by norm_num : (0 : ℝ) < 1 / 2)
    (by dsimp [xStar, tau]; norm_num) rfl
  have hT_alt := hT_eval xAlt (by norm_num : (0 : ℝ) < 39 / 50)
    (by dsimp [xAlt, tau]; norm_num) rfl
  refine ⟨A, b, xStar, xAlt, hkerA, hxStar_min, hxStar_uniq, hxStar_fp, ?_⟩
  rw [hT_alt, hT_star]; dsimp [xAlt, xStar, lam]; norm_num

/-- One step of 1-step-restarted unregularized ($\lambda = 0$) IR-FGMRES on `Fin 3`. -/
noncomputable def restartedZeroLamStep (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  let r : EuclideanSpace ℝ (Fin 3) := b - A.toEuclideanLin x
  let z : EuclideanSpace ℝ (Fin 3) := (irnSmoothWeightMatrix 1 1 x)⁻¹.toEuclideanLin (‖r‖⁻¹ • r)
  x + (⟪A.toEuclideanLin z, r⟫_ℝ / ‖A.toEuclideanLin z‖ ^ 2) • z

/-- Definitional unfolding of `restartedZeroLamStep`. -/
theorem restartedZeroLamStep_def (x : EuclideanSpace ℝ (Fin 3)) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let r : EuclideanSpace ℝ (Fin 3) := b - A.toEuclideanLin x
    let z : EuclideanSpace ℝ (Fin 3) := (irnSmoothWeightMatrix 1 1 x)⁻¹.toEuclideanLin (‖r‖⁻¹ • r)
    restartedZeroLamStep x = x + (⟪A.toEuclideanLin z, r⟫_ℝ / ‖A.toEuclideanLin z‖ ^ 2) • z := rfl

/-- Iterate sequence of 1-step-restarted unregularized ($\lambda = 0$) IR-FGMRES from $x_0 = 0$. -/
noncomputable def restartedZeroLamSeq : ℕ → EuclideanSpace ℝ (Fin 3)
  | 0 => 0
  | k + 1 => restartedZeroLamStep (restartedZeroLamSeq k)

@[simp, grind =] theorem restartedZeroLamSeq_zero : restartedZeroLamSeq 0 = 0 := rfl

@[simp, grind =] theorem restartedZeroLamSeq_succ (k : ℕ) :
    restartedZeroLamSeq (k + 1) = restartedZeroLamStep (restartedZeroLamSeq k) := rfl

private lemma rpow_quarter_pow_four (t : ℝ) : ((t ^ 2 + 1) ^ (4⁻¹ : ℝ)) ^ 4 = t ^ 2 + 1 := by
  have hpos : 0 < t ^ 2 + 1 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num

private lemma one_le_rpow_quarter (t : ℝ) : 1 ≤ (t ^ 2 + 1) ^ (4⁻¹ : ℝ) := by
  set μ := (t ^ 2 + 1) ^ (4⁻¹ : ℝ)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos (by positivity) _
  have heq : μ ^ 4 = t ^ 2 + 1 := rpow_quarter_pow_four t
  by_contra hlt; push Not at hlt
  nlinarith [pow_lt_pow_left₀ hlt hμ_pos.le (by decide : 4 ≠ 0), sq_nonneg t]

private lemma rpow_quarter_lt_two_of_sq_le_six {t : ℝ} (ht : t ^ 2 ≤ 6) :
    (t ^ 2 + 1) ^ (4⁻¹ : ℝ) < 2 := by
  set μ := (t ^ 2 + 1) ^ (4⁻¹ : ℝ); have heq : μ ^ 4 = t ^ 2 + 1 := rpow_quarter_pow_four t
  by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 4]

private lemma zero_lam_step_real {x0 x1 x2 : ℝ}
    (hsq_le : (1 - 2 * x0) ^ 2 + (1 - x1) ^ 2 ≤ 2)
    (hr0_ne : 1 - 2 * x0 ≠ 0) (hr1_ne : 1 - x1 ≠ 0) :
    let r0 := 1 - 2 * x0; let r1 := 1 - x1
    let μ0 := (x0 ^ 2 + 1) ^ (4⁻¹ : ℝ); let μ1 := (x1 ^ 2 + 1) ^ (4⁻¹ : ℝ)
    let μ2 := (x2 ^ 2 + 1) ^ (4⁻¹ : ℝ)
    let num := 2 * μ0 * r0 ^ 2 + μ1 * r1 ^ 2; let den := 4 * μ0 ^ 2 * r0 ^ 2 + μ1 ^ 2 * r1 ^ 2
    0 < den ∧
      (1 - 2 * (x0 + (num / den) * μ0 * r0)) ^ 2 +
        (1 - (x1 + (num / den) * μ1 * r1)) ^ 2 ≤ 2 ∧
      1 - 2 * (x0 + (num / den) * μ0 * r0) ≠ 0 ∧
      1 - (x1 + (num / den) * μ1 * r1) ≠ 0 ∧
      x2 + 1 / 4 < x2 + (num / den) * μ2 := by
  intro r0 r1 μ0 μ1 μ2 num den
  have hμ0_ge1 : 1 ≤ μ0 := one_le_rpow_quarter x0
  have hμ2_ge1 : 1 ≤ μ2 := one_le_rpow_quarter x2
  have hμ0_pos : 0 < μ0 := Real.rpow_pos_of_pos (by positivity) _
  have hμ1_pos : 0 < μ1 := Real.rpow_pos_of_pos (by positivity) _
  have hx0_sq : x0 ^ 2 ≤ 6 := by
    have h2x : (2 * x0) ^ 2 ≤ 2 * r0 ^ 2 + 2 := by dsimp [r0]; nlinarith [sq_nonneg (2 * x0 - 2)]
    nlinarith [sq_nonneg r1]
  have hx1_sq : x1 ^ 2 ≤ 6 := by
    have h1x : x1 ^ 2 ≤ 2 * r1 ^ 2 + 2 := by dsimp [r1]; nlinarith [sq_nonneg (x1 - 2)]
    nlinarith [sq_nonneg r0]
  have hμ0_lt2 : μ0 < 2 := rpow_quarter_lt_two_of_sq_le_six hx0_sq
  have hμ1_lt2 : μ1 < 2 := rpow_quarter_lt_two_of_sq_le_six hx1_sq
  have hgap_pos : 0 < 2 * μ0 - μ1 := by linarith [hμ0_ge1, hμ1_lt2]
  have hr0_sq_pos : 0 < r0 ^ 2 := sq_pos_of_ne_zero hr0_ne
  have hr1_sq_pos : 0 < r1 ^ 2 := sq_pos_of_ne_zero hr1_ne
  have hden_pos : 0 < den :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hμ0_pos)) hr0_sq_pos)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr0_next : 1 - 2 * (x0 + (num / den) * μ0 * r0) =
      -(r0 * μ1 * r1 ^ 2 * (2 * μ0 - μ1)) / den := by
    have hd_ne : den ≠ 0 := hden_pos.ne'
    have hx : 1 - 2 * x0 = r0 := rfl
    calc 1 - 2 * (x0 + (num / den) * μ0 * r0)
        = (1 - 2 * x0) - 2 * (num / den) * μ0 * r0 := by ring
      _ = r0 - 2 * (num / den) * μ0 * r0 := by rw [hx]
      _ = (r0 * den - 2 * num * μ0 * r0) / den := by field_simp [hd_ne]
      _ = -(r0 * μ1 * r1 ^ 2 * (2 * μ0 - μ1)) / den := by dsimp [num, den]; ring
  have hr1_next : 1 - (x1 + (num / den) * μ1 * r1) =
      (r1 * 2 * μ0 * r0 ^ 2 * (2 * μ0 - μ1)) / den := by
    have hd_ne : den ≠ 0 := hden_pos.ne'
    have hx : 1 - x1 = r1 := rfl
    calc 1 - (x1 + (num / den) * μ1 * r1)
        = (1 - x1) - (num / den) * μ1 * r1 := by ring
      _ = r1 - (num / den) * μ1 * r1 := by rw [hx]
      _ = (r1 * den - num * μ1 * r1) / den := by field_simp [hd_ne]
      _ = (r1 * 2 * μ0 * r0 ^ 2 * (2 * μ0 - μ1)) / den := by dsimp [num, den]; ring
  have hsq_next : (1 - 2 * (x0 + (num / den) * μ0 * r0)) ^ 2 +
      (1 - (x1 + (num / den) * μ1 * r1)) ^ 2 ≤ r0 ^ 2 + r1 ^ 2 := by
    rw [hr0_next, hr1_next]
    have hdiff : r0 ^ 2 + r1 ^ 2 -
        ((-(r0 * μ1 * r1 ^ 2 * (2 * μ0 - μ1)) / den) ^ 2 +
          ((r1 * 2 * μ0 * r0 ^ 2 * (2 * μ0 - μ1)) / den) ^ 2) = num ^ 2 / den := by
      have hd_ne : den ≠ 0 := hden_pos.ne'
      have hnum : (r0 ^ 2 + r1 ^ 2) * den ^ 2 -
          ((-(r0 * μ1 * r1 ^ 2 * (2 * μ0 - μ1))) ^ 2 +
            (r1 * 2 * μ0 * r0 ^ 2 * (2 * μ0 - μ1)) ^ 2) = num ^ 2 * den := by
        dsimp [num, den]; ring
      field_simp [hd_ne]; linear_combination hnum
    linarith [div_nonneg (sq_nonneg num) hden_pos.le]
  have hr0_next_ne : 1 - 2 * (x0 + (num / den) * μ0 * r0) ≠ 0 := by
    rw [hr0_next]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hr0_ne hμ1_pos.ne') hr1_sq_pos.ne') hgap_pos.ne')) hden_pos.ne'
  have hr1_next_ne : 1 - (x1 + (num / den) * μ1 * r1) ≠ 0 := by
    rw [hr1_next]; exact div_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hr1_ne two_ne_zero) hμ0_pos.ne') hr0_sq_pos.ne')
        hgap_pos.ne') hden_pos.ne'
  have hden_lt : den < 4 * num := by
    have h4 : 4 * μ0 ^ 2 < 8 * μ0 := by nlinarith [hμ0_pos, hμ0_lt2]
    have h1 : μ1 ^ 2 < 4 * μ1 := by nlinarith [hμ1_pos, hμ1_lt2]
    dsimp [den, num]
    linarith [mul_lt_mul_of_pos_right h4 hr0_sq_pos, mul_lt_mul_of_pos_right h1 hr1_sq_pos]
  have hq_gt : 1 / 4 < num / den := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden_pos]; linarith
  have hm : 1 / 4 < (num / den) * μ2 :=
    lt_of_lt_of_le hq_gt (by simpa using mul_le_mul_of_nonneg_left hμ2_ge1 (by linarith))
  exact ⟨hden_pos, hsq_next.trans hsq_le, hr0_next_ne, hr1_next_ne, by linarith⟩

/-- Closed-form inverse of `irnSmoothWeightMatrix 1 1 x` on `Fin 3`. -/
lemma inv_irnSmoothWeightMatrix_one_one (x : EuclideanSpace ℝ (Fin 3)) :
    (irnSmoothWeightMatrix 1 1 x)⁻¹ =
      Matrix.diagonal fun i : Fin 3 ↦ ((x.ofLp i) ^ 2 + 1) ^ (4⁻¹ : ℝ) := by
  have hexp : ((2 : ℝ) - 1) / 4 = 4⁻¹ := by norm_num
  simpa only [one_pow, hexp] using inv_irnSmoothWeightMatrix (1 : ℝ) one_ne_zero x

/-- Inductive invariants maintained along `restartedZeroLamSeq`. -/
lemma restartedZeroLamSeq_invariant (k : ℕ) :
    let x := restartedZeroLamSeq k
    (1 - 2 * x.ofLp 0) ^ 2 + (1 - x.ofLp 1) ^ 2 ≤ 2 ∧
      1 - 2 * x.ofLp 0 ≠ 0 ∧ 1 - x.ofLp 1 ≠ 0 ∧ (k : ℝ) / 4 ≤ x.ofLp 2 := by
  induction k with
  | zero => simp; norm_num
  | succ k ih =>
    rcases ih with ⟨hsq_le, hr0_ne, hr1_ne, hx2_ge⟩
    set x := restartedZeroLamSeq k
    obtain ⟨hden_pos, hsq', hr0', hr1', hx2'⟩ :=
      zero_lam_step_real (x2 := x.ofLp 2) hsq_le hr0_ne hr1_ne
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let r : EuclideanSpace ℝ (Fin 3) := b - A.toEuclideanLin x
    have hr0 : r.ofLp 0 = 1 - 2 * x.ofLp 0 := by
      change b.ofLp 0 - (A *ᵥ x.ofLp) 0 = _; simp [A, b, Matrix.mulVec_diagonal]
    have hr1 : r.ofLp 1 = 1 - x.ofLp 1 := by
      change b.ofLp 1 - (A *ᵥ x.ofLp) 1 = _; simp [A, b, Matrix.mulVec_diagonal]
    have hr2 : r.ofLp 2 = 1 := by
      change b.ofLp 2 - (A *ᵥ x.ofLp) 2 = 1; simp [A, b, Matrix.mulVec_diagonal]
    have hr_norm_ne : ‖r‖ ≠ 0 := fun h0 ↦
      one_ne_zero (hr2.symm.trans (congr_fun (congr_arg WithLp.ofLp (norm_eq_zero.mp h0)) 2))
    let z : EuclideanSpace ℝ (Fin 3) := (irnSmoothWeightMatrix 1 1 x)⁻¹.toEuclideanLin (‖r‖⁻¹ • r)
    let μ : Fin 3 → ℝ := fun i ↦ ((x.ofLp i) ^ 2 + 1) ^ (4⁻¹ : ℝ)
    have hz_i : ∀ i : Fin 3, z.ofLp i = ‖r‖⁻¹ * μ i * r.ofLp i := fun i ↦ by
      change ((irnSmoothWeightMatrix 1 1 x)⁻¹ *ᵥ (‖r‖⁻¹ • r).ofLp) i = _
      rw [inv_irnSmoothWeightMatrix_one_one x, Matrix.mulVec_diagonal]
      change μ i * (‖r‖⁻¹ * r.ofLp i) = _; ring
    have hAz0 : (A.toEuclideanLin z).ofLp 0 = ‖r‖⁻¹ * (2 * μ 0 * (1 - 2 * x.ofLp 0)) := by
      change (A *ᵥ z.ofLp) 0 = _; rw [Matrix.mulVec_diagonal]; dsimp [A]; rw [hz_i 0, hr0]; ring
    have hAz1 : (A.toEuclideanLin z).ofLp 1 = ‖r‖⁻¹ * (μ 1 * (1 - x.ofLp 1)) := by
      change (A *ᵥ z.ofLp) 1 = _; rw [Matrix.mulVec_diagonal]; dsimp [A]; rw [hz_i 1, hr1]; ring
    have hAz2 : (A.toEuclideanLin z).ofLp 2 = 0 := by
      change (A *ᵥ z.ofLp) 2 = 0; simp [A, Matrix.mulVec_diagonal]
    let num := 2 * μ 0 * (1 - 2 * x.ofLp 0) ^ 2 + μ 1 * (1 - x.ofLp 1) ^ 2
    let den := 4 * μ 0 ^ 2 * (1 - 2 * x.ofLp 0) ^ 2 + μ 1 ^ 2 * (1 - x.ofLp 1) ^ 2
    have hinner : ⟪A.toEuclideanLin z, r⟫_ℝ = ‖r‖⁻¹ * num := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]
      rw [hr0, hr1, hr2, hAz0, hAz1, hAz2]; dsimp [num]; ring
    have hnorm_sq : ‖A.toEuclideanLin z‖ ^ 2 = (‖r‖⁻¹) ^ 2 * den := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hAz0, hAz1, hAz2, Real.norm_eq_abs,
        sq_abs, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]; dsimp [den]; ring
    let y : ℝ := ⟪A.toEuclideanLin z, r⟫_ℝ / ‖A.toEuclideanLin z‖ ^ 2
    have hy_inv : y * ‖r‖⁻¹ = num / den := by
      dsimp [y]; rw [hinner, hnorm_sq]; field_simp [hr_norm_ne, hden_pos.ne']
    have hc_i : ∀ i : Fin 3, (restartedZeroLamSeq (k + 1)).ofLp i =
        x.ofLp i + (num / den) * μ i * r.ofLp i := fun i ↦ by
      change x.ofLp i + y * z.ofLp i = _; rw [hz_i i, ← hy_inv]; ring
    have hc0 := hc_i 0; rw [hr0] at hc0; have hc1 := hc_i 1; rw [hr1] at hc1
    have hc2 := hc_i 2; rw [hr2, mul_one] at hc2; dsimp only [num, den, μ] at hc0 hc1 hc2
    exact ⟨hc0 ▸ hc1 ▸ hsq', hc0 ▸ hr0', hc1 ▸ hr1',
      by rw [hc2, Nat.cast_add, Nat.cast_one]; linarith⟩

/-- Linear growth lower bound $(k : \mathbb{R}) / 4 \le \|x_k\|_2$ for `restartedZeroLamSeq`. -/
theorem quarter_mul_le_norm_restartedZeroLamSeq (k : ℕ) : (k : ℝ) / 4 ≤ ‖restartedZeroLamSeq k‖ :=
  (restartedZeroLamSeq_invariant k).2.2.2.trans <| (le_abs_self _).trans <|
    (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (restartedZeroLamSeq k) 2)

/-- Norm divergence $\|x_k\|_2 \to +\infty$ for `restartedZeroLamSeq` at $\lambda = 0$. -/
theorem tendsto_norm_restartedZeroLamSeq_atTop :
    Tendsto (fun k : ℕ ↦ ‖restartedZeroLamSeq k‖) atTop atTop := by
  refine tendsto_atTop_mono quarter_mul_le_norm_restartedZeroLamSeq ?_
  rw [Filter.tendsto_atTop]; intro M
  filter_upwards [eventually_ge_atTop (Nat.ceil (4 * max M 0))] with k hk
  linarith [(Nat.le_ceil (4 * max M 0)).trans (Nat.cast_le.mpr hk), le_max_left M 0]

/-- **Counterexample 3 ($\lambda = 0$ restarted IR-FGMRES unboundedness and absence of convergent
subsequences).** -/
theorem exists_unbounded_zero_lam_restarted_irn_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
    let L : Matrix (Fin 3) (Fin 3) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    (∀ k : ℕ, LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker
      ((irnSmoothWeightMatrix 1 1 (L.toEuclideanLin (restartedZeroLamSeq k)) * L).toEuclideanLin) =
        ⊥) ∧
    (∀ k : ℕ, ∃ (Z : Matrix (Fin 3) (Fin 1) ℝ) (V : Matrix (Fin 3) (Fin 2) ℝ)
        (H : Matrix (Fin 2) (Fin 1) ℝ), A.IsFlexibleArnoldi Z V H ∧
      restartedZeroLamSeq (k + 1) - restartedZeroLamSeq k ∈ LinearMap.range Z.toEuclideanLin ∧
      ∀ h ∈ LinearMap.range Z.toEuclideanLin,
        irnWeightedObj A b (irnSmoothWeightMatrix 1 1 (restartedZeroLamSeq k)) L 0
          (restartedZeroLamSeq (k + 1)) ≤
        irnWeightedObj A b (irnSmoothWeightMatrix 1 1 (restartedZeroLamSeq k)) L 0
          (restartedZeroLamSeq k + h)) ∧
    IsIRNSubspaceDescentSeq A b L 0 1 1 restartedZeroLamSeq ∧
    Tendsto (fun k : ℕ ↦ ‖restartedZeroLamSeq k‖) atTop atTop ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ x_inf : EuclideanSpace ℝ (Fin 3),
      Tendsto (restartedZeroLamSeq ∘ φ) atTop (nhds x_inf)) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
  let L : Matrix (Fin 3) (Fin 3) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hker_all : ∀ k : ℕ, LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker
      ((irnSmoothWeightMatrix 1 1 (L.toEuclideanLin (restartedZeroLamSeq k)) * L).toEuclideanLin) =
        ⊥ := fun k ↦ by
    rw [ker_inf_irnSmoothWeightMatrix_mul_eq_bot_iff A L 1 one_ne_zero]
    simp [L, Matrix.toEuclideanLin]
  have hFA_step : ∀ k : ℕ, ∃ (Z : Matrix (Fin 3) (Fin 1) ℝ) (V : Matrix (Fin 3) (Fin 2) ℝ)
      (H : Matrix (Fin 2) (Fin 1) ℝ), A.IsFlexibleArnoldi Z V H ∧
      restartedZeroLamSeq (k + 1) - restartedZeroLamSeq k ∈ LinearMap.range Z.toEuclideanLin ∧
      ∀ h ∈ LinearMap.range Z.toEuclideanLin,
        irnWeightedObj A b (irnSmoothWeightMatrix 1 1 (restartedZeroLamSeq k)) L 0
          (restartedZeroLamSeq (k + 1)) ≤
        irnWeightedObj A b (irnSmoothWeightMatrix 1 1 (restartedZeroLamSeq k)) L 0
          (restartedZeroLamSeq k + h) := by
    intro k
    obtain ⟨_, hr0_ne, _, _⟩ := restartedZeroLamSeq_invariant k
    set x := restartedZeroLamSeq k
    let r := b - A.toEuclideanLin x
    have hr2 : r.ofLp 2 = 1 := by
      change b.ofLp 2 - (A *ᵥ x.ofLp) 2 = 1; simp [A, b, Matrix.mulVec_diagonal]
    have hr_ne : r ≠ 0 := fun h0 ↦
      one_ne_zero (hr2.symm.trans (congr_fun (congr_arg WithLp.ofLp h0) 2))
    let st₀ := faOuterInit A b x
    have hFA₀ : A.IsFlexibleArnoldi st₀.Z st₀.V st₀.H := faOuterInit_isFlexibleArnoldi A hr_ne
    let Wk := irnSmoothWeightMatrix 1 1 x
    let z := stepFAZ st₀.V Wk (Nat.succ_pos 0)
    have hz_eq : z = Wk⁻¹.toEuclideanLin (‖r‖⁻¹ • r) := by
      apply WithLp.ofLp_injective 2; ext i
      change (Wk⁻¹ *ᵥ (st₀.V.col 0)) i = (Wk⁻¹ *ᵥ (‖r‖⁻¹ • r).ofLp) i
      have hcol : st₀.V.col 0 = (‖r‖⁻¹ • r).ofLp := by ext j; rfl
      rw [hcol]
    have hAz2 : (A.toEuclideanLin z).ofLp 2 = 0 := by
      change (A *ᵥ z.ofLp) 2 = 0; simp [A, Matrix.mulVec_diagonal]
    have hAz0_ne : (A.toEuclideanLin z).ofLp 0 ≠ 0 := by
      have hr0_eq : r.ofLp 0 = 1 - 2 * x.ofLp 0 := by
        change b.ofLp 0 - (A *ᵥ x.ofLp) 0 = _; simp [A, b, Matrix.mulVec_diagonal]
      have hz0 : z.ofLp 0 = ‖r‖⁻¹ * ((x.ofLp 0) ^ 2 + 1) ^ (4⁻¹ : ℝ) * (1 - 2 * x.ofLp 0) := by
        rw [hz_eq]; change (Wk⁻¹ *ᵥ (‖r‖⁻¹ • r).ofLp) 0 = _
        dsimp [Wk]; rw [inv_irnSmoothWeightMatrix_one_one x, Matrix.mulVec_diagonal]
        change ((x.ofLp 0) ^ 2 + 1) ^ (4⁻¹ : ℝ) * (‖r‖⁻¹ * r.ofLp 0) = _; rw [hr0_eq]; ring
      have hAz0 : (A.toEuclideanLin z).ofLp 0 = 2 * z.ofLp 0 := by
        change (A *ᵥ z.ofLp) 0 = 2 * z.ofLp 0; simp [A, Matrix.mulVec_diagonal]
      rw [hAz0, hz0]
      have hpos4 : ((x.ofLp 0) ^ 2 + 1) ^ (4⁻¹ : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one) _).ne'
      exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero
        (inv_ne_zero (norm_ne_zero_iff.mpr hr_ne)) hpos4) hr0_ne)
    have hAz_ne : A.toEuclideanLin z ≠ 0 :=
      fun h0 ↦ hAz0_ne (congr_fun (congr_arg WithLp.ofLp h0) 0)
    have hbreak : stepFAH A st₀.V Wk (Nat.succ_pos 0) (Fin.last 1) ≠ 0 := by
      rw [stepFAH_last, norm_ne_zero_iff]; intro hres0
      have hdecomp := stepFA_toEuclideanLin_z A st₀.V Wk (Nat.succ_pos 0)
      rw [hres0, add_zero] at hdecomp
      let h0_coeff := stepFAH A st₀.V Wk (Nat.succ_pos 0) 0
      have hv_col : st₀.V.toEuclideanLin (WithLp.toLp 2 fun i : Fin 1 ↦
          stepFAH A st₀.V Wk (Nat.succ_pos 0) i.castSucc) = (h0_coeff * ‖r‖⁻¹) • r := by
        apply WithLp.ofLp_injective 2; ext i
        change (st₀.V *ᵥ fun j : Fin 1 ↦ stepFAH A st₀.V Wk (Nat.succ_pos 0) j.castSucc) i =
          (h0_coeff * ‖r‖⁻¹) * r.ofLp i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        have hv0 : st₀.V i 0 = ‖r‖⁻¹ * r.ofLp i := rfl; rw [hv0]; dsimp [h0_coeff]; ring
      rw [hv_col] at hdecomp
      have hc2 := congr_fun (congr_arg WithLp.ofLp hdecomp) 2
      have h2_rhs : ((h0_coeff * ‖r‖⁻¹) • r).ofLp 2 = h0_coeff * ‖r‖⁻¹ := by
        change (h0_coeff * ‖r‖⁻¹) * r.ofLp 2 = _; rw [hr2, mul_one]
      rw [hAz2, h2_rhs] at hc2
      have hh0_zero := (mul_eq_zero.mp hc2.symm).resolve_right
        (inv_ne_zero (norm_ne_zero_iff.mpr hr_ne))
      rw [hh0_zero, zero_mul, zero_smul] at hdecomp; exact hAz_ne hdecomp
    let Z₁ := appendCol st₀.Z z
    let V₁ := appendCol st₀.V (stepFAV A st₀.V Wk (Nat.succ_pos 0))
    let H₁ := extendRectHessenberg st₀.H (stepFAH A st₀.V Wk (Nat.succ_pos 0))
    have hFA₁ : A.IsFlexibleArnoldi Z₁ V₁ H₁ := isFlexibleArnoldi_stepFA hFA₀ Wk hbreak
    have hZ₁_apply : ∀ c : EuclideanSpace ℝ (Fin 1), Z₁.toEuclideanLin c = c 0 • z := by
      intro c; apply WithLp.ofLp_injective 2; ext i
      change (Z₁ *ᵥ c.ofLp) i = c.ofLp 0 * z.ofLp i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      have hZ_col : Z₁ i 0 = z.ofLp i := appendCol_apply_last st₀.Z z i; rw [hZ_col, mul_comm]
    let yStar : ℝ := ⟪A.toEuclideanLin z, r⟫_ℝ / ‖A.toEuclideanLin z‖ ^ 2
    have hstep_eq : restartedZeroLamSeq (k + 1) = x + yStar • z := by
      rw [restartedZeroLamSeq_succ]; change restartedZeroLamStep x = x + yStar • z
      dsimp only [restartedZeroLamStep, A, b, r, Wk, yStar]; rw [← hz_eq]
    refine ⟨Z₁, V₁, H₁, hFA₁, ⟨WithLp.toLp 2 ![yStar], ?_⟩, ?_⟩
    · rw [hZ₁_apply, hstep_eq, add_sub_cancel_left]; rfl
    · rintro h ⟨c, rfl⟩
      rw [irnWeightedObj_zero_lam, irnWeightedObj_zero_lam, hstep_eq, hZ₁_apply]
      have hres_s : ∀ s : ℝ, ‖A.toEuclideanLin (x + s • z) - b‖ ^ 2 =
          ‖r‖ ^ 2 - 2 * s * ⟪A.toEuclideanLin z, r⟫_ℝ + s ^ 2 * ‖A.toEuclideanLin z‖ ^ 2 := by
        intro s; have hlin : A.toEuclideanLin (x + s • z) - b = s • A.toEuclideanLin z - r := by
          dsimp [r]; rw [map_add, map_smul]; abel
        rw [hlin, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_left]; ring
      rw [hres_s yStar, hres_s (c 0)]
      have hAz_sq_pos : 0 < ‖A.toEuclideanLin z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hAz_ne)
      have hdiff :
          (‖r‖ ^ 2 - 2 * c 0 * ⟪A.toEuclideanLin z, r⟫_ℝ + c 0 ^ 2 * ‖A.toEuclideanLin z‖ ^ 2) -
            (‖r‖ ^ 2 - 2 * yStar * ⟪A.toEuclideanLin z, r⟫_ℝ +
              yStar ^ 2 * ‖A.toEuclideanLin z‖ ^ 2) =
          ‖A.toEuclideanLin z‖ ^ 2 * (c 0 - yStar) ^ 2 := by
        dsimp [yStar]; field_simp [hAz_sq_pos.ne']; ring
      linarith [mul_nonneg hAz_sq_pos.le (sq_nonneg (c 0 - yStar))]
  have hdesc : IsIRNSubspaceDescentSeq A b L 0 1 1 restartedZeroLamSeq := fun k ↦ by
    obtain ⟨Z, _, _, _, _, hmin⟩ := hFA_step k
    rw [(by simp [L, Matrix.toEuclideanLin] :
      L.toEuclideanLin (restartedZeroLamSeq k) = restartedZeroLamSeq k)]
    simpa only [add_zero] using hmin 0 (LinearMap.range Z.toEuclideanLin).zero_mem
  refine ⟨hker_all, hFA_step, hdesc, tendsto_norm_restartedZeroLamSeq_atTop,
    fun φ hφ_mono ⟨x_inf, hφ_lim⟩ ↦ not_tendsto_nhds_of_tendsto_atTop
      (tendsto_norm_restartedZeroLamSeq_atTop.comp hφ_mono.tendsto_atTop) ‖x_inf‖ hφ_lim.norm⟩
end Counterexamples
end Papers.arxiv_2502_02303
