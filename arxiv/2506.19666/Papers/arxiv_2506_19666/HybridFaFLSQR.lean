module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19666.FastFlexibleLSQR

import Papers.arxiv_2506_19666.FastFlexibleGKOrthogonality

/-!
# Hybrid Fast Flexible LSQR (Standard Tikhonov Inner Regularization)

Formalization of standard Tikhonov inner regularization of the projected FaFLSQR least-squares
problem from Section 3.4 (`\eqref{hybridFLSQR}`) of Eva Mikušová and Iveta Hnětynková, "Fast
Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization"
(`arXiv:2506.19666v1`):

1. **Projected Tikhonov objective (`\eqref{hybridFLSQR}`)**: `hybridFaflsqrObjective`, bridged to
   `Matrix.tikhonovObjective` at $\lambda^2$, together with closed-form minimizers
   `hybridFaflsqrCoeff` and `hybridFaflsqrIterate` via `Matrix.tikhonovMatrix`.
2. **Global existence, uniqueness, and full-space optimality**: unique global minimization for
   arbitrary matrices whenever $\lambda \neq 0$, and for **every** $\lambda \in \mathbb{R}$
   (including $\lambda = 0$) under `FFGKNoBreakdown`, on both projected coordinates and iterates
   $x_0 + Z_k y$.
3. **Norm contraction and zero-parameter limit**: `‖hybridFaflsqrCoeff‖ ≤ ‖faflsqrCoeff‖`, exact
   evaluation at $\lambda = 0$, and convergence $\lambda \to 0$ to `faflsqrCoeff` and
   `faflsqrIterate`.

## Main declarations

* `Papers.«arxiv-2506.19666».hybridFaflsqrObjective`,
  `Papers.«arxiv-2506.19666».hybridFaflsqrCoeff`,
  `Papers.«arxiv-2506.19666».hybridFaflsqrIterate`.
* `Papers.«arxiv-2506.19666».isLeast_hybridFaflsqrObjective`,
  `Papers.«arxiv-2506.19666».hybridFaflsqrCoeff_unique_minimizer`,
  `Papers.«arxiv-2506.19666».hybridFaflsqrCoeff_existsUnique_minimizer`,
  `Papers.«arxiv-2506.19666».isLeast_hybridFaflsqrObjective_of_noBreakdown`,
  `Papers.«arxiv-2506.19666».hybridFaflsqrCoeff_unique_minimizer_of_noBreakdown`,
  `Papers.«arxiv-2506.19666».hybridFaflsqrCoeff_existsUnique_minimizer_of_noBreakdown`.
* `Papers.«arxiv-2506.19666».hybridFaflsqrIterate_isLeast_full`,
  `Papers.«arxiv-2506.19666».hybridFaflsqrIterate_unique_minimizer`,
  `Papers.«arxiv-2506.19666».hybridFaflsqrIterate_existsUnique_minimizer`,
  `Papers.«arxiv-2506.19666».hybridFaflsqrCoeff_zero_param`,
  `Papers.«arxiv-2506.19666».hybridFaflsqrIterate_zero_param`,
  `Papers.«arxiv-2506.19666».norm_hybridFaflsqrCoeff_le`,
  `Papers.«arxiv-2506.19666».tendsto_hybridFaflsqrCoeff_zero`,
  `Papers.«arxiv-2506.19666».tendsto_hybridFaflsqrIterate_zero`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 3.4 (`\eqref{hybridFLSQR}`).

-/

public section

open Filter
open scoped Matrix InnerProductSpace Topology

namespace Papers.arxiv_2506_19666

section Helpers

private lemma mulVec_injective_of_toEuclideanLin {p q : ℕ} {B : Matrix (Fin p) (Fin q) ℝ}
    (hB : Function.Injective B.toEuclideanLin) : Function.Injective B.mulVec := fun x y hxy ↦ by
  have hlin : B.toEuclideanLin (WithLp.toLp 2 x) = B.toEuclideanLin (WithLp.toLp 2 y) := by
    ext i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hxy i
  ext i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v i) (hB hlin)

end Helpers

section HybridFaFLSQR

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Standard Hybrid FaFLSQR projected Tikhonov objective:
$\|N_{k+} y - \beta_0 e_0\|^2 + \lambda^2 \|y\|^2$. -/
noncomputable def hybridFaflsqrObjective (k : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖(ffgkNMat A b x₀ M k).toEuclideanLin y -
      ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2

/-- Definitional formula for `hybridFaflsqrObjective`. -/
theorem hybridFaflsqrObjective_def (k : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    hybridFaflsqrObjective A b x₀ M k lam y =
      ‖(ffgkNMat A b x₀ M k).toEuclideanLin y -
          ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 := by rfl

/-- Identification of `hybridFaflsqrObjective` with `Matrix.tikhonovObjective` at `lam ^ 2`. -/
theorem hybridFaflsqrObjective_eq_tikhonovObjective (k : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    hybridFaflsqrObjective A b x₀ M k lam y =
      (ffgkNMat A b x₀ M k).tikhonovObjective
        (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) (lam ^ 2) y := by rfl

@[simp, grind =] theorem hybridFaflsqrObjective_zero_param (k : ℕ)
    (y : EuclideanSpace ℝ (Fin k)) :
    hybridFaflsqrObjective A b x₀ M k 0 y =
      ‖(ffgkNMat A b x₀ M k).toEuclideanLin y -
        ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1‖ ^ 2 := by
  simp [hybridFaflsqrObjective]

@[simp, grind =] theorem hybridFaflsqrObjective_at_zero (k : ℕ) (lam : ℝ) :
    hybridFaflsqrObjective A b x₀ M k lam 0 = ffgkBeta A b x₀ M 0 ^ 2 := by
  simp [hybridFaflsqrObjective, norm_smul, PiLp.norm_single]

/-- Closed-form Hybrid FaFLSQR coefficient vector via `Matrix.tikhonovMatrix` at `lam ^ 2`. -/
noncomputable def hybridFaflsqrCoeff (k : ℕ) (lam : ℝ) : EuclideanSpace ℝ (Fin k) :=
  ((ffgkNMat A b x₀ M k).tikhonovMatrix (lam ^ 2)).toEuclideanLin
    (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1)

/-- Definitional formula for `hybridFaflsqrCoeff`. -/
theorem hybridFaflsqrCoeff_def (k : ℕ) (lam : ℝ) :
    hybridFaflsqrCoeff A b x₀ M k lam =
      ((ffgkNMat A b x₀ M k).tikhonovMatrix (lam ^ 2)).toEuclideanLin
        (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) := by rfl

/-- The $k$-th Hybrid FaFLSQR approximate solution $x_k(\lambda) = x_0 + Z_k y_k(\lambda)$. -/
noncomputable def hybridFaflsqrIterate (k : ℕ) (lam : ℝ) : EuclideanSpace ℝ (Fin n) :=
  x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin (hybridFaflsqrCoeff A b x₀ M k lam)

/-- Definitional formula for `hybridFaflsqrIterate`. -/
theorem hybridFaflsqrIterate_def (k : ℕ) (lam : ℝ) :
    hybridFaflsqrIterate A b x₀ M k lam =
      x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin (hybridFaflsqrCoeff A b x₀ M k lam) := by rfl

@[simp, grind =] theorem hybridFaflsqrIterate_zero (lam : ℝ) :
    hybridFaflsqrIterate A b x₀ M 0 lam = x₀ := by
  have hc : hybridFaflsqrCoeff A b x₀ M 0 lam = 0 := Subsingleton.elim _ _
  rw [hybridFaflsqrIterate_def, hc, map_zero, add_zero]

/-- The displacement `hybridFaflsqrIterate A b x₀ M k lam - x₀` lies in
`span {z_0, ..., z_{k-1}}`. -/
theorem hybridFaflsqrIterate_sub_mem_span (k : ℕ) (lam : ℝ) :
    hybridFaflsqrIterate A b x₀ M k lam - x₀ ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) := by
  rw [hybridFaflsqrIterate_def, add_sub_cancel_left, ← range_ffgkZMat_eq_span]
  exact ⟨hybridFaflsqrCoeff A b x₀ M k lam, rfl⟩

/-- Exact quadratic excess identity for Hybrid FaFLSQR whenever `lam ≠ 0`. -/
theorem hybridFaflsqrObjective_sub_min (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (y : EuclideanSpace ℝ (Fin k)) :
    let yStar := hybridFaflsqrCoeff A b x₀ M k lam
    hybridFaflsqrObjective A b x₀ M k lam y -
        hybridFaflsqrObjective A b x₀ M k lam yStar =
      ‖(ffgkNMat A b x₀ M k).toEuclideanLin (y - yStar)‖ ^ 2 + lam ^ 2 * ‖y - yStar‖ ^ 2 := by
  intro yStar; simp only [hybridFaflsqrObjective_eq_tikhonovObjective]
  exact Matrix.tikhonovObjective_sub_tikhonovMatrix (ffgkNMat A b x₀ M k)
    (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) (sq_pos_of_ne_zero hlam) y

/-- For `lam ≠ 0`, `hybridFaflsqrCoeff A b x₀ M k lam` achieves the global minimum of
`hybridFaflsqrObjective A b x₀ M k lam`. -/
theorem isLeast_hybridFaflsqrObjective (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    IsLeast (Set.range (hybridFaflsqrObjective A b x₀ M k lam))
      (hybridFaflsqrObjective A b x₀ M k lam (hybridFaflsqrCoeff A b x₀ M k lam)) := by
  simp only [hybridFaflsqrObjective_eq_tikhonovObjective, hybridFaflsqrCoeff_def]
  exact Matrix.isLeast_tikhonovObjective (ffgkNMat A b x₀ M k)
    (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) (sq_pos_of_ne_zero hlam)

/-- **Unique global minimization of Hybrid FaFLSQR coefficients (`lam ≠ 0`).** For `lam ≠ 0`, `y`
attains the minimum of `hybridFaflsqrObjective A b x₀ M k lam` iff
`y = hybridFaflsqrCoeff A b x₀ M k lam`. -/
theorem hybridFaflsqrCoeff_unique_minimizer (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (y : EuclideanSpace ℝ (Fin k)) :
    hybridFaflsqrObjective A b x₀ M k lam y =
        hybridFaflsqrObjective A b x₀ M k lam (hybridFaflsqrCoeff A b x₀ M k lam) ↔
      y = hybridFaflsqrCoeff A b x₀ M k lam := by
  simp only [hybridFaflsqrObjective_eq_tikhonovObjective, hybridFaflsqrCoeff_def]
  exact Matrix.tikhonovObjective_eq_iff (ffgkNMat A b x₀ M k)
    (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) (sq_pos_of_ne_zero hlam) y

/-- Existence and uniqueness of the minimizer of `hybridFaflsqrObjective A b x₀ M k lam` for
`lam ≠ 0`. -/
theorem hybridFaflsqrCoeff_existsUnique_minimizer (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃! y : EuclideanSpace ℝ (Fin k),
      ∀ z : EuclideanSpace ℝ (Fin k),
        hybridFaflsqrObjective A b x₀ M k lam y ≤ hybridFaflsqrObjective A b x₀ M k lam z :=
  ⟨hybridFaflsqrCoeff A b x₀ M k lam,
    fun z ↦ (isLeast_hybridFaflsqrObjective A b x₀ M k hlam).2 ⟨z, rfl⟩,
    fun y hy ↦ (hybridFaflsqrCoeff_unique_minimizer A b x₀ M k hlam y).mp
      (le_antisymm (hy _) ((isLeast_hybridFaflsqrObjective A b x₀ M k hlam).2 ⟨y, rfl⟩))⟩

/-- For `lam ≠ 0`, `‖hybridFaflsqrCoeff A b x₀ M k lam‖ ≤ ‖faflsqrCoeff A b x₀ M k‖`. -/
theorem norm_hybridFaflsqrCoeff_le (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    ‖hybridFaflsqrCoeff A b x₀ M k lam‖ ≤ ‖faflsqrCoeff A b x₀ M k‖ := by
  rw [hybridFaflsqrCoeff_def, faflsqrCoeff_def]
  exact Matrix.norm_tikhonovMatrix_toEuclideanLin_le_pinv (ffgkNMat A b x₀ M k)
    (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) (sq_pos_of_ne_zero hlam)

/-- Zero-regularization limit: `hybridFaflsqrCoeff A b x₀ M k lam → faflsqrCoeff A b x₀ M k`
along `𝓝[≠] 0`. -/
theorem tendsto_hybridFaflsqrCoeff_zero (k : ℕ) :
    Tendsto (fun lam : ℝ ↦ hybridFaflsqrCoeff A b x₀ M k lam) (𝓝[≠] 0)
      (𝓝 (faflsqrCoeff A b x₀ M k)) := by
  simp only [hybridFaflsqrCoeff_def, faflsqrCoeff_def]
  have h0 : Tendsto (fun lam : ℝ ↦ lam ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact (Matrix.tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero (ffgkNMat A b x₀ M k)
    (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (eventually_nhdsWithin_of_forall fun _ hx ↦ sq_pos_of_ne_zero hx))

/-- Zero-regularization limit on iterates:
`hybridFaflsqrIterate A b x₀ M k lam → faflsqrIterate A b x₀ M k` along `𝓝[≠] 0`. -/
theorem tendsto_hybridFaflsqrIterate_zero (k : ℕ) :
    Tendsto (fun lam : ℝ ↦ hybridFaflsqrIterate A b x₀ M k lam) (𝓝[≠] 0)
      (𝓝 (faflsqrIterate A b x₀ M k)) := by
  have hcont : Continuous (ffgkZMat A b x₀ M k).toEuclideanLin :=
    (ffgkZMat A b x₀ M k).toEuclideanLin.continuous_of_finiteDimensional
  simp only [hybridFaflsqrIterate_def, faflsqrIterate_def]
  exact tendsto_const_nhds.add ((hcont.tendsto _).comp (tendsto_hybridFaflsqrCoeff_zero A b x₀ M k))

variable {A} {b} {x₀} {M}

/-- When $\beta_j > 0$ for all $j \le k$, `hybridFaflsqrObjective` equals
$\|b - A (x_0 + Z_k y)\|^2 + \lambda^2 \|y\|^2$. -/
theorem hybridFaflsqrObjective_eq_full {k : ℕ}
    (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    hybridFaflsqrObjective A b x₀ M k lam y =
      ‖b - A.toEuclideanLin (x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y)‖ ^ 2 +
        lam ^ 2 * ‖y‖ ^ 2 := by
  rw [hybridFaflsqrObjective_def, faflsqr_norm_residual_eq hβ]

/-- Under `FFGKNoBreakdown A b x₀ M k`, evaluating `hybridFaflsqrCoeff` at `lam = 0` recovers
`faflsqrCoeff`. -/
theorem hybridFaflsqrCoeff_zero_param {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) :
    hybridFaflsqrCoeff A b x₀ M k 0 = faflsqrCoeff A b x₀ M k := by
  have hpinv := Matrix.pinv_eq_of_mulVec_injective
    (mulVec_injective_of_toEuclideanLin (ffgkNMat_toEuclideanLin_injective A b x₀ M hnb))
  rw [hybridFaflsqrCoeff_def, faflsqrCoeff_def, hpinv, Matrix.tikhonovMatrix_def]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Under `FFGKNoBreakdown A b x₀ M k`, evaluating `hybridFaflsqrIterate` at `lam = 0` recovers
the unregularized iterate `faflsqrIterate`. -/
theorem hybridFaflsqrIterate_zero_param {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) :
    hybridFaflsqrIterate A b x₀ M k 0 = faflsqrIterate A b x₀ M k := by
  rw [hybridFaflsqrIterate_def, hybridFaflsqrCoeff_zero_param hnb, faflsqrIterate_def]

/-- Under `FFGKNoBreakdown A b x₀ M k`, `hybridFaflsqrCoeff A b x₀ M k lam` achieves the global
minimum of `hybridFaflsqrObjective A b x₀ M k lam` for **every** `lam : ℝ` (including `lam = 0`). -/
theorem isLeast_hybridFaflsqrObjective_of_noBreakdown {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (lam : ℝ) :
    IsLeast (Set.range (hybridFaflsqrObjective A b x₀ M k lam))
      (hybridFaflsqrObjective A b x₀ M k lam (hybridFaflsqrCoeff A b x₀ M k lam)) := by
  by_cases hlam : lam = 0
  · subst hlam
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [hybridFaflsqrCoeff_zero_param hnb, hybridFaflsqrObjective_zero_param,
      hybridFaflsqrObjective_zero_param]
    exact pow_le_pow_left₀ (norm_nonneg _) (faflsqrCoeff_isLeastSquaresSol A b x₀ M k y) 2
  · exact isLeast_hybridFaflsqrObjective A b x₀ M k hlam

/-- Under `FFGKNoBreakdown A b x₀ M k`, `hybridFaflsqrCoeff A b x₀ M k lam` is the unique global
minimizer of `hybridFaflsqrObjective A b x₀ M k lam` for **every** `lam : ℝ`. -/
theorem hybridFaflsqrCoeff_unique_minimizer_of_noBreakdown {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    hybridFaflsqrObjective A b x₀ M k lam y =
        hybridFaflsqrObjective A b x₀ M k lam (hybridFaflsqrCoeff A b x₀ M k lam) ↔
      y = hybridFaflsqrCoeff A b x₀ M k lam := by
  by_cases hlam : lam = 0
  · subst hlam
    refine ⟨fun heq ↦ ?_, fun h ↦ congrArg _ h⟩
    rw [hybridFaflsqrCoeff_zero_param hnb] at heq ⊢
    rw [hybridFaflsqrObjective_zero_param, hybridFaflsqrObjective_zero_param] at heq
    have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
    refine faflsqrCoeff_unique hnb fun z ↦ ?_
    rw [hnorm]
    exact faflsqrCoeff_isLeastSquaresSol A b x₀ M k z
  · exact hybridFaflsqrCoeff_unique_minimizer A b x₀ M k hlam y

/-- Under `FFGKNoBreakdown A b x₀ M k`, for every `lam : ℝ` there exists a unique global minimizer
of `hybridFaflsqrObjective A b x₀ M k lam`, namely `hybridFaflsqrCoeff A b x₀ M k lam`. -/
theorem hybridFaflsqrCoeff_existsUnique_minimizer_of_noBreakdown {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (lam : ℝ) :
    ∃! y : EuclideanSpace ℝ (Fin k),
      ∀ z : EuclideanSpace ℝ (Fin k),
        hybridFaflsqrObjective A b x₀ M k lam y ≤ hybridFaflsqrObjective A b x₀ M k lam z :=
  ⟨hybridFaflsqrCoeff A b x₀ M k lam,
    fun z ↦ (isLeast_hybridFaflsqrObjective_of_noBreakdown hnb lam).2 ⟨z, rfl⟩,
    fun y hy ↦ (hybridFaflsqrCoeff_unique_minimizer_of_noBreakdown hnb lam y).mp
      (le_antisymm (hy _) ((isLeast_hybridFaflsqrObjective_of_noBreakdown hnb lam).2 ⟨y, rfl⟩))⟩

/-- When $\beta_j > 0$ for all $j \le k$ and `lam ≠ 0`, `hybridFaflsqrIterate A b x₀ M k lam`
attains the global minimum of `‖b - A(x₀ + Z_k y)‖² + lam² ‖y‖²` over all coefficient vectors
`y : EuclideanSpace ℝ (Fin k)`. -/
theorem hybridFaflsqrIterate_isLeast_full {k : ℕ}
    (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) {lam : ℝ} (hlam : lam ≠ 0) :
    IsLeast
      (Set.range fun y : EuclideanSpace ℝ (Fin k) ↦
        ‖b - A.toEuclideanLin (x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y)‖ ^ 2 +
          lam ^ 2 * ‖y‖ ^ 2)
      (‖b - A.toEuclideanLin (hybridFaflsqrIterate A b x₀ M k lam)‖ ^ 2 +
        lam ^ 2 * ‖hybridFaflsqrCoeff A b x₀ M k lam‖ ^ 2) := by
  have h := isLeast_hybridFaflsqrObjective A b x₀ M k hlam
  rw [hybridFaflsqrObjective_eq_full hβ, funext (hybridFaflsqrObjective_eq_full hβ lam)] at h
  exact h

/-- **Unique optimality of the Hybrid FaFLSQR iterate.** Under `FFGKNoBreakdown A b x₀ M k`, for
every `lam : ℝ`, `hybridFaflsqrIterate A b x₀ M k lam` is the unique point $x_0 + Z_k y$ whose
coordinates $y$ minimize $\|b - A(x_0 + Z_k y)\|^2 + \lambda^2 \|y\|^2$. -/
theorem hybridFaflsqrIterate_unique_minimizer {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin k)}
    (hx : x = x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y)
    (hmin : ∀ z : EuclideanSpace ℝ (Fin k),
      ‖b - A.toEuclideanLin x‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 ≤
        ‖b - A.toEuclideanLin (x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin z)‖ ^ 2 +
          lam ^ 2 * ‖z‖ ^ 2) :
    x = hybridFaflsqrIterate A b x₀ M k lam := by
  have hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j := fun j hj ↦ hnb.beta_pos hj
  have hy_min : ∀ z : EuclideanSpace ℝ (Fin k),
      hybridFaflsqrObjective A b x₀ M k lam y ≤ hybridFaflsqrObjective A b x₀ M k lam z := by
    intro z; rw [hybridFaflsqrObjective_eq_full hβ, hybridFaflsqrObjective_eq_full hβ, ← hx]
    exact hmin z
  have hy_eq : y = hybridFaflsqrCoeff A b x₀ M k lam :=
    (hybridFaflsqrCoeff_unique_minimizer_of_noBreakdown hnb lam y).mp
      (le_antisymm (hy_min _)
        ((isLeast_hybridFaflsqrObjective_of_noBreakdown hnb lam).2 ⟨y, rfl⟩))
  rw [hx, hy_eq, hybridFaflsqrIterate_def]

/-- **Existence and uniqueness of the Hybrid FaFLSQR iterate.** Under
`FFGKNoBreakdown A b x₀ M k`, for every `lam : ℝ`, there exists a unique point $x = x_0 + Z_k y$
minimizing `‖b - A x‖² + lam² ‖y‖²`. -/
theorem hybridFaflsqrIterate_existsUnique_minimizer {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) (lam : ℝ) :
    ∃! x : EuclideanSpace ℝ (Fin n), ∃ y : EuclideanSpace ℝ (Fin k),
      x = x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y ∧
      ∀ z : EuclideanSpace ℝ (Fin k),
        ‖b - A.toEuclideanLin x‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 ≤
          ‖b - A.toEuclideanLin (x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin z)‖ ^ 2 +
            lam ^ 2 * ‖z‖ ^ 2 := by
  have hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j := fun j hj ↦ hnb.beta_pos hj
  refine ⟨hybridFaflsqrIterate A b x₀ M k lam,
    ⟨hybridFaflsqrCoeff A b x₀ M k lam, rfl, fun z ↦ ?_⟩, ?_⟩
  · rw [hybridFaflsqrIterate_def, ← hybridFaflsqrObjective_eq_full hβ,
      ← hybridFaflsqrObjective_eq_full hβ]
    exact (isLeast_hybridFaflsqrObjective_of_noBreakdown hnb lam).2 ⟨z, rfl⟩
  · rintro x ⟨y, hx, hmin⟩
    exact hybridFaflsqrIterate_unique_minimizer hnb lam hx hmin

end HybridFaFLSQR

end Papers.arxiv_2506_19666
