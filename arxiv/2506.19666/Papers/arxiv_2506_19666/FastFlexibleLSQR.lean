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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2506_19666.FastFlexibleGK

import Papers.arxiv_2506_19666.FastFlexibleGKOrthogonality

/-!
# Fast Flexible LSQR: Projected Least-Squares Formulation and Optimality

Formalization of the direct projected least-squares formulation and unique residual-norm optimality
of Fast Flexible LSQR (FaFLSQR) from Section 3.3 (`\label{SectionFaFLSQR}`) of Eva Mikušová and
Iveta Hnětynková, "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale
Regularization" (`arXiv:2506.19666v1`):

1. **Projected residual identity**: when $\beta_0, \dots, \beta_k > 0$, column orthonormality of
   $U_{k+1}$ reduces `‖b - A(x₀ + Z_k y)‖` to `‖N_{k+} y - β₀ e₀‖`.
2. **FaFLSQR coefficients and iterates (`\eqref{solutionFaFLSQR}`,
   `\eqref{projectedProblemFaFLSQR}`)**: `faflsqrCoeff` solves `N_{k+} y ≈ β₀ e₀` via `Matrix.pinv`,
   and `faflsqrIterate` recovers `x_k = x₀ + Z_k y_k`.
3. **Existence and uniqueness**: under `FFGKNoBreakdown A b x₀ M k`, `Z_k` has full column rank
   and `faflsqrIterate` is the unique minimizer of `‖b - A x‖` over
   $x_0 + \mathrm{span}\{z_0, \dots, z_{k-1}\}$.

## Main declarations

* `Papers.«arxiv-2506.19666».faflsqrCoeff`, `Papers.«arxiv-2506.19666».faflsqrIterate`,
  `Papers.«arxiv-2506.19666».range_ffgkZMat_eq_span`.
* `Papers.«arxiv-2506.19666».faflsqrCoeff_isLeastSquaresSol`,
  `Papers.«arxiv-2506.19666».faflsqrIterate_sub_mem_span`,
  `Papers.«arxiv-2506.19666».faflsqr_norm_residual_eq`.
* `Papers.«arxiv-2506.19666».ffgkZMat_toEuclideanLin_injective`,
  `Papers.«arxiv-2506.19666».faflsqrCoeff_unique`,
  `Papers.«arxiv-2506.19666».norm_residual_faflsqrIterate_le`,
  `Papers.«arxiv-2506.19666».faflsqrIterate_isLeast_norm_residual`,
  `Papers.«arxiv-2506.19666».faflsqrIterate_unique_minimizer`,
  `Papers.«arxiv-2506.19666».faflsqrIterate_existsUnique_minimizer`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 3.3 (`\label{SectionFaFLSQR}`):
* `\eqref{solutionFaFLSQR}`: `faflsqrIterate`, `faflsqrIterate_isLeast_norm_residual`,
  `faflsqrIterate_unique_minimizer`, `faflsqrIterate_existsUnique_minimizer`.
* `\eqref{projectedProblemFaFLSQR}`: `faflsqrCoeff`, `faflsqrCoeff_isLeastSquaresSol`,
  `faflsqrCoeff_unique`, `faflsqr_norm_residual_eq`.

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

section Helpers

private lemma toEuclideanLin_mul_same_apply {p q r : ℕ}
    (M₁ : Matrix (Fin p) (Fin q) ℝ) (M₂ : Matrix (Fin q) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    (M₁ * M₂).toEuclideanLin v = M₁.toEuclideanLin (M₂.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

end Helpers

section ProjectedLeastSquares

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Canonical FaFLSQR projected coefficient vector $y_k = N_{k+}^+ (\beta_0 e_0) \in \mathbb{R}^k$
solving the reduced least-squares problem. -/
noncomputable def faflsqrCoeff (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  (ffgkNMat A b x₀ M k).pinv.toEuclideanLin
    (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1)

/-- Definitional formula for `faflsqrCoeff`. -/
theorem faflsqrCoeff_def (k : ℕ) :
    faflsqrCoeff A b x₀ M k =
      (ffgkNMat A b x₀ M k).pinv.toEuclideanLin
        (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) := by rfl

/-- The $k$-th FaFLSQR approximate solution $x_k = x_0 + Z_k y_k \in \mathbb{R}^n$. -/
noncomputable def faflsqrIterate (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin (faflsqrCoeff A b x₀ M k)

/-- Definitional formula for `faflsqrIterate`. -/
theorem faflsqrIterate_def (k : ℕ) :
    faflsqrIterate A b x₀ M k =
      x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin (faflsqrCoeff A b x₀ M k) := by rfl

@[simp, grind =] theorem faflsqrIterate_zero :
    faflsqrIterate A b x₀ M 0 = x₀ := by
  have hc : faflsqrCoeff A b x₀ M 0 = 0 := Subsingleton.elim _ _
  rw [faflsqrIterate_def, hc, map_zero, add_zero]

/-- The column range of `ffgkZMat A b x₀ M k` equals `span {z_0, ..., z_{k-1}}`. -/
theorem range_ffgkZMat_eq_span (k : ℕ) :
    LinearMap.range (ffgkZMat A b x₀ M k).toEuclideanLin =
      Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) := by
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    rw [ffgkZMat_toEuclideanLin_eq_sum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨WithLp.toLp 2 c, ?_⟩
    rw [ffgkZMat_toEuclideanLin_eq_sum]

/-- `faflsqrCoeff A b x₀ M k` is a Euclidean least-squares solution of
$N_{k+} y \approx \beta_0 e_0$. -/
theorem faflsqrCoeff_isLeastSquaresSol (k : ℕ) :
    (ffgkNMat A b x₀ M k).IsLeastSquaresSol
      (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) (faflsqrCoeff A b x₀ M k) := by
  rw [faflsqrCoeff_def]
  exact Matrix.isLeastSquaresSol_pinv _ _

/-- The displacement `faflsqrIterate A b x₀ M k - x₀` lies in `span {z_0, ..., z_{k-1}}`. -/
theorem faflsqrIterate_sub_mem_span (k : ℕ) :
    faflsqrIterate A b x₀ M k - x₀ ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) := by
  rw [faflsqrIterate_def, add_sub_cancel_left, ← range_ffgkZMat_eq_span]
  exact ⟨faflsqrCoeff A b x₀ M k, rfl⟩

variable {A} {b} {x₀} {M}

/-- **Projected FaFLSQR residual identity.** When $\beta_j > 0$ for all $j \le k$,
`‖b - A (x₀ + Z_k y)‖ = ‖N_{k+} y - β₀ e₀‖`. -/
theorem faflsqr_norm_residual_eq {k : ℕ}
    (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) (y : EuclideanSpace ℝ (Fin k)) :
    ‖b - A.toEuclideanLin (x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y)‖ =
      ‖(ffgkNMat A b x₀ M k).toEuclideanLin y -
        ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1‖ := by
  have hr₀ : b - A.toEuclideanLin x₀ =
      (ffgkUMat A b x₀ M (k + 1)).toEuclideanLin
        (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) := by
    rw [map_smul, ffgkUMat_toEuclideanLin_single, Fin.val_zero,
      ffgk_beta_smul_u_zero A b x₀ M (hβ 0 (Nat.zero_le k)).ne']
  have hAZ : A.toEuclideanLin ((ffgkZMat A b x₀ M k).toEuclideanLin y) =
      (ffgkUMat A b x₀ M (k + 1)).toEuclideanLin ((ffgkNMat A b x₀ M k).toEuclideanLin y) := by
    rw [← toEuclideanLin_mul_same_apply, ffgk_mul_ZMat A b x₀ M hβ, toEuclideanLin_mul_same_apply]
  have hres : b - A.toEuclideanLin (x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y) =
      (ffgkUMat A b x₀ M (k + 1)).toEuclideanLin
        (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1 -
          (ffgkNMat A b x₀ M k).toEuclideanLin y) := by
    rw [map_add, sub_add_eq_sub_sub, hr₀, hAZ, map_sub]
  rw [hres, ffgkUMat_norm_toEuclideanLin A b x₀ M hβ, norm_sub_rev]

/-- Under `FFGKNoBreakdown A b x₀ M k`, `(ffgkZMat A b x₀ M k).toEuclideanLin` is injective. -/
theorem ffgkZMat_toEuclideanLin_injective {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) :
    Function.Injective (ffgkZMat A b x₀ M k).toEuclideanLin := by
  have hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j := fun j hj ↦ hnb.beta_pos hj
  have hU : Function.Injective (ffgkUMat A b x₀ M (k + 1)).toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2
      ((ffgkUMat_isUnitaryCols A b x₀ M hβ).mulVec_injective (congrArg WithLp.ofLp hxy))
  have hUN : Function.Injective
      (ffgkUMat A b x₀ M (k + 1) * ffgkNMat A b x₀ M k).toEuclideanLin := by
    have hcomp :
        (ffgkUMat A b x₀ M (k + 1) * ffgkNMat A b x₀ M k).toEuclideanLin =
          (ffgkUMat A b x₀ M (k + 1)).toEuclideanLin.comp
            (ffgkNMat A b x₀ M k).toEuclideanLin := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp]
    exact hU.comp (ffgkNMat_toEuclideanLin_injective A b x₀ M hnb)
  have hAZ : Function.Injective
      (A.toEuclideanLin.comp (ffgkZMat A b x₀ M k).toEuclideanLin) := by
    have hcomp :
        A.toEuclideanLin.comp (ffgkZMat A b x₀ M k).toEuclideanLin =
          (A * ffgkZMat A b x₀ M k).toEuclideanLin := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, ffgk_mul_ZMat A b x₀ M hβ]
    exact hUN
  rw [LinearMap.coe_comp] at hAZ
  exact Function.Injective.of_comp hAZ

/-- Under `FFGKNoBreakdown A b x₀ M k`, `faflsqrCoeff A b x₀ M k` is the unique least-squares
solution of $N_{k+} y \approx \beta_0 e_0$. -/
theorem faflsqrCoeff_unique {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) {y : EuclideanSpace ℝ (Fin k)}
    (hy : (ffgkNMat A b x₀ M k).IsLeastSquaresSol
      (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) y) :
    y = faflsqrCoeff A b x₀ M k := by
  have heq : (ffgkNMat A b x₀ M k).toEuclideanLin y =
      (ffgkNMat A b x₀ M k).toEuclideanLin (faflsqrCoeff A b x₀ M k) := by
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hy,
      Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
        (faflsqrCoeff_isLeastSquaresSol A b x₀ M k)]
  exact ffgkNMat_toEuclideanLin_injective A b x₀ M hnb heq

/-- When $\beta_j > 0$ for all $j \le k$, `faflsqrIterate A b x₀ M k` attains residual norm at
most that of any vector in $x_0 + \mathrm{span}\{z_0, \dots, z_{k-1}\}$. -/
theorem norm_residual_faflsqrIterate_le {k : ℕ}
    (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j)) :
    ‖b - A.toEuclideanLin (faflsqrIterate A b x₀ M k)‖ ≤ ‖b - A.toEuclideanLin x‖ := by
  rw [← range_ffgkZMat_eq_span] at hx
  rcases hx with ⟨y, hy⟩
  have hx_eq : x = x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y := by
    rw [hy, add_sub_cancel]
  rw [faflsqrIterate_def, hx_eq, faflsqr_norm_residual_eq hβ, faflsqr_norm_residual_eq hβ]
  exact faflsqrCoeff_isLeastSquaresSol A b x₀ M k y

/-- **FaFLSQR least-squares optimality.** When $\beta_j > 0$ for all $j \le k$,
`faflsqrIterate A b x₀ M k` minimizes `‖b - A x‖` over
$x_0 + \mathrm{span}\{z_0, \dots, z_{k-1}\}$. -/
theorem faflsqrIterate_isLeast_norm_residual {k : ℕ}
    (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) :
    IsLeast
      ((fun x ↦ ‖b - A.toEuclideanLin x‖) ''
        {x | x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j)})
      ‖b - A.toEuclideanLin (faflsqrIterate A b x₀ M k)‖ :=
  ⟨⟨faflsqrIterate A b x₀ M k, faflsqrIterate_sub_mem_span A b x₀ M k, rfl⟩,
    fun _ ⟨_, hx, hfx⟩ ↦ hfx ▸ norm_residual_faflsqrIterate_le hβ hx⟩

/-- **Uniqueness of the FaFLSQR minimizer.** Under `FFGKNoBreakdown A b x₀ M k`, any minimizer
`x` of `‖b - A x‖` in $x_0 + \mathrm{span}\{z_0, \dots, z_{k-1}\}$ equals
`faflsqrIterate A b x₀ M k`. -/
theorem faflsqrIterate_unique_minimizer {k : ℕ}
    (hnb : FFGKNoBreakdown A b x₀ M k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j))
    (hmin : ∀ z : EuclideanSpace ℝ (Fin n),
      z - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) →
        ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin z‖) :
    x = faflsqrIterate A b x₀ M k := by
  have hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j := fun j hj ↦ hnb.beta_pos hj
  rw [← range_ffgkZMat_eq_span] at hx
  rcases hx with ⟨y, hy⟩
  have hx_eq : x = x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y := by
    rw [hy, add_sub_cancel]
  have hy_ls : (ffgkNMat A b x₀ M k).IsLeastSquaresSol
      (ffgkBeta A b x₀ M 0 • EuclideanSpace.single 0 1) y := by
    intro y'
    have hz : x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y' - x₀ ∈
        Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) := by
      rw [add_sub_cancel_left, ← range_ffgkZMat_eq_span]
      exact ⟨y', rfl⟩
    have hle := hmin (x₀ + (ffgkZMat A b x₀ M k).toEuclideanLin y') hz
    rwa [hx_eq, faflsqr_norm_residual_eq hβ, faflsqr_norm_residual_eq hβ] at hle
  rw [hx_eq, faflsqrIterate_def, faflsqrCoeff_unique hnb hy_ls]

/-- **Existence and uniqueness of the FaFLSQR minimizer.** Under `FFGKNoBreakdown A b x₀ M k`,
`faflsqrIterate A b x₀ M k` is the unique minimizer of `‖b - A x‖` over
$x_0 + \mathrm{span}\{z_0, \dots, z_{k-1}\}$. -/
theorem faflsqrIterate_existsUnique_minimizer {k : ℕ} (hnb : FFGKNoBreakdown A b x₀ M k) :
    ∃! x : EuclideanSpace ℝ (Fin n),
      x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) ∧
      ∀ z : EuclideanSpace ℝ (Fin n),
        z - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ ffgkZ A b x₀ M j) →
          ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin z‖ :=
  ⟨faflsqrIterate A b x₀ M k,
    ⟨faflsqrIterate_sub_mem_span A b x₀ M k,
      fun _ hz ↦ norm_residual_faflsqrIterate_le (fun _ hj ↦ hnb.beta_pos hj) hz⟩,
    fun _ ⟨hx, hmin⟩ ↦ faflsqrIterate_unique_minimizer hnb hx hmin⟩

end ProjectedLeastSquares

end Papers.arxiv_2506_19666
