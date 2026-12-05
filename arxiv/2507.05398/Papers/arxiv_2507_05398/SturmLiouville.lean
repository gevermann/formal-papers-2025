module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. H. M. Rashid, "Certain Upper Bounds on
the A-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications",
arXiv:2507.05398 (v1), https://arxiv.org/abs/2507.05398v1. Original paper copyright (c) 2025
M. H. M. Rashid, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2507_05398/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SemiHilbert

import Papers.arxiv_2507_05398.UpperBounds

/-!
# Discretized Sturm–Liouville and Discrete Dirichlet Laplacian Operators

This module formalizes Subsection 5.1 of M. H. M. Rashid, *Certain Upper Bounds on the
$A$-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications*
(`arXiv:2507.05398v1`, `MOHD-2.tex`, lines 823–870) on `EuclideanSpace ℂ (Fin N)`:

* **Finite-difference grid and diagonal weights**: `Papers.arxiv_2507_05398.gridStep`,
  `Papers.arxiv_2507_05398.diagWeightCLM` (self-adjoint, positive semidefinite for `0 ≤ w`,
  with explicit `A`-adjoint `A⁻¹ T† A` for `0 < w` in
  `Papers.arxiv_2507_05398.hasSemiAdjoint_of_diagWeightCLM_pos` and
  `Papers.arxiv_2507_05398.semiAdjoint_diagWeightCLM_pos`).
* **Discretized Sturm–Liouville and Dirichlet Laplacian operators**:
  `Papers.arxiv_2507_05398.discreteSturmLiouville`,
  `Papers.arxiv_2507_05398.discreteDirichletLaplacian` (`p ≡ 1`, `q ≡ 0`), the `(IN-1)` bounds
  `Papers.arxiv_2507_05398.half_deformedOpSeminorm_le_semiNumericalRadius_discreteSturmLiouville`
  and `Papers.arxiv_2507_05398.semiNumericalRadius_discreteSturmLiouville_le_deformedOpSeminorm`,
  and the weighted fourth-power bound
  `Papers.arxiv_2507_05398.semiNumericalRadius_pow_four_discreteSturmLiouville_le` (`Thm-3.1`).
* **Exact sine eigenbasis and numerical radius**: `Papers.arxiv_2507_05398.discreteSineMode`,
  `Papers.arxiv_2507_05398.discreteSineOrthonormalBasis`, strictly increasing eigenvalues
  `Papers.arxiv_2507_05398.discreteLaplacianEigenvalue`, and exact `A`-numerical radius
  `Papers.arxiv_2507_05398.semiNumericalRadius_discreteDirichletLaplacian` /
  `Papers.arxiv_2507_05398.semiNumericalRadius_discreteDirichletLaplacian_eq_add_cos`.

## Formalization Notes

* **Subsection 5.1 (`arXiv:2507.05398v1`, `MOHD-2.tex`, lines 861–870)**: For `h = 1 / (N + 1)`
  and `w ≡ 1`, `λ_k = 2 h⁻² (1 - cos(k π h))` (`k = 1, …, N`) is strictly increasing on `(0, π)`,
  so its maximum occurs at `k = N` (`2 h⁻² (1 - cos(N π h)) = 2 h⁻² (1 + cos(π h))`) rather than
  `k = 1`. This agrees with `2 h⁻² (1 - cos(π h))` for `N = 1`, while for `N ≥ 2` we have
  `λ_1 < λ_N` (`27` vs. `9` at `N = 2`; see
  `Papers.arxiv_2507_05398.semiNumericalRadius_discreteDirichletLaplacian_two` and
  `Papers.arxiv_2507_05398.semiNumericalRadius_discreteDirichletLaplacian_gt_paper_formula`).
  Also, lines 842–848 display `N + 1` diagonal entries (`2 p_{1/2}` through `2 p_{N+1/2}`) for
  an `N`-point grid; `Papers.arxiv_2507_05398.discreteSturmLiouville` uses the symmetric
  conservative diagonal `p_{j-1/2} + p_{j+1/2}`, matching lines 842–848 when `p ≡ 1`.
-/

public section

namespace Papers.arxiv_2507_05398

open ContinuousLinearMap
open scoped ComplexConjugate ComplexInnerProductSpace InnerProductSpace

/-! ### Discretized Sturm–Liouville Operators and Diagonal Weights -/

/-- Interior finite-difference grid spacing `1 / (N + 1)` on `[0, 1]` with `N` interior nodes. -/
@[expose] noncomputable def gridStep (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

theorem gridStep_def (N : ℕ) : gridStep N = 1 / ((N : ℝ) + 1) := rfl

/-- The finite-difference step `gridStep N` is strictly positive for every `N : ℕ`. -/
theorem gridStep_pos (N : ℕ) : 0 < gridStep N := by rw [gridStep_def]; positivity

@[simp, grind =]
theorem inv_gridStep (N : ℕ) : (gridStep N)⁻¹ = (N : ℝ) + 1 := by
  rw [gridStep_def, one_div, inv_inv]

private theorem isSelfAdjoint_toEuclideanLin_of_conj_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ i j : Fin N, conj (M i j) = M j i) :
    IsSelfAdjoint (Matrix.toEuclideanLin M).toContinuousLinearMap := by
  rw [isSelfAdjoint_iff_isSymmetric]; intro x y
  change ⟪(Matrix.toEuclideanLin M) x, y⟫_ℂ = ⟪x, (Matrix.toEuclideanLin M) y⟫_ℂ
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hM i j]; ring

/-- Diagonal weight operator `diag(w)` acting coordinatewise on `EuclideanSpace ℂ (Fin N)`. -/
@[expose] noncomputable def diagWeightCLM (N : ℕ) (w : Fin N → ℝ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (Matrix.toEuclideanLin (Matrix.diagonal fun j : Fin N ↦ (w j : ℂ))).toContinuousLinearMap

theorem diagWeightCLM_def (N : ℕ) (w : Fin N → ℝ) :
    diagWeightCLM N w =
      (Matrix.toEuclideanLin (Matrix.diagonal fun j : Fin N ↦ (w j : ℂ))).toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem diagWeightCLM_apply (N : ℕ) (w : Fin N → ℝ) (x : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    diagWeightCLM N w x j = (w j : ℂ) * x j := by
  simp [diagWeightCLM_def, Matrix.ofLp_toLpLin, Matrix.mulVec_diagonal]

@[simp, grind =]
theorem diagWeightCLM_const_one (N : ℕ) : diagWeightCLM N (fun _ ↦ 1) = 1 := by ext x j; simp

@[simp, grind =]
theorem diagWeightCLM_comp (N : ℕ) (w₁ w₂ : Fin N → ℝ) :
    diagWeightCLM N w₁ ∘L diagWeightCLM N w₂ = diagWeightCLM N (fun j ↦ w₁ j * w₂ j) := by
  ext x j; simp [mul_assoc]

/-- Every real diagonal weight operator on `EuclideanSpace ℂ (Fin N)` is self-adjoint. -/
theorem isSelfAdjoint_diagWeightCLM (N : ℕ) (w : Fin N → ℝ) :
    IsSelfAdjoint (diagWeightCLM N w) := by
  rw [diagWeightCLM_def]
  refine isSelfAdjoint_toEuclideanLin_of_conj_eq fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- If `w` is pointwise nonnegative, `diagWeightCLM N w` is a positive operator (`0 ≤ A`). -/
theorem nonneg_diagWeightCLM {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j : Fin N, 0 ≤ w j) :
    0 ≤ diagWeightCLM N w := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_diagWeightCLM N w, fun x ↦ ?_⟩
  rw [reApplyInnerSelf]
  have hsum : ⟪diagWeightCLM N w x, x⟫_ℂ = ∑ j : Fin N, ((w j * ‖x j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, RCLike.star_def,
      diagWeightCLM_apply, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc x j * ((w j : ℂ) * conj (x j)) = (w j : ℂ) * (conj (x j) * x j) := by ring
      _ = ((w j * ‖x j‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.conj_mul, Complex.ofReal_mul, Complex.ofReal_pow]; rfl
  rw [hsum, map_sum]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _)

/-- When `w` is strictly positive at every grid node, every operator `T` on
`EuclideanSpace ℂ (Fin N)` admits a `diagWeightCLM N w`-adjoint. -/
theorem hasSemiAdjoint_of_diagWeightCLM_pos {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j : Fin N, 0 < w j)
    (T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    (diagWeightCLM N w).HasSemiAdjoint T := by
  rw [hasSemiAdjoint_def]; rintro _ ⟨x, rfl⟩
  refine ⟨diagWeightCLM N (fun j ↦ (w j)⁻¹) (T.adjoint (diagWeightCLM N w x)), ?_⟩
  ext j; simp only [coe_coe, comp_apply, diagWeightCLM_apply, Complex.ofReal_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hw j).ne'), one_mul]

/-- Explicit similarity formula `T^{\sharp_A} = A⁻¹ T† A` for strictly positive diagonal weights. -/
theorem semiAdjoint_diagWeightCLM_pos {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j : Fin N, 0 < w j)
    (T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    (diagWeightCLM N w).semiAdjoint T =
      diagWeightCLM N (fun j ↦ (w j)⁻¹) ∘L T.adjoint ∘L diagWeightCLM N w := by
  have hcomp := comp_semiAdjoint (hasSemiAdjoint_of_diagWeightCLM_pos hw T)
  have hinv : diagWeightCLM N (fun j ↦ (w j)⁻¹) ∘L diagWeightCLM N w = 1 := by
    rw [diagWeightCLM_comp]; convert diagWeightCLM_const_one N with j
    exact inv_mul_cancel₀ (hw j).ne'
  calc (diagWeightCLM N w).semiAdjoint T
      = (diagWeightCLM N (fun j ↦ (w j)⁻¹) ∘L diagWeightCLM N w) ∘L
          (diagWeightCLM N w).semiAdjoint T := by rw [hinv, one_def, id_comp]
    _ = diagWeightCLM N (fun j ↦ (w j)⁻¹) ∘L
          (diagWeightCLM N w ∘L (diagWeightCLM N w).semiAdjoint T) := comp_assoc _ _ _
    _ = diagWeightCLM N (fun j ↦ (w j)⁻¹) ∘L T.adjoint ∘L diagWeightCLM N w := by
        rw [hcomp, ← comp_assoc]

/-- Symmetric conservative three-point finite-difference Sturm–Liouville operator on
`EuclideanSpace ℂ (Fin N)` with half-grid diffusion coefficients `p : Fin (N + 1) → ℝ` and
interior potential values `q : Fin N → ℝ`. -/
@[expose] noncomputable def discreteSturmLiouville (N : ℕ) (p : Fin (N + 1) → ℝ) (q : Fin N → ℝ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin N ↦
    if i = j then (((gridStep N)⁻¹ ^ 2 * (p i.castSucc + p i.succ) + q i : ℝ) : ℂ)
    else if j.val = i.val + 1 then ((-(gridStep N)⁻¹ ^ 2 * p i.succ : ℝ) : ℂ)
    else if i.val = j.val + 1 then ((-(gridStep N)⁻¹ ^ 2 * p j.succ : ℝ) : ℂ)
    else 0)).toContinuousLinearMap

theorem discreteSturmLiouville_def (N : ℕ) (p : Fin (N + 1) → ℝ) (q : Fin N → ℝ) :
    discreteSturmLiouville N p q =
      (Matrix.toEuclideanLin (Matrix.of fun i j : Fin N ↦
        if i = j then (((gridStep N)⁻¹ ^ 2 * (p i.castSucc + p i.succ) + q i : ℝ) : ℂ)
        else if j.val = i.val + 1 then ((-(gridStep N)⁻¹ ^ 2 * p i.succ : ℝ) : ℂ)
        else if i.val = j.val + 1 then ((-(gridStep N)⁻¹ ^ 2 * p j.succ : ℝ) : ℂ)
        else 0)).toContinuousLinearMap := rfl

/-- Every discretized Sturm–Liouville operator `discreteSturmLiouville N p q` with real
coefficients `p` and `q` is self-adjoint on `EuclideanSpace ℂ (Fin N)`. -/
theorem isSelfAdjoint_discreteSturmLiouville (N : ℕ) (p : Fin (N + 1) → ℝ) (q : Fin N → ℝ) :
    IsSelfAdjoint (discreteSturmLiouville N p q) := by
  rw [discreteSturmLiouville_def]
  refine isSelfAdjoint_toEuclideanLin_of_conj_eq fun i j ↦ ?_
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Complex.conj_ofReal]
  · have hji : j ≠ i := Ne.symm hij
    simp only [eq_false hij, eq_false hji, ↓reduceIte]
    by_cases h1 : j.val = i.val + 1
    · have h2 : i.val ≠ j.val + 1 := by omega
      simp only [eq_true h1, eq_false h2, ↓reduceIte, Complex.conj_ofReal]
    · by_cases h2 : i.val = j.val + 1
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, Complex.conj_ofReal]
      · simp only [eq_false h1, eq_false h2, ↓reduceIte, map_zero]

/-- Constant-coefficient discrete Dirichlet Laplacian (`p ≡ 1`, `q ≡ 0`) on `N` interior grid
points, represented by `(gridStep N)⁻¹ ^ 2` times the `(2, -1, -1)` tridiagonal Toeplitz matrix. -/
@[expose] noncomputable def discreteDirichletLaplacian (N : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin N ↦
    if i = j then ((2 * (gridStep N)⁻¹ ^ 2 : ℝ) : ℂ)
    else if j.val = i.val + 1 ∨ i.val = j.val + 1 then ((-(gridStep N)⁻¹ ^ 2 : ℝ) : ℂ)
    else 0)).toContinuousLinearMap

theorem discreteDirichletLaplacian_def (N : ℕ) :
    discreteDirichletLaplacian N =
      (Matrix.toEuclideanLin (Matrix.of fun i j : Fin N ↦
        if i = j then ((2 * (gridStep N)⁻¹ ^ 2 : ℝ) : ℂ)
        else if j.val = i.val + 1 ∨ i.val = j.val + 1 then ((-(gridStep N)⁻¹ ^ 2 : ℝ) : ℂ)
        else 0)).toContinuousLinearMap := rfl

@[simp, grind =]
theorem discreteSturmLiouville_const_one_zero (N : ℕ) :
    discreteSturmLiouville N (fun _ ↦ 1) (fun _ ↦ 0) = discreteDirichletLaplacian N := by
  rw [discreteSturmLiouville_def, discreteDirichletLaplacian_def]; congr 2; ext i j
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; push_cast; ring
  · simp only [eq_false hij, ↓reduceIte]
    by_cases h1 : j.val = i.val + 1
    · simp only [eq_true h1, true_or, ↓reduceIte]; push_cast; ring
    · by_cases h2 : i.val = j.val + 1
      · simp only [eq_false h1, eq_true h2, or_true, ↓reduceIte]; push_cast; ring
      · simp only [eq_false h1, eq_false h2, or_self, ↓reduceIte]

/-- The discrete Dirichlet Laplacian on `EuclideanSpace ℂ (Fin N)` is self-adjoint. -/
theorem isSelfAdjoint_discreteDirichletLaplacian (N : ℕ) :
    IsSelfAdjoint (discreteDirichletLaplacian N) := by
  rw [← discreteSturmLiouville_const_one_zero]
  exact isSelfAdjoint_discreteSturmLiouville N (fun _ ↦ 1) (fun _ ↦ 0)

/-! ### Exact Sine Eigenbasis and Numerical Radius of the Discrete Dirichlet Laplacian -/

/-- Exact `k`-th eigenvalue `2 h⁻² (1 - cos((k + 1) π h))` (`k : Fin N`, `0`-indexed) of the
discrete Dirichlet Laplacian on `N` interior grid points. -/
@[expose] noncomputable def discreteLaplacianEigenvalue (N : ℕ) (k : Fin N) : ℝ :=
  2 * (gridStep N)⁻¹ ^ 2 * (1 - Real.cos (((k.val : ℝ) + 1) * Real.pi * gridStep N))

theorem discreteLaplacianEigenvalue_def (N : ℕ) (k : Fin N) :
    discreteLaplacianEigenvalue N k =
      2 * (gridStep N)⁻¹ ^ 2 * (1 - Real.cos (((k.val : ℝ) + 1) * Real.pi * gridStep N)) := rfl

/-- Every eigenvalue of `discreteDirichletLaplacian N` is nonnegative. -/
theorem discreteLaplacianEigenvalue_nonneg (N : ℕ) (k : Fin N) :
    0 ≤ discreteLaplacianEigenvalue N k := by
  rw [discreteLaplacianEigenvalue_def]
  have hcos : 0 ≤ 1 - Real.cos (((k.val : ℝ) + 1) * Real.pi * gridStep N) := by
    linarith [Real.cos_le_one (((k.val : ℝ) + 1) * Real.pi * gridStep N)]
  positivity

/-- The eigenvalues `k ↦ discreteLaplacianEigenvalue N k` are strictly increasing on `Fin N`. -/
theorem strictMono_discreteLaplacianEigenvalue (N : ℕ) :
    StrictMono (discreteLaplacianEigenvalue N) := by
  intro k₁ k₂ hk
  rw [discreteLaplacianEigenvalue_def, discreteLaplacianEigenvalue_def]
  have hstep : 0 < gridStep N := gridStep_pos N
  have hpi : 0 < Real.pi := Real.pi_pos
  set θ₁ := ((k₁.val : ℝ) + 1) * Real.pi * gridStep N
  set θ₂ := ((k₂.val : ℝ) + 1) * Real.pi * gridStep N
  have hk_lt : (k₁.val : ℝ) + 1 < (k₂.val : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hk 1
  have hk₂_le : (k₂.val : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    exact_mod_cast le_trans k₂.isLt (Nat.le_succ N)
  have hθ₁_mem : θ₁ ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [show θ₁ = ((k₁.val : ℝ) + 1) / ((N : ℝ) + 1) * Real.pi by
      dsimp [θ₁]; rw [gridStep_def]; ring]
    have hdiv : ((k₁.val : ℝ) + 1) / ((N : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (hk_lt.le.trans hk₂_le)
    nlinarith
  have hθ₂_mem : θ₂ ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [show θ₂ = ((k₂.val : ℝ) + 1) / ((N : ℝ) + 1) * Real.pi by
      dsimp [θ₂]; rw [gridStep_def]; ring]
    have hdiv : ((k₂.val : ℝ) + 1) / ((N : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr hk₂_le
    nlinarith
  have hθ_lt : θ₁ < θ₂ :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hk_lt hpi) hstep
  have hcos_lt : Real.cos θ₂ < Real.cos θ₁ := Real.strictAntiOn_cos hθ₁_mem hθ₂_mem hθ_lt
  have hfac : 0 < 2 * (gridStep N)⁻¹ ^ 2 := by positivity
  nlinarith

/-- Normalized discrete sine mode on `EuclideanSpace ℂ (Fin N)` with `j`-th coordinate
`√(2 / (N + 1)) * sin((k + 1)(j + 1) π / (N + 1))`. -/
@[expose] noncomputable def discreteSineMode (N : ℕ) (k : Fin N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦
    ((Real.sqrt (2 / ((N : ℝ) + 1)) *
      Real.sin (((k.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ)

theorem discreteSineMode_def (N : ℕ) (k : Fin N) :
    discreteSineMode N k =
      WithLp.toLp 2 fun j : Fin N ↦
        ((Real.sqrt (2 / ((N : ℝ) + 1)) *
          Real.sin (((k.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem discreteSineMode_apply (N : ℕ) (k j : Fin N) :
    discreteSineMode N k j =
      ((Real.sqrt (2 / ((N : ℝ) + 1)) *
        Real.sin (((k.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ) :=
  rfl

private def padZeroVec {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) (m : ℕ) : ℂ :=
  if hm : 1 ≤ m ∧ m ≤ N then x ⟨m - 1, by omega⟩ else 0

private theorem discreteDirichletLaplacian_apply_eq_padZeroVec {N : ℕ}
    (x : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    discreteDirichletLaplacian N x j =
      (((gridStep N)⁻¹ ^ 2 : ℝ) : ℂ) *
        (2 * padZeroVec x (j.val + 1) - padZeroVec x j.val - padZeroVec x (j.val + 2)) := by
  rw [discreteDirichletLaplacian_def]
  change (∑ i : Fin N,
      (if j = i then ((2 * (gridStep N)⁻¹ ^ 2 : ℝ) : ℂ)
       else if i.val = j.val + 1 ∨ j.val = i.val + 1 then ((-(gridStep N)⁻¹ ^ 2 : ℝ) : ℂ)
       else 0) * x i) = _
  set s : ℂ := (((gridStep N)⁻¹ ^ 2 : ℝ) : ℂ)
  have hsplit : ∀ i : Fin N,
      (if j = i then ((2 * (gridStep N)⁻¹ ^ 2 : ℝ) : ℂ)
       else if i.val = j.val + 1 ∨ j.val = i.val + 1 then ((-(gridStep N)⁻¹ ^ 2 : ℝ) : ℂ)
       else 0) * x i =
      (if i = j then 2 * s * x i else 0) +
      (if j.val = i.val + 1 then -s * x i else 0) +
      (if i.val = j.val + 1 then -s * x i else 0) := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      have hne : i.val ≠ i.val + 1 := by omega
      simp only [↓reduceIte, hne]; dsimp [s]; push_cast; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [eq_false hij, eq_false hji, ↓reduceIte, zero_add]
      by_cases h1 : i.val = j.val + 1
      · have h2 : j.val ≠ i.val + 1 := by omega
        simp only [eq_true h1, eq_false h2, true_or, ↓reduceIte]; dsimp [s]; push_cast; ring
      · by_cases h2 : j.val = i.val + 1
        · simp only [eq_false h1, eq_true h2, or_true, ↓reduceIte]; dsimp [s]; push_cast; ring
        · simp only [eq_false h1, eq_false h2, or_self, ↓reduceIte]; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hmid : (∑ i : Fin N, if i = j then 2 * s * x i else 0) =
      2 * s * padZeroVec x (j.val + 1) := by
    rw [Finset.sum_ite_eq' Finset.univ j]
    have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ N := ⟨by omega, j.isLt⟩
    simp [padZeroVec, hj]
  have hleft : (∑ i : Fin N, if j.val = i.val + 1 then -s * x i else 0) =
      -s * padZeroVec x j.val := by
    by_cases hj0 : j.val = 0
    · have hsum0 : (∑ i : Fin N, if j.val = i.val + 1 then -s * x i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp only [eq_false (by omega : ¬ j.val = i.val + 1), ↓reduceIte]
      have hpad0 : padZeroVec x j.val = 0 := by
        rw [padZeroVec]; simp only [eq_false (by omega : ¬ (1 ≤ j.val ∧ j.val ≤ N)), ↓reduceDIte]
      rw [hsum0, hpad0, mul_zero]
    · let i₀ : Fin N := ⟨j.val - 1, by omega⟩
      have hi₀ : ∀ i : Fin N, (j.val = i.val + 1) ↔ i = i₀ := fun i ↦ by
        simp [i₀, Fin.ext_iff]; omega
      simp_rw [hi₀]; rw [Finset.sum_ite_eq' Finset.univ i₀]
      have hj1 : 1 ≤ j.val ∧ j.val ≤ N := ⟨by omega, j.isLt.le⟩
      simp [padZeroVec, hj1, i₀]
  have hright : (∑ i : Fin N, if i.val = j.val + 1 then -s * x i else 0) =
      -s * padZeroVec x (j.val + 2) := by
    by_cases hjN : j.val + 1 < N
    · let i₁ : Fin N := ⟨j.val + 1, hjN⟩
      have hi₁ : ∀ i : Fin N, (i.val = j.val + 1) ↔ i = i₁ := fun i ↦ by simp [i₁, Fin.ext_iff]
      simp_rw [hi₁]; rw [Finset.sum_ite_eq' Finset.univ i₁]
      have hj2 : 1 ≤ j.val + 2 ∧ j.val + 2 ≤ N := ⟨by omega, by omega⟩
      simp [padZeroVec, hj2, i₁]
    · have hsum0 : (∑ i : Fin N, if i.val = j.val + 1 then -s * x i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp only [eq_false (by have := i.isLt; omega : ¬ i.val = j.val + 1), ↓reduceIte]
      have hpad0 : padZeroVec x (j.val + 2) = 0 := by
        rw [padZeroVec]
        simp only [eq_false (by omega : ¬ (1 ≤ j.val + 2 ∧ j.val + 2 ≤ N)), ↓reduceDIte]
      rw [hsum0, hpad0, mul_zero]
  rw [hmid, hleft, hright]; ring

private theorem padZeroVec_discreteSineMode (N : ℕ) (k : Fin N) {m : ℕ} (hm : m ≤ N + 1) :
    padZeroVec (discreteSineMode N k) m =
      ((Real.sqrt (2 / ((N : ℝ) + 1)) *
        Real.sin (((k.val : ℝ) + 1) * (m : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ) := by
  rw [padZeroVec]
  split_ifs with hcond
  · have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hcond.1
    rw [discreteSineMode_apply]; simp only [hcast]
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm_eq : m = N + 1 := by omega
      subst hm_eq
      have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
      have harg : ((k.val : ℝ) + 1) * ((N + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1) =
          (((k.val + 1 : ℕ) : ℤ) : ℝ) * Real.pi := by push_cast; field_simp [hM]
      rw [harg, Real.sin_int_mul_pi, mul_zero, Complex.ofReal_zero]

/-- Exact eigenvalue identity `T_h v_k = λ_k v_k` for every discrete sine mode on
`EuclideanSpace ℂ (Fin N)`. -/
theorem discreteDirichletLaplacian_apply_discreteSineMode (N : ℕ) (k : Fin N) :
    discreteDirichletLaplacian N (discreteSineMode N k) =
      (discreteLaplacianEigenvalue N k : ℂ) • discreteSineMode N k := by
  ext j
  rw [discreteDirichletLaplacian_apply_eq_padZeroVec,
    padZeroVec_discreteSineMode N k (by have := j.isLt; omega),
    padZeroVec_discreteSineMode N k (by have := j.isLt; omega),
    padZeroVec_discreteSineMode N k (by have := j.isLt; omega)]
  simp only [PiLp.smul_apply, smul_eq_mul, discreteSineMode_apply, discreteLaplacianEigenvalue_def]
  set M : ℝ := (N : ℝ) + 1; set c : ℝ := Real.sqrt (2 / M)
  set θ : ℝ := ((k.val : ℝ) + 1) * Real.pi / M
  have hθ_step : ((k.val : ℝ) + 1) * Real.pi * gridStep N = θ := by
    dsimp [θ, M]; rw [gridStep_def]; ring
  have ha0 : ((k.val : ℝ) + 1) * (j.val : ℝ) * Real.pi / M = ((j.val : ℝ) + 1) * θ - θ := by
    dsimp [θ]; ring
  have ha1 : ((k.val : ℝ) + 1) * ((j.val + 1 : ℕ) : ℝ) * Real.pi / M =
      ((j.val : ℝ) + 1) * θ := by dsimp [θ]; push_cast; ring
  have ha1' : ((k.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / M = ((j.val : ℝ) + 1) * θ := by
    dsimp [θ]; ring
  have ha2 : ((k.val : ℝ) + 1) * ((j.val + 2 : ℕ) : ℝ) * Real.pi / M =
      ((j.val : ℝ) + 1) * θ + θ := by dsimp [θ]; push_cast; ring
  rw [hθ_step, ha0, ha1, ha1', ha2]
  have htrig : 2 * (c * Real.sin (((j.val : ℝ) + 1) * θ)) -
      c * Real.sin (((j.val : ℝ) + 1) * θ - θ) -
      c * Real.sin (((j.val : ℝ) + 1) * θ + θ) =
      2 * (1 - Real.cos θ) * (c * Real.sin (((j.val : ℝ) + 1) * θ)) := by
    rw [Real.sin_sub, Real.sin_add]; ring
  have hreal : (gridStep N)⁻¹ ^ 2 *
      (2 * (c * Real.sin (((j.val : ℝ) + 1) * θ)) -
        c * Real.sin (((j.val : ℝ) + 1) * θ - θ) -
        c * Real.sin (((j.val : ℝ) + 1) * θ + θ)) =
      (2 * (gridStep N)⁻¹ ^ 2 * (1 - Real.cos θ)) *
        (c * Real.sin (((j.val : ℝ) + 1) * θ)) := by rw [htrig]; ring
  exact_mod_cast hreal

/-- Every discrete sine mode `discreteSineMode N k` has unit Euclidean norm. -/
theorem norm_discreteSineMode (N : ℕ) (k : Fin N) : ‖discreteSineMode N k‖ = 1 := by
  set M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set θ : ℝ := ((k.val : ℝ) + 1) * Real.pi / M
  have hk_lt_M : (k.val : ℝ) + 1 < M := by dsimp [M]; exact_mod_cast Nat.lt_succ_of_le k.isLt
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by dsimp [θ]; rw [div_lt_iff₀ hM_pos]; nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
  have htele : ∀ m : ℕ, 2 * Real.sin θ * Real.cos (2 * ((m : ℝ) + 1) * θ) =
      Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * θ) - Real.sin ((2 * (m : ℝ) + 1) * θ) := fun m ↦ by
    push_cast
    rw [show (2 * ((m : ℝ) + 1) + 1) * θ = (2 * ((m : ℝ) + 1) * θ) + θ by ring,
      show (2 * (m : ℝ) + 1) * θ = (2 * ((m : ℝ) + 1) * θ) - θ by ring,
      Real.sin_add, Real.sin_sub]
    ring
  have hcos_sum : ∑ m ∈ Finset.range N, Real.cos (2 * ((m : ℝ) + 1) * θ) = -1 := by
    have hmul : 2 * Real.sin θ * ∑ m ∈ Finset.range N, Real.cos (2 * ((m : ℝ) + 1) * θ) =
        2 * Real.sin θ * (-1) := by
      rw [Finset.mul_sum]; simp_rw [htele]
      rw [Finset.sum_range_sub (fun m : ℕ ↦ Real.sin ((2 * (m : ℝ) + 1) * θ)) N]
      have htop : (2 * (N : ℝ) + 1) * θ = -θ + (k.val + 1) • (2 * Real.pi) := by
        have hMθ : M * θ = ((k.val : ℝ) + 1) * Real.pi := by dsimp [θ]; field_simp [hM_pos.ne']
        rw [nsmul_eq_mul]; push_cast; dsimp [M] at hMθ; linarith
      have hsin_top : Real.sin ((2 * (N : ℝ) + 1) * θ) = -Real.sin θ := by
        rw [htop, (Real.sin_periodic.nsmul (k.val + 1)) (-θ), Real.sin_neg]
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hsin_top]; ring
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_ne) hmul
  have hsin_sq_sum : ∑ j : Fin N, 2 * Real.sin (((j.val : ℝ) + 1) * θ) ^ 2 = M := by
    have hdouble : ∀ α : ℝ, 2 * Real.sin α ^ 2 = 1 - Real.cos (2 * α) := fun α ↦ by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    simp_rw [hdouble]
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ 1 - Real.cos (2 * (((m : ℝ) + 1) * θ))) N]
    simp_rw [show ∀ m : ℕ, 2 * (((m : ℝ) + 1) * θ) = 2 * ((m : ℝ) + 1) * θ from fun _ ↦ by ring]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      hcos_sum]
    dsimp [M]; ring
  have hsq : ‖discreteSineMode N k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : Fin N, ‖(discreteSineMode N k).ofLp j‖ ^ 2 =
        (1 / M) * ∑ j : Fin N, 2 * Real.sin (((j.val : ℝ) + 1) * θ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [discreteSineMode_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 / M),
        show ((k.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1) =
          ((j.val : ℝ) + 1) * θ by dsimp [θ, M]; ring]
      ring
    rw [hsum, hsin_sq_sum]; field_simp [hM_pos.ne']
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (discreteSineMode N k)])

/-- The discrete sine modes `k ↦ discreteSineMode N k` form an orthonormal family in
`EuclideanSpace ℂ (Fin N)`. -/
theorem orthonormal_discreteSineMode (N : ℕ) : Orthonormal ℂ (discreteSineMode N) := by
  rw [orthonormal_iff_ite]; intro k₁ k₂
  by_cases hk : k₁ = k₂
  · subst hk; simp [inner_self_eq_norm_sq_to_K, norm_discreteSineMode]
  · simp only [hk, ↓reduceIte]
    have hsa := (isSelfAdjoint_discreteDirichletLaplacian N).isSymmetric
      (discreteSineMode N k₁) (discreteSineMode N k₂)
    change ⟪discreteDirichletLaplacian N (discreteSineMode N k₁), discreteSineMode N k₂⟫_ℂ =
      ⟪discreteSineMode N k₁, discreteDirichletLaplacian N (discreteSineMode N k₂)⟫_ℂ at hsa
    rw [discreteDirichletLaplacian_apply_discreteSineMode,
      discreteDirichletLaplacian_apply_discreteSineMode,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsa
    have hsub : (((discreteLaplacianEigenvalue N k₁ -
        discreteLaplacianEigenvalue N k₂ : ℝ) : ℂ)) *
        ⟪discreteSineMode N k₁, discreteSineMode N k₂⟫_ℂ = 0 := by
      push_cast; linear_combination hsa
    have hne : discreteLaplacianEigenvalue N k₁ ≠ discreteLaplacianEigenvalue N k₂ :=
      (strictMono_discreteLaplacianEigenvalue N).injective.ne hk
    have hneC : (((discreteLaplacianEigenvalue N k₁ -
        discreteLaplacianEigenvalue N k₂ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    exact (mul_eq_zero.mp hsub).resolve_left hneC

/-- Orthonormal eigenbasis of `EuclideanSpace ℂ (Fin N)` consisting of the normalized discrete
sine modes `discreteSineMode N`. -/
noncomputable def discreteSineOrthonormalBasis (N : ℕ) :
    OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
  (basisOfLinearIndependentOfCardEqFinrank' (discreteSineMode N)
    (orthonormal_discreteSineMode N).linearIndependent
    ((Fintype.card_fin N).trans
      (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := N)).symm)).toOrthonormalBasis
    (by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank']
      exact orthonormal_discreteSineMode N)

@[simp, grind =]
theorem discreteSineOrthonormalBasis_apply (N : ℕ) (k : Fin N) :
    discreteSineOrthonormalBasis N k = discreteSineMode N k := by
  rw [discreteSineOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank']

private theorem inner_discreteDirichletLaplacian_eq_sum {N : ℕ}
    (x : EuclideanSpace ℂ (Fin N)) :
    ⟪x, discreteDirichletLaplacian N x⟫_ℂ =
      ∑ k : Fin N,
        ((discreteLaplacianEigenvalue N k *
          ‖⟪discreteSineOrthonormalBasis N k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  set b := discreteSineOrthonormalBasis N
  conv_lhs => rw [← b.sum_repr' x]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, discreteSineOrthonormalBasis_apply,
    discreteDirichletLaplacian_apply_discreteSineMode, ← discreteSineOrthonormalBasis_apply,
    smul_smul, inner_smul_right, sum_inner]
  have horth : ∑ j : Fin N, ⟪⟪b j, x⟫_ℂ • b j, b k⟫_ℂ = conj ⟪b k, x⟫_ℂ := by
    have hterm : ∀ j : Fin N, ⟪⟪b j, x⟫_ℂ • b j, b k⟫_ℂ =
        if j = k then conj ⟪b k, x⟫_ℂ else 0 := fun j ↦ by
      rw [inner_smul_left, b.inner_eq_ite j k]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    simp_rw [hterm]; simp
  rw [horth]
  calc (⟪b k, x⟫_ℂ * (discreteLaplacianEigenvalue N k : ℂ)) * conj ⟪b k, x⟫_ℂ
      = (discreteLaplacianEigenvalue N k : ℂ) * (conj ⟪b k, x⟫_ℂ * ⟪b k, x⟫_ℂ) := by ring
    _ = ((discreteLaplacianEigenvalue N k * ‖⟪b k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.conj_mul, Complex.ofReal_mul, Complex.ofReal_pow]; rfl

/-- The discrete Dirichlet Laplacian on `EuclideanSpace ℂ (Fin N)` is positive semidefinite. -/
theorem nonneg_discreteDirichletLaplacian (N : ℕ) :
    0 ≤ discreteDirichletLaplacian N := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_discreteDirichletLaplacian N, fun x ↦ ?_⟩
  rw [reApplyInnerSelf, inner_re_symm, inner_discreteDirichletLaplacian_eq_sum x, map_sum]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (discreteLaplacianEigenvalue_nonneg N k) (sq_nonneg _)

/-- Exact `A`-numerical radius of `discreteDirichletLaplacian N` for unit weight `A = 1` and
`1 ≤ N`: the maximum eigenvalue is attained at `k = N`, yielding
`2 * (gridStep N)⁻¹ ^ 2 * (1 - cos(N * π * gridStep N))`. -/
theorem semiNumericalRadius_discreteDirichletLaplacian {N : ℕ} (hN : 1 ≤ N) :
    (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)).semiNumericalRadius
        (discreteDirichletLaplacian N) =
      2 * (gridStep N)⁻¹ ^ 2 * (1 - Real.cos ((N : ℝ) * Real.pi * gridStep N)) := by
  rw [semiNumericalRadius_one_left]
  let kMax : Fin N := ⟨N - 1, by omega⟩
  have hcast : ((kMax.val : ℝ) + 1) = (N : ℝ) := by
    dsimp [kMax]; exact_mod_cast Nat.sub_add_cancel hN
  rw [← hcast, ← discreteLaplacianEigenvalue_def]
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff (discreteLaplacianEigenvalue_nonneg N kMax)]; intro x hx
    rw [inner_discreteDirichletLaplacian_eq_sum x, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (discreteLaplacianEigenvalue_nonneg N k) (sq_nonneg _))]
    have hparseval : ∑ k : Fin N, ‖⟪discreteSineOrthonormalBasis N k, x⟫_ℂ‖ ^ 2 = 1 := by
      rw [(discreteSineOrthonormalBasis N).sum_sq_norm_inner_right x, hx, one_pow]
    calc ∑ k : Fin N,
          discreteLaplacianEigenvalue N k * ‖⟪discreteSineOrthonormalBasis N k, x⟫_ℂ‖ ^ 2
        ≤ ∑ k : Fin N,
            discreteLaplacianEigenvalue N kMax * ‖⟪discreteSineOrthonormalBasis N k, x⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            ((strictMono_discreteLaplacianEigenvalue N).monotone
              (by simp [kMax, Fin.le_def]; omega)) (sq_nonneg _)
      _ = discreteLaplacianEigenvalue N kMax *
            ∑ k : Fin N, ‖⟪discreteSineOrthonormalBasis N k, x⟫_ℂ‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = discreteLaplacianEigenvalue N kMax := by rw [hparseval, mul_one]
  · set v := discreteSineMode N kMax
    have hv : ‖v‖ = 1 := norm_discreteSineMode N kMax
    have hle := (discreteDirichletLaplacian N).norm_inner_apply_self_le_numericalRadius v
    rw [discreteDirichletLaplacian_apply_discreteSineMode, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (discreteLaplacianEigenvalue_nonneg N kMax)] at hle
    linarith

/-- Equivalent cosine-sum form `2 * (gridStep N)⁻¹ ^ 2 * (1 + cos(π * gridStep N))` of the exact
numerical radius of `discreteDirichletLaplacian N` for `1 ≤ N`. -/
theorem semiNumericalRadius_discreteDirichletLaplacian_eq_add_cos {N : ℕ} (hN : 1 ≤ N) :
    (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)).semiNumericalRadius
        (discreteDirichletLaplacian N) =
      2 * (gridStep N)⁻¹ ^ 2 * (1 + Real.cos (Real.pi * gridStep N)) := by
  rw [semiNumericalRadius_discreteDirichletLaplacian hN]
  have harg : (N : ℝ) * Real.pi * gridStep N = Real.pi - Real.pi * gridStep N := by
    rw [gridStep_def]; have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hM]; ring
  rw [harg, Real.cos_pi_sub]; ring

/-- For `N = 1`, `k = N = 1`, so `semiNumericalRadius (discreteDirichletLaplacian 1) = 8` and
coincides with `2 * (gridStep 1)⁻¹ ^ 2 * (1 - cos(π * gridStep 1))`. -/
theorem semiNumericalRadius_discreteDirichletLaplacian_one :
    (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)).semiNumericalRadius
        (discreteDirichletLaplacian 1) = 8 := by
  rw [semiNumericalRadius_discreteDirichletLaplacian_eq_add_cos le_rfl, inv_gridStep,
    show Real.pi * gridStep 1 = Real.pi / 2 by rw [gridStep_def]; norm_num; ring,
    Real.cos_pi_div_two]
  norm_num

/-- Counterexample witness at `N = 2`: the exact numerical radius of `discreteDirichletLaplacian 2`
equals `27`. -/
theorem semiNumericalRadius_discreteDirichletLaplacian_two :
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).semiNumericalRadius
        (discreteDirichletLaplacian 2) = 27 := by
  rw [semiNumericalRadius_discreteDirichletLaplacian_eq_add_cos (by decide : 1 ≤ 2), inv_gridStep,
    show Real.pi * gridStep 2 = Real.pi / 3 by rw [gridStep_def]; norm_num; ring,
    Real.cos_pi_div_three]
  norm_num

/-- At `N = 2`, the `k = 1` eigenvalue expression
`2 * (gridStep 2)⁻¹ ^ 2 * (1 - cos(π * gridStep 2))` evaluates to `9` rather than `27`. -/
theorem discreteLaplacianEigenvalue_two_zero :
    2 * (gridStep 2)⁻¹ ^ 2 * (1 - Real.cos (Real.pi * gridStep 2)) = 9 := by
  rw [inv_gridStep, show Real.pi * gridStep 2 = Real.pi / 3 by rw [gridStep_def]; norm_num; ring,
    Real.cos_pi_div_three]
  norm_num

/-- For every grid size `N ≥ 2`, the `k = 1` formula `2 h⁻² (1 - cos(π h))` is strictly smaller
than the true `A`-numerical radius of `discreteDirichletLaplacian N` (`λ_1 < λ_N`). -/
theorem semiNumericalRadius_discreteDirichletLaplacian_gt_paper_formula {N : ℕ} (hN : 2 ≤ N) :
    2 * (gridStep N)⁻¹ ^ 2 * (1 - Real.cos (Real.pi * gridStep N)) <
      (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)).semiNumericalRadius
        (discreteDirichletLaplacian N) := by
  rw [semiNumericalRadius_discreteDirichletLaplacian (by omega)]
  let k₀ : Fin N := ⟨0, by omega⟩
  let kMax : Fin N := ⟨N - 1, by omega⟩
  have hk : k₀ < kMax := by simp [k₀, kMax, Fin.lt_def]; omega
  have hlt := strictMono_discreteLaplacianEigenvalue N hk
  rw [discreteLaplacianEigenvalue_def, discreteLaplacianEigenvalue_def] at hlt
  have h0 : ((k₀.val : ℝ) + 1) * Real.pi * gridStep N = Real.pi * gridStep N := by simp [k₀]
  have hMax : ((kMax.val : ℝ) + 1) = (N : ℝ) := by
    dsimp [kMax]; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  rwa [h0, hMax] at hlt

/-- For every grid size `N ≥ 2`, `semiNumericalRadius (discreteDirichletLaplacian N)` is unequal to
`2 * (gridStep N)⁻¹ ^ 2 * (1 - cos(π * gridStep N))`. -/
theorem semiNumericalRadius_discreteDirichletLaplacian_ne_paper_formula {N : ℕ} (hN : 2 ≤ N) :
    (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)).semiNumericalRadius
        (discreteDirichletLaplacian N) ≠
      2 * (gridStep N)⁻¹ ^ 2 * (1 - Real.cos (Real.pi * gridStep N)) :=
  (semiNumericalRadius_discreteDirichletLaplacian_gt_paper_formula hN).ne'

/-- Lower `A`-numerical radius bound `(1 / 2) * ‖T_h‖_A ≤ w_A(T_h)` for the discretized
Sturm–Liouville operator `discreteSturmLiouville N p q` with strictly positive diagonal weight
`diagWeightCLM N w` (eq. `(IN-1)`). -/
theorem half_deformedOpSeminorm_le_semiNumericalRadius_discreteSturmLiouville
    {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j : Fin N, 0 < w j)
    (p : Fin (N + 1) → ℝ) (q : Fin N → ℝ) :
    let A := diagWeightCLM N w
    let T := discreteSturmLiouville N p q
    (1 / 2) * A.deformedOpSeminorm T ≤ A.semiNumericalRadius T :=
  ContinuousLinearMap.half_deformedOpSeminorm_le_semiNumericalRadius
    (nonneg_diagWeightCLM fun j ↦ (hw j).le)
    ((hasSemiAdjoint_of_diagWeightCLM_pos hw (discreteSturmLiouville N p q)).isSemiBounded
      (nonneg_diagWeightCLM fun j ↦ (hw j).le))

/-- Upper `A`-numerical radius bound `w_A(T_h) ≤ ‖T_h‖_A` for the discretized Sturm–Liouville
operator `discreteSturmLiouville N p q` with strictly positive diagonal weight `diagWeightCLM N w`
(eq. `(IN-1)`). -/
theorem semiNumericalRadius_discreteSturmLiouville_le_deformedOpSeminorm
    {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j : Fin N, 0 < w j)
    (p : Fin (N + 1) → ℝ) (q : Fin N → ℝ) :
    let A := diagWeightCLM N w
    let T := discreteSturmLiouville N p q
    A.semiNumericalRadius T ≤ A.deformedOpSeminorm T :=
  ContinuousLinearMap.semiNumericalRadius_le_deformedOpSeminorm
    (nonneg_diagWeightCLM fun j ↦ (hw j).le)
    ((hasSemiAdjoint_of_diagWeightCLM_pos hw (discreteSturmLiouville N p q)).isSemiBounded
      (nonneg_diagWeightCLM fun j ↦ (hw j).le))

/-- Weighted fourth-power `A`-numerical radius bound for the discretized Sturm–Liouville operator
`discreteSturmLiouville N p q` with strictly positive diagonal weight `diagWeightCLM N w` for
`α ∈ [0, 1]` and `0 ≤ β`. -/
theorem semiNumericalRadius_pow_four_discreteSturmLiouville_le {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ j : Fin N, 0 < w j) (p : Fin (N + 1) → ℝ) (q : Fin N → ℝ) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 ≤ β) :
    let A := diagWeightCLM N w
    let T := discreteSturmLiouville N p q
    A.semiNumericalRadius T ^ 4 ≤
      ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (16 * (1 + β)) *
        A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (8 * (1 + β)) *
        A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) *
        A.semiNumericalRadius (T ^ 2) :=
  semiNumericalRadius_pow_four_le_add_mul (nonneg_diagWeightCLM fun j ↦ (hw j).le)
    (hasSemiAdjoint_of_diagWeightCLM_pos hw (discreteSturmLiouville N p q)) hα hβ

end Papers.arxiv_2507_05398
