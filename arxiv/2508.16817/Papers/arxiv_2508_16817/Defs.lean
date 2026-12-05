module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xavier Gonzalez, Leo Kozachkov, David M. Zoltowski, Kenneth L. Clarkson, and Scott W. Linderman,
"Predictability Enables Parallelization of Nonlinear State Space Models", arXiv:2508.16817
(2026-02-07 source snapshot), https://arxiv.org/abs/2508.16817. Original paper copyright (c)
2025-2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.BlockSparse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions and Calculus for Parallelizable Nonlinear State Space Models

Finite-horizon Euclidean state-trajectory, residual, merit-function, block-bidiagonal Jacobian,
DEER (Gauss--Newton) iteration, Polyak--Łojasiewicz (PL), and finite-time Largest Lyapunov
Exponent (LLE) regularity definitions and calculus identities for nonlinear state space models
$s_t = f_t(s_{t-1})$ over $\mathbb{R}^D$.

## Main declarations

- **Singular-value bridges (`Papers.arxiv_2508_16817`)**: `minSingularValue_transpose`,
  `minSingularValue_pos_of_isUnit`, `l2_opNorm_inv_eq_inv_minSingularValue`,
  `abs_minSingularValue_sub_le_l2_opNorm`.
- **Trajectory block operations (`Papers.arxiv_2508_16817`)**: `blockVec`, `stackVec`,
  `stackSingle`, `blockVecCLM`, `stackSingleCLM`, `blockVec_toEuclideanLin`.
- **Nonlinear SSM, residual, and merit (`Papers.arxiv_2508_16817`)**: `prevState`, `prevStateCLM`,
  `trueState`, `trueTrajectory`, `residual`, `merit`, `residual_eq_zero_iff`,
  `isMinOn_merit_trueTrajectory`, `isMinOn_merit_univ_iff`.
- **Jacobians, nilpotency, and inverse (`Papers.arxiv_2508_16817`)**: `stepJacobian`,
  `chainProd`, `subdiagMatrix`, `jacMatrix`, `residualJacobian`, `prodBlock_subdiagMatrix_pow`,
  `subdiagMatrix_pow_eq_zero`, `isUnit_jacMatrix`, `jacMatrix_inv_eq_sum_pow`,
  `prodBlock_jacMatrix_inv`, `l2_opNorm_jacMatrix_inv_ge_one`, `minSingularValue_jacMatrix_le_one`,
  `isUnit_residualJacobian`.
- **Calculus and DEER step (`Papers.arxiv_2508_16817`)**: `hasFDerivAt_residual`,
  `hasFDerivAt_merit`, `deerStep`, `deerIter`, `deerStep_fixedPoint`, `blockVec_deerStep_sub_eq`,
  `blockVec_deerStep_eq_linearized`.
- **Conditioning and regularity (`Papers.arxiv_2508_16817`)**: `IsPLOn`, `HasLLERegularityOn`,
  `HasLLERegularity`.

## Source correspondence

- `02_problem_statement.tex`:
  - `\label{eq:nonlinear_seq_model}`: `trueState`, `trueTrajectory`.
  - `\label{eq:residual_and_loss}`: `residual`, `merit`, `residual_eq_zero_iff`,
    `isMinOn_merit_trueTrajectory`, `isMinOn_merit_univ_iff`.
  - `\label{eq:GN_step}`: `deerStep`, `deerIter`, `deerStep_fixedPoint`.
  - `\label{eq:drds}`: `stepJacobian`, `jacMatrix`, `residualJacobian`, `hasFDerivAt_residual`.
- `03_condition.tex`:
  - `\label{eq:PL}`: `IsPLOn`.
  - `\label{eq:LLE_regularity}`: `chainProd`, `HasLLERegularityOn`, `HasLLERegularity`.
- `07_appendix.tex` (Appendices A, B, C, J):
  - `\label{eq:DEER_Scan}`: `blockVec_deerStep_sub_eq`.
  - `\label{section:appendix-Merit_PL}`: `hasFDerivAt_merit`.
  - `\label{eq:N_definition}` and Neumann-series inversion: `subdiagMatrix`,
    `prodBlock_subdiagMatrix_pow`, `subdiagMatrix_pow_eq_zero`, `jacMatrix_inv_eq_sum_pow`,
    `prodBlock_jacMatrix_inv`, `l2_opNorm_jacMatrix_inv_ge_one`.
  - `\label{eq:lds_layer}`: `blockVec_deerStep_eq_linearized`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2508_16817

/-! ### Square and rectangular singular-value bridges -/

noncomputable section SingularValueBridges

/-- Over `ℝ`, transposing a square matrix preserves `Matrix.minSingularValue`. -/
theorem minSingularValue_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Aᵀ.minSingularValue = A.minSingularValue := by
  rw [Matrix.minSingularValue_def, Matrix.minSingularValue_def,
    ← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- Every nonsingular square real matrix on a nonempty index type has strictly positive
`Matrix.minSingularValue`. -/
theorem minSingularValue_pos_of_isUnit {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : 0 < A.minSingularValue := by
  refine A.minSingularValue_pos_iff.mpr ⟨‹Nonempty ι›, ?_⟩
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  refine Function.LeftInverse.injective (g := A⁻¹.toEuclideanLin) fun x ↦ ?_
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul A hdet]
  exact WithLp.ofLp_injective 2 (by simp)

/-- For a nonsingular square real matrix `A` on a nonempty index type,
`‖A⁻¹‖ = A.minSingularValue⁻¹` in the Euclidean `ℓ₂` operator norm. -/
theorem l2_opNorm_inv_eq_inv_minSingularValue {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : ‖A⁻¹‖ = A.minSingularValue⁻¹ := by
  have hpos : 0 < A.minSingularValue := minSingularValue_pos_of_isUnit hA
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hle : ‖A⁻¹‖ ≤ A.minSingularValue⁻¹ := by
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (inv_nonneg.mpr hpos.le) fun y ↦ ?_
    let x : EuclideanSpace ℝ ι := A⁻¹.toEuclideanLin y
    have hAx : A.toEuclideanLin x = y := by
      change A.toEuclideanLin (A⁻¹.toEuclideanLin y) = y
      rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv A hdet]
      exact WithLp.ofLp_injective 2 (by simp)
    exact (le_inv_mul_iff₀ hpos).mpr (by simpa only [hAx] using A.minSingularValue_mul_norm_le x)
  have hge : A.minSingularValue⁻¹ ≤ ‖A⁻¹‖ := by
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) := ⟨Fintype.card ι - 1,
      by rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
    let v : EuclideanSpace ℝ ι := A.toEuclideanLin.rightSingularBasis i₀
    have hv : ‖v‖ = 1 := A.toEuclideanLin.rightSingularBasis.norm_eq_one i₀
    have hAv : ‖A.toEuclideanLin v‖ = A.minSingularValue := by
      rw [Matrix.minSingularValue_def]; exact A.toEuclideanLin.norm_apply_rightSingularBasis i₀
    have hinv : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
      rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul A hdet]
      exact WithLp.ofLp_injective 2 (by simp)
    have hnorm := A⁻¹.l2_opNorm_mulVec (A.toEuclideanLin v)
    change ‖A⁻¹.toEuclideanLin (A.toEuclideanLin v)‖ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin v‖ at hnorm
    rw [hinv, hv, hAv] at hnorm
    exact (inv_le_iff_one_le_mul₀' hpos).mpr (by simpa only [mul_comm] using hnorm)
  exact le_antisymm hle hge

private lemma minSingularValue_le_add_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (X Y : Matrix m n ℝ) :
    X.minSingularValue ≤ Y.minSingularValue + ‖X - Y‖ := by
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) := ⟨Fintype.card n - 1,
    by rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
  let v : EuclideanSpace ℝ n := Y.toEuclideanLin.rightSingularBasis i₀
  have hv : ‖v‖ = 1 := Y.toEuclideanLin.rightSingularBasis.norm_eq_one i₀
  have hYv : ‖Y.toEuclideanLin v‖ = Y.minSingularValue := by
    rw [Matrix.minSingularValue_def]; exact Y.toEuclideanLin.norm_apply_rightSingularBasis i₀
  have hsplit : X.toEuclideanLin v = Y.toEuclideanLin v + (X - Y).toEuclideanLin v := by
    rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
  have hXYv : ‖(X - Y).toEuclideanLin v‖ ≤ ‖X - Y‖ := by
    have h := (X - Y).l2_opNorm_mulVec v
    change ‖(X - Y).toEuclideanLin v‖ ≤ ‖X - Y‖ * ‖v‖ at h
    simpa only [hv, mul_one] using h
  calc X.minSingularValue = X.minSingularValue * ‖v‖ := by rw [hv, mul_one]
    _ ≤ ‖X.toEuclideanLin v‖ := X.minSingularValue_mul_norm_le v
    _ = ‖Y.toEuclideanLin v + (X - Y).toEuclideanLin v‖ := by rw [hsplit]
    _ ≤ ‖Y.toEuclideanLin v‖ + ‖(X - Y).toEuclideanLin v‖ := norm_add_le _ _
    _ ≤ Y.minSingularValue + ‖X - Y‖ := add_le_add hYv.le hXYv

/-- Lipschitz stability of `Matrix.minSingularValue` in the Euclidean `ℓ₂` operator norm:
`|A.minSingularValue - B.minSingularValue| ≤ ‖A - B‖` for arbitrary rectangular real matrices. -/
theorem abs_minSingularValue_sub_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n ℝ) :
    |A.minSingularValue - B.minSingularValue| ≤ ‖A - B‖ := by
  by_cases hn : Nonempty n
  · have h1 := minSingularValue_le_add_l2_opNorm A B
    have h2 := minSingularValue_le_add_l2_opNorm B A
    rw [norm_sub_rev] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have hEmpty : IsEmpty n := not_nonempty_iff.mp hn
    simp [Matrix.minSingularValue_of_isEmpty]

private lemma prodBlock_one {α m : Type*} [DecidableEq α] [DecidableEq m] (i j : α) :
    Matrix.prodBlock (1 : Matrix (α × m) (α × m) ℝ) i j = if i = j then 1 else 0 := by
  ext a b; by_cases hij : i = j <;> simp [Matrix.prodBlock_apply, Matrix.one_apply, hij]
private lemma prodBlock_sum {α β m n ι : Type*} (s : Finset ι)
    (F : ι → Matrix (α × m) (β × n) ℝ) (i : α) (j : β) :
    Matrix.prodBlock (∑ k ∈ s, F k) i j = ∑ k ∈ s, Matrix.prodBlock (F k) i j := by
  ext a b; simp [Matrix.prodBlock_apply, Matrix.sum_apply]
private lemma prodBlock_mul {α β γ m n p : Type*} [Fintype β] [Fintype n]
    (A : Matrix (α × m) (β × n) ℝ) (B : Matrix (β × n) (γ × p) ℝ) (i : α) (k : γ) :
    Matrix.prodBlock (A * B) i k = ∑ j : β, Matrix.prodBlock A i j * Matrix.prodBlock B j k := by
  ext a c
  simp only [Matrix.prodBlock_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

end SingularValueBridges

/-! ### Nonlinear State Space Models, Residuals, Jacobians, and DEER Steps -/

noncomputable section BlockOperations
variable {T D : ℕ}

/-- Extract the `t`-th `D`-dimensional block of `s : EuclideanSpace ℝ (Fin T × Fin D)`. -/
def blockVec (s : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun d : Fin D ↦ s (t, d)

theorem blockVec_def (s : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) :
    blockVec s t = WithLp.toLp 2 fun d : Fin D ↦ s (t, d) := rfl
@[simp, grind =] theorem blockVec_apply (s : EuclideanSpace ℝ (Fin T × Fin D))
    (t : Fin T) (d : Fin D) : blockVec s t d = s (t, d) := rfl
@[simp, grind =] theorem blockVec_zero (t : Fin T) :
    blockVec (0 : EuclideanSpace ℝ (Fin T × Fin D)) t = 0 := by ext d; rfl
@[simp, grind =] theorem blockVec_add (s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) :
    blockVec (s₁ + s₂) t = blockVec s₁ t + blockVec s₂ t := by ext d; rfl
@[simp, grind =] theorem blockVec_neg (s : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) :
    blockVec (-s) t = -blockVec s t := by ext d; rfl
@[simp, grind =] theorem blockVec_sub (s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) :
    blockVec (s₁ - s₂) t = blockVec s₁ t - blockVec s₂ t := by ext d; rfl
@[simp, grind =] theorem blockVec_smul (c : ℝ) (s : EuclideanSpace ℝ (Fin T × Fin D))
    (t : Fin T) : blockVec (c • s) t = c • blockVec s t := by ext d; rfl
/-- `blockVec` distributes over finite sums of stacked trajectories. -/
theorem blockVec_sum {ι : Type*} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) :
    blockVec (∑ i ∈ s, v i) t = ∑ i ∈ s, blockVec (v i) t := by
  ext d; change (∑ i ∈ s, v i).ofLp (t, d) = (∑ i ∈ s, blockVec (v i) t).ofLp d
  rw [WithLp.ofLp_sum, WithLp.ofLp_sum]; simp [Finset.sum_apply, blockVec]
/-- Two stacked trajectories coincide if and only if all of their `Fin T` blocks coincide. -/
theorem blockVec_ext_iff {s₁ s₂ : EuclideanSpace ℝ (Fin T × Fin D)} :
    s₁ = s₂ ↔ ∀ t : Fin T, blockVec s₁ t = blockVec s₂ t :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ by ext ⟨t, d⟩; exact congr_fun (congr_arg WithLp.ofLp (h t)) d⟩

/-- Stack `v : Fin T → EuclideanSpace ℝ (Fin D)` into `EuclideanSpace ℝ (Fin T × Fin D)`. -/
def stackVec (v : Fin T → EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin T × Fin D) :=
  WithLp.toLp 2 fun p : Fin T × Fin D ↦ v p.1 p.2

theorem stackVec_def (v : Fin T → EuclideanSpace ℝ (Fin D)) :
    stackVec v = WithLp.toLp 2 fun p : Fin T × Fin D ↦ v p.1 p.2 := rfl
@[simp, grind =] theorem stackVec_apply (v : Fin T → EuclideanSpace ℝ (Fin D))
    (p : Fin T × Fin D) : stackVec v p = v p.1 p.2 := rfl
@[simp, grind =] theorem stackVec_zero :
    stackVec (0 : Fin T → EuclideanSpace ℝ (Fin D)) = 0 := by ext ⟨t, d⟩; rfl
@[simp, grind =] theorem stackVec_add (u v : Fin T → EuclideanSpace ℝ (Fin D)) :
    stackVec (u + v) = stackVec u + stackVec v := by ext ⟨t, d⟩; rfl
@[simp, grind =] theorem stackVec_neg (v : Fin T → EuclideanSpace ℝ (Fin D)) :
    stackVec (-v) = -stackVec v := by ext ⟨t, d⟩; rfl
@[simp, grind =] theorem stackVec_sub (u v : Fin T → EuclideanSpace ℝ (Fin D)) :
    stackVec (u - v) = stackVec u - stackVec v := by ext ⟨t, d⟩; rfl
@[simp, grind =] theorem stackVec_smul (c : ℝ) (v : Fin T → EuclideanSpace ℝ (Fin D)) :
    stackVec (c • v) = c • stackVec v := by ext ⟨t, d⟩; rfl
@[simp, grind =] theorem blockVec_stackVec (v : Fin T → EuclideanSpace ℝ (Fin D)) (t : Fin T) :
    blockVec (stackVec v) t = v t := by ext d; rfl
@[simp, grind =] theorem stackVec_blockVec (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    stackVec (blockVec s) = s := by ext ⟨t, d⟩; rfl

/-- Embed a single `D`-dimensional vector `x` at time block `t : Fin T`, padded by zeros
elsewhere. -/
def stackSingle (t : Fin T) (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin T × Fin D) :=
  WithLp.toLp 2 fun p : Fin T × Fin D ↦ if p.1 = t then x p.2 else 0

/-- Definitional expansion of `Papers.arxiv_2508_16817.stackSingle`. -/
theorem stackSingle_def (t : Fin T) (x : EuclideanSpace ℝ (Fin D)) :
    stackSingle t x = WithLp.toLp 2 fun p : Fin T × Fin D ↦ if p.1 = t then x p.2 else 0 := rfl
@[simp, grind =] theorem stackSingle_apply (t : Fin T) (x : EuclideanSpace ℝ (Fin D))
    (p : Fin T × Fin D) : stackSingle t x p = if p.1 = t then x p.2 else 0 := rfl
@[simp, grind =] theorem stackSingle_zero (t : Fin T) :
    stackSingle t (0 : EuclideanSpace ℝ (Fin D)) = 0 := by ext ⟨t', d⟩; simp
@[simp, grind =] theorem stackSingle_add (t : Fin T) (x y : EuclideanSpace ℝ (Fin D)) :
    stackSingle t (x + y) = stackSingle t x + stackSingle t y := by
  ext ⟨t', d⟩; by_cases h : t' = t <;> simp [h]
@[simp, grind =] theorem stackSingle_neg (t : Fin T) (x : EuclideanSpace ℝ (Fin D)) :
    stackSingle t (-x) = -stackSingle t x := by ext ⟨t', d⟩; by_cases h : t' = t <;> simp [h]
@[simp, grind =] theorem stackSingle_sub (t : Fin T) (x y : EuclideanSpace ℝ (Fin D)) :
    stackSingle t (x - y) = stackSingle t x - stackSingle t y := by
  ext ⟨t', d⟩; by_cases h : t' = t <;> simp [h]
@[simp, grind =] theorem stackSingle_smul (t : Fin T) (c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    stackSingle t (c • x) = c • stackSingle t x := by
  ext ⟨t', d⟩; by_cases h : t' = t <;> simp [h]
@[simp, grind =] theorem blockVec_stackSingle (t t' : Fin T) (x : EuclideanSpace ℝ (Fin D)) :
    blockVec (stackSingle t x) t' = if t' = t then x else 0 := by
  ext d; by_cases h : t' = t <;> simp [h]

/-- Embedding `x` at a single time step preserves its Euclidean norm. -/
@[simp, grind =]
theorem norm_stackSingle (t : Fin T) (x : EuclideanSpace ℝ (Fin D)) :
    ‖stackSingle t x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ,
    Finset.sum_product, Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'; exact Finset.sum_eq_zero fun d _ ↦ by simp [ht']
  · exact fun ht ↦ absurd (Finset.mem_univ t) ht

/-- Squared Euclidean norm of a stacked trajectory decomposes as the sum of squared block norms. -/
theorem norm_sq_eq_sum_norm_sq_blockVec (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    ‖s‖ ^ 2 = ∑ t : Fin T, ‖blockVec s t‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Every block of a stacked trajectory has Euclidean norm at most the full trajectory norm. -/
theorem norm_blockVec_le (s : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) :
    ‖blockVec s t‖ ≤ ‖s‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_sum_norm_sq_blockVec]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (‖blockVec s i‖)) (Finset.mem_univ t)

/-- A stacked trajectory `stackVec v` equals the finite sum of single-block embeddings
`∑ t, stackSingle t (v t)`. -/
theorem stackVec_eq_sum_stackSingle (v : Fin T → EuclideanSpace ℝ (Fin D)) :
    stackVec v = ∑ t : Fin T, stackSingle t (v t) := by
  rw [blockVec_ext_iff]
  intro t
  rw [blockVec_stackVec, blockVec_sum, Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'; simp [ht'.symm]
  · exact fun ht ↦ absurd (Finset.mem_univ t) ht

/-- Real inner product on `EuclideanSpace ℝ (Fin T × Fin D)` decomposes blockwise. -/
theorem inner_eq_sum_inner_blockVec (u v : EuclideanSpace ℝ (Fin T × Fin D)) :
    ⟪u, v⟫_ℝ = ∑ t : Fin T, ⟪blockVec u t, blockVec v t⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.univ_product_univ,
    Finset.sum_product]
  rfl

/-- Block extraction `s ↦ blockVec s t` as a continuous linear map. -/
def blockVecCLM (t : Fin T) :
    EuclideanSpace ℝ (Fin T × Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  LinearMap.mkContinuous
    { toFun := fun s ↦ blockVec s t
      map_add' := fun s₁ s₂ ↦ blockVec_add s₁ s₂ t
      map_smul' := fun c s ↦ blockVec_smul c s t }
    1 (fun s ↦ by rw [one_mul]; exact norm_blockVec_le s t)

/-- Definitional expansion of `Papers.arxiv_2508_16817.blockVecCLM`. -/
theorem blockVecCLM_def (t : Fin T) :
    (blockVecCLM (T := T) (D := D) t :
      EuclideanSpace ℝ (Fin T × Fin D) → EuclideanSpace ℝ (Fin D)) = fun s ↦ blockVec s t := rfl
@[simp, grind =] theorem blockVecCLM_apply (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    blockVecCLM t s = blockVec s t := rfl

/-- Single-block embedding `x ↦ stackSingle t x` as a continuous linear map. -/
def stackSingleCLM (t : Fin T) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin T × Fin D) :=
  LinearMap.mkContinuous
    { toFun := stackSingle t
      map_add' := stackSingle_add t
      map_smul' := stackSingle_smul t }
    1 (fun x ↦ by rw [one_mul]; exact (norm_stackSingle t x).le)

/-- Definitional expansion of `Papers.arxiv_2508_16817.stackSingleCLM`. -/
theorem stackSingleCLM_def (t : Fin T) :
    (stackSingleCLM (T := T) (D := D) t :
      EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin T × Fin D)) = stackSingle t := rfl
@[simp, grind =] theorem stackSingleCLM_apply (t : Fin T) (x : EuclideanSpace ℝ (Fin D)) :
    stackSingleCLM t x = stackSingle t x := rfl

/-- Blockwise action of a block matrix `A : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ` on a
stacked trajectory `v`. -/
theorem blockVec_toEuclideanLin (A : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ)
    (v : EuclideanSpace ℝ (Fin T × Fin D)) (i : Fin T) :
    blockVec (A.toEuclideanLin v) i =
      ∑ j : Fin T, (Matrix.prodBlock A i j).toEuclideanLin (blockVec v j) := by
  ext d
  change (A *ᵥ v.ofLp) (i, d) =
    (∑ j : Fin T, (Matrix.prodBlock A i j).toEuclideanLin (blockVec v j)).ofLp d
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.prodBlock_apply, blockVec_apply]

end BlockOperations

noncomputable section ModelAndMerit

variable {T D : ℕ}

/-- Previous state fed to transition step `t : Fin T`: `s₀` when `t.val = 0`, and
`blockVec s ⟨t.val - 1, _⟩` when `0 < t.val`. -/
def prevState (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D))
    (t : Fin T) : EuclideanSpace ℝ (Fin D) :=
  if t.val = 0 then s₀ else blockVec s ⟨t.val - 1, by omega⟩

theorem prevState_def (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D))
    (t : Fin T) :
    prevState s₀ s t = if t.val = 0 then s₀ else blockVec s ⟨t.val - 1, by omega⟩ := rfl
@[simp, grind =] theorem prevState_zero [NeZero T] (s₀ : EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) : prevState s₀ s 0 = s₀ := by simp [prevState_def]
theorem prevState_of_val_eq_zero (s₀ : EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) {t : Fin T} (ht : t.val = 0) :
    prevState s₀ s t = s₀ := by simp [prevState_def, ht]
@[simp, grind =] theorem prevState_succ (s₀ : EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) {k : ℕ} (hk : k + 1 < T) :
    prevState s₀ s ⟨k + 1, hk⟩ = blockVec s ⟨k, Nat.lt_of_succ_lt hk⟩ := by simp [prevState_def]
theorem prevState_of_pos (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D))
    {t : Fin T} (ht : 0 < t.val) :
    prevState s₀ s t = blockVec s ⟨t.val - 1, by omega⟩ := by simp [prevState_def, ht.ne']
/-- Difference of `prevState` with the same initial condition cancels `s₀` into `prevState 0`. -/
theorem prevState_sub_prevState (s₀ : EuclideanSpace ℝ (Fin D))
    (s' s : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) :
    prevState s₀ s' t - prevState s₀ s t = prevState 0 (s' - s) t := by
  by_cases ht : t.val = 0
  · simp [prevState_of_val_eq_zero, ht]
  · simp [prevState_of_pos, Nat.pos_of_ne_zero ht]

/-- For `0 < t.val`, `s ↦ prevState s₀ s t` as a continuous linear map independent of `s₀`. -/
def prevStateCLM (t : Fin T) (ht : 0 < t.val) :
    EuclideanSpace ℝ (Fin T × Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  blockVecCLM ⟨t.val - 1, by omega⟩

theorem prevStateCLM_def (t : Fin T) (ht : 0 < t.val) :
    prevStateCLM (T := T) (D := D) t ht = blockVecCLM ⟨t.val - 1, by omega⟩ := rfl
@[simp, grind =] theorem prevStateCLM_apply (t : Fin T) (ht : 0 < t.val)
    (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    prevStateCLM t ht s = blockVec s ⟨t.val - 1, by omega⟩ := rfl
/-- On `0 < t.val`, `prevStateCLM t ht s` agrees with `prevState s₀ s t` for any `s₀`. -/
theorem prevStateCLM_eq_prevState (s₀ : EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) {t : Fin T} (ht : 0 < t.val) :
    prevStateCLM t ht s = prevState s₀ s t := by
  rw [prevStateCLM_apply, prevState_of_pos s₀ s ht]

/-- True sequential rollout states `(s₀, s₁, ..., s_T)` of the nonlinear state space model `f` from
initial condition `s₀`. -/
def trueState (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (t : Fin (T + 1)) : EuclideanSpace ℝ (Fin D) :=
  Nat.rec s₀ (fun k prev ↦ if hk : k < T then f ⟨k, hk⟩ prev else 0) t.val

theorem trueState_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (t : Fin (T + 1)) :
    trueState f s₀ t =
      Nat.rec s₀ (fun k prev ↦ if hk : k < T then f ⟨k, hk⟩ prev else 0) t.val := rfl
@[simp, grind =] theorem trueState_zero
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) : trueState f s₀ 0 = s₀ := rfl
@[simp, grind =] theorem trueState_succ
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (t : Fin T) :
    trueState f s₀ t.succ = f t (trueState f s₀ t.castSucc) := by simp [trueState_def, t.isLt]

/-- Stacked true sequential trajectory `(s₁, ..., s_T)` in `EuclideanSpace ℝ (Fin T × Fin D)`. -/
def trueTrajectory (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin T × Fin D) :=
  stackVec (fun t : Fin T ↦ trueState f s₀ t.succ)

theorem trueTrajectory_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) :
    trueTrajectory f s₀ = stackVec (fun t : Fin T ↦ trueState f s₀ t.succ) := rfl
@[simp, grind =] theorem blockVec_trueTrajectory
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (t : Fin T) :
    blockVec (trueTrajectory f s₀) t = trueState f s₀ t.succ := by
  rw [trueTrajectory_def, blockVec_stackVec]

/-- Along `trueTrajectory f s₀`, `prevState s₀ (trueTrajectory f s₀) t` equals
`trueState f s₀ t.castSucc`. -/
theorem prevState_trueTrajectory (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (t : Fin T) :
    prevState s₀ (trueTrajectory f s₀) t = trueState f s₀ t.castSucc := by
  by_cases ht : t.val = 0
  · rw [prevState_of_val_eq_zero _ _ ht, show t.castSucc = 0 from Fin.ext ht, trueState_zero]
  · let k : Fin T := ⟨t.val - 1, by omega⟩
    rw [prevState_of_pos _ _ (Nat.pos_of_ne_zero ht), blockVec_trueTrajectory,
      show k.succ = t.castSucc from Fin.ext (by simp [k]; omega)]

/-- Temporal residual vector `r(s)` with `t`-th block `s_t - f_t(s_{t-1})`. -/
def residual (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    EuclideanSpace ℝ (Fin T × Fin D) :=
  stackVec (fun t : Fin T ↦ blockVec s t - f t (prevState s₀ s t))

theorem residual_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    residual f s₀ s = stackVec (fun t : Fin T ↦ blockVec s t - f t (prevState s₀ s t)) := rfl
@[simp, grind =] theorem blockVec_residual
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) :
    blockVec (residual f s₀ s) t = blockVec s t - f t (prevState s₀ s t) := by
  rw [residual_def, blockVec_stackVec]
@[simp, grind =] theorem residual_trueTrajectory
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) : residual f s₀ (trueTrajectory f s₀) = 0 := by
  rw [blockVec_ext_iff]; intro t
  rw [blockVec_residual, blockVec_trueTrajectory, prevState_trueTrajectory, trueState_succ,
    sub_self, blockVec_zero]
/-- The residual vanishes iff `s` equals the unique true trajectory `trueTrajectory f s₀`. -/
theorem residual_eq_zero_iff (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    residual f s₀ s = 0 ↔ s = trueTrajectory f s₀ := by
  refine ⟨fun h ↦ blockVec_ext_iff.mpr fun t ↦ ?_, fun h ↦ h ▸ residual_trueTrajectory f s₀⟩
  have hstep : ∀ k (hk : k < T),
      blockVec s ⟨k, hk⟩ = trueState f s₀ (⟨k, hk⟩ : Fin T).succ := by
    intro k; induction k with
    | zero =>
      intro hk; have hr := congr_arg (fun z ↦ blockVec z ⟨0, hk⟩) h
      rw [blockVec_residual, blockVec_zero, prevState_of_val_eq_zero _ _ rfl, sub_eq_zero] at hr
      rw [hr, trueState_succ]; rfl
    | succ k ih =>
      intro hk; have hk' : k < T := Nat.lt_of_succ_lt hk
      have hr := congr_arg (fun z ↦ blockVec z ⟨k + 1, hk⟩) h
      rw [blockVec_residual, blockVec_zero, prevState_succ, sub_eq_zero] at hr
      rw [hr, ih hk']; exact (trueState_succ f s₀ ⟨k + 1, hk⟩).symm
  rw [blockVec_trueTrajectory]; exact hstep t.val t.isLt

/-- Least-squares merit function `L(s) = (1 / 2) * ‖residual f s₀ s‖ ^ 2`. -/
def merit (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) : ℝ :=
  (1 / 2 : ℝ) * ‖residual f s₀ s‖ ^ 2

theorem merit_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    merit f s₀ s = (1 / 2 : ℝ) * ‖residual f s₀ s‖ ^ 2 := rfl
/-- The merit function is unconditionally nonnegative. -/
theorem merit_nonneg (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    0 ≤ merit f s₀ s := by rw [merit_def]; positivity
@[simp, grind =] theorem merit_trueTrajectory
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) : merit f s₀ (trueTrajectory f s₀) = 0 := by
  rw [merit_def, residual_trueTrajectory, norm_zero, sq, mul_zero, mul_zero]
/-- The merit function vanishes if and only if `s` equals `trueTrajectory f s₀`. -/
theorem merit_eq_zero_iff (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    merit f s₀ s = 0 ↔ s = trueTrajectory f s₀ := by
  rw [merit_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, residual_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_left (by norm_num), Or.inr⟩
/-- `trueTrajectory f s₀` globally minimizes `merit f s₀` on every subset `S`. -/
theorem isMinOn_merit_trueTrajectory
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (S : Set (EuclideanSpace ℝ (Fin T × Fin D))) :
    IsMinOn (merit f s₀) S (trueTrajectory f s₀) :=
  fun _ _ ↦ (merit_trueTrajectory f s₀).symm ▸ merit_nonneg f s₀ _
/-- `trueTrajectory f s₀` is the unique global minimizer of `merit f s₀` on `Set.univ`. -/
theorem isMinOn_merit_univ_iff
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    IsMinOn (merit f s₀) Set.univ s ↔ s = trueTrajectory f s₀ := by
  refine ⟨fun h ↦ (merit_eq_zero_iff f s₀ s).mp ?_,
    fun h ↦ h ▸ isMinOn_merit_trueTrajectory f s₀ _⟩
  have hle : merit f s₀ s ≤ merit f s₀ (trueTrajectory f s₀) := h (Set.mem_univ _)
  rw [merit_trueTrajectory] at hle
  exact le_antisymm hle (merit_nonneg f s₀ s)

end ModelAndMerit

noncomputable section JacobiansAndNilpotent
variable {T D : ℕ}

/-- Matrix representation of the Fréchet derivative of step map `f t` at `u` in the standard
Euclidean basis. -/
def stepJacobian (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (t : Fin T) (u : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ (f t) u : _ →ₗ[ℝ] _)

theorem stepJacobian_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (t : Fin T) (u : EuclideanSpace ℝ (Fin D)) :
    stepJacobian f t u = Matrix.toEuclideanLin.symm (fderiv ℝ (f t) u : _ →ₗ[ℝ] _) := rfl
/-- Applying `Matrix.toEuclideanLin` to `stepJacobian f t u` recovers
`(fderiv ℝ (f t) u : _ →ₗ[ℝ] _)`. -/
theorem toEuclideanLin_stepJacobian
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (t : Fin T) (u : EuclideanSpace ℝ (Fin D)) :
    (stepJacobian f t u).toEuclideanLin = (fderiv ℝ (f t) u : _ →ₗ[ℝ] _) :=
  Matrix.toEuclideanLin.apply_symm_apply _
/-- Applying `Matrix.toEuclideanCLM` to `stepJacobian f t u` recovers `fderiv ℝ (f t) u`. -/
theorem toEuclideanCLM_stepJacobian
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (t : Fin T) (u : EuclideanSpace ℝ (Fin D)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (stepJacobian f t u) = fderiv ℝ (f t) u := by
  ext1 x; change (stepJacobian f t u).toEuclideanLin x = fderiv ℝ (f t) u x
  rw [toEuclideanLin_stepJacobian]; rfl

/-- Ordered length-`k` chain product `J_t * J_{t-1} * ... * J_{t-k+1}` along `J`, returning `1`
when `k = 0` and padding out-of-range factors with `0`. -/
def chainProd {T D : ℕ} (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (t : ℕ) :
    ℕ → Matrix (Fin D) (Fin D) ℝ
  | 0 => 1
  | k + 1 => (if h : t < T then J ⟨t, h⟩ else 0) * chainProd J (t - 1) k

@[simp, grind =] theorem chainProd_zero (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (t : ℕ) :
    chainProd J t 0 = 1 := rfl
@[simp, grind =] theorem chainProd_one (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (t : ℕ) :
    chainProd J t 1 = if h : t < T then J ⟨t, h⟩ else 0 := by simp [chainProd]
/-- Recursive step equation for `Papers.arxiv_2508_16817.chainProd`. -/
theorem chainProd_succ (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (t k : ℕ) :
    chainProd J t (k + 1) = (if h : t < T then J ⟨t, h⟩ else 0) * chainProd J (t - 1) k := rfl
/-- Splitting identity for `chainProd`:
`chainProd J t (m + n) = chainProd J t m * chainProd J (t - m) n`. -/
theorem chainProd_add (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (t m n : ℕ) :
    chainProd J t (m + n) = chainProd J t m * chainProd J (t - m) n := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, chainProd_succ, ih (t - 1), ← Matrix.mul_assoc, ← chainProd_succ,
      Nat.sub_sub, Nat.add_comm 1 m]

/-- Strictly block-subdiagonal nilpotent matrix `N` placing `J i` in block `(i, i - 1)`. -/
def subdiagMatrix (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ :=
  Matrix.of fun p q ↦ if q.1.val + 1 = p.1.val then J p.1 p.2 q.2 else 0

theorem subdiagMatrix_def (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    subdiagMatrix J = Matrix.of fun p q ↦ if q.1.val + 1 = p.1.val then J p.1 p.2 q.2 else 0 := rfl
@[simp, grind =] theorem subdiagMatrix_apply (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (p q : Fin T × Fin D) :
    subdiagMatrix J p q = if q.1.val + 1 = p.1.val then J p.1 p.2 q.2 else 0 := rfl
@[simp, grind =] theorem prodBlock_subdiagMatrix (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (i j : Fin T) :
    Matrix.prodBlock (subdiagMatrix J) i j = if j.val + 1 = i.val then J i else 0 := by
  ext a b; by_cases h : j.val + 1 = i.val <;> simp [Matrix.prodBlock_apply, h]
/-- Difference of two `subdiagMatrix` instances is `subdiagMatrix` of blockwise differences. -/
theorem subdiagMatrix_sub (J₁ J₂ : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    subdiagMatrix J₁ - subdiagMatrix J₂ = subdiagMatrix (fun t ↦ J₁ t - J₂ t) := by
  ext p q; by_cases h : q.1.val + 1 = p.1.val <;> simp [h]

/-- Block-bidiagonal matrix `I - N` associated with the step Jacobians `J`. -/
def jacMatrix (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ := 1 - subdiagMatrix J

theorem jacMatrix_def (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    jacMatrix J = 1 - subdiagMatrix J := rfl
@[simp, grind =] theorem jacMatrix_apply (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (p q : Fin T × Fin D) :
    jacMatrix J p q =
      (1 : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ) p q - subdiagMatrix J p q := rfl
@[simp, grind =] theorem prodBlock_jacMatrix (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (i j : Fin T) :
    Matrix.prodBlock (jacMatrix J) i j =
      (if i = j then 1 else 0) - (if j.val + 1 = i.val then J i else 0) := by
  rw [jacMatrix_def, Matrix.prodBlock_sub, prodBlock_one, prodBlock_subdiagMatrix]
/-- Difference of two `jacMatrix` instances equals `subdiagMatrix (fun t ↦ J₂ t - J₁ t)`. -/
theorem jacMatrix_sub (J₁ J₂ : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    jacMatrix J₁ - jacMatrix J₂ = subdiagMatrix (fun t ↦ J₂ t - J₁ t) := by
  rw [jacMatrix_def, jacMatrix_def, sub_sub_sub_cancel_left, subdiagMatrix_sub]

/-- Explicit `(i, j)` block formula for `(subdiagMatrix J) ^ k` in terms of `chainProd`. -/
theorem prodBlock_subdiagMatrix_pow (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (k : ℕ)
    (i j : Fin T) :
    Matrix.prodBlock ((subdiagMatrix J) ^ k) i j =
      if j.val + k = i.val then chainProd J i.val k else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, prodBlock_one, chainProd_zero]
    by_cases h : i = j
    · subst h; simp
    · simp [h, show j.val ≠ i.val from fun heq ↦ h (Fin.ext heq.symm)]
  | succ k ih =>
    rw [pow_succ, prodBlock_mul]; simp_rw [ih, prodBlock_subdiagMatrix]
    by_cases h : j.val + (k + 1) = i.val
    · let m₀ : Fin T := ⟨j.val + 1, by omega⟩
      rw [Finset.sum_eq_single m₀]
      · have hmk : m₀.val + k = i.val := by simp only [m₀]; omega
        have hik : i.val - k = m₀.val := by omega
        have hJ : J m₀ = chainProd J (i.val - k) 1 := by
          rw [chainProd_one, dite_eq_left_of_eq_true (eq_true (by omega))]
          exact congrArg J (Fin.ext hik.symm)
        simp only [hmk, show j.val + 1 = m₀.val from rfl, h, ↓reduceIte]; rw [hJ, ← chainProd_add]
      · intro m _ hm_ne; simp [show j.val + 1 ≠ m.val from fun heq ↦ hm_ne (Fin.ext heq.symm)]
      · exact fun hmem ↦ absurd (Finset.mem_univ m₀) hmem
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm1 : m.val + k = i.val <;> [simp [show j.val + 1 ≠ m.val by omega]; simp [hm1]]

/-- Nilpotency of `subdiagMatrix J`: `(subdiagMatrix J) ^ k = 0` whenever `T ≤ k`. -/
theorem subdiagMatrix_pow_eq_zero (J : Fin T → Matrix (Fin D) (Fin D) ℝ) {k : ℕ} (hk : T ≤ k) :
    (subdiagMatrix J) ^ k = 0 := by
  rw [Matrix.prodBlock_ext_iff]; intro i j
  rw [prodBlock_subdiagMatrix_pow, Matrix.prodBlock_zero]
  simp [show j.val + k ≠ i.val by omega]

private lemma sum_pow_sub_shift (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    (∑ k ∈ Finset.range T, (subdiagMatrix J) ^ k) -
      ∑ k ∈ Finset.range T, (subdiagMatrix J) ^ (k + 1) = 1 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦ (subdiagMatrix J) ^ k) T,
    pow_zero, subdiagMatrix_pow_eq_zero J le_rfl, sub_zero]

private lemma jacMatrix_mul_sum_pow (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    jacMatrix J * (∑ k ∈ Finset.range T, (subdiagMatrix J) ^ k) = 1 := by
  rw [jacMatrix_def, sub_mul, one_mul, Finset.mul_sum]; simp_rw [← pow_succ']
  exact sum_pow_sub_shift J

private lemma sum_pow_mul_jacMatrix (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    (∑ k ∈ Finset.range T, (subdiagMatrix J) ^ k) * jacMatrix J = 1 := by
  rw [jacMatrix_def, mul_sub, mul_one, Finset.sum_mul]; simp_rw [← pow_succ]
  exact sum_pow_sub_shift J

/-- `jacMatrix J = 1 - subdiagMatrix J` is unconditionally invertible for all `T, D : ℕ`. -/
theorem isUnit_jacMatrix (J : Fin T → Matrix (Fin D) (Fin D) ℝ) : IsUnit (jacMatrix J) :=
  ⟨⟨jacMatrix J, ∑ k ∈ Finset.range T, (subdiagMatrix J) ^ k,
    jacMatrix_mul_sum_pow J, sum_pow_mul_jacMatrix J⟩, rfl⟩

/-- Finite Neumann series formula for the inverse of `jacMatrix J`:
`(jacMatrix J)⁻¹ = ∑ k ∈ Finset.range T, (subdiagMatrix J) ^ k`. -/
theorem jacMatrix_inv_eq_sum_pow (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    (jacMatrix J)⁻¹ = ∑ k ∈ Finset.range T, (subdiagMatrix J) ^ k :=
  Matrix.inv_eq_right_inv (jacMatrix_mul_sum_pow J)

/-- Explicit `(i, j)` block formula for `(jacMatrix J)⁻¹` in terms of `chainProd`. -/
theorem prodBlock_jacMatrix_inv (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (i j : Fin T) :
    Matrix.prodBlock (jacMatrix J)⁻¹ i j =
      if j.val ≤ i.val then chainProd J i.val (i.val - j.val) else 0 := by
  rw [jacMatrix_inv_eq_sum_pow, prodBlock_sum]; simp_rw [prodBlock_subdiagMatrix_pow]
  by_cases hij : j.val ≤ i.val
  · rw [Finset.sum_eq_single (i.val - j.val)]
    · simp [hij, show j.val + (i.val - j.val) = i.val by omega]
    · intro k _ hk; simp [show j.val + k ≠ i.val by omega]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [show j.val + k ≠ i.val by omega]

/-- For nonempty horizon and state dimension (`0 < T`, `0 < D`), `1 ≤ ‖(jacMatrix J)⁻¹‖`. -/
theorem l2_opNorm_jacMatrix_inv_ge_one (hT : 0 < T) (hD : 0 < D)
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) : 1 ≤ ‖(jacMatrix J)⁻¹‖ := by
  let i₀ : Fin T := ⟨0, hT⟩; let d₀ : Fin D := ⟨0, hD⟩
  have hentry : (jacMatrix J)⁻¹ (i₀, d₀) (i₀, d₀) = 1 := by
    change Matrix.prodBlock (jacMatrix J)⁻¹ i₀ i₀ d₀ d₀ = 1
    rw [prodBlock_jacMatrix_inv]; simp [i₀]
  simpa only [hentry, norm_one] using
    Matrix.norm_apply_le_l2_opNorm (jacMatrix J)⁻¹ (i₀, d₀) (i₀, d₀)

/-- The minimum singular value of `jacMatrix J` is always at most `1`. -/
theorem minSingularValue_jacMatrix_le_one (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    (jacMatrix J).minSingularValue ≤ 1 := by
  by_cases hTD : 0 < T ∧ 0 < D
  · let : Nonempty (Fin T × Fin D) := ⟨⟨⟨0, hTD.1⟩, ⟨0, hTD.2⟩⟩⟩
    have hpos : 0 < (jacMatrix J).minSingularValue :=
      minSingularValue_pos_of_isUnit (isUnit_jacMatrix J)
    have hinv : 1 ≤ (jacMatrix J).minSingularValue⁻¹ := by
      rw [← l2_opNorm_inv_eq_inv_minSingularValue (isUnit_jacMatrix J)]
      exact l2_opNorm_jacMatrix_inv_ge_one hTD.1 hTD.2 J
    have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
    rwa [mul_one, mul_inv_cancel₀ hpos.ne'] at hmul
  · have hEmpty : IsEmpty (Fin T × Fin D) := by
      rw [isEmpty_prod]
      by_cases hT : 0 < T
      · right; exact ⟨fun d ↦ by have := d.isLt; omega⟩
      · left; exact ⟨fun t ↦ by have := t.isLt; omega⟩
    rw [Matrix.minSingularValue_of_isEmpty]; exact zero_le_one

/-- Block-bidiagonal residual Jacobian `J(s)` at stacked trajectory `s`. -/
def residualJacobian (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) : Matrix (Fin T × Fin D) (Fin T × Fin D) ℝ :=
  jacMatrix (fun t ↦ stepJacobian f t (prevState 0 s t))

theorem residualJacobian_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    residualJacobian f s = jacMatrix (fun t ↦ stepJacobian f t (prevState 0 s t)) := rfl
/-- `residualJacobian f s` is unconditionally invertible for every `f` and `s`. -/
theorem isUnit_residualJacobian (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D)) : IsUnit (residualJacobian f s) :=
  isUnit_jacMatrix _

end JacobiansAndNilpotent

noncomputable section CalculusAndDEER

variable {T D : ℕ}

/-- Blockwise action of `jacMatrix J` on a stacked trajectory `v`:
`blockVec ((jacMatrix J).toEuclideanLin v) i =
  blockVec v i - (J i).toEuclideanLin (prevState 0 v i)`. -/
theorem blockVec_jacMatrix_toEuclideanLin (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (v : EuclideanSpace ℝ (Fin T × Fin D)) (i : Fin T) :
    blockVec ((jacMatrix J).toEuclideanLin v) i =
      blockVec v i - (J i).toEuclideanLin (prevState 0 v i) := by
  rw [blockVec_toEuclideanLin]
  have hblk : ∀ j : Fin T,
      (Matrix.prodBlock (jacMatrix J) i j).toEuclideanLin (blockVec v j) =
        (if i = j then blockVec v j else 0) -
          if j.val + 1 = i.val then (J i).toEuclideanLin (blockVec v j) else 0 := by
    intro j; rw [prodBlock_jacMatrix, map_sub, LinearMap.sub_apply]
    congr 1
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact WithLp.ofLp_injective 2 (by simp)
      · simp [hij]
    · by_cases hji : j.val + 1 = i.val <;> simp [hji]
  simp_rw [hblk, Finset.sum_sub_distrib]
  rw [show (∑ j : Fin T, if i = j then blockVec v j else 0) = blockVec v i by
    rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]]
  congr 1
  by_cases hi : i.val = 0
  · rw [prevState_of_val_eq_zero 0 v hi, map_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · let j₀ : Fin T := ⟨i.val - 1, by omega⟩
    rw [prevState_of_pos 0 v (Nat.pos_of_ne_zero hi), Finset.sum_eq_single j₀]
    · simp [j₀, show i.val - 1 + 1 = i.val by omega]
    · intro j _ hj_ne
      simp [show j.val + 1 ≠ i.val from fun heq ↦ hj_ne (Fin.ext (by simp [j₀]; omega))]
    · exact fun hj ↦ absurd (Finset.mem_univ j₀) hj

/-- **Residual Fréchet derivative**: if every transition map `f t` is differentiable at
`prevState s₀ s t`, then `residual f s₀` has Fréchet derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) (residualJacobian f s)` at `s`. -/
theorem hasFDerivAt_residual (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D))
    (hf : ∀ t : Fin T, DifferentiableAt ℝ (f t) (prevState s₀ s t)) :
    HasFDerivAt (residual f s₀) (Matrix.toEuclideanCLM (𝕜 := ℝ) (residualJacobian f s)) s := by
  let L : Fin T → EuclideanSpace ℝ (Fin T × Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) := fun t ↦
    if ht : t.val = 0 then 0
    else (Matrix.toEuclideanCLM (𝕜 := ℝ) (stepJacobian f t (prevState 0 s t))).comp
      (prevStateCLM t (Nat.pos_of_ne_zero ht))
  have hcomp : ∀ t : Fin T,
      HasFDerivAt (fun x ↦ stackSingleCLM t (blockVecCLM t x - f t (prevState s₀ x t)))
        ((stackSingleCLM t).comp (blockVecCLM t - L t)) s := by
    intro t
    have hf_prev : HasFDerivAt (fun x ↦ f t (prevState s₀ x t)) (L t) s := by
      by_cases ht : t.val = 0
      · have hconst : (fun x ↦ f t (prevState s₀ x t)) = fun _ ↦ f t s₀ := by
          ext1 x; rw [prevState_of_val_eq_zero _ _ ht]
        rw [hconst, show L t = 0 by simp [L, ht]]; exact hasFDerivAt_const (f t s₀) s
      · have hpos : 0 < t.val := Nat.pos_of_ne_zero ht
        have heq_prev : (fun x ↦ f t (prevState s₀ x t)) = fun x ↦ f t (prevStateCLM t hpos x) := by
          ext1 x; rw [prevStateCLM_eq_prevState]
        have h0_eq : prevState 0 s t = prevState s₀ s t := by
          rw [prevState_of_pos _ _ hpos, prevState_of_pos _ _ hpos]
        have hft : HasFDerivAt (f t)
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (stepJacobian f t (prevState 0 s t)))
            (prevStateCLM t hpos s) := by
          rw [toEuclideanCLM_stepJacobian, h0_eq, prevStateCLM_eq_prevState]
          exact (hf t).hasFDerivAt
        rw [heq_prev, show L t = (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (stepJacobian f t (prevState 0 s t))).comp (prevStateCLM t hpos) by simp [L, ht]]
        exact hft.comp s (prevStateCLM t hpos).hasFDerivAt
    exact (stackSingleCLM t).hasFDerivAt.comp s ((blockVecCLM t).hasFDerivAt.sub hf_prev)
  have hsum : HasFDerivAt (residual f s₀)
      (∑ t : Fin T, (stackSingleCLM t).comp (blockVecCLM t - L t)) s := by
    rw [show residual f s₀ = fun x ↦
        ∑ t : Fin T, stackSingleCLM t (blockVecCLM t x - f t (prevState s₀ x t)) from
      funext fun x ↦ by rw [residual_def, stackVec_eq_sum_stackSingle]; rfl]
    simpa only [FunLike.coe_sum, Finset.sum_apply] using HasFDerivAt.fun_sum fun t _ ↦ hcomp t
  refine hsum.congr_fderiv ?_
  ext1 v; rw [blockVec_ext_iff]; intro i
  change blockVec ((∑ t : Fin T, (stackSingleCLM t).comp (blockVecCLM t - L t)) v) i =
    blockVec ((Matrix.toEuclideanCLM (𝕜 := ℝ) (residualJacobian f s)) v) i
  rw [Matrix.toEuclideanCLM_apply, residualJacobian_def, blockVec_jacMatrix_toEuclideanLin,
    sum_apply, blockVec_sum]
  simp only [ContinuousLinearMap.comp_apply, stackSingleCLM_apply, blockVec_stackSingle,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_apply, blockVecCLM_apply]
  congr 1; by_cases hi : i.val = 0
  · simp [L, hi, prevState_of_val_eq_zero 0 v hi]
  · simp [L, hi, prevState_of_pos 0 v (Nat.pos_of_ne_zero hi)]

/-- **Merit function Fréchet derivative**: under differentiability of each `f t` at
`prevState s₀ s t`, `merit f s₀` has Fréchet derivative
`innerSL ℝ ((residualJacobian f s)ᵀ.toEuclideanLin (residual f s₀ s))` at `s`. -/
theorem hasFDerivAt_merit (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D))
    (hf : ∀ t : Fin T, DifferentiableAt ℝ (f t) (prevState s₀ s t)) :
    HasFDerivAt (merit f s₀)
      (innerSL ℝ ((residualJacobian f s)ᵀ.toEuclideanLin (residual f s₀ s))) s := by
  refine (((hasFDerivAt_residual f s₀ s hf).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext1 v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Matrix.toEuclideanCLM_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
    Matrix.inner_toEuclideanLin_eq_inner_transpose]

/-- Single DEER (Gauss--Newton) step `s - J(s)⁻¹ r(s)` on `EuclideanSpace ℝ (Fin T × Fin D)`. -/
def deerStep (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    EuclideanSpace ℝ (Fin T × Fin D) :=
  s - (residualJacobian f s)⁻¹.toEuclideanLin (residual f s₀ s)

theorem deerStep_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    deerStep f s₀ s = s - (residualJacobian f s)⁻¹.toEuclideanLin (residual f s₀ s) := rfl

/-- `i`-th DEER iterate starting from `sInit`. -/
def deerIter (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ) :
    EuclideanSpace ℝ (Fin T × Fin D) :=
  (deerStep f s₀)^[i] sInit

theorem deerIter_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ) :
    deerIter f s₀ sInit i = (deerStep f s₀)^[i] sInit := rfl
@[simp, grind =] theorem deerIter_zero
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) :
    deerIter f s₀ sInit 0 = sInit := rfl
@[simp, grind =] theorem deerIter_succ
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (sInit : EuclideanSpace ℝ (Fin T × Fin D)) (i : ℕ) :
    deerIter f s₀ sInit (i + 1) = deerStep f s₀ (deerIter f s₀ sInit i) :=
  Function.iterate_succ_apply' (deerStep f s₀) i sInit
/-- The true sequential trajectory `trueTrajectory f s₀` is a fixed point of `deerStep f s₀`. -/
@[simp, grind =] theorem deerStep_fixedPoint
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) :
    deerStep f s₀ (trueTrajectory f s₀) = trueTrajectory f s₀ := by
  rw [deerStep_def, residual_trueTrajectory, map_zero, sub_zero]
private lemma residualJacobian_mul_inv_toEuclideanLin
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s v : EuclideanSpace ℝ (Fin T × Fin D)) :
    (residualJacobian f s).toEuclideanLin ((residualJacobian f s)⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit (residualJacobian f s).det :=
    (residualJacobian f s).isUnit_iff_isUnit_det.mp (isUnit_residualJacobian f s)
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hdet]
  exact WithLp.ofLp_injective 2 (by simp)

/-- `trueTrajectory f s₀` is the unique fixed point of `deerStep f s₀`. -/
theorem deerStep_eq_self_iff (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) :
    deerStep f s₀ s = s ↔ s = trueTrajectory f s₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ deerStep_fixedPoint f s₀⟩
  have hinv_r : (residualJacobian f s)⁻¹.toEuclideanLin (residual f s₀ s) = 0 := by
    rw [deerStep_def, sub_eq_self] at h; exact h
  have hr : residual f s₀ s = 0 := by
    rw [← residualJacobian_mul_inv_toEuclideanLin f s (residual f s₀ s), hinv_r, map_zero]
  exact (residual_eq_zero_iff f s₀ s).mp hr

/-- **DEER linear scan recurrence**: the step increment `Δs = deerStep f s₀ s - s` satisfies the
linear time-varying recursion `Δs_t = J_t Δs_{t-1} - r_t(s)` for every `t : Fin T`. -/
theorem blockVec_deerStep_sub_eq (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) :
    blockVec (deerStep f s₀ s - s) t =
      (stepJacobian f t (prevState s₀ s t)).toEuclideanLin (prevState 0 (deerStep f s₀ s - s) t) -
        blockVec (residual f s₀ s) t := by
  let delta : EuclideanSpace ℝ (Fin T × Fin D) := deerStep f s₀ s - s
  have hJdelta : (residualJacobian f s).toEuclideanLin delta = -residual f s₀ s := by
    rw [show delta = -((residualJacobian f s)⁻¹.toEuclideanLin (residual f s₀ s)) by
      simp [delta, deerStep_def], map_neg, residualJacobian_mul_inv_toEuclideanLin]
  have hblk := congr_arg (fun z ↦ blockVec z t) hJdelta
  rw [residualJacobian_def, blockVec_jacMatrix_toEuclideanLin, blockVec_neg] at hblk
  by_cases ht : t.val = 0
  · rw [prevState_of_val_eq_zero 0 delta ht, map_zero] at hblk ⊢
    simpa only [sub_zero, zero_sub] using hblk
  · have hpos : 0 < t.val := Nat.pos_of_ne_zero ht
    rw [← show prevState 0 s t = prevState s₀ s t by
      rw [prevState_of_pos _ _ hpos, prevState_of_pos _ _ hpos]]
    exact eq_sub_of_add_eq' (by linear_combination (norm := abel) hblk)

/-- **Linearized LDS layer interpretation**: each DEER update advances the trajectory along the
linear dynamical system
`s_{t}^{(i+1)} = f_t(s_{t-1}^{(i)}) + J_t(s_{t-1}^{(i)}) (s_{t-1}^{(i+1)} - s_{t-1}^{(i)})`. -/
theorem blockVec_deerStep_eq_linearized
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D)) (t : Fin T) :
    blockVec (deerStep f s₀ s) t =
      f t (prevState s₀ s t) +
        (stepJacobian f t (prevState s₀ s t)).toEuclideanLin
          (prevState s₀ (deerStep f s₀ s) t - prevState s₀ s t) := by
  have hsub := blockVec_deerStep_sub_eq f s₀ s t
  rw [blockVec_sub, blockVec_residual, ← prevState_sub_prevState s₀] at hsub
  linear_combination (norm := abel) hsub

end CalculusAndDEER

noncomputable section ConditioningAndRegularity

section PL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polyak--Łojasiewicz (PL) / gradient-dominance condition on `S`: `0 ≤ μ` and every `x ∈ S`
has Fréchet derivative `innerSL ℝ (g x)` satisfying `μ * (L x - L xStar) ≤ (1 / 2) * ‖g x‖ ^ 2`. -/
def IsPLOn (L : E → ℝ) (g : E → E) (μ : ℝ) (S : Set E) (xStar : E) : Prop :=
  0 ≤ μ ∧ ∀ x ∈ S, HasFDerivAt L (innerSL ℝ (g x)) x ∧
    μ * (L x - L xStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2

theorem isPLOn_def (L : E → ℝ) (g : E → E) (μ : ℝ) (S : Set E) (xStar : E) :
    IsPLOn L g μ S xStar ↔ 0 ≤ μ ∧ ∀ x ∈ S, HasFDerivAt L (innerSL ℝ (g x)) x ∧
      μ * (L x - L xStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2 := Iff.rfl
@[simp, grind =] theorem isPLOn_iff {L : E → ℝ} {g : E → E} {μ : ℝ} {S : Set E} {xStar : E} :
    IsPLOn L g μ S xStar ↔ 0 ≤ μ ∧ ∀ x ∈ S, HasFDerivAt L (innerSL ℝ (g x)) x ∧
      μ * (L x - L xStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2 := Iff.rfl
end PL

section LLERegularity
variable {T D : ℕ}
/-- Finite-time Largest Lyapunov Exponent (LLE) regularity on a trajectory set `S`:
`1 ≤ a`, `0 < b ≤ 1`, and for every `s ∈ S` and `k ≤ t < T`,
`b * exp (lam * k) ≤ ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖` and
`‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖ ≤ a * exp (lam * k)`. -/
def HasLLERegularityOn (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D))) (a b lam : ℝ) : Prop :=
  1 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧ ∀ (t k : ℕ), k ≤ t → t < T → ∀ s ∈ S,
    b * Real.exp (lam * k) ≤ ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖ ∧
      ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖ ≤ a * Real.exp (lam * k)
theorem hasLLERegularityOn_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D))) (a b lam : ℝ) :
    HasLLERegularityOn f S a b lam ↔ 1 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧ ∀ (t k : ℕ), k ≤ t → t < T →
      ∀ s ∈ S, b * Real.exp (lam * k) ≤ ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖
        ∧ ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖ ≤
          a * Real.exp (lam * k) := Iff.rfl
@[simp, grind =] theorem hasLLERegularityOn_iff
    {f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {S : Set (EuclideanSpace ℝ (Fin T × Fin D))} {a b lam : ℝ} :
    HasLLERegularityOn f S a b lam ↔ 1 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧ ∀ (t k : ℕ), k ≤ t → t < T →
      ∀ s ∈ S, b * Real.exp (lam * k) ≤ ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖
        ∧ ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖ ≤
          a * Real.exp (lam * k) := Iff.rfl
/-- Global finite-time LLE regularity across the entire trajectory space `Set.univ`. -/
def HasLLERegularity (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a b lam : ℝ) : Prop := HasLLERegularityOn f Set.univ a b lam
theorem hasLLERegularity_def (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a b lam : ℝ) :
    HasLLERegularity f a b lam ↔ HasLLERegularityOn f Set.univ a b lam := Iff.rfl
@[simp, grind =] theorem hasLLERegularity_iff
    {f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {a b lam : ℝ} :
    HasLLERegularity f a b lam ↔ 1 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧ ∀ (t k : ℕ), k ≤ t → t < T → ∀ s,
      b * Real.exp (lam * k) ≤ ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖ ∧
        ‖chainProd (fun j ↦ stepJacobian f j (prevState 0 s j)) t k‖ ≤
          a * Real.exp (lam * k) := by simp [hasLLERegularity_def]
end LLERegularity
end ConditioningAndRegularity
end Papers.arxiv_2508_16817
