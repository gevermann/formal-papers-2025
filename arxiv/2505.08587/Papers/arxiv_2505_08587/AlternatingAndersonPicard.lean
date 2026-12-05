module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicol\'as A. Barnafi, Massimiliano Lupo
   Pasini, "Two-Level Sketching Alternating Anderson acceleration for Complex Physics
   Applications", arXiv:2505.08587 (v2), https://arxiv.org/abs/2505.08587. Original paper
   copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Alternating Anderson–Picard Method: Relaxed Picard, Moore–Penrose Mixing, and Window Trajectories

This module formalizes Section 2 (`\label{section:aar}`) of Nicolás A. Barnafi and Massimiliano
Lupo Pasini, *Two-Level Sketching Alternating Anderson Acceleration for Complex Physics
Applications* (`arXiv:2505.08587`, `main.tex`), establishing:

1. **Relaxed Picard iteration and fixed-point versus residual duality**: `relaxedPicard` and
   `fixedPointResidual` on arbitrary real modules, fixed-point equivalence with zero residual for
   nonzero relaxation `ω ≠ 0`, convex-combination expansion `(1 - ω) • x + ω • S x`, and mutual
   inversion at unit relaxation `ω = 1`.
2. **Euclidean column-matrix algebra and increment relation**: `colMatrix` assembling finite
   families of `EuclideanSpace ℝ n` vectors as columns of `Matrix n ι ℝ`, its `toEuclideanLin`
   linear-combination action, algebraic functoriality, left matrix multiplication `mul_colMatrix`,
   column reindexing `colMatrix_submatrix_id`, and the relaxed-Picard increment identity
   `G = X - ω • F`.
3. **Moore–Penrose Anderson mixing and exact one-step linear root recovery**: `andersonWeights`
   via `Matrix.pinv`, variational least-squares and unique minimum-norm characterizations, the
   full-column-rank normal-equation formula `((Fᵀ * F)⁻¹ * Fᵀ).toEuclideanLin f`, `andersonMixStep`
   in Picard-correction and multisecant-extrapolation forms, and exact one-step recovery of the
   solution of an invertible affine linear system `A x = b` whenever `x - x*` lies in the column
   span of `X` and `A * X = F`.
4. **Alternating Anderson–Picard (`AAP`) step and sliding-window trajectory**: `aapStep`
   alternating periodic Anderson mixing (`k % p = 0`, recovering classical Anderson acceleration at
   `p = 1`) with `p - 1` relaxed Picard updates, the self-contained history-window trajectory
   `aapTrajectory`, step unfolding theorems, and exact fixed-point stationarity.
5. **Non-vacuity and convergence-restoration witnesses on `EuclideanSpace ℝ (Fin 2)`**: positive
   and negative fixed-point witnesses and an anisotropic 2D linear system where single-step
   relaxed Picard fails for every relaxation parameter `ω : ℝ` and unaccelerated unit-step Picard
   oscillates forever, while `andersonMixStep` recovers the exact root in one step and
   `aapTrajectory` reaches and stays at the exact root from step `3` onward.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2505_08587`:
- `relaxedPicard`, `fixedPointResidual`,
  `isFixedPt_relaxedPicard_iff`,
  `relaxedPicard_fixedPointResidual`,
  `isFixedPt_relaxedPicard_fixedPointResidual_iff`,
  `fixedPointResidual_relaxedPicard_one`.
- `colMatrix`, `colMatrix_toEuclideanLin_apply`,
  `mul_colMatrix`, `colMatrix_submatrix_id`,
  `colMatrix_relaxedPicard_sub`.
- `andersonWeights`, `isLeastSquaresSol_andersonWeights`,
  `norm_andersonWeights_le_of_isLeastSquaresSol`,
  `andersonWeights_eq_normal_of_mulVec_injective`,
  `andersonMixStep`, `andersonMixStep_eq_picard_sub`,
  `andersonMixStep_eq_extrapolation`,
  `andersonMixStep_eq_root_of_isUnit`.
- `aapStep`, `aapStep_of_dvd`,
  `aapStep_of_not_dvd`, `aapStep_one_left`,
  `aapStep_mul_add_of_lt`, `aapTrajectory`,
  `aapTrajectory_succ_of_pos`,
  `aapTrajectory_add_eq_of_apply_eq_zero`,
  `aapTrajectory_eq_of_apply_eq_zero`.
- `exists_andersonMixStep_eq_root_and_relaxedPicard_ne_fin_two`,
  `exists_aapTrajectory_converges_and_picard_oscillates_fin_two`,
  `exists_printed_plus_andersonMixStep_ne_root_fin_two`.

## Source correspondence

- Section 2 (`\label{section:aar}`, `main.tex`, lines 82–155):
  - Nonlinear residual equation and relaxed Picard map (`\label{sec2:fixedpoint}`,
    `\label{sec2:picard}`, lines 84–99): `relaxedPicard`,
    `isFixedPt_relaxedPicard_iff`.
  - Fixed-point versus residual formulation (Remark 1, lines 148–154):
    `fixedPointResidual`, `fixedPointResidual_eq_zero_iff`,
    `relaxedPicard_fixedPointResidual`,
    `isFixedPt_relaxedPicard_fixedPointResidual_iff`,
    `fixedPointResidual_relaxedPicard_one`.
  - Increment matrices `X^k`, `F^k`, and `G^k = X^k - ω F^k` (lines 100–108, 146):
    `colMatrix`, `colMatrix_toEuclideanLin_apply`,
    `mul_colMatrix`, `colMatrix_submatrix_id`,
    `colMatrix_relaxedPicard_sub`.
  - Moore–Penrose least-squares weights `α^k = [F^k]⁺ f^k` and Anderson mixing update
    `x^{k+1} = x^k - ω f^k - G^k α^k = x^k - ω f^k - (X^k - ω F^k) α^k` (`\label{eq:ls-aar}`,
    lines 109–117, 146, using the standard multisecant subtraction sign matching `F^k α^k ≈ f^k`
    and `G^k = X^k - ω F^k`): `andersonWeights`,
    `isLeastSquaresSol_andersonWeights`,
    `andersonWeights_eq_normal_of_mulVec_injective`,
    `andersonMixStep`, `andersonMixStep_eq_picard_sub`,
    `andersonMixStep_eq_extrapolation`,
    `andersonMixStep_eq_root_of_isUnit`.
  - Alternating Anderson–Picard algorithm (`\label{alg:aar}`, lines 118–144):
    `aapStep`, `aapTrajectory`,
    `aapTrajectory_succ_of_pos`,
    `aapTrajectory_add_eq_of_apply_eq_zero`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2505_08587

/-! ### 1. Relaxed Picard Iteration and Fixed-Point / Residual Correspondence -/

section FixedPointResidual

variable {E : Type*} [AddCommGroup E]

/-- Residual operator `x ↦ x - S x` associated with a fixed-point operator `S : E → E`. -/
def fixedPointResidual (S : E → E) (x : E) : E :=
  x - S x

/-- Definitional formula for `NumericalAnalysis.fixedPointResidual`. -/
theorem fixedPointResidual_def (S : E → E) :
    fixedPointResidual S = fun x ↦ x - S x := rfl

@[simp, grind =]
theorem fixedPointResidual_apply (S : E → E) (x : E) :
    fixedPointResidual S x = x - S x := rfl

/-- Vanishing of `fixedPointResidual S` at `x` is equivalent to `x` being a fixed point of `S`. -/
theorem fixedPointResidual_eq_zero_iff {S : E → E} {x : E} :
    fixedPointResidual S x = 0 ↔ Function.IsFixedPt S x := by
  rw [fixedPointResidual_apply, sub_eq_zero, Function.IsFixedPt, eq_comm]

end FixedPointResidual

section RelaxedPicard

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Relaxed Picard iteration map `x ↦ x - ω • T x` associated with a residual operator `T : E → E`
and relaxation parameter `ω : ℝ`. -/
def relaxedPicard (T : E → E) (ω : ℝ) (x : E) : E :=
  x - ω • T x

/-- Definitional formula for `NumericalAnalysis.relaxedPicard`. -/
theorem relaxedPicard_def (T : E → E) (ω : ℝ) : relaxedPicard T ω = fun x ↦ x - ω • T x := rfl

@[simp, grind =]
theorem relaxedPicard_apply (T : E → E) (ω : ℝ) (x : E) : relaxedPicard T ω x = x - ω • T x := rfl

/-- At unit relaxation `ω = 1`, `relaxedPicard T 1 x` reduces to `x - T x`. -/
@[grind =]
theorem relaxedPicard_one_apply (T : E → E) (x : E) : relaxedPicard T 1 x = x - T x := by simp

/-- At unit relaxation `ω = 1`, `relaxedPicard T 1` is the map `fun x ↦ x - T x`. -/
theorem relaxedPicard_one (T : E → E) : relaxedPicard T 1 = fun x ↦ x - T x := by ext x; simp

/-- For any nonzero relaxation parameter `ω ≠ 0`, `x` is a fixed point of `relaxedPicard T ω` if
and only if `T x = 0`. -/
theorem isFixedPt_relaxedPicard_iff {T : E → E} {ω : ℝ} {x : E} (hω : ω ≠ 0) :
    Function.IsFixedPt (relaxedPicard T ω) x ↔ T x = 0 := by
  rw [Function.IsFixedPt, relaxedPicard_apply, sub_eq_self, smul_eq_zero, or_iff_right hω]

/-- Applying `relaxedPicard` with parameter `ω` to `fixedPointResidual S` yields the damped
fixed-point update `(1 - ω) • x + ω • S x`. -/
theorem relaxedPicard_fixedPointResidual (S : E → E) (ω : ℝ) (x : E) :
    relaxedPicard (fixedPointResidual S) ω x = (1 - ω) • x + ω • S x := by
  rw [relaxedPicard_apply, fixedPointResidual_apply, smul_sub, sub_smul, one_smul]; abel

/-- For any nonzero relaxation parameter `ω ≠ 0`, the fixed points of
`relaxedPicard (fixedPointResidual S) ω` coincide with the fixed points of `S`. -/
theorem isFixedPt_relaxedPicard_fixedPointResidual_iff {S : E → E} {ω : ℝ} {x : E} (hω : ω ≠ 0) :
    Function.IsFixedPt (relaxedPicard (fixedPointResidual S) ω) x ↔ Function.IsFixedPt S x :=
  (isFixedPt_relaxedPicard_iff hω).trans fixedPointResidual_eq_zero_iff

/-- Taking `fixedPointResidual` of the unit-step Picard operator `relaxedPicard T 1` recovers
`T`. -/
@[simp]
theorem fixedPointResidual_relaxedPicard_one (T : E → E) :
    fixedPointResidual (relaxedPicard T 1) = T := by ext x; simp

/-- Unit-step `relaxedPicard` applied to `fixedPointResidual S` recovers `S`. -/
@[simp]
theorem relaxedPicard_fixedPointResidual_one (S : E → E) :
    relaxedPicard (fixedPointResidual S) 1 = S := by ext x; simp

end RelaxedPicard

/-! ### 2. Euclidean Column-Matrix Builder and Increment Algebra -/

section ColMatrixBasic

variable {n ι κ : Type*}

/-- Matrix in `Matrix n ι ℝ` whose `j`-th column is `cols j : EuclideanSpace ℝ n`. -/
def colMatrix (cols : ι → EuclideanSpace ℝ n) : Matrix n ι ℝ :=
  Matrix.of fun i j ↦ cols j i

/-- Definitional formula for `NumericalAnalysis.colMatrix`. -/
theorem colMatrix_def (cols : ι → EuclideanSpace ℝ n) :
    colMatrix cols = Matrix.of fun i j ↦ cols j i := rfl

@[simp, grind =]
theorem colMatrix_apply (cols : ι → EuclideanSpace ℝ n) (i : n) (j : ι) :
    colMatrix cols i j = cols j i := rfl

@[simp]
theorem colMatrix_inj {cols₁ cols₂ : ι → EuclideanSpace ℝ n} :
    colMatrix cols₁ = colMatrix cols₂ ↔ cols₁ = cols₂ := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext i
  simpa using congrArg (fun M : Matrix n ι ℝ ↦ M i j) h

@[simp, grind =]
theorem colMatrix_zero : colMatrix (0 : ι → EuclideanSpace ℝ n) = 0 := by ext i j; simp

@[simp, grind =]
theorem colMatrix_add (cols₁ cols₂ : ι → EuclideanSpace ℝ n) :
    colMatrix (cols₁ + cols₂) = colMatrix cols₁ + colMatrix cols₂ := by ext i j; simp

@[simp, grind =]
theorem colMatrix_sub (cols₁ cols₂ : ι → EuclideanSpace ℝ n) :
    colMatrix (cols₁ - cols₂) = colMatrix cols₁ - colMatrix cols₂ := by ext i j; simp

@[simp, grind =]
theorem colMatrix_smul (c : ℝ) (cols : ι → EuclideanSpace ℝ n) :
    colMatrix (c • cols) = c • colMatrix cols := by ext i j; simp

@[simp, grind =]
theorem colMatrix_neg (cols : ι → EuclideanSpace ℝ n) :
    colMatrix (-cols) = -colMatrix cols := by ext i j; simp

@[simp]
theorem colMatrix_fun_add (cols₁ cols₂ : ι → EuclideanSpace ℝ n) :
    colMatrix (fun j ↦ cols₁ j + cols₂ j) = colMatrix cols₁ + colMatrix cols₂ := by ext i j; simp

@[simp]
theorem colMatrix_fun_sub (cols₁ cols₂ : ι → EuclideanSpace ℝ n) :
    colMatrix (fun j ↦ cols₁ j - cols₂ j) = colMatrix cols₁ - colMatrix cols₂ := by ext i j; simp

@[simp]
theorem colMatrix_fun_smul (c : ℝ) (cols : ι → EuclideanSpace ℝ n) :
    colMatrix (fun j ↦ c • cols j) = c • colMatrix cols := by ext i j; simp

@[simp]
theorem colMatrix_fun_neg (cols : ι → EuclideanSpace ℝ n) :
    colMatrix (fun j ↦ -cols j) = -colMatrix cols := by ext i j; simp

@[simp, grind =]
theorem colMatrix_submatrix_id (cols : ι → EuclideanSpace ℝ n) (e : κ → ι) :
    (colMatrix cols).submatrix id e = colMatrix (cols ∘ e) := by ext i j; simp

/-- Relaxed-Picard increment matrix identity `G = X - ω • F`: the column matrix of relaxed-Picard
differences equals `X - ω • F`, where `X` and `F` are the state-increment and residual-increment
column matrices. -/
theorem colMatrix_relaxedPicard_sub (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (ω : ℝ)
    (x_next x_curr : ι → EuclideanSpace ℝ n) :
    colMatrix (fun j ↦ relaxedPicard T ω (x_next j) - relaxedPicard T ω (x_curr j)) =
      colMatrix (fun j ↦ x_next j - x_curr j) -
        ω • colMatrix (fun j ↦ T (x_next j) - T (x_curr j)) := by
  ext i j
  simp only [colMatrix_apply, relaxedPicard_apply, Matrix.sub_apply, Matrix.smul_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end ColMatrixBasic

section ColMatrixLin

/-- Applying `(colMatrix cols).toEuclideanLin` to a weight vector `α : EuclideanSpace ℝ ι` forms
the linear combination `∑ j, α j • cols j` of the columns. -/
@[simp, grind =]
theorem colMatrix_toEuclideanLin_apply {n ι : Type*} [Fintype ι] [DecidableEq ι]
    (cols : ι → EuclideanSpace ℝ n) (α : EuclideanSpace ℝ ι) :
    (colMatrix cols).toEuclideanLin α = ∑ j : ι, α j • cols j := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Evaluating `(colMatrix cols).toEuclideanLin` at the `j`-th standard basis vector extracts the
`j`-th column `cols j`. -/
theorem colMatrix_toEuclideanLin_single {n ι : Type*} [Fintype ι] [DecidableEq ι]
    (cols : ι → EuclideanSpace ℝ n) (j : ι) :
    (colMatrix cols).toEuclideanLin (EuclideanSpace.single j 1) = cols j := by
  simp

/-- Every column `cols j` belongs to `LinearMap.range (colMatrix cols).toEuclideanLin`. -/
theorem col_mem_range_colMatrix_toEuclideanLin {n ι : Type*} [Fintype ι] [DecidableEq ι]
    (cols : ι → EuclideanSpace ℝ n) (j : ι) :
    cols j ∈ LinearMap.range (colMatrix cols).toEuclideanLin :=
  ⟨EuclideanSpace.single j 1, colMatrix_toEuclideanLin_single cols j⟩

/-- Left-multiplying `colMatrix cols` by `M : Matrix ℓ n ℝ` applies `M.toEuclideanLin` to each
column. -/
@[simp, grind =]
theorem mul_colMatrix {ℓ n ι : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix ℓ n ℝ) (cols : ι → EuclideanSpace ℝ n) :
    M * colMatrix cols = colMatrix (fun j ↦ M.toEuclideanLin (cols j)) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

end ColMatrixLin

/-! ### 3. Moore–Penrose Anderson Mixing and Linear Root Recovery -/

section AndersonWeights

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- Moore–Penrose Anderson mixing weights `α = F⁺ f` in `EuclideanSpace ℝ ι` for residual-increment
matrix `F : Matrix n ι ℝ` and current residual `f : EuclideanSpace ℝ n`. -/
noncomputable def andersonWeights (F : Matrix n ι ℝ) (f : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ ι :=
  F.pinv.toEuclideanLin f

/-- Definitional formula for `NumericalAnalysis.andersonWeights`. -/
theorem andersonWeights_def (F : Matrix n ι ℝ) (f : EuclideanSpace ℝ n) :
    andersonWeights F f = F.pinv.toEuclideanLin f := rfl

@[simp, grind =]
theorem andersonWeights_zero_right (F : Matrix n ι ℝ) :
    andersonWeights F 0 = 0 := by
  simp [andersonWeights_def]

@[simp, grind =]
theorem andersonWeights_zero_left (f : EuclideanSpace ℝ n) :
    andersonWeights (0 : Matrix n ι ℝ) f = 0 := by
  simp [andersonWeights_def]

/-- `andersonWeights F` is additive in the residual vector `f`. -/
theorem andersonWeights_add (F : Matrix n ι ℝ) (f₁ f₂ : EuclideanSpace ℝ n) :
    andersonWeights F (f₁ + f₂) = andersonWeights F f₁ + andersonWeights F f₂ :=
  map_add F.pinv.toEuclideanLin f₁ f₂

/-- `andersonWeights F` preserves subtraction in the residual vector `f`. -/
theorem andersonWeights_sub (F : Matrix n ι ℝ) (f₁ f₂ : EuclideanSpace ℝ n) :
    andersonWeights F (f₁ - f₂) = andersonWeights F f₁ - andersonWeights F f₂ :=
  map_sub F.pinv.toEuclideanLin f₁ f₂

/-- `andersonWeights F` is homogeneous with respect to real scalar multiplication. -/
theorem andersonWeights_smul (F : Matrix n ι ℝ) (c : ℝ) (f : EuclideanSpace ℝ n) :
    andersonWeights F (c • f) = c • andersonWeights F f :=
  map_smul F.pinv.toEuclideanLin c f

end AndersonWeights

section AndersonMixing

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- `andersonWeights F f` solves the Euclidean least-squares problem `min_α ‖F α - f‖`. -/
theorem isLeastSquaresSol_andersonWeights (F : Matrix n ι ℝ) (f : EuclideanSpace ℝ n) :
    F.IsLeastSquaresSol f (andersonWeights F f) :=
  F.isLeastSquaresSol_pinv f

/-- `andersonWeights F f` has minimal Euclidean norm among all least-squares minimizers of
`(F, f)`. -/
theorem norm_andersonWeights_le_of_isLeastSquaresSol {F : Matrix n ι ℝ} {f : EuclideanSpace ℝ n}
    {α : EuclideanSpace ℝ ι} (hα : F.IsLeastSquaresSol f α) :
    ‖andersonWeights F f‖ ≤ ‖α‖ :=
  Matrix.norm_pinv_toEuclideanLin_le hα

/-- Variational minimum-norm characterization of `andersonWeights F f`: `α = andersonWeights F f`
if and only if `α` is a least-squares minimizer of `(F, f)` of minimal Euclidean norm. -/
theorem eq_andersonWeights_iff_isLeastSquaresSol_and_norm_le {F : Matrix n ι ℝ}
    {f : EuclideanSpace ℝ n} {α : EuclideanSpace ℝ ι} :
    α = andersonWeights F f ↔
      F.IsLeastSquaresSol f α ∧ ∀ β : EuclideanSpace ℝ ι, F.IsLeastSquaresSol f β → ‖α‖ ≤ ‖β‖ := by
  refine ⟨?_, fun ⟨hα, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isLeastSquaresSol_andersonWeights F f,
      fun _ hβ ↦ norm_andersonWeights_le_of_isLeastSquaresSol hβ⟩
  · rw [andersonWeights_def, ← Matrix.norm_eq_norm_pinv_iff_eq hα]
    exact le_antisymm (hmin _ (isLeastSquaresSol_andersonWeights F f))
      (norm_andersonWeights_le_of_isLeastSquaresSol hα)

/-- When `f` belongs to the column space of `F`, `andersonWeights F f` reproduces `f` exactly under
`F.toEuclideanLin`. -/
theorem toEuclideanLin_andersonWeights_of_mem_range {F : Matrix n ι ℝ} {f : EuclideanSpace ℝ n}
    (hf : f ∈ LinearMap.range F.toEuclideanLin) :
    F.toEuclideanLin (andersonWeights F f) = f := by
  rcases hf with ⟨α, rfl⟩
  have hls := (Matrix.isLeastSquaresSol_iff.mp
    (isLeastSquaresSol_andersonWeights F (F.toEuclideanLin α))) α
  rw [sub_self, norm_zero] at hls
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hls (norm_nonneg _)))

/-- **Full-column-rank normal-equation formula.** When `F.mulVec` is injective, the Moore–Penrose
Anderson weights coincide with `((Fᵀ * F)⁻¹ * Fᵀ).toEuclideanLin f`. -/
theorem andersonWeights_eq_normal_of_mulVec_injective {F : Matrix n ι ℝ}
    (hF : Function.Injective F.mulVec) (f : EuclideanSpace ℝ n) :
    andersonWeights F f = ((Fᵀ * F)⁻¹ * Fᵀ).toEuclideanLin f := by
  rw [andersonWeights_def, Matrix.pinv_eq_of_mulVec_injective hF,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Single Anderson mixing update `x - ω • f - (X - ω • F).toEuclideanLin (andersonWeights F f)`
from current iterate `x`, current residual `f`, state-increment matrix `X`, residual-increment
matrix `F`, and relaxation parameter `ω`. -/
noncomputable def andersonMixStep (ω : ℝ) (x f : EuclideanSpace ℝ n)
    (X F : Matrix n ι ℝ) : EuclideanSpace ℝ n :=
  x - ω • f - (X - ω • F).toEuclideanLin (andersonWeights F f)

/-- Definitional formula for `NumericalAnalysis.andersonMixStep`. -/
theorem andersonMixStep_def (ω : ℝ) (x f : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    andersonMixStep ω x f X F =
      x - ω • f - (X - ω • F).toEuclideanLin (andersonWeights F f) := rfl

/-- Reformulation of `andersonMixStep` in terms of the Picard-increment matrix `G = X - ω • F`:
`x^{k+1} = (x^k - ω • f^k) - G^k α^k`. -/
theorem andersonMixStep_eq_picard_sub (ω : ℝ) (x f : EuclideanSpace ℝ n)
    {X F G : Matrix n ι ℝ} (hG : G = X - ω • F) :
    andersonMixStep ω x f X F =
      (x - ω • f) - G.toEuclideanLin (andersonWeights F f) := by
  rw [andersonMixStep_def, hG]

/-- Multisecant extrapolation form of `andersonMixStep`:
`(x - X α) - ω • (f - F α)` where `α = andersonWeights F f`. -/
theorem andersonMixStep_eq_extrapolation (ω : ℝ) (x f : EuclideanSpace ℝ n)
    (X F : Matrix n ι ℝ) :
    andersonMixStep ω x f X F =
      (x - X.toEuclideanLin (andersonWeights F f)) -
        ω • (f - F.toEuclideanLin (andersonWeights F f)) := by
  rw [andersonMixStep_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub]
  abel

@[simp, grind =]
theorem andersonMixStep_zero_residual (ω : ℝ) (x : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    andersonMixStep ω x 0 X F = x := by
  simp [andersonMixStep_def]

@[simp]
theorem andersonMixStep_zero_matrices (ω : ℝ) (x f : EuclideanSpace ℝ n) :
    andersonMixStep ω x f (0 : Matrix n ι ℝ) (0 : Matrix n ι ℝ) = x - ω • f := by
  simp [andersonMixStep_def]

/-- **Exact one-step linear root recovery (injective operator form).** If `A.toEuclideanLin` is
injective, `A * X = F`, `A x* = b`, `f = A x - b`, and the error `x - x*` belongs to the column
space of `X`, then `andersonMixStep ω x f X F = x*` in a single step for *every* relaxation
parameter `ω : ℝ`. -/
theorem andersonMixStep_eq_root_of_injective (ω : ℝ) {A : Matrix n n ℝ}
    (hA : Function.Injective A.toEuclideanLin) {X F : Matrix n ι ℝ} (hAX : A * X = F)
    {x x_star b f : EuclideanSpace ℝ n} (hb : A.toEuclideanLin x_star = b)
    (hf : f = A.toEuclideanLin x - b) (hx : x - x_star ∈ LinearMap.range X.toEuclideanLin) :
    andersonMixStep ω x f X F = x_star := by
  rcases hx with ⟨α₀, hα₀⟩
  have hf_eq : f = F.toEuclideanLin α₀ := by
    calc f = A.toEuclideanLin x - A.toEuclideanLin x_star := by rw [hf, hb]
      _ = A.toEuclideanLin (x - x_star) := (map_sub A.toEuclideanLin x x_star).symm
      _ = A.toEuclideanLin (X.toEuclideanLin α₀) := by rw [← hα₀]
      _ = (A * X).toEuclideanLin α₀ := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = F.toEuclideanLin α₀ := by rw [hAX]
  have hFα : F.toEuclideanLin (andersonWeights F f) = f :=
    toEuclideanLin_andersonWeights_of_mem_range ⟨α₀, hf_eq.symm⟩
  have hx_eq : x - X.toEuclideanLin (andersonWeights F f) = x_star := by
    apply hA
    calc A.toEuclideanLin (x - X.toEuclideanLin (andersonWeights F f))
        = A.toEuclideanLin x - (A * X).toEuclideanLin (andersonWeights F f) := by
            rw [map_sub]
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = A.toEuclideanLin x - F.toEuclideanLin (andersonWeights F f) := by rw [hAX]
      _ = A.toEuclideanLin x - f := by rw [hFα]
      _ = b := by rw [hf, sub_sub_cancel]
      _ = A.toEuclideanLin x_star := hb.symm
  rw [andersonMixStep_eq_extrapolation, hx_eq, hFα, sub_self, smul_zero, sub_zero]

/-- **Exact one-step linear root recovery (nonsingular matrix form).** For any nonsingular matrix
`A : Matrix n n ℝ` (`IsUnit A`), if `A * X = F`, `A x* = b`, `f = A x - b`, and `x - x*` lies in
`LinearMap.range X.toEuclideanLin`, then `andersonMixStep ω x f X F = x*` for every `ω : ℝ`. -/
theorem andersonMixStep_eq_root_of_isUnit (ω : ℝ) {A : Matrix n n ℝ} (hA : IsUnit A)
    {X F : Matrix n ι ℝ} (hAX : A * X = F) {x x_star b f : EuclideanSpace ℝ n}
    (hb : A.toEuclideanLin x_star = b) (hf : f = A.toEuclideanLin x - b)
    (hx : x - x_star ∈ LinearMap.range X.toEuclideanLin) :
    andersonMixStep ω x f X F = x_star := by
  have hinj : Function.Injective A.toEuclideanLin := by
    rcases hA with ⟨u, rfl⟩
    intro y z hyz
    let B : Matrix n n ℝ := ↑u⁻¹
    have hinv : B * (u : Matrix n n ℝ) = 1 := u.inv_mul
    calc y = ((1 : Matrix n n ℝ).toEuclideanLin) y := by simp
      _ = ((B * (u : Matrix n n ℝ)).toEuclideanLin) y := by rw [hinv]
      _ = B.toEuclideanLin ((u : Matrix n n ℝ).toEuclideanLin y) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = B.toEuclideanLin ((u : Matrix n n ℝ).toEuclideanLin z) := by rw [hyz]
      _ = ((B * (u : Matrix n n ℝ)).toEuclideanLin) z := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = z := by simp [hinv]
  exact andersonMixStep_eq_root_of_injective ω hinj hAX hb hf hx

/-- **Exact one-step root recovery for affine residual secant columns.** For `T y = A y - b` with
`IsUnit A` and `T x* = 0`, if `X` and `F` are built from paired iterates `x_next, x_curr` and
`x - x* ∈ LinearMap.range X.toEuclideanLin`, then `andersonMixStep ω x (T x) X F = x*`. -/
theorem andersonMixStep_affine_colMatrix_eq_root (ω : ℝ) {A : Matrix n n ℝ} (hA : IsUnit A)
    {b x x_star : EuclideanSpace ℝ n} {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hT : ∀ y, T y = A.toEuclideanLin y - b) (hstar : T x_star = 0)
    (x_next x_curr : ι → EuclideanSpace ℝ n)
    (hx : x - x_star ∈
      LinearMap.range (colMatrix (fun j ↦ x_next j - x_curr j)).toEuclideanLin) :
    andersonMixStep ω x (T x) (colMatrix fun j ↦ x_next j - x_curr j)
      (colMatrix fun j ↦ T (x_next j) - T (x_curr j)) = x_star := by
  have hb : A.toEuclideanLin x_star = b := sub_eq_zero.mp ((hT x_star).symm.trans hstar)
  have hAX : A * colMatrix (fun j ↦ x_next j - x_curr j) =
      colMatrix (fun j ↦ T (x_next j) - T (x_curr j)) := by
    rw [mul_colMatrix]
    refine congrArg colMatrix (funext fun j ↦ ?_)
    rw [hT (x_next j), hT (x_curr j), map_sub]
    abel
  exact andersonMixStep_eq_root_of_isUnit ω hA hAX hb (hT x) hx

end AndersonMixing

/-! ### 4. Alternating Anderson–Picard (`AAP`) Step and Full Window Trajectory -/

section AAPStep

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- Single Alternating Anderson–Picard (`AAP`) step of period `p : ℕ` and relaxation `ω : ℝ`:
performs an Anderson mixing update when `k % p = 0`, and a relaxed Picard update `x - ω • f`
otherwise. -/
noncomputable def aapStep (p : ℕ) (ω : ℝ) (k : ℕ) (x f : EuclideanSpace ℝ n)
    (X F : Matrix n ι ℝ) : EuclideanSpace ℝ n :=
  if k % p = 0 then andersonMixStep ω x f X F else x - ω • f

/-- Definitional formula for `NumericalAnalysis.aapStep`. -/
theorem aapStep_def (p : ℕ) (ω : ℝ) (k : ℕ) (x f : EuclideanSpace ℝ n)
    (X F : Matrix n ι ℝ) :
    aapStep p ω k x f X F =
      if k % p = 0 then andersonMixStep ω x f X F else x - ω • f := rfl

/-- When `p ∣ k`, `aapStep` executes the Anderson mixing step `andersonMixStep ω x f X F`. -/
theorem aapStep_of_dvd {p k : ℕ} (h : p ∣ k) (ω : ℝ) (x f : EuclideanSpace ℝ n)
    (X F : Matrix n ι ℝ) :
    aapStep p ω k x f X F = andersonMixStep ω x f X F := by
  have hm : k % p = 0 := Nat.mod_eq_zero_of_dvd h
  simp [aapStep_def, hm]

/-- When `¬ p ∣ k`, `aapStep` executes the relaxed Picard update `x - ω • f`. -/
theorem aapStep_of_not_dvd {p k : ℕ} (h : ¬ p ∣ k) (ω : ℝ) (x f : EuclideanSpace ℝ n)
    (X F : Matrix n ι ℝ) :
    aapStep p ω k x f X F = x - ω • f := by
  have hm : k % p ≠ 0 := mt Nat.dvd_of_mod_eq_zero h
  simp [aapStep_def, hm]

/-- Period `p = 1` recovers standard Anderson acceleration at every iteration. -/
@[simp, grind =]
theorem aapStep_one_left (ω : ℝ) (k : ℕ) (x f : EuclideanSpace ℝ n)
    (X F : Matrix n ι ℝ) :
    aapStep 1 ω k x f X F = andersonMixStep ω x f X F :=
  aapStep_of_dvd (one_dvd k) ω x f X F

/-- Between consecutive multiples `q * p` and `(q + 1) * p`, all `p - 1` intermediate indices
`q * p + r` (`0 < r < p`) execute relaxed Picard updates. -/
theorem aapStep_mul_add_of_lt {p q r : ℕ} (hr0 : 0 < r) (hrp : r < p) (ω : ℝ)
    (x f : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    aapStep p ω (q * p + r) x f X F = x - ω • f := by
  refine aapStep_of_not_dvd (fun h ↦ ?_) ω x f X F
  have hmod : (q * p + r) % p = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hrp] at hmod
  exact hr0.ne' hmod

@[simp, grind =]
theorem aapStep_zero_residual (p : ℕ) (ω : ℝ) (k : ℕ) (x : EuclideanSpace ℝ n)
    (X F : Matrix n ι ℝ) :
    aapStep p ω k x 0 X F = x := by
  by_cases h : k % p = 0 <;> simp [aapStep_def, h]

end AAPStep

section AAPTrajectory

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complete history-window Alternating Anderson–Picard (`AAP`) trajectory of memory `m : ℕ`,
alternation period `p : ℕ`, relaxation parameter `ω : ℝ`, residual operator `T`, and initial state
`x₀`:
- `x^0 = x₀`;
- `x^1 = x₀ - T x₀`;
- for `k ≥ 1`, using sliding window size `w = min k m` and column indices `j : Fin w` tracking step
  `s(j) = k - w + j`, `x^{k+1} = aapStep p ω k (x^k) (T (x^k)) X_k F_k`. -/
noncomputable def aapTrajectory (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (x₀ : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | 1 => x₀ - T x₀
  | k + 2 =>
    let w := min (k + 1) m
    aapStep p ω (k + 1) (aapTrajectory T m p ω x₀ (k + 1))
      (T (aapTrajectory T m p ω x₀ (k + 1)))
      (colMatrix fun j : Fin w ↦
        aapTrajectory T m p ω x₀ (k + 1 - w + j.1 + 1) -
          aapTrajectory T m p ω x₀ (k + 1 - w + j.1))
      (colMatrix fun j : Fin w ↦
        T (aapTrajectory T m p ω x₀ (k + 1 - w + j.1 + 1)) -
          T (aapTrajectory T m p ω x₀ (k + 1 - w + j.1)))
  termination_by k => k
  decreasing_by all_goals omega

@[simp, grind =]
theorem aapTrajectory_zero (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (x₀ : EuclideanSpace ℝ n) :
    aapTrajectory T m p ω x₀ 0 = x₀ := by
  rw [aapTrajectory]

@[simp, grind =]
theorem aapTrajectory_one (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (x₀ : EuclideanSpace ℝ n) :
    aapTrajectory T m p ω x₀ 1 = x₀ - T x₀ := by
  rw [aapTrajectory]

/-- The initialization step `x^1 = x^0 - T x^0` of `aapTrajectory` equals `relaxedPicard T 1 x₀`. -/
theorem aapTrajectory_one_eq_relaxedPicard (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (x₀ : EuclideanSpace ℝ n) :
    aapTrajectory T m p ω x₀ 1 = relaxedPicard T 1 x₀ := by
  simp

/-- Unfolding recurrence for `aapTrajectory` at any step `k + 1` with `0 < k`, assembling the
sliding-window increment matrices of width `min k m`. -/
theorem aapTrajectory_succ_of_pos (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (x₀ : EuclideanSpace ℝ n) {k : ℕ} (hk : 0 < k) :
    aapTrajectory T m p ω x₀ (k + 1) =
      aapStep p ω k (aapTrajectory T m p ω x₀ k) (T (aapTrajectory T m p ω x₀ k))
        (colMatrix fun j : Fin (min k m) ↦
          aapTrajectory T m p ω x₀ (k - min k m + j.1 + 1) -
            aapTrajectory T m p ω x₀ (k - min k m + j.1))
        (colMatrix fun j : Fin (min k m) ↦
          T (aapTrajectory T m p ω x₀ (k - min k m + j.1 + 1)) -
            T (aapTrajectory T m p ω x₀ (k - min k m + j.1))) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [aapTrajectory]

/-- At non-mixing steps (`0 < k` and `¬ p ∣ k`), `aapTrajectory` advances by a relaxed Picard step
`relaxedPicard T ω`. -/
theorem aapTrajectory_succ_of_not_dvd (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (x₀ : EuclideanSpace ℝ n) {k : ℕ} (hk : 0 < k) (hp : ¬ p ∣ k) :
    aapTrajectory T m p ω x₀ (k + 1) =
      relaxedPicard T ω (aapTrajectory T m p ω x₀ k) := by
  rw [aapTrajectory_succ_of_pos T m p ω x₀ hk, aapStep_of_not_dvd hp, relaxedPicard_apply]

/-- At Anderson mixing steps (`0 < k` and `p ∣ k`), `aapTrajectory` advances by `andersonMixStep`
on the sliding window of width `min k m`. -/
theorem aapTrajectory_succ_of_dvd (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (x₀ : EuclideanSpace ℝ n) {k : ℕ} (hk : 0 < k) (hp : p ∣ k) :
    aapTrajectory T m p ω x₀ (k + 1) =
      andersonMixStep ω (aapTrajectory T m p ω x₀ k) (T (aapTrajectory T m p ω x₀ k))
        (colMatrix fun j : Fin (min k m) ↦
          aapTrajectory T m p ω x₀ (k - min k m + j.1 + 1) -
            aapTrajectory T m p ω x₀ (k - min k m + j.1))
        (colMatrix fun j : Fin (min k m) ↦
          T (aapTrajectory T m p ω x₀ (k - min k m + j.1 + 1)) -
            T (aapTrajectory T m p ω x₀ (k - min k m + j.1))) := by
  rw [aapTrajectory_succ_of_pos T m p ω x₀ hk, aapStep_of_dvd hp]

private lemma aapTrajectory_add_eq_of_pos_of_apply_eq_zero
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {m p : ℕ} {ω : ℝ}
    {x₀ : EuclideanSpace ℝ n} {k : ℕ} (hk0 : 0 < k)
    (hk : T (aapTrajectory T m p ω x₀ k) = 0) :
    ∀ d : ℕ, aapTrajectory T m p ω x₀ (k + d) = aapTrajectory T m p ω x₀ k
  | 0 => rfl
  | d + 1 => by
    have ih := aapTrajectory_add_eq_of_pos_of_apply_eq_zero hk0 hk d
    rw [← Nat.add_assoc, aapTrajectory_succ_of_pos T m p ω x₀ (Nat.add_pos_left hk0 d)]
    have hTd : T (aapTrajectory T m p ω x₀ (k + d)) = 0 := by rw [ih, hk]
    rw [hTd, aapStep_zero_residual, ih]

/-- **Exact fixed-point stationarity from any iterate `k`.** Once `T (aapTrajectory T m p ω x₀ k)`
vanishes, every subsequent iterate `aapTrajectory T m p ω x₀ (k + d)` remains equal to
`aapTrajectory T m p ω x₀ k`. -/
theorem aapTrajectory_add_eq_of_apply_eq_zero
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {m p : ℕ} {ω : ℝ}
    {x₀ : EuclideanSpace ℝ n} {k : ℕ}
    (hk : T (aapTrajectory T m p ω x₀ k) = 0) (d : ℕ) :
    aapTrajectory T m p ω x₀ (k + d) = aapTrajectory T m p ω x₀ k := by
  rcases k with _ | k
  · have h0 : T x₀ = 0 := by simpa using hk
    rcases d with _ | d
    · rfl
    · have h1 : aapTrajectory T m p ω x₀ 1 = x₀ := by simp [h0]
      have hT1 : T (aapTrajectory T m p ω x₀ 1) = 0 := by rw [h1, h0]
      calc aapTrajectory T m p ω x₀ (0 + (d + 1))
          = aapTrajectory T m p ω x₀ (1 + d) := by rw [Nat.zero_add, Nat.add_comm d 1]
        _ = aapTrajectory T m p ω x₀ 1 :=
            aapTrajectory_add_eq_of_pos_of_apply_eq_zero Nat.one_pos hT1 d
        _ = aapTrajectory T m p ω x₀ 0 := by simp [h1]
  · exact aapTrajectory_add_eq_of_pos_of_apply_eq_zero (Nat.succ_pos k) hk d

/-- **Initial root stationarity.** If `T x₀ = 0`, then `aapTrajectory T m p ω x₀ k = x₀` for every
`k : ℕ`. -/
theorem aapTrajectory_eq_of_apply_eq_zero
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {m p : ℕ} {ω : ℝ}
    {x₀ : EuclideanSpace ℝ n} (h0 : T x₀ = 0) (k : ℕ) :
    aapTrajectory T m p ω x₀ k = x₀ := by
  simpa using aapTrajectory_add_eq_of_apply_eq_zero (T := T) (m := m) (p := p) (ω := ω)
    (x₀ := x₀) (k := 0) (by simpa using h0) k

end AAPTrajectory

/-! ### 5. Non-Vacuity and Convergence-Restoration Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private def anisoMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 0], ![0, 2]]

private def anisoRhsFinTwo : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 2]

private def anisoRootFinTwo : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

private noncomputable def anisoResFinTwo (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  anisoMatrixFinTwo.toEuclideanLin y - anisoRhsFinTwo

private lemma isUnit_anisoMatrixFinTwo : IsUnit anisoMatrixFinTwo := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2]]
  have hAB : anisoMatrixFinTwo * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [anisoMatrixFinTwo, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA : B * anisoMatrixFinTwo = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [anisoMatrixFinTwo, B, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨⟨anisoMatrixFinTwo, B, hAB, hBA⟩, rfl⟩

private lemma anisoResFinTwo_apply_coords (y : EuclideanSpace ℝ (Fin 2)) :
    anisoResFinTwo y = WithLp.toLp 2 ![y 0 - 1, 2 * y 1 - 2] := by
  ext i
  fin_cases i <;>
    simp [anisoResFinTwo, anisoMatrixFinTwo, anisoRhsFinTwo, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_two]

private lemma anisoResFinTwo_root : anisoResFinTwo anisoRootFinTwo = 0 := by
  ext i
  fin_cases i <;> simp [anisoResFinTwo_apply_coords, anisoRootFinTwo]

private lemma relaxedPicard_anisoResFinTwo_zero_ne_root (ω : ℝ) :
    relaxedPicard anisoResFinTwo ω 0 ≠ anisoRootFinTwo := by
  intro h
  have h0 : (relaxedPicard anisoResFinTwo ω 0) 0 = anisoRootFinTwo 0 := congrArg (fun v ↦ v 0) h
  have h1 : (relaxedPicard anisoResFinTwo ω 0) 1 = anisoRootFinTwo 1 := congrArg (fun v ↦ v 1) h
  simp only [relaxedPicard_apply, anisoResFinTwo_apply_coords, anisoRootFinTwo, PiLp.zero_apply,
    PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h0 h1
  linarith

/-- Positive and negative fixed-point witnesses for `relaxedPicard` on the nontrivial carrier
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isFixedPt_and_not_isFixedPt_relaxedPicard_fin_two :
    ∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∃ x : EuclideanSpace ℝ (Fin 2), Function.IsFixedPt (relaxedPicard T 1) x) ∧
      (∃ y : EuclideanSpace ℝ (Fin 2), ¬ Function.IsFixedPt (relaxedPicard T 1) y) := by
  refine ⟨anisoResFinTwo, ⟨anisoRootFinTwo, ?_⟩, ⟨0, ?_⟩⟩
  · exact (isFixedPt_relaxedPicard_iff one_ne_zero).mpr anisoResFinTwo_root
  · rw [isFixedPt_relaxedPicard_iff one_ne_zero]
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [anisoResFinTwo_apply_coords] at hcoord

/-- **One-step separation on `EuclideanSpace ℝ (Fin 2)` between `relaxedPicard` and
`andersonMixStep`.** There exists a nonsingular affine residual `T y = A y - b` on
`EuclideanSpace ℝ (Fin 2)`, exact root `x*`, current state `x`, and secant matrices `X, F` with
`A * X = F` such that:
1. for *every* relaxation `ω : ℝ`, one relaxed Picard step `relaxedPicard T ω x` misses `x*`;
2. for *every* relaxation `ω : ℝ`, one Anderson mixing step `andersonMixStep ω x (T x) X F`
   recovers `x*` exactly (`T (andersonMixStep ω x (T x) X F) = 0`). -/
theorem exists_andersonMixStep_eq_root_and_relaxedPicard_ne_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x_star x : EuclideanSpace ℝ (Fin 2))
      (X F : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A ∧ A * X = F ∧ A.toEuclideanLin x_star = b ∧
      (∀ ω : ℝ, relaxedPicard (fun y ↦ A.toEuclideanLin y - b) ω x ≠ x_star) ∧
      (∀ ω : ℝ, andersonMixStep ω x (A.toEuclideanLin x - b) X F = x_star) := by
  refine ⟨anisoMatrixFinTwo, anisoRhsFinTwo, anisoRootFinTwo, 0, 1, anisoMatrixFinTwo,
    isUnit_anisoMatrixFinTwo, Matrix.mul_one anisoMatrixFinTwo,
    sub_eq_zero.mp anisoResFinTwo_root, relaxedPicard_anisoResFinTwo_zero_ne_root, fun ω ↦ ?_⟩
  refine andersonMixStep_eq_root_of_isUnit ω isUnit_anisoMatrixFinTwo
    (Matrix.mul_one anisoMatrixFinTwo) (sub_eq_zero.mp anisoResFinTwo_root) rfl ?_
  exact ⟨0 - anisoRootFinTwo, by simp⟩

/-- **Full-trajectory convergence restoration on `EuclideanSpace ℝ (Fin 2)`.** On the anisotropic
linear system `T y = diag(1, 2) y - (1, 2)` from `x₀ = 0` at unit relaxation `ω = 1`:
1. unaccelerated Picard `(relaxedPicard T 1)^[k] 0` never reaches the unique root `x* = (1, 1)` at
   any iteration `k : ℕ`;
2. Alternating Anderson–Picard `aapTrajectory T 2 2 1 0` reaches `x*` exactly at `k = 3` and
   remains equal to `x*` for every `k ≥ 3`. -/
theorem exists_aapTrajectory_converges_and_picard_oscillates_fin_two :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ x_star : EuclideanSpace ℝ (Fin 2)),
      T x_star = 0 ∧
      (∀ k : ℕ, (relaxedPicard T 1)^[k] x₀ ≠ x_star) ∧
      (∀ k : ℕ, 3 ≤ k → aapTrajectory T 2 2 1 x₀ k = x_star) := by
  refine ⟨anisoResFinTwo, 0, anisoRootFinTwo, anisoResFinTwo_root, ?_, ?_⟩
  · have hiter : ∀ k : ℕ, (relaxedPicard anisoResFinTwo 1)^[k + 1] 0 =
        if k % 2 = 0 then WithLp.toLp 2 ![1, 2] else WithLp.toLp 2 ![1, 0] := by
      intro k
      induction k with
      | zero =>
        ext i
        fin_cases i <;> simp [anisoResFinTwo_apply_coords]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, ↓reduceIte, hk1]
          ext i
          fin_cases i <;> simp [anisoResFinTwo_apply_coords]; norm_num
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, ↓reduceIte, hk1]
          ext i
          fin_cases i <;> simp [anisoResFinTwo_apply_coords]
    intro k
    rcases k with _ | k
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [anisoRootFinTwo] at h0
    · rw [hiter k]
      by_cases hk : k % 2 = 0 <;> simp only [hk, ↓reduceIte] <;> intro h <;>
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h <;>
        simp [anisoRootFinTwo] at h1
  · have hx1 : aapTrajectory anisoResFinTwo 2 2 1 0 1 = WithLp.toLp 2 ![1, 2] := by
      ext i
      fin_cases i <;> simp [anisoResFinTwo_apply_coords]
    have hx2 : aapTrajectory anisoResFinTwo 2 2 1 0 2 = WithLp.toLp 2 ![1, 0] := by
      rw [aapTrajectory_succ_of_not_dvd anisoResFinTwo 2 2 1 0 Nat.one_pos (by decide), hx1]
      ext i
      fin_cases i <;> simp [anisoResFinTwo_apply_coords]; norm_num
    have hx3 : aapTrajectory anisoResFinTwo 2 2 1 0 3 = anisoRootFinTwo := by
      rw [aapTrajectory_succ_of_dvd anisoResFinTwo 2 2 1 0 (by decide) (dvd_refl 2)]
      refine andersonMixStep_affine_colMatrix_eq_root 1 isUnit_anisoMatrixFinTwo
        (fun _ ↦ rfl) anisoResFinTwo_root _ _ ?_
      refine ⟨(1 / 2 : ℝ) • EuclideanSpace.single ⟨1, by decide⟩ 1, ?_⟩
      rw [map_smul, colMatrix_toEuclideanLin_single]
      change (1 / 2 : ℝ) •
          (aapTrajectory anisoResFinTwo 2 2 1 0 2 - aapTrajectory anisoResFinTwo 2 2 1 0 1) =
        aapTrajectory anisoResFinTwo 2 2 1 0 2 - anisoRootFinTwo
      rw [hx1, hx2]
      ext i
      fin_cases i <;> simp [anisoRootFinTwo]
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hT3 : anisoResFinTwo (aapTrajectory anisoResFinTwo 2 2 1 0 3) = 0 := by
      rw [hx3]
      exact anisoResFinTwo_root
    rw [aapTrajectory_add_eq_of_apply_eq_zero hT3 d, hx3]

/-- **Counterexample to adding `(X - ω • F) α` in Anderson mixing on `EuclideanSpace ℝ (Fin 2)`.**
There exist a nonsingular matrix `A : Matrix (Fin 2) (Fin 2) ℝ`, vectors
`b x_star x : EuclideanSpace ℝ (Fin 2)`, and increment matrices `X F : Matrix (Fin 2) (Fin 2) ℝ`
satisfying `IsUnit A`, `A * X = F`, `A.toEuclideanLin x_star = b`, and
`x - x_star ∈ LinearMap.range X.toEuclideanLin` such that for *every* relaxation `ω : ℝ`:
1. the subtracted multisecant update `andersonMixStep ω x (A.toEuclideanLin x - b) X F` recovers
   `x_star` exactly;
2. the added update `x - ω • f + (X - ω • F).toEuclideanLin (andersonWeights F f)` with
   `f = A.toEuclideanLin x - b` misses `x_star`. -/
theorem exists_printed_plus_andersonMixStep_ne_root_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x_star x : EuclideanSpace ℝ (Fin 2))
      (X F : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A ∧ A * X = F ∧ A.toEuclideanLin x_star = b ∧
      x - x_star ∈ LinearMap.range X.toEuclideanLin ∧
      (∀ ω : ℝ, andersonMixStep ω x (A.toEuclideanLin x - b) X F = x_star) ∧
      (∀ ω : ℝ,
        x - ω • (A.toEuclideanLin x - b) +
          (X - ω • F).toEuclideanLin (andersonWeights F (A.toEuclideanLin x - b)) ≠ x_star) := by
  have hroot : ∀ ω : ℝ,
      andersonMixStep ω 0 (anisoMatrixFinTwo.toEuclideanLin 0 - anisoRhsFinTwo)
        1 anisoMatrixFinTwo = anisoRootFinTwo := fun ω ↦
    andersonMixStep_eq_root_of_isUnit ω isUnit_anisoMatrixFinTwo
      (Matrix.mul_one anisoMatrixFinTwo) (sub_eq_zero.mp anisoResFinTwo_root) rfl
      ⟨0 - anisoRootFinTwo, by simp⟩
  refine ⟨anisoMatrixFinTwo, anisoRhsFinTwo, anisoRootFinTwo, 0, 1, anisoMatrixFinTwo,
    isUnit_anisoMatrixFinTwo, Matrix.mul_one anisoMatrixFinTwo,
    sub_eq_zero.mp anisoResFinTwo_root, ⟨0 - anisoRootFinTwo, by simp⟩, hroot, fun ω hplus ↦ ?_⟩
  have hminus := hroot ω
  rw [andersonMixStep_def] at hminus
  apply relaxedPicard_anisoResFinTwo_zero_ne_root ω
  ext i
  have hm := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hminus
  have hp := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hplus
  simp only [relaxedPicard_apply, anisoResFinTwo, PiLp.sub_apply, PiLp.add_apply] at hm hp ⊢
  linarith

end Witnesses

end Papers.arxiv_2505_08587
