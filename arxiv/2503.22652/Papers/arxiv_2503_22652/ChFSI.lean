module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Kodali, Kartick Ramakrishnan, Phani
   Motamarri, "Residual-based Chebyshev filtered subspace iteration for sparse Hermitian
   eigenvalue problems tolerant to inexact matrix-vector products", arXiv:2503.22652 (v5),
   https://arxiv.org/abs/2503.22652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22652/README.md.
-/

public import Papers.arxiv_2503_22652.Chebyshev
public import Papers.arxiv_2503_22652.ErrorRecurrence
public import Papers.arxiv_2503_22652.SubspaceAngle

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Filtered Subspace Iteration: Recurrence, Convergence, and Perturbed Angle Bounds

This module formalizes the exact and perturbed Chebyshev filtered subspace iteration (ChFSI)
algorithms, Rayleigh–Ritz subspace rotation, and principal-angle convergence theorems for
generalized Hermitian eigenvalue problems $A u_i = \lambda_i B u_i$ ($A$ Hermitian, $B$ positive
definite):

1. **Exact ChFSI recurrence (`chfsiIter`)**: defines the three-term matrix iteration
   $Y_{k+1} = a_k H Y_k + b_k Y_k + c_k Y_{k-1}$ with $Y_0 = X$ and
   $Y_1 = (\sigma_1 / e)(H - c I) X$, and proves `chfsiIter_eq_aeval` showing
   $Y_k = C_k(H) X$.
2. **Two-register filtering loop (`chebFiltRegisters`)**: models the two-register loop state
   `(X_reg, Y_reg, σ_reg)` and proves the exact loop invariant `chebFiltRegisters_eq` identifying
   the state after `t` steps with `(Y_t, Y_{t+1}, σ_{t+1})`.
3. **Rayleigh–Ritz projection (`posDef_conjTranspose_mul_mul`, `exists_rayleighRitz_update`)**:
   proves positive definiteness of the projected Gram matrix $Y^\dagger B Y$ for full-column-rank
   $Y$ and constructs the invertible rotation $E$ producing $B$-orthonormal Ritz vectors $Y E$
   with monotonically ordered Ritz values while preserving the column space $\mathcal{R}(Y)$.
4. **Exact ChFSI convergence (`abs_eval_scaledChebPoly_anti_of_le`, `accurateConv`,
   `accurateConv_ghep`)**: proves monotonicity of $|C_k(x)|$ on $(-\infty, \lambda_T]$ and
   establishes the subspace tangent contraction
   $\tan \angle(\mathcal{S}^{(i+1)}, \mathcal{S}) \le
   |C_p(\lambda_{n+1}) / C_p(\lambda_n)| \tan \angle(\mathcal{S}^{(i)}, \mathcal{S})$
   with strict contraction when $\lambda_n < \lambda_{n+1}$ and $p \ge 1$.
5. **Inexact subspace convergence (`apprxConv_unfactored`, `apprxConv`,
   `apprxConv_strict_decrease`, `apprxConv_strict_decrease_iff`,
   `apprxConv_two_sqrt_two_bound`)**: proves the perturbed principal-angle bound for
   $\underline{\mathcal{S}}^{(i+1)}$ (both in unfactored form valid at $\theta = 0$ and in
   factored secant/cosecant form for $\theta > 0$), establishes strict angle decrease and the
   $2\sqrt{2}$ perturbation cap under $\sec \theta + \csc \theta$, and proves
   $\sec \theta + \csc \theta \ge 2\sqrt{2}$ on $(0, \pi / 2)$.

## Main declarations

* `Papers.«arxiv-2503.22652».chfsiIter`, `Papers.«arxiv-2503.22652».chfsiIter_eq_aeval`.
* `Papers.«arxiv-2503.22652».chebFiltRegisters`, `Papers.«arxiv-2503.22652».chebFiltRegisters_eq`.
* `Papers.«arxiv-2503.22652».posDef_conjTranspose_mul_mul`,
  `Papers.«arxiv-2503.22652».exists_rayleighRitz_update`,
  `Papers.«arxiv-2503.22652».conjTranspose_cfcSqrt_mul`.
* `Papers.«arxiv-2503.22652».abs_eval_scaledChebPoly_anti_of_le`,
  `Papers.«arxiv-2503.22652».abs_eval_scaledChebPoly_lt_of_lt_of_le`,
  `Papers.«arxiv-2503.22652».disjoint_range_iff_isUnit_uTop_mul`,
  `Papers.«arxiv-2503.22652».accurateConv`, `Papers.«arxiv-2503.22652».accurateConv_ghep`.
* `Papers.«arxiv-2503.22652».apprxConv_unfactored`, `Papers.«arxiv-2503.22652».apprxConv`,
  `Papers.«arxiv-2503.22652».apprxConv_strict_decrease`,
  `Papers.«arxiv-2503.22652».apprxConv_strict_decrease_iff`,
  `Papers.«arxiv-2503.22652».apprxConv_two_sqrt_two_bound`.

## Source correspondence

Formalizes Section 2.1 (`alg:ChFSI`, `eqn:ChFSIrecurrence`, `alg:chebFilt`), Section 2.1.1
(`thm:accurateConv`), and Section 3.1 (`thm:apprxConv`, `eqn:convIneqApp`, `eqn:convIneqAppReq`)
from `arXiv:2503.22652v5`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Matrix ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_22652

/-! ### Exact ChFSI recurrence and polynomial evaluation -/

section ExactRecurrence

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Exact three-term Chebyshev filtered subspace iteration:
`Y_0 = X`, `Y_1 = (σ_1 / e) • ((H - c I) * X)`, and
`Y_{k+2} = a_{k+1} • (H * Y_{k+1}) + b_{k+1} • Y_{k+1} + c_{k+1} • Y_k`. -/
def chfsiIter (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) : ℕ → Matrix (Fin m) (Fin n) 𝕜
  | 0 => X
  | 1 =>
      (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        ((H - algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) (chebCenter lamT lamMax)) * X)
  | k + 2 =>
      chebRecCoeffA aLow lamT lamMax (k + 1) • (H * chfsiIter H aLow lamT lamMax X (k + 1)) +
        chebRecCoeffB aLow lamT lamMax (k + 1) • chfsiIter H aLow lamT lamMax X (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) • chfsiIter H aLow lamT lamMax X k

/-- Definitional expansion of `chfsiIter` at `0`. -/
@[simp, grind =]
theorem chfsiIter_zero (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) :
    chfsiIter H aLow lamT lamMax X 0 = X := rfl

/-- Definitional expansion of `chfsiIter` at `1`. -/
@[simp, grind =]
theorem chfsiIter_one (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) :
    chfsiIter H aLow lamT lamMax X 1 =
      (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) •
        ((H - algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) (chebCenter lamT lamMax)) * X) := rfl

/-- Definitional expansion of `chfsiIter` at `k + 2`. -/
@[simp, grind =]
theorem chfsiIter_succ_succ (H : Matrix (Fin m) (Fin m) 𝕜) (aLow lamT lamMax : ℝ)
    (X : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    chfsiIter H aLow lamT lamMax X (k + 2) =
      chebRecCoeffA aLow lamT lamMax (k + 1) • (H * chfsiIter H aLow lamT lamMax X (k + 1)) +
        chebRecCoeffB aLow lamT lamMax (k + 1) • chfsiIter H aLow lamT lamMax X (k + 1) +
        chebRecCoeffC aLow lamT lamMax (k + 1) • chfsiIter H aLow lamT lamMax X k := rfl

private lemma algebraMap_mul_eq_smul (r : ℝ) (Y : Matrix (Fin m) (Fin n) 𝕜) :
    algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r * Y = r • Y := by
  ext i j
  rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul, Pi.algebraMap_apply,
    Matrix.smul_apply, Algebra.smul_def]

/-- Exact polynomial identity `chfsiIter H aLow lamT lamMax X k = C_k(H) * X` for all `k : ℕ`
whenever `lamT < lamMax` and `aLow ≤ lamT`. -/
theorem chfsiIter_eq_aeval (H : Matrix (Fin m) (Fin m) 𝕜) {aLow lamT lamMax : ℝ}
    (h : lamT < lamMax) (ha : aLow ≤ lamT) (X : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    chfsiIter H aLow lamT lamMax X k =
      Polynomial.aeval H (scaledChebPoly aLow lamT lamMax k) * X := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [chfsiIter_zero, scaledChebPoly_zero, map_one, Matrix.one_mul]
    | 1 =>
      rw [chfsiIter_one, scaledChebPoly_one, map_mul, map_sub, Polynomial.aeval_C,
        Polynomial.aeval_X, Polynomial.aeval_C, Matrix.mul_assoc, algebraMap_mul_eq_smul]
    | k + 2 =>
      have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0 : k < k + 2 := Nat.lt_add_of_pos_right zero_lt_two
      rw [chfsiIter_succ_succ, ih (k + 1) hk1, ih k hk0, scaledChebPoly_succ_succ h ha k]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Matrix.add_mul, Matrix.mul_assoc, algebraMap_mul_eq_smul, Matrix.smul_mul]

end ExactRecurrence

/-! ### Algorithm 2 two-register loop invariant -/

section AlgorithmTwoRegisters

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Two-register loop state `(X_reg, Y_reg, σ_reg)` of the Chebyshev filtering procedure after `t`
iterations of the `for` loop. -/
def chebFiltRegisters (H : Matrix (Fin m) (Fin m) 𝕜) (lamMin lamT lamMax : ℝ)
    (X₀ : Matrix (Fin m) (Fin n) 𝕜) :
    ℕ → Matrix (Fin m) (Fin n) 𝕜 × Matrix (Fin m) (Fin n) 𝕜 × ℝ
  | 0 =>
      (X₀,
        (chebSigma lamMin lamT lamMax 1 / chebHalfWidth lamT lamMax) •
          ((H - algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) (chebCenter lamT lamMax)) * X₀),
        chebSigma lamMin lamT lamMax 1)
  | t + 1 =>
      let st := chebFiltRegisters H lamMin lamT lamMax X₀ t
      let σ_next := 1 / (2 / chebSigma lamMin lamT lamMax 1 - st.2.2)
      (st.2.1,
        (2 * σ_next / chebHalfWidth lamT lamMax) • (H * st.2.1) -
          (2 * σ_next * chebCenter lamT lamMax / chebHalfWidth lamT lamMax) • st.2.1 -
          (st.2.2 * σ_next) • st.1,
        σ_next)

/-- Definitional expansion of `chebFiltRegisters` at `0`. -/
@[simp, grind =]
theorem chebFiltRegisters_zero (H : Matrix (Fin m) (Fin m) 𝕜) (lamMin lamT lamMax : ℝ)
    (X₀ : Matrix (Fin m) (Fin n) 𝕜) :
    chebFiltRegisters H lamMin lamT lamMax X₀ 0 =
      (X₀,
        (chebSigma lamMin lamT lamMax 1 / chebHalfWidth lamT lamMax) •
          ((H - algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) (chebCenter lamT lamMax)) * X₀),
        chebSigma lamMin lamT lamMax 1) := rfl

/-- Definitional expansion of `chebFiltRegisters` at `t + 1`. -/
@[simp, grind =]
theorem chebFiltRegisters_succ (H : Matrix (Fin m) (Fin m) 𝕜) (lamMin lamT lamMax : ℝ)
    (X₀ : Matrix (Fin m) (Fin n) 𝕜) (t : ℕ) :
    chebFiltRegisters H lamMin lamT lamMax X₀ (t + 1) =
      let st := chebFiltRegisters H lamMin lamT lamMax X₀ t
      let σ_next := 1 / (2 / chebSigma lamMin lamT lamMax 1 - st.2.2)
      (st.2.1,
        (2 * σ_next / chebHalfWidth lamT lamMax) • (H * st.2.1) -
          (2 * σ_next * chebCenter lamT lamMax / chebHalfWidth lamT lamMax) • st.2.1 -
          (st.2.2 * σ_next) • st.1,
        σ_next) := rfl

/-- Two-register loop invariant: after `t` loop iterations, the register triple equals
`(Y_t, Y_{t+1}, σ_{t+1})`. -/
theorem chebFiltRegisters_eq (H : Matrix (Fin m) (Fin m) 𝕜) (lamMin lamT lamMax : ℝ)
    (X₀ : Matrix (Fin m) (Fin n) 𝕜) (t : ℕ) :
    chebFiltRegisters H lamMin lamT lamMax X₀ t =
      (chfsiIter H lamMin lamT lamMax X₀ t,
        chfsiIter H lamMin lamT lamMax X₀ (t + 1),
        chebSigma lamMin lamT lamMax (t + 1)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [chebFiltRegisters_succ, ih]
    dsimp only
    rw [← chebSigma_succ_succ lamMin lamT lamMax t, chfsiIter_succ_succ,
      chebRecCoeffA_def, chebRecCoeffB_def, chebRecCoeffC_def]
    simp only [neg_smul, ← sub_eq_add_neg]

end AlgorithmTwoRegisters

/-! ### Rayleigh–Ritz projection and subspace rotation -/

section RayleighRitz

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- If `B` is positive definite and `Matrix.toEuclideanLin Y` is injective, then `Yᴴ * B * Y`
is positive definite. -/
theorem posDef_conjTranspose_mul_mul {B : Matrix (Fin m) (Fin m) 𝕜} (hB : B.PosDef)
    (Y : Matrix (Fin m) (Fin n) 𝕜) (hY : Function.Injective (Matrix.toEuclideanLin Y)) :
    (Yᴴ * B * Y).PosDef := by
  have hY_mulVec : Function.Injective Y.mulVec := by
    intro u v huv
    have hlin : Matrix.toEuclideanLin Y (WithLp.toLp 2 u) =
        Matrix.toEuclideanLin Y (WithLp.toLp 2 v) := by
      ext i
      exact congr_fun huv i
    exact congrArg WithLp.ofLp (hY hlin)
  exact hB.conjTranspose_mul_mul_same hY_mulVec

/-- **Rayleigh–Ritz projection step**: given `A.IsHermitian`, `B.PosDef`, and full-column-rank
`Y : Matrix (Fin m) (Fin n) 𝕜`, there exist an invertible matrix `E : Matrix (Fin n) (Fin n) 𝕜`
and monotonically ordered real Ritz values `ritzVals : Fin n → ℝ` solving
`(Yᴴ * A * Y) * E = (Yᴴ * B * Y) * E * diag(ritzVals)`, such that `Y * E` is `B`-orthonormal,
`A`-diagonalizes to `diag(ritzVals)`, and spans the same column subspace as `Y`. -/
theorem exists_rayleighRitz_update {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) (Y : Matrix (Fin m) (Fin n) 𝕜)
    (hY : Function.Injective (Matrix.toEuclideanLin Y)) :
    ∃ (E : Matrix (Fin n) (Fin n) 𝕜) (ritzVals : Fin n → ℝ),
      IsUnit E ∧ Monotone ritzVals ∧
        (Yᴴ * A * Y) * E =
          (Yᴴ * B * Y) * E * Matrix.diagonal (RCLike.ofReal ∘ ritzVals) ∧
        (Y * E)ᴴ * B * (Y * E) = 1 ∧
        (Y * E)ᴴ * A * (Y * E) = Matrix.diagonal (RCLike.ofReal ∘ ritzVals) ∧
        LinearMap.range (Matrix.toEuclideanLin (Y * E)) =
          LinearMap.range (Matrix.toEuclideanLin Y) := by
  have hAY : (Yᴴ * A * Y).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul Y hA
  have hBY : (Yᴴ * B * Y).PosDef := posDef_conjTranspose_mul_mul hB Y hY
  obtain ⟨E, ritzVals, hE_unit, hmono, hEBE, hEAE, hAE⟩ :=
    exists_ordered_ghep_eigendecomp hAY hBY
  have hYE_B : (Y * E)ᴴ * B * (Y * E) = 1 := by
    calc
      (Y * E)ᴴ * B * (Y * E) = Eᴴ * (Yᴴ * B * Y) * E := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := hEBE
  have hYE_A : (Y * E)ᴴ * A * (Y * E) = Matrix.diagonal (RCLike.ofReal ∘ ritzVals) := by
    calc
      (Y * E)ᴴ * A * (Y * E) = Eᴴ * (Yᴴ * A * Y) * E := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ ritzVals) := hEAE
  have hrange : LinearMap.range (Matrix.toEuclideanLin (Y * E)) =
      LinearMap.range (Matrix.toEuclideanLin Y) := by
    have hE_det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).1 hE_unit
    ext z
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨Matrix.toEuclideanLin E c, ?_⟩
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    · rintro ⟨c, rfl⟩
      refine ⟨Matrix.toEuclideanLin E⁻¹ c, ?_⟩
      change WithLp.toLp 2 ((Y * E) *ᵥ (E⁻¹ *ᵥ c.ofLp)) = WithLp.toLp 2 (Y *ᵥ c.ofLp)
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv E hE_det, Matrix.mul_one]
  exact ⟨E, ritzVals, hE_unit, hmono, hAE, hYE_B, hYE_A, hrange⟩

/-- Isometry transfer for `B^{1/2}`: when `B` is positive definite,
`(CFC.sqrt B * X)ᴴ * (CFC.sqrt B * X) = Xᴴ * B * X`, so `B`-orthonormal columns map to
Euclidean-orthonormal columns. -/
theorem conjTranspose_cfcSqrt_mul {B : Matrix (Fin m) (Fin m) 𝕜} (hB : B.PosDef)
    (X : Matrix (Fin m) (Fin n) 𝕜) :
    (CFC.sqrt B * X)ᴴ * (CFC.sqrt B * X) = Xᴴ * B * X := by
  have hS_herm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  have hS_sq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  calc
    (CFC.sqrt B * X)ᴴ * (CFC.sqrt B * X) = Xᴴ * ((CFC.sqrt B)ᴴ * CFC.sqrt B) * X := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Xᴴ * (CFC.sqrt B * CFC.sqrt B) * X := by rw [hS_herm.eq]
    _ = Xᴴ * B * X := by rw [hS_sq]

end RayleighRitz

/-! ### Scaled Chebyshev monotonicity and exact ChFSI convergence -/

section ScaledChebyshevMonotonicity

private lemma abs_eval_T_eq_cosh_arcosh_of_le {y : ℝ} (hy : y ≤ -1) (k : ℕ) :
    |(Polynomial.Chebyshev.T ℝ k).eval y| = Real.cosh ((k : ℝ) * Real.arcosh (-y)) := by
  have h1 : 1 ≤ -y := by linarith
  have hneg : y = -Real.cosh (Real.arcosh (-y)) := by
    rw [Real.cosh_arcosh h1, neg_neg]
  have hcosh_pos : 0 < Real.cosh ((k : ℝ) * Real.arcosh (-y)) := Real.cosh_pos _
  conv_lhs => rw [hneg]
  have hev : (Polynomial.Chebyshev.T ℝ k).eval (-Real.cosh (Real.arcosh (-y))) =
      (-1 : ℝ) ^ (k : ℤ) * (Polynomial.Chebyshev.T ℝ k).eval (Real.cosh (Real.arcosh (-y))) := by
    have ht := Polynomial.Chebyshev.T_eval_neg ℝ (k : ℤ) (Real.cosh (Real.arcosh (-y)))
    simpa only [Int.cast_negOnePow] using ht
  rw [hev, abs_mul, abs_zpow, abs_neg, abs_one, Polynomial.Chebyshev.T_real_cosh,
    Int.cast_natCast, abs_of_pos hcosh_pos]
  simp

/-- Antitonicity of `|C_k(x)|` on `(-∞, λ_T]`: for `x₁ ≤ x₂ ≤ λ_T < λ_max` and `a_low ≤ λ_T`,
`|C_k(x₂)| ≤ |C_k(x₁)|`. -/
theorem abs_eval_scaledChebPoly_anti_of_le {aLow lamT lamMax x₁ x₂ : ℝ} (h : lamT < lamMax)
    (ha : aLow ≤ lamT) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ lamT) (k : ℕ) :
    |(scaledChebPoly aLow lamT lamMax k).eval x₂| ≤
      |(scaledChebPoly aLow lamT lamMax k).eval x₁| := by
  have hy_low : 1 ≤ |(Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow)| :=
    Polynomial.Chebyshev.one_le_abs_eval_T_real k
      (by linarith [neg_le_abs (chebAffineScalar lamT lamMax aLow),
        chebAffineScalar_le_neg_one_of_le h ha])
  have hden_pos :
      0 < |(Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow)| := by linarith
  have hy₁ : chebAffineScalar lamT lamMax x₁ ≤ -1 :=
    chebAffineScalar_le_neg_one_of_le h (hx.trans hx₂)
  have hy₂ : chebAffineScalar lamT lamMax x₂ ≤ -1 :=
    chebAffineScalar_le_neg_one_of_le h hx₂
  have hy_mono : chebAffineScalar lamT lamMax x₁ ≤ chebAffineScalar lamT lamMax x₂ :=
    chebAffineScalar_mono h hx
  have h1_le_neg₂ : 1 ≤ -chebAffineScalar lamT lamMax x₂ := by linarith
  have h1_le_neg₁ : 1 ≤ -chebAffineScalar lamT lamMax x₁ := by linarith
  have harc_le : Real.arcosh (-chebAffineScalar lamT lamMax x₂) ≤
      Real.arcosh (-chebAffineScalar lamT lamMax x₁) :=
    (Real.arcosh_le_arcosh (by linarith) (by linarith)).2 (by linarith)
  have hmul_le : (k : ℝ) * Real.arcosh (-chebAffineScalar lamT lamMax x₂) ≤
      (k : ℝ) * Real.arcosh (-chebAffineScalar lamT lamMax x₁) :=
    mul_le_mul_of_nonneg_left harc_le (Nat.cast_nonneg k)
  have hcosh_le : Real.cosh ((k : ℝ) * Real.arcosh (-chebAffineScalar lamT lamMax x₂)) ≤
      Real.cosh ((k : ℝ) * Real.arcosh (-chebAffineScalar lamT lamMax x₁)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k)
        (Real.arcosh_nonneg h1_le_neg₂)),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.arcosh_nonneg h1_le_neg₁))]
    exact hmul_le
  rw [eval_scaledChebPoly, eval_scaledChebPoly, abs_div, abs_div,
    abs_eval_T_eq_cosh_arcosh_of_le hy₂ k, abs_eval_T_eq_cosh_arcosh_of_le hy₁ k]
  exact div_le_div_of_nonneg_right hcosh_le hden_pos.le

/-- Strict antitonicity of `|C_k(x)|` on `(-∞, λ_T]` for `1 ≤ k`: when `x₁ < x₂ ≤ λ_T < λ_max`
and `a_low ≤ λ_T`, `|C_k(x₂)| < |C_k(x₁)|`. -/
theorem abs_eval_scaledChebPoly_lt_of_lt_of_le {aLow lamT lamMax x₁ x₂ : ℝ} (h : lamT < lamMax)
    (ha : aLow ≤ lamT) (hx : x₁ < x₂) (hx₂ : x₂ ≤ lamT) {k : ℕ} (hk : 1 ≤ k) :
    |(scaledChebPoly aLow lamT lamMax k).eval x₂| <
      |(scaledChebPoly aLow lamT lamMax k).eval x₁| := by
  have hy_low : 1 ≤ |(Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow)| :=
    Polynomial.Chebyshev.one_le_abs_eval_T_real k
      (by linarith [neg_le_abs (chebAffineScalar lamT lamMax aLow),
        chebAffineScalar_le_neg_one_of_le h ha])
  have hden_pos :
      0 < |(Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow)| := by linarith
  have hy₁ : chebAffineScalar lamT lamMax x₁ ≤ -1 :=
    chebAffineScalar_le_neg_one_of_le h (hx.le.trans hx₂)
  have hy₂ : chebAffineScalar lamT lamMax x₂ ≤ -1 :=
    chebAffineScalar_le_neg_one_of_le h hx₂
  have hy_lt : chebAffineScalar lamT lamMax x₁ < chebAffineScalar lamT lamMax x₂ :=
    chebAffineScalar_strictMono h hx
  have h1_le_neg₂ : 1 ≤ -chebAffineScalar lamT lamMax x₂ := by linarith
  have h1_le_neg₁ : 1 ≤ -chebAffineScalar lamT lamMax x₁ := by linarith
  have harc_lt : Real.arcosh (-chebAffineScalar lamT lamMax x₂) <
      Real.arcosh (-chebAffineScalar lamT lamMax x₁) :=
    (Real.arcosh_lt_arcosh (by linarith) (by linarith)).2 (by linarith)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmul_lt : (k : ℝ) * Real.arcosh (-chebAffineScalar lamT lamMax x₂) <
      (k : ℝ) * Real.arcosh (-chebAffineScalar lamT lamMax x₁) :=
    mul_lt_mul_of_pos_left harc_lt hk_pos
  have hcosh_lt : Real.cosh ((k : ℝ) * Real.arcosh (-chebAffineScalar lamT lamMax x₂)) <
      Real.cosh ((k : ℝ) * Real.arcosh (-chebAffineScalar lamT lamMax x₁)) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg (mul_nonneg hk_pos.le (Real.arcosh_nonneg h1_le_neg₂)),
      abs_of_nonneg (mul_nonneg hk_pos.le (Real.arcosh_nonneg h1_le_neg₁))]
    exact hmul_lt
  rw [eval_scaledChebPoly, eval_scaledChebPoly, abs_div, abs_div,
    abs_eval_T_eq_cosh_arcosh_of_le hy₂ k, abs_eval_T_eq_cosh_arcosh_of_le hy₁ k]
  exact div_lt_div_of_pos_right hcosh_lt hden_pos

end ScaledChebyshevMonotonicity

section ExactAndApproximateHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private def uTop {n k : ℕ} (U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) :
    Matrix (Fin (n + k)) (Fin n) 𝕜 :=
  U.submatrix id (finSumFinEquiv ∘ Sum.inl)

private def uBot {n k : ℕ} (U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜) :
    Matrix (Fin (n + k)) (Fin k) 𝕜 :=
  U.submatrix id (finSumFinEquiv ∘ Sum.inr)

private def chebDiagTop {n k : ℕ} (aLow lamT lamMax : ℝ) (lam : Fin (n + k) → ℝ) (p : ℕ) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.diagonal fun a ↦
    RCLike.ofReal ((scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inl a))))

private def chebDiagBot {n k : ℕ} (aLow lamT lamMax : ℝ) (lam : Fin (n + k) → ℝ) (p : ℕ) :
    Matrix (Fin k) (Fin k) 𝕜 :=
  Matrix.diagonal fun b ↦
    RCLike.ofReal ((scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inr b))))

private lemma uTop_conjTranspose_mul_aeval {n k : ℕ}
    {H_hat U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) {lam : Fin (n + k) → ℝ}
    (hspec : H_hat = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    (aLow lamT lamMax : ℝ) (p : ℕ) (X_hat : Matrix (Fin (n + k)) (Fin n) 𝕜) :
    (uTop U)ᴴ * (Polynomial.aeval H_hat (scaledChebPoly aLow lamT lamMax p) * X_hat) =
      chebDiagTop aLow lamT lamMax lam p * ((uTop U)ᴴ * X_hat) := by
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  let d : Fin (n + k) → 𝕜 :=
    fun i ↦ RCLike.ofReal ((scaledChebPoly aLow lamT lamMax p).eval (lam i))
  have haev : Polynomial.aeval H_hat (scaledChebPoly aLow lamT lamMax p) =
      U * Matrix.diagonal d * Uᴴ := by
    rw [hspec, aeval_conj_unitary hU lam]
  have hleft : (uTop U)ᴴ * (U * Matrix.diagonal d * Uᴴ) =
      chebDiagTop aLow lamT lamMax lam p * (uTop U)ᴴ := by
    ext a q
    have huU : ∀ r : Fin (n + k),
        ((uTop U)ᴴ * U) a r = (1 : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜)
          (finSumFinEquiv (Sum.inl a)) r := fun r ↦ by
      rw [← hUHU]
      simp [uTop, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have h1 : ((uTop U)ᴴ * (U * Matrix.diagonal d * Uᴴ)) a q =
        (((uTop U)ᴴ * U) * (Matrix.diagonal d * Uᴴ)) a q := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply]
    simp_rw [huU]
    rw [Finset.sum_eq_single (finSumFinEquiv (Sum.inl a))]
    · rw [Matrix.one_apply_eq, one_mul, Matrix.mul_apply,
        Finset.sum_eq_single (finSumFinEquiv (Sum.inl a))]
      · rw [Matrix.diagonal_apply_eq, chebDiagTop, Matrix.diagonal_mul]
        simp [uTop, Matrix.conjTranspose_apply, d]
      · intro s _ hs
        rw [Matrix.diagonal_apply_ne _ hs.symm, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro r _ hr
      rw [Matrix.one_apply_ne hr.symm, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [haev, ← Matrix.mul_assoc, hleft, Matrix.mul_assoc]

private lemma uBot_conjTranspose_mul_aeval {n k : ℕ}
    {H_hat U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) {lam : Fin (n + k) → ℝ}
    (hspec : H_hat = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    (aLow lamT lamMax : ℝ) (p : ℕ) (X_hat : Matrix (Fin (n + k)) (Fin n) 𝕜) :
    (uBot U)ᴴ * (Polynomial.aeval H_hat (scaledChebPoly aLow lamT lamMax p) * X_hat) =
      chebDiagBot aLow lamT lamMax lam p * ((uBot U)ᴴ * X_hat) := by
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  let d : Fin (n + k) → 𝕜 :=
    fun i ↦ RCLike.ofReal ((scaledChebPoly aLow lamT lamMax p).eval (lam i))
  have haev : Polynomial.aeval H_hat (scaledChebPoly aLow lamT lamMax p) =
      U * Matrix.diagonal d * Uᴴ := by
    rw [hspec, aeval_conj_unitary hU lam]
  have hleft : (uBot U)ᴴ * (U * Matrix.diagonal d * Uᴴ) =
      chebDiagBot aLow lamT lamMax lam p * (uBot U)ᴴ := by
    ext b q
    have huU : ∀ r : Fin (n + k),
        ((uBot U)ᴴ * U) b r = (1 : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜)
          (finSumFinEquiv (Sum.inr b)) r := fun r ↦ by
      rw [← hUHU]
      simp [uBot, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have h1 : ((uBot U)ᴴ * (U * Matrix.diagonal d * Uᴴ)) b q =
        (((uBot U)ᴴ * U) * (Matrix.diagonal d * Uᴴ)) b q := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply]
    simp_rw [huU]
    rw [Finset.sum_eq_single (finSumFinEquiv (Sum.inr b))]
    · rw [Matrix.one_apply_eq, one_mul, Matrix.mul_apply,
        Finset.sum_eq_single (finSumFinEquiv (Sum.inr b))]
      · rw [Matrix.diagonal_apply_eq, chebDiagBot, Matrix.diagonal_mul]
        simp [uBot, Matrix.conjTranspose_apply, d]
      · intro s _ hs
        rw [Matrix.diagonal_apply_ne _ hs.symm, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro r _ hr
      rw [Matrix.one_apply_ne hr.symm, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [haev, ← Matrix.mul_assoc, hleft, Matrix.mul_assoc]

private lemma chebDiagTop_props {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {lam : Fin (n + k) → ℝ} (hlam_mono : Monotone lam) {aLow lamT lamMax : ℝ}
    (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT) (p : ℕ) :
    let lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    IsUnit (chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p) ∧
      0 < |(scaledChebPoly aLow lamT lamMax p).eval lam_n| ∧
      ‖(chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹‖ ≤
        |(scaledChebPoly aLow lamT lamMax p).eval lam_n|⁻¹ := by
  dsimp only
  let idx_n : Fin (n + k) := finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
  let idx_np1 : Fin (n + k) := finSumFinEquiv (Sum.inr ⟨0, hk⟩)
  let lam_n : ℝ := lam idx_n
  have hidx_n_le : idx_n ≤ idx_np1 := by
    rw [Fin.le_def]
    dsimp only [idx_n, idx_np1]
    simp
  have hlam_n_le : lam_n ≤ lamT := (hlam_mono hidx_n_le).trans hlamT
  have hcn_pos : 0 < |(scaledChebPoly aLow lamT lamMax p).eval lam_n| :=
    (abs_eval_scaledChebPoly_pos_of_le h ha hlam_n_le p).1.trans_le
      (abs_eval_scaledChebPoly_pos_of_le h ha hlam_n_le p).2
  have ha_ge : ∀ a : Fin n,
      |(scaledChebPoly aLow lamT lamMax p).eval lam_n| ≤
        |(scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inl a)))| :=
    fun a ↦ by
      have hidx_a : finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin k) ≤ idx_n := by
        rw [Fin.le_def]
        dsimp only [idx_n]
        simp
        omega
      exact abs_eval_scaledChebPoly_anti_of_le h ha (hlam_mono hidx_a) hlam_n_le p
  let d : Fin n → 𝕜 := fun a ↦
    RCLike.ofReal ((scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inl a))))
  let dinv : Fin n → 𝕜 := fun a ↦ (d a)⁻¹
  have hd_ne : ∀ a : Fin n, d a ≠ 0 := fun a h0 ↦ by
    have hnorm0 : ‖d a‖ = 0 := by rw [h0, norm_zero]
    rw [RCLike.norm_ofReal] at hnorm0
    linarith [ha_ge a]
  have hunit : IsUnit (chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    change IsUnit (Matrix.diagonal d).det
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hd_ne a)
  have hinv_eq : (chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹ = Matrix.diagonal dinv := by
    refine Matrix.inv_eq_left_inv ?_
    change Matrix.diagonal dinv * Matrix.diagonal d = 1
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun a ↦ dinv a * d a) = (fun _ : Fin n ↦ (1 : 𝕜)) :=
      funext fun a ↦ inv_mul_cancel₀ (hd_ne a)
    rw [h1, Matrix.diagonal_one]
  have hinv_norm : ‖(chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹‖ ≤
      |(scaledChebPoly aLow lamT lamMax p).eval lam_n|⁻¹ := by
    rw [hinv_eq, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hcn_pos.le)).2 fun a ↦ ?_
    change ‖(d a)⁻¹‖ ≤ |(scaledChebPoly aLow lamT lamMax p).eval lam_n|⁻¹
    rw [norm_inv, RCLike.norm_ofReal]
    exact inv_anti₀ hcn_pos (ha_ge a)
  exact ⟨hunit, hcn_pos, hinv_norm⟩

private lemma chebDiagBot_norm_le {n k : ℕ} (hk : 0 < k)
    {lam : Fin (n + k) → ℝ} (hlam_mono : Monotone lam) {aLow lamT lamMax : ℝ}
    (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax) (p : ℕ) :
    ‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p‖ ≤
      |(scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)))| := by
  let idx_np1 : Fin (n + k) := finSumFinEquiv (Sum.inr ⟨0, hk⟩)
  let lam_np1 : ℝ := lam idx_np1
  rw [chebDiagBot, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun b ↦ ?_
  rw [RCLike.norm_ofReal]
  let lam_b : ℝ := lam (finSumFinEquiv (Sum.inr b))
  have hidx_b : idx_np1 ≤ finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin k) := by
    rw [Fin.le_def]
    dsimp only [idx_np1]
    simp
  have hlam_np1_le_b : lam_np1 ≤ lam_b := hlam_mono hidx_b
  by_cases hbT : lam_b ≤ lamT
  · exact abs_eval_scaledChebPoly_anti_of_le h ha hlam_np1_le_b hbT p
  · push Not at hbT
    have h1 := abs_eval_scaledChebPoly_le_of_mem_Icc (aLow := aLow) h
      ⟨hbT.le, hlamMax _⟩ p
    have h2 := (abs_eval_scaledChebPoly_pos_of_le (aLow := aLow) h ha hlamT p).2
    exact h1.trans h2

private lemma exists_orthonormal_basis_matrix {m n : ℕ}
    (Si : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m))) (hdim : Module.finrank 𝕜 Si = n) :
    ∃ X_hat : Matrix (Fin m) (Fin n) 𝕜,
      X_hatᴴ * X_hat = 1 ∧ LinearMap.range (Matrix.toEuclideanLin X_hat) = Si := by
  let b : OrthonormalBasis (Fin n) 𝕜 Si :=
    (stdOrthonormalBasis 𝕜 Si).reindex (finCongr hdim)
  let X_hat : Matrix (Fin m) (Fin n) 𝕜 :=
    Matrix.of fun r j ↦ (b j : EuclideanSpace 𝕜 (Fin m)).ofLp r
  have hX_orth : X_hatᴴ * X_hat = 1 := by
    ext i j
    have horth := orthonormal_iff_ite.mp b.orthonormal i j
    have hinner : ⟪(b i : EuclideanSpace 𝕜 (Fin m)), (b j : EuclideanSpace 𝕜 (Fin m))⟫_𝕜 =
        (X_hatᴴ * X_hat) i j := by
      rw [PiLp.inner_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [RCLike.inner_apply, Matrix.conjTranspose_apply, mul_comm]
      rfl
    rw [← hinner]
    change ⟪b i, b j⟫_𝕜 = (1 : Matrix (Fin n) (Fin n) 𝕜) i j
    rw [horth, Matrix.one_apply]
  have hcol : ∀ j : Fin n,
      Matrix.toEuclideanLin X_hat (EuclideanSpace.single j (1 : 𝕜)) =
        (b j : EuclideanSpace 𝕜 (Fin m)) := fun j ↦ by
    ext r
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.single, PiLp.ofLp_single]
    rw [Finset.sum_eq_single j]
    · simp [X_hat]
    · intro l _ hl
      simp [hl]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hrange : LinearMap.range (Matrix.toEuclideanLin X_hat) = Si := by
    ext v
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      have hc : c = ∑ j : Fin n, c.ofLp j • EuclideanSpace.single j (1 : 𝕜) := by
        ext j
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
        · simp [EuclideanSpace.single]
        · intro l _ hl
          simp [EuclideanSpace.single, hl.symm]
        · intro hmem
          exact absurd (Finset.mem_univ j) hmem
      rw [hc, map_sum]
      refine Submodule.sum_mem Si fun j _ ↦ ?_
      rw [map_smul, hcol j]
      exact Si.smul_mem (c.ofLp j) (b j).2
    · intro hv
      let x : Si := ⟨v, hv⟩
      let c : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 (fun j ↦ b.repr x j)
      refine ⟨c, ?_⟩
      have hc : c = ∑ j : Fin n, b.repr x j • EuclideanSpace.single j (1 : 𝕜) := by
        ext j
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
        · simp [c, EuclideanSpace.single]
        · intro l _ hl
          simp [EuclideanSpace.single, hl.symm]
        · intro hmem
          exact absurd (Finset.mem_univ j) hmem
      rw [hc, map_sum]
      have hsum : (∑ j : Fin n, b.repr x j • (b j : EuclideanSpace 𝕜 (Fin m))) =
          ((∑ j : Fin n, b.repr x j • b j : Si) : EuclideanSpace 𝕜 (Fin m)) := by
        simp
      simp_rw [map_smul, hcol]
      rw [hsum, b.sum_repr x]
  exact ⟨X_hat, hX_orth, hrange⟩

private lemma isUnit_uTop_iff_disjoint_range {n k : ℕ}
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜)
    {X_hat : Matrix (Fin (n + k)) (Fin n) 𝕜}
    (hX_inj : Function.Injective (Matrix.toEuclideanLin X_hat)) :
    Disjoint (LinearMap.range (Matrix.toEuclideanLin X_hat))
        (LinearMap.range (Matrix.toEuclideanLin (uBot U))) ↔
      IsUnit ((uTop U)ᴴ * X_hat) := by
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have hUh_mem : Uᴴ ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜 := Unitary.star_mem hU
  let e : EuclideanSpace 𝕜 (Fin (n + k)) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (n + k)) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Uᴴ, hUh_mem⟩
  have he_apply : ∀ z : EuclideanSpace 𝕜 (Fin (n + k)),
      e z = Matrix.toEuclideanLin Uᴴ z := fun z ↦ by
    simp [e, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
  have hrange_map : ∀ {p : ℕ} (M : Matrix (Fin (n + k)) (Fin p) 𝕜),
      (LinearMap.range (Matrix.toEuclideanLin M)).map e.toLinearEquiv.toLinearMap =
        LinearMap.range (Matrix.toEuclideanLin (Uᴴ * M)) := fun M ↦ by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨c, ?_⟩
      change Matrix.toEuclideanLin (Uᴴ * M) c = e (Matrix.toEuclideanLin M c)
      rw [he_apply]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    · rintro ⟨c, rfl⟩
      refine ⟨Matrix.toEuclideanLin M c, ⟨c, rfl⟩, ?_⟩
      change e (Matrix.toEuclideanLin M c) = Matrix.toEuclideanLin (Uᴴ * M) c
      rw [he_apply]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hU₁_map : Uᴴ * uTop U = blockTopId (𝕜 := 𝕜) n k := by
    ext i j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    have hij : (Uᴴ * uTop U) (finSumFinEquiv s) j =
        (Uᴴ * U) (finSumFinEquiv s) (finSumFinEquiv (Sum.inl j)) := by
      simp [uTop, Matrix.mul_apply]
    rw [hij, hUHU]
    cases s with
    | inl a =>
      by_cases h : a = j
      · subst h; simp [blockTopId_def]
      · have hne : finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin k) ≠
            finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin k) :=
          fun heq ↦ h (Sum.inl.inj (finSumFinEquiv.injective heq))
        simp only [Matrix.one_apply, hne, ↓reduceIte]
        simp [blockTopId_def, h]
    | inr b =>
      have hne : finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin k) ≠
          finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin k) :=
        fun heq ↦ Sum.inr_ne_inl (finSumFinEquiv.injective heq)
      simp only [Matrix.one_apply, hne, ↓reduceIte]
      simp [blockTopId_def]
  have hU₂_map : Uᴴ * uBot U = blockBotId (𝕜 := 𝕜) n k := by
    ext i j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    have hij : (Uᴴ * uBot U) (finSumFinEquiv s) j =
        (Uᴴ * U) (finSumFinEquiv s) (finSumFinEquiv (Sum.inr j)) := by
      simp [uBot, Matrix.mul_apply]
    rw [hij, hUHU]
    cases s with
    | inl a =>
      have hne : finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin k) ≠
          finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin k) :=
        fun heq ↦ Sum.inl_ne_inr (finSumFinEquiv.injective heq)
      simp only [Matrix.one_apply, hne, ↓reduceIte]
      simp [blockBotId_def]
    | inr b =>
      by_cases h : b = j
      · subst h; simp [blockBotId_def]
      · have hne : finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin k) ≠
            finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin k) :=
          fun heq ↦ h (Sum.inr.inj (finSumFinEquiv.injective heq))
        simp only [Matrix.one_apply, hne, ↓reduceIte]
        simp [blockBotId_def, h]
  have htop_UX : (blockTopId (𝕜 := 𝕜) n k)ᴴ * (Uᴴ * X_hat) = (uTop U)ᴴ * X_hat := by
    rw [← hU₁_map, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ X_hat, hUU, Matrix.one_mul]
  have hUX_inj : Function.Injective (Matrix.toEuclideanLin (Uᴴ * X_hat)) := by
    intro c₁ c₂ hc
    have hc' : e (Matrix.toEuclideanLin X_hat c₁) = e (Matrix.toEuclideanLin X_hat c₂) := by
      rw [he_apply, he_apply]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hc
    exact hX_inj (e.injective hc')
  have hdisj_map : Disjoint (LinearMap.range (Matrix.toEuclideanLin X_hat))
      (LinearMap.range (Matrix.toEuclideanLin (uBot U))) ↔
      Disjoint (LinearMap.range (Matrix.toEuclideanLin (blockBotId (𝕜 := 𝕜) n k)))
        (LinearMap.range (Matrix.toEuclideanLin (Uᴴ * X_hat))) := by
    rw [disjoint_comm]
    have hbot_eq : LinearMap.range (Matrix.toEuclideanLin (blockBotId (𝕜 := 𝕜) n k)) =
        (LinearMap.range (Matrix.toEuclideanLin (uBot U))).map e.toLinearEquiv.toLinearMap := by
      rw [hrange_map, hU₂_map]
    rw [hbot_eq, ← hrange_map X_hat]
    simp only [Submodule.disjoint_def, Submodule.mem_map, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · intro hdisj z ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩
      have hab : a = b := e.injective (hza.trans hzb.symm)
      subst hab
      rw [← hza, hdisj a ha hb, map_zero]
    · intro hdisj a ha hb
      exact e.injective ((hdisj (e a) ⟨a, ha, rfl⟩ ⟨a, hb, rfl⟩).trans (map_zero e).symm)
  rw [hdisj_map, disjoint_range_blockBotId_iff_isUnit hUX_inj, htop_UX]

private lemma injective_toEuclideanLin_of_isUnit_uTop {n k : ℕ}
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {Y : Matrix (Fin (n + k)) (Fin n) 𝕜}
    (hZ₁ : IsUnit ((uTop U)ᴴ * Y)) :
    Function.Injective (Matrix.toEuclideanLin Y) := by
  intro c₁ c₂ hc
  have h1 : ((uTop U)ᴴ * Y) *ᵥ c₁.ofLp = ((uTop U)ᴴ * Y) *ᵥ c₂.ofLp := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg ((uTop U)ᴴ *ᵥ ·) (congrArg WithLp.ofLp hc)
  exact WithLp.ofLp_injective 2 (Matrix.mulVec_injective_iff_isUnit.mpr hZ₁ h1)

private lemma maxPrincipalAngle_congr_left {m : ℕ}
    (U₁ U₂ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m)))
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (h : U₁ = U₂) :
    U₁.maxPrincipalAngle V = U₂.maxPrincipalAngle V := by
  subst h
  rfl

end ExactAndApproximateHelpers

section ExactConvergence

variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

/-- For any unitary matrix `U` partitioned into `U₁` (`n` columns) and `U₂` (`k` columns) and any
full-column-rank `X_hat : Matrix (Fin (n + k)) (Fin n) 𝕜`, `range X_hat` is disjoint from
`range U₂` if and only if `U₁ᴴ * X_hat` is invertible. -/
theorem disjoint_range_iff_isUnit_uTop_mul
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜)
    {X_hat : Matrix (Fin (n + k)) (Fin n) 𝕜}
    (hX_inj : Function.Injective (Matrix.toEuclideanLin X_hat)) :
    Disjoint (LinearMap.range (Matrix.toEuclideanLin X_hat))
        (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inr)))) ↔
      IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * X_hat) :=
  isUnit_uTop_iff_disjoint_range hU hX_inj

/-- **Exact ChFSI convergence**: for an `n`-dimensional subspace `Si` disjoint from the unwanted
eigenspace `S_perp = range U₂` of `H_hat = B^{-1/2} A B^{-1/2}`, the Chebyshev-filtered subspace
`Snext = C_p(H_hat) Si` remains `n`-dimensional and disjoint from `S_perp`, satisfies
`tan ∠(Snext, S) ≤ |C_p(λ_{n+1}) / C_p(λ_n)| * tan ∠(Si, S)`, and achieves strict contraction `< 1`
whenever `λ_n < λ_{n+1}` and `1 ≤ p` (with equality `= 1` when `λ_n = λ_{n+1}`). -/
theorem accurateConv (hn : 0 < n) (hk : 0 < k)
    {A B : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax)
    (Si : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))))
    (hSi_dim : Module.finrank 𝕜 Si = n)
    (hSi_disj : Disjoint Si
      (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inr)))))
    (p : ℕ) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let U₂ : Matrix (Fin (n + k)) (Fin k) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
    let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin U₁)
    let S_perp : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin U₂)
    let Snext : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      Si.map (Matrix.toEuclideanLin
        (Polynomial.aeval (transformedHermitian B A) (scaledChebPoly aLow lamT lamMax p)))
    let lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    let lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
    let C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
    (Disjoint Snext S_perp ∧ Module.finrank 𝕜 Snext = n) ∧
      Real.tan (Snext.maxPrincipalAngle S) ≤
        |C_p.eval lam_np1 / C_p.eval lam_n| * Real.tan (Si.maxPrincipalAngle S) ∧
      (lam_n < lam_np1 → 1 ≤ p → |C_p.eval lam_np1 / C_p.eval lam_n| < 1) ∧
      (lam_n = lam_np1 → |C_p.eval lam_np1 / C_p.eval lam_n| = 1) := by
  have hH_herm := isHermitian_transformedHermitian hA B
  have hB_pos := hB.posSemidef
  dsimp only
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set U₂ : Matrix (Fin (n + k)) (Fin k) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
  set S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
    LinearMap.range (Matrix.toEuclideanLin U₁)
  set S_perp : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
    LinearMap.range (Matrix.toEuclideanLin U₂)
  set C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
  set M : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜 :=
    Polynomial.aeval (transformedHermitian B A) C_p
  set Snext : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) := Si.map (Matrix.toEuclideanLin M)
  set lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
  set lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
  obtain ⟨X_hat, hX_orth, hX_range⟩ := exists_orthonormal_basis_matrix Si hSi_dim
  have hX_inj : Function.Injective (Matrix.toEuclideanLin X_hat) := by
    intro c₁ c₂ hc
    have hmul : X_hat *ᵥ c₁.ofLp = X_hat *ᵥ c₂.ofLp := congrArg WithLp.ofLp hc
    have h1 : (X_hatᴴ * X_hat) *ᵥ c₁.ofLp = (X_hatᴴ * X_hat) *ᵥ c₂.ofLp := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmul]
    rw [hX_orth, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact WithLp.ofLp_injective 2 h1
  have hZ₁ : IsUnit (U₁ᴴ * X_hat) :=
    (isUnit_uTop_iff_disjoint_range hU hX_inj).mp (hX_range.symm ▸ hSi_disj)
  set Y_hat : Matrix (Fin (n + k)) (Fin n) 𝕜 := M * X_hat
  have hSnext_eq : Snext = LinearMap.range (Matrix.toEuclideanLin Y_hat) := by
    dsimp only [Snext]
    rw [← hX_range]
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, by simp [Y_hat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.toEuclideanLin X_hat c, ⟨c, rfl⟩,
        by simp [Y_hat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
  obtain ⟨hD₁_unit, hcn_pos, hD₁_inv_norm⟩ :=
    chebDiagTop_props (𝕜 := 𝕜) hn hk hlam_mono h ha hlamT p
  have hD₂_norm : ‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p‖ ≤ |C_p.eval lam_np1| :=
    chebDiagBot_norm_le (𝕜 := 𝕜) hk hlam_mono h ha hlamT hlamMax p
  have hUY₁ : U₁ᴴ * Y_hat = chebDiagTop aLow lamT lamMax lam p * (U₁ᴴ * X_hat) :=
    uTop_conjTranspose_mul_aeval hU hspec aLow lamT lamMax p X_hat
  have hUY₂ : U₂ᴴ * Y_hat = chebDiagBot aLow lamT lamMax lam p * (U₂ᴴ * X_hat) :=
    uBot_conjTranspose_mul_aeval hU hspec aLow lamT lamMax p X_hat
  have hY_Z₁ : IsUnit (U₁ᴴ * Y_hat) := hUY₁ ▸ hD₁_unit.mul hZ₁
  have hY_inj : Function.Injective (Matrix.toEuclideanLin Y_hat) :=
    injective_toEuclideanLin_of_isUnit_uTop (U := U) hY_Z₁
  have hSnext_disj : Disjoint Snext S_perp :=
    hSnext_eq ▸ (isUnit_uTop_iff_disjoint_range hU hY_inj).mpr hY_Z₁
  have hSnext_dim : Module.finrank 𝕜 Snext = n := by
    rw [hSnext_eq, LinearMap.finrank_range_of_inj hY_inj, finrank_euclideanSpace_fin]
  have htan_Si : Real.tan (Si.maxPrincipalAngle S) = ‖(U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹‖ := by
    have ht := (tan_maxPrincipalAngle_range_unitary_cols hU hZ₁).2
    simpa only [← hX_range, S, U₁, U₂] using ht
  have htan_Snext : Real.tan (Snext.maxPrincipalAngle S) = ‖(U₂ᴴ * Y_hat) * (U₁ᴴ * Y_hat)⁻¹‖ := by
    have ht := (tan_maxPrincipalAngle_range_unitary_cols hU hY_Z₁).2
    simpa only [← hSnext_eq, S, U₁, U₂] using ht
  have hprod_eq : (U₂ᴴ * Y_hat) * (U₁ᴴ * Y_hat)⁻¹ =
      chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p * ((U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹) *
        (chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹ := by
    rw [hUY₂, hUY₁, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
  have htan_le : Real.tan (Snext.maxPrincipalAngle S) ≤
      |C_p.eval lam_np1 / C_p.eval lam_n| * Real.tan (Si.maxPrincipalAngle S) := by
    rw [htan_Snext, hprod_eq, htan_Si, abs_div, div_eq_mul_inv]
    calc
      ‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p * ((U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹) *
          (chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹‖
        ≤ ‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p * ((U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹)‖ *
            ‖(chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p‖ * ‖(U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹‖) *
            ‖(chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (|C_p.eval lam_np1| * ‖(U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹‖) * |C_p.eval lam_n|⁻¹ := by
          gcongr
      _ = |C_p.eval lam_np1| * |C_p.eval lam_n|⁻¹ * ‖(U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹‖ := by ring
  have hstrict : lam_n < lam_np1 → 1 ≤ p → |C_p.eval lam_np1 / C_p.eval lam_n| < 1 :=
    fun hlt hp ↦ by
      rw [abs_div, div_lt_one hcn_pos]
      exact abs_eval_scaledChebPoly_lt_of_lt_of_le h ha hlt hlamT hp
  have heq_one : lam_n = lam_np1 → |C_p.eval lam_np1 / C_p.eval lam_n| = 1 := fun heq ↦ by
    have hne : C_p.eval lam_np1 ≠ 0 := heq ▸ abs_pos.mp hcn_pos
    rw [heq, div_self hne, abs_one]
  exact ⟨⟨hSnext_disj, hSnext_dim⟩, htan_le, hstrict, heq_one⟩

/-- **Exact ChFSI convergence in generalized coordinates**: for any full-column-rank trial
matrix `X : Matrix (Fin (n + k)) (Fin n) 𝕜` with `B^{1/2} X` disjoint in range from `S_perp`,
the `p`-step ChFSI iterate `Y_p = chfsiIter (ghepOp B A) aLow lamT lamMax X p` satisfies
`Disjoint (range (B^{1/2} Y_p)) S_perp`, `Function.Injective (toEuclideanLin Y_p)`, and the
principal-angle tangent bound on `B^{1/2} Y_p` vs `B^{1/2} X`. -/
theorem accurateConv_ghep (hn : 0 < n) (hk : 0 < k)
    {A B : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax)
    (X : Matrix (Fin (n + k)) (Fin n) 𝕜)
    (hX : Function.Injective (Matrix.toEuclideanLin X))
    (hX_disj : Disjoint (LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X)))
      (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inr)))))
    (p : ℕ) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let U₂ : Matrix (Fin (n + k)) (Fin k) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
    let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin U₁)
    let S_perp : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin U₂)
    let Y_p : Matrix (Fin (n + k)) (Fin n) 𝕜 := chfsiIter (ghepOp B A) aLow lamT lamMax X p
    let Si : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * X))
    let Snext : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin (CFC.sqrt B * Y_p))
    let lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    let lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
    let C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
    (Disjoint Snext S_perp ∧ Function.Injective (Matrix.toEuclideanLin Y_p)) ∧
      Real.tan (Snext.maxPrincipalAngle S) ≤
        |C_p.eval lam_np1 / C_p.eval lam_n| * Real.tan (Si.maxPrincipalAngle S) ∧
      (lam_n < lam_np1 → 1 ≤ p → |C_p.eval lam_np1 / C_p.eval lam_n| < 1) ∧
      (lam_n = lam_np1 → |C_p.eval lam_np1 / C_p.eval lam_n| = 1) := by
  dsimp only
  let sqrtB : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜 := CFC.sqrt B
  have hsqrt_sq : sqrtB * sqrtB = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hsqrt_det : IsUnit sqrtB.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have hB0 : B.det = 0 := by rw [← hsqrt_sq, Matrix.det_mul, h0, zero_mul]
    exact hB.det_pos.ne' hB0
  have hsqrt_unit : IsUnit sqrtB := (Matrix.isUnit_iff_isUnit_det sqrtB).2 hsqrt_det
  have hsqrtX_inj : Function.Injective (Matrix.toEuclideanLin (sqrtB * X)) := by
    intro c₁ c₂ hc
    have h1 : (sqrtB * X) *ᵥ c₁.ofLp = (sqrtB * X) *ᵥ c₂.ofLp := congrArg WithLp.ofLp hc
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
    have h2 : X *ᵥ c₁.ofLp = X *ᵥ c₂.ofLp :=
      Matrix.mulVec_injective_iff_isUnit.mpr hsqrt_unit h1
    exact hX (WithLp.ofLp_injective 2
      (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h2))
  have hSi_dim : Module.finrank 𝕜 (LinearMap.range (Matrix.toEuclideanLin (sqrtB * X))) = n := by
    rw [LinearMap.finrank_range_of_inj hsqrtX_inj, finrank_euclideanSpace_fin]
  let Y_p : Matrix (Fin (n + k)) (Fin n) 𝕜 := chfsiIter (ghepOp B A) aLow lamT lamMax X p
  let C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
  have hsqrtYp_eq :
      sqrtB * Y_p = Polynomial.aeval (transformedHermitian B A) C_p * (sqrtB * X) := by
    rw [show Y_p = Polynomial.aeval (ghepOp B A) C_p * X from
        chfsiIter_eq_aeval (ghepOp B A) h ha X p,
      ← Matrix.mul_assoc, sqrt_mul_aeval_ghepOp hB A C_p, Matrix.mul_assoc]
  have hSnext_eq : LinearMap.range (Matrix.toEuclideanLin (sqrtB * Y_p)) =
      (LinearMap.range (Matrix.toEuclideanLin (sqrtB * X))).map
        (Matrix.toEuclideanLin (Polynomial.aeval (transformedHermitian B A) C_p)) := by
    rw [hsqrtYp_eq]
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.toEuclideanLin (sqrtB * X) c, ⟨c, rfl⟩,
        by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]⟩
  obtain ⟨⟨hdisj, hdim⟩, htan, hstrict, heq⟩ :=
    accurateConv hn hk hA hB hU hlam_mono hspec h ha hlamT hlamMax
      (LinearMap.range (Matrix.toEuclideanLin (sqrtB * X))) hSi_dim hX_disj p
  rw [← hSnext_eq] at hdisj hdim
  rw [← maxPrincipalAngle_congr_left _ _ _ hSnext_eq] at htan
  have hYp_inj : Function.Injective (Matrix.toEuclideanLin Y_p) := by
    intro c₁ c₂ hc
    have hsqrt_hc : Matrix.toEuclideanLin (sqrtB * Y_p) c₁ =
        Matrix.toEuclideanLin (sqrtB * Y_p) c₂ := by
      ext r
      have h1 : (sqrtB * Y_p) *ᵥ c₁.ofLp = (sqrtB * Y_p) *ᵥ c₂.ofLp := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact congrArg (sqrtB *ᵥ ·) (congrArg WithLp.ofLp hc)
      exact congr_fun h1 r
    have hsqrtYp_inj : Function.Injective (Matrix.toEuclideanLin (sqrtB * Y_p)) := by
      intro u₁ u₂ hu
      have hker : LinearMap.ker (Matrix.toEuclideanLin (sqrtB * Y_p)) = ⊥ := by
        have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (sqrtB * Y_p))
        rw [hdim, finrank_euclideanSpace_fin] at h
        exact Submodule.finrank_eq_zero.mp (by omega)
      have hmem : u₁ - u₂ ∈ LinearMap.ker (Matrix.toEuclideanLin (sqrtB * Y_p)) := by
        rw [LinearMap.mem_ker, map_sub, hu, sub_self]
      exact sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp (hker ▸ hmem))
    exact hsqrtYp_inj hsqrt_hc
  exact ⟨⟨hdisj, hYp_inj⟩, htan, hstrict, heq⟩

end ExactConvergence

/-! ### Inexact subspace convergence (`thm:apprxConv`) -/

section ApproximateConvergence

variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

/-- **Unfactored perturbed ChFSI principal-angle bound**: valid for all `0 ≤ θ < π / 2`
(including `θ = 0`). When `X_hat` has orthonormal columns (`X_hatᴴ * X_hat = 1`),
`IsUnit (U₁ᴴ * X_hat)`, and `‖Y_tilde_hat - C_p(H_hat) X_hat‖ < |C_p(λ_n)| cos θ`, we have
`IsUnit (U₁ᴴ * Y_tilde_hat)`, `θ_next < π / 2`, and
`tan θ_next ≤ (|C_p(λ_{n+1})| sin θ + ‖Delta_hat‖) / (|C_p(λ_n)| cos θ - ‖Delta_hat‖)`. -/
theorem apprxConv_unfactored (hn : 0 < n) (hk : 0 < k)
    {A B : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax)
    (p : ℕ)
    (X_hat Y_tilde_hat : Matrix (Fin (n + k)) (Fin n) 𝕜)
    (hX_hat : X_hatᴴ * X_hat = 1)
    (hZ₁ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * X_hat))
    (hDelta :
      ‖Y_tilde_hat -
          Polynomial.aeval (transformedHermitian B A) (scaledChebPoly aLow lamT lamMax p) *
            X_hat‖ <
        |(scaledChebPoly aLow lamT lamMax p).eval
            (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| *
          Real.cos
            ((LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
              (LinearMap.range
                (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))))) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin U₁)
    let θ : ℝ := (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle S
    let θ_next : ℝ := (LinearMap.range (Matrix.toEuclideanLin Y_tilde_hat)).maxPrincipalAngle S
    let Delta_hat : Matrix (Fin (n + k)) (Fin n) 𝕜 :=
      Y_tilde_hat -
        Polynomial.aeval (transformedHermitian B A) (scaledChebPoly aLow lamT lamMax p) * X_hat
    let lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    let lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
    let C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
    (IsUnit (U₁ᴴ * Y_tilde_hat) ∧ θ_next < Real.pi / 2) ∧
      Real.tan θ_next ≤
        (|C_p.eval lam_np1| * Real.sin θ + ‖Delta_hat‖) /
          (|C_p.eval lam_n| * Real.cos θ - ‖Delta_hat‖) := by
  have hH_herm := isHermitian_transformedHermitian hA B
  have hB_pos := hB.posSemidef
  dsimp only
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set U₂ : Matrix (Fin (n + k)) (Fin k) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inr)
  set S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
    LinearMap.range (Matrix.toEuclideanLin U₁)
  set θ : ℝ := (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle S
  set θ_next : ℝ := (LinearMap.range (Matrix.toEuclideanLin Y_tilde_hat)).maxPrincipalAngle S
  set C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
  set M : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜 :=
    Polynomial.aeval (transformedHermitian B A) C_p
  set Delta_hat : Matrix (Fin (n + k)) (Fin n) 𝕜 := Y_tilde_hat - M * X_hat
  set lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
  set lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
  have hθ_nonneg : 0 ≤ θ := Submodule.maxPrincipalAngle_nonneg _ _
  obtain ⟨hθ_lt, htan_θ⟩ := tan_maxPrincipalAngle_range_unitary_cols hU hZ₁
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hZ₁_inv_norm : ‖(U₁ᴴ * X_hat)⁻¹‖ = (Real.cos θ)⁻¹ :=
    l2_opNorm_inv_topBlock_eq_inv_cos hn hU hX_hat hZ₁
  obtain ⟨hU₁_orth, hU₂_orth, _, _⟩ := unitary_block_cols_props hU
  have hU₁H_norm : ‖U₁ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    have hsq : ‖U₁‖ ^ 2 ≤ 1 ^ 2 := by
      rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hU₁_orth, one_pow]
      exact Matrix.l2_opNorm_one_le
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hU₂H_norm : ‖U₂ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    have hsq : ‖U₂‖ ^ 2 ≤ 1 ^ 2 := by
      rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hU₂_orth, one_pow]
      exact Matrix.l2_opNorm_one_le
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  obtain ⟨hD₁_unit, hcn_pos, hD₁_inv_norm⟩ :=
    chebDiagTop_props (𝕜 := 𝕜) hn hk hlam_mono h ha hlamT p
  have hD₂_norm : ‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p‖ ≤ |C_p.eval lam_np1| :=
    chebDiagBot_norm_le (𝕜 := 𝕜) hk hlam_mono h ha hlamT hlamMax p
  have hY_decomp : Y_tilde_hat = M * X_hat + Delta_hat := (add_sub_cancel _ _).symm
  let W₁ : Matrix (Fin n) (Fin n) 𝕜 := chebDiagTop aLow lamT lamMax lam p * (U₁ᴴ * X_hat)
  let E₁ : Matrix (Fin n) (Fin n) 𝕜 := U₁ᴴ * Delta_hat
  have hU₁_Y : U₁ᴴ * Y_tilde_hat = W₁ + E₁ := by
    rw [hY_decomp, Matrix.mul_add]
    congr 1
    exact uTop_conjTranspose_mul_aeval hU hspec aLow lamT lamMax p X_hat
  have hU₂_Y : U₂ᴴ * Y_tilde_hat =
      chebDiagBot aLow lamT lamMax lam p * (U₂ᴴ * X_hat) + U₂ᴴ * Delta_hat := by
    rw [hY_decomp, Matrix.mul_add]
    congr 1
    exact uBot_conjTranspose_mul_aeval hU hspec aLow lamT lamMax p X_hat
  have hW₁_unit : IsUnit W₁ := hD₁_unit.mul hZ₁
  have hW₁_det : IsUnit W₁.det := (Matrix.isUnit_iff_isUnit_det W₁).1 hW₁_unit
  let c_n_cos : ℝ := |C_p.eval lam_n| * Real.cos θ
  have hc_pos : 0 < c_n_cos := mul_pos hcn_pos hcos_pos
  have hW₁_inv_norm : ‖W₁⁻¹‖ ≤ c_n_cos⁻¹ := by
    have hinv_eq : W₁⁻¹ = (U₁ᴴ * X_hat)⁻¹ * (chebDiagTop aLow lamT lamMax lam p)⁻¹ :=
      Matrix.mul_inv_rev _ _
    calc
      ‖W₁⁻¹‖ ≤ ‖(U₁ᴴ * X_hat)⁻¹‖ * ‖(chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹‖ := by
        rw [hinv_eq]; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (Real.cos θ)⁻¹ * |C_p.eval lam_n|⁻¹ :=
        mul_le_mul hZ₁_inv_norm.le hD₁_inv_norm (norm_nonneg _) (inv_nonneg.mpr hcos_pos.le)
      _ = c_n_cos⁻¹ := by rw [mul_inv, mul_comm]
  have hE₁_norm : ‖E₁‖ ≤ ‖Delta_hat‖ :=
    (Matrix.l2_opNorm_mul U₁ᴴ Delta_hat).trans
      ((mul_le_mul_of_nonneg_right hU₁H_norm (norm_nonneg _)).trans_eq (one_mul _))
  have hWE_lt : ‖W₁⁻¹‖ * ‖E₁‖ < 1 := by
    have h1 : ‖W₁⁻¹‖ * ‖E₁‖ ≤ c_n_cos⁻¹ * ‖Delta_hat‖ :=
      mul_le_mul hW₁_inv_norm hE₁_norm (norm_nonneg _) (inv_nonneg.mpr hc_pos.le)
    exact h1.trans_lt ((inv_mul_lt_iff₀ hc_pos).mpr (by simpa [c_n_cos] using hDelta))
  have hY_Z₁ : IsUnit (U₁ᴴ * Y_tilde_hat) := by
    rw [hU₁_Y]
    exact (Matrix.isUnit_add_and_l2_opNorm_inv_le hW₁_unit hWE_lt).1
  obtain ⟨hθ_next_lt, htan_next⟩ := tan_maxPrincipalAngle_range_unitary_cols hU hY_Z₁
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let R : Matrix (Fin n) (Fin n) 𝕜 := 1 + E₁ * W₁⁻¹
  have hEW_le : ‖E₁ * W₁⁻¹‖ ≤ ‖Delta_hat‖ * c_n_cos⁻¹ :=
    (Matrix.l2_opNorm_mul E₁ W₁⁻¹).trans
      (mul_le_mul hE₁_norm hW₁_inv_norm (norm_nonneg _) (norm_nonneg _))
  have hEW_lt : ‖(1 : Matrix (Fin n) (Fin n) 𝕜)⁻¹‖ * ‖E₁ * W₁⁻¹‖ < 1 := by
    have h1_norm : ‖(1 : Matrix (Fin n) (Fin n) 𝕜)⁻¹‖ = 1 := by
      rw [inv_one, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    rw [h1_norm, one_mul]
    exact hEW_le.trans_lt ((mul_inv_lt_iff₀ hc_pos).mpr (by simpa [c_n_cos] using hDelta))
  have hden_pos : 0 < 1 - ‖Delta_hat‖ * c_n_cos⁻¹ :=
    sub_pos.mpr ((mul_inv_lt_iff₀ hc_pos).mpr (by simpa [c_n_cos] using hDelta))
  have hR_inv_norm : ‖R⁻¹‖ ≤ 1 / (1 - ‖Delta_hat‖ * c_n_cos⁻¹) := by
    have hban := (Matrix.isUnit_add_and_l2_opNorm_inv_le isUnit_one hEW_lt).2
    have h1_norm : ‖(1 : Matrix (Fin n) (Fin n) 𝕜)⁻¹‖ = 1 := by
      rw [inv_one, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    rw [h1_norm] at hban
    exact hban.trans (div_le_div_of_nonneg_left zero_le_one hden_pos (by linarith))
  have hWE_fac : W₁ + E₁ = R * W₁ := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul W₁ hW₁_det,
      Matrix.mul_one]
  have hprod_eq : (U₂ᴴ * Y_tilde_hat) * (U₁ᴴ * Y_tilde_hat)⁻¹ =
      (chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p * ((U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹) *
        (chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹ + (U₂ᴴ * Delta_hat) * W₁⁻¹) * R⁻¹ := by
    rw [hU₂_Y, hU₁_Y, hWE_fac, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.add_mul]
    congr 1
    rw [show W₁⁻¹ = (U₁ᴴ * X_hat)⁻¹ * (chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹ from
      Matrix.mul_inv_rev _ _]
    simp only [Matrix.mul_assoc]
  have hterm1 : ‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p *
      ((U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹) *
      (chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹‖ ≤
      |C_p.eval lam_np1| * Real.tan θ * |C_p.eval lam_n|⁻¹ := by
    have htan_eq : ‖(U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹‖ = Real.tan θ := htan_θ.symm
    have htan_nn : 0 ≤ Real.tan θ := htan_eq ▸ norm_nonneg _
    calc
      ‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p * ((U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹) *
          (chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹‖
        ≤ ‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p * ((U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹)‖ *
            ‖(chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p‖ * ‖(U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹‖) *
            ‖(chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (|C_p.eval lam_np1| * Real.tan θ) * |C_p.eval lam_n|⁻¹ := by
          rw [htan_eq]
          gcongr
  have hterm2 : ‖(U₂ᴴ * Delta_hat) * W₁⁻¹‖ ≤ ‖Delta_hat‖ * c_n_cos⁻¹ := by
    have hU₂D : ‖U₂ᴴ * Delta_hat‖ ≤ ‖Delta_hat‖ :=
      (Matrix.l2_opNorm_mul U₂ᴴ Delta_hat).trans
        ((mul_le_mul_of_nonneg_right hU₂H_norm (norm_nonneg _)).trans_eq (one_mul _))
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hU₂D hW₁_inv_norm (norm_nonneg _) (norm_nonneg _))
  have hnum_le : ‖chebDiagBot (𝕜 := 𝕜) aLow lamT lamMax lam p *
      ((U₂ᴴ * X_hat) * (U₁ᴴ * X_hat)⁻¹) *
      (chebDiagTop (𝕜 := 𝕜) aLow lamT lamMax lam p)⁻¹ + (U₂ᴴ * Delta_hat) * W₁⁻¹‖ ≤
      |C_p.eval lam_np1| * Real.tan θ * |C_p.eval lam_n|⁻¹ + ‖Delta_hat‖ * c_n_cos⁻¹ :=
    (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have htan_bound : Real.tan θ_next ≤
      (|C_p.eval lam_np1| * Real.tan θ * |C_p.eval lam_n|⁻¹ + ‖Delta_hat‖ * c_n_cos⁻¹) *
        (1 / (1 - ‖Delta_hat‖ * c_n_cos⁻¹)) := by
    have htan_next_eq : Real.tan θ_next = ‖(U₂ᴴ * Y_tilde_hat) * (U₁ᴴ * Y_tilde_hat)⁻¹‖ := htan_next
    have htan_nn : 0 ≤ Real.tan θ := htan_θ ▸ norm_nonneg _
    have hnum_nn : 0 ≤ |C_p.eval lam_np1| * Real.tan θ * |C_p.eval lam_n|⁻¹ +
        ‖Delta_hat‖ * c_n_cos⁻¹ :=
      add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) htan_nn) (inv_nonneg.mpr (abs_nonneg _)))
        (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hc_pos.le))
    rw [htan_next_eq, hprod_eq]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hnum_le hR_inv_norm (norm_nonneg _) hnum_nn)
  have halg : (|C_p.eval lam_np1| * Real.tan θ * |C_p.eval lam_n|⁻¹ + ‖Delta_hat‖ * c_n_cos⁻¹) *
      (1 / (1 - ‖Delta_hat‖ * c_n_cos⁻¹)) =
      (|C_p.eval lam_np1| * Real.sin θ + ‖Delta_hat‖) /
        (|C_p.eval lam_n| * Real.cos θ - ‖Delta_hat‖) := by
    have hcn_ne : |C_p.eval lam_n| ≠ 0 := hcn_pos.ne'
    have hsub_ne : |C_p.eval lam_n| * Real.cos θ - ‖Delta_hat‖ ≠ 0 := by linarith [hDelta]
    have hden_ne : 1 - ‖Delta_hat‖ * c_n_cos⁻¹ ≠ 0 :=
      (sub_pos.mpr ((mul_inv_lt_iff₀ hc_pos).mpr (by simpa [c_n_cos] using hDelta))).ne'
    dsimp only [c_n_cos] at hden_ne ⊢
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcn_ne, hcos_pos.ne', hsub_ne, hden_ne]
  exact ⟨⟨hY_Z₁, hθ_next_lt⟩, htan_bound.trans_eq halg⟩

/-- **Factored perturbed ChFSI principal-angle bound**: when `0 < θ`,
`tan θ_next ≤ ((|C_p(λ_{n+1})| + ‖Delta_hat‖ * (sin θ)⁻¹) /
  (|C_p(λ_n)| - ‖Delta_hat‖ * (cos θ)⁻¹)) * tan θ`. -/
theorem apprxConv (hn : 0 < n) (hk : 0 < k)
    {A B : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT)
    (hlamMax : ∀ i, lam i ≤ lamMax)
    (p : ℕ)
    (X_hat Y_tilde_hat : Matrix (Fin (n + k)) (Fin n) 𝕜)
    (hX_hat : X_hatᴴ * X_hat = 1)
    (hZ₁ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * X_hat))
    (hθ_pos :
      0 < (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
        (LinearMap.range
          (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))))
    (hDelta :
      ‖Y_tilde_hat -
          Polynomial.aeval (transformedHermitian B A) (scaledChebPoly aLow lamT lamMax p) *
            X_hat‖ <
        |(scaledChebPoly aLow lamT lamMax p).eval
            (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| *
          Real.cos
            ((LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
              (LinearMap.range
                (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))))) :
    let U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
      LinearMap.range (Matrix.toEuclideanLin U₁)
    let θ : ℝ := (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle S
    let θ_next : ℝ := (LinearMap.range (Matrix.toEuclideanLin Y_tilde_hat)).maxPrincipalAngle S
    let Delta_hat : Matrix (Fin (n + k)) (Fin n) 𝕜 :=
      Y_tilde_hat -
        Polynomial.aeval (transformedHermitian B A) (scaledChebPoly aLow lamT lamMax p) * X_hat
    let lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    let lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
    let C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
    (IsUnit (U₁ᴴ * Y_tilde_hat) ∧ θ_next < Real.pi / 2) ∧
      Real.tan θ_next ≤
        ((|C_p.eval lam_np1| + ‖Delta_hat‖ * (Real.sin θ)⁻¹) /
          (|C_p.eval lam_n| - ‖Delta_hat‖ * (Real.cos θ)⁻¹)) * Real.tan θ := by
  obtain ⟨hunit_lt, hunf⟩ :=
    apprxConv_unfactored hn hk hA hB hU hlam_mono hspec h ha hlamT hlamMax p
      X_hat Y_tilde_hat hX_hat hZ₁ hDelta
  dsimp only at hunf ⊢
  set U₁ : Matrix (Fin (n + k)) (Fin n) 𝕜 := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
  set S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + k))) :=
    LinearMap.range (Matrix.toEuclideanLin U₁)
  set θ : ℝ := (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle S
  set C_p : ℝ[X] := scaledChebPoly aLow lamT lamMax p
  set Delta_hat : Matrix (Fin (n + k)) (Fin n) 𝕜 :=
    Y_tilde_hat - Polynomial.aeval (transformedHermitian B A) C_p * X_hat
  set lam_n : ℝ := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
  set lam_np1 : ℝ := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
  have hθ_lt : θ < Real.pi / 2 := (tan_maxPrincipalAngle_range_unitary_cols hU hZ₁).1
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hsub1 : |C_p.eval lam_n| * Real.cos θ - ‖Delta_hat‖ ≠ 0 := by linarith [hDelta]
  have hsub2 : |C_p.eval lam_n| - ‖Delta_hat‖ * (Real.cos θ)⁻¹ ≠ 0 := by
    intro h0
    have hmul : (|C_p.eval lam_n| - ‖Delta_hat‖ * (Real.cos θ)⁻¹) * Real.cos θ = 0 := by
      rw [h0, zero_mul]
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hcos_pos.ne', mul_one] at hmul
    exact hsub1 hmul
  have halg : (|C_p.eval lam_np1| * Real.sin θ + ‖Delta_hat‖) /
      (|C_p.eval lam_n| * Real.cos θ - ‖Delta_hat‖) =
      ((|C_p.eval lam_np1| + ‖Delta_hat‖ * (Real.sin θ)⁻¹) /
        (|C_p.eval lam_n| - ‖Delta_hat‖ * (Real.cos θ)⁻¹)) * Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hsin_pos.ne', hcos_pos.ne', hsub1, hsub2]
  exact ⟨hunit_lt, hunf.trans_eq halg⟩

/-- **Algebraic strict-decrease equivalence**: for `0 < θ < π / 2` and `delta < c_n * cos θ`,
the approximate amplification factor in `apprxConv` is strictly less than `1` (equivalently,
the upper bound on `tan θ_next` is strictly less than `tan θ`) if and only if
`delta * ((cos θ)⁻¹ + (sin θ)⁻¹) < c_n - c_np1`. -/
theorem apprxConv_strict_decrease_iff {c_n c_np1 delta θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (hden : delta < c_n * Real.cos θ) :
    ((c_np1 + delta * (Real.sin θ)⁻¹) / (c_n - delta * (Real.cos θ)⁻¹)) * Real.tan θ <
        Real.tan θ ↔
      delta * ((Real.cos θ)⁻¹ + (Real.sin θ)⁻¹) < c_n - c_np1 := by
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have htan_pos : 0 < Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin_pos hcos_pos
  have hden_pos : 0 < c_n - delta * (Real.cos θ)⁻¹ := by
    have hmul : 0 < (c_n - delta * (Real.cos θ)⁻¹) * Real.cos θ := by
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hcos_pos.ne', mul_one]
      linarith
    exact pos_of_mul_pos_left hmul hcos_pos.le
  rw [mul_lt_iff_lt_one_left htan_pos, div_lt_one hden_pos]
  constructor
  · intro hlt; linarith
  · intro hlt; linarith

/-- **Secant-plus-cosecant lower bound**: for every `θ ∈ (0, π / 2)`,
`2 * √2 ≤ (Real.cos θ)⁻¹ + (Real.sin θ)⁻¹`. -/
theorem apprxConv_two_sqrt_two_bound {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    (2 * √2 : ℝ) ≤ (Real.cos θ)⁻¹ + (Real.sin θ)⁻¹ := by
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcs_pos : 0 < Real.cos θ * Real.sin θ := mul_pos hc hs
  have hpyth : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2cs_le : 2 * (Real.cos θ * Real.sin θ) ≤ 1 := by
    nlinarith [sq_nonneg (Real.cos θ - Real.sin θ)]
  have hsq : (2 * √2 * (Real.cos θ * Real.sin θ)) ^ 2 ≤ (Real.cos θ + Real.sin θ) ^ 2 := by
    have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hlhs : (2 * √2 * (Real.cos θ * Real.sin θ)) ^ 2 =
        8 * (Real.cos θ * Real.sin θ) ^ 2 := by
      calc
        (2 * √2 * (Real.cos θ * Real.sin θ)) ^ 2 =
            4 * (√2) ^ 2 * (Real.cos θ * Real.sin θ) ^ 2 := by ring
        _ = 8 * (Real.cos θ * Real.sin θ) ^ 2 := by rw [hsqrt2]; ring
    have hrhs : (Real.cos θ + Real.sin θ) ^ 2 = 1 + 2 * (Real.cos θ * Real.sin θ) := by
      calc
        (Real.cos θ + Real.sin θ) ^ 2 =
            (Real.cos θ ^ 2 + Real.sin θ ^ 2) + 2 * (Real.cos θ * Real.sin θ) := by ring
        _ = 1 + 2 * (Real.cos θ * Real.sin θ) := by rw [hpyth]
    rw [hlhs, hrhs]
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * (Real.cos θ * Real.sin θ) by linarith)
      (show 0 ≤ 1 + 4 * (Real.cos θ * Real.sin θ) by positivity)]
  have hlin : 2 * √2 * (Real.cos θ * Real.sin θ) ≤ Real.cos θ + Real.sin θ :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hdiv : 2 * √2 ≤ (Real.cos θ + Real.sin θ) / (Real.cos θ * Real.sin θ) :=
    (le_div_iff₀ hcs_pos).2 hlin
  have hsum : (Real.cos θ + Real.sin θ) / (Real.cos θ * Real.sin θ) =
      (Real.cos θ)⁻¹ + (Real.sin θ)⁻¹ := by
    field_simp [hc.ne', hs.ne']
    ring
  exact hdiv.trans_eq hsum

private lemma apprxConv_necessary_bound_aux {c_n c_np1 delta θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (hdelta : 0 ≤ delta)
    (hreq : delta * ((Real.cos θ)⁻¹ + (Real.sin θ)⁻¹) < c_n - c_np1) :
    delta < (c_n - c_np1) / (2 * √2) := by
  have h2s : (2 * √2 : ℝ) ≤ (Real.cos θ)⁻¹ + (Real.sin θ)⁻¹ :=
    apprxConv_two_sqrt_two_bound hθ₀ hθ₁
  have hmul : delta * (2 * √2) < c_n - c_np1 :=
    (mul_le_mul_of_nonneg_left h2s hdelta).trans_lt hreq
  exact (lt_div_iff₀ (by positivity)).2 hmul

private lemma angle_lt_and_cos_sin_pos
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜)
    {X_hat : Matrix (Fin (n + k)) (Fin n) 𝕜}
    (hZ₁ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * X_hat))
    (hθ_pos : 0 < (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
      (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))) :
    let θ := (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
      (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))
    θ < Real.pi / 2 ∧ 0 < Real.cos θ ∧ 0 < Real.sin θ := by
  dsimp only
  have hlt := (tan_maxPrincipalAngle_range_unitary_cols hU hZ₁).1
  exact ⟨hlt, Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩,
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])⟩

/-- **Strict subspace-angle decrease and `2√2` perturbation cap under secant-cosecant separation**:
whenever `0 < θ` and `‖Delta_hat‖ * ((cos θ)⁻¹ + (sin θ)⁻¹) < |C_p(λ_n)| - |C_p(λ_{n+1})|`,
the perturbed filtered subspace `range Y_tilde_hat` satisfies `IsUnit (U₁ᴴ * Y_tilde_hat)`,
`θ_next < θ < π / 2`, `tan θ_next < tan θ`, and
`‖Delta_hat‖ < (|C_p(λ_n)| - |C_p(λ_{n+1})|) / (2 * √2)`. -/
theorem apprxConv_strict_decrease (hn : 0 < n) (hk : 0 < k)
    {A B : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    {U : Matrix (Fin (n + k)) (Fin (n + k)) 𝕜} {lam : Fin (n + k) → ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (n + k)) 𝕜) (hlam_mono : Monotone lam)
    (hspec : transformedHermitian B A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ)
    {aLow lamT lamMax : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (hlamT : lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)) ≤ lamT) (hlamMax : ∀ i, lam i ≤ lamMax)
    (p : ℕ) (X_hat Y_tilde_hat : Matrix (Fin (n + k)) (Fin n) 𝕜) (hX_hat : X_hatᴴ * X_hat = 1)
    (hZ₁ : IsUnit ((U.submatrix id (finSumFinEquiv ∘ Sum.inl))ᴴ * X_hat))
    (hθ_pos : 0 < (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
      (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))))
    (hreq : ‖Y_tilde_hat -
        Polynomial.aeval (transformedHermitian B A) (scaledChebPoly aLow lamT lamMax p) * X_hat‖ *
      ((Real.cos ((LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin
          (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))))⁻¹ +
        (Real.sin ((LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
          (LinearMap.range (Matrix.toEuclideanLin
            (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))))⁻¹) <
      |(scaledChebPoly aLow lamT lamMax p).eval
          (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| -
        |(scaledChebPoly aLow lamT lamMax p).eval (lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩)))|) :
    let U₁ := U.submatrix id (finSumFinEquiv ∘ Sum.inl)
    let S := LinearMap.range (Matrix.toEuclideanLin U₁)
    let θ := (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle S
    let θ_next := (LinearMap.range (Matrix.toEuclideanLin Y_tilde_hat)).maxPrincipalAngle S
    let C_p := scaledChebPoly aLow lamT lamMax p
    let Delta_hat := Y_tilde_hat - Polynomial.aeval (transformedHermitian B A) C_p * X_hat
    let lam_n := lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    let lam_np1 := lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))
    IsUnit (U₁ᴴ * Y_tilde_hat) ∧ θ_next < Real.pi / 2 ∧
      Real.tan θ_next < Real.tan θ ∧ θ_next < θ ∧
      ‖Delta_hat‖ < (|C_p.eval lam_n| - |C_p.eval lam_np1|) / (2 * √2) := by
  dsimp only
  obtain ⟨hθ_lt, hcos_pos, hsin_pos⟩ := angle_lt_and_cos_sin_pos hU hZ₁ hθ_pos
  have hDelta : ‖Y_tilde_hat -
      Polynomial.aeval (transformedHermitian B A) (scaledChebPoly aLow lamT lamMax p) * X_hat‖ <
      |(scaledChebPoly aLow lamT lamMax p).eval
          (lam (finSumFinEquiv (Sum.inl ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)))| *
        Real.cos ((LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
          (LinearMap.range (Matrix.toEuclideanLin
            (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))) := by
    have hinv_le := le_add_of_nonneg_right
      (a := (Real.cos ((LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))))⁻¹)
      (inv_nonneg.mpr hsin_pos.le)
    have h1 := (mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)).trans_lt hreq
    have h2 := h1.trans_le (sub_le_self _ (abs_nonneg ((scaledChebPoly aLow lamT lamMax p).eval
      (lam (finSumFinEquiv (Sum.inr ⟨0, hk⟩))))))
    have hmul := mul_lt_mul_of_pos_right h2 hcos_pos
    rwa [mul_assoc, inv_mul_cancel₀ hcos_pos.ne', mul_one] at hmul
  obtain ⟨⟨hY_unit, hθ_next_lt⟩, htan_le⟩ :=
    apprxConv hn hk hA hB hU hlam_mono hspec h ha hlamT hlamMax p
      X_hat Y_tilde_hat hX_hat hZ₁ hθ_pos hDelta
  have htan_lt := htan_le.trans_lt ((apprxConv_strict_decrease_iff hθ_pos hθ_lt hDelta).mpr hreq)
  have hθ_next_nn := Submodule.maxPrincipalAngle_nonneg
    (LinearMap.range (Matrix.toEuclideanLin Y_tilde_hat))
    (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl))))
  have hθ_lt_θ : (LinearMap.range (Matrix.toEuclideanLin Y_tilde_hat)).maxPrincipalAngle
      (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))) <
      (LinearMap.range (Matrix.toEuclideanLin X_hat)).maxPrincipalAngle
        (LinearMap.range (Matrix.toEuclideanLin (U.submatrix id (finSumFinEquiv ∘ Sum.inl)))) := by
    have harc := Real.arctan_strictMono htan_lt
    rwa [Real.arctan_tan (by linarith [hθ_next_nn, Real.pi_pos]) hθ_next_lt,
      Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt] at harc
  exact ⟨hY_unit, hθ_next_lt, htan_lt, hθ_lt_θ,
    apprxConv_necessary_bound_aux hθ_pos hθ_lt (norm_nonneg _) hreq⟩

end ApproximateConvergence

end Papers.arxiv_2503_22652
