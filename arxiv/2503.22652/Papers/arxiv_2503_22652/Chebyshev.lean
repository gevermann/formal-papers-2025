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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted and Scaled Chebyshev Polynomials and Generalized Hermitian Pencil Diagonalization

This module develops the polynomial, recurrence, and spectral foundations for Chebyshev filtered
subspace iteration (ChFSI) and residual-based ChFSI (R-ChFSI) applied to generalized Hermitian
eigenvalue problems $A u_i = \lambda_i B u_i$ with $A$ Hermitian and $B$ Hermitian positive
definite:

1. **Affine spectral map and scaled Chebyshev polynomials**: `chebCenter`, `chebHalfWidth`,
   `chebAffineScalar`, `chebAffinePoly`, and `scaledChebPoly` representing
   $C_k(x) = T_k(\mathcal{L}(x)) / T_k(\mathcal{L}(a_{\mathrm{low}}))$ where
   $\mathcal{L}(x) = (x - c) / e$, $c = (\lambda_{\max} + \lambda_T) / 2$, and
   $e = (\lambda_{\max} - \lambda_T) / 2$.
2. **Three-term recurrence coefficients**: `chebSigma`, `chebRecCoeffA`, `chebRecCoeffB`, and
   `chebRecCoeffC` satisfying $\sigma_{k+1} = 1 / (2 / \sigma_1 - \sigma_k)$ with
   $\sigma_1 = e / (a_{\mathrm{low}} - c)$, together with the polynomial three-term recurrence
   `scaledChebPoly_succ_succ`.
3. **Extremal growth and damping bounds**: boundedness $|C_k(x)| \le |C_k(\lambda_T)|$ on
   $[\lambda_T, \lambda_{\max}]$, strict positivity and monotonicity on $(-\infty, \lambda_T]$,
   and strict separation $|C_k(\lambda_T)| < |C_k(x)|$ for $x < \lambda_T$ and $k \ge 1$.
4. **Similarity reduction and ordered eigendecomposition**: `ghepOp` ($H = B^{-1} A$),
   `transformedHermitian` ($\hat{H} = B^{-1/2} A B^{-1/2}$), polynomial similarity
   $B^{1/2} C_k(H) = C_k(\hat{H}) B^{1/2}$, and unitary diagonalization of $\hat{H}$ with
   monotonically ordered real eigenvalues $\lambda_0 \le \lambda_1 \le \dots \le \lambda_{m-1}$.

## Main declarations

* `Papers.«arxiv-2503.22652».chebCenter`, `Papers.«arxiv-2503.22652».chebHalfWidth`,
  `Papers.«arxiv-2503.22652».chebAffineScalar`, `Papers.«arxiv-2503.22652».chebAffinePoly`,
  `Papers.«arxiv-2503.22652».scaledChebPoly`,
  `Papers.«arxiv-2503.22652».natDegree_scaledChebPoly_le`,
  `Papers.«arxiv-2503.22652».chebSigma`, `Papers.«arxiv-2503.22652».chebRecCoeffA`,
  `Papers.«arxiv-2503.22652».chebRecCoeffB`, `Papers.«arxiv-2503.22652».chebRecCoeffC`.
* `Papers.«arxiv-2503.22652».chebSigma_eq_T_div`,
  `Papers.«arxiv-2503.22652».scaledChebPoly_succ_succ`.
* `Papers.«arxiv-2503.22652».abs_eval_scaledChebPoly_le_of_mem_Icc`,
  `Papers.«arxiv-2503.22652».abs_eval_scaledChebPoly_pos_of_le`,
  `Papers.«arxiv-2503.22652».abs_eval_scaledChebPoly_lt_of_lt`.
* `Papers.«arxiv-2503.22652».ghepOp`, `Papers.«arxiv-2503.22652».transformedHermitian`,
  `Papers.«arxiv-2503.22652».isHermitian_transformedHermitian`,
  `Papers.«arxiv-2503.22652».sqrt_mul_aeval_ghepOp_mul_inv_sqrt`,
  `Papers.«arxiv-2503.22652».sqrt_mul_aeval_ghepOp`,
  `Papers.«arxiv-2503.22652».exists_ordered_eigendecomp`,
  `Papers.«arxiv-2503.22652».exists_ordered_ghep_eigendecomp`,
  `Papers.«arxiv-2503.22652».aeval_conj_unitary`.

## Source correspondence

Formalizes the background definitions and spectral setup from `arXiv:2503.22652v5`, Section 2
(`eqn:ghep`, Section 2.1, and `eqn:ChFSIrecurrence` / `alg:chebFilt`).
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_22652

/-! ### Affine spectral transformation and scaled Chebyshev polynomials -/

section ChebyshevScalars

/-- Center `c = (λ_max + λ_T) / 2` of the unwanted spectral interval `[λ_T, λ_max]`. -/
def chebCenter (lamT lamMax : ℝ) : ℝ :=
  (lamMax + lamT) / 2

/-- Definitional expansion of `chebCenter`. -/
theorem chebCenter_def (lamT lamMax : ℝ) : chebCenter lamT lamMax = (lamMax + lamT) / 2 := rfl

/-- Symmetric form `(λ_T + λ_max) / 2` of `chebCenter`. -/
theorem chebCenter_comm (lamT lamMax : ℝ) : chebCenter lamT lamMax = (lamT + lamMax) / 2 := by
  rw [chebCenter_def, add_comm]

/-- Half-width `e = (λ_max - λ_T) / 2` of the unwanted spectral interval `[λ_T, λ_max]`. -/
def chebHalfWidth (lamT lamMax : ℝ) : ℝ :=
  (lamMax - lamT) / 2

/-- Definitional expansion of `chebHalfWidth`. -/
theorem chebHalfWidth_def (lamT lamMax : ℝ) : chebHalfWidth lamT lamMax = (lamMax - lamT) / 2 := rfl

/-- Positivity of `chebHalfWidth` when `λ_T < λ_max`. -/
theorem chebHalfWidth_pos {lamT lamMax : ℝ} (h : lamT < lamMax) :
    0 < chebHalfWidth lamT lamMax := by
  rw [chebHalfWidth_def]; linarith

/-- Nonvanishing of `chebHalfWidth` when `λ_T < λ_max`. -/
theorem chebHalfWidth_ne_zero {lamT lamMax : ℝ} (h : lamT < lamMax) :
    chebHalfWidth lamT lamMax ≠ 0 :=
  (chebHalfWidth_pos h).ne'

/-- Affine spectral map `L(x) = (x - c) / e` mapping `[λ_T, λ_max]` onto `[-1, 1]`. -/
def chebAffineScalar (lamT lamMax x : ℝ) : ℝ :=
  (x - chebCenter lamT lamMax) / chebHalfWidth lamT lamMax

/-- Definitional expansion of `chebAffineScalar`. -/
theorem chebAffineScalar_def (lamT lamMax x : ℝ) :
    chebAffineScalar lamT lamMax x = (x - chebCenter lamT lamMax) / chebHalfWidth lamT lamMax :=
  rfl

/-- At the left endpoint `x = λ_T`, `L(λ_T) = -1` whenever `λ_T < λ_max`. -/
@[simp, grind =]
theorem chebAffineScalar_left {lamT lamMax : ℝ} (h : lamT < lamMax) :
    chebAffineScalar lamT lamMax lamT = -1 := by
  rw [chebAffineScalar_def, chebCenter_def, chebHalfWidth_def]
  have he : lamMax - lamT ≠ 0 := sub_ne_zero.mpr h.ne'
  field_simp [he]
  ring

/-- At the right endpoint `x = λ_max`, `L(λ_max) = 1` whenever `λ_T < λ_max`. -/
@[simp, grind =]
theorem chebAffineScalar_right {lamT lamMax : ℝ} (h : lamT < lamMax) :
    chebAffineScalar lamT lamMax lamMax = 1 := by
  rw [chebAffineScalar_def, chebCenter_def, chebHalfWidth_def]
  have he : lamMax - lamT ≠ 0 := sub_ne_zero.mpr h.ne'
  field_simp [he]
  ring

/-- Monotonicity of `chebAffineScalar` for `λ_T < λ_max`. -/
theorem chebAffineScalar_mono {lamT lamMax x₁ x₂ : ℝ} (h : lamT < lamMax) (hx : x₁ ≤ x₂) :
    chebAffineScalar lamT lamMax x₁ ≤ chebAffineScalar lamT lamMax x₂ := by
  rw [chebAffineScalar_def, chebAffineScalar_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hx _) (chebHalfWidth_pos h).le

/-- Strict monotonicity of `chebAffineScalar` for `λ_T < λ_max`. -/
theorem chebAffineScalar_strictMono {lamT lamMax x₁ x₂ : ℝ} (h : lamT < lamMax) (hx : x₁ < x₂) :
    chebAffineScalar lamT lamMax x₁ < chebAffineScalar lamT lamMax x₂ := by
  rw [chebAffineScalar_def, chebAffineScalar_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hx _) (chebHalfWidth_pos h)

/-- Any `x ∈ [λ_T, λ_max]` maps into `[-1, 1]` under `chebAffineScalar`. -/
theorem abs_chebAffineScalar_le_one_of_mem_Icc {lamT lamMax x : ℝ} (h : lamT < lamMax)
    (hx : x ∈ Set.Icc lamT lamMax) : |chebAffineScalar lamT lamMax x| ≤ 1 := by
  rw [abs_le]
  exact ⟨chebAffineScalar_left h ▸ chebAffineScalar_mono h hx.1,
    chebAffineScalar_right h ▸ chebAffineScalar_mono h hx.2⟩

/-- Any `x ≤ λ_T` maps into `(-∞, -1]` under `chebAffineScalar`. -/
theorem chebAffineScalar_le_neg_one_of_le {lamT lamMax x : ℝ} (h : lamT < lamMax)
    (hx : x ≤ lamT) : chebAffineScalar lamT lamMax x ≤ -1 :=
  chebAffineScalar_left h ▸ chebAffineScalar_mono h hx

/-- Any `x < λ_T` maps into `(-∞, -1)` under `chebAffineScalar`. -/
theorem chebAffineScalar_lt_neg_one_of_lt {lamT lamMax x : ℝ} (h : lamT < lamMax)
    (hx : x < lamT) : chebAffineScalar lamT lamMax x < -1 :=
  chebAffineScalar_left h ▸ chebAffineScalar_strictMono h hx

/-- Polynomial form `(X - C c) * C e⁻¹` of the affine spectral transformation `L(x)`. -/
def chebAffinePoly (lamT lamMax : ℝ) : ℝ[X] :=
  (Polynomial.X - Polynomial.C (chebCenter lamT lamMax)) *
    Polynomial.C (chebHalfWidth lamT lamMax)⁻¹

/-- Definitional expansion of `chebAffinePoly`. -/
theorem chebAffinePoly_def (lamT lamMax : ℝ) :
    chebAffinePoly lamT lamMax =
      (Polynomial.X - Polynomial.C (chebCenter lamT lamMax)) *
        Polynomial.C (chebHalfWidth lamT lamMax)⁻¹ := rfl

/-- Evaluation of `chebAffinePoly` at `x : ℝ` agrees with `chebAffineScalar`. -/
@[simp, grind =]
theorem eval_chebAffinePoly (lamT lamMax x : ℝ) :
    (chebAffinePoly lamT lamMax).eval x = chebAffineScalar lamT lamMax x := by
  rw [chebAffinePoly_def, chebAffineScalar_def, div_eq_mul_inv]
  simp

/-- Shifted and scaled Chebyshev polynomial
`C_k(x) = T_k(L(x)) / T_k(L(a_low))` of degree `k`. -/
def scaledChebPoly (aLow lamT lamMax : ℝ) (k : ℕ) : ℝ[X] :=
  Polynomial.C ((Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow))⁻¹ *
    (Polynomial.Chebyshev.T ℝ k).comp (chebAffinePoly lamT lamMax)

/-- Definitional expansion of `scaledChebPoly`. -/
theorem scaledChebPoly_def (aLow lamT lamMax : ℝ) (k : ℕ) :
    scaledChebPoly aLow lamT lamMax k =
      Polynomial.C ((Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow))⁻¹ *
        (Polynomial.Chebyshev.T ℝ k).comp (chebAffinePoly lamT lamMax) := rfl

/-- Evaluation of `scaledChebPoly` at `x : ℝ`. -/
@[simp, grind =]
theorem eval_scaledChebPoly (aLow lamT lamMax x : ℝ) (k : ℕ) :
    (scaledChebPoly aLow lamT lamMax k).eval x =
      (Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax x) /
        (Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow) := by
  rw [scaledChebPoly_def, eval_mul, eval_C, eval_comp, eval_chebAffinePoly, div_eq_inv_mul]

/-- The degree-0 scaled Chebyshev polynomial is `1`. -/
@[simp, grind =]
theorem scaledChebPoly_zero (aLow lamT lamMax : ℝ) :
    scaledChebPoly aLow lamT lamMax 0 = 1 := by
  simp [scaledChebPoly_def]

/-- The degree of `scaledChebPoly aLow lamT lamMax k` is at most `k`. -/
theorem natDegree_scaledChebPoly_le (aLow lamT lamMax : ℝ) (k : ℕ) :
    (scaledChebPoly aLow lamT lamMax k).natDegree ≤ k := by
  rw [scaledChebPoly_def]
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
  have hT : (Polynomial.Chebyshev.T ℝ k).natDegree ≤ k := by
    have ht := Polynomial.Chebyshev.natDegree_T ℝ (k : ℤ)
    simpa only [Int.natAbs_natCast] using ht.le
  have haff : (chebAffinePoly lamT lamMax).natDegree ≤ 1 := by
    rw [chebAffinePoly_def, mul_comm]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C _).le
  exact (Nat.mul_le_mul hT haff).trans_eq (Nat.mul_one k)

/-- Scaling parameter `σ_k` generated by `σ_1 = e / (a_low - c)` and
`σ_{k+1} = 1 / (2 / σ_1 - σ_k)` for `k ≥ 1`. -/
def chebSigma (aLow lamT lamMax : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => chebHalfWidth lamT lamMax / (aLow - chebCenter lamT lamMax)
  | k + 2 =>
      1 / (2 / (chebHalfWidth lamT lamMax / (aLow - chebCenter lamT lamMax)) -
        chebSigma aLow lamT lamMax (k + 1))

/-- Base value `σ_1 = e / (a_low - c)`. -/
@[simp, grind =]
theorem chebSigma_one (aLow lamT lamMax : ℝ) :
    chebSigma aLow lamT lamMax 1 =
      chebHalfWidth lamT lamMax / (aLow - chebCenter lamT lamMax) := rfl

/-- Recurrence step `σ_{k+2} = 1 / (2 / σ_1 - σ_{k+1})`. -/
@[simp, grind =]
theorem chebSigma_succ_succ (aLow lamT lamMax : ℝ) (k : ℕ) :
    chebSigma aLow lamT lamMax (k + 2) =
      1 / (2 / chebSigma aLow lamT lamMax 1 - chebSigma aLow lamT lamMax (k + 1)) := rfl

/-- The degree-1 scaled Chebyshev polynomial equals `(σ_1 / e) * (X - C c)`. -/
theorem scaledChebPoly_one (aLow lamT lamMax : ℝ) :
    scaledChebPoly aLow lamT lamMax 1 =
      Polynomial.C (chebSigma aLow lamT lamMax 1 / chebHalfWidth lamT lamMax) *
        (Polynomial.X - Polynomial.C (chebCenter lamT lamMax)) := by
  rw [scaledChebPoly_def, chebSigma_one, chebAffinePoly_def, chebAffineScalar_def]
  simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, eval_X, X_comp, div_eq_mul_inv,
    mul_inv, inv_inv, map_mul]
  ring

/-- Closed-form ratio `σ_{k+1} = T_k(L(a_low)) / T_{k+1}(L(a_low))` for all `k : ℕ`. -/
theorem chebSigma_eq_T_div {aLow lamT lamMax : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (k : ℕ) :
    chebSigma aLow lamT lamMax (k + 1) =
      (Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow) /
        (Polynomial.Chebyshev.T ℝ (k + 1)).eval (chebAffineScalar lamT lamMax aLow) := by
  set y₀ : ℝ := chebAffineScalar lamT lamMax aLow
  have hy₀ : y₀ ≤ -1 := chebAffineScalar_le_neg_one_of_le h ha
  have hT_ne : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ n).eval y₀ ≠ 0 := fun n ↦ by
    have h1 : 1 ≤ |(Polynomial.Chebyshev.T ℝ n).eval y₀| :=
      Polynomial.Chebyshev.one_le_abs_eval_T_real n (by linarith [neg_le_abs y₀])
    exact fun h0 ↦ by rw [h0, abs_zero] at h1; linarith
  have hy₀_ne : y₀ ≠ 0 := by linarith
  have hσ₁ : chebSigma aLow lamT lamMax 1 = 1 / y₀ := by
    have hy₀_def : y₀ = (aLow - chebCenter lamT lamMax) / chebHalfWidth lamT lamMax := rfl
    rw [chebSigma_one, hy₀_def, one_div, inv_div]
  induction k with
  | zero =>
    rw [zero_add, hσ₁]
    simp [one_div]
  | succ k ih =>
    rw [chebSigma_succ_succ, ih, hσ₁]
    have hrec : (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1 + 1)).eval y₀ =
        2 * y₀ * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval y₀ -
          (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval y₀ := by
      have ht := congrArg (Polynomial.eval y₀) (Polynomial.Chebyshev.T_add_two ℝ (k : ℤ))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at ht
      exact ht
    have hk1 : (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval y₀ ≠ 0 := by
      exact_mod_cast hT_ne (k + 1)
    have hk2 : (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1 + 1)).eval y₀ ≠ 0 := by
      exact_mod_cast hT_ne (k + 2)
    simp only [Nat.cast_add, Nat.cast_one, hrec]
    field_simp [hy₀_ne, hk1, hk2]

/-- Nonvanishing of `σ_{k+1}` for all `k : ℕ` when `λ_T < λ_max` and `a_low ≤ λ_T`. -/
theorem chebSigma_ne_zero {aLow lamT lamMax : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (k : ℕ) : chebSigma aLow lamT lamMax (k + 1) ≠ 0 := by
  rw [chebSigma_eq_T_div h ha k]
  have hT_ne : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ n).eval (chebAffineScalar lamT lamMax aLow) ≠ 0 :=
    fun n ↦ by
      have h1 := Polynomial.Chebyshev.one_le_abs_eval_T_real n
        (by linarith [neg_le_abs (chebAffineScalar lamT lamMax aLow),
          chebAffineScalar_le_neg_one_of_le h ha])
      exact fun h0 ↦ by rw [h0, abs_zero] at h1; linarith
  exact div_ne_zero (hT_ne k) (hT_ne (k + 1))

/-- Recurrence coefficient `a_k = 2 σ_{k+1} / e` for `k ≥ 1`. -/
def chebRecCoeffA (aLow lamT lamMax : ℝ) (k : ℕ) : ℝ :=
  2 * chebSigma aLow lamT lamMax (k + 1) / chebHalfWidth lamT lamMax

/-- Definitional expansion of `chebRecCoeffA`. -/
theorem chebRecCoeffA_def (aLow lamT lamMax : ℝ) (k : ℕ) :
    chebRecCoeffA aLow lamT lamMax k =
      2 * chebSigma aLow lamT lamMax (k + 1) / chebHalfWidth lamT lamMax := rfl

/-- Recurrence coefficient `b_k = -2 σ_{k+1} c / e` for `k ≥ 1`. -/
def chebRecCoeffB (aLow lamT lamMax : ℝ) (k : ℕ) : ℝ :=
  -(2 * chebSigma aLow lamT lamMax (k + 1) * chebCenter lamT lamMax / chebHalfWidth lamT lamMax)

/-- Definitional expansion of `chebRecCoeffB`. -/
theorem chebRecCoeffB_def (aLow lamT lamMax : ℝ) (k : ℕ) :
    chebRecCoeffB aLow lamT lamMax k =
      -(2 * chebSigma aLow lamT lamMax (k + 1) * chebCenter lamT lamMax /
        chebHalfWidth lamT lamMax) := rfl

/-- Recurrence coefficient `c_k = -σ_k σ_{k+1}` for `k ≥ 1`. -/
def chebRecCoeffC (aLow lamT lamMax : ℝ) (k : ℕ) : ℝ :=
  -(chebSigma aLow lamT lamMax k * chebSigma aLow lamT lamMax (k + 1))

/-- Definitional expansion of `chebRecCoeffC`. -/
theorem chebRecCoeffC_def (aLow lamT lamMax : ℝ) (k : ℕ) :
    chebRecCoeffC aLow lamT lamMax k =
      -(chebSigma aLow lamT lamMax k * chebSigma aLow lamT lamMax (k + 1)) := rfl

/-- Polynomial three-term recurrence for `scaledChebPoly`:
`C_{k+2}(X) = a_{k+1} X C_{k+1}(X) + b_{k+1} C_{k+1}(X) + c_{k+1} C_k(X)` for all `k : ℕ`. -/
theorem scaledChebPoly_succ_succ {aLow lamT lamMax : ℝ} (h : lamT < lamMax) (ha : aLow ≤ lamT)
    (k : ℕ) :
    scaledChebPoly aLow lamT lamMax (k + 2) =
      Polynomial.C (chebRecCoeffA aLow lamT lamMax (k + 1)) * Polynomial.X *
          scaledChebPoly aLow lamT lamMax (k + 1) +
        Polynomial.C (chebRecCoeffB aLow lamT lamMax (k + 1)) *
          scaledChebPoly aLow lamT lamMax (k + 1) +
        Polynomial.C (chebRecCoeffC aLow lamT lamMax (k + 1)) *
          scaledChebPoly aLow lamT lamMax k := by
  set y₀ : ℝ := chebAffineScalar lamT lamMax aLow
  set t₀ : ℝ := (Polynomial.Chebyshev.T ℝ k).eval y₀
  set t₁ : ℝ := (Polynomial.Chebyshev.T ℝ (k + 1)).eval y₀
  set t₂ : ℝ := (Polynomial.Chebyshev.T ℝ (k + 2)).eval y₀
  have hT_ne : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ n).eval y₀ ≠ 0 := fun n ↦ by
    have h1 := Polynomial.Chebyshev.one_le_abs_eval_T_real n
      (by linarith [neg_le_abs y₀, chebAffineScalar_le_neg_one_of_le h ha])
    exact fun h0 ↦ by rw [h0, abs_zero] at h1; linarith
  have ht₀ : t₀ ≠ 0 := hT_ne k
  have ht₁ : t₁ ≠ 0 := hT_ne (k + 1)
  have ht₂ : t₂ ≠ 0 := hT_ne (k + 2)
  have he : chebHalfWidth lamT lamMax ≠ 0 := chebHalfWidth_ne_zero h
  have hσ₁ : chebSigma aLow lamT lamMax (k + 1) = t₀ / t₁ := chebSigma_eq_T_div h ha k
  have hσ₂ : chebSigma aLow lamT lamMax (k + 2) = t₁ / t₂ := chebSigma_eq_T_div h ha (k + 1)
  have hTcomp : (Polynomial.Chebyshev.T ℝ (k + 2)).comp (chebAffinePoly lamT lamMax) =
      2 * chebAffinePoly lamT lamMax *
          (Polynomial.Chebyshev.T ℝ (k + 1)).comp (chebAffinePoly lamT lamMax) -
        (Polynomial.Chebyshev.T ℝ k).comp (chebAffinePoly lamT lamMax) := by
    have ht := congrArg (fun p : ℝ[X] ↦ p.comp (chebAffinePoly lamT lamMax))
      (Polynomial.Chebyshev.T_add_two ℝ (k : ℤ))
    simp only [sub_comp, mul_comp, ofNat_comp, X_comp] at ht
    exact ht
  rw [scaledChebPoly_def, scaledChebPoly_def, scaledChebPoly_def, chebRecCoeffA_def,
    chebRecCoeffB_def, chebRecCoeffC_def, hσ₁, hσ₂]
  change Polynomial.C t₂⁻¹ * (Polynomial.Chebyshev.T ℝ (k + 2)).comp (chebAffinePoly lamT lamMax) =
    Polynomial.C (2 * (t₁ / t₂) / chebHalfWidth lamT lamMax) * Polynomial.X *
        (Polynomial.C t₁⁻¹ *
          (Polynomial.Chebyshev.T ℝ (k + 1)).comp (chebAffinePoly lamT lamMax)) +
      Polynomial.C (-(2 * (t₁ / t₂) * chebCenter lamT lamMax / chebHalfWidth lamT lamMax)) *
        (Polynomial.C t₁⁻¹ *
          (Polynomial.Chebyshev.T ℝ (k + 1)).comp (chebAffinePoly lamT lamMax)) +
      Polynomial.C (-(t₀ / t₁ * (t₁ / t₂))) *
        (Polynomial.C t₀⁻¹ * (Polynomial.Chebyshev.T ℝ k).comp (chebAffinePoly lamT lamMax))
  rw [hTcomp, chebAffinePoly_def]
  set P₁ : ℝ[X] := (Polynomial.Chebyshev.T ℝ (k + 1)).comp
    ((Polynomial.X - Polynomial.C (chebCenter lamT lamMax)) *
      Polynomial.C (chebHalfWidth lamT lamMax)⁻¹)
  set P₀ : ℝ[X] := (Polynomial.Chebyshev.T ℝ k).comp
    ((Polynomial.X - Polynomial.C (chebCenter lamT lamMax)) *
      Polynomial.C (chebHalfWidth lamT lamMax)⁻¹)
  have hcA : Polynomial.C (2 * (t₁ / t₂) / chebHalfWidth lamT lamMax) * Polynomial.C t₁⁻¹ =
      Polynomial.C (2 * t₂⁻¹ * (chebHalfWidth lamT lamMax)⁻¹) := by
    rw [← map_mul]; congr 1; field_simp [ht₁, ht₂, he]
  have hcB : Polynomial.C (-(2 * (t₁ / t₂) * chebCenter lamT lamMax / chebHalfWidth lamT lamMax)) *
      Polynomial.C t₁⁻¹ =
      Polynomial.C (-(2 * t₂⁻¹ * chebCenter lamT lamMax * (chebHalfWidth lamT lamMax)⁻¹)) := by
    rw [← map_mul]; congr 1; field_simp [ht₁, ht₂, he]
  have hcC : Polynomial.C (-(t₀ / t₁ * (t₁ / t₂))) * Polynomial.C t₀⁻¹ = Polynomial.C (-t₂⁻¹) := by
    rw [← map_mul]; congr 1; field_simp [ht₀, ht₁, ht₂]
  calc
    Polynomial.C t₂⁻¹ * (2 * ((Polynomial.X - Polynomial.C (chebCenter lamT lamMax)) *
        Polynomial.C (chebHalfWidth lamT lamMax)⁻¹) * P₁ - P₀)
      = (Polynomial.C (2 * t₂⁻¹ * (chebHalfWidth lamT lamMax)⁻¹) * Polynomial.X +
          Polynomial.C (-(2 * t₂⁻¹ * chebCenter lamT lamMax * (chebHalfWidth lamT lamMax)⁻¹))) *
          P₁ + Polynomial.C (-t₂⁻¹) * P₀ := by
        simp only [map_mul, map_neg, map_ofNat]
        ring
    _ = Polynomial.C (2 * (t₁ / t₂) / chebHalfWidth lamT lamMax) * Polynomial.X *
          (Polynomial.C t₁⁻¹ * P₁) +
        Polynomial.C (-(2 * (t₁ / t₂) * chebCenter lamT lamMax / chebHalfWidth lamT lamMax)) *
          (Polynomial.C t₁⁻¹ * P₁) +
        Polynomial.C (-(t₀ / t₁ * (t₁ / t₂))) * (Polynomial.C t₀⁻¹ * P₀) := by
        rw [← hcA, ← hcB, ← hcC]
        ring

/-! ### Extremal growth and damping bounds for `scaledChebPoly` -/

private lemma abs_eval_T_neg_one (k : ℕ) :
    |(Polynomial.Chebyshev.T ℝ k).eval (-1)| = 1 := by
  simp

private lemma abs_eval_T_eq_cosh_arcosh {y : ℝ} (hy : y ≤ -1) (k : ℕ) :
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

/-- On the unwanted spectral interval `[λ_T, λ_max]`, `|C_k(x)| ≤ |C_k(λ_T)|`. -/
theorem abs_eval_scaledChebPoly_le_of_mem_Icc {aLow lamT lamMax x : ℝ} (h : lamT < lamMax)
    (hx : x ∈ Set.Icc lamT lamMax) (k : ℕ) :
    |(scaledChebPoly aLow lamT lamMax k).eval x| ≤
      |(scaledChebPoly aLow lamT lamMax k).eval lamT| := by
  rw [eval_scaledChebPoly, eval_scaledChebPoly, abs_div, abs_div, chebAffineScalar_left h,
    abs_eval_T_neg_one]
  exact div_le_div_of_nonneg_right
    (Polynomial.Chebyshev.abs_eval_T_real_le_one k (abs_chebAffineScalar_le_one_of_mem_Icc h hx))
    (abs_nonneg _)

/-- For `x ≤ λ_T < λ_max` and `a_low ≤ λ_T`, `|C_k(x)|` is strictly positive and at least
`|C_k(λ_T)| > 0`. -/
theorem abs_eval_scaledChebPoly_pos_of_le {aLow lamT lamMax x : ℝ} (h : lamT < lamMax)
    (ha : aLow ≤ lamT) (hx : x ≤ lamT) (k : ℕ) :
    0 < |(scaledChebPoly aLow lamT lamMax k).eval lamT| ∧
      |(scaledChebPoly aLow lamT lamMax k).eval lamT| ≤
        |(scaledChebPoly aLow lamT lamMax k).eval x| := by
  have hy_low : 1 ≤ |(Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow)| :=
    Polynomial.Chebyshev.one_le_abs_eval_T_real k
      (by linarith [neg_le_abs (chebAffineScalar lamT lamMax aLow),
        chebAffineScalar_le_neg_one_of_le h ha])
  have hden_pos :
      0 < |(Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow)| := by linarith
  have hTx_ge : 1 ≤ |(Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax x)| :=
    Polynomial.Chebyshev.one_le_abs_eval_T_real k
      (by linarith [neg_le_abs (chebAffineScalar lamT lamMax x),
        chebAffineScalar_le_neg_one_of_le h hx])
  rw [eval_scaledChebPoly, eval_scaledChebPoly, abs_div, abs_div, chebAffineScalar_left h,
    abs_eval_T_neg_one]
  exact ⟨div_pos zero_lt_one hden_pos, div_le_div_of_nonneg_right hTx_ge hden_pos.le⟩

/-- For `x < λ_T < λ_max`, `a_low ≤ λ_T`, and `1 ≤ k`, `|C_k(λ_T)| < |C_k(x)|`. -/
theorem abs_eval_scaledChebPoly_lt_of_lt {aLow lamT lamMax x : ℝ} (h : lamT < lamMax)
    (ha : aLow ≤ lamT) (hx : x < lamT) {k : ℕ} (hk : 1 ≤ k) :
    |(scaledChebPoly aLow lamT lamMax k).eval lamT| <
      |(scaledChebPoly aLow lamT lamMax k).eval x| := by
  have hy_low : 1 ≤ |(Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow)| :=
    Polynomial.Chebyshev.one_le_abs_eval_T_real k
      (by linarith [neg_le_abs (chebAffineScalar lamT lamMax aLow),
        chebAffineScalar_le_neg_one_of_le h ha])
  have hden_pos :
      0 < |(Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax aLow)| := by linarith
  have hlt1 : 1 < -(chebAffineScalar lamT lamMax x) := by
    linarith [chebAffineScalar_lt_neg_one_of_lt h hx]
  have hTx_gt : 1 < |(Polynomial.Chebyshev.T ℝ k).eval (chebAffineScalar lamT lamMax x)| := by
    rw [abs_eval_T_eq_cosh_arcosh (chebAffineScalar_le_neg_one_of_le h hx.le) k]
    have harc : 0 < Real.arcosh (-chebAffineScalar lamT lamMax x) := Real.arcosh_pos hlt1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    exact Real.one_lt_cosh.mpr (mul_pos hk_pos harc).ne'
  rw [eval_scaledChebPoly, eval_scaledChebPoly, abs_div, abs_div, chebAffineScalar_left h,
    abs_eval_T_neg_one]
  exact div_lt_div_of_pos_right hTx_gt hden_pos

end ChebyshevScalars

/-! ### Generalized Hermitian operator similarity and ordered eigendecomposition -/

section MatrixSpectral

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- Nonsymmetric operator `H = B⁻¹ * A` associated with the generalized eigenvalue problem
`A u = λ B u`. -/
def ghepOp (B A : Matrix (Fin m) (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜 :=
  B⁻¹ * A

/-- Definitional expansion of `ghepOp`. -/
theorem ghepOp_def (B A : Matrix (Fin m) (Fin m) 𝕜) : ghepOp B A = B⁻¹ * A := rfl

/-- Symmetric similarity transform `H_hat = (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹` of `(A, B)`. -/
def transformedHermitian (B A : Matrix (Fin m) (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜 :=
  (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹

/-- Definitional expansion of `transformedHermitian`. -/
theorem transformedHermitian_def (B A : Matrix (Fin m) (Fin m) 𝕜) :
    transformedHermitian B A = (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ := rfl

private lemma isUnit_cfcSqrt_of_posDef {B : Matrix (Fin m) (Fin m) 𝕜} (hB : B.PosDef) :
    IsUnit (CFC.sqrt B) := by
  have hS_sq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  refine (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h0 ↦ ?_)
  have hB0 : B.det = 0 := by rw [← hS_sq, Matrix.det_mul, h0, zero_mul]
  exact hB.det_pos.ne' hB0

/-- When `A` is Hermitian, `H_hat = B^{-1/2} A B^{-1/2}` is Hermitian. -/
theorem isHermitian_transformedHermitian {A : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) (B : Matrix (Fin m) (Fin m) 𝕜) :
    (transformedHermitian B A).IsHermitian := by
  have hS_herm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  have hSinv_herm : (CFC.sqrt B)⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS_herm.eq]
  rw [transformedHermitian_def]
  have h1 : (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ = ((CFC.sqrt B)⁻¹)ᴴ * A * (CFC.sqrt B)⁻¹ := by
    rw [hSinv_herm.eq]
  rw [h1]
  exact Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt B)⁻¹ hA

/-- Similarity identity `B^{1/2} H B^{-1/2} = H_hat` when `B` is positive definite. -/
theorem sqrt_mul_ghepOp_mul_inv_sqrt {B : Matrix (Fin m) (Fin m) 𝕜} (hB : B.PosDef)
    (A : Matrix (Fin m) (Fin m) 𝕜) :
    CFC.sqrt B * ghepOp B A * (CFC.sqrt B)⁻¹ = transformedHermitian B A := by
  let S : Matrix (Fin m) (Fin m) 𝕜 := CFC.sqrt B
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 (isUnit_cfcSqrt_of_posDef hB)
  have hS_sq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hB_inv : B⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← hS_sq, Matrix.mul_inv_rev]
  rw [ghepOp_def, transformedHermitian_def, hB_inv]
  calc
    S * (S⁻¹ * S⁻¹ * A) * S⁻¹ = (S * S⁻¹) * (S⁻¹ * A * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = S⁻¹ * A * S⁻¹ := by rw [Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul]

/-- Polynomial similarity identity `B^{1/2} p(H) B^{-1/2} = p(H_hat)` for any `p : ℝ[X]`. -/
theorem sqrt_mul_aeval_ghepOp_mul_inv_sqrt {B : Matrix (Fin m) (Fin m) 𝕜} (hB : B.PosDef)
    (A : Matrix (Fin m) (Fin m) 𝕜) (p : ℝ[X]) :
    CFC.sqrt B * Polynomial.aeval (ghepOp B A) p * (CFC.sqrt B)⁻¹ =
      Polynomial.aeval (transformedHermitian B A) p := by
  let S : Matrix (Fin m) (Fin m) 𝕜 := CFC.sqrt B
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 (isUnit_cfcSqrt_of_posDef hB)
  induction p using Polynomial.induction_on with
  | C r =>
    simp only [Polynomial.aeval_C]
    rw [← Algebra.commutes r S, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
  | add p q ihp ihq =>
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, ihp, ihq]
  | monomial n r _ =>
    have hpow : ∀ k : ℕ, S * ghepOp B A ^ k * S⁻¹ = transformedHermitian B A ^ k := fun k ↦ by
      induction k with
      | zero => simp [S, Matrix.mul_nonsing_inv S hS_det]
      | succ k ihk =>
        calc
          S * ghepOp B A ^ (k + 1) * S⁻¹ =
              (S * ghepOp B A ^ k * S⁻¹) * (S * ghepOp B A * S⁻¹) := by
            rw [pow_succ]
            simp only [Matrix.mul_assoc,
              Matrix.nonsing_inv_mul_cancel_left S (ghepOp B A * S⁻¹) hS_det]
          _ = transformedHermitian B A ^ (k + 1) := by
            rw [ihk, sqrt_mul_ghepOp_mul_inv_sqrt hB A, pow_succ]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    calc
      S * (algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r * ghepOp B A ^ (n + 1)) * S⁻¹ =
          (S * algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r) * (ghepOp B A ^ (n + 1) * S⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r * (S * ghepOp B A ^ (n + 1) * S⁻¹) := by
        rw [← Algebra.commutes r S]
        simp only [Matrix.mul_assoc]
      _ = algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r * transformedHermitian B A ^ (n + 1) := by
        rw [hpow (n + 1)]

/-- Left-multiplication form `B^{1/2} p(H) = p(H_hat) B^{1/2}` for any `p : ℝ[X]`. -/
theorem sqrt_mul_aeval_ghepOp {B : Matrix (Fin m) (Fin m) 𝕜} (hB : B.PosDef)
    (A : Matrix (Fin m) (Fin m) 𝕜) (p : ℝ[X]) :
    CFC.sqrt B * Polynomial.aeval (ghepOp B A) p =
      Polynomial.aeval (transformedHermitian B A) p * CFC.sqrt B := by
  let S : Matrix (Fin m) (Fin m) 𝕜 := CFC.sqrt B
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 (isUnit_cfcSqrt_of_posDef hB)
  calc
    S * Polynomial.aeval (ghepOp B A) p =
        (S * Polynomial.aeval (ghepOp B A) p * S⁻¹) * S := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS_det, Matrix.mul_one]
    _ = Polynomial.aeval (transformedHermitian B A) p * S := by
      rw [sqrt_mul_aeval_ghepOp_mul_inv_sqrt hB A p]

/-- Polynomial evaluation on a unitarily diagonalized matrix `U * diag(d) * Uᴴ`. -/
theorem aeval_conj_unitary {U : Matrix (Fin m) (Fin m) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) 𝕜) (d : Fin m → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (U * Matrix.diagonal (RCLike.ofReal ∘ d) * Uᴴ) p =
      U * Matrix.diagonal (fun i ↦ RCLike.ofReal (p.eval (d i))) * Uᴴ := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  let D : Matrix (Fin m) (Fin m) 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ d)
  have hdiag : ∀ r : ℝ, algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r =
      Matrix.diagonal (fun _ : Fin m ↦ RCLike.ofReal r) := fun r ↦ by
    ext i j
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  induction p using Polynomial.induction_on with
  | C r =>
    simp only [Polynomial.aeval_C, eval_C]
    rw [← hdiag r, ← Algebra.commutes r U, Matrix.mul_assoc, hUU, Matrix.mul_one]
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, ihp, ihq]
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_add, add_mul, Finset.sum_add_distrib]
  | monomial n r _ =>
    have hpow : ∀ k : ℕ, (U * D * Uᴴ) ^ k =
        U * Matrix.diagonal (fun i ↦ RCLike.ofReal (d i ^ k)) * Uᴴ := fun k ↦ by
      induction k with
      | zero =>
        have h1 : Matrix.diagonal (fun _ : Fin m ↦ (1 : 𝕜)) = (1 : Matrix (Fin m) (Fin m) 𝕜) :=
          Matrix.diagonal_one
        simp [h1, hUU]
      | succ k ihk =>
        calc
          (U * D * Uᴴ) ^ (k + 1) = (U * D * Uᴴ) ^ k * (U * D * Uᴴ) := pow_succ _ _
          _ = U * (Matrix.diagonal (fun i ↦ RCLike.ofReal (d i ^ k)) * (Uᴴ * U) * D) * Uᴴ := by
            rw [ihk]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i ↦ RCLike.ofReal (d i ^ (k + 1))) * Uᴴ := by
            rw [hUHU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i; simp [pow_succ]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hpow (n + 1), D]
    simp only [eval_mul, eval_pow, eval_C, eval_X]
    have hcomm : algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r *
        (U * Matrix.diagonal (fun i ↦ (algebraMap ℝ 𝕜 (d i)) ^ (n + 1)) * Uᴴ) =
        U * (Matrix.diagonal (fun _ : Fin m ↦ RCLike.ofReal r) *
          Matrix.diagonal (fun i ↦ (algebraMap ℝ 𝕜 (d i)) ^ (n + 1))) * Uᴴ := by
      rw [← hdiag r]
      calc
        algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r *
            (U * Matrix.diagonal (fun i ↦ (algebraMap ℝ 𝕜 (d i)) ^ (n + 1)) * Uᴴ)
          = (algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r * U) *
              Matrix.diagonal (fun i ↦ (algebraMap ℝ 𝕜 (d i)) ^ (n + 1)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = (U * algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r) *
              Matrix.diagonal (fun i ↦ (algebraMap ℝ 𝕜 (d i)) ^ (n + 1)) * Uᴴ := by
            rw [← Algebra.commutes r U]
        _ = U * (algebraMap ℝ (Matrix (Fin m) (Fin m) 𝕜) r *
              Matrix.diagonal (fun i ↦ (algebraMap ℝ 𝕜 (d i)) ^ (n + 1))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
    rw [hcomm, Matrix.diagonal_mul_diagonal]
    congr 2; ext i; simp

/-- Every Hermitian matrix `H_hat : Matrix (Fin m) (Fin m) 𝕜` admits an orthonormal eigenbasis
`U ∈ unitaryGroup (Fin m) 𝕜` with monotonically increasing real eigenvalues
`λ_0 ≤ λ_1 ≤ ... ≤ λ_{m-1}`. -/
theorem exists_ordered_eigendecomp {H_hat : Matrix (Fin m) (Fin m) 𝕜}
    (hH : H_hat.IsHermitian) :
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (lam : Fin m → ℝ),
      U ∈ Matrix.unitaryGroup (Fin m) 𝕜 ∧ Monotone lam ∧
        H_hat = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by
  let e₀ : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e₁ : Fin m ≃ Fin (Fintype.card (Fin m)) := (finCongr (Fintype.card_fin m)).symm
  let V : Matrix (Fin m) (Fin m) 𝕜 := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) 𝕜)
  let σ : Fin m ≃ Fin m := e₁.trans (Fin.revPerm.trans e₀)
  let U : Matrix (Fin m) (Fin m) 𝕜 := V.submatrix id σ
  let lam : Fin m → ℝ := fun i ↦ hH.eigenvalues (σ i)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin m) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hVHU : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
    ext i j
    have hij : (Uᴴ * U) i j = (Vᴴ * V) (σ i) (σ j) := by
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change (Uᴴ * U) i j = (1 : Matrix (Fin m) (Fin m) 𝕜) i j
    rw [hij, hVHU]
    simp [Matrix.one_apply, σ.injective.eq_iff]
  have hlam_eq : ∀ i : Fin m, lam i = hH.eigenvalues₀ (Fin.revPerm (e₁ i)) := fun i ↦ by
    dsimp only [lam, σ]
    rw [Matrix.IsHermitian.eigenvalues]
    simp only [Equiv.trans_apply]
    exact congrArg hH.eigenvalues₀ (e₀.symm_apply_apply (Fin.revPerm (e₁ i)))
  have hlam_mono : Monotone lam := fun i j hij ↦ by
    rw [hlam_eq i, hlam_eq j]
    apply hH.eigenvalues₀_antitone
    have hrev : Fin.revPerm (e₁ j) ≤ Fin.revPerm (e₁ i) :=
      Fin.rev_le_rev.mpr (by simpa [e₁] using hij)
    exact hrev
  have hspec : H_hat = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by
    have hsp := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hsp
    change H_hat = V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ at hsp
    rw [hsp]
    ext p q
    simp only [U, V, lam, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Function.comp_apply]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjr : j = r
    · subst hjr
      simp
    · have hjr' : σ j ≠ σ r := fun h ↦ hjr (σ.injective h)
      simp [hjr, hjr']
  exact ⟨U, lam, hU_mem, hlam_mono, hspec⟩

/-- Every generalized Hermitian definite pencil `(A, B)` (`A.IsHermitian`, `B.PosDef`) admits a
`B`-orthonormal generalized eigenbasis `W` with monotonically increasing real eigenvalues
`λ_0 ≤ λ_1 ≤ ... ≤ λ_{m-1}` satisfying `Wᴴ * B * W = 1` and `Wᴴ * A * W = diag(λ)`. -/
theorem exists_ordered_ghep_eigendecomp {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    ∃ (W : Matrix (Fin m) (Fin m) 𝕜) (lam : Fin m → ℝ),
      IsUnit W ∧ Monotone lam ∧ Wᴴ * B * W = 1 ∧
        Wᴴ * A * W = Matrix.diagonal (RCLike.ofReal ∘ lam) ∧
        A * W = B * W * Matrix.diagonal (RCLike.ofReal ∘ lam) := by
  obtain ⟨U, lam, hU, hmono, hspec⟩ :=
    exists_ordered_eigendecomp (isHermitian_transformedHermitian hA B)
  let S : Matrix (Fin m) (Fin m) 𝕜 := CFC.sqrt B
  have hS_unit : IsUnit S := isUnit_cfcSqrt_of_posDef hB
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hS_unit
  have hSinv_unit : IsUnit S⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det S⁻¹).2
      (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact hS_det.inv)
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  have hSinv_herm : S⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS_herm.eq]
  have hS_sq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  let W : Matrix (Fin m) (Fin m) 𝕜 := S⁻¹ * U
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hU_unit : IsUnit U := by
    refine (Matrix.isUnit_iff_isUnit_det U).2 (isUnit_iff_ne_zero.2 fun h0 ↦ ?_)
    have h1 : (Uᴴ * U).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hUHU, Matrix.det_one] at h1
    exact one_ne_zero h1
  have hW_unit : IsUnit W := by dsimp only [W]; exact hSinv_unit.mul hU_unit
  have hWBW : Wᴴ * B * W = 1 := by
    calc
      Wᴴ * B * W = Uᴴ * (S⁻¹ * (S * S) * S⁻¹) * U := by
        simp only [W, Matrix.conjTranspose_mul, hSinv_herm.eq, ← hS_sq, Matrix.mul_assoc]
      _ = Uᴴ * U := by
        rw [← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul S hS_det, Matrix.one_mul,
          Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
      _ = 1 := hUHU
  have hWAW : Wᴴ * A * W = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    calc
      Wᴴ * A * W = Uᴴ * transformedHermitian B A * U := by
        simp only [W, transformedHermitian_def, S, Matrix.conjTranspose_mul, hSinv_herm.eq,
          Matrix.mul_assoc]
      _ = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ lam) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
        rw [hUHU, Matrix.one_mul, Matrix.mul_one]
  have hAW : A * W = B * W * Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hW_unit
    have hWH_det : IsUnit Wᴴ.det := by
      rw [Matrix.det_conjTranspose]; exact hW_det.star
    have hWH_inv : (Wᴴ)⁻¹ = B * W :=
      Matrix.inv_eq_right_inv (by simpa only [Matrix.mul_assoc] using hWBW)
    calc
      A * W = (Wᴴ)⁻¹ * (Wᴴ * A * W) := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Wᴴ hWH_det, Matrix.one_mul]
      _ = B * W * Matrix.diagonal (RCLike.ofReal ∘ lam) := by
        rw [hWH_inv, hWAW, Matrix.mul_assoc]
  exact ⟨W, lam, hW_unit, hmono, hWBW, hWAW, hAW⟩

end MatrixSpectral

end Papers.arxiv_2503_22652
