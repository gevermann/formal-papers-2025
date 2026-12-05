module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeth Mysore Venkatesh, Antonio
   Macaluso, Diego Arenas, Matthias Klusch, Andreas Dengel, "i-QLS: Quantum-supported Algorithm
   for Least Squares Optimization in Non-Linear Regression", arXiv:2505.02788,
   https://arxiv.org/abs/2505.02788, DOI: https://doi.org/10.1007/978-3-031-97629-2_2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Least Squares Problem Formulation (`arXiv:2505.02788`, Section 2.1)

This module formalizes the least squares regression problem from Section 2.1 (`main.tex:140-159`)
of Venkatesh et al., *i-QLS: Quantum-supported Algorithm for Least Squares Optimization in
Non-Linear Regression* (`arXiv:2505.02788`).

## Main definitions

- `Papers.arxiv_2505_02788.sse`: Sum of squared errors $S(\mathbf{w}) = \sum_{n=1}^N
  (y_n - \mathbf{w}^\top \mathbf{x}_n)^2$ (`main.tex:152-156`).
- `Papers.arxiv_2505_02788.mse`: Mean squared error $\frac{1}{N} S(\mathbf{w})$.
- `Papers.arxiv_2505_02788.IsWellPosed`: Well-posedness of a consistent least squares problem,
  meaning $\mathbf{w}^*$ is the unique vector satisfying $\mathbf{X}\mathbf{w}^* = \mathbf{y}$
  (`main.tex:346`).
- `Papers.arxiv_2505_02788.normalClosedForm`: Closed-form least squares solution
  $(\mathbf{X}^\top \mathbf{X})^{-1}\mathbf{X}^\top \mathbf{y}$ (`main.tex:158`).

## Main results

- `Papers.arxiv_2505_02788.sse_eq_euclideanNorm_sq`: Identification of $S(\mathbf{w})$ with
  the squared Euclidean norm $\|\mathbf{X}\mathbf{w} - \mathbf{y}\|_2^2$.
- `Papers.arxiv_2505_02788.isMin_sse_iff_normalEq`: Global minimality of $S(\mathbf{w})$ is
  equivalent to the normal equations $\mathbf{X}^\top \mathbf{X} \mathbf{w} =
  \mathbf{X}^\top \mathbf{y}$.
- `Papers.arxiv_2505_02788.normalClosedForm_isUniqueMin`: In the non-singular case
  `IsUnit (Xᵀ * X)`, `normalClosedForm X y` is the unique global minimizer of `sse X y`
  (`main.tex:158`).
- `Papers.arxiv_2505_02788.isWellPosed_iff_isUnit_gram`: Well-posedness of a consistent linear
  system is equivalent to invertibility of the Gram matrix $\mathbf{X}^\top \mathbf{X}$.
- `Papers.arxiv_2505_02788.sse_eq_sum_diag_sq_of_diag_gram`: Exact coordinatewise quadratic
  separation of $S(\mathbf{w})$ when $\mathbf{X}^\top \mathbf{X}$ is diagonal.
-/

public section

namespace Papers.arxiv_2505_02788

open Matrix

/-- Sum of squared errors (SSE) `S(w) = ∑ n, (y n - (X *ᵥ w) n)^2` for feature matrix
`X ∈ ℝ^{N × d}`, target vector `y ∈ ℝ^N`, and weight vector `w ∈ ℝ^d` (`main.tex:152-156`). -/
def sse {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (w : Fin d → ℝ) : ℝ :=
  ∑ n : Fin N, (y n - (X *ᵥ w) n) ^ 2

/-- Mean squared error (MSE) `(1 / N) * S(w)` for `N` data points (`main.tex:346`). -/
noncomputable def mse {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (w : Fin d → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * sse X y w

/-- A least squares problem `(X, y)` is well-posed with optimal weight vector `wStar` if
`X *ᵥ wStar = y` and `wStar` is the unique vector satisfying `X *ᵥ w = y` (`main.tex:346`). -/
def IsWellPosed {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (wStar : Fin d → ℝ) : Prop :=
  X *ᵥ wStar = y ∧ ∀ w : Fin d → ℝ, X *ᵥ w = y → w = wStar

/-- Closed-form normal-equation solution `(Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)` (`main.tex:158`). -/
noncomputable def normalClosedForm {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (y : Fin N → ℝ) : Fin d → ℝ :=
  (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- Unfolding characterization of `IsWellPosed`. -/
theorem isWellPosed_iff {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (wStar : Fin d → ℝ) :
    IsWellPosed X y wStar ↔ X *ᵥ wStar = y ∧ ∀ w : Fin d → ℝ, X *ᵥ w = y → w = wStar := by
  rfl

/-- Expresses `sse X y w` as the explicit sum of squared residuals
`∑ n, (y n - (X *ᵥ w) n)^2` (`main.tex:155`). -/
theorem sse_eq_sum_sq {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (w : Fin d → ℝ) :
    sse X y w = ∑ n : Fin N, (y n - (X *ᵥ w) n) ^ 2 := by
  rfl

/-- Expresses `sse X y w` using the row dot-product notation `w ⬝ᵥ X n` from `main.tex:155`. -/
theorem sse_eq_sum_dotProduct {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (w : Fin d → ℝ) :
    sse X y w = ∑ n : Fin N, (y n - w ⬝ᵥ X n) ^ 2 := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mulVec_apply, dotProduct_comm]
  rfl

/-- Identifies `sse X y w` with the squared Euclidean norm `‖X *ᵥ w - y‖₂²` in
`EuclideanSpace ℝ (Fin N)` (`main.tex:376`). -/
theorem sse_eq_euclideanNorm_sq {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (w : Fin d → ℝ) :
    sse X y w = ‖WithLp.toLp 2 (X *ᵥ w - y)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change (y n - (X *ᵥ w) n) ^ 2 = ‖(X *ᵥ w) n - y n‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs]
  ring

/-- `sse X y w` is always nonnegative. -/
theorem sse_nonneg {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (w : Fin d → ℝ) : 0 ≤ sse X y w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `mse X y w` is always nonnegative. -/
theorem mse_nonneg {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (w : Fin d → ℝ) : 0 ≤ mse X y w :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (sse_nonneg X y w)

/-- `sse X y w = 0` if and only if `X *ᵥ w = y`. -/
theorem sse_eq_zero_iff {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (w : Fin d → ℝ) : sse X y w = 0 ↔ X *ᵥ w = y := by
  unfold sse
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext n
    have hn : (y n - (X *ᵥ w) n) ^ 2 = 0 := h n (Finset.mem_univ n)
    linarith [sq_eq_zero_iff.mp hn]
  · intro h n _
    rw [h, sub_self, zero_pow two_ne_zero]

/-- For `0 < N`, `mse X y w = 0` if and only if `X *ᵥ w = y`. -/
theorem mse_eq_zero_iff {N d : ℕ} (hN : 0 < N) (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (w : Fin d → ℝ) : mse X y w = 0 ↔ X *ᵥ w = y := by
  unfold mse
  have hN' : ((N : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  rw [mul_eq_zero, or_iff_right hN', sse_eq_zero_iff]

/-- Scaling relation between `mse` and `sse`: `mse X y w = (N : ℝ)⁻¹ * sse X y w`. -/
theorem mse_eq_inv_mul_sse {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (w : Fin d → ℝ) : mse X y w = (N : ℝ)⁻¹ * sse X y w := by
  rfl

/-- `sse X y` is continuous as a function of the weight vector `w` (`main.tex:374`). -/
@[fun_prop]
theorem continuous_sse {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) :
    Continuous (sse X y) := by
  unfold sse
  have hlin : ∀ n : Fin N, Continuous (fun w : Fin d → ℝ ↦ (X *ᵥ w) n) := fun n ↦ by
    simp only [mulVec_apply, dotProduct]
    fun_prop
  fun_prop

/-- `mse X y` is continuous as a function of the weight vector `w` (`main.tex:374`). -/
@[fun_prop]
theorem continuous_mse {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) :
    Continuous (mse X y) := by
  unfold mse
  fun_prop

/-- Quadratic expansion of `sse X y` around any base vector `w₀` in direction `v`. -/
theorem sse_add_eq {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (w₀ v : Fin d → ℝ) :
    sse X y (w₀ + v) =
      sse X y w₀ - 2 * ((Xᵀ *ᵥ (y - X *ᵥ w₀)) ⬝ᵥ v) +
        ∑ n : Fin N, ((X *ᵥ v) n) ^ 2 := by
  have hdot : (Xᵀ *ᵥ (y - X *ᵥ w₀)) ⬝ᵥ v = (y - X *ᵥ w₀) ⬝ᵥ (X *ᵥ v) := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [hdot]
  unfold sse
  simp only [mulVec_add, Pi.add_apply, dotProduct, Pi.sub_apply]
  calc
    ∑ n : Fin N, (y n - ((X *ᵥ w₀) n + (X *ᵥ v) n)) ^ 2
        = ∑ n : Fin N,
            ((y n - (X *ᵥ w₀) n) ^ 2 - 2 * ((y n - (X *ᵥ w₀) n) * (X *ᵥ v) n) +
              ((X *ᵥ v) n) ^ 2) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          ring
    _ = (∑ n : Fin N, (y n - (X *ᵥ w₀) n) ^ 2) -
          2 * (∑ n : Fin N, (y n - (X *ᵥ w₀) n) * (X *ᵥ v) n) +
          ∑ n : Fin N, ((X *ᵥ v) n) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Pythagorean decomposition when `wStar` satisfies the normal equations
`(Xᵀ * X) *ᵥ wStar = Xᵀ *ᵥ y`. -/
theorem sse_eq_add_of_normalEq {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    {wStar : Fin d → ℝ} (hnorm : (Xᵀ * X) *ᵥ wStar = Xᵀ *ᵥ y) (w : Fin d → ℝ) :
    sse X y w = sse X y wStar + ∑ n : Fin N, ((X *ᵥ (w - wStar)) n) ^ 2 := by
  have hw : w = wStar + (w - wStar) := by abel
  conv_lhs => rw [hw]
  rw [sse_add_eq]
  have hres : Xᵀ *ᵥ (y - X *ᵥ wStar) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, hnorm, sub_self]
  rw [hres, zero_dotProduct, mul_zero, sub_zero]

/-- Characterization of global minimizers of `sse X y` via the normal equations
`(Xᵀ * X) *ᵥ wStar = Xᵀ *ᵥ y`. -/
theorem isMin_sse_iff_normalEq {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (wStar : Fin d → ℝ) :
    (∀ w : Fin d → ℝ, sse X y wStar ≤ sse X y w) ↔ (Xᵀ * X) *ᵥ wStar = Xᵀ *ᵥ y := by
  constructor
  · intro hmin
    have hzero : Xᵀ *ᵥ (y - X *ᵥ wStar) = 0 := by
      ext i
      classical
      let v : Fin d → ℝ := Pi.single i 1
      let b : ℝ := (Xᵀ *ᵥ (y - X *ᵥ wStar)) ⬝ᵥ v
      let a : ℝ := ∑ n : Fin N, ((X *ᵥ v) n) ^ 2
      have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t := by
        intro t
        have hle := hmin (wStar + t • v)
        rw [sse_add_eq] at hle
        have h1 : (Xᵀ *ᵥ (y - X *ᵥ wStar)) ⬝ᵥ (t • v) = t * b := by
          simp only [dotProduct_smul, smul_eq_mul, b]
        have h2 : ∑ n : Fin N, ((X *ᵥ (t • v)) n) ^ 2 = a * t ^ 2 := by
          simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, a]
          ring
        linarith
      have hb : b = 0 := by
        by_contra hne
        have h0 := hquad (b / (a + 1))
        have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have ha1 : 0 < a + 1 := by linarith
        have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hne
        have hcalc : a * (b / (a + 1)) ^ 2 - 2 * b * (b / (a + 1)) =
            -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
          field_simp [ne_of_gt ha1]
          ring
        rw [hcalc] at h0
        have hnum : 0 < b ^ 2 * (a + 2) := mul_pos hsq (by linarith)
        have hden : 0 < (a + 1) ^ 2 := sq_pos_of_pos ha1
        have hneg : -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 := by
          rw [neg_div]
          exact neg_lt_zero.mpr (div_pos hnum hden)
        linarith
      have hbv : b = (Xᵀ *ᵥ (y - X *ᵥ wStar)) i := by
        simp [b, v, dotProduct_single]
      simp only [Pi.zero_apply]
      linarith
    rw [mulVec_sub, mulVec_mulVec, sub_eq_zero] at hzero
    exact hzero.symm
  · intro hnorm w
    rw [sse_eq_add_of_normalEq X y hnorm w]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun n _ ↦ sq_nonneg ((X *ᵥ (w - wStar)) n)]

/-- Closed-form unique global minimizer theorem in the non-singular case `IsUnit (Xᵀ * X)`
(`main.tex:158`). -/
theorem normalClosedForm_isUniqueMin {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (hG : IsUnit (Xᵀ * X)) :
    (∀ w : Fin d → ℝ, sse X y (normalClosedForm X y) ≤ sse X y w) ∧
      ∀ w : Fin d → ℝ, (∀ u : Fin d → ℝ, sse X y w ≤ sse X y u) → w = normalClosedForm X y := by
  have hdet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mp hG
  have hnorm : (Xᵀ * X) *ᵥ normalClosedForm X y = Xᵀ *ᵥ y := by
    unfold normalClosedForm
    rw [mulVec_mulVec, mul_nonsing_inv (Xᵀ * X) hdet, one_mulVec]
  refine ⟨(isMin_sse_iff_normalEq X y (normalClosedForm X y)).mpr hnorm, fun w hw ↦ ?_⟩
  have hw_norm : (Xᵀ * X) *ᵥ w = Xᵀ *ᵥ y := (isMin_sse_iff_normalEq X y w).mp hw
  unfold normalClosedForm
  rw [← hw_norm, mulVec_mulVec, nonsing_inv_mul (Xᵀ * X) hdet, one_mulVec]

/-- For any vector `v`, `(Xᵀ * X) *ᵥ v = 0` if and only if `X *ᵥ v = 0`. -/
theorem gram_mulVec_eq_zero_iff {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (v : Fin d → ℝ) :
    (Xᵀ * X) *ᵥ v = 0 ↔ X *ᵥ v = 0 := by
  constructor
  · intro h
    have hdot : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = 0 := by
      calc
        (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = (v ᵥ* Xᵀ) ⬝ᵥ (X *ᵥ v) := by rw [vecMul_transpose]
        _ = v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ v)) := by rw [← dotProduct_mulVec]
        _ = v ⬝ᵥ ((Xᵀ * X) *ᵥ v) := by rw [mulVec_mulVec]
        _ = 0 := by rw [h, dotProduct_zero]
    have hsum : ∑ n : Fin N, ((X *ᵥ v) n) ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    ext n
    have hn := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum n
      (Finset.mem_univ n)
    exact sq_eq_zero_iff.mp hn
  · intro h
    rw [← mulVec_mulVec, h, mulVec_zero]

/-- Injectivity of `X.mulVec` is equivalent to invertibility of the Gram matrix `Xᵀ * X`. -/
theorem mulVec_injective_iff_isUnit_gram {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    Function.Injective X.mulVec ↔ IsUnit (Xᵀ * X) := by
  constructor
  · intro hinj
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Xᵀ * X)).mpr hdet
    have hXv : X *ᵥ v = 0 := (gram_mulVec_eq_zero_iff X v).mp hv_zero
    have h0 : X *ᵥ v = X *ᵥ 0 := by rw [hXv, mulVec_zero]
    exact hv_ne (hinj h0)
  · intro hG u v huv
    have hdet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mp hG
    have h1 : (Xᵀ * X) *ᵥ u = (Xᵀ * X) *ᵥ v := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, huv]
    have h2 := congrArg ((Xᵀ * X)⁻¹ *ᵥ ·) h1
    simpa [mulVec_mulVec, nonsing_inv_mul (Xᵀ * X) hdet] using h2

/-- Well-posedness of `(X, y, wStar)` is equivalent to consistency `X *ᵥ wStar = y` together with
invertibility of the Gram matrix `Xᵀ * X`. -/
theorem isWellPosed_iff_isUnit_gram {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (wStar : Fin d → ℝ) :
    IsWellPosed X y wStar ↔ X *ᵥ wStar = y ∧ IsUnit (Xᵀ * X) := by
  rw [← mulVec_injective_iff_isUnit_gram]
  constructor
  · rintro ⟨hy, huniq⟩
    refine ⟨hy, fun u v huv ↦ ?_⟩
    have h1 : X *ᵥ (wStar + (u - v)) = y := by
      rw [mulVec_add, mulVec_sub, huv, sub_self, add_zero, hy]
    have h2 := huniq (wStar + (u - v)) h1
    have h3 : u - v = 0 := by
      ext i
      have hi := congrFun h2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
      linarith
    exact sub_eq_zero.mp h3
  · rintro ⟨hy, hinj⟩
    exact ⟨hy, fun w hw ↦ hinj (hw.trans hy.symm)⟩

/-- For a well-posed consistent system, `wStar` equals the closed-form normal solution and is the
unique global minimizer of `sse X y`. -/
theorem IsWellPosed.eq_normalClosedForm {N d : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {y : Fin N → ℝ} {wStar : Fin d → ℝ} (hwp : IsWellPosed X y wStar) :
    wStar = normalClosedForm X y := by
  have ⟨hy, hG⟩ := (isWellPosed_iff_isUnit_gram X y wStar).mp hwp
  have hmin : ∀ w, sse X y wStar ≤ sse X y w := by
    intro w
    rw [(sse_eq_zero_iff X y wStar).mpr hy]
    exact sse_nonneg X y w
  exact (normalClosedForm_isUniqueMin X y hG).2 wStar hmin

/-- On a consistent system `y = X *ᵥ wStar`, `sse X y w` equals the Gram quadratic form
`(w - wStar) ⬝ᵥ ((Xᵀ * X) *ᵥ (w - wStar))`. -/
theorem sse_eq_gram_quad_of_consistent {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {y : Fin N → ℝ} {wStar : Fin d → ℝ} (hy : X *ᵥ wStar = y) (w : Fin d → ℝ) :
    sse X y w = (w - wStar) ⬝ᵥ ((Xᵀ * X) *ᵥ (w - wStar)) := by
  have h1 : (w - wStar) ⬝ᵥ ((Xᵀ * X) *ᵥ (w - wStar)) =
      (X *ᵥ (w - wStar)) ⬝ᵥ (X *ᵥ (w - wStar)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [h1, ← hy]
  unfold sse
  simp only [dotProduct, mulVec_sub, Pi.sub_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- When `y = X *ᵥ wStar` and the Gram matrix `Xᵀ * X` is diagonal (orthogonal columns),
the SSE separates exactly into a coordinatewise weighted sum of squares. -/
theorem sse_eq_sum_diag_sq_of_diag_gram {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {y : Fin N → ℝ} {wStar : Fin d → ℝ} (hy : X *ᵥ wStar = y)
    (hdiag : ∀ i j : Fin d, i ≠ j → (Xᵀ * X) i j = 0) (w : Fin d → ℝ) :
    sse X y w = ∑ i : Fin d, (Xᵀ * X) i i * (w i - wStar i) ^ 2 := by
  rw [sse_eq_gram_quad_of_consistent X hy w]
  simp only [dotProduct, mulVec_apply, Pi.sub_apply, Matrix.row_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ∑ j : Fin d, (Xᵀ * X) i j * (w j - wStar j) =
      (Xᵀ * X) i i * (w i - wStar i) := by
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hdiag i j hji.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hrow]
  ring

end Papers.arxiv_2505_02788
