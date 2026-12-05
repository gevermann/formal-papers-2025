module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoyou Wang, Yihua Tan, Shiqi Liu,
   "Discrete Differential Principle for Continuous Smooth Function Representation",
   arXiv:2507.09480 (v1), https://arxiv.org/abs/2507.09480. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.09480/README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-!
# Vandermonde Inverse Formula, Entrywise Bounds, and Discrete Differential Operator Carriers

This module formalizes the core univariate discrete differential operator definitions, the
explicit inverse Vandermonde matrix formula in terms of punctured elementary symmetric
polynomials, the entrywise upper bound on the inverse Vandermonde matrix under minimum spacing
and radius constraints, the node-packing inequality $(N : \mathbb{R}) \le 2 K$, and the
symmetric equidistant sampling grid with its closed-form superfactorial Vandermonde determinant
from Wang, Tan, and Liu, *Discrete Differential Principle for Continuous Smooth Function
Representation* (`arXiv:2507.09480v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2507.09480».taylorCoeff`: the $n$-th Taylor coefficient
  $a_n = f^{(n)}(x_0) / n!$ of $f$ at $x_0$, bridged to Mathlib's `taylorCoeffWithin`.
* `Papers.«arxiv-2507.09480».monomialVec`: the monomial basis vector
  $(1, h, h^2, \dots, h^N) \in \mathbb{R}^{N+1}$.
* `Papers.«arxiv-2507.09480».truncatedTaylor`: the degree-$N$ Taylor polynomial
  $f_N(x) = \sum_{n=0}^N a_n (x - x_0)^n$, bridged to Mathlib's `taylorWithinEval`.
* `Papers.«arxiv-2507.09480».taylorRemainder`: the Taylor remainder
  $R_N(x) = f(x) - f_N(x)$.
* `Papers.«arxiv-2507.09480».vandermondeMatrix`: the shifted Vandermonde matrix
  $(W_N)_{j,n} = (x_j - x_0)^n$ on $N + 1$ sample nodes.
* `Papers.«arxiv-2507.09480».estimatedTaylorCoeff`: the estimated Taylor coefficient vector
  $a^e = W_N^{-1} (f(x_j))_{j=0}^N$.
* `Papers.«arxiv-2507.09480».estimatedDeriv`: the estimated $i$-th derivative
  ${f^{(i)}(x_0)}^e = i! \, a^e_i$.
* `Papers.«arxiv-2507.09480».estimatedFuncRepr`: the local function representation
  $f_N^e(y) = (1, y - x_0, \dots, (y - x_0)^N) a^e$.
* `Papers.«arxiv-2507.09480».estimatedTaylorCoeff_eq_add_inv_mulVec_remainder`: exact residual
  decomposition $a^e = a + W_N^{-1} R_N(x)$.
* `Papers.«arxiv-2507.09480».puncturedEsymm`: the $m$-th elementary symmetric polynomial
  $e_m(\{y_0, \dots, y_N\} \setminus \{y_j\})$ omitting the $j$-th node.
* `Papers.«arxiv-2507.09480».vandermonde_inv_apply` and
  `Papers.«arxiv-2507.09480».vandermondeMatrix_inv_apply`: explicit closed-form formula for the
  entries of $(W_N)^{-1}$.
* `Papers.«arxiv-2507.09480».abs_vandermonde_inv_apply_le` and
  `Papers.«arxiv-2507.09480».abs_vandermondeMatrix_inv_apply_le`: entrywise upper bound
  $|(W_N)^{-1}_{i,j}| \le \binom{N}{N-i} K^{N-i} h^{-i}$.
* `Papers.«arxiv-2507.09480».natCast_le_two_mul_of_pairwise_dist_ge`: any $N + 1$ nodes with
  pairwise spacing $\ge h > 0$ inside $[x_0 - K h, x_0 + K h]$ satisfy $N \le 2 K$.
* `Papers.«arxiv-2507.09480».equidistantNodes` and
  `Papers.«arxiv-2507.09480».det_vandermondeMatrix_equidistantNodes`: symmetric equidistant
  grid achieving $K = N / 2$ with determinant $h^{N(N+1)/2} \prod_{k=1}^N k!$.

## Source correspondence

* Section 2, Equations (1)–(7) (`sn-article.tex`, lines 264–341): univariate Taylor truncation,
  Vandermonde system, estimated Taylor coefficients, derivative estimator, and local function
  representation.
* Section 2.1 & Appendix C, Equations (9)–(12) and (29)–(33) (`sn-article.tex`, lines 789–835,
  1506–1636): punctured elementary symmetric functions, explicit Vandermonde inverse formula,
  residual decomposition, and entrywise inverse Vandermonde bound.
* Section 2.1 & Appendix B.3 (`sn-article.tex`, lines 882, 978, 1460–1468): equidistant sampling
  grid ($2K = N$) and Vandermonde determinant scaling.
-/

@[expose] public section

namespace Papers.arxiv_2507_09480

open scoped BigOperators Matrix Polynomial

/-! ### Univariate Taylor Coefficients, Truncated Series, and Vandermonde Operator -/

/-- The $n$-th Taylor coefficient $a_n = \frac{f^{(n)}(x_0)}{n!}$ of a univariate function
$f : \mathbb{R} \to \mathbb{R}$ centered at $x_0$. -/
noncomputable def taylorCoeff (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n f x₀ / (n.factorial : ℝ)

theorem taylorCoeff_def (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    taylorCoeff f x₀ n = iteratedDeriv n f x₀ / (n.factorial : ℝ) := rfl

@[simp, grind =]
theorem taylorCoeff_zero (f : ℝ → ℝ) (x₀ : ℝ) :
    taylorCoeff f x₀ 0 = f x₀ := by
  simp [taylorCoeff]

@[simp, grind =]
theorem taylorCoeff_one (f : ℝ → ℝ) (x₀ : ℝ) :
    taylorCoeff f x₀ 1 = deriv f x₀ := by
  simp [taylorCoeff]

@[simp]
theorem factorial_mul_taylorCoeff (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    (n.factorial : ℝ) * taylorCoeff f x₀ n = iteratedDeriv n f x₀ := by
  rw [taylorCoeff, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

@[simp]
theorem taylorCoeff_mul_factorial (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    taylorCoeff f x₀ n * (n.factorial : ℝ) = iteratedDeriv n f x₀ := by
  rw [mul_comm, factorial_mul_taylorCoeff]

/-- The paper's Taylor coefficient $a_n$ agrees with Mathlib's `taylorCoeffWithin` on
`Set.univ`. -/
theorem taylorCoeff_eq_taylorCoeffWithin (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    taylorCoeff f x₀ n = taylorCoeffWithin f n Set.univ x₀ := by
  rw [taylorCoeff, taylorCoeffWithin, iteratedDerivWithin_univ, smul_eq_mul, div_eq_inv_mul]

/-- The monomial basis vector $(1, h, h^2, \dots, h^N) \in \mathbb{R}^{N+1}$ evaluated at a
displacement $h = x - x_0$. -/
def monomialVec (N : ℕ) (h : ℝ) : Fin (N + 1) → ℝ :=
  fun n ↦ h ^ n.1

theorem monomialVec_def (N : ℕ) (h : ℝ) :
    monomialVec N h = fun n ↦ h ^ n.1 := rfl

@[simp, grind =]
theorem monomialVec_apply (N : ℕ) (h : ℝ) (n : Fin (N + 1)) :
    monomialVec N h n = h ^ n.1 := rfl

theorem monomialVec_zero (N : ℕ) (h : ℝ) :
    monomialVec N h 0 = 1 := by
  simp

theorem monomialVec_zero_displacement (N : ℕ) :
    monomialVec N 0 = Pi.single 0 1 := by
  ext ⟨k, hk⟩
  rcases k with _ | k
  · simp
  · simp

/-- The degree-$N$ truncated Taylor polynomial
$f_N(x) = \sum_{n=0}^N a_n (x - x_0)^n$ of $f$ centered at $x_0$. -/
noncomputable def truncatedTaylor (f : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n : Fin (N + 1), taylorCoeff f x₀ n.1 * (x - x₀) ^ n.1

theorem truncatedTaylor_def (f : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) (x : ℝ) :
    truncatedTaylor f x₀ N x = ∑ n : Fin (N + 1), taylorCoeff f x₀ n.1 * (x - x₀) ^ n.1 := rfl

/-- Dot-product representation $f_N(x) = (1, x - x_0, \dots, (x - x_0)^N) \cdot a$ of the
truncated Taylor series. -/
theorem truncatedTaylor_eq_dotProduct (f : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) (x : ℝ) :
    truncatedTaylor f x₀ N x =
      monomialVec N (x - x₀) ⬝ᵥ fun n : Fin (N + 1) ↦ taylorCoeff f x₀ n.1 := by
  simp only [truncatedTaylor, dotProduct, monomialVec_apply, mul_comm]

/-- The paper's truncated Taylor polynomial $f_N(x)$ agrees with Mathlib's `taylorWithinEval`
on `Set.univ`. -/
theorem truncatedTaylor_eq_taylorWithinEval (f : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) (x : ℝ) :
    truncatedTaylor f x₀ N x = taylorWithinEval f N Set.univ x₀ x := by
  rw [truncatedTaylor, taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDerivWithin_univ, taylorCoeff, smul_eq_mul]
  ring

@[simp]
theorem truncatedTaylor_self (f : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) :
    truncatedTaylor f x₀ N x₀ = f x₀ := by
  rw [truncatedTaylor_eq_taylorWithinEval, taylorWithinEval_self]

/-- The degree-$N$ Taylor remainder $R_N(x) = f(x) - f_N(x)$ of $f$ centered at $x_0$. -/
noncomputable def taylorRemainder (f : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  f x - truncatedTaylor f x₀ N x

theorem taylorRemainder_def (f : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) (x : ℝ) :
    taylorRemainder f x₀ N x = f x - truncatedTaylor f x₀ N x := rfl

/-- Decomposition $f(x) = f_N(x) + R_N(x)$ into the degree-$N$ truncated Taylor polynomial
and remainder. -/
theorem eq_truncatedTaylor_add_taylorRemainder (f : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) (x : ℝ) :
    f x = truncatedTaylor f x₀ N x + taylorRemainder f x₀ N x := by
  simp [taylorRemainder]

@[simp]
theorem taylorRemainder_self (f : ℝ → ℝ) (x₀ : ℝ) (N : ℕ) :
    taylorRemainder f x₀ N x₀ = 0 := by
  simp [taylorRemainder]

/-- The $(N+1) \times (N+1)$ shifted Vandermonde matrix $W_N$ with entries
$(W_N)_{j,n} = (x_j - x_0)^n$ associated with sample nodes $x_0, \dots, x_N$ and center $x_0$. -/
def vandermondeMatrix (x₀ : ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.vandermonde (fun j ↦ x j - x₀)

theorem vandermondeMatrix_def (x₀ : ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) :
    vandermondeMatrix x₀ x = Matrix.vandermonde (fun j ↦ x j - x₀) := rfl

@[simp, grind =]
theorem vandermondeMatrix_apply (x₀ : ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ)
    (j n : Fin (N + 1)) :
    vandermondeMatrix x₀ x j n = (x j - x₀) ^ n.1 := rfl

@[simp]
theorem vandermondeMatrix_zero {N : ℕ} (x : Fin (N + 1) → ℝ) :
    vandermondeMatrix 0 x = Matrix.vandermonde x := by
  ext j n
  simp

/-- Matrix-vector evaluation of the truncated Taylor polynomial across all sample nodes:
$W_N a = (f_N(x_0), \dots, f_N(x_N))^T$. -/
theorem vandermondeMatrix_mulVec_taylorCoeff (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) :
    vandermondeMatrix x₀ x *ᵥ (fun n : Fin (N + 1) ↦ taylorCoeff f x₀ n.1) =
      fun j ↦ truncatedTaylor f x₀ N (x j) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, vandermondeMatrix_apply, truncatedTaylor, mul_comm]

/-- Translation invariance of the Vandermonde determinant: shifting all nodes by $-x_0$ leaves
$\det(W_N)$ unchanged. -/
@[simp]
theorem det_vandermondeMatrix (x₀ : ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) :
    (vandermondeMatrix x₀ x).det = (Matrix.vandermonde x).det :=
  Matrix.det_vandermonde_sub x x₀

theorem det_vandermondeMatrix_ne_zero (x₀ : ℝ) {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Function.Injective x) :
    (vandermondeMatrix x₀ x).det ≠ 0 := by
  rw [det_vandermondeMatrix]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hx

theorem isUnit_vandermondeMatrix (x₀ : ℝ) {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Function.Injective x) :
    IsUnit (vandermondeMatrix x₀ x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_vandermondeMatrix_ne_zero x₀ hx

/-- The vector of estimated Taylor coefficients $a^e = W_N^{-1} (f(x_j))_{j=0}^N$. -/
noncomputable def estimatedTaylorCoeff (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  (vandermondeMatrix x₀ x)⁻¹ *ᵥ (f ∘ x)

theorem estimatedTaylorCoeff_def (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) :
    estimatedTaylorCoeff f x₀ x = (vandermondeMatrix x₀ x)⁻¹ *ᵥ (f ∘ x) := rfl

/-- The estimated $i$-th derivative ${f^{(i)}(x_0)}^e = i! \, a^e_i$ at $x_0$. -/
noncomputable def estimatedDeriv (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  (i.1.factorial : ℝ) * estimatedTaylorCoeff f x₀ x i

theorem estimatedDeriv_def (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    estimatedDeriv f x₀ x i = (i.1.factorial : ℝ) * estimatedTaylorCoeff f x₀ x i := rfl

/-- The local smooth function representation
$f_N^e(y) = (1, y - x_0, \dots, (y - x_0)^N) a^e$ constructed from the estimated Taylor
coefficients. -/
noncomputable def estimatedFuncRepr (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  monomialVec N (y - x₀) ⬝ᵥ estimatedTaylorCoeff f x₀ x

theorem estimatedFuncRepr_def (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) (y : ℝ) :
    estimatedFuncRepr f x₀ x y = monomialVec N (y - x₀) ⬝ᵥ estimatedTaylorCoeff f x₀ x := rfl

theorem estimatedFuncRepr_eq_sum (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) (y : ℝ) :
    estimatedFuncRepr f x₀ x y =
      ∑ i : Fin (N + 1), estimatedTaylorCoeff f x₀ x i * (y - x₀) ^ i.1 := by
  simp only [estimatedFuncRepr, dotProduct, monomialVec_apply, mul_comm]

/-- Residual decomposition for the estimated Taylor coefficients: when the sample nodes $x$
are distinct, $a^e = a + W_N^{-1} (R_N(x_j))_{j=0}^N$. -/
theorem estimatedTaylorCoeff_eq_add_inv_mulVec_remainder (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hx : Function.Injective x) :
    estimatedTaylorCoeff f x₀ x =
      (fun i : Fin (N + 1) ↦ taylorCoeff f x₀ i.1) +
        (vandermondeMatrix x₀ x)⁻¹ *ᵥ (fun j ↦ taylorRemainder f x₀ N (x j)) := by
  have hfg : (f ∘ x) = (fun j ↦ truncatedTaylor f x₀ N (x j)) +
      (fun j ↦ taylorRemainder f x₀ N (x j)) := by
    ext j
    exact eq_truncatedTaylor_add_taylorRemainder f x₀ N (x j)
  rw [estimatedTaylorCoeff, hfg, Matrix.mulVec_add, ← vandermondeMatrix_mulVec_taylorCoeff]
  have hdet : IsUnit (vandermondeMatrix x₀ x).det :=
    isUnit_iff_ne_zero.mpr (det_vandermondeMatrix_ne_zero x₀ hx)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Componentwise residual identity $a^e_i - a_i = (W_N^{-1} (R_N(x_j))_{j=0}^N)_i$. -/
theorem estimatedTaylorCoeff_sub_taylorCoeff (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hx : Function.Injective x) (i : Fin (N + 1)) :
    estimatedTaylorCoeff f x₀ x i - taylorCoeff f x₀ i.1 =
      ((vandermondeMatrix x₀ x)⁻¹ *ᵥ (fun j ↦ taylorRemainder f x₀ N (x j))) i := by
  have h := congr_fun (estimatedTaylorCoeff_eq_add_inv_mulVec_remainder f x₀ hx) i
  simp only [Pi.add_apply] at h
  linarith

/-- Derivative estimation error in terms of the Taylor coefficient estimation error:
${f^{(i)}(x_0)}^e - f^{(i)}(x_0) = i! \, (a^e_i - a_i)$. -/
theorem estimatedDeriv_sub_iteratedDeriv (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    {x : Fin (N + 1) → ℝ} (i : Fin (N + 1)) :
    estimatedDeriv f x₀ x i - iteratedDeriv i.1 f x₀ =
      (i.1.factorial : ℝ) * (estimatedTaylorCoeff f x₀ x i - taylorCoeff f x₀ i.1) := by
  rw [estimatedDeriv, ← factorial_mul_taylorCoeff f x₀ i.1, mul_sub]

/-! ### Punctured Elementary Symmetric Polynomials and Explicit Vandermonde Inverse Formula -/

/-- The $m$-th elementary symmetric polynomial
$e_m(\{y_0, \dots, y_N\} \setminus \{y_j\})$ in the $N$ variables obtained by omitting $y_j$. -/
def puncturedEsymm {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (m : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ.erase j).powersetCard m, ∏ r ∈ S, y r

theorem puncturedEsymm_def {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (m : ℕ) :
    puncturedEsymm y j m = ∑ S ∈ (Finset.univ.erase j).powersetCard m, ∏ r ∈ S, y r := rfl

@[simp, grind =]
theorem puncturedEsymm_zero {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    puncturedEsymm y j 0 = 1 := by
  simp [puncturedEsymm]

theorem puncturedEsymm_eq_zero_of_gt {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1))
    {m : ℕ} (hm : N < m) :
    puncturedEsymm y j m = 0 := by
  rw [puncturedEsymm, Finset.powersetCard_eq_empty.mpr, Finset.sum_empty]
  simp [hm]

/-- Vieta's formula for the coefficients of the punctured nodal polynomial
$\prod_{m \ne j} (X - y_m)$. -/
theorem coeff_prod_X_sub_C_erase {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1))
    {k : ℕ} (hk : k ≤ N) :
    (∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y m))).coeff k =
      (-1 : ℝ) ^ (N - k) * puncturedEsymm y j (N - k) := by
  have hcard : (Finset.univ.erase j).card = N := by simp
  have hrew : (∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y m))) =
      ∏ m ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (-y m)) := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [map_neg, sub_eq_add_neg]
  rw [hrew, Finset.prod_X_add_C_coeff (Finset.univ.erase j) (fun m ↦ -y m) (by omega), hcard,
    puncturedEsymm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hScard : S.card = N - k := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_neg, hScard]

/-- Expansion of the punctured nodal polynomial $\prod_{m \ne j} (X - y_m)$ in the monomial
basis with signed punctured elementary symmetric polynomial coefficients. -/
theorem prod_X_sub_C_erase_eq_sum_puncturedEsymm {N : ℕ} (y : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) :
    (∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y m))) =
      ∑ i : Fin (N + 1),
        Polynomial.C ((-1 : ℝ) ^ (N - i.1) * puncturedEsymm y j (N - i.1)) *
          Polynomial.X ^ i.1 := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < N + 1
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (N + 1))]
    · simp [coeff_prod_X_sub_C_erase y j (Nat.lt_succ_iff.mp hk)]
    · intro i _ hik
      exact ite_eq_right_iff.mpr fun hval ↦ False.elim (hik (Fin.ext hval.symm))
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · have hdeg : (∏ m ∈ Finset.univ.erase j,
        (Polynomial.X - Polynomial.C (y m))).natDegree ≤ N := by
      calc (∏ m ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y m))).natDegree
          ≤ ∑ m ∈ Finset.univ.erase j,
              (Polynomial.X - Polynomial.C (y m)).natDegree :=
            Polynomial.natDegree_prod_le (Finset.univ.erase j)
              (fun m ↦ Polynomial.X - Polynomial.C (y m))
        _ = N := by simp
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
    intro i _
    exact ite_eq_right_iff.mpr fun hval ↦ False.elim (by omega)

/-- Evaluating the monomial expansion of the punctured nodal polynomial at $z \in \mathbb{R}$. -/
theorem sum_puncturedEsymm_mul_pow_eq_prod_sub_erase {N : ℕ} (y : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) (z : ℝ) :
    (∑ i : Fin (N + 1),
      ((-1 : ℝ) ^ (N - i.1) * puncturedEsymm y j (N - i.1)) * z ^ i.1) =
        ∏ m ∈ Finset.univ.erase j, (z - y m) := by
  have h := congr_arg (Polynomial.evalRingHom z)
    (prod_X_sub_C_erase_eq_sum_puncturedEsymm y j).symm
  simp only [map_sum, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub] at h
  exact h

private theorem prod_sub_erase_ne_zero {N : ℕ} {y : Fin (N + 1) → ℝ}
    (hy : Function.Injective y) (j : Fin (N + 1)) :
    (∏ m ∈ Finset.univ.erase j, (y j - y m)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro m hm
  exact sub_ne_zero.mpr (hy.ne (Finset.ne_of_mem_erase hm).symm)

/-- Explicit formula for the $(i, j)$-th entry of the inverse Vandermonde matrix:
$((W_N)^{-1})_{i, j} = \frac{(-1)^{N-i} e_{N-i}(\{y_0, \dots, y_N\} \setminus \{y_j\})}
{\prod_{m \ne j} (y_j - y_m)}$. -/
theorem vandermonde_inv_apply {N : ℕ} {y : Fin (N + 1) → ℝ}
    (hy : Function.Injective y) (i j : Fin (N + 1)) :
    (Matrix.vandermonde y)⁻¹ i j =
      (-1 : ℝ) ^ (N - i.1) * puncturedEsymm y j (N - i.1) /
        ∏ m ∈ Finset.univ.erase j, (y j - y m) := by
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.of fun r s ↦
      (-1 : ℝ) ^ (N - r.1) * puncturedEsymm y s (N - r.1) /
        ∏ m ∈ Finset.univ.erase s, (y s - y m)
  suffices hinv : (Matrix.vandermonde y)⁻¹ = M by
    exact congr_fun (congr_fun hinv i) j
  refine Matrix.inv_eq_right_inv ?_
  ext k s
  simp only [Matrix.mul_apply, Matrix.vandermonde_apply, M, Matrix.of_apply, Matrix.one_apply]
  have hsum : (∑ r : Fin (N + 1), y k ^ r.1 *
      ((-1 : ℝ) ^ (N - r.1) * puncturedEsymm y s (N - r.1) /
        ∏ m ∈ Finset.univ.erase s, (y s - y m))) =
      (∑ r : Fin (N + 1),
        ((-1 : ℝ) ^ (N - r.1) * puncturedEsymm y s (N - r.1)) * y k ^ r.1) /
        ∏ m ∈ Finset.univ.erase s, (y s - y m) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hsum, sum_puncturedEsymm_mul_pow_eq_prod_sub_erase]
  split_ifs with hks
  · subst hks
    exact div_self (prod_sub_erase_ne_zero hy k)
  · rw [Finset.prod_eq_zero (i := k), zero_div]
    · exact Finset.mem_erase.mpr ⟨hks, Finset.mem_univ k⟩
    · exact sub_self (y k)

/-- Explicit formula for the $(i, j)$-th entry of the inverse shifted Vandermonde matrix
$(W_N)^{-1}$ centered at $x_0$. -/
theorem vandermondeMatrix_inv_apply (x₀ : ℝ) {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Function.Injective x) (i j : Fin (N + 1)) :
    (vandermondeMatrix x₀ x)⁻¹ i j =
      (-1 : ℝ) ^ (N - i.1) * puncturedEsymm (fun r ↦ x r - x₀) j (N - i.1) /
        ∏ m ∈ Finset.univ.erase j, (x j - x m) := by
  have hy : Function.Injective (fun r ↦ x r - x₀) :=
    fun r s hrs ↦ hx (sub_left_injective hrs)
  rw [vandermondeMatrix, vandermonde_inv_apply hy i j]
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  ring

/-! ### Entrywise Upper Bound on the Inverse Vandermonde Matrix -/

/-- If all nodes other than $y_j$ have absolute value at most $B \ge 0$, then the $m$-th
punctured elementary symmetric polynomial is bounded by $\binom{N}{m} B^m$. -/
theorem abs_puncturedEsymm_le {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (m : ℕ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ r ∈ Finset.univ.erase j, |y r| ≤ B) :
    |puncturedEsymm y j m| ≤ (Nat.choose N m : ℝ) * B ^ m := by
  calc |puncturedEsymm y j m|
      = |∑ S ∈ (Finset.univ.erase j).powersetCard m, ∏ r ∈ S, y r| := rfl
    _ ≤ ∑ S ∈ (Finset.univ.erase j).powersetCard m, |∏ r ∈ S, y r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ (Finset.univ.erase j).powersetCard m, B ^ m := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        rw [Finset.mem_powersetCard] at hS
        calc |∏ r ∈ S, y r|
            = ∏ r ∈ S, |y r| := Finset.abs_prod S y
          _ ≤ ∏ _r ∈ S, |B| :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
                (fun r hr ↦ (hB r (hS.1 hr)).trans (le_abs_self B))
          _ = B ^ m := by rw [Finset.prod_const, hS.2, abs_of_nonneg hB0]
    _ = (Nat.choose N m : ℝ) * B ^ m := by
        simp [Finset.card_powersetCard]

/-- If distinct nodes are separated by at least $h \ge 0$, then the denominator product
$\prod_{m \ne j} |y_j - y_m|$ is at least $h^N$. -/
theorem pow_le_abs_prod_sub_erase {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1))
    {h : ℝ} (hh : 0 ≤ h) (hdist : ∀ r s, r ≠ s → h ≤ |y r - y s|) :
    h ^ N ≤ |∏ m ∈ Finset.univ.erase j, (y j - y m)| := by
  have hcard : (Finset.univ.erase j).card = N := by simp
  calc h ^ N
      = ∏ _m ∈ Finset.univ.erase j, h := by rw [Finset.prod_const, hcard]
    _ ≤ ∏ m ∈ Finset.univ.erase j, |y j - y m| :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hh) fun m hm ↦
          hdist j m (Finset.ne_of_mem_erase hm).symm
    _ = |∏ m ∈ Finset.univ.erase j, (y j - y m)| := (Finset.abs_prod _ _).symm

/-- Pairwise spacing $\ge h > 0$ implies that the sample nodes are injective. -/
theorem injective_of_pairwise_dist_ge {N : ℕ} {y : Fin (N + 1) → ℝ} {h : ℝ}
    (hh : 0 < h) (hdist : ∀ r s, r ≠ s → h ≤ |y r - y s|) :
    Function.Injective y := by
  intro r s hrs
  by_contra hne
  have hd := hdist r s hne
  simp [hrs] at hd
  linarith

/-- Algebraic simplification of the entrywise Vandermonde inverse upper bound:
$\frac{\binom{N}{N-i} (K h)^{N-i}}{h^N} = \binom{N}{N-i} K^{N-i} h^{-i}$. -/
theorem vandermonde_inv_bound_eq {N : ℕ} (K h : ℝ) (hh : h ≠ 0) (i : Fin (N + 1)) :
    (Nat.choose N (N - i.1) : ℝ) * (K * h) ^ (N - i.1) / h ^ N =
      (Nat.choose N (N - i.1) : ℝ) * K ^ (N - i.1) * (h ^ i.1)⁻¹ := by
  have hN : N - i.1 + i.1 = N := Nat.sub_add_cancel (Fin.is_le i)
  have hpow : h ^ N = h ^ (N - i.1) * h ^ i.1 := by
    rw [← pow_add, hN]
  have hne : h ^ (N - i.1) ≠ 0 := pow_ne_zero _ hh
  rw [mul_pow, hpow, div_eq_mul_inv, mul_inv]
  calc (Nat.choose N (N - i.1) : ℝ) * (K ^ (N - i.1) * h ^ (N - i.1)) *
        ((h ^ (N - i.1))⁻¹ * (h ^ i.1)⁻¹)
      = (Nat.choose N (N - i.1) : ℝ) * K ^ (N - i.1) *
          (h ^ (N - i.1) * (h ^ (N - i.1))⁻¹) * (h ^ i.1)⁻¹ := by ring
    _ = (Nat.choose N (N - i.1) : ℝ) * K ^ (N - i.1) * (h ^ i.1)⁻¹ := by
        rw [mul_inv_cancel₀ hne, mul_one]

/-- Unsimplified entrywise bound on the inverse Vandermonde matrix:
$|(W_N)^{-1}_{i,j}| \le \frac{\binom{N}{N-i} (K h)^{N-i}}{h^N}$. -/
theorem abs_vandermonde_inv_apply_le_div {N : ℕ} {y : Fin (N + 1) → ℝ} {h K : ℝ}
    (hh : 0 < h) (hK : 0 ≤ K)
    (hdist : ∀ r s, r ≠ s → h ≤ |y r - y s|)
    (hbnd : ∀ r, |y r| ≤ K * h) (i j : Fin (N + 1)) :
    |(Matrix.vandermonde y)⁻¹ i j| ≤
      (Nat.choose N (N - i.1) : ℝ) * (K * h) ^ (N - i.1) / h ^ N := by
  have hy : Function.Injective y := injective_of_pairwise_dist_ge hh hdist
  rw [vandermonde_inv_apply hy i j, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hnum : |puncturedEsymm y j (N - i.1)| ≤
      (Nat.choose N (N - i.1) : ℝ) * (K * h) ^ (N - i.1) :=
    abs_puncturedEsymm_le y j (N - i.1) (mul_nonneg hK hh.le) (fun r _ ↦ hbnd r)
  have hden : h ^ N ≤ |∏ m ∈ Finset.univ.erase j, (y j - y m)| :=
    pow_le_abs_prod_sub_erase y j hh.le hdist
  exact div_le_div₀ (by positivity) hnum (pow_pos hh N) hden

/-- Entrywise upper bound on the inverse Vandermonde matrix:
$|(W_N)^{-1}_{i,j}| \le \binom{N}{N-i} K^{N-i} h^{-i}$. -/
theorem abs_vandermonde_inv_apply_le {N : ℕ} {y : Fin (N + 1) → ℝ} {h K : ℝ}
    (hh : 0 < h) (hK : 0 ≤ K)
    (hdist : ∀ r s, r ≠ s → h ≤ |y r - y s|)
    (hbnd : ∀ r, |y r| ≤ K * h) (i j : Fin (N + 1)) :
    |(Matrix.vandermonde y)⁻¹ i j| ≤
      (Nat.choose N (N - i.1) : ℝ) * K ^ (N - i.1) * (h ^ i.1)⁻¹ := by
  rw [← vandermonde_inv_bound_eq K h hh.ne' i]
  exact abs_vandermonde_inv_apply_le_div hh hK hdist hbnd i j

/-- Entrywise upper bound on the inverse Vandermonde matrix using $\binom{N}{i} = \binom{N}{N-i}$:
$|(W_N)^{-1}_{i,j}| \le \binom{N}{i} K^{N-i} h^{-i}$. -/
theorem abs_vandermonde_inv_apply_le_choose {N : ℕ} {y : Fin (N + 1) → ℝ} {h K : ℝ}
    (hh : 0 < h) (hK : 0 ≤ K)
    (hdist : ∀ r s, r ≠ s → h ≤ |y r - y s|)
    (hbnd : ∀ r, |y r| ≤ K * h) (i j : Fin (N + 1)) :
    |(Matrix.vandermonde y)⁻¹ i j| ≤
      (Nat.choose N i.1 : ℝ) * K ^ (N - i.1) * (h ^ i.1)⁻¹ := by
  rw [← Nat.choose_symm (Fin.is_le i)]
  exact abs_vandermonde_inv_apply_le hh hK hdist hbnd i j

/-- Unsimplified entrywise bound on the inverse shifted Vandermonde matrix centered at $x_0$:
$|(W_N)^{-1}_{i,j}| \le \frac{\binom{N}{N-i} (K h)^{N-i}}{h^N}$. -/
theorem abs_vandermondeMatrix_inv_apply_le_div (x₀ : ℝ) {N : ℕ} {x : Fin (N + 1) → ℝ}
    {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h) (i j : Fin (N + 1)) :
    |(vandermondeMatrix x₀ x)⁻¹ i j| ≤
      (Nat.choose N (N - i.1) : ℝ) * (K * h) ^ (N - i.1) / h ^ N := by
  refine abs_vandermonde_inv_apply_le_div hh hK (fun r s hrs ↦ ?_) hbnd i j
  simpa only [sub_sub_sub_cancel_right] using hdist r s hrs

/-- Entrywise upper bound on the inverse shifted Vandermonde matrix centered at $x_0$:
$|(W_N)^{-1}_{i,j}| \le \binom{N}{N-i} K^{N-i} h^{-i}$. -/
theorem abs_vandermondeMatrix_inv_apply_le (x₀ : ℝ) {N : ℕ} {x : Fin (N + 1) → ℝ}
    {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h) (i j : Fin (N + 1)) :
    |(vandermondeMatrix x₀ x)⁻¹ i j| ≤
      (Nat.choose N (N - i.1) : ℝ) * K ^ (N - i.1) * (h ^ i.1)⁻¹ := by
  rw [← vandermonde_inv_bound_eq K h hh.ne' i]
  exact abs_vandermondeMatrix_inv_apply_le_div x₀ hh hK hdist hbnd i j

/-- Entrywise upper bound on the inverse shifted Vandermonde matrix centered at $x_0$ with
$\binom{N}{i}$: $|(W_N)^{-1}_{i,j}| \le \binom{N}{i} K^{N-i} h^{-i}$. -/
theorem abs_vandermondeMatrix_inv_apply_le_choose (x₀ : ℝ) {N : ℕ} {x : Fin (N + 1) → ℝ}
    {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h) (i j : Fin (N + 1)) :
    |(vandermondeMatrix x₀ x)⁻¹ i j| ≤
      (Nat.choose N i.1 : ℝ) * K ^ (N - i.1) * (h ^ i.1)⁻¹ := by
  rw [← Nat.choose_symm (Fin.is_le i)]
  exact abs_vandermondeMatrix_inv_apply_le x₀ hh hK hdist hbnd i j

/-! ### Node-Packing Inequality and Equidistant Sampling Grid -/

private theorem min'_add_card_mul_le_max' :
    ∀ (n : ℕ) (S : Finset ℝ) (hS : S.Nonempty) (h : ℝ),
      S.card = n + 1 →
      (∀ u ∈ S, ∀ v ∈ S, u < v → u + h ≤ v) →
      S.min' hS + (n : ℝ) * h ≤ S.max' hS
  | 0, S, hS, _, _, _ => by
      simp only [CharP.cast_eq_zero, zero_mul, add_zero]
      exact Finset.min'_le S _ (Finset.max'_mem S hS)
  | n + 1, S, hS, h, hcard, hgap => by
      let M := S.max' hS
      have hM : M ∈ S := Finset.max'_mem S hS
      let S' := S.erase M
      have hcard' : S'.card = n + 1 := by
        rw [Finset.card_erase_of_mem hM, hcard]
        rfl
      have hS' : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hgap' : ∀ u ∈ S', ∀ v ∈ S', u < v → u + h ≤ v :=
        fun u hu v hv huv ↦ hgap u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv
      have ih := min'_add_card_mul_le_max' n S' hS' h hcard' hgap'
      have hmin : S.min' hS ≤ S'.min' hS' :=
        Finset.min'_le S _ (Finset.mem_of_mem_erase (Finset.min'_mem S' hS'))
      have hM'_mem : S'.max' hS' ∈ S := Finset.mem_of_mem_erase (Finset.max'_mem S' hS')
      have hM'_ne : S'.max' hS' ≠ M := Finset.ne_of_mem_erase (Finset.max'_mem S' hS')
      have hM'_lt : S'.max' hS' < M :=
        lt_of_le_of_ne (Finset.le_max' S _ hM'_mem) hM'_ne
      have hstep : S'.max' hS' + h ≤ M := hgap _ hM'_mem M hM hM'_lt
      push_cast
      linarith

/-- Node-packing bound: if $N + 1$ points $x_0, \dots, x_N \in [x_0 - K h, x_0 + K h]$ have
pairwise distance at least $h > 0$, then $N \le 2 K$. -/
theorem natCast_le_two_mul_of_pairwise_dist_ge {x₀ h K : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hh : 0 < h)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h) :
    (N : ℝ) ≤ 2 * K := by
  have hx : Function.Injective x := injective_of_pairwise_dist_ge hh hdist
  let S : Finset ℝ := Finset.univ.image x
  have hcard : S.card = N + 1 := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hgap : ∀ u ∈ S, ∀ v ∈ S, u < v → u + h ≤ v := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
    have hrs : r ≠ s := fun h_eq ↦ huv.ne (congr_arg x h_eq)
    have hd := hdist s r hrs.symm
    rw [abs_of_pos (sub_pos.mpr huv)] at hd
    linarith
  have hspan := min'_add_card_mul_le_max' N S hS h hcard hgap
  rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨r_min, _, hr_min⟩
  rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨r_max, _, hr_max⟩
  have hmin_bnd : x₀ - K * h ≤ S.min' hS := by
    rw [← hr_min]
    linarith [(abs_le.mp (hbnd r_min)).1]
  have hmax_bnd : S.max' hS ≤ x₀ + K * h := by
    rw [← hr_max]
    linarith [(abs_le.mp (hbnd r_max)).2]
  have hNh : (N : ℝ) * h ≤ (2 * K) * h := by linarith
  exact le_of_mul_le_mul_right hNh hh

/-- Corollary of the node-packing bound: whenever $N \ge 2$ and $N + 1$ points with pairwise
spacing $\ge h > 0$ lie in $[x_0 - K h, x_0 + K h]$, one necessarily has $K \ge 1$. -/
theorem one_le_of_two_le_of_pairwise_dist_ge {x₀ h K : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hN : 2 ≤ N) (hh : 0 < h)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h) :
    1 ≤ K := by
  have h2K : (N : ℝ) ≤ 2 * K := natCast_le_two_mul_of_pairwise_dist_ge hh hdist hbnd
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- The symmetric equidistant sampling grid
$x_j = x_0 + (j - N/2) h$ for $j = 0, \dots, N$ centered at $x_0$ with step size $h$. -/
noncomputable def equidistantNodes (x₀ h : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun j ↦ x₀ + ((j.1 : ℝ) - (N : ℝ) / 2) * h

theorem equidistantNodes_def (x₀ h : ℝ) (N : ℕ) :
    equidistantNodes x₀ h N = fun j ↦ x₀ + ((j.1 : ℝ) - (N : ℝ) / 2) * h := rfl

@[simp, grind =]
theorem equidistantNodes_apply (x₀ h : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    equidistantNodes x₀ h N j = x₀ + ((j.1 : ℝ) - (N : ℝ) / 2) * h := rfl

theorem equidistantNodes_sub (x₀ h : ℝ) (N : ℕ) (r s : Fin (N + 1)) :
    equidistantNodes x₀ h N r - equidistantNodes x₀ h N s =
      ((r.1 : ℝ) - (s.1 : ℝ)) * h := by
  simp only [equidistantNodes]
  ring

theorem strictMono_equidistantNodes (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    StrictMono (equidistantNodes x₀ h N) := by
  intro r s hrs
  rw [← sub_pos, equidistantNodes_sub]
  refine mul_pos ?_ hh
  exact sub_pos.mpr (Nat.cast_lt.mpr hrs)

theorem injective_equidistantNodes (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (N : ℕ) :
    Function.Injective (equidistantNodes x₀ h N) := by
  intro r s hrs
  have hsub : equidistantNodes x₀ h N r - equidistantNodes x₀ h N s = 0 :=
    sub_eq_zero.mpr hrs
  rw [equidistantNodes_sub, mul_eq_zero, sub_eq_zero] at hsub
  rcases hsub with hr | hzero
  · exact Fin.ext (Nat.cast_injective hr)
  · exact False.elim (hh hzero)

/-- Any two distinct nodes in the equidistant grid are separated by at least $h$. -/
theorem pairwise_dist_ge_equidistantNodes (x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    ∀ r s : Fin (N + 1), r ≠ s →
      h ≤ |equidistantNodes x₀ h N r - equidistantNodes x₀ h N s| := by
  intro r s hrs
  rw [equidistantNodes_sub, abs_mul, abs_of_nonneg hh]
  have h1 : (1 : ℝ) ≤ |(r.1 : ℝ) - (s.1 : ℝ)| := by
    have hne : r.1 ≠ s.1 := Fin.val_ne_of_ne hrs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (r.1 : ℝ) + 1 ≤ (s.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have hle : (s.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  nlinarith

/-- All nodes in the symmetric equidistant grid lie within distance $(N / 2) h$ of $x_0$,
attaining the optimal packing constant $K = N / 2$ ($2 K = N$). -/
theorem abs_equidistantNodes_sub_le (x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) (N : ℕ)
    (r : Fin (N + 1)) :
    |equidistantNodes x₀ h N r - x₀| ≤ ((N : ℝ) / 2) * h := by
  have hsub : equidistantNodes x₀ h N r - x₀ = ((r.1 : ℝ) - (N : ℝ) / 2) * h := by
    simp [equidistantNodes]
  rw [hsub, abs_mul, abs_of_nonneg hh]
  refine mul_le_mul_of_nonneg_right ?_ hh
  rw [abs_le]
  have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg r.1
  have hrN : (r.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Fin.is_le r)
  constructor <;> linarith

private theorem two_mul_sum_card_Ioi_fin :
    ∀ N : ℕ, 2 * (∑ i : Fin (N + 1), (Finset.Ioi i).card) = N * (N + 1)
  | 0 => by simp
  | N + 1 => by
      have ih := two_mul_sum_card_Ioi_fin N
      rw [Fin.sum_univ_succ]
      have h0 : (Finset.Ioi (0 : Fin (N + 2))).card = N + 1 := by
        simp
      have hsucc : (∑ j : Fin (N + 1), (Finset.Ioi j.succ).card) =
          ∑ j : Fin (N + 1), (Finset.Ioi j).card := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      rw [h0, hsucc, Nat.mul_add, ih]
      ring

private theorem sum_card_Ioi_fin (N : ℕ) :
    (∑ i : Fin (N + 1), (Finset.Ioi i).card) = N * (N + 1) / 2 := by
  have h := two_mul_sum_card_Ioi_fin N
  omega

/-- Closed-form Vandermonde determinant for the symmetric equidistant sampling grid:
$\det(W_N) = h^{N(N+1)/2} \prod_{k=1}^N k!$. -/
theorem det_vandermondeMatrix_equidistantNodes (x₀ h : ℝ) (N : ℕ) :
    (vandermondeMatrix x₀ (equidistantNodes x₀ h N)).det =
      h ^ (N * (N + 1) / 2) * (N.superFactorial : ℝ) := by
  rw [det_vandermondeMatrix, Matrix.det_vandermonde]
  have hinner : ∀ i : Fin (N + 1),
      (∏ j ∈ Finset.Ioi i, (equidistantNodes x₀ h N j - equidistantNodes x₀ h N i)) =
        (∏ j ∈ Finset.Ioi i, ((j.1 : ℝ) - (i.1 : ℝ))) * h ^ (Finset.Ioi i).card := by
    intro i
    simp_rw [equidistantNodes_sub]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hinner]
  rw [Finset.prod_mul_distrib]
  have hid : (∏ i : Fin (N + 1), ∏ j ∈ Finset.Ioi i, ((j.1 : ℝ) - (i.1 : ℝ))) =
      (N.superFactorial : ℝ) := by
    rw [← Matrix.det_vandermonde (fun i : Fin (N + 1) ↦ (i.1 : ℝ)),
      Matrix.det_vandermonde_id_eq_superFactorial]
  have hpow : (∏ i : Fin (N + 1), h ^ (Finset.Ioi i).card) = h ^ (N * (N + 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]
  rw [hid, hpow, mul_comm]

end Papers.arxiv_2507_09480

