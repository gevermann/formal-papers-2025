module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Guessing
   sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly
   convex sets", arXiv:2507.18434v1, https://arxiv.org/abs/2507.18434. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Analysis.Complex.HalfPlaneStability.Basic
public import PaperLib.Analysis.PolyaSchur.Basic
public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import PaperLib.Combinatorics.Derangements.EulerianSeries
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Polynomialization and Univariate, Bivariate, and Multivariate Eulerian Sequences

Formalization of the polynomialization transform and the Pascal and Eulerian polynomial sequences
from Section 1 of Alejandro González Nevado, *Guessing sequences of eigenvectors for LMPs defining
spectrahedral relaxations of Eulerian rigidly convex sets* (`arXiv:2507.18434v1`), under standard
Lean axioms.

## Main declarations

* **Polynomialization**: `polynomialize`, `coeff_polynomialize`, `eval_polynomialize`,
  `natDegree_polynomialize_le`.
* **Pascal sequence**: `pascalRow`, `polynomialize_pascalRow`, `polynomialize_pascalRow_succ`,
  `pascalMultivariate`, `pascalMultivariate_succ`, `aeval_diag_pascalMultivariate`,
  `isHalfPlaneStable_pascalMultivariate`.
* **Univariate Eulerian sequence and extreme roots**: `eulerRow`, `eulerianUnivariate`,
  `eulerianUnivariate_succ`, `isSelfReciprocal_eulerianUnivariate`, `reverse_eulerianUnivariate`,
  `isRealHyperbolic_eulerianUnivariate`, `neg_of_eval_eulerianUnivariate_eq_zero`,
  `rightmostEulerianRoot`, `leftmostEulerianRoot`,
  `leftmostEulerianRoot_eq_inv_rightmostEulerianRoot`.
* **Bivariate homogenized Eulerian sequence**: `eulerianBivariateHom`,
  `isHomogeneous_eulerianBivariateHom`, `aeval_dehomog_eulerianBivariateHom`,
  `euler_identity_eulerianBivariateHom`, `eulerianBivariateHom_succ_raw`,
  `eulerianBivariateHom_succ`.
* **Multivariate Eulerian sequence**: `eulerianMultivariateHom`, `eulerianMultivariate`,
  `isHomogeneous_eulerianMultivariateHom`, `eval_ones_eulerianMultivariateHom`,
  `isHalfPlaneStable_eulerianMultivariateHom`, `eval_zero_eulerianMultivariate`,
  `totalDegree_eulerianMultivariate`, `degreeOf_eulerianMultivariateHom_le_one`,
  `degreeOf_eulerianMultivariate_le_one`, `aeval_bivariate_eulerianMultivariateHom`,
  `aeval_diag_eulerianMultivariate`.

## Source correspondence

* `main.tex:214–216` (Definition 1.1, Polynomialization): `polynomialize`, `coeff_polynomialize`,
  `eval_polynomialize`.
* `main.tex:232–234` (Construction 1.4, Pascal's triangle): `pascalRow`,
  `polynomialize_pascalRow`, `polynomialize_pascalRow_succ`, `pascalMultivariate`,
  `aeval_diag_pascalMultivariate`.
* `main.tex:238–248` (Construction 1.5, Euler's triangle): `eulerRow`,
  `eulerianUnivariate`, `eulerianUnivariate_succ`, `eulerianBivariateHom`,
  `euler_identity_eulerianBivariateHom`, `eulerianBivariateHom_succ`, `eulerianMultivariateHom`,
  `isHalfPlaneStable_eulerianMultivariateHom`, `eulerianMultivariate`,
  `totalDegree_eulerianMultivariate`, `aeval_diag_eulerianMultivariate`, `rightmostEulerianRoot`,
  `leftmostEulerianRoot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_18434

/-! ### Finite Sequence Polynomialization -/

section Polynomialize

/-- The finite generating polynomial $\sum_{i=0}^{n-1} s(i) X^i \in R[X]$ associated with a
finite sequence $s : \mathrm{Fin}\ n \to R$. -/
noncomputable def polynomialize {R : Type*} [Semiring R] {n : ℕ} (s : Fin n → R) : Polynomial R :=
  ∑ i : Fin n, Polynomial.C (s i) * Polynomial.X ^ (i : ℕ)

theorem polynomialize_def {R : Type*} [Semiring R] {n : ℕ} (s : Fin n → R) :
    polynomialize s = ∑ i : Fin n, Polynomial.C (s i) * Polynomial.X ^ (i : ℕ) := by rfl

@[simp]
theorem polynomialize_zero {R : Type*} [Semiring R] (s : Fin 0 → R) : polynomialize s = 0 := by
  simp [polynomialize_def]

@[simp, grind =]
theorem coeff_polynomialize {R : Type*} [Semiring R] {n : ℕ} (s : Fin n → R) (k : ℕ) :
    (polynomialize s).coeff k = if h : k < n then s ⟨k, h⟩ else 0 := by
  rw [polynomialize_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro j _ hj; exact ite_eq_right_iff.mpr fun hjk ↦ absurd (Fin.ext hjk.symm) hj
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hjk ↦ absurd (hjk ▸ j.isLt) h

private lemma eval_finset_sum_poly {R ι : Type*} [Semiring R] (T : Finset ι)
    (f : ι → Polynomial R) (x : R) : (∑ i ∈ T, f i).eval x = ∑ i ∈ T, (f i).eval x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, Finset.sum_insert ha, ih]

@[simp, grind =]
theorem eval_polynomialize {R : Type*} [Semiring R] {n : ℕ} (s : Fin n → R) (x : R) :
    (polynomialize s).eval x = ∑ i : Fin n, s i * x ^ (i : ℕ) := by
  rw [polynomialize_def, eval_finset_sum_poly]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow]

/-- Every polynomialization of a length-$n$ sequence has `natDegree` at most $n - 1$. -/
theorem natDegree_polynomialize_le {R : Type*} [Semiring R] {n : ℕ} (s : Fin n → R) :
    (polynomialize s).natDegree ≤ n - 1 := by
  rcases n with _ | m
  · simp
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
    rw [coeff_polynomialize]; split_ifs with hlt <;> [omega; rfl]

end Polynomialize

/-! ### Pascal's Triangle and the Multivariate Pascal Sequence -/

section Pascal

/-- The $i$-th row of Pascal's triangle $\binom{i}{k}$ as a real sequence on `Fin (i + 1)`. -/
def pascalRow (i : ℕ) (k : Fin (i + 1)) : ℝ := (i.choose k : ℝ)

theorem pascalRow_def (i : ℕ) : pascalRow i = fun k : Fin (i + 1) ↦ (i.choose k : ℝ) := by rfl

@[simp, grind =]
theorem pascalRow_apply (i : ℕ) (k : Fin (i + 1)) : pascalRow i k = (i.choose k : ℝ) := by rfl

/-- Polynomializing the $i$-th row of Pascal's triangle produces $(1 + X)^i$. -/
theorem polynomialize_pascalRow (i : ℕ) :
    polynomialize (pascalRow i) = (1 + Polynomial.X) ^ i := by
  rw [polynomialize_def]; simp_rw [pascalRow_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Polynomial.C (i.choose k : ℝ) * Polynomial.X ^ k),
    add_comm (1 : Polynomial ℝ) Polynomial.X, add_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- Univariate step recurrence for the polynomialized Pascal rows. -/
theorem polynomialize_pascalRow_succ (i : ℕ) :
    polynomialize (pascalRow (i + 1)) = (1 + Polynomial.X) * polynomialize (pascalRow i) := by
  rw [polynomialize_pascalRow, polynomialize_pascalRow, pow_succ']

/-- The $i$-th multivariate Pascal polynomial $\prod_{j=0}^{i-1} (1 + X_j)$ in `Fin i`
variables. -/
noncomputable def pascalMultivariate (i : ℕ) : MvPolynomial (Fin i) ℝ :=
  ∏ j : Fin i, (1 + MvPolynomial.X j)

theorem pascalMultivariate_def (i : ℕ) :
    pascalMultivariate i = ∏ j : Fin i, (1 + MvPolynomial.X j) := by rfl

@[simp, grind =]
theorem pascalMultivariate_zero : pascalMultivariate 0 = 1 := by simp [pascalMultivariate_def]

/-- Step recurrence for `pascalMultivariate` introducing the new variable `X (Fin.last i)`. -/
theorem pascalMultivariate_succ (i : ℕ) :
    pascalMultivariate (i + 1) =
      MvPolynomial.rename Fin.castSucc (pascalMultivariate i) *
        (1 + MvPolynomial.X (Fin.last i)) := by
  rw [pascalMultivariate_def, Fin.prod_univ_castSucc, pascalMultivariate_def, map_prod]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- Restricting `pascalMultivariate i` to the univariate diagonal recovers
`polynomialize (pascalRow i)`. -/
theorem aeval_diag_pascalMultivariate (i : ℕ) :
    MvPolynomial.aeval (fun _ : Fin i ↦ Polynomial.X) (pascalMultivariate i) =
      polynomialize (pascalRow i) := by
  rw [pascalMultivariate_def, polynomialize_pascalRow, map_prod]; simp

/-- Evaluating `pascalMultivariate i` at the origin yields $1$. -/
theorem eval_zero_pascalMultivariate (i : ℕ) :
    MvPolynomial.eval 0 (pascalMultivariate i) = 1 := by simp [pascalMultivariate_def]

@[simp, grind =]
theorem constantCoeff_pascalMultivariate (i : ℕ) :
    MvPolynomial.constantCoeff (pascalMultivariate i) = 1 := by
  rw [← MvPolynomial.eval_zero, eval_zero_pascalMultivariate]

/-- Every multivariate Pascal polynomial is upper-half-plane stable over `ℂ`. -/
theorem isHalfPlaneStable_pascalMultivariate (i : ℕ) :
    ((pascalMultivariate i).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  rw [MvPolynomial.isHalfPlaneStable_iff_forall]
  intro z hz
  rw [pascalMultivariate_def, map_prod, MvPolynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  simp only [map_add, map_one, MvPolynomial.map_X, MvPolynomial.eval_X]
  intro h0
  have him : (1 + z j).im = 0 := by rw [h0, Complex.zero_im]
  rw [Complex.add_im, Complex.one_im, zero_add] at him
  exact (hz j).ne' him

end Pascal

/-! ### Euler's Triangle and Univariate Eulerian Polynomials -/

section UnivariateEulerian

/-- The $i$-th row of Euler's triangle $E(i + 1, k)$ as a real sequence on `Fin (i + 1)`. -/
def eulerRow (i : ℕ) (k : Fin (i + 1)) : ℝ := ((i + 1).eulerianNumber k : ℝ)

theorem eulerRow_def (i : ℕ) :
    eulerRow i = fun k : Fin (i + 1) ↦ ((i + 1).eulerianNumber k : ℝ) := by rfl

@[simp, grind =]
theorem eulerRow_apply (i : ℕ) (k : Fin (i + 1)) :
    eulerRow i k = ((i + 1).eulerianNumber k : ℝ) := by rfl

/-- The $i$-th univariate Eulerian polynomial
$A_i(X) = \sum_{k=0}^i E(i + 1, k) X^k \in \mathbb{R}[X]$. -/
noncomputable def eulerianUnivariate (i : ℕ) : Polynomial ℝ := polynomialize (eulerRow i)

theorem eulerianUnivariate_def (i : ℕ) :
    eulerianUnivariate i = polynomialize (eulerRow i) := by rfl

private lemma eulerianUnivariate_eq_hirzebruch (i : ℕ) :
    eulerianUnivariate i = Polynomial.hirzebruchEulerianPoly ℝ (i + 1) := by
  rw [eulerianUnivariate_def, polynomialize_def, Polynomial.hirzebruchEulerianPoly_def]
  simp_rw [eulerRow_apply]
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ Polynomial.C (((i + 1).eulerianNumber k : ℝ)) * Polynomial.X ^ k) (i + 1)

@[simp, grind =]
theorem coeff_eulerianUnivariate (i k : ℕ) :
    (eulerianUnivariate i).coeff k = ((i + 1).eulerianNumber k : ℝ) := by
  rw [eulerianUnivariate_eq_hirzebruch,
    Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℝ (Nat.succ_pos i)]

@[simp, grind =]
theorem eulerianUnivariate_zero : eulerianUnivariate 0 = 1 := by
  rw [eulerianUnivariate_eq_hirzebruch, Polynomial.hirzebruchEulerianPoly_one]

/-- Explicit value $A_1(X) = 1 + X$. -/
theorem eulerianUnivariate_one : eulerianUnivariate 1 = 1 + Polynomial.X := by
  rw [eulerianUnivariate_eq_hirzebruch, Polynomial.hirzebruchEulerianPoly_two, add_comm]

/-- Explicit value $A_2(X) = 1 + 4 X + X^2$. -/
theorem eulerianUnivariate_two :
    eulerianUnivariate 2 = 1 + 4 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [eulerianUnivariate_eq_hirzebruch, Polynomial.hirzebruchEulerianPoly_three]; ring

/-- The constant coefficient of `eulerianUnivariate i` is $1$. -/
theorem coeff_eulerianUnivariate_zero (i : ℕ) : (eulerianUnivariate i).coeff 0 = 1 := by
  rw [coeff_eulerianUnivariate, Nat.eulerianNumber_zero_right, Nat.cast_one]

/-- The degree-$i$ leading coefficient of `eulerianUnivariate i` is $1$. -/
theorem coeff_eulerianUnivariate_self (i : ℕ) : (eulerianUnivariate i).coeff i = 1 := by
  rw [eulerianUnivariate_eq_hirzebruch]
  exact Polynomial.coeff_pred_hirzebruchEulerianPoly ℝ (Nat.succ_pos i)

/-- Every coefficient of `eulerianUnivariate i` up to degree $i$ is strictly positive. -/
theorem coeff_eulerianUnivariate_pos {i k : ℕ} (hk : k ≤ i) :
    0 < (eulerianUnivariate i).coeff k := by
  rw [coeff_eulerianUnivariate]
  exact Nat.cast_pos.mpr (Nat.eulerianNumber_pos (Nat.lt_succ_of_le hk))

/-- Every coefficient of `eulerianUnivariate i` is nonnegative. -/
theorem coeff_eulerianUnivariate_nonneg (i k : ℕ) : 0 ≤ (eulerianUnivariate i).coeff k := by
  rw [coeff_eulerianUnivariate]; positivity

/-- Every univariate Eulerian polynomial is nonzero. -/
theorem eulerianUnivariate_ne_zero (i : ℕ) : eulerianUnivariate i ≠ 0 := by
  rw [eulerianUnivariate_eq_hirzebruch]
  exact Polynomial.hirzebruchEulerianPoly_ne_zero ℝ (Nat.succ_pos i)

@[simp, grind =]
theorem natDegree_eulerianUnivariate (i : ℕ) : (eulerianUnivariate i).natDegree = i := by
  rw [eulerianUnivariate_eq_hirzebruch,
    Polynomial.natDegree_hirzebruchEulerianPoly ℝ (Nat.succ_pos i), Nat.succ_sub_one]

/-- Every univariate Eulerian polynomial is monic. -/
theorem monic_eulerianUnivariate (i : ℕ) : (eulerianUnivariate i).Monic := by
  rw [eulerianUnivariate_eq_hirzebruch]
  exact Polynomial.monic_hirzebruchEulerianPoly ℝ (Nat.succ_pos i)

@[simp, grind =]
theorem eval_zero_eulerianUnivariate (i : ℕ) : (eulerianUnivariate i).eval 0 = 1 := by
  rw [eulerianUnivariate_eq_hirzebruch]
  exact Polynomial.eval_zero_hirzebruchEulerianPoly ℝ (Nat.succ_pos i)

/-- Evaluating `eulerianUnivariate i` at $1$ yields $(i + 1)!$. -/
theorem eval_one_eulerianUnivariate (i : ℕ) :
    (eulerianUnivariate i).eval 1 = ((i + 1).factorial : ℝ) := by
  rw [eulerianUnivariate_eq_hirzebruch]
  exact Polynomial.eval_one_hirzebruchEulerianPoly ℝ (Nat.succ_pos i)

/-- Every univariate Eulerian polynomial is self-reciprocal (palindromic). -/
theorem isSelfReciprocal_eulerianUnivariate (i : ℕ) :
    (eulerianUnivariate i).IsSelfReciprocal := by
  rw [eulerianUnivariate_eq_hirzebruch]
  exact Polynomial.isSelfReciprocal_hirzebruchEulerianPoly ℝ (i + 1)

@[simp, grind =]
theorem reverse_eulerianUnivariate (i : ℕ) :
    (eulerianUnivariate i).reverse = eulerianUnivariate i :=
  (isSelfReciprocal_eulerianUnivariate i).reverse_eq

/-- Differential step recurrence for the univariate Eulerian polynomials:
$A_{n+1}(X) = (n + 2) X A_n(X) + (1 - X) (X A_n(X))'$. -/
theorem eulerianUnivariate_succ (n : ℕ) :
    eulerianUnivariate (n + 1) =
      Polynomial.C ((n + 2 : ℝ)) * Polynomial.X * eulerianUnivariate n +
        (1 - Polynomial.X) * (Polynomial.X * eulerianUnivariate n).derivative := by
  rw [eulerianUnivariate_eq_hirzebruch (n + 1),
    Polynomial.hirzebruchEulerianPoly_succ ℝ (Nat.succ_pos n),
    ← eulerianUnivariate_eq_hirzebruch n, Polynomial.derivative_mul, Polynomial.derivative_X]
  have hC : Polynomial.C ((n + 2 : ℝ)) = Polynomial.C ((n + 1 : ℕ) : ℝ) + 1 := by
    rw [← Polynomial.C_1, ← map_add]; push_cast; ring_nf
  rw [hC]; ring

end UnivariateEulerian

/-! ### Bivariate Homogenized Eulerian Polynomials -/

section BivariateEulerian

/-- The bivariate homogenization
$A^h_n(x, y) = \sum_{k=0}^n E(n + 1, k) x^k y^{n - k} \in \mathbb{R}[x, y]$ of the $n$-th
univariate Eulerian polynomial, with `X 0 = x` and `X 1 = y`. -/
noncomputable def eulerianBivariateHom (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k : Fin (n + 1),
    MvPolynomial.C (eulerRow n k) * MvPolynomial.X 0 ^ (k : ℕ) *
      MvPolynomial.X 1 ^ (n - (k : ℕ))

theorem eulerianBivariateHom_def (n : ℕ) :
    eulerianBivariateHom n =
      ∑ k : Fin (n + 1),
        MvPolynomial.C (eulerRow n k) * MvPolynomial.X 0 ^ (k : ℕ) *
          MvPolynomial.X 1 ^ (n - (k : ℕ)) := by rfl

@[simp, grind =]
theorem eulerianBivariateHom_zero : eulerianBivariateHom 0 = 1 := by
  simp [eulerianBivariateHom_def]

/-- `eulerianBivariateHom n` is homogeneous of total degree $n$. -/
theorem isHomogeneous_eulerianBivariateHom (n : ℕ) :
    (eulerianBivariateHom n).IsHomogeneous n := by
  rw [eulerianBivariateHom_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ n fun k _ ↦ ?_
  have hk : (k : ℕ) + (n - (k : ℕ)) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt)
  have hterm :=
    (MvPolynomial.isHomogeneous_C_mul_X_pow (eulerRow n k) (0 : Fin 2) (k : ℕ)).mul
      (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) (n - (k : ℕ)))
  rwa [hk] at hterm

/-- Dehomogenizing `eulerianBivariateHom n` at `X 0 ↦ X` and `X 1 ↦ 1` recovers
`eulerianUnivariate n`. -/
theorem aeval_dehomog_eulerianBivariateHom (n : ℕ) :
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)] (eulerianBivariateHom n) =
      eulerianUnivariate n := by
  rw [eulerianBivariateHom_def, eulerianUnivariate_def, polynomialize_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

@[simp, grind =]
theorem eval_one_right_eulerianBivariateHom (n : ℕ) (x : ℝ) :
    MvPolynomial.eval ![x, 1] (eulerianBivariateHom n) = (eulerianUnivariate n).eval x := by
  rw [eulerianBivariateHom_def, eulerianUnivariate_def, eval_polynomialize, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Euler homogeneity operator identity $(x \partial_x + y \partial_y) A^h_m = m A^h_m$ on
`eulerianBivariateHom m`. -/
theorem euler_identity_eulerianBivariateHom (m : ℕ) :
    MvPolynomial.X 0 * MvPolynomial.pderiv 0 (eulerianBivariateHom m) +
        MvPolynomial.X 1 * MvPolynomial.pderiv 1 (eulerianBivariateHom m) =
      MvPolynomial.C (m : ℝ) * eulerianBivariateHom m := by
  have h := (isHomogeneous_eulerianBivariateHom m).sum_X_mul_pderiv
  rwa [Fin.sum_univ_two, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast] at h

private lemma finTwo_finsupp_degree (s : Fin 2 →₀ ℕ) : s.degree = s 0 + s 1 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ s.support)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_two]

private lemma finTwo_finsupp_eq_of_zero_of_degree {s t : Fin 2 →₀ ℕ}
    (h0 : s 0 = t 0) (hd : s.degree = t.degree) : s = t := by
  rw [finTwo_finsupp_degree, finTwo_finsupp_degree] at hd
  ext i; fin_cases i
  · exact h0
  · change s 1 = t 1; omega

private lemma aeval_dehomog_monomial_finTwo (s : Fin 2 →₀ ℕ) (c : ℝ) :
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)] (MvPolynomial.monomial s c) =
      Polynomial.C c * Polynomial.X ^ (s 0) := by
  have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hs, ← mul_one c, ← MvPolynomial.monomial_mul_monomial]
  rw [map_mul, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  simp

private lemma eq_of_isHomogeneous_of_aeval_dehomog {d : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (h : MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)] P =
      MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)] Q) : P = Q := by
  suffices hsub : ∀ R : MvPolynomial (Fin 2) ℝ, R.IsHomogeneous d →
      MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)] R = 0 → R = 0 by
    exact sub_eq_zero.mp (hsub (P - Q) (hP.sub hQ) (by rw [map_sub, h, sub_self]))
  intro R hR hR0; ext m; change R.coeff m = 0
  by_contra hm
  have hm_deg : m.degree = d := by by_contra hne; exact hm (hR.coeff_eq_zero hne)
  have hcoeff0 : (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)] R).coeff (m 0) = 0 := by
    rw [hR0, Polynomial.coeff_zero]
  rw [R.as_sum, map_sum, Polynomial.finsetSum_coeff] at hcoeff0
  have hsingle : (∑ s ∈ R.support,
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)]
        (MvPolynomial.monomial s (R.coeff s))).coeff (m 0)) = R.coeff m := by
    rw [Finset.sum_eq_single m]
    · rw [aeval_dehomog_monomial_finTwo]; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro s hs hsm
      rw [aeval_dehomog_monomial_finTwo, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      refine ite_eq_right_iff.mpr fun hs0 ↦ ?_
      have hs_deg : s.degree = d := by
        by_contra hne; exact (MvPolynomial.mem_support_iff.mp hs) (hR.coeff_eq_zero hne)
      exact absurd (finTwo_finsupp_eq_of_zero_of_degree hs0.symm (hs_deg.trans hm_deg.symm)) hsm
    · intro hmem; exact absurd (MvPolynomial.mem_support_iff.mpr hm) hmem
  exact hm (hsingle.symm.trans hcoeff0)

private lemma aeval_dehomog_pderiv_zero (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)] (MvPolynomial.pderiv 0 F) =
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)] F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih =>
    rw [Derivation.leibniz, map_add, map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul]
    fin_cases i
    · simp [ih]; ring
    · simp [ih]

/-- Unreduced homogenized recurrence for `eulerianBivariateHom`:
$A^h_{n+1} = (n + 2) x A^h_n + (y - x) \partial_x (x A^h_n)$. -/
theorem eulerianBivariateHom_succ_raw (n : ℕ) :
    eulerianBivariateHom (n + 1) =
      MvPolynomial.C ((n + 2 : ℝ)) * MvPolynomial.X 0 * eulerianBivariateHom n +
        (MvPolynomial.X 1 - MvPolynomial.X 0) *
          MvPolynomial.pderiv 0 (MvPolynomial.X 0 * eulerianBivariateHom n) := by
  refine eq_of_isHomogeneous_of_aeval_dehomog (isHomogeneous_eulerianBivariateHom (n + 1)) ?_ ?_
  · have hAn := isHomogeneous_eulerianBivariateHom n
    have hXAn : (MvPolynomial.X (0 : Fin 2) * eulerianBivariateHom n).IsHomogeneous (n + 1) := by
      simpa [add_comm] using (MvPolynomial.isHomogeneous_X (R := ℝ) (0 : Fin 2)).mul hAn
    have hpd : (MvPolynomial.pderiv 0 (MvPolynomial.X 0 * eulerianBivariateHom n)).IsHomogeneous
        n := by simpa using hXAn.pderiv (i := (0 : Fin 2))
    have hterm1 : (MvPolynomial.C ((n + 2 : ℝ)) * MvPolynomial.X 0 *
        eulerianBivariateHom n).IsHomogeneous (n + 1) := by rw [mul_assoc]; exact hXAn.C_mul _
    have hterm2 : ((MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0) *
        MvPolynomial.pderiv 0 (MvPolynomial.X 0 * eulerianBivariateHom n)).IsHomogeneous
        (n + 1) := by
      simpa [add_comm] using ((MvPolynomial.isHomogeneous_X (R := ℝ) (1 : Fin 2)).sub
        (MvPolynomial.isHomogeneous_X (R := ℝ) (0 : Fin 2))).mul hpd
    exact hterm1.add hterm2
  · simp only [aeval_dehomog_eulerianBivariateHom, map_add, map_mul, map_sub,
      MvPolynomial.aeval_C, Polynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, aeval_dehomog_pderiv_zero]
    rw [eulerianUnivariate_succ, map_add, Polynomial.C_ofNat]

/-- Symmetric stability-liftable bivariate recursion for `eulerianBivariateHom`:
$A^h_{n+1} = (x + y) A^h_n + x y (\partial_x A^h_n + \partial_y A^h_n)$. -/
theorem eulerianBivariateHom_succ (n : ℕ) :
    eulerianBivariateHom (n + 1) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * eulerianBivariateHom n +
        MvPolynomial.X 0 * MvPolynomial.X 1 *
          (MvPolynomial.pderiv 0 (eulerianBivariateHom n) +
            MvPolynomial.pderiv 1 (eulerianBivariateHom n)) := by
  have heuler := euler_identity_eulerianBivariateHom n
  have hdiff : MvPolynomial.X 1 * MvPolynomial.pderiv 1 (eulerianBivariateHom n) =
      MvPolynomial.C (n : ℝ) * eulerianBivariateHom n -
        MvPolynomial.X 0 * MvPolynomial.pderiv 0 (eulerianBivariateHom n) :=
    eq_sub_of_add_eq' heuler
  rw [eulerianBivariateHom_succ_raw, Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul,
    smul_eq_mul, mul_one]
  have hC : (MvPolynomial.C ((n + 2 : ℝ)) : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C (n : ℝ) + 2 := by rw [map_add, map_ofNat]
  rw [hC]
  linear_combination -MvPolynomial.X (0 : Fin 2) * hdiff

end BivariateEulerian

/-! ### Multivariate Homogeneous and Dehomogenized Eulerian Polynomials -/

section MultivariateEulerian

/-- The $n$-th multivariate homogeneous Eulerian polynomial
$A^h_n(\mathbf{x}, \mathbf{y}) \in \mathbb{R}[x_1, \dots, x_n, y_1, \dots, y_n]$ indexed by
`Fin n ⊕ Fin n`, where `Sum.inl i` represents $x_{i+1}$ and `Sum.inr i` represents $y_{i+1}$. -/
noncomputable def eulerianMultivariateHom : (n : ℕ) → MvPolynomial (Fin n ⊕ Fin n) ℝ
  | 0 => 1
  | n + 1 =>
    let lift : Fin n ⊕ Fin n → Fin (n + 1) ⊕ Fin (n + 1) := Sum.map Fin.castSucc Fin.castSucc
    let xn := MvPolynomial.X (R := ℝ) (Sum.inl (Fin.last n))
    let yn := MvPolynomial.X (R := ℝ) (Sum.inr (Fin.last n))
    let prev := MvPolynomial.rename lift (eulerianMultivariateHom n)
    (xn + yn) * prev + xn * yn *
      ∑ i : Fin n,
        (MvPolynomial.pderiv (Sum.inl i.castSucc) prev +
          MvPolynomial.pderiv (Sum.inr i.castSucc) prev)

@[simp, grind =]
theorem eulerianMultivariateHom_zero : eulerianMultivariateHom 0 = 1 := by rfl

/-- Step recurrence for `eulerianMultivariateHom`. -/
theorem eulerianMultivariateHom_succ (n : ℕ) :
    eulerianMultivariateHom (n + 1) =
      let lift : Fin n ⊕ Fin n → Fin (n + 1) ⊕ Fin (n + 1) := Sum.map Fin.castSucc Fin.castSucc
      let xn := MvPolynomial.X (R := ℝ) (Sum.inl (Fin.last n))
      let yn := MvPolynomial.X (R := ℝ) (Sum.inr (Fin.last n))
      let prev := MvPolynomial.rename lift (eulerianMultivariateHom n)
      (xn + yn) * prev + xn * yn *
        ∑ i : Fin n,
          (MvPolynomial.pderiv (Sum.inl i.castSucc) prev +
            MvPolynomial.pderiv (Sum.inr i.castSucc) prev) := by rfl

/-- The $n$-th dehomogenized multivariate Eulerian polynomial
$A_n(\mathbf{x}) = A^h_n(\mathbf{x}, \mathbf{1}) \in \mathbb{R}[x_1, \dots, x_n]$. -/
noncomputable def eulerianMultivariate (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ 1)) (eulerianMultivariateHom n)

theorem eulerianMultivariate_def (n : ℕ) :
    eulerianMultivariate n =
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ 1))
        (eulerianMultivariateHom n) := by rfl

@[simp, grind =]
theorem eulerianMultivariate_zero : eulerianMultivariate 0 = 1 := by
  simp [eulerianMultivariate_def]

private lemma sum_castSucc_injective (n : ℕ) :
    Function.Injective (Sum.map (Fin.castSucc (n := n)) (Fin.castSucc (n := n))) :=
  (Fin.castSucc_injective n).sumMap (Fin.castSucc_injective n)

private lemma pderiv_rename_of_injective {ι κ R : Type*} [CommSemiring R] {φ : ι → κ}
    (hφ : Function.Injective φ) (v : ι) (f : MvPolynomial ι R) :
    MvPolynomial.pderiv (φ v) (MvPolynomial.rename φ f) =
      MvPolynomial.rename φ (MvPolynomial.pderiv v f) := by
  rw [← MvPolynomial.multiPDeriv_single_one, ← MvPolynomial.multiPDeriv_single_one,
    ← Finsupp.mapDomain_single, MvPolynomial.multiPDeriv_rename hφ]

private lemma sum_pderiv_rename_lift {R : Type*} [CommSemiring R] (n : ℕ)
    (P : MvPolynomial (Fin n ⊕ Fin n) R) :
    (∑ i : Fin n,
      (MvPolynomial.pderiv (Sum.inl i.castSucc)
          (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc) P) +
        MvPolynomial.pderiv (Sum.inr i.castSucc)
          (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc) P))) =
      MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
        (∑ v : Fin n ⊕ Fin n, MvPolynomial.pderiv v P) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add]
  have h1 := pderiv_rename_of_injective (sum_castSucc_injective n) (Sum.inl i) P
  have h2 := pderiv_rename_of_injective (sum_castSucc_injective n) (Sum.inr i) P
  exact congrArg₂ (· + ·) h1 h2

/-- `eulerianMultivariateHom n` is homogeneous of total degree $n$. -/
theorem isHomogeneous_eulerianMultivariateHom (n : ℕ) :
    (eulerianMultivariateHom n).IsHomogeneous n := by
  induction n with
  | zero => rw [eulerianMultivariateHom_zero]; exact MvPolynomial.isHomogeneous_one _ _
  | succ m ih =>
    rw [eulerianMultivariateHom_succ]; dsimp only
    have hprev : (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
        (eulerianMultivariateHom m)).IsHomogeneous m := ih.rename_isHomogeneous
    have hxyn : (MvPolynomial.X (Sum.inl (Fin.last m)) + MvPolynomial.X (Sum.inr (Fin.last m)) :
        MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X (R := ℝ) _).add (MvPolynomial.isHomogeneous_X (R := ℝ) _)
    have hterm1 : ((MvPolynomial.X (Sum.inl (Fin.last m)) + MvPolynomial.X (Sum.inr (Fin.last m))) *
        MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
          (eulerianMultivariateHom m)).IsHomogeneous (m + 1) := by
      simpa [add_comm] using hxyn.mul hprev
    rcases m with _ | k
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]; exact hterm1
    · have hsum : (∑ i : Fin (k + 1),
          (MvPolynomial.pderiv (Sum.inl i.castSucc)
              (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
                (eulerianMultivariateHom (k + 1))) +
            MvPolynomial.pderiv (Sum.inr i.castSucc)
              (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
                (eulerianMultivariateHom (k + 1))))).IsHomogeneous k := by
        refine MvPolynomial.IsHomogeneous.sum _ _ k fun i _ ↦ ?_
        have h1 : (MvPolynomial.pderiv (Sum.inl i.castSucc)
            (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
              (eulerianMultivariateHom (k + 1)))).IsHomogeneous k := by
          simpa using hprev.pderiv (i := Sum.inl i.castSucc)
        have h2 : (MvPolynomial.pderiv (Sum.inr i.castSucc)
            (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
              (eulerianMultivariateHom (k + 1)))).IsHomogeneous k := by
          simpa using hprev.pderiv (i := Sum.inr i.castSucc)
        exact h1.add h2
      have hxy_mul : (MvPolynomial.X (Sum.inl (Fin.last (k + 1))) *
          MvPolynomial.X (Sum.inr (Fin.last (k + 1))) :
            MvPolynomial (Fin (k + 2) ⊕ Fin (k + 2)) ℝ).IsHomogeneous 2 :=
        (MvPolynomial.isHomogeneous_X (R := ℝ) _).mul (MvPolynomial.isHomogeneous_X (R := ℝ) _)
      have hterm2 := hxy_mul.mul hsum
      rw [show 2 + k = k + 2 by omega] at hterm2
      exact hterm1.add hterm2

/-- Evaluating `eulerianMultivariateHom n` at the all-ones vector yields $(n + 1)!$. -/
theorem eval_ones_eulerianMultivariateHom (n : ℕ) :
    MvPolynomial.eval (fun _ ↦ 1) (eulerianMultivariateHom n) = ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [eulerianMultivariateHom_succ]; dsimp only; rw [sum_pderiv_rename_lift]
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename, Function.comp_def]
    have heuler := (isHomogeneous_eulerianMultivariateHom m).sum_X_mul_pderiv
    have heval := congrArg (MvPolynomial.eval (fun _ : Fin m ⊕ Fin m ↦ (1 : ℝ))) heuler
    simp only [map_sum, map_mul, MvPolynomial.eval_X, one_mul, map_nsmul] at heval
    rw [← map_sum (MvPolynomial.eval (fun _ : Fin m ⊕ Fin m ↦ (1 : ℝ))), nsmul_eq_mul] at heval
    rw [heval, ih, Nat.factorial_succ (m + 1)]; push_cast; ring

private lemma ne_zero_of_im_pos_local {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := by rintro rfl; simp at hw

private lemma im_inv_neg_of_im_pos_local {w : ℂ} (hw : 0 < w.im) : (w⁻¹).im < 0 := by
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hw)
    (Complex.normSq_pos.mpr (ne_zero_of_im_pos_local hw))

/-- **Real stability of the multivariate homogeneous Eulerian polynomials**:
`(eulerianMultivariateHom n).map (algebraMap ℝ ℂ)` is upper-half-plane stable for all $n$. -/
theorem isHalfPlaneStable_eulerianMultivariateHom (n : ℕ) :
    ((eulerianMultivariateHom n).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [MvPolynomial.isHalfPlaneStable_iff_forall]
    intro z hz
    let lift : Fin m ⊕ Fin m → Fin (m + 1) ⊕ Fin (m + 1) := Sum.map Fin.castSucc Fin.castSucc
    let z' : Fin m ⊕ Fin m → ℂ := z ∘ lift
    have hz' : ∀ v : Fin m ⊕ Fin m, 0 < (z' v).im := fun v ↦ hz (lift v)
    let Fm : MvPolynomial (Fin m ⊕ Fin m) ℂ := (eulerianMultivariateHom m).map (algebraMap ℝ ℂ)
    have hFm_ne : MvPolynomial.eval z' Fm ≠ 0 := ih.eval_ne_zero hz'
    let zx : ℂ := z (Sum.inl (Fin.last m))
    let zy : ℂ := z (Sum.inr (Fin.last m))
    have hzx_im : 0 < zx.im := hz (Sum.inl (Fin.last m))
    have hzy_im : 0 < zy.im := hz (Sum.inr (Fin.last m))
    have hzx_ne : zx ≠ 0 := ne_zero_of_im_pos_local hzx_im
    have hzy_ne : zy ≠ 0 := ne_zero_of_im_pos_local hzy_im
    have hev : MvPolynomial.eval z ((eulerianMultivariateHom (m + 1)).map (algebraMap ℝ ℂ)) =
        (zx + zy) * MvPolynomial.eval z' Fm + zx * zy * MvPolynomial.eval z'
          (∑ v : Fin m ⊕ Fin m, MvPolynomial.C ((1 : ℝ) : ℂ) * MvPolynomial.pderiv v Fm) := by
      rw [eulerianMultivariateHom_succ]; dsimp only; rw [sum_pderiv_rename_lift]
      simp only [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.map_rename, map_sum,
        MvPolynomial.pderiv_map, MvPolynomial.eval_X, MvPolynomial.eval_rename,
        Complex.ofReal_one, map_one, one_mul, zx, zy, z', Fm, lift]
    rw [hev]; intro h0
    have hdiv : zy⁻¹ + zx⁻¹ + MvPolynomial.eval z'
        (∑ v : Fin m ⊕ Fin m, MvPolynomial.C ((1 : ℝ) : ℂ) * MvPolynomial.pderiv v Fm) /
        MvPolynomial.eval z' Fm = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hzx_ne hzy_ne) hFm_ne)
      calc zx * zy * MvPolynomial.eval z' Fm *
            (zy⁻¹ + zx⁻¹ + MvPolynomial.eval z'
                (∑ v : Fin m ⊕ Fin m, MvPolynomial.C ((1 : ℝ) : ℂ) * MvPolynomial.pderiv v Fm) /
              MvPolynomial.eval z' Fm)
          = (zx + zy) * MvPolynomial.eval z' Fm + zx * zy * MvPolynomial.eval z'
              (∑ v : Fin m ⊕ Fin m, MvPolynomial.C ((1 : ℝ) : ℂ) * MvPolynomial.pderiv v Fm) := by
            field_simp [hzx_ne, hzy_ne, hFm_ne]
        _ = 0 := h0
        _ = zx * zy * MvPolynomial.eval z' Fm * 0 := by ring
    have him_nonpos := ih.im_eval_sum_pderiv_div_eval_nonpos Finset.univ (v := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ zero_le_one) hz'
    have him0 : (0 : ℂ).im = 0 := Complex.zero_im
    rw [← hdiv, Complex.add_im, Complex.add_im] at him0
    linarith [im_inv_neg_of_im_pos_local hzy_im, im_inv_neg_of_im_pos_local hzx_im]

private lemma sum_aeval_bivariate_pderiv_inl (n : ℕ) (F : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    (∑ i : Fin n,
        MvPolynomial.aeval
          (Sum.elim (fun _ ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
            (fun _ ↦ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)))
          (MvPolynomial.pderiv (Sum.inl i) F)) =
      MvPolynomial.pderiv 0
        (MvPolynomial.aeval
          (Sum.elim (fun _ ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
            (fun _ ↦ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))) F) := by
  let π := MvPolynomial.aeval (R := ℝ)
    (Sum.elim (fun _ : Fin n ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
      (fun _ : Fin n ↦ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)))
  change (∑ i : Fin n, π (MvPolynomial.pderiv (Sum.inl i) F)) = MvPolynomial.pderiv 0 (π F)
  induction F using MvPolynomial.induction_on with
  | C a => simp [π]
  | add p q hp hq => simp [map_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p v ih =>
    simp_rw [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rcases v with j | j <;> simp [π, MvPolynomial.pderiv_X, Pi.single_apply]

private lemma sum_aeval_bivariate_pderiv_inr (n : ℕ) (F : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    (∑ i : Fin n,
        MvPolynomial.aeval
          (Sum.elim (fun _ ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
            (fun _ ↦ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)))
          (MvPolynomial.pderiv (Sum.inr i) F)) =
      MvPolynomial.pderiv 1
        (MvPolynomial.aeval
          (Sum.elim (fun _ ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
            (fun _ ↦ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))) F) := by
  let π := MvPolynomial.aeval (R := ℝ)
    (Sum.elim (fun _ : Fin n ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
      (fun _ : Fin n ↦ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)))
  change (∑ i : Fin n, π (MvPolynomial.pderiv (Sum.inr i) F)) = MvPolynomial.pderiv 1 (π F)
  induction F using MvPolynomial.induction_on with
  | C a => simp [π]
  | add p q hp hq => simp [map_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p v ih =>
    simp_rw [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rcases v with j | j <;> simp [π, MvPolynomial.pderiv_X, Pi.single_apply]

/-- Specializing all $x$-variables to `X 0` and all $y$-variables to `X 1` in
`eulerianMultivariateHom n` recovers `eulerianBivariateHom n`. -/
theorem aeval_bivariate_eulerianMultivariateHom (n : ℕ) :
    MvPolynomial.aeval
        (Sum.elim (fun _ ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
          (fun _ ↦ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)))
        (eulerianMultivariateHom n) = eulerianBivariateHom n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [eulerianMultivariateHom_succ, eulerianBivariateHom_succ]; dsimp only
    rw [sum_pderiv_rename_lift]
    simp only [map_add, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr,
      MvPolynomial.aeval_rename]
    have hcomp :
        Sum.elim (fun _ : Fin (m + 1) ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
            (fun _ : Fin (m + 1) ↦ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) ∘
          Sum.map (Fin.castSucc (n := m)) Fin.castSucc =
        Sum.elim (fun _ : Fin m ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
          (fun _ : Fin m ↦ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) := by
      ext v; rcases v with i | i <;> rfl
    rw [hcomp, ih, Fintype.sum_sum_type, map_add, map_sum, map_sum,
      sum_aeval_bivariate_pderiv_inl, sum_aeval_bivariate_pderiv_inr, ih]

/-- Restricting `eulerianMultivariate n` to the univariate diagonal $x_i = X$ recovers
`eulerianUnivariate n`. -/
theorem aeval_diag_eulerianMultivariate (n : ℕ) :
    MvPolynomial.aeval (fun _ : Fin n ↦ Polynomial.X) (eulerianMultivariate n) =
      eulerianUnivariate n := by
  rw [eulerianMultivariate_def, ← aeval_dehomog_eulerianBivariateHom,
    ← aeval_bivariate_eulerianMultivariateHom]
  have hcomp :
      (MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial ℝ))).comp
          (MvPolynomial.aeval
            (Sum.elim MvPolynomial.X (fun _ : Fin n ↦ (1 : MvPolynomial (Fin n) ℝ)))) =
        (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ)]).comp
          (MvPolynomial.aeval
            (Sum.elim (fun _ : Fin n ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
              (fun _ : Fin n ↦ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)))) := by
    ext v; rcases v with i | i <;> simp
  exact AlgHom.congr_fun hcomp (eulerianMultivariateHom n)

private lemma eval_zero_eq_eval_aeval_diag (n : ℕ) (F : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval 0 F =
      (MvPolynomial.aeval (fun _ : Fin n ↦ Polynomial.X) F).eval 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i ih => rw [map_mul, map_mul, Polynomial.eval_mul, ih]; simp

/-- Evaluating `eulerianMultivariate n` at the origin yields $1$. -/
theorem eval_zero_eulerianMultivariate (n : ℕ) :
    MvPolynomial.eval 0 (eulerianMultivariate n) = 1 := by
  rw [eval_zero_eq_eval_aeval_diag, aeval_diag_eulerianMultivariate,
    eval_zero_eulerianUnivariate]

@[simp, grind =]
theorem constantCoeff_eulerianMultivariate (n : ℕ) :
    MvPolynomial.constantCoeff (eulerianMultivariate n) = 1 := by
  rw [← MvPolynomial.eval_zero, eval_zero_eulerianMultivariate]

private lemma aeval_sumElim_monomial_one (n : ℕ) (s : Fin n ⊕ Fin n →₀ ℕ) :
    MvPolynomial.aeval
        (Sum.elim MvPolynomial.X (fun _ : Fin n ↦ (1 : MvPolynomial (Fin n) ℝ)))
        (MvPolynomial.monomial s (1 : ℝ)) =
      MvPolynomial.monomial (s.comapDomain Sum.inl Sum.inl_injective.injOn) (1 : ℝ) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have hcomap : (f + g).comapDomain Sum.inl Sum.inl_injective.injOn =
        f.comapDomain Sum.inl Sum.inl_injective.injOn +
          g.comapDomain Sum.inl Sum.inl_injective.injOn := by ext i; simp
    have hmul1 : MvPolynomial.monomial (f + g) (1 : ℝ) =
        MvPolynomial.monomial f 1 * MvPolynomial.monomial g 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    have hmul2 : MvPolynomial.monomial
        ((f + g).comapDomain Sum.inl Sum.inl_injective.injOn) (1 : ℝ) =
        MvPolynomial.monomial (f.comapDomain Sum.inl Sum.inl_injective.injOn) 1 *
          MvPolynomial.monomial (g.comapDomain Sum.inl Sum.inl_injective.injOn) 1 := by
      rw [hcomap, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul1, map_mul, hf, hg, hmul2]
  | single v k =>
    rcases v with i | i
    · have hcomap : (Finsupp.single (Sum.inl i : Fin n ⊕ Fin n) k).comapDomain Sum.inl
          Sum.inl_injective.injOn = Finsupp.single i k := by ext j; simp [Finsupp.single_apply]
      rw [hcomap, ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial, map_pow]; simp
    · have hcomap : (Finsupp.single (Sum.inr i : Fin n ⊕ Fin n) k).comapDomain Sum.inl
          Sum.inl_injective.injOn = 0 := by ext j; simp
      rw [hcomap, ← MvPolynomial.X_pow_eq_monomial, map_pow]; simp

private lemma aeval_sumElim_monomial (n : ℕ) (s : Fin n ⊕ Fin n →₀ ℕ) (c : ℝ) :
    MvPolynomial.aeval
        (Sum.elim MvPolynomial.X (fun _ : Fin n ↦ (1 : MvPolynomial (Fin n) ℝ)))
        (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (s.comapDomain Sum.inl Sum.inl_injective.injOn) c := by
  have h1 : MvPolynomial.monomial s c = MvPolynomial.C c * MvPolynomial.monomial s (1 : ℝ) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have h2 : MvPolynomial.monomial (s.comapDomain Sum.inl Sum.inl_injective.injOn) c =
      MvPolynomial.C c *
        MvPolynomial.monomial (s.comapDomain Sum.inl Sum.inl_injective.injOn) (1 : ℝ) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h1, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    aeval_sumElim_monomial_one n s, h2]

private lemma totalDegree_sum_le_sup {σ ι R : Type*} [CommSemiring R] (T : Finset ι)
    (f : ι → MvPolynomial σ R) : (∑ i ∈ T, f i).totalDegree ≤ T.sup fun i ↦ (f i).totalDegree := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max le_rfl ih)

/-- The dehomogenized multivariate Eulerian polynomial `eulerianMultivariate n` has total degree
$n$. -/
@[simp, grind =]
theorem totalDegree_eulerianMultivariate (n : ℕ) :
    (eulerianMultivariate n).totalDegree = n := by
  classical
  apply le_antisymm
  · rw [eulerianMultivariate_def, (eulerianMultivariateHom n).as_sum, map_sum]
    refine le_trans (totalDegree_sum_le_sup _ _) (Finset.sup_le fun s hs ↦ ?_)
    rw [aeval_sumElim_monomial]
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
    refine le_trans ?_
      (le_trans (MvPolynomial.le_totalDegree hs)
        (isHomogeneous_eulerianMultivariateHom n).totalDegree_le)
    simp only [Finsupp.sum, id_eq]
    rw [Finset.sum_subset
        (Finset.subset_univ (s.comapDomain Sum.inl Sum.inl_injective.injOn).support)
        (fun _ _ h ↦ Finsupp.notMem_support_iff.mp h),
      Finset.sum_subset (Finset.subset_univ s.support)
        (fun _ _ h ↦ Finsupp.notMem_support_iff.mp h),
      Fintype.sum_sum_type]
    exact Nat.le_add_right (∑ i : Fin n, s (Sum.inl i)) _
  · have hnat : n = (MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial ℝ))
        (eulerianMultivariate n)).natDegree := by
      rw [aeval_diag_eulerianMultivariate, natDegree_eulerianUnivariate]
    conv_lhs => rw [hnat, (eulerianMultivariate n).as_sum, map_sum]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun s hs ↦ ?_)
    rw [Function.comp_apply, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    have hprod : s.prod (fun _ e ↦ (Polynomial.X : Polynomial ℝ) ^ e) =
        Polynomial.X ^ (s.sum fun _ e ↦ e) := by
      rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (MvPolynomial.le_totalDegree hs)

private lemma degreeOf_pderiv_le_any {σ R : Type*} [CommSemiring R] (i j : σ)
    (p : MvPolynomial σ R) : (MvPolynomial.pderiv j p).degreeOf i ≤ p.degreeOf i := by
  classical
  refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have h := MvPolynomial.monomial_le_degreeOf i
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))
  simp only [Finsupp.coe_add, Pi.add_apply] at h; omega

private lemma degreeOf_rename_eq_zero_of_forall_ne {σ τ R : Type*} [CommSemiring R] {φ : σ → τ}
    {w : τ} (hw : ∀ s : σ, φ s ≠ w) (p : MvPolynomial σ R) :
    (MvPolynomial.rename φ p).degreeOf w = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_)
  rw [p.as_sum, map_sum] at hm
  obtain ⟨s, _, hms⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [MvPolynomial.rename_monomial] at hms
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hms)
  subst heq
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨x, hx⟩; exact hw x hx

private lemma exists_lift_or_last (m : ℕ) (v : Fin (m + 1) ⊕ Fin (m + 1)) :
    (∃ u : Fin m ⊕ Fin m, Sum.map Fin.castSucc Fin.castSucc u = v) ∨
      (v = Sum.inl (Fin.last m) ∨ v = Sum.inr (Fin.last m)) := by
  rcases v with i | i
  · exact Fin.lastCases (Or.inr (Or.inl rfl)) (fun j ↦ Or.inl ⟨Sum.inl j, rfl⟩) i
  · exact Fin.lastCases (Or.inr (Or.inr rfl)) (fun j ↦ Or.inl ⟨Sum.inr j, rfl⟩) i

/-- `eulerianMultivariateHom n` is multiaffine: every variable in `Fin n ⊕ Fin n` has individual
degree at most $1$. -/
theorem degreeOf_eulerianMultivariateHom_le_one (n : ℕ) (v : Fin n ⊕ Fin n) :
    (eulerianMultivariateHom n).degreeOf v ≤ 1 := by
  classical
  induction n with
  | zero => exact v.elim Fin.elim0 Fin.elim0
  | succ m ih =>
    rw [eulerianMultivariateHom_succ]; dsimp only
    have hsum_le : ∀ P : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ,
        (∑ k : Fin m,
          (MvPolynomial.pderiv (Sum.inl k.castSucc) P +
            MvPolynomial.pderiv (Sum.inr k.castSucc) P)).degreeOf v ≤ P.degreeOf v := by
      intro P
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert k s hks ihs =>
        rw [Finset.sum_insert hks]
        exact le_trans (MvPolynomial.degreeOf_add_le v _ _) (max_le
          (le_trans (MvPolynomial.degreeOf_add_le v _ _)
            (max_le (degreeOf_pderiv_le_any v _ P) (degreeOf_pderiv_le_any v _ P))) ihs)
    have hsd := hsum_le (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
      (eulerianMultivariateHom m))
    rcases exists_lift_or_last m v with ⟨u, rfl⟩ | hlast
    · have hp1 : (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
          (eulerianMultivariateHom m)).degreeOf (Sum.map Fin.castSucc Fin.castSucc u) ≤ 1 := by
        rw [MvPolynomial.degreeOf_rename_of_injective (sum_castSucc_injective m)]; exact ih u
      have hx0 : (MvPolynomial.X (Sum.inl (Fin.last m)) :
          MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ).degreeOf
          (Sum.map Fin.castSucc Fin.castSucc u) = 0 := by
        rcases u with j | j <;> simp [MvPolynomial.degreeOf_X, (Fin.castSucc_lt_last j).ne]
      have hy0 : (MvPolynomial.X (Sum.inr (Fin.last m)) :
          MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ).degreeOf
          (Sum.map Fin.castSucc Fin.castSucc u) = 0 := by
        rcases u with j | j <;> simp [MvPolynomial.degreeOf_X, (Fin.castSucc_lt_last j).ne]
      refine le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
        have hadd := MvPolynomial.degreeOf_add_le (Sum.map Fin.castSucc Fin.castSucc u)
          (MvPolynomial.X (Sum.inl (Fin.last m)) : MvPolynomial _ ℝ)
          (MvPolynomial.X (Sum.inr (Fin.last m)))
        omega
      · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
        have hmul := MvPolynomial.degreeOf_mul_le (Sum.map Fin.castSucc Fin.castSucc u)
          (MvPolynomial.X (Sum.inl (Fin.last m)) : MvPolynomial _ ℝ)
          (MvPolynomial.X (Sum.inr (Fin.last m)))
        omega
    · have hp0 : (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
          (eulerianMultivariateHom m)).degreeOf v = 0 :=
        degreeOf_rename_eq_zero_of_forall_ne (fun u hu ↦ by
          rcases u with j | j <;> rcases hlast with rfl | rfl <;>
            simp [(Fin.castSucc_lt_last j).ne] at hu) _
      have hxy_add : (MvPolynomial.X (Sum.inl (Fin.last m)) +
          MvPolynomial.X (Sum.inr (Fin.last m)) :
            MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ).degreeOf v ≤ 1 := by
        refine le_trans (MvPolynomial.degreeOf_add_le _ _ _) ?_
        rcases hlast with rfl | rfl <;> simp [MvPolynomial.degreeOf_X]
      have hxy_mul : (MvPolynomial.X (Sum.inl (Fin.last m)) *
          MvPolynomial.X (Sum.inr (Fin.last m)) :
            MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ).degreeOf v ≤ 1 := by
        refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
        rcases hlast with rfl | rfl <;> simp [MvPolynomial.degreeOf_X]
      refine le_trans (MvPolynomial.degreeOf_add_le _ _ _) (max_le ?_ ?_)
      · have h1 := MvPolynomial.degreeOf_mul_le v
          (MvPolynomial.X (Sum.inl (Fin.last m)) + MvPolynomial.X (Sum.inr (Fin.last m)))
          (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc) (eulerianMultivariateHom m))
        omega
      · have h2 := MvPolynomial.degreeOf_mul_le v
          (MvPolynomial.X (Sum.inl (Fin.last m)) * MvPolynomial.X (Sum.inr (Fin.last m)))
          (∑ k : Fin m,
            (MvPolynomial.pderiv (Sum.inl k.castSucc)
                (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
                  (eulerianMultivariateHom m)) +
              MvPolynomial.pderiv (Sum.inr k.castSucc)
                (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
                  (eulerianMultivariateHom m))))
        omega

/-- `eulerianMultivariate n` is multiaffine: every variable `i : Fin n` has individual degree at
most $1$. -/
theorem degreeOf_eulerianMultivariate_le_one (n : ℕ) (i : Fin n) :
    (eulerianMultivariate n).degreeOf i ≤ 1 := by
  classical
  rw [eulerianMultivariate_def, (eulerianMultivariateHom n).as_sum, map_sum]
  refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
  obtain ⟨s, hs, hms⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [aeval_sumElim_monomial] at hms
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hms)
  subst heq
  change s (Sum.inl i) ≤ 1
  exact le_trans (MvPolynomial.monomial_le_degreeOf (Sum.inl i) hs)
    (degreeOf_eulerianMultivariateHom_le_one n (Sum.inl i))

end MultivariateEulerian

/-! ### Real Hyperbolicity, Negative Roots, and Palindromic Root Inversion -/

section UnivariateRoots

/-- Every univariate Eulerian polynomial `eulerianUnivariate n` is real hyperbolic (splits into
real linear factors). -/
theorem isRealHyperbolic_eulerianUnivariate (n : ℕ) :
    Polynomial.IsRealHyperbolic (eulerianUnivariate n) := by
  classical
  refine Polynomial.isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz ↦ ?_
  let S : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hstab :=
    (isHalfPlaneStable_eulerianMultivariateHom n).subsetSpecialize_real_eq_zero_or_isHalfPlaneStable
      S (fun _ ↦ (1 : ℝ))
  let G := MvPolynomial.subsetSpecialize S (fun _ ↦ ((1 : ℝ) : ℂ))
    ((eulerianMultivariateHom n).map (algebraMap ℝ ℂ))
  have heval_G : ∀ w : ℂ, MvPolynomial.eval (fun _ ↦ w) G =
      Polynomial.aeval w (eulerianUnivariate n) := by
    intro w
    rw [MvPolynomial.eval_subsetSpecialize]
    have hfun : (fun v : Fin n ⊕ Fin n ↦ if v ∈ S then ((1 : ℝ) : ℂ) else w) =
        Sum.elim (fun _ : Fin n ↦ w) (fun _ : Fin n ↦ (1 : ℂ)) := by
      ext v; rcases v with i | i <;> simp [S]
    rw [hfun, ← aeval_diag_eulerianMultivariate]
    have h1 : MvPolynomial.eval (Sum.elim (fun _ : Fin n ↦ w) (fun _ : Fin n ↦ (1 : ℂ)))
        ((eulerianMultivariateHom n).map (algebraMap ℝ ℂ)) =
        MvPolynomial.aeval (Sum.elim (fun _ : Fin n ↦ w) (fun _ : Fin n ↦ (1 : ℂ)))
          (eulerianMultivariateHom n) := by rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rw [h1, eulerianMultivariate_def]
    have hcomp :
        (Polynomial.aeval w).comp
            ((MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial ℝ))).comp
              (MvPolynomial.aeval
                (Sum.elim MvPolynomial.X (fun _ : Fin n ↦ (1 : MvPolynomial (Fin n) ℝ))))) =
          MvPolynomial.aeval (Sum.elim (fun _ : Fin n ↦ w) (fun _ : Fin n ↦ (1 : ℂ))) := by
      ext v; rcases v with i | i <;> simp
    exact (AlgHom.congr_fun hcomp (eulerianMultivariateHom n)).symm
  rcases hstab with hG0 | hGstab
  · change G = 0 at hG0
    have h0 := heval_G 0
    rw [hG0, map_zero, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
      coeff_eulerianUnivariate_zero, map_one] at h0
    exact absurd h0.symm one_ne_zero
  · rw [← heval_G z]; exact hGstab.eval_ne_zero fun _ ↦ hz

/-- Every real root $r$ of `eulerianUnivariate n` is strictly negative. -/
theorem neg_of_eval_eulerianUnivariate_eq_zero {n : ℕ} {r : ℝ}
    (hr : (eulerianUnivariate n).eval r = 0) : r < 0 := by
  by_contra hge; push Not at hge
  rw [eulerianUnivariate_def, eval_polynomialize, Fin.sum_univ_succ] at hr
  simp only [Fin.val_zero, pow_zero, eulerRow_apply, Nat.eulerianNumber_zero_right,
    Nat.cast_one, mul_one] at hr
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ((n + 1).eulerianNumber i.succ : ℝ) * r ^ (i.succ : ℕ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (pow_nonneg hge _)
  linarith

/-- For $1 \le n$, the root finset of `eulerianUnivariate n` is nonempty. -/
theorem roots_toFinset_eulerianUnivariate_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (eulerianUnivariate n).roots.toFinset.Nonempty := by
  have hsp : (eulerianUnivariate n).Splits :=
    Polynomial.isRealHyperbolic_iff_splits.mp (isRealHyperbolic_eulerianUnivariate n)
  have hcard : (eulerianUnivariate n).roots.card = n := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_eulerianUnivariate]
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp
    (by omega : 0 < (eulerianUnivariate n).roots.card)
  exact ⟨r, Multiset.mem_toFinset.mpr hr⟩

/-- The rightmost (largest) real root $q_n^{(n)}$ of `eulerianUnivariate n`, defaulting to $0$
at $n = 0$. -/
noncomputable def rightmostEulerianRoot (n : ℕ) : ℝ :=
  if h : (eulerianUnivariate n).roots.toFinset.Nonempty then
    (eulerianUnivariate n).roots.toFinset.max' h
  else 0

theorem rightmostEulerianRoot_def (n : ℕ) :
    rightmostEulerianRoot n =
      if h : (eulerianUnivariate n).roots.toFinset.Nonempty then
        (eulerianUnivariate n).roots.toFinset.max' h
      else 0 := by rfl

/-- The leftmost (smallest) real root $q_1^{(n)}$ of `eulerianUnivariate n`, defaulting to $0$
at $n = 0$. -/
noncomputable def leftmostEulerianRoot (n : ℕ) : ℝ :=
  if h : (eulerianUnivariate n).roots.toFinset.Nonempty then
    (eulerianUnivariate n).roots.toFinset.min' h
  else 0

theorem leftmostEulerianRoot_def (n : ℕ) :
    leftmostEulerianRoot n =
      if h : (eulerianUnivariate n).roots.toFinset.Nonempty then
        (eulerianUnivariate n).roots.toFinset.min' h
      else 0 := by rfl

@[simp, grind =]
theorem rightmostEulerianRoot_zero : rightmostEulerianRoot 0 = 0 := by
  simp [rightmostEulerianRoot_def]

@[simp, grind =]
theorem leftmostEulerianRoot_zero : leftmostEulerianRoot 0 = 0 := by
  simp [leftmostEulerianRoot_def]

/-- For $1 \le n$, `rightmostEulerianRoot n` is a root of `eulerianUnivariate n`. -/
theorem eval_rightmostEulerianRoot {n : ℕ} (hn : 1 ≤ n) :
    (eulerianUnivariate n).eval (rightmostEulerianRoot n) = 0 := by
  have hne := roots_toFinset_eulerianUnivariate_nonempty hn
  simp only [rightmostEulerianRoot_def, hne, ↓reduceDIte]
  exact Polynomial.isRoot_of_mem_roots
    (Multiset.mem_toFinset.mp (Finset.max'_mem (eulerianUnivariate n).roots.toFinset hne))

/-- For $1 \le n$, `leftmostEulerianRoot n` is a root of `eulerianUnivariate n`. -/
theorem eval_leftmostEulerianRoot {n : ℕ} (hn : 1 ≤ n) :
    (eulerianUnivariate n).eval (leftmostEulerianRoot n) = 0 := by
  have hne := roots_toFinset_eulerianUnivariate_nonempty hn
  simp only [leftmostEulerianRoot_def, hne, ↓reduceDIte]
  exact Polynomial.isRoot_of_mem_roots
    (Multiset.mem_toFinset.mp (Finset.min'_mem (eulerianUnivariate n).roots.toFinset hne))

/-- Every real root of `eulerianUnivariate n` ($1 \le n$) lies at or to the left of
`rightmostEulerianRoot n`. -/
theorem le_rightmostEulerianRoot_of_eval_eq_zero {n : ℕ} {r : ℝ} (hn : 1 ≤ n)
    (hr : (eulerianUnivariate n).eval r = 0) : r ≤ rightmostEulerianRoot n := by
  have hne := roots_toFinset_eulerianUnivariate_nonempty hn
  simp only [rightmostEulerianRoot_def, hne, ↓reduceDIte]
  exact Finset.le_max' _ r
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (eulerianUnivariate_ne_zero n)).mpr hr))

/-- Every real root of `eulerianUnivariate n` ($1 \le n$) lies at or to the right of
`leftmostEulerianRoot n`. -/
theorem leftmostEulerianRoot_le_of_eval_eq_zero {n : ℕ} {r : ℝ} (hn : 1 ≤ n)
    (hr : (eulerianUnivariate n).eval r = 0) : leftmostEulerianRoot n ≤ r := by
  have hne := roots_toFinset_eulerianUnivariate_nonempty hn
  simp only [leftmostEulerianRoot_def, hne, ↓reduceDIte]
  exact Finset.min'_le _ r
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (eulerianUnivariate_ne_zero n)).mpr hr))

/-- `leftmostEulerianRoot n ≤ rightmostEulerianRoot n` for every $n \in \mathbb{N}$. -/
theorem leftmostEulerianRoot_le_rightmostEulerianRoot (n : ℕ) :
    leftmostEulerianRoot n ≤ rightmostEulerianRoot n := by
  by_cases h : (eulerianUnivariate n).roots.toFinset.Nonempty
  · simp only [leftmostEulerianRoot_def, rightmostEulerianRoot_def, h, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.max'_mem _ h)
  · simp [leftmostEulerianRoot_def, rightmostEulerianRoot_def, h]

/-- For $1 \le n$, `rightmostEulerianRoot n` is strictly negative. -/
theorem rightmostEulerianRoot_lt_zero {n : ℕ} (hn : 1 ≤ n) : rightmostEulerianRoot n < 0 :=
  neg_of_eval_eulerianUnivariate_eq_zero (eval_rightmostEulerianRoot hn)

/-- For $1 \le n$, `leftmostEulerianRoot n` is strictly negative. -/
theorem leftmostEulerianRoot_lt_zero {n : ℕ} (hn : 1 ≤ n) : leftmostEulerianRoot n < 0 :=
  neg_of_eval_eulerianUnivariate_eq_zero (eval_leftmostEulerianRoot hn)

/-- **Palindromic root-inversion**: for $1 \le n$, the leftmost and rightmost roots of
`eulerianUnivariate n` are multiplicative inverses:
`leftmostEulerianRoot n = (rightmostEulerianRoot n)⁻¹`. -/
theorem leftmostEulerianRoot_eq_inv_rightmostEulerianRoot {n : ℕ} (hn : 1 ≤ n) :
    leftmostEulerianRoot n = (rightmostEulerianRoot n)⁻¹ := by
  have hrm_neg := rightmostEulerianRoot_lt_zero hn
  have hlm_neg := leftmostEulerianRoot_lt_zero hn
  have hrm_inv_root : (eulerianUnivariate n).eval (rightmostEulerianRoot n)⁻¹ = 0 :=
    ((isSelfReciprocal_eulerianUnivariate n).eval_inv_eq_zero_iff hrm_neg.ne).mp
      (eval_rightmostEulerianRoot hn)
  have hlm_inv_root : (eulerianUnivariate n).eval (leftmostEulerianRoot n)⁻¹ = 0 :=
    ((isSelfReciprocal_eulerianUnivariate n).eval_inv_eq_zero_iff hlm_neg.ne).mp
      (eval_leftmostEulerianRoot hn)
  apply le_antisymm (leftmostEulerianRoot_le_of_eval_eq_zero hn hrm_inv_root)
  have hle := le_rightmostEulerianRoot_of_eval_eq_zero hn hlm_inv_root
  have hswap := (inv_le_inv_of_neg hrm_neg (inv_lt_zero.mpr hlm_neg)).mpr hle
  rwa [inv_inv] at hswap

/-- Dual palindromic root-inversion: `rightmostEulerianRoot n = (leftmostEulerianRoot n)⁻¹` for
$1 \le n$. -/
theorem rightmostEulerianRoot_eq_inv_leftmostEulerianRoot {n : ℕ} (hn : 1 ≤ n) :
    rightmostEulerianRoot n = (leftmostEulerianRoot n)⁻¹ := by
  rw [leftmostEulerianRoot_eq_inv_rightmostEulerianRoot hn, inv_inv]

end UnivariateRoots

end Papers.arxiv_2507_18434
