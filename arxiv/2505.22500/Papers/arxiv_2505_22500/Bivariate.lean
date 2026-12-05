module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Bivariate
   $q$-Appell Polynomials", arXiv:2505.22500 (arXiv:2505.22500v1),
   https://arxiv.org/abs/2505.22500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22500.FormalQSeries

/-!
# Deformed Bivariate $q$-Appell Polynomials: Definitions and Generating-Series Identities

This module formalizes Definitions 1--2, Theorems 1--5, and the sequence-level Theorem 9 and
Corollaries 1--2 of Section 2.1 of Ronald Orozco López, *Deformed Bivariate $q$-Appell
Polynomials* (`arXiv:2505.22500v1`):

1. **Definitions and Explicit Expansions**: $u$-deformed univariate $q$-Appell polynomials
   $\mathrm{P}_{n,q}^{(\alpha)}(X; u)$, undeformed $q$-Appell polynomials
   $\mathrm{P}_{n,q}^{(\alpha)}(X)$, deformed homogeneous polynomials
   $\mathrm{R}_n(x, y; u \mid q)$, and $u$-deformed bivariate $q$-Appell polynomials
   $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$.
2. **Deformed $q$-Exponential Operator $\mathrm{T}(y D_q \mid u)$**: action on monomials,
   differential-operator series formula $\sum_{k \ge 0} u^{\binom{k}{2}} \frac{y^k}{[k]_q!} D_q^k$,
   action on $\mathrm{P}_{n,q}^{(\alpha)}(X)$, and formal generating-function identity on
   `(Polynomial K)⟦t⟧`.
3. **Generating-Function and Sequence-Order Convolution Identities**: expansions in powers of $y$
   and $x$, specialization at $x = 0$, and sequence-level order-addition, doubling, and inverse
   convolutions.

## Main declarations

* `Papers.«arxiv-2505.22500».deformedQAppellPoly`, `Papers.«arxiv-2505.22500».qAppellPoly`,
  `Papers.«arxiv-2505.22500».deformedHomogPoly`, `Papers.«arxiv-2505.22500».deformedHomogPolyX`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppell`,
  `Papers.«arxiv-2505.22500».deformedHomogOp`,
  `Papers.«arxiv-2505.22500».deformedHomogOp_eq_sum_polyQDeriv`.
* `Papers.«arxiv-2505.22500».qEGF_deformedQAppellPoly`,
  `Papers.«arxiv-2505.22500».qEGF_deformedBivariateQAppell`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppell_eq_sum_qAppell`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppell_eq_sum_deformedQAppell`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppell_eq_sum_homog`,
  `Papers.«arxiv-2505.22500».eval_deformedHomogOp_qAppellPoly`,
  `Papers.«arxiv-2505.22500».psDeformedHomogOp_mul_littleQExpPolyX`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppell_add_order`.

## Source correspondence

* `main.tex` (`arXiv:2505.22500v1`, Section 1 & Section 2.1):
  - Intro Eq. (`\label{eqn_dappell}`) and univariate $q$-derivative (lines 133--139):
    `qEGF_deformedQAppellPoly`, `polyQDeriv_deformedQAppellPoly`, `qDeriv_deformedQAppellPoly`.
  - Definition 1 (`\label{eqn_def_uqApp1}`), Theorem 1 (`\label{theo_iden1}`):
    `deformedQAppellPoly`, `eval_deformedQAppellPoly`, `eval_deformedQAppellPoly_zero`.
  - Definition 2 (`\label{eqn_uqApp2}`), Theorem 2 (`\label{theo_iden2}`, Eqs.
    `\label{eqn_iden21}` & `\label{eqn_iden22}`): `deformedBivariateQAppell`,
    `qEGF_deformedBivariateQAppell`, `deformedBivariateQAppell_eq_sum_qAppell`,
    `deformedBivariateQAppell_eq_sum_deformedQAppell`, `deformedBivariateQAppell_zero_left`.
  - Theorem 3 (`\label{theo_iden3}`): `deformedBivariateQAppell_eq_sum_homog`.
  - Theorem 4 (`\label{theo_iden4}`), Theorem 5 (`\label{theo_iden5}`): `deformedHomogOp`,
    `eval_deformedHomogOp_qAppellPoly`, `psDeformedHomogOp_mul_littleQExpPolyX`,
    `qEGF_deformedHomogOp`.
  - Theorem 9 (`\label{theo_iden9}`) & Corollaries 1--2 (sequence-level):
    `deformedBivariateQAppell_add_order`, `deformedBivariateQAppell_two_mul_order`,
    `deformedHomogPoly_eq_sum_add_neg`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22500

open Finset

/-! ### Algebraic definitions and operator $\mathrm{T}(y D_q \mid u)$ -/

section DeformedQAppellDefs

variable {R : Type*} [CommRing R]

/-- The $u$-deformed $q$-Appell polynomial
$\mathrm{P}_{n,q}^{(\alpha)}(X; u) =
\sum_{k=0}^n \binom{n}{k}_q u^{\binom{n-k}{2}} a_k X^{n-k} \in R[X]$. -/
noncomputable def deformedQAppellPoly (q u : R) (a : ℕ → R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial (n - k) (QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) * a k)

/-- Unfolding formula for `deformedQAppellPoly`. -/
theorem deformedQAppellPoly_def (q u : R) (a : ℕ → R) (n : ℕ) :
    deformedQAppellPoly q u a n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial (n - k) (QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) * a k) := rfl

/-- Standard ($u = 1$) $q$-Appell polynomial
$\mathrm{P}_{n,q}^{(\alpha)}(X) = \mathrm{P}_{n,q}^{(\alpha)}(X; 1)$. -/
noncomputable def qAppellPoly (q : R) (a : ℕ → R) (n : ℕ) : Polynomial R :=
  deformedQAppellPoly q 1 a n

/-- Unfolding formula for `qAppellPoly`. -/
theorem qAppellPoly_def (q : R) (a : ℕ → R) (n : ℕ) :
    qAppellPoly q a n = deformedQAppellPoly q 1 a n := rfl

/-- Deformed homogeneous polynomial
$\mathrm{R}_n(x, y; u \mid q) = \sum_{k=0}^n \binom{n}{k}_q u^{\binom{n-k}{2}} x^k y^{n-k}$. -/
def deformedHomogPoly (q u : R) (n : ℕ) (x y : R) : R :=
  ∑ k ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) * x ^ k * y ^ (n - k)

/-- Unfolding formula for `deformedHomogPoly`. -/
theorem deformedHomogPoly_def (q u : R) (n : ℕ) (x y : R) :
    deformedHomogPoly q u n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) * x ^ k * y ^ (n - k) := rfl

/-- The $u$-deformed bivariate $q$-Appell polynomial
$\mathrm{P}_{n,q}^{(\alpha)}(x, y; u) =
\sum_{k=0}^n \binom{n}{k}_q a_k \mathrm{R}_{n-k}(x, y; u \mid q)$. -/
def deformedBivariateQAppell (q u : R) (a : ℕ → R) (n : ℕ) (x y : R) : R :=
  ∑ k ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n k * a k * deformedHomogPoly q u (n - k) x y

/-- Unfolding formula for `deformedBivariateQAppell`. -/
theorem deformedBivariateQAppell_def (q u : R) (a : ℕ → R) (n : ℕ) (x y : R) :
    deformedBivariateQAppell q u a n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * a k * deformedHomogPoly q u (n - k) x y := rfl

/-- Univariate polynomial version $\mathrm{R}_n(X, y; u \mid q) \in R[X]$ of the deformed
homogeneous polynomial. -/
noncomputable def deformedHomogPolyX (q u y : R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial k (QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) * y ^ (n - k))

/-- Unfolding formula for `deformedHomogPolyX`. -/
theorem deformedHomogPolyX_def (q u y : R) (n : ℕ) :
    deformedHomogPolyX q u y n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial k
          (QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) * y ^ (n - k)) := rfl

/-- The deformed $q$-exponential operator $\mathrm{T}(y D_q \mid u)$ acting linearly on
`Polynomial R` via $\mathrm{T}(y D_q \mid u)\{X^n\} = \mathrm{R}_n(X, y; u \mid q)$. -/
noncomputable def deformedHomogOp (q u y : R) (P : Polynomial R) : Polynomial R :=
  P.sum fun k c ↦ c • deformedHomogPolyX q u y k

/-- Unfolding formula for `deformedHomogOp`. -/
theorem deformedHomogOp_def (q u y : R) (P : Polynomial R) :
    deformedHomogOp q u y P = P.sum fun k c ↦ c • deformedHomogPolyX q u y k := rfl

/-- Evaluation of `deformedQAppellPoly` at $x \in R$. -/
theorem eval_deformedQAppellPoly (q u : R) (a : ℕ → R) (n : ℕ) (x : R) :
    (deformedQAppellPoly q u a n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) * a k * x ^ (n - k) := by
  rw [deformedQAppellPoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Coefficient of $X^j$ in `deformedQAppellPoly q u a n` for $j \le n$. -/
theorem coeff_deformedQAppellPoly_of_le (q u : R) (a : ℕ → R) {n j : ℕ} (hjn : j ≤ n) :
    (deformedQAppellPoly q u a n).coeff j =
      QAnalogue.qBinom q n (n - j) * u ^ (j.choose 2) * a (n - j) := by
  rw [deformedQAppellPoly, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single (n - j)]
  · have hsub : n - (n - j) = j := by omega
    simp [hsub]
  · intro k hk hkj
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : n - k ≠ j := by omega
    simp [Polynomial.coeff_monomial, hne]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Coefficient of $X^j$ in `deformedQAppellPoly q u a n` vanishes for $n < j$. -/
theorem coeff_deformedQAppellPoly_of_lt (q u : R) (a : ℕ → R) {n j : ℕ} (hnj : n < j) :
    (deformedQAppellPoly q u a n).coeff j = 0 := by
  rw [deformedQAppellPoly, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : n - k ≠ j := by omega
  simp [Polynomial.coeff_monomial, hne]

/-- Degree bound `(deformedQAppellPoly q u a n).natDegree ≤ n`. -/
theorem natDegree_deformedQAppellPoly_le (q u : R) (a : ℕ → R) (n : ℕ) :
    (deformedQAppellPoly q u a n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦
    coeff_deformedQAppellPoly_of_lt q u a hj

/-- At $x = 0$, $\mathrm{P}_{n,q}^{(\alpha)}(0; u) = a_n$. -/
@[simp, grind =]
theorem eval_deformedQAppellPoly_zero (q u : R) (a : ℕ → R) (n : ℕ) :
    (deformedQAppellPoly q u a n).eval 0 = a n := by
  rw [eval_deformedQAppellPoly, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- Algebraic Jackson $q$-derivative of `deformedQAppellPoly`:
$D_q \mathrm{P}_{n,q}(X; u) = [n]_q \mathrm{P}_{n-1,q}(u X; u)$. -/
theorem polyQDeriv_deformedQAppellPoly (q u : R) (a : ℕ → R) (n : ℕ) :
    QAnalogue.polyQDeriv q (deformedQAppellPoly q u a n) =
      QAnalogue.qInt q n •
        (deformedQAppellPoly q u a (n - 1)).comp (Polynomial.C u * Polynomial.X) := by
  rcases n with _ | m
  · simp [deformedQAppellPoly]
  · rw [deformedQAppellPoly, map_sum, Finset.sum_range_succ]
    simp only [Nat.sub_self, QAnalogue.polyQDeriv_monomial, QAnalogue.qInt_zero, mul_zero,
      map_zero, add_zero, Nat.add_sub_cancel]
    rw [deformedQAppellPoly, Polynomial.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    have hch : (m + 1 - k).choose 2 = (m - k).choose 2 + (m - k) := by
      rw [hsub, Nat.choose_succ_succ' (m - k) 1, Nat.choose_one_right, add_comm]
    have habs := QAnalogue.qBinom_mul_qInt_sub q m k
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_monomial, smul_eq_mul,
      show m + 1 - k - 1 = m - k by omega, hch, pow_add u ((m - k).choose 2) (m - k)]
    congr 1
    calc
      QAnalogue.qBinom q (m + 1) k * (u ^ (m - k).choose 2 * u ^ (m - k)) * a k *
          QAnalogue.qInt q (m + 1 - k)
          = (QAnalogue.qBinom q (m + 1) k * QAnalogue.qInt q (m + 1 - k)) *
              u ^ (m - k).choose 2 * a k * u ^ (m - k) := by ring
      _ = QAnalogue.qInt q (m + 1) *
            (QAnalogue.qBinom q m k * u ^ (m - k).choose 2 * a k * u ^ (m - k)) := by
          rw [habs]; ring

/-- Analytic Jackson $q$-derivative of `deformedQAppellPoly` over a nontrivially normed field:
$D_q \mathrm{P}_{n,q}(x; u) = [n]_q \mathrm{P}_{n-1,q}(u x; u)$ for $q \ne 1$. -/
theorem qDeriv_deformedQAppellPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜} (hq : q ≠ 1)
    (u : 𝕜) (a : ℕ → 𝕜) (n : ℕ) (x : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ (deformedQAppellPoly q u a n).eval t) x =
      QAnalogue.qInt q n * (deformedQAppellPoly q u a (n - 1)).eval (u * x) := by
  rw [← eval_polyQDeriv_eq_qDeriv hq, polyQDeriv_deformedQAppellPoly]
  simp [Polynomial.eval_comp]

/-- Evaluation of `qAppellPoly` at $x \in R$. -/
theorem eval_qAppellPoly (q : R) (a : ℕ → R) (n : ℕ) (x : R) :
    (qAppellPoly q a n).eval x =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * a k * x ^ (n - k) := by
  rw [qAppellPoly, eval_deformedQAppellPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one]

/-- Evaluation of `deformedHomogPolyX` at $x \in R$ recovers `deformedHomogPoly`. -/
@[simp, grind =]
theorem eval_deformedHomogPolyX (q u y : R) (n : ℕ) (x : R) :
    (deformedHomogPolyX q u y n).eval x = deformedHomogPoly q u n x y := by
  rw [deformedHomogPolyX, deformedHomogPoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_left_comm, mul_comm]

/-- `deformedHomogOp` maps `0` to `0`. -/
@[simp, grind =]
theorem deformedHomogOp_zero (q u y : R) :
    deformedHomogOp q u y (0 : Polynomial R) = 0 := by
  simp [deformedHomogOp]

/-- Additivity of `deformedHomogOp`. -/
theorem deformedHomogOp_add (q u y : R) (P Q : Polynomial R) :
    deformedHomogOp q u y (P + Q) = deformedHomogOp q u y P + deformedHomogOp q u y Q :=
  Polynomial.sum_add_index P Q _ (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _)

/-- Scalar linearity of `deformedHomogOp`. -/
theorem deformedHomogOp_smul (q u y c : R) (P : Polynomial R) :
    deformedHomogOp q u y (c • P) = c • deformedHomogOp q u y P := by
  rw [deformedHomogOp, deformedHomogOp, Polynomial.sum_smul_index' (p := P)]
  · simp only [Polynomial.sum_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, mul_smul]
  · intro k; simp

/-- Action of `deformedHomogOp` on `monomial n c`. -/
theorem deformedHomogOp_monomial (q u y : R) (n : ℕ) (c : R) :
    deformedHomogOp q u y (Polynomial.monomial n c) = c • deformedHomogPolyX q u y n := by
  rw [deformedHomogOp, Polynomial.sum_monomial_index]
  simp

/-- Action of $\mathrm{T}(y D_q \mid u)$ on monomials $X^n$:
$\mathrm{T}(y D_q \mid u)\{X^n\} = \mathrm{R}_n(X, y; u \mid q)$. -/
@[simp, grind =]
theorem deformedHomogOp_X_pow (q u y : R) (n : ℕ) :
    deformedHomogOp q u y ((Polynomial.X : Polynomial R) ^ n) = deformedHomogPolyX q u y n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, deformedHomogOp_monomial, one_smul]

/-- Finite-sum linearity of `deformedHomogOp`. -/
theorem deformedHomogOp_finset_sum {ι : Type*} (q u y : R) (s : Finset ι)
    (f : ι → Polynomial R) :
    deformedHomogOp q u y (∑ i ∈ s, f i) = ∑ i ∈ s, deformedHomogOp q u y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, deformedHomogOp_add, ih, Finset.sum_insert has]

/-- Linear expansion of $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ in the deformed homogeneous
polynomials $\mathrm{R}_{n-k}(x, y; u \mid q)$. -/
theorem deformedBivariateQAppell_eq_sum_homog (q u : R) (a : ℕ → R) (n : ℕ) (x y : R) :
    deformedBivariateQAppell q u a n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * a k * deformedHomogPoly q u (n - k) x y := rfl

/-- Order-zero specialization ($a_0 = 1$, $a_k = 0$ for $k \ge 1$):
$\mathrm{P}_{n,q}^{(0)}(x, y; u) = \mathrm{R}_n(x, y; u \mid q)$. -/
@[simp, grind =]
theorem deformedBivariateQAppell_zero_order (q u : R) (n : ℕ) (x y : R) :
    deformedBivariateQAppell q u (fun k ↦ if k = 0 then 1 else 0) n x y =
      deformedHomogPoly q u n x y := by
  rw [deformedBivariateQAppell, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [hk0]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

/-- Action of the deformed $q$-exponential operator $\mathrm{T}(y D_q \mid u)$ on the undeformed
$q$-Appell polynomial:
$\mathrm{T}(y D_q \mid u)\{\mathrm{P}_{n,q}^{(\alpha)}\}(x) =
\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$. -/
theorem eval_deformedHomogOp_qAppellPoly (q u : R) (a : ℕ → R) (n : ℕ) (x y : R) :
    (deformedHomogOp q u y (qAppellPoly q a n)).eval x =
      deformedBivariateQAppell q u a n x y := by
  rw [qAppellPoly, deformedQAppellPoly, deformedHomogOp_finset_sum, ← Polynomial.coe_evalRingHom,
    map_sum, deformedBivariateQAppell]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deformedHomogOp_monomial, one_pow, mul_one, Polynomial.coe_evalRingHom, Polynomial.eval_smul,
    eval_deformedHomogPolyX, smul_eq_mul]

end DeformedQAppellDefs

/-! ### Differential-operator representation and formal generating series -/

section FieldIdentities

variable {K : Type*} [Field K]

/-- Differential-operator series formula for $\mathrm{T}(y D_q \mid u)$:
$\mathrm{T}(y D_q \mid u) P = \sum_{k=0}^{\deg P} \frac{u^{\binom{k}{2}} y^k}{[k]_q!} D_q^k P$
when $[k]_q! \ne 0$ for all $k$. -/
theorem deformedHomogOp_eq_sum_polyQDeriv {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u y : K) (P : Polynomial K) :
    deformedHomogOp q u y P =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        (u ^ (k.choose 2) * y ^ k / QAnalogue.qFactorial q k) •
          (⇑(QAnalogue.polyQDeriv q))^[k] P := by
  have hiter_add : ∀ k : ℕ, ∀ A B : Polynomial K,
      (⇑(QAnalogue.polyQDeriv q))^[k] (A + B) =
        (⇑(QAnalogue.polyQDeriv q))^[k] A + (⇑(QAnalogue.polyQDeriv q))^[k] B := by
    intro k A B
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  have hiter_sum : ∀ N k : ℕ, ∀ f : ℕ → Polynomial K,
      (⇑(QAnalogue.polyQDeriv q))^[k] (∑ i ∈ Finset.range N, f i) =
        ∑ i ∈ Finset.range N, (⇑(QAnalogue.polyQDeriv q))^[k] (f i) := by
    intro N k f
    induction N with
    | zero =>
      have h0 : ∀ m : ℕ, (⇑(QAnalogue.polyQDeriv q))^[m] (0 : Polynomial K) = 0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_zero]
      simp [h0 k]
    | succ M ihM =>
      rw [Finset.sum_range_succ, hiter_add, ihM, Finset.sum_range_succ]
  have hgen : ∀ N : ℕ, ∀ Q : Polynomial K, Q.natDegree < N →
      deformedHomogOp q u y Q =
        ∑ k ∈ Finset.range N,
          (u ^ (k.choose 2) * y ^ k / QAnalogue.qFactorial q k) •
            (⇑(QAnalogue.polyQDeriv q))^[k] Q := by
    intro N Q hQ
    rw [Polynomial.as_sum_range' Q N hQ, deformedHomogOp_finset_sum]
    simp_rw [hiter_sum N _ (fun i ↦ Polynomial.monomial i (Q.coeff i)), Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
    rw [deformedHomogOp_monomial]
    have hiter_smul : ∀ k : ℕ,
        (⇑(QAnalogue.polyQDeriv q))^[k] (Polynomial.monomial i (Q.coeff i)) =
          Q.coeff i • (⇑(QAnalogue.polyQDeriv q))^[k] ((Polynomial.X : Polynomial K) ^ i) := by
      intro k
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
    simp_rw [hiter_smul, iterate_polyQDeriv_X_pow]
    rw [← Finset.sum_subset (Finset.range_mono hiN)]
    · rw [deformedHomogPolyX, Finset.smul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : i - (i - k) = k := by omega
      simp only [Nat.add_sub_cancel]
      rw [hsub, QAnalogue.qBinom_sub_self q hki, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.smul_eq_C_mul, smul_smul, smul_smul, smul_smul]
      congr 1
      field_simp [hq k]
    · intro k _ hki
      rw [Finset.mem_range, not_lt] at hki
      have hlt : i < k := by omega
      rw [QAnalogue.qBinom_eq_zero_of_lt q hlt, zero_mul, zero_smul, smul_zero, smul_zero]
  exact hgen (P.natDegree + 1) P (Nat.lt_succ_self _)

/-- Formal $q$-exponential generating function of the $u$-deformed $q$-Appell polynomials:
$\mathcal{A}_q(t) \mathrm{e}_q(t x, u) =
\sum_{n=0}^\infty \mathrm{P}_{n,q}^{(\alpha)}(x; u) \frac{t^n}{[n]_q!}$. -/
theorem qEGF_deformedQAppellPoly {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a : ℕ → K) (x : K) :
    qEGF q a * PowerSeries.rescale x (deformedQExpSeries q u) =
      qEGF q (fun n ↦ (deformedQAppellPoly q u a n).eval x) := by
  rw [rescale_deformedQExpSeries_eq_qEGF, qEGF_mul_qEGF hq]
  congr 1
  funext n
  rw [eval_deformedQAppellPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Formal $q$-exponential generating function of the deformed homogeneous polynomials:
$\mathrm{e}_q(t x) \mathrm{e}_q(t y, u) =
\sum_{n=0}^\infty \mathrm{R}_n(x, y; u \mid q) \frac{t^n}{[n]_q!}$. -/
theorem qEGF_deformedHomogPoly {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u x y : K) :
    PowerSeries.rescale x (deformedQExpSeries q 1) *
        PowerSeries.rescale y (deformedQExpSeries q u) =
      qEGF q (fun n ↦ deformedHomogPoly q u n x y) := by
  rw [rescale_deformedQExpSeries_eq_qEGF, rescale_deformedQExpSeries_eq_qEGF, qEGF_mul_qEGF hq]
  congr 1
  funext n
  rw [deformedHomogPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, one_mul]
  ring

/-- Formal $q$-exponential generating function of the $u$-deformed bivariate $q$-Appell
polynomials:
$\mathcal{A}_q(t) \mathrm{e}_q(t x) \mathrm{e}_q(t y, u) =
\sum_{n=0}^\infty \mathrm{P}_{n,q}^{(\alpha)}(x, y; u) \frac{t^n}{[n]_q!}$. -/
theorem qEGF_deformedBivariateQAppell {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a : ℕ → K) (x y : K) :
    qEGF q a * PowerSeries.rescale x (deformedQExpSeries q 1) *
        PowerSeries.rescale y (deformedQExpSeries q u) =
      qEGF q (fun n ↦ deformedBivariateQAppell q u a n x y) := by
  rw [mul_assoc, qEGF_deformedHomogPoly hq, qEGF_mul_qEGF hq]
  rfl

/-- Constant-in-$X$ embedding $K\llbracket t \rrbracket \to (K[X])\llbracket t \rrbracket$. -/
noncomputable def psPolyConst (F : PowerSeries K) : PowerSeries (Polynomial K) :=
  PowerSeries.map Polynomial.C F

/-- Polynomial-coefficient little $q$-exponential series
$\mathrm{e}_q(t X) = \sum_{n=0}^\infty \frac{X^n}{[n]_q!} t^n \in (K[X])\llbracket t \rrbracket$. -/
noncomputable def littleQExpPolyX (q : K) : PowerSeries (Polynomial K) :=
  PowerSeries.mk fun n ↦ Polynomial.monomial n (1 / QAnalogue.qFactorial q n)

/-- Coefficientwise action of $\mathrm{T}(y D_{q, X} \mid u)$ on `(Polynomial K)⟦t⟧`. -/
noncomputable def psDeformedHomogOp (q u y : K)
    (Φ : PowerSeries (Polynomial K)) : PowerSeries (Polynomial K) :=
  PowerSeries.mk fun n ↦ deformedHomogOp q u y (PowerSeries.coeff n Φ)

/-- Left linearity of `psDeformedHomogOp` under multiplication by scalar $t$-series
`psPolyConst F`. -/
theorem psDeformedHomogOp_psPolyConst_mul (q u y : K) (F : PowerSeries K)
    (Φ : PowerSeries (Polynomial K)) :
    psDeformedHomogOp q u y (psPolyConst F * Φ) =
      psPolyConst F * psDeformedHomogOp q u y Φ := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [psDeformedHomogOp, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    deformedHomogOp_finset_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [psPolyConst, PowerSeries.coeff_map, psDeformedHomogOp, PowerSeries.coeff_mk,
    ← Polynomial.smul_eq_C_mul, deformedHomogOp_smul]

/-- Action of `psDeformedHomogOp` on $\mathrm{e}_q(t X)$ produces
$\mathrm{e}_q(t X) \mathrm{e}_q(t y, u)$ in `(Polynomial K)⟦t⟧`. -/
theorem psDeformedHomogOp_littleQExpPolyX {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u y : K) :
    psDeformedHomogOp q u y (littleQExpPolyX q) =
      littleQExpPolyX q * psPolyConst (PowerSeries.rescale y (deformedQExpSeries q u)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [psDeformedHomogOp, PowerSeries.coeff_mk, littleQExpPolyX, PowerSeries.coeff_mk,
    deformedHomogOp_monomial, deformedHomogPolyX, Finset.smul_sum,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [psPolyConst, PowerSeries.coeff_map, PowerSeries.coeff_mk,
    PowerSeries.coeff_rescale, coeff_deformedQExpSeries, ← Polynomial.monomial_zero_left,
    Polynomial.monomial_mul_monomial, add_zero, Polynomial.smul_monomial, smul_eq_mul]
  congr 1
  have hbin := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
  field_simp [hq n, hq k, hq (n - k)]
  rw [← hbin]
  ring

/-- Operator generating-function identity on `(Polynomial K)⟦t⟧`:
$\mathrm{T}(y D_q \mid u)\{\mathcal{A}(t) \mathrm{e}_q(t X)\} =
\mathcal{A}(t) \mathrm{e}_q(t X) \mathrm{e}_q(t y, u)$ for every formal power series
$\mathcal{A} \in K\llbracket t \rrbracket$. -/
theorem psDeformedHomogOp_mul_littleQExpPolyX {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u y : K) (A : PowerSeries K) :
    psDeformedHomogOp q u y (psPolyConst A * littleQExpPolyX q) =
      psPolyConst A * littleQExpPolyX q *
        psPolyConst (PowerSeries.rescale y (deformedQExpSeries q u)) := by
  rw [psDeformedHomogOp_psPolyConst_mul, psDeformedHomogOp_littleQExpPolyX hq, mul_assoc]

/-- Point-evaluated formal generating-function form of the $\mathrm{T}(y D_q \mid u)$ identity:
$\sum_{n=0}^\infty \mathrm{T}(y D_q \mid u)\{\mathrm{P}_{n,q}^{(\alpha)}\}(x) \frac{t^n}{[n]_q!} =
\mathcal{A}_q(t) \mathrm{e}_q(t x) \mathrm{e}_q(t y, u)$. -/
theorem qEGF_deformedHomogOp {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a : ℕ → K) (x y : K) :
    qEGF q (fun n ↦ (deformedHomogOp q u y (qAppellPoly q a n)).eval x) =
      qEGF q a * PowerSeries.rescale x (deformedQExpSeries q 1) *
        PowerSeries.rescale y (deformedQExpSeries q u) := by
  rw [qEGF_deformedBivariateQAppell hq]
  ext n
  simp [eval_deformedHomogOp_qAppellPoly]

/-- Expansion of $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ in powers of $y$:
$\mathrm{P}_{n,q}^{(\alpha)}(x, y; u) =
\sum_{k=0}^n \binom{n}{k}_q u^{\binom{n-k}{2}} \mathrm{P}_{k,q}^{(\alpha)}(x) y^{n-k}$. -/
theorem deformedBivariateQAppell_eq_sum_qAppell {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (a : ℕ → K) (n : ℕ) (x y : K) :
    deformedBivariateQAppell q u a n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) *
          (qAppellPoly q a k).eval x * y ^ (n - k) := by
  have hgf := qEGF_deformedBivariateQAppell hq u a x y
  rw [qEGF_deformedQAppellPoly hq 1 a x, rescale_deformedQExpSeries_eq_qEGF] at hgf
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  rw [coeff_qEGF_mul_qEGF hq, coeff_qEGF] at hcoeff
  have heq := (div_left_inj₀ (hq n)).mp hcoeff.symm
  rw [heq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [qAppellPoly]
  ring

/-- Expansion of $\mathrm{P}_{n,q}^{(\alpha)}(x, y; u)$ in powers of $x$:
$\mathrm{P}_{n,q}^{(\alpha)}(x, y; u) =
\sum_{k=0}^n \binom{n}{k}_q \mathrm{P}_{k,q}^{(\alpha)}(y; u) x^{n-k}$. -/
theorem deformedBivariateQAppell_eq_sum_deformedQAppell {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (a : ℕ → K) (n : ℕ) (x y : K) :
    deformedBivariateQAppell q u a n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (deformedQAppellPoly q u a k).eval y * x ^ (n - k) := by
  have hgf : qEGF q a * PowerSeries.rescale x (deformedQExpSeries q 1) *
      PowerSeries.rescale y (deformedQExpSeries q u) =
      (qEGF q a * PowerSeries.rescale y (deformedQExpSeries q u)) *
        PowerSeries.rescale x (deformedQExpSeries q 1) := by ring
  rw [qEGF_deformedBivariateQAppell hq, qEGF_deformedQAppellPoly hq u a y,
    rescale_deformedQExpSeries_eq_qEGF] at hgf
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  rw [coeff_qEGF_mul_qEGF hq, coeff_qEGF] at hcoeff
  have heq := (div_left_inj₀ (hq n)).mp hcoeff
  rw [heq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, one_mul]

/-- Specialization at $x = 0$:
$\mathrm{P}_{n,q}^{(\alpha)}(0, y; u) = \mathrm{P}_{n,q}^{(\alpha)}(y; u)$. -/
@[simp, grind =]
theorem deformedBivariateQAppell_zero_left {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (a : ℕ → K) (n : ℕ) (y : K) :
    deformedBivariateQAppell q u a n 0 y = (deformedQAppellPoly q u a n).eval y := by
  rw [deformedBivariateQAppell_eq_sum_deformedQAppell hq, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- Sequence-level order-addition identity:
$\mathrm{P}_{n,q}^{(\alpha + \beta)}(x, y; u) =
\sum_{k=0}^n \binom{n}{k}_q \mathrm{P}_{k,q}^{(\alpha)}(x) \mathrm{P}_{n-k,q}^{(\beta)}(y; u)$
whenever $c_n = \sum_{k=0}^n \binom{n}{k}_q a_k b_{n-k}$. -/
theorem deformedBivariateQAppell_add_order {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (a b c : ℕ → K)
    (hc : ∀ n : ℕ, c n = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * a k * b (n - k))
    (n : ℕ) (x y : K) :
    deformedBivariateQAppell q u c n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (qAppellPoly q a k).eval x *
          (deformedQAppellPoly q u b (n - k)).eval y := by
  have hqc : qEGF q c = qEGF q a * qEGF q b := by
    rw [qEGF_mul_qEGF hq]
    congr 1
    funext m
    exact hc m
  have hgf : qEGF q c * PowerSeries.rescale x (deformedQExpSeries q 1) *
      PowerSeries.rescale y (deformedQExpSeries q u) =
      (qEGF q a * PowerSeries.rescale x (deformedQExpSeries q 1)) *
        (qEGF q b * PowerSeries.rescale y (deformedQExpSeries q u)) := by
    rw [hqc]; ring
  rw [qEGF_deformedBivariateQAppell hq, qEGF_deformedQAppellPoly hq 1 a x,
    qEGF_deformedQAppellPoly hq u b y] at hgf
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  rw [coeff_qEGF, coeff_qEGF_mul_qEGF hq] at hcoeff
  exact (div_left_inj₀ (hq n)).mp hcoeff

/-- Sequence-level order-doubling specialization ($c = a *_q a$). -/
theorem deformedBivariateQAppell_two_mul_order {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (a c : ℕ → K)
    (hc : ∀ n : ℕ, c n = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * a k * a (n - k))
    (n : ℕ) (x y : K) :
    deformedBivariateQAppell q u c n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (qAppellPoly q a k).eval x *
          (deformedQAppellPoly q u a (n - k)).eval y :=
  deformedBivariateQAppell_add_order hq u a a c hc n x y

/-- Sequence-level inverse-order representation of $\mathrm{R}_n(x, y; u \mid q)$. -/
theorem deformedHomogPoly_eq_sum_add_neg {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (a aInv : ℕ → K)
    (hinv : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * a k * aInv (n - k)) =
        if n = 0 then 1 else 0)
    (n : ℕ) (x y : K) :
    deformedHomogPoly q u n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (qAppellPoly q a k).eval x *
          (deformedQAppellPoly q u aInv (n - k)).eval y := by
  rw [← deformedBivariateQAppell_zero_order]
  exact deformedBivariateQAppell_add_order hq u a aInv _ (fun m ↦ (hinv m).symm) n x y

end FieldIdentities

end Papers.arxiv_2505_22500
