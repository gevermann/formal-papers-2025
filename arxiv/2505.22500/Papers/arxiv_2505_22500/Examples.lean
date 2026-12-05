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

public import Papers.arxiv_2505_22500.AlgebraicStructure
public import Papers.arxiv_2505_22500.OrderIdentities
public import Papers.arxiv_2505_22500.SeqA

/-!
# Deformed $q$-Bernoulli, $q$-Euler, and $q$-Genocchi Numbers and Polynomials

This module formalizes Section 4 of Ronald Orozco López, *Deformed Bivariate $q$-Appell
Polynomials* (`arXiv:2505.22500v1`), specializing the $u$-deformed bivariate $q$-Appell theory to
the Bernoulli, Euler, and Genocchi families together with intended-domain non-vacuity witnesses:

1. **$u$-Deformed $q$-Bernoulli Numbers and Polynomials**: `qBernoulliDenom`, `qBernoulliSeries`,
   `qBernoulliNum`, `deformedQBernoulliPoly`, `qBernoulliPoly`, `deformedBivariateQBernoulli`, and
   generating-function, expansion, `seqA`-scaling, homogeneous, operator, $q$-derivative, and
   complex-order addition/doubling identities.
2. **$u$-Deformed $q$-Euler Numbers and Polynomials**: `qEulerSeries`, `qEulerNum`,
   `deformedQEulerPoly`, `qEulerPoly`, `deformedBivariateQEuler`, and all parallel identities.
3. **$u$-Deformed $q$-Genocchi Numbers and Polynomials**: `qGenocchiBaseSeries` (constant term $0$),
   `qGenocchiSeriesPow`, `qGenocchiNum` (vanishing for $n < m$ and bridge to `qEulerNum`),
   polynomials `deformedQGenocchiPoly`, `qGenocchiPoly`, `deformedBivariateQGenocchi`, repaired
   Euler-paired inverse convolution, operator, $q$-derivative, and order-addition/doubling laws.
4. **Intended-Domain Non-Vacuity Witnesses**: joint hypothesis satisfiability and exact rational
   evaluations at $q = 1 / 2 \in \mathbb{C}$ and $u = 1 / 3 \in \mathbb{C}$.

## Main declarations

* `Papers.«arxiv-2505.22500».qBernoulliDenom`, `Papers.«arxiv-2505.22500».qBernoulliSeries`,
  `Papers.«arxiv-2505.22500».qBernoulliNum`, `Papers.«arxiv-2505.22500».deformedQBernoulliPoly`,
  `Papers.«arxiv-2505.22500».qBernoulliPoly`,
  `Papers.«arxiv-2505.22500».deformedBivariateQBernoulli`.
* `Papers.«arxiv-2505.22500».qEulerSeries`, `Papers.«arxiv-2505.22500».qEulerNum`,
  `Papers.«arxiv-2505.22500».deformedQEulerPoly`, `Papers.«arxiv-2505.22500».qEulerPoly`,
  `Papers.«arxiv-2505.22500».deformedBivariateQEuler`.
* `Papers.«arxiv-2505.22500».qGenocchiBaseSeries`, `Papers.«arxiv-2505.22500».qGenocchiSeriesPow`,
  `Papers.«arxiv-2505.22500».qGenocchiNum`, `Papers.«arxiv-2505.22500».qGenocchiNum_eq_qEulerNum`,
  `Papers.«arxiv-2505.22500».deformedQGenocchiPoly`, `Papers.«arxiv-2505.22500».qGenocchiPoly`,
  `Papers.«arxiv-2505.22500».deformedBivariateQGenocchi`,
  `Papers.«arxiv-2505.22500».sum_qGenocchiPoly_deformedQEulerPoly_neg`,
  `Papers.«arxiv-2505.22500».intended_domain_nonvacuity_one_half_one_third`.

## Source correspondence

* `main.tex` (`arXiv:2505.22500v1`, Section 4, lines 642--790):
  - Section 4.1 (`\label{eqn_qBerNum}`, lines 644--691): `qBernoulliDenom`, `qBernoulliSeries`,
    `qBernoulliNum`, `deformedQBernoulliPoly`, `qBernoulliPoly`, `deformedBivariateQBernoulli`,
    `qEGF_deformedQBernoulliPoly`, `eval_deformedQBernoulliPoly`, `qEGF_qBernoulliNum`,
    `qEGF_deformedBivariateQBernoulli`, `deformedBivariateQBernoulli_eq_sum_qBernoulliPoly`,
    `deformedBivariateQBernoulli_eq_sum_deformedQBernoulliPoly`,
    `deformedBivariateQBernoulli_eq_sum_seqA`, `deformedBivariateQBernoulli_eq_sum_homog`,
    `deformedHomogPoly_eq_sum_qBernoulli_neg`, `eval_deformedHomogOp_qBernoulliPoly`,
    `psDeformedHomogOp_qBernoulliSeries`, `qDeriv_deformedBivariateQBernoulli_left`,
    `qDeriv_deformedBivariateQBernoulli_right`, `deformedBivariateQBernoulli_add`,
    `deformedBivariateQBernoulli_two_mul`.
  - Section 4.2 (`\label{eqn_qEulerNum}`, lines 693--740): `qEulerSeries`, `qEulerNum`,
    `deformedQEulerPoly`, `qEulerPoly`, `deformedBivariateQEuler`, `qEGF_deformedQEulerPoly`,
    `eval_deformedQEulerPoly`, `qEGF_qEulerNum`, `qEGF_deformedBivariateQEuler`,
    `deformedBivariateQEuler_eq_sum_qEulerPoly`,
    `deformedBivariateQEuler_eq_sum_deformedQEulerPoly`, `deformedBivariateQEuler_eq_sum_seqA`,
    `deformedBivariateQEuler_eq_sum_homog`, `deformedHomogPoly_eq_sum_qEuler_neg`,
    `eval_deformedHomogOp_qEulerPoly`, `psDeformedHomogOp_qEulerSeries`,
    `qDeriv_deformedBivariateQEuler_left`, `qDeriv_deformedBivariateQEuler_right`,
    `deformedBivariateQEuler_add`, `deformedBivariateQEuler_two_mul`.
  - Section 4.3 (`\label{eqn_qGenNum}`, lines 742--789): `qGenocchiBaseSeries`,
    `qGenocchiSeriesPow`, `qGenocchiNum`, `deformedQGenocchiPoly`, `qGenocchiPoly`,
    `deformedBivariateQGenocchi`, `qEGF_deformedQGenocchiPoly`, `eval_deformedQGenocchiPoly`,
    `qEGF_qGenocchiNum`, `qEGF_deformedBivariateQGenocchi`,
    `deformedBivariateQGenocchi_eq_sum_qGenocchiPoly`,
    `deformedBivariateQGenocchi_eq_sum_deformedQGenocchiPoly`,
    `deformedBivariateQGenocchi_eq_sum_seqA`, `deformedBivariateQGenocchi_eq_sum_homog`,
    `sum_qGenocchiPoly_deformedQEulerPoly_neg`, `eval_deformedHomogOp_qGenocchiPoly`,
    `psDeformedHomogOp_qGenocchiSeriesPow`, `qDeriv_deformedBivariateQGenocchi_left`,
    `qDeriv_deformedBivariateQGenocchi_right`, `deformedBivariateQGenocchi_add`,
    `deformedBivariateQGenocchi_two_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22500

open Finset PowerSeries QAnalogue

/-! ### $u$-deformed $q$-Bernoulli numbers and polynomials -/

section QBernoulli

/-- Divided-difference series $\frac{\mathrm{e}_q(t) - 1}{t} =
\sum_{n=0}^\infty \frac{t^n}{[n+1]_q!} \in \mathbb{C}\llbracket t \rrbracket$. -/
noncomputable def qBernoulliDenom (q : ℂ) : PowerSeries ℂ := mk fun n ↦ 1 / qFactorial q (n + 1)
theorem qBernoulliDenom_def (q : ℂ) : qBernoulliDenom q = mk fun n ↦ 1 / qFactorial q (n + 1) := rfl

@[simp, grind =] theorem coeff_qBernoulliDenom (q : ℂ) (n : ℕ) :
    coeff n (qBernoulliDenom q) = 1 / qFactorial q (n + 1) := coeff_mk n _

/-- Constant coefficient of `qBernoulliDenom q` is $1$ since $[1]_q! = 1$. -/
@[simp, grind =] theorem constantCoeff_qBernoulliDenom (q : ℂ) :
    constantCoeff (qBernoulliDenom q) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_qBernoulliDenom, zero_add, qFactorial_one_right, div_one]

/-- Formal identity $t \cdot \mathrm{qBernoulliDenom}(t) = \mathrm{e}_q(t) - 1$ in
$\mathbb{C}\llbracket t \rrbracket$. -/
theorem X_mul_qBernoulliDenom (q : ℂ) : X * qBernoulliDenom q = deformedQExpSeries q 1 - 1 := by
  ext (_ | m)
  · simp
  · rw [coeff_succ_X_mul, coeff_qBernoulliDenom, map_sub, coeff_deformedQExpSeries, one_pow,
      coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_zero]

/-- Formal generating series $\mathcal{B}_q(t) = \frac{t}{\mathrm{e}_q(t) - 1}$ in
$\mathbb{C}\llbracket t \rrbracket$, defined as `(qBernoulliDenom q)⁻¹`. -/
noncomputable def qBernoulliSeries (q : ℂ) : PowerSeries ℂ := (qBernoulliDenom q)⁻¹
theorem qBernoulliSeries_def (q : ℂ) : qBernoulliSeries q = (qBernoulliDenom q)⁻¹ := rfl

/-- Constant coefficient of `qBernoulliSeries q` is $1$. -/
@[simp, grind =] theorem constantCoeff_qBernoulliSeries (q : ℂ) :
    constantCoeff (qBernoulliSeries q) = 1 := by
  rw [qBernoulliSeries_def, constantCoeff_inv, constantCoeff_qBernoulliDenom, inv_one]

/-- Nonvanishing constant coefficient of `qBernoulliSeries q`. -/
theorem constantCoeff_qBernoulliSeries_ne_zero (q : ℂ) :
    constantCoeff (qBernoulliSeries q) ≠ 0 := by simp

/-- Formal quotient relation $(\mathrm{e}_q(t) - 1) \mathcal{B}_q(t) = t$ in
$\mathbb{C}\llbracket t \rrbracket$. -/
theorem deformedQExpSeries_sub_one_mul_qBernoulliSeries (q : ℂ) :
    (deformedQExpSeries q 1 - 1) * qBernoulliSeries q = X := by
  rw [← X_mul_qBernoulliDenom, qBernoulliSeries_def, mul_assoc,
    PowerSeries.mul_inv_cancel _ (by simp), mul_one]

/-- The $q$-Bernoulli numbers $\mathrm{B}_{n,q}^{(\alpha)}$ of order $\alpha \in \mathbb{C}$. -/
noncomputable def qBernoulliNum (q α : ℂ) (n : ℕ) : ℂ :=
  seqOfQEGF q (psComplexPow (qBernoulliSeries q) α) n
theorem qBernoulliNum_def (q α : ℂ) (n : ℕ) :
    qBernoulliNum q α n = seqOfQEGF q (psComplexPow (qBernoulliSeries q) α) n := rfl

/-- The $u$-deformed $q$-Bernoulli polynomial $\mathrm{B}_{n,q}^{(\alpha)}(X; u)$. -/
noncomputable def deformedQBernoulliPoly (q u α : ℂ) (n : ℕ) : Polynomial ℂ :=
  deformedQAppellOrder q u (qBernoulliSeries q) α n
theorem deformedQBernoulliPoly_def (q u α : ℂ) (n : ℕ) :
    deformedQBernoulliPoly q u α n = deformedQAppellOrder q u (qBernoulliSeries q) α n := rfl

/-- Undeformed ($u = 1$) $q$-Bernoulli polynomial $\mathrm{B}_{n,q}^{(\alpha)}(X)$. -/
noncomputable def qBernoulliPoly (q α : ℂ) (n : ℕ) : Polynomial ℂ :=
  qAppellOrder q (qBernoulliSeries q) α n
theorem qBernoulliPoly_def (q α : ℂ) (n : ℕ) :
    qBernoulliPoly q α n = qAppellOrder q (qBernoulliSeries q) α n := rfl

/-- The $u$-deformed bivariate $q$-Bernoulli polynomial $\mathrm{B}_{n,q}^{(\alpha)}(x, y; u)$. -/
noncomputable def deformedBivariateQBernoulli (q u α : ℂ) (n : ℕ) (x y : ℂ) : ℂ :=
  deformedBivariateQAppellOrder q u (qBernoulliSeries q) α n x y
theorem deformedBivariateQBernoulli_def (q u α : ℂ) (n : ℕ) (x y : ℂ) :
    deformedBivariateQBernoulli q u α n x y =
      deformedBivariateQAppellOrder q u (qBernoulliSeries q) α n x y := rfl

/-- Formal $q$-EGF of the $u$-deformed $q$-Bernoulli polynomials. -/
theorem qEGF_deformedQBernoulliPoly {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u α x : ℂ) :
    psComplexPow (qBernoulliSeries q) α * rescale x (deformedQExpSeries q u) =
      qEGF q (fun n ↦ (deformedQBernoulliPoly q u α n).eval x) :=
  qEGF_deformedQAppellOrder hq u (qBernoulliSeries q) α x

/-- Monomial expansion of $\mathrm{B}_{n,q}^{(\alpha)}(x; u)$ in $\mathrm{B}_{k,q}^{(\alpha)}$. -/
theorem eval_deformedQBernoulliPoly (q u α : ℂ) (n : ℕ) (x : ℂ) :
    (deformedQBernoulliPoly q u α n).eval x =
      ∑ k ∈ range (n + 1),
        qBinom q n k * u ^ ((n - k).choose 2) * qBernoulliNum q α k * x ^ (n - k) :=
  eval_deformedQAppellPoly q u (qBernoulliNum q α) n x

/-- Formal $q$-EGF of the $q$-Bernoulli numbers of order $\alpha$. -/
theorem qEGF_qBernoulliNum {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (α : ℂ) :
    psComplexPow (qBernoulliSeries q) α = qEGF q (qBernoulliNum q α) :=
  (qEGF_seqOfQEGF hq (psComplexPow (qBernoulliSeries q) α)).symm

/-- Formal $q$-EGF of the $u$-deformed bivariate $q$-Bernoulli polynomials. -/
theorem qEGF_deformedBivariateQBernoulli {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u α x y : ℂ) :
    psComplexPow (qBernoulliSeries q) α * rescale x (deformedQExpSeries q 1) *
      rescale y (deformedQExpSeries q u) =
      qEGF q (fun n ↦ deformedBivariateQBernoulli q u α n x y) :=
  qEGF_deformedBivariateQAppellOrder hq u (qBernoulliSeries q) α x y

/-- Expansion of $\mathrm{B}_{n,q}^{(\alpha)}(x, y; u)$ in powers of $y$. -/
theorem deformedBivariateQBernoulli_eq_sum_qBernoulliPoly {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0)
    (u α : ℂ) (n : ℕ) (x y : ℂ) : deformedBivariateQBernoulli q u α n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * u ^ ((n - k).choose 2) *
        (qBernoulliPoly q α k).eval x * y ^ (n - k) :=
  deformedBivariateQAppell_eq_sum_qAppell hq u (qBernoulliNum q α) n x y

/-- Expansion of $\mathrm{B}_{n,q}^{(\alpha)}(x, y; u)$ in powers of $x$. -/
theorem deformedBivariateQBernoulli_eq_sum_deformedQBernoulliPoly {q : ℂ}
    (hq : ∀ n, qFactorial q n ≠ 0) (u α : ℂ) (n : ℕ) (x y : ℂ) :
    deformedBivariateQBernoulli q u α n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (deformedQBernoulliPoly q u α k).eval y * x ^ (n - k) :=
  deformedBivariateQAppell_eq_sum_deformedQAppell hq u (qBernoulliNum q α) n x y

/-- Scaling expansion of $\mathrm{B}_{n,q}^{(\alpha)}(x, y; u)$ via $\mathrm{A}_{k,q}(a; u)$. -/
theorem deformedBivariateQBernoulli_eq_sum_seqA {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0)
    (a : ℂ) {u : ℂ} (hu : u ≠ 0) (α : ℂ) (n : ℕ) (x y : ℂ) :
    deformedBivariateQBernoulli q u α n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * u ^ (k.choose 2) * seqA q a u k * y ^ k *
        deformedBivariateQBernoulli q u α (n - k) x (a * y) :=
  deformedBivariateQAppell_eq_sum_seqA hq a hu (qBernoulliNum q α) n x y

/-- Expansion of $\mathrm{B}_{n,q}^{(\alpha)}(x, y; u)$ in `deformedHomogPoly`. -/
theorem deformedBivariateQBernoulli_eq_sum_homog (q u α : ℂ) (n : ℕ) (x y : ℂ) :
    deformedBivariateQBernoulli q u α n x y =
      ∑ k ∈ range (n + 1),
        qBinom q n k * qBernoulliNum q α k * deformedHomogPoly q u (n - k) x y :=
  deformedBivariateQAppell_eq_sum_homog q u (qBernoulliNum q α) n x y

/-- Inverse-order $q$-Bernoulli convolution recovering $\mathrm{R}_n(x, y; u \mid q)$. -/
theorem deformedHomogPoly_eq_sum_qBernoulli_neg {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0)
    (u α : ℂ) (n : ℕ) (x y : ℂ) : deformedHomogPoly q u n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (qBernoulliPoly q α k).eval x *
        (deformedQBernoulliPoly q u (-α) (n - k)).eval y :=
  deformedHomogPoly_eq_sum_order_neg hq u (constantCoeff_qBernoulliSeries_ne_zero q) α n x y

/-- Action of $\mathrm{T}(y D_q \mid u)$ on $\mathrm{B}_{n,q}^{(\alpha)}(X)$ evaluated at $x$. -/
theorem eval_deformedHomogOp_qBernoulliPoly (q u α : ℂ) (n : ℕ) (x y : ℂ) :
    (deformedHomogOp q u y (qBernoulliPoly q α n)).eval x =
      deformedBivariateQBernoulli q u α n x y :=
  eval_deformedHomogOp_qAppellPoly q u (qBernoulliNum q α) n x y

/-- Formal operator identity for $\mathrm{T}(y D_q \mid u)$ on
$\mathcal{B}_q(t)^\alpha \mathrm{e}_q(t X)$ in `(Polynomial ℂ)⟦t⟧`. -/
theorem psDeformedHomogOp_qBernoulliSeries {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u y α : ℂ) :
    psDeformedHomogOp q u y
        (psPolyConst (psComplexPow (qBernoulliSeries q) α) * littleQExpPolyX q) =
      psPolyConst (psComplexPow (qBernoulliSeries q) α) * littleQExpPolyX q *
        psPolyConst (rescale y (deformedQExpSeries q u)) :=
  psDeformedHomogOp_mul_littleQExpPolyX hq u y (psComplexPow (qBernoulliSeries q) α)

/-- Partial Jackson $q$-derivative of $\mathrm{B}_{n,q}^{(\alpha)}(x, y; u)$ with respect to $x$. -/
theorem qDeriv_deformedBivariateQBernoulli_left {q : ℂ} (hq1 : q ≠ 1)
    (hq : ∀ n, qFactorial q n ≠ 0) (u α : ℂ) (n : ℕ) (x y : ℂ) :
    QCalculus.qDeriv q (fun t ↦ deformedBivariateQBernoulli q u α n t y) x =
      qInt q n * deformedBivariateQBernoulli q u α (n - 1) x y :=
  qDeriv_deformedBivariateQAppell_left hq1 hq u (qBernoulliNum q α) n x y

/-- Partial Jackson $q$-derivative of $\mathrm{B}_{n,q}^{(\alpha)}(x, y; u)$ with respect to $y$. -/
theorem qDeriv_deformedBivariateQBernoulli_right {q : ℂ} (hq1 : q ≠ 1)
    (hq : ∀ n, qFactorial q n ≠ 0) (u α : ℂ) (n : ℕ) (x y : ℂ) :
    QCalculus.qDeriv q (fun t ↦ deformedBivariateQBernoulli q u α n x t) y =
      qInt q n * deformedBivariateQBernoulli q u α (n - 1) x (u * y) :=
  qDeriv_deformedBivariateQAppell_right hq1 hq u (qBernoulliNum q α) n x y

/-- Complex-order addition identity for $\mathrm{B}_{n,q}^{(\alpha + \beta)}(x, y; u)$. -/
theorem deformedBivariateQBernoulli_add {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u α β : ℂ)
    (n : ℕ) (x y : ℂ) : deformedBivariateQBernoulli q u (α + β) n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (qBernoulliPoly q α k).eval x *
        (deformedQBernoulliPoly q u β (n - k)).eval y :=
  deformedBivariateQAppellOrder_add hq u (constantCoeff_qBernoulliSeries_ne_zero q) α β n x y

/-- Complex-order doubling identity for $\mathrm{B}_{n,q}^{(2 \alpha)}(x, y; u)$. -/
theorem deformedBivariateQBernoulli_two_mul {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u α : ℂ)
    (n : ℕ) (x y : ℂ) : deformedBivariateQBernoulli q u (2 * α) n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (qBernoulliPoly q α k).eval x *
        (deformedQBernoulliPoly q u α (n - k)).eval y :=
  deformedBivariateQAppellOrder_two_mul hq u (constantCoeff_qBernoulliSeries_ne_zero q) α n x y

end QBernoulli

/-! ### $u$-deformed $q$-Euler numbers and polynomials -/

section QEuler

/-- Formal generating series $\mathcal{E}_q(t) = \frac{2}{\mathrm{e}_q(t) + 1}$ in
$\mathbb{C}\llbracket t \rrbracket$. -/
noncomputable def qEulerSeries (q : ℂ) : PowerSeries ℂ := C 2 * (deformedQExpSeries q 1 + 1)⁻¹
theorem qEulerSeries_def (q : ℂ) : qEulerSeries q = C 2 * (deformedQExpSeries q 1 + 1)⁻¹ := rfl

/-- Constant coefficient of `qEulerSeries q` is $1$ since $\mathrm{e}_q(0) + 1 = 2 \ne 0$. -/
@[simp, grind =] theorem constantCoeff_qEulerSeries (q : ℂ) :
    constantCoeff (qEulerSeries q) = 1 := by
  have h2 : constantCoeff (deformedQExpSeries q 1 + 1) = 2 := by
    rw [map_add, constantCoeff_deformedQExpSeries, map_one, one_add_one_eq_two]
  rw [qEulerSeries_def, map_mul, constantCoeff_C, constantCoeff_inv, h2,
    mul_inv_cancel₀ two_ne_zero]

/-- Nonvanishing constant coefficient of `qEulerSeries q`. -/
theorem constantCoeff_qEulerSeries_ne_zero (q : ℂ) : constantCoeff (qEulerSeries q) ≠ 0 := by simp

/-- Formal quotient relation $(\mathrm{e}_q(t) + 1) \mathcal{E}_q(t) = 2$ in
$\mathbb{C}\llbracket t \rrbracket$. -/
theorem deformedQExpSeries_add_one_mul_qEulerSeries (q : ℂ) :
    (deformedQExpSeries q 1 + 1) * qEulerSeries q = C 2 := by
  have hne : constantCoeff (deformedQExpSeries q 1 + 1) ≠ 0 := by
    rw [map_add, constantCoeff_deformedQExpSeries, map_one]; norm_num
  rw [qEulerSeries_def, mul_left_comm, PowerSeries.mul_inv_cancel _ hne, mul_one]

/-- The $q$-Euler numbers $\mathrm{E}_{n,q}^{(\alpha)}$ of order $\alpha \in \mathbb{C}$. -/
noncomputable def qEulerNum (q α : ℂ) (n : ℕ) : ℂ :=
  seqOfQEGF q (psComplexPow (qEulerSeries q) α) n
theorem qEulerNum_def (q α : ℂ) (n : ℕ) :
    qEulerNum q α n = seqOfQEGF q (psComplexPow (qEulerSeries q) α) n := rfl

/-- The $u$-deformed $q$-Euler polynomial $\mathrm{E}_{n,q}^{(\alpha)}(X; u)$. -/
noncomputable def deformedQEulerPoly (q u α : ℂ) (n : ℕ) : Polynomial ℂ :=
  deformedQAppellOrder q u (qEulerSeries q) α n
theorem deformedQEulerPoly_def (q u α : ℂ) (n : ℕ) :
    deformedQEulerPoly q u α n = deformedQAppellOrder q u (qEulerSeries q) α n := rfl

/-- Undeformed ($u = 1$) $q$-Euler polynomial $\mathrm{E}_{n,q}^{(\alpha)}(X)$. -/
noncomputable def qEulerPoly (q α : ℂ) (n : ℕ) : Polynomial ℂ :=
  qAppellOrder q (qEulerSeries q) α n
theorem qEulerPoly_def (q α : ℂ) (n : ℕ) :
    qEulerPoly q α n = qAppellOrder q (qEulerSeries q) α n := rfl

/-- The $u$-deformed bivariate $q$-Euler polynomial $\mathrm{E}_{n,q}^{(\alpha)}(x, y; u)$. -/
noncomputable def deformedBivariateQEuler (q u α : ℂ) (n : ℕ) (x y : ℂ) : ℂ :=
  deformedBivariateQAppellOrder q u (qEulerSeries q) α n x y
theorem deformedBivariateQEuler_def (q u α : ℂ) (n : ℕ) (x y : ℂ) :
    deformedBivariateQEuler q u α n x y =
      deformedBivariateQAppellOrder q u (qEulerSeries q) α n x y := rfl

/-- Formal $q$-EGF of the $u$-deformed $q$-Euler polynomials. -/
theorem qEGF_deformedQEulerPoly {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u α x : ℂ) :
    psComplexPow (qEulerSeries q) α * rescale x (deformedQExpSeries q u) =
      qEGF q (fun n ↦ (deformedQEulerPoly q u α n).eval x) :=
  qEGF_deformedQAppellOrder hq u (qEulerSeries q) α x

/-- Monomial expansion of $\mathrm{E}_{n,q}^{(\alpha)}(x; u)$ in $\mathrm{E}_{k,q}^{(\alpha)}$. -/
theorem eval_deformedQEulerPoly (q u α : ℂ) (n : ℕ) (x : ℂ) :
    (deformedQEulerPoly q u α n).eval x =
      ∑ k ∈ range (n + 1),
        qBinom q n k * u ^ ((n - k).choose 2) * qEulerNum q α k * x ^ (n - k) :=
  eval_deformedQAppellPoly q u (qEulerNum q α) n x

/-- Formal $q$-EGF of the $q$-Euler numbers of order $\alpha$. -/
theorem qEGF_qEulerNum {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (α : ℂ) :
    psComplexPow (qEulerSeries q) α = qEGF q (qEulerNum q α) :=
  (qEGF_seqOfQEGF hq (psComplexPow (qEulerSeries q) α)).symm

/-- Formal $q$-EGF of the $u$-deformed bivariate $q$-Euler polynomials. -/
theorem qEGF_deformedBivariateQEuler {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u α x y : ℂ) :
    psComplexPow (qEulerSeries q) α * rescale x (deformedQExpSeries q 1) *
      rescale y (deformedQExpSeries q u) =
      qEGF q (fun n ↦ deformedBivariateQEuler q u α n x y) :=
  qEGF_deformedBivariateQAppellOrder hq u (qEulerSeries q) α x y

/-- Expansion of $\mathrm{E}_{n,q}^{(\alpha)}(x, y; u)$ in powers of $y$. -/
theorem deformedBivariateQEuler_eq_sum_qEulerPoly {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0)
    (u α : ℂ) (n : ℕ) (x y : ℂ) : deformedBivariateQEuler q u α n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * u ^ ((n - k).choose 2) *
        (qEulerPoly q α k).eval x * y ^ (n - k) :=
  deformedBivariateQAppell_eq_sum_qAppell hq u (qEulerNum q α) n x y

/-- Expansion of $\mathrm{E}_{n,q}^{(\alpha)}(x, y; u)$ in powers of $x$. -/
theorem deformedBivariateQEuler_eq_sum_deformedQEulerPoly {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0)
    (u α : ℂ) (n : ℕ) (x y : ℂ) : deformedBivariateQEuler q u α n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (deformedQEulerPoly q u α k).eval y * x ^ (n - k) :=
  deformedBivariateQAppell_eq_sum_deformedQAppell hq u (qEulerNum q α) n x y

/-- Scaling expansion of $\mathrm{E}_{n,q}^{(\alpha)}(x, y; u)$ via $\mathrm{A}_{k,q}(a; u)$. -/
theorem deformedBivariateQEuler_eq_sum_seqA {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (a : ℂ)
    {u : ℂ} (hu : u ≠ 0) (α : ℂ) (n : ℕ) (x y : ℂ) : deformedBivariateQEuler q u α n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * u ^ (k.choose 2) * seqA q a u k * y ^ k *
        deformedBivariateQEuler q u α (n - k) x (a * y) :=
  deformedBivariateQAppell_eq_sum_seqA hq a hu (qEulerNum q α) n x y

/-- Expansion of $\mathrm{E}_{n,q}^{(\alpha)}(x, y; u)$ in `deformedHomogPoly`. -/
theorem deformedBivariateQEuler_eq_sum_homog (q u α : ℂ) (n : ℕ) (x y : ℂ) :
    deformedBivariateQEuler q u α n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * qEulerNum q α k * deformedHomogPoly q u (n - k) x y :=
  deformedBivariateQAppell_eq_sum_homog q u (qEulerNum q α) n x y

/-- Inverse-order $q$-Euler convolution recovering $\mathrm{R}_n(x, y; u \mid q)$. -/
theorem deformedHomogPoly_eq_sum_qEuler_neg {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u α : ℂ)
    (n : ℕ) (x y : ℂ) : deformedHomogPoly q u n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (qEulerPoly q α k).eval x *
        (deformedQEulerPoly q u (-α) (n - k)).eval y :=
  deformedHomogPoly_eq_sum_order_neg hq u (constantCoeff_qEulerSeries_ne_zero q) α n x y

/-- Action of $\mathrm{T}(y D_q \mid u)$ on $\mathrm{E}_{n,q}^{(\alpha)}(X)$ evaluated at $x$. -/
theorem eval_deformedHomogOp_qEulerPoly (q u α : ℂ) (n : ℕ) (x y : ℂ) :
    (deformedHomogOp q u y (qEulerPoly q α n)).eval x = deformedBivariateQEuler q u α n x y :=
  eval_deformedHomogOp_qAppellPoly q u (qEulerNum q α) n x y

/-- Formal operator identity for $\mathrm{T}(y D_q \mid u)$ on
$\mathcal{E}_q(t)^\alpha \mathrm{e}_q(t X)$ in `(Polynomial ℂ)⟦t⟧`. -/
theorem psDeformedHomogOp_qEulerSeries {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u y α : ℂ) :
    psDeformedHomogOp q u y (psPolyConst (psComplexPow (qEulerSeries q) α) * littleQExpPolyX q) =
      psPolyConst (psComplexPow (qEulerSeries q) α) * littleQExpPolyX q *
        psPolyConst (rescale y (deformedQExpSeries q u)) :=
  psDeformedHomogOp_mul_littleQExpPolyX hq u y (psComplexPow (qEulerSeries q) α)

/-- Partial Jackson $q$-derivative of $\mathrm{E}_{n,q}^{(\alpha)}(x, y; u)$ with respect to $x$. -/
theorem qDeriv_deformedBivariateQEuler_left {q : ℂ} (hq1 : q ≠ 1) (hq : ∀ n, qFactorial q n ≠ 0)
    (u α : ℂ) (n : ℕ) (x y : ℂ) :
    QCalculus.qDeriv q (fun t ↦ deformedBivariateQEuler q u α n t y) x =
      qInt q n * deformedBivariateQEuler q u α (n - 1) x y :=
  qDeriv_deformedBivariateQAppell_left hq1 hq u (qEulerNum q α) n x y

/-- Partial Jackson $q$-derivative of $\mathrm{E}_{n,q}^{(\alpha)}(x, y; u)$ with respect to $y$. -/
theorem qDeriv_deformedBivariateQEuler_right {q : ℂ} (hq1 : q ≠ 1) (hq : ∀ n, qFactorial q n ≠ 0)
    (u α : ℂ) (n : ℕ) (x y : ℂ) :
    QCalculus.qDeriv q (fun t ↦ deformedBivariateQEuler q u α n x t) y =
      qInt q n * deformedBivariateQEuler q u α (n - 1) x (u * y) :=
  qDeriv_deformedBivariateQAppell_right hq1 hq u (qEulerNum q α) n x y

/-- Complex-order addition identity for $\mathrm{E}_{n,q}^{(\alpha + \beta)}(x, y; u)$. -/
theorem deformedBivariateQEuler_add {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u α β : ℂ)
    (n : ℕ) (x y : ℂ) : deformedBivariateQEuler q u (α + β) n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (qEulerPoly q α k).eval x *
        (deformedQEulerPoly q u β (n - k)).eval y :=
  deformedBivariateQAppellOrder_add hq u (constantCoeff_qEulerSeries_ne_zero q) α β n x y

/-- Complex-order doubling identity for $\mathrm{E}_{n,q}^{(2 \alpha)}(x, y; u)$. -/
theorem deformedBivariateQEuler_two_mul {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u α : ℂ)
    (n : ℕ) (x y : ℂ) : deformedBivariateQEuler q u (2 * α) n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (qEulerPoly q α k).eval x *
        (deformedQEulerPoly q u α (n - k)).eval y :=
  deformedBivariateQAppellOrder_two_mul hq u (constantCoeff_qEulerSeries_ne_zero q) α n x y

end QEuler

/-! ### $u$-deformed $q$-Genocchi numbers and polynomials -/

section QGenocchi

/-- Base formal generating series $\mathcal{G}_q(t) = \frac{2 t}{\mathrm{e}_q(t) + 1}$ in
$\mathbb{C}\llbracket t \rrbracket$. -/
noncomputable def qGenocchiBaseSeries (q : ℂ) : PowerSeries ℂ :=
  C 2 * X * (deformedQExpSeries q 1 + 1)⁻¹
theorem qGenocchiBaseSeries_def (q : ℂ) :
    qGenocchiBaseSeries q = C 2 * X * (deformedQExpSeries q 1 + 1)⁻¹ := rfl

/-- Constant coefficient of `qGenocchiBaseSeries q` is $0$. -/
@[simp, grind =] theorem constantCoeff_qGenocchiBaseSeries (q : ℂ) :
    constantCoeff (qGenocchiBaseSeries q) = 0 := by simp [qGenocchiBaseSeries_def]

/-- Factorization $\mathcal{G}_q(t) = t \cdot \mathcal{E}_q(t)$ in
$\mathbb{C}\llbracket t \rrbracket$. -/
theorem qGenocchiBaseSeries_eq_X_mul_qEulerSeries (q : ℂ) :
    qGenocchiBaseSeries q = X * qEulerSeries q := by
  rw [qGenocchiBaseSeries_def, qEulerSeries_def]; ring

/-- Formal quotient relation $(\mathrm{e}_q(t) + 1) \mathcal{G}_q(t) = 2 t$ in
$\mathbb{C}\llbracket t \rrbracket$. -/
theorem deformedQExpSeries_add_one_mul_qGenocchiBaseSeries (q : ℂ) :
    (deformedQExpSeries q 1 + 1) * qGenocchiBaseSeries q = C 2 * X := by
  rw [qGenocchiBaseSeries_eq_X_mul_qEulerSeries, ← mul_assoc,
    mul_comm (deformedQExpSeries q 1 + 1) X, mul_assoc, deformedQExpSeries_add_one_mul_qEulerSeries,
    mul_comm]

/-- Non-negative integer order power $\mathcal{G}_q(t)^m =
\bigl(\frac{2 t}{\mathrm{e}_q(t) + 1}\bigr)^m \in \mathbb{C}\llbracket t \rrbracket$. -/
noncomputable def qGenocchiSeriesPow (q : ℂ) (m : ℕ) : PowerSeries ℂ := (qGenocchiBaseSeries q) ^ m
theorem qGenocchiSeriesPow_def (q : ℂ) (m : ℕ) :
    qGenocchiSeriesPow q m = (qGenocchiBaseSeries q) ^ m := rfl

/-- Factorization $\mathcal{G}_q(t)^m = t^m \cdot \mathcal{E}_q(t)^m$ via `psComplexPow`. -/
theorem qGenocchiSeriesPow_eq_X_pow_mul_qEulerSeries (q : ℂ) (m : ℕ) :
    qGenocchiSeriesPow q m = X ^ m * psComplexPow (qEulerSeries q) (m : ℂ) := by
  rw [qGenocchiSeriesPow_def, qGenocchiBaseSeries_eq_X_mul_qEulerSeries, mul_pow,
    psComplexPow_natCast (constantCoeff_qEulerSeries_ne_zero q)]

/-- The $q$-Genocchi numbers $\mathrm{G}_{n,q}^{(m)}$ of non-negative integer order $m$. -/
noncomputable def qGenocchiNum (q : ℂ) (m n : ℕ) : ℂ := seqOfQEGF q (qGenocchiSeriesPow q m) n
theorem qGenocchiNum_def (q : ℂ) (m n : ℕ) :
    qGenocchiNum q m n = seqOfQEGF q (qGenocchiSeriesPow q m) n := rfl

/-- Lower-triangular vanishing $\mathrm{G}_{n,q}^{(m)} = 0$ whenever $n < m$. -/
theorem qGenocchiNum_eq_zero_of_lt (q : ℂ) {m n : ℕ} (hnm : n < m) : qGenocchiNum q m n = 0 := by
  rw [qGenocchiNum_def, seqOfQEGF_def, qGenocchiSeriesPow_eq_X_pow_mul_qEulerSeries,
    coeff_X_pow_mul', ite_eq_right (not_le.mpr hnm), mul_zero]

@[simp, grind =] theorem qGenocchiNum_succ_zero (q : ℂ) (m : ℕ) : qGenocchiNum q (m + 1) 0 = 0 :=
  qGenocchiNum_eq_zero_of_lt q (Nat.succ_pos m)

/-- Explicit bridge $\mathrm{G}_{n,q}^{(m)} = \frac{[n]_q!}{[n-m]_q!} \mathrm{E}_{n-m,q}^{(m)}$ for
$m \le n$. -/
theorem qGenocchiNum_eq_qEulerNum {q : ℂ} (hq : ∀ k, qFactorial q k ≠ 0) {m n : ℕ} (hmn : m ≤ n) :
    qGenocchiNum q m n = (qFactorial q n / qFactorial q (n - m)) * qEulerNum q (m : ℂ) (n - m) := by
  rw [qGenocchiNum_def, qEulerNum_def, seqOfQEGF_def, seqOfQEGF_def,
    qGenocchiSeriesPow_eq_X_pow_mul_qEulerSeries, coeff_X_pow_mul', ite_eq_left hmn]
  field_simp [hq (n - m)]

/-- At order $m = 1$ and index $n = 1$, $\mathrm{G}_{1,q}^{(1)} = 1$ for all $q \in \mathbb{C}$. -/
@[simp, grind =] theorem qGenocchiNum_one_one (q : ℂ) : qGenocchiNum q 1 1 = 1 := by
  rw [qGenocchiNum_def, seqOfQEGF_def, qGenocchiSeriesPow_def, pow_one,
    qGenocchiBaseSeries_eq_X_mul_qEulerSeries, coeff_succ_X_mul, qFactorial_one_right, one_mul,
    coeff_zero_eq_constantCoeff, constantCoeff_qEulerSeries]

/-- The $u$-deformed $q$-Genocchi polynomial $\mathrm{G}_{n,q}^{(m)}(X; u)$ of order $m$. -/
noncomputable def deformedQGenocchiPoly (q u : ℂ) (m n : ℕ) : Polynomial ℂ :=
  deformedQAppellPoly q u (qGenocchiNum q m) n
theorem deformedQGenocchiPoly_def (q u : ℂ) (m n : ℕ) :
    deformedQGenocchiPoly q u m n = deformedQAppellPoly q u (qGenocchiNum q m) n := rfl

/-- Undeformed ($u = 1$) $q$-Genocchi polynomial $\mathrm{G}_{n,q}^{(m)}(X)$ of order $m$. -/
noncomputable def qGenocchiPoly (q : ℂ) (m n : ℕ) : Polynomial ℂ :=
  qAppellPoly q (qGenocchiNum q m) n
theorem qGenocchiPoly_def (q : ℂ) (m n : ℕ) :
    qGenocchiPoly q m n = qAppellPoly q (qGenocchiNum q m) n := rfl

/-- The $u$-deformed bivariate $q$-Genocchi polynomial $\mathrm{G}_{n,q}^{(m)}(x, y; u)$. -/
noncomputable def deformedBivariateQGenocchi (q u : ℂ) (m n : ℕ) (x y : ℂ) : ℂ :=
  deformedBivariateQAppell q u (qGenocchiNum q m) n x y
theorem deformedBivariateQGenocchi_def (q u : ℂ) (m n : ℕ) (x y : ℂ) :
    deformedBivariateQGenocchi q u m n x y =
      deformedBivariateQAppell q u (qGenocchiNum q m) n x y := rfl

/-- Formal $q$-EGF of the $q$-Genocchi numbers of order $m$. -/
theorem qEGF_qGenocchiNum {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (m : ℕ) :
    qGenocchiSeriesPow q m = qEGF q (qGenocchiNum q m) :=
  (qEGF_seqOfQEGF hq (qGenocchiSeriesPow q m)).symm

/-- Formal $q$-EGF of the $u$-deformed $q$-Genocchi polynomials. -/
theorem qEGF_deformedQGenocchiPoly {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u : ℂ) (m : ℕ) (x : ℂ) :
    qGenocchiSeriesPow q m * rescale x (deformedQExpSeries q u) =
      qEGF q (fun n ↦ (deformedQGenocchiPoly q u m n).eval x) := by
  rw [qEGF_qGenocchiNum hq, qEGF_deformedQAppellPoly hq]; rfl

/-- Monomial expansion of $\mathrm{G}_{n,q}^{(m)}(x; u)$ in $\mathrm{G}_{k,q}^{(m)}$. -/
theorem eval_deformedQGenocchiPoly (q u : ℂ) (m n : ℕ) (x : ℂ) :
    (deformedQGenocchiPoly q u m n).eval x =
      ∑ k ∈ range (n + 1),
        qBinom q n k * u ^ ((n - k).choose 2) * qGenocchiNum q m k * x ^ (n - k) :=
  eval_deformedQAppellPoly q u (qGenocchiNum q m) n x

/-- Formal $q$-EGF of the $u$-deformed bivariate $q$-Genocchi polynomials. -/
theorem qEGF_deformedBivariateQGenocchi {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u : ℂ) (m : ℕ)
    (x y : ℂ) : qGenocchiSeriesPow q m * rescale x (deformedQExpSeries q 1) *
      rescale y (deformedQExpSeries q u) =
      qEGF q (fun n ↦ deformedBivariateQGenocchi q u m n x y) := by
  rw [qEGF_qGenocchiNum hq, qEGF_deformedBivariateQAppell hq]; rfl

/-- Expansion of $\mathrm{G}_{n,q}^{(m)}(x, y; u)$ in powers of $y$. -/
theorem deformedBivariateQGenocchi_eq_sum_qGenocchiPoly {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0)
    (u : ℂ) (m n : ℕ) (x y : ℂ) : deformedBivariateQGenocchi q u m n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * u ^ ((n - k).choose 2) *
        (qGenocchiPoly q m k).eval x * y ^ (n - k) :=
  deformedBivariateQAppell_eq_sum_qAppell hq u (qGenocchiNum q m) n x y

/-- Expansion of $\mathrm{G}_{n,q}^{(m)}(x, y; u)$ in powers of $x$. -/
theorem deformedBivariateQGenocchi_eq_sum_deformedQGenocchiPoly {q : ℂ}
    (hq : ∀ n, qFactorial q n ≠ 0) (u : ℂ) (m n : ℕ) (x y : ℂ) :
    deformedBivariateQGenocchi q u m n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (deformedQGenocchiPoly q u m k).eval y * x ^ (n - k) :=
  deformedBivariateQAppell_eq_sum_deformedQAppell hq u (qGenocchiNum q m) n x y

/-- Scaling expansion of $\mathrm{G}_{n,q}^{(m)}(x, y; u)$ via $\mathrm{A}_{k,q}(a; u)$. -/
theorem deformedBivariateQGenocchi_eq_sum_seqA {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (a : ℂ)
    {u : ℂ} (hu : u ≠ 0) (m n : ℕ) (x y : ℂ) : deformedBivariateQGenocchi q u m n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * u ^ (k.choose 2) * seqA q a u k * y ^ k *
        deformedBivariateQGenocchi q u m (n - k) x (a * y) :=
  deformedBivariateQAppell_eq_sum_seqA hq a hu (qGenocchiNum q m) n x y

/-- Expansion of $\mathrm{G}_{n,q}^{(m)}(x, y; u)$ in `deformedHomogPoly`. -/
theorem deformedBivariateQGenocchi_eq_sum_homog (q u : ℂ) (m n : ℕ) (x y : ℂ) :
    deformedBivariateQGenocchi q u m n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * qGenocchiNum q m k * deformedHomogPoly q u (n - k) x y :=
  deformedBivariateQAppell_eq_sum_homog q u (qGenocchiNum q m) n x y

/-- Inverse-convolution relation pairing $\mathrm{G}_{k,q}^{(m)}(x)$ with
$\mathrm{E}_{n-k,q}^{(-m)}(y; u)$ for $m \le n$, derived from
$(t^m \mathcal{E}_q(t)^m) \mathcal{E}_q(t)^{-m} = t^m$. -/
theorem sum_qGenocchiPoly_deformedQEulerPoly_neg {q : ℂ} (hq : ∀ k, qFactorial q k ≠ 0) (u : ℂ)
    {m n : ℕ} (hmn : m ≤ n) (x y : ℂ) :
    (∑ k ∈ range (n + 1), qBinom q n k * (qGenocchiPoly q m k).eval x *
      (deformedQEulerPoly q u (-(m : ℂ)) (n - k)).eval y) =
      (qFactorial q n / qFactorial q (n - m)) * deformedHomogPoly q u (n - m) x y := by
  have hg1 : qEGF q (fun k ↦ (qGenocchiPoly q m k).eval x) =
      qGenocchiSeriesPow q m * rescale x (deformedQExpSeries q 1) :=
    (qEGF_deformedQGenocchiPoly hq 1 m x).symm
  have hgf : qEGF q (fun k ↦ (qGenocchiPoly q m k).eval x) *
      qEGF q (fun k ↦ (deformedQEulerPoly q u (-(m : ℂ)) k).eval y) =
      X ^ m * qEGF q (fun j ↦ deformedHomogPoly q u j x y) := by
    rw [hg1, ← qEGF_deformedQEulerPoly hq, qGenocchiSeriesPow_eq_X_pow_mul_qEulerSeries,
      ← qEGF_deformedHomogPoly hq]
    linear_combination (X ^ m * rescale x (deformedQExpSeries q 1) *
      rescale y (deformedQExpSeries q u)) *
        psComplexPow_mul_neg (constantCoeff_qEulerSeries_ne_zero q) (m : ℂ)
  have hcoeff := congrArg (coeff n) hgf
  rw [coeff_qEGF_mul_qEGF hq, coeff_X_pow_mul', ite_eq_left hmn, coeff_qEGF] at hcoeff
  rw [(div_eq_iff (hq n)).mp hcoeff]; ring

/-- Action of $\mathrm{T}(y D_q \mid u)$ on $\mathrm{G}_{n,q}^{(m)}(X)$ evaluated at $x$. -/
theorem eval_deformedHomogOp_qGenocchiPoly (q u : ℂ) (m n : ℕ) (x y : ℂ) :
    (deformedHomogOp q u y (qGenocchiPoly q m n)).eval x = deformedBivariateQGenocchi q u m n x y :=
  eval_deformedHomogOp_qAppellPoly q u (qGenocchiNum q m) n x y

/-- Formal operator identity for $\mathrm{T}(y D_q \mid u)$ on
$\mathcal{G}_q(t)^m \mathrm{e}_q(t X)$ in `(Polynomial ℂ)⟦t⟧`. -/
theorem psDeformedHomogOp_qGenocchiSeriesPow {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u y : ℂ)
    (m : ℕ) : psDeformedHomogOp q u y (psPolyConst (qGenocchiSeriesPow q m) * littleQExpPolyX q) =
      psPolyConst (qGenocchiSeriesPow q m) * littleQExpPolyX q *
        psPolyConst (rescale y (deformedQExpSeries q u)) :=
  psDeformedHomogOp_mul_littleQExpPolyX hq u y (qGenocchiSeriesPow q m)

/-- Partial Jackson $q$-derivative of $\mathrm{G}_{n,q}^{(m)}(x, y; u)$ with respect to $x$. -/
theorem qDeriv_deformedBivariateQGenocchi_left {q : ℂ} (hq1 : q ≠ 1) (hq : ∀ n, qFactorial q n ≠ 0)
    (u : ℂ) (m n : ℕ) (x y : ℂ) :
    QCalculus.qDeriv q (fun t ↦ deformedBivariateQGenocchi q u m n t y) x =
      qInt q n * deformedBivariateQGenocchi q u m (n - 1) x y :=
  qDeriv_deformedBivariateQAppell_left hq1 hq u (qGenocchiNum q m) n x y

/-- Partial Jackson $q$-derivative of $\mathrm{G}_{n,q}^{(m)}(x, y; u)$ with respect to $y$. -/
theorem qDeriv_deformedBivariateQGenocchi_right {q : ℂ} (hq1 : q ≠ 1) (hq : ∀ n, qFactorial q n ≠ 0)
    (u : ℂ) (m n : ℕ) (x y : ℂ) :
    QCalculus.qDeriv q (fun t ↦ deformedBivariateQGenocchi q u m n x t) y =
      qInt q n * deformedBivariateQGenocchi q u m (n - 1) x (u * y) :=
  qDeriv_deformedBivariateQAppell_right hq1 hq u (qGenocchiNum q m) n x y

/-- Non-negative integer order-addition identity for $\mathrm{G}_{n,q}^{(m + l)}(x, y; u)$. -/
theorem deformedBivariateQGenocchi_add {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u : ℂ)
    (m l n : ℕ) (x y : ℂ) : deformedBivariateQGenocchi q u (m + l) n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (qGenocchiPoly q m k).eval x *
        (deformedQGenocchiPoly q u l (n - k)).eval y := by
  apply deformedBivariateQAppell_add_order hq u; intro k
  have hmul : qEGF q (qGenocchiNum q (m + l)) =
      qEGF q (qGenocchiNum q m) * qEGF q (qGenocchiNum q l) := by
    rw [← qEGF_qGenocchiNum hq, ← qEGF_qGenocchiNum hq, ← qEGF_qGenocchiNum hq,
      qGenocchiSeriesPow_def, qGenocchiSeriesPow_def, qGenocchiSeriesPow_def, pow_add]
  have hc := congrArg (coeff k) hmul
  rw [coeff_qEGF, coeff_qEGF_mul_qEGF hq] at hc; exact (div_left_inj₀ (hq k)).mp hc

/-- Order-doubling identity for $\mathrm{G}_{n,q}^{(2 m)}(x, y; u)$. -/
theorem deformedBivariateQGenocchi_two_mul {q : ℂ} (hq : ∀ n, qFactorial q n ≠ 0) (u : ℂ)
    (m n : ℕ) (x y : ℂ) : deformedBivariateQGenocchi q u (2 * m) n x y =
      ∑ k ∈ range (n + 1), qBinom q n k * (qGenocchiPoly q m k).eval x *
        (deformedQGenocchiPoly q u m (n - k)).eval y := by
  rw [two_mul]; exact deformedBivariateQGenocchi_add hq u m m n x y

end QGenocchi

/-! ### Concrete intended-domain non-vacuity witnesses ($q = 1 / 2$, $u = 1 / 3$) -/

section NonVacuityWitnesses

private lemma qHalf_vals :
    qFactorial (1 / 2 : ℂ) 2 = 3 / 2 ∧ qFactorial (1 / 2 : ℂ) 3 = 21 / 8 ∧
      qBinom (1 / 2 : ℂ) 2 1 = 3 / 2 := by
  have hi2 : qInt (1 / 2 : ℂ) 2 = 3 / 2 := by rw [qInt_succ, qInt_one_right]; norm_num
  have hf2 : qFactorial (1 / 2 : ℂ) 2 = 3 / 2 := by
    rw [qFactorial_succ, qFactorial_one_right, hi2]; norm_num
  refine ⟨hf2, ?_, by rw [qBinom_one_right, hi2]⟩
  rw [qFactorial_succ, hf2, qInt_succ, hi2]; norm_num

private lemma coeff_inv_one_two {F : PowerSeries ℂ} (h0 : constantCoeff F = 1) :
    coeff 1 F⁻¹ = -coeff 1 F ∧ coeff 2 F⁻¹ = coeff 1 F ^ 2 - coeff 2 F := by
  have hmul := PowerSeries.mul_inv_cancel F (by simp [h0])
  have hc1 := congrArg (coeff 1) hmul; have hc2 := congrArg (coeff 2) hmul
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_one] at hc1
  simp only [Nat.sub_zero, Nat.sub_self, coeff_zero_eq_constantCoeff, constantCoeff_inv, h0,
    inv_one, one_mul, mul_one, coeff_one, ite_eq_right one_ne_zero] at hc1
  have h1 : coeff 1 F⁻¹ = -coeff 1 F := by linear_combination hc1
  refine ⟨h1, ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ,
    sum_range_one] at hc2
  simp only [Nat.sub_zero, Nat.sub_self, coeff_zero_eq_constantCoeff, constantCoeff_inv, h0,
    inv_one, one_mul, mul_one, h1, coeff_one, ite_eq_right (by decide : (2 : ℕ) ≠ 0)] at hc2
  linear_combination hc2

private lemma qEulerSeries_eq_inv (q : ℂ) :
    qEulerSeries q = (C (1 / 2 : ℂ) * (deformedQExpSeries q 1 + 1))⁻¹ := by
  rw [PowerSeries.mul_inv_rev, PowerSeries.C_inv, mul_comm, qEulerSeries_def]; norm_num

@[simp, grind =] theorem qBernoulliNum_one_zero (q : ℂ) : qBernoulliNum q 1 0 = 1 := by
  rw [qBernoulliNum_def, psComplexPow_one (constantCoeff_qBernoulliSeries_ne_zero q),
    seqOfQEGF_zero, constantCoeff_qBernoulliSeries]

/-- Concrete evaluation $\mathrm{B}_{1, 1/2}^{(1)} = -2 / 3$. -/
theorem qBernoulliNum_one_half_one_one : qBernoulliNum (1 / 2 : ℂ) 1 1 = -2 / 3 := by
  rw [qBernoulliNum_def, psComplexPow_one (constantCoeff_qBernoulliSeries_ne_zero _), seqOfQEGF_def,
    qBernoulliSeries_def, (coeff_inv_one_two (constantCoeff_qBernoulliDenom _)).1,
    coeff_qBernoulliDenom, qFactorial_one_right, qHalf_vals.1]; norm_num

/-- Concrete evaluation $\mathrm{B}_{2, 1/2}^{(1)} = 2 / 21$. -/
theorem qBernoulliNum_one_half_one_two : qBernoulliNum (1 / 2 : ℂ) 1 2 = 2 / 21 := by
  rw [qBernoulliNum_def, psComplexPow_one (constantCoeff_qBernoulliSeries_ne_zero _), seqOfQEGF_def,
    qBernoulliSeries_def, (coeff_inv_one_two (constantCoeff_qBernoulliDenom _)).2,
    coeff_qBernoulliDenom, coeff_qBernoulliDenom, qHalf_vals.1, qHalf_vals.2.1]; norm_num

@[simp, grind =] theorem qEulerNum_one_zero (q : ℂ) : qEulerNum q 1 0 = 1 := by
  rw [qEulerNum_def, psComplexPow_one (constantCoeff_qEulerSeries_ne_zero q), seqOfQEGF_zero,
    constantCoeff_qEulerSeries]

/-- Closed evaluation $\mathrm{E}_{1, q}^{(1)} = -1 / 2$ for every $q \in \mathbb{C}$. -/
theorem qEulerNum_one_one (q : ℂ) : qEulerNum q 1 1 = -1 / 2 := by
  have h0 : constantCoeff (C (1 / 2 : ℂ) * (deformedQExpSeries q 1 + 1)) = 1 := by
    simp [one_add_one_eq_two]
  rw [qEulerNum_def, psComplexPow_one (constantCoeff_qEulerSeries_ne_zero q), seqOfQEGF_def,
    qEulerSeries_eq_inv, (coeff_inv_one_two h0).1, coeff_C_mul, map_add, coeff_deformedQExpSeries,
    coeff_one, ite_eq_right one_ne_zero, qFactorial_one_right]; norm_num

/-- Concrete evaluation $\mathrm{E}_{2, 1/2}^{(1)} = -1 / 8$. -/
theorem qEulerNum_one_half_one_two : qEulerNum (1 / 2 : ℂ) 1 2 = -1 / 8 := by
  have h0 : constantCoeff (C (1 / 2 : ℂ) * (deformedQExpSeries (1 / 2 : ℂ) 1 + 1)) = 1 := by
    simp [one_add_one_eq_two]
  rw [qEulerNum_def, psComplexPow_one (constantCoeff_qEulerSeries_ne_zero _), seqOfQEGF_def,
    qEulerSeries_eq_inv, (coeff_inv_one_two h0).2, coeff_C_mul, coeff_C_mul, map_add, map_add,
    coeff_deformedQExpSeries, coeff_deformedQExpSeries, coeff_one, ite_eq_right one_ne_zero,
    coeff_one, ite_eq_right (by decide : (2 : ℕ) ≠ 0), qFactorial_one_right, qHalf_vals.1]; norm_num

/-- Concrete evaluation $\mathrm{G}_{1, 1/2}^{(1)} = 1$. -/
theorem qGenocchiNum_one_half_one_one : qGenocchiNum (1 / 2 : ℂ) 1 1 = 1 := qGenocchiNum_one_one _

/-- Concrete evaluation $\mathrm{G}_{2, 1/2}^{(1)} = -3 / 4$. -/
theorem qGenocchiNum_one_half_one_two : qGenocchiNum (1 / 2 : ℂ) 1 2 = -3 / 4 := by
  have hq := QCalculus.qFactorial_ne_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
  rw [qGenocchiNum_eq_qEulerNum hq (by decide : 1 ≤ 2), qHalf_vals.1, qFactorial_one_right]
  simp only [Nat.cast_one, Nat.reduceSub, qEulerNum_one_one]; norm_num

private lemma homog_vals :
    deformedHomogPoly (1 / 2 : ℂ) (1 / 3 : ℂ) 0 1 1 = 1 ∧
      deformedHomogPoly (1 / 2 : ℂ) (1 / 3 : ℂ) 1 1 1 = 2 ∧
      deformedHomogPoly (1 / 2 : ℂ) (1 / 3 : ℂ) 2 1 1 = 17 / 6 := by
  refine ⟨by rw [deformedHomogPoly_def, sum_range_one]; simp, ?_, ?_⟩
  · rw [deformedHomogPoly_def, sum_range_succ, sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, qBinom_zero_right, qBinom_self, one_pow, mul_one]
    norm_num
  · rw [deformedHomogPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, qBinom_zero_right, qHalf_vals.2.2, qBinom_self,
      one_pow, mul_one]; norm_num

/-- Concrete bivariate evaluation $\mathrm{B}_{2, 1/2}^{(1)}(1, 1; 1 / 3) = 13 / 14$. -/
theorem deformedBivariateQBernoulli_one_half_witness :
    deformedBivariateQBernoulli (1 / 2 : ℂ) (1 / 3 : ℂ) 1 2 1 1 = 13 / 14 := by
  rw [deformedBivariateQBernoulli_eq_sum_homog, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, qBinom_zero_right, qHalf_vals.2.2, qBinom_self,
    qBernoulliNum_one_zero, qBernoulliNum_one_half_one_one, qBernoulliNum_one_half_one_two,
    homog_vals.1, homog_vals.2.1, homog_vals.2.2]; norm_num

/-- Concrete bivariate evaluation $\mathrm{E}_{2, 1/2}^{(1)}(1, 1; 1 / 3) = 29 / 24$. -/
theorem deformedBivariateQEuler_one_half_witness :
    deformedBivariateQEuler (1 / 2 : ℂ) (1 / 3 : ℂ) 1 2 1 1 = 29 / 24 := by
  rw [deformedBivariateQEuler_eq_sum_homog, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, qBinom_zero_right, qHalf_vals.2.2, qBinom_self,
    qEulerNum_one_zero, qEulerNum_one_one, qEulerNum_one_half_one_two, homog_vals.1,
    homog_vals.2.1, homog_vals.2.2]; norm_num

local instance instFactQFactorialOneHalf :
    Fact (∀ n : ℕ, qFactorial (1 / 2 : ℂ) n ≠ 0) :=
  ⟨QCalculus.qFactorial_ne_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)⟩

local instance instNeZeroOneThird : NeZero (1 / 3 : ℂ) := ⟨by norm_num⟩

/-- Concrete element of $\mathfrak{A}(1/2; 1/3)$ given by the order-$1$ $u$-deformed $q$-Euler
polynomial sequence $\mathrm{E}_{n, 1/2}^{(1)}(X; 1/3)$. -/
noncomputable def deformedQEulerElemOneHalf : DeformedQAppellElem ℂ (1 / 2) (1 / 3) where
  seq := deformedQEulerPoly (1 / 2) (1 / 3) 1
  isAppell := isDeformedQAppellSeq_deformedQAppellPoly (1 / 2) (1 / 3)
    (by rw [← qEulerNum_def]; simp)

/-- Underlying sequence of `deformedQEulerElemOneHalf`. -/
theorem deformedQEulerElemOneHalf_def :
    deformedQEulerElemOneHalf.seq = deformedQEulerPoly (1 / 2) (1 / 3) 1 := rfl

/-- Concrete group-law and `determiningSeriesMulEquiv` witness on `deformedQEulerElemOneHalf` at
$q = 1 / 2 \in \mathbb{C}$, $u = 1 / 3 \in \mathbb{C}$. -/
theorem deformedQEulerElemOneHalf_group_witness :
    ((determiningSeriesMulEquiv ℂ (1 / 2) (1 / 3) deformedQEulerElemOneHalf :
        (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = qEulerSeries (1 / 2) ∧
      deformedQEulerElemOneHalf⁻¹ * deformedQEulerElemOneHalf = 1 := by
  refine ⟨?_, inv_mul_cancel deformedQEulerElemOneHalf⟩
  rw [determiningSeriesMulEquiv_apply_val, deformedQEulerElemOneHalf_def]
  have heval : (fun n ↦ (deformedQEulerPoly (1 / 2) (1 / 3) 1 n).eval 0) =
      qEulerNum (1 / 2) 1 := funext fun n ↦ eval_deformedQAppellPoly_zero _ _ _ n
  rw [heval, ← qEGF_qEulerNum instFactQFactorialOneHalf.out,
    psComplexPow_one (constantCoeff_qEulerSeries_ne_zero _)]

/-- Joint intended-domain non-vacuity witness at $q = 1 / 2 \in \mathbb{C}$ and
$u = 1 / 3 \in \mathbb{C}$. -/
theorem intended_domain_nonvacuity_one_half_one_third :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ (∀ n : ℕ, qFactorial (1 / 2 : ℂ) n ≠ 0) ∧
      (1 / 2 : ℂ) ≠ 1 ∧ (1 / 3 : ℂ) ≠ 0 ∧
      qBernoulliNum (1 / 2 : ℂ) 1 1 = -2 / 3 ∧ qEulerNum (1 / 2 : ℂ) 1 1 = -1 / 2 ∧
      qGenocchiNum (1 / 2 : ℂ) 1 1 = 1 ∧
      deformedBivariateQBernoulli (1 / 2 : ℂ) (1 / 3 : ℂ) 1 2 1 1 = 13 / 14 ∧
      deformedBivariateQEuler (1 / 2 : ℂ) (1 / 3 : ℂ) 1 2 1 1 = 29 / 24 := by
  have hnorm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  exact ⟨hnorm, QCalculus.qFactorial_ne_zero_of_norm_lt_one hnorm, by norm_num, by norm_num,
    qBernoulliNum_one_half_one_one, qEulerNum_one_one _, qGenocchiNum_one_half_one_one,
    deformedBivariateQBernoulli_one_half_witness, deformedBivariateQEuler_one_half_witness⟩

end NonVacuityWitnesses

end Papers.arxiv_2505_22500
