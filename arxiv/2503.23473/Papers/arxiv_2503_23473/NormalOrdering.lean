module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Heterogeneous
   Stirling numbers and heterogeneous Bell polynomials", arXiv:2503.23473 (v1),
   https://arxiv.org/abs/2503.23473v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23473.Bell
public import Papers.arxiv_2503_23473.Stirling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Normal Ordering for the Euler Operator and Heterogeneous Bell Eigenvalues

Formalization of the Weyl-algebra and differential normal ordering identities in Section 3
("Further remarks") of Kim and Kim (`arXiv:2503.23473v1`):

- Algebraic normal ordering $\langle xD \rangle_{n, \lambda}(P) =
  \sum_{k=0}^n H_\lambda(n, k)\, X^k D^k(P)$ on polynomial rings $A[X]$ over any commutative
  ring $A$.
- Eigenvalue identity $\langle xD \rangle_{n, \lambda} e^x = e^x H_{n, \lambda}(x)$ (`\eqref{38}`).
- Analytic normal ordering $\langle xD \rangle_{n, \lambda} f(x) =
  \sum_{k=0}^n H_\lambda(n, k)\, x^k D^k f(x)$ on smooth functions $f \in C^\infty(\mathbb{R},
  \mathbb{R})$ (`\eqref{41}`), together with the plane-wave identity
  $\langle xD \rangle_{n, \lambda} e^{ixt} = e^{ixt} H_{n, \lambda}(ixt)$ used in its
  Fourier-analytic derivation (`\eqref{40}`--`\eqref{41}`).

## Main declarations

- `xDerivLin`, `degAscOp`, `xDerivLin_X_pow`, `degAscOp_xDerivLin_X_pow`,
  `degAscOp_xDerivLin_eq_sum_iteratedDerivative`: algebraic Euler operator $xD$ and normal
  ordering on $A[X]$.
- `xDerivReal`, `degAscReal`, `degAscReal_exp`, `degAscReal_eq_sum_iteratedDeriv`: real
  differential Euler operator, exponential eigenvalue identity (`\eqref{38}`), and normal
  ordering on $C^\infty(\mathbb{R}, \mathbb{R})$ (`\eqref{41}`).
- `xDerivComplex`, `degAscComplex`, `degAscComplex_exp_I_mul`: complex differential Euler
  operator and plane-wave action (`\eqref{41}`).

## Source correspondence

Source file: `main.tex` (`arXiv:2503.23473v1`, Section 3):

- Eq. `\eqref{38}`: `degAscReal_exp`, `degAscOp_xDerivLin_X_pow`.
- Eq. `\eqref{40}`, `\eqref{41}`: `degAscOp_xDerivLin_eq_sum_iteratedDerivative`,
  `degAscReal_eq_sum_iteratedDeriv`, `degAscComplex_exp_I_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_23473

open Finset Polynomial
open scoped Topology

/-! ### Algebraic normal ordering on $A[X]$ -/

section AlgebraicNormalOrdering

/-- The Euler operator $xD = X \frac{\mathrm{d}}{\mathrm{d}X}$ as an $A$-linear endomorphism of
$A[X]$ over any commutative ring $A$. -/
noncomputable def xDerivLin (A : Type*) [CommRing A] : A[X] →ₗ[A] A[X] where
  toFun P := Polynomial.X * Polynomial.derivative P
  map_add' P Q := by rw [Polynomial.derivative_add, mul_add]
  map_smul' a P := by
    rw [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      Polynomial.derivative_C_mul]
    ring

/-- The degenerate rising factorial operator
$\langle T \rangle_{n, \lambda} = \prod_{j=0}^{n-1} (T + j\lambda\,\mathrm{id})$
for an $A$-linear operator $T : V \to_A V$ over a commutative ring $A$. -/
def degAscOp {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (lam : A) (T : V →ₗ[A] V) : ℕ → V →ₗ[A] V
  | 0 => LinearMap.id
  | n + 1 => (T + ((n : A) * lam) • LinearMap.id) ∘ₗ degAscOp lam T n

/-- Unfolding identity for `degAscOp` at $0$. -/
@[simp] theorem degAscOp_zero {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (lam : A) (T : V →ₗ[A] V) :
    degAscOp lam T 0 = LinearMap.id := rfl

/-- Unfolding identity for `degAscOp` at $n + 1$. -/
@[simp] theorem degAscOp_succ {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (lam : A) (T : V →ₗ[A] V) (n : ℕ) :
    degAscOp lam T (n + 1) = (T + ((n : A) * lam) • LinearMap.id) ∘ₗ degAscOp lam T n := rfl

/-- Eigenvalue action $xD(X^k) = k X^k$ in $A[X]$. -/
theorem xDerivLin_X_pow (A : Type*) [CommRing A] (k : ℕ) :
    xDerivLin A (Polynomial.X ^ k) = (k : A) • (Polynomial.X ^ k : A[X]) := by
  cases k with
  | zero => simp [xDerivLin]
  | succ k =>
    simp only [xDerivLin, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.derivative_X_pow,
      Nat.add_sub_cancel, Nat.cast_succ, Polynomial.smul_eq_C_mul, map_add, map_natCast, map_one]
    rw [pow_succ']
    ring

/-- Monomial eigenvalue action $\langle xD \rangle_{n, \lambda}(X^k) =
\langle k \rangle_{n, \lambda} X^k$ in $A[X]$. -/
theorem degAscOp_xDerivLin_X_pow (A : Type*) [CommRing A] (lam : A) (n k : ℕ) :
    degAscOp lam (xDerivLin A) n (Polynomial.X ^ k) =
      degenerateAscFactorial lam (k : A) n • (Polynomial.X ^ k : A[X]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [degAscOp_succ, LinearMap.coe_comp, Function.comp_apply, ih, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, xDerivLin_X_pow,
      degenerateAscFactorial_succ, smul_smul, ← add_smul]

private lemma X_pow_mul_iteratedDerivative_X_pow (A : Type*) [CommRing A] (m k : ℕ) :
    (Polynomial.X : A[X]) ^ k * (Polynomial.derivative^[k] (Polynomial.X ^ m)) =
      ((descPochhammer A k).eval (m : A)) • (Polynomial.X ^ m : A[X]) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow]
    cases m with
    | zero =>
      simp
    | succ m =>
      simp only [Nat.add_sub_cancel, ← Polynomial.smul_eq_C_mul]
      have hmul : (Polynomial.derivative^[k]) (((m + 1 : ℕ) : A) • (Polynomial.X ^ m : A[X])) =
          ((m + 1 : ℕ) : A) • (Polynomial.derivative^[k] (Polynomial.X ^ m)) := by
        clear ih
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk,
            Polynomial.derivative_smul]
      rw [hmul, mul_smul_comm, pow_succ, mul_right_comm (Polynomial.X ^ k) Polynomial.X, ih m,
        smul_mul_assoc, ← pow_succ, smul_smul, descPochhammer_succ_left,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one]
      congr 1
      refine congrArg (fun t : A ↦ ((m + 1 : ℕ) : A) * (descPochhammer A k).eval t) ?_
      push_cast
      ring

/-- Algebraic normal ordering identity in $A[X]$ over any commutative ring $A$:
$\langle xD \rangle_{n, \lambda}(P) = \sum_{k=0}^n H_\lambda(n, k)\, X^k D^k(P)$. -/
theorem degAscOp_xDerivLin_eq_sum_iteratedDerivative (A : Type*) [CommRing A]
    (lam : A) (n : ℕ) (P : A[X]) :
    degAscOp lam (xDerivLin A) n P =
      ∑ k ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n k •
          ((Polynomial.X : A[X]) ^ k * (Polynomial.derivative^[k] P)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have hiter : ∀ k : ℕ,
        (Polynomial.derivative^[k] (P + Q)) =
          Polynomial.derivative^[k] P + Polynomial.derivative^[k] Q := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ihk, Polynomial.derivative_add]
    rw [map_add, ihP, ihQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hiter k, mul_add, smul_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul,
      degAscOp_xDerivLin_X_pow, degenerateAscFactorial_eq_sum_heterogeneousStirlingSecond,
      Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hiter : (Polynomial.derivative^[k] (a • (Polynomial.X ^ m : A[X]))) =
        a • (Polynomial.derivative^[k] (Polynomial.X ^ m)) := by
      clear hk
      induction k with
      | zero => rfl
      | succ j ihj =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihj,
          Polynomial.derivative_smul]
    rw [hiter, mul_smul_comm, X_pow_mul_iteratedDerivative_X_pow, smul_smul, smul_smul,
      smul_smul]
    congr 1
    ring

end AlgebraicNormalOrdering

/-! ### Analytic normal ordering on smooth functions (`\eqref{38}`, `\eqref{41}`) -/

section AnalyticNormalOrdering

/-- The real Euler differential operator $(xD)(f)(x) = x f'(x)$ on $\mathbb{R} \to \mathbb{R}$. -/
noncomputable def xDerivReal (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * deriv f x

/-- Iterated degenerate rising factorial differential operator $\langle xD \rangle_{n, \lambda}$
on $\mathbb{R} \to \mathbb{R}$. -/
noncomputable def degAscReal (lam : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => fun x ↦ xDerivReal (degAscReal lam n f) x + (n : ℝ) * lam * degAscReal lam n f x

/-- Unfolding identity for `degAscReal` at $0$. -/
@[simp] theorem degAscReal_zero (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    degAscReal lam 0 f x = f x := rfl

/-- Unfolding identity for `degAscReal` at $n + 1$. -/
@[simp] theorem degAscReal_succ (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    degAscReal lam (n + 1) f x =
      x * deriv (degAscReal lam n f) x + (n : ℝ) * lam * degAscReal lam n f x := rfl

private lemma deriv_heterogeneousBellPoly_real (lam : ℝ) (n : ℕ) (x : ℝ) :
    deriv (fun y : ℝ ↦ heterogeneousBellPoly lam y n) x =
      ∑ k ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n k * ((k : ℝ) * x ^ (k - 1)) := by
  have hd : HasDerivAt (fun y : ℝ ↦ heterogeneousBellPoly lam y n)
      (∑ k ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n k * ((k : ℝ) * x ^ (k - 1))) x := by
    simp_rw [heterogeneousBellPoly_def]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    simpa using (hasDerivAt_pow k x).const_mul (heterogeneousStirlingSecond lam n k)
  exact hd.deriv

private lemma heterogeneousBellPoly_succ_recurrence {A : Type*} [CommRing A]
    (lam x : A) (n : ℕ) :
    heterogeneousBellPoly lam x (n + 1) =
      (∑ k ∈ Finset.range (n + 1), heterogeneousStirlingSecond lam n k * (k : A) * x ^ k) +
        (x + (n : A) * lam) * heterogeneousBellPoly lam x n := by
  rw [heterogeneousBellPoly_def, Finset.sum_range_succ', heterogeneousStirlingSecond_succ_zero,
    zero_mul, add_zero, heterogeneousBellPoly_def, Finset.mul_sum]
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      heterogeneousStirlingSecond lam (n + 1) (k + 1) * x ^ (k + 1) =
    (∑ k ∈ Finset.range (n + 1), heterogeneousStirlingSecond lam n k * x ^ (k + 1)) +
    (∑ k ∈ Finset.range (n + 1),
      (k + 1 : A) * heterogeneousStirlingSecond lam n (k + 1) * x ^ (k + 1)) +
    (∑ k ∈ Finset.range (n + 1),
      (n : A) * lam * heterogeneousStirlingSecond lam n (k + 1) * x ^ (k + 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [heterogeneousStirlingSecond_succ_succ]
    ring
  rw [hsplit]
  have hlast : heterogeneousStirlingSecond lam n (n + 1) = 0 :=
    heterogeneousStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)
  have hshift1 : ∑ k ∈ Finset.range (n + 1),
      (k + 1 : A) * heterogeneousStirlingSecond lam n (k + 1) * x ^ (k + 1) =
    ∑ k ∈ Finset.range (n + 1),
      (k : A) * heterogeneousStirlingSecond lam n k * x ^ k := by
    have h1 := Finset.sum_range_succ (fun k ↦ (k : A) *
      heterogeneousStirlingSecond lam n k * x ^ k) (n + 1)
    have h2 := Finset.sum_range_succ' (fun k ↦ (k : A) *
      heterogeneousStirlingSecond lam n k * x ^ k) (n + 1)
    rw [h1, hlast, mul_zero, zero_mul, add_zero, Nat.cast_zero, zero_mul, zero_mul, add_zero] at h2
    have h2' := h2.symm
    push_cast at h2'
    exact h2'
  have hshift2 : ∑ k ∈ Finset.range (n + 1),
      (n : A) * lam * heterogeneousStirlingSecond lam n (k + 1) * x ^ (k + 1) =
    ∑ k ∈ Finset.range (n + 1),
      (n : A) * lam * heterogeneousStirlingSecond lam n k * x ^ k := by
    have h0 : (n : A) * lam * heterogeneousStirlingSecond lam n 0 * x ^ 0 = 0 := by
      cases n with
      | zero => simp
      | succ n => simp [heterogeneousStirlingSecond_succ_zero]
    have h1 := Finset.sum_range_succ (fun k ↦ (n : A) * lam *
      heterogeneousStirlingSecond lam n k * x ^ k) (n + 1)
    have h2 := Finset.sum_range_succ' (fun k ↦ (n : A) * lam *
      heterogeneousStirlingSecond lam n k * x ^ k) (n + 1)
    rw [h1, hlast, mul_zero, zero_mul, add_zero, h0, add_zero] at h2
    exact h2.symm
  rw [hshift1, hshift2]
  have h1 : (∑ k ∈ Finset.range (n + 1), heterogeneousStirlingSecond lam n k * x ^ (k + 1)) +
      (∑ k ∈ Finset.range (n + 1),
        (n : A) * lam * heterogeneousStirlingSecond lam n k * x ^ k) =
      ∑ k ∈ Finset.range (n + 1),
        (x + (n : A) * lam) * (heterogeneousStirlingSecond lam n k * x ^ k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  rw [add_assoc, add_comm (∑ k ∈ Finset.range (n + 1),
    (k : A) * heterogeneousStirlingSecond lam n k * x ^ k), ← add_assoc, h1, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Eigenvalue action $\langle xD \rangle_{n, \lambda} e^x = e^x H_{n, \lambda}(x)$
(`\eqref{38}`). -/
theorem degAscReal_exp (lam : ℝ) (n : ℕ) (x : ℝ) :
    degAscReal lam n Real.exp x = Real.exp x * heterogeneousBellPoly lam x n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfun : degAscReal lam n Real.exp = fun y ↦ Real.exp y * heterogeneousBellPoly lam y n :=
      funext ih
    have hdiff_bell : DifferentiableAt ℝ (fun y : ℝ ↦ heterogeneousBellPoly lam y n) x := by
      simp_rw [heterogeneousBellPoly_def]
      exact DifferentiableAt.fun_sum fun k _ ↦ (differentiableAt_pow k).const_mul _
    have hderiv_prod :
        deriv (fun y : ℝ ↦ Real.exp y * heterogeneousBellPoly lam y n) x =
          Real.exp x * heterogeneousBellPoly lam x n +
            Real.exp x *
              ∑ k ∈ Finset.range (n + 1),
                heterogeneousStirlingSecond lam n k * ((k : ℝ) * x ^ (k - 1)) := by
      rw [deriv_fun_mul Real.differentiableAt_exp hdiff_bell, Real.deriv_exp,
        deriv_heterogeneousBellPoly_real]
    rw [degAscReal_succ, hfun, hderiv_prod]
    have hx_sum : x * (Real.exp x * ∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k * ((k : ℝ) * x ^ (k - 1))) =
        Real.exp x * (∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k * (k : ℝ) * x ^ k) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ']
        ring
    rw [mul_add, hx_sum, heterogeneousBellPoly_succ_recurrence lam x n]
    dsimp only
    ring

/-- Normal ordering identity on $C^\infty(\mathbb{R}, \mathbb{R})$ (`\eqref{41}`):
$\langle xD \rangle_{n, \lambda} f(x) = \sum_{k=0}^n H_\lambda(n, k)\, x^k D^k f(x)$. -/
theorem degAscReal_eq_sum_iteratedDeriv (lam : ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x : ℝ) :
    degAscReal lam n f x =
      ∑ k ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n k * x ^ k * iteratedDeriv k f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfun : degAscReal lam n f = fun y ↦
        ∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k * y ^ k * iteratedDeriv k f y :=
      funext ih
    have hdiff_k : ∀ k : ℕ, DifferentiableAt ℝ (iteratedDeriv k f) x := fun k ↦
      (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_top (k : ℕ∞))).differentiableAt
    have hderiv_sum :
        deriv (fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k * y ^ k * iteratedDeriv k f y) x =
        ∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k *
            ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x +
              x ^ k * iteratedDeriv (k + 1) f x) := by
      have hd : HasDerivAt
          (fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
            heterogeneousStirlingSecond lam n k * y ^ k * iteratedDeriv k f y)
          (∑ k ∈ Finset.range (n + 1),
            heterogeneousStirlingSecond lam n k *
              ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x +
                x ^ k * iteratedDeriv (k + 1) f x)) x := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hd1 : HasDerivAt (fun y : ℝ ↦ heterogeneousStirlingSecond lam n k * y ^ k)
            (heterogeneousStirlingSecond lam n k * ((k : ℝ) * x ^ (k - 1))) x := by
          simpa using (hasDerivAt_pow k x).const_mul (heterogeneousStirlingSecond lam n k)
        have hd2 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
          rw [iteratedDeriv_succ]
          exact (hdiff_k k).hasDerivAt
        convert hd1.mul hd2 using 1
        ring
      exact hd.deriv
    rw [degAscReal_succ, hfun]
    simp only [hderiv_sum]
    have hx_mul :
        x * ∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k *
            ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x +
              x ^ k * iteratedDeriv (k + 1) f x) =
        (∑ k ∈ Finset.range (n + 1),
          (k : ℝ) * heterogeneousStirlingSecond lam n k * x ^ k * iteratedDeriv k f x) +
        (∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k * x ^ (k + 1) * iteratedDeriv (k + 1) f x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp [pow_succ']; ring
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ']
        ring
    rw [hx_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun k ↦ heterogeneousStirlingSecond lam (n + 1) k * x ^ k *
      iteratedDeriv k f x) (n + 1), heterogeneousStirlingSecond_succ_zero, zero_mul, zero_mul,
      add_zero]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam (n + 1) (k + 1) * x ^ (k + 1) *
            iteratedDeriv (k + 1) f x =
        (∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k * x ^ (k + 1) * iteratedDeriv (k + 1) f x) +
        (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℝ) + (n : ℝ) * lam) * heterogeneousStirlingSecond lam n (k + 1) *
            x ^ (k + 1) * iteratedDeriv (k + 1) f x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [heterogeneousStirlingSecond_succ_succ]
      ring
    rw [hsplit]
    have hlast : heterogeneousStirlingSecond lam n (n + 1) = 0 :=
      heterogeneousStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℝ) + (n : ℝ) * lam) * heterogeneousStirlingSecond lam n (k + 1) *
            x ^ (k + 1) * iteratedDeriv (k + 1) f x =
        ∑ k ∈ Finset.range (n + 1),
          ((k : ℝ) + (n : ℝ) * lam) * heterogeneousStirlingSecond lam n k *
            x ^ k * iteratedDeriv k f x := by
      have h0 : ((0 : ℝ) + (n : ℝ) * lam) * heterogeneousStirlingSecond lam n 0 *
          x ^ 0 * iteratedDeriv 0 f x = 0 := by
        cases n with
        | zero => simp
        | succ n => simp [heterogeneousStirlingSecond_succ_zero]
      have h1 := Finset.sum_range_succ (fun k ↦ ((k : ℝ) + (n : ℝ) * lam) *
        heterogeneousStirlingSecond lam n k * x ^ k * iteratedDeriv k f x) (n + 1)
      have h2 := Finset.sum_range_succ' (fun k ↦ ((k : ℝ) + (n : ℝ) * lam) *
        heterogeneousStirlingSecond lam n k * x ^ k * iteratedDeriv k f x) (n + 1)
      rw [h1, hlast, mul_zero, zero_mul, zero_mul, add_zero, Nat.cast_zero, h0, add_zero] at h2
      have h2' := h2.symm
      push_cast at h2'
      exact h2'
    rw [hshift]
    have hcomb :
        (∑ k ∈ Finset.range (n + 1),
          (k : ℝ) * heterogeneousStirlingSecond lam n k * x ^ k * iteratedDeriv k f x) +
        (∑ k ∈ Finset.range (n + 1),
          (n : ℝ) * lam * (heterogeneousStirlingSecond lam n k * x ^ k * iteratedDeriv k f x)) =
        ∑ k ∈ Finset.range (n + 1),
          ((k : ℝ) + (n : ℝ) * lam) * heterogeneousStirlingSecond lam n k *
            x ^ k * iteratedDeriv k f x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc
      (∑ k ∈ Finset.range (n + 1),
          (k : ℝ) * heterogeneousStirlingSecond lam n k * x ^ k * iteratedDeriv k f x) +
        (∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k * x ^ (k + 1) * iteratedDeriv (k + 1) f x) +
        (∑ k ∈ Finset.range (n + 1),
          (n : ℝ) * lam * (heterogeneousStirlingSecond lam n k * x ^ k * iteratedDeriv k f x))
          = (∑ k ∈ Finset.range (n + 1),
              heterogeneousStirlingSecond lam n k * x ^ (k + 1) * iteratedDeriv (k + 1) f x) +
            ((∑ k ∈ Finset.range (n + 1),
              (k : ℝ) * heterogeneousStirlingSecond lam n k * x ^ k * iteratedDeriv k f x) +
            (∑ k ∈ Finset.range (n + 1),
              (n : ℝ) * lam * (heterogeneousStirlingSecond lam n k * x ^ k *
                iteratedDeriv k f x))) := by abel
      _ = (∑ k ∈ Finset.range (n + 1),
            heterogeneousStirlingSecond lam n k * x ^ (k + 1) * iteratedDeriv (k + 1) f x) +
          (∑ k ∈ Finset.range (n + 1),
            ((k : ℝ) + (n : ℝ) * lam) * heterogeneousStirlingSecond lam n k *
              x ^ k * iteratedDeriv k f x) := by rw [hcomb]

/-- Complex-valued Euler differential operator $(xD)(f)(x) = x f'(x)$ on
$\mathbb{R} \to \mathbb{C}$, used in the Fourier-analytic derivation `\eqref{41}`. -/
noncomputable def xDerivComplex (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * deriv f x

/-- Iterated degenerate rising factorial operator $\langle xD \rangle_{n, \lambda}$ on
$\mathbb{R} \to \mathbb{C}$. -/
noncomputable def degAscComplex (lam : ℂ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | n + 1, f => fun x ↦
      xDerivComplex (degAscComplex lam n f) x + (n : ℂ) * lam * degAscComplex lam n f x

/-- Plane-wave action $\langle xD \rangle_{n, \lambda} e^{ixt} = e^{ixt} H_{n, \lambda}(ixt)$
in `\eqref{41}`. -/
theorem degAscComplex_exp_I_mul (lam : ℂ) (n : ℕ) (t x : ℝ) :
    degAscComplex lam n (fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))) x =
      Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
        heterogeneousBellPoly lam (Complex.I * (x : ℂ) * (t : ℂ)) n := by
  induction n generalizing x with
  | zero => simp [degAscComplex]
  | succ n ih =>
    have hfun : degAscComplex lam n (fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))) =
        fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) *
          heterogeneousBellPoly lam (Complex.I * (y : ℂ) * (t : ℂ)) n := funext ih
    have hexp_diff : DifferentiableAt ℝ
        (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (t : ℂ))) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ) * (t : ℂ))
          (Complex.I * 1 * (t : ℂ)) x :=
        ((Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).mul_const (t : ℂ))
      exact (hlin.cexp).differentiableAt
    have hexp_deriv : deriv (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (t : ℂ))) x =
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * (Complex.I * (t : ℂ)) := by
      have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ) * (t : ℂ))
          (Complex.I * (t : ℂ)) x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).mul_const (t : ℂ))
      exact (hlin.cexp).deriv
    have hbell_diff : DifferentiableAt ℝ
        (fun y : ℝ ↦ heterogeneousBellPoly lam (Complex.I * (y : ℂ) * (t : ℂ)) n) x := by
      simp_rw [heterogeneousBellPoly_def]
      refine DifferentiableAt.fun_sum fun k _ ↦ ?_
      have hlin : DifferentiableAt ℝ (fun y : ℝ ↦ Complex.I * (y : ℂ) * (t : ℂ)) x :=
        ((Complex.ofRealCLM.differentiableAt.const_mul Complex.I).mul_const (t : ℂ))
      exact (hlin.pow k).const_mul _
    have hbell_deriv :
        deriv (fun y : ℝ ↦ heterogeneousBellPoly lam (Complex.I * (y : ℂ) * (t : ℂ)) n) x =
        ∑ k ∈ Finset.range (n + 1), heterogeneousStirlingSecond lam n k *
          ((k : ℂ) * (Complex.I * (x : ℂ) * (t : ℂ)) ^ (k - 1) * (Complex.I * (t : ℂ))) := by
      have hd : HasDerivAt
          (fun y : ℝ ↦ heterogeneousBellPoly lam (Complex.I * (y : ℂ) * (t : ℂ)) n)
          (∑ k ∈ Finset.range (n + 1), heterogeneousStirlingSecond lam n k *
            ((k : ℂ) * (Complex.I * (x : ℂ) * (t : ℂ)) ^ (k - 1) * (Complex.I * (t : ℂ)))) x := by
        simp_rw [heterogeneousBellPoly_def]
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ) * (t : ℂ))
            (Complex.I * (t : ℂ)) x := by
          simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).mul_const (t : ℂ))
        simpa using (hlin.pow k).const_mul (heterogeneousStirlingSecond lam n k)
      exact hd.deriv
    have hderiv_prod :
        deriv (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) *
          heterogeneousBellPoly lam (Complex.I * (y : ℂ) * (t : ℂ)) n) x =
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * (Complex.I * (t : ℂ)) *
          heterogeneousBellPoly lam (Complex.I * (x : ℂ) * (t : ℂ)) n +
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
          ∑ k ∈ Finset.range (n + 1), heterogeneousStirlingSecond lam n k *
            ((k : ℂ) * (Complex.I * (x : ℂ) * (t : ℂ)) ^ (k - 1) * (Complex.I * (t : ℂ))) := by
      rw [deriv_fun_mul hexp_diff hbell_diff, hexp_deriv, hbell_deriv]
    simp only [degAscComplex, xDerivComplex]
    rw [hfun, hderiv_prod]
    set z : ℂ := Complex.I * (x : ℂ) * (t : ℂ)
    have hz_sum : (x : ℂ) * (Complex.exp z * ∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k * ((k : ℂ) * z ^ (k - 1) * (Complex.I * (t : ℂ)))) =
        Complex.exp z * (∑ k ∈ Finset.range (n + 1),
          heterogeneousStirlingSecond lam n k * (k : ℂ) * z ^ k) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ', z]
        ring
    rw [mul_add, hz_sum, heterogeneousBellPoly_succ_recurrence lam z n]
    dsimp only [z]
    ring

end AnalyticNormalOrdering

end Papers.arxiv_2503_23473
