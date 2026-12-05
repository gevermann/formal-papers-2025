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

public import Papers.arxiv_2503_23473.Generating
public import Papers.arxiv_2503_23473.Stirling
public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.ExponentialBell

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Heterogeneous Bell Polynomials, Dobinski-like Formula, and Spivey-like Identities

Algebraic, formal power-series, and real-analytic theory of the heterogeneous Bell polynomials
$H_{n, \lambda}(x) = \sum_{k=0}^n H_\lambda(n, k) x^k$ and heterogeneous Bell numbers
$H_{n, \lambda} = H_{n, \lambda}(1)$, including their exponential generating function,
Dobinski-like series representation, and Spivey-like convolution identities for both numbers and
polynomials.

## Main declarations

- `heterogeneousBellPoly`, `heterogeneousBellPolynomial`, `heterogeneousBellNum`,
  `heterogeneousBellPoly_zero_left`, `heterogeneousBellPoly_one_left`,
  `tendsto_heterogeneousBellPoly_zero`, `tendsto_heterogeneousBellPoly_one`: heterogeneous Bell
  polynomials and numbers, specializations to Touchard Bell polynomials ($\lambda = 0$) and
  Lah--Bell polynomials ($\lambda = 1$), and topological limits.
- `hetBellSeries`, `exp_C_mul_degExp_neg_one_rescale_neg_one_sub_one`,
  `hasSum_heterogeneousBellPoly`, `tsum_heterogeneousBellPoly`: formal and real exponential
  generating series $e^{x(e_\lambda^{-1}(-t) - 1)} = \sum_{n=0}^\infty H_{n, \lambda}(x)
  \frac{t^n}{n!}$.
- `hasSum_degenerateAscFactorial_div_factorial`, `tsum_heterogeneousBellPoly_dobinski`,
  `tsum_lahBellPoly_dobinski`, `tsum_touchardBellPoly_dobinski`: Dobinski-like series formula
  $H_{n, \lambda}(x) = e^{-x} \sum_{k=0}^\infty \frac{\langle k \rangle_{n, \lambda}}{k!} x^k$
  and specializations to Lah--Bell and Bell polynomials.
- `heterogeneousBellPoly_add`, `heterogeneousBellNum_add`, `bell_add_spivey`,
  `lahBellNum_add_spivey`: Spivey-like convolution identities for heterogeneous Bell polynomials
  and numbers and their specializations at $\lambda = 0$ and $\lambda = 1$.

## Source correspondence

Source file: `main.tex` (`arXiv:2503.23473v1`, Sections 2 and 3):

- Eq. `\eqref{25}`: `heterogeneousBellPoly`, `heterogeneousBellPolynomial`,
  `heterogeneousBellNum`.
- Eq. `\eqref{26}`, Theorem 2.9: `hetBellSeries`,
  `exp_C_mul_degExp_neg_one_rescale_neg_one_sub_one`, `hasSum_heterogeneousBellPoly`,
  `tsum_heterogeneousBellPoly`.
- Eq. `\eqref{32}`, Theorem 2.15, Remark 2.16:
  `hasSum_degenerateAscFactorial_div_factorial`, `tsum_heterogeneousBellPoly_dobinski`,
  `tsum_lahBellPoly_dobinski`, `tsum_touchardBellPoly_dobinski`.
- Eq. `\eqref{33}`--`\eqref{37}`, Theorem 2.17, Remark 2.18:
  `heterogeneousBellNum_add`, `bell_add_spivey`, `lahBellNum_add_spivey`.
- Eq. `\eqref{38}`, `\eqref{39}`, Theorem 3.1: `heterogeneousBellPoly_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_23473

open Finset Polynomial PowerSeries
open scoped Topology PowerSeries

/-! ### Heterogeneous Bell polynomials and numbers -/

section HeterogeneousBell

variable (A : Type*) [CommRing A]

/-- The heterogeneous Bell polynomial $H_{n, \lambda}(X) \in A[X]$ over a commutative ring $A$. -/
noncomputable def heterogeneousBellPolynomial (lam : A) (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (heterogeneousStirlingSecond lam n k) * Polynomial.X ^ k

/-- Unfolding identity for `heterogeneousBellPolynomial`. -/
theorem heterogeneousBellPolynomial_def (lam : A) (n : ℕ) :
    heterogeneousBellPolynomial A lam n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (heterogeneousStirlingSecond lam n k) * Polynomial.X ^ k :=
  rfl

variable {A}

/-- The heterogeneous Bell polynomial
$H_{n, \lambda}(x) = \sum_{k=0}^{n} H_\lambda(n, k)\, x^k$ in a commutative ring $A$. -/
def heterogeneousBellPoly (lam x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), heterogeneousStirlingSecond lam n k * x ^ k

/-- Unfolding identity for `heterogeneousBellPoly`. -/
theorem heterogeneousBellPoly_def (lam x : A) (n : ℕ) :
    heterogeneousBellPoly lam x n =
      ∑ k ∈ Finset.range (n + 1), heterogeneousStirlingSecond lam n k * x ^ k := rfl

/-- The $n$-th heterogeneous Bell number $H_{n, \lambda} = H_{n, \lambda}(1)$ in a commutative
ring $A$. -/
def heterogeneousBellNum (lam : A) (n : ℕ) : A :=
  heterogeneousBellPoly lam 1 n

/-- Unfolding identity for `heterogeneousBellNum`. -/
theorem heterogeneousBellNum_def (lam : A) (n : ℕ) :
    heterogeneousBellNum lam n = heterogeneousBellPoly lam 1 n := rfl

/-- Sum expression $H_{n, \lambda} = \sum_{k=0}^n H_\lambda(n, k)$. -/
theorem heterogeneousBellNum_eq_sum (lam : A) (n : ℕ) :
    heterogeneousBellNum lam n =
      ∑ k ∈ Finset.range (n + 1), heterogeneousStirlingSecond lam n k := by
  simp [heterogeneousBellNum_def, heterogeneousBellPoly_def]

/-- Bridge identifying `heterogeneousBellPoly lam x n` with `degenerateBellPoly (-lam) x n`. -/
theorem heterogeneousBellPoly_eq_degenerateBellPoly_neg (lam x : A) (n : ℕ) :
    heterogeneousBellPoly lam x n = degenerateBellPoly (-lam) x n := rfl

/-- Pointwise evaluation of `heterogeneousBellPolynomial` recovers `heterogeneousBellPoly`. -/
@[simp, grind =] theorem eval_heterogeneousBellPolynomial (lam x : A) (n : ℕ) :
    (heterogeneousBellPolynomial A lam n).eval x = heterogeneousBellPoly lam x n := by
  simp [heterogeneousBellPolynomial_def, heterogeneousBellPoly_def, Polynomial.eval_finsetSum]

/-- Coefficient of $X^k$ in `heterogeneousBellPolynomial A lam n`. -/
@[simp, grind =] theorem coeff_heterogeneousBellPolynomial (lam : A) (n k : ℕ) :
    (heterogeneousBellPolynomial A lam n).coeff k = heterogeneousStirlingSecond lam n k := by
  rw [heterogeneousBellPolynomial_def, finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (heterogeneousStirlingSecond_eq_zero_of_lt lam (by omega)).symm

/-- Base evaluation $H_{0, \lambda}(x) = 1$. -/
@[simp, grind =] theorem heterogeneousBellPoly_zero (lam x : A) :
    heterogeneousBellPoly lam x 0 = 1 := by simp [heterogeneousBellPoly_def]

/-- Degree-1 evaluation $H_{1, \lambda}(x) = x$. -/
@[simp, grind =] theorem heterogeneousBellPoly_one (lam x : A) :
    heterogeneousBellPoly lam x 1 = x := by simp [heterogeneousBellPoly_def, Finset.sum_range_succ]

/-- Evaluation at $x = 0$: $H_{n, \lambda}(0) = \delta_{n, 0}$. -/
@[simp, grind =] theorem heterogeneousBellPoly_zero_right (lam : A) (n : ℕ) :
    heterogeneousBellPoly lam 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => rw [heterogeneousBellPoly_def, Finset.sum_range_succ']; simp

/-- Ring homomorphisms preserve heterogeneous Bell polynomials. -/
theorem map_heterogeneousBellPoly {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (heterogeneousBellPoly lam x n) = heterogeneousBellPoly (f lam) (f x) n := by
  simp [heterogeneousBellPoly_def, map_heterogeneousStirlingSecond]

/-- Specialization at $\lambda = 0$: $H_{n, 0}(x) = \phi_n(x)$. -/
@[simp, grind =] theorem heterogeneousBellPoly_zero_left (x : A) (n : ℕ) :
    heterogeneousBellPoly (0 : A) x n =
      ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : A) * x ^ k := by
  simp [heterogeneousBellPoly_def]

/-- Specialization at $\lambda = 1$: $H_{n, 1}(x) = \mathrm{LB}_n(x) =
\sum_{k=0}^n L(n, k) x^k$. -/
@[simp, grind =] theorem heterogeneousBellPoly_one_left (x : A) (n : ℕ) :
    heterogeneousBellPoly (1 : A) x n =
      ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : A) * x ^ k := by
  simp [heterogeneousBellPoly_def]

/-- Limiting behavior $\lim_{\lambda \to 0} H_{n, \lambda}(x) = \phi_n(x)$ in any topological
commutative ring $A$. -/
theorem tendsto_heterogeneousBellPoly_zero [TopologicalSpace A] [IsTopologicalRing A]
    (x : A) (n : ℕ) :
    Filter.Tendsto (fun lam : A ↦ heterogeneousBellPoly lam x n)
      (𝓝 0) (𝓝 (∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : A) * x ^ k)) := by
  have hcont : Continuous (fun lam : A ↦ heterogeneousBellPoly lam x n) := by
    simp only [heterogeneousBellPoly_def, heterogeneousStirlingSecond_def,
      degenerateStirlingSecond_def, degenerateStirlingFirst_def]
    fun_prop
  simpa using hcont.tendsto 0

/-- Limiting behavior $\lim_{\lambda \to 1} H_{n, \lambda}(x) = \mathrm{LB}_n(x)$ in any
topological commutative ring $A$. -/
theorem tendsto_heterogeneousBellPoly_one [TopologicalSpace A] [IsTopologicalRing A]
    (x : A) (n : ℕ) :
    Filter.Tendsto (fun lam : A ↦ heterogeneousBellPoly lam x n)
      (𝓝 1) (𝓝 (∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : A) * x ^ k)) := by
  have hcont : Continuous (fun lam : A ↦ heterogeneousBellPoly lam x n) := by
    simp only [heterogeneousBellPoly_def, heterogeneousStirlingSecond_def,
      degenerateStirlingSecond_def, degenerateStirlingFirst_def]
    fun_prop
  simpa using hcont.tendsto 1

end HeterogeneousBell

/-! ### Exponential generating function for heterogeneous Bell polynomials (Theorem 2.9) -/

section HetBellGenerating

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} H_{n, \lambda}(x) \frac{X^n}{n!} \in R\llbracket X \rrbracket$
of the heterogeneous Bell polynomials over a commutative $\mathbb{Q}$-algebra $R$. -/
def hetBellSeries (R : Type*) [CommRing R] [Algebra ℚ R] (lam x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * heterogeneousBellPoly lam x n

/-- Unfolding identity for `hetBellSeries`. -/
theorem hetBellSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (lam x : R) :
    hetBellSeries R lam x =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * heterogeneousBellPoly lam x n := rfl

/-- Coefficient of $X^n$ in `hetBellSeries R lam x`. -/
@[simp, grind =] theorem coeff_hetBellSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (hetBellSeries R lam x) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * heterogeneousBellPoly lam x n :=
  PowerSeries.coeff_mk _ _

/-- Formal exponential generating identity
$\exp\!\bigl(x(e_\lambda^{-1}(-X) - 1)\bigr) = \sum_{n=0}^{\infty} H_{n, \lambda}(x)\frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem exp_C_mul_degExp_neg_one_rescale_neg_one_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) :
    (PowerSeries.exp R).subst
        (PowerSeries.C x * ((PowerSeries.degExp lam (-1)).rescale (-1) - 1)) =
      hetBellSeries R lam x := by
  rw [degExp_neg_one_rescale_neg_one_eq_degExp_neg_one]
  exact PowerSeries.exp_C_mul_degExp_sub_one (-lam) x

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} H_{n, \lambda}(x) \frac{t^n}{n!} =
\exp\!\bigl(x(e_\lambda^{-1}(-t) - 1)\bigr)$
for all $\lambda, x, t \in \mathbb{R}$ with $|\lambda t| < 1$. -/
theorem hasSum_heterogeneousBellPoly (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ heterogeneousBellPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (Real.degenerateExp lam (-1) (-t) - 1))) := by
  have hneg : |(-lam) * t| < 1 := by simpa [neg_mul, abs_neg] using ht
  rw [degenerateExp_neg_one_neg_eq]
  exact Real.hasSum_degenerateBellPoly x hneg

/-- `tsum` form
$\exp\!\bigl(x(e_\lambda^{-1}(-t) - 1)\bigr) =
\sum_{n=0}^{\infty} H_{n, \lambda}(x) \frac{t^n}{n!}$
for all $\lambda, x, t \in \mathbb{R}$ with $|\lambda t| < 1$. -/
theorem tsum_heterogeneousBellPoly (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    Real.exp (x * (Real.degenerateExp lam (-1) (-t) - 1)) =
      ∑' n : ℕ, heterogeneousBellPoly lam x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_heterogeneousBellPoly lam x ht).tsum_eq.symm

end HetBellGenerating

/-! ### Dobinski-like formula (Theorem 2.15 and Remark 2.16) -/

section Dobinski

private lemma eval_descPochhammer (R : Type*) [CommRing R] (x : R) (m : ℕ) :
    (descPochhammer R m).eval x = ∏ i ∈ Finset.range m, (x - (i : R)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, Finset.prod_range_succ]

private lemma eval_descPochhammer_add_mul_factorial (R : Type*) [CommRing R] (r m : ℕ) :
    (descPochhammer R m).eval ((r + m : ℕ) : R) * (r.factorial : R) =
      ((r + m).factorial : R) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    have hsub : (((r + (m + 1) : ℕ) : R) - (m : R)) = ((r + 1 : ℕ) : R) := by
      push_cast; ring
    rw [hsub]
    calc
      (descPochhammer R m).eval ((r + (m + 1) : ℕ) : R) * ((r + 1 : ℕ) : R) * (r.factorial : R)
          = (descPochhammer R m).eval (((r + 1) + m : ℕ) : R) * ((r + 1).factorial : R) := by
            rw [show r + (m + 1) = (r + 1) + m by omega, Nat.factorial_succ]
            push_cast; ring
      _ = (((r + 1) + m).factorial : R) := ih (r + 1)
      _ = ((r + (m + 1)).factorial : R) := by rw [show (r + 1) + m = r + (m + 1) by omega]

private lemma hasSum_descPochhammer_eval_div_factorial_mul_pow (x : ℝ) (m : ℕ) :
    HasSum (fun k : ℕ ↦ ((descPochhammer ℝ m).eval (k : ℝ) / (k.factorial : ℝ)) * x ^ k)
      (Real.exp x * x ^ m) := by
  rw [← hasSum_nat_add_iff' m]
  have hlow : ∑ k ∈ Finset.range m,
      ((descPochhammer ℝ m).eval (k : ℝ) / (k.factorial : ℝ)) * x ^ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkm : k < m := Finset.mem_range.mp hk
      have heval : (descPochhammer ℝ m).eval (k : ℝ) = 0 := by
        rw [eval_descPochhammer]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hkm) ?_
        simp
      simp [heval]
  rw [hlow, sub_zero]
  have hexp := (NormedSpace.expSeries_div_hasSum_exp x).mul_right (x ^ m)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  refine hexp.congr_fun fun r ↦ ?_
  have hr0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hrm0 : ((r + m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + m))
  have hpoch : (descPochhammer ℝ m).eval ((r + m : ℕ) : ℝ) =
      (((r + m).factorial : ℝ) / (r.factorial : ℝ)) := by
    rw [eq_div_iff hr0]
    exact eval_descPochhammer_add_mul_factorial ℝ r m
  rw [hpoch, pow_add]
  field_simp [hrm0, hr0]

/-- Series form of the Dobinski-like identity:
$\sum_{k=0}^{\infty} \frac{\langle k \rangle_{n, \lambda}}{k!} x^k = e^x H_{n, \lambda}(x)$
for all $\lambda, x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem hasSum_degenerateAscFactorial_div_factorial (lam x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (degenerateAscFactorial lam (k : ℝ) n / (k.factorial : ℝ)) * x ^ k)
      (Real.exp x * heterogeneousBellPoly lam x n) := by
  have hsum : HasSum (fun k : ℕ ↦ ∑ m ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n m *
          (((descPochhammer ℝ m).eval (k : ℝ) / (k.factorial : ℝ)) * x ^ k))
      (∑ m ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n m * (Real.exp x * x ^ m)) :=
    hasSum_sum fun m _ ↦ (hasSum_descPochhammer_eval_div_factorial_mul_pow x m).mul_left _
  have hlhs : (fun k : ℕ ↦ ∑ m ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n m *
          (((descPochhammer ℝ m).eval (k : ℝ) / (k.factorial : ℝ)) * x ^ k)) =
      fun k : ℕ ↦ (degenerateAscFactorial lam (k : ℝ) n / (k.factorial : ℝ)) * x ^ k := by
    funext k
    rw [degenerateAscFactorial_eq_sum_heterogeneousStirlingSecond, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : ∑ m ∈ Finset.range (n + 1),
        heterogeneousStirlingSecond lam n m * (Real.exp x * x ^ m) =
      Real.exp x * heterogeneousBellPoly lam x n := by
    rw [heterogeneousBellPoly_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- Dobinski-like formula for heterogeneous Bell polynomials:
$H_{n, \lambda}(x) = e^{-x} \sum_{k=0}^{\infty} \frac{\langle k \rangle_{n, \lambda}}{k!} x^k$
for all $\lambda, x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem tsum_heterogeneousBellPoly_dobinski (lam x : ℝ) (n : ℕ) :
    heterogeneousBellPoly lam x n =
      Real.exp (-x) *
        ∑' k : ℕ, (degenerateAscFactorial lam (k : ℝ) n / (k.factorial : ℝ)) * x ^ k := by
  rw [(hasSum_degenerateAscFactorial_div_factorial lam x n).tsum_eq, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Specialization of the Dobinski-like formula at $\lambda = 1$ to Lah--Bell polynomials:
$\mathrm{LB}_n(x) = e^{-x} \sum_{k=0}^{\infty} \frac{\langle k \rangle_n}{k!} x^k$. -/
theorem tsum_lahBellPoly_dobinski (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : ℝ) * x ^ k) =
      Real.exp (-x) *
        ∑' k : ℕ, (((ascPochhammer ℝ n).eval (k : ℝ)) / (k.factorial : ℝ)) * x ^ k := by
  simpa using tsum_heterogeneousBellPoly_dobinski 1 x n

/-- Specialization of the Dobinski-like formula at $\lambda = 0$ to classical Bell polynomials:
$\phi_n(x) = e^{-x} \sum_{k=0}^{\infty} \frac{k^n}{k!} x^k$. -/
theorem tsum_touchardBellPoly_dobinski (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℝ) * x ^ k) =
      Real.exp (-x) *
        ∑' k : ℕ, ((k : ℝ) ^ n / (k.factorial : ℝ)) * x ^ k := by
  simpa using tsum_heterogeneousBellPoly_dobinski 0 x n

end Dobinski

/-! ### Spivey-like convolution identities (Theorems 2.17 and 3.1) -/

section SpiveyIdentities

private lemma descPochhammer_eval_natCast_add (r j i : ℕ) :
    (descPochhammer ℚ (i + j)).eval (r : ℚ) =
      (descPochhammer ℚ j).eval (r : ℚ) * (descPochhammer ℚ i).eval ((r - j : ℕ) : ℚ) := by
  by_cases hjr : j ≤ r
  · have hcast : ((r - j : ℕ) : ℚ) = (r : ℚ) - (j : ℚ) := Nat.cast_sub hjr
    rw [hcast, add_comm i j]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc, descPochhammer_succ_right, descPochhammer_succ_right,
        Polynomial.eval_mul, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
      push_cast
      ring
  · have hrj : r < j := Nat.lt_of_not_le hjr
    have hzero : (descPochhammer ℚ j).eval (r : ℚ) = 0 := by
      rw [eval_descPochhammer]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hrj) ?_
      simp
    have hzero2 : (descPochhammer ℚ (i + j)).eval (r : ℚ) = 0 := by
      rw [eval_descPochhammer]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : r < i + j)) ?_
      simp
    rw [hzero, hzero2, zero_mul]

private lemma exp_mul_poly_eq_iff {P Q : ℚ[X]} :
    PowerSeries.exp ℚ * (P : ℚ⟦X⟧) = PowerSeries.exp ℚ * (Q : ℚ⟦X⟧) ↔ P = Q := by
  constructor
  · intro h
    have hu : IsUnit (PowerSeries.exp ℚ) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have hpq : (P : ℚ⟦X⟧) = (Q : ℚ⟦X⟧) := hu.mul_left_cancel h
    ext n
    simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff n) hpq
  · rintro rfl; rfl

private lemma coeff_exp_mul_poly (P : ℚ[X]) (r : ℕ) :
    PowerSeries.coeff r (PowerSeries.exp ℚ * (P : ℚ⟦X⟧)) =
      (1 / (r.factorial : ℚ)) *
        ∑ m ∈ Finset.range (r + 1), P.coeff m * (descPochhammer ℚ m).eval (r : ℚ) := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  dsimp only [Prod.swap]
  simp only [PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    Polynomial.coeff_coe]
  have hr0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hrm0 : ((r - m).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - m))
  have hpoch : (descPochhammer ℚ m).eval (r : ℚ) =
      ((r.factorial : ℚ) / ((r - m).factorial : ℚ)) := by
    rw [eq_div_iff hrm0]
    have h := eval_descPochhammer_add_mul_factorial ℚ (r - m) m
    rwa [Nat.sub_add_cancel hmr] at h
  rw [hpoch]
  field_simp [hr0, hrm0]

private lemma heterogeneousBellPoly_add_rat (lam x : ℚ) (n m : ℕ) :
    heterogeneousBellPoly lam x (n + m) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (n.choose k : ℚ) * heterogeneousBellPoly lam x k *
          heterogeneousStirlingSecond lam m j *
          degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) * x ^ j := by
  let P : ℚ[X] := heterogeneousBellPolynomial ℚ lam (n + m)
  let Q : ℚ[X] := ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
    Polynomial.C ((n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
      degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k)) *
      (heterogeneousBellPolynomial ℚ lam k * Polynomial.X ^ j)
  have hpq : P = Q := by
    rw [← exp_mul_poly_eq_iff]
    ext r
    rw [coeff_exp_mul_poly, coeff_exp_mul_poly]
    congr 1
    have hlhs : ∑ d ∈ Finset.range (r + 1), P.coeff d * (descPochhammer ℚ d).eval (r : ℚ) =
        degenerateAscFactorial lam (r : ℚ) (n + m) := by
      dsimp only [P]
      simp_rw [coeff_heterogeneousBellPolynomial]
      by_cases hrnm : n + m ≤ r
      · rw [degenerateAscFactorial_eq_sum_heterogeneousStirlingSecond]
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrnm)) fun d _ hd ↦ ?_
        have hlt : n + m < d := by simp only [Finset.mem_range, not_lt] at hd; omega
        simp [heterogeneousStirlingSecond_eq_zero_of_lt lam hlt]
      · have hlt : r < n + m := Nat.lt_of_not_le hrnm
        rw [degenerateAscFactorial_eq_sum_heterogeneousStirlingSecond]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hlt.le)) fun d _ hd ↦ ?_
        have hrd : r < d := by simp only [Finset.mem_range, not_lt] at hd; omega
        have heval : (descPochhammer ℚ d).eval (r : ℚ) = 0 := by
          rw [eval_descPochhammer]
          refine Finset.prod_eq_zero (Finset.mem_range.mpr hrd) ?_
          simp
        simp [heval]
    have hrhs : ∑ d ∈ Finset.range (r + 1), Q.coeff d * (descPochhammer ℚ d).eval (r : ℚ) =
        degenerateAscFactorial lam (r : ℚ) (n + m) := by
      dsimp only [Q]
      simp_rw [finsetSum_coeff, Polynomial.coeff_C_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          ∑ d ∈ Finset.range (r + 1),
            ∑ j ∈ Finset.range (m + 1),
              (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                (heterogeneousBellPolynomial ℚ lam k * Polynomial.X ^ j).coeff d *
                (descPochhammer ℚ d).eval (r : ℚ) =
            (n.choose k : ℚ) * ∑ j ∈ Finset.range (m + 1),
              heterogeneousStirlingSecond lam m j * (descPochhammer ℚ j).eval (r : ℚ) *
                degenerateAscFactorial lam ((r - j : ℕ) : ℚ) k *
                degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) := by
        intro k _
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcoeff_shift : ∀ d : ℕ,
            (heterogeneousBellPolynomial ℚ lam k * Polynomial.X ^ j).coeff d =
              if j ≤ d then heterogeneousStirlingSecond lam k (d - j) else 0 := by
          intro d
          rw [Polynomial.coeff_mul_X_pow']
          split_ifs with hjd
          · exact coeff_heterogeneousBellPolynomial lam k (d - j)
          · rfl
        simp_rw [hcoeff_shift]
        have hcut :
            ∑ d ∈ Finset.range (r + 1),
              (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                (if j ≤ d then heterogeneousStirlingSecond lam k (d - j) else 0) *
                (descPochhammer ℚ d).eval (r : ℚ) =
            ∑ i ∈ Finset.range (r + 1),
              (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                heterogeneousStirlingSecond lam k i *
                (descPochhammer ℚ (i + j)).eval (r : ℚ) := by
          by_cases hjr : j ≤ r
          · have hsplit_d :
                ∑ d ∈ Finset.range (r + 1),
                  (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                    degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                    (if j ≤ d then heterogeneousStirlingSecond lam k (d - j) else 0) *
                    (descPochhammer ℚ d).eval (r : ℚ) =
                ∑ d ∈ Finset.Ico j (r + 1),
                  (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                    degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                    heterogeneousStirlingSecond lam k (d - j) *
                    (descPochhammer ℚ d).eval (r : ℚ) := by
              rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hjr)]
              have hlow : ∑ d ∈ Finset.range j,
                  (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                    degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                    (if j ≤ d then heterogeneousStirlingSecond lam k (d - j) else 0) *
                    (descPochhammer ℚ d).eval (r : ℚ) = 0 :=
                Finset.sum_eq_zero fun d hd ↦ by
                  have hdj : ¬ j ≤ d := not_le.mpr (Finset.mem_range.mp hd)
                  simp [hdj]
              rw [hlow, zero_add]
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              rw [ite_eq_left]
              exact (Finset.mem_Ico.mp hd).1
            have hsplit_i :
                ∑ i ∈ Finset.range (r + 1),
                  (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                    degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                    heterogeneousStirlingSecond lam k i *
                    (descPochhammer ℚ (i + j)).eval (r : ℚ) =
                ∑ i ∈ Finset.range (r + 1 - j),
                  (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                    degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                    heterogeneousStirlingSecond lam k i *
                    (descPochhammer ℚ (i + j)).eval (r : ℚ) := by
              symm
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
              have hri : r < i + j := by simp only [Finset.mem_range, not_lt] at hi; omega
              have heval : (descPochhammer ℚ (i + j)).eval (r : ℚ) = 0 := by
                rw [eval_descPochhammer]
                refine Finset.prod_eq_zero (Finset.mem_range.mpr hri) ?_
                simp
              simp [heval]
            rw [hsplit_d, hsplit_i]
            refine Finset.sum_bij (fun d _ ↦ d - j) ?_ ?_ ?_ ?_
            · intro d hd; rw [Finset.mem_Ico] at hd; exact Finset.mem_range.mpr (by omega)
            · intro d₁ hd₁ d₂ hd₂ heq; rw [Finset.mem_Ico] at hd₁ hd₂; omega
            · intro i hi; rw [Finset.mem_range] at hi
              exact ⟨i + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro d hd; rw [Finset.mem_Ico] at hd
              rw [Nat.sub_add_cancel hd.1]
          · have hrj : r < j := Nat.lt_of_not_le hjr
            have h1 : ∀ d ∈ Finset.range (r + 1), ¬ j ≤ d := fun d hd ↦ by
              have := Finset.mem_range.mp hd; omega
            have h2 : ∀ i ∈ Finset.range (r + 1),
                (descPochhammer ℚ (i + j)).eval (r : ℚ) = 0 := fun i _ ↦ by
              rw [eval_descPochhammer]
              refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : r < i + j)) ?_
              simp
            have hl : ∑ d ∈ Finset.range (r + 1),
                (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                  degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                  (if j ≤ d then heterogeneousStirlingSecond lam k (d - j) else 0) *
                  (descPochhammer ℚ d).eval (r : ℚ) = 0 :=
              Finset.sum_eq_zero fun d hd ↦ by simp [h1 d hd]
            have hr : ∑ i ∈ Finset.range (r + 1),
                (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                  degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                  heterogeneousStirlingSecond lam k i *
                  (descPochhammer ℚ (i + j)).eval (r : ℚ) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by simp [h2 i hi]
            rw [hl, hr]
        rw [hcut]
        have heval_sum :
            ∑ i ∈ Finset.range (r + 1),
              heterogeneousStirlingSecond lam k i * (descPochhammer ℚ i).eval ((r - j : ℕ) : ℚ) =
            degenerateAscFactorial lam ((r - j : ℕ) : ℚ) k := by
          rw [degenerateAscFactorial_eq_sum_heterogeneousStirlingSecond]
          by_cases hkr : k ≤ r
          · symm
            refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkr)) fun i _ hi ↦ ?_
            have hki : k < i := by simp only [Finset.mem_range, not_lt] at hi; omega
            simp [heterogeneousStirlingSecond_eq_zero_of_lt lam hki]
          · have hrk : r < k := Nat.lt_of_not_le hkr
            refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrk.le)) fun i _ hi ↦ ?_
            have hri : r < i := by simp only [Finset.mem_range, not_lt] at hi; omega
            have heval : (descPochhammer ℚ i).eval ((r - j : ℕ) : ℚ) = 0 := by
              rw [eval_descPochhammer]
              refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : r - j < i)) ?_
              simp
            simp [heval]
        calc
          ∑ i ∈ Finset.range (r + 1),
              (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                heterogeneousStirlingSecond lam k i *
                (descPochhammer ℚ (i + j)).eval (r : ℚ)
              = (n.choose k : ℚ) * heterogeneousStirlingSecond lam m j *
                  (descPochhammer ℚ j).eval (r : ℚ) *
                  degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) *
                  ∑ i ∈ Finset.range (r + 1),
                    heterogeneousStirlingSecond lam k i *
                      (descPochhammer ℚ i).eval ((r - j : ℕ) : ℚ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [descPochhammer_eval_natCast_add]
                ring
          _ = (n.choose k : ℚ) * (heterogeneousStirlingSecond lam m j *
                (descPochhammer ℚ j).eval (r : ℚ) *
                degenerateAscFactorial lam ((r - j : ℕ) : ℚ) k *
                degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k)) := by
              rw [heval_sum]; ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner_j : ∀ j ∈ Finset.range (m + 1),
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℚ) * (heterogeneousStirlingSecond lam m j *
              (descPochhammer ℚ j).eval (r : ℚ) *
              degenerateAscFactorial lam ((r - j : ℕ) : ℚ) k *
              degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k)) =
          heterogeneousStirlingSecond lam m j * (descPochhammer ℚ j).eval (r : ℚ) *
            degenerateAscFactorial lam ((r : ℚ) + (m : ℚ) * lam) n := by
        intro j _
        by_cases hjr : j ≤ r
        · have hadd := degenerateAscFactorial_add lam ((r - j : ℕ) : ℚ)
            ((j : ℚ) + (m : ℚ) * lam) n
          have hsum_arg : ((r - j : ℕ) : ℚ) + ((j : ℚ) + (m : ℚ) * lam) =
              (r : ℚ) + (m : ℚ) * lam := by
            rw [Nat.cast_sub hjr]; ring
          rw [hsum_arg] at hadd
          calc
            ∑ k ∈ Finset.range (n + 1),
                (n.choose k : ℚ) * (heterogeneousStirlingSecond lam m j *
                  (descPochhammer ℚ j).eval (r : ℚ) *
                  degenerateAscFactorial lam ((r - j : ℕ) : ℚ) k *
                  degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k))
                = (heterogeneousStirlingSecond lam m j * (descPochhammer ℚ j).eval (r : ℚ)) *
                    ∑ k ∈ Finset.range (n + 1),
                      (n.choose k : ℚ) * degenerateAscFactorial lam ((r - j : ℕ) : ℚ) k *
                        degenerateAscFactorial lam ((j : ℚ) + (m : ℚ) * lam) (n - k) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = heterogeneousStirlingSecond lam m j * (descPochhammer ℚ j).eval (r : ℚ) *
                  degenerateAscFactorial lam ((r : ℚ) + (m : ℚ) * lam) n := by
                rw [← hadd]
        · have hrj : r < j := Nat.lt_of_not_le hjr
          have heval : (descPochhammer ℚ j).eval (r : ℚ) = 0 := by
            rw [eval_descPochhammer]
            refine Finset.prod_eq_zero (Finset.mem_range.mpr hrj) ?_
            simp
          simp [heval]
      rw [Finset.sum_congr rfl hinner_j, ← Finset.sum_mul,
        ← degenerateAscFactorial_eq_sum_heterogeneousStirlingSecond, add_comm n m]
      symm
      rw [degenerateAscFactorial_def, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [hlhs, hrhs]
  have heval := congrArg (Polynomial.eval x) hpq
  dsimp only [P, Q] at heval
  rw [eval_heterogeneousBellPolynomial] at heval
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    eval_heterogeneousBellPolynomial, Polynomial.eval_pow, Polynomial.eval_X] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Spivey-like convolution identity for heterogeneous Bell polynomials:
$H_{n + m, \lambda}(x) = \sum_{k=0}^{n} \sum_{j=0}^{m} \binom{n}{k}
H_{k, \lambda}(x)\, H_\lambda(m, j)\, \langle j + m\lambda \rangle_{n - k, \lambda}\, x^j$
over any commutative ring $A$. -/
theorem heterogeneousBellPoly_add {A : Type*} [CommRing A] (lam x : A) (n m : ℕ) :
    heterogeneousBellPoly lam x (n + m) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (n.choose k : A) * heterogeneousBellPoly lam x k *
          heterogeneousStirlingSecond lam m j *
          degenerateAscFactorial lam ((j : A) + (m : A) * lam) (n - k) * x ^ j := by
  let R := MvPolynomial (Fin 2) ℚ
  let lamR : R := MvPolynomial.X 0
  let xR : R := MvPolynomial.X 1
  have hrat : ∀ (a b : ℚ),
      MvPolynomial.eval ![a, b] (heterogeneousBellPoly lamR xR (n + m)) =
        MvPolynomial.eval ![a, b]
          (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
            (n.choose k : R) * heterogeneousBellPoly lamR xR k *
              heterogeneousStirlingSecond lamR m j *
              degenerateAscFactorial lamR ((j : R) + (m : R) * lamR) (n - k) * xR ^ j) := by
    intro a b
    let φ : R →+* ℚ := MvPolynomial.eval ![a, b]
    have hlam : φ lamR = a := by dsimp only [φ, lamR]; rw [MvPolynomial.eval_X]; rfl
    have hx : φ xR = b := by dsimp only [φ, xR]; rw [MvPolynomial.eval_X]; rfl
    have hL : φ (heterogeneousBellPoly lamR xR (n + m)) = heterogeneousBellPoly a b (n + m) := by
      rw [map_heterogeneousBellPoly, hlam, hx]
    have hR : φ (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
          (n.choose k : R) * heterogeneousBellPoly lamR xR k *
            heterogeneousStirlingSecond lamR m j *
            degenerateAscFactorial lamR ((j : R) + (m : R) * lamR) (n - k) * xR ^ j) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
          (n.choose k : ℚ) * heterogeneousBellPoly a b k *
            heterogeneousStirlingSecond a m j *
            degenerateAscFactorial a ((j : ℚ) + (m : ℚ) * a) (n - k) * b ^ j := by
      simp only [map_sum, map_mul, map_natCast, map_pow, map_add, map_heterogeneousBellPoly,
        map_heterogeneousStirlingSecond, map_degenerateAscFactorial, hlam, hx]
    change φ (heterogeneousBellPoly lamR xR (n + m)) = _
    rw [hL, hR]
    exact heterogeneousBellPoly_add_rat a b n m
  have hpoly_eq : heterogeneousBellPoly lamR xR (n + m) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (n.choose k : R) * heterogeneousBellPoly lamR xR k *
          heterogeneousStirlingSecond lamR m j *
          degenerateAscFactorial lamR ((j : R) + (m : R) * lamR) (n - k) * xR ^ j := by
    refine MvPolynomial.funext fun v ↦ ?_
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    exact hrat (v 0) (v 1)
  let Z := MvPolynomial (Fin 2) ℤ
  let lamZ : Z := MvPolynomial.X 0
  let xZ : Z := MvPolynomial.X 1
  let ι : Z →+* R := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective ι := MvPolynomial.map_injective _ Int.cast_injective
  have hZ : heterogeneousBellPoly lamZ xZ (n + m) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (n.choose k : Z) * heterogeneousBellPoly lamZ xZ k *
          heterogeneousStirlingSecond lamZ m j *
          degenerateAscFactorial lamZ ((j : Z) + (m : Z) * lamZ) (n - k) * xZ ^ j := by
    apply hinj
    have h1 : ι lamZ = lamR := by dsimp only [ι, lamZ, lamR]; rw [MvPolynomial.map_X]
    have h2 : ι xZ = xR := by dsimp only [ι, xZ, xR]; rw [MvPolynomial.map_X]
    simpa only [map_sum, map_mul, map_natCast, map_pow, map_add, map_heterogeneousBellPoly,
      map_heterogeneousStirlingSecond, map_degenerateAscFactorial, h1, h2] using hpoly_eq
  let ψ : Z →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) ![lam, x]
  have hpsi := congrArg ψ hZ
  have h1 : ψ lamZ = lam := by dsimp only [ψ, lamZ]; rw [MvPolynomial.eval₂Hom_X']; rfl
  have h2 : ψ xZ = x := by dsimp only [ψ, xZ]; rw [MvPolynomial.eval₂Hom_X']; rfl
  simpa only [map_sum, map_mul, map_natCast, map_pow, map_add, map_heterogeneousBellPoly,
    map_heterogeneousStirlingSecond, map_degenerateAscFactorial, h1, h2] using hpsi

/-- Spivey-like convolution identity for heterogeneous Bell numbers:
$H_{m + n, \lambda} = \sum_{j=0}^{m} \sum_{k=0}^{n} \binom{n}{k}
H_\lambda(m, j)\, H_{k, \lambda}\, \langle m\lambda + j \rangle_{n - k, \lambda}$
over any commutative ring $A$. -/
theorem heterogeneousBellNum_add {A : Type*} [CommRing A] (lam : A) (m n : ℕ) :
    heterogeneousBellNum lam (m + n) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * heterogeneousStirlingSecond lam m j *
          heterogeneousBellNum lam k *
          degenerateAscFactorial lam ((m : A) * lam + (j : A)) (n - k) := by
  rw [heterogeneousBellNum_def, add_comm m n, heterogeneousBellPoly_add lam 1 n m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [heterogeneousBellNum_def, one_pow, mul_one, add_comm ((m : A) * lam) (j : A)]
  ring

/-- Specialization of Theorem 2.17 at $\lambda = 0$ to Spivey's recurrence for Bell numbers:
$B_{m + n} = \sum_{j=0}^{m} \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{m}{j} \binom{n}{k}
B_k\, j^{n - k}$ over any commutative ring $A$. -/
theorem bell_add_spivey {A : Type*} [CommRing A] (m n : ℕ) :
    heterogeneousBellNum (0 : A) (m + n) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (m.stirlingSecond j : A) * (n.choose k : A) *
          heterogeneousBellNum (0 : A) k * (j : A) ^ (n - k) := by
  rw [heterogeneousBellNum_add]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [heterogeneousStirlingSecond_zero_left, degenerateAscFactorial_zero_left]
  ring

/-- Specialization of Theorem 2.17 at $\lambda = 1$ to Lah--Bell numbers:
$\mathrm{LB}_{m + n} = \sum_{j=0}^{m} \sum_{k=0}^{n} L(m, j)\binom{n}{k}
\mathrm{LB}_k\, \langle m + j \rangle_{n - k}$. -/
theorem lahBellNum_add_spivey {A : Type*} [CommRing A] (m n : ℕ) :
    heterogeneousBellNum (1 : A) (m + n) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (Nat.lahNumber m j : A) * (n.choose k : A) *
          heterogeneousBellNum (1 : A) k * (ascPochhammer A (n - k)).eval ((m : A) + (j : A)) := by
  rw [heterogeneousBellNum_add]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [heterogeneousStirlingSecond_one_left, degenerateAscFactorial_one_left, mul_one]
  ring

end SpiveyIdentities

end Papers.arxiv_2503_23473
