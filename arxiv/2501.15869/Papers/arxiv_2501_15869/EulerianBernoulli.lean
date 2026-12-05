module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare, "A divisor generating $q$-series and
   cumulants arising from random graphs", arXiv:2501.15869, https://arxiv.org/abs/2501.15869.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.Analysis.Fourier.AbelSeries

/-!
# Eulerian Polynomials, Exponential Generating Functions, and Bernoulli Sums

This module develops the foundational properties of the univariate Eulerian polynomials
$A_k(t) = \mathrm{Equiv.Perm.eulerianPoly}\ t\ 1\ k$, their generating functions and linear
recurrence, Faulhaber's power-sum formula in terms of Bernoulli numbers, and the algebraic identity
relating Bernoulli numbers and Eulerian polynomials.

## Main declarations

* `QSeries.eulerianPoly_eq_eval_hirzebruch`, `QSeries.eulerianPoly_two_right`,
  `QSeries.eulerianPoly_three_right`: bridge from `Equiv.Perm.eulerianPoly` to
  `Polynomial.hirzebruchEulerianPoly` for $k \ge 1$ and explicit low-degree evaluations.
* `QSeries.norm_eulerianPoly_le`, `QSeries.norm_eulerianPoly_le_of_norm_le_one`: uniform factorial
  norm bounds on `Equiv.Perm.eulerianPoly t 1 k` for $t \in \mathbb{C}$.
* `QSeries.hasSum_pow_mul_pow_eq_eulerianPoly`, `QSeries.tsum_pow_mul_pow_eq_eulerianPoly`,
  `QSeries.hasSum_succ_pow_mul_pow_eq_eulerianPoly`,
  `QSeries.tsum_succ_pow_mul_pow_eq_eulerianPoly`: open-unit-disk geometric generating series for
  $A_k(x)$ valid for all $k \in \mathbb{N}$.
* `QSeries.eulerianPoly_recurrence`: binomial recurrence for $A_k(t)$ over any commutative ring
  for $k \ge 1$.
* `QSeries.powerSeries_eulerianPoly_mul`, `QSeries.powerSeries_eulerianPoly_mul_of_field`,
  `QSeries.hasSum_eulerianPoly_div_factorial`, `QSeries.hasSum_eulerianPoly_div_factorial_exp`,
  `QSeries.hasSum_eulerianPoly_one_div_factorial`: formal power series and analytic complex
  exponential generating functions for $A_k(t)$.
* `QSeries.sum_Ico_one_pow_eq_bernoulli`, `QSeries.sum_Ico_one_pow_eq_bernoulli_of_field`:
  Faulhaber's formula for $\sum_{m=1}^{n-1} m^k$ over arbitrary commutative $\mathbb{Q}$-algebras
  (for $k \ge 1$).
* `QSeries.bernoulliEulerianSum`, `QSeries.bernoulliEulerianSum_def`,
  `QSeries.bernoulliEulerianSum_zero`, `QSeries.bernoulliEulerianSum_eq_sum_choose`,
  `QSeries.bernoulliEulerianSum_eq_of_pos`, `QSeries.bernoulliEulerianSum_zero_ne`: mixed
  Bernoulli--Eulerian sum $S_k(t)$, its binomial identity for all $k \in \mathbb{N}$, the identity
  $S_k(t) = t A_k(t)$ for $k \ge 1$, and a sharpness witness at $k = 0$.

## Source correspondence

Corresponds to the preliminary Eulerian and Bernoulli tools in
`ABEMW1.tex` (`arXiv:2501.15869`):
* Equation at line 270 and line 359: `QSeries.powerSeries_eulerianPoly_mul`,
  `QSeries.hasSum_eulerianPoly_div_factorial`, `QSeries.hasSum_eulerianPoly_div_factorial_exp`.
* Equation `\eqref{recurrence relation of Eulerian polynomial}` (line 363):
  `QSeries.eulerianPoly_recurrence`.
* Equation `\eqref{eulerian polynomial}` (line 368): `QSeries.hasSum_pow_mul_pow_eq_eulerianPoly`,
  `QSeries.tsum_pow_mul_pow_eq_eulerianPoly`, `QSeries.hasSum_succ_pow_mul_pow_eq_eulerianPoly`.
* Equation `\eqref{sum of k-th power}` (line 373): `QSeries.sum_Ico_one_pow_eq_bernoulli`.
* Lemma `\ref{relation between B_n and A_n(t)}` (lines 376--381): `QSeries.bernoulliEulerianSum`,
  `QSeries.bernoulliEulerianSum_zero`, `QSeries.bernoulliEulerianSum_eq_sum_choose`,
  `QSeries.bernoulliEulerianSum_eq_of_pos`, `QSeries.bernoulliEulerianSum_zero_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15869

namespace QSeries

open scoped Polynomial PowerSeries

/-! ### 1. Eulerian polynomial bridges, evaluations, and norm bounds -/

section PolynomialBridge

private lemma map_eulerianPoly {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (q t : R) (k : ℕ) :
    f (Equiv.Perm.eulerianPoly q t k) = Equiv.Perm.eulerianPoly (f q) (f t) k := by
  simp only [Equiv.Perm.eulerianPoly_def, map_sum, map_mul, map_pow]

/-- For every $k \ge 1$ and $t \in R$ in any commutative semiring $R$, the homogeneous Eulerian
polynomial `Equiv.Perm.eulerianPoly t 1 k` coincides with the evaluation of
`Polynomial.hirzebruchEulerianPoly R k` at $t$. -/
theorem eulerianPoly_eq_eval_hirzebruch {R : Type*} [CommSemiring R]
    {k : ℕ} (hk : 1 ≤ k) (t : R) :
    Equiv.Perm.eulerianPoly t 1 k = (Polynomial.hirzebruchEulerianPoly R k).eval t := by
  rw [Equiv.Perm.eulerianPoly_eq_sum_eulerianNumber t 1 hk, Polynomial.hirzebruchEulerianPoly_def,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_pow, mul_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- For every $t$ in a commutative semiring $R$, `Equiv.Perm.eulerianPoly t 1 2 = t + 1`. -/
theorem eulerianPoly_two_right {R : Type*} [CommSemiring R] (t : R) :
    Equiv.Perm.eulerianPoly t 1 2 = t + 1 := by
  rw [eulerianPoly_eq_eval_hirzebruch (by omega) t, Polynomial.hirzebruchEulerianPoly_two]
  simp

/-- For every $t$ in a commutative semiring $R$,
`Equiv.Perm.eulerianPoly t 1 3 = t ^ 2 + 4 * t + 1`. -/
theorem eulerianPoly_three_right {R : Type*} [CommSemiring R] (t : R) :
    Equiv.Perm.eulerianPoly t 1 3 = t ^ 2 + 4 * t + 1 := by
  rw [eulerianPoly_eq_eval_hirzebruch (by omega) t, Polynomial.hirzebruchEulerianPoly_three]
  simp

private lemma eulerianPoly_zero_left {R : Type*} [CommSemiring R] (k : ℕ) :
    Equiv.Perm.eulerianPoly (0 : R) 1 k = 1 := by
  rcases k with _ | m
  · simp
  · rw [eulerianPoly_eq_eval_hirzebruch (Nat.succ_pos m) (0 : R),
      Polynomial.eval_zero_hirzebruchEulerianPoly R (Nat.succ_pos m)]

/-- Factorial norm bound for the univariate Eulerian polynomial on $\mathbb{C}$: for all
$t \in \mathbb{C}$ and $k \in \mathbb{N}$,
$\lVert A_k(t) \rVert \le k! \cdot \max(\lVert t \rVert, 1)^k$. -/
theorem norm_eulerianPoly_le (t : ℂ) (k : ℕ) :
    ‖Equiv.Perm.eulerianPoly t 1 k‖ ≤ (k.factorial : ℝ) * max ‖t‖ 1 ^ k := by
  rw [Equiv.Perm.eulerianPoly_def]
  have h1 : (1 : ℝ) ≤ max ‖t‖ 1 := le_max_right _ _
  have ht : ‖t‖ ≤ max ‖t‖ 1 := le_max_left _ _
  calc
    ‖∑ σ : Equiv.Perm (Fin k), t ^ σ.descentCount * (1 : ℂ) ^ (k - 1 - σ.descentCount)‖
      ≤ ∑ σ : Equiv.Perm (Fin k), ‖t ^ σ.descentCount * (1 : ℂ) ^ (k - 1 - σ.descentCount)‖ :=
        norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin k), ‖t‖ ^ σ.descentCount :=
        Finset.sum_congr rfl fun σ _ ↦ by simp
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), max ‖t‖ 1 ^ k := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hdes : σ.descentCount ≤ k := by
          rcases k with _ | m
          · simp
          · exact Nat.le_trans σ.descentCount_le_pred (Nat.sub_le (m + 1) 1)
        exact (pow_le_pow_left₀ (norm_nonneg t) ht σ.descentCount).trans
          (pow_le_pow_right₀ h1 hdes)
    _ = (k.factorial : ℝ) * max ‖t‖ 1 ^ k := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]

/-- On the closed unit disk $\lVert t \rVert \le 1$, $\lVert A_k(t) \rVert \le k!$. -/
theorem norm_eulerianPoly_le_of_norm_le_one {t : ℂ} (ht : ‖t‖ ≤ 1) (k : ℕ) :
    ‖Equiv.Perm.eulerianPoly t 1 k‖ ≤ (k.factorial : ℝ) := by
  have h := norm_eulerianPoly_le t k
  rwa [max_eq_right ht, one_pow, mul_one] at h

end PolynomialBridge

/-! ### 2. Eulerian geometric generating series on the open unit disk -/

section GeometricSeries

private lemma eulerianPosKernel_eq_eulerianPoly (k : ℕ) (x : ℂ) :
    Fourier.eulerianPosKernel k x = x * Equiv.Perm.eulerianPoly x 1 k / (1 - x) ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Fourier.eulerianPosKernel_zero]
  · rw [Fourier.eulerianPosKernel_of_pos hk, eulerianPoly_eq_eval_hirzebruch hk x]

/-- Positive-index Eulerian geometric series on the open unit disk $\lVert x \rVert < 1$: for all
$k \in \mathbb{N}$ (including $k = 0$),
$\sum_{n = 0}^\infty (n + 1)^k x^{n + 1} = x A_k(x) / (1 - x)^{k + 1}$. -/
theorem hasSum_pow_mul_pow_eq_eulerianPoly (k : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ k * x ^ (n + 1))
      (x * Equiv.Perm.eulerianPoly x 1 k / (1 - x) ^ (k + 1)) := by
  let g : ℕ → ℂ := fun m ↦ if 0 < m then (m : ℂ) ^ k * x ^ m else 0
  have hg_summable : Summable g := by
    refine .of_norm_bounded (Fourier.summable_norm_natCast_pow_mul_pow k hx) fun m ↦ ?_
    dsimp [g]; split_ifs
    · exact le_rfl
    · simp only [norm_zero]; positivity
  have hg_hasSum : HasSum g (x * Equiv.Perm.eulerianPoly x 1 k / (1 - x) ^ (k + 1)) := by
    rw [← eulerianPosKernel_eq_eulerianPoly k x, ← Fourier.tsum_ite_pos_natCast_pow_mul_pow k hx]
    exact hg_summable.hasSum
  simpa [g, Nat.add_comm 1] using (hasSum_nat_add_iff' (f := g) 1).mpr hg_hasSum

/-- `tsum` form of `QSeries.hasSum_pow_mul_pow_eq_eulerianPoly`. -/
theorem tsum_pow_mul_pow_eq_eulerianPoly (k : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ k * x ^ (n + 1)) =
      x * Equiv.Perm.eulerianPoly x 1 k / (1 - x) ^ (k + 1) :=
  (hasSum_pow_mul_pow_eq_eulerianPoly k hx).tsum_eq

/-- Shifted Eulerian geometric series on $\lVert x \rVert < 1$: for all $k \in \mathbb{N}$,
$\sum_{n = 0}^\infty (n + 1)^k x^n = A_k(x) / (1 - x)^{k + 1}$. -/
theorem hasSum_succ_pow_mul_pow_eq_eulerianPoly (k : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ k * x ^ n)
      (Equiv.Perm.eulerianPoly x 1 k / (1 - x) ^ (k + 1)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hfun : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ k * (0 : ℂ) ^ n) =
        fun n ↦ if n = 0 then (1 : ℂ) else 0 := by ext n; cases n <;> simp
    rw [hfun, eulerianPoly_zero_left]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
  · have h := (hasSum_pow_mul_pow_eq_eulerianPoly k hx).div_const x
    have hfun : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ k * x ^ (n + 1) / x) =
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ k * x ^ n := by
      ext n; rw [pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ hx0]
    have hrhs : x * Equiv.Perm.eulerianPoly x 1 k / (1 - x) ^ (k + 1) / x =
        Equiv.Perm.eulerianPoly x 1 k / (1 - x) ^ (k + 1) := by
      rw [div_div, mul_comm ((1 - x) ^ (k + 1)) x, ← div_div, mul_div_cancel_left₀ _ hx0]
    rwa [hfun, hrhs] at h

/-- `tsum` form of `QSeries.hasSum_succ_pow_mul_pow_eq_eulerianPoly`. -/
theorem tsum_succ_pow_mul_pow_eq_eulerianPoly (k : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ k * x ^ n) =
      Equiv.Perm.eulerianPoly x 1 k / (1 - x) ^ (k + 1) :=
  (hasSum_succ_pow_mul_pow_eq_eulerianPoly k hx).tsum_eq

end GeometricSeries

/-! ### 3. Eulerian recurrence and exponential generating functions -/

section RecurrenceAndEGF

private def succPowSeries (R : Type*) [CommRing R] (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n : ℕ ↦ ((n + 1 : ℕ) : R) ^ j

private lemma one_sub_X_pow_mul_succPowSeries (j : ℕ) :
    (1 - PowerSeries.X : ℤ⟦X⟧) ^ (j + 1) * succPowSeries ℤ j =
      ((Equiv.Perm.eulerianPoly (Polynomial.X : ℤ[X]) 1 j : ℤ[X]) : ℤ⟦X⟧) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hs0 : succPowSeries ℤ 0 = PowerSeries.mk 1 := by ext n; simp [succPowSeries]
    rw [zero_add, pow_one, hs0, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]; simp
  · have hps := PowerSeries.one_sub_X_pow_mul_sum_pow ℤ hj
    have hshift : PowerSeries.mk (fun r : ℕ ↦ (r : ℤ) ^ j) =
        PowerSeries.X * succPowSeries ℤ j := by
      ext n; cases n <;> simp [succPowSeries, zero_pow (Nat.ne_of_gt hj)]
    rw [hshift, Polynomial.hirzebruchEulerianPoly_eq_eulerianPoly ℤ hj] at hps
    have hmul : PowerSeries.X * ((1 - PowerSeries.X : ℤ⟦X⟧) ^ (j + 1) * succPowSeries ℤ j) =
        PowerSeries.X *
          ((Equiv.Perm.eulerianPoly (Polynomial.X : ℤ[X]) 1 j : ℤ[X]) : ℤ⟦X⟧) := by
      rw [← mul_assoc, mul_comm PowerSeries.X ((1 - PowerSeries.X : ℤ⟦X⟧) ^ (j + 1)), mul_assoc,
        hps]
    exact mul_left_cancel₀ PowerSeries.X_ne_zero hmul

/-- Binomial recurrence for the univariate Eulerian polynomials: over any commutative ring $R$,
for every $t \in R$ and $k \ge 1$,
$$A_k(t) = \sum_{j = 0}^{k - 1} \binom{k}{j} A_j(t) (t - 1)^{k - 1 - j}.$$ -/
theorem eulerianPoly_recurrence {R : Type*} [CommRing R] (t : R) {k : ℕ} (hk : 1 ≤ k) :
    Equiv.Perm.eulerianPoly t 1 k =
      ∑ j ∈ Finset.range k,
        (k.choose j : R) * Equiv.Perm.eulerianPoly t 1 j * (t - 1) ^ (k - 1 - j) := by
  have hbinom :
      ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℤ⟦X⟧) * (-1 : ℤ⟦X⟧) ^ (k - j) * succPowSeries ℤ j =
        PowerSeries.X * succPowSeries ℤ k := by
    ext n; rw [map_sum]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        PowerSeries.coeff n ((k.choose j : ℤ⟦X⟧) * (-1 : ℤ⟦X⟧) ^ (k - j) * succPowSeries ℤ j) =
          ((n + 1 : ℕ) : ℤ) ^ j * (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) := by
      intro j _
      have hcoe : (k.choose j : ℤ⟦X⟧) * (-1 : ℤ⟦X⟧) ^ (k - j) =
          PowerSeries.C ((k.choose j : ℤ) * (-1 : ℤ) ^ (k - j)) := by simp
      rw [hcoe, PowerSeries.coeff_C_mul]; simp [succPowSeries]; ring
    rw [Finset.sum_congr rfl hterm, ← add_pow (((n + 1 : ℕ) : ℤ)) (-1 : ℤ) k]
    cases n <;> simp [succPowSeries, zero_pow (Nat.ne_of_gt hk)]
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
    one_mul] at hbinom
  have hbinom' :
      ∑ j ∈ Finset.range k, (k.choose j : ℤ⟦X⟧) * (-1 : ℤ⟦X⟧) ^ (k - j) * succPowSeries ℤ j =
        (PowerSeries.X - 1) * succPowSeries ℤ k := by linear_combination hbinom
  have hmul := congrArg ((1 - PowerSeries.X : ℤ⟦X⟧) ^ (k + 1) * ·) hbinom'
  have hlhs :
      (1 - PowerSeries.X : ℤ⟦X⟧) ^ (k + 1) *
          (∑ j ∈ Finset.range k,
            (k.choose j : ℤ⟦X⟧) * (-1 : ℤ⟦X⟧) ^ (k - j) * succPowSeries ℤ j) =
        (PowerSeries.X - 1) *
          ∑ j ∈ Finset.range k,
            (k.choose j : ℤ⟦X⟧) *
              ((Equiv.Perm.eulerianPoly (Polynomial.X : ℤ[X]) 1 j : ℤ[X]) : ℤ⟦X⟧) *
              (PowerSeries.X - 1) ^ (k - 1 - j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hexp : k + 1 = (k - j) + (j + 1) := by omega
    have hexp2 : k - j = 1 + (k - 1 - j) := by omega
    have hneg : (-1 : ℤ⟦X⟧) * (1 - PowerSeries.X) = PowerSeries.X - 1 := by ring
    calc
      (1 - PowerSeries.X : ℤ⟦X⟧) ^ (k + 1) *
          ((k.choose j : ℤ⟦X⟧) * (-1 : ℤ⟦X⟧) ^ (k - j) * succPowSeries ℤ j)
        = (k.choose j : ℤ⟦X⟧) * ((-1 : ℤ⟦X⟧) * (1 - PowerSeries.X)) ^ (k - j) *
            ((1 - PowerSeries.X : ℤ⟦X⟧) ^ (j + 1) * succPowSeries ℤ j) := by
          rw [hexp, pow_add, mul_pow]; ring
      _ = (PowerSeries.X - 1) *
            ((k.choose j : ℤ⟦X⟧) *
              ((Equiv.Perm.eulerianPoly (Polynomial.X : ℤ[X]) 1 j : ℤ[X]) : ℤ⟦X⟧) *
              (PowerSeries.X - 1) ^ (k - 1 - j)) := by
          rw [hneg, one_sub_X_pow_mul_succPowSeries j, hexp2, pow_add, pow_one]; ring
  have hrhs :
      (1 - PowerSeries.X : ℤ⟦X⟧) ^ (k + 1) * ((PowerSeries.X - 1) * succPowSeries ℤ k) =
        (PowerSeries.X - 1) *
          ((Equiv.Perm.eulerianPoly (Polynomial.X : ℤ[X]) 1 k : ℤ[X]) : ℤ⟦X⟧) := by
    rw [mul_left_comm, one_sub_X_pow_mul_succPowSeries k]
  rw [hlhs, hrhs] at hmul
  have hX1 : (PowerSeries.X - 1 : ℤ⟦X⟧) ≠ 0 := fun h ↦ by
    have h0 := congrArg (PowerSeries.coeff 0) h; simp at h0
  have hps := (mul_left_cancel₀ hX1 hmul).symm
  have hpoly :
      Equiv.Perm.eulerianPoly (Polynomial.X : ℤ[X]) 1 k =
        ∑ j ∈ Finset.range k,
          (k.choose j : ℤ[X]) * Equiv.Perm.eulerianPoly (Polynomial.X : ℤ[X]) 1 j *
            (Polynomial.X - 1) ^ (k - 1 - j) := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) hps
    have hrhs_ps :
        (∑ j ∈ Finset.range k,
            (k.choose j : ℤ⟦X⟧) *
              ((Equiv.Perm.eulerianPoly (Polynomial.X : ℤ[X]) 1 j : ℤ[X]) : ℤ⟦X⟧) *
              (PowerSeries.X - 1) ^ (k - 1 - j)) =
          ((∑ j ∈ Finset.range k,
            (k.choose j : ℤ[X]) * Equiv.Perm.eulerianPoly (Polynomial.X : ℤ[X]) 1 j *
              (Polynomial.X - 1) ^ (k - 1 - j) : ℤ[X]) : ℤ⟦X⟧) := by
      simp only [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coe_X, map_sum,
        map_mul, map_pow, map_sub, map_natCast, map_one]
    rw [hrhs_ps] at hn
    simpa only [Polynomial.coeff_coe] using hn
  have hev := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) t) hpoly
  simpa only [map_sum, map_mul, map_pow, map_sub, map_natCast, map_one,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_eulerianPoly] using hev

private noncomputable def eulerianEGF (R : Type*) [CommRing R] [Algebra ℚ R] (t : R) : R⟦X⟧ :=
  PowerSeries.mk fun k : ℕ ↦
    Equiv.Perm.eulerianPoly t 1 k * algebraMap ℚ R (1 / (k.factorial : ℚ))

private lemma factorial_div_mul_factorial_rat (k j : ℕ) (hjk : j ≤ k) :
    (1 / ((k - j).factorial : ℚ)) * (1 / (j.factorial : ℚ)) =
      (k.choose j : ℚ) * (1 / (k.factorial : ℚ)) := by
  have hne_k : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne_j : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hne_kj : ((k - j).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  have hch : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
      (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  rw [eq_comm, mul_one_div, div_eq_iff hne_k, one_div_mul_one_div, one_div_mul_eq_div,
    eq_div_iff (mul_ne_zero hne_kj hne_j)]
  linarith

/-- Formal exponential generating function identity for Eulerian polynomials over any commutative
$\mathbb{Q}$-algebra $R$: for every $t \in R$,
$$\bigl(t - e^{(t - 1) X}\bigr) \sum_{k = 0}^\infty A_k(t) \frac{X^k}{k!} = t - 1.$$ -/
theorem powerSeries_eulerianPoly_mul {R : Type*} [CommRing R] [Algebra ℚ R] (t : R) :
    (PowerSeries.C t - PowerSeries.rescale (t - 1) (PowerSeries.exp R)) *
        PowerSeries.mk (fun k ↦
          Equiv.Perm.eulerianPoly t 1 k * algebraMap ℚ R (1 / (k.factorial : ℚ))) =
      PowerSeries.C (t - 1) := by
  ext k
  let F : R⟦X⟧ := eulerianEGF R t
  let D : R⟦X⟧ := PowerSeries.C t - PowerSeries.rescale (t - 1) (PowerSeries.exp R)
  change PowerSeries.coeff k (D * F) = PowerSeries.coeff k (PowerSeries.C (t - 1))
  rcases k with _ | m
  · rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [D, F, eulerianEGF, map_sub]
  · set k : ℕ := m + 1
    have hk : 1 ≤ k := Nat.succ_pos m
    rw [PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m), mul_comm, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i F * PowerSeries.coeff j D),
      Finset.sum_range_succ, Nat.sub_self]
    have hj_k : PowerSeries.coeff k F * PowerSeries.coeff 0 D =
        Equiv.Perm.eulerianPoly t 1 k * (t - 1) * algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
      simp [F, D, eulerianEGF, map_sub]; ring
    have hsum_lt :
        ∑ j ∈ Finset.range k, PowerSeries.coeff j F * PowerSeries.coeff (k - j) D =
          -(t - 1) *
            (∑ j ∈ Finset.range k,
              (k.choose j : R) * Equiv.Perm.eulerianPoly t 1 j * (t - 1) ^ (k - 1 - j)) *
            algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
      have hterm : ∀ j ∈ Finset.range k,
          PowerSeries.coeff j F * PowerSeries.coeff (k - j) D =
            -((t - 1) * ((k.choose j : R) * Equiv.Perm.eulerianPoly t 1 j *
              (t - 1) ^ (k - 1 - j)) * algebraMap ℚ R (1 / (k.factorial : ℚ))) := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hkj_ne : k - j ≠ 0 := by omega
        have hkj_succ : k - j = 1 + (k - 1 - j) := by omega
        have hfact : algebraMap ℚ R (1 / ((k - j).factorial : ℚ)) *
            algebraMap ℚ R (1 / (j.factorial : ℚ)) =
            (k.choose j : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
          rw [← map_mul, factorial_div_mul_factorial_rat k j hjk.le, map_mul, map_natCast]
        have hpow : (t - 1) ^ (k - j) = (t - 1) * (t - 1) ^ (k - 1 - j) := by
          rw [hkj_succ, pow_add, pow_one]
        simp only [F, D, eulerianEGF, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C,
          ite_eq_right hkj_ne, zero_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_neg]
        rw [hpow]
        linear_combination
          -(Equiv.Perm.eulerianPoly t 1 j * (t - 1) * (t - 1) ^ (k - 1 - j)) * hfact
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hj_k, hsum_lt, ← eulerianPoly_recurrence t hk]; ring

/-- Field specialization of `QSeries.powerSeries_eulerianPoly_mul` over any field of
characteristic zero. -/
theorem powerSeries_eulerianPoly_mul_of_field {K : Type*} [Field K] [CharZero K] (t : K) :
    (PowerSeries.C t - PowerSeries.rescale (t - 1) (PowerSeries.exp K)) *
        PowerSeries.mk (fun k ↦ Equiv.Perm.eulerianPoly t 1 k / (k.factorial : K)) =
      PowerSeries.C (t - 1) := by
  have h := powerSeries_eulerianPoly_mul t
  have hmk :
      PowerSeries.mk (fun k ↦
          Equiv.Perm.eulerianPoly t 1 k * algebraMap ℚ K (1 / (k.factorial : ℚ))) =
        PowerSeries.mk (fun k ↦ Equiv.Perm.eulerianPoly t 1 k / (k.factorial : K)) := by
    ext k; simp [div_eq_mul_inv]
  rwa [hmk] at h

private lemma summable_norm_eulerianPoly_div_factorial {t x : ℂ}
    (hx : ‖x‖ * max ‖t‖ 1 < 1) :
    Summable fun k : ℕ ↦ ‖Equiv.Perm.eulerianPoly t 1 k * x ^ k / (k.factorial : ℂ)‖ := by
  have hnonneg : 0 ≤ ‖x‖ * max ‖t‖ 1 :=
    mul_nonneg (norm_nonneg x) (le_trans zero_le_one (le_max_right _ _))
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_geometric_of_lt_one hnonneg hx)
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_le_iff₀ hfact_pos, mul_pow]
  calc
    ‖Equiv.Perm.eulerianPoly t 1 k‖ * ‖x‖ ^ k
      ≤ ((k.factorial : ℝ) * max ‖t‖ 1 ^ k) * ‖x‖ ^ k :=
        mul_le_mul_of_nonneg_right (norm_eulerianPoly_le t k) (by positivity)
    _ = ‖x‖ ^ k * max ‖t‖ 1 ^ k * (k.factorial : ℝ) := by ring

/-- Analytic exponential generating function for the Eulerian polynomials over $\mathbb{C}$:
for $\lVert x \rVert \max(\lVert t \rVert, 1) < 1$ and $t \ne e^{x(t - 1)}$ (which in particular
implies $t \ne 1$),
$$\sum_{k = 0}^\infty A_k(t) \frac{x^k}{k!} = \frac{t - 1}{t - e^{x(t - 1)}}.$$ -/
theorem hasSum_eulerianPoly_div_factorial {t x : ℂ}
    (hx : ‖x‖ * max ‖t‖ 1 < 1) (hne : t ≠ Complex.exp (x * (t - 1))) :
    HasSum (fun k : ℕ ↦ Equiv.Perm.eulerianPoly t 1 k * x ^ k / (k.factorial : ℂ))
      ((t - 1) / (t - Complex.exp (x * (t - 1)))) := by
  have hsum_norm_egf := summable_norm_eulerianPoly_div_factorial hx
  have hsum_egf : Summable fun k : ℕ ↦ Equiv.Perm.eulerianPoly t 1 k * x ^ k / (k.factorial : ℂ) :=
    hsum_norm_egf.of_norm
  let a : ℕ → ℂ := fun n ↦
    PowerSeries.coeff n (PowerSeries.C t - PowerSeries.rescale (t - 1) (PowerSeries.exp ℂ)) * x ^ n
  let b : ℕ → ℂ := fun k ↦ Equiv.Perm.eulerianPoly t 1 k * x ^ k / (k.factorial : ℂ)
  have hexp_hasSum : HasSum (fun n : ℕ ↦ (x * (t - 1)) ^ n / (n.factorial : ℂ))
      (Complex.exp (x * (t - 1))) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (x * (t - 1))
  have ha_hasSum : HasSum a (t - Complex.exp (x * (t - 1))) := by
    have hC : HasSum (fun n : ℕ ↦ if n = 0 then t else 0) t := hasSum_ite_eq 0 t
    have hE : HasSum (fun n : ℕ ↦ (t - 1) ^ n * (1 / (n.factorial : ℂ)) * x ^ n)
        (Complex.exp (x * (t - 1))) := by
      refine hexp_hasSum.congr_fun fun n ↦ ?_
      rw [mul_comm x (t - 1), mul_pow]; ring
    refine (hC.sub hE).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp [a]
    | succ m => simp [a, map_sub]
  have ha_summable_norm : Summable fun n ↦ ‖a n‖ := by
    have h1 : Summable fun n : ℕ ↦ ‖if n = 0 then t else (0 : ℂ)‖ :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [show n ≠ 0 by simpa using hn]
    have h2 : Summable fun n : ℕ ↦ ‖(x * (t - 1)) ^ n / (n.factorial : ℂ)‖ :=
      (NormedSpace.expSeries_div_summable (x * (t - 1))).norm
    refine (h1.add h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    cases n with
    | zero =>
      simp only [a, map_sub, PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one,
        mul_one]
      exact (norm_sub_le t 1).trans (by simp)
    | succ m =>
      have ha_eq : a (m + 1) = -((x * (t - 1)) ^ (m + 1) / ((m + 1).factorial : ℂ)) := by
        simp only [a, map_sub, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
          PowerSeries.coeff_rescale, PowerSeries.coeff_exp, zero_sub, neg_mul]
        simp [mul_pow, div_eq_mul_inv]; ring
      rw [ha_eq, norm_neg]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have hprod :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_summable_norm hsum_norm_egf
  have hanti : (∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2) = t - 1 := by
    have hterm : ∀ n : ℕ, ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2 =
        if n = 0 then t - 1 else 0 := by
      intro n
      have hps := congrArg (PowerSeries.coeff n) (powerSeries_eulerianPoly_mul_of_field t)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_C] at hps
      calc
        ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2
          = (∑ ij ∈ Finset.antidiagonal n,
              PowerSeries.coeff ij.1
                  (PowerSeries.C t - PowerSeries.rescale (t - 1) (PowerSeries.exp ℂ)) *
                PowerSeries.coeff ij.2
                  (PowerSeries.mk fun k ↦ Equiv.Perm.eulerianPoly t 1 k / (k.factorial : ℂ))) *
              x ^ n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ij hij ↦ ?_
            simp only [a, b, PowerSeries.coeff_mk]
            rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring
        _ = (if n = 0 then t - 1 else 0) * x ^ n := by rw [hps]
        _ = if n = 0 then t - 1 else 0 := by split_ifs with hn0 <;> simp [hn0]
    simp_rw [hterm]
    exact tsum_eq_single 0 fun n hn ↦ ite_eq_right hn
  have hmul_eq : (t - Complex.exp (x * (t - 1))) * (∑' k : ℕ, b k) = t - 1 := by
    rw [← ha_hasSum.tsum_eq, hprod, hanti]
  have htsum_eq : (∑' k : ℕ, b k) = (t - 1) / (t - Complex.exp (x * (t - 1))) :=
    eq_div_of_mul_eq (sub_ne_zero.mpr hne) (by rw [mul_comm]; exact hmul_eq)
  rw [← htsum_eq]; exact hsum_egf.hasSum

/-- Exponential-shifted form of the analytic Eulerian exponential generating function over
$\mathbb{C}$: for $\lVert u \rVert \max(\lVert x \rVert, 1) < 1$ and $e^{x u} \ne x e^u$ (which in
particular implies $x \ne 1$),
$$\sum_{k = 0}^\infty A_k(x) \frac{u^k}{k!} = \frac{(1 - x) e^u}{e^{x u} - x e^u}.$$ -/
theorem hasSum_eulerianPoly_div_factorial_exp {x u : ℂ}
    (hu : ‖u‖ * max ‖x‖ 1 < 1) (hne : Complex.exp (x * u) ≠ x * Complex.exp u) :
    HasSum (fun k : ℕ ↦ Equiv.Perm.eulerianPoly x 1 k * u ^ k / (k.factorial : ℂ))
      ((1 - x) * Complex.exp u / (Complex.exp (x * u) - x * Complex.exp u)) := by
  have hexp_split : Complex.exp (x * u) = Complex.exp (u * (x - 1)) * Complex.exp u := by
    rw [← Complex.exp_add]; congr 1; ring
  have hne' : x ≠ Complex.exp (u * (x - 1)) := fun h ↦ hne (by rw [hexp_split, ← h])
  have h := hasSum_eulerianPoly_div_factorial hu hne'
  have hrhs : (x - 1) / (x - Complex.exp (u * (x - 1))) =
      (1 - x) * Complex.exp u / (Complex.exp (x * u) - x * Complex.exp u) := by
    rw [hexp_split, ← sub_mul,
      show (1 - x) * Complex.exp u = -(x - 1) * Complex.exp u by ring,
      show (Complex.exp (u * (x - 1)) - x) * Complex.exp u =
        -(x - Complex.exp (u * (x - 1))) * Complex.exp u by ring,
      mul_div_mul_right _ _ (Complex.exp_ne_zero u), neg_div_neg_eq]
  rwa [hrhs] at h

/-- Limiting $t = 1$ case of the Eulerian exponential generating function on $\lVert x \rVert < 1$:
$\sum_{k = 0}^\infty A_k(1) \frac{x^k}{k!} = (1 - x)^{-1}$. -/
theorem hasSum_eulerianPoly_one_div_factorial {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦ Equiv.Perm.eulerianPoly (1 : ℂ) 1 k * x ^ k / (k.factorial : ℂ))
      ((1 - x)⁻¹) := by
  have hfun : (fun k : ℕ ↦ Equiv.Perm.eulerianPoly (1 : ℂ) 1 k * x ^ k / (k.factorial : ℂ)) =
      fun k : ℕ ↦ x ^ k := by
    ext k
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Equiv.Perm.eulerianPoly_one_one, mul_div_cancel_left₀ _ hk]
  rw [hfun]
  exact hasSum_geometric_of_norm_lt_one hx

end RecurrenceAndEGF

/-! ### 4. Faulhaber power sum and Bernoulli--Eulerian sum identity -/

section FaulhaberAndBernoulliEulerian

/-- **Faulhaber's power-sum formula** over any commutative $\mathbb{Q}$-algebra $R$: for every
$k \ge 1$ and $n \in \mathbb{N}$,
$$\sum_{m = 1}^{n - 1} m^k =
  \frac{1}{k + 1} \sum_{j = 0}^k \binom{k + 1}{j} B_j n^{k + 1 - j}.$$ -/
theorem sum_Ico_one_pow_eq_bernoulli {R : Type*} [CommRing R] [Algebra ℚ R]
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ m ∈ Finset.Ico 1 n, (m : R) ^ k =
      algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose j : R) * algebraMap ℚ R (bernoulli j) * (n : R) ^ (k + 1 - j) := by
  have hq_range : ∑ m ∈ Finset.Ico 1 n, (m : ℚ) ^ k = ∑ m ∈ Finset.range n, (m : ℚ) ^ k := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), Nat.cast_zero,
        zero_pow (Nat.ne_of_gt hk), zero_add]
  have hq :
      ∑ m ∈ Finset.Ico 1 n, (m : ℚ) ^ k =
        (1 / ((k + 1 : ℕ) : ℚ)) *
          ∑ j ∈ Finset.range (k + 1),
            ((k + 1).choose j : ℚ) * bernoulli j * (n : ℚ) ^ (k + 1 - j) := by
    rw [hq_range, sum_range_pow n k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hmap := congrArg (algebraMap ℚ R) hq
  simpa only [map_sum, map_mul, map_pow, map_natCast] using hmap

/-- Field specialization of `QSeries.sum_Ico_one_pow_eq_bernoulli` over any field of
characteristic zero. -/
theorem sum_Ico_one_pow_eq_bernoulli_of_field {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ m ∈ Finset.Ico 1 n, (m : K) ^ k =
      (1 / ((k + 1 : ℕ) : K)) *
        ∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose j : K) * (bernoulli j : K) * (n : K) ^ (k + 1 - j) := by
  simpa only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
    sum_Ico_one_pow_eq_bernoulli (R := K) hk n

/-- The mixed Bernoulli--Eulerian sum
$$S_k(t) := \frac{1}{k + 1} \sum_{j = 0}^k \binom{k + 1}{j} B_j (1 - t)^j A_{k + 1 - j}(t)$$
defined over any commutative $\mathbb{Q}$-algebra $R$. -/
def bernoulliEulerianSum {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (t : R) : R :=
  algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
    ∑ j ∈ Finset.range (k + 1),
      ((k + 1).choose j : R) * algebraMap ℚ R (bernoulli j) * (1 - t) ^ j *
        Equiv.Perm.eulerianPoly t 1 (k + 1 - j)

/-- Definitional formula for `QSeries.bernoulliEulerianSum`. -/
theorem bernoulliEulerianSum_def {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (t : R) :
    bernoulliEulerianSum k t =
      algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose j : R) * algebraMap ℚ R (bernoulli j) * (1 - t) ^ j *
            Equiv.Perm.eulerianPoly t 1 (k + 1 - j) :=
  rfl

/-- Field expression for `QSeries.bernoulliEulerianSum` over a field of characteristic zero. -/
theorem bernoulliEulerianSum_eq_div {K : Type*} [Field K] [CharZero K] (k : ℕ) (t : K) :
    bernoulliEulerianSum k t =
      (1 / ((k + 1 : ℕ) : K)) *
        ∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose j : K) * (bernoulli j : K) * (1 - t) ^ j *
            Equiv.Perm.eulerianPoly t 1 (k + 1 - j) := by
  simp [bernoulliEulerianSum_def]

/-- Base value $S_0(t) = 1$ for every $t$ in any commutative $\mathbb{Q}$-algebra. -/
@[simp]
theorem bernoulliEulerianSum_zero {R : Type*} [CommRing R] [Algebra ℚ R] (t : R) :
    bernoulliEulerianSum 0 t = 1 := by
  simp [bernoulliEulerianSum_def]

private lemma map_bernoulliEulerianSum {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) (t : R) :
    f (bernoulliEulerianSum k t) = bernoulliEulerianSum k (f t) := by
  simp only [bernoulliEulerianSum_def, map_mul, map_sum, map_pow, map_sub, map_one, map_natCast,
    RingHom.map_rat_algebraMap, map_eulerianPoly]

private lemma bernoulliEulerianSum_powerSeries_id :
    let t : ℚ[X] := Polynomial.X
    let B : (ℚ[X])⟦X⟧ := PowerSeries.rescale (1 - t) (bernoulliPowerSeries ℚ[X])
    let EPlus : (ℚ[X])⟦X⟧ := PowerSeries.rescale (t - 1) (PowerSeries.exp ℚ[X])
    let F : (ℚ[X])⟦X⟧ := eulerianEGF ℚ[X] t
    B * (F - 1) = F * (PowerSeries.X * EPlus) := by
  intro t B EPlus F
  let EMinus : (ℚ[X])⟦X⟧ := PowerSeries.rescale (1 - t) (PowerSeries.exp ℚ[X])
  have hE_inv : EMinus * EPlus = 1 := by
    dsimp [EMinus, EPlus]
    rw [PowerSeries.exp_mul_exp_eq_exp_add, show (1 - t) + (t - 1) = 0 by ring,
      PowerSeries.rescale_zero]
    simp
  have hB : B * (EMinus - 1) = PowerSeries.C (1 - t) * PowerSeries.X := by
    have h0 := congrArg (PowerSeries.rescale (1 - t)) (bernoulliPowerSeries_mul_exp_sub_one ℚ[X])
    simpa [B, EMinus] using h0
  have hFE : (PowerSeries.C t - EPlus) * F = PowerSeries.C (t - 1) := by
    dsimp [F, eulerianEGF, EPlus]; exact powerSeries_eulerianPoly_mul t
  have hF : (PowerSeries.C t - EPlus) * (F - 1) = EPlus - 1 := by
    rw [mul_sub, mul_one, hFE]
    simp [map_sub]
  have hmul :
      (PowerSeries.C t - EPlus) * (EMinus - 1) * (B * (F - 1)) =
        (PowerSeries.C t - EPlus) * (EMinus - 1) * (F * (PowerSeries.X * EPlus)) := by
    calc
      (PowerSeries.C t - EPlus) * (EMinus - 1) * (B * (F - 1))
        = (B * (EMinus - 1)) * ((PowerSeries.C t - EPlus) * (F - 1)) := by ring
      _ = PowerSeries.C (t - 1) * PowerSeries.X * (1 - EPlus) := by
          rw [hB, hF, show (1 - t) = -(t - 1) by ring, map_neg]; ring
      _ = (PowerSeries.C t - EPlus) * (EMinus - 1) * (F * (PowerSeries.X * EPlus)) := by
          rw [← hFE, show (1 - EPlus) = (EMinus - 1) * EPlus by rw [sub_mul, one_mul, hE_inv]]
          ring
  have hc1 : PowerSeries.C t - EPlus ≠ 0 := fun h ↦ by
    have h0 := congrArg (PowerSeries.coeff 0) h
    rw [map_sub, PowerSeries.coeff_C, ite_eq_left rfl, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_exp] at h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp [t] at hev
  have hc2 : EMinus - 1 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun φ : (ℚ[X])⟦X⟧ ↦ Polynomial.eval 0 (PowerSeries.coeff 1 φ)) h
    simp [EMinus, t] at h1
  exact mul_left_cancel₀ (mul_ne_zero hc1 hc2) hmul

private lemma factorial_mul_choose_div_rat (k j : ℕ) (hjk : j ≤ k) :
    (k.factorial : ℚ) * ((1 / (j.factorial : ℚ)) * (1 / ((k + 1 - j).factorial : ℚ))) =
      (1 / ((k + 1 : ℕ) : ℚ)) * ((k + 1).choose j : ℚ) := by
  have hne_k1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hne_j : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hne_kj1 : ((k + 1 - j).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1 - j))
  have hch : ((k + 1).choose j : ℚ) * (j.factorial : ℚ) * ((k + 1 - j).factorial : ℚ) =
      ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hjk)
    rw [Nat.factorial_succ] at h1; exact_mod_cast h1
  rw [one_div_mul_one_div, mul_one_div, div_eq_iff (mul_ne_zero hne_j hne_kj1),
    one_div_mul_eq_div, div_mul_eq_mul_div, eq_div_iff hne_k1]
  linarith

private lemma factorial_mul_div_factorial_rat (k j : ℕ) (hjk : j ≤ k) :
    (k.factorial : ℚ) * ((1 / (j.factorial : ℚ)) * (1 / ((k - j).factorial : ℚ))) =
      (k.choose j : ℚ) := by
  have h := factorial_div_mul_factorial_rat k j hjk
  have hne_k : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    (k.factorial : ℚ) * ((1 / (j.factorial : ℚ)) * (1 / ((k - j).factorial : ℚ)))
      = (k.factorial : ℚ) * ((k.choose j : ℚ) * (1 / (k.factorial : ℚ))) := by
        rw [mul_comm (1 / (j.factorial : ℚ)), h]
    _ = (k.choose j : ℚ) := by field_simp [hne_k]

/-- Binomial identity for `QSeries.bernoulliEulerianSum`: over any commutative
$\mathbb{Q}$-algebra $R$ and for every $k \in \mathbb{N}$ and $t \in R$,
$$S_k(t) = \sum_{j = 0}^k \binom{k}{j} A_j(t) (t - 1)^{k - j}.$$ -/
theorem bernoulliEulerianSum_eq_sum_choose {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (t : R) :
    bernoulliEulerianSum k t =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) * Equiv.Perm.eulerianPoly t 1 j * (t - 1) ^ (k - j) := by
  have hps := bernoulliEulerianSum_powerSeries_id
  have hcoeff := congrArg
    (fun φ : (ℚ[X])⟦X⟧ ↦ (k.factorial : ℚ[X]) * PowerSeries.coeff (k + 1) φ) hps
  have hlhs_coeff :
      (k.factorial : ℚ[X]) *
          PowerSeries.coeff (k + 1)
            (PowerSeries.rescale (1 - Polynomial.X) (bernoulliPowerSeries ℚ[X]) *
              (eulerianEGF ℚ[X] Polynomial.X - 1)) =
        bernoulliEulerianSum k Polynomial.X := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i
            (PowerSeries.rescale (1 - Polynomial.X) (bernoulliPowerSeries ℚ[X])) *
          PowerSeries.coeff j (eulerianEGF ℚ[X] Polynomial.X - 1)),
      Finset.sum_range_succ, Nat.sub_self]
    have hlast :
        PowerSeries.coeff (k + 1)
            (PowerSeries.rescale (1 - Polynomial.X) (bernoulliPowerSeries ℚ[X])) *
          PowerSeries.coeff 0 (eulerianEGF ℚ[X] Polynomial.X - 1) = 0 := by
      simp [eulerianEGF]
    rw [hlast, add_zero, Finset.mul_sum, bernoulliEulerianSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hkj_pos : k + 1 - j ≠ 0 := by omega
    have hrat :
        (k.factorial : ℚ[X]) *
            (algebraMap ℚ ℚ[X] (1 / (j.factorial : ℚ)) *
              algebraMap ℚ ℚ[X] (1 / ((k + 1 - j).factorial : ℚ))) =
          algebraMap ℚ ℚ[X] (1 / ((k + 1 : ℕ) : ℚ)) * ((k + 1).choose j : ℚ[X]) := by
      rw [← map_natCast (algebraMap ℚ ℚ[X]) k.factorial, ← map_mul, ← map_mul,
        factorial_mul_choose_div_rat k j hjk, map_mul, map_natCast]
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, bernoulliPowerSeries,
      map_sub, PowerSeries.coeff_one, ite_eq_right hkj_pos, sub_zero, eulerianEGF]
    rw [div_eq_mul_inv, ← one_div, map_mul]
    linear_combination
      (algebraMap ℚ ℚ[X] (bernoulli j) * (1 - Polynomial.X) ^ j *
        Equiv.Perm.eulerianPoly Polynomial.X 1 (k + 1 - j)) * hrat
  have hrhs_coeff :
      (k.factorial : ℚ[X]) *
          PowerSeries.coeff (k + 1)
            (eulerianEGF ℚ[X] Polynomial.X *
              (PowerSeries.X * PowerSeries.rescale (Polynomial.X - 1) (PowerSeries.exp ℚ[X]))) =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℚ[X]) * Equiv.Perm.eulerianPoly Polynomial.X 1 j *
            (Polynomial.X - 1) ^ (k - j) := by
    rw [mul_comm PowerSeries.X, ← mul_assoc, mul_comm _ PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (eulerianEGF ℚ[X] Polynomial.X) *
          PowerSeries.coeff j (PowerSeries.rescale (Polynomial.X - 1) (PowerSeries.exp ℚ[X]))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hrat :
        (k.factorial : ℚ[X]) *
            (algebraMap ℚ ℚ[X] (1 / (j.factorial : ℚ)) *
              algebraMap ℚ ℚ[X] (1 / ((k - j).factorial : ℚ))) =
          (k.choose j : ℚ[X]) := by
      rw [← map_natCast (algebraMap ℚ ℚ[X]) k.factorial, ← map_mul, ← map_mul,
        factorial_mul_div_factorial_rat k j hjk, map_natCast]
    simp only [eulerianEGF, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    linear_combination
      (Equiv.Perm.eulerianPoly Polynomial.X 1 j * (Polynomial.X - 1) ^ (k - j)) * hrat
  rw [hlhs_coeff, hrhs_coeff] at hcoeff
  let φ : ℚ[X] →+* R := (Polynomial.aeval (R := ℚ) (A := R) t).toRingHom
  have hφX : φ Polynomial.X = t := Polynomial.aeval_X t
  have hev := congrArg φ hcoeff
  rw [map_bernoulliEulerianSum φ k Polynomial.X, hφX] at hev
  simpa only [map_sum, map_mul, map_pow, map_sub, map_natCast, map_one,
    map_eulerianPoly, hφX] using hev

/-- Relation between Bernoulli numbers and Eulerian polynomials: for every $k \ge 1$ and $t$ in
any commutative $\mathbb{Q}$-algebra $R$,
$$\frac{1}{k + 1} \sum_{j = 0}^k \binom{k + 1}{j} B_j (1 - t)^j A_{k + 1 - j}(t) = t A_k(t).$$ -/
theorem bernoulliEulerianSum_eq_of_pos {R : Type*} [CommRing R] [Algebra ℚ R]
    {k : ℕ} (hk : 1 ≤ k) (t : R) :
    bernoulliEulerianSum k t = t * Equiv.Perm.eulerianPoly t 1 k := by
  rw [bernoulliEulerianSum_eq_sum_choose, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
    pow_zero, Nat.cast_one, one_mul, mul_one]
  have hsum :
      ∑ j ∈ Finset.range k, (k.choose j : R) * Equiv.Perm.eulerianPoly t 1 j * (t - 1) ^ (k - j) =
        (t - 1) * Equiv.Perm.eulerianPoly t 1 k := by
    rw [eulerianPoly_recurrence t hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hexp : k - j = 1 + (k - 1 - j) := by omega
    rw [hexp, pow_add, pow_one]; ring
  rw [hsum]; ring

/-- Sharpness witness for `QSeries.bernoulliEulerianSum_eq_of_pos`: at $k = 0$, the identity
fails whenever $t \ne 1$. -/
theorem bernoulliEulerianSum_zero_ne {R : Type*} [CommRing R] [Algebra ℚ R]
    {t : R} (ht : t ≠ 1) :
    bernoulliEulerianSum 0 t ≠ t * Equiv.Perm.eulerianPoly t 1 0 := by
  rw [bernoulliEulerianSum_zero, Equiv.Perm.eulerianPoly_zero, mul_one]
  exact ht.symm

end FaulhaberAndBernoulliEulerian

end QSeries

end Papers.arxiv_2501_15869
