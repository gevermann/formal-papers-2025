module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Spivey-type
   recurrence relation for fully degenerate Bell polynomials", arXiv:2509.05761v1,
   https://arxiv.org/abs/2509.05761v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05761.GeneratingFunctions
public import Papers.arxiv_2509_05761.BivariateEGF

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-!
# Spivey-Type Recurrence Relations and Classical Limits

Main theorems and classical $\lambda = 0$ / real $\lambda \to 0$ limit corollaries from
Sections 1 and 2 of Taekyun Kim and Dae San Kim,
*Spivey-type recurrence relation for fully degenerate Bell polynomials* (`arXiv:2509.05761v1`).

## Main declarations

- `Papers.arxiv_2509_05761.spivey_degenerateBellPoly`: Eq. (2), the Kim--Kim Spivey-type
  recurrence relation for degenerate Bell polynomials $\phi_{n+m,\lambda}(x)$ over any
  commutative ring $A$.
- `Papers.arxiv_2509_05761.spivey_fullyDegenerateBellNum`: Theorem 2.1, the Spivey-type
  recurrence relation for fully degenerate Bell numbers $\mathrm{Bel}_{n+m,\lambda}$ over any
  commutative ring $A$.
- `Papers.arxiv_2509_05761.spivey_fullyDegenerateBellPoly`: Theorem 2.2 / Eq. (4), the
  Spivey-type recurrence relation for fully degenerate Bell polynomials
  $\mathrm{Bel}_{n+m,\lambda}(x)$ over any commutative ring $A$.
- `Papers.arxiv_2509_05761.spivey_degenerateFubiniPoly`: Theorem 2.3, the Spivey-type
  recurrence relation for degenerate Fubini polynomials $F_{n+m,\lambda}(t)$ over any commutative
  ring $A$.
- `Papers.arxiv_2509_05761.spivey_bellNum`, `Papers.arxiv_2509_05761.spivey_bellPoly`,
  `Papers.arxiv_2509_05761.spivey_fubiniPoly`, plus `tendsto_spivey_*`: classical $\lambda = 0$
  identities (Eqs. (1), (3), and $F_{n+m}(t)$) and continuous $\lambda \to 0$ limits over
  $\mathbb{R}$.
- `Papers.arxiv_2509_05761.exists_spiveyRecurrence_witness`: concrete non-vacuity and
  separation witnesses on $\mathbb{Q}$ and $\mathbb{R}$.
-/

public section

open Finset Polynomial
open scoped Topology PowerSeries

namespace Papers.arxiv_2509_05761

/-! ### Spivey-type recurrence relations over commutative rings -/

section SpiveyRecurrenceRatAlg

private lemma invOneSubPow_one_val_pow (R : Type*) [CommRing R] (k : ℕ) :
    (PowerSeries.invOneSubPow R 1).val ^ k = (PowerSeries.invOneSubPow R k).val := by
  induction k with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← Units.val_mul, ← PowerSeries.invOneSubPow_add]

private lemma aeval_fin2_eq_of_map_intCast {A : Type*} [CommRing A]
    (p q : MvPolynomial (Fin 2) ℤ)
    (hpq : MvPolynomial.map (Int.castRingHom ℚ) p = MvPolynomial.map (Int.castRingHom ℚ) q)
    (lam x : A) :
    MvPolynomial.eval₂Hom (Int.castRingHom A) ![lam, x] p =
      MvPolynomial.eval₂Hom (Int.castRingHom A) ![lam, x] q :=
  congrArg (MvPolynomial.eval₂Hom (Int.castRingHom A) ![lam, x])
    (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hpq)

private lemma spivey_degenerateBellPoly_ratAlg {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (n m : ℕ) :
    degenerateBellPoly lam x (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam m k * (n.choose l : R) * x ^ k *
          degenerateDescFactorial lam ((k : R) - (m : R) * lam) (n - l) *
          degenerateBellPoly lam x l := by
  let a : ℕ → R := degenerateBellPoly lam x
  let b : ℕ → ℕ → R := fun k j ↦
    x ^ k * degenerateDescFactorial lam ((k : R) - (m : R) * lam) j
  let A₀ : R⟦X⟧ := PowerSeries.mk fun l ↦ algebraMap ℚ R (1 / (l.factorial : ℚ)) * a l
  let w₀ : R⟦X⟧ := PowerSeries.C x * PowerSeries.degExp lam 1
  have hdeg_pow : ∀ k : ℕ, (PowerSeries.degExp lam 1) ^ k = PowerSeries.degExp lam (k : R) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← PowerSeries.degExp_add, Nat.cast_succ]
  have hw₀ : ∀ k : ℕ, w₀ ^ k * PowerSeries.degExp lam (-((m : R) * lam)) =
      PowerSeries.mk fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) * b k j := fun k ↦ by
    ext j
    rw [show w₀ ^ k = PowerSeries.C (x ^ k) * PowerSeries.degExp lam (k : R) by
      simp [w₀, mul_pow, ← map_pow, hdeg_pow],
      mul_assoc, ← PowerSeries.degExp_add,
      show (k : R) + -((m : R) * lam) = (k : R) - (m : R) * lam by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp, PowerSeries.coeff_mk, Algebra.smul_def,
      one_div]
    dsimp only [b]
    ring
  have hegf := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 m))
    (MvPowerSeries.bivariate_egf_degenerateBellPoly lam x)
  rw [fin2_coeff_eq_choose_mul] at hegf
  have hrhs := fin2_coeff_subst_sum_all lam (PowerSeries.exp R) A₀ w₀ a b n m rfl hw₀
  dsimp only [A₀, w₀] at hrhs
  rw [hrhs] at hegf
  refine cancel_inv_factorial_mul hegf |>.trans (Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_)
  have hfac : PowerSeries.coeff k (PowerSeries.exp R) * (k.factorial : R) = 1 := by
    rw [PowerSeries.coeff_exp, ← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
  dsimp only [a, b]
  rw [hfac, one_mul]
  ring

private lemma spivey_fullyDegenerateBellPoly_ratAlg {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (n m : ℕ) :
    fullyDegenerateBellPoly lam x (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        degenerateDescFactorial lam 1 k * degenerateStirlingSecond lam m k *
          (n.choose l : R) * x ^ k *
          twoVarDegFubiniPoly lam (k : R) (-lam * x) ((k : R) - (m : R) * lam) (n - l) *
          fullyDegenerateBellPoly lam x l := by
  let a : ℕ → R := fullyDegenerateBellPoly lam x
  let b : ℕ → ℕ → R := fun k j ↦
    x ^ k * twoVarDegFubiniPoly lam (k : R) (-lam * x) ((k : R) - (m : R) * lam) j
  let c₀ : R⟦X⟧ :=
    (PowerSeries.invOneSubPow R 1).val.subst
      (PowerSeries.C (-lam * x) * (PowerSeries.degExp lam 1 - 1))
  let A₀ : R⟦X⟧ := PowerSeries.mk fun l ↦ algebraMap ℚ R (1 / (l.factorial : ℚ)) * a l
  let w₀ : R⟦X⟧ := PowerSeries.C x * PowerSeries.degExp lam 1 * c₀
  have hc₀0 : PowerSeries.HasSubst (PowerSeries.C (-lam * x) * (PowerSeries.degExp lam 1 - 1)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hdeg_pow : ∀ k : ℕ, (PowerSeries.degExp lam 1) ^ k = PowerSeries.degExp lam (k : R) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← PowerSeries.degExp_add, Nat.cast_succ]
  have hw₀ : ∀ k : ℕ, w₀ ^ k * PowerSeries.degExp lam (-((m : R) * lam)) =
      PowerSeries.mk fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) * b k j := fun k ↦ by
    have hc_pow : c₀ ^ k =
        (PowerSeries.invOneSubPow R k).val.subst
          (PowerSeries.C (-lam * x) * (PowerSeries.degExp lam 1 - 1)) := by
      dsimp only [c₀]
      rw [← PowerSeries.subst_pow hc₀0, invOneSubPow_one_val_pow]
    have hmul : w₀ ^ k * PowerSeries.degExp lam (-((m : R) * lam)) =
        PowerSeries.C (x ^ k) *
          ((PowerSeries.invOneSubPow R k).val.subst
              (PowerSeries.C (-lam * x) * (PowerSeries.degExp lam 1 - 1)) *
            PowerSeries.degExp lam ((k : R) - (m : R) * lam)) := by
      calc w₀ ^ k * PowerSeries.degExp lam (-((m : R) * lam))
          = (PowerSeries.C (x ^ k) * PowerSeries.degExp lam (k : R) * c₀ ^ k) *
              PowerSeries.degExp lam (-((m : R) * lam)) := by
            simp [w₀, mul_pow, ← map_pow, hdeg_pow]
        _ = PowerSeries.C (x ^ k) *
              (c₀ ^ k * (PowerSeries.degExp lam (k : R) *
                PowerSeries.degExp lam (-((m : R) * lam)))) := by ring
        _ = PowerSeries.C (x ^ k) *
              ((PowerSeries.invOneSubPow R k).val.subst
                  (PowerSeries.C (-lam * x) * (PowerSeries.degExp lam 1 - 1)) *
                PowerSeries.degExp lam ((k : R) - (m : R) * lam)) := by
            rw [hc_pow, ← PowerSeries.degExp_add, ← sub_eq_add_neg]
    rw [hmul, PowerSeries.invOneSubPow_subst_degExp_mul_degExp]
    ext j
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, one_div]
    dsimp only [b]
    ring
  have hegf := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 m))
    (MvPowerSeries.bivariate_egf_fullyDegenerateBellPoly lam x)
  rw [fin2_coeff_eq_choose_mul] at hegf
  have hrhs := fin2_coeff_subst_sum_all lam (PowerSeries.degExp lam 1) A₀ w₀ a b n m rfl hw₀
  dsimp only [A₀, w₀, c₀] at hrhs
  rw [hrhs] at hegf
  refine cancel_inv_factorial_mul hegf |>.trans (Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_)
  have hfac : PowerSeries.coeff k (PowerSeries.degExp lam 1) * (k.factorial : R) =
      degenerateDescFactorial lam 1 k := by
    rw [PowerSeries.coeff_degExp, Algebra.smul_def, mul_right_comm,
      ← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]
  dsimp only [a, b]
  rw [hfac]
  ring

private lemma spivey_degenerateFubiniPoly_ratAlg {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam t : R) (n m : ℕ) :
    degenerateFubiniPoly lam t (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        (k.factorial : R) * degenerateStirlingSecond lam m k * (n.choose l : R) * t ^ k *
          twoVarDegFubiniPoly lam (k : R) t ((k : R) - (m : R) * lam) (n - l) *
          degenerateFubiniPoly lam t l := by
  let a : ℕ → R := degenerateFubiniPoly lam t
  let b : ℕ → ℕ → R := fun k j ↦
    t ^ k * twoVarDegFubiniPoly lam (k : R) t ((k : R) - (m : R) * lam) j
  let c₀ : R⟦X⟧ :=
    (PowerSeries.invOneSubPow R 1).val.subst (PowerSeries.C t * (PowerSeries.degExp lam 1 - 1))
  let A₀ : R⟦X⟧ := PowerSeries.mk fun l ↦ algebraMap ℚ R (1 / (l.factorial : ℚ)) * a l
  let w₀ : R⟦X⟧ := PowerSeries.C t * PowerSeries.degExp lam 1 * c₀
  have hc₀0 : PowerSeries.HasSubst (PowerSeries.C t * (PowerSeries.degExp lam 1 - 1)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hdeg_pow : ∀ k : ℕ, (PowerSeries.degExp lam 1) ^ k = PowerSeries.degExp lam (k : R) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← PowerSeries.degExp_add, Nat.cast_succ]
  have hw₀ : ∀ k : ℕ, w₀ ^ k * PowerSeries.degExp lam (-((m : R) * lam)) =
      PowerSeries.mk fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) * b k j := fun k ↦ by
    have hc_pow : c₀ ^ k =
        (PowerSeries.invOneSubPow R k).val.subst
          (PowerSeries.C t * (PowerSeries.degExp lam 1 - 1)) := by
      dsimp only [c₀]
      rw [← PowerSeries.subst_pow hc₀0, invOneSubPow_one_val_pow]
    have hmul : w₀ ^ k * PowerSeries.degExp lam (-((m : R) * lam)) =
        PowerSeries.C (t ^ k) *
          ((PowerSeries.invOneSubPow R k).val.subst
              (PowerSeries.C t * (PowerSeries.degExp lam 1 - 1)) *
            PowerSeries.degExp lam ((k : R) - (m : R) * lam)) := by
      calc w₀ ^ k * PowerSeries.degExp lam (-((m : R) * lam))
          = (PowerSeries.C (t ^ k) * PowerSeries.degExp lam (k : R) * c₀ ^ k) *
              PowerSeries.degExp lam (-((m : R) * lam)) := by
            simp [w₀, mul_pow, ← map_pow, hdeg_pow]
        _ = PowerSeries.C (t ^ k) *
              (c₀ ^ k * (PowerSeries.degExp lam (k : R) *
                PowerSeries.degExp lam (-((m : R) * lam)))) := by ring
        _ = PowerSeries.C (t ^ k) *
              ((PowerSeries.invOneSubPow R k).val.subst
                  (PowerSeries.C t * (PowerSeries.degExp lam 1 - 1)) *
                PowerSeries.degExp lam ((k : R) - (m : R) * lam)) := by
            rw [hc_pow, ← PowerSeries.degExp_add, ← sub_eq_add_neg]
    rw [hmul, PowerSeries.invOneSubPow_subst_degExp_mul_degExp]
    ext j
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, one_div]
    dsimp only [b]
    ring
  have hegf := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 m))
    (MvPowerSeries.bivariate_egf_degenerateFubiniPoly lam t)
  rw [fin2_coeff_eq_choose_mul] at hegf
  have hrhs := fin2_coeff_subst_sum_all lam (PowerSeries.invOneSubPow R 1).val A₀ w₀ a b n m rfl hw₀
  dsimp only [A₀, w₀, c₀] at hrhs
  rw [hrhs] at hegf
  refine cancel_inv_factorial_mul hegf |>.trans (Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_)
  have hc1 : PowerSeries.coeff k (PowerSeries.invOneSubPow R 1).val = 1 := by
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    simp
  dsimp only [a, b]
  rw [hc1, one_mul]
  ring

end SpiveyRecurrenceRatAlg

/-! ### Universal Spivey-type recurrence relations over arbitrary commutative rings -/

section SpiveyRecurrences

variable {A : Type*} [CommRing A]

/-- Spivey-type recurrence relation for degenerate Bell polynomials:
$$\phi_{n+m,\lambda}(x) =
\sum_{k=0}^{m} \sum_{l=0}^{n} {m \brace k}_\lambda \binom{n}{l} x^k
(k - m\lambda)_{n-l,\lambda}\, \phi_{l,\lambda}(x)$$
over any commutative ring $A$ and for all $n, m \in \mathbb{N}$. -/
theorem spivey_degenerateBellPoly (lam x : A) (n m : ℕ) :
    degenerateBellPoly lam x (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam m k * (n.choose l : A) * x ^ k *
          degenerateDescFactorial lam ((k : A) - (m : A) * lam) (n - l) *
          degenerateBellPoly lam x l := by
  let L : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let Xv : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  let lhs : MvPolynomial (Fin 2) ℤ := degenerateBellPoly L Xv (n + m)
  let rhs : MvPolynomial (Fin 2) ℤ :=
    ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
      degenerateStirlingSecond L m k * (n.choose l : MvPolynomial (Fin 2) ℤ) * Xv ^ k *
        degenerateDescFactorial L ((k : MvPolynomial (Fin 2) ℤ) - (m : _) * L) (n - l) *
        degenerateBellPoly L Xv l
  have hpq : MvPolynomial.map (Int.castRingHom ℚ) lhs =
      MvPolynomial.map (Int.castRingHom ℚ) rhs := by
    simp only [lhs, rhs, L, Xv, map_sum, map_mul, map_sub, map_pow, map_natCast,
      MvPolynomial.map_X, RingHom.map_degenerateBellPoly, RingHom.map_degenerateStirlingSecond,
      RingHom.map_degenerateDescFactorial]
    exact spivey_degenerateBellPoly_ratAlg _ _ n m
  have hev := aeval_fin2_eq_of_map_intCast lhs rhs hpq lam x
  simpa only [lhs, rhs, L, Xv, map_sum, map_mul, map_sub, map_pow, map_natCast,
    MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    RingHom.map_degenerateBellPoly, RingHom.map_degenerateStirlingSecond,
    RingHom.map_degenerateDescFactorial] using hev

/-- Spivey-type recurrence relation for fully degenerate Bell polynomials:
$$\mathrm{Bel}_{n+m,\lambda}(x) =
\sum_{k=0}^{m} \sum_{l=0}^{n} (1)_{k,\lambda} {m \brace k}_\lambda \binom{n}{l} x^k
F_{n-l,\lambda}^{(k)}(-\lambda x, k - m\lambda)\, \mathrm{Bel}_{l,\lambda}(x)$$
over any commutative ring $A$ and for all $n, m \in \mathbb{N}$. -/
theorem spivey_fullyDegenerateBellPoly (lam x : A) (n m : ℕ) :
    fullyDegenerateBellPoly lam x (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        degenerateDescFactorial lam 1 k * degenerateStirlingSecond lam m k *
          (n.choose l : A) * x ^ k *
          twoVarDegFubiniPoly lam (k : A) (-lam * x) ((k : A) - (m : A) * lam) (n - l) *
          fullyDegenerateBellPoly lam x l := by
  let L : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let Xv : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  let lhs : MvPolynomial (Fin 2) ℤ := fullyDegenerateBellPoly L Xv (n + m)
  let rhs : MvPolynomial (Fin 2) ℤ :=
    ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
      degenerateDescFactorial L 1 k * degenerateStirlingSecond L m k *
        (n.choose l : MvPolynomial (Fin 2) ℤ) * Xv ^ k *
        twoVarDegFubiniPoly L (k : MvPolynomial (Fin 2) ℤ) (-L * Xv)
          ((k : MvPolynomial (Fin 2) ℤ) - (m : _) * L) (n - l) *
        fullyDegenerateBellPoly L Xv l
  have hpq : MvPolynomial.map (Int.castRingHom ℚ) lhs =
      MvPolynomial.map (Int.castRingHom ℚ) rhs := by
    simp only [lhs, rhs, L, Xv, map_sum, map_mul, map_sub, map_neg, map_pow, map_one,
      map_natCast, MvPolynomial.map_X, RingHom.map_fullyDegenerateBellPoly,
      RingHom.map_degenerateDescFactorial, RingHom.map_degenerateStirlingSecond,
      RingHom.map_twoVarDegFubiniPoly]
    exact spivey_fullyDegenerateBellPoly_ratAlg _ _ n m
  have hev := aeval_fin2_eq_of_map_intCast lhs rhs hpq lam x
  simpa only [lhs, rhs, L, Xv, map_sum, map_mul, map_sub, map_neg, map_pow, map_one,
    map_natCast, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    RingHom.map_fullyDegenerateBellPoly, RingHom.map_degenerateDescFactorial,
    RingHom.map_degenerateStirlingSecond, RingHom.map_twoVarDegFubiniPoly] using hev

/-- Spivey-type recurrence relation for fully degenerate Bell numbers:
$$\mathrm{Bel}_{n+m,\lambda} =
\sum_{l=0}^{n} \sum_{k=0}^{m} (1)_{k,\lambda} {m \brace k}_\lambda \binom{n}{l}
\mathrm{Bel}_{l,\lambda}\, F_{n-l,\lambda}^{(k)}(-\lambda, k - m\lambda)$$
over any commutative ring $A$ and for all $n, m \in \mathbb{N}$. -/
theorem spivey_fullyDegenerateBellNum (lam : A) (n m : ℕ) :
    fullyDegenerateBellNum lam (n + m) =
      ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        degenerateDescFactorial lam 1 k * degenerateStirlingSecond lam m k *
          (n.choose l : A) * fullyDegenerateBellNum lam l *
          twoVarDegFubiniPoly lam (k : A) (-lam) ((k : A) - (m : A) * lam) (n - l) := by
  simp_rw [Combinatorics.fullyDegenerateBellNum_def, spivey_fullyDegenerateBellPoly lam 1 n m]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, mul_one]
  ring

/-- Spivey-type recurrence relation for degenerate Fubini polynomials:
$$F_{n+m,\lambda}(t) =
\sum_{k=0}^{m} \sum_{l=0}^{n} k!\, {m \brace k}_\lambda \binom{n}{l} t^k
F_{n-l,\lambda}^{(k)}(t, k - m\lambda)\, F_{l,\lambda}(t)$$
over any commutative ring $A$ and for all $n, m \in \mathbb{N}$. -/
theorem spivey_degenerateFubiniPoly (lam t : A) (n m : ℕ) :
    degenerateFubiniPoly lam t (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        (k.factorial : A) * degenerateStirlingSecond lam m k * (n.choose l : A) * t ^ k *
          twoVarDegFubiniPoly lam (k : A) t ((k : A) - (m : A) * lam) (n - l) *
          degenerateFubiniPoly lam t l := by
  let L : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let Tv : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  let lhs : MvPolynomial (Fin 2) ℤ := degenerateFubiniPoly L Tv (n + m)
  let rhs : MvPolynomial (Fin 2) ℤ :=
    ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
      (k.factorial : MvPolynomial (Fin 2) ℤ) * degenerateStirlingSecond L m k *
        (n.choose l : MvPolynomial (Fin 2) ℤ) * Tv ^ k *
        twoVarDegFubiniPoly L (k : MvPolynomial (Fin 2) ℤ) Tv
          ((k : MvPolynomial (Fin 2) ℤ) - (m : _) * L) (n - l) *
        degenerateFubiniPoly L Tv l
  have hpq : MvPolynomial.map (Int.castRingHom ℚ) lhs =
      MvPolynomial.map (Int.castRingHom ℚ) rhs := by
    simp only [lhs, rhs, L, Tv, map_sum, map_mul, map_sub, map_pow, map_natCast,
      MvPolynomial.map_X, RingHom.map_degenerateFubiniPoly,
      RingHom.map_degenerateStirlingSecond, RingHom.map_twoVarDegFubiniPoly]
    exact spivey_degenerateFubiniPoly_ratAlg _ _ n m
  have hev := aeval_fin2_eq_of_map_intCast lhs rhs hpq lam t
  simpa only [lhs, rhs, L, Tv, map_sum, map_mul, map_sub, map_pow, map_natCast,
    MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    RingHom.map_degenerateFubiniPoly, RingHom.map_degenerateStirlingSecond,
    RingHom.map_twoVarDegFubiniPoly] using hev

end SpiveyRecurrences

/-! ### Classical λ = 0 identities and real λ → 0 limits -/

section ClassicalIdentities

variable {A : Type*} [CommRing A]

/-- Spivey's recurrence relation for classical Bell polynomials:
$$\phi_{n+m}(x) = \sum_{k=0}^{m} \sum_{l=0}^{n} {m \brace k} \binom{n}{l} x^k k^{n-l} \phi_l(x)$$
over any commutative ring $A$. -/
theorem spivey_bellPoly (x : A) (n m : ℕ) :
    bellPoly x (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        (m.stirlingSecond k : A) * (n.choose l : A) * x ^ k * (k : A) ^ (n - l) *
          bellPoly x l := by
  have h := spivey_degenerateBellPoly (0 : A) x n m
  simpa only [bellPoly_eq_degenerateBellPoly_zero, degenerateStirlingSecond_zero_left,
    mul_zero, sub_zero, degenerateDescFactorial_zero_left] using h

/-- Spivey's recurrence relation for classical Bell numbers over $\mathbb{N}$:
$$\phi_{n+m} = \sum_{k=0}^{m} \sum_{l=0}^{n} {m \brace k} \binom{n}{l} k^{n-l} \phi_l.$$ -/
theorem spivey_bellNum (n m : ℕ) :
    (n + m).bell =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        m.stirlingSecond k * n.choose l * k ^ (n - l) * l.bell := by
  have h := spivey_bellPoly (1 : ℤ) n m
  simp only [bellPoly_one_right, one_pow, mul_one] at h
  exact_mod_cast h

/-- Classical Spivey-type recurrence identity for Fubini polynomials:
$$F_{n+m}(t) = \sum_{k=0}^{m} \sum_{l=0}^{n} k!\, {m \brace k} \binom{n}{l} t^k
F_{n-l}^{(k)}(t, k)\, F_l(t)$$
over any commutative ring $A$. -/
theorem spivey_fubiniPoly (t : A) (n m : ℕ) :
    fubiniPoly t (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        (k.factorial : A) * (m.stirlingSecond k : A) * (n.choose l : A) * t ^ k *
          twoVarFubiniPoly (k : A) t (k : A) (n - l) * fubiniPoly t l := by
  have h := spivey_degenerateFubiniPoly (0 : A) t n m
  simpa only [degenerateFubiniPoly_zero_left, degenerateStirlingSecond_zero_left,
    mul_zero, sub_zero, twoVarDegFubiniPoly_zero_left] using h

end ClassicalIdentities

section RealLimits

/-- Limit as $\lambda \to 0$ of the degenerate Bell recurrence right-hand side over $\mathbb{R}$,
recovering the classical Bell polynomial recurrence. -/
theorem tendsto_spivey_degenerateBellPoly_rhs_zero (x : ℝ) (n m : ℕ) :
    Filter.Tendsto
        (fun lam : ℝ ↦
          ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
            degenerateStirlingSecond lam m k * (n.choose l : ℝ) * x ^ k *
              degenerateDescFactorial lam ((k : ℝ) - (m : ℝ) * lam) (n - l) *
              degenerateBellPoly lam x l)
        (𝓝 0)
        (𝓝 (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
          (m.stirlingSecond k : ℝ) * (n.choose l : ℝ) * x ^ k * (k : ℝ) ^ (n - l) *
            bellPoly x l)) := by
  simp_rw [← spivey_degenerateBellPoly, ← spivey_bellPoly]
  exact Real.tendsto_degenerateBellPoly_zero x (n + m)

/-- Limit as $\lambda \to 0$ of the fully degenerate Bell number recurrence right-hand side over
$\mathbb{R}$, recovering Spivey's Bell number identity. -/
theorem tendsto_spivey_fullyDegenerateBellNum_rhs_zero (n m : ℕ) :
    Filter.Tendsto
        (fun lam : ℝ ↦
          ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
            degenerateDescFactorial lam 1 k * degenerateStirlingSecond lam m k *
              (n.choose l : ℝ) * fullyDegenerateBellNum lam l *
              twoVarDegFubiniPoly lam (k : ℝ) (-lam) ((k : ℝ) - (m : ℝ) * lam) (n - l))
        (𝓝 0)
        (𝓝 (∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (m.stirlingSecond k : ℝ) * (n.choose l : ℝ) * (l.bell : ℝ) * (k : ℝ) ^ (n - l))) := by
  simp_rw [← spivey_fullyDegenerateBellNum]
  have hcls : ((n + m).bell : ℝ) =
      ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (m.stirlingSecond k : ℝ) * (n.choose l : ℝ) * (l.bell : ℝ) * (k : ℝ) ^ (n - l) := by
    rw [spivey_bellNum n m, Nat.cast_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [← hcls]
  exact Real.tendsto_fullyDegenerateBellNum_zero (n + m)

/-- Limit as $\lambda \to 0$ of the fully degenerate Bell polynomial recurrence right-hand side
over $\mathbb{R}$, recovering Spivey's Bell polynomial identity. -/
theorem tendsto_spivey_fullyDegenerateBellPoly_rhs_zero (x : ℝ) (n m : ℕ) :
    Filter.Tendsto
        (fun lam : ℝ ↦
          ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
            degenerateDescFactorial lam 1 k * degenerateStirlingSecond lam m k *
              (n.choose l : ℝ) * x ^ k *
              twoVarDegFubiniPoly lam (k : ℝ) (-lam * x) ((k : ℝ) - (m : ℝ) * lam) (n - l) *
              fullyDegenerateBellPoly lam x l)
        (𝓝 0)
        (𝓝 (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
          (m.stirlingSecond k : ℝ) * (n.choose l : ℝ) * x ^ k * (k : ℝ) ^ (n - l) *
            bellPoly x l)) := by
  simp_rw [← spivey_fullyDegenerateBellPoly, ← spivey_bellPoly]
  exact Real.tendsto_fullyDegenerateBellPoly_zero x (n + m)

/-- Limit as $\lambda \to 0$ of the degenerate Fubini recurrence right-hand side over $\mathbb{R}$,
recovering the classical Fubini recurrence identity. -/
theorem tendsto_spivey_degenerateFubiniPoly_rhs_zero (t : ℝ) (n m : ℕ) :
    Filter.Tendsto
        (fun lam : ℝ ↦
          ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
            (k.factorial : ℝ) * degenerateStirlingSecond lam m k * (n.choose l : ℝ) * t ^ k *
              twoVarDegFubiniPoly lam (k : ℝ) t ((k : ℝ) - (m : ℝ) * lam) (n - l) *
              degenerateFubiniPoly lam t l)
        (𝓝 0)
        (𝓝 (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
          (k.factorial : ℝ) * (m.stirlingSecond k : ℝ) * (n.choose l : ℝ) * t ^ k *
            twoVarFubiniPoly (k : ℝ) t (k : ℝ) (n - l) * fubiniPoly t l)) := by
  simp_rw [← spivey_degenerateFubiniPoly, ← spivey_fubiniPoly]
  exact Real.tendsto_degenerateFubiniPoly_zero t (n + m)

end RealLimits

/-! ### Non-vacuity and separation witnesses -/

/-- Non-vacuity and separation witnesses on $\mathbb{Q}$ and $\mathbb{R}$: verifies explicit
nontrivial evaluations of `fullyDegenerateBellNum`, `fullyDegenerateBellPoly`,
`twoVarDegFubiniPoly`, `degenerateFubiniPoly`, and the Spivey-type identities at $n = 1, m = 1$
with $\lambda = 2$ vs $\lambda = 0$, together with strict separation between $\lambda = 2$ and
$\lambda = 0$. -/
theorem exists_spiveyRecurrence_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      fullyDegenerateBellNum (2 : ℚ) 2 = -2 ∧
      fullyDegenerateBellNum (0 : ℚ) 2 = 2 ∧
      fullyDegenerateBellPoly (2 : ℚ) 3 2 = -12 ∧
      fullyDegenerateBellPoly (0 : ℚ) 3 2 = 12 ∧
      twoVarDegFubiniPoly (2 : ℚ) 1 (-2) (-1) 1 = -3 ∧
      degenerateFubiniPoly (2 : ℚ) 1 2 = 1 ∧
      degenerateFubiniPoly (0 : ℚ) 1 2 = 3 ∧
      (∑ k ∈ Finset.range 2, ∑ l ∈ Finset.range 2,
        degenerateDescFactorial (2 : ℚ) 1 k * degenerateStirlingSecond (2 : ℚ) 1 k *
          ((1 : ℕ).choose l : ℚ) * (3 : ℚ) ^ k *
          twoVarDegFubiniPoly (2 : ℚ) (k : ℚ) (-2 * 3) ((k : ℚ) - 1 * 2) (1 - l) *
          fullyDegenerateBellPoly (2 : ℚ) 3 l) = -12 ∧
      (∑ k ∈ Finset.range 2, ∑ l ∈ Finset.range 2,
        (k.factorial : ℚ) * degenerateStirlingSecond (2 : ℚ) 1 k *
          ((1 : ℕ).choose l : ℚ) * (1 : ℚ) ^ k *
          twoVarDegFubiniPoly (2 : ℚ) (k : ℚ) 1 ((k : ℚ) - 1 * 2) (1 - l) *
          degenerateFubiniPoly (2 : ℚ) 1 l) = 1 := by
  have hS21 : degenerateStirlingSecond (2 : ℚ) 2 1 = -1 := by
    simp [degenerateStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_def,
      Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond]
    norm_num
  have hB2 : fullyDegenerateBellNum (2 : ℚ) 2 = -2 := by
    simp [fullyDegenerateBellNum_def, fullyDegenerateBellPoly_def, Finset.sum_range_succ,
      degenerateDescFactorial_two, hS21]
    norm_num
  have hB0 : fullyDegenerateBellNum (0 : ℚ) 2 = 2 := by
    simp [Nat.bell_two]
  have hBp2 : fullyDegenerateBellPoly (2 : ℚ) 3 2 = -12 := by
    simp [fullyDegenerateBellPoly_def, Finset.sum_range_succ, degenerateDescFactorial_two, hS21]
    norm_num
  have hBp0 : fullyDegenerateBellPoly (0 : ℚ) 3 2 = 12 := by
    simp [bellPoly_def, Finset.sum_range_succ, Nat.stirlingSecond]
    norm_num
  have hF21 : twoVarDegFubiniPoly (2 : ℚ) 1 (-2) (-1) 1 = -3 := by
    simp [twoVarDegFubiniPoly_def, Finset.sum_range_succ, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def, Nat.stirlingSecond]
    norm_num
  have hFub2 : degenerateFubiniPoly (2 : ℚ) 1 2 = 1 := by
    simp [degenerateFubiniPoly_def, Finset.sum_range_succ, hS21, Nat.factorial]
    norm_num
  have hFub0 : degenerateFubiniPoly (0 : ℚ) 1 2 = 3 := by
    simp [fubiniPoly_def, Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]
    norm_num
  have hR1 : (∑ k ∈ Finset.range 2, ∑ l ∈ Finset.range 2,
      degenerateDescFactorial (2 : ℚ) 1 k * degenerateStirlingSecond (2 : ℚ) 1 k *
        ((1 : ℕ).choose l : ℚ) * (3 : ℚ) ^ k *
        twoVarDegFubiniPoly (2 : ℚ) (k : ℚ) (-2 * 3) ((k : ℚ) - 1 * 2) (1 - l) *
        fullyDegenerateBellPoly (2 : ℚ) 3 l) = -12 := by
    have hsp := (spivey_fullyDegenerateBellPoly (2 : ℚ) 3 1 1).symm
    simpa [Nat.cast_one, one_mul, hBp2] using hsp
  have hR2 : (∑ k ∈ Finset.range 2, ∑ l ∈ Finset.range 2,
      (k.factorial : ℚ) * degenerateStirlingSecond (2 : ℚ) 1 k *
        ((1 : ℕ).choose l : ℚ) * (1 : ℚ) ^ k *
        twoVarDegFubiniPoly (2 : ℚ) (k : ℚ) 1 ((k : ℚ) - 1 * 2) (1 - l) *
        degenerateFubiniPoly (2 : ℚ) 1 l) = 1 := by
    have hsp := (spivey_degenerateFubiniPoly (2 : ℚ) 1 1 1).symm
    simpa [Nat.cast_one, one_mul, hFub2] using hsp
  exact ⟨inferInstance, inferInstance, hB2, hB0, hBp2, hBp0, hF21, hFub2, hFub0, hR1, hR2⟩

end Papers.arxiv_2509_05761
