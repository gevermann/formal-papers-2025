module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahia Djemmada, Levent Kargın, Mümün Can,
   "Partial Deranged Bell Numbers and Their Combinatorial Properties", arXiv:2507.21643 (v1),
   https://arxiv.org/abs/2507.21643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.Derangements.Generating
public import PaperLib.Combinatorics.Enumerative.TouchardPolynomial
public import Papers.arxiv_2507_21643.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generating Series and Parameter-Shift Recurrence for Partial Deranged Bell Polynomials

This module formalizes the formal and convergent real exponential generating functions, the
additive parameter-shift recurrence, and the Stirling–rencontre coefficient convolution identities
for the $r$-partial deranged Bell polynomials in `arXiv:2507.21643v1` under standard Lean axioms:

1. **Formal and real-analytic exponential generating functions**: We define the formal exponential
   generating series `partialDerangedBellPolySeries R r y` over any commutative $\mathbb{Q}$-algebra
   `R`, express it as the composition of `PowerSeries.rencontreSeries R r` with
   `y (e^X - 1)`, deduce the algebraic Touchard generating-series relation, and prove the
   convergent real exponential generating function when `|y| * (Real.exp |t| - 1) < 1`.
2. **Additive parameter-shift recurrence and Stirling–rencontre convolution**: From the generating
   series we derive the division-free polynomial recurrence for
   `partialDerangedBellPoly R n (m + r)` over any semiring `R` and its divided evaluation form
   over characteristic-zero fields, extract the repaired Stirling–rencontre coefficient
   convolution identities, and establish a strictly positive counterexample to the transposed
   parameter indices in the printed corollary.

## Main declarations

- `Papers.«arxiv-2507.21643».partialDerangedBellPolySeries`,
  `Papers.«arxiv-2507.21643».partialDerangedBellPolySeries_eq_subst`,
  `Papers.«arxiv-2507.21643».one_sub_mul_partialDerangedBellPolySeries`,
  `Papers.«arxiv-2507.21643».hasSum_partialDerangedBellPoly_div_factorial`: formal and convergent
  real exponential generating functions of `\tilde{w}_{n, r}(y)`.
- `Papers.«arxiv-2507.21643».choose_mul_partialDerangedBellPoly`,
  `Papers.«arxiv-2507.21643».eval_partialDerangedBellPoly_add`,
  `Papers.«arxiv-2507.21643».rencontreNumber_mul_sum_stirlingSecond`,
  `Papers.«arxiv-2507.21643».sum_choose_stirlingSecond_eq_div_rencontreNumber`,
  `Papers.«arxiv-2507.21643».sum_choose_stirlingSecond_eq_div_rencontreNumber_symm`,
  `Papers.«arxiv-2507.21643».counterexample_corollary_one_printed`: parameter-shift recurrence,
  repaired Stirling–rencontre coefficient convolutions, and positive counterexample.

## Source correspondence

Source file: `DKC-.tex` (`arXiv:2507.21643v1`):

- Section 3, eq. `(\ref{eq:A})` (`DKC-.tex` L683–688): `partialDerangedBellPolySeries`,
  `partialDerangedBellPolySeries_eq_subst`, `one_sub_mul_partialDerangedBellPolySeries`,
  `hasSum_partialDerangedBellPoly_div_factorial`,
  `hasSum_partialDerangedBellPoly_div_factorial_of_nonneg`,
  `tsum_partialDerangedBellPoly_div_factorial`.
- Section 3, Theorem 6 (`\label{eq:C}`, `DKC-.tex` L693–713):
  `choose_smul_partialDerangedBellPolySeries`, `choose_mul_partialDerangedBellPoly`,
  `eval_partialDerangedBellPoly_add`.
- Section 3, Corollary 1 (`DKC-.tex` L715–733): `rencontreNumber_mul_sum_stirlingSecond`,
  `sum_choose_stirlingSecond_eq_div_rencontreNumber`,
  `sum_choose_stirlingSecond_eq_div_rencontreNumber_symm`,
  `counterexample_corollary_one_printed`.
-/

public section

namespace Papers.arxiv_2507_21643

open scoped Finset
open Polynomial

/-! ### Formal and convergent real exponential generating functions -/

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \tilde{w}_{n, r}(y) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the
$r$-partial deranged Bell polynomials over a commutative $\mathbb{Q}$-algebra `R`. -/
noncomputable def partialDerangedBellPolySeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ) (y : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (partialDerangedBellPoly R n r).eval y

theorem partialDerangedBellPolySeries_def (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ) (y : R) :
    partialDerangedBellPolySeries R r y =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (partialDerangedBellPoly R n r).eval y := by
  rfl

@[simp, grind =]
theorem coeff_partialDerangedBellPolySeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ) (y : R) (n : ℕ) :
    PowerSeries.coeff n (partialDerangedBellPolySeries R r y) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (partialDerangedBellPoly R n r).eval y := by
  rw [partialDerangedBellPolySeries_def, PowerSeries.coeff_mk]

/-- Composition formula expressing `partialDerangedBellPolySeries R r y` as the formal substitution
of `y (e^X - 1)` into `PowerSeries.rencontreSeries R r`. -/
theorem partialDerangedBellPolySeries_eq_subst (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ) (y : R) :
    partialDerangedBellPolySeries R r y =
      PowerSeries.subst (PowerSeries.C y * (PowerSeries.exp R - 1))
        (PowerSeries.rencontreSeries R r) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.C y * (PowerSeries.exp R - 1) : PowerSeries R) :=
    PowerSeries.HasSubst.exp_sub_one.mul_right
  ext n
  rw [coeff_partialDerangedBellPolySeries,
    PowerSeries.coeff_subst' hsub (PowerSeries.rencontreSeries R r) n]
  have hfun :
      (fun k : ℕ ↦
          PowerSeries.coeff k (PowerSeries.rencontreSeries R r) •
            PowerSeries.coeff n ((PowerSeries.C y * (PowerSeries.exp R - 1)) ^ k)) =
        fun k : ℕ ↦
          algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
            ((n.stirlingSecond k : R) * (Nat.rencontreNumber k r : R) * y ^ k) := by
    funext k
    rw [PowerSeries.coeff_rencontreSeries, mul_pow, ← map_pow, ← PowerSeries.smul_eq_C_mul,
      PowerSeries.coeff_smul, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hrat :
        algebraMap ℚ R ((Nat.rencontreNumber k r : ℚ) / (k.factorial : ℚ)) *
            ((k.factorial : R) * algebraMap ℚ R ((n.stirlingSecond k : ℚ) / (n.factorial : ℚ))) =
          algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
            ((n.stirlingSecond k : R) * (Nat.rencontreNumber k r : R)) := by
      rw [← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul, ← map_mul,
        ← map_natCast (algebraMap ℚ R) (n.stirlingSecond k),
        ← map_natCast (algebraMap ℚ R) (Nat.rencontreNumber k r), ← map_mul, ← map_mul]
      congr 1
      field_simp [hk]
    calc
      algebraMap ℚ R ((Nat.rencontreNumber k r : ℚ) / (k.factorial : ℚ)) *
          (y ^ k * ((k.factorial : R) *
            algebraMap ℚ R ((n.stirlingSecond k : ℚ) / (n.factorial : ℚ))))
          = y ^ k *
              (algebraMap ℚ R ((Nat.rencontreNumber k r : ℚ) / (k.factorial : ℚ)) *
                ((k.factorial : R) *
                  algebraMap ℚ R ((n.stirlingSecond k : ℚ) / (n.factorial : ℚ)))) := by ring
      _ = y ^ k *
            (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
              ((n.stirlingSecond k : R) * (Nat.rencontreNumber k r : R))) := by rw [hrat]
      _ = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
            ((n.stirlingSecond k : R) * (Nat.rencontreNumber k r : R) * y ^ k) := by ring
  rw [hfun, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · rw [← Finset.mul_sum, eval_partialDerangedBellPoly]
  · intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    have hlt : n < k := by
      simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
      omega
    exact hk (by rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul,
      mul_zero])

private lemma subst_rescale_neg_one_exp {R : Type*} [CommRing R] [Algebra ℚ R] (y : R) :
    PowerSeries.subst (PowerSeries.C y * (PowerSeries.exp R - 1))
        (PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) =
      PowerSeries.touchardSeries R (-y) := by
  have hsub1 : PowerSeries.HasSubst (PowerSeries.C y * (PowerSeries.exp R - 1) : PowerSeries R) :=
    PowerSeries.HasSubst.exp_sub_one.mul_right
  have hsub2 :
      PowerSeries.HasSubst (PowerSeries.C (-y) * (PowerSeries.exp R - 1) : PowerSeries R) :=
    PowerSeries.HasSubst.exp_sub_one.mul_right
  rw [PowerSeries.touchardSeries_eq_exp_comp]
  ext n
  rw [PowerSeries.coeff_subst' hsub1 _ n, PowerSeries.coeff_subst' hsub2 _ n]
  refine finsum_congr fun d ↦ ?_
  rw [PowerSeries.coeff_rescale, mul_pow, mul_pow, ← map_pow, ← map_pow,
    ← PowerSeries.smul_eq_C_mul, ← PowerSeries.smul_eq_C_mul, PowerSeries.coeff_smul,
    PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hpow : (-y) ^ d = (-1 : R) ^ d * y ^ d := by
    rw [← mul_pow]
    ring_nf
  rw [hpow]
  ring

/-- Algebraic formal power series identity
$\bigl(1 - y (e^X - 1)\bigr) \sum_{n=0}^{\infty} \tilde{w}_{n, r}(y) \frac{X^n}{n!}
= \frac{1}{r!} \bigl(y (e^X - 1)\bigr)^r \sum_{n=0}^{\infty} \phi_n(-y) \frac{X^n}{n!}$. -/
theorem one_sub_mul_partialDerangedBellPolySeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ) (y : R) :
    (1 - PowerSeries.C y * (PowerSeries.exp R - 1)) * partialDerangedBellPolySeries R r y =
      algebraMap ℚ R (1 / (r.factorial : ℚ)) •
        (PowerSeries.C y * (PowerSeries.exp R - 1)) ^ r * PowerSeries.touchardSeries R (-y) := by
  let u : PowerSeries R := PowerSeries.C y * (PowerSeries.exp R - 1)
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.exp_sub_one.mul_right
  have hrel := PowerSeries.one_sub_X_mul_rencontreSeries (R := R) r
  rw [← PowerSeries.smul_eq_C_mul] at hrel
  have h1 := congr_arg (PowerSeries.substAlgHom (R := R) hsub) hrel
  rw [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X, map_mul, map_smul, map_pow,
    PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at h1
  rw [partialDerangedBellPolySeries_eq_subst, h1, subst_rescale_neg_one_exp, one_div]

private lemma abs_exp_sub_one_le (t : ℝ) :
    |Real.exp t - 1| ≤ Real.exp |t| - 1 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith [Real.one_le_exp ht])]
  · have htabs : |t| = -t := abs_of_neg ht
    have hexp_lt : Real.exp t < 1 := Real.exp_lt_one_iff.mpr ht
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    rw [htabs, abs_of_neg (by linarith)]
    have hprod : Real.exp t * (Real.exp (-t) - 1) = 1 - Real.exp t := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hnonneg : 0 ≤ Real.exp (-t) - 1 := by
      linarith [Real.one_le_exp (by linarith : 0 ≤ -t)]
    nlinarith

/-- Convergent real exponential generating function of the $r$-partial deranged Bell polynomials
on the absolute-convergence neighborhood `|y| * (Real.exp |t| - 1) < 1`. -/
theorem hasSum_partialDerangedBellPoly_div_factorial (r : ℕ) {y t : ℝ}
    (h : |y| * (Real.exp |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ (partialDerangedBellPoly ℝ n r).eval y * t ^ n / (n.factorial : ℝ))
      ((y * (Real.exp t - 1)) ^ r / (r.factorial : ℝ) *
        Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1))) := by
  let F : ℕ × ℕ → ℝ := fun p ↦
    (p.2.stirlingSecond p.1 : ℝ) * (Nat.rencontreNumber p.1 r : ℝ) * y ^ p.1 * t ^ p.2 /
      (p.2.factorial : ℝ)
  have habs_F : ∀ p : ℕ × ℕ,
      ‖F p‖ = (p.2.stirlingSecond p.1 : ℝ) * (Nat.rencontreNumber p.1 r : ℝ) *
        |y| ^ p.1 * |t| ^ p.2 / (p.2.factorial : ℝ) := by
    intro ⟨k, n⟩
    simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_pow]
    rw [abs_of_nonneg (a := (n.stirlingSecond k : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (a := (Nat.rencontreNumber k r : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (a := (n.factorial : ℝ)) (Nat.cast_nonneg _)]
  have hrow_abs : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ ‖F (k, n)‖)
        ((Nat.rencontreNumber k r : ℝ) * (|y| * (Real.exp |t| - 1)) ^ k / (k.factorial : ℝ)) := by
    intro k
    have hst := (Real.hasSum_stirlingSecond_div_factorial k |t|).mul_left
      ((Nat.rencontreNumber k r : ℝ) * |y| ^ k)
    have hval : (Nat.rencontreNumber k r : ℝ) * |y| ^ k *
        ((Real.exp |t| - 1) ^ k / (k.factorial : ℝ)) =
        (Nat.rencontreNumber k r : ℝ) * (|y| * (Real.exp |t| - 1)) ^ k / (k.factorial : ℝ) := by
      rw [mul_pow]
      ring
    rw [hval] at hst
    refine hst.congr_fun fun n ↦ ?_
    rw [habs_F (k, n)]
    ring
  have hu_abs_nonneg : 0 ≤ |y| * (Real.exp |t| - 1) :=
    mul_nonneg (abs_nonneg y) (by linarith [Real.one_le_exp (abs_nonneg t)])
  have hu_abs_lt : |(|y| * (Real.exp |t| - 1))| < 1 := by
    rwa [abs_of_nonneg hu_abs_nonneg]
  have hsum_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_prod_of_nonneg (fun p ↦ norm_nonneg (F p))]
    refine ⟨fun k ↦ (hrow_abs k).summable, ?_⟩
    refine (Real.hasSum_rencontreNumber_div_factorial r hu_abs_lt).summable.congr fun k ↦ ?_
    exact ((hrow_abs k).tsum_eq).symm
  have hsum_F : Summable F := Summable.of_norm hsum_norm
  have hrow : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ F (k, n))
        ((Nat.rencontreNumber k r : ℝ) * (y * (Real.exp t - 1)) ^ k / (k.factorial : ℝ)) := by
    intro k
    have hst := (Real.hasSum_stirlingSecond_div_factorial k t).mul_left
      ((Nat.rencontreNumber k r : ℝ) * y ^ k)
    have hval : (Nat.rencontreNumber k r : ℝ) * y ^ k *
        ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) =
        (Nat.rencontreNumber k r : ℝ) * (y * (Real.exp t - 1)) ^ k / (k.factorial : ℝ) := by
      rw [mul_pow]
      ring
    rw [hval] at hst
    refine hst.congr_fun fun n ↦ ?_
    simp only [F]
    ring
  have hcol : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ F (k, n))
        ((partialDerangedBellPoly ℝ n r).eval y * t ^ n / (n.factorial : ℝ)) := by
    intro n
    have hfin : HasSum (fun k : ℕ ↦ F (k, n)) (∑ k ∈ Finset.range (n + 1), F (k, n)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have hlt : n < k := by
          simp only [Finset.mem_range, not_lt] at hk
          exact hk
        simp only [F, Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_div]
    have hsum_eq : (∑ k ∈ Finset.range (n + 1), F (k, n)) =
        (partialDerangedBellPoly ℝ n r).eval y * t ^ n / (n.factorial : ℝ) := by
      rw [eval_partialDerangedBellPoly, Finset.sum_mul, Finset.sum_div]
    rwa [hsum_eq] at hfin
  have hu_lt : |y * (Real.exp t - 1)| < 1 := by
    calc
      |y * (Real.exp t - 1)| = |y| * |Real.exp t - 1| := abs_mul _ _
      _ ≤ |y| * (Real.exp |t| - 1) :=
        mul_le_mul_of_nonneg_left (abs_exp_sub_one_le t) (abs_nonneg y)
      _ < 1 := h
  have htot_k := Real.hasSum_rencontreNumber_div_factorial r hu_lt
  have hlim_eq : (y * (Real.exp t - 1)) ^ r / (r.factorial : ℝ) *
      (Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1))) =
      (y * (Real.exp t - 1)) ^ r / (r.factorial : ℝ) *
        Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1)) := by
    ring
  rw [hlim_eq] at htot_k
  have htsum_F : ∑' p, F p =
      (y * (Real.exp t - 1)) ^ r / (r.factorial : ℝ) *
        Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1)) :=
    (hsum_F.hasSum.prod_fiberwise hrow).unique htot_k
  have hF_sum : HasSum F
      ((y * (Real.exp t - 1)) ^ r / (r.factorial : ℝ) *
        Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1))) :=
    htsum_F ▸ hsum_F.hasSum
  have hF_swap : HasSum (fun q : ℕ × ℕ ↦ F (q.2, q.1))
      ((y * (Real.exp t - 1)) ^ r / (r.factorial : ℝ) *
        Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1))) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF_sum
  exact hF_swap.prod_fiberwise hcol

/-- Convergent real exponential generating function of `\tilde{w}_{n, r}(y)` for `0 ≤ t` and
`|y * (Real.exp t - 1)| < 1`. -/
theorem hasSum_partialDerangedBellPoly_div_factorial_of_nonneg (r : ℕ) {y t : ℝ} (ht : 0 ≤ t)
    (h : |y * (Real.exp t - 1)| < 1) :
    HasSum (fun n : ℕ ↦ (partialDerangedBellPoly ℝ n r).eval y * t ^ n / (n.factorial : ℝ))
      ((y * (Real.exp t - 1)) ^ r / (r.factorial : ℝ) *
        Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1))) := by
  apply hasSum_partialDerangedBellPoly_div_factorial
  have hexp : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
  rwa [abs_of_nonneg ht, ← abs_of_nonneg hexp, ← abs_mul]

/-- Closed `tsum` formula for the real exponential generating function of `\tilde{w}_{n, r}(y)` on
`|y| * (Real.exp |t| - 1) < 1`. -/
theorem tsum_partialDerangedBellPoly_div_factorial (r : ℕ) {y t : ℝ}
    (h : |y| * (Real.exp |t| - 1) < 1) :
    (∑' n : ℕ, (partialDerangedBellPoly ℝ n r).eval y * t ^ n / (n.factorial : ℝ)) =
      (y * (Real.exp t - 1)) ^ r / (r.factorial : ℝ) *
        Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1)) :=
  (hasSum_partialDerangedBellPoly_div_factorial r h).tsum_eq

/-! ### Additive parameter-shift recurrence -/

/-- Formal generating-series recurrence relating `partialDerangedBellPolySeries R (m + r) y` to the
product of `PowerSeries.stirlingSecondPow R r` and `partialDerangedBellPolySeries R m y`. -/
theorem choose_smul_partialDerangedBellPolySeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (m r : ℕ) (y : R) :
    (((m + r).choose m : ℕ) : R) • partialDerangedBellPolySeries R (m + r) y =
      y ^ r • (PowerSeries.stirlingSecondPow R r * partialDerangedBellPolySeries R m y) := by
  let u : PowerSeries R := PowerSeries.C y * (PowerSeries.exp R - 1)
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.exp_sub_one.mul_right
  have hexp : ∀ k : ℕ,
      partialDerangedBellPolySeries R k y =
        PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * u ^ k *
          PowerSeries.subst u (PowerSeries.derangementSeries R) := by
    intro k
    rw [partialDerangedBellPolySeries_eq_subst]
    have hrel := PowerSeries.rencontreSeries_eq_mul_derangementSeries (R := R) k
    rw [← PowerSeries.smul_eq_C_mul] at hrel
    have h1 := congr_arg (PowerSeries.substAlgHom (R := R) hsub) hrel
    rw [map_mul, map_smul, map_pow, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom,
      PowerSeries.smul_eq_C_mul] at h1
    exact h1
  rw [hexp (m + r), hexp m, PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
    PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
  have hchoose :
      (((m + r).choose m : ℕ) : R) * algebraMap ℚ R (((m + r).factorial : ℚ)⁻¹) =
        algebraMap ℚ R (1 / (r.factorial : ℚ)) * algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ R) ((m + r).choose m), ← map_mul, ← map_mul]
    congr 1
    have hnat : (m + r).choose m * m.factorial * r.factorial = (m + r).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m r)
      rwa [Nat.add_sub_cancel_left] at h1
    have hmr : ((m + r).factorial : ℚ) =
        ((m + r).choose m : ℚ) * (m.factorial : ℚ) * (r.factorial : ℚ) := by
      exact_mod_cast hnat.symm
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hr0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hc0 : (((m + r).choose m : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m r)).ne'
    rw [hmr]
    field_simp [hm0, hr0, hc0]
  have hu_pow : u ^ (m + r) =
      PowerSeries.C (y ^ r) * (PowerSeries.exp R - 1) ^ r * u ^ m := by
    simp only [u, pow_add, mul_pow, ← map_pow]
    ring
  rw [hu_pow]
  calc
    PowerSeries.C (((m + r).choose m : ℕ) : R) *
        (PowerSeries.C (algebraMap ℚ R (((m + r).factorial : ℚ)⁻¹)) *
          (PowerSeries.C (y ^ r) * (PowerSeries.exp R - 1) ^ r * u ^ m) *
          PowerSeries.subst u (PowerSeries.derangementSeries R))
        = PowerSeries.C ((((m + r).choose m : ℕ) : R) *
            algebraMap ℚ R (((m + r).factorial : ℚ)⁻¹)) *
          PowerSeries.C (y ^ r) * (PowerSeries.exp R - 1) ^ r * u ^ m *
          PowerSeries.subst u (PowerSeries.derangementSeries R) := by
            rw [map_mul]
            ring
    _ = PowerSeries.C (algebraMap ℚ R (1 / (r.factorial : ℚ)) *
            algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) *
          PowerSeries.C (y ^ r) * (PowerSeries.exp R - 1) ^ r * u ^ m *
          PowerSeries.subst u (PowerSeries.derangementSeries R) := by rw [hchoose]
    _ = PowerSeries.C (y ^ r) *
          (PowerSeries.C (algebraMap ℚ R (1 / (r.factorial : ℚ))) *
            (PowerSeries.exp R - 1) ^ r *
            (PowerSeries.C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * u ^ m *
              PowerSeries.subst u (PowerSeries.derangementSeries R))) := by
            rw [map_mul]
            ring

private lemma choose_mul_eval_partialDerangedBellPoly_rat (n m r : ℕ) (y : ℚ) :
    (((m + r).choose m : ℕ) : ℚ) * (partialDerangedBellPoly ℚ n (m + r)).eval y =
      y ^ r * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * ((n - k).stirlingSecond r : ℚ) *
          (partialDerangedBellPoly ℚ k m).eval y := by
  have hser := congr_arg (PowerSeries.coeff n)
    (choose_smul_partialDerangedBellPolySeries ℚ m r y)
  rw [PowerSeries.coeff_smul, coeff_partialDerangedBellPolySeries, PowerSeries.coeff_smul,
    PowerSeries.coeff_mul, smul_eq_mul, smul_eq_mul] at hser
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hser
  have hsum :
      (∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (PowerSeries.stirlingSecondPow ℚ r) *
            PowerSeries.coeff p.2 (partialDerangedBellPolySeries ℚ m y)) =
        ((n.factorial : ℚ)⁻¹) * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * ((n - k).stirlingSecond r : ℚ) *
            (partialDerangedBellPoly ℚ k m).eval y := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (PowerSeries.stirlingSecondPow ℚ r) *
        PowerSeries.coeff b (partialDerangedBellPolySeries ℚ m y)) n]
    change (∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (PowerSeries.stirlingSecondPow ℚ r) *
          PowerSeries.coeff (n - k) (partialDerangedBellPolySeries ℚ m y)) = _
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, PowerSeries.coeff_stirlingSecondPow,
      coeff_partialDerangedBellPolySeries]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hchoose_fac : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hk0, hnk0, hn0]
    rw [← hchoose_fac]
    ring
  rw [hsum] at hser
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congr_arg (fun z : ℚ ↦ (n.factorial : ℚ) * z) hser
  linear_combination (norm := ring) hmul -
    (((m + r).choose m : ℕ) : ℚ) * (partialDerangedBellPoly ℚ n (m + r)).eval y *
      (mul_inv_cancel₀ hn0) +
    y ^ r * (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℚ) * ((n - k).stirlingSecond r : ℚ) *
        (partialDerangedBellPoly ℚ k m).eval y) * (mul_inv_cancel₀ hn0)

private lemma eval_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (y : R) :
    (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

/-- Division-free parameter-shift recurrence for `partialDerangedBellPoly R n (m + r)` over an
arbitrary semiring `R`. -/
theorem choose_mul_partialDerangedBellPoly (R : Type*) [Semiring R] (n m r : ℕ) :
    Polynomial.C (((m + r).choose m : ℕ) : R) * partialDerangedBellPoly R n (m + r) =
      Polynomial.X ^ r *
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((n.choose k * (n - k).stirlingSecond r : ℕ) : R) *
            partialDerangedBellPoly R k m := by
  have hrat :
      Polynomial.C (((m + r).choose m : ℕ) : ℚ) * partialDerangedBellPoly ℚ n (m + r) =
        Polynomial.X ^ r *
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((n.choose k * (n - k).stirlingSecond r : ℕ) : ℚ) *
              partialDerangedBellPoly ℚ k m := by
    apply Polynomial.funext
    intro y
    rw [eval_mul, eval_C, eval_mul, eval_X_pow, eval_sum_poly,
      choose_mul_eval_partialDerangedBellPoly_rat]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Nat.cast_mul, mul_assoc]
  have hnat :
      Polynomial.C ((m + r).choose m) * partialDerangedBellPoly ℕ n (m + r) =
        Polynomial.X ^ r *
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (n.choose k * (n - k).stirlingSecond r) *
              partialDerangedBellPoly ℕ k m := by
    ext j
    apply Nat.cast_injective (R := ℚ)
    have hj := congr_arg (fun p : Polynomial ℚ ↦ p.coeff j) hrat
    have hmapL :
        (Polynomial.C ((m + r).choose m) * partialDerangedBellPoly ℕ n (m + r)).map
          (Nat.castRingHom ℚ) =
          Polynomial.C (((m + r).choose m : ℕ) : ℚ) * partialDerangedBellPoly ℚ n (m + r) := by
      simp [Polynomial.map_mul]
    have hmapR :
        (Polynomial.X ^ r *
            ∑ k ∈ Finset.range (n + 1),
              Polynomial.C (n.choose k * (n - k).stirlingSecond r) *
                partialDerangedBellPoly ℕ k m).map (Nat.castRingHom ℚ) =
          Polynomial.X ^ r *
            ∑ k ∈ Finset.range (n + 1),
              Polynomial.C ((n.choose k * (n - k).stirlingSecond r : ℕ) : ℚ) *
                partialDerangedBellPoly ℚ k m := by
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum]
    rw [← hmapL, ← hmapR, coeff_map, coeff_map] at hj
    exact hj
  have hR := congr_arg (Polynomial.map (Nat.castRingHom R)) hnat
  simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum] using hR

/-- Pointwise parameter-shift recurrence for `\tilde{w}_{n, m + r}(y)` over a characteristic-zero
field `K`. -/
theorem eval_partialDerangedBellPoly_add {K : Type*} [Field K] [CharZero K]
    (n m r : ℕ) (y : K) :
    (partialDerangedBellPoly K n (m + r)).eval y =
      y ^ r / (((m + r).choose m : ℕ) : K) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : K) * ((n - k).stirlingSecond r : K) *
            (partialDerangedBellPoly K k m).eval y := by
  have hpoly := congr_arg (Polynomial.eval y) (choose_mul_partialDerangedBellPoly K n m r)
  rw [eval_mul, eval_C, eval_mul, eval_X_pow, eval_sum_poly] at hpoly
  have hc0 : (((m + r).choose m : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m r)).ne'
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
          (Polynomial.C ((n.choose k * (n - k).stirlingSecond r : ℕ) : K) *
            partialDerangedBellPoly K k m).eval y) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : K) * ((n - k).stirlingSecond r : K) *
            (partialDerangedBellPoly K k m).eval y := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Nat.cast_mul, mul_assoc]
  rw [hsum] at hpoly
  field_simp [hc0]
  linear_combination hpoly

/-! ### Stirling–rencontre coefficient convolutions and transposed-index counterexample -/

/-- Division-free Stirling–rencontre coefficient convolution extracted from the `y^j` coefficient
of `choose_mul_partialDerangedBellPoly` for `r ≤ j`. -/
theorem rencontreNumber_mul_sum_stirlingSecond {n j m r : ℕ} (hrj : r ≤ j) :
    Nat.rencontreNumber (j - r) m *
        ∑ k ∈ Finset.Icc (j - r) n,
          n.choose k * (n - k).stirlingSecond r * k.stirlingSecond (j - r) =
      (m + r).choose m * n.stirlingSecond j * Nat.rencontreNumber j (r + m) := by
  have hcoeff := congr_arg (fun p : Polynomial ℕ ↦ p.coeff j)
    (choose_mul_partialDerangedBellPoly ℕ n m r)
  have hj : (j - r) + r = j := Nat.sub_add_cancel hrj
  rw [coeff_C_mul, coeff_partialDerangedBellPoly] at hcoeff
  rw [← hj, Polynomial.coeff_X_pow_mul, hj, finsetSum_coeff] at hcoeff
  simp only [coeff_C_mul, coeff_partialDerangedBellPoly, Nat.cast_id] at hcoeff
  have hpull :
      (∑ k ∈ Finset.range (n + 1),
          n.choose k * (n - k).stirlingSecond r *
            (k.stirlingSecond (j - r) * Nat.rencontreNumber (j - r) m)) =
        Nat.rencontreNumber (j - r) m *
          ∑ k ∈ Finset.range (n + 1),
            n.choose k * (n - k).stirlingSecond r * k.stirlingSecond (j - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have htrim :
      (∑ k ∈ Finset.Icc (j - r) n,
          n.choose k * (n - k).stirlingSecond r * k.stirlingSecond (j - r)) =
        ∑ k ∈ Finset.range (n + 1),
          n.choose k * (n - k).stirlingSecond r * k.stirlingSecond (j - r) := by
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun k hk hnot ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hlt : k < j - r := by
      rw [Finset.mem_Icc, not_and_or] at hnot
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero]
  rw [htrim, ← hpull, ← hcoeff, Nat.add_comm r m, mul_assoc]

/-- Divided Stirling–rencontre convolution identity in `ℚ` for `r ≤ j` when
`Nat.rencontreNumber (j - r) m ≠ 0`. -/
theorem sum_choose_stirlingSecond_eq_div_rencontreNumber {n j m r : ℕ} (hrj : r ≤ j)
    (hd : Nat.rencontreNumber (j - r) m ≠ 0) :
    (∑ k ∈ Finset.Icc (j - r) n,
        (n.choose k : ℚ) * ((n - k).stirlingSecond r : ℚ) *
          (k.stirlingSecond (j - r) : ℚ)) =
      ((m + r).choose m : ℚ) * (n.stirlingSecond j : ℚ) *
        (Nat.rencontreNumber j (r + m) : ℚ) / (Nat.rencontreNumber (j - r) m : ℚ) := by
  have hnat := congr_arg (Nat.cast (R := ℚ)) (rencontreNumber_mul_sum_stirlingSecond (n := n)
    (m := m) hrj)
  push_cast at hnat
  have hdq : (Nat.rencontreNumber (j - r) m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [eq_div_iff hdq]
  linear_combination hnat

/-- Symmetric `m ↔ r`-relabeled Stirling–rencontre convolution identity in `ℚ` for `m ≤ j` when
`Nat.rencontreNumber (j - m) r ≠ 0`. -/
theorem sum_choose_stirlingSecond_eq_div_rencontreNumber_symm {n j m r : ℕ} (hmj : m ≤ j)
    (hd : Nat.rencontreNumber (j - m) r ≠ 0) :
    (∑ k ∈ Finset.Icc (j - m) n,
        (n.choose k : ℚ) * ((n - k).stirlingSecond m : ℚ) *
          (k.stirlingSecond (j - m) : ℚ)) =
      ((m + r).choose m : ℚ) * (n.stirlingSecond j : ℚ) *
        (Nat.rencontreNumber j (r + m) : ℚ) / (Nat.rencontreNumber (j - m) r : ℚ) := by
  rw [sum_choose_stirlingSecond_eq_div_rencontreNumber hmj hd]
  have hch : (r + m).choose r = (m + r).choose m := by
    rw [Nat.add_comm r m]
    exact Nat.choose_symm_add.symm
  rw [hch, Nat.add_comm m r]

/-- Strictly positive counterexample `(n, j, m, r) = (6, 5, 2, 1)` showing that the printed formula
with `{n - k \brace m}` and denominator `d_{j - r, r}` evaluates to `15 ≠ 225 / 4`. -/
theorem counterexample_corollary_one_printed :
    0 < 1 ∧ 1 < 2 ∧ 2 + 1 < 5 ∧ 5 < 6 ∧ 0 < Nat.rencontreNumber (5 - 1) 1 ∧
      (∑ k ∈ Finset.Icc (5 - 1) 6,
          (Nat.choose 6 k : ℚ) * ((6 - k).stirlingSecond 2 : ℚ) *
            (k.stirlingSecond (5 - 1) : ℚ)) ≠
        (Nat.choose (2 + 1) 2 : ℚ) * (Nat.stirlingSecond 6 5 : ℚ) *
          (Nat.rencontreNumber 5 (1 + 2) : ℚ) / (Nat.rencontreNumber (5 - 1) 1 : ℚ) := by
  have hd41 : Nat.rencontreNumber 4 1 = 8 := by
    rw [Nat.rencontreNumber_eq_choose_mul_numDerangements]
    decide
  have hd53 : Nat.rencontreNumber 5 3 = 10 := by
    rw [Nat.rencontreNumber_eq_choose_mul_numDerangements]
    decide
  have hs65 : Nat.stirlingSecond 6 5 = 15 := by decide
  have hlhs :
      (∑ k ∈ Finset.Icc (5 - 1) 6,
          (Nat.choose 6 k : ℚ) * ((6 - k).stirlingSecond 2 : ℚ) *
            (k.stirlingSecond (5 - 1) : ℚ)) = 15 := by
    have hnat :
        (∑ k ∈ Finset.Icc 4 6,
            Nat.choose 6 k * (6 - k).stirlingSecond 2 * k.stirlingSecond 4) = 15 := by
      decide
    exact_mod_cast hnat
  refine ⟨by decide, by decide, by decide, by decide, by rw [show 5 - 1 = 4 by rfl, hd41]; decide,
    ?_⟩
  change (∑ k ∈ Finset.Icc (5 - 1) 6,
      (Nat.choose 6 k : ℚ) * ((6 - k).stirlingSecond 2 : ℚ) *
        (k.stirlingSecond (5 - 1) : ℚ)) ≠
    (Nat.choose 3 2 : ℚ) * (Nat.stirlingSecond 6 5 : ℚ) *
      (Nat.rencontreNumber 5 3 : ℚ) / (Nat.rencontreNumber 4 1 : ℚ)
  rw [hlhs, hs65, hd53, hd41]
  norm_num


end Papers.arxiv_2507_21643
