module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Heinrich Mora, Noah A. Rosenberg, "An
   nth-cousin mating model and the n-anacci numbers", arXiv:2506.16577 (v1),
   https://arxiv.org/abs/2506.16577v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2506_16577.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Generating Function for Pedigree Ancestor Counts and $n$-anacci Factorization

This module formalizes the formal power series, Laurent series, and complex analytic generating
function identities for the pedigree ancestor sequence $A_t$ and its factorization through the
$n$-anacci generating function $F_n(z)$ from Elisa Heinrich Mora and Noah A. Rosenberg, *An
$n$th-cousin mating model and the $n$-anacci numbers* (`arXiv:2506.16577v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2506_16577.pedigreeDenomPoly`,
  `Papers.arxiv_2506_16577.isUnit_pedigreeDenomSeries`: denominator polynomial
  $1 - 2 X + X^g$ of $G_g$ and invertibility of its formal power series image for $g \ge 1$.
* `Papers.arxiv_2506_16577.mul_ancestorsGenSeries_eq`,
  `Papers.arxiv_2506_16577.ancestorsGenSeries_eq_mul_inv`,
  `Papers.arxiv_2506_16577.coe_ancestorsGenSeries_laurent`: formal power series and Laurent
  series rational expressions $G_g(X) = (1 + X^g) / (1 - 2 X + X^g)$.
* `Papers.arxiv_2506_16577.hasSum_ancestors_mul_pow_of_summable`,
  `Papers.arxiv_2506_16577.ancestorsGenFun_eq_of_summable`,
  `Papers.arxiv_2506_16577.summable_ancestors_mul_pow_of_norm_lt_half`,
  `Papers.arxiv_2506_16577.hasSum_ancestors_mul_pow_of_norm_lt_half`,
  `Papers.arxiv_2506_16577.ancestorsGenFun_eq_of_norm_lt_half`: complex analytic generating
  function $G_g(z) = (1 + z^g) / (1 - 2 z + z^g)$ at every point of convergence and unconditionally
  on the open disk $\Vert z \Vert < 1 / 2$.
* `Papers.arxiv_2506_16577.mul_nAnacciGenSeries_eq`,
  `Papers.arxiv_2506_16577.nAnacciGenSeries_eq_mul_inv`,
  `Papers.arxiv_2506_16577.mul_fib_genSeries_eq`,
  `Papers.arxiv_2506_16577.hasSum_nAnacci_mul_pow_of_norm_lt_half`: formal and analytic
  generating function $F_n(z) = z / (1 - z - \dots - z^n)$ of the $n$-anacci sequence, including
  the $n = 2$ Fibonacci specialization $F_2(z) = z / (1 - z - z^2)$.
* `Papers.arxiv_2506_16577.pedigreeDenomPoly_succ_eq_mul`,
  `Papers.arxiv_2506_16577.mul_X_mul_one_sub_X_ancestorsGenSeries`,
  `Papers.arxiv_2506_16577.pedigreeRational_eq_mul_nAnacciRational`,
  `Papers.arxiv_2506_16577.ancestorsGenFun_succ_eq_mul_nAnacciRational`: factorization
  $G_g(z) = \frac{1 + z^g}{z(1 - z)} F_n(z)$ for $g = n + 1$.

## Source correspondence

* Section 4, Proposition 3: `pedigreeDenomPoly`, `pedigreeDenomPoly_def`,
  `eval_pedigreeDenomPoly`, `coeff_zero_pedigreeDenomPoly`, `isUnit_pedigreeDenomSeries`,
  `mul_ancestorsGenSeries_eq`, `ancestorsGenSeries_eq_mul_inv`, `pedigreeDenom_laurent_ne_zero`,
  `coe_ancestorsGenSeries_laurent`, `pedigreeDenom_ne_zero_of_one_add_pow_eq_zero`,
  `sum_ancestors_init_eq`, `pedigreeDenom_ne_zero_of_summable`,
  `hasSum_ancestors_mul_pow_of_summable`, `ancestorsGenFun_eq_of_summable`,
  `summable_ancestors_mul_pow_of_norm_lt_half`, `pedigreeDenom_ne_zero_of_norm_lt_half`,
  `hasSum_ancestors_mul_pow_of_norm_lt_half`, `ancestorsGenFun_eq_of_norm_lt_half`.
* Section 4, equations (5) and (6):
  `mul_nAnacciGenSeries_eq`, `nAnacciGenSeries_eq_mul_inv`, `mul_fib_genSeries_eq`,
  `summable_nAnacci_mul_pow_of_norm_lt_half`, `eval_nAnacciDenomPoly_ne_zero_of_norm_lt_half`,
  `hasSum_nAnacci_mul_pow_of_norm_lt_half`, `pedigreeDenomPoly_succ_eq_mul`,
  `one_sub_two_mul_add_pow_succ`, `mul_X_mul_one_sub_X_ancestorsGenSeries`,
  `pedigreeRational_eq_mul_nAnacciRational`, `ancestorsGenFun_succ_eq_mul_nAnacciRational`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16577

open scoped Polynomial

/-! ### 1. Formal Power Series and Laurent Series Generating Function $G_g(X)$ -/

/-- Denominator polynomial `1 - 2 * X + X ^ g` of the rational generating function $G_g$ of the
pedigree ancestor sequence. -/
noncomputable def pedigreeDenomPoly (R : Type*) [CommRing R] (g : ℕ) : R[X] :=
  1 - 2 * Polynomial.X + Polynomial.X ^ g

/-- Explicit polynomial formula for `pedigreeDenomPoly`. -/
theorem pedigreeDenomPoly_def (R : Type*) [CommRing R] (g : ℕ) :
    pedigreeDenomPoly R g = 1 - 2 * Polynomial.X + Polynomial.X ^ g := by
  rfl

/-- Pointwise evaluation of `pedigreeDenomPoly R g` at `z : R`. -/
@[simp, grind =]
theorem eval_pedigreeDenomPoly (R : Type*) [CommRing R] (g : ℕ) (z : R) :
    (pedigreeDenomPoly R g).eval z = 1 - 2 * z + z ^ g := by
  simp [pedigreeDenomPoly_def]

/-- For `1 ≤ g`, the constant coefficient of `pedigreeDenomPoly R g` equals `1`. -/
theorem coeff_zero_pedigreeDenomPoly {R : Type*} [CommRing R] {g : ℕ} (hg : 1 ≤ g) :
    (pedigreeDenomPoly R g).coeff 0 = 1 := by
  rw [pedigreeDenomPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
    AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_zero,
    Polynomial.coeff_X_pow]
  have hg0 : ¬ (0 : ℕ) = g := by omega
  simp [hg0]

private theorem coe_pedigreeDenomPoly (R : Type*) [CommRing R] (g : ℕ) :
    ((pedigreeDenomPoly R g : R[X]) : PowerSeries R) =
      1 - 2 * PowerSeries.X + PowerSeries.X ^ g := by
  rw [pedigreeDenomPoly_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_add, map_sub,
    map_one, map_mul, map_ofNat, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X]

/-- For `1 ≤ g`, the formal power series `1 - 2 * X + X ^ g` coerced from `pedigreeDenomPoly R g`
is a unit in `PowerSeries R`. -/
theorem isUnit_pedigreeDenomSeries (R : Type*) [CommRing R] {g : ℕ} (hg : 1 ≤ g) :
    IsUnit ((pedigreeDenomPoly R g : R[X]) : PowerSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    coeff_zero_pedigreeDenomPoly hg]
  exact isUnit_one

/-- Formal power series identity `(1 - 2 X + X^g) G_g(X) = 1 + X^g` for the pedigree ancestor
generating series over any commutative ring `R` and `1 ≤ g`. -/
theorem mul_ancestorsGenSeries_eq (R : Type*) [CommRing R] {g : ℕ} (hg : 1 ≤ g) :
    (1 - 2 * PowerSeries.X + PowerSeries.X ^ g) * ancestorsGenSeries R g =
      1 + PowerSeries.X ^ g := by
  ext t
  rw [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_ofNat_mul,
    coeff_ancestorsGenSeries, PowerSeries.coeff_X_pow_mul', map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow]
  rcases eq_zero_or_pos t with rfl | ht0
  · rw [ancestors_zero, PowerSeries.coeff_zero_X_mul]
    have hnotle : ¬ g ≤ 0 := by omega
    have hne : ¬ (0 : ℕ) = g := by omega
    simp [hnotle, hne]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0.ne'
    rw [PowerSeries.coeff_succ_X_mul, coeff_ancestorsGenSeries]
    rcases lt_trichotomy (k + 1) g with hlt | heq | hgt
    · have hk_le : k ≤ g := by omega
      have hnotle : ¬ g ≤ k + 1 := by omega
      have hne0 : k + 1 ≠ 0 := by omega
      have hneg : k + 1 ≠ g := by omega
      rw [ancestors_of_le hlt.le, ancestors_of_le hk_le]
      simp only [hnotle, hne0, hneg, ↓reduceIte, pow_succ', Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat]
      ring
    · subst heq
      rw [ancestors_of_le le_rfl, ancestors_of_le (Nat.le_succ k), Nat.sub_self,
        coeff_ancestorsGenSeries, ancestors_zero]
      have hne0 : k + 1 ≠ 0 := by omega
      simp only [le_rfl, hne0, ↓reduceIte, pow_succ', Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Int.cast_one]
      ring
    · have hle : g ≤ k + 1 := by omega
      have hne0 : k + 1 ≠ 0 := by omega
      have hneg : k + 1 ≠ g := by omega
      rw [ancestors_of_gt hg hgt, show k + 1 - 1 = k by omega, coeff_ancestorsGenSeries]
      simp only [hle, hne0, hneg, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      ring

private theorem constantCoeff_pedigreeDenomSeries (R : Type*) [CommRing R] {g : ℕ} (hg : 1 ≤ g) :
    PowerSeries.constantCoeff (1 - 2 * PowerSeries.X + PowerSeries.X ^ g : PowerSeries R) = 1 := by
  rw [← coe_pedigreeDenomPoly, Polynomial.constantCoeff_coe, coeff_zero_pedigreeDenomPoly hg]

/-- Over a field `K`, the formal power series generating function `ancestorsGenSeries K g` equals
`(1 + X ^ g) * (1 - 2 * X + X ^ g)⁻¹` for `1 ≤ g`. -/
theorem ancestorsGenSeries_eq_mul_inv (K : Type*) [Field K] {g : ℕ} (hg : 1 ≤ g) :
    ancestorsGenSeries K g =
      (1 + PowerSeries.X ^ g) * (1 - 2 * PowerSeries.X + PowerSeries.X ^ g)⁻¹ := by
  have hconst :
      PowerSeries.constantCoeff
        (1 - 2 * PowerSeries.X + PowerSeries.X ^ g : PowerSeries K) ≠ 0 := by
    rw [constantCoeff_pedigreeDenomSeries K hg]
    exact one_ne_zero
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm, mul_ancestorsGenSeries_eq K hg]

private theorem coe_pedigreeDenom_laurent (R : Type*) [CommRing R] (g : ℕ) :
    ((1 - 2 * PowerSeries.X + PowerSeries.X ^ g : PowerSeries R) : LaurentSeries R) =
      1 - 2 * ((PowerSeries.X : PowerSeries R) : LaurentSeries R) +
        ((PowerSeries.X : PowerSeries R) : LaurentSeries R) ^ g := by
  rw [map_add, map_sub, map_one, map_mul, map_ofNat, map_pow]

/-- Over any field `K` and `1 ≤ g`, the Laurent series denominator `1 - 2 * X + X ^ g` is
nonzero. -/
theorem pedigreeDenom_laurent_ne_zero (K : Type*) [Field K] {g : ℕ} (hg : 1 ≤ g) :
    (1 - 2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K) +
        ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ g) ≠ 0 := by
  rw [← coe_pedigreeDenom_laurent]
  intro h
  have hzero : (1 - 2 * PowerSeries.X + PowerSeries.X ^ g : PowerSeries K) = 0 :=
    HahnSeries.ofPowerSeries_injective (h.trans (HahnSeries.ofPowerSeries ℤ K).map_zero.symm)
  have h1 : (1 : K) = 0 := by
    have hc := congr_arg PowerSeries.constantCoeff hzero
    rwa [constantCoeff_pedigreeDenomSeries K hg, PowerSeries.constantCoeff_zero] at hc
  exact one_ne_zero h1

/-- In the field `LaurentSeries K`, the embedded formal power series `ancestorsGenSeries K g`
equals the genuine quotient `(1 + X ^ g) / (1 - 2 * X + X ^ g)` for `1 ≤ g`. -/
theorem coe_ancestorsGenSeries_laurent (K : Type*) [Field K] {g : ℕ} (hg : 1 ≤ g) :
    ((ancestorsGenSeries K g : PowerSeries K) : LaurentSeries K) =
      (1 + ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ g) /
        (1 - 2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K) +
          ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ g) := by
  rw [eq_div_iff (pedigreeDenom_laurent_ne_zero K hg), mul_comm, ← coe_pedigreeDenom_laurent,
    ← PowerSeries.coe_mul, mul_ancestorsGenSeries_eq K hg]
  change HahnSeries.ofPowerSeries ℤ K (1 + PowerSeries.X ^ g) = _
  rw [map_add, map_one, map_pow]

/-! ### 2. Complex Analytic Generating Function $G_g(z)$ -/

/-- No complex root `z` of `1 + z ^ g = 0` (`1 ≤ g`) can vanish in `1 - 2 * z + z ^ g`. -/
theorem pedigreeDenom_ne_zero_of_one_add_pow_eq_zero {g : ℕ} (hg : 1 ≤ g) {z : ℂ}
    (hnum : 1 + z ^ g = 0) : 1 - 2 * z + z ^ g ≠ 0 := by
  intro hden
  have hz2 : (2 : ℂ) * z = 0 := by
    calc
      (2 : ℂ) * z = (1 + z ^ g) - (1 - 2 * z + z ^ g) := by ring
      _ = 0 - 0 := by rw [hnum, hden]
      _ = 0 := sub_self 0
  have hz : z = 0 := (mul_eq_zero.mp hz2).resolve_left two_ne_zero
  rw [hz, zero_pow (by omega), add_zero] at hnum
  exact one_ne_zero hnum

private theorem mul_one_sub_geom_sum {R : Type*} [CommRing R] (n : ℕ) (w : R) :
    (∑ t ∈ Finset.range n, w ^ t) * (1 - w) = 1 - w ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

private theorem sum_ancestors_init_mul_one_sub (g : ℕ) (z : ℂ) :
    (∑ t ∈ Finset.range (g + 1), (ancestors g t : ℂ) * z ^ t) * (1 - 2 * z) =
      1 - (2 * z) ^ (g + 1) := by
  have hcongr :
      ∑ t ∈ Finset.range (g + 1), (ancestors g t : ℂ) * z ^ t =
        ∑ t ∈ Finset.range (g + 1), (2 * z) ^ t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htle : t ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [ancestors_of_le htle, Int.cast_pow, Int.cast_ofNat, mul_pow]
  rw [hcongr, mul_one_sub_geom_sum]

/-- Closed-form geometric evaluation of the initial ancestor partial sum
`∑_{t = 0}^g A_t z^t = (1 - (2 z)^(g + 1)) / (1 - 2 z)` when `1 - 2 * z ≠ 0`. -/
theorem sum_ancestors_init_eq {g : ℕ} {z : ℂ} (hz : 1 - 2 * z ≠ 0) :
    ∑ t ∈ Finset.range (g + 1), (ancestors g t : ℂ) * z ^ t =
      (1 - (2 * z) ^ (g + 1)) / (1 - 2 * z) := by
  rw [eq_div_iff hz]
  exact sum_ancestors_init_mul_one_sub g z

private theorem pedigreeDenom_mul_hasSum_eq {g : ℕ} (hg : 1 ≤ g) {z S : ℂ}
    (hS : HasSum (fun t : ℕ ↦ (ancestors g t : ℂ) * z ^ t) S) :
    (1 - 2 * z + z ^ g) * S = 1 + z ^ g := by
  let f : ℕ → ℂ := fun t ↦ (ancestors g t : ℂ) * z ^ t
  have h_tail :
      HasSum (fun n ↦ f (n + (g + 1))) (S - ∑ t ∈ Finset.range (g + 1), f t) :=
    (hasSum_nat_add_iff (g + 1)).mpr (by simpa only [sub_add_cancel] using hS)
  have h_shift_g :
      HasSum (fun n ↦ 2 * z * f (n + g))
        (2 * z * (S - ∑ t ∈ Finset.range g, f t)) :=
    ((hasSum_nat_add_iff g).mpr (by simpa only [sub_add_cancel] using hS)).mul_left (2 * z)
  have h_shift_one :
      HasSum (fun n ↦ z ^ g * f (n + 1))
        (z ^ g * (S - ∑ t ∈ Finset.range 1, f t)) :=
    ((hasSum_nat_add_iff 1).mpr (by simpa only [sub_add_cancel] using hS)).mul_left (z ^ g)
  have h_diff := h_shift_g.sub h_shift_one
  have hfun :
      (fun n ↦ f (n + (g + 1))) = fun n ↦ 2 * z * f (n + g) - z ^ g * f (n + 1) := by
    ext n
    dsimp [f]
    have hgt : g < n + (g + 1) := by omega
    rw [ancestors_of_gt hg hgt, show n + (g + 1) - 1 = n + g by omega,
      show n + (g + 1) - g = n + 1 by omega, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [← hfun] at h_diff
  have heq :
      S - ∑ t ∈ Finset.range (g + 1), f t =
        2 * z * (S - ∑ t ∈ Finset.range g, f t) - z ^ g * (S - ∑ t ∈ Finset.range 1, f t) :=
    h_tail.unique h_diff
  have hr1 : ∑ t ∈ Finset.range 1, f t = 1 := by
    simp [f]
  have hrg :
      ∑ t ∈ Finset.range (g + 1), f t = (∑ t ∈ Finset.range g, f t) + (2 * z) ^ g := by
    rw [Finset.sum_range_succ]
    simp [f, mul_pow]
  have hinit : (∑ t ∈ Finset.range (g + 1), f t) * (1 - 2 * z) = 1 - (2 * z) ^ (g + 1) :=
    sum_ancestors_init_mul_one_sub g z
  rw [hr1] at heq
  calc
    (1 - 2 * z + z ^ g) * S
        = (S - ∑ t ∈ Finset.range (g + 1), f t) -
            (2 * z * (S - ∑ t ∈ Finset.range g, f t) - z ^ g * (S - 1)) +
            (∑ t ∈ Finset.range (g + 1), f t) * (1 - 2 * z) +
            2 * z * ((∑ t ∈ Finset.range (g + 1), f t) - ∑ t ∈ Finset.range g, f t) +
            z ^ g := by
          ring
    _ = 0 + (1 - (2 * z) ^ (g + 1)) + 2 * z * (2 * z) ^ g + z ^ g := by
          rw [sub_eq_zero.mpr heq, hinit, hrg, add_sub_cancel_left]
    _ = 1 + z ^ g := by
          rw [pow_succ']
          ring

/-- Whenever `∑' t, A_t z^t` is summable (`1 ≤ g`), the denominator `1 - 2 * z + z ^ g` is
nonzero. -/
theorem pedigreeDenom_ne_zero_of_summable {g : ℕ} (hg : 1 ≤ g) {z : ℂ}
    (hsum : Summable (fun t : ℕ ↦ (ancestors g t : ℂ) * z ^ t)) :
    1 - 2 * z + z ^ g ≠ 0 := by
  intro hden
  have hmul := pedigreeDenom_mul_hasSum_eq hg hsum.hasSum
  rw [hden, zero_mul] at hmul
  exact pedigreeDenom_ne_zero_of_one_add_pow_eq_zero hg hmul.symm hden

/-- At every `z : ℂ` where `∑ A_t z^t` converges (`1 ≤ g`), its infinite sum equals
`(1 + z ^ g) / (1 - 2 * z + z ^ g)`. -/
theorem hasSum_ancestors_mul_pow_of_summable {g : ℕ} (hg : 1 ≤ g) {z : ℂ}
    (hsum : Summable (fun t : ℕ ↦ (ancestors g t : ℂ) * z ^ t)) :
    HasSum (fun t : ℕ ↦ (ancestors g t : ℂ) * z ^ t)
      ((1 + z ^ g) / (1 - 2 * z + z ^ g)) := by
  have hS := hsum.hasSum
  have hden := pedigreeDenom_ne_zero_of_summable hg hsum
  have hmul := pedigreeDenom_mul_hasSum_eq hg hS
  have heq : ∑' t : ℕ, (ancestors g t : ℂ) * z ^ t = (1 + z ^ g) / (1 - 2 * z + z ^ g) := by
    rw [eq_div_iff hden, mul_comm]
    exact hmul
  rwa [heq] at hS

/-- At every `z : ℂ` where `∑ A_t z^t` is summable (`1 ≤ g`), `ancestorsGenFun g z` equals
`(1 + z ^ g) / (1 - 2 * z + z ^ g)`. -/
theorem ancestorsGenFun_eq_of_summable {g : ℕ} (hg : 1 ≤ g) {z : ℂ}
    (hsum : Summable (fun t : ℕ ↦ (ancestors g t : ℂ) * z ^ t)) :
    ancestorsGenFun g z = (1 + z ^ g) / (1 - 2 * z + z ^ g) := by
  rw [ancestorsGenFun_apply]
  exact (hasSum_ancestors_mul_pow_of_summable hg hsum).tsum_eq

private theorem ancestors_le_top (g : ℕ) :
    ∀ t u, u ≤ t → ancestors g u ≤ ancestors g t := by
  intro t
  induction t with
  | zero =>
    intro u hu
    obtain rfl : u = 0 := by omega
    exact le_rfl
  | succ t ih =>
    have hstep : ancestors g t ≤ ancestors g (t + 1) := by
      rcases eq_zero_or_pos g with rfl | hg0
      · rw [ancestors_zero_left, ancestors_zero_left, pow_succ']
        have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ t := by positivity
        omega
      · rcases le_or_gt (t + 1) g with hle | hgt
        · rw [ancestors_of_le (by omega), ancestors_of_le hle, pow_succ']
          have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ t := by positivity
          omega
        · rw [ancestors_of_gt hg0 hgt, show t + 1 - 1 = t by omega]
          have hsub : ancestors g (t + 1 - g) ≤ ancestors g t := ih (t + 1 - g) (by omega)
          omega
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hlt
    · exact le_rfl
    · exact (ih u (by omega)).trans hstep

private theorem ancestors_bounds (g t : ℕ) :
    0 ≤ ancestors g t ∧ ancestors g t ≤ (2 : ℤ) ^ t := by
  have h1 : ∀ s, 1 ≤ ancestors g s := fun s ↦ by
    have h0 := ancestors_le_top g s 0 (Nat.zero_le s)
    rwa [ancestors_zero] at h0
  refine ⟨by have := h1 t; omega, ?_⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases eq_zero_or_pos g with rfl | hg0
    · rw [ancestors_zero_left]
    · rcases le_or_gt t g with hle | hgt
      · rw [ancestors_of_le hle]
      · rw [ancestors_of_gt hg0 hgt]
        have hprev : ancestors g (t - 1) ≤ (2 : ℤ) ^ (t - 1) := ih (t - 1) (by omega)
        have hpos : 1 ≤ ancestors g (t - g) := h1 (t - g)
        have hpow : (2 : ℤ) * (2 : ℤ) ^ (t - 1) = (2 : ℤ) ^ t := by
          conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
        omega

/-- Unconditional summability of the ancestor power series `∑ A_t z^t` on the open disk
`‖z‖ < 1 / 2`. -/
theorem summable_ancestors_mul_pow_of_norm_lt_half (g : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Summable (fun t : ℕ ↦ (ancestors g t : ℂ) * z ^ t) := by
  have hgeom : Summable (fun t : ℕ ↦ (2 * ‖z‖) ^ t) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine hgeom.of_norm_bounded fun t ↦ ?_
  obtain ⟨hnonneg, hle⟩ := ancestors_bounds g t
  have hnonnegR : (0 : ℝ) ≤ (ancestors g t : ℝ) := by exact_mod_cast hnonneg
  rw [norm_mul, norm_pow, Complex.norm_intCast, abs_of_nonneg hnonnegR, mul_pow]
  have hcast : (ancestors g t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast hle
  exact mul_le_mul_of_nonneg_right hcast (pow_nonneg (norm_nonneg z) t)

/-- On the open disk `‖z‖ < 1 / 2` (`1 ≤ g`), the denominator `1 - 2 * z + z ^ g` does not
vanish. -/
theorem pedigreeDenom_ne_zero_of_norm_lt_half {g : ℕ} (hg : 1 ≤ g) {z : ℂ}
    (hz : ‖z‖ < 1 / 2) : 1 - 2 * z + z ^ g ≠ 0 :=
  pedigreeDenom_ne_zero_of_summable hg (summable_ancestors_mul_pow_of_norm_lt_half g hz)

/-- On the open disk `‖z‖ < 1 / 2` (`1 ≤ g`), `∑ A_t z^t` converges to
`(1 + z ^ g) / (1 - 2 * z + z ^ g)`. -/
theorem hasSum_ancestors_mul_pow_of_norm_lt_half {g : ℕ} (hg : 1 ≤ g) {z : ℂ}
    (hz : ‖z‖ < 1 / 2) :
    HasSum (fun t : ℕ ↦ (ancestors g t : ℂ) * z ^ t)
      ((1 + z ^ g) / (1 - 2 * z + z ^ g)) :=
  hasSum_ancestors_mul_pow_of_summable hg (summable_ancestors_mul_pow_of_norm_lt_half g hz)

/-- Analytic closed form `G_g(z) = (1 + z ^ g) / (1 - 2 * z + z ^ g)` on `‖z‖ < 1 / 2` for
`1 ≤ g`. -/
theorem ancestorsGenFun_eq_of_norm_lt_half {g : ℕ} (hg : 1 ≤ g) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ancestorsGenFun g z = (1 + z ^ g) / (1 - 2 * z + z ^ g) :=
  ancestorsGenFun_eq_of_summable hg (summable_ancestors_mul_pow_of_norm_lt_half g hz)

/-! ### 3. $n$-anacci Generating Function $F_n(z)$ and Factorization of $G_g(z)$ -/

private theorem sum_range_two_pow_add_one (m : ℕ) :
    (∑ j ∈ Finset.range m, 2 ^ j) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private theorem sum_Icc_nAnacci_of_lt {n t : ℕ} (ht2 : 2 ≤ t) (htn : t < n) :
    ∑ k ∈ Finset.Icc 1 t, nAnacci n (t - k) = 2 ^ (t - 2) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, (Nat.sub_add_cancel ht2).symm⟩
  rw [show m + 2 = (m + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ (m + 1) + 1),
    Nat.sub_self, nAnacci_zero, add_zero, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
    show (m + 1) + 1 - (m + 1) = 1 by omega, nAnacci_one hn1, show (m + 1) + 1 - 2 = m by omega]
  suffices h :
      ∑ k ∈ Finset.Icc 1 m, nAnacci n ((m + 1) + 1 - k) = ∑ j ∈ Finset.range m, 2 ^ j by
    rw [h, sum_range_two_pow_add_one]
  refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨m - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [nAnacci_of_lt (by omega) (by omega)]
    congr 1
    omega

private theorem coe_nAnacciDenomPoly (R : Type*) [CommRing R] (n : ℕ) :
    ((nAnacciDenomPoly R n : R[X]) : PowerSeries R) =
      1 - ∑ k ∈ Finset.Icc 1 n, PowerSeries.X ^ k := by
  rw [nAnacciDenomPoly_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_one,
    map_sum]
  refine congr_arg (1 - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

/-- Formal power series identity `(1 - X - X^2 - ... - X^n) F_n(X) = X` for the $n$-anacci
generating series over any commutative ring `R` and `1 ≤ n`. -/
theorem mul_nAnacciGenSeries_eq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ((nAnacciDenomPoly R n : R[X]) : PowerSeries R) * nAnacciGenSeries R n = PowerSeries.X := by
  rw [coe_nAnacciDenomPoly]
  ext t
  rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_nAnacciGenSeries,
    PowerSeries.coeff_X]
  simp only [PowerSeries.coeff_X_pow_mul', coeff_nAnacciGenSeries]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Finset.Icc_self, Finset.sum_singleton]
    rcases eq_zero_or_pos t with rfl | ht0
    · simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht0) with rfl | ht1
      · simp [nAnacci_one le_rfl]
      · have hle : 1 ≤ t := by omega
        have hne : t ≠ 1 := by omega
        rw [nAnacci_one_of_pos hle, nAnacci_one_of_pos (by omega : 1 ≤ t - 1)]
        simp [hle, hne]
  · rcases eq_zero_or_pos t with rfl | ht0
    · have hsum :
          (∑ x ∈ Finset.Icc 1 n, if x ≤ 0 then (nAnacci n (0 - x) : R) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [nAnacci_zero, Nat.cast_zero, hsum, sub_zero, ite_eq_right_iff.mpr (by omega)]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht0) with rfl | ht1
      · have hsum :
            (∑ x ∈ Finset.Icc 1 n, if x ≤ 1 then (nAnacci n (1 - x) : R) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
          split_ifs with hle
          · obtain rfl : x = 1 := by omega
            simp
          · rfl
        rw [nAnacci_one (by omega), Nat.cast_one, hsum, sub_zero, ite_eq_left_iff.mpr (by omega)]
      · have hne1 : t ≠ 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim]
        rcases lt_or_ge t n with htn | htn
        · have hsplit :
              (∑ x ∈ Finset.Icc 1 n, if x ≤ t then (nAnacci n (t - x) : R) else 0) =
                ∑ x ∈ Finset.Icc 1 t, (nAnacci n (t - x) : R) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext x
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          rw [hsplit, ← Nat.cast_sum, sum_Icc_nAnacci_of_lt ht1 htn, nAnacci_of_lt ht1 htn,
            sub_self]
        · have hall :
              (∑ x ∈ Finset.Icc 1 n, if x ≤ t then (nAnacci n (t - x) : R) else 0) =
                ∑ x ∈ Finset.Icc 1 n, (nAnacci n (t - x) : R) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxn : x ≤ n := (Finset.mem_Icc.mp hx).2
            exact ite_eq_left_iff.mpr fun h ↦ absurd (hxn.trans htn) h
          rw [hall, ← Nat.cast_sum, ← nAnacci_of_ge hn2 htn, sub_self]

/-- Over a field `K`, the formal power series `nAnacciGenSeries K n` equals
`X * (nAnacciDenomPoly K n)⁻¹` for `1 ≤ n`. -/
theorem nAnacciGenSeries_eq_mul_inv (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    nAnacciGenSeries K n =
      PowerSeries.X * ((nAnacciDenomPoly K n : K[X]) : PowerSeries K)⁻¹ := by
  have hconst :
      PowerSeries.constantCoeff ((nAnacciDenomPoly K n : K[X]) : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_nAnacciDenomPoly]
    exact one_ne_zero
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm, mul_nAnacciGenSeries_eq K hn]

/-- Fibonacci (`n = 2`) specialization `(1 - X - X^2) ∑_{t ≥ 0} fib(t) X^t = X`. -/
theorem mul_fib_genSeries_eq (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) * PowerSeries.mk (fun t ↦ (Nat.fib t : R)) =
      PowerSeries.X := by
  have h2 := mul_nAnacciGenSeries_eq R (n := 2) (by omega)
  have hdenom :
      ((nAnacciDenomPoly R 2 : R[X]) : PowerSeries R) =
        1 - PowerSeries.X - PowerSeries.X ^ 2 := by
    rw [coe_nAnacciDenomPoly, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton, pow_one, sub_add_eq_sub_sub]
  have hser : nAnacciGenSeries R 2 = PowerSeries.mk (fun t ↦ (Nat.fib t : R)) := by
    rw [nAnacciGenSeries_def]
    simp_rw [nAnacci_two_eq_fib]
  rwa [hdenom, hser] at h2

private theorem one_sub_mul_one_sub_sum_Icc {A : Type*} [CommRing A] (n : ℕ) (x : A) :
    (1 - x) * (1 - ∑ k ∈ Finset.Icc 1 n, x ^ k) = 1 - 2 * x + x ^ (n + 1) := by
  induction n with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := rfl
    rw [h0, Finset.sum_empty, sub_zero, mul_one, pow_one]
    ring
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ← sub_sub, mul_sub, ih, pow_succ]
    ring

/-- Polynomial factorization `1 - 2 * X + X ^ (n + 1) = (1 - X) * Q_n(X)` of the pedigree
generating function denominator for `g = n + 1`. -/
theorem pedigreeDenomPoly_succ_eq_mul (R : Type*) [CommRing R] (n : ℕ) :
    pedigreeDenomPoly R (n + 1) = (1 - Polynomial.X) * nAnacciDenomPoly R n := by
  rw [pedigreeDenomPoly_def, nAnacciDenomPoly_def, one_sub_mul_one_sub_sum_Icc]

/-- Ring evaluation factorization `1 - 2 * z + z ^ (n + 1) = (1 - z) * Q_n(z)`. -/
theorem one_sub_two_mul_add_pow_succ {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    1 - 2 * z + z ^ (n + 1) = (1 - z) * (nAnacciDenomPoly R n).eval z := by
  rw [eval_nAnacciDenomPoly, one_sub_mul_one_sub_sum_Icc]

private theorem nAnacci_le_two_pow (n t : ℕ) : nAnacci n t ≤ 2 ^ t := by
  rcases eq_zero_or_pos n with rfl | hn0
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn0) with rfl | hn2
    · rcases eq_zero_or_pos t with rfl | ht0
      · simp
      · rw [nAnacci_one_of_pos ht0]
        exact Nat.one_le_pow t 2 (by omega)
    · induction t with
      | zero => simp
      | succ t ih =>
        rcases eq_zero_or_pos t with rfl | ht0
        · rw [nAnacci_one (by omega)]
          norm_num
        · rw [nAnacci_eq_kBonacci hn2 (t + 1), show t + 1 + n - 2 = (t + n - 2) + 1 by omega]
          have hstep :=
            PaperLib.Nat.kBonacci_succ_le_two_mul_of_le hn2 (show n - 1 ≤ t + n - 2 by omega)
          rw [← nAnacci_eq_kBonacci hn2 t] at hstep
          rw [pow_succ']
          omega

/-- Unconditional summability of the $n$-anacci power series `∑ f_t^{(n)} z^t` on `‖z‖ < 1 / 2`. -/
theorem summable_nAnacci_mul_pow_of_norm_lt_half (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Summable (fun t : ℕ ↦ (nAnacci n t : ℂ) * z ^ t) := by
  have hgeom : Summable (fun t : ℕ ↦ (2 * ‖z‖) ^ t) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine hgeom.of_norm_bounded fun t ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  have hcast : (nAnacci n t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast nAnacci_le_two_pow n t
  exact mul_le_mul_of_nonneg_right hcast (pow_nonneg (norm_nonneg z) t)

/-- On the open disk `‖z‖ < 1 / 2`, the $n$-anacci denominator `Q_n(z) = 1 - ∑_{k=1}^n z^k` is
nonzero. -/
theorem eval_nAnacciDenomPoly_ne_zero_of_norm_lt_half (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    (nAnacciDenomPoly ℂ n).eval z ≠ 0 := by
  have hped : 1 - 2 * z + z ^ (n + 1) ≠ 0 :=
    pedigreeDenom_ne_zero_of_norm_lt_half (Nat.le_add_left 1 n) hz
  rw [one_sub_two_mul_add_pow_succ] at hped
  exact right_ne_zero_of_mul hped

private theorem hasSum_ite_sub {u : ℕ → ℂ} {S : ℂ} (hu : HasSum u S) (k : ℕ) :
    HasSum (fun t : ℕ ↦ if k ≤ t then u (t - k) else 0) S := by
  let g : ℕ → ℂ := fun t ↦ if k ≤ t then u (t - k) else 0
  have hinit : ∑ i ∈ Finset.range k, g i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hshift : HasSum (fun m : ℕ ↦ g (m + k)) S := by
    refine hu.congr_fun fun m ↦ ?_
    dsimp [g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left k m) h, Nat.add_sub_cancel]
  simpa only [hinit, add_zero] using (hasSum_nat_add_iff k).mp hshift

/-- Analytic generating function identity `∑_{t ≥ 0} f_t^{(n)} z^t = z / (1 - z - ... - z^n)` on
`‖z‖ < 1 / 2` for `1 ≤ n`. -/
theorem hasSum_nAnacci_mul_pow_of_norm_lt_half {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z‖ < 1 / 2) :
    HasSum (fun t : ℕ ↦ (nAnacci n t : ℂ) * z ^ t) (nAnacciRational n z) := by
  let f : ℕ → ℂ := fun t ↦ (nAnacci n t : ℂ) * z ^ t
  have hS := (summable_nAnacci_mul_pow_of_norm_lt_half n hz).hasSum
  set S := ∑' t : ℕ, f t
  have hshift :
      ∀ k ∈ Finset.Icc 1 n,
        HasSum (fun t : ℕ ↦ if k ≤ t then z ^ k * f (t - k) else 0) (z ^ k * S) := by
    intro k _
    refine ((hasSum_ite_sub hS k).mul_left (z ^ k)).congr_fun fun t ↦ ?_
    split_ifs
    · rfl
    · exact (mul_zero (z ^ k)).symm
  have hcomb := hS.sub (hasSum_sum hshift)
  have hfun :
      (fun t : ℕ ↦ f t - ∑ k ∈ Finset.Icc 1 n, if k ≤ t then z ^ k * f (t - k) else 0) =
        fun t : ℕ ↦ if t = 1 then z else 0 := by
    ext t
    have hcoeff := congr_arg (PowerSeries.coeff t) (mul_nAnacciGenSeries_eq ℂ hn)
    rw [coe_nAnacciDenomPoly, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum,
      coeff_nAnacciGenSeries, PowerSeries.coeff_X] at hcoeff
    simp only [PowerSeries.coeff_X_pow_mul', coeff_nAnacciGenSeries] at hcoeff
    have hmul_z := congr_arg (· * z ^ t) hcoeff
    have hlhs :
        ((nAnacci n t : ℂ) -
            ∑ x ∈ Finset.Icc 1 n, if x ≤ t then (nAnacci n (t - x) : ℂ) else 0) * z ^ t =
          f t - ∑ k ∈ Finset.Icc 1 n, if k ≤ t then z ^ k * f (t - k) else 0 := by
      rw [sub_mul, Finset.sum_mul]
      refine congr_arg (f t - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      split_ifs with hle
      · dsimp [f]
        have hpow : z ^ k * z ^ (t - k) = z ^ t := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        calc
          (nAnacci n (t - k) : ℂ) * z ^ t
              = (nAnacci n (t - k) : ℂ) * (z ^ k * z ^ (t - k)) := by rw [hpow]
          _ = z ^ k * ((nAnacci n (t - k) : ℂ) * z ^ (t - k)) := by ring
      · simp
    rw [hlhs] at hmul_z
    refine hmul_z.trans ?_
    split_ifs with ht1
    · subst ht1
      simp
    · simp
  rw [hfun] at hcomb
  have hprod :
      S - ∑ k ∈ Finset.Icc 1 n, z ^ k * S = z := hcomb.unique (hasSum_ite_eq 1 z)
  have hQ : (nAnacciDenomPoly ℂ n).eval z ≠ 0 :=
    eval_nAnacciDenomPoly_ne_zero_of_norm_lt_half n hz
  have hfactor : S * (nAnacciDenomPoly ℂ n).eval z = z := by
    rw [eval_nAnacciDenomPoly, mul_sub, mul_one, Finset.mul_sum]
    calc
      S - ∑ x ∈ Finset.Icc 1 n, S * z ^ x
          = S - ∑ x ∈ Finset.Icc 1 n, z ^ x * S := by
            refine congr_arg (S - ·) (Finset.sum_congr rfl fun x _ ↦ mul_comm S (z ^ x))
      _ = z := hprod
  have hSeq : S = nAnacciRational n z := by
    rw [nAnacciRational_eq_div_eval, eq_div_iff hQ]
    exact hfactor
  rwa [hSeq] at hS

/-- Formal power series factorization `X (1 - X) G_{n + 1}(X) = (1 + X^{n + 1}) F_n(X)` over any
commutative ring `R` for `1 ≤ n`. -/
theorem mul_X_mul_one_sub_X_ancestorsGenSeries (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.X * (1 - PowerSeries.X) * ancestorsGenSeries R (n + 1) =
      (1 + PowerSeries.X ^ (n + 1)) * nAnacciGenSeries R n := by
  let Q : PowerSeries R := ((nAnacciDenomPoly R n : R[X]) : PowerSeries R)
  have hQ : IsUnit Q := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
      coeff_zero_nAnacciDenomPoly]
    exact isUnit_one
  rw [← hQ.mul_right_inj]
  have hped :
      (1 - PowerSeries.X) * Q = 1 - 2 * PowerSeries.X + PowerSeries.X ^ (n + 1) := by
    dsimp [Q]
    rw [coe_nAnacciDenomPoly, one_sub_mul_one_sub_sum_Icc]
  calc
    Q * (PowerSeries.X * (1 - PowerSeries.X) * ancestorsGenSeries R (n + 1))
        = PowerSeries.X * (((1 - PowerSeries.X) * Q) * ancestorsGenSeries R (n + 1)) := by ring
    _ = PowerSeries.X * (1 + PowerSeries.X ^ (n + 1)) := by
          rw [hped, mul_ancestorsGenSeries_eq R (Nat.le_add_left 1 n)]
    _ = (1 + PowerSeries.X ^ (n + 1)) * PowerSeries.X := mul_comm _ _
    _ = (1 + PowerSeries.X ^ (n + 1)) * (Q * nAnacciGenSeries R n) := by
          rw [mul_nAnacciGenSeries_eq R hn]
    _ = Q * ((1 + PowerSeries.X ^ (n + 1)) * nAnacciGenSeries R n) := by ring

/-- Rational function factorization
`(1 + z ^ (n + 1)) / (1 - 2 * z + z ^ (n + 1)) = ((1 + z ^ (n + 1)) / (z * (1 - z))) * F_n(z)`
away from `0`, `1`, and the zeros of `Q_n`. -/
theorem pedigreeRational_eq_mul_nAnacciRational (n : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hQ : (nAnacciDenomPoly ℂ n).eval z ≠ 0) :
    (1 + z ^ (n + 1)) / (1 - 2 * z + z ^ (n + 1)) =
      ((1 + z ^ (n + 1)) / (z * (1 - z))) * nAnacciRational n z := by
  have hsub : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [one_sub_two_mul_add_pow_succ, nAnacciRational_eq_div_eval]
  field_simp

/-- Complex analytic factorization `G_{n + 1}(z) = ((1 + z ^ (n + 1)) / (z * (1 - z))) * F_n(z)` on
the punctured disk `0 < ‖z‖ < 1 / 2` for `1 ≤ n`. -/
theorem ancestorsGenFun_succ_eq_mul_nAnacciRational {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z‖ < 1 / 2) (hz0 : z ≠ 0) :
    ancestorsGenFun (n + 1) z =
      ((1 + z ^ (n + 1)) / (z * (1 - z))) * nAnacciRational n z := by
  have hz1 : z ≠ 1 := by
    rintro rfl
    rw [norm_one] at hz
    linarith
  rw [ancestorsGenFun_eq_of_norm_lt_half (Nat.le_succ_of_le hn) hz]
  exact pedigreeRational_eq_mul_nAnacciRational n hz0 hz1
    (eval_nAnacciDenomPoly_ne_zero_of_norm_lt_half n hz)

end Papers.arxiv_2506_16577
