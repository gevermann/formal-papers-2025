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


public import PaperLib.NumberTheory.Bernoulli.HigherOrder
public import Papers.arxiv_2507_21643.ExponentialPolynomials
public import Papers.arxiv_2507_21643.GeometricPolynomials

import PaperLib.Combinatorics.Derangements.Analytic
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Derangement Moments, First Moments, and Bernoulli Convolutions

This module formalizes the Laplace-integral alternating derangement moment identity, the
first-moment Fubini polynomial sum, and the higher-order Nörlund Bernoulli convolutions for the
$r$-partial deranged Bell polynomials in Sections 3.2 and 3.3 of `arXiv:2507.21643v1` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.21643».sum_alternating_numDerangements_eval_partialDerangedBellPoly`,
  `Papers.«arxiv-2507.21643».sum_alternating_numDerangements_partialDerangedBell_rat`,
  `Papers.«arxiv-2507.21643».sum_alternating_choose_numDerangements_from_pdb`: Laplace-integral
  alternating derangement moment identity, `y = ±1` specializations, and `[y^k]` coefficient
  extraction.
- `Papers.«arxiv-2507.21643».sum_mul_partialDerangedBellPoly_eq_fubini`,
  `Papers.«arxiv-2507.21643».sum_mul_partialDerangedBellPoly`,
  `Papers.«arxiv-2507.21643».sum_mul_partialDerangedBellPoly_zero_ne_fubini`: first-moment Fubini
  polynomial identity for `1 ≤ n` and `n = 0` sharpness.
- `Papers.«arxiv-2507.21643».sum_choose_higherOrder_partialDerangedBellPoly`,
  `Papers.«arxiv-2507.21643».sum_choose_higherOrder_partialDerangedBellPoly_rat`,
  `Papers.«arxiv-2507.21643».sum_choose_bernoulli_partialDerangedBellPoly`: higher-order and
  classical Bernoulli convolutions with partial deranged Bell polynomials.
- `Papers.«arxiv-2507.21643».sum_choose_stirlingSecond_rencontre_higherOrder`,
  `Papers.«arxiv-2507.21643».sum_choose_stirlingSecond_higherOrder_from_pdb`,
  `Papers.«arxiv-2507.21643».sum_choose_stirlingSecond_bernoulli_from_pdb`: Stirling–Bernoulli
  coefficient corollaries.

## Source correspondence

Source file: `DKC-.tex` (`arXiv:2507.21643v1`):

- Section 3.2, Corollary 5 (`\label{12}`, `DKC-.tex` L891–941):
  `sum_partialDerangedBellPoly_binom_one_sub`,
  `sum_alternating_numDerangements_eq_fubini_conv_real`,
  `two_mul_sum_alternating_numDerangements_partialDerangedBellPoly`,
  `two_mul_sum_alternating_numDerangements_eval_partialDerangedBellPoly`,
  `sum_alternating_numDerangements_eval_partialDerangedBellPoly`,
  `sum_alternating_numDerangements_partialDerangedBell_rat`,
  `sum_alternating_choose_numDerangements_from_pdb`.
- Section 3.2, Corollary 6 (`DKC-.tex` L945–960): `sum_partialDerangedBellPoly_sub_sum_succ_mul`,
  `sum_mul_partialDerangedBellPoly_eq_fubini`, `sum_mul_partialDerangedBellPoly`,
  `sum_mul_partialDerangedBellPoly_zero_ne_fubini`.
- Section 3.3, Theorem 8 (`\label{6}`, `DKC-.tex` L973–1007):
  `choose_smul_higherOrderSeries_mul_partialDerangedBellPolySeries`,
  `choose_mul_sum_choose_higherOrder_partialDerangedBellPoly`,
  `sum_choose_higherOrder_partialDerangedBellPoly`,
  `sum_choose_higherOrder_partialDerangedBellPoly_rat`,
  `sum_choose_bernoulli_partialDerangedBellPoly`.
- Section 3.3, Corollary 7 (`DKC-.tex` L1009–1024):
  `sum_choose_stirlingSecond_rencontre_higherOrder`,
  `sum_choose_stirlingSecond_higherOrder_from_pdb`,
  `sum_choose_stirlingSecond_bernoulli_from_pdb`.
-/

public section

namespace Papers.arxiv_2507_21643

open scoped Finset
open Polynomial hiding bernoulli

private lemma inv_factorial_mul_inv_factorial {n k : ℕ} (hkn : k ≤ n) :
    ((k.factorial : ℚ)⁻¹) * (((n - k).factorial : ℚ)⁻¹) =
      ((n.factorial : ℚ)⁻¹) * (n.choose k : ℚ) := by
  have hnat : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hfk, hfnk, hfn]
  linarith

private lemma coeff_egf_mul {S : Type*} [CommRing S] [Algebra ℚ S] (F G : PowerSeries S)
    (f g : ℕ → S)
    (hF : ∀ k, PowerSeries.coeff k F = algebraMap ℚ S ((k.factorial : ℚ)⁻¹) * f k)
    (hG : ∀ k, PowerSeries.coeff k G = algebraMap ℚ S ((k.factorial : ℚ)⁻¹) * g k) (n : ℕ) :
    PowerSeries.coeff n (F * G) =
      algebraMap ℚ S ((n.factorial : ℚ)⁻¹) *
        ∑ r ∈ Finset.range (n + 1), (n.choose r : S) * f r * g (n - r) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun r l ↦
      PowerSeries.coeff r F * PowerSeries.coeff l G,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hch :
      algebraMap ℚ S ((r.factorial : ℚ)⁻¹) * algebraMap ℚ S (((n - r).factorial : ℚ)⁻¹) =
        algebraMap ℚ S ((n.factorial : ℚ)⁻¹) * (n.choose r : S) := by
    simpa [map_mul, map_natCast] using
      congr_arg (algebraMap ℚ S) (inv_factorial_mul_inv_factorial hrn)
  rw [hF, hG]
  calc
    algebraMap ℚ S (r.factorial : ℚ)⁻¹ * f r *
        (algebraMap ℚ S ((n - r).factorial : ℚ)⁻¹ * g (n - r)) =
        (algebraMap ℚ S (r.factorial : ℚ)⁻¹ * algebraMap ℚ S ((n - r).factorial : ℚ)⁻¹) *
          (f r * g (n - r)) := by ring
    _ = algebraMap ℚ S (n.factorial : ℚ)⁻¹ * ((n.choose r : S) * f r * g (n - r)) := by
        rw [hch]
        ring


private lemma eval_sum_poly_local {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (y : R) :
    (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]


private lemma eval_X_map_C {R : Type*} [Semiring R] (p : Polynomial R) :
    (p.map Polynomial.C).eval Polynomial.X = p := by
  rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_C_X]


/-! ### Alternating derangement moments via Laplace integration and first-moment Fubini sum -/

/-- Binomial expansion obtained by substituting `z ↦ 1 - z` into the Touchard–Fubini convolution
over any commutative ring `R`. -/
theorem sum_partialDerangedBellPoly_binom_one_sub {R : Type*} [CommRing R] (n : ℕ) (y z : R) :
    ∑ r ∈ Finset.range (n + 1),
        (partialDerangedBellPoly R n r).eval y *
          (∑ k ∈ Finset.range (r + 1), (r.choose k : R) * (-1 : R) ^ k * z ^ k) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (Polynomial.touchardPoly R k).eval (-z * y) *
          (Polynomial.fubini R (n - k)).eval y := by
  have hsub := sum_partialDerangedBellPoly_mul_pow_eq_touchard_fubini n y (1 - z)
  have h1z : ∀ r : ℕ,
      (1 - z) ^ r = ∑ k ∈ Finset.range (r + 1), (r.choose k : R) * (-1 : R) ^ k * z ^ k := by
    intro r
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, neg_pow]
    ring
  simp_rw [h1z] at hsub
  rw [hsub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : (1 - z - 1) * y = -z * y := by ring
  rw [harg]

private lemma sum_choose_alt_mul_factorial_real (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * (-1 : ℝ) ^ k * (k.factorial : ℝ) =
      (-1 : ℝ) ^ r * (numDerangements r : ℝ) := by
  rw [Nat.numDerangements_eq_factorial_mul_altSum_real, ← mul_assoc, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (r.choose (r - k) : ℝ) * ((r - k).factorial : ℝ) * (k.factorial : ℝ) =
      (r.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le r k)
    rw [Nat.sub_sub_self hkr] at h
    exact_mod_cast h
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsign : (-1 : ℝ) ^ (r - k) = (-1 : ℝ) ^ r * (-1 : ℝ) ^ k := by
    have hrk : (-1 : ℝ) ^ r = (-1 : ℝ) ^ (r - k) * (-1 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    rw [hrk, mul_assoc, ← mul_pow]
    norm_num
  rw [hsign, mul_div_assoc', eq_div_iff hfk]
  calc
    (r.choose (r - k) : ℝ) * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ k) * ((r - k).factorial : ℝ) *
        (k.factorial : ℝ) =
        ((r.choose (r - k) : ℝ) * ((r - k).factorial : ℝ) * (k.factorial : ℝ)) *
          ((-1 : ℝ) ^ r * (-1 : ℝ) ^ k) := by ring
    _ = (-1 : ℝ) ^ r * (r.factorial : ℝ) * (-1 : ℝ) ^ k := by
        rw [hch]
        ring

private lemma integrableOn_sum_range_Ioi (m : ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k < m, MeasureTheory.IntegrableOn (g k) (Set.Ioi (0 : ℝ)) MeasureTheory.volume) :
    MeasureTheory.IntegrableOn (fun z ↦ ∑ k ∈ Finset.range m, g k z) (Set.Ioi (0 : ℝ))
      MeasureTheory.volume := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact MeasureTheory.integrableOn_zero
  | succ m ih =>
    have hstep : (fun z ↦ ∑ k ∈ Finset.range (m + 1), g k z) =
        fun z ↦ (∑ k ∈ Finset.range m, g k z) + g m z := by
      ext z
      exact Finset.sum_range_succ (fun k ↦ g k z) m
    rw [hstep]
    exact (ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)).add (hg m (Nat.lt_succ_self m))

private lemma integral_sum_range_Ioi (m : ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k < m, MeasureTheory.IntegrableOn (g k) (Set.Ioi (0 : ℝ)) MeasureTheory.volume) :
    (∫ z in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range m, g k z) =
      ∑ k ∈ Finset.range m, ∫ z in Set.Ioi (0 : ℝ), g k z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (fun z ↦ ∑ k ∈ Finset.range (m + 1), g k z) =
        fun z ↦ (∑ k ∈ Finset.range m, g k z) + g m z := by
      ext z
      exact Finset.sum_range_succ (fun k ↦ g k z) m
    rw [hstep, MeasureTheory.integral_add
        (integrableOn_sum_range_Ioi m g fun k hk ↦ hg k (Nat.lt_succ_of_lt hk))
        (hg m (Nat.lt_succ_self m)),
      Finset.sum_range_succ, ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)]

private lemma integrableOn_eval_touchard_mul_exp_neg (k : ℕ) (x : ℝ) :
    MeasureTheory.IntegrableOn
      (fun z : ℝ ↦ (Polynomial.touchardPoly ℝ k).eval (z * x) * Real.exp (-z))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  have hfun :
      (fun z : ℝ ↦ (Polynomial.touchardPoly ℝ k).eval (z * x) * Real.exp (-z)) =
        fun z : ℝ ↦
          ∑ j ∈ Finset.range (k + 1),
            ((k.stirlingSecond j : ℝ) * x ^ j) * (Real.exp (-z) * z ^ j) := by
    ext z
    rw [Polynomial.eval_touchardPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hfun]
  exact integrableOn_sum_range_Ioi (k + 1) _ fun j _ ↦
    (Nat.integrableOn_exp_neg_mul_pow_Ioi j 0).const_mul _

/-- Real Laplace-integral step equating the alternating derangement-weighted sum of
`\tilde{w}_{n, r}(y)` with the symmetric binomial Fubini convolution. -/
theorem sum_alternating_numDerangements_eq_fubini_conv_real (n : ℕ) (y : ℝ) :
    ∑ r ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ r * (numDerangements r : ℝ) * (partialDerangedBellPoly ℝ n r).eval y =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (Polynomial.fubini ℝ (n - k)).eval y *
          (Polynomial.fubini ℝ k).eval (-y) := by
  have hlhs_fun :
      (fun z : ℝ ↦
          ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (r + 1),
            ((partialDerangedBellPoly ℝ n r).eval y * ((r.choose k : ℝ) * (-1 : ℝ) ^ k)) *
              (Real.exp (-z) * z ^ k)) =
        fun z : ℝ ↦
          (∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * (Polynomial.touchardPoly ℝ k).eval (-z * y) *
                (Polynomial.fubini ℝ (n - k)).eval y) * Real.exp (-z) := by
    ext z
    rw [← sum_partialDerangedBellPoly_binom_one_sub, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs_fun :
      (fun z : ℝ ↦
          (∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * (Polynomial.touchardPoly ℝ k).eval (-z * y) *
                (Polynomial.fubini ℝ (n - k)).eval y) * Real.exp (-z)) =
        fun z : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) * (Polynomial.fubini ℝ (n - k)).eval y) *
              ((Polynomial.touchardPoly ℝ k).eval (z * (-y)) * Real.exp (-z)) := by
    ext z
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hz : -z * y = z * (-y) := by ring
    rw [hz]
    ring
  have hint := congr_arg (fun f : ℝ → ℝ ↦ ∫ z in Set.Ioi (0 : ℝ), f z) (hlhs_fun.trans hrhs_fun)
  rw [integral_sum_range_Ioi (n + 1) _ (fun r _ ↦
        integrableOn_sum_range_Ioi (r + 1) _ fun k _ ↦
          (Nat.integrableOn_exp_neg_mul_pow_Ioi k 0).const_mul _),
    integral_sum_range_Ioi (n + 1) _ (fun k _ ↦
        (integrableOn_eval_touchard_mul_exp_neg k (-y)).const_mul _)] at hint
  calc
    ∑ r ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ r * (numDerangements r : ℝ) * (partialDerangedBellPoly ℝ n r).eval y =
        ∑ r ∈ Finset.range (n + 1),
          ∫ z in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (r + 1),
            ((partialDerangedBellPoly ℝ n r).eval y * ((r.choose k : ℝ) * (-1 : ℝ) ^ k)) *
              (Real.exp (-z) * z ^ k) := by
        symm
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_sum_range_Ioi (r + 1) _ fun k _ ↦
          (Nat.integrableOn_exp_neg_mul_pow_Ioi k 0).const_mul _]
        have hinner :
            (∑ k ∈ Finset.range (r + 1),
                ∫ z in Set.Ioi (0 : ℝ),
                  ((partialDerangedBellPoly ℝ n r).eval y * ((r.choose k : ℝ) * (-1 : ℝ) ^ k)) *
                    (Real.exp (-z) * z ^ k)) =
              (partialDerangedBellPoly ℝ n r).eval y *
                ∑ k ∈ Finset.range (r + 1),
                  (r.choose k : ℝ) * (-1 : ℝ) ^ k * (k.factorial : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [MeasureTheory.integral_const_mul, Nat.integral_exp_neg_mul_pow_Ioi_zero]
          ring
        rw [hinner, sum_choose_alt_mul_factorial_real]
        ring
    _ = ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (Polynomial.fubini ℝ (n - k)).eval y *
            (Polynomial.fubini ℝ k).eval (-y) := by
        rw [hint]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [MeasureTheory.integral_const_mul, Polynomial.integral_eval_touchardPoly_mul_exp_neg]

/-- Division-free polynomial alternating derangement-weighted sum
$2 \sum_{r=0}^n (-1)^r d_r \tilde{w}_{n, r}(X) = w_n(X) + w_n(-X)$ over any commutative ring `R`. -/
theorem two_mul_sum_alternating_numDerangements_partialDerangedBellPoly
    (R : Type*) [CommRing R] (n : ℕ) :
    2 * ∑ r ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : R) ^ r * (numDerangements r : R)) * partialDerangedBellPoly R n r =
      Polynomial.fubini R n + (Polynomial.fubini R n).comp (-Polynomial.X) := by
  have hreal :
      2 * ∑ r ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℝ) ^ r * (numDerangements r : ℝ)) * partialDerangedBellPoly ℝ n r =
        Polynomial.fubini ℝ n + (Polynomial.fubini ℝ n).comp (-Polynomial.X) := by
    apply Polynomial.funext
    intro y
    rw [eval_mul, eval_ofNat, eval_sum_poly_local, eval_add, eval_comp, eval_neg, eval_X,
      ← Polynomial.two_mul_sum_choose_eval_fubini_mul_neg n y,
      ← sum_alternating_numDerangements_eq_fubini_conv_real n y]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [eval_mul, eval_C]
  have hint :
      2 * ∑ r ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℤ) ^ r * (numDerangements r : ℤ)) * partialDerangedBellPoly ℤ n r =
        Polynomial.fubini ℤ n + (Polynomial.fubini ℤ n).comp (-Polynomial.X) := by
    ext j
    apply Int.cast_injective (α := ℝ)
    have hj := congr_arg (fun p : Polynomial ℝ ↦ p.coeff j) hreal
    have hmapL :
        (2 * ∑ r ∈ Finset.range (n + 1),
            Polynomial.C ((-1 : ℤ) ^ r * (numDerangements r : ℤ)) *
              partialDerangedBellPoly ℤ n r).map (Int.castRingHom ℝ) =
          2 * ∑ r ∈ Finset.range (n + 1),
            Polynomial.C ((-1 : ℝ) ^ r * (numDerangements r : ℝ)) *
              partialDerangedBellPoly ℝ n r := by simp [Polynomial.map_mul, Polynomial.map_sum]
    have hmapR :
        (Polynomial.fubini ℤ n + (Polynomial.fubini ℤ n).comp (-Polynomial.X)).map
            (Int.castRingHom ℝ) =
          Polynomial.fubini ℝ n + (Polynomial.fubini ℝ n).comp (-Polynomial.X) := by
      simp [Polynomial.map_add, Polynomial.map_comp, Polynomial.map_neg]
    rwa [← hmapL, ← hmapR, coeff_map, coeff_map] at hj
  simpa [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_comp,
    Polynomial.map_neg] using congr_arg (Polynomial.map (Int.castRingHom R)) hint

/-- Division-free pointwise alternating derangement-weighted sum over any commutative ring `R`. -/
theorem two_mul_sum_alternating_numDerangements_eval_partialDerangedBellPoly
    {R : Type*} [CommRing R] (n : ℕ) (y : R) :
    2 * ∑ r ∈ Finset.range (n + 1),
        (-1 : R) ^ r * (numDerangements r : R) * (partialDerangedBellPoly R n r).eval y =
      (Polynomial.fubini R n).eval y + (Polynomial.fubini R n).eval (-y) := by
  have hp := congr_arg (Polynomial.eval y)
    (two_mul_sum_alternating_numDerangements_partialDerangedBellPoly R n)
  rw [eval_mul, eval_ofNat, eval_sum_poly_local, eval_add, eval_comp, eval_neg, eval_X] at hp
  rw [← hp]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [eval_mul, eval_C]

/-- Alternating derangement-weighted sum of `\tilde{w}_{n, r}(y)` over any characteristic-zero
field `K`. -/
theorem sum_alternating_numDerangements_eval_partialDerangedBellPoly
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (y : K) :
    ∑ r ∈ Finset.range (n + 1),
        (-1 : K) ^ r * (numDerangements r : K) * (partialDerangedBellPoly K n r).eval y =
      ((Polynomial.fubini K n).eval y + (Polynomial.fubini K n).eval (-y)) / 2 := by
  rw [eq_div_iff two_ne_zero, mul_comm,
    two_mul_sum_alternating_numDerangements_eval_partialDerangedBellPoly]

/-- Specializations of the alternating derangement-weighted sum at `y = 1` and `y = -1` in `ℚ`,
both yielding `(w_n + (-1)^n) / 2`. -/
theorem sum_alternating_numDerangements_partialDerangedBell_rat (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ r * (numDerangements r : ℚ) * (partialDerangedBell n r : ℚ) =
      ((n.orderedBell : ℚ) + (-1 : ℚ) ^ n) / 2) ∧
    (∑ r ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ r * (numDerangements r : ℚ) * (partialDerangedBellPoly ℚ n r).eval (-1) =
      ((n.orderedBell : ℚ) + (-1 : ℚ) ^ n) / 2) := by
  have hfub_neg : fubiniPoly (-1 : ℚ) n = (-1 : ℚ) ^ n := by
    rw [← Polynomial.eval_fubini, Polynomial.eval_neg_one_fubini]
  constructor
  · simpa [fubiniPoly_one_right, hfub_neg] using
      sum_alternating_numDerangements_eval_partialDerangedBellPoly (K := ℚ) n 1
  · simpa [fubiniPoly_one_right, hfub_neg, add_comm] using
      sum_alternating_numDerangements_eval_partialDerangedBellPoly (K := ℚ) n (-1)

/-- Extracting the leading `[X^k]` coefficient from the `n = k` alternating derangement polynomial
identity recovers the alternating binomial convolution of derangement numbers. -/
theorem sum_alternating_choose_numDerangements_from_pdb (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ r * (k.choose r : ℤ) * (numDerangements r : ℤ) *
          (numDerangements (k - r) : ℤ) =
      if Even k then (k.factorial : ℤ) else 0 := by
  have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff k)
    (two_mul_sum_alternating_numDerangements_partialDerangedBellPoly ℤ k)
  have hlhs :
      (2 * ∑ r ∈ Finset.range (k + 1),
          Polynomial.C ((-1 : ℤ) ^ r * (numDerangements r : ℤ)) *
            partialDerangedBellPoly ℤ k r).coeff k =
        2 * ∑ r ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ r * (k.choose r : ℤ) * (numDerangements r : ℤ) *
            (numDerangements (k - r) : ℤ) := by
    change (Polynomial.C (2 : ℤ) * ∑ r ∈ Finset.range (k + 1),
        Polynomial.C ((-1 : ℤ) ^ r * (numDerangements r : ℤ)) *
          partialDerangedBellPoly ℤ k r).coeff k = _
    rw [coeff_C_mul, finsetSum_coeff]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coeff_C_mul, coeff_partialDerangedBellPoly, Nat.stirlingSecond_self, Nat.cast_one, one_mul,
      Nat.rencontreNumber_eq_choose_mul_numDerangements, Nat.cast_mul]
    ring
  have hrhs :
      (Polynomial.fubini ℤ k + (Polynomial.fubini ℤ k).comp (-Polynomial.X)).coeff k =
        2 * (if Even k then (k.factorial : ℤ) else 0) := by
    have hcomp :
        (Polynomial.fubini ℤ k).comp (-Polynomial.X) =
          ∑ j ∈ Finset.range (k + 1),
            Polynomial.C (((j.factorial : ℤ) * (k.stirlingSecond j : ℤ)) * (-1 : ℤ) ^ j) *
              Polynomial.X ^ j := by
      rw [Polynomial.fubini_def, sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comp, C_comp, X_pow_comp, neg_pow]
      have hc1 : (-1 : Polynomial ℤ) ^ j = Polynomial.C ((-1 : ℤ) ^ j) := by simp
      rw [hc1, ← mul_assoc, ← Polynomial.C_mul]
    rw [coeff_add, Polynomial.coeff_fubini, hcomp, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_self, ↓reduceIte, Nat.stirlingSecond_self, Nat.cast_one,
      mul_one]
    split_ifs with hev
    · rw [hev.neg_one_pow]
      ring
    · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]
      ring
  rw [hlhs, hrhs] at hc
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hc

/-- Summing the adjacent Touchard difference identity over `0 ≤ r ≤ n` yields the binomial
Touchard convolution on the right-hand side. -/
theorem sum_partialDerangedBellPoly_sub_sum_succ_mul {R : Type*} [CommRing R] (n : ℕ) (y : R) :
    (∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly R n r).eval y) -
        (∑ r ∈ Finset.range (n + 1),
          ((r + 1 : ℕ) : R) * (partialDerangedBellPoly R n (r + 1)).eval y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (Polynomial.touchardPoly R (n - k)).eval (-y) *
          (Polynomial.touchardPoly R k).eval y := by
  rw [← Finset.sum_sub_distrib]
  calc
    ∑ r ∈ Finset.range (n + 1),
        ((partialDerangedBellPoly R n r).eval y -
          ((r + 1 : ℕ) : R) * (partialDerangedBellPoly R n (r + 1)).eval y) =
        ∑ r ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * (Polynomial.touchardPoly R (n - k)).eval (-y) *
              ((k.stirlingSecond r : R) * y ^ r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [eval_partialDerangedBellPoly_sub_succ_mul, Finset.mul_sum]
        have hsub :
            (∑ k ∈ Finset.Icc r n,
                y ^ r * ((n.choose k : R) * (k.stirlingSecond r : R) *
                  (Polynomial.touchardPoly R (n - k)).eval (-y))) =
              ∑ k ∈ Finset.range (n + 1),
                y ^ r * ((n.choose k : R) * (k.stirlingSecond r : R) *
                  (Polynomial.touchardPoly R (n - k)).eval (-y)) := by
          refine Finset.sum_subset
            (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
            fun k hk hnot ↦ ?_
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc, not_and_or] at hnot
          rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : k < r),
            Nat.cast_zero, mul_zero, zero_mul, mul_zero]
        rw [hsub]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (Polynomial.touchardPoly R (n - k)).eval (-y) *
            (Polynomial.touchardPoly R k).eval y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Polynomial.eval_touchardPoly]
        symm
        refine Finset.sum_subset
          (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
          fun r _ hnot ↦ ?_
        rw [Finset.mem_range, not_lt] at hnot
        rw [Nat.stirlingSecond_eq_zero_of_lt hnot, Nat.cast_zero, zero_mul]

/-- For every positive integer `n`, the first-moment fixed-block sum
$\sum_{r=1}^n r \tilde{w}_{n, r}(y)$ equals the Fubini polynomial `w_n(y)` over any commutative
ring `R`. -/
theorem sum_mul_partialDerangedBellPoly_eq_fubini {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (y : R) :
    ∑ r ∈ Finset.Icc 1 n, (r : R) * (partialDerangedBellPoly R n r).eval y =
      (Polynomial.fubini R n).eval y := by
  have hdiff := sum_partialDerangedBellPoly_sub_sum_succ_mul n y
  rw [sum_eval_partialDerangedBellPoly, Polynomial.sum_choose_eval_touchardPoly_neg_mul,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), sub_eq_zero] at hdiff
  have hshift :
      ∑ r ∈ Finset.range (n + 1),
          ((r + 1 : ℕ) : R) * (partialDerangedBellPoly R n (r + 1)).eval y =
        ∑ r ∈ Finset.Icc 1 n, (r : R) * (partialDerangedBellPoly R n r).eval y := by
    rw [Finset.sum_range_succ, partialDerangedBellPoly_eq_zero_of_lt (Nat.lt_succ_self n),
      eval_zero, mul_zero, add_zero]
    refine Finset.sum_bij (fun r _ ↦ r + 1)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩)
      (fun a _ b _ hab ↦ by omega)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hb; omega),
        by rw [Finset.mem_Icc] at hb; omega⟩)
      fun _ _ ↦ rfl
  rw [← hshift, ← hdiff]

/-- Polynomial first-moment Fubini identity $\sum_{r=1}^n r \tilde{w}_{n, r}(X) = w_n(X)$ for
`1 ≤ n` over any commutative ring `R`. -/
theorem sum_mul_partialDerangedBellPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Icc 1 n, Polynomial.C (r : R) * partialDerangedBellPoly R n r =
      Polynomial.fubini R n := by
  have hX := sum_mul_partialDerangedBellPoly_eq_fubini (R := Polynomial R) hn Polynomial.X
  have hpdb : ∀ r : ℕ, (partialDerangedBellPoly (Polynomial R) n r).eval Polynomial.X =
      partialDerangedBellPoly R n r := fun r ↦ by
    rw [← map_partialDerangedBellPoly Polynomial.C n r, eval_X_map_C]
  have hfub : (Polynomial.fubini (Polynomial R) n).eval Polynomial.X = Polynomial.fubini R n := by
    rw [← Polynomial.map_fubini Polynomial.C n, eval_X_map_C]
  have hcast : ∀ r : ℕ, (r : Polynomial R) = Polynomial.C (r : R) := fun r ↦ by simp
  simpa only [hpdb, hfub, hcast] using hX

/-- Sharpness of `1 ≤ n` in `sum_mul_partialDerangedBellPoly_eq_fubini`: at `n = 0`, the empty sum
over `Finset.Icc 1 0` is `0` while `(Polynomial.fubini ℤ 0).eval y = 1`. -/
theorem sum_mul_partialDerangedBellPoly_zero_ne_fubini (y : ℤ) :
    (∑ r ∈ Finset.Icc (1 : ℕ) 0, (r : ℤ) * (partialDerangedBellPoly ℤ 0 r).eval y) ≠
      (Polynomial.fubini ℤ 0).eval y := by
  simp

/-! ### Higher-order Nörlund Bernoulli convolutions and Stirling corollaries -/

private noncomputable def expSubOneDivX (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹)

private lemma coeff_expSubOneDivX (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (expSubOneDivX R) = algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) :=
  PowerSeries.coeff_mk _ _

private lemma constantCoeff_expSubOneDivX (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (expSubOneDivX R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expSubOneDivX]
  simp

private lemma isUnit_expSubOneDivX (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsUnit (expSubOneDivX R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_expSubOneDivX]
  exact isUnit_one

private lemma X_mul_expSubOneDivX (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.X * expSubOneDivX R = PowerSeries.exp R - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [← pow_one (PowerSeries.X : PowerSeries R), PowerSeries.coeff_X_pow_mul,
      coeff_expSubOneDivX, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
    simp

private lemma map_expSubOneDivX (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.map (algebraMap ℚ R) (expSubOneDivX ℚ) = expSubOneDivX R := by
  ext n
  rw [PowerSeries.coeff_map, coeff_expSubOneDivX, coeff_expSubOneDivX]
  rfl

private noncomputable def invExpSubOneDivX (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  ((isUnit_expSubOneDivX R).unit⁻¹ : (PowerSeries R)ˣ)

private lemma map_invExpSubOneDivX (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.map (algebraMap ℚ R) (invExpSubOneDivX ℚ) = invExpSubOneDivX R := by
  have h1 : invExpSubOneDivX ℚ * expSubOneDivX ℚ = 1 := by
    change ((isUnit_expSubOneDivX ℚ).unit⁻¹ : (PowerSeries ℚ)ˣ).val *
      (isUnit_expSubOneDivX ℚ).unit.val = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : expSubOneDivX R * invExpSubOneDivX R = 1 := by
    change (isUnit_expSubOneDivX R).unit.val *
      ((isUnit_expSubOneDivX R).unit⁻¹ : (PowerSeries R)ˣ).val = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmap : PowerSeries.map (algebraMap ℚ R) (invExpSubOneDivX ℚ) * expSubOneDivX R = 1 := by
    rw [← map_expSubOneDivX R, ← map_mul, h1, map_one]
  calc PowerSeries.map (algebraMap ℚ R) (invExpSubOneDivX ℚ)
      = PowerSeries.map (algebraMap ℚ R) (invExpSubOneDivX ℚ) *
          (expSubOneDivX R * invExpSubOneDivX R) := by rw [h2, mul_one]
    _ = (PowerSeries.map (algebraMap ℚ R) (invExpSubOneDivX ℚ) * expSubOneDivX R) *
          invExpSubOneDivX R := by rw [mul_assoc]
    _ = invExpSubOneDivX R := by rw [hmap, one_mul]

/-- Formal exponential generating series `(X / (e^X - 1))^r` of Nörlund's higher-order
Bernoulli numbers `B_n^{(r)}`. -/
noncomputable def higherOrderBernoulliSeries (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    PowerSeries R :=
  invExpSubOneDivX R ^ r

/-- Nörlund's higher-order Bernoulli number `B_n^{(r)}`, defined as the coefficient of `X^n / n!`
in `(X / (e^X - 1))^r`. -/
noncomputable def higherOrderBernoulli (r n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (higherOrderBernoulliSeries ℚ r)

private lemma coeff_higherOrderBernoulliSeries (R : Type*) [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    PowerSeries.coeff n (higherOrderBernoulliSeries R r) =
      algebraMap ℚ R (higherOrderBernoulli r n / (n.factorial : ℚ)) := by
  have hmap : PowerSeries.map (algebraMap ℚ R) (higherOrderBernoulliSeries ℚ r) =
      higherOrderBernoulliSeries R r := by
    rw [higherOrderBernoulliSeries, higherOrderBernoulliSeries, map_pow, map_invExpSubOneDivX]
  rw [← hmap, PowerSeries.coeff_map, higherOrderBernoulli]
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [mul_div_cancel_left₀ _ hfn]

private lemma higherOrderBernoulliSeries_mul_exp_sub_one_pow
    (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    higherOrderBernoulliSeries R r * (PowerSeries.exp R - 1) ^ r = PowerSeries.X ^ r := by
  have h1 : invExpSubOneDivX R * expSubOneDivX R = 1 := by
    change ((isUnit_expSubOneDivX R).unit⁻¹ : (PowerSeries R)ˣ).val *
      (isUnit_expSubOneDivX R).unit.val = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [higherOrderBernoulliSeries, ← X_mul_expSubOneDivX, mul_pow]
  calc invExpSubOneDivX R ^ r * (PowerSeries.X ^ r * expSubOneDivX R ^ r)
      = (invExpSubOneDivX R * expSubOneDivX R) ^ r * PowerSeries.X ^ r := by
          rw [mul_pow]; ring
    _ = PowerSeries.X ^ r := by rw [h1, one_pow, one_mul]

private lemma higherOrderBernoulli_one_left (n : ℕ) :
    higherOrderBernoulli 1 n = bernoulli n := by
  let B : PowerSeries ℚ := PowerSeries.mk fun k ↦ bernoulli k / (k.factorial : ℚ)
  have hmul : B * expSubOneDivX ℚ = 1 := by
    ext m
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l ↦
        PowerSeries.coeff k B * PowerSeries.coeff l (expSubOneDivX ℚ),
      PowerSeries.coeff_one]
    have hsum :
        (∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff k B * PowerSeries.coeff (m - k) (expSubOneDivX ℚ)) =
          ((m + 1).factorial : ℚ)⁻¹ *
            ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℚ) * bernoulli k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m - k + 1 = m + 1 - k := by omega
      simp only [B, PowerSeries.coeff_mk, coeff_expSubOneDivX, Algebra.algebraMap_self,
        RingHom.id_apply]
      rw [hsub]
      have hch := inv_factorial_mul_inv_factorial (n := m + 1) (k := k) (by omega)
      calc (bernoulli k / (k.factorial : ℚ)) * (((m + 1 - k).factorial : ℚ)⁻¹)
          = ((k.factorial : ℚ)⁻¹ * ((m + 1 - k).factorial : ℚ)⁻¹) * bernoulli k := by
              rw [div_eq_mul_inv]; ring
        _ = ((m + 1).factorial : ℚ)⁻¹ * (((m + 1).choose k : ℚ) * bernoulli k) := by
              rw [hch]; ring
    rw [hsum, _root_.sum_bernoulli (m + 1)]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [hm]
  have hB : B = higherOrderBernoulliSeries ℚ 1 := by
    have h1 : expSubOneDivX ℚ * invExpSubOneDivX ℚ = 1 := by
      change (isUnit_expSubOneDivX ℚ).unit.val *
        ((isUnit_expSubOneDivX ℚ).unit⁻¹ : (PowerSeries ℚ)ˣ).val = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [higherOrderBernoulliSeries, pow_one]
    calc B = B * (expSubOneDivX ℚ * invExpSubOneDivX ℚ) := by rw [h1, mul_one]
      _ = (B * expSubOneDivX ℚ) * invExpSubOneDivX ℚ := by rw [mul_assoc]
      _ = invExpSubOneDivX ℚ := by rw [hmul, one_mul]
  rw [higherOrderBernoulli, ← hB]
  simp only [B, PowerSeries.coeff_mk]
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [mul_div_cancel₀ _ hfn]

/-- Formal generating-series product identity coupling `higherOrderBernoulliSeries R r` with
`partialDerangedBellPolySeries R (m + r) y` over any commutative $\mathbb{Q}$-algebra `R`. -/
theorem choose_smul_higherOrderSeries_mul_partialDerangedBellPolySeries
    (R : Type*) [CommRing R] [Algebra ℚ R] (m r : ℕ) (y : R) :
    (((m + r).choose m : ℕ) : R) •
        (higherOrderBernoulliSeries R r * partialDerangedBellPolySeries R (m + r) y) =
      algebraMap ℚ R (1 / (r.factorial : ℚ)) •
        (y ^ r • (PowerSeries.X ^ r * partialDerangedBellPolySeries R m y)) := by
  calc
    (((m + r).choose m : ℕ) : R) •
        (higherOrderBernoulliSeries R r * partialDerangedBellPolySeries R (m + r) y) =
        higherOrderBernoulliSeries R r *
          ((((m + r).choose m : ℕ) : R) • partialDerangedBellPolySeries R (m + r) y) := by
        rw [mul_smul_comm]
    _ = y ^ r •
          ((higherOrderBernoulliSeries R r * PowerSeries.stirlingSecondPow R r) *
            partialDerangedBellPolySeries R m y) := by
        rw [choose_smul_partialDerangedBellPolySeries, mul_smul_comm, mul_assoc]
    _ = algebraMap ℚ R (1 / (r.factorial : ℚ)) •
          (y ^ r • (PowerSeries.X ^ r * partialDerangedBellPolySeries R m y)) := by
        rw [PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow, mul_smul_comm,
          higherOrderBernoulliSeries_mul_exp_sub_one_pow, smul_mul_assoc, smul_comm]

/-- Cleared-binomial higher-order Nörlund Bernoulli convolution with `r`-partial deranged Bell
polynomials over any commutative $\mathbb{Q}$-algebra `R`. -/
theorem choose_mul_sum_choose_higherOrder_partialDerangedBellPoly
    (R : Type*) [CommRing R] [Algebra ℚ R] (n m r : ℕ) (y : R) :
    (((m + r).choose m : ℕ) : R) *
        ∑ k ∈ Finset.Icc m n,
          (((n + r).choose (k + r) : ℕ) : R) * algebraMap ℚ R (higherOrderBernoulli r (n - k)) *
            (partialDerangedBellPoly R (k + r) (m + r)).eval y =
      (((n + r).choose r : ℕ) : R) * y ^ r * (partialDerangedBellPoly R n m).eval y := by
  have hser := congr_arg
    (fun F ↦ algebraMap ℚ R ((n + r).factorial : ℚ) * PowerSeries.coeff (n + r) F)
    (choose_smul_higherOrderSeries_mul_partialDerangedBellPolySeries R m r y)
  have hfnr : ((n + r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n + r).factorial_ne_zero
  have hfr : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hrhs :
      algebraMap ℚ R ((n + r).factorial : ℚ) *
          PowerSeries.coeff (n + r)
            (algebraMap ℚ R (1 / (r.factorial : ℚ)) •
              (y ^ r • (PowerSeries.X ^ r * partialDerangedBellPolySeries R m y))) =
        (((n + r).choose r : ℕ) : R) * y ^ r * (partialDerangedBellPoly R n m).eval y := by
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul,
      coeff_partialDerangedBellPolySeries, smul_eq_mul, smul_eq_mul]
    have hch : ((n + r).factorial : ℚ) * (1 / (r.factorial : ℚ)) * ((n.factorial : ℚ)⁻¹) =
        ((n + r).choose r : ℚ) := by
      have hnat : ((n + r).choose r : ℚ) * (r.factorial : ℚ) * (n.factorial : ℚ) =
          ((n + r).factorial : ℚ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r n)
        rw [Nat.add_sub_cancel] at h
        exact_mod_cast h
      field_simp [hfr, hfn]
      linarith
    have hchR := congr_arg (algebraMap ℚ R) hch
    rw [map_mul, map_mul, map_natCast (algebraMap ℚ R) ((n + r).choose r)] at hchR
    calc
      algebraMap ℚ R ((n + r).factorial : ℚ) *
          (algebraMap ℚ R (1 / (r.factorial : ℚ)) *
            (y ^ r * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
              (partialDerangedBellPoly R n m).eval y))) =
          (algebraMap ℚ R ((n + r).factorial : ℚ) * algebraMap ℚ R (1 / (r.factorial : ℚ)) *
            algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
            y ^ r * (partialDerangedBellPoly R n m).eval y := by ring
      _ = (((n + r).choose r : ℕ) : R) * y ^ r * (partialDerangedBellPoly R n m).eval y := by
          rw [hchR]
  have hB : ∀ i, PowerSeries.coeff i (higherOrderBernoulliSeries R r) =
      algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * algebraMap ℚ R (higherOrderBernoulli r i) := by
    intro i
    rw [coeff_higherOrderBernoulliSeries, div_eq_inv_mul, map_mul]
  have hlhs :
      algebraMap ℚ R ((n + r).factorial : ℚ) *
          PowerSeries.coeff (n + r)
            ((((m + r).choose m : ℕ) : R) •
              (higherOrderBernoulliSeries R r * partialDerangedBellPolySeries R (m + r) y)) =
        (((m + r).choose m : ℕ) : R) *
          ∑ k ∈ Finset.Icc m n,
            (((n + r).choose (k + r) : ℕ) : R) *
              algebraMap ℚ R (higherOrderBernoulli r (n - k)) *
              (partialDerangedBellPoly R (k + r) (m + r)).eval y := by
    rw [PowerSeries.coeff_smul, smul_eq_mul,
      coeff_egf_mul _ _ _ _ hB (coeff_partialDerangedBellPolySeries R (m + r) y)]
    have hcancel :
        algebraMap ℚ R ((n + r).factorial : ℚ) *
          algebraMap ℚ R (((n + r).factorial : ℚ)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hfnr, map_one]
    have hmul : ∀ S : R,
        algebraMap ℚ R ((n + r).factorial : ℚ) *
            ((((m + r).choose m : ℕ) : R) * (algebraMap ℚ R (((n + r).factorial : ℚ)⁻¹) * S)) =
          (((m + r).choose m : ℕ) : R) * S := fun S ↦ by
      linear_combination ((((m + r).choose m : ℕ) : R) * S) * hcancel
    rw [hmul]
    congr 1
    rcases lt_or_ge n m with hnm | hmn
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [partialDerangedBellPoly_eq_zero_of_lt (by omega : n + r - i < m + r), eval_zero, mul_zero]
    · have htrim :
          ∑ i ∈ Finset.range (n + r + 1),
              (((n + r).choose i : ℕ) : R) * algebraMap ℚ R (higherOrderBernoulli r i) *
                (partialDerangedBellPoly R (n + r - i) (m + r)).eval y =
            ∑ i ∈ Finset.range (n - m + 1),
              (((n + r).choose i : ℕ) : R) * algebraMap ℚ R (higherOrderBernoulli r i) *
                (partialDerangedBellPoly R (n + r - i) (m + r)).eval y := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot ↦ ?_
        rw [Finset.mem_range] at hi
        rw [Finset.mem_range, not_lt] at hnot
        rw [partialDerangedBellPoly_eq_zero_of_lt (by omega : n + r - i < m + r),
          eval_zero, mul_zero]
      rw [htrim]
      symm
      refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨n - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hsub : n + r - (n - k) = k + r := by omega
        have hch : (n + r).choose (n - k) = (n + r).choose (k + r) := by
          have h := Nat.choose_symm (by omega : k + r ≤ n + r)
          have h2 : n + r - (k + r) = n - k := Nat.add_sub_add_right n r k
          rwa [h2] at h
        rw [hsub, hch]
  rw [← hlhs, hser, hrhs]

/-- Binomial convolution of higher-order Nörlund Bernoulli numbers `B_{n - k}^{(r)}` against
`\tilde{w}_{k + r, m + r}(y)` over any characteristic-zero field `K`. -/
theorem sum_choose_higherOrder_partialDerangedBellPoly {K : Type*} [Field K] [CharZero K]
    (n m r : ℕ) (y : K) :
    ∑ k ∈ Finset.Icc m n,
        (((n + r).choose (k + r) : ℕ) : K) * algebraMap ℚ K (higherOrderBernoulli r (n - k)) *
          (partialDerangedBellPoly K (k + r) (m + r)).eval y =
      (((n + r).choose r : ℕ) : K) / (((m + r).choose m : ℕ) : K) * y ^ r *
        (partialDerangedBellPoly K n m).eval y := by
  have hpos : (((m + r).choose m : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m r)).ne'
  have hmul := choose_mul_sum_choose_higherOrder_partialDerangedBellPoly K n m r y
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hpos, mul_comm]
  simpa only [mul_assoc] using hmul

/-- Rational specialization of the higher-order Nörlund Bernoulli convolution with
`\tilde{w}_{k + r, m + r}(y)`. -/
theorem sum_choose_higherOrder_partialDerangedBellPoly_rat (n m r : ℕ) (y : ℚ) :
    ∑ k ∈ Finset.Icc m n,
        (((n + r).choose (k + r) : ℕ) : ℚ) * higherOrderBernoulli r (n - k) *
          (partialDerangedBellPoly ℚ (k + r) (m + r)).eval y =
      (((n + r).choose r : ℕ) : ℚ) / (((m + r).choose m : ℕ) : ℚ) * y ^ r *
        (partialDerangedBellPoly ℚ n m).eval y := by
  simpa using sum_choose_higherOrder_partialDerangedBellPoly (K := ℚ) n m r y

/-- Classical `r = 1` Bernoulli convolution with `m`-partial deranged Bell polynomials for
`1 ≤ m` and `m ≤ n`. -/
theorem sum_choose_bernoulli_partialDerangedBellPoly {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (y : ℚ) :
    ∑ k ∈ Finset.Icc m n,
        (n.choose k : ℚ) * bernoulli (n - k) * (partialDerangedBellPoly ℚ k m).eval y =
      (n : ℚ) / (m : ℚ) * y * (partialDerangedBellPoly ℚ (n - 1) (m - 1)).eval y := by
  have h1 := sum_choose_higherOrder_partialDerangedBellPoly_rat (n - 1) (m - 1) 1 y
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (le_trans hm hmn)
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hmc : m.choose (m - 1) = m := by
    rw [← Nat.choose_symm (Nat.sub_le m 1), Nat.sub_sub_self hm, Nat.choose_one_right]
  rw [hn1, hm1, Nat.choose_one_right, hmc, pow_one] at h1
  rw [← h1]
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro a ha b hb hab
    rw [Finset.mem_Icc] at ha hb
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (le_trans hm hk.1)
    have hsub : n - 1 - (k - 1) = n - k := by omega
    rw [hk1, hsub, higherOrderBernoulli_one_left]

private lemma sum_choose_higherOrder_partialDerangedBellPoly_poly_rat (n m r : ℕ) :
    ∑ k ∈ Finset.Icc m n,
        Polynomial.C ((((n + r).choose (k + r) : ℕ) : ℚ) * higherOrderBernoulli r (n - k)) *
          partialDerangedBellPoly ℚ (k + r) (m + r) =
      Polynomial.C ((((n + r).choose r : ℕ) : ℚ) / (((m + r).choose m : ℕ) : ℚ)) *
        (Polynomial.X ^ r * partialDerangedBellPoly ℚ n m) := by
  apply Polynomial.funext
  intro y
  rw [eval_sum_poly_local, eval_mul, eval_C, eval_mul, eval_X_pow, ← mul_assoc,
    ← sum_choose_higherOrder_partialDerangedBellPoly_rat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C]

/-- Extracting `[X^(j + r)]` from the higher-order Bernoulli polynomial convolution yields the
general Stirling–rencontre–Bernoulli identity. -/
theorem sum_choose_stirlingSecond_rencontre_higherOrder (n j m r : ℕ) :
    ∑ k ∈ Finset.Icc m n,
        (((n + r).choose (k + r) : ℕ) : ℚ) * (((k + r).stirlingSecond (j + r) : ℕ) : ℚ) *
          (Nat.rencontreNumber (j + r) (m + r) : ℚ) * higherOrderBernoulli r (n - k) =
      (((n + r).choose r : ℕ) : ℚ) / (((m + r).choose m : ℕ) : ℚ) *
        (n.stirlingSecond j : ℚ) * (Nat.rencontreNumber j m : ℚ) := by
  have hc := congr_arg (fun p : Polynomial ℚ ↦ p.coeff (j + r))
    (sum_choose_higherOrder_partialDerangedBellPoly_poly_rat n m r)
  rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow_mul, coeff_partialDerangedBellPoly] at hc
  calc
    ∑ k ∈ Finset.Icc m n,
        (((n + r).choose (k + r) : ℕ) : ℚ) * (((k + r).stirlingSecond (j + r) : ℕ) : ℚ) *
          (Nat.rencontreNumber (j + r) (m + r) : ℚ) * higherOrderBernoulli r (n - k) =
        ∑ k ∈ Finset.Icc m n,
          (Polynomial.C ((((n + r).choose (k + r) : ℕ) : ℚ) * higherOrderBernoulli r (n - k)) *
            partialDerangedBellPoly ℚ (k + r) (m + r)).coeff (j + r) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [coeff_C_mul, coeff_partialDerangedBellPoly]
        ring
    _ = (((n + r).choose r : ℕ) : ℚ) / (((m + r).choose m : ℕ) : ℚ) *
          (n.stirlingSecond j : ℚ) * (Nat.rencontreNumber j m : ℚ) := by
        rw [hc]
        ring

/-- Setting `m = j` in `sum_choose_stirlingSecond_rencontre_higherOrder` (where `d_{j + r, j + r} =
d_{j, j} = 1`) yields Nörlund's Stirling–Bernoulli convolution from the partial deranged Bell
polynomial identity. -/
theorem sum_choose_stirlingSecond_higherOrder_from_pdb (n j r : ℕ) :
    ∑ k ∈ Finset.Icc j n,
        (((n + r).choose (k + r) : ℕ) : ℚ) * (((k + r).stirlingSecond (j + r) : ℕ) : ℚ) *
          higherOrderBernoulli r (n - k) =
      (((n + r).choose r : ℕ) : ℚ) / (((j + r).choose r : ℕ) : ℚ) * (n.stirlingSecond j : ℚ) := by
  have hj := sum_choose_stirlingSecond_rencontre_higherOrder n j j r
  have hsymm : (j + r).choose j = (j + r).choose r := Nat.choose_symm_add
  simpa only [Nat.rencontreNumber_self, Nat.cast_one, mul_one, hsymm] using hj

/-- Classical `r = 1` Stirling–Bernoulli convolution deduced by specializing
`sum_choose_stirlingSecond_higherOrder_from_pdb` at `r = 1`. -/
theorem sum_choose_stirlingSecond_bernoulli_from_pdb (n j : ℕ) :
    ∑ k ∈ Finset.Icc j n,
        (((n + 1).choose (k + 1) : ℕ) : ℚ) * (((k + 1).stirlingSecond (j + 1) : ℕ) : ℚ) *
          bernoulli (n - k) =
      ((n + 1 : ℕ) : ℚ) / ((j + 1 : ℕ) : ℚ) * (n.stirlingSecond j : ℚ) := by
  simpa only [higherOrderBernoulli_one_left, Nat.choose_one_right] using
    sum_choose_stirlingSecond_higherOrder_from_pdb n j 1

end Papers.arxiv_2507_21643
