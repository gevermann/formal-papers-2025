module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishnu Paudel, James A. Sellers, Haiyang
   Wang, "Extending recent work of Nath, Saikia, and Sarma on $k$-tuple $\ell$-regular
   partitions", arXiv:2503.12583, https://arxiv.org/abs/2503.12583. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12583.QSeriesLemmas

import Mathlib.Data.Nat.PadicValNat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Congruence Families for $3$-Tuple $2$-Regular Partitions $T_2(n)$

This module formalizes the main arithmetic congruences for $T_2(n) = T_{2,3}(n)$:

1. **Modulo-$8$ generating-function congruences**:
   `triRegularSeries_two_mod_eight` ($\sum T_2(n) q^n \equiv (f_1^5/f_2^2) f_2 \pmod 8$) and
   `triRegularSeries_two_rescale_neg_one_mod_eight`
   ($\sum T_2(n) (-q)^n \equiv f_1^3 f_2^2 / f_4 \pmod 8$), together with their quadratic-form
   consequences `not_eight_dvd_triRegularCount_two_imp_twentyFour_mul_add_three` and
   `not_eight_dvd_triRegularCount_two_imp_eight_mul_add_one`.
2. **Binary quadratic form $p$-adic valuation parity**:
   `even_padicValNat_sq_add_sq` for $p \equiv 3 \pmod 4$ and
   `even_padicValNat_sq_add_two_mul_sq` for $p \equiv 5, 7 \pmod 8$.
3. **Infinite congruence families modulo $8$ and $24$**:
   `triRegularCount_two_mod_eight` and `triRegularCount_two_mod_twentyfour` for primes
   $p \equiv 3, 5, 7 \pmod 8$.
4. **Nath–Saikia–Sarma congruences and conjecture confirmation**:
   `triRegularCount_two_nss_four`, `triRegularCount_two_nss_seven`,
   `triRegularCount_two_nine_mul_add_four`, `triRegularCount_two_nine_mul_add_seven`,
   `triRegularCount_two_mod_twentyfour_nine_mul_add`, `triRegularCount_two_mod_six_of_dvd`,
   `triRegularCount_two_mod_twentyfour_nine_mul`, `triRegularCount_two_mod_six_of_mod_eight`,
   and `triRegularCount_two_mod_eight_sq_add`, plus joint non-vacuity and concrete witnesses.
-/

public section

namespace Papers.arxiv_2503_12583

open scoped PowerSeries

private lemma fSeries_congr (R : Type*) [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a = b) : fSeries R a ha = fSeries R b hb := by
  subst hab
  rfl

private lemma rescale_neg_one_fSeries_two (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1) (fSeries R 2 (NeZero.ne 2)) = fSeries R 2 (NeZero.ne 2) := by
  ext n
  rw [PowerSeries.coeff_rescale]
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    rw [pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow, one_mul]
  · rw [coeff_fSeries_of_not_dvd R (NeZero.ne 2) h2, mul_zero]

private lemma map_jacobiCubeSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.jacobiCubeSeries R) = PowerSeries.jacobiCubeSeries S := by
  rw [← fSeries_one_cube_eq_jacobiCubeSeries, map_pow, map_fSeries,
    fSeries_one_cube_eq_jacobiCubeSeries]

private lemma map_ramanujanPhi {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.ramanujanPhi R) = PowerSeries.ramanujanPhi S := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_ramanujanPhi, PowerSeries.coeff_ramanujanPhi]
  split_ifs
  · exact map_one φ
  · exact map_ofNat φ 2
  · exact map_zero φ

/-! ### Modulo-8 generating-function congruences -/

/-- Modulo-$8$ generating-function congruence:
$\sum_{n \ge 0} T_2(n) q^n \equiv \left(\sum_{m \in \mathbb{Z}} (6m+1) q^{m(3m+1)/2}\right) f_2
\pmod 8$. -/
theorem triRegularSeries_two_mod_eight :
    PowerSeries.map (Int.castRingHom (ZMod 8)) (triRegularSeries ℤ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 8))
        (PowerSeries.quinticThetaSeries ℤ * fSeries ℤ 2 (NeZero.ne 2)) := by
  let φ : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  have hgf := congrArg (fun f ↦ PowerSeries.map φ (f * fSeries ℤ 2 (NeZero.ne 2)))
    (triRegularSeries_mul_fSeries_cube ℤ (NeZero.ne 2))
  simp only [map_mul, map_pow, map_triRegularSeries, ← fSeries_one ℤ (h1 := one_ne_zero),
    map_fSeries] at hgf
  have hmod := fSeries_pow_prime_pow_mod (p := 2) (k := 3) (l := 1) Nat.prime_two
    (by decide) one_ne_zero
  change PowerSeries.map φ (fSeries ℤ 1 one_ne_zero ^ 8) =
    PowerSeries.map φ (fSeries ℤ (1 * 2) (mul_ne_zero one_ne_zero (NeZero.ne 2)) ^ 4) at hmod
  simp only [map_pow, map_fSeries] at hmod
  rw [fSeries_congr (ZMod 8) (mul_ne_zero one_ne_zero (NeZero.ne 2)) (NeZero.ne 2) (one_mul 2)]
    at hmod
  have hf5 := congrArg (PowerSeries.map φ)
    (fSeries_one_pow_five_eq_fSeries_two_sq_mul_quintic ℤ)
  simp only [map_mul, map_pow, map_fSeries, PowerSeries.map_quinticThetaSeries] at hf5
  have hrhs :
      fSeries (ZMod 8) 2 (NeZero.ne 2) ^ 3 * fSeries (ZMod 8) 2 (NeZero.ne 2) =
        (PowerSeries.quinticThetaSeries (ZMod 8) * fSeries (ZMod 8) 2 (NeZero.ne 2)) *
          (fSeries (ZMod 8) 1 one_ne_zero ^ 3 * fSeries (ZMod 8) 2 (NeZero.ne 2)) := by
    calc fSeries (ZMod 8) 2 (NeZero.ne 2) ^ 3 * fSeries (ZMod 8) 2 (NeZero.ne 2)
        = fSeries (ZMod 8) 2 (NeZero.ne 2) ^ 4 := by ring
      _ = fSeries (ZMod 8) 1 one_ne_zero ^ 8 := hmod.symm
      _ = fSeries (ZMod 8) 1 one_ne_zero ^ 3 * fSeries (ZMod 8) 1 one_ne_zero ^ 5 := by ring
      _ = fSeries (ZMod 8) 1 one_ne_zero ^ 3 *
            (fSeries (ZMod 8) 2 (NeZero.ne 2) ^ 2 * PowerSeries.quinticThetaSeries (ZMod 8)) := by
          rw [hf5]
      _ = (PowerSeries.quinticThetaSeries (ZMod 8) * fSeries (ZMod 8) 2 (NeZero.ne 2)) *
            (fSeries (ZMod 8) 1 one_ne_zero ^ 3 * fSeries (ZMod 8) 2 (NeZero.ne 2)) := by ring
  rw [mul_assoc, hrhs] at hgf
  have hunit : IsUnit (fSeries (ZMod 8) 1 one_ne_zero ^ 3 * fSeries (ZMod 8) 2 (NeZero.ne 2)) :=
    ((isUnit_fSeries (ZMod 8) 1 one_ne_zero).pow 3).mul (isUnit_fSeries (ZMod 8) 2 (NeZero.ne 2))
  have hres := hunit.mul_right_cancel hgf
  simpa only [map_mul, map_triRegularSeries, PowerSeries.map_quinticThetaSeries,
    map_fSeries] using hres

/-- If $8 \nmid T_2(l)$, then $24l + 3 = (6m+1)^2 + 2(6k-1)^2$ for some $m, k \in \mathbb{Z}$. -/
theorem not_eight_dvd_triRegularCount_two_imp_twentyFour_mul_add_three {l : ℕ}
    (hl : ¬ 8 ∣ triRegularCount 2 l) :
    ∃ m k : ℤ, (24 * l + 3 : ℤ) = (6 * m + 1) ^ 2 + 2 * (6 * k - 1) ^ 2 := by
  have hcoeff := congrArg (PowerSeries.coeff l) triRegularSeries_two_mod_eight
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_triRegularSeries] at hcoeff
  have hne8 : ((triRegularCount 2 l : ℤ) : ZMod 8) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hl
  have hne_rhs :
      PowerSeries.coeff l (PowerSeries.quinticThetaSeries ℤ * fSeries ℤ 2 (NeZero.ne 2)) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcoeff
    exact hne8 hcoeff
  rw [PowerSeries.coeff_mul] at hne_rhs
  obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_rhs
  rw [Finset.mem_antidiagonal] at hab
  have ha0 : PowerSeries.coeff a (PowerSeries.quinticThetaSeries ℤ) ≠ 0 :=
    left_ne_zero_of_mul hterm
  have hb0 : PowerSeries.coeff b (fSeries ℤ 2 (NeZero.ne 2)) ≠ 0 := right_ne_zero_of_mul hterm
  have ha_pent : a ∈ Set.range pentagonal := by
    by_contra hnot
    exact ha0 (PowerSeries.coeff_quinticThetaSeries_eq_zero ℤ hnot)
  obtain ⟨c, hc⟩ := ha_pent
  have hb_even : 2 ∣ b := by
    by_contra hnot
    exact hb0 (coeff_fSeries_of_not_dvd ℤ (NeZero.ne 2) hnot)
  obtain ⟨r, hr⟩ := hb_even
  have hr0 : PowerSeries.coeff r (PowerSeries.pentagonalSeries ℤ) ≠ 0 := by
    rw [hr, coeff_fSeries_mul] at hb0
    exact hb0
  have hr_pent : r ∈ Set.range pentagonal := by
    by_contra hnot
    exact hr0 (PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnot)
  obtain ⟨k, hk⟩ := hr_pent
  refine ⟨-c, k, ?_⟩
  have hl_eq : (l : ℤ) = (pentagonal c : ℤ) + 2 * (pentagonal k : ℤ) := by
    have : l = pentagonal c + 2 * pentagonal k := by rw [hc, hk, ← hr, hab]
    exact_mod_cast this
  have h2c := two_mul_natCast_pentagonal c
  have h2k := two_mul_natCast_pentagonal k
  linarith

/-- Modulo-$8$ rescaled generating-function congruence:
$\sum_{n \ge 0} T_2(n) (-q)^n \equiv f_1^3 \cdot \frac{f_2^2}{f_4} \pmod 8$. -/
theorem triRegularSeries_two_rescale_neg_one_mod_eight :
    PowerSeries.map (Int.castRingHom (ZMod 8))
        (PowerSeries.rescale (-1) (triRegularSeries ℤ 2)) =
      PowerSeries.map (Int.castRingHom (ZMod 8))
        (PowerSeries.jacobiCubeSeries ℤ *
          PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ))) := by
  let φ : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  have hres := congrArg (PowerSeries.rescale (-1))
    (triRegularSeries_mul_fSeries_cube ℤ (NeZero.ne 2))
  simp only [map_mul, map_pow, ← PowerSeries.signedPentagonalSeries_def,
    rescale_neg_one_fSeries_two] at hres
  have hmul := congrArg
    (· * (fSeries ℤ 1 one_ne_zero * fSeries ℤ 4 (NeZero.ne 4)) ^ 3) hres
  have hLHS :
      PowerSeries.rescale (-1) (triRegularSeries ℤ 2) *
          PowerSeries.signedPentagonalSeries ℤ ^ 3 *
          (fSeries ℤ 1 one_ne_zero * fSeries ℤ 4 (NeZero.ne 4)) ^ 3 =
        PowerSeries.rescale (-1) (triRegularSeries ℤ 2) *
          fSeries ℤ 2 (NeZero.ne 2) ^ 8 * fSeries ℤ 2 (NeZero.ne 2) := by
    calc PowerSeries.rescale (-1) (triRegularSeries ℤ 2) *
            PowerSeries.signedPentagonalSeries ℤ ^ 3 *
            (fSeries ℤ 1 one_ne_zero * fSeries ℤ 4 (NeZero.ne 4)) ^ 3
        = PowerSeries.rescale (-1) (triRegularSeries ℤ 2) *
            (PowerSeries.signedPentagonalSeries ℤ * fSeries ℤ 1 one_ne_zero *
              fSeries ℤ 4 (NeZero.ne 4)) ^ 3 := by ring
      _ = PowerSeries.rescale (-1) (triRegularSeries ℤ 2) *
            (fSeries ℤ 2 (NeZero.ne 2) ^ 3) ^ 3 := by
          rw [signedPentagonalSeries_mul_fSeries_one_mul_fSeries_four]
      _ = PowerSeries.rescale (-1) (triRegularSeries ℤ 2) *
            fSeries ℤ 2 (NeZero.ne 2) ^ 8 * fSeries ℤ 2 (NeZero.ne 2) := by ring
  have hRHS :
      fSeries ℤ 2 (NeZero.ne 2) ^ 3 *
          (fSeries ℤ 1 one_ne_zero * fSeries ℤ 4 (NeZero.ne 4)) ^ 3 =
        (fSeries ℤ 1 one_ne_zero ^ 3 * fSeries ℤ 4 (NeZero.ne 4) ^ 3 *
            fSeries ℤ 2 (NeZero.ne 2) ^ 2) * fSeries ℤ 2 (NeZero.ne 2) := by ring
  rw [hLHS, hRHS] at hmul
  have hid := (isUnit_fSeries ℤ 2 (NeZero.ne 2)).mul_right_cancel hmul
  have hmap := congrArg (PowerSeries.map φ) hid
  have hmod := fSeries_pow_prime_pow_mod (p := 2) (k := 3) (l := 2) Nat.prime_two
    (by decide) (NeZero.ne 2)
  change PowerSeries.map φ (fSeries ℤ 2 (NeZero.ne 2) ^ 8) =
    PowerSeries.map φ (fSeries ℤ (2 * 2) (mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)) ^ 4) at hmod
  simp only [map_pow, map_fSeries] at hmod
  rw [fSeries_congr (ZMod 8) (mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)) (NeZero.ne 4) rfl] at hmod
  simp only [map_mul, map_pow, map_fSeries] at hmap
  rw [hmod, fSeries_one_cube_eq_jacobiCubeSeries,
    fSeries_two_sq_eq_expand_two_phi_mul_fSeries_four] at hmap
  have hRHS2 :
      PowerSeries.jacobiCubeSeries (ZMod 8) * fSeries (ZMod 8) 4 (NeZero.ne 4) ^ 3 *
          (PowerSeries.expand 2 (NeZero.ne 2)
              (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 8))) *
            fSeries (ZMod 8) 4 (NeZero.ne 4)) =
        (PowerSeries.jacobiCubeSeries (ZMod 8) *
          PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 8)))) *
          fSeries (ZMod 8) 4 (NeZero.ne 4) ^ 4 := by ring
  rw [hRHS2] at hmap
  have hunit4 : IsUnit (fSeries (ZMod 8) 4 (NeZero.ne 4) ^ 4) :=
    (isUnit_fSeries (ZMod 8) 4 (NeZero.ne 4)).pow 4
  have hres2 := hunit4.mul_right_cancel hmap
  refine hres2.trans ?_
  rw [map_mul, map_jacobiCubeSeries, PowerSeries.map_expand, ← PowerSeries.rescale_map,
    map_ramanujanPhi, map_neg, map_one]

/-- If $8 \nmid T_2(l)$, then $8l + 1 = (2m+1)^2 + (4k)^2$ for some $m, k \in \mathbb{N}$. -/
theorem not_eight_dvd_triRegularCount_two_imp_eight_mul_add_one {l : ℕ}
    (hl : ¬ 8 ∣ triRegularCount 2 l) :
    ∃ m k : ℕ, 8 * l + 1 = (2 * m + 1) ^ 2 + (4 * k) ^ 2 := by
  have hcoeff := congrArg (PowerSeries.coeff l) triRegularSeries_two_rescale_neg_one_mod_eight
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
    coeff_triRegularSeries] at hcoeff
  have hne8 : ((triRegularCount 2 l : ℤ) : ZMod 8) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hl
  have hne_lhs : Int.castRingHom (ZMod 8) ((-1 : ℤ) ^ l * (triRegularCount 2 l : ℤ)) ≠ 0 := by
    intro h0
    have hmul : ((-1 : ZMod 8) ^ l) * ((triRegularCount 2 l : ℤ) : ZMod 8) = 0 := by
      simpa using h0
    have hu : IsUnit ((-1 : ZMod 8) ^ l) := isUnit_one.neg.pow l
    exact hne8 (hu.mul_right_eq_zero.mp hmul)
  have hne_rhs :
      PowerSeries.coeff l
        (PowerSeries.jacobiCubeSeries ℤ *
          PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ))) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcoeff
    exact hne_lhs hcoeff
  rw [PowerSeries.coeff_mul] at hne_rhs
  obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_rhs
  rw [Finset.mem_antidiagonal] at hab
  have ha0 : PowerSeries.coeff a (PowerSeries.jacobiCubeSeries ℤ) ≠ 0 := left_ne_zero_of_mul hterm
  have hb0 :
      PowerSeries.coeff b
        (PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ))) ≠ 0 :=
    right_ne_zero_of_mul hterm
  have ha_tri : ∃ m : ℕ, m * (m + 1) / 2 = a := by
    by_contra hnot
    push Not at hnot
    exact ha0 (PowerSeries.coeff_jacobiCubeSeries_eq_zero ℤ hnot)
  obtain ⟨m, hm⟩ := ha_tri
  have hb_even : 2 ∣ b := by
    by_contra hnot
    exact hb0 (PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hnot)
  obtain ⟨r, hr⟩ := hb_even
  have hr0 : PowerSeries.coeff r (PowerSeries.ramanujanPhi ℤ) ≠ 0 := by
    rw [hr, PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale] at hb0
    exact right_ne_zero_of_mul hb0
  have hr_sq : IsSquare r := by
    by_contra hnot
    exact hr0 (PowerSeries.coeff_ramanujanPhi_eq_zero ℤ hnot)
  obtain ⟨k, hk⟩ := hr_sq
  have htri : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
  refine ⟨m, k, ?_⟩
  have hl_eq : l = m * (m + 1) / 2 + 2 * (k * k) := by rw [← hab, ← hm, hr, hk]
  calc 8 * l + 1
      = 8 * (m * (m + 1) / 2 + 2 * (k * k)) + 1 := by rw [hl_eq]
    _ = 4 * (2 * (m * (m + 1) / 2)) + 16 * (k * k) + 1 := by ring
    _ = 4 * (m * (m + 1)) + 16 * (k * k) + 1 := by rw [htri]
    _ = (2 * m + 1) ^ 2 + (4 * k) ^ 2 := by ring

/-! ### Binary quadratic form $p$-adic valuation parity -/

/-- For a prime $p \equiv 3 \pmod 4$, $\nu_p(x^2 + y^2)$ is even for all $x, y \in \mathbb{N}$. -/
theorem even_padicValNat_sq_add_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (x y : ℕ) :
    Even (padicValNat p (x ^ 2 + y ^ 2)) := by
  by_cases h0 : x ^ 2 + y ^ 2 = 0
  · rw [h0, Nat.padicValNat_def, multiplicity_zero_right]
    exact Even.zero
  · by_cases hd : p ∣ x ^ 2 + y ^ 2
    · exact Nat.eq_sq_add_sq_iff.mp ⟨x, y, rfl⟩ p
        (Nat.mem_primeFactors.mpr ⟨hp, hd, h0⟩) hp4
    · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hd]
      exact Even.zero

/-- For a prime $p \equiv 5 \text{ or } 7 \pmod 8$, $\nu_p(x^2 + 2y^2)$ is even for all
$x, y \in \mathbb{N}$. -/
theorem even_padicValNat_sq_add_two_mul_sq {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) (x y : ℕ) :
    Even (padicValNat p (x ^ 2 + 2 * y ^ 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hnsq : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  have hdvd_xy : ∀ a b : ℕ, p ∣ a ^ 2 + 2 * b ^ 2 → p ∣ a ∧ p ∣ b := by
    intro a b hdiv
    have hby : p ∣ b := by
      by_contra hnb
      have hy0 : (b : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff b p).not.mpr hnb
      have hmod0 : ((a ^ 2 + 2 * b ^ 2 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
      have hmod : (a : ZMod p) ^ 2 = -2 * (b : ZMod p) ^ 2 := by
        push_cast at hmod0
        linear_combination hmod0
      apply hnsq
      refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
      calc (-2 : ZMod p)
          = (-2 * (b : ZMod p) ^ 2) * ((b : ZMod p) ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hy0), mul_one]
        _ = (a : ZMod p) ^ 2 * ((b : ZMod p) ^ 2)⁻¹ := by rw [← hmod]
        _ = ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹) := by
            rw [← inv_pow]; ring
    have ha2 : p ∣ a ^ 2 :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hby two_ne_zero) 2)).mp hdiv
    exact ⟨hp.dvd_of_dvd_pow ha2, hby⟩
  suffices h : ∀ N x y : ℕ, x ^ 2 + 2 * y ^ 2 = N → Even (padicValNat p (x ^ 2 + 2 * y ^ 2)) from
    h (x ^ 2 + 2 * y ^ 2) x y rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro x y hN
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · rw [hN, Nat.padicValNat_def, multiplicity_zero_right]
      exact Even.zero
    · by_cases hd : p ∣ x ^ 2 + 2 * y ^ 2
      · obtain ⟨hx, hy⟩ := hdvd_xy x y hd
        obtain ⟨x', rfl⟩ := hx
        obtain ⟨y', rfl⟩ := hy
        have hfac : (p * x') ^ 2 + 2 * (p * y') ^ 2 = p ^ 2 * (x' ^ 2 + 2 * y' ^ 2) := by ring
        have hm0 : x' ^ 2 + 2 * y' ^ 2 ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at hfac
          omega
        have hlt : x' ^ 2 + 2 * y' ^ 2 < N := by
          have hp4 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
          have hpos_m : 0 < x' ^ 2 + 2 * y' ^ 2 := Nat.pos_of_ne_zero hm0
          nlinarith
        have hrec := ih (x' ^ 2 + 2 * y' ^ 2) hlt x' y' rfl
        rw [hfac, Nat.padicValNat_def, multiplicity_base_pow_mul hp.one_lt hm0 2,
          ← Nat.padicValNat_def]
        exact hrec.add even_two
      · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hd]
        exact Even.zero

/-! ### Main Theorem `\label{thm.p357mod8}` -/

/-- Exactness helper: for any odd natural number $p$ and $\alpha \in \mathbb{N}$,
$8 \mid p^{2\alpha+2} - 1$. -/
theorem eight_dvd_pow_even_sub_one {p : ℕ} (hp : Odd p) (α : ℕ) :
    8 ∣ p ^ (2 * α + 2) - 1 := by
  have hp_mod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp hp
    omega
  have hsq : p ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases hp_mod with h | h | h | h <;> simp [h]
  have hpow : p ^ (2 * α + 2) % 8 = 1 := by
    rw [show 2 * α + 2 = 2 * (α + 1) by ring, pow_mul, Nat.pow_mod, hsq, one_pow]
    norm_num
  have hle : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ _ hp.pos
  exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma eight_mul_index_add_one {p : ℕ} (hp : Odd p) (n α : ℕ) :
    8 * (p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8) + 1 =
      p ^ (2 * α + 1) * (8 * n + p) := by
  have hdvd8 : 8 ∣ p ^ (2 * α + 2) - 1 := eight_dvd_pow_even_sub_one hp α
  have hc : 8 * ((p ^ (2 * α + 2) - 1) / 8) = p ^ (2 * α + 2) - 1 := Nat.mul_div_cancel' hdvd8
  have hle : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ _ hp.pos
  have hexp : p ^ (2 * α + 2) = p ^ (2 * α + 1) * p := by ring
  calc 8 * (p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8) + 1
      = 8 * (p ^ (2 * α + 1) * n) + 8 * ((p ^ (2 * α + 2) - 1) / 8) + 1 := by ring
    _ = 8 * (p ^ (2 * α + 1) * n) + (p ^ (2 * α + 2) - 1) + 1 := by rw [hc]
    _ = 8 * (p ^ (2 * α + 1) * n) + p ^ (2 * α + 2) := by omega
    _ = p ^ (2 * α + 1) * (8 * n + p) := by rw [hexp]; ring

/-- Infinite family of congruences modulo $8$: for every prime $p \equiv 3, 5, \text{ or } 7
\pmod 8$ and $n, \alpha \ge 0$ with $p \nmid n$,
$8 \mid T_2(p^{2\alpha+1} n + (p^{2\alpha+2} - 1)/8)$. -/
theorem triRegularCount_two_mod_eight {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) {n : ℕ} (α : ℕ) (hpn : ¬ p ∣ n) :
    8 ∣ triRegularCount 2 (p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8) := by
  set l := p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hmul8 : 8 * l + 1 = p ^ (2 * α + 1) * (8 * n + p) := eight_mul_index_add_one hodd n α
  have hndvd_np : ¬ p ∣ 8 * n + p := by
    intro hd
    have h8n : p ∣ 8 * n := (Nat.dvd_add_left (dvd_refl p)).mp hd
    rcases hp.dvd_mul.mp h8n with h8 | hn
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h8)
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · exact hpn hn
  have hne_np : 8 * n + p ≠ 0 := by have := hp.pos; omega
  by_contra hnot
  rcases hp8 with hp3 | hp57
  · obtain ⟨m, k, hsq⟩ := not_eight_dvd_triRegularCount_two_imp_eight_mul_add_one hnot
    have hev := even_padicValNat_sq_add_sq hp (by omega) (2 * m + 1) (4 * k)
    rw [← hsq, hmul8, Nat.padicValNat_def,
      multiplicity_base_pow_mul hp.one_lt hne_np (2 * α + 1),
      multiplicity_eq_zero_of_not_dvd hndvd_np, zero_add] at hev
    exact (Nat.not_even_iff_odd.mpr ⟨α, rfl⟩) hev
  · obtain ⟨m, k, hsq⟩ := not_eight_dvd_triRegularCount_two_imp_twentyFour_mul_add_three hnot
    have h24 : 24 * l + 3 = (6 * m + 1).natAbs ^ 2 + 2 * (6 * k - 1).natAbs ^ 2 := by
      zify
      simpa only [sq_abs] using hsq
    have hfac24 : 24 * l + 3 = p ^ (2 * α + 1) * (3 * (8 * n + p)) := by linarith
    have hp3 : p ≠ 3 := by omega
    have hndvd_3np : ¬ p ∣ 3 * (8 * n + p) := by
      intro hd
      rcases hp.dvd_mul.mp hd with h3 | hnp
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
      · exact hndvd_np hnp
    have hne_3np : 3 * (8 * n + p) ≠ 0 := Nat.mul_ne_zero (by decide) hne_np
    have hev := even_padicValNat_sq_add_two_mul_sq hp hp57 (6 * m + 1).natAbs (6 * k - 1).natAbs
    rw [← h24, hfac24, Nat.padicValNat_def,
      multiplicity_base_pow_mul hp.one_lt hne_3np (2 * α + 1),
      multiplicity_eq_zero_of_not_dvd hndvd_3np, zero_add] at hev
    exact (Nat.not_even_iff_odd.mpr ⟨α, rfl⟩) hev

/-- Infinite family of congruences modulo $24$: for every prime $p \equiv 3, 5, \text{ or } 7
\pmod 8$ and $n, \alpha \ge 0$ with $p \nmid n$ and $3 \nmid n$,
$24 \mid T_2(p^{2\alpha+1} n + (p^{2\alpha+2} - 1)/8)$. -/
theorem triRegularCount_two_mod_twentyfour {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) {n : ℕ} (α : ℕ) (hpn : ¬ p ∣ n)
    (h3n : ¬ 3 ∣ n) :
    24 ∣ triRegularCount 2 (p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8) := by
  set l := p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8
  have h8 : 8 ∣ triRegularCount 2 l := triRegularCount_two_mod_eight hp hp8 α hpn
  have hndvd3 : ¬ 3 ∣ l := by
    intro h3l
    have hodd : Odd p := Nat.odd_iff.mpr (by omega)
    have hmul8 : 8 * l + 1 = p ^ (2 * α + 1) * (8 * n + p) := eight_mul_index_add_one hodd n α
    have hmod_lhs : ((8 * l + 1 : ℕ) : ZMod 3) = 1 := by
      obtain ⟨q, hq⟩ := h3l
      rw [hq]
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30]
      ring
    have hmod_eq := congrArg (Nat.cast : ℕ → ZMod 3) hmul8
    rw [hmod_lhs] at hmod_eq
    push_cast at hmod_eq
    have h8z : (8 : ZMod 3) = -1 := by decide
    rw [h8z] at hmod_eq
    have hn0 : (n : ZMod 3) = 0 := by
      have hmod3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hmod3 with h | h | h <;>
        have hpz : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm <;>
        rw [hpz, h] at hmod_eq
      · have hexp0 : (0 : ZMod 3) ^ (2 * α + 1) = 0 := zero_pow (by omega)
        rw [Nat.cast_zero, hexp0, zero_mul] at hmod_eq
        exact absurd hmod_eq one_ne_zero
      · rw [Nat.cast_one, one_pow, one_mul] at hmod_eq
        linear_combination hmod_eq
      · have h2z : ((2 : ℕ) : ZMod 3) = -1 := by decide
        rw [h2z, (show Odd (2 * α + 1) from ⟨α, rfl⟩).neg_one_pow] at hmod_eq
        linear_combination -hmod_eq
    exact h3n ((ZMod.natCast_eq_zero_iff n 3).mp hn0)
  have h3 : 3 ∣ triRegularCount 2 l := by
    rw [triRegularCount_def]
    exact regularTupleCount_prime_dvd_of_not_dvd Nat.prime_three hndvd3
  exact (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd h8 h3

/-! ### Nath–Saikia–Sarma Theorem 1.3 and $\alpha = 0$ congruences -/

private lemma sum_three_pow_two_mul_eq (m : ℕ) :
    8 * (∑ i ∈ Finset.range m, 3 ^ (2 * i)) = 3 ^ (2 * m) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hle : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
    have hpow : 3 ^ (2 * (m + 1)) = 9 * 3 ^ (2 * m) := by ring
    omega

/-- Nath–Saikia–Sarma Theorem 1.3, first family (`\eqref{TT29n24}`):
$24 \mid T_2\left(3^{4\alpha+2}n + \sum_{i=0}^{2\alpha} 3^{2i} + 3^{4\alpha+1}\right)$. -/
theorem triRegularCount_two_nss_four (n α : ℕ) :
    24 ∣ triRegularCount 2
      (3 ^ (4 * α + 2) * n + ∑ i ∈ Finset.range (2 * α + 1), 3 ^ (2 * i) + 3 ^ (4 * α + 1)) := by
  have hsum : (3 ^ (2 * (2 * α) + 2) - 1) / 8 = ∑ i ∈ Finset.range (2 * α + 1), 3 ^ (2 * i) := by
    rw [show 2 * (2 * α) + 2 = 2 * (2 * α + 1) by ring, ← sum_three_pow_two_mul_eq (2 * α + 1),
      Nat.mul_div_right _ (by decide : 0 < 8)]
  have hndvd : ¬ 3 ∣ 3 * n + 1 := by omega
  have hmain :=
    triRegularCount_two_mod_twentyfour Nat.prime_three (Or.inl rfl) (2 * α) hndvd hndvd
  have hidx :
      3 ^ (2 * (2 * α) + 1) * (3 * n + 1) + (3 ^ (2 * (2 * α) + 2) - 1) / 8 =
        3 ^ (4 * α + 2) * n + ∑ i ∈ Finset.range (2 * α + 1), 3 ^ (2 * i) + 3 ^ (4 * α + 1) := by
    rw [hsum, show 3 ^ (2 * (2 * α) + 1) * (3 * n + 1) =
      3 ^ (4 * α + 2) * n + 3 ^ (4 * α + 1) by ring]
    omega
  rwa [← hidx]

/-- Nath–Saikia–Sarma Theorem 1.3, second family (`\eqref{TTT29n24}`):
$24 \mid T_2\left(3^{4\alpha+2}n + \sum_{i=0}^{2\alpha} 3^{2i} + 2 \cdot 3^{4\alpha+1}\right)$. -/
theorem triRegularCount_two_nss_seven (n α : ℕ) :
    24 ∣ triRegularCount 2
      (3 ^ (4 * α + 2) * n + ∑ i ∈ Finset.range (2 * α + 1), 3 ^ (2 * i) +
        2 * 3 ^ (4 * α + 1)) := by
  have hsum : (3 ^ (2 * (2 * α) + 2) - 1) / 8 = ∑ i ∈ Finset.range (2 * α + 1), 3 ^ (2 * i) := by
    rw [show 2 * (2 * α) + 2 = 2 * (2 * α + 1) by ring, ← sum_three_pow_two_mul_eq (2 * α + 1),
      Nat.mul_div_right _ (by decide : 0 < 8)]
  have hndvd : ¬ 3 ∣ 3 * n + 2 := by omega
  have hmain :=
    triRegularCount_two_mod_twentyfour Nat.prime_three (Or.inl rfl) (2 * α) hndvd hndvd
  have hidx :
      3 ^ (2 * (2 * α) + 1) * (3 * n + 2) + (3 ^ (2 * (2 * α) + 2) - 1) / 8 =
        3 ^ (4 * α + 2) * n + ∑ i ∈ Finset.range (2 * α + 1), 3 ^ (2 * i) +
          2 * 3 ^ (4 * α + 1) := by
    rw [hsum, show 3 ^ (2 * (2 * α) + 1) * (3 * n + 2) =
      3 ^ (4 * α + 2) * n + 2 * 3 ^ (4 * α + 1) by ring]
    omega
  rwa [← hidx]

/-- Specialization $\alpha = 0$ of `triRegularCount_two_nss_four`: $24 \mid T_2(9n + 4)$. -/
theorem triRegularCount_two_nine_mul_add_four (n : ℕ) :
    24 ∣ triRegularCount 2 (9 * n + 4) := by
  simpa using triRegularCount_two_nss_four n 0

/-- Specialization $\alpha = 0$ of `triRegularCount_two_nss_seven`: $24 \mid T_2(9n + 7)$. -/
theorem triRegularCount_two_nine_mul_add_seven (n : ℕ) :
    24 ∣ triRegularCount 2 (9 * n + 7) := by
  simpa using triRegularCount_two_nss_seven n 0

/-! ### Theorem `\label{thm.nssconj}` and Conjecture `\label{conj.nss}` -/

private lemma eight_dvd_mul_sq_sub_one {t N : ℕ} (ht : 0 < t) (ht6 : Nat.Coprime t 6)
    (hN : N = 33 ∨ N = 57) : 8 ∣ N * t ^ 2 - 1 ∧ 1 ≤ N * t ^ 2 := by
  have h2dvd : ¬ 2 ∣ t := fun hd ↦ by
    have : 2 ∣ Nat.gcd t 6 := Nat.dvd_gcd hd (by decide : 2 ∣ 6)
    rw [ht6.gcd_eq_one] at this
    omega
  have ht_mod8 : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
  have htsq : t ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases ht_mod8 with h | h | h | h <;> simp [h]
  have hN_mod8 : N % 8 = 1 := by rcases hN with rfl | rfl <;> decide
  have hprod : (N * t ^ 2) % 8 = 1 := by rw [Nat.mul_mod, hN_mod8, htsq]
  have hle : 1 ≤ N * t ^ 2 := Nat.mul_pos (by rcases hN with rfl | rfl <;> decide) (pow_pos ht 2)
  exact ⟨Nat.dvd_of_mod_eq_zero (by omega), hle⟩

/-- Theorem `\label{thm.nssconj}`: for $t > 0$ with $\gcd(t, 6) = 1$,
$n \ge 0$, and $N \in \{33, 57\}$, $24 \mid T_2(9n + (N t^2 - 1)/8)$. -/
theorem triRegularCount_two_mod_twentyfour_nine_mul_add {t : ℕ} (n : ℕ) {N : ℕ}
    (ht : 0 < t) (ht6 : Nat.Coprime t 6) (hN : N = 33 ∨ N = 57) :
    24 ∣ triRegularCount 2 (9 * n + (N * t ^ 2 - 1) / 8) := by
  have h3dvd : ¬ 3 ∣ t := fun hd ↦ by
    have : 3 ∣ Nat.gcd t 6 := Nat.dvd_gcd hd (by decide : 3 ∣ 6)
    rw [ht6.gcd_eq_one] at this
    omega
  have htsq3 : t ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have ht3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases ht3 with h | h <;> simp [h]
  have ⟨hdvd8, _⟩ := eight_dvd_mul_sq_sub_one ht ht6 hN
  set r := (N * t ^ 2 - 1) / 8
  have hr8 : 8 * r + 1 = N * t ^ 2 := by
    dsimp only [r]
    omega
  have htsq_decomp : t ^ 2 = 3 * (t ^ 2 / 3) + 1 := by omega
  have hr_mod : r = 9 * (r / 9) + r % 9 := (Nat.div_add_mod r 9).symm
  have hr_lt : r % 9 < 9 := Nat.mod_lt r (by decide)
  rcases hN with rfl | rfl
  · have hmod4 : r % 9 = 4 := by omega
    have hidx : 9 * n + r = 9 * (n + r / 9) + 4 := by omega
    rw [hidx]
    exact triRegularCount_two_nine_mul_add_four (n + r / 9)
  · have hmod7 : r % 9 = 7 := by omega
    have hidx : 9 * n + r = 9 * (n + r / 9) + 7 := by omega
    rw [hidx]
    exact triRegularCount_two_nine_mul_add_seven (n + r / 9)

/-- Corollary confirming Conjecture `\label{conj.nss}` of Nath, Saikia, and Sarma:
for $t > 0$ with $\gcd(t, 6) = 1$, $p \mid t$, and $n, j \ge 0$,
$6 \mid T_2(9 t^2 n + 9 t^2 j / p + (57 t^2 - 1)/8)$. -/
theorem triRegularCount_two_mod_six_of_dvd {p t : ℕ} (n j : ℕ) (ht : 0 < t)
    (ht6 : Nat.Coprime t 6) (hpt : p ∣ t) :
    6 ∣ triRegularCount 2 (9 * t ^ 2 * n + (9 * t ^ 2 * j) / p + (57 * t ^ 2 - 1) / 8) := by
  have hp_dvd_tj : p ∣ t ^ 2 * j := dvd_mul_of_dvd_left (dvd_pow hpt two_ne_zero) j
  have hdiv : (9 * t ^ 2 * j) / p = 9 * (t ^ 2 * j / p) := by
    rw [mul_assoc, Nat.mul_div_assoc 9 hp_dvd_tj]
  have hidx :
      9 * t ^ 2 * n + (9 * t ^ 2 * j) / p + (57 * t ^ 2 - 1) / 8 =
        9 * (t ^ 2 * n + t ^ 2 * j / p) + (57 * t ^ 2 - 1) / 8 := by
    rw [hdiv]
    ring
  rw [hidx]
  exact dvd_trans (by decide : 6 ∣ 24)
    (triRegularCount_two_mod_twentyfour_nine_mul_add (t ^ 2 * n + t ^ 2 * j / p)
      ht ht6 (Or.inr rfl))

/-! ### Corollary `\label{cor.9pmod24}` and Nath–Saikia–Sarma Theorem 1.6 -/

/-- Corollary `\label{cor.9pmod24}`: for every prime $p \equiv 3, 5, \text{ or } 7 \pmod 8$
with $p \ne 3$ and $n, \alpha \ge 0$ with $p \nmid n$,
$24 \mid T_2(9 p^{2\alpha+1} n + (9 p^{2\alpha+2} - 1)/8)$. -/
theorem triRegularCount_two_mod_twentyfour_nine_mul {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) (hp3 : p ≠ 3) {n : ℕ} (α : ℕ)
    (hpn : ¬ p ∣ n) :
    24 ∣ triRegularCount 2 (9 * p ^ (2 * α + 1) * n + (9 * p ^ (2 * α + 2) - 1) / 8) := by
  have hpn' : ¬ p ∣ 9 * n + p := by
    intro hd
    have h9n : p ∣ 9 * n := (Nat.dvd_add_left (dvd_refl p)).mp hd
    rcases hp.dvd_mul.mp h9n with h9 | hn
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from h9)))
    · exact hpn hn
  have h3n' : ¬ 3 ∣ 9 * n + p := by
    intro hd
    have h3p : 3 ∣ p := (Nat.dvd_add_right ⟨3 * n, by ring⟩).mp hd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdvd8 : 8 ∣ p ^ (2 * α + 2) - 1 := eight_dvd_pow_even_sub_one hodd α
  have hle : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ _ hp.pos
  have hdiv_eq : p ^ (2 * α + 2) + (p ^ (2 * α + 2) - 1) / 8 = (9 * p ^ (2 * α + 2) - 1) / 8 := by
    have hc : 8 * ((p ^ (2 * α + 2) - 1) / 8) = p ^ (2 * α + 2) - 1 := Nat.mul_div_cancel' hdvd8
    exact Nat.eq_div_of_mul_eq_left (by decide : 8 ≠ 0) (by omega)
  have hidx :
      p ^ (2 * α + 1) * (9 * n + p) + (p ^ (2 * α + 2) - 1) / 8 =
        9 * p ^ (2 * α + 1) * n + (9 * p ^ (2 * α + 2) - 1) / 8 := by
    calc p ^ (2 * α + 1) * (9 * n + p) + (p ^ (2 * α + 2) - 1) / 8
        = 9 * p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) + (p ^ (2 * α + 2) - 1) / 8) := by ring
      _ = 9 * p ^ (2 * α + 1) * n + (9 * p ^ (2 * α + 2) - 1) / 8 := by rw [hdiv_eq]
  rw [← hidx]
  exact triRegularCount_two_mod_twentyfour hp hp8 α hpn' h3n'

/-- Nath–Saikia–Sarma Theorem 1.6 (`\eqref{1.6mod6}`): for every prime
$p \equiv 5 \text{ or } 7 \pmod 8$ and $n, \alpha \ge 0$ with $p \nmid n$,
$6 \mid T_2(9 p^{2\alpha+1} n + (9 p^{2\alpha+2} - 1)/8)$. -/
theorem triRegularCount_two_mod_six_of_mod_eight {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) {n : ℕ} (α : ℕ) (hpn : ¬ p ∣ n) :
    6 ∣ triRegularCount 2 (9 * p ^ (2 * α + 1) * n + (9 * p ^ (2 * α + 2) - 1) / 8) :=
  dvd_trans (by decide : 6 ∣ 24)
    (triRegularCount_two_mod_twentyfour_nine_mul hp (Or.inr hp8) (by omega) α hpn)

/-! ### Section 4 Closing Thoughts ($\alpha = 0$ corollary) -/

/-- Section 4 $\alpha = 0$ corollary: for every prime $p \equiv 3, 5, \text{ or } 7 \pmod 8$,
$n \ge 0$, and $1 \le s \le p - 1$, $8 \mid T_2(p^2 n + ps + (p^2 - 1)/8)$. -/
theorem triRegularCount_two_mod_eight_sq_add {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) (n : ℕ) {s : ℕ} (hs1 : 1 ≤ s)
    (hsp : s ≤ p - 1) :
    8 ∣ triRegularCount 2 (p ^ 2 * n + (p * s + (p ^ 2 - 1) / 8)) := by
  have hndvd : ¬ p ∣ p * n + s := by
    intro hd
    have hps : p ∣ s := (Nat.dvd_add_right ⟨n, rfl⟩).mp hd
    have hle := Nat.le_of_dvd hs1 hps
    omega
  have hidx :
      p ^ (2 * 0 + 1) * (p * n + s) + (p ^ (2 * 0 + 2) - 1) / 8 =
        p ^ 2 * n + (p * s + (p ^ 2 - 1) / 8) := by
    ring
  rw [← hidx]
  exact triRegularCount_two_mod_eight hp hp8 0 hndvd

/-! ### Joint non-vacuity and concrete sanity witnesses -/

/-- Concrete witness: $24 \mid T_2(4)$. -/
theorem triRegularCount_two_four_dvd : 24 ∣ triRegularCount 2 4 :=
  triRegularCount_two_nine_mul_add_four 0

/-- Concrete witness: $24 \mid T_2(7)$. -/
theorem triRegularCount_two_seven_dvd : 24 ∣ triRegularCount 2 7 :=
  triRegularCount_two_nine_mul_add_seven 0

/-- Concrete witness ($p = 5, n = 1, \alpha = 0$): $24 \mid T_2(8)$. -/
theorem triRegularCount_two_eight_dvd : 24 ∣ triRegularCount 2 8 :=
  triRegularCount_two_mod_twentyfour (p := 5) (n := 1) (by decide) (Or.inr (Or.inl rfl)) 0
    (by decide) (by decide)

/-- Concrete witness ($t = 5, n = 0, N = 33$): $24 \mid T_2(103)$. -/
theorem triRegularCount_two_one_zero_three_dvd : 24 ∣ triRegularCount 2 103 :=
  triRegularCount_two_mod_twentyfour_nine_mul_add 0 (t := 5) (N := 33)
    (by decide) (by decide) (Or.inl rfl)

/-- Concrete witness ($p = 5, n = 1, \alpha = 0$ in Corollary `\ref{cor.9pmod24}`):
$24 \mid T_2(73)$. -/
theorem triRegularCount_two_seventy_three_dvd : 24 ∣ triRegularCount 2 73 :=
  triRegularCount_two_mod_twentyfour_nine_mul (p := 5) (n := 1) (by decide) (Or.inr (Or.inl rfl))
    (by decide) 0 (by decide)

/-- Concrete witness ($p = 3, n = 1, \alpha = 1$): $24 \mid T_2(37)$. -/
theorem triRegularCount_two_thirty_seven_dvd : 24 ∣ triRegularCount 2 37 :=
  triRegularCount_two_mod_twentyfour Nat.prime_three (n := 1) (Or.inl rfl) 1
    (by decide) (by decide)

/-- Concrete witness ($p = 7, n = 1, \alpha = 0$): $6 \mid T_2(118)$. -/
theorem triRegularCount_two_one_one_eight_dvd : 6 ∣ triRegularCount 2 118 :=
  triRegularCount_two_mod_six_of_mod_eight (p := 7) (n := 1) (by decide) (Or.inr rfl) 0
    (by decide)

/-- Concrete witness ($p = 5, t = 5, n = 1, j = 1$ in Conjecture `\ref{conj.nss}`):
$6 \mid T_2(448)$. -/
theorem triRegularCount_two_four_four_eight_dvd : 6 ∣ triRegularCount 2 448 :=
  triRegularCount_two_mod_six_of_dvd (p := 5) (t := 5) 1 1 (by decide) (by decide) (by decide)

/-- Concrete witness ($p = 5, n = 1, s = 1$ in Section 4 $\alpha = 0$ corollary):
$8 \mid T_2(33)$. -/
theorem triRegularCount_two_thirty_three_dvd : 8 ∣ triRegularCount 2 33 :=
  triRegularCount_two_mod_eight_sq_add (p := 5) (by decide) (Or.inr (Or.inl rfl)) 1 (s := 1)
    (by decide) (by decide)

/-- Concrete parity witness: $T_2(2) \equiv 0 \pmod 2$. -/
theorem triRegularCount_two_two_mod_two : triRegularCount 2 2 % 2 = 0 := by
  refine triRegularCount_two_mod_two_of_not_tri fun m ↦ ?_
  by_cases hm : m < 2
  · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> decide
  · have : 6 ≤ m * (m + 1) := by nlinarith
    omega

end Papers.arxiv_2503_12583
