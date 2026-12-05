module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishnu Paudel, James A. Sellers, Haiyang
   Wang, "Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts
   are Not Divisible by 6", arXiv:2508.03927, https://arxiv.org/abs/2508.03927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Base $q$-Series API and Frobenius Congruence for 6-Regular Overpartitions

This module provides the foundational formal $q$-series API (`fSeries`, `invFSeries`), Jacobi's
cube identity, Frobenius prime-power congruences, and modulus scaling lemmas formalized from
Section 1 of `Overpartitions6-regular.tex` (`arXiv:2508.03927`).

## Main declarations

* `Papers.arxiv_2508_03927.fSeries`, `Papers.arxiv_2508_03927.invFSeries`,
  `Papers.arxiv_2508_03927.fSeries_def`, `Papers.arxiv_2508_03927.invFSeries_def`,
  `Papers.arxiv_2508_03927.fSeries_one`, `Papers.arxiv_2508_03927.isUnit_fSeries`,
  `Papers.arxiv_2508_03927.isUnit_invFSeries`, `Papers.arxiv_2508_03927.constantCoeff_fSeries`,
  `Papers.arxiv_2508_03927.constantCoeff_invFSeries`,
  `Papers.arxiv_2508_03927.fSeries_mul_invFSeries`,
  `Papers.arxiv_2508_03927.invFSeries_mul_fSeries`, `Papers.arxiv_2508_03927.map_fSeries`,
  `Papers.arxiv_2508_03927.map_invFSeries`, `Papers.arxiv_2508_03927.expand_fSeries`,
  `Papers.arxiv_2508_03927.expand_invFSeries`,
  `Papers.arxiv_2508_03927.rescale_neg_one_fSeries`,
  `Papers.arxiv_2508_03927.fSeries_eq_tprod`,
  `Papers.arxiv_2508_03927.invFSeries_eq_of_mul_eq_one`.
* `Papers.arxiv_2508_03927.fSeries_one_cube_eq_jacobiCubeSeries`.
* `Papers.arxiv_2508_03927.fSeries_pow_zmod`, `Papers.arxiv_2508_03927.invFSeries_pow_zmod`,
  `Papers.arxiv_2508_03927.coeff_fSeries_pow_zmodEq`,
  `Papers.arxiv_2508_03927.C_mul_map_eq_of_map_eq`.

## Source correspondence

Corresponds to Section 1 of `Overpartitions6-regular.tex`
(`arXiv:2508.03927`):

* Line 148 ($f_k = \prod_{m=1}^{\infty} (1 - q^{km})$): `fSeries`, `invFSeries`,
  `fSeries_eq_tprod`.
* `\label{lem:jacobi}` (`\eqref{f13}`): `fSeries_one_cube_eq_jacobiCubeSeries`.
* `\eqref{modp^k}` (lines 223–228): `fSeries_pow_zmod`, `invFSeries_pow_zmod`,
  `coeff_fSeries_pow_zmodEq`, `C_mul_map_eq_of_map_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Canonical `fSeries` and `invFSeries` API and Jacobi's Cube Identity -/

section FSeriesAPI

/-- Euler's $q$-product series $f_k = \prod_{m = 1}^{\infty} (1 - X^{km})$ in `R⟦X⟧`, defined as
`PowerSeries.expand k (NeZero.ne k) (PowerSeries.pentagonalSeries R)`. -/
noncomputable def fSeries (k : ℕ) [NeZero k] (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.expand k (NeZero.ne k) (PowerSeries.pentagonalSeries R)

/-- Multiplicative inverse $f_k^{-1}$ of `fSeries k R` in `R⟦X⟧`. -/
noncomputable def invFSeries (k : ℕ) [NeZero k] (R : Type*) [CommRing R] : R⟦X⟧ :=
  Ring.inverse (fSeries k R)

/-- Defining formula for `fSeries`. -/
lemma fSeries_def (k : ℕ) [NeZero k] (R : Type*) [CommRing R] :
    fSeries k R = PowerSeries.expand k (NeZero.ne k) (PowerSeries.pentagonalSeries R) := rfl

/-- Defining formula for `invFSeries`. -/
lemma invFSeries_def (k : ℕ) [NeZero k] (R : Type*) [CommRing R] :
    invFSeries k R = Ring.inverse (fSeries k R) := rfl

/-- For `k = 1`, `fSeries 1 R` equals `PowerSeries.pentagonalSeries R`. -/
lemma fSeries_one (R : Type*) [CommRing R] :
    fSeries 1 R = PowerSeries.pentagonalSeries R := by
  rw [fSeries_def, PowerSeries.expand_one_apply]

/-- Every `fSeries k R` is a unit in `R⟦X⟧`. -/
theorem isUnit_fSeries (k : ℕ) [NeZero k] (R : Type*) [CommRing R] :
    IsUnit (fSeries k R) := by
  rw [fSeries_def]
  exact PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne k)

/-- Every `invFSeries k R` is a unit in `R⟦X⟧`. -/
theorem isUnit_invFSeries (k : ℕ) [NeZero k] (R : Type*) [CommRing R] :
    IsUnit (invFSeries k R) := by
  rw [invFSeries_def]
  exact (isUnit_fSeries k R).ringInverse

/-- Constant coefficient of `fSeries k R`. -/
@[simp, grind =] lemma constantCoeff_fSeries (k : ℕ) [NeZero k] (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (fSeries k R) = 1 := by
  rw [fSeries_def, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]

/-- Constant coefficient of `invFSeries k R`. -/
@[simp, grind =] lemma constantCoeff_invFSeries (k : ℕ) [NeZero k] (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (invFSeries k R) = 1 := by
  rw [invFSeries_def, (isUnit_fSeries k R).map_ringInverse PowerSeries.constantCoeff,
    constantCoeff_fSeries, Ring.inverse_one]

/-- Right inverse relation `fSeries k R * invFSeries k R = 1`. -/
@[simp, grind =] lemma fSeries_mul_invFSeries (k : ℕ) [NeZero k] (R : Type*) [CommRing R] :
    fSeries k R * invFSeries k R = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_fSeries k R)

/-- Left inverse relation `invFSeries k R * fSeries k R = 1`. -/
@[simp, grind =] lemma invFSeries_mul_fSeries (k : ℕ) [NeZero k] (R : Type*) [CommRing R] :
    invFSeries k R * fSeries k R = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_fSeries k R)

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.pentagonalSeries R) = PowerSeries.pentagonalSeries S := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]

/-- Ring homomorphisms map `fSeries k R` to `fSeries k S`. -/
@[simp, grind =] lemma map_fSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) [NeZero k] :
    PowerSeries.map φ (fSeries k R) = fSeries k S := by
  rw [fSeries_def, fSeries_def, PowerSeries.map_expand, map_pentagonalSeries]

/-- Ring homomorphisms map `invFSeries k R` to `invFSeries k S`. -/
@[simp, grind =] lemma map_invFSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) [NeZero k] :
    PowerSeries.map φ (invFSeries k R) = invFSeries k S := by
  rw [invFSeries_def, invFSeries_def,
    (isUnit_fSeries k R).map_ringInverse (PowerSeries.map φ), map_fSeries]

/-- Expansion compatibility `expand m (fSeries k R) = fSeries (m * k) R`. -/
theorem expand_fSeries {R : Type*} [CommRing R] (m k : ℕ) [NeZero m] [NeZero k] :
    PowerSeries.expand m (NeZero.ne m) (fSeries k R) = fSeries (m * k) R := by
  rw [fSeries_def, fSeries_def, ← PowerSeries.expand_mul]

/-- Expansion compatibility `expand m (invFSeries k R) = invFSeries (m * k) R`. -/
theorem expand_invFSeries {R : Type*} [CommRing R] (m k : ℕ) [NeZero m] [NeZero k] :
    PowerSeries.expand m (NeZero.ne m) (invFSeries k R) = invFSeries (m * k) R := by
  rw [invFSeries_def, invFSeries_def, ← expand_fSeries m k]
  exact (isUnit_fSeries k R).map_ringInverse (PowerSeries.expand m (NeZero.ne m))

/-- Rescaling $f_1(X)$ at $-X$: $f_1(-X) = f_2^3 / (f_1 f_4)$ in `R⟦X⟧`. -/
theorem rescale_neg_one_fSeries (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1 : R) (fSeries 1 R) =
      fSeries 2 R ^ 3 * invFSeries 1 R * invFSeries 4 R := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hmul : PowerSeries.rescale (-1 : R) (fSeries 1 R) * fSeries 1 R * fSeries 4 R =
      fSeries 2 R ^ 3 := by
    have h1 : PowerSeries.rescale (-1 : R) (fSeries 1 R) =
        (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * fSeries 2 R := by
      rw [fSeries_one, fSeries_def, PowerSeries.tprod_one_add_odd_mul_expand_two]
    have h2 : fSeries 1 R =
        (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * fSeries 2 R := by
      rw [fSeries_one, fSeries_def, PowerSeries.tprod_one_sub_odd_mul_expand_two]
    have h3 : (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * fSeries 4 R =
        fSeries 2 R := by
      rw [PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd, fSeries_def, fSeries_def,
        PowerSeries.tprod_one_sub_four_add_two_mul_expand_four]
    calc PowerSeries.rescale (-1 : R) (fSeries 1 R) * fSeries 1 R * fSeries 4 R
        = ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) *
            (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * fSeries 4 R) *
            fSeries 2 R ^ 2 := by rw [h1, h2]; ring
      _ = fSeries 2 R ^ 3 := by rw [h3]; ring
  calc PowerSeries.rescale (-1 : R) (fSeries 1 R)
      = PowerSeries.rescale (-1 : R) (fSeries 1 R) *
          (fSeries 1 R * invFSeries 1 R) * (fSeries 4 R * invFSeries 4 R) := by
        simp only [fSeries_mul_invFSeries, mul_one]
    _ = (PowerSeries.rescale (-1 : R) (fSeries 1 R) * fSeries 1 R * fSeries 4 R) *
          invFSeries 1 R * invFSeries 4 R := by ring
    _ = fSeries 2 R ^ 3 * invFSeries 1 R * invFSeries 4 R := by rw [hmul]

/-- Infinite product representation $f_k = \prod_{n=0}^{\infty} (1 - X^{k(n+1)})$ in `R⟦X⟧`
under `PowerSeries.WithPiTopology` when `R` is Hausdorff. -/
theorem fSeries_eq_tprod (k : ℕ) [NeZero k] (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    fSeries k R = ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (k * (n + 1))) := by
  rw [fSeries_def, PowerSeries.expand_pentagonalSeries_eq_tprod]

/-- Uniqueness of `invFSeries`: any right inverse of `fSeries k R` equals `invFSeries k R`. -/
theorem invFSeries_eq_of_mul_eq_one {R : Type*} [CommRing R] {k : ℕ} [NeZero k] {g : R⟦X⟧}
    (h : fSeries k R * g = 1) : invFSeries k R = g := by
  rw [← one_mul g, ← invFSeries_mul_fSeries k R, mul_assoc, h, mul_one]

/-- **Jacobi's cube identity**: $f_1^3 = \sum_{m=0}^{\infty} (-1)^m (2m + 1) X^{m(m+1)/2}$
over any commutative ring `R`. -/
theorem fSeries_one_cube_eq_jacobiCubeSeries (R : Type*) [CommRing R] :
    fSeries 1 R ^ 3 = PowerSeries.jacobiCubeSeries R := by
  rw [fSeries_one, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]

end FSeriesAPI

/-! ### Frobenius Congruence Modulo Prime Powers -/

section FrobeniusCongruence

private lemma C_natCast_dvd_iff_map_zmod_eq_zero (m : ℕ) (h : ℤ⟦X⟧) :
    PowerSeries.C (m : ℤ) ∣ h ↔ PowerSeries.map (Int.castRingHom (ZMod m)) h = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    ext n
    simp
  · intro hmap
    refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff n h / (m : ℤ), ?_⟩
    ext n
    have hn : ((PowerSeries.coeff n h : ℤ) : ZMod m) = 0 := by
      have := congrArg (PowerSeries.coeff n) hmap
      simpa using this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Int.mul_ediv_cancel' hn]

private lemma dvd_pow_prime_sub_pow_prime {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : 1 ≤ k) {u v : A} (h : (p : A) ^ k ∣ u - v) :
    (p : A) ^ (k + 1) ∣ u ^ p - v ^ p := by
  obtain ⟨w, hw⟩ := h
  have huv : u = v + (p : A) ^ k * w := eq_add_of_sub_eq' hw
  rw [huv, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      mul_pow, ← pow_mul]
    have hle : k + 1 ≤ k * p := by nlinarith [hp.two_le]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : A) hle) _
  · have hpi : 1 ≤ p - i := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpi
    obtain ⟨c, hc⟩ := hp.dvd_choose_self hi_pos.ne' hi
    have hdvd_choose : (p : A) ∣ (p.choose i : A) := by
      rw [hc]
      push_cast
      exact dvd_mul_right _ _
    have hdvd_pow : (p : A) ^ k ∣ ((p : A) ^ k * w) ^ (p - i) := by
      rw [hd, add_comm, pow_add, pow_one]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    simpa only [pow_succ] using mul_dvd_mul hdvd_pow hdvd_choose

private lemma C_prime_dvd_pow_sub_expand (p : ℕ) (hp : p.Prime) (f : ℤ⟦X⟧) :
    PowerSeries.C (p : ℤ) ∣ f ^ p - PowerSeries.expand p hp.ne_zero f := by
  rw [C_natCast_dvd_iff_map_zmod_eq_zero]
  have : Fact p.Prime := ⟨hp⟩
  let fz : (ZMod p)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod p)) f
  have h1 : (PowerSeries.expand p hp.ne_zero fz).map (frobenius (ZMod p) p) = fz ^ p :=
    PowerSeries.map_frobenius_expand p hp.ne_zero
  rw [ZMod.frobenius_zmod] at h1
  have h1' : PowerSeries.expand p hp.ne_zero fz = fz ^ p := by
    simpa using h1
  rw [map_sub, map_pow, PowerSeries.map_expand]
  exact sub_eq_zero.mpr h1'.symm

private lemma C_prime_pow_dvd_pow_sub_expand_pow (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k)
    (f : ℤ⟦X⟧) :
    PowerSeries.C (p : ℤ) ^ k ∣
      f ^ p ^ k - PowerSeries.expand p hp.ne_zero f ^ p ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [add_comm 1 m]
  induction m with
  | zero => simpa using C_prime_dvd_pow_sub_expand p hp f
  | succ m ih =>
    have hpow1 : f ^ p ^ (m + 1 + 1) = (f ^ p ^ (m + 1)) ^ p := by
      rw [← pow_mul, ← pow_succ]
    have hpow2 : PowerSeries.expand p hp.ne_zero f ^ p ^ (m + 1 + 1 - 1) =
        (PowerSeries.expand p hp.ne_zero f ^ p ^ (m + 1 - 1)) ^ p := by
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← pow_mul, ← pow_succ]
    rw [hpow1, hpow2]
    have hCp : PowerSeries.C (p : ℤ) = (p : ℤ⟦X⟧) := by simp
    rw [hCp] at ih ⊢
    exact dvd_pow_prime_sub_pow_prime hp (by omega) ih

private lemma fSeries_mul_comm (a b : ℕ) [NeZero a] [NeZero b] (R : Type*) [CommRing R] :
    fSeries (a * b) R = fSeries (b * a) R := by
  ext n
  simp only [fSeries_def, PowerSeries.coeff_expand, mul_comm a b]

/-- **Frobenius congruence modulo prime powers** for `fSeries`: for any prime $p$ and integers
$k \ge 1$, $l \ge 1$, $f_l^{p^k} = f_{lp}^{p^{k-1}}$ in `(ZMod (p ^ k))⟦X⟧`. -/
theorem fSeries_pow_zmod (p : ℕ) (hp : p.Prime) (k l : ℕ) (hk : 1 ≤ k) [NeZero l] :
    fSeries l (ZMod (p ^ k)) ^ p ^ k =
      @fSeries (l * p) ⟨mul_ne_zero (NeZero.ne l) hp.ne_zero⟩ (ZMod (p ^ k)) _ ^ p ^ (k - 1) := by
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hdvd := C_prime_pow_dvd_pow_sub_expand_pow p hp k hk (fSeries l ℤ)
  rw [← map_pow, show (p : ℤ) ^ k = ((p ^ k : ℕ) : ℤ) by push_cast; rfl,
    C_natCast_dvd_iff_map_zmod_eq_zero, map_sub, map_pow, map_pow, map_fSeries,
    PowerSeries.map_expand, map_fSeries, expand_fSeries p l, fSeries_mul_comm p l] at hdvd
  exact sub_eq_zero.mp hdvd

/-- **Frobenius congruence modulo prime powers** for `invFSeries`: for any prime $p$ and integers
$k \ge 1$, $l \ge 1$, $(f_l^{-1})^{p^k} = (f_{lp}^{-1})^{p^{k-1}}$ in `(ZMod (p ^ k))⟦X⟧`. -/
theorem invFSeries_pow_zmod (p : ℕ) (hp : p.Prime) (k l : ℕ) (hk : 1 ≤ k) [NeZero l] :
    invFSeries l (ZMod (p ^ k)) ^ p ^ k =
      @invFSeries (l * p) ⟨mul_ne_zero (NeZero.ne l) hp.ne_zero⟩ (ZMod (p ^ k)) _ ^
        p ^ (k - 1) := by
  rw [invFSeries_def, invFSeries_def, Ring.inverse_pow, Ring.inverse_pow,
    fSeries_pow_zmod p hp k l hk]

/-- **Coefficientwise Frobenius congruence** over `ℤ`: for any prime $p$ and integers $k \ge 1$,
$l \ge 1$, and every $n \in \mathbb{N}$,
$[X^n](f_l^{p^k}) \equiv [X^n](f_{lp}^{p^{k-1}}) \pmod{p^k}$. -/
theorem coeff_fSeries_pow_zmodEq (p : ℕ) (hp : p.Prime) (k l : ℕ) (hk : 1 ≤ k) [NeZero l]
    (n : ℕ) :
    (fSeries l ℤ ^ p ^ k).coeff n ≡
      (@fSeries (l * p) ⟨mul_ne_zero (NeZero.ne l) hp.ne_zero⟩ ℤ _ ^ p ^ (k - 1)).coeff n
        [ZMOD p ^ k] := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  have h := congrArg (PowerSeries.coeff n) (fSeries_pow_zmod p hp k l hk)
  have hl : ((fSeries l ℤ ^ p ^ k).coeff n : ZMod (p ^ k)) =
      (fSeries l (ZMod (p ^ k)) ^ p ^ k).coeff n := by
    change (Int.castRingHom (ZMod (p ^ k))) ((fSeries l ℤ ^ p ^ k).coeff n) = _
    rw [← PowerSeries.coeff_map, map_pow, map_fSeries]
  have hr : ((@fSeries (l * p) ⟨mul_ne_zero (NeZero.ne l) hp.ne_zero⟩ ℤ _ ^
        p ^ (k - 1)).coeff n : ZMod (p ^ k)) =
      (@fSeries (l * p) ⟨mul_ne_zero (NeZero.ne l) hp.ne_zero⟩ (ZMod (p ^ k)) _ ^
        p ^ (k - 1)).coeff n := by
    change (Int.castRingHom (ZMod (p ^ k))) _ = _
    rw [← PowerSeries.coeff_map, map_pow, map_fSeries]
  rw [hl, hr]
  exact h

/-- Modulus scaling lift in `ZMod`: if `k * m = M` and two integer power series agree modulo `m`,
then `C (k : ZMod M)` times their reductions modulo `M` agree. -/
theorem C_mul_map_eq_of_map_eq {k m M : ℕ} (hM : k * m = M) {f g : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod m)) f =
      PowerSeries.map (Int.castRingHom (ZMod m)) g) :
    PowerSeries.C (k : ZMod M) * PowerSeries.map (Int.castRingHom (ZMod M)) f =
      PowerSeries.C (k : ZMod M) * PowerSeries.map (Int.castRingHom (ZMod M)) g := by
  ext n
  have hn : ((PowerSeries.coeff n f : ℤ) : ZMod m) = ((PowerSeries.coeff n g : ℤ) : ZMod m) := by
    have := congrArg (PowerSeries.coeff n) h
    simpa using this
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hn
  obtain ⟨q, hq⟩ := hn
  have hM_dvd : (M : ℤ) ∣ (k : ℤ) * PowerSeries.coeff n g - (k : ℤ) * PowerSeries.coeff n f := by
    refine ⟨q, ?_⟩
    calc (k : ℤ) * PowerSeries.coeff n g - (k : ℤ) * PowerSeries.coeff n f
        = (k : ℤ) * (PowerSeries.coeff n g - PowerSeries.coeff n f) := by ring
      _ = (k : ℤ) * ((m : ℤ) * q) := by rw [hq]
      _ = ((k * m : ℕ) : ℤ) * q := by push_cast; ring
      _ = (M : ℤ) * q := by rw [hM]
  have heq : (((k : ℤ) * PowerSeries.coeff n f : ℤ) : ZMod M) =
      (((k : ℤ) * PowerSeries.coeff n g : ℤ) : ZMod M) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hM_dvd
  simp only [Int.cast_mul, Int.cast_natCast] at heq
  simpa [PowerSeries.coeff_C_mul] using heq

end FrobeniusCongruence

end Papers.arxiv_2508_03927
