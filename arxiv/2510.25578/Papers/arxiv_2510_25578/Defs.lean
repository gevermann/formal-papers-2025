module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.QuadraticFiniteField
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Shared Definitions, Arithmetic Parameters, Exponential Sums, and Linear Codes

This module defines the standing arithmetic parameters, exponential sums, defining sets, linear
code carriers, and Lidl–Niederreiter quadratic Gauss-sum bridges used across the formalization
of arXiv:2510.25578v2 (*Weight distributions of two classes of linear codes with few weights
derived from Weil sums*).

## Main declarations

* `eTot`, `eHalf`, `expN`, `sParam`, `pStar`, `sqrtPStar`, `spsDivP`: standing parameters
  $e = \phi(\ell^k)$, $e/2$, $N = (q-1)/(2\ell^k)$, $s = (\sqrt{q}+1)/(2\ell^k)$, $p^*$,
  $\sqrt{p^*}$, and $\sqrt{p^*}^e / p$.
* `zmod_pow_eHalf_eq_neg_one`, `even_sParam_iff`, `mod_four_eq_three_of_mod_eq_one`,
  `expN_eq_sub_one_mul_sParam`, `finrank_zmod_eq_eTot`: arithmetic identities from
  $\mathrm{ord}_{2\ell^k}(p) = \phi(\ell^k)$ and quadratic reciprocity.
* `xiElem`, `weilSum`, `xiSum`, `wSum`, `stdAddChar_eq_zmod_trace`: the $2\ell^k$-th root of
  unity $\xi = \alpha^N$ and the exponential sums $S_{2\ell^k}(a, b)$, $S_{2\ell^k}(a)$, and
  $w(u, b)$.
* `definingSetD1`, `definingSetD2`, `tracePairMap`, `tracePairCode`, `countCodewordZero1`,
  `countCodewordZero2`, `hammingNorm_tracePairMap_eq_card_sub`, `finrank_tracePairCode_eq`,
  `weightDistribution_tracePairCode_eq`: defining sets $D_u$ and $D'$, canonical
  `TauCeti.LinearCode` carriers, and zero-coordinate counts.
* `gaussSum_quadraticChar_eq_paper`, `sum_quadratic_eq_paper`: bridges to Lidl–Niederreiter
  Theorems 5.15 and 5.33.

## Source correspondence

* `main.tex`:
  * Section 1 (`sec1`, Eqs. `EQ2`, `EQ9`, `EQ10`): `definingSetD1`, `definingSetD2`,
    `tracePairMap`, `tracePairCode`.
  * Section 2.1 (`ssec2.1`, Eqs. `EQ3`, `EQ4`, `EQ22`, Lidl–Niederreiter Thm 5.15 & `Le6`):
    `xiElem`, `weilSum`, `xiSum`, `wSum`, `gaussSum_quadraticChar_eq_paper`,
    `sum_quadratic_eq_paper`.
  * Sections 3–4 (`Sec3`, `sec4`, Eqs. `EQ5`, `EQ11`, `EQ14`, `EQ15`):
    `countCodewordZero1`, `countCodewordZero2`, `hammingNorm_tracePairMap_eq_card_sub`.

## Formalization notes

* Notice `even_sParam_iff`: $s = (p^{e/2} + 1) / (2\ell^k)$ is even iff $p \equiv 3 \pmod 4$
  and $\ell \equiv 3 \pmod 4$; when $s$ is odd, downstream Weil-sum evaluations acquire $(-1)^s$.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Standing Arithmetic Parameters -/

/-- The extension degree $e = \phi(\ell^k)$. -/
def eTot (ℓ k : ℕ) : ℕ := Nat.totient (ℓ ^ k)

/-- Unfolding lemma for `eTot`. -/
theorem eTot_def (ℓ k : ℕ) : eTot ℓ k = Nat.totient (ℓ ^ k) := (rfl)

/-- Half the extension degree, $e / 2$. -/
def eHalf (ℓ k : ℕ) : ℕ := eTot ℓ k / 2

/-- Unfolding lemma for `eHalf`. -/
theorem eHalf_def (ℓ k : ℕ) : eHalf ℓ k = eTot ℓ k / 2 := (rfl)

/-- The exponent $N = (p^e - 1) / (2\ell^k)$. -/
def expN (p ℓ k : ℕ) : ℕ := (p ^ eTot ℓ k - 1) / (2 * ℓ ^ k)

/-- Unfolding lemma for `expN`. -/
theorem expN_def (p ℓ k : ℕ) : expN p ℓ k = (p ^ eTot ℓ k - 1) / (2 * ℓ ^ k) := (rfl)

/-- The quotient $s = (p^{e/2} + 1) / (2\ell^k)$. -/
def sParam (p ℓ k : ℕ) : ℕ := (p ^ eHalf ℓ k + 1) / (2 * ℓ ^ k)

/-- Unfolding lemma for `sParam`. -/
theorem sParam_def (p ℓ k : ℕ) : sParam p ℓ k = (p ^ eHalf ℓ k + 1) / (2 * ℓ ^ k) := (rfl)

/-- The signed prime $p^* = (-1)^{(p-1)/2} p$. -/
def pStar (p : ℕ) : ℤ := (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ)

/-- Unfolding lemma for `pStar`. -/
theorem pStar_def (p : ℕ) : pStar p = (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ) := (rfl)

/-- The canonical complex square root $\sqrt{p^*} = i^{((p-1)/2)^2} \sqrt{p}$. -/
noncomputable def sqrtPStar (p : ℕ) : ℂ :=
  Complex.I ^ (((p - 1) / 2) ^ 2) * (Real.sqrt p : ℂ)

/-- Unfolding lemma for `sqrtPStar`. -/
theorem sqrtPStar_def (p : ℕ) :
    sqrtPStar p = Complex.I ^ (((p - 1) / 2) ^ 2) * (Real.sqrt p : ℂ) := (rfl)

/-- The integer $\sqrt{p^*}^e / p = (p^*)^{e/2} / p$. -/
def spsDivP (p ℓ k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (((p - 1) / 2) * eHalf ℓ k) * (p : ℤ) ^ (eHalf ℓ k - 1)

/-- Unfolding lemma for `spsDivP`. -/
theorem spsDivP_def (p ℓ k : ℕ) :
    spsDivP p ℓ k = (-1 : ℤ) ^ (((p - 1) / 2) * eHalf ℓ k) * (p : ℤ) ^ (eHalf ℓ k - 1) := (rfl)

section ArithmeticLemmas

/-- Formula $e = \phi(\ell^k) = (\ell - 1)\ell^{k-1}$ for prime $\ell$ and $k > 0$. -/
theorem eTot_eq {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k) :
    eTot ℓ k = (ℓ - 1) * ℓ ^ (k - 1) := by
  rw [eTot_def, Nat.totient_prime_pow hℓ hk, mul_comm]

/-- Positivity of $e = \phi(\ell^k)$ for prime $\ell$ and $k > 0$. -/
theorem eTot_pos {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k) : 0 < eTot ℓ k := by
  rw [eTot_eq hℓ hk]
  exact Nat.mul_pos (Nat.sub_pos_of_lt hℓ.one_lt) (Nat.pow_pos hℓ.pos)

/-- Evenness of $e = \phi(\ell^k)$ for odd prime $\ell$ and $k > 0$. -/
theorem even_eTot {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) : Even (eTot ℓ k) := by
  rw [eTot_eq hℓ hk]
  obtain ⟨m, hm⟩ := hℓ.odd_of_ne_two hℓ2
  exact Even.mul_right ⟨m, by omega⟩ _

/-- Exact division $2 (e / 2) = e$ for odd prime $\ell$ and $k > 0$. -/
theorem two_mul_eHalf {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    2 * eHalf ℓ k = eTot ℓ k := by
  rw [eHalf_def]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_eTot hℓ hℓ2 hk))

/-- Positivity of $e / 2$ for odd prime $\ell$ and $k > 0$. -/
theorem eHalf_pos {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) : 0 < eHalf ℓ k := by
  have h1 := two_mul_eHalf hℓ hℓ2 hk
  have h2 := eTot_pos hℓ hk
  omega

/-- Equality $\phi(2\ell^k) = \phi(\ell^k)$ for odd prime $\ell$. -/
theorem totient_two_mul_pow {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) :
    Nat.totient (2 * ℓ ^ k) = eTot ℓ k := by
  have hcop : Nat.Coprime 2 (ℓ ^ k) :=
    Nat.Coprime.pow_right k (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by intro h; exact hℓ2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h).symm))
  rw [Nat.totient_mul hcop, Nat.totient_two, one_mul, eTot_def]

/-- Square identity $(\sqrt{p^*})^2 = p^*$ in $\mathbb{C}$. -/
theorem sqrtPStar_sq (p : ℕ) : sqrtPStar p ^ 2 = (pStar p : ℂ) := by
  rw [sqrtPStar_def, pStar_def, mul_pow, ← pow_mul, mul_comm (((p - 1) / 2) ^ 2) 2, pow_mul,
    Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
    Complex.ofReal_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  congr 1
  rcases Nat.even_or_odd ((p - 1) / 2) with h | h
  · have hsq : Even (((p - 1) / 2) * ((p - 1) / 2)) := h.mul_left _
    rw [sq, hsq.neg_one_pow, h.neg_one_pow]
  · have hsq : Odd (((p - 1) / 2) * ((p - 1) / 2)) := h.mul h
    rw [sq, hsq.neg_one_pow, h.neg_one_pow]

/-- Even power identity $(\sqrt{p^*})^m = (p^*)^{m/2}$ for even $m$. -/
theorem sqrtPStar_even_pow {p m : ℕ} (hm : Even m) :
    sqrtPStar p ^ m = ((pStar p ^ (m / 2) : ℤ) : ℂ) := by
  obtain ⟨r, rfl⟩ := hm
  rw [show (r + r) / 2 = r by omega, ← two_mul, pow_mul, sqrtPStar_sq, Int.cast_pow]

/-- Exact divisibility relation $p \cdot (\sqrt{p^*}^e / p) = (p^*)^{e/2}$. -/
theorem p_mul_spsDivP {p ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (p : ℤ) * spsDivP p ℓ k = pStar p ^ eHalf ℓ k := by
  have heh : 0 < eHalf ℓ k := eHalf_pos hℓ hℓ2 hk
  rw [spsDivP_def, pStar_def, mul_pow, ← pow_mul]
  calc (p : ℤ) * ((-1 : ℤ) ^ ((p - 1) / 2 * eHalf ℓ k) * (p : ℤ) ^ (eHalf ℓ k - 1))
      = (-1 : ℤ) ^ ((p - 1) / 2 * eHalf ℓ k) * ((p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ)) := by
          ring
    _ = (-1 : ℤ) ^ ((p - 1) / 2 * eHalf ℓ k) * (p : ℤ) ^ eHalf ℓ k := by
          rw [← pow_succ, Nat.sub_add_cancel heh]

/-- If $p$ is a primitive root modulo $2\ell^k$, then $p^{e/2} \equiv -1 \pmod{2\ell^k}$. -/
theorem zmod_pow_eHalf_eq_neg_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (p : ZMod (2 * ℓ ^ k)) ^ eHalf ℓ k = -1 := by
  have hMpos : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have hlt : 2 < 2 * ℓ ^ k := by
    have hpow : 1 < ℓ ^ k := one_lt_pow₀ hℓ.one_lt hk.ne'
    omega
  have : NeZero (2 * ℓ ^ k) := ⟨hMpos.ne'⟩
  have hcop : Nat.Coprime p (2 * ℓ ^ k) := by
    refine Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr ?_)
      (Nat.Coprime.pow_right k (hp.coprime_iff_not_dvd.mpr ?_))
    · intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · intro h; exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h)
  let u : (ZMod (2 * ℓ ^ k))ˣ := ZMod.unitOfCoprime p hcop
  have hu_ord : orderOf u = eTot ℓ k := by
    rw [← orderOf_units]
    simpa [u] using hord
  have hu_top : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hu_ord, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      totient_two_mul_pow hℓ hℓ2]
  have hm1_mem : (-1 : (ZMod (2 * ℓ ^ k))ˣ) ∈ Subgroup.zpowers u := by
    rw [hu_top]; trivial
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hm1_mem
  have hord_pos : 0 < orderOf u := by rw [hu_ord]; exact eTot_pos hℓ hk
  let m : ℕ := (z % (orderOf u : ℤ)).toNat
  have hm_lt : m < orderOf u := by
    have h1 := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hord_pos.ne')
    have h2 := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hord_pos)
    omega
  have hz_eq : z = (orderOf u : ℤ) * (z / (orderOf u : ℤ)) + (m : ℤ) := by
    have h1 := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hord_pos.ne')
    have hm_coe : (m : ℤ) = z % (orderOf u : ℤ) := Int.toNat_of_nonneg h1
    rw [hm_coe]
    exact (Int.mul_ediv_add_emod z (orderOf u : ℤ)).symm
  have hum : u ^ m = -1 := by
    rw [← hz, hz_eq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul,
      zpow_natCast]
  have hm1_ne : (-1 : (ZMod (2 * ℓ ^ k))ˣ) ≠ 1 := by
    intro h
    have h0 : (-1 : ZMod (2 * ℓ ^ k)) = 1 := congrArg Units.val h
    have h2 : ((2 : ℕ) : ZMod (2 * ℓ ^ k)) = 0 := by
      simpa [Nat.cast_ofNat] using (by linear_combination -h0 : (2 : ZMod (2 * ℓ ^ k)) = 0)
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, pow_zero] at hum
    exact hm1_ne hum.symm
  have hsq : u ^ (2 * m) = 1 := by
    rw [mul_comm 2 m, pow_mul, hum, neg_one_sq]
  have hdvd : eTot ℓ k ∣ 2 * m := by
    rw [← hu_ord]
    exact orderOf_dvd_of_pow_eq_one hsq
  have htwo : 2 * eHalf ℓ k = eTot ℓ k := two_mul_eHalf hℓ hℓ2 hk
  have hdvd_half : eHalf ℓ k ∣ m := by
    rw [← htwo] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left two_pos hdvd
  have hm_eq : m = eHalf ℓ k := by
    obtain ⟨q, hq⟩ := hdvd_half
    have hq_pos : 0 < q := by
      by_contra! hq0
      have : q = 0 := by omega
      subst this; simp at hq; omega
    have hq_lt : q < 2 := by
      by_contra! hq2
      have h1 : 2 * eHalf ℓ k ≤ m := by
        rw [hq, mul_comm 2 (eHalf ℓ k)]; exact Nat.mul_le_mul_left _ hq2
      rw [hu_ord, ← htwo] at hm_lt
      omega
    have : q = 1 := by omega
    subst this; simp [hq]
  have hval : ((u ^ eHalf ℓ k : (ZMod (2 * ℓ ^ k))ˣ) : ZMod (2 * ℓ ^ k)) = -1 := by
    rw [← hm_eq, hum]; rfl
  simpa [u, Units.val_pow_eq_pow_val] using hval

/-- Divisibility $2\ell^k \mid p^{e/2} + 1$. -/
theorem two_mul_pow_dvd_pow_eHalf_add_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    2 * ℓ ^ k ∣ p ^ eHalf ℓ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [zmod_pow_eHalf_eq_neg_one hp hp2 hℓ hℓ2 hpℓ hk hord, neg_add_cancel]

/-- Multiplication identity $2\ell^k s = p^{e/2} + 1$. -/
theorem two_mul_pow_mul_sParam {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    2 * ℓ ^ k * sParam p ℓ k = p ^ eHalf ℓ k + 1 := by
  rw [sParam_def]
  exact Nat.mul_div_cancel' (two_mul_pow_dvd_pow_eHalf_add_one hp hp2 hℓ hℓ2 hpℓ hk hord)

/-- Positivity of $s = (p^{e/2} + 1)/(2\ell^k)$. -/
theorem sParam_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    0 < sParam p ℓ k := by
  have hm := two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  by_contra! hs0
  have : sParam p ℓ k = 0 := by omega
  rw [this, mul_zero] at hm
  exact Nat.succ_ne_zero _ hm.symm

/-- Parity characterization: $s = (p^{e/2} + 1)/(2\ell^k)$ is even iff
$p \equiv 3 \pmod 4$ and $\ell \equiv 3 \pmod 4$. -/
theorem even_sParam_iff {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    Even (sParam p ℓ k) ↔ p % 4 = 3 ∧ ℓ % 4 = 3 := by
  have hm := two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  have heh_par : eHalf ℓ k % 2 = (ℓ - 1) / 2 % 2 := by
    have hpow_odd : ℓ ^ (k - 1) % 2 = 1 :=
      Nat.odd_iff.mp (Odd.pow (hℓ.odd_of_ne_two hℓ2))
    have he : eTot ℓ k = (ℓ - 1) * ℓ ^ (k - 1) := eTot_eq hℓ hk
    have h2 : ℓ - 1 = 2 * ((ℓ - 1) / 2) := by
      have hodd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
      omega
    have heh_eq : eHalf ℓ k = ((ℓ - 1) / 2) * ℓ ^ (k - 1) := by
      rw [eHalf_def, he]
      nth_rw 1 [h2]
      rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    rw [heh_eq, Nat.mul_mod, hpow_odd, mul_one, Nat.mod_mod_of_dvd _ (dvd_refl 2)]
  have hlk_odd : ℓ ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (hℓ.odd_of_ne_two hℓ2))
  have hm4 : (p ^ eHalf ℓ k + 1) % 4 = (2 * (sParam p ℓ k % 2)) % 4 := by
    rw [← hm, Nat.mul_mod, show (2 * ℓ ^ k) % 4 = 2 by omega]
    omega
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  have hs_iff : Even (sParam p ℓ k) ↔ (p ^ eHalf ℓ k + 1) % 4 = 0 := by
    rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
    omega
  rw [hs_iff]
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3 <;>
    rcases (by omega : ℓ % 4 = 1 ∨ ℓ % 4 = 3) with hℓ1 | hℓ3
  · have hpow4 : p ^ eHalf ℓ k % 4 = 1 := by
      rw [Nat.pow_mod, hp1, one_pow]; decide
    omega
  · have hpow4 : p ^ eHalf ℓ k % 4 = 1 := by
      rw [Nat.pow_mod, hp1, one_pow]; decide
    omega
  · have heh_even : Even (eHalf ℓ k) := by
      rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero, heh_par]; omega
    rcases heh_even with ⟨r, hr'⟩
    have hpow4 : p ^ eHalf ℓ k % 4 = 1 := by
      have hp2_4 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp3]
      rw [hr', ← two_mul, pow_mul, Nat.pow_mod, hp2_4, one_pow]; decide
    omega
  · have heh_odd : eHalf ℓ k % 2 = 1 := by rw [heh_par]; omega
    obtain ⟨r, hr⟩ : ∃ r, eHalf ℓ k = 2 * r + 1 := ⟨eHalf ℓ k / 2, by omega⟩
    have hp2_4 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp3]
    have hpow4 : p ^ eHalf ℓ k % 4 = 3 := by
      rw [hr, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod _ r, hp2_4, one_pow, hp3]
      decide
    omega

/-- By quadratic reciprocity, if $p$ is a primitive root modulo $2\ell^k$ and $\ell \equiv 1
\pmod p$, then necessarily $\ell \equiv 3 \pmod 4$. -/
theorem mod_four_eq_three_of_mod_eq_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) :
    ℓ % 4 = 3 := by
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  by_contra hne
  have hℓ1 : ℓ % 4 = 1 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hsq_p : IsSquare (ℓ : ZMod p) := by
    have h1 : (ℓ : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hmod, Nat.cast_one]
    rw [h1]; exact ⟨1, by ring⟩
  have hsq_ℓ : IsSquare (p : ZMod ℓ) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hℓ1 hp2).mpr hsq_p
  obtain ⟨a, ha⟩ := hsq_ℓ
  have hpa : (p : ZMod ℓ) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h0).symm
  have ha0 : a ≠ 0 := by
    intro h0; subst h0; simp only [mul_zero] at ha; exact hpa ha
  have hpow_half : (p : ZMod ℓ) ^ ((ℓ - 1) / 2) = 1 := by
    rw [ha, ← sq, ← pow_mul, show 2 * ((ℓ - 1) / 2) = ℓ - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha0
  have heh_eq : eHalf ℓ k = ((ℓ - 1) / 2) * ℓ ^ (k - 1) := by
    have h2 : ℓ - 1 = 2 * ((ℓ - 1) / 2) := by omega
    rw [eHalf_def, eTot_eq hℓ hk]
    nth_rw 1 [h2]
    rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  have h1 : (p : ZMod ℓ) ^ eHalf ℓ k = 1 := by
    rw [heh_eq, pow_mul, hpow_half, one_pow]
  have hdvd : ℓ ∣ p ^ eHalf ℓ k + 1 :=
    (dvd_mul_of_dvd_right (dvd_pow_self ℓ hk.ne') 2).trans
      (two_mul_pow_dvd_pow_eHalf_add_one hp hp2 hℓ hℓ2 hpℓ hk hord)
  have hneg1 : (p : ZMod ℓ) ^ eHalf ℓ k + 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hdvd
  rw [h1] at hneg1
  have h2z : ((2 : ℕ) : ZMod ℓ) = 0 := by
    simpa [Nat.cast_ofNat] using (by linear_combination hneg1 : (2 : ZMod ℓ) = 0)
  rw [ZMod.natCast_eq_zero_iff] at h2z
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2z)

/-- Whenever $p \equiv 3 \pmod 4$ and $\ell \equiv 1 \pmod p$, $s = (p^{e/2} + 1)/(2\ell^k)$
is necessarily even. -/
theorem even_sParam_of_mod_four_eq_three_of_mod_eq_one {p ℓ k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p % 4 = 3) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ)
    (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p = 1) :
    Even (sParam p ℓ k) :=
  (even_sParam_iff hp hp2 hℓ hℓ2 hpℓ hk hord).mpr
    ⟨hp3, mod_four_eq_three_of_mod_eq_one hp hp2 hℓ hℓ2 hpℓ hk hord hmod⟩

/-- Divisibility $2\ell^k \mid p^e - 1$. -/
theorem two_mul_pow_dvd_pow_eTot_sub_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    2 * ℓ ^ k ∣ p ^ eTot ℓ k - 1 := by
  have hdvd := two_mul_pow_dvd_pow_eHalf_add_one hp hp2 hℓ hℓ2 hpℓ hk hord
  have hsq : p ^ eTot ℓ k - 1 = (p ^ eHalf ℓ k - 1) * (p ^ eHalf ℓ k + 1) := by
    rw [← two_mul_eHalf hℓ hℓ2 hk, mul_comm 2, pow_mul]
    have hpos : 1 ≤ p ^ eHalf ℓ k := Nat.one_le_pow _ _ hp.pos
    zify [hpos, Nat.one_le_pow 2 (p ^ eHalf ℓ k) (Nat.pow_pos hp.pos)]
    ring
  rw [hsq]
  exact dvd_mul_of_dvd_right hdvd _

/-- Exact product identity $2\ell^k N = p^e - 1$. -/
theorem two_mul_pow_mul_expN {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    2 * ℓ ^ k * expN p ℓ k = p ^ eTot ℓ k - 1 := by
  rw [expN_def]
  exact Nat.mul_div_cancel' (two_mul_pow_dvd_pow_eTot_sub_one hp hp2 hℓ hℓ2 hpℓ hk hord)

/-- Factorization $N = (p^{e/2} - 1) s$. -/
theorem expN_eq_sub_one_mul_sParam {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    expN p ℓ k = (p ^ eHalf ℓ k - 1) * sParam p ℓ k := by
  have h1 := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
  have h2 := two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  have hpos : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have hsq : p ^ eTot ℓ k - 1 = (p ^ eHalf ℓ k - 1) * (p ^ eHalf ℓ k + 1) := by
    rw [← two_mul_eHalf hℓ hℓ2 hk, mul_comm 2, pow_mul]
    have hp1 : 1 ≤ p ^ eHalf ℓ k := Nat.one_le_pow _ _ hp.pos
    zify [hp1, Nat.one_le_pow 2 (p ^ eHalf ℓ k) (Nat.pow_pos hp.pos)]
    ring
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc 2 * ℓ ^ k * expN p ℓ k = p ^ eTot ℓ k - 1 := h1
    _ = (p ^ eHalf ℓ k - 1) * (p ^ eHalf ℓ k + 1) := hsq
    _ = (p ^ eHalf ℓ k - 1) * (2 * ℓ ^ k * sParam p ℓ k) := by rw [← h2]
    _ = 2 * ℓ ^ k * ((p ^ eHalf ℓ k - 1) * sParam p ℓ k) := by ring

/-- Divisibility $p - 1 \mid N$. -/
theorem p_sub_one_dvd_expN {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    p - 1 ∣ expN p ℓ k := by
  rw [expN_eq_sub_one_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord]
  exact dvd_mul_of_dvd_left (by simpa using Nat.sub_dvd_pow_sub_pow p 1 (eHalf ℓ k)) _

/-- Extension degree `[Fq : ZMod p] = eTot ℓ k` when `#Fq = p ^ eTot ℓ k`. -/
theorem finrank_zmod_eq_eTot {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) :
    Module.finrank (ZMod p) Fq = eTot ℓ k := by
  have hpow := FiniteField.pow_finrank_eq_card p Fq
  rw [hcard] at hpow
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow

end ArithmeticLemmas

/-! ### 2. Primitive Roots and Exponential Sums -/

/-- The $2\ell^k$-th primitive root of unity $\xi = \alpha^{(q-1)/(2\ell^k)}$ in
$\mathbb{F}_q^*$. -/
def xiElem (p ℓ k : ℕ) {Fq : Type*} [Field Fq] (α : Fqˣ) : Fqˣ :=
  α ^ expN p ℓ k

/-- Unfolding lemma for `xiElem`. -/
theorem xiElem_def (p ℓ k : ℕ) {Fq : Type*} [Field Fq] (α : Fqˣ) :
    xiElem p ℓ k α = α ^ expN p ℓ k := (rfl)

/-- The binomial Weil sum $S_{2\ell^k}(a, b) = \sum_{x \in \mathbb{F}_q^*} \chi_e(ax^N + bx)$. -/
noncomputable def weilSum (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (a b : Fq) : ℂ :=
  ∑ x : Fqˣ, AddChar.FiniteField.stdAddChar Fq (a * (x : Fq) ^ expN p ℓ k + b * (x : Fq))

/-- Unfolding lemma for `weilSum`. -/
theorem weilSum_def (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (a b : Fq) :
    weilSum p ℓ k a b =
      ∑ x : Fqˣ, AddChar.FiniteField.stdAddChar Fq (a * (x : Fq) ^ expN p ℓ k + b * (x : Fq)) :=
  (rfl)

/-- Rewrite `weilSum` as a sum over `Finset.univ.erase (0 : Fq)`. -/
theorem weilSum_eq_sum_erase_zero (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (a b : Fq) :
    weilSum p ℓ k a b =
      ∑ x ∈ Finset.univ.erase (0 : Fq),
        AddChar.FiniteField.stdAddChar Fq (a * x ^ expN p ℓ k + b * x) := by
  rw [weilSum_def]
  symm
  exact Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ h ↦ congrArg Units.val h)
    (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- The root-of-unity sum $S_{2\ell^k}(a) = \sum_{i = 0}^{2\ell^k - 1} \chi_e(a \xi^i)$. -/
noncomputable def xiSum (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq] (α : Fqˣ) (a : Fq) : ℂ :=
  ∑ i ∈ Finset.range (2 * ℓ ^ k),
    AddChar.FiniteField.stdAddChar Fq (a * (xiElem p ℓ k α : Fq) ^ i)

/-- Unfolding lemma for `xiSum`. -/
theorem xiSum_def (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq] (α : Fqˣ) (a : Fq) :
    xiSum p ℓ k α a =
      ∑ i ∈ Finset.range (2 * ℓ ^ k),
        AddChar.FiniteField.stdAddChar Fq (a * (xiElem p ℓ k α : Fq) ^ i) :=
  (rfl)

/-- The auxiliary character sum
$w(u, b) = \sum_{z \in \mathbb{F}_p^*} \zeta_p^{-uz} S_{2\ell^k}(z, b)$. -/
noncomputable def wSum (p ℓ k : ℕ) [NeZero p] {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (u : ZMod p) (b : Fq) : ℂ :=
  ∑ z ∈ Finset.univ.erase (0 : ZMod p),
    ZMod.stdAddChar (-u * z) * weilSum p ℓ k (algebraMap (ZMod p) Fq z) b

/-- Unfolding lemma for `wSum`. -/
theorem wSum_def (p ℓ k : ℕ) [NeZero p] {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (u : ZMod p) (b : Fq) :
    wSum p ℓ k u b =
      ∑ z ∈ Finset.univ.erase (0 : ZMod p),
        ZMod.stdAddChar (-u * z) * weilSum p ℓ k (algebraMap (ZMod p) Fq z) b :=
  (rfl)

/-- Equality between the canonical additive character `AddChar.FiniteField.stdAddChar` and
`ZMod.stdAddChar ∘ Algebra.trace (ZMod p) Fq`. -/
theorem stdAddChar_eq_zmod_trace {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Finite Fq]
    [CharP Fq p] [instA : Algebra (ZMod p) Fq] (x : Fq) :
    AddChar.FiniteField.stdAddChar Fq x = ZMod.stdAddChar (Algebra.trace (ZMod p) Fq x) := by
  rw [AddChar.FiniteField.stdAddChar_eq_traceAddChar Fq p, FiniteField.traceAddChar_apply]
  congr 1
  have hsub : ZMod.algebra Fq p = instA := Subsingleton.elim _ _
  cases hsub
  rfl

/-! ### 3. Defining Sets, Linear Codes, and Lidl–Niederreiter Bridges -/

/-- The first defining set $D_u = \{(x, y) \in \mathbb{F}_q^2 \setminus \{(0, 0)\} :
\mathrm{Tr}_1^e(x + y^N) = u\}$. -/
noncomputable def definingSetD1 (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (u : ZMod p) : Finset (Fq × Fq) :=
  ((Finset.univ : Finset (Fq × Fq)).erase (0, 0)).filter
    (fun xy ↦ Algebra.trace (ZMod p) Fq (xy.1 + xy.2 ^ expN p ℓ k) = u)

/-- Unfolding lemma for `definingSetD1`. -/
theorem definingSetD1_def (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (u : ZMod p) :
    definingSetD1 p ℓ k (Fq := Fq) u =
      ((Finset.univ : Finset (Fq × Fq)).erase (0, 0)).filter
        (fun xy ↦ Algebra.trace (ZMod p) Fq (xy.1 + xy.2 ^ expN p ℓ k) = u) :=
  (rfl)

@[simp, grind =]
theorem mem_definingSetD1_iff {p ℓ k : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] {u : ZMod p} {xy : Fq × Fq} :
    xy ∈ definingSetD1 p ℓ k (Fq := Fq) u ↔
      xy ≠ (0, 0) ∧ Algebra.trace (ZMod p) Fq (xy.1 + xy.2 ^ expN p ℓ k) = u := by
  simp [definingSetD1_def]

/-- The second defining set $D' = \{(x, y) \in \mathbb{F}_q^2 \setminus \{(0, 0)\} :
f(x) + \mathrm{Tr}_1^e(y^N) = 0\}$. -/
noncomputable def definingSetD2 (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (f : Fq → ZMod p) : Finset (Fq × Fq) :=
  ((Finset.univ : Finset (Fq × Fq)).erase (0, 0)).filter
    (fun xy ↦ f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k) = 0)

/-- Unfolding lemma for `definingSetD2`. -/
theorem definingSetD2_def (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (f : Fq → ZMod p) :
    definingSetD2 p ℓ k (Fq := Fq) f =
      ((Finset.univ : Finset (Fq × Fq)).erase (0, 0)).filter
        (fun xy ↦ f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k) = 0) :=
  (rfl)

@[simp, grind =]
theorem mem_definingSetD2_iff {p ℓ k : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] {f : Fq → ZMod p} {xy : Fq × Fq} :
    xy ∈ definingSetD2 p ℓ k (Fq := Fq) f ↔
      xy ≠ (0, 0) ∧ f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k) = 0 := by
  simp [definingSetD2_def]

/-- The encoding $\mathbb{F}_p$-linear map $(\gamma, \delta) \mapsto
(\mathrm{Tr}_1^e(\gamma x + \delta y))_{(x, y) \in D}$. -/
noncomputable def tracePairMap (p : ℕ) {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq]
    (D : Finset (Fq × Fq)) : (Fq × Fq) →ₗ[ZMod p] (↥D → ZMod p) where
  toFun gd xy := Algebra.trace (ZMod p) Fq (gd.1 * xy.1.1 + gd.2 * xy.1.2)
  map_add' gd₁ gd₂ := by
    ext xy
    change Algebra.trace (ZMod p) Fq ((gd₁.1 + gd₂.1) * xy.1.1 + (gd₁.2 + gd₂.2) * xy.1.2) =
      Algebra.trace (ZMod p) Fq (gd₁.1 * xy.1.1 + gd₁.2 * xy.1.2) +
        Algebra.trace (ZMod p) Fq (gd₂.1 * xy.1.1 + gd₂.2 * xy.1.2)
    rw [add_mul, add_mul, add_add_add_comm, map_add]
  map_smul' c gd := by
    ext xy
    change Algebra.trace (ZMod p) Fq ((c • gd.1) * xy.1.1 + (c • gd.2) * xy.1.2) =
      c * Algebra.trace (ZMod p) Fq (gd.1 * xy.1.1 + gd.2 * xy.1.2)
    rw [smul_mul_assoc, smul_mul_assoc, ← smul_add, map_smul, smul_eq_mul]

@[simp, grind =]
theorem tracePairMap_apply (p : ℕ) {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq]
    (D : Finset (Fq × Fq)) (gd : Fq × Fq) (xy : ↥D) :
    tracePairMap p D gd xy = Algebra.trace (ZMod p) Fq (gd.1 * xy.1.1 + gd.2 * xy.1.2) :=
  (rfl)

/-- The linear code $\mathcal{C}_D$ as a `TauCeti.LinearCode (ZMod p) ↥D`. -/
noncomputable def tracePairCode (p : ℕ) {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq]
    (D : Finset (Fq × Fq)) : TauCeti.LinearCode (ZMod p) ↥D :=
  LinearMap.range (tracePairMap p D)

/-- Unfolding lemma for `tracePairCode`. -/
theorem tracePairCode_def (p : ℕ) {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq]
    (D : Finset (Fq × Fq)) :
    tracePairCode p D = LinearMap.range (tracePairMap p D) := (rfl)

@[simp, grind =]
theorem mem_tracePairCode_iff {p : ℕ} {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq]
    {D : Finset (Fq × Fq)} {c : ↥D → ZMod p} :
    c ∈ tracePairCode p D ↔ ∃ γ δ : Fq, tracePairMap p D (γ, δ) = c := by
  simp [tracePairCode_def, LinearMap.mem_range, Prod.exists]

/-- Zero-coordinate count $N_{\gamma, \delta}^{(1)}$ inside $D_u$. -/
noncomputable def countCodewordZero1 (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (u : ZMod p) (γ δ : Fq) : ℕ :=
  #{xy ∈ definingSetD1 p ℓ k (Fq := Fq) u |
    Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0}

/-- Unfolding lemma for `countCodewordZero1`. -/
theorem countCodewordZero1_def (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (u : ZMod p) (γ δ : Fq) :
    countCodewordZero1 p ℓ k u γ δ =
      #{xy ∈ definingSetD1 p ℓ k (Fq := Fq) u |
        Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0} :=
  (rfl)

/-- Zero-coordinate count $N_{\gamma, \delta}^{(2)}$ inside $D'$. -/
noncomputable def countCodewordZero2 (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (f : Fq → ZMod p) (γ δ : Fq) : ℕ :=
  #{xy ∈ definingSetD2 p ℓ k (Fq := Fq) f |
    Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0}

/-- Unfolding lemma for `countCodewordZero2`. -/
theorem countCodewordZero2_def (p ℓ k : ℕ) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (f : Fq → ZMod p) (γ δ : Fq) :
    countCodewordZero2 p ℓ k f γ δ =
      #{xy ∈ definingSetD2 p ℓ k (Fq := Fq) f |
        Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0} :=
  (rfl)

/-- Hamming weight formula $\mathrm{wt}(c(\gamma, \delta)) = |D| - N_{\gamma,\delta}$. -/
theorem hammingNorm_tracePairMap_eq_card_sub {p : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] [DecidableEq (ZMod p)] (D : Finset (Fq × Fq)) (γ δ : Fq) :
    hammingNorm (tracePairMap p D (γ, δ)) =
      D.card - #{xy ∈ D | Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0} := by
  classical
  rw [hammingNorm]
  have hpart := Finset.card_filter_add_card_filter_not (s := D)
    (fun xy : Fq × Fq ↦ Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0)
  have h1 : #{xy : ↥D | tracePairMap p D (γ, δ) xy ≠ 0} =
      #{xy ∈ D | ¬ Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0} := by
    refine Finset.card_bij (fun xy _ ↦ xy.1) (fun xy hxy ↦ ?_)
      (fun a _ b _ h ↦ Subtype.ext h) (fun xy hxy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, tracePairMap_apply] at hxy
      exact Finset.mem_filter.mpr ⟨xy.2, hxy⟩
    · simp only [Finset.mem_filter] at hxy
      exact ⟨⟨xy, hxy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.2⟩, rfl⟩
  rw [h1]
  omega

/-- Dimension of `tracePairCode p D` when `tracePairMap p D` has trivial kernel. -/
theorem finrank_tracePairCode_eq {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (D : Finset (Fq × Fq))
    (hinj : ∀ γ δ : Fq, (γ, δ) ≠ (0, 0) → tracePairMap p D (γ, δ) ≠ 0) :
    Module.finrank (ZMod p) (tracePairCode p D) = 2 * eTot ℓ k := by
  have hker : LinearMap.ker (tracePairMap p D) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨γ, δ⟩ hmem
    by_contra hne
    exact hinj γ δ hne (LinearMap.mem_ker.mp hmem)
  have heq := LinearEquiv.ofInjective (tracePairMap p D) (LinearMap.ker_eq_bot.mp hker)
  rw [tracePairCode_def, ← heq.finrank_eq, Module.finrank_prod,
    finrank_zmod_eq_eTot hcard, two_mul]

/-- Weight distribution of `tracePairCode p D` expressed as codeword preimage counts when
`tracePairMap p D` is injective. -/
theorem weightDistribution_tracePairCode_eq {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] [DecidableEq (ZMod p)] (D : Finset (Fq × Fq))
    (hinj : ∀ γ δ : Fq, (γ, δ) ≠ (0, 0) → tracePairMap p D (γ, δ) ≠ 0) (w : ℕ) :
    (tracePairCode p D : Set (↥D → ZMod p)).weightDistribution w =
      #{gd : Fq × Fq | hammingNorm (tracePairMap p D gd) = w} := by
  classical
  have hfin : (tracePairCode p D : Set (↥D → ZMod p)).Finite := Set.toFinite _
  rw [Set.weightDistribution_eq_card_filter hfin]
  have hinj_map : Function.Injective (tracePairMap p D) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨γ, δ⟩ hmem
    by_contra hne
    exact hinj γ δ hne (LinearMap.mem_ker.mp hmem)
  symm
  refine Finset.card_bij (fun gd _ ↦ tracePairMap p D gd)
    (fun gd hgd ↦ ?_) (fun a _ b _ h ↦ hinj_map h) (fun c hc ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgd
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe,
      mem_tracePairCode_iff]
    exact ⟨⟨gd.1, gd.2, rfl⟩, hgd⟩
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe,
      mem_tracePairCode_iff] at hc
    rcases hc with ⟨⟨γ, δ, rfl⟩, hc⟩
    exact ⟨(γ, δ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩

/-- Lidl–Niederreiter Theorem 5.15 (`ssec2.1`) in terms of `sqrtPStar`. -/
theorem gaussSum_quadraticChar_eq_paper {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p]
    (hcard : Fintype.card Fq = p ^ m) :
    gaussSum ((quadraticChar Fq).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar Fq) = (-1 : ℂ) ^ (m - 1) * sqrtPStar p ^ m := by
  rw [FiniteField.gaussSum_quadraticChar_stdAddChar_of_card_eq_pow hp2 hcard, hcard,
    sqrtPStar_def, mul_pow, ← pow_mul, ← Complex.ofReal_pow]
  have hsqrt : (Real.sqrt p : ℝ) ^ m = Real.sqrt ((p ^ m : ℕ) : ℝ) := by
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _),
      ← pow_two, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p),
      Nat.cast_pow]
  rw [hsqrt, mul_assoc]

/-- Lidl–Niederreiter Theorem 5.33 (`Le6`) for quadratic polynomial additive character sums. -/
theorem sum_quadratic_eq_paper {p : ℕ} (hp2 : p ≠ 2)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p]
    {r₂ : Fq} (hr₂ : r₂ ≠ 0) (r₁ r₀ : Fq) :
    ∑ x : Fq, AddChar.FiniteField.stdAddChar Fq (r₂ * x ^ 2 + r₁ * x + r₀) =
      AddChar.FiniteField.stdAddChar Fq (r₀ - r₁ ^ 2 * (4 * r₂)⁻¹) *
        (quadraticChar Fq r₂ : ℂ) *
        gaussSum ((quadraticChar Fq).ringHomComp (Int.castRingHom ℂ))
          (AddChar.FiniteField.stdAddChar Fq) := by
  have hchar : ringChar Fq ≠ 2 := by rw [ringChar.eq Fq p]; exact hp2
  exact FiniteField.sum_addChar_quadratic_of_odd hchar
    (AddChar.FiniteField.isPrimitive_stdAddChar Fq) hr₂ r₁ r₀

end Papers.arxiv_2510_25578
