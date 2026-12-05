module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Principal Non-singularity of
   Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and $\mathbb Z_2^k \times \mathbb Z_q$",
   arXiv:2505.01189, https://arxiv.org/abs/2505.01189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Root Multiplicity vs. Sparsity for Polynomials over Integral Domains

Formalization of Lemma 1 from Weiqi Zhou, *Principal Non-singularity of
Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and $\mathbb Z_2^k \times \mathbb Z_q$*
(`arXiv:2505.01189`), originally due to P. Frenkel (2003, Lemma 2).

## Main declarations

- `rootMultiplicity_lt_support_card`: if `D` is an integral domain, `p : D[X]` is non-zero,
  `a ≠ 0` in `D`, and either `ringChar D = 0` or `p.natDegree < ringChar D`, then the
  multiplicity of `a` as a root of `p` is strictly less than the number of non-zero coefficients
  of `p`.
- `lt_support_card_of_X_sub_C_pow_dvd`: equivalent divisibility form `(X - C a) ^ m ∣ p → m < h`.
- `not_rootMultiplicity_lt_support_card_at_zero`,
  `not_rootMultiplicity_lt_support_card_char_three`: sharpness witnesses showing that `a ≠ 0`
  and the degree bound `< ringChar D` cannot be omitted.

## Source correspondence

Corresponds to `fpq.tex`, Section 2, Lemma 1.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2505_01189

section MultiplicityBound

variable {D : Type*} [CommRing D] [IsDomain D]

omit [IsDomain D] in
private lemma support_card_X_pow_mul (s : ℕ) {p : D[X]} :
    (X ^ s * p).support.card = p.support.card := by
  have hinj : Function.Injective (· + s) := add_left_injective s
  have hsupp : (X ^ s * p).support = p.support.map ⟨(· + s), hinj⟩ := by
    ext k
    simp only [mem_support_iff, coeff_X_pow_mul', Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hk
      split_ifs at hk with hsk
      · refine ⟨k - s, hk, Nat.sub_add_cancel hsk⟩
      · exact absurd rfl hk
    · rintro ⟨j, hj, rfl⟩
      split_ifs with hsk
      · rw [Nat.add_sub_cancel]; exact hj
      · exact absurd (Nat.le_add_left s j) hsk
  rw [hsupp, Finset.card_map]

private lemma rootMultiplicity_X_pow_mul {a : D} (ha : a ≠ 0) (s : ℕ) {p : D[X]} (hp : p ≠ 0) :
    (X ^ s * p).rootMultiplicity a = p.rootMultiplicity a := by
  have hXs : (X : D[X]) ^ s ≠ 0 := pow_ne_zero s X_ne_zero
  have hzero : (X ^ s : D[X]).rootMultiplicity a = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    rw [Nat.succ_le_iff.symm, le_rootMultiplicity_iff hXs] at hpos
    have heval : ((X ^ s : D[X])).eval a = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hpos (by simp)
    simp only [eval_pow, eval_X] at heval
    exact pow_ne_zero s ha heval
  rw [rootMultiplicity_mul (mul_ne_zero hXs hp), hzero, zero_add]

omit [IsDomain D] in
private lemma support_card_derivative_le_of_coeff_zero_ne {p : D[X]} (h0 : p.coeff 0 ≠ 0) :
    (derivative p).support.card + 1 ≤ p.support.card := by
  have hmem0 : (0 : ℕ) ∈ p.support := mem_support_iff.mpr h0
  have hsub : (derivative p).support ⊆ (p.support.erase 0).image (· - 1) := by
    intro k hk
    rw [mem_support_iff, coeff_derivative] at hk
    have hk1 : p.coeff (k + 1) ≠ 0 := fun h ↦ hk (by simp [h])
    refine Finset.mem_image.mpr ⟨k + 1, ?_, Nat.add_sub_cancel k 1⟩
    exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, mem_support_iff.mpr hk1⟩
  calc
    (derivative p).support.card + 1
      ≤ ((p.support.erase 0).image (· - 1)).card + 1 :=
        Nat.add_le_add_right (Finset.card_le_card hsub) 1
    _ ≤ (p.support.erase 0).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = p.support.card := Finset.card_erase_add_one hmem0

omit [IsDomain D] in
private lemma natCast_ne_zero_of_lt_char {n : ℕ} (hn : n ≠ 0)
    (hchar : ringChar D = 0 ∨ n < ringChar D) : (n : D) ≠ 0 := by
  rcases hchar with h0 | hlt
  · have : CharP D 0 := h0 ▸ inferInstance
    have : CharZero D := CharP.charP_to_charZero D
    exact Nat.cast_ne_zero.mpr hn
  · rw [Ne, CharP.cast_eq_zero_iff D (ringChar D)]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hlt

private lemma rootMultiplicity_derivative_eq_sub_one {p : D[X]} (hp : p ≠ 0) {a : D}
    {m : ℕ} (hm : p.rootMultiplicity a = m + 1)
    (hm_cast : ((m + 1 : ℕ) : D) ≠ 0) :
    (derivative p).rootMultiplicity a = m := by
  obtain ⟨r, hr_eq, hr_ndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  rw [hm] at hr_eq
  have hr_eval : r.eval a ≠ 0 := fun h ↦ hr_ndvd (dvd_iff_isRoot.mpr h)
  let q := C ((m + 1 : ℕ) : D) * r + (X - C a) * derivative r
  have hderiv : derivative p = (X - C a) ^ m * q := by
    dsimp [q]
    rw [hr_eq, derivative_mul, derivative_X_sub_C_pow]
    simp only [Nat.add_sub_cancel]
    ring
  have hq_eval : q.eval a ≠ 0 := by
    simp only [q, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero hm_cast hr_eval
  have hd_ne : derivative p ≠ 0 := by
    intro hd0
    have hprod0 : (X - C a) ^ m * q = 0 := hderiv.symm.trans hd0
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · exact pow_ne_zero m (X_sub_C_ne_zero a) h1
    · exact hq_eval (by simp [h2])
  apply le_antisymm
  · rw [← Nat.lt_succ_iff, ← not_le, le_rootMultiplicity_iff hd_ne]
    intro hdvd
    rw [hderiv, pow_succ] at hdvd
    have hq_dvd : X - C a ∣ q :=
      (mul_dvd_mul_iff_left (pow_ne_zero m (X_sub_C_ne_zero a))).mp hdvd
    exact hq_eval (dvd_iff_isRoot.mp hq_dvd)
  · rw [le_rootMultiplicity_iff hd_ne]
    exact ⟨q, hderiv⟩

/-- **Frenkel's root-multiplicity sparsity bound (Lemma 1 / `\label{LmF1}`)**:
Let `D` be an integral domain and `p(x) ∈ D[x]` a non-zero polynomial. If `a ≠ 0` is an element
of `D` and either `ringChar D = 0` or `p.natDegree < ringChar D`, then the root multiplicity of
`a` in `p` is strictly less than the number of non-zero coefficients `p.support.card` of `p`. -/
theorem rootMultiplicity_lt_support_card {p : D[X]} (hp : p ≠ 0) {a : D} (ha : a ≠ 0)
    (hchar : ringChar D = 0 ∨ p.natDegree < ringChar D) :
    p.rootMultiplicity a < p.support.card := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    obtain ⟨q₀, hq₀_eq, hq₀_ndvd⟩ :=
      p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp (0 : D)
    simp only [map_zero, sub_zero] at hq₀_eq hq₀_ndvd
    have hq₀_ne : q₀ ≠ 0 := by
      rintro rfl
      simp [hp] at hq₀_eq
    have hq₀_coeff0 : q₀.coeff 0 ≠ 0 := fun hc0 ↦ hq₀_ndvd (X_dvd_iff.mpr hc0)
    have hq₀_deg : q₀.natDegree ≤ k := by
      rw [← hn, hq₀_eq, natDegree_mul (pow_ne_zero _ X_ne_zero) hq₀_ne, natDegree_X_pow]
      exact Nat.le_add_left _ _
    have hmult_eq : p.rootMultiplicity a = q₀.rootMultiplicity a := by
      rw [hq₀_eq, rootMultiplicity_X_pow_mul ha _ hq₀_ne]
    have hsupp_eq : p.support.card = q₀.support.card := by
      rw [hq₀_eq, support_card_X_pow_mul]
    rw [hmult_eq, hsupp_eq]
    cases hm : q₀.rootMultiplicity a with
    | zero =>
      exact Finset.card_pos.mpr (support_nonempty.mpr hq₀_ne)
    | succ m =>
      have hm_le_deg : m + 1 ≤ q₀.natDegree := by
        have hdvd : (X - C a) ^ (m + 1) ∣ q₀ := by
          rw [← hm]
          exact pow_rootMultiplicity_dvd q₀ a
        have hdeg := natDegree_le_of_dvd hdvd hq₀_ne
        simpa using hdeg
      have hdeg_pos : 1 ≤ q₀.natDegree := Nat.le_trans (Nat.le_add_left 1 m) hm_le_deg
      have hdeg_ne : q₀.natDegree ≠ 0 := by omega
      have hchar_q₀ : ringChar D = 0 ∨ q₀.natDegree < ringChar D :=
        hchar.imp id fun hlt ↦ lt_of_le_of_lt (hn ▸ hq₀_deg) hlt
      have hm_cast : ((m + 1 : ℕ) : D) ≠ 0 :=
        natCast_ne_zero_of_lt_char (Nat.succ_ne_zero m)
          (hchar_q₀.imp id fun hlt ↦ lt_of_le_of_lt hm_le_deg hlt)
      have hdeg_cast : ((q₀.natDegree : ℕ) : D) ≠ 0 :=
        natCast_ne_zero_of_lt_char hdeg_ne hchar_q₀
      have hd_ne : derivative q₀ ≠ 0 := by
        intro hd0
        have hlc : (derivative q₀).coeff (q₀.natDegree - 1) = 0 := by simp [hd0]
        rw [coeff_derivative, Nat.sub_add_cancel hdeg_pos,
          Nat.cast_sub hdeg_pos, Nat.cast_one, sub_add_cancel] at hlc
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr hq₀_ne) hdeg_cast hlc
      have hd_deg_lt : (derivative q₀).natDegree < k :=
        lt_of_lt_of_le (natDegree_derivative_lt hdeg_ne) hq₀_deg
      have hd_char : ringChar D = 0 ∨ (derivative q₀).natDegree < ringChar D :=
        hchar_q₀.imp id fun hlt ↦ lt_trans (natDegree_derivative_lt hdeg_ne) hlt
      have hd_mult : (derivative q₀).rootMultiplicity a = m :=
        rootMultiplicity_derivative_eq_sub_one hq₀_ne hm hm_cast
      have ih_res : m < (derivative q₀).support.card := by
        rw [← hd_mult]
        exact ih (derivative q₀).natDegree hd_deg_lt hd_ne hd_char rfl
      have hsupp_le := support_card_derivative_le_of_coeff_zero_ne hq₀_coeff0
      omega

/-- Divisibility form of `rootMultiplicity_lt_support_card`: if `(X - C a) ^ m ∣ p` for `p ≠ 0`
and `a ≠ 0` under the characteristic bound, then `m < p.support.card`. -/
theorem lt_support_card_of_X_sub_C_pow_dvd {p : D[X]} (hp : p ≠ 0) {a : D} (ha : a ≠ 0)
    (hchar : ringChar D = 0 ∨ p.natDegree < ringChar D)
    {m : ℕ} (hdvd : (X - C a) ^ m ∣ p) :
    m < p.support.card :=
  lt_of_le_of_lt ((le_rootMultiplicity_iff hp).mpr hdvd)
    (rootMultiplicity_lt_support_card hp ha hchar)

end MultiplicityBound

/-! ### Sharpness witnesses for Lemma 1 -/

section Sharpness

/-- Sharpness witness 1: when `a = 0`, `p(x) = x` has root multiplicity `1` and `1` non-zero
coefficient, so `m < h` fails. -/
theorem not_rootMultiplicity_lt_support_card_at_zero :
    ¬ ((X : ℚ[X]).rootMultiplicity 0 < (X : ℚ[X]).support.card) := by
  simp

/-- Sharpness witness 2: in characteristic `3`, `p(x) = x ^ 3 - 1 = (x - 1) ^ 3` has `a = 1` of
multiplicity `3` and only `2` non-zero coefficients, so `m < h` fails when `natDegree p ≥ char`. -/
theorem not_rootMultiplicity_lt_support_card_char_three :
    let p : (ZMod 3)[X] := (X - 1) ^ 3
    ¬ (p.rootMultiplicity 1 < p.support.card) := by
  intro p
  have hm : p.rootMultiplicity 1 = 3 := by
    have h1 : (X - 1 : (ZMod 3)[X]) = X - C 1 := by simp
    simp [p, h1, rootMultiplicity_X_sub_C_pow]
  have hp : p = X ^ 3 - 1 := by
    dsimp [p]
    ring_nf
    have h3 : (3 : (ZMod 3)[X]) = 0 := by
      rw [show (3 : (ZMod 3)[X]) = C (3 : ZMod 3) from rfl,
        show (3 : ZMod 3) = 0 from by decide, map_zero]
    rw [h3]
    ring
  have hsupp : p.support.card ≤ 2 := by
    rw [hp]
    refine le_trans (Finset.card_le_card (t := ({0, 3} : Finset ℕ)) ?_) (by decide)
    intro k hk
    rw [mem_support_iff, coeff_sub, coeff_X_pow, coeff_one] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases eq_or_ne k 3 with rfl | hk3
      · simp
      · exfalso
        apply hk
        simp [hk0, hk3]
  omega

end Sharpness

end Papers.arxiv_2505_01189
