module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed L. Nadji, Moussa Ahmia, "On the
   arithmetic properties of partitions into parts simultaneously $4$-regular and $9$-distinct",
   arXiv:2506.07704, https://arxiv.org/abs/2506.07704. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Papers.arxiv_2506_07704.Dissections
public import Papers.arxiv_2506_07704.FiveDissection

/-!
# Sections 3 and 4: Infinite Families of Congruences Modulo $4$ and Modulo $6$

Formalizes Theorem 3.1 (`\label{teor43g}`, lines 218–277) and Theorem 4.1 (`\label{famcongmod6}`,
lines 281–315) of Nadji and Ahmia, *On the arithmetic properties of partitions into parts
simultaneously $4$-regular and $9$-distinct* (`arXiv:2506.07704`):
* `Papers.arxiv_2506_07704.rd_four_nine_mod_four_family` (Theorem 3.1): for any prime
  $p \equiv 3 \pmod{4}$, $\alpha \ge 0$, $n \ge 0$, and $1 \le i \le p - 1$,
  $\mathrm{RD}^{(4,9)}(12 p^{2\alpha+1}(pn + i) + p^{2\alpha+2} + 1) \equiv 0 \pmod{4}$.
* `Papers.arxiv_2506_07704.rd_four_nine_mod_six_family` (Theorem 4.1): for all $\alpha \ge 0$,
  $n \ge 0$, and $1 \le i \le 4$,
  $\mathrm{RD}^{(4,9)}(6 \cdot 5^{2\alpha+2} n + 6 \cdot 5^{2\alpha+1} i + 5^{2\alpha+2} + 1)
  \equiv 0 \pmod{6}$.
-/

@[expose] public section

namespace Papers.arxiv_2506_07704

open Finset PowerSeries

/-! ### Section 3: Congruences Modulo $4$ (Theorem 3.1) -/

section Section3

private lemma rd_four_nine_twelve_add_two_mod_four (n : ℕ) :
    (rd 4 9 (12 * n + 2) : ZMod 4) =
      2 * coeff n (eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 2) := by
  have heven := congrArg (PowerSeries.map (Int.castRingHom (ZMod 4))) (rd_four_nine_even_gf ℤ)
  have hmk : PowerSeries.map (Int.castRingHom (ZMod 4))
      (PowerSeries.mk fun k ↦ (rd 4 9 (2 * k) : ℤ)) =
      PowerSeries.mk fun k ↦ (rd 4 9 (2 * k) : ZMod 4) := by ext k; simp
  rw [hmk] at heven
  simp only [map_add, map_mul, map_pow, map_nsmul, map_X, map_eulerProd,
    map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 3 _ 9).mul (isUnit_eulerProd_pow 18 _ 5)),
    map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 3 _ 8).mul (isUnit_eulerProd_pow 18 _ 2)),
    map_ringInverse_of_isUnit _ (isUnit_eulerProd_pow 3 _ 7)] at heven
  have hfour0 : ((4 : ℕ) : ZMod 4) = 0 := rfl
  have hf18 : eulerProd (ZMod 4) 18 (NeZero.ne 18) ^ 2 =
      eulerProd (ZMod 4) 9 (NeZero.ne 9) ^ 4 := by
    simpa only [← pow_mul, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] using
      eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 2) (by decide : 1 ≤ 9)
  have hf6_2 : eulerProd (ZMod 4) 6 (NeZero.ne 6) ^ 2 =
      eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 4 := by
    simpa only [← pow_mul, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] using
      eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)
  have hf6_4 : eulerProd (ZMod 4) 6 (NeZero.ne 6) ^ 4 =
      eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 8 := by
    calc eulerProd (ZMod 4) 6 (NeZero.ne 6) ^ 4
        = (eulerProd (ZMod 4) 6 (NeZero.ne 6) ^ 2) ^ 2 := by ring
      _ = (eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 4) ^ 2 := by rw [hf6_2]
      _ = eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 8 := by ring
  set f3 := eulerProd (ZMod 4) 3 (NeZero.ne 3)
  set f6 := eulerProd (ZMod 4) 6 (NeZero.ne 6)
  set f9 := eulerProd (ZMod 4) 9 (NeZero.ne 9)
  set f18 := eulerProd (ZMod 4) 18 (NeZero.ne 18)
  have hmid : (2 : ℕ) • (X * (f6 ^ 6 * f9 ^ 4 * Ring.inverse (f3 ^ 8 * f18 ^ 2))) =
      X * expand 6 (NeZero.ne 6) ((2 : ℕ) • (eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 2)) := by
    dsimp only [f3, f6, f9, f18] at hf6_4 hf18 ⊢
    rw [map_nsmul, map_pow,
      expand_eulerProd_eq (NeZero.ne 6) (NeZero.ne 1) (NeZero.ne 6) (by decide)]
    refine ((isUnit_eulerProd_pow 3 (NeZero.ne 3) 8).mul
      (isUnit_eulerProd_pow 18 (NeZero.ne 18) 2)).mul_right_cancel ?_
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    have hL : 2 * (X * (eulerProd (ZMod 4) 6 (NeZero.ne 6) ^ 6 *
        eulerProd (ZMod 4) 9 (NeZero.ne 9) ^ 4 *
        Ring.inverse (eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 8 *
          eulerProd (ZMod 4) 18 (NeZero.ne 18) ^ 2))) *
        (eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 8 * eulerProd (ZMod 4) 18 (NeZero.ne 18) ^ 2) =
        2 * X * eulerProd (ZMod 4) 6 (NeZero.ne 6) ^ 2 *
          (eulerProd (ZMod 4) 6 (NeZero.ne 6) ^ 4) *
          eulerProd (ZMod 4) 9 (NeZero.ne 9) ^ 4 *
          ((eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 8 * eulerProd (ZMod 4) 18 (NeZero.ne 18) ^ 2) *
            Ring.inverse (eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 8 *
              eulerProd (ZMod 4) 18 (NeZero.ne 18) ^ 2)) := by ring
    rw [hL, Ring.mul_inverse_cancel _ ((isUnit_eulerProd_pow 3 (NeZero.ne 3) 8).mul
      (isUnit_eulerProd_pow 18 (NeZero.ne 18) 2)), mul_one, hf6_4, hf18]
    ring
  rw [hmid] at heven
  have hc := congrArg (coeff (6 * n + 1)) heven
  simp only [coeff_mk, map_add, nsmul_eq_mul, coeff_natCast_mul, hfour0, zero_mul, add_zero] at hc
  have hidx : 2 * (6 * n + 1) = 12 * n + 2 := by omega
  rw [hidx] at hc
  have h0 : coeff (6 * n + 1) (f6 ^ 7 * f9 ^ 7 * Ring.inverse (f3 ^ 9 * f18 ^ 5)) = 0 := by
    have hexp3 : f6 ^ 7 * f9 ^ 7 * Ring.inverse (f3 ^ 9 * f18 ^ 5) =
        expand 3 (NeZero.ne 3) (eulerProd (ZMod 4) 2 (NeZero.ne 2) ^ 7 *
          eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 7 *
          Ring.inverse (eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 9 *
            eulerProd (ZMod 4) 6 (NeZero.ne 6) ^ 5)) := by
      dsimp only [f3, f6, f9, f18]
      simp only [map_mul, map_pow,
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) (by decide),
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) (by decide),
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 1) (NeZero.ne 3) (by decide),
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) (by decide),
        expand_ringInverse_of_isUnit (NeZero.ne 3)
          ((isUnit_eulerProd_pow 1 (NeZero.ne 1) 9).mul (isUnit_eulerProd_pow 6 (NeZero.ne 6) 5))]
    rw [hexp3, coeff_expand]
    exact ite_eq_right_iff.mpr fun ⟨q, hq⟩ ↦ by omega
  have h1 : coeff (6 * n + 1) (X * expand 6 (NeZero.ne 6)
      (((2 : ℕ) : (ZMod 4)⟦X⟧) * eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 2)) =
      ((2 : ℕ) : ZMod 4) * coeff n (eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 2) := by
    rw [coeff_mul, Finset.sum_eq_single (1, 6 * n)]
    · simp only [coeff_X, ↓reduceIte, one_mul, coeff_expand, dvd_mul_right,
        Nat.mul_div_cancel_left n (by decide : 0 < 6), coeff_natCast_mul]
    · intro p hp hp1
      have hp' := Finset.mem_antidiagonal.mp hp
      have hp1' : p.1 ≠ 1 := fun h ↦ hp1 (Prod.ext h (by omega))
      simp [coeff_X, hp1']
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  rw [h0, zero_add, h1] at hc
  simpa only [Nat.cast_ofNat] using hc

private lemma sum_sq_six_mul_add_one_eq_zero_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) (hp5 : 5 ≤ p) {k m : ℤ}
    (hk : -((p : ℤ) - 1) / 2 ≤ k ∧ k ≤ ((p : ℤ) - 1) / 2)
    (hm : -((p : ℤ) - 1) / 2 ≤ m ∧ m ≤ ((p : ℤ) - 1) / 2)
    (hcong : (6 * k + 1) ^ 2 + (6 * m + 1) ^ 2 ≡ 0 [ZMOD p]) :
    k = pmPrimeShift p ∧ m = pmPrimeShift p := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (6 * (k : ZMod p) + 1) ^ 2 + (6 * (m : ZMod p) + 1) ^ 2 = 0 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hcong
    push_cast at h; exact h
  have hy0 : 6 * (m : ZMod p) + 1 = 0 := by
    by_contra hy
    have hsq : ((6 * (k : ZMod p) + 1) * (6 * (m : ZMod p) + 1)⁻¹) ^ 2 = -1 := by
      calc ((6 * (k : ZMod p) + 1) * (6 * (m : ZMod p) + 1)⁻¹) ^ 2
          = (6 * (k : ZMod p) + 1) ^ 2 * (6 * (m : ZMod p) + 1)⁻¹ ^ 2 := by ring
        _ = (-(6 * (m : ZMod p) + 1) ^ 2) * (6 * (m : ZMod p) + 1)⁻¹ ^ 2 := by
            linear_combination ((6 * (m : ZMod p) + 1)⁻¹) ^ 2 * hmod
        _ = -(((6 * (m : ZMod p) + 1) * (6 * (m : ZMod p) + 1)⁻¹) ^ 2) := by ring
        _ = -1 := by rw [mul_inv_cancel₀ hy, one_pow]
    have hex : IsSquare (-1 : ZMod p) := by
      refine ⟨(6 * (k : ZMod p) + 1) * (6 * (m : ZMod p) + 1)⁻¹, ?_⟩
      rw [← sq]
      exact hsq.symm
    rw [ZMod.exists_sq_eq_neg_one_iff] at hex
    omega
  have hx0 : 6 * (k : ZMod p) + 1 = 0 := by
    rw [hy0] at hmod
    have hsq : (6 * (k : ZMod p) + 1) ^ 2 = 0 := by linear_combination hmod
    exact sq_eq_zero_iff.mp hsq
  have hdvd_k : (p : ℤ) ∣ 6 * k + 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact hx0)
  have hdvd_m : (p : ℤ) ∣ 6 * m + 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact hy0)
  have hdvd_s : (p : ℤ) ∣ 6 * pmPrimeShift p + 1 := by
    rw [six_mul_pmPrimeShift_add_one hp hp5]
    split_ifs
    · exact dvd_refl _
    · exact dvd_neg.mpr (dvd_refl _)
  have hdiff_k : (p : ℤ) ∣ 6 * (k - pmPrimeShift p) := by
    have : 6 * (k - pmPrimeShift p) = (6 * k + 1) - (6 * pmPrimeShift p + 1) := by ring
    rw [this]; exact dvd_sub hdvd_k hdvd_s
  have hdiff_m : (p : ℤ) ∣ 6 * (m - pmPrimeShift p) := by
    have : 6 * (m - pmPrimeShift p) = (6 * m + 1) - (6 * pmPrimeShift p + 1) := by ring
    rw [this]; exact dvd_sub hdvd_m hdvd_s
  have hcop : IsCoprime (p : ℤ) 6 := by
    have hp1 : p ≠ 1 := hp.ne_one
    have hp2 : p ≠ 2 := by omega
    have hp3 : p ≠ 3 := by omega
    have hnat : Nat.Coprime p 6 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right]
      exact ⟨hp.coprime_iff_not_dvd.mpr fun h ↦
          hp2 ((Nat.Prime.dvd_iff_eq Nat.prime_two hp1).mp h).symm,
        hp.coprime_iff_not_dvd.mpr fun h ↦
          hp3 ((Nat.Prime.dvd_iff_eq Nat.prime_three hp1).mp h).symm⟩
    exact Nat.isCoprime_iff_coprime.mpr hnat
  have hpk : (p : ℤ) ∣ k - pmPrimeShift p := hcop.dvd_of_dvd_mul_left hdiff_k
  have hpm : (p : ℤ) ∣ m - pmPrimeShift p := hcop.dvd_of_dvd_mul_left hdiff_m
  have hs_bound : -((p : ℤ) - 1) / 2 ≤ pmPrimeShift p ∧ pmPrimeShift p ≤ ((p : ℤ) - 1) / 2 := by
    rw [pmPrimeShift_def]
    split_ifs with h1 <;> constructor <;> omega
  have hk_diff : -((p : ℤ) - 1) ≤ k - pmPrimeShift p ∧ k - pmPrimeShift p ≤ (p : ℤ) - 1 := by
    omega
  have hm_diff : -((p : ℤ) - 1) ≤ m - pmPrimeShift p ∧ m - pmPrimeShift p ≤ (p : ℤ) - 1 := by
    omega
  obtain ⟨rk, hrk⟩ := hpk
  obtain ⟨rm, hrm⟩ := hpm
  have hrk0 : rk = 0 := by nlinarith
  have hrm0 : rm = 0 := by nlinarith
  have hdk0 : k - pmPrimeShift p = 0 := by rw [hrk, hrk0, mul_zero]
  have hdm0 : m - pmPrimeShift p = 0 := by rw [hrm, hrm0, mul_zero]
  exact ⟨sub_eq_zero.mp hdk0, sub_eq_zero.mp hdm0⟩

private lemma coeff_eulerProd_one_sq_prime_step {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hp5 : 5 ≤ p) (N : ℕ) :
    coeff (p * N + (p ^ 2 - 1) / 12) (eulerProd ℤ 1 (NeZero.ne 1) ^ 2) =
      coeff N (expand p hp.ne_zero (eulerProd ℤ 1 (NeZero.ne 1) ^ 2)) := by
  have hdis := pentagonalSeries_prime_dissection ℤ hp hp5
  set s := pmPrimeShift p
  set shift := (p ^ 2 - 1) / 24
  have h24 : 24 * shift = p ^ 2 - 1 := by
    have hdvd : 24 ∣ p ^ 2 - 1 := by
      have hp3 : p ≠ 3 := by omega
      have hp_mod3 : p % 3 ≠ 0 := fun h ↦
        hp3 ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero h))
      have hp_mod12 : p % 12 = 7 ∨ p % 12 = 11 := by omega
      rcases hp_mod12 with h7 | h11
      · obtain ⟨q, rfl⟩ : ∃ q, p = 12 * q + 7 := ⟨p / 12, by omega⟩
        refine ⟨6 * q ^ 2 + 7 * q + 2, ?_⟩
        have h1 : (12 * q + 7) ^ 2 = 24 * (6 * q ^ 2 + 7 * q + 2) + 1 := by ring
        omega
      · obtain ⟨q, rfl⟩ : ∃ q, p = 12 * q + 11 := ⟨p / 12, by omega⟩
        refine ⟨6 * q ^ 2 + 11 * q + 5, ?_⟩
        have h1 : (12 * q + 11) ^ 2 = 24 * (6 * q ^ 2 + 11 * q + 5) + 1 := by ring
        omega
    exact Nat.mul_div_cancel' hdvd
  have h12 : (p ^ 2 - 1) / 12 = 2 * shift := by omega
  rw [h12]
  set I := (Finset.Icc (-((p : ℤ) - 1) / 2) (((p : ℤ) - 1) / 2)).erase s
  set term : ℤ → ℤ⟦X⟧ := fun k ↦
    k.negOnePow • ((X : ℤ⟦X⟧) ^ (k * (3 * k + 1) / 2).toNat *
      ramanujanF (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
        (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat))
  set diag : ℤ⟦X⟧ := s.negOnePow • ((X : ℤ⟦X⟧) ^ shift *
    expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (eulerProd ℤ 1 (NeZero.ne 1)))
  have hdis' : eulerProd ℤ 1 (NeZero.ne 1) = (∑ k ∈ I, term k) + diag := by
    rw [hdis]
    dsimp only [I, term, diag]
    have h1 : (1 - (p : ℤ)) = -((p : ℤ) - 1) := by ring
    rw [h1, ← expand_eulerProd_eq (pow_ne_zero 2 hp.ne_zero) (NeZero.ne 1)
      (pow_ne_zero 2 hp.ne_zero) (mul_one (p ^ 2))]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    have hp_eq : pentagonal (-k) = (k * (3 * k + 1) / 2).toNat := by
      rw [pentagonal_def]
      congr 2; ring
    exact congrArg (X ^ ·) hp_eq
  have hsq : eulerProd ℤ 1 (NeZero.ne 1) ^ 2 =
      (∑ k ∈ I, ∑ m ∈ I, term k * term m) +
      (2 : ℕ) • ((∑ k ∈ I, term k) * diag) + diag ^ 2 := by
    have hsq_sum : (∑ k ∈ I, term k) ^ 2 = ∑ k ∈ I, ∑ m ∈ I, term k * term m := by
      rw [sq, Finset.sum_mul_sum]
    rw [hdis', add_sq, hsq_sum]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  conv_lhs => rw [hsq, map_add, map_add]
  have hdiag_sq : coeff (p * N + 2 * shift) (diag ^ 2) =
      coeff N (expand p hp.ne_zero (eulerProd ℤ 1 (NeZero.ne 1) ^ 2)) := by
    dsimp only [diag]
    rw [Units.smul_def, zsmul_eq_mul, mul_pow]
    have hunit_sq : ((s.negOnePow : ℤ) : ℤ⟦X⟧) ^ 2 = 1 := by
      have h0 : ((s.negOnePow ^ 2 : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ) :=
        congrArg Units.val (Int.units_sq s.negOnePow)
      have h1 : (s.negOnePow : ℤ) ^ 2 = 1 := by
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h0
      rw [← Int.cast_pow, h1, Int.cast_one]
    rw [hunit_sq, one_mul, mul_pow, ← pow_mul, mul_comm shift 2,
      ← map_pow (expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero))]
    have hX : coeff (p * N + 2 * shift)
        ((X : ℤ⟦X⟧) ^ (2 * shift) *
          expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (eulerProd ℤ 1 (NeZero.ne 1) ^ 2)) =
        coeff (p * N)
          (expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (eulerProd ℤ 1 (NeZero.ne 1) ^ 2)) := by
      rw [coeff_mul, Finset.sum_eq_single (2 * shift, p * N)]
      · simp [coeff_X_pow]
      · intro ab hab hab_ne
        have hab' := Finset.mem_antidiagonal.mp hab
        have h1 : ab.1 ≠ 2 * shift := fun h ↦ hab_ne (Prod.ext h (by omega))
        simp [coeff_X_pow, h1]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    rw [hX, coeff_expand, coeff_expand]
    by_cases hpN : p ∣ N
    · have hp2N : p ^ 2 ∣ p * N := by
        obtain ⟨q, rfl⟩ := hpN
        exact ⟨q, by ring⟩
      have hdiv : p * N / p ^ 2 = N / p := by
        rw [sq, Nat.mul_div_mul_left _ _ hp.pos]
      simp [hpN, hp2N, hdiv]
    · have hp2N : ¬ p ^ 2 ∣ p * N := by
        intro h
        apply hpN
        obtain ⟨q, hq⟩ := h
        refine ⟨q, ?_⟩
        have hq' : p * N = p * (p * q) := by linarith [show p ^ 2 * q = p * (p * q) by ring]
        exact Nat.eq_of_mul_eq_mul_left hp.pos hq'
      simp [hpN, hp2N]
  have hterm_supp : ∀ k ∈ Finset.Icc (-((p : ℤ) - 1) / 2) (((p : ℤ) - 1) / 2),
      ∀ e : ℕ, coeff e (term k) ≠ 0 →
        (e : ℤ) ≡ k * (3 * k + 1) / 2 [ZMOD p] := by
    intro k hk e he
    rw [Finset.mem_Icc] at hk
    dsimp only [term] at he
    rw [Units.smul_def, zsmul_eq_mul, ← mul_assoc, coeff_mul] at he
    obtain ⟨ab, hab, hab0⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hab' := Finset.mem_antidiagonal.mp hab
    have hcoeff1 : coeff ab.1 (((k.negOnePow : ℤ) : ℤ⟦X⟧) *
        (X : ℤ⟦X⟧) ^ (k * (3 * k + 1) / 2).toNat) ≠ 0 :=
      left_ne_zero_of_mul hab0
    have ha1 : ab.1 = (k * (3 * k + 1) / 2).toNat := by
      rw [← map_intCast (PowerSeries.C (R := ℤ)), coeff_C_mul, coeff_X_pow] at hcoeff1
      by_contra hne
      simp [hne] at hcoeff1
    have hcoeff2 : coeff ab.2 (ramanujanF
        (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat)
        (-(X : ℤ⟦X⟧) ^ ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat)) ≠ 0 :=
      right_ne_zero_of_mul hab0
    set U := ((3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2).toNat
    set V := ((3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2).toNat
    have hp_odd : (p : ℤ) % 2 = 1 := by omega
    have hk2 : -((p : ℤ) - 1) ≤ 2 * k ∧ 2 * k ≤ (p : ℤ) - 1 := by omega
    have hpU : (p : ℤ) ∣ (U : ℤ) := by
      dsimp only [U]
      have hnonneg : 0 ≤ 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p := by nlinarith [hk2.1, hk2.2]
      have hnonneg_div : 0 ≤ (3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2 :=
        Int.ediv_nonneg hnonneg (by decide)
      have heven : (2 : ℤ) ∣ 3 * (p : ℤ) + (6 * k + 1) := by omega
      obtain ⟨c, hc⟩ := heven
      have hdiv2 : (3 * (p : ℤ) ^ 2 + (6 * k + 1) * p) / 2 = p * c := by
        have : 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p = (p * c) * 2 := by
          calc 3 * (p : ℤ) ^ 2 + (6 * k + 1) * p = (3 * (p : ℤ) + (6 * k + 1)) * p := by ring
            _ = (2 * c) * p := by rw [hc]
            _ = (p * c) * 2 := by ring
        rw [this, Int.mul_ediv_cancel _ (by decide)]
      rw [Int.toNat_of_nonneg hnonneg_div, hdiv2]
      exact dvd_mul_right _ _
    have hpV : (p : ℤ) ∣ (V : ℤ) := by
      dsimp only [V]
      have hnonneg : 0 ≤ 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p := by nlinarith [hk2.1, hk2.2]
      have hnonneg_div : 0 ≤ (3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2 :=
        Int.ediv_nonneg hnonneg (by decide)
      have heven : (2 : ℤ) ∣ 3 * (p : ℤ) - (6 * k + 1) := by omega
      obtain ⟨c, hc⟩ := heven
      have hdiv2 : (3 * (p : ℤ) ^ 2 - (6 * k + 1) * p) / 2 = p * c := by
        have : 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p = (p * c) * 2 := by
          calc 3 * (p : ℤ) ^ 2 - (6 * k + 1) * p = (3 * (p : ℤ) - (6 * k + 1)) * p := by ring
            _ = (2 * c) * p := by rw [hc]
            _ = (p * c) * 2 := by ring
        rw [this, Int.mul_ediv_cancel _ (by decide)]
      rw [Int.toNat_of_nonneg hnonneg_div, hdiv2]
      exact dvd_mul_right _ _
    have hp_ab2 : (p : ℤ) ∣ (ab.2 : ℤ) := by
      have hneg_pow : ∀ k n : ℕ, (-(X : ℤ⟦X⟧) ^ k) ^ n =
          (-1 : ℤ⟦X⟧) ^ n * (X : ℤ⟦X⟧) ^ (k * n) := by
        intro k' n; induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_succ, mul_add, mul_one, pow_add, ih]; ring
      rw [ramanujanF_def, coeff_mk, map_sum] at hcoeff2
      obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff2
      cases n with
      | ofNat m =>
        rw [QAnalogue.jacobiTerm_def] at hn
        dsimp only at hn
        rw [hneg_pow, hneg_pow] at hn
        have hexp_eq :
            ((-1 : ℤ⟦X⟧) ^ (m * (m + 1) / 2) * (X : ℤ⟦X⟧) ^ (U * (m * (m + 1) / 2))) *
              ((-1 : ℤ⟦X⟧) ^ (m * (m - 1) / 2) * (X : ℤ⟦X⟧) ^ (V * (m * (m - 1) / 2))) =
            ((-1 : ℤ) ^ (m * (m + 1) / 2 + m * (m - 1) / 2) : ℤ⟦X⟧) *
              (X : ℤ⟦X⟧) ^ (U * (m * (m + 1) / 2) + V * (m * (m - 1) / 2)) := by
          calc ((-1 : ℤ⟦X⟧) ^ (m * (m + 1) / 2) * (X : ℤ⟦X⟧) ^ (U * (m * (m + 1) / 2))) *
                  ((-1 : ℤ⟦X⟧) ^ (m * (m - 1) / 2) * (X : ℤ⟦X⟧) ^ (V * (m * (m - 1) / 2)))
              = ((-1 : ℤ⟦X⟧) ^ (m * (m + 1) / 2) * (-1 : ℤ⟦X⟧) ^ (m * (m - 1) / 2)) *
                  ((X : ℤ⟦X⟧) ^ (U * (m * (m + 1) / 2)) *
                    (X : ℤ⟦X⟧) ^ (V * (m * (m - 1) / 2))) := by ring
            _ = ((-1 : ℤ) ^ (m * (m + 1) / 2 + m * (m - 1) / 2) : ℤ⟦X⟧) *
                  (X : ℤ⟦X⟧) ^ (U * (m * (m + 1) / 2) + V * (m * (m - 1) / 2)) := by
                rw [← pow_add, ← pow_add]; push_cast; rfl
        rw [hexp_eq, ← map_intCast (PowerSeries.C (R := ℤ))] at hn
        simp only [← map_pow, coeff_C_mul, coeff_X_pow] at hn
        have hab2 : ab.2 = U * (m * (m + 1) / 2) + V * (m * (m - 1) / 2) := by
          by_contra hne
          simp [hne] at hn
        rw [hab2]
        push_cast
        exact dvd_add (dvd_mul_of_dvd_left hpU _) (dvd_mul_of_dvd_left hpV _)
      | negSucc m =>
        rw [QAnalogue.jacobiTerm_def] at hn
        dsimp only at hn
        rw [hneg_pow, hneg_pow] at hn
        have hexp_eq :
            ((-1 : ℤ⟦X⟧) ^ (m * (m + 1) / 2) * (X : ℤ⟦X⟧) ^ (U * (m * (m + 1) / 2))) *
              ((-1 : ℤ⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
                (X : ℤ⟦X⟧) ^ (V * ((m + 1) * (m + 2) / 2))) =
            ((-1 : ℤ) ^ (m * (m + 1) / 2 + (m + 1) * (m + 2) / 2) : ℤ⟦X⟧) *
              (X : ℤ⟦X⟧) ^ (U * (m * (m + 1) / 2) + V * ((m + 1) * (m + 2) / 2)) := by
          calc ((-1 : ℤ⟦X⟧) ^ (m * (m + 1) / 2) * (X : ℤ⟦X⟧) ^ (U * (m * (m + 1) / 2))) *
                  ((-1 : ℤ⟦X⟧) ^ ((m + 1) * (m + 2) / 2) *
                    (X : ℤ⟦X⟧) ^ (V * ((m + 1) * (m + 2) / 2)))
              = ((-1 : ℤ⟦X⟧) ^ (m * (m + 1) / 2) * (-1 : ℤ⟦X⟧) ^ ((m + 1) * (m + 2) / 2)) *
                  ((X : ℤ⟦X⟧) ^ (U * (m * (m + 1) / 2)) *
                    (X : ℤ⟦X⟧) ^ (V * ((m + 1) * (m + 2) / 2))) := by ring
            _ = ((-1 : ℤ) ^ (m * (m + 1) / 2 + (m + 1) * (m + 2) / 2) : ℤ⟦X⟧) *
                  (X : ℤ⟦X⟧) ^ (U * (m * (m + 1) / 2) + V * ((m + 1) * (m + 2) / 2)) := by
                rw [← pow_add, ← pow_add]; push_cast; rfl
        rw [hexp_eq, ← map_intCast (PowerSeries.C (R := ℤ))] at hn
        simp only [← map_pow, coeff_C_mul, coeff_X_pow] at hn
        have hab2 : ab.2 = U * (m * (m + 1) / 2) + V * ((m + 1) * (m + 2) / 2) := by
          by_contra hne
          simp [hne] at hn
        rw [hab2]
        push_cast
        exact dvd_add (dvd_mul_of_dvd_left hpU _) (dvd_mul_of_dvd_left hpV _)
    have ha1_int : (ab.1 : ℤ) = k * (3 * k + 1) / 2 := by
      rw [ha1]
      have htri_nonneg : 0 ≤ k * (3 * k + 1) / 2 := by
        refine Int.ediv_nonneg ?_ (by decide)
        rcases le_or_gt 0 k with hk0 | hk0
        · positivity
        · nlinarith
      exact Int.toNat_of_nonneg htri_nonneg
    have he_int : (e : ℤ) = k * (3 * k + 1) / 2 + (ab.2 : ℤ) := by
      have : e = ab.1 + ab.2 := hab'.symm
      omega
    rw [he_int]
    simpa only [add_zero] using Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.mpr hp_ab2)
  have hdiag_supp : ∀ e : ℕ, coeff e diag ≠ 0 →
      (e : ℤ) ≡ (shift : ℤ) [ZMOD p] := by
    intro e he
    dsimp only [diag] at he
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (PowerSeries.C (R := ℤ)), coeff_C_mul] at he
    have he' : coeff e ((X : ℤ⟦X⟧) ^ shift *
        expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (eulerProd ℤ 1 (NeZero.ne 1))) ≠ 0 :=
      right_ne_zero_of_mul he
    rw [coeff_mul] at he'
    obtain ⟨ab, hab, hab0⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
    have hab' := Finset.mem_antidiagonal.mp hab
    have ha1 : ab.1 = shift := by
      have h1 : coeff ab.1 ((X : ℤ⟦X⟧) ^ shift) ≠ 0 := left_ne_zero_of_mul hab0
      rw [coeff_X_pow] at h1
      by_contra hne
      simp [hne] at h1
    have ha2 : p ^ 2 ∣ ab.2 := by
      have h2 : coeff ab.2 (expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
          (eulerProd ℤ 1 (NeZero.ne 1))) ≠ 0 := right_ne_zero_of_mul hab0
      rw [coeff_expand] at h2
      by_contra hndvd
      simp [hndvd] at h2
    have hp_ab2 : (p : ℤ) ∣ (ab.2 : ℤ) := by
      have h1 : (p : ℤ) ^ 2 ∣ (ab.2 : ℤ) := by exact_mod_cast ha2
      exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h1
    have he_int : (e : ℤ) = (shift : ℤ) + (ab.2 : ℤ) := by
      have : e = ab.1 + ab.2 := hab'.symm
      omega
    rw [he_int]
    simpa only [add_zero] using Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.mpr hp_ab2)
  have hno_sol : ∀ {k m : ℤ},
      -((p : ℤ) - 1) / 2 ≤ k ∧ k ≤ ((p : ℤ) - 1) / 2 →
      -((p : ℤ) - 1) / 2 ≤ m ∧ m ≤ ((p : ℤ) - 1) / 2 →
      k * (3 * k + 1) / 2 + m * (3 * m + 1) / 2 ≡ 2 * (shift : ℤ) [ZMOD p] →
      k = s ∧ m = s := by
    intro k m hk hm hcong
    have hmul24 := hcong.mul_left 24
    have h2k : (2 : ℤ) ∣ k * (3 * k + 1) := by
      rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (3 * (r + r) + 1), by ring⟩
      · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩
    have h2m : (2 : ℤ) ∣ m * (3 * m + 1) := by
      rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (3 * (r + r) + 1), by ring⟩
      · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩
    have hLHS : 24 * (k * (3 * k + 1) / 2 + m * (3 * m + 1) / 2) =
        (6 * k + 1) ^ 2 + (6 * m + 1) ^ 2 - 2 := by
      obtain ⟨ak, hak⟩ := h2k
      obtain ⟨am, ham⟩ := h2m
      rw [hak, ham, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
      linarith [show 12 * (2 * ak + 2 * am) = 12 * (k * (3 * k + 1) + m * (3 * m + 1)) by linarith,
        show 12 * (k * (3 * k + 1) + m * (3 * m + 1)) =
          (6 * k + 1) ^ 2 + (6 * m + 1) ^ 2 - 2 by ring]
    have hRHS : 24 * (2 * (shift : ℤ)) = 2 * (p : ℤ) ^ 2 - 2 := by
      have h24z : (24 : ℤ) * (shift : ℤ) = (p : ℤ) ^ 2 - 1 := by
        have hp1 : 1 ≤ p ^ 2 := by nlinarith
        zify [hp1] at h24
        exact h24
      linarith
    rw [hLHS, hRHS] at hmul24
    have hsq : (6 * k + 1) ^ 2 + (6 * m + 1) ^ 2 ≡ 0 [ZMOD p] := by
      rw [Int.modEq_iff_dvd] at hmul24 ⊢
      obtain ⟨c, hc⟩ := hmul24
      refine ⟨c - 2 * (p : ℤ), ?_⟩
      linarith
    exact sum_sq_six_mul_add_one_eq_zero_of_mod_four_eq_three hp hp4 hp5 hk hm hsq
  have h1 : coeff (p * N + 2 * shift) (∑ k ∈ I, ∑ m ∈ I, term k * term m) = 0 := by
    rw [map_sum, Finset.sum_eq_zero]
    intro k hk
    rw [map_sum, Finset.sum_eq_zero]
    intro m hm
    by_contra hne0
    rw [coeff_mul] at hne0
    obtain ⟨ab, hab, hab0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hab' := Finset.mem_antidiagonal.mp hab
    have hk_icc := (Finset.mem_erase.mp hk).2
    have hm_icc := (Finset.mem_erase.mp hm).2
    have hck := hterm_supp k hk_icc ab.1 (left_ne_zero_of_mul hab0)
    have hcm := hterm_supp m hm_icc ab.2 (right_ne_zero_of_mul hab0)
    have hsum_mod : ((p * N + 2 * shift : ℕ) : ℤ) ≡
        k * (3 * k + 1) / 2 + m * (3 * m + 1) / 2 [ZMOD p] := by
      have : p * N + 2 * shift = ab.1 + ab.2 := hab'.symm
      rw [this]; push_cast
      exact hck.add hcm
    have h2s : ((p * N + 2 * shift : ℕ) : ℤ) ≡ 2 * (shift : ℤ) [ZMOD p] := by
      push_cast
      rw [Int.modEq_iff_dvd]
      exact ⟨-(N : ℤ), by ring⟩
    have hks := (hno_sol (Finset.mem_Icc.mp hk_icc) (Finset.mem_Icc.mp hm_icc)
      (hsum_mod.symm.trans h2s)).1
    exact (Finset.mem_erase.mp hk).1 hks
  have h2 : coeff (p * N + 2 * shift) ((2 : ℕ) • ((∑ k ∈ I, term k) * diag)) = 0 := by
    rw [nsmul_eq_mul, coeff_natCast_mul, mul_eq_zero]
    right
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_zero]
    intro k hk
    by_contra hne0
    rw [coeff_mul] at hne0
    obtain ⟨ab, hab, hab0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hab' := Finset.mem_antidiagonal.mp hab
    have hk_icc := (Finset.mem_erase.mp hk).2
    have hck := hterm_supp k hk_icc ab.1 (left_ne_zero_of_mul hab0)
    have hcd := hdiag_supp ab.2 (right_ne_zero_of_mul hab0)
    have hs_icc : -((p : ℤ) - 1) / 2 ≤ s ∧ s ≤ ((p : ℤ) - 1) / 2 := by
      dsimp only [s]
      rw [pmPrimeShift_def]
      split_ifs <;> constructor <;> omega
    have hshift_eq : (shift : ℤ) = s * (3 * s + 1) / 2 := by
      have hs24 : 24 * (s * (3 * s + 1) / 2) = (p : ℤ) ^ 2 - 1 := by
        have h2s : (2 : ℤ) ∣ s * (3 * s + 1) := by
          rcases Int.even_or_odd s with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨r * (3 * (r + r) + 1), by rw [hr]; ring⟩
          · exact ⟨(2 * r + 1) * (3 * r + 2), by rw [hr]; ring⟩
        obtain ⟨as, has⟩ := h2s
        rw [has, Int.mul_ediv_cancel_left _ (by decide)]
        have h6s := six_mul_pmPrimeShift_add_one hp hp5
        change 6 * s + 1 = _ at h6s
        split_ifs at h6s with hmod6
        · have : 12 * (s * (3 * s + 1)) = (6 * s + 1) ^ 2 - 1 := by ring
          rw [h6s] at this
          linarith [show 12 * (2 * as) = 12 * (s * (3 * s + 1)) by linarith]
        · have : 12 * (s * (3 * s + 1)) = (6 * s + 1) ^ 2 - 1 := by ring
          rw [h6s] at this
          linarith [show 12 * (2 * as) = 12 * (s * (3 * s + 1)) by linarith]
      have hp1 : 1 ≤ p ^ 2 := by nlinarith
      zify [hp1] at h24
      linarith
    have hsum_mod : ((p * N + 2 * shift : ℕ) : ℤ) ≡
        k * (3 * k + 1) / 2 + s * (3 * s + 1) / 2 [ZMOD p] := by
      have : p * N + 2 * shift = ab.1 + ab.2 := hab'.symm
      rw [this, ← hshift_eq]; push_cast
      exact hck.add hcd
    have h2s : ((p * N + 2 * shift : ℕ) : ℤ) ≡ 2 * (shift : ℤ) [ZMOD p] := by
      push_cast
      rw [Int.modEq_iff_dvd]
      exact ⟨-(N : ℤ), by ring⟩
    have hks := (hno_sol (Finset.mem_Icc.mp hk_icc) hs_icc (hsum_mod.symm.trans h2s)).1
    exact (Finset.mem_erase.mp hk).1 hks
  rw [h1, h2, hdiag_sq, zero_add, zero_add]

/-- **Theorem 3.1** (`\label{teor43g}`, lines 218–223):
for any prime $p \equiv 3 \pmod{4}$, $\alpha \ge 0$, $n \ge 0$, and $1 \le i \le p - 1$,
$\mathrm{RD}^{(4,9)}(12 p^{2\alpha+1}(pn + i) + p^{2\alpha+2} + 1) \equiv 0 \pmod{4}$. -/
theorem rd_four_nine_mod_four_family {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (α n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ p - 1) :
    rd 4 9 (12 * p ^ (2 * α + 1) * (p * n + i) + p ^ (2 * α + 2) + 1) ≡ 0 [MOD 4] := by
  by_cases hp3 : p = 3
  · subst hp3
    have hdvd6 : 6 ∣ 3 ^ (2 * α + 2) - 3 := by
      have hpow_eq : 3 ^ (2 * α + 2) = 3 * 3 ^ (2 * α + 1) := by
        rw [show 2 * α + 2 = (2 * α + 1) + 1 by omega, pow_succ']
      have hodd : Odd (3 ^ (2 * α + 1)) := Odd.pow (by decide)
      obtain ⟨k, hk⟩ := hodd
      refine ⟨k, ?_⟩
      omega
    have h6 : 6 * ((3 ^ (2 * α + 2) - 3) / 6) = 3 ^ (2 * α + 2) - 3 :=
      Nat.mul_div_cancel' hdvd6
    have hp3_le : 3 ≤ 3 ^ (2 * α + 2) := by
      have : 3 ^ 2 ≤ 3 ^ (2 * α + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hidx : 12 * 3 ^ (2 * α + 1) * (3 * n + i) + 3 ^ (2 * α + 2) + 1 =
        6 * (2 * 3 ^ (2 * α + 1) * (3 * n + i) + (3 ^ (2 * α + 2) - 3) / 6) + 4 := by
      zify [hp3_le] at h6 ⊢
      linear_combination -h6
    rw [hidx]
    exact rd_four_nine_six_add_four_mod_four _
  · have hp5 : 5 ≤ p := by
      have := hp.two_le
      omega
    set a : ℕ → ℤ := fun m ↦ coeff m (eulerProd ℤ 1 (NeZero.ne 1) ^ 2)
    have hstep1 : ∀ m : ℕ, a (p ^ 2 * m + (p ^ 2 - 1) / 12) = a m := by
      intro m
      dsimp only [a]
      have h := coeff_eulerProd_one_sq_prime_step hp hp4 hp5 (p * m)
      rw [← mul_assoc, ← sq] at h
      rw [h, coeff_expand]
      have hdvd : p ∣ p * m := dvd_mul_right p m
      simp [hdvd, Nat.mul_div_cancel_left m hp.pos]
    have hstep0 : ∀ m : ℕ, a (p ^ 2 * m + p * i + (p ^ 2 - 1) / 12) = 0 := by
      intro m
      dsimp only [a]
      have h := coeff_eulerProd_one_sq_prime_step hp hp4 hp5 (p * m + i)
      have hidx : p * (p * m + i) + (p ^ 2 - 1) / 12 =
          p ^ 2 * m + p * i + (p ^ 2 - 1) / 12 := by ring
      rw [hidx] at h
      rw [h, coeff_expand]
      have hndvd : ¬ p ∣ p * m + i := by
        intro hd
        have : p ∣ i := (Nat.dvd_add_right (dvd_mul_right p m)).mp hd
        have := Nat.le_of_dvd (by omega) this
        omega
      simp [hndvd]
    have hdvd24 : ∀ β : ℕ, 24 ∣ p ^ (2 * β) - 1 := by
      intro β
      have hp2_mod : p ^ 2 ≡ 1 [MOD 24] := by
        have hndvd3 : ¬ 3 ∣ p := fun h ↦ hp3 ((Nat.Prime.dvd_iff_eq hp (by decide)).mp h)
        have hm12 : p % 12 = 7 ∨ p % 12 = 11 := by omega
        rcases hm12 with h7 | h11
        · obtain ⟨q, rfl⟩ : ∃ q, p = 12 * q + 7 := ⟨p / 12, by omega⟩
          rw [Nat.ModEq]
          have : (12 * q + 7) ^ 2 = 24 * (6 * q ^ 2 + 7 * q + 2) + 1 := by ring
          omega
        · obtain ⟨q, rfl⟩ : ∃ q, p = 12 * q + 11 := ⟨p / 12, by omega⟩
          rw [Nat.ModEq]
          have : (12 * q + 11) ^ 2 = 24 * (6 * q ^ 2 + 11 * q + 5) + 1 := by ring
          omega
      have hpow := hp2_mod.pow β
      rw [← pow_mul, one_pow, Nat.ModEq] at hpow
      have hp1 : 1 ≤ p ^ (2 * β) := Nat.one_le_pow _ _ hp.pos
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hind : ∀ β m : ℕ, a (p ^ (2 * β) * m + (p ^ (2 * β) - 1) / 12) = a m := by
      intro β
      induction β with
      | zero => intro m; simp
      | succ β ih =>
        intro m
        have h12_1 : 12 * ((p ^ 2 - 1) / 12) = p ^ 2 - 1 :=
          Nat.mul_div_cancel' (dvd_trans (by decide : 12 ∣ 24) (hdvd24 1))
        have h12_b : 12 * ((p ^ (2 * β) - 1) / 12) = p ^ (2 * β) - 1 :=
          Nat.mul_div_cancel' (dvd_trans (by decide : 12 ∣ 24) (hdvd24 β))
        have h12_s : 12 * ((p ^ (2 * (β + 1)) - 1) / 12) = p ^ (2 * (β + 1)) - 1 :=
          Nat.mul_div_cancel' (dvd_trans (by decide : 12 ∣ 24) (hdvd24 (β + 1)))
        have hp1_1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
        have hp1_b : 1 ≤ p ^ (2 * β) := Nat.one_le_pow _ _ hp.pos
        have hp1_s : 1 ≤ p ^ (2 * (β + 1)) := Nat.one_le_pow _ _ hp.pos
        have hdecomp : p ^ (2 * (β + 1)) * m + (p ^ (2 * (β + 1)) - 1) / 12 =
            p ^ (2 * β) * (p ^ 2 * m + (p ^ 2 - 1) / 12) + (p ^ (2 * β) - 1) / 12 := by
          have h12eq : 12 * (p ^ (2 * (β + 1)) * m + (p ^ (2 * (β + 1)) - 1) / 12) =
              12 * (p ^ (2 * β) * (p ^ 2 * m + (p ^ 2 - 1) / 12) + (p ^ (2 * β) - 1) / 12) := by
            have hpow_split : (p : ℤ) ^ (2 * (β + 1)) = (p : ℤ) ^ (2 * β) * (p : ℤ) ^ 2 := by
              exact_mod_cast (show p ^ (2 * (β + 1)) = p ^ (2 * β) * p ^ 2 by
                rw [show 2 * (β + 1) = 2 * β + 2 by omega, pow_add])
            zify [hp1_1, hp1_b, hp1_s] at h12_1 h12_b h12_s ⊢
            linear_combination h12_s - (p : ℤ) ^ (2 * β) * h12_1 - h12_b +
              12 * (m : ℤ) * hpow_split + hpow_split
          omega
        rw [hdecomp, ih, hstep1]
    set M := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 12
    have haM : a M = 0 := by
      have h12_1 : 12 * ((p ^ 2 - 1) / 12) = p ^ 2 - 1 :=
        Nat.mul_div_cancel' (dvd_trans (by decide : 12 ∣ 24) (hdvd24 1))
      have h12_a : 12 * ((p ^ (2 * α) - 1) / 12) = p ^ (2 * α) - 1 :=
        Nat.mul_div_cancel' (dvd_trans (by decide : 12 ∣ 24) (hdvd24 α))
      have h12_s : 12 * ((p ^ (2 * α + 2) - 1) / 12) = p ^ (2 * α + 2) - 1 :=
        Nat.mul_div_cancel' (dvd_trans (by decide : 12 ∣ 24) (hdvd24 (α + 1)))
      have hp1_1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
      have hp1_a : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ hp.pos
      have hp1_s : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ _ hp.pos
      have hM_eq : M = p ^ (2 * α) * (p ^ 2 * n + p * i + (p ^ 2 - 1) / 12) +
          (p ^ (2 * α) - 1) / 12 := by
        dsimp only [M]
        have hpow_a2 : (p : ℤ) ^ (2 * α + 2) = (p : ℤ) ^ (2 * α) * (p : ℤ) ^ 2 := by
          exact_mod_cast (show p ^ (2 * α + 2) = p ^ (2 * α) * p ^ 2 by rw [← pow_add])
        have hpow_a1 : (p : ℤ) ^ (2 * α + 1) = (p : ℤ) ^ (2 * α) * (p : ℤ) := by
          exact_mod_cast (show p ^ (2 * α + 1) = p ^ (2 * α) * p by rw [pow_succ])
        have h12eq : 12 * (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 12) =
            12 * (p ^ (2 * α) * (p ^ 2 * n + p * i + (p ^ 2 - 1) / 12) +
              (p ^ (2 * α) - 1) / 12) := by
          zify [hp1_1, hp1_a, hp1_s] at h12_1 h12_a h12_s ⊢
          linear_combination h12_s - (p : ℤ) ^ (2 * α) * h12_1 - h12_a +
            12 * (n : ℤ) * hpow_a2 + 12 * (i : ℤ) * hpow_a1 + hpow_a2
        omega
      rw [hM_eq, hind α, hstep0]
    have hidx : 12 * p ^ (2 * α + 1) * (p * n + i) + p ^ (2 * α + 2) + 1 = 12 * M + 2 := by
      dsimp only [M]
      have h12_s : 12 * ((p ^ (2 * α + 2) - 1) / 12) = p ^ (2 * α + 2) - 1 :=
        Nat.mul_div_cancel' (dvd_trans (by decide : 12 ∣ 24) (hdvd24 (α + 1)))
      have hp1_s : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ _ hp.pos
      have hpow_a2 : (p : ℤ) ^ (2 * α + 2) = (p : ℤ) ^ (2 * α + 1) * (p : ℤ) := by
        exact_mod_cast (show p ^ (2 * α + 2) = p ^ (2 * α + 1) * p by rw [pow_succ])
      zify [hp1_s] at h12_s ⊢
      linear_combination -h12_s + 12 * (n : ℤ) * hpow_a2
    rw [hidx, Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz := rd_four_nine_twelve_add_two_mod_four M
    have hcast : coeff M (eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 2) = (a M : ZMod 4) := by
      dsimp only [a]
      have h1 : PowerSeries.map (Int.castRingHom (ZMod 4)) (eulerProd ℤ 1 (NeZero.ne 1) ^ 2) =
          eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 2 := by
        rw [map_pow, map_eulerProd]
      rw [← h1, coeff_map]
      simp
    push_cast
    rw [hz, hcast, haM, Int.cast_zero, mul_zero]

end Section3

/-! ### Section 4: Congruences Modulo $6$ (Theorem 4.1) -/

section Section4

private lemma two_mul_cast_zmod6_eq_of_cast_zmod3_eq {P Q : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod 3)) P =
      PowerSeries.map (Int.castRingHom (ZMod 3)) Q) :
    (2 : (ZMod 6)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 6)) P =
      (2 : (ZMod 6)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 6)) Q := by
  ext n
  have h3 := congrArg (coeff n) h
  simp only [coeff_map, eq_intCast] at h3
  have hdvd3 : (3 : ℤ) ∣ coeff n P - coeff n Q := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, sub_eq_zero]
    exact h3
  obtain ⟨c, hc⟩ := hdvd3
  have hdvd6 : (6 : ℤ) ∣ 2 * coeff n P - 2 * coeff n Q := ⟨c, by linarith⟩
  have h6 : ((2 * coeff n P - 2 * coeff n Q : ℤ) : ZMod 6) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mpr hdvd6
  rw [Int.cast_sub, sub_eq_zero] at h6
  simp only [coeff_ofNat_mul, coeff_map, eq_intCast]
  push_cast at h6
  exact h6

private lemma rd_four_nine_six_add_two_mod_six_gf :
    PowerSeries.mk (fun n ↦ (rd 4 9 (6 * n + 2) : ZMod 6)) =
      2 * eulerProd (ZMod 6) 1 (NeZero.ne 1) ^ 4 := by
  have h := rd_four_nine_six_add_two_gf (ZMod 6)
  have hf3_raw : (2 : (ZMod 6)⟦X⟧) * eulerProd (ZMod 6) 3 (NeZero.ne 3) =
      2 * eulerProd (ZMod 6) 1 (NeZero.ne 1) ^ 3 := by
    have h3 : PowerSeries.map (Int.castRingHom (ZMod 3)) (eulerProd ℤ 3 (NeZero.ne 3)) =
        PowerSeries.map (Int.castRingHom (ZMod 3)) (eulerProd ℤ 1 (NeZero.ne 1) ^ 3) := by
      simp only [map_pow, map_eulerProd]
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
    simpa only [map_pow, map_eulerProd] using two_mul_cast_zmod6_eq_of_cast_zmod3_eq h3
  have hf6_raw : (2 : (ZMod 6)⟦X⟧) * eulerProd (ZMod 6) 6 (NeZero.ne 6) =
      2 * eulerProd (ZMod 6) 2 (NeZero.ne 2) ^ 3 := by
    have h3 : PowerSeries.map (Int.castRingHom (ZMod 3)) (eulerProd ℤ 6 (NeZero.ne 6)) =
        PowerSeries.map (Int.castRingHom (ZMod 3)) (eulerProd ℤ 2 (NeZero.ne 2) ^ 3) := by
      simp only [map_pow, map_eulerProd]
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    simpa only [map_pow, map_eulerProd] using two_mul_cast_zmod6_eq_of_cast_zmod3_eq h3
  set f1 := eulerProd (ZMod 6) 1 (NeZero.ne 1)
  set f2 := eulerProd (ZMod 6) 2 (NeZero.ne 2)
  set f3 := eulerProd (ZMod 6) 3 (NeZero.ne 3)
  set f6 := eulerProd (ZMod 6) 6 (NeZero.ne 6)
  have hu1 : IsUnit f1 := isUnit_eulerProd (ZMod 6) 1 (NeZero.ne 1)
  have hu6 : IsUnit f6 := isUnit_eulerProd (ZMod 6) 6 (NeZero.ne 6)
  have hf3 : (2 : (ZMod 6)⟦X⟧) * f3 = 2 * f1 ^ 3 := hf3_raw
  have hf6 : (2 : (ZMod 6)⟦X⟧) * f6 = 2 * f2 ^ 3 := hf6_raw
  clear_value f1 f2 f3 f6
  rw [h, nsmul_eq_mul, Nat.cast_ofNat]
  refine ((hu1.pow 8).mul (hu6.pow 2)).mul_right_cancel ?_
  have hL : 2 * (f2 ^ 6 * f3 ^ 4 * Ring.inverse (f1 ^ 8 * f6 ^ 2)) * (f1 ^ 8 * f6 ^ 2) =
      f2 ^ 6 * f3 ^ 3 * (2 * f3) * ((f1 ^ 8 * f6 ^ 2) * Ring.inverse (f1 ^ 8 * f6 ^ 2)) := by ring
  rw [hL, Ring.mul_inverse_cancel _ ((hu1.pow 8).mul (hu6.pow 2)), mul_one, hf3]
  have hL2 : f2 ^ 6 * f3 ^ 3 * (2 * f1 ^ 3) =
      f1 ^ 3 * f3 ^ 2 * (2 * f3) * f2 ^ 6 := by ring
  rw [hL2, hf3]
  have hL3 : f1 ^ 3 * f3 ^ 2 * (2 * f1 ^ 3) * f2 ^ 6 =
      f1 ^ 6 * f3 * (2 * f3) * f2 ^ 6 := by ring
  rw [hL3, hf3]
  have hL4 : f1 ^ 6 * f3 * (2 * f1 ^ 3) * f2 ^ 6 =
      f1 ^ 9 * (2 * f3) * f2 ^ 6 := by ring
  rw [hL4, hf3]
  have hR : 2 * f1 ^ 4 * (f1 ^ 8 * f6 ^ 2) =
      f1 ^ 12 * f6 * (2 * f6) := by ring
  rw [hR, hf6]
  have hR2 : f1 ^ 12 * f6 * (2 * f2 ^ 3) =
      f1 ^ 12 * f2 ^ 3 * (2 * f6) := by ring
  rw [hR2, hf6]
  ring

private lemma rd_four_nine_thirty_add_twenty_six_mod_six (n : ℕ) :
    (rd 4 9 (30 * n + 26) : ZMod 6) =
      2 * coeff n (expand 5 (NeZero.ne 5) (eulerProd (ZMod 6) 1 (NeZero.ne 1) ^ 4)) := by
  have hgf := rd_four_nine_six_add_two_mod_six_gf
  have h5 := eulerProd_one_five_dissection (ZMod 6)
  obtain ⟨c, hcu, hc_eq⟩ := exists_expand_five_rogersRamanujanFiveInv (ZMod 6)
  set f1 := eulerProd (ZMod 6) 1 (NeZero.ne 1)
  set f5 := eulerProd (ZMod 6) 5 (NeZero.ne 5)
  set f25 := eulerProd (ZMod 6) 25 (NeZero.ne 25)
  set a : (ZMod 6)⟦X⟧ := rogersRamanujanFiveInv (ZMod 6)
  have ha_unit : IsUnit a := isUnit_rogersRamanujanFiveInv (ZMod 6)
  set b : (ZMod 6)⟦X⟧ := Ring.inverse a
  have hab : a * b = 1 := Ring.mul_inverse_cancel a ha_unit
  have ha_exp : a = expand 5 (NeZero.ne 5) c := hc_eq
  have hb_exp : b = expand 5 (NeZero.ne 5) (Ring.inverse c) := by
    dsimp only [b]
    rw [ha_exp, ← expand_ringInverse_of_isUnit (NeZero.ne 5) hcu]
  have hf25_4 : f25 ^ 4 = expand 5 (NeZero.ne 5) (f5 ^ 4) := by
    have h25 : f25 = expand 5 (NeZero.ne 5) f5 := by
      dsimp only [f25, f5]
      exact (expand_eulerProd_eq (NeZero.ne 5) (NeZero.ne 5) (NeZero.ne 25) (by decide)).symm
    rw [h25, ← map_pow]
  have hpow4 : (a - X - X ^ 2 * b) ^ 4 =
      a ^ 4 - 4 * a ^ 3 * X + 2 * a ^ 2 * X ^ 2 + 8 * a * X ^ 3 + X ^ 4 -
      8 * b * X ^ 5 + 2 * b ^ 2 * X ^ 6 + 4 * b ^ 3 * X ^ 7 + b ^ 4 * X ^ 8 := by
    have h0 : (a - X - X ^ 2 * b) ^ 4 =
        a ^ 4 - 4 * a ^ 3 * X + (6 * a ^ 2 - 4 * a ^ 2 * (a * b)) * X ^ 2 +
        (-4 * a + 12 * a * (a * b)) * X ^ 3 +
        (1 - 12 * (a * b) + 6 * (a * b) ^ 2) * X ^ 4 +
        (4 * b - 12 * b * (a * b)) * X ^ 5 +
        (6 * b ^ 2 - 4 * b ^ 2 * (a * b)) * X ^ 6 +
        4 * b ^ 3 * X ^ 7 + b ^ 4 * X ^ 8 := by ring
    rw [h0, hab]
    have h6 : (1 - 12 * 1 + 6 * 1 ^ 2 : (ZMod 6)⟦X⟧) = 1 := by
      have h0 : (1 - 12 * 1 + 6 * 1 ^ 2 : (ZMod 6)⟦X⟧) = PowerSeries.C (R := ZMod 6) (-5) := by
        simp only [map_neg, map_ofNat]; norm_num
      rw [h0, show (-5 : ZMod 6) = 1 by decide, map_one]
    rw [h6]
    ring
  have hf1_4 : f1 ^ 4 = expand 5 (NeZero.ne 5) (f5 ^ 4) * (a - X - X ^ 2 * b) ^ 4 := by
    have h5' : f1 = f25 * (a - X - X ^ 2 * b) := h5
    rw [h5', mul_pow, hf25_4]
  rw [hf1_4, hpow4] at hgf
  have hc := congrArg (coeff (5 * n + 4)) hgf
  simp only [coeff_mk] at hc
  have hidx : 6 * (5 * n + 4) + 2 = 30 * n + 26 := by omega
  rw [hidx] at hc
  have hexp_vanish : ∀ (r : ℕ) (C : (ZMod 6)⟦X⟧), r ≤ 8 → r ≠ 4 →
      coeff (5 * n + 4) (expand 5 (NeZero.ne 5) C * X ^ r) = 0 := by
    intro r C hr hr4
    rw [coeff_mul, Finset.sum_eq_zero]
    intro ab hab
    have hab' := Finset.mem_antidiagonal.mp hab
    by_cases hab2 : ab.2 = r
    · have hndvd : ¬ 5 ∣ ab.1 := by omega
      simp [coeff_expand, hndvd]
    · simp [coeff_X_pow, hab2]
  have hterm4 : coeff (5 * n + 4) (expand 5 (NeZero.ne 5) (f5 ^ 4) * X ^ 4) =
      coeff n (expand 5 (NeZero.ne 5) (f1 ^ 4)) := by
    have hf5_4 : f5 ^ 4 = expand 5 (NeZero.ne 5) (f1 ^ 4) := by
      dsimp only [f5, f1]
      rw [map_pow, expand_eulerProd_eq (NeZero.ne 5) (NeZero.ne 1) (NeZero.ne 5) (by decide)]
    rw [hf5_4, coeff_mul, Finset.sum_eq_single (5 * n, 4)]
    · simp only [coeff_X_pow, ↓reduceIte, mul_one, coeff_expand, dvd_mul_right,
        Nat.mul_div_cancel_left n (by decide : 0 < 5)]
    · intro ab hab hab_ne
      have hab' := Finset.mem_antidiagonal.mp hab
      have h2 : ab.2 ≠ 4 := fun h ↦ hab_ne (Prod.ext (by omega) h)
      simp [coeff_X_pow, h2]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  set E := expand 5 (NeZero.ne 5) (f5 ^ 4)
  have hexpand_rhs : 2 * (E * (a ^ 4 - 4 * a ^ 3 * X + 2 * a ^ 2 * X ^ 2 +
        8 * a * X ^ 3 + X ^ 4 - 8 * b * X ^ 5 + 2 * b ^ 2 * X ^ 6 + 4 * b ^ 3 * X ^ 7 +
        b ^ 4 * X ^ 8)) =
      2 * (E * a ^ 4 * X ^ 0) - 8 * (E * a ^ 3 * X ^ 1) + 4 * (E * a ^ 2 * X ^ 2) +
      16 * (E * a ^ 1 * X ^ 3) + 2 * (E * X ^ 4) - 16 * (E * b ^ 1 * X ^ 5) +
      4 * (E * b ^ 2 * X ^ 6) + 8 * (E * b ^ 3 * X ^ 7) + 2 * (E * b ^ 4 * X ^ 8) := by
    simp only [pow_zero, pow_one]; ring
  rw [hexpand_rhs] at hc
  have ha_pow : ∀ k : ℕ, ∃ C, E * a ^ k = expand 5 (NeZero.ne 5) C := by
    intro k
    dsimp only [E]
    rw [ha_exp, ← map_pow, ← map_mul]
    exact ⟨_, rfl⟩
  have hb_pow : ∀ k : ℕ, ∃ C, E * b ^ k = expand 5 (NeZero.ne 5) C := by
    intro k
    dsimp only [E]
    rw [hb_exp, ← map_pow, ← map_mul]
    exact ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ := ha_pow 4
  obtain ⟨C1, hC1⟩ := ha_pow 3
  obtain ⟨C2, hC2⟩ := ha_pow 2
  obtain ⟨C3, hC3⟩ := ha_pow 1
  obtain ⟨C5, hC5⟩ := hb_pow 1
  obtain ⟨C6, hC6⟩ := hb_pow 2
  obtain ⟨C7, hC7⟩ := hb_pow 3
  obtain ⟨C8, hC8⟩ := hb_pow 4
  rw [hC0, hC1, hC2, hC3, hC5, hC6, hC7, hC8] at hc
  simp only [map_add, map_sub, coeff_ofNat_mul,
    hexp_vanish 0 C0 (by decide) (by decide),
    hexp_vanish 1 C1 (by decide) (by decide),
    hexp_vanish 2 C2 (by decide) (by decide),
    hexp_vanish 3 C3 (by decide) (by decide),
    hexp_vanish 5 C5 (by decide) (by decide),
    hexp_vanish 6 C6 (by decide) (by decide),
    hexp_vanish 7 C7 (by decide) (by decide),
    hexp_vanish 8 C8 (by decide) (by decide),
    hterm4, mul_zero, sub_zero, add_zero, zero_add] at hc
  exact hc

/-- **Theorem 4.1** (`\label{famcongmod6}`, lines 282–287):
for all $\alpha \ge 0$, $n \ge 0$, and $1 \le i \le 4$,
$\mathrm{RD}^{(4,9)}(6 \cdot 5^{2\alpha+2} n + 6 \cdot 5^{2\alpha+1} i + 5^{2\alpha+2} + 1)
\equiv 0 \pmod{6}$. -/
theorem rd_four_nine_mod_six_family (α n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 4) :
    rd 4 9 (6 * 5 ^ (2 * α + 2) * n + 6 * 5 ^ (2 * α + 1) * i +
      5 ^ (2 * α + 2) + 1) ≡ 0 [MOD 6] := by
  have h150 : ∀ m : ℕ,
      (rd 4 9 (150 * m + 26) : ZMod 6) = (rd 4 9 (6 * m + 2) : ZMod 6) := by
    intro m
    have h1 := rd_four_nine_thirty_add_twenty_six_mod_six (5 * m)
    have hidx : 30 * (5 * m) + 26 = 150 * m + 26 := by omega
    rw [hidx, coeff_expand] at h1
    have hdvd : 5 ∣ 5 * m := dvd_mul_right 5 m
    simp only [hdvd, ↓reduceIte, Nat.mul_div_cancel_left m (by decide : 0 < 5)] at h1
    have h2 := congrArg (coeff m) rd_four_nine_six_add_two_mod_six_gf
    simp only [coeff_mk, coeff_ofNat_mul] at h2
    exact h1.trans h2.symm
  have hind : ∀ β m : ℕ,
      (rd 4 9 (6 * 5 ^ (2 * β) * m + 5 ^ (2 * β) + 1) : ZMod 6) =
        (rd 4 9 (6 * m + 2) : ZMod 6) := by
    intro β
    induction β with
    | zero => intro m; simp
    | succ β ih =>
      intro m
      have hidx : 6 * 5 ^ (2 * (β + 1)) * m + 5 ^ (2 * (β + 1)) + 1 =
          6 * 5 ^ (2 * β) * (25 * m + 4) + 5 ^ (2 * β) + 1 := by
        have hpow : 5 ^ (2 * (β + 1)) = 5 ^ (2 * β) * 25 := by
          rw [show 2 * (β + 1) = 2 * β + 2 by omega, pow_add]; rfl
        rw [hpow]; ring
      rw [hidx, ih, show 6 * (25 * m + 4) + 2 = 150 * m + 26 by ring, h150]
  have hbase : (rd 4 9 (150 * n + 30 * i + 26) : ZMod 6) = 0 := by
    have h1 := rd_four_nine_thirty_add_twenty_six_mod_six (5 * n + i)
    have hidx : 30 * (5 * n + i) + 26 = 150 * n + 30 * i + 26 := by omega
    rw [hidx, coeff_expand] at h1
    have hndvd : ¬ 5 ∣ 5 * n + i := by omega
    simp only [hndvd, ↓reduceIte, mul_zero] at h1
    exact h1
  have hmain : 6 * 5 ^ (2 * α + 2) * n + 6 * 5 ^ (2 * α + 1) * i + 5 ^ (2 * α + 2) + 1 =
      6 * 5 ^ (2 * α) * (25 * n + 5 * i + 4) + 5 ^ (2 * α) + 1 := by
    have hp2 : 5 ^ (2 * α + 2) = 5 ^ (2 * α) * 25 := by rw [pow_add]; rfl
    have hp1 : 5 ^ (2 * α + 1) = 5 ^ (2 * α) * 5 := by rw [pow_add]; rfl
    rw [hp2, hp1]; ring
  rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hmain, hind, show 6 * (25 * n + 5 * i + 4) + 2 = 150 * n + 30 * i + 26 by ring]
  exact hbase

end Section4

end Papers.arxiv_2506_07704
