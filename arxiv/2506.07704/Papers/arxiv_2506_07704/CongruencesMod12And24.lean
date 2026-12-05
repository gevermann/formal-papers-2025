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
public import Papers.arxiv_2506_07704.PrimeDissections

/-!
# Sections 5 and 6: Congruences Modulo $12$ and Modulo $24$

Formalizes Theorem 5.1 (`\label{thm}`, lines 319–368) and Theorem 6.1 (`\label{cong24-1}`, lines
371–414) of Nadji and Ahmia, *On the arithmetic
properties of partitions into parts simultaneously $4$-regular and $9$-distinct*
(`arXiv:2506.07704`):
* `Papers.arxiv_2506_07704.rd_four_nine_mod_twelve_family` (Theorem 5.1): for any prime
  $p \equiv 5 \pmod{6}$, $\alpha \ge 0$, $n \ge 0$, and $1 \le i \le p - 1$,
  $\mathrm{RD}^{(4,9)}(6 p^{2\alpha+1}(pn + i) + 3 p^{2\alpha+2} + 1) \equiv 0 \pmod{12}$.
* `Papers.arxiv_2506_07704.rd_four_nine_twenty_four_add_twenty_three_mod_twenty_four`
  (`\eqref{cong24-1}`): $\mathrm{RD}^{(4,9)}(24n + 23) \equiv 0 \pmod{24}$ for all $n \ge 0$.
* `Papers.arxiv_2506_07704.rd_four_nine_forty_eight_add_twenty_nine_mod_twenty_four`
  (`\eqref{cong24-2}`): $\mathrm{RD}^{(4,9)}(48n + 29) \equiv 0 \pmod{24}$ for all $n \ge 0$.
* `Papers.arxiv_2506_07704.rd_four_nine_ninety_six_add_eighty_nine_mod_twenty_four`
  (`\eqref{cong24-3}`): $\mathrm{RD}^{(4,9)}(96n + 89) \equiv 0 \pmod{24}$ for all $n \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2506_07704

open Finset PowerSeries

/-! ### Section 5: Congruences Modulo $12$ (Theorem 5.1) -/

section Section5

private lemma four_mul_cast_zmod12_eq_of_cast_zmod3_eq {P Q : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod 3)) P =
      PowerSeries.map (Int.castRingHom (ZMod 3)) Q) :
    (4 : (ZMod 12)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 12)) P =
      (4 : (ZMod 12)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 12)) Q := by
  ext n
  have h3 := congrArg (coeff n) h
  simp only [coeff_map, eq_intCast] at h3
  have hdvd3 : (3 : ℤ) ∣ coeff n P - coeff n Q := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, sub_eq_zero]
    exact h3
  obtain ⟨c, hc⟩ := hdvd3
  have hdvd12 : (12 : ℤ) ∣ 4 * coeff n P - 4 * coeff n Q :=
    ⟨c, by linarith⟩
  have h12 : ((4 * coeff n P : ℤ) : ZMod 12) = ((4 * coeff n Q : ℤ) : ZMod 12) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd12
  simp only [coeff_ofNat_mul, coeff_map, eq_intCast]
  push_cast at h12
  exact h12

private lemma ramanujanPsi_mul_expand_three_eq_eulerProd :
    ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) =
      eulerProd ℤ 2 (NeZero.ne 2) ^ 2 * eulerProd ℤ 6 (NeZero.ne 6) ^ 2 *
        Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) * eulerProd ℤ 3 (NeZero.ne 3)) := by
  have hpsi1 : ramanujanPsi ℤ * eulerProd ℤ 1 (NeZero.ne 1) =
      eulerProd ℤ 2 (NeZero.ne 2) ^ 2 := by
    rw [mul_comm, eulerProd_one, eulerProd_def]
    exact pentagonalSeries_mul_ramanujanPsi (R := ℤ)
  have hpsi3 : expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) * eulerProd ℤ 3 (NeZero.ne 3) =
      eulerProd ℤ 6 (NeZero.ne 6) ^ 2 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hpsi1
    simp only [map_mul, map_pow,
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 1) (NeZero.ne 3) (by decide),
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) (by decide)] at h
    exact h
  have hu13 : IsUnit (eulerProd ℤ 1 (NeZero.ne 1) * eulerProd ℤ 3 (NeZero.ne 3)) :=
    (isUnit_eulerProd ℤ 1 (NeZero.ne 1)).mul (isUnit_eulerProd ℤ 3 (NeZero.ne 3))
  refine hu13.mul_right_cancel ?_
  calc ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) *
          (eulerProd ℤ 1 (NeZero.ne 1) * eulerProd ℤ 3 (NeZero.ne 3))
      = (ramanujanPsi ℤ * eulerProd ℤ 1 (NeZero.ne 1)) *
          (expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) * eulerProd ℤ 3 (NeZero.ne 3)) := by ring
    _ = eulerProd ℤ 2 (NeZero.ne 2) ^ 2 * eulerProd ℤ 6 (NeZero.ne 6) ^ 2 *
          Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) * eulerProd ℤ 3 (NeZero.ne 3)) *
          (eulerProd ℤ 1 (NeZero.ne 1) * eulerProd ℤ 3 (NeZero.ne 3)) := by
          rw [hpsi1, hpsi3, mul_assoc, Ring.inverse_mul_cancel _ hu13, mul_one]

private lemma rd_four_nine_six_add_four_mod_twelve (n : ℕ) :
    (rd 4 9 (6 * n + 4) : ZMod 12) =
      4 * coeff n (ramanujanPsi (ZMod 12) * expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 12))) := by
  have h := rd_four_nine_six_add_four_gf (ZMod 12)
  set f1 := eulerProd (ZMod 12) 1 (NeZero.ne 1)
  set f2 := eulerProd (ZMod 12) 2 (NeZero.ne 2)
  set f3 := eulerProd (ZMod 12) 3 (NeZero.ne 3)
  set f6 := eulerProd (ZMod 12) 6 (NeZero.ne 6)
  have hf3 : (4 : (ZMod 12)⟦X⟧) * f3 = 4 * f1 ^ 3 := by
    have h3 : PowerSeries.map (Int.castRingHom (ZMod 3)) (eulerProd ℤ 3 (NeZero.ne 3)) =
        PowerSeries.map (Int.castRingHom (ZMod 3)) (eulerProd ℤ 1 (NeZero.ne 1) ^ 3) := by
      simp only [map_pow, map_eulerProd]
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
    have h12 := four_mul_cast_zmod12_eq_of_cast_zmod3_eq h3
    simpa only [map_pow, map_eulerProd] using h12
  have hf6 : (4 : (ZMod 12)⟦X⟧) * f6 = 4 * f2 ^ 3 := by
    have h3 : PowerSeries.map (Int.castRingHom (ZMod 3)) (eulerProd ℤ 6 (NeZero.ne 6)) =
        PowerSeries.map (Int.castRingHom (ZMod 3)) (eulerProd ℤ 2 (NeZero.ne 2) ^ 3) := by
      simp only [map_pow, map_eulerProd]
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    have h12 := four_mul_cast_zmod12_eq_of_cast_zmod3_eq h3
    simpa only [map_pow, map_eulerProd] using h12
  have hmap_psi : PowerSeries.map (Int.castRingHom (ZMod 12)) (ramanujanPsi ℤ) =
      ramanujanPsi (ZMod 12) := by
    rw [← ramanujanF_X_X_cube ℤ, ← ramanujanF_X_X_cube (ZMod 12), map_ramanujanF]
    simp
  have hpsi_map : PowerSeries.map (Int.castRingHom (ZMod 12))
      (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) =
      ramanujanPsi (ZMod 12) * expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 12)) := by
    rw [map_mul]
    refine congrArg₂ (· * ·) hmap_psi ?_
    ext k
    simp only [coeff_map, coeff_expand]
    split_ifs with hd3
    · have hck := congrArg (coeff (k / 3)) hmap_psi
      simpa only [coeff_map] using hck
    · simp
  have hrel : (4 : (ZMod 12)⟦X⟧) * (f2 ^ 5 * f3 * f6 * Ring.inverse (f1 ^ 7)) =
      4 * (ramanujanPsi (ZMod 12) * expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 12))) := by
    have hpsi_e : ramanujanPsi (ZMod 12) * expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 12)) =
        f2 ^ 2 * f6 ^ 2 * Ring.inverse (f1 * f3) := by
      have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod 12)))
        ramanujanPsi_mul_expand_three_eq_eulerProd
      rw [hpsi_map] at hm
      simp only [map_mul, map_pow, map_eulerProd,
        map_ringInverse_of_isUnit _
          ((isUnit_eulerProd ℤ 1 (NeZero.ne 1)).mul (isUnit_eulerProd ℤ 3 (NeZero.ne 3)))] at hm
      exact hm
    rw [hpsi_e]
    have hu1_7 : IsUnit (f1 ^ 7) := isUnit_eulerProd_pow 1 (NeZero.ne 1) 7
    have hu13 : IsUnit (f1 * f3) :=
      (isUnit_eulerProd (ZMod 12) 1 (NeZero.ne 1)).mul (isUnit_eulerProd (ZMod 12) 3 (NeZero.ne 3))
    refine (hu1_7.mul hu13).mul_right_cancel ?_
    have hL : 4 * (f2 ^ 5 * f3 * f6 * Ring.inverse (f1 ^ 7)) * (f1 ^ 7 * (f1 * f3)) =
        f2 ^ 5 * f3 ^ 2 * f1 * (4 * f6) * (f1 ^ 7 * Ring.inverse (f1 ^ 7)) := by ring
    have hR : 4 * (f2 ^ 2 * f6 ^ 2 * Ring.inverse (f1 * f3)) * (f1 ^ 7 * (f1 * f3)) =
        f2 ^ 2 * f6 ^ 2 * f1 ^ 7 * 4 * ((f1 * f3) * Ring.inverse (f1 * f3)) := by ring
    rw [hL, hR, Ring.mul_inverse_cancel _ hu1_7,
      Ring.mul_inverse_cancel _ hu13, mul_one, mul_one, hf6]
    have hL2 : f2 ^ 5 * f3 ^ 2 * f1 * (4 * f2 ^ 3) =
        f2 ^ 8 * f1 * f3 * (4 * f3) := by ring
    have hR2 : f2 ^ 2 * f6 ^ 2 * f1 ^ 7 * 4 =
        f2 ^ 2 * f1 ^ 7 * (4 * f6) * f6 := by ring
    rw [hL2, hR2, hf3, hf6]
    have hR3 : f2 ^ 2 * f1 ^ 7 * (4 * f2 ^ 3) * f6 =
        f2 ^ 5 * f1 ^ 7 * (4 * f6) := by ring
    rw [hR3, hf6]
    have hL3 : f2 ^ 8 * f1 * f3 * (4 * f1 ^ 3) = f2 ^ 8 * f1 ^ 4 * (4 * f3) := by ring
    rw [hL3, hf3]
    ring
  rw [nsmul_eq_mul, Nat.cast_ofNat, hrel] at h
  have hc := congrArg (coeff n) h
  simpa only [coeff_mk, coeff_ofNat_mul] using hc

private lemma not_isSquare_neg_three_of_mod_six_eq_five {p : ℕ} (hp : p.Prime)
    (hp6 : p % 6 = 5) : ¬ IsSquare (-3 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : p ≠ 3 := by omega
  have hp3_mod : (p : ZMod 3) = 2 := by
    have : p % 3 = 2 := by omega
    rw [← ZMod.natCast_mod, this]; rfl
  have hnot_p_mod3 : ¬ IsSquare (p : ZMod 3) := by
    rw [hp3_mod]
    decide
  rcases Nat.even_or_odd (p / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hp4 : p % 4 = 1 := by omega
    have hnot3 : ¬ IsSquare (3 : ZMod p) := by
      rw [← Nat.cast_ofNat]
      rwa [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by decide : (3 : ℕ) ≠ 2)]
    have hneg1 : IsSquare (-1 : ZMod p) :=
      ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    intro hneg3
    obtain ⟨a, ha⟩ := hneg3
    obtain ⟨b, hb⟩ := hneg1
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hb
      exact neg_ne_zero.mpr one_ne_zero hb
    apply hnot3
    refine ⟨a * b⁻¹, ?_⟩
    have ha_eq : a = (a * b⁻¹) * b := (inv_mul_cancel_right₀ hb0 a).symm
    calc (3 : ZMod p) = -(-3 : ZMod p) := by ring
      _ = -(a * a) := by rw [ha]
      _ = -1 * (a * a) := by ring
      _ = (b * b) * (a * a) := by rw [← hb]
      _ = (b * b) * (((a * b⁻¹) * b) * ((a * b⁻¹) * b)) := by conv_lhs => rw [ha_eq]
      _ = (a * b⁻¹) * (a * b⁻¹) * ((b * b) * (b * b)) := by ring
      _ = (a * b⁻¹) * (a * b⁻¹) * ((-1) * (-1)) := by rw [← hb]
      _ = (a * b⁻¹) * (a * b⁻¹) := by ring
  · have hp4 : p % 4 = 3 := by omega
    have hsq3 : IsSquare (3 : ZMod p) := by
      rw [← Nat.cast_ofNat,
        ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp4 (by decide : (3 : ℕ) % 4 = 3) hp3]
      exact hnot_p_mod3
    have hnot_neg1 : ¬ IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    intro hneg3
    obtain ⟨a, ha⟩ := hneg3
    obtain ⟨b, hb⟩ := hsq3
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hb
      have h3z : ((3 : ℤ) : ZMod p) = 0 := by push_cast; exact hb
      have hdvd3 : p ∣ 3 := Int.natCast_dvd_natCast.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h3z)
      have := Nat.le_of_dvd (by decide) hdvd3
      omega
    apply hnot_neg1
    refine ⟨a * b⁻¹, ?_⟩
    calc (-1 : ZMod p) = (-3 : ZMod p) * (3 : ZMod p)⁻¹ := by
          have h3ne : (3 : ZMod p) ≠ 0 := by
            rw [hb]; exact mul_ne_zero hb0 hb0
          calc (-1 : ZMod p) = (-1 : ZMod p) * ((3 : ZMod p) * (3 : ZMod p)⁻¹) := by
                rw [mul_inv_cancel₀ h3ne, mul_one]
            _ = (-3 : ZMod p) * (3 : ZMod p)⁻¹ := by ring
      _ = (a * a) * (b * b)⁻¹ := by rw [ha, hb]
      _ = (a * b⁻¹) * (a * b⁻¹) := by rw [mul_inv]; ring

private lemma two_mul_add_one_sq_add_three_mul_eq_zero_of_mod_six_eq_five {p : ℕ} (hp : p.Prime)
    (hp6 : p % 6 = 5) {k m : ℕ} (hk : k ≤ (p - 1) / 2) (hm : m ≤ (p - 1) / 2)
    (hcong : ((2 * k + 1 : ℕ) : ℤ) ^ 2 + 3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 ≡ 0 [ZMOD p]) :
    k = (p - 1) / 2 ∧ m = (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (2 * (k : ZMod p) + 1) ^ 2 + 3 * (2 * (m : ZMod p) + 1) ^ 2 = 0 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hcong
    push_cast at h; exact h
  have hy0 : 2 * (m : ZMod p) + 1 = 0 := by
    by_contra hy
    have hsq : ((2 * (k : ZMod p) + 1) * (2 * (m : ZMod p) + 1)⁻¹) ^ 2 = -3 := by
      calc ((2 * (k : ZMod p) + 1) * (2 * (m : ZMod p) + 1)⁻¹) ^ 2
          = (2 * (k : ZMod p) + 1) ^ 2 * (2 * (m : ZMod p) + 1)⁻¹ ^ 2 := by ring
        _ = (-3 * (2 * (m : ZMod p) + 1) ^ 2) *
              (2 * (m : ZMod p) + 1)⁻¹ ^ 2 := by
              linear_combination hmod * (2 * (m : ZMod p) + 1)⁻¹ ^ 2
        _ = -3 * ((2 * (m : ZMod p) + 1) * (2 * (m : ZMod p) + 1)⁻¹) ^ 2 := by ring
        _ = -3 := by rw [mul_inv_cancel₀ hy, one_pow, mul_one]
    exact not_isSquare_neg_three_of_mod_six_eq_five hp hp6
      ⟨(2 * (k : ZMod p) + 1) * (2 * (m : ZMod p) + 1)⁻¹, by linear_combination -hsq⟩
  have hx0 : 2 * (k : ZMod p) + 1 = 0 := by
    rw [hy0] at hmod
    have hsq : (2 * (k : ZMod p) + 1) ^ 2 = 0 := by linear_combination hmod
    exact sq_eq_zero_iff.mp hsq
  have hdvd_k : p ∣ 2 * k + 1 := Int.natCast_dvd_natCast.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact hx0))
  have hdvd_m : p ∣ 2 * m + 1 := Int.natCast_dvd_natCast.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact hy0))
  have hle_k : p ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) hdvd_k
  have hle_m : p ≤ 2 * m + 1 := Nat.le_of_dvd (by omega) hdvd_m
  exact ⟨by omega, by omega⟩

private lemma coeff_psi_mul_psi_three_prime_step {p : ℕ} (hp : p.Prime) (hp6 : p % 6 = 5)
    (N : ℕ) :
    coeff (p * N + (p ^ 2 - 1) / 2)
        (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) =
      coeff N (expand p hp.ne_zero
        (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hpsi := ramanujanPsi_prime_dissection ℤ hp hp_odd
  set s := (p - 1) / 2
  set shift := (p ^ 2 - 1) / 8
  have h8 : 8 * shift = p ^ 2 - 1 := by
    have hdvd : 8 ∣ p ^ 2 - 1 := by
      obtain ⟨r, rfl⟩ := hp_odd
      refine ⟨r * (r + 1) / 2, ?_⟩
      have h2 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
      have : (2 * r + 1) ^ 2 - 1 = 4 * (r * (r + 1)) := by
        zify [show 1 ≤ (2 * r + 1) ^ 2 by nlinarith]; ring
      omega
    exact Nat.mul_div_cancel' hdvd
  have h2 : (p ^ 2 - 1) / 2 = 4 * shift := by omega
  rw [h2]
  set T : ℕ → ℤ⟦X⟧ := fun k ↦
    (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) *
      ramanujanF ((X : ℤ⟦X⟧) ^ ((p ^ 2 + (2 * k + 1) * p) / 2))
        ((X : ℤ⟦X⟧) ^ ((p ^ 2 - (2 * k + 1) * p) / 2))
  set D : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ shift *
    expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (ramanujanPsi ℤ)
  have hpsi' : ramanujanPsi ℤ = (∑ k ∈ Finset.range s, T k) + D := hpsi
  conv_lhs => rw [hpsi', map_add, map_sum]
  have hprod : ((∑ k ∈ Finset.range s, T k) + D) *
      ((∑ m ∈ Finset.range s, expand 3 (NeZero.ne 3) (T m)) + expand 3 (NeZero.ne 3) D) =
      (∑ k ∈ Finset.range s, ∑ m ∈ Finset.range s, T k * expand 3 (NeZero.ne 3) (T m)) +
      (∑ k ∈ Finset.range s, T k * expand 3 (NeZero.ne 3) D) +
      (∑ m ∈ Finset.range s, D * expand 3 (NeZero.ne 3) (T m)) +
      D * expand 3 (NeZero.ne 3) D := by
    rw [add_mul, mul_add, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.mul_sum]
    ring
  rw [hprod, map_add, map_add, map_add]
  have hdiag : coeff (p * N + 4 * shift) (D * expand 3 (NeZero.ne 3) D) =
      coeff N (expand p hp.ne_zero
        (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
    have hmul : D * expand 3 (NeZero.ne 3) D =
        (X : ℤ⟦X⟧) ^ (4 * shift) *
          expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
            (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
      dsimp only [D]
      rw [map_mul, map_pow, expand_X]
      have hexp_comm : expand 3 (NeZero.ne 3)
          (expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (ramanujanPsi ℤ)) =
          expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
            (expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) := by
        rw [← expand_mul, ← expand_mul]
        simp only [show 3 * p ^ 2 = p ^ 2 * 3 by ring]
      rw [hexp_comm, map_mul]
      calc (X : ℤ⟦X⟧) ^ shift * expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (ramanujanPsi ℤ) *
              (((X : ℤ⟦X⟧) ^ 3) ^ shift *
                expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
                  (expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)))
          = ((X : ℤ⟦X⟧) ^ shift * (X : ℤ⟦X⟧) ^ (3 * shift)) *
              (expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (ramanujanPsi ℤ) *
                expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
                  (expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
              rw [← pow_mul]; ring
        _ = (X : ℤ⟦X⟧) ^ (4 * shift) *
              (expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (ramanujanPsi ℤ) *
                expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
                  (expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
              rw [← pow_add]; congr 2; omega
    rw [hmul]
    have hX : coeff (p * N + 4 * shift)
        ((X : ℤ⟦X⟧) ^ (4 * shift) *
          expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
            (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) =
        coeff (p * N)
          (expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
            (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))) := by
      rw [coeff_mul, Finset.sum_eq_single (4 * shift, p * N)]
      · simp [coeff_X_pow]
      · intro ab hab hab_ne
        have hab' := Finset.mem_antidiagonal.mp hab
        have h1 : ab.1 ≠ 4 * shift := fun h ↦ hab_ne (Prod.ext h (by omega))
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
  have hT_supp : ∀ k ∈ Finset.range s, ∀ e : ℕ, coeff e (T k) ≠ 0 →
      (e : ℤ) ≡ ((k * (k + 1) / 2 : ℕ) : ℤ) [ZMOD p] := by
    intro k hk e he
    rw [Finset.mem_range] at hk
    dsimp only [T] at he
    rw [coeff_mul] at he
    obtain ⟨ab, hab, hab0⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hab' := Finset.mem_antidiagonal.mp hab
    have ha1 : ab.1 = k * (k + 1) / 2 := by
      have h1 : coeff ab.1 ((X : ℤ⟦X⟧) ^ (k * (k + 1) / 2)) ≠ 0 := left_ne_zero_of_mul hab0
      rw [coeff_X_pow] at h1
      by_contra hne
      simp [hne] at h1
    have hcoeff2 : coeff ab.2 (ramanujanF
        ((X : ℤ⟦X⟧) ^ ((p ^ 2 + (2 * k + 1) * p) / 2))
        ((X : ℤ⟦X⟧) ^ ((p ^ 2 - (2 * k + 1) * p) / 2))) ≠ 0 :=
      right_ne_zero_of_mul hab0
    set U := (p ^ 2 + (2 * k + 1) * p) / 2
    set V := (p ^ 2 - (2 * k + 1) * p) / 2
    obtain ⟨r, hr_eq⟩ := hp_odd
    have hrk : k < r := by dsimp only [s] at hk; omega
    have hpU : p ∣ U := by
      dsimp only [U]
      have hnum : p ^ 2 + (2 * k + 1) * p = 2 * (p * (r + k + 1)) := by
        rw [hr_eq]; ring
      rw [hnum, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact dvd_mul_right _ _
    have hnumV : p ^ 2 - (2 * k + 1) * p = 2 * (p * (r - k)) := by
      have hle : (2 * k + 1) * p ≤ p ^ 2 := by
        rw [hr_eq]; nlinarith
      have hle_kr : k ≤ r := Nat.le_of_lt hrk
      zify [hle, hle_kr]
      rw [hr_eq]; push_cast; ring
    have hpV : p ∣ V := by
      dsimp only [V]
      rw [hnumV, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact dvd_mul_right _ _
    have hp_ab2 : p ∣ ab.2 := by
      rw [ramanujanF_def, coeff_mk, map_sum] at hcoeff2
      obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff2
      cases n with
      | ofNat m =>
        rw [QAnalogue.jacobiTerm_def] at hn
        dsimp only at hn
        rw [← pow_mul, ← pow_mul, ← pow_add, coeff_X_pow] at hn
        have hab2 : ab.2 = U * (m * (m + 1) / 2) + V * (m * (m - 1) / 2) := by
          by_contra hne
          simp [hne] at hn
        rw [hab2]
        exact dvd_add (dvd_mul_of_dvd_left hpU _) (dvd_mul_of_dvd_left hpV _)
      | negSucc m =>
        rw [QAnalogue.jacobiTerm_def] at hn
        dsimp only at hn
        rw [← pow_mul, ← pow_mul, ← pow_add, coeff_X_pow] at hn
        have hab2 : ab.2 = U * (m * (m + 1) / 2) + V * ((m + 1) * (m + 2) / 2) := by
          by_contra hne
          simp [hne] at hn
        rw [hab2]
        exact dvd_add (dvd_mul_of_dvd_left hpU _) (dvd_mul_of_dvd_left hpV _)
    have he_eq : e = k * (k + 1) / 2 + ab.2 := by omega
    rw [he_eq]; push_cast
    exact Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hp_ab2))
  have hT3_supp : ∀ m ∈ Finset.range s, ∀ e : ℕ, coeff e (expand 3 (NeZero.ne 3) (T m)) ≠ 0 →
      (e : ℤ) ≡ 3 * ((m * (m + 1) / 2 : ℕ) : ℤ) [ZMOD p] := by
    intro m hm e he
    rw [coeff_expand] at he
    by_cases hdvd3 : 3 ∣ e
    · simp only [hdvd3, ↓reduceIte] at he
      obtain ⟨q, rfl⟩ := hdvd3
      rw [Nat.mul_div_cancel_left q (by decide : 0 < 3)] at he
      have hq := hT_supp m hm q he
      push_cast
      exact hq.mul_left 3
    · simp [hdvd3] at he
  have hD_supp : ∀ e : ℕ, coeff e D ≠ 0 → (e : ℤ) ≡ (shift : ℤ) [ZMOD p] := by
    intro e he
    dsimp only [D] at he
    rw [coeff_mul] at he
    obtain ⟨ab, hab, hab0⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hab' := Finset.mem_antidiagonal.mp hab
    have ha1 : ab.1 = shift := by
      have h1 : coeff ab.1 ((X : ℤ⟦X⟧) ^ shift) ≠ 0 := left_ne_zero_of_mul hab0
      rw [coeff_X_pow] at h1
      by_contra hne
      simp [hne] at h1
    have ha2 : p ^ 2 ∣ ab.2 := by
      have h2 : coeff ab.2 (expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
          (ramanujanPsi ℤ)) ≠ 0 := right_ne_zero_of_mul hab0
      rw [coeff_expand] at h2
      by_contra hndvd
      simp [hndvd] at h2
    have hp_ab2 : (p : ℤ) ∣ (ab.2 : ℤ) :=
      dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (Int.natCast_dvd_natCast.mpr ha2)
    have he_eq : e = shift + ab.2 := by omega
    rw [he_eq]; push_cast
    exact Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.mpr hp_ab2)
  have hD3_supp : ∀ e : ℕ, coeff e (expand 3 (NeZero.ne 3) D) ≠ 0 →
      (e : ℤ) ≡ 3 * (shift : ℤ) [ZMOD p] := by
    intro e he
    rw [coeff_expand] at he
    by_cases hdvd3 : 3 ∣ e
    · simp only [hdvd3, ↓reduceIte] at he
      obtain ⟨q, rfl⟩ := hdvd3
      rw [Nat.mul_div_cancel_left q (by decide : 0 < 3)] at he
      push_cast
      exact (hD_supp q he).mul_left 3
    · simp [hdvd3] at he
  have hshift_tri : shift = s * (s + 1) / 2 := by
    obtain ⟨r, rfl⟩ := hp_odd
    have hs : (2 * r + 1 - 1) / 2 = r := by omega
    dsimp only [shift, s]
    rw [hs]
    have h2 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
    have hsq : (2 * r + 1) ^ 2 - 1 = 4 * (r * (r + 1)) := by
      zify [show 1 ≤ (2 * r + 1) ^ 2 by nlinarith]; ring
    omega
  have hno_sol : ∀ {k m : ℕ}, k ≤ s → m ≤ s →
      ((k * (k + 1) / 2 : ℕ) : ℤ) + 3 * ((m * (m + 1) / 2 : ℕ) : ℤ) ≡
        4 * (shift : ℤ) [ZMOD p] →
      k = s ∧ m = s := by
    intro k m hk hm hcong
    have hmul8 := hcong.mul_left 8
    have h2k : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    have h2m : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    have hLHS : 8 * (((k * (k + 1) / 2 : ℕ) : ℤ) + 3 * ((m * (m + 1) / 2 : ℕ) : ℤ)) =
        ((2 * k + 1 : ℕ) : ℤ) ^ 2 + 3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - 4 := by
      zify at h2k h2m
      push_cast
      linarith [show 4 * ((k : ℤ) * (k + 1) + 3 * ((m : ℤ) * (m + 1))) =
        (2 * (k : ℤ) + 1) ^ 2 + 3 * (2 * (m : ℤ) + 1) ^ 2 - 4 by ring]
    have hRHS : 8 * (4 * (shift : ℤ)) = 4 * (p : ℤ) ^ 2 - 4 := by
      have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
      zify [hp1] at h8
      linarith
    rw [hLHS, hRHS] at hmul8
    have hsq : ((2 * k + 1 : ℕ) : ℤ) ^ 2 + 3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 ≡ 0 [ZMOD p] := by
      rw [Int.modEq_iff_dvd] at hmul8 ⊢
      obtain ⟨c, hc⟩ := hmul8
      refine ⟨c - 4 * (p : ℤ), ?_⟩
      linarith
    exact two_mul_add_one_sq_add_three_mul_eq_zero_of_mod_six_eq_five hp hp6 hk hm hsq
  have h1 : coeff (p * N + 4 * shift)
      (∑ k ∈ Finset.range s, ∑ m ∈ Finset.range s, T k * expand 3 (NeZero.ne 3) (T m)) = 0 := by
    rw [map_sum, Finset.sum_eq_zero]
    intro k hk
    rw [map_sum, Finset.sum_eq_zero]
    intro m hm
    by_contra hne0
    rw [coeff_mul] at hne0
    obtain ⟨ab, hab, hab0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hab' := Finset.mem_antidiagonal.mp hab
    have hck := hT_supp k hk ab.1 (left_ne_zero_of_mul hab0)
    have hcm := hT3_supp m hm ab.2 (right_ne_zero_of_mul hab0)
    have hsum_mod : ((p * N + 4 * shift : ℕ) : ℤ) ≡
        ((k * (k + 1) / 2 : ℕ) : ℤ) + 3 * ((m * (m + 1) / 2 : ℕ) : ℤ) [ZMOD p] := by
      have : p * N + 4 * shift = ab.1 + ab.2 := hab'.symm
      rw [this]; push_cast
      exact hck.add hcm
    have h4s : ((p * N + 4 * shift : ℕ) : ℤ) ≡ 4 * (shift : ℤ) [ZMOD p] := by
      push_cast; rw [Int.modEq_iff_dvd]; exact ⟨-(N : ℤ), by ring⟩
    have hks := (hno_sol (le_of_lt (Finset.mem_range.mp hk)) (le_of_lt (Finset.mem_range.mp hm))
      (hsum_mod.symm.trans h4s)).1
    exact absurd hks (ne_of_lt (Finset.mem_range.mp hk))
  have h2 : coeff (p * N + 4 * shift)
      (∑ k ∈ Finset.range s, T k * expand 3 (NeZero.ne 3) D) = 0 := by
    rw [map_sum, Finset.sum_eq_zero]
    intro k hk
    by_contra hne0
    rw [coeff_mul] at hne0
    obtain ⟨ab, hab, hab0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hab' := Finset.mem_antidiagonal.mp hab
    have hck := hT_supp k hk ab.1 (left_ne_zero_of_mul hab0)
    have hcd := hD3_supp ab.2 (right_ne_zero_of_mul hab0)
    have hsum_mod : ((p * N + 4 * shift : ℕ) : ℤ) ≡
        ((k * (k + 1) / 2 : ℕ) : ℤ) + 3 * ((s * (s + 1) / 2 : ℕ) : ℤ) [ZMOD p] := by
      have : p * N + 4 * shift = ab.1 + ab.2 := hab'.symm
      rw [this, ← hshift_tri]; push_cast
      exact hck.add hcd
    have h4s : ((p * N + 4 * shift : ℕ) : ℤ) ≡ 4 * (shift : ℤ) [ZMOD p] := by
      push_cast; rw [Int.modEq_iff_dvd]; exact ⟨-(N : ℤ), by ring⟩
    have hks := (hno_sol (le_of_lt (Finset.mem_range.mp hk)) le_rfl
      (hsum_mod.symm.trans h4s)).1
    exact absurd hks (ne_of_lt (Finset.mem_range.mp hk))
  have h3 : coeff (p * N + 4 * shift)
      (∑ m ∈ Finset.range s, D * expand 3 (NeZero.ne 3) (T m)) = 0 := by
    rw [map_sum, Finset.sum_eq_zero]
    intro m hm
    by_contra hne0
    rw [coeff_mul] at hne0
    obtain ⟨ab, hab, hab0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hab' := Finset.mem_antidiagonal.mp hab
    have hcd := hD_supp ab.1 (left_ne_zero_of_mul hab0)
    have hcm := hT3_supp m hm ab.2 (right_ne_zero_of_mul hab0)
    have hsum_mod : ((p * N + 4 * shift : ℕ) : ℤ) ≡
        ((s * (s + 1) / 2 : ℕ) : ℤ) + 3 * ((m * (m + 1) / 2 : ℕ) : ℤ) [ZMOD p] := by
      have : p * N + 4 * shift = ab.1 + ab.2 := hab'.symm
      rw [this, ← hshift_tri]; push_cast
      exact hcd.add hcm
    have h4s : ((p * N + 4 * shift : ℕ) : ℤ) ≡ 4 * (shift : ℤ) [ZMOD p] := by
      push_cast; rw [Int.modEq_iff_dvd]; exact ⟨-(N : ℤ), by ring⟩
    have hms := (hno_sol le_rfl (le_of_lt (Finset.mem_range.mp hm))
      (hsum_mod.symm.trans h4s)).2
    exact absurd hms (ne_of_lt (Finset.mem_range.mp hm))
  rw [h1, h2, h3, hdiag, zero_add, zero_add, zero_add]

/-- **Theorem 5.1** (`\label{thm}`, lines 319–324):
for any prime $p \equiv 5 \pmod{6}$, $\alpha \ge 0$, $n \ge 0$, and $1 \le i \le p - 1$,
$\mathrm{RD}^{(4,9)}(6 p^{2\alpha+1}(pn + i) + 3 p^{2\alpha+2} + 1) \equiv 0 \pmod{12}$. -/
theorem rd_four_nine_mod_twelve_family {p : ℕ} (hp : p.Prime) (hp6 : p % 6 = 5)
    (α n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ p - 1) :
    rd 4 9 (6 * p ^ (2 * α + 1) * (p * n + i) + 3 * p ^ (2 * α + 2) + 1) ≡ 0 [MOD 12] := by
  set b : ℕ → ℤ := fun m ↦ coeff m (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))
  have hstep1 : ∀ m : ℕ, b (p ^ 2 * m + (p ^ 2 - 1) / 2) = b m := by
    intro m
    dsimp only [b]
    have h := coeff_psi_mul_psi_three_prime_step hp hp6 (p * m)
    rw [← mul_assoc, ← sq] at h
    rw [h, coeff_expand]
    have hdvd : p ∣ p * m := dvd_mul_right p m
    simp [hdvd, Nat.mul_div_cancel_left m hp.pos]
  have hstep0 : ∀ m : ℕ, b (p ^ 2 * m + p * i + (p ^ 2 - 1) / 2) = 0 := by
    intro m
    dsimp only [b]
    have h := coeff_psi_mul_psi_three_prime_step hp hp6 (p * m + i)
    have hidx : p * (p * m + i) + (p ^ 2 - 1) / 2 =
        p ^ 2 * m + p * i + (p ^ 2 - 1) / 2 := by ring
    rw [hidx] at h
    rw [h, coeff_expand]
    have hndvd : ¬ p ∣ p * m + i := by
      intro hd
      have : p ∣ i := (Nat.dvd_add_right (dvd_mul_right p m)).mp hd
      have := Nat.le_of_dvd (by omega) this
      omega
    simp [hndvd]
  have hdvd2 : ∀ β : ℕ, 2 ∣ p ^ (2 * β) - 1 := by
    intro β
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hpow_odd : Odd (p ^ (2 * β)) := hp_odd.pow
    obtain ⟨r, hr⟩ := hpow_odd
    exact ⟨r, by omega⟩
  have hind : ∀ β m : ℕ, b (p ^ (2 * β) * m + (p ^ (2 * β) - 1) / 2) = b m := by
    intro β
    induction β with
    | zero => intro m; simp
    | succ β ih =>
      intro m
      have h2_1 : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 := Nat.mul_div_cancel' (hdvd2 1)
      have h2_b : 2 * ((p ^ (2 * β) - 1) / 2) = p ^ (2 * β) - 1 := Nat.mul_div_cancel' (hdvd2 β)
      have h2_s : 2 * ((p ^ (2 * (β + 1)) - 1) / 2) = p ^ (2 * (β + 1)) - 1 :=
        Nat.mul_div_cancel' (hdvd2 (β + 1))
      have hp1_1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
      have hp1_b : 1 ≤ p ^ (2 * β) := Nat.one_le_pow _ _ hp.pos
      have hp1_s : 1 ≤ p ^ (2 * (β + 1)) := Nat.one_le_pow _ _ hp.pos
      have hdecomp : p ^ (2 * (β + 1)) * m + (p ^ (2 * (β + 1)) - 1) / 2 =
          p ^ (2 * β) * (p ^ 2 * m + (p ^ 2 - 1) / 2) + (p ^ (2 * β) - 1) / 2 := by
        have h2eq : 2 * (p ^ (2 * (β + 1)) * m + (p ^ (2 * (β + 1)) - 1) / 2) =
            2 * (p ^ (2 * β) * (p ^ 2 * m + (p ^ 2 - 1) / 2) + (p ^ (2 * β) - 1) / 2) := by
          have hpow_split : (p : ℤ) ^ (2 * (β + 1)) = (p : ℤ) ^ (2 * β) * (p : ℤ) ^ 2 := by
            exact_mod_cast (show p ^ (2 * (β + 1)) = p ^ (2 * β) * p ^ 2 by
              rw [← pow_add, show 2 * (β + 1) = 2 * β + 2 by ring])
          zify [hp1_1, hp1_b, hp1_s] at h2_1 h2_b h2_s ⊢
          linear_combination h2_s - (p : ℤ) ^ (2 * β) * h2_1 - h2_b +
            2 * (m : ℤ) * hpow_split + hpow_split
        omega
      rw [hdecomp, ih, hstep1]
  set M := p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 2
  have hbM : b M = 0 := by
    have h2_1 : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 := Nat.mul_div_cancel' (hdvd2 1)
    have h2_a : 2 * ((p ^ (2 * α) - 1) / 2) = p ^ (2 * α) - 1 := Nat.mul_div_cancel' (hdvd2 α)
    have h2_s : 2 * ((p ^ (2 * α + 2) - 1) / 2) = p ^ (2 * α + 2) - 1 :=
      Nat.mul_div_cancel' (hdvd2 (α + 1))
    have hp1_1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    have hp1_a : 1 ≤ p ^ (2 * α) := Nat.one_le_pow _ _ hp.pos
    have hp1_s : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ _ hp.pos
    have hM_eq : M = p ^ (2 * α) * (p ^ 2 * n + p * i + (p ^ 2 - 1) / 2) +
        (p ^ (2 * α) - 1) / 2 := by
      dsimp only [M]
      have hpow_a2 : (p : ℤ) ^ (2 * α + 2) = (p : ℤ) ^ (2 * α) * (p : ℤ) ^ 2 := by
        exact_mod_cast (show p ^ (2 * α + 2) = p ^ (2 * α) * p ^ 2 by rw [← pow_add])
      have hpow_a1 : (p : ℤ) ^ (2 * α + 1) = (p : ℤ) ^ (2 * α) * (p : ℤ) := by
        exact_mod_cast (show p ^ (2 * α + 1) = p ^ (2 * α) * p by rw [pow_succ])
      have h2eq : 2 * (p ^ (2 * α + 2) * n + p ^ (2 * α + 1) * i + (p ^ (2 * α + 2) - 1) / 2) =
          2 * (p ^ (2 * α) * (p ^ 2 * n + p * i + (p ^ 2 - 1) / 2) +
            (p ^ (2 * α) - 1) / 2) := by
        zify [hp1_1, hp1_a, hp1_s] at h2_1 h2_a h2_s ⊢
        linear_combination h2_s - (p : ℤ) ^ (2 * α) * h2_1 - h2_a +
          2 * (n : ℤ) * hpow_a2 + 2 * (i : ℤ) * hpow_a1 + hpow_a2
      omega
    rw [hM_eq, hind α, hstep0]
  have hidx : 6 * p ^ (2 * α + 1) * (p * n + i) + 3 * p ^ (2 * α + 2) + 1 = 6 * M + 4 := by
    dsimp only [M]
    have h2_s : 2 * ((p ^ (2 * α + 2) - 1) / 2) = p ^ (2 * α + 2) - 1 :=
      Nat.mul_div_cancel' (hdvd2 (α + 1))
    have hp1_s : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ _ hp.pos
    have hpow_a2 : (p : ℤ) ^ (2 * α + 2) = (p : ℤ) ^ (2 * α + 1) * (p : ℤ) := by
      exact_mod_cast (show p ^ (2 * α + 2) = p ^ (2 * α + 1) * p by rw [pow_succ])
    zify [hp1_s] at h2_s ⊢
    linear_combination -3 * h2_s + 6 * (n : ℤ) * hpow_a2
  rw [hidx, Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hz := rd_four_nine_six_add_four_mod_twelve M
  have hcast : coeff M (ramanujanPsi (ZMod 12) * expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 12))) =
      (b M : ZMod 12) := by
    dsimp only [b]
    have hmap_psi : PowerSeries.map (Int.castRingHom (ZMod 12)) (ramanujanPsi ℤ) =
        ramanujanPsi (ZMod 12) := by
      rw [← ramanujanF_X_X_cube ℤ, ← ramanujanF_X_X_cube (ZMod 12), map_ramanujanF]
      simp
    have h1 : PowerSeries.map (Int.castRingHom (ZMod 12))
        (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) =
        ramanujanPsi (ZMod 12) * expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 12)) := by
      rw [map_mul]
      refine congrArg₂ (· * ·) hmap_psi ?_
      ext k
      simp only [coeff_map, coeff_expand]
      split_ifs with hd3
      · have hck := congrArg (coeff (k / 3)) hmap_psi
        simpa only [coeff_map] using hck
      · simp
    rw [← h1, coeff_map]; simp
  push_cast
  rw [hz, hcast, hbM, Int.cast_zero, mul_zero]

end Section5

/-! ### Section 6: Congruences Modulo $24$ (Theorem 6.1) -/

section Section6

private lemma six_mul_cast_zmod24_eq_of_cast_zmod4_eq {P Q : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod 4)) P =
      PowerSeries.map (Int.castRingHom (ZMod 4)) Q) :
    (6 : (ZMod 24)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 24)) P =
      (6 : (ZMod 24)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 24)) Q := by
  ext n
  have h4 := congrArg (coeff n) h
  simp only [coeff_map, eq_intCast] at h4
  have hdvd4 : (4 : ℤ) ∣ coeff n P - coeff n Q := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, sub_eq_zero]
    exact h4
  obtain ⟨c, hc⟩ := hdvd4
  have hdvd24 : (24 : ℤ) ∣ 6 * coeff n P - 6 * coeff n Q :=
    ⟨c, by linarith⟩
  have h24 : ((6 * coeff n P - 6 * coeff n Q : ℤ) : ZMod 24) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mpr hdvd24
  rw [Int.cast_sub, sub_eq_zero] at h24
  simp only [coeff_ofNat_mul, coeff_map, eq_intCast]
  push_cast at h24
  exact h24

private lemma twelve_mul_cast_zmod24_eq_of_cast_zmod2_eq {P Q : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod 2)) P =
      PowerSeries.map (Int.castRingHom (ZMod 2)) Q) :
    (12 : (ZMod 24)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 24)) P =
      (12 : (ZMod 24)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 24)) Q := by
  ext n
  have h2 := congrArg (coeff n) h
  simp only [coeff_map, eq_intCast] at h2
  have hdvd2 : (2 : ℤ) ∣ coeff n P - coeff n Q := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, sub_eq_zero]
    exact h2
  obtain ⟨c, hc⟩ := hdvd2
  have hdvd24 : (24 : ℤ) ∣ 12 * coeff n P - 12 * coeff n Q :=
    ⟨c, by linarith⟩
  have h24 : ((12 * coeff n P - 12 * coeff n Q : ℤ) : ZMod 24) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mpr hdvd24
  rw [Int.cast_sub, sub_eq_zero] at h24
  simp only [coeff_ofNat_mul, coeff_map, eq_intCast]
  push_cast at h24
  exact h24

private lemma six_mul_eulerProd_two_sq_zmod24 :
    (6 : (ZMod 24)⟦X⟧) * eulerProd (ZMod 24) 2 (NeZero.ne 2) ^ 2 =
      6 * eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 4 := by
  have h4 : PowerSeries.map (Int.castRingHom (ZMod 4)) (eulerProd ℤ 2 (NeZero.ne 2) ^ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 4)) (eulerProd ℤ 1 (NeZero.ne 1) ^ 4) := by
    simp only [map_pow, map_eulerProd]
    simpa only [← pow_mul, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] using
      eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
  simpa only [map_pow, map_eulerProd] using six_mul_cast_zmod24_eq_of_cast_zmod4_eq h4

private lemma six_mul_eulerProd_six_sq_zmod24 :
    (6 : (ZMod 24)⟦X⟧) * eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 2 =
      6 * eulerProd (ZMod 24) 3 (NeZero.ne 3) ^ 4 := by
  have h4 : PowerSeries.map (Int.castRingHom (ZMod 4)) (eulerProd ℤ 6 (NeZero.ne 6) ^ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 4)) (eulerProd ℤ 3 (NeZero.ne 3) ^ 4) := by
    simp only [map_pow, map_eulerProd]
    simpa only [← pow_mul, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] using
      eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)
  simpa only [map_pow, map_eulerProd] using six_mul_cast_zmod24_eq_of_cast_zmod4_eq h4

private lemma twelve_mul_eulerProd_two_zmod24 :
    (12 : (ZMod 24)⟦X⟧) * eulerProd (ZMod 24) 2 (NeZero.ne 2) =
      12 * eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2 := by
  have h2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (eulerProd ℤ 2 (NeZero.ne 2)) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (eulerProd ℤ 1 (NeZero.ne 1) ^ 2) := by
    simp only [map_pow, map_eulerProd]
    simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
      eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
  simpa only [map_pow, map_eulerProd] using twelve_mul_cast_zmod24_eq_of_cast_zmod2_eq h2

private lemma twelve_mul_eulerProd_six_zmod24 :
    (12 : (ZMod 24)⟦X⟧) * eulerProd (ZMod 24) 6 (NeZero.ne 6) =
      12 * eulerProd (ZMod 24) 3 (NeZero.ne 3) ^ 2 := by
  have h2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (eulerProd ℤ 6 (NeZero.ne 6)) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (eulerProd ℤ 3 (NeZero.ne 3) ^ 2) := by
    simp only [map_pow, map_eulerProd]
    simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
      eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
  simpa only [map_pow, map_eulerProd] using twelve_mul_cast_zmod24_eq_of_cast_zmod2_eq h2

private lemma rd_four_nine_six_add_five_mod_twenty_four_step1 :
    PowerSeries.mk (fun k ↦ (rd 4 9 (6 * k + 5) : ZMod 24)) =
      6 * (eulerProd (ZMod 24) 3 (NeZero.ne 3) ^ 2 * eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 2 *
        Ring.inverse (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2)) := by
  rw [rd_four_nine_six_add_five_gf (ZMod 24), nsmul_eq_mul, Nat.cast_ofNat]
  have hu1_6 : IsUnit (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 6) :=
    isUnit_eulerProd_pow 1 (NeZero.ne 1) 6
  have hu1_2 : IsUnit (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2) :=
    isUnit_eulerProd_pow 1 (NeZero.ne 1) 2
  refine (hu1_6.mul hu1_2).mul_right_cancel ?_
  have hL : 6 * (eulerProd (ZMod 24) 2 (NeZero.ne 2) ^ 2 *
        eulerProd (ZMod 24) 3 (NeZero.ne 3) ^ 2 * eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 2 *
        Ring.inverse (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 6)) *
      (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 6 * eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2) =
      eulerProd (ZMod 24) 3 (NeZero.ne 3) ^ 2 * eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 2 *
        eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2 *
        (6 * eulerProd (ZMod 24) 2 (NeZero.ne 2) ^ 2) *
        (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 6 *
          Ring.inverse (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 6)) := by ring
  have hR : 6 * (eulerProd (ZMod 24) 3 (NeZero.ne 3) ^ 2 *
        eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 2 *
        Ring.inverse (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2)) *
      (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 6 * eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2) =
      eulerProd (ZMod 24) 3 (NeZero.ne 3) ^ 2 * eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 2 *
        eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 6 * 6 *
        (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2 *
          Ring.inverse (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2)) := by ring
  rw [hL, hR, Ring.mul_inverse_cancel _ hu1_6,
    Ring.mul_inverse_cancel _ hu1_2, mul_one, mul_one,
    six_mul_eulerProd_two_sq_zmod24]
  ring

private lemma rd_four_nine_six_add_five_mod_twenty_four_m1 :
    PowerSeries.mk (fun n ↦ (rd 4 9 (6 * n + 5) : ZMod 24)) =
      6 * (eulerProd (ZMod 24) 4 (NeZero.ne 4) ^ 4 * eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 3 *
          eulerProd (ZMod 24) 12 (NeZero.ne 12) ^ 2 *
          Ring.inverse (eulerProd (ZMod 24) 2 (NeZero.ne 2) ^ 5 *
            eulerProd (ZMod 24) 8 (NeZero.ne 8) * eulerProd (ZMod 24) 24 (NeZero.ne 24))) +
      12 * (X * (eulerProd (ZMod 24) 4 (NeZero.ne 4) * eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 4 *
          eulerProd (ZMod 24) 8 (NeZero.ne 8) * eulerProd (ZMod 24) 24 (NeZero.ne 24) *
          Ring.inverse (eulerProd (ZMod 24) 2 (NeZero.ne 2) ^ 4 *
            eulerProd (ZMod 24) 12 (NeZero.ne 12)))) := by
  rw [rd_four_nine_six_add_five_mod_twenty_four_step1]
  have h11 := eulerProd_three_sq_mul_inv_sq_two_dissection (ZMod 24)
  set f1 := eulerProd (ZMod 24) 1 (NeZero.ne 1)
  set f2 := eulerProd (ZMod 24) 2 (NeZero.ne 2)
  set f3 := eulerProd (ZMod 24) 3 (NeZero.ne 3)
  set f4 := eulerProd (ZMod 24) 4 (NeZero.ne 4)
  set f6 := eulerProd (ZMod 24) 6 (NeZero.ne 6)
  set f8 := eulerProd (ZMod 24) 8 (NeZero.ne 8)
  set f12 := eulerProd (ZMod 24) 12 (NeZero.ne 12)
  set f24 := eulerProd (ZMod 24) 24 (NeZero.ne 24)
  have hu1 : IsUnit f1 := isUnit_eulerProd (ZMod 24) 1 (NeZero.ne 1)
  have hu2 : IsUnit f2 := isUnit_eulerProd (ZMod 24) 2 (NeZero.ne 2)
  have hu8 : IsUnit f8 := isUnit_eulerProd (ZMod 24) 8 (NeZero.ne 8)
  have hu12 : IsUnit f12 := isUnit_eulerProd (ZMod 24) 12 (NeZero.ne 12)
  have hu24 : IsUnit f24 := isUnit_eulerProd (ZMod 24) 24 (NeZero.ne 24)
  clear_value f1 f2 f3 f4 f6 f8 f12 f24
  have hu_all : IsUnit ((f1 ^ 2) * (f2 ^ 5 * f8 * f24) * (f2 ^ 4 * f12)) :=
    ((hu1.pow 2).mul (((hu2.pow 5).mul hu8).mul hu24)).mul ((hu2.pow 4).mul hu12)
  refine hu_all.mul_right_cancel ?_
  have h11' : f3 ^ 2 = f1 ^ 2 *
      (f4 ^ 4 * f6 * f12 ^ 2 * Ring.inverse (f2 ^ 5 * f8 * f24) +
        (2 : ℕ) • (X * (f4 * f6 ^ 2 * f8 * f24 * Ring.inverse (f2 ^ 4 * f12)))) := by
    calc f3 ^ 2 = (f3 ^ 2 * Ring.inverse (f1 ^ 2)) * f1 ^ 2 := by
          rw [mul_assoc, Ring.inverse_mul_cancel _ (hu1.pow 2), mul_one]
      _ = _ := by rw [h11, mul_comm]
  have hL : 6 * (f3 ^ 2 * f6 ^ 2 * Ring.inverse (f1 ^ 2)) *
      (f1 ^ 2 * (f2 ^ 5 * f8 * f24) * (f2 ^ 4 * f12)) =
      6 * f6 ^ 2 * (f2 ^ 5 * f8 * f24) * (f2 ^ 4 * f12) * f3 ^ 2 *
        (f1 ^ 2 * Ring.inverse (f1 ^ 2)) := by ring
  rw [hL, Ring.mul_inverse_cancel _ (hu1.pow 2), mul_one, h11']
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  have hL2 : 6 * f6 ^ 2 * (f2 ^ 5 * f8 * f24) * (f2 ^ 4 * f12) *
      (f1 ^ 2 * (f4 ^ 4 * f6 * f12 ^ 2 * Ring.inverse (f2 ^ 5 * f8 * f24) +
        2 * (X * (f4 * f6 ^ 2 * f8 * f24 * Ring.inverse (f2 ^ 4 * f12))))) =
      6 * f4 ^ 4 * f6 ^ 3 * f12 ^ 2 * f1 ^ 2 * (f2 ^ 4 * f12) *
        ((f2 ^ 5 * f8 * f24) * Ring.inverse (f2 ^ 5 * f8 * f24)) +
      12 * X * f4 * f6 ^ 4 * f8 * f24 * f1 ^ 2 * (f2 ^ 5 * f8 * f24) *
        ((f2 ^ 4 * f12) * Ring.inverse (f2 ^ 4 * f12)) := by ring
  have hR2 : (6 * (f4 ^ 4 * f6 ^ 3 * f12 ^ 2 * Ring.inverse (f2 ^ 5 * f8 * f24)) +
        12 * (X * (f4 * f6 ^ 4 * f8 * f24 * Ring.inverse (f2 ^ 4 * f12)))) *
      (f1 ^ 2 * (f2 ^ 5 * f8 * f24) * (f2 ^ 4 * f12)) =
      6 * f4 ^ 4 * f6 ^ 3 * f12 ^ 2 * f1 ^ 2 * (f2 ^ 4 * f12) *
        ((f2 ^ 5 * f8 * f24) * Ring.inverse (f2 ^ 5 * f8 * f24)) +
      12 * X * f4 * f6 ^ 4 * f8 * f24 * f1 ^ 2 * (f2 ^ 5 * f8 * f24) *
        ((f2 ^ 4 * f12) * Ring.inverse (f2 ^ 4 * f12)) := by ring
  rw [hL2, hR2]

private lemma rd_four_nine_twelve_add_five_and_eleven_mod_twenty_four :
    PowerSeries.mk (fun n ↦ (rd 4 9 (12 * n + 5) : ZMod 24)) =
      6 * (eulerProd (ZMod 24) 2 (NeZero.ne 2) ^ 2 * eulerProd (ZMod 24) 3 (NeZero.ne 3) ^ 3 *
        eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 2 *
        Ring.inverse (eulerProd (ZMod 24) 1 (NeZero.ne 1) *
          eulerProd (ZMod 24) 4 (NeZero.ne 4) * eulerProd (ZMod 24) 12 (NeZero.ne 12))) ∧
    PowerSeries.mk (fun n ↦ (rd 4 9 (12 * n + 11) : ZMod 24)) =
      12 * (eulerProd (ZMod 24) 4 (NeZero.ne 4) * eulerProd (ZMod 24) 6 (NeZero.ne 6) *
        eulerProd (ZMod 24) 12 (NeZero.ne 12) *
        Ring.inverse (eulerProd (ZMod 24) 2 (NeZero.ne 2))) := by
  have hm1 := rd_four_nine_six_add_five_mod_twenty_four_m1
  set f1 := eulerProd (ZMod 24) 1 (NeZero.ne 1)
  set f2 := eulerProd (ZMod 24) 2 (NeZero.ne 2)
  set f3 := eulerProd (ZMod 24) 3 (NeZero.ne 3)
  set f4 := eulerProd (ZMod 24) 4 (NeZero.ne 4)
  set f6 := eulerProd (ZMod 24) 6 (NeZero.ne 6)
  set f12 := eulerProd (ZMod 24) 12 (NeZero.ne 12)
  have hu1 : IsUnit f1 := isUnit_eulerProd (ZMod 24) 1 (NeZero.ne 1)
  have hu2 : IsUnit f2 := isUnit_eulerProd (ZMod 24) 2 (NeZero.ne 2)
  have hu4 : IsUnit f4 := isUnit_eulerProd (ZMod 24) 4 (NeZero.ne 4)
  have hu6 : IsUnit f6 := isUnit_eulerProd (ZMod 24) 6 (NeZero.ne 6)
  have hu12 : IsUnit f12 := isUnit_eulerProd (ZMod 24) 12 (NeZero.ne 12)
  have hexp : PowerSeries.mk (fun n ↦ (rd 4 9 (6 * n + 5) : ZMod 24)) =
      expand 2 (NeZero.ne 2) (6 * (f2 ^ 4 * f3 ^ 3 * f6 ^ 2 *
        Ring.inverse (f1 ^ 5 * f4 * f12))) +
      X * expand 2 (NeZero.ne 2) (12 * (f2 * f3 ^ 4 * f4 * f12 *
        Ring.inverse (f1 ^ 4 * f6))) := by
    rw [hm1]
    dsimp only [f1, f2, f3, f4, f6, f12]
    simp only [map_mul, map_pow, map_ofNat,
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 1) (NeZero.ne 2) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) (by decide),
      expand_ringInverse_of_isUnit (NeZero.ne 2)
        (((isUnit_eulerProd_pow 1 (NeZero.ne 1) 5).mul
          (isUnit_eulerProd (ZMod 24) 4 (NeZero.ne 4))).mul
          (isUnit_eulerProd (ZMod 24) 12 (NeZero.ne 12))),
      expand_ringInverse_of_isUnit (NeZero.ne 2)
        ((isUnit_eulerProd_pow 1 (NeZero.ne 1) 4).mul
          (isUnit_eulerProd (ZMod 24) 6 (NeZero.ne 6)))]
    ring
  have h6_2 : (6 : (ZMod 24)⟦X⟧) * f2 ^ 2 = 6 * f1 ^ 4 := six_mul_eulerProd_two_sq_zmod24
  have h12_6 : (12 : (ZMod 24)⟦X⟧) * f6 = 12 * f3 ^ 2 := twelve_mul_eulerProd_six_zmod24
  have h12_2 : (12 : (ZMod 24)⟦X⟧) * f2 = 12 * f1 ^ 2 := twelve_mul_eulerProd_two_zmod24
  clear_value f1 f2 f3 f4 f6 f12
  refine ⟨?_, ?_⟩
  · have h0 := dissect_two_zero_of_eq hexp
    have hmk : dissect 2 0
        (PowerSeries.mk fun n ↦ (rd 4 9 (6 * n + 5) : ZMod 24)) =
        PowerSeries.mk (fun n ↦ (rd 4 9 (12 * n + 5) : ZMod 24)) := by
      ext n; simp only [coeff_dissect, coeff_mk]; congr 2; omega
    rw [hmk] at h0
    rw [h0]
    refine (((hu1.pow 5).mul hu4).mul hu12).mul_right_cancel ?_
    have hL : 6 * (f2 ^ 4 * f3 ^ 3 * f6 ^ 2 * Ring.inverse (f1 ^ 5 * f4 * f12)) *
        (f1 ^ 5 * f4 * f12) =
        f2 ^ 2 * f3 ^ 3 * f6 ^ 2 * (6 * f2 ^ 2) *
          ((f1 ^ 5 * f4 * f12) * Ring.inverse (f1 ^ 5 * f4 * f12)) := by ring
    have hR : 6 * (f2 ^ 2 * f3 ^ 3 * f6 ^ 2 * Ring.inverse (f1 * f4 * f12)) *
        (f1 ^ 5 * f4 * f12) =
        f2 ^ 2 * f3 ^ 3 * f6 ^ 2 * f1 ^ 4 * 6 *
          ((f1 * f4 * f12) * Ring.inverse (f1 * f4 * f12)) := by ring
    rw [hL, hR, Ring.mul_inverse_cancel _ (((hu1.pow 5).mul hu4).mul hu12),
      Ring.mul_inverse_cancel _ ((hu1.mul hu4).mul hu12),
      mul_one, mul_one, h6_2]
    ring
  · have h1 := dissect_two_one_of_eq hexp
    have hmk : dissect 2 1
        (PowerSeries.mk fun n ↦ (rd 4 9 (6 * n + 5) : ZMod 24)) =
        PowerSeries.mk (fun n ↦ (rd 4 9 (12 * n + 11) : ZMod 24)) := by
      ext n; simp only [coeff_dissect, coeff_mk]; congr 2; omega
    rw [hmk] at h1
    rw [h1]
    refine (((hu1.pow 4).mul hu6).mul hu2).mul_right_cancel ?_
    have hL : 12 * (f2 * f3 ^ 4 * f4 * f12 * Ring.inverse (f1 ^ 4 * f6)) *
        (f1 ^ 4 * f6 * f2) =
        f3 ^ 2 * f4 * f12 * f2 ^ 2 * (12 * f3 ^ 2) *
          ((f1 ^ 4 * f6) * Ring.inverse (f1 ^ 4 * f6)) := by ring
    have hR : 12 * (f4 * f6 * f12 * Ring.inverse f2) * (f1 ^ 4 * f6 * f2) =
        f4 * f6 ^ 2 * f1 ^ 2 * (12 * f1 ^ 2) * f12 * (f2 * Ring.inverse f2) := by ring
    rw [hL, hR, Ring.mul_inverse_cancel _ ((hu1.pow 4).mul hu6),
      Ring.mul_inverse_cancel _ hu2, mul_one, mul_one, ← h12_6, ← h12_2]
    have hL2 : f3 ^ 2 * f4 * f12 * f2 ^ 2 * (12 * f6) =
        f4 * f12 * f2 ^ 2 * f6 * (12 * f3 ^ 2) := by ring
    have hR2 : f4 * f6 ^ 2 * f1 ^ 2 * (12 * f2) * f12 =
        f4 * f6 ^ 2 * f2 * f12 * (12 * f1 ^ 2) := by ring
    rw [hL2, hR2, ← h12_6, ← h12_2]
    ring

/-- **Theorem 6.1 (1)** (`\label{cong24-1}`, line 373):
$\mathrm{RD}^{(4,9)}(24n+23) \equiv 0 \pmod{24}$ for all $n \ge 0$. -/
theorem rd_four_nine_twenty_four_add_twenty_three_mod_twenty_four (n : ℕ) :
    rd 4 9 (24 * n + 23) ≡ 0 [MOD 24] := by
  rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hm3 := rd_four_nine_twelve_add_five_and_eleven_mod_twenty_four.2
  have hexp : 12 * (eulerProd (ZMod 24) 4 (NeZero.ne 4) * eulerProd (ZMod 24) 6 (NeZero.ne 6) *
      eulerProd (ZMod 24) 12 (NeZero.ne 12) *
      Ring.inverse (eulerProd (ZMod 24) 2 (NeZero.ne 2))) =
      expand 2 (NeZero.ne 2) (12 * (eulerProd (ZMod 24) 2 (NeZero.ne 2) *
        eulerProd (ZMod 24) 3 (NeZero.ne 3) * eulerProd (ZMod 24) 6 (NeZero.ne 6) *
        Ring.inverse (eulerProd (ZMod 24) 1 (NeZero.ne 1)))) := by
    simp only [map_mul, map_ofNat,
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 1) (NeZero.ne 2) (by decide),
      expand_ringInverse_of_isUnit (NeZero.ne 2) (isUnit_eulerProd (ZMod 24) 1 (NeZero.ne 1))]
  rw [hexp] at hm3
  have hc := congrArg (coeff (2 * n + 1)) hm3
  simp only [coeff_mk, coeff_expand] at hc
  have hidx : 12 * (2 * n + 1) + 11 = 24 * n + 23 := by omega
  have hndvd2 : ¬ 2 ∣ 2 * n + 1 := by omega
  rw [hidx] at hc
  simpa [hndvd2] using hc

private lemma ring_id_twenty_four_m4 {R : Type*} [CommRing R] (x f1 f2 f3 f4 f6 f12 : R)
    (hu1 : IsUnit f1) (hu2 : IsUnit f2) (hu4 : IsUnit f4) (hu12 : IsUnit f12)
    (h12 : f3 ^ 3 * Ring.inverse f1 =
      f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12) + x * (f12 ^ 3 * Ring.inverse f4)) :
    6 * (f2 ^ 2 * f3 ^ 3 * f6 ^ 2 * Ring.inverse (f1 * f4 * f12)) =
      6 * (f4 ^ 2 * f6 ^ 4 * Ring.inverse (f12 ^ 2)) +
      6 * (x * (f2 ^ 2 * f6 ^ 2 * f12 ^ 2 * Ring.inverse (f4 ^ 2))) := by
  have hu_all : IsUnit ((f1 * f4 * f12) * (f2 ^ 2 * f12) * (f12 ^ 2) * (f4 ^ 2)) :=
    ((((hu1.mul hu4).mul hu12).mul ((hu2.pow 2).mul hu12)).mul (hu12.pow 2)).mul (hu4.pow 2)
  refine hu_all.mul_right_cancel ?_
  have h12' : f3 ^ 3 = f1 *
      (f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12) + x * (f12 ^ 3 * Ring.inverse f4)) := by
    calc f3 ^ 3 = (f3 ^ 3 * Ring.inverse f1) * f1 := by
          rw [mul_assoc, Ring.inverse_mul_cancel _ hu1, mul_one]
      _ = _ := by rw [h12, mul_comm]
  have hL : 6 * (f2 ^ 2 * f3 ^ 3 * f6 ^ 2 * Ring.inverse (f1 * f4 * f12)) *
      ((f1 * f4 * f12) * (f2 ^ 2 * f12) * f12 ^ 2 * f4 ^ 2) =
      6 * f2 ^ 2 * f6 ^ 2 * (f2 ^ 2 * f12) * f12 ^ 2 * f4 ^ 2 * f3 ^ 3 *
        ((f1 * f4 * f12) * Ring.inverse (f1 * f4 * f12)) := by ring
  rw [hL, Ring.mul_inverse_cancel _ ((hu1.mul hu4).mul hu12), mul_one, h12']
  have hL2 : 6 * f2 ^ 2 * f6 ^ 2 * (f2 ^ 2 * f12) * f12 ^ 2 * f4 ^ 2 *
      (f1 * (f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12) + x * (f12 ^ 3 * Ring.inverse f4))) =
      6 * f1 * f2 ^ 2 * f4 ^ 5 * f6 ^ 4 * f12 ^ 2 *
        ((f2 ^ 2 * f12) * Ring.inverse (f2 ^ 2 * f12)) +
      6 * x * f1 * f2 ^ 4 * f4 * f6 ^ 2 * f12 ^ 6 * (f4 * Ring.inverse f4) := by ring
  have hR2 : (6 * (f4 ^ 2 * f6 ^ 4 * Ring.inverse (f12 ^ 2)) +
        6 * (x * (f2 ^ 2 * f6 ^ 2 * f12 ^ 2 * Ring.inverse (f4 ^ 2)))) *
      ((f1 * f4 * f12) * (f2 ^ 2 * f12) * f12 ^ 2 * f4 ^ 2) =
      6 * f1 * f2 ^ 2 * f4 ^ 5 * f6 ^ 4 * f12 ^ 2 * (f12 ^ 2 * Ring.inverse (f12 ^ 2)) +
      6 * x * f1 * f2 ^ 4 * f4 * f6 ^ 2 * f12 ^ 6 * (f4 ^ 2 * Ring.inverse (f4 ^ 2)) := by ring
  rw [hL2, hR2,
    Ring.mul_inverse_cancel _ ((hu2.pow 2).mul hu12),
    Ring.mul_inverse_cancel _ hu4,
    Ring.mul_inverse_cancel _ (hu12.pow 2),
    Ring.mul_inverse_cancel _ (hu4.pow 2)]

private lemma rd_four_nine_twelve_add_five_mod_twenty_four_m4 :
    PowerSeries.mk (fun n ↦ (rd 4 9 (12 * n + 5) : ZMod 24)) =
      6 * (eulerProd (ZMod 24) 4 (NeZero.ne 4) ^ 2 * eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 4 *
        Ring.inverse (eulerProd (ZMod 24) 12 (NeZero.ne 12) ^ 2)) +
      6 * (X * (eulerProd (ZMod 24) 2 (NeZero.ne 2) ^ 2 * eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 2 *
        eulerProd (ZMod 24) 12 (NeZero.ne 12) ^ 2 *
        Ring.inverse (eulerProd (ZMod 24) 4 (NeZero.ne 4) ^ 2))) := by
  rw [rd_four_nine_twelve_add_five_and_eleven_mod_twenty_four.1]
  exact ring_id_twenty_four_m4 X
    (eulerProd (ZMod 24) 1 (NeZero.ne 1))
    (eulerProd (ZMod 24) 2 (NeZero.ne 2))
    (eulerProd (ZMod 24) 3 (NeZero.ne 3))
    (eulerProd (ZMod 24) 4 (NeZero.ne 4))
    (eulerProd (ZMod 24) 6 (NeZero.ne 6))
    (eulerProd (ZMod 24) 12 (NeZero.ne 12))
    (isUnit_eulerProd (ZMod 24) 1 (NeZero.ne 1))
    (isUnit_eulerProd (ZMod 24) 2 (NeZero.ne 2))
    (isUnit_eulerProd (ZMod 24) 4 (NeZero.ne 4))
    (isUnit_eulerProd (ZMod 24) 12 (NeZero.ne 12))
    (eulerProd_three_cube_mul_inv_two_dissection (ZMod 24))

private lemma rd_four_nine_twenty_four_add_five_and_seventeen_mod_twenty_four :
    PowerSeries.mk (fun n ↦ (rd 4 9 (24 * n + 5) : ZMod 24)) =
      6 * eulerProd (ZMod 24) 2 (NeZero.ne 2) ^ 2 ∧
    PowerSeries.mk (fun n ↦ (rd 4 9 (24 * n + 17) : ZMod 24)) =
      6 * (eulerProd (ZMod 24) 3 (NeZero.ne 3) ^ 2 * eulerProd (ZMod 24) 6 (NeZero.ne 6) ^ 2 *
        Ring.inverse (eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2)) := by
  set f1 := eulerProd (ZMod 24) 1 (NeZero.ne 1)
  set f2 := eulerProd (ZMod 24) 2 (NeZero.ne 2)
  set f3 := eulerProd (ZMod 24) 3 (NeZero.ne 3)
  set f6 := eulerProd (ZMod 24) 6 (NeZero.ne 6)
  have hu1 : IsUnit f1 := isUnit_eulerProd (ZMod 24) 1 (NeZero.ne 1)
  have hu2 : IsUnit f2 := isUnit_eulerProd (ZMod 24) 2 (NeZero.ne 2)
  have hu6 : IsUnit f6 := isUnit_eulerProd (ZMod 24) 6 (NeZero.ne 6)
  have hexp : PowerSeries.mk (fun n ↦ (rd 4 9 (12 * n + 5) : ZMod 24)) =
      expand 2 (NeZero.ne 2) (6 * (f2 ^ 2 * f3 ^ 4 * Ring.inverse (f6 ^ 2))) +
      X * expand 2 (NeZero.ne 2) (6 * (f1 ^ 2 * f3 ^ 2 * f6 ^ 2 * Ring.inverse (f2 ^ 2))) := by
    rw [rd_four_nine_twelve_add_five_mod_twenty_four_m4]
    dsimp only [f1, f2, f3, f6]
    simp only [map_mul, map_pow, map_ofNat,
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) (by decide),
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 1) (NeZero.ne 2) (by decide),
      expand_ringInverse_of_isUnit (NeZero.ne 2) (isUnit_eulerProd_pow 6 (NeZero.ne 6) 2),
      expand_ringInverse_of_isUnit (NeZero.ne 2) (isUnit_eulerProd_pow 2 (NeZero.ne 2) 2)]
    ring
  have h6_6 : (6 : (ZMod 24)⟦X⟧) * f6 ^ 2 = 6 * f3 ^ 4 := six_mul_eulerProd_six_sq_zmod24
  have h6_2 : (6 : (ZMod 24)⟦X⟧) * f2 ^ 2 = 6 * f1 ^ 4 := six_mul_eulerProd_two_sq_zmod24
  clear_value f1 f2 f3 f6
  refine ⟨?_, ?_⟩
  · have h0 := dissect_two_zero_of_eq hexp
    have hmk : dissect 2 0
        (PowerSeries.mk fun n ↦ (rd 4 9 (12 * n + 5) : ZMod 24)) =
        PowerSeries.mk (fun n ↦ (rd 4 9 (24 * n + 5) : ZMod 24)) := by
      ext n; simp only [coeff_dissect, coeff_mk]; congr 2; omega
    rw [hmk] at h0
    rw [h0]
    refine (hu6.pow 2).mul_right_cancel ?_
    have hL : 6 * (f2 ^ 2 * f3 ^ 4 * Ring.inverse (f6 ^ 2)) * f6 ^ 2 =
        f2 ^ 2 * (6 * f3 ^ 4) * (f6 ^ 2 * Ring.inverse (f6 ^ 2)) := by ring
    rw [hL, Ring.mul_inverse_cancel _ (hu6.pow 2), mul_one, ← h6_6]
    ring
  · have h1 := dissect_two_one_of_eq hexp
    have hmk : dissect 2 1
        (PowerSeries.mk fun n ↦ (rd 4 9 (12 * n + 5) : ZMod 24)) =
        PowerSeries.mk (fun n ↦ (rd 4 9 (24 * n + 17) : ZMod 24)) := by
      ext n; simp only [coeff_dissect, coeff_mk]; congr 2; omega
    rw [hmk] at h1
    rw [h1]
    refine ((hu2.pow 2).mul (hu1.pow 2)).mul_right_cancel ?_
    have hL : 6 * (f1 ^ 2 * f3 ^ 2 * f6 ^ 2 * Ring.inverse (f2 ^ 2)) * (f2 ^ 2 * f1 ^ 2) =
        f3 ^ 2 * f6 ^ 2 * (6 * f1 ^ 4) * (f2 ^ 2 * Ring.inverse (f2 ^ 2)) := by ring
    have hR : 6 * (f3 ^ 2 * f6 ^ 2 * Ring.inverse (f1 ^ 2)) * (f2 ^ 2 * f1 ^ 2) =
        f3 ^ 2 * f6 ^ 2 * (6 * f2 ^ 2) * (f1 ^ 2 * Ring.inverse (f1 ^ 2)) := by ring
    rw [hL, hR, Ring.mul_inverse_cancel _ (hu2.pow 2),
      Ring.mul_inverse_cancel _ (hu1.pow 2), mul_one, mul_one, h6_2]

/-- **Theorem 6.1 (2)** (`\label{cong24-2}`, line 374):
$\mathrm{RD}^{(4,9)}(48n+29) \equiv 0 \pmod{24}$ for all $n \ge 0$. -/
theorem rd_four_nine_forty_eight_add_twenty_nine_mod_twenty_four (n : ℕ) :
    rd 4 9 (48 * n + 29) ≡ 0 [MOD 24] := by
  rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hm5 := rd_four_nine_twenty_four_add_five_and_seventeen_mod_twenty_four.1
  have hexp : 6 * eulerProd (ZMod 24) 2 (NeZero.ne 2) ^ 2 =
      expand 2 (NeZero.ne 2) (6 * eulerProd (ZMod 24) 1 (NeZero.ne 1) ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat,
      expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 1) (NeZero.ne 2) (by decide)]
  rw [hexp] at hm5
  have hc := congrArg (coeff (2 * n + 1)) hm5
  simp only [coeff_mk, coeff_expand] at hc
  have hidx : 24 * (2 * n + 1) + 5 = 48 * n + 29 := by omega
  have hndvd2 : ¬ 2 ∣ 2 * n + 1 := by omega
  rw [hidx] at hc
  simpa [hndvd2] using hc

/-- **Theorem 6.1 (3)** (`\label{cong24-3}`, line 375):
$\mathrm{RD}^{(4,9)}(96n+89) \equiv 0 \pmod{24}$ for all $n \ge 0$. -/
theorem rd_four_nine_ninety_six_add_eighty_nine_mod_twenty_four (n : ℕ) :
    rd 4 9 (96 * n + 89) ≡ 0 [MOD 24] := by
  have hm6 := rd_four_nine_twenty_four_add_five_and_seventeen_mod_twenty_four.2
  rw [← rd_four_nine_six_add_five_mod_twenty_four_step1] at hm6
  have hc := congrArg (coeff (4 * n + 3)) hm6
  simp only [coeff_mk] at hc
  have hidx1 : 24 * (4 * n + 3) + 17 = 96 * n + 89 := by omega
  have hidx2 : 6 * (4 * n + 3) + 5 = 24 * n + 23 := by omega
  rw [hidx1, hidx2] at hc
  rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hc]
  have h23 := rd_four_nine_twenty_four_add_twenty_three_mod_twenty_four n
  rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h23
  push_cast at h23
  exact h23

end Section6

end Papers.arxiv_2506_07704
