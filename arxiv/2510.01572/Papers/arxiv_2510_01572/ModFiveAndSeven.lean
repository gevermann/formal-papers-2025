module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, "Elementary Proofs and
   Generalizations of Recent Congruences of Thejitha and Fathima", arXiv:2510.01572,
   https://arxiv.org/abs/2510.01572. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01572.Basic

import PaperLib.NumberTheory.ModularForms.PartitionCongruence
import PaperLib.NumberTheory.QSeries.PartitionCongruences
import PaperLib.NumberTheory.QSeries.QuintupleSpecializations
import Mathlib.Data.ZMod.Basic

/-!
# Congruences Modulo $7$ and $5$ for Odd-Colored Partitions

Formalization of the modulo-$7$ infinite families from Section 1 (`thm:infinite_families_mod7`)
and the modulo-$5$ congruences from Section 3 (`thm:TF_mod5` and `cor:infinite_family_mod5`) of
James A. Sellers, *"Elementary Proofs and Generalizations of Recent Congruences of Thejitha and
Fathima"* (`arXiv:2510.01572`). All results are proved under standard Lean axioms.

## Main declarations

* `thm_infinite_families_mod7_part1`, `thm_infinite_families_mod7_part2`,
  `thm_infinite_families_mod7_part3`, `thm_infinite_families_mod7_part4`,
  `thm_infinite_families_mod7_part5`, `thm_infinite_families_mod7`: the five infinite families
  of congruences modulo $7$ for $a_k(n)$.
* `thm_TF_mod5`: $a_5(5 n + 3) \equiv 0 \pmod{5}$ for all $n \ge 0$.
* `cor_infinite_family_mod5`: $a_{5 j + 5}(5 n + 3) \equiv 0 \pmod{5}$ for all $j, n \ge 0$.

## Source correspondence

Corresponds to `Thejitha_Fathima_ElementaryProofs_Oct1_2025.tex`
(`arXiv:2510.01572`): Theorem 1.1 (`\label{thm:infinite_families_mod7}`), Theorem 1.2
(`\label{thm:TF_mod5}`), Section 3 proof, and Corollary 3.1 (`\label{cor:infinite_family_mod5}`).
-/

public section

namespace Papers.arxiv_2510_01572

open PowerSeries PaperLib.PowerSeries

/-! ### Shared Prime-Characteristic Generating-Function and Divisibility Helpers -/

private lemma oddColoredPartitionSeries_eq_mul_expand_prime {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    ∃ g : (ZMod p)⟦X⟧,
      oddColoredPartitionSeries (ZMod p) k =
        (pentagonalSeries (ZMod p) ^ (p - k) *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod p)) ^ (k - 1)) *
          expand p hp.ne_zero g := by
  refine ⟨(((fUnit (ZMod p) 1 one_ne_zero)⁻¹ : ((ZMod p)⟦X⟧)ˣ) : (ZMod p)⟦X⟧), ?_⟩
  rw [oddColoredPartitionSeries_eq_fUnit hk1]
  have hpow : (fUnit (ZMod p) 1 one_ne_zero)⁻¹ ^ k =
      fUnit (ZMod p) 1 one_ne_zero ^ (p - k) *
        (fUnit (ZMod p) (p * 1) (mul_ne_zero hp.ne_zero one_ne_zero))⁻¹ := by
    have hinv : (fUnit (ZMod p) (p * 1) (mul_ne_zero hp.ne_zero one_ne_zero))⁻¹ =
        (fUnit (ZMod p) 1 one_ne_zero)⁻¹ ^ (1 * p) := by
      rw [show (fUnit (ZMod p) (p * 1) (mul_ne_zero hp.ne_zero one_ne_zero))⁻¹ =
          (fUnit (ZMod p) (1 * p) (mul_ne_zero one_ne_zero hp.ne_zero))⁻¹ ^ 1 by
        simp only [mul_one, one_mul, pow_one]]
      exact (fUnit_inv_expand_prime hp one_ne_zero 1).symm
    rw [hinv, show 1 * p = (p - k) + k by omega, pow_add, ← mul_assoc, ← mul_pow,
      mul_inv_cancel, one_pow, one_mul]
  have hunit : fUnit (ZMod p) 2 (NeZero.ne 2) ^ (k - 1) * (fUnit (ZMod p) 1 one_ne_zero)⁻¹ ^ k =
      fUnit (ZMod p) 1 one_ne_zero ^ (p - k) * fUnit (ZMod p) 2 (NeZero.ne 2) ^ (k - 1) *
        expandUnits (ZMod p) p hp.ne_zero (fUnit (ZMod p) 1 one_ne_zero)⁻¹ := by
    rw [map_inv, expandUnits_fUnit, hpow]; ac_rfl
  rw [hunit, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    fUnit_val, fUnit_val, fSeries_one, fSeries_def, expandUnits_val]

private lemma coeff_zmod7_eq_zero_of_dvd (f : ℤ⟦X⟧) {g : (ZMod 7)⟦X⟧}
    (hfg : PowerSeries.map (Int.castRingHom (ZMod 7)) f = g)
    {n : ℕ} (hd : (7 : ℤ) ∣ coeff n f) : coeff n g = 0 := by
  rw [← hfg, coeff_map]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff n f) 7).mpr hd

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_dvd_mul_succ_int (x : ℤ) : (2 : ℤ) ∣ x * (x + 1) := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma coeff_X_mul_add_one {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (X * f) = coeff n f := by
  rw [← pow_one (X : R⟦X⟧), coeff_X_pow_mul']; simp

private lemma mod7_dissect_mul_expand_zero {A g : (ZMod 7)⟦X⟧} {r : ℕ} (hr : r < 7)
    (hA : ∀ n : ℕ, coeff (7 * n + r) A = 0) :
    dissect 7 r (A * expand 7 (NeZero.ne 7) g) = 0 := by
  rw [dissect_mul_expand (NeZero.ne 7) hr]
  have hdis : dissect 7 r A = 0 := by ext n; rw [coeff_dissect, map_zero]; exact hA n
  rw [hdis, zero_mul]

private lemma mod7_family_of_dissect_zero {k r : ℕ} (hk : 1 ≤ k) (hr : r < 7)
    (hdis : dissect 7 r (oddColoredPartitionSeries (ZMod 7) k) = 0) (j n : ℕ) :
    oddColoredPartitionCount (7 * j + k) (7 * n + r) ≡ 0 [MOD 7] := by
  rw [show 7 * j + k = k + j * 7 by ring]
  exact oddColoredPartitionCount_add_mul_prime_modEq_zero (by decide : Nat.Prime 7) hk hr
    (oddColoredPartitionCount_modEq_zero_of_dissect_eq_zero hdis) j n

private lemma seven_dvd_of_zmod7_sq (e d : ℤ)
    (hmod : ∀ x y : ZMod 7, (e : ZMod 7) * x ^ 2 + (d : ZMod 7) * y ^ 2 = 0 → x = 0)
    (a b c : ℤ) (heq : e * a ^ 2 + d * b ^ 2 = 7 * c) : (7 : ℤ) ∣ a := by
  have hcast := congrArg (Int.cast : ℤ → ZMod 7) heq; push_cast at hcast
  rw [show (7 : ZMod 7) = 0 by decide, zero_mul] at hcast
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp (hmod _ _ hcast)

private lemma seven_dvd_coeff_expand_mul_expand {d₁ d₂ : ℕ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (f g : ℤ⟦X⟧) (n : ℕ)
    (h : ∀ q₁ q₂ : ℕ, d₁ * q₁ + d₂ * q₂ = n → (7 : ℤ) ∣ coeff q₁ f * coeff q₂ g) :
    (7 : ℤ) ∣ coeff n (expand d₁ hd₁ f * expand d₂ hd₂ g) := by
  rw [coeff_mul]; refine Finset.dvd_sum fun ab hab ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  by_cases h1 : d₁ ∣ ab.1
  · obtain ⟨q₁, hq₁⟩ := h1
    by_cases h2 : d₂ ∣ ab.2
    · obtain ⟨q₂, hq₂⟩ := h2
      rw [hq₁, hq₂, coeff_expand_mul, coeff_expand_mul]; exact h q₁ q₂ (by omega)
    · rw [coeff_expand_of_not_dvd d₂ hd₂ _ h2, mul_zero]; exact dvd_zero _
  · rw [coeff_expand_of_not_dvd d₁ hd₁ _ h1, zero_mul]; exact dvd_zero _

private lemma seven_dvd_coeff_Q1_Q1 {d₁ d₂ : ℕ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (n : ℕ)
    (h : ∀ u v : ℤ, d₁ * pentagonal u + d₂ * pentagonal v = n → (7 : ℤ) ∣ 6 * u - 1) :
    (7 : ℤ) ∣ coeff n
      (expand d₁ hd₁ (quintupleOneSeries ℤ) * expand d₂ hd₂ (quintupleOneSeries ℤ)) := by
  refine seven_dvd_coeff_expand_mul_expand hd₁ hd₂ _ _ n fun q₁ q₂ hq ↦ ?_
  by_cases ha : q₁ ∈ Set.range pentagonal
  · obtain ⟨u, rfl⟩ := ha
    by_cases hb : q₂ ∈ Set.range pentagonal
    · obtain ⟨v, rfl⟩ := hb
      rw [coeff_quintupleOneSeries_pentagonal, coeff_quintupleOneSeries_pentagonal, Int.cast_id]
      obtain ⟨t, ht⟩ := h u v hq; exact dvd_mul_of_dvd_left ⟨-t, by linarith [ht]⟩ _
    · rw [coeff_quintupleOneSeries_eq_zero ℤ hb, mul_zero]; exact dvd_zero _
  · rw [coeff_quintupleOneSeries_eq_zero ℤ ha, zero_mul]; exact dvd_zero _

private lemma seven_dvd_coeff_Q1_QA {d₁ d₂ : ℕ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (n : ℕ)
    (h : ∀ u v : ℤ, d₁ * pentagonal u + d₂ * (3 * v ^ 2 - 2 * v).toNat = n →
      (7 : ℤ) ∣ 6 * u - 1) :
    (7 : ℤ) ∣ coeff n
      (expand d₁ hd₁ (quintupleOneSeries ℤ) * expand d₂ hd₂ (quintupleAltSeries ℤ)) := by
  refine seven_dvd_coeff_expand_mul_expand hd₁ hd₂ _ _ n fun q₁ q₂ hq ↦ ?_
  by_cases ha : q₁ ∈ Set.range pentagonal
  · obtain ⟨u, rfl⟩ := ha
    by_cases hb : ∃ v : ℤ, (3 * v ^ 2 - 2 * v).toNat = q₂
    · obtain ⟨v, rfl⟩ := hb
      rw [coeff_quintupleOneSeries_pentagonal, coeff_quintupleAltSeries_quad, Int.cast_id]
      obtain ⟨t, ht⟩ := h u v hq; exact dvd_mul_of_dvd_left ⟨-t, by linarith [ht]⟩ _
    · push Not at hb; rw [coeff_quintupleAltSeries_eq_zero ℤ hb, mul_zero]; exact dvd_zero _
  · rw [coeff_quintupleOneSeries_eq_zero ℤ ha, zero_mul]; exact dvd_zero _

private lemma seven_dvd_coeff_QA_QA {d₁ d₂ : ℕ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (n : ℕ)
    (h : ∀ u v : ℤ,
      d₁ * (3 * u ^ 2 - 2 * u).toNat + d₂ * (3 * v ^ 2 - 2 * v).toNat = n →
        (7 : ℤ) ∣ 3 * u - 1) :
    (7 : ℤ) ∣ coeff n
      (expand d₁ hd₁ (quintupleAltSeries ℤ) * expand d₂ hd₂ (quintupleAltSeries ℤ)) := by
  refine seven_dvd_coeff_expand_mul_expand hd₁ hd₂ _ _ n fun q₁ q₂ hq ↦ ?_
  by_cases ha : ∃ u : ℤ, (3 * u ^ 2 - 2 * u).toNat = q₁
  · obtain ⟨u, rfl⟩ := ha
    by_cases hb : ∃ v : ℤ, (3 * v ^ 2 - 2 * v).toNat = q₂
    · obtain ⟨v, rfl⟩ := hb
      rw [coeff_quintupleAltSeries_quad, coeff_quintupleAltSeries_quad, Int.cast_id]
      obtain ⟨t, ht⟩ := h u v hq; exact dvd_mul_of_dvd_left ⟨-t, by linarith [ht]⟩ _
    · push Not at hb; rw [coeff_quintupleAltSeries_eq_zero ℤ hb, mul_zero]; exact dvd_zero _
  · push Not at ha; rw [coeff_quintupleAltSeries_eq_zero ℤ ha, zero_mul]; exact dvd_zero _

private lemma pentagonalSeries_pow_four_mul_expand_two_sq (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 4 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      expand 4 (NeZero.ne 4) (quintupleOneSeries R) ^ 2 -
        (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (quintupleAltSeries R) ^ 2) := by
  set P := pentagonalSeries R; set P2 := expand 2 (NeZero.ne 2) P
  set P4 := expand 4 (NeZero.ne 4) P; set P8 := expand 8 (NeZero.ne 8) P
  have hDsq : DSeries R ^ 2 = expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 -
      (4 : ℕ) • (X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2) := by
    have h := congrArg (rescale (-1 : R)) (PowerSeries.ramanujanPhi_sq_eq_expand_two_add (R := R))
    rw [DSeries_def]
    simpa only [map_pow, map_add, map_nsmul, map_mul, rescale_X, show C (-1 : R) * X = -X by simp,
      PowerSeries.rescale_neg_one_expand_even (NeZero.ne 2) (by decide),
      PowerSeries.rescale_neg_one_expand_even (NeZero.ne 4) (by decide),
      neg_mul, smul_neg, ← sub_eq_add_neg] using h
  have hQ1 : expand 4 (NeZero.ne 4) (quintupleOneSeries R) =
      expand 2 (NeZero.ne 2) (ramanujanPhi R) * P2 ^ 2 := by
    refine ((isUnit_expand_pentagonalSeries R (NeZero.ne 8)).pow 2).mul_right_cancel ?_
    have hL : expand 4 (NeZero.ne 4) (quintupleOneSeries R) * P8 ^ 2 = P4 ^ 5 := by
      simpa only [map_mul, map_pow, ← expand_mul] using
        congrArg (expand 4 (NeZero.ne 4)) (quintupleOneSeries_mul_expand_two_sq R)
    have hR : expand 2 (NeZero.ne 2) (ramanujanPhi R) * P2 ^ 2 * P8 ^ 2 = P4 ^ 5 := by
      simpa only [map_mul, map_pow, ← expand_mul] using congrArg (expand 2 (NeZero.ne 2))
        (ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R))
    rw [hL, hR]
  have hQA : expand 2 (NeZero.ne 2) (quintupleAltSeries R) =
      expand 4 (NeZero.ne 4) (ramanujanPsi R) * P2 ^ 2 := by
    refine (isUnit_expand_pentagonalSeries R (NeZero.ne 4)).mul_right_cancel ?_
    have hL : expand 2 (NeZero.ne 2) (quintupleAltSeries R) * P4 = P2 ^ 2 * P8 ^ 2 := by
      simpa only [map_mul, map_pow, ← expand_mul] using
        congrArg (expand 2 (NeZero.ne 2)) (quintupleAltSeries_mul_expand_two R)
    have hpsi : P4 * expand 4 (NeZero.ne 4) (ramanujanPsi R) = P8 ^ 2 := by
      simpa only [map_mul, map_pow, ← expand_mul] using
        congrArg (expand 4 (NeZero.ne 4)) (pentagonalSeries_mul_ramanujanPsi (R := R))
    rw [hL, ← hpsi]; ring
  have hD2 : DSeries R * P2 = P ^ 2 := by
    have h := DSeries_mul_f_two R; rwa [fSeries_one, fSeries_def] at h
  calc P ^ 4 * P2 ^ 2 = (DSeries R * P2) ^ 2 * P2 ^ 2 := by rw [hD2]; ring
    _ = DSeries R ^ 2 * P2 ^ 4 := by ring
    _ = (expand 2 (NeZero.ne 2) (ramanujanPhi R) * P2 ^ 2) ^ 2 -
          (4 : ℕ) • (X * (expand 4 (NeZero.ne 4) (ramanujanPsi R) * P2 ^ 2) ^ 2) := by
          rw [hDsq, sub_mul, smul_mul_assoc]; ring
    _ = expand 4 (NeZero.ne 4) (quintupleOneSeries R) ^ 2 -
          (4 : ℕ) • (X * expand 2 (NeZero.ne 2) (quintupleAltSeries R) ^ 2) := by
          rw [hQ1, hQA]

/-! ### Section 1: Theorem 1.1 (`thm_infinite_families_mod7`) -/

/-- Modulo-$7$ congruence family: $a_{7 j + 1}(7 n + 5) \equiv 0 \pmod{7}$ for all $j, n \ge 0$. -/
theorem thm_infinite_families_mod7_part1 (j n : ℕ) :
    oddColoredPartitionCount (7 * j + 1) (7 * n + 5) ≡ 0 [MOD 7] := by
  have h1 : ∀ m : ℕ, oddColoredPartitionCount 1 (7 * m + 5) ≡ 0 [MOD 7] := fun m ↦ by
    rw [oddColoredPartitionCount_one]
    exact Nat.Partition.card_partition_seven_mul_add_five_modEq_zero m
  rw [show 7 * j + 1 = 1 + j * 7 by ring]
  exact oddColoredPartitionCount_add_mul_prime_modEq_zero (by decide : Nat.Prime 7)
    (by decide : 1 ≤ 1) (by decide : 5 < 7) h1 j n

/-- Modulo-$7$ congruence family: $a_{7 j + 7}(7 n + 3) \equiv 0 \pmod{7}$ for all $j, n \ge 0$. -/
theorem thm_infinite_families_mod7_part5 (j n : ℕ) :
    oddColoredPartitionCount (7 * j + 7) (7 * n + 3) ≡ 0 [MOD 7] := by
  obtain ⟨g, hg⟩ := oddColoredPartitionSeries_eq_mul_expand_prime
    (by decide : Nat.Prime 7) (by decide : 1 ≤ 7) (by decide : 7 ≤ 7)
  rw [Nat.sub_self, pow_zero, one_mul, ← map_pow] at hg
  refine mod7_family_of_dissect_zero (by decide) (by decide) ?_ j n
  rw [hg]; refine mod7_dissect_mul_expand_zero (by decide) fun m ↦ ?_
  by_cases hd : 2 ∣ 7 * m + 3
  · obtain ⟨q, hq⟩ := hd
    rw [hq, coeff_expand_mul, show q = 7 * (q / 7) + 5 by omega]
    exact PowerSeries.coeff_pentagonalSeries_pow_six_mod_seven (q / 7)
  · exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd

/-- Modulo-$7$ congruence family: $a_{7 j + 4}(7 n + 4) \equiv 0 \pmod{7}$ for all $j, n \ge 0$. -/
theorem thm_infinite_families_mod7_part3 (j n : ℕ) :
    oddColoredPartitionCount (7 * j + 4) (7 * n + 4) ≡ 0 [MOD 7] := by
  obtain ⟨g, hg⟩ := oddColoredPartitionSeries_eq_mul_expand_prime
    (by decide : Nat.Prime 7) (by decide : 1 ≤ 4) (by decide : 4 ≤ 7)
  change oddColoredPartitionSeries (ZMod 7) 4 =
      (pentagonalSeries (ZMod 7) ^ 3 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 7)) ^ 3) *
        expand 7 _ g at hg
  rw [← map_pow, pentagonalSeries_cube_eq_jacobiCubeSeries] at hg
  refine mod7_family_of_dissect_zero (by decide) (by decide) ?_ j n
  rw [hg]; refine mod7_dissect_mul_expand_zero (by decide) fun m ↦ ?_
  refine coeff_zmod7_eq_zero_of_dvd
    (expand 1 one_ne_zero (jacobiCubeSeries ℤ) * expand 2 (NeZero.ne 2) (jacobiCubeSeries ℤ))
    (by rw [expand_one, AlgHom.id_apply, map_mul, map_expand, map_jacobiCubeSeries])
    (seven_dvd_coeff_expand_mul_expand one_ne_zero (NeZero.ne 2) _ _ (7 * m + 4)
      fun q₁ q₂ hq ↦ ?_)
  by_cases ha : ∃ u : ℕ, u * (u + 1) / 2 = q₁
  · obtain ⟨u, rfl⟩ := ha; by_cases hb : ∃ v : ℕ, v * (v + 1) / 2 = q₂
    · obtain ⟨v, rfl⟩ := hb
      rw [coeff_jacobiCubeSeries_tri, coeff_jacobiCubeSeries_tri]
      have hu2 : 2 * ((u * (u + 1) / 2 : ℕ) : ℤ) = (u : ℤ) * ((u : ℤ) + 1) := by
        exact_mod_cast two_mul_tri_nat u
      have hv2 : 2 * ((v * (v + 1) / 2 : ℕ) : ℤ) = (v : ℤ) * ((v : ℤ) + 1) := by
        exact_mod_cast two_mul_tri_nat v
      have hsum : ((u * (u + 1) / 2 : ℕ) : ℤ) + 2 * ((v * (v + 1) / 2 : ℕ) : ℤ) =
          7 * (m : ℤ) + 4 := by
        exact_mod_cast (by omega : u * (u + 1) / 2 + 2 * (v * (v + 1) / 2) = 7 * m + 4)
      have hsq : 1 * (2 * (u : ℤ) + 1) ^ 2 + 2 * (2 * (v : ℤ) + 1) ^ 2 =
          7 * (8 * (m : ℤ) + 5) := by linear_combination 8 * hsum - 4 * hu2 - 8 * hv2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (seven_dvd_of_zmod7_sq 1 2 (by decide)
        (2 * (u : ℤ) + 1) (2 * (v : ℤ) + 1) (8 * (m : ℤ) + 5) hsq) _) _
    · push Not at hb; rw [coeff_jacobiCubeSeries_eq_zero ℤ hb, mul_zero]; exact dvd_zero _
  · push Not at ha; rw [coeff_jacobiCubeSeries_eq_zero ℤ ha, zero_mul]; exact dvd_zero _

/-- Modulo-$7$ congruence family: $a_{7 j + 5}(7 n + 6) \equiv 0 \pmod{7}$ for all $j, n \ge 0$. -/
theorem thm_infinite_families_mod7_part4 (j n : ℕ) :
    oddColoredPartitionCount (7 * j + 5) (7 * n + 6) ≡ 0 [MOD 7] := by
  obtain ⟨g, hg⟩ := oddColoredPartitionSeries_eq_mul_expand_prime
    (by decide : Nat.Prime 7) (by decide : 1 ≤ 5) (by decide : 5 ≤ 7)
  change oddColoredPartitionSeries (ZMod 7) 5 =
      (pentagonalSeries (ZMod 7) ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 7)) ^ 4) *
        expand 7 _ g at hg
  rw [pentagonalSeries_sq_mul_expand_two_pow_four_eq] at hg
  refine mod7_family_of_dissect_zero (by decide) (by decide) ?_ j n
  rw [hg]; refine mod7_dissect_mul_expand_zero (by decide) fun m ↦ ?_
  rw [map_sub, map_nsmul, sub_eq_zero]
  have h1 : coeff (7 * m + 6) (expand 2 (NeZero.ne 2) (quintupleOneSeries (ZMod 7)) *
      expand 8 (NeZero.ne 8) (quintupleOneSeries (ZMod 7))) = 0 := by
    refine coeff_zmod7_eq_zero_of_dvd (expand 2 (NeZero.ne 2) (quintupleOneSeries ℤ) *
        expand 8 (NeZero.ne 8) (quintupleOneSeries ℤ))
      (by rw [map_mul, map_expand, map_expand, map_quintupleOneSeries])
      (seven_dvd_coeff_Q1_Q1 (NeZero.ne 2) (NeZero.ne 8) (7 * m + 6) fun u v hq ↦ ?_)
    have hu2 := two_mul_natCast_pentagonal u; have hv2 := two_mul_natCast_pentagonal v
    have hsum : 2 * (pentagonal u : ℤ) + 8 * (pentagonal v : ℤ) = 7 * (m : ℤ) + 6 := by
      exact_mod_cast hq
    exact seven_dvd_of_zmod7_sq 1 4 (by decide) (6 * u - 1) (6 * v - 1) (12 * (m : ℤ) + 11)
      (by linear_combination 12 * hsum - 12 * hu2 - 48 * hv2)
  have h2 : coeff (7 * m + 6) (X * expand 2 (NeZero.ne 2) (quintupleOneSeries (ZMod 7)) *
      expand 4 (NeZero.ne 4) (quintupleAltSeries (ZMod 7))) = 0 := by
    refine coeff_zmod7_eq_zero_of_dvd (X * (expand 2 (NeZero.ne 2) (quintupleOneSeries ℤ) *
        expand 4 (NeZero.ne 4) (quintupleAltSeries ℤ)))
      (by rw [mul_assoc, map_mul, map_X, map_mul, map_expand, map_expand,
        map_quintupleOneSeries, map_quintupleAltSeries]) ?_
    rw [show 7 * m + 6 = (7 * m + 5) + 1 by ring, coeff_X_mul_add_one]
    refine seven_dvd_coeff_Q1_QA (NeZero.ne 2) (NeZero.ne 4) (7 * m + 5) fun u v hq ↦ ?_
    have hu2 := two_mul_natCast_pentagonal u
    have hv0 : 0 ≤ 3 * v ^ 2 - 2 * v := by rcases le_or_gt v 0 with h | h <;> nlinarith
    have hsum : 2 * (pentagonal u : ℤ) + 4 * (3 * v ^ 2 - 2 * v) = 7 * (m : ℤ) + 5 := by
      rw [← Int.toNat_of_nonneg hv0]; exact_mod_cast hq
    exact seven_dvd_of_zmod7_sq 1 16 (by decide) (6 * u - 1) (3 * v - 1) (12 * (m : ℤ) + 11)
      (by linear_combination 12 * hsum - 12 * hu2)
  rw [h1, h2, smul_zero]

/-- Modulo-$7$ congruence family: $a_{7 j + 3}(7 n + 2) \equiv 0 \pmod{7}$ for all $j, n \ge 0$. -/
theorem thm_infinite_families_mod7_part2 (j n : ℕ) :
    oddColoredPartitionCount (7 * j + 3) (7 * n + 2) ≡ 0 [MOD 7] := by
  obtain ⟨g, hg⟩ := oddColoredPartitionSeries_eq_mul_expand_prime
    (by decide : Nat.Prime 7) (by decide : 1 ≤ 3) (by decide : 3 ≤ 7)
  change oddColoredPartitionSeries (ZMod 7) 3 =
      (pentagonalSeries (ZMod 7) ^ 4 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 7)) ^ 2) *
        expand 7 _ g at hg
  rw [pentagonalSeries_pow_four_mul_expand_two_sq] at hg
  refine mod7_family_of_dissect_zero (by decide) (by decide) ?_ j n
  rw [hg]; refine mod7_dissect_mul_expand_zero (by decide) fun m ↦ ?_
  rw [map_sub, map_nsmul, sub_eq_zero]
  have h1 : coeff (7 * m + 2) (expand 4 (NeZero.ne 4) (quintupleOneSeries (ZMod 7)) ^ 2) = 0 := by
    refine coeff_zmod7_eq_zero_of_dvd (expand 4 (NeZero.ne 4) (quintupleOneSeries ℤ) *
        expand 4 (NeZero.ne 4) (quintupleOneSeries ℤ))
      (by rw [sq, map_mul, map_expand, map_quintupleOneSeries])
      (seven_dvd_coeff_Q1_Q1 (NeZero.ne 4) (NeZero.ne 4) (7 * m + 2) fun u v hq ↦ ?_)
    have hu2 := two_mul_natCast_pentagonal u; have hv2 := two_mul_natCast_pentagonal v
    have hsum : 4 * (pentagonal u : ℤ) + 4 * (pentagonal v : ℤ) = 7 * (m : ℤ) + 2 := by
      exact_mod_cast hq
    exact seven_dvd_of_zmod7_sq 1 1 (by decide) (6 * u - 1) (6 * v - 1) (6 * (m : ℤ) + 2)
      (by linear_combination 6 * hsum - 12 * hu2 - 12 * hv2)
  have h2 : coeff (7 * m + 2)
      (X * expand 2 (NeZero.ne 2) (quintupleAltSeries (ZMod 7)) ^ 2) = 0 := by
    refine coeff_zmod7_eq_zero_of_dvd (X * (expand 2 (NeZero.ne 2) (quintupleAltSeries ℤ) *
        expand 2 (NeZero.ne 2) (quintupleAltSeries ℤ)))
      (by rw [sq, map_mul, map_X, map_mul, map_expand, map_quintupleAltSeries]) ?_
    rw [show 7 * m + 2 = (7 * m + 1) + 1 by ring, coeff_X_mul_add_one]
    refine seven_dvd_coeff_QA_QA (NeZero.ne 2) (NeZero.ne 2) (7 * m + 1) fun u v hq ↦ ?_
    have hu0 : 0 ≤ 3 * u ^ 2 - 2 * u := by rcases le_or_gt u 0 with h | h <;> nlinarith
    have hv0 : 0 ≤ 3 * v ^ 2 - 2 * v := by rcases le_or_gt v 0 with h | h <;> nlinarith
    have hsum : 2 * (3 * u ^ 2 - 2 * u) + 2 * (3 * v ^ 2 - 2 * v) = 7 * (m : ℤ) + 1 := by
      rw [← Int.toNat_of_nonneg hu0, ← Int.toNat_of_nonneg hv0]; exact_mod_cast hq
    exact seven_dvd_of_zmod7_sq 2 2 (by decide) (3 * u - 1) (3 * v - 1) (3 * (m : ℤ) + 1)
      (by linear_combination 3 * hsum)
  rw [h1, h2, smul_zero]

/-- Simultaneous modulo-$7$ congruence families for $a_k(n)$: for all $j, n \ge 0$, the five
families $a_{7j+1}(7n+5)$, $a_{7j+3}(7n+2)$, $a_{7j+4}(7n+4)$, $a_{7j+5}(7n+6)$, and
$a_{7j+7}(7n+3)$ are congruent to $0 \pmod{7}$. -/
theorem thm_infinite_families_mod7 (j n : ℕ) :
    oddColoredPartitionCount (7 * j + 1) (7 * n + 5) ≡ 0 [MOD 7] ∧
      oddColoredPartitionCount (7 * j + 3) (7 * n + 2) ≡ 0 [MOD 7] ∧
      oddColoredPartitionCount (7 * j + 4) (7 * n + 4) ≡ 0 [MOD 7] ∧
      oddColoredPartitionCount (7 * j + 5) (7 * n + 6) ≡ 0 [MOD 7] ∧
      oddColoredPartitionCount (7 * j + 7) (7 * n + 3) ≡ 0 [MOD 7] :=
  ⟨thm_infinite_families_mod7_part1 j n, thm_infinite_families_mod7_part2 j n,
    thm_infinite_families_mod7_part3 j n, thm_infinite_families_mod7_part4 j n,
    thm_infinite_families_mod7_part5 j n⟩

/-! ### Section 3: Theorem 1.2 and Corollary 3.1 (`thm_TF_mod5`, `cor_infinite_family_mod5`) -/

/-- Modulo-$5$ congruence for $a_5$: $a_5(5 n + 3) \equiv 0 \pmod{5}$ for all $n \ge 0$. -/
theorem thm_TF_mod5 (n : ℕ) :
    oddColoredPartitionCount 5 (5 * n + 3) ≡ 0 [MOD 5] := by
  have hinv : (((fUnit (ZMod 5) 2 (NeZero.ne 2))⁻¹ : ((ZMod 5)⟦X⟧)ˣ) : (ZMod 5)⟦X⟧) =
      expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries (ZMod 5)) := by
    refine (Units.isUnit (fUnit (ZMod 5) 2 (NeZero.ne 2))).mul_right_cancel ?_
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, fUnit_val, fSeries_def, ← map_mul,
      Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]
  have hser : oddColoredPartitionSeries (ZMod 5) 5 =
      expand 5 (NeZero.ne 5) (((fUnit (ZMod 5) 2 (NeZero.ne 2) *
          (fUnit (ZMod 5) 1 one_ne_zero)⁻¹ : ((ZMod 5)⟦X⟧)ˣ) : (ZMod 5)⟦X⟧)) *
        expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries (ZMod 5)) := by
    rw [oddColoredPartitionSeries_eq_fUnit (by decide : 1 ≤ 5), ← hinv, ← expandUnits_val,
      map_mul, map_inv, expandUnits_fUnit, expandUnits_fUnit, ← Units.val_mul]
    congr 1
    have hf2 : fUnit (ZMod 5) 2 (NeZero.ne 2) ^ (1 * 5) =
        fUnit (ZMod 5) (5 * 2) (mul_ne_zero (NeZero.ne 5) (NeZero.ne 2)) := by
      simpa only [pow_one, mul_comm 2 5] using fUnit_expand_prime (R := ZMod 5)
        (by decide : Nat.Prime 5) (NeZero.ne 2) 1
    have hf1 : (fUnit (ZMod 5) 1 one_ne_zero)⁻¹ ^ (1 * 5) =
        (fUnit (ZMod 5) (5 * 1) (mul_ne_zero (NeZero.ne 5) one_ne_zero))⁻¹ := by
      simpa only [pow_one, mul_comm 1 5] using fUnit_inv_expand_prime (R := ZMod 5)
        (by decide : Nat.Prime 5) one_ne_zero 1
    have h2 : fUnit (ZMod 5) 2 (NeZero.ne 2) ^ 4 =
        fUnit (ZMod 5) 2 (NeZero.ne 2) ^ (1 * 5) * (fUnit (ZMod 5) 2 (NeZero.ne 2))⁻¹ := by
      rw [show 1 * 5 = 4 + 1 by rfl, pow_add, pow_one, mul_assoc, mul_inv_cancel, mul_one]
    rw [h2, hf2, hf1]; apply Units.ext; simp only [Units.val_mul]; ring
  refine oddColoredPartitionCount_modEq_zero_of_dissect_eq_zero ?_ n
  rw [hser, dissect_expand_mul (NeZero.ne 5) (by decide : 3 < 5)]
  have hzero : dissect 5 3 (expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries (ZMod 5))) =
      0 := by
    ext m; rw [coeff_dissect, map_zero]
    by_cases hd : 2 ∣ 5 * m + 3
    · obtain ⟨q, hq⟩ := hd
      rw [hq, coeff_expand_mul, Nat.Partition.coeff_partitionSeries, ZMod.natCast_eq_zero_iff,
        show q = 5 * (q / 5) + 4 by omega]
      exact Nat.Partition.five_dvd_card_partition_five_mul_add_four (q / 5)
    · exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd
  rw [hzero, mul_zero]

/-- Infinite modulo-$5$ congruence family: for all $j, n \ge 0$,
$a_{5 j + 5}(5 n + 3) \equiv 0 \pmod{5}$. -/
theorem cor_infinite_family_mod5 (j n : ℕ) :
    oddColoredPartitionCount (5 * j + 5) (5 * n + 3) ≡ 0 [MOD 5] := by
  rw [show 5 * j + 5 = 5 + j * 5 by ring]
  exact oddColoredPartitionCount_add_mul_prime_modEq_zero (by decide : Nat.Prime 5)
    (by decide : 1 ≤ 5) (by decide : 3 < 5) thm_TF_mod5 j n

end Papers.arxiv_2510_01572
