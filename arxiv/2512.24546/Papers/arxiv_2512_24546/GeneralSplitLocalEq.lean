module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24546.GeneralSplitCRT

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Prime-Power Equation Solver for General Split Metacyclic Groups

This module isolates the local $p^e$-adic unit equation solver used in
`GeneralSplitIsomorphism.lean` to prove the repaired Fact 2.3 (`fac:split-meta-iso`) of Yuto
Nogata (`arXiv:2512.24546`) under standard Lean axioms.

Given a prime power $P = p^e$ ($e \ge 1$) and local parameters $(x_0', x_1', y_0, y_1, d, s_0')$
extracted from an isomorphism $M(\alpha, \beta, u_1) \simeq M(\alpha, \beta, u_2)$ projected
modulo $P$, `exists_zpow_mod_gcd_of_primePow_eqs` solves for an integer exponent $v \in \mathbb{Z}$
satisfying both $u_1' = u_2'^v$ in $(\mathbb{Z}/P\mathbb{Z})^\times$ and
$v \equiv y_1 \pmod{\gcd(\mathrm{ord}(u_2'), y_0)}$.

## Main declarations

* `Papers.arxiv_2512_24546.exists_zpow_mod_gcd_of_primePow_eqs`: solves the local prime-power
  conjugation equations for $v \in \mathbb{Z}$ with $u_1' = u_2'^v$ and congruence compatibility
  modulo $\gcd(\mathrm{ord}(u_2'), y_0)$, handling both the regular case $S' = d$ and the
  exceptional $2$-adic case $p = 2$, $S' = 2^c + 2^{e-1}$.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Local prime-power solver supporting Section 2, Fact 2.3 (`\label{fac:split-meta-iso}`,
    lines 389–400).

## Formalization Notes

None in this helper module; see `README.md#formalization-notes` for Fact 2.3.
-/

public section

namespace Papers.arxiv_2512_24546

/-- Solves the projected prime-power equations modulo `P = p ^ e` for an exponent `v_int : ℤ`
satisfying `u₁' = u₂' ^ v_int` and `v_int ≡ y₁_val [ZMOD gcd (orderOf u₂') y₀_val]`. -/
theorem exists_zpow_mod_gcd_of_primePow_eqs {p e d qb y₀_val y₁_val s₀' : ℕ}
    (hp : p.Prime) (he_pos : 1 ≤ e) (hd_dvd_P : d ∣ p ^ e) (hd_pos : 0 < d)
    (u₁' u₂' : (ZMod (p ^ e))ˣ) (x₀' x₁' : ZMod (p ^ e))
    (hu₁_cast : ((1 + qb * d : ℕ) : ZMod (p ^ e)) = (u₁' : ZMod (p ^ e)))
    (hd_u₂' : (d : ZMod (p ^ e)) ∣ (u₂' : ZMod (p ^ e)) - 1)
    (hcop_x₀' : Nat.Coprime x₀'.val (p ^ e / d))
    (hs₀' : (∑ j ∈ Finset.range d,
      ((u₂' ^ (y₀_val : ℤ) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ j).val = d * s₀')
    (hSx₀'_gcd : Nat.gcd ((∑ j ∈ Finset.range d,
      ((u₂' ^ (y₀_val : ℤ) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ j) * x₀').val (p ^ e) = d)
    (hw_sq : (((u₂' ^ (y₀_val : ℤ) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) - 1) ^ 2 = 0)
    (hw_pow_d : (u₂' ^ (y₀_val : ℤ) : (ZMod (p ^ e))ˣ) ^ d = 1)
    (hqₐ_eq : ∃ qₐ : ℕ, 1 - ((u₂' ^ (y₀_val : ℤ) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) =
      (qₐ : ZMod (p ^ e)) *
        ((∑ j ∈ Finset.range d,
          ((u₂' ^ (y₀_val : ℤ) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ j) * x₀'))
    (huh_eq : ((u₂' ^ (y₁_val : ℤ) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * x₀' +
      (1 - ((u₂' ^ (y₀_val : ℤ) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) * x₁' =
      x₀' + (qb : ZMod (p ^ e)) *
        ((∑ j ∈ Finset.range d,
          ((u₂' ^ (y₀_val : ℤ) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ j) * x₀')) :
    ∃ v_int : ℤ, u₁' = u₂' ^ v_int ∧
      v_int ≡ (y₁_val : ℤ) [ZMOD (Nat.gcd (orderOf u₂') y₀_val : ℤ)] := by
  have hP_pos : 0 < p ^ e := pow_pos hp.pos e
  have : NeZero (p ^ e) := ⟨hP_pos.ne'⟩
  let wUnit' : (ZMod (p ^ e))ˣ := u₂' ^ (y₀_val : ℤ)
  let uhUnit' : (ZMod (p ^ e))ˣ := u₂' ^ (y₁_val : ℤ)
  let w' : ZMod (p ^ e) := (wUnit' : ZMod (p ^ e))
  let uh' : ZMod (p ^ e) := (uhUnit' : ZMod (p ^ e))
  let S' : ZMod (p ^ e) := ∑ j ∈ Finset.range d, w' ^ j
  obtain ⟨qₐ, h1_sub_w'⟩ := hqₐ_eq
  have hwS'_zero : (w' - 1) * S' = 0 := by
    dsimp only [S']
    rw [mul_comm, geom_sum_mul]
    have hwd : w' ^ d = 1 := by
      have h := congrArg Units.val hw_pow_d
      rw [Units.val_pow_eq_pow_val, Units.val_one] at h
      exact h
    rw [hwd, sub_self]
  have hd_w_zero' : (d : ZMod (p ^ e)) * (w' - 1) = 0 := by
    have hdvd_wS : p ^ e ∣ (w' - 1).val * S'.val := by
      have h1 : (((w' - 1).val * S'.val : ℕ) : ZMod (p ^ e)) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hwS'_zero
      exact (ZMod.natCast_eq_zero_iff _ (p ^ e)).mp h1
    have hcop_s₀' : Nat.Coprime s₀' (p ^ e / d) := by
      have hgcd_prod : Nat.gcd (d * (s₀' * x₀'.val)) (d * (p ^ e / d)) = d := by
        rw [← mul_assoc, ← hs₀', Nat.mul_div_cancel' hd_dvd_P,
          Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm, ← ZMod.val_mul, Nat.gcd_comm]
        exact hSx₀'_gcd
      rw [Nat.gcd_mul_left] at hgcd_prod
      have hcop_mul : Nat.Coprime (s₀' * x₀'.val) (p ^ e / d) :=
        Nat.eq_of_mul_eq_mul_left hd_pos (hgcd_prod.trans (mul_one d).symm)
      exact Nat.Coprime.of_dvd_left (dvd_mul_right s₀' x₀'.val) hcop_mul
    have hdvd_Pd : (p ^ e / d) ∣ (w' - 1).val := by
      have hdvd_wS' : d * (p ^ e / d) ∣ d * ((w' - 1).val * s₀') := by
        rw [Nat.mul_div_cancel' hd_dvd_P, ← mul_assoc, mul_comm d (w' - 1).val, mul_assoc, ← hs₀']
        exact hdvd_wS
      have h1 : (p ^ e / d) ∣ (w' - 1).val * s₀' := Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd_wS'
      exact hcop_s₀'.symm.dvd_of_dvd_mul_right h1
    obtain ⟨cw, hcw⟩ := hdvd_Pd
    have hw_cast : w' - 1 = ((p ^ e / d : ℕ) : ZMod (p ^ e)) * (cw : ZMod (p ^ e)) := by
      rw [← ZMod.natCast_zmod_val (w' - 1), hcw, Nat.cast_mul]
    rw [hw_cast, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd_P,
      ZMod.natCast_self, zero_mul]
  have hS_lin' : S' = (d : ZMod (p ^ e)) +
      (∑ j ∈ Finset.range d, (j : ZMod (p ^ e))) * (w' - 1) := by
    have h1 : S' = ∑ j ∈ Finset.range d, (1 + (j : ZMod (p ^ e)) * (w' - 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw1 : w' = 1 + (w' - 1) := by ring
      conv_lhs => rw [hw1]
      rw [one_add_pow_of_sq_eq_zero_gsi hw_sq]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.sum_mul]
  have htwo_Sd' : (2 : ZMod (p ^ e)) * (S' - (d : ZMod (p ^ e))) = 0 := by
    have hsum2 : (2 : ZMod (p ^ e)) * ∑ j ∈ Finset.range d, (j : ZMod (p ^ e)) =
        (d : ZMod (p ^ e)) * ((d : ZMod (p ^ e)) - 1) := by
      have hnat := Finset.sum_range_id_mul_two d
      have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ e))) hnat
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hcast
      rw [Nat.cast_sub hd_pos, Nat.cast_one] at hcast
      linear_combination hcast
    calc (2 : ZMod (p ^ e)) * (S' - (d : ZMod (p ^ e)))
        = ((2 : ZMod (p ^ e)) * ∑ j ∈ Finset.range d, (j : ZMod (p ^ e))) * (w' - 1) := by
            rw [hS_lin']; ring
      _ = ((d : ZMod (p ^ e)) * ((d : ZMod (p ^ e)) - 1)) * (w' - 1) := by rw [hsum2]
      _ = ((d : ZMod (p ^ e)) - 1) * ((d : ZMod (p ^ e)) * (w' - 1)) := by ring
      _ = 0 := by rw [hd_w_zero', mul_zero]
  let t_exp : ℕ := (Nat.gcdA x₀'.val (p ^ e / d) * (x₁'.val : ℤ)).natMod (p ^ e)
  have ht_exp_cast : (t_exp : ZMod (p ^ e)) =
      (Nat.gcdA x₀'.val (p ^ e / d) : ZMod (p ^ e)) * x₁' := by
    dsimp only [t_exp]
    let zt : ℤ := Nat.gcdA x₀'.val (p ^ e / d) * (x₁'.val : ℤ)
    have hnn : 0 ≤ zt % (p ^ e : ℕ) :=
      Int.emod_nonneg zt (Int.natCast_ne_zero.mpr (NeZero.ne (p ^ e)))
    have hcast : ((zt.natMod (p ^ e) : ℕ) : ℤ) = zt % (p ^ e : ℕ) := Int.toNat_of_nonneg hnn
    rw [← Int.cast_natCast, hcast, ZMod.intCast_mod]
    dsimp only [zt]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hd_x₀_inv' : (d : ZMod (p ^ e)) * x₀' *
      (Nat.gcdA x₀'.val (p ^ e / d) : ZMod (p ^ e)) = (d : ZMod (p ^ e)) := by
    have hbez_x : (1 : ℤ) = (x₀'.val : ℤ) * Nat.gcdA x₀'.val (p ^ e / d) +
        ((p ^ e / d : ℕ) : ℤ) * Nat.gcdB x₀'.val (p ^ e / d) := by
      have h := Nat.gcd_eq_gcd_ab x₀'.val (p ^ e / d)
      rwa [hcop_x₀'.gcd_eq_one, Nat.cast_one] at h
    have hmul_d : (d : ℤ) = (d : ℤ) * (x₀'.val : ℤ) * Nat.gcdA x₀'.val (p ^ e / d) +
        ((p ^ e : ℕ) : ℤ) * Nat.gcdB x₀'.val (p ^ e / d) := by
      have hPd : (d : ℤ) * ((p ^ e / d : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hd_dvd_P
      calc (d : ℤ) = (d : ℤ) * 1 := (mul_one _).symm
        _ = (d : ℤ) * ((x₀'.val : ℤ) * Nat.gcdA x₀'.val (p ^ e / d) +
              ((p ^ e / d : ℕ) : ℤ) * Nat.gcdB x₀'.val (p ^ e / d)) := by rw [← hbez_x]
        _ = (d : ℤ) * (x₀'.val : ℤ) * Nat.gcdA x₀'.val (p ^ e / d) +
              ((d : ℤ) * ((p ^ e / d : ℕ) : ℤ)) * Nat.gcdB x₀'.val (p ^ e / d) := by ring
        _ = (d : ℤ) * (x₀'.val : ℤ) * Nat.gcdA x₀'.val (p ^ e / d) +
              ((p ^ e : ℕ) : ℤ) * Nat.gcdB x₀'.val (p ^ e / d) := by rw [hPd]
    have hcast := congrArg (fun z : ℤ ↦ (z : ZMod (p ^ e))) hmul_d
    push_cast at hcast
    rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast.symm
  let rhsUnit : (ZMod (p ^ e))ˣ := uhUnit' * wUnit'⁻¹ ^ t_exp
  have hrhsUnit_exp : rhsUnit = u₂' ^ ((y₁_val : ℤ) - (t_exp : ℤ) * (y₀_val : ℤ)) := by
    dsimp only [rhsUnit, uhUnit', wUnit']
    rw [← zpow_natCast, ← zpow_neg, ← zpow_mul, ← zpow_add]
    congr 1; ring
  have huh_div' : (d : ZMod (p ^ e)) ∣ uh' - 1 := by
    obtain ⟨cu, hcu⟩ := hd_u₂'
    have hpow_div : ((u₂' : ZMod (p ^ e)) - 1) ∣ uh' - 1 := by
      rw [show uh' = (uhUnit' : ZMod (p ^ e)) from rfl]
      dsimp only [uhUnit']
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      simpa only [one_pow] using sub_dvd_pow_sub_pow (u₂' : ZMod (p ^ e)) 1 y₁_val
    obtain ⟨qu, hqu⟩ := hpow_div
    exact ⟨cu * qu, by rw [hqu, hcu]; ring⟩
  have hwinv_val' : ((wUnit'⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) = 1 + (1 - w') := by
    have hmul1 : ((wUnit'⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * w' = 1 := Units.inv_mul wUnit'
    have hmul2 : (1 + (1 - w')) * w' = 1 := by
      calc (1 + (1 - w')) * w' = 1 - (w' - 1) ^ 2 := by ring
        _ = 1 := by rw [hw_sq, sub_zero]
    calc ((wUnit'⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))
        = ((wUnit'⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * ((1 + (1 - w')) * w') := by
            rw [hmul2, mul_one]
      _ = (((wUnit'⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * w') * (1 + (1 - w')) := by ring
      _ = 1 + (1 - w') := by rw [hmul1, one_mul]
  have hrhsUnit_val : (rhsUnit : ZMod (p ^ e)) = uh' + (t_exp : ZMod (p ^ e)) * (1 - w') := by
    have hwpow_val : ((wUnit'⁻¹ ^ t_exp : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) =
        1 + (t_exp : ZMod (p ^ e)) * (1 - w') := by
      rw [Units.val_pow_eq_pow_val, hwinv_val',
        one_add_pow_of_sq_eq_zero_gsi (by linear_combination hw_sq)]
    have huh_w : (uh' - 1) * (1 - w') = 0 := by
      obtain ⟨c1, hc1⟩ := huh_div'
      calc (uh' - 1) * (1 - w') = (d * c1) * (-(w' - 1)) := by rw [hc1]; ring
        _ = -c1 * ((d : ZMod (p ^ e)) * (w' - 1)) := by ring
        _ = 0 := by rw [hd_w_zero', mul_zero]
    dsimp only [rhsUnit]
    rw [Units.val_mul, hwpow_val]
    change uh' * (1 + (t_exp : ZMod (p ^ e)) * (1 - w')) = uh' + (t_exp : ZMod (p ^ e)) * (1 - w')
    linear_combination (t_exp : ZMod (p ^ e)) * huh_w
  have hrhsUnit_x₀ : (rhsUnit : ZMod (p ^ e)) * x₀' = (1 + (qb : ZMod (p ^ e)) * S') * x₀' := by
    have hS_inv : S' * x₀' * (Nat.gcdA x₀'.val (p ^ e / d) : ZMod (p ^ e)) = S' := by
      have hS_eq : S' = (d : ZMod (p ^ e)) * (s₀' : ZMod (p ^ e)) := by
        rw [← ZMod.natCast_zmod_val S', hs₀', Nat.cast_mul]
      calc S' * x₀' * (Nat.gcdA x₀'.val (p ^ e / d) : ZMod (p ^ e))
          = (s₀' : ZMod (p ^ e)) *
              ((d : ZMod (p ^ e)) * x₀' * (Nat.gcdA x₀'.val (p ^ e / d) : ZMod (p ^ e))) := by
              rw [hS_eq]; ring
        _ = (s₀' : ZMod (p ^ e)) * (d : ZMod (p ^ e)) := by rw [hd_x₀_inv']
        _ = S' := by rw [hS_eq]; ring
    have ht_term : (t_exp : ZMod (p ^ e)) * (1 - w') * x₀' = (1 - w') * x₁' := by
      rw [ht_exp_cast, h1_sub_w']
      calc (Nat.gcdA x₀'.val (p ^ e / d) : ZMod (p ^ e)) * x₁' *
              ((qₐ : ZMod (p ^ e)) * (S' * x₀')) * x₀'
          = (qₐ : ZMod (p ^ e)) *
              (S' * x₀' * (Nat.gcdA x₀'.val (p ^ e / d) : ZMod (p ^ e))) * x₀' * x₁' := by ring
        _ = (qₐ : ZMod (p ^ e)) * (S' * x₀') * x₁' := by rw [hS_inv]; ring
    rw [hrhsUnit_val]
    calc (uh' + (t_exp : ZMod (p ^ e)) * (1 - w')) * x₀'
        = uh' * x₀' + (t_exp : ZMod (p ^ e)) * (1 - w') * x₀' := by ring
      _ = uh' * x₀' + (1 - w') * x₁' := by rw [ht_term]
      _ = x₀' + (qb : ZMod (p ^ e)) * (S' * x₀') := huh_eq
      _ = (1 + (qb : ZMod (p ^ e)) * S') * x₀' := by ring
  have hd_rhs : (d : ZMod (p ^ e)) ∣ (rhsUnit : ZMod (p ^ e)) - 1 := by
    rw [hrhsUnit_val]
    have hS'_div : (d : ZMod (p ^ e)) ∣ S' := ⟨(s₀' : ZMod (p ^ e)), by
      rw [← ZMod.natCast_zmod_val S', hs₀', Nat.cast_mul]⟩
    have h1w_div : (d : ZMod (p ^ e)) ∣ 1 - w' := by
      rw [h1_sub_w']
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hS'_div x₀') _
    have heq : uh' + (t_exp : ZMod (p ^ e)) * (1 - w') - 1 =
        (uh' - 1) + (t_exp : ZMod (p ^ e)) * (1 - w') := by ring
    rw [heq]
    exact dvd_add huh_div' (dvd_mul_of_dvd_right h1w_div _)
  by_cases hSd : S' = (d : ZMod (p ^ e))
  · rcases eq_or_lt_of_le (Nat.le_of_dvd hP_pos hd_dvd_P) with hd_eq | hd_lt
    · have hd0 : (d : ZMod (p ^ e)) = 0 := by rw [hd_eq]; exact ZMod.natCast_self (p ^ e)
      have hu₁1 : u₁' = 1 := by
        apply Units.ext; rw [← hu₁_cast]; push_cast; rw [hd0]; ring
      have hu₂1 : u₂' = 1 := by
        apply Units.ext
        have h := hd_u₂'
        rw [hd0, zero_dvd_iff, sub_eq_zero] at h
        exact h
      refine ⟨(y₁_val : ℤ), by rw [hu₁1, hu₂1, one_zpow], Int.ModEq.refl _⟩
    · have hS_val_eq : S'.val = d := by
        rw [hSd, ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt]
      have hs₀_one : s₀' = 1 :=
        Nat.eq_of_mul_eq_mul_left hd_pos (hs₀'.symm.trans (hS_val_eq.trans (mul_one d).symm))
      have hnb_pow_one : (u₁' : ZMod (p ^ e)) = (rhsUnit : ZMod (p ^ e)) := by
        rw [← hu₁_cast]
        refine zmod_eq_of_mul_eq_of_sub_one_dvd_gsi hd_dvd_P hcop_x₀' ?_ ?_ hd_rhs
        · rw [hrhsUnit_x₀, hSd]; push_cast; ring
        · push_cast; exact ⟨(qb : ZMod (p ^ e)), by ring⟩
      have hu₁_eq : u₁' = u₂' ^ ((y₁_val : ℤ) - (t_exp : ℤ) * (y₀_val : ℤ)) := by
        rw [← hrhsUnit_exp]
        exact Units.ext hnb_pow_one
      refine ⟨(y₁_val : ℤ) - (t_exp : ℤ) * (y₀_val : ℤ), hu₁_eq, ?_⟩
      have hgcd_dvd : (Nat.gcd (orderOf u₂') y₀_val : ℤ) ∣ (y₀_val : ℤ) :=
        Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      obtain ⟨ky, hky⟩ := hgcd_dvd
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have hsub : (y₁_val : ℤ) - (t_exp : ℤ) * (y₀_val : ℤ) - (y₁_val : ℤ) =
          (Nat.gcd (orderOf u₂') y₀_val : ℤ) * (-(t_exp : ℤ) * ky) := by
        rw [hky]; ring
      rw [hsub, Int.mul_emod_right]
  · have hd_even : 2 ∣ d := by
      by_contra hd_odd
      have hsum_dvd : d ∣ ∑ j ∈ Finset.range d, j := by
        have h1 := Finset.sum_range_id_mul_two d
        have h2 : 2 ∣ d - 1 := by omega
        obtain ⟨k, hk⟩ := h2
        rw [hk, show d * (2 * k) = (d * k) * 2 by ring] at h1
        exact ⟨k, Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) h1⟩
      obtain ⟨c, hc⟩ := hsum_dvd
      have hsum_cast : ∑ j ∈ Finset.range d, (j : ZMod (p ^ e)) =
          (d : ZMod (p ^ e)) * (c : ZMod (p ^ e)) := by
        have h1 := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ e))) hc
        simpa [Nat.cast_sum, Nat.cast_mul] using h1
      apply hSd
      calc S' = (d : ZMod (p ^ e)) +
              ((d : ZMod (p ^ e)) * (c : ZMod (p ^ e))) * (w' - 1) := by
            rw [hS_lin', hsum_cast]
        _ = (d : ZMod (p ^ e)) + (c : ZMod (p ^ e)) * ((d : ZMod (p ^ e)) * (w' - 1)) := by ring
        _ = (d : ZMod (p ^ e)) := by rw [hd_w_zero', mul_zero, add_zero]
    have hp2 : p = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow (dvd_trans hd_even hd_dvd_P))).symm
    subst hp2
    obtain ⟨c, hc_le, hd_pow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd_P
    have hc_pos : 1 ≤ c := by
      rcases eq_or_lt_of_le (Nat.zero_le c) with rfl | hpos
      · simp [hd_pow] at hd_even
      · exact hpos
    have hc_lt : c < e := by
      rcases eq_or_lt_of_le hc_le with hce | hlt
      · exfalso; apply hSd
        rw [hce] at hd_pow
        have hd0 : (d : ZMod (2 ^ e)) = 0 := by rw [hd_pow]; exact ZMod.natCast_self (2 ^ e)
        have hS0 : S' = 0 := by
          rw [← ZMod.natCast_zmod_val S', hs₀', hd_pow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [hS0, hd0]
      · exact hlt
    have hdvd_2z : 2 ^ e ∣ 2 * (S' - (d : ZMod (2 ^ e))).val := by
      have h1 : (((2 * (S' - (d : ZMod (2 ^ e))).val : ℕ) : ZMod (2 ^ e))) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact htwo_Sd'
      exact (ZMod.natCast_eq_zero_iff _ (2 ^ e)).mp h1
    have hz_pos : 0 < (S' - (d : ZMod (2 ^ e))).val := by
      rw [Nat.pos_iff_ne_zero]
      intro h0; apply hSd
      rw [← sub_eq_zero, ← ZMod.natCast_zmod_val (S' - (d : ZMod (2 ^ e))), h0, Nat.cast_zero]
    have hz_lt : (S' - (d : ZMod (2 ^ e))).val < 2 ^ e := ZMod.val_lt _
    have hz_half : 2 * (S' - (d : ZMod (2 ^ e))).val = 2 ^ e := by
      obtain ⟨k, hk⟩ := hdvd_2z
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | hpos
        · rw [h0, mul_zero] at hk; omega
        · exact hpos
      have hlt2 : 2 ^ e * k < 2 ^ e * 2 := by
        rw [← hk, mul_comm 2]; exact Nat.mul_lt_mul_of_pos_right hz_lt (by omega : 0 < 2)
      have hk_lt : k < 2 := Nat.lt_of_mul_lt_mul_left hlt2
      have hk1 : k = 1 := by omega
      rw [hk, hk1, mul_one]
    have hz_val_eq : (S' - (d : ZMod (2 ^ e))).val = 2 ^ (e - 1) := by
      have he1 : 2 ^ e = 2 * 2 ^ (e - 1) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
      omega
    have hS_eq_sum : S' = (2 ^ c : ZMod (2 ^ e)) + (2 ^ (e - 1) : ZMod (2 ^ e)) := by
      have h1 : S' - (d : ZMod (2 ^ e)) = ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) := by
        rw [← hz_val_eq, ZMod.natCast_zmod_val]
      push_cast at h1
      rw [hd_pow] at h1
      push_cast at h1
      linear_combination h1
    have hc_le_e2 : c ≤ e - 2 := by
      by_contra hgt
      have hc_eq : c = e - 1 := by omega
      have hS0 : S' = 0 := by
        rw [hS_eq_sum, hc_eq, ← two_mul, ← pow_succ', show e - 1 + 1 = e by omega]
        exact_mod_cast ZMod.natCast_self (2 ^ e)
      have hgcd0 := hSx₀'_gcd
      change (S' * x₀').val.gcd (2 ^ e) = d at hgcd0
      rw [hS0, zero_mul, ZMod.val_zero, Nat.gcd_zero_left] at hgcd0
      have hlt2 : d < 2 ^ e := by
        rw [hd_pow]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have he_ge3 : 3 ≤ e := by omega
    have hs₀_eq : s₀' = 1 + 2 ^ (e - 1 - c) := by
      have hS_val_eq : S'.val = 2 ^ c * (1 + 2 ^ (e - 1 - c)) := by
        have hlt_e : 2 ^ c * (1 + 2 ^ (e - 1 - c)) < 2 ^ e := by
          have hpow : 2 ^ c * (1 + 2 ^ (e - 1 - c)) = 2 ^ c + 2 ^ (e - 1) := by
            rw [mul_add, mul_one, ← pow_add, show c + (e - 1 - c) = e - 1 by omega]
          rw [hpow]
          have h1 : 2 ^ c < 2 ^ (e - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
          have h2 : 2 ^ e = 2 ^ (e - 1) + 2 ^ (e - 1) := by
            conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ', two_mul]
          omega
        have hcast : ((2 ^ c * (1 + 2 ^ (e - 1 - c)) : ℕ) : ZMod (2 ^ e)) = S' := by
          push_cast
          rw [hS_eq_sum, mul_add, mul_one, ← pow_add, show c + (e - 1 - c) = e - 1 by omega]
        rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_e]
      change S'.val = d * s₀' at hs₀'
      rw [hd_pow] at hs₀'
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) c) (hs₀'.symm.trans hS_val_eq)
    have hwUnit'_ord : orderOf wUnit' = 2 ^ c := by
      have hwd_unit : wUnit' ^ (2 ^ c) = 1 := by
        change (u₂' ^ (y₀_val : ℤ)) ^ (2 ^ c) = 1
        rw [← hd_pow]
        exact hw_pow_d
      have hw_half_ne : wUnit' ^ (2 ^ (c - 1)) ≠ 1 := by
        intro h1
        have h1' : w' ^ (2 ^ (c - 1)) = 1 := congrArg Units.val h1
        have hw_pow_half : w' ^ (2 ^ (c - 1)) = 1 + ((2 ^ (c - 1) : ℕ) : ZMod (2 ^ e)) *
            (w' - 1) := by
          have hw1 : w' = 1 + (w' - 1) := by ring
          conv_lhs => rw [hw1]
          exact one_add_pow_of_sq_eq_zero_gsi hw_sq (2 ^ (c - 1))
        rw [hw_pow_half, add_eq_left] at h1'
        have hsum_id : ∑ j ∈ Finset.range d, (j : ZMod (2 ^ e)) =
            ((2 ^ c - 1 : ℕ) : ZMod (2 ^ e)) * ((2 ^ (c - 1) : ℕ) : ZMod (2 ^ e)) := by
          have hnat : (∑ j ∈ Finset.range (2 ^ c), j) * 2 = 2 ^ c * (2 ^ c - 1) :=
            Finset.sum_range_id_mul_two (2 ^ c)
          have hpow : 2 ^ c = 2 ^ (c - 1) * 2 := by
            conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
          have hmul_rhs : 2 ^ c * (2 ^ c - 1) = (2 ^ (c - 1) * (2 ^ c - 1)) * 2 := by
            conv_lhs => lhs; rw [hpow]
            ring
          rw [hmul_rhs] at hnat
          have hsum_nat := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hnat
          have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ e))) hsum_nat
          rw [Nat.cast_sum, Nat.cast_mul, mul_comm] at hcast
          rw [hd_pow]
          exact hcast
        apply hSd
        rw [hS_lin', hsum_id, mul_assoc, h1', mul_zero, add_zero]
      obtain ⟨k, hk_le, hk_ord⟩ :=
        (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hwd_unit)
      have hk_eq : k = c := by
        by_contra hne
        have hkle : k ≤ c - 1 := by omega
        have hpow1 : wUnit' ^ (2 ^ (c - 1)) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hk_ord ▸ Nat.pow_dvd_pow 2 hkle)
        exact hw_half_ne hpow1
      rw [hk_ord, hk_eq]
    have ho₂_dvd : orderOf u₂' ∣ 2 ^ (e - 2) :=
      orderOf_dvd_of_pow_eq_one (two_pow_unit_pow_two_pow_sub_two he_ge3 u₂')
    have hgcd_o₂_y₀ : Nat.gcd (orderOf u₂') y₀_val ∣ 2 ^ (e - 2 - c) := by
      have hord_w : orderOf wUnit' = orderOf u₂' / Nat.gcd (orderOf u₂') y₀_val := by
        dsimp only [wUnit']
        rw [zpow_natCast, orderOf_pow]
      rw [hwUnit'_ord] at hord_w
      have hmul_o₂ : 2 ^ c * Nat.gcd (orderOf u₂') y₀_val = orderOf u₂' := by
        rw [hord_w]
        exact Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf u₂') y₀_val)
      have hdiv : 2 ^ c * Nat.gcd (orderOf u₂') y₀_val ∣ 2 ^ c * 2 ^ (e - 2 - c) := by
        rw [hmul_o₂, ← pow_add, show c + (e - 2 - c) = e - 2 by omega]
        exact ho₂_dvd
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) c) hdiv
    have hw_ex : ∃ w_exp : ℤ, u₁' ^ s₀' = u₂' ^ w_exp ∧
        w_exp ≡ (y₁_val : ℤ) [ZMOD (y₀_val : ℤ)] := by
      rcases eq_or_lt_of_le hc_pos with hc1 | hc_ge2
      · subst hc1
        have hnb_s₀_val : (u₁' : ZMod (2 ^ e)) ^ s₀' = 1 + 2 * (qb : ZMod (2 ^ e)) := by
          have hu₁_c : (u₁' : ZMod (2 ^ e)) = 1 + 2 * (qb : ZMod (2 ^ e)) := by
            rw [← hu₁_cast, hd_pow]; push_cast; ring
          obtain ⟨k, hk⟩ := zmod_two_pow_one_add_two_mul_pow_two_pow_gsi (m := e) hc_le_e2 qb
          have he_exp : e - 2 + 2 = e := by omega
          rw [he_exp, ZMod.natCast_self, zero_mul, sub_eq_zero] at hk
          rw [hs₀_eq, pow_add, pow_one, show e - 1 - 1 = e - 2 by omega, hu₁_c, hk, mul_one]
        let rhsUnit' : (ZMod (2 ^ e))ˣ := rhsUnit * wUnit' ^ (qb % 2)
        have h2_half : (2 : ZMod (2 ^ e)) * (2 ^ (e - 1) : ZMod (2 ^ e)) = 0 := by
          have hp : 2 ^ e = 2 * 2 ^ (e - 1) := by
            conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
          have h0 : ((2 * 2 ^ (e - 1) : ℕ) : ZMod (2 ^ e)) = 0 := by
            rw [← hp]; exact ZMod.natCast_self (2 ^ e)
          push_cast at h0; exact h0
        have hw_c1 : w' = 1 + (2 ^ (e - 1) : ZMod (2 ^ e)) := by
          have hS2 : S' = 1 + w' := by
            dsimp only [S']
            rw [hd_pow, pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
          rw [hS_eq_sum, pow_one] at hS2
          linear_combination -hS2
        have hrhs'_eq :
            ((u₁' ^ s₀' : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) = (rhsUnit' : ZMod (2 ^ e)) := by
          rw [Units.val_pow_eq_pow_val]
          have hrhs'_val : (rhsUnit' : ZMod (2 ^ e)) =
              (rhsUnit : ZMod (2 ^ e)) +
                ((qb % 2 : ℕ) : ZMod (2 ^ e)) * (2 ^ (e - 1) : ZMod (2 ^ e)) := by
            have hsq_half : ((2 ^ (e - 1) : ZMod (2 ^ e))) ^ 2 = 0 := by
              have h1 : (2 ^ (e - 1) : ZMod (2 ^ e)) = w' - 1 := by linear_combination -hw_c1
              rw [h1]; exact hw_sq
            have hwpow : ((wUnit' ^ (qb % 2) : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) =
                1 + ((qb % 2 : ℕ) : ZMod (2 ^ e)) * (2 ^ (e - 1) : ZMod (2 ^ e)) := by
              rw [Units.val_pow_eq_pow_val]
              change w' ^ (qb % 2) = _
              rw [hw_c1, one_add_pow_of_sq_eq_zero_gsi hsq_half]
            have hrhs_half :
                ((rhsUnit : ZMod (2 ^ e)) - 1) * (2 ^ (e - 1) : ZMod (2 ^ e)) = 0 := by
              obtain ⟨cr, hcr⟩ := hd_rhs
              rw [hd_pow, pow_one, Nat.cast_ofNat] at hcr
              calc ((rhsUnit : ZMod (2 ^ e)) - 1) * (2 ^ (e - 1) : ZMod (2 ^ e))
                  = cr * ((2 : ZMod (2 ^ e)) * (2 ^ (e - 1) : ZMod (2 ^ e))) := by rw [hcr]; ring
                _ = 0 := by rw [h2_half, mul_zero]
            dsimp only [rhsUnit']
            rw [Units.val_mul, hwpow]
            linear_combination ((qb % 2 : ℕ) : ZMod (2 ^ e)) * hrhs_half
          have hd_rhs' : (d : ZMod (2 ^ e)) ∣ (rhsUnit' : ZMod (2 ^ e)) - 1 := by
            rw [hrhs'_val, add_sub_right_comm]
            refine dvd_add hd_rhs (dvd_mul_of_dvd_right ?_ ((qb % 2 : ℕ) : ZMod (2 ^ e)))
            rw [hd_pow, pow_one, Nat.cast_ofNat]
            refine ⟨(2 ^ (e - 2) : ZMod (2 ^ e)), ?_⟩
            rw [show e - 1 = (e - 2) + 1 by omega, pow_succ']
          refine zmod_eq_of_mul_eq_of_sub_one_dvd_gsi hd_dvd_P hcop_x₀' ?_ ?_ hd_rhs'
          · rw [hnb_s₀_val, hrhs'_val, add_mul, add_mul, hrhsUnit_x₀, hS_eq_sum, pow_one]
            have heven_qb : ((qb : ZMod (2 ^ e)) + ((qb % 2 : ℕ) : ZMod (2 ^ e))) *
                (2 ^ (e - 1) : ZMod (2 ^ e)) = 0 := by
              obtain ⟨kq, hkq⟩ : 2 ∣ qb + qb % 2 := by omega
              have hcast : (qb : ZMod (2 ^ e)) + ((qb % 2 : ℕ) : ZMod (2 ^ e)) =
                  2 * (kq : ZMod (2 ^ e)) := by
                have h1 := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ e))) hkq
                push_cast at h1; exact h1
              calc ((qb : ZMod (2 ^ e)) + ((qb % 2 : ℕ) : ZMod (2 ^ e))) *
                      (2 ^ (e - 1) : ZMod (2 ^ e))
                  = (kq : ZMod (2 ^ e)) * ((2 : ZMod (2 ^ e)) * (2 ^ (e - 1) : ZMod (2 ^ e))) :=
                      by rw [hcast]; ring
                _ = 0 := by rw [h2_half, mul_zero]
            calc 1 * x₀' + 2 * (qb : ZMod (2 ^ e)) * x₀'
                = (1 + 2 * (qb : ZMod (2 ^ e))) * x₀' := by ring
              _ = (1 + 2 * (qb : ZMod (2 ^ e))) * x₀' +
                    (((qb : ZMod (2 ^ e)) + ((qb % 2 : ℕ) : ZMod (2 ^ e))) *
                      (2 ^ (e - 1) : ZMod (2 ^ e))) * x₀' := by rw [heven_qb, zero_mul, add_zero]
              _ = (1 + (qb : ZMod (2 ^ e)) * (2 + (2 ^ (e - 1) : ZMod (2 ^ e)))) * x₀' +
                    ((qb % 2 : ℕ) : ZMod (2 ^ e)) * (2 ^ (e - 1) : ZMod (2 ^ e)) * x₀' := by ring
          · rw [hnb_s₀_val, hd_pow, pow_one, Nat.cast_ofNat]
            exact ⟨(qb : ZMod (2 ^ e)), by ring⟩
        let w_exp : ℤ := (y₁_val : ℤ) - (t_exp : ℤ) * (y₀_val : ℤ) +
          ((qb % 2 : ℕ) : ℤ) * (y₀_val : ℤ)
        refine ⟨w_exp, ?_, ?_⟩
        · rw [Units.ext hrhs'_eq]
          dsimp only [rhsUnit', w_exp, wUnit']
          rw [hrhsUnit_exp, ← zpow_natCast, ← zpow_mul, ← zpow_add]
          congr 1; ring
        · rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
          have hsub : w_exp - (y₁_val : ℤ) =
              (y₀_val : ℤ) * (((qb % 2 : ℕ) : ℤ) - (t_exp : ℤ)) := by
            dsimp only [w_exp]; ring
          rw [hsub, Int.mul_emod_right]
      · obtain ⟨y, hy_eq, ⟨ky, rfl⟩⟩ :=
          zmod_two_pow_one_add_mul_pow_two_pow_gsi (m := e) (c := c) (by omega : 1 ≤ c)
            (by omega : 1 ≤ e - 1 - c) qb
        have he0 : ((2 ^ (2 * c + (e - 1 - c) - 1) : ℕ) : ZMod (2 ^ e)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ (2 ^ e)).mpr (Nat.pow_dvd_pow 2 (by omega))
        rw [he0, zero_mul, add_zero] at hy_eq
        have hnb_s₀_val : (u₁' : ZMod (2 ^ e)) ^ s₀' = 1 + (qb : ZMod (2 ^ e)) * S' := by
          have hu₁_c : (u₁' : ZMod (2 ^ e)) =
              1 + (qb : ZMod (2 ^ e)) * (2 ^ c : ZMod (2 ^ e)) := by
            rw [← hu₁_cast, hd_pow]; push_cast; rfl
          have hzero_cross : (qb : ZMod (2 ^ e)) ^ 2 * (2 ^ (e - 1 + c) : ZMod (2 ^ e)) = 0 := by
            have h0 : ((2 ^ (e - 1 + c) : ℕ) : ZMod (2 ^ e)) = 0 :=
              (ZMod.natCast_eq_zero_iff _ (2 ^ e)).mpr (Nat.pow_dvd_pow 2 (by omega))
            push_cast at h0
            rw [h0, mul_zero]
          rw [hs₀_eq, pow_add, pow_one, hu₁_c, hy_eq, hS_eq_sum]
          calc (1 + (qb : ZMod (2 ^ e)) * (2 ^ c : ZMod (2 ^ e))) *
                  (1 + (2 ^ (e - 1 - c) : ZMod (2 ^ e)) *
                    ((qb : ZMod (2 ^ e)) * (2 ^ c : ZMod (2 ^ e))))
              = 1 + (qb : ZMod (2 ^ e)) *
                  ((2 ^ c : ZMod (2 ^ e)) + ((2 ^ (e - 1 - c) * 2 ^ c : ZMod (2 ^ e)))) +
                  (qb : ZMod (2 ^ e)) ^ 2 *
                    ((2 ^ (e - 1 - c) * 2 ^ c * 2 ^ c : ZMod (2 ^ e))) := by ring
            _ = 1 + (qb : ZMod (2 ^ e)) *
                  ((2 ^ c : ZMod (2 ^ e)) + (2 ^ (e - 1) : ZMod (2 ^ e))) +
                  (qb : ZMod (2 ^ e)) ^ 2 * (2 ^ (e - 1 + c) : ZMod (2 ^ e)) := by
                rw [← pow_add, ← pow_add, show e - 1 - c + c = e - 1 by omega]
            _ = 1 + (qb : ZMod (2 ^ e)) *
                  ((2 ^ c : ZMod (2 ^ e)) + (2 ^ (e - 1) : ZMod (2 ^ e))) := by
                rw [hzero_cross, add_zero]
        have hnb_pow_s₀ :
            ((u₁' ^ s₀' : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) = (rhsUnit : ZMod (2 ^ e)) := by
          rw [Units.val_pow_eq_pow_val]
          refine zmod_eq_of_mul_eq_of_sub_one_dvd_gsi hd_dvd_P hcop_x₀' ?_ ?_ hd_rhs
          · rw [hnb_s₀_val, hrhsUnit_x₀]
          · rw [hnb_s₀_val, hd_pow, Nat.cast_pow]; push_cast
            refine ⟨(qb : ZMod (2 ^ e)) * (1 + (2 ^ (e - 1 - c) : ZMod (2 ^ e))), ?_⟩
            rw [hS_eq_sum]
            have hpow_c : (2 ^ c : ZMod (2 ^ e)) * (2 ^ (e - 1 - c) : ZMod (2 ^ e)) =
                (2 ^ (e - 1) : ZMod (2 ^ e)) := by
              rw [← pow_add, show c + (e - 1 - c) = e - 1 by omega]
            calc 1 + (qb : ZMod (2 ^ e)) *
                    ((2 ^ c : ZMod (2 ^ e)) + (2 ^ (e - 1) : ZMod (2 ^ e))) - 1
                = (qb : ZMod (2 ^ e)) *
                    ((2 ^ c : ZMod (2 ^ e)) +
                      (2 ^ c : ZMod (2 ^ e)) * (2 ^ (e - 1 - c) : ZMod (2 ^ e))) := by
                    rw [hpow_c]; ring
              _ = (2 ^ c : ZMod (2 ^ e)) *
                    ((qb : ZMod (2 ^ e)) * (1 + (2 ^ (e - 1 - c) : ZMod (2 ^ e)))) := by ring
        refine ⟨(y₁_val : ℤ) - (t_exp : ℤ) * (y₀_val : ℤ),
          (Units.ext hnb_pow_s₀).trans hrhsUnit_exp, ?_⟩
        rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have hsub : (y₁_val : ℤ) - (t_exp : ℤ) * (y₀_val : ℤ) - (y₁_val : ℤ) =
            (y₀_val : ℤ) * (-(t_exp : ℤ)) := by ring
        rw [hsub, Int.mul_emod_right]
    obtain ⟨w_exp, hw_pow_eq, hw_mod_y₀⟩ := hw_ex
    have hcop_s₀ : Nat.Coprime s₀' (2 ^ (e - 2)) := by
      refine Nat.Coprime.pow_right (e - 2) (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ ?_).symm
      rw [hs₀_eq] at h2
      have h2pow : 2 ∣ 2 ^ (e - 1 - c) := dvd_pow_self 2 (by omega)
      exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_left h2pow).mp h2)
    let z_inv : ℤ := Nat.gcdA s₀' (2 ^ (e - 2))
    have hbez : (1 : ℤ) = (s₀' : ℤ) * z_inv + (2 ^ (e - 2) : ℕ) * Nat.gcdB s₀' (2 ^ (e - 2)) := by
      have h := Nat.gcd_eq_gcd_ab s₀' (2 ^ (e - 2))
      rwa [hcop_s₀.gcd_eq_one, Nat.cast_one] at h
    have hu₁_eq : u₁' = u₂' ^ (z_inv * w_exp) := by
      have h1 : u₁' ^ (2 ^ (e - 2)) = 1 := two_pow_unit_pow_two_pow_sub_two he_ge3 u₁'
      calc u₁' = u₁' ^ (1 : ℤ) := (zpow_one u₁').symm
        _ = u₁' ^ ((s₀' : ℤ) * z_inv + (2 ^ (e - 2) : ℕ) * Nat.gcdB s₀' (2 ^ (e - 2))) := by
            rw [← hbez]
        _ = (u₁' ^ s₀') ^ z_inv * (u₁' ^ (2 ^ (e - 2))) ^ Nat.gcdB s₀' (2 ^ (e - 2)) := by
            rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = (u₂' ^ w_exp) ^ z_inv := by rw [hw_pow_eq, h1, one_zpow, mul_one]
        _ = u₂' ^ (z_inv * w_exp) := by rw [← zpow_mul, mul_comm w_exp z_inv]
    have hz_inv_mod : z_inv ≡ 1 [ZMOD (2 ^ (e - 1 - c) : ℕ)] := by
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have he1c_le : e - 1 - c ≤ e - 2 := by omega
      have hdvd1 : ((2 ^ (e - 1 - c) : ℕ) : ℤ) ∣ (2 ^ (e - 2) : ℕ) :=
        Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 he1c_le)
      obtain ⟨k2, hk2⟩ := hdvd1
      have hsub : z_inv - 1 = ((2 ^ (e - 1 - c) : ℕ) : ℤ) *
          (-(2 ^ (e - 1 - c) : ℕ) ^ 0 * z_inv - k2 * Nat.gcdB s₀' (2 ^ (e - 2))) := by
        have hsub' : 1 - z_inv =
            ((2 ^ (e - 1 - c) : ℕ) : ℤ) * z_inv +
              ((2 ^ (e - 1 - c) : ℕ) : ℤ) * k2 * Nat.gcdB s₀' (2 ^ (e - 2)) := by
          have hs : (s₀' : ℤ) = 1 + ((2 ^ (e - 1 - c) : ℕ) : ℤ) := by
            rw [hs₀_eq]; push_cast; rfl
          calc 1 - z_inv
              = (s₀' : ℤ) * z_inv + (2 ^ (e - 2) : ℕ) * Nat.gcdB s₀' (2 ^ (e - 2)) - z_inv := by
                  rw [← hbez]
            _ = ((2 ^ (e - 1 - c) : ℕ) : ℤ) * z_inv +
                  ((2 ^ (e - 1 - c) : ℕ) : ℤ) * k2 * Nat.gcdB s₀' (2 ^ (e - 2)) := by
                  rw [hs, hk2]; ring
        linear_combination -hsub'
      have hsub2 : z_inv - 1 = ((2 ^ (e - 1 - c) : ℕ) : ℤ) *
          (-z_inv - k2 * Nat.gcdB s₀' (2 ^ (e - 2))) := by
        simpa using hsub
      rw [hsub2, Int.mul_emod_right]
    refine ⟨z_inv * w_exp, hu₁_eq, ?_⟩
    let g := Nat.gcd (orderOf u₂') y₀_val
    have hg_dvd_pow : g ∣ 2 ^ (e - 1 - c) :=
      dvd_trans hgcd_o₂_y₀ (Nat.pow_dvd_pow 2 (by omega))
    have hz_g : z_inv ≡ 1 [ZMOD (g : ℤ)] := hz_inv_mod.of_dvd (Int.ofNat_dvd.mpr hg_dvd_pow)
    have hw_g : w_exp ≡ (y₁_val : ℤ) [ZMOD (g : ℤ)] :=
      hw_mod_y₀.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _))
    simpa using hz_g.mul hw_g

end Papers.arxiv_2512_24546
