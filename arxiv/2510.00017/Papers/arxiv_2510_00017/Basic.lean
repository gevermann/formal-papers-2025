module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "The Exponential
   Congruence Symbol", arXiv:2510.00017 (v1), https://arxiv.org/abs/2510.00017. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# The Exponential Congruence Symbol: Core Definitions and Basic Properties

This module formalizes Section 2 of Es-said En-naoui, *The Exponential Congruence Symbol*
(`arXiv:2510.00017v1`).

## Main declarations

- `Papers.«arxiv-2510.00017».expCongSym`: the exponential congruence symbol `(a / n)_k ∈ {-1, 0, 1}`
  defined by `1` when `a ^ k ≡ 1 [ZMOD n]`, `-1` when `a ^ k ≡ -1 [ZMOD n]` (with `3 ≤ n` so
  `1 ≢ -1`), and `0` otherwise.
- `Papers.«arxiv-2510.00017».unitExpCongSym`: the restriction of the symbol to `(ZMod n)ˣ`.
- `Papers.«arxiv-2510.00017».kSignSubgroup`: the subgroup `A_{n,k}` of `(ZMod n)ˣ` consisting of
  units `u` satisfying `u ^ k = 1` or `u ^ k = -1`.
- `Papers.«arxiv-2510.00017».kSignHom`: the sign homomorphism `A_{n,k} →* ℤˣ` for `3 ≤ n`.
- `Papers.«arxiv-2510.00017».expCongSym_congr`, `isCoprime_of_expCongSym_ne_zero`,
  `natCoprime_of_expCongSym_mem_pm_one`, `card_units_expCongSym_eq_one`,
  `card_units_expCongSym_eq_neg_one`, `card_zmod_expCongSym_eq_one`,
  `card_zmod_expCongSym_eq_neg_one`, `expCongSym_fifteen_two_ne_neg_one`,
  `expCongSym_fifteen_two_eq_one_iff`, `expCongSym_pow`, `unitExpCongSym_zpow`,
  `expCongSym_add_orderOf`, `unitExpCongSym_inv`, `range_kSignHom_eq_bot_or_top`, and
  `expCongSym_prod_coprime`.

## Source correspondence

- Definition 2.1 (`New_symbol.tex`, lines 112–126) and Remark 2.2 (lines 128–138)
- Theorem 2.3 (`thm:residue-dependence`, lines 140–145)
- Theorem 2.4 (`thm:invertible-necessary`, lines 147–162)
- Example 2.5 and Corollary 2.1 (`cor:prime-count`, lines 168–191)
- Example 2.6 (lines 193–201)
- Propositions 2.7–2.11 (`prop:power-compat`, `prop:periodicity`, `prop:inverse`,
  `prop:subgroup`, `prop:CRT`, lines 205–269) and Corollary 2.2 (lines 250–258)
-/

public section

namespace Papers.arxiv_2510_00017

/-! ### Definition and Basic Evaluation API -/

/-- The exponential congruence symbol `(a / n)_k ∈ {-1, 0, 1}` for an integer `a`, modulus `n`,
and exponent `k`: evaluates to `1` if `a ^ k ≡ 1 (mod n)`, `-1` if `a ^ k ≡ -1 (mod n)` and
`a ^ k ≢ 1 (mod n)`, and `0` otherwise. -/
@[expose]
def expCongSym (a : ℤ) (n k : ℕ) : ℤ :=
  if (a : ZMod n) ^ k = 1 then 1
  else if (a : ZMod n) ^ k = -1 then -1
  else 0

/-- Unfolding equation for `expCongSym`. -/
theorem expCongSym_def (a : ℤ) (n k : ℕ) :
    expCongSym a n k =
      if (a : ZMod n) ^ k = 1 then 1
      else if (a : ZMod n) ^ k = -1 then -1
      else 0 := rfl

/-- The exponential congruence symbol evaluated on a unit `u : (ZMod n)ˣ`. -/
@[expose]
def unitExpCongSym {n : ℕ} (u : (ZMod n)ˣ) (k : ℕ) : ℤ :=
  if u ^ k = 1 then 1
  else if u ^ k = -1 then -1
  else 0

/-- Unfolding equation for `unitExpCongSym`. -/
theorem unitExpCongSym_def {n : ℕ} (u : (ZMod n)ˣ) (k : ℕ) :
    unitExpCongSym u k =
      if u ^ k = 1 then 1
      else if u ^ k = -1 then -1
      else 0 := rfl

private lemma zmod_one_ne_neg_one {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have h11 : ((2 : ℕ) : ZMod n) = (1 : ZMod n) + 1 := by norm_num
    rw [h11]
    conv_lhs => arg 1; rw [h]
    exact neg_add_cancel 1
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- `expCongSym a n k` always belongs to `{-1, 0, 1}`. -/
theorem expCongSym_mem_trichotomy (a : ℤ) (n k : ℕ) :
    expCongSym a n k = 1 ∨ expCongSym a n k = -1 ∨ expCongSym a n k = 0 := by
  rw [expCongSym_def]
  split_ifs <;> simp

/-- `unitExpCongSym u k` always belongs to `{-1, 0, 1}`. -/
theorem unitExpCongSym_mem_trichotomy {n : ℕ} (u : (ZMod n)ˣ) (k : ℕ) :
    unitExpCongSym u k = 1 ∨ unitExpCongSym u k = -1 ∨ unitExpCongSym u k = 0 := by
  rw [unitExpCongSym_def]
  split_ifs <;> simp

/-- Characterization of `expCongSym a n k = 1`. -/
@[simp]
theorem expCongSym_eq_one_iff (a : ℤ) (n k : ℕ) :
    expCongSym a n k = 1 ↔ (a : ZMod n) ^ k = 1 := by
  rw [expCongSym_def]
  split_ifs <;> simp_all

/-- Characterization of `expCongSym a n k = -1` for `3 ≤ n` (where `1 ≢ -1 (mod n)`). -/
@[simp]
theorem expCongSym_eq_neg_one_iff (a : ℤ) {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    expCongSym a n k = -1 ↔ (a : ZMod n) ^ k = -1 := by
  rw [expCongSym_def]
  have h1 : (1 : ZMod n) ≠ -1 := zmod_one_ne_neg_one hn
  split_ifs with h_one h_neg <;> simp_all

/-- Characterization of `expCongSym a n k = 0`. -/
@[simp]
theorem expCongSym_eq_zero_iff (a : ℤ) (n k : ℕ) :
    expCongSym a n k = 0 ↔ (a : ZMod n) ^ k ≠ 1 ∧ (a : ZMod n) ^ k ≠ -1 := by
  rw [expCongSym_def]
  split_ifs <;> simp_all

/-- Characterization of `unitExpCongSym u k = 1`. -/
@[simp]
theorem unitExpCongSym_eq_one_iff {n : ℕ} (u : (ZMod n)ˣ) (k : ℕ) :
    unitExpCongSym u k = 1 ↔ u ^ k = 1 := by
  rw [unitExpCongSym_def]
  split_ifs <;> simp_all

/-- Characterization of `unitExpCongSym u k = -1` for `3 ≤ n`. -/
@[simp]
theorem unitExpCongSym_eq_neg_one_iff {n : ℕ} (hn : 3 ≤ n) (u : (ZMod n)ˣ) (k : ℕ) :
    unitExpCongSym u k = -1 ↔ u ^ k = -1 := by
  rw [unitExpCongSym_def]
  have h1 : (1 : (ZMod n)ˣ) ≠ -1 := by
    intro h
    exact zmod_one_ne_neg_one hn (congr_arg Units.val h)
  split_ifs with h_one h_neg <;> simp_all

/-- Characterization of `unitExpCongSym u k = 0`. -/
@[simp]
theorem unitExpCongSym_eq_zero_iff {n : ℕ} (u : (ZMod n)ˣ) (k : ℕ) :
    unitExpCongSym u k = 0 ↔ u ^ k ≠ 1 ∧ u ^ k ≠ -1 := by
  rw [unitExpCongSym_def]
  split_ifs <;> simp_all

/-- Agreement between `expCongSym` on integers and `unitExpCongSym` on units. -/
theorem expCongSym_eq_unitExpCongSym {n : ℕ} (a : ℤ) (u : (ZMod n)ˣ)
    (hu : (u : ZMod n) = (a : ZMod n)) (k : ℕ) :
    expCongSym a n k = unitExpCongSym u k := by
  rw [expCongSym_def, unitExpCongSym_def]
  have hpow : (a : ZMod n) ^ k = ((u ^ k : (ZMod n)ˣ) : ZMod n) := by
    rw [← hu, Units.val_pow_eq_pow_val]
  have h1 : (a : ZMod n) ^ k = 1 ↔ u ^ k = 1 := by
    rw [hpow, ← Units.val_one, Units.val_inj]
  have hneg : (a : ZMod n) ^ k = -1 ↔ u ^ k = -1 := by
    rw [hpow, ← Units.val_one, ← Units.val_neg, Units.val_inj]
  simp only [h1, hneg]

/-- Evaluation at `a = 1`. -/
@[simp]
theorem expCongSym_one_left (n k : ℕ) : expCongSym 1 n k = 1 := by
  simp

/-- Evaluation at `a = 0` for `2 ≤ n` and `1 ≤ k`. -/
@[simp]
theorem expCongSym_zero_left {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    expCongSym 0 n k = 0 := by
  rw [expCongSym_eq_zero_iff, Int.cast_zero, zero_pow (by omega)]
  have h01 : (0 : ZMod n) ≠ 1 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : n ≠ 1)] at hv
    omega
  refine ⟨h01, ?_⟩
  intro h
  apply h01
  calc
    (0 : ZMod n) = -(-1 : ZMod n) := by rw [← h, neg_zero]
    _ = 1 := neg_neg 1

/-! ### Residue-Class Invariance and Invertibility -/

/-- `expCongSym a n k` depends only on the residue class `a mod n`. -/
theorem expCongSym_congr {a b : ℤ} {n : ℕ} (h : a ≡ b [ZMOD n]) (k : ℕ) :
    expCongSym a n k = expCongSym b n k := by
  have hz : (a : ZMod n) = (b : ZMod n) := (ZMod.intCast_eq_intCast_iff a b n).mpr h
  rw [expCongSym_def, expCongSym_def, hz]

/-- Congruence form of `expCongSym a n k = 1`. -/
theorem expCongSym_eq_one_iff_modEq (a : ℤ) (n k : ℕ) :
    expCongSym a n k = 1 ↔ a ^ k ≡ 1 [ZMOD n] := by
  rw [expCongSym_eq_one_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one]

/-- Congruence form of `expCongSym a n k = -1` for `3 ≤ n`. -/
theorem expCongSym_eq_neg_one_iff_modEq (a : ℤ) {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    expCongSym a n k = -1 ↔ a ^ k ≡ -1 [ZMOD n] := by
  rw [expCongSym_eq_neg_one_iff a hn k, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

/-- If `(a / n)_k ≠ 0` and `1 ≤ k`, then `(a : ZMod n)` is a unit. -/
theorem isUnit_of_expCongSym_ne_zero {a : ℤ} {n k : ℕ} (hk : 1 ≤ k)
    (h : expCongSym a n k ≠ 0) : IsUnit (a : ZMod n) := by
  have hpow : (a : ZMod n) ^ k = 1 ∨ (a : ZMod n) ^ k = -1 := by
    by_contra hnot
    push Not at hnot
    exact h ((expCongSym_eq_zero_iff a n k).mpr hnot)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rcases hpow with h1 | hneg
  · rw [pow_succ'] at h1
    exact IsUnit.of_mul_eq_one _ h1
  · rw [pow_succ'] at hneg
    have h1 : (a : ZMod n) * (-((a : ZMod n) ^ m)) = 1 := by
      calc
        (a : ZMod n) * (-((a : ZMod n) ^ m)) = -((a : ZMod n) * (a : ZMod n) ^ m) := mul_neg _ _
        _ = -(-1) := by rw [hneg]
        _ = 1 := neg_neg 1
    exact IsUnit.of_mul_eq_one _ h1

/-- If `(a / n)_k ≠ 0` and `1 ≤ k`, then `a` is coprime to `n`. -/
theorem isCoprime_of_expCongSym_ne_zero {a : ℤ} {n k : ℕ} (hk : 1 ≤ k)
    (h : expCongSym a n k ≠ 0) : IsCoprime a n := by
  obtain ⟨u, hu⟩ := isUnit_of_expCongSym_ne_zero hk h
  rcases eq_or_ne n 0 with rfl | hn
  · let b : ℤ := u⁻¹.val
    have ha_eq : u.val = a := hu.trans Int.cast_id
    have h1 : b * a = 1 := by
      rw [← ha_eq]
      exact Units.inv_mul u
    refine ⟨b, 0, ?_⟩
    rw [h1, zero_mul, add_zero]
  · have : NeZero n := ⟨hn⟩
    have hmod : (u⁻¹.val.val : ℤ) * a ≡ 1 [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ← hu, Units.inv_mul]
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
    refine ⟨(u⁻¹.val.val : ℤ), -q, ?_⟩
    linarith

/-- If `(a / n)_k ∈ {1, -1}` and `1 ≤ k`, then `a.natAbs` and `n` are coprime. -/
theorem natCoprime_of_expCongSym_mem_pm_one {a : ℤ} {n k : ℕ} (hk : 1 ≤ k)
    (h : expCongSym a n k = 1 ∨ expCongSym a n k = -1) :
    Nat.Coprime a.natAbs n := by
  have hne : expCongSym a n k ≠ 0 := by
    rcases h with h | h <;> rw [h] <;> decide
  obtain ⟨u, v, huv⟩ := isCoprime_of_expCongSym_ne_zero hk hne
  refine Nat.coprime_of_dvd fun p hp hpa hpn ↦ hp.not_dvd_one ?_
  have hpz : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := by
    rw [Nat.cast_one, ← huv]
    exact dvd_add (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr hpa) u)
      (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpn) v)
  exact Int.natCast_dvd_natCast.mp hpz

/-! ### Prime-Modulus Counting and Composite CRT Examples -/

/-- For a prime `p`, the number of units `u : (ZMod p)ˣ` with `unitExpCongSym u k = 1` equals
`Nat.gcd k (p - 1)`. -/
theorem card_units_expCongSym_eq_one (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Finset.card (Finset.univ.filter fun u : (ZMod p)ˣ ↦ unitExpCongSym u k = 1) =
      Nat.gcd k (p - 1) := by
  have hp_gt : 1 < p := (@Fact.out (Nat.Prime p) _).one_lt
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hm : 0 < p - 1 := by omega
  let _ : NeZero (p - 1) := ⟨by omega⟩
  let e : ZMod (p - 1) ≃ (ZMod p)ˣ :=
    { toFun := fun r ↦ g ^ r.val
      invFun := fun u ↦ (Subgroup.mem_zpowers_iff.mp (hg u)).choose
      left_inv := fun r ↦ by
        set z := (Subgroup.mem_zpowers_iff.mp (hg (g ^ r.val))).choose
        have hspec : g ^ z = g ^ r.val :=
          (Subgroup.mem_zpowers_iff.mp (hg (g ^ r.val))).choose_spec
        rw [← zpow_natCast] at hspec
        have hmod : z ≡ (r.val : ℤ) [ZMOD ((p - 1 : ℕ) : ℤ)] := by
          have hord_cast : ((p - 1 : ℕ) : ℤ) = (orderOf g : ℕ) := by rw [hord]
          rw [hord_cast]
          exact zpow_eq_zpow_iff_modEq.mp hspec
        have hcast : (z : ZMod (p - 1)) = ((r.val : ℤ) : ZMod (p - 1)) :=
          (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
        simpa [ZMod.natCast_zmod_val] using hcast
      right_inv := fun u ↦ by
        set z := (Subgroup.mem_zpowers_iff.mp (hg u)).choose
        have hz : g ^ z = u := (Subgroup.mem_zpowers_iff.mp (hg u)).choose_spec
        have hmod : z ≡ ((z : ZMod (p - 1)).val : ℤ) [ZMOD ((p - 1 : ℕ) : ℤ)] :=
          (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp)
        have hpow_eq : g ^ ((z : ZMod (p - 1)).val : ℤ) = g ^ z := by
          apply zpow_eq_zpow_iff_modEq.mpr
          rw [hord]
          exact hmod.symm
        change g ^ (z : ZMod (p - 1)).val = u
        rw [← zpow_natCast, hpow_eq, hz] }
  have hbij :
      Finset.card (Finset.univ.filter fun u : (ZMod p)ˣ ↦ unitExpCongSym u k = 1) =
        Finset.card (Finset.univ.filter fun r : ZMod (p - 1) ↦ (k : ZMod (p - 1)) * r = 0) := by
    refine Finset.card_bij (fun u _ ↦ e.symm u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, unitExpCongSym_eq_one_iff] at hu ⊢
      have heu : e (e.symm u) = u := e.apply_symm_apply u
      have hpow1 : (g ^ (e.symm u).val) ^ k = 1 := by
        change (e (e.symm u)) ^ k = 1
        rw [heu, hu]
      rw [← pow_mul, pow_eq_one_iff_modEq, hord, Nat.modEq_zero_iff_dvd] at hpow1
      have hcast : (((e.symm u).val * k : ℕ) : ZMod (p - 1)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hpow1
      push_cast at hcast
      simpa [ZMod.natCast_zmod_val, mul_comm] using hcast
    · intro u₁ _ u₂ _ h
      exact e.symm.injective h
    · intro r hr
      refine ⟨e r, ?_, e.symm_apply_apply r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, unitExpCongSym_eq_one_iff] at hr ⊢
      have hdvd : p - 1 ∣ r.val * k := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        simpa [ZMod.natCast_zmod_val, mul_comm] using hr
      rw [show e r = g ^ r.val from rfl, ← pow_mul, pow_eq_one_iff_modEq, hord,
        Nat.modEq_zero_iff_dvd]
      exact hdvd
  rw [hbij]
  have hmul : ∀ r : ZMod (p - 1),
      (k : ZMod (p - 1)) * r = 0 ↔ (p - 1) / Nat.gcd k (p - 1) ∣ r.val := by
    intro r
    have h0 : (k : ZMod (p - 1)) * r = 0 ↔ p - 1 ∣ k * r.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [h0]
    have hg_pos : 0 < Nat.gcd k (p - 1) := Nat.gcd_pos_of_pos_right k hm
    constructor
    · intro hd
      have hd' : Nat.gcd k (p - 1) * ((p - 1) / Nat.gcd k (p - 1)) ∣
          Nat.gcd k (p - 1) * (k / Nat.gcd k (p - 1) * r.val) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right k (p - 1)), ← mul_assoc,
          Nat.mul_div_cancel' (Nat.gcd_dvd_left k (p - 1))]
        exact hd
      have hd'' := Nat.dvd_of_mul_dvd_mul_left hg_pos hd'
      exact (Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.coprime_div_gcd_div_gcd hg_pos).symm hd'')
    · rintro ⟨c, hc⟩
      have hfac : k * r.val = (p - 1) * ((k / Nat.gcd k (p - 1)) * c) := by
        calc
          k * r.val = (Nat.gcd k (p - 1) * (k / Nat.gcd k (p - 1))) *
              ((p - 1) / Nat.gcd k (p - 1) * c) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left k (p - 1)), hc]
          _ = (Nat.gcd k (p - 1) * ((p - 1) / Nat.gcd k (p - 1))) *
              ((k / Nat.gcd k (p - 1)) * c) := by ring
          _ = (p - 1) * ((k / Nat.gcd k (p - 1)) * c) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right k (p - 1))]
      exact ⟨(k / Nat.gcd k (p - 1)) * c, hfac⟩
  have hset :
      (Finset.univ.filter fun r : ZMod (p - 1) ↦ (k : ZMod (p - 1)) * r = 0) =
        Finset.univ.filter fun r : ZMod (p - 1) ↦ (p - 1) / Nat.gcd k (p - 1) ∣ r.val := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmul]
  rw [hset]
  let d := (p - 1) / Nat.gcd k (p - 1)
  have hd_dvd : d ∣ p - 1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k (p - 1))
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right k (p - 1)))
    (Nat.gcd_pos_of_pos_right k hm)
  have hcount :
      Finset.card (Finset.univ.filter fun r : ZMod (p - 1) ↦ d ∣ r.val) = (p - 1) / d := by
    rw [← Finset.card_range ((p - 1) / d)]
    refine Finset.card_bij (fun (r : ZMod (p - 1)) _ ↦ r.val / d) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd hd_dvd r.val_lt)
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      apply ZMod.val_injective
      rw [← Nat.mul_div_cancel' hr₁, ← Nat.mul_div_cancel' hr₂, h]
    · intro q hq
      have hq' : q < (p - 1) / d := Finset.mem_range.mp hq
      have hqd : d * q < p - 1 := by
        calc
          d * q < d * ((p - 1) / d) := Nat.mul_lt_mul_of_pos_left hq' hd_pos
          _ = p - 1 := Nat.mul_div_cancel' hd_dvd
      refine ⟨((d * q : ℕ) : ZMod (p - 1)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast,
          Nat.mod_eq_of_lt hqd]
        exact dvd_mul_right d q
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqd, Nat.mul_div_cancel_left _ hd_pos]
  rw [hcount, Nat.div_div_self (Nat.gcd_dvd_right k (p - 1)) (by omega)]

/-- Corollary 2.6 (`cor:prime-count`, part 2): for an odd prime `p`, the number of units
`u : (ZMod p)ˣ` with `unitExpCongSym u k = -1` equals `Nat.gcd k (p - 1)` when
`Nat.gcd k (p - 1) ∣ (p - 1) / 2`, and `0` otherwise. -/
theorem card_units_expCongSym_eq_neg_one (p : ℕ) [Fact p.Prime] (hp : Odd p) (k : ℕ) :
    Finset.card (Finset.univ.filter fun u : (ZMod p)ˣ ↦ unitExpCongSym u k = -1) =
      if Nat.gcd k (p - 1) ∣ (p - 1) / 2 then Nat.gcd k (p - 1) else 0 := by
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := (@Fact.out (Nat.Prime p) _).two_le
    obtain ⟨m, rfl⟩ := hp
    omega
  let Spos := Finset.univ.filter fun u : (ZMod p)ˣ ↦ unitExpCongSym u k = 1
  let Sneg := Finset.univ.filter fun u : (ZMod p)ˣ ↦ unitExpCongSym u k = -1
  change Sneg.card = _
  split_ifs with hdvd
  · have hex : ∃ g : (ZMod p)ˣ, unitExpCongSym g k = -1 := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      obtain ⟨c, hc⟩ := hdvd
      have hg_bez := Nat.gcd_eq_gcd_ab k (p - 1)
      let r : ℤ := c * Nat.gcdA k (p - 1)
      refine ⟨g ^ r, ?_⟩
      rw [unitExpCongSym_eq_neg_one_iff hp3]
      have hhalf : (g ^ ((p - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (hp.tsub_odd odd_one)),
          ← hord, pow_orderOf_eq_one]
      have hhalf_ne : g ^ ((p - 1) / 2) ≠ 1 := by
        rw [ne_eq, pow_eq_one_iff_modEq, hord, Nat.modEq_zero_iff_dvd]
        intro h
        have hle := Nat.le_of_dvd (by omega : 0 < (p - 1) / 2) h
        omega
      have hhalf_neg : g ^ ((p - 1) / 2) = -1 := by
        have hsq : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
          rw [← Units.val_pow_eq_pow_val, hhalf, Units.val_one]
        rcases sq_eq_one_iff.mp hsq with h1 | hneg
        · exact False.elim (hhalf_ne (Units.ext h1))
        · exact Units.ext hneg
      have hpow_eq : (g ^ r) ^ k = g ^ ((p - 1) / 2) := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast]
        apply zpow_eq_zpow_iff_modEq.mpr
        rw [hord, Int.modEq_iff_dvd]
        have hc' : (((p - 1) / 2 : ℕ) : ℤ) = (Nat.gcd k (p - 1) : ℤ) * c := by exact_mod_cast hc
        refine ⟨(c : ℤ) * Nat.gcdB k (p - 1), ?_⟩
        dsimp [r]
        calc
          (((p - 1) / 2 : ℕ) : ℤ) - (c : ℤ) * Nat.gcdA k (p - 1) * (k : ℤ) =
              (Nat.gcd k (p - 1) : ℤ) * c - (c : ℤ) * Nat.gcdA k (p - 1) * (k : ℤ) := by
            rw [hc']
          _ = ((k : ℤ) * Nat.gcdA k (p - 1) + ((p - 1 : ℕ) : ℤ) * Nat.gcdB k (p - 1)) * c -
                (c : ℤ) * Nat.gcdA k (p - 1) * (k : ℤ) := by
            rw [← hg_bez]
          _ = ((p - 1 : ℕ) : ℤ) * ((c : ℤ) * Nat.gcdB k (p - 1)) := by ring
      rw [hpow_eq, hhalf_neg]
    obtain ⟨g, hg⟩ := hex
    have hg_pow : g ^ k = -1 := (unitExpCongSym_eq_neg_one_iff hp3 g k).mp hg
    have hcard_eq : Sneg.card = Spos.card := by
      refine Finset.card_bij (fun u _ ↦ g⁻¹ * u) ?_ ?_ ?_
      · intro u hu
        simp only [Sneg, Spos, Finset.mem_filter, Finset.mem_univ, true_and,
          unitExpCongSym_eq_neg_one_iff hp3, unitExpCongSym_eq_one_iff] at hu ⊢
        rw [mul_pow, inv_pow, hg_pow, hu, inv_neg, inv_one, neg_mul_neg, one_mul]
      · intro u₁ _ u₂ _ h
        exact mul_left_cancel h
      · intro v hv
        refine ⟨g * v, ?_, by simp⟩
        simp only [Sneg, Spos, Finset.mem_filter, Finset.mem_univ, true_and,
          unitExpCongSym_eq_neg_one_iff hp3, unitExpCongSym_eq_one_iff] at hv ⊢
        rw [mul_pow, hg_pow, hv, neg_mul, one_mul]
    rw [hcard_eq]
    exact card_units_expCongSym_eq_one p k
  · apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro u _ hu
    rw [unitExpCongSym_eq_neg_one_iff hp3] at hu
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have h2k : (u ^ k) ^ (2 : ℕ) = 1 := by rw [hu]; norm_num
    rw [← hr, ← zpow_natCast, ← zpow_mul] at hu
    rw [← hr] at h2k
    simp only [← zpow_natCast, ← zpow_mul] at h2k
    have hd2k : ((p - 1 : ℕ) : ℤ) ∣ r * (k : ℤ) * 2 := by
      have hmod := zpow_eq_zpow_iff_modEq.mp (h2k.trans (zpow_zero g).symm)
      rw [hord, Int.modEq_zero_iff_dvd] at hmod
      simpa [mul_assoc] using hmod
    have hdnotk : ¬ (((p - 1 : ℕ) : ℤ) ∣ r * (k : ℤ)) := by
      intro hdk
      have h1 : g ^ (r * (k : ℤ)) = 1 := by
        rw [← zpow_zero g]
        apply zpow_eq_zpow_iff_modEq.mpr
        rw [hord]
        exact Int.modEq_zero_iff_dvd.mpr hdk
      rw [h1] at hu
      exact zmod_one_ne_neg_one hp3 (congr_arg Units.val hu)
    have heven : 2 ∣ p - 1 := even_iff_two_dvd.mp (hp.tsub_odd odd_one)
    have hhalf_dvd : (((p - 1) / 2 : ℕ) : ℤ) ∣ r * (k : ℤ) := by
      obtain ⟨q, hq⟩ := hd2k
      have hp1 : ((p - 1 : ℕ) : ℤ) = 2 * (((p - 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' heven).symm
      rw [hp1] at hq
      refine ⟨q, ?_⟩
      linarith
    have hm_pos : 0 < (p - 1) / 2 := Nat.div_pos (by omega) (by decide)
    let m := (p - 1) / 2
    let g₀ := Nat.gcd k m
    have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_right k hm_pos
    have hp1_eq : p - 1 = 2 * m := (Nat.mul_div_cancel' heven).symm
    have hmg_dvd_r : (((m / g₀ : ℕ) : ℤ)) ∣ r := by
      have hm_dvd_rk : ((m : ℕ) : ℤ) ∣ r * (k : ℤ) := hhalf_dvd
      have hm_fac : ((m : ℕ) : ℤ) = ((g₀ : ℕ) : ℤ) * ((m / g₀ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)).symm
      have hk_fac : (k : ℤ) = ((g₀ : ℕ) : ℤ) * ((k / g₀ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)).symm
      rw [hm_fac, hk_fac] at hm_dvd_rk
      have h1 : ((m / g₀ : ℕ) : ℤ) ∣ r * ((k / g₀ : ℕ) : ℤ) := by
        obtain ⟨q, hq⟩ := hm_dvd_rk
        refine ⟨q, ?_⟩
        have hg₀_ne : ((g₀ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg₀_pos.ne'
        apply mul_left_cancel₀ hg₀_ne
        calc
          ((g₀ : ℕ) : ℤ) * (r * ((k / g₀ : ℕ) : ℤ)) =
              r * (((g₀ : ℕ) : ℤ) * ((k / g₀ : ℕ) : ℤ)) := by ring
          _ = (((g₀ : ℕ) : ℤ) * ((m / g₀ : ℕ) : ℤ)) * q := hq
          _ = ((g₀ : ℕ) : ℤ) * (((m / g₀ : ℕ) : ℤ) * q) := by ring
      have hcop : IsCoprime ((m / g₀ : ℕ) : ℤ) ((k / g₀ : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hg₀_pos).symm
      exact hcop.dvd_of_dvd_mul_right h1
    have hd_dvd_2g₀ : Nat.gcd k (2 * m) ∣ 2 * g₀ := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left k (2 * m)) 2)
        (Nat.gcd_dvd_right k (2 * m))
    have hg₀_dvd_d : g₀ ∣ Nat.gcd k (2 * m) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left k m) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right k m) 2)
    obtain ⟨q, hq⟩ := hd_dvd_2g₀
    obtain ⟨q', hq'⟩ := hg₀_dvd_d
    have hqq' : q * q' = 2 := by
      apply mul_left_cancel₀ hg₀_pos.ne'
      calc
        g₀ * (q * q') = (g₀ * q') * q := by ring
        _ = Nat.gcd k (2 * m) * q := by rw [← hq']
        _ = 2 * g₀ := hq.symm
        _ = g₀ * 2 := mul_comm 2 g₀
    have hq_cases : q = 1 ∨ q = 2 := by
      have hq_dvd : q ∣ 2 := ⟨q', hqq'.symm⟩
      have hq_le : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd
      have hq_pos : 0 < q := by
        rcases eq_or_ne q 0 with rfl | hne
        · simp at hqq'
        · omega
      omega
    rcases hq_cases with hq1 | hq2
    · rw [hq1, mul_one] at hq
      have h2g₀_dvd_k : 2 * g₀ ∣ k := hq ▸ Nat.gcd_dvd_left k (2 * m)
      have hp1_dvd : ((p - 1 : ℕ) : ℤ) ∣ r * (k : ℤ) := by
        have hmul_eq : p - 1 = (m / g₀) * (2 * g₀) := by
          calc
            p - 1 = 2 * m := hp1_eq
            _ = 2 * (g₀ * (m / g₀)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)]
            _ = (m / g₀) * (2 * g₀) := by ring
        rw [hmul_eq, Nat.cast_mul]
        exact mul_dvd_mul hmg_dvd_r (Int.ofNat_dvd.mpr h2g₀_dvd_k)
      exact hdnotk hp1_dvd
    · have hd_eq_g₀ : Nat.gcd k (p - 1) = g₀ := by
        have h1 : g₀ * 2 = (Nat.gcd k (2 * m)) * 2 := by
          calc
            g₀ * 2 = 2 * g₀ := mul_comm g₀ 2
            _ = Nat.gcd k (2 * m) * q := hq
            _ = Nat.gcd k (2 * m) * 2 := by rw [hq2]
        rw [hp1_eq]
        exact mul_right_cancel₀ (by decide : 2 ≠ 0) h1.symm
      apply hdvd
      change Nat.gcd k (p - 1) ∣ m
      rw [hd_eq_g₀]
      exact Nat.gcd_dvd_right k m

private lemma card_zmod_expCongSym_eq_card_units (n : ℕ) [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    (v : ℤ) (hv : v ≠ 0) :
    Finset.card (Finset.univ.filter fun a : ZMod n ↦ expCongSym (a.val : ℤ) n k = v) =
      Finset.card (Finset.univ.filter fun u : (ZMod n)ˣ ↦ unitExpCongSym u k = v) := by
  symm
  refine Finset.card_bij (fun (u : (ZMod n)ˣ) _ ↦ (u : ZMod n)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hcast : (((u : ZMod n).val : ℤ) : ZMod n) = (u : ZMod n) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [expCongSym_eq_unitExpCongSym ((u : ZMod n).val : ℤ) u hcast.symm k, hu]
  · intro u₁ _ u₂ _ h
    exact Units.val_injective h
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hne : expCongSym (a.val : ℤ) n k ≠ 0 := by
      rw [ha]
      exact hv
    have hu : IsUnit a := by
      have hunit := isUnit_of_expCongSym_ne_zero hk hne
      rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hunit
    obtain ⟨u, rfl⟩ := hu
    refine ⟨u, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : (((u : ZMod n).val : ℤ) : ZMod n) = (u : ZMod n) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← expCongSym_eq_unitExpCongSym ((u : ZMod n).val : ℤ) u hcast.symm k, ha]

/-- For a prime `p` and `1 ≤ k`, the number of residues `a : ZMod p` with
`expCongSym (a.val : ℤ) p k = 1` equals `Nat.gcd k (p - 1)`. -/
theorem card_zmod_expCongSym_eq_one (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    Finset.card (Finset.univ.filter fun a : ZMod p ↦ expCongSym (a.val : ℤ) p k = 1) =
      Nat.gcd k (p - 1) := by
  let _ : NeZero p := ⟨(@Fact.out (Nat.Prime p) _).ne_zero⟩
  rw [card_zmod_expCongSym_eq_card_units p hk 1 one_ne_zero, card_units_expCongSym_eq_one]

/-- For an odd prime `p` and `1 ≤ k`, the number of residues `a : ZMod p` with
`expCongSym (a.val : ℤ) p k = -1` equals `Nat.gcd k (p - 1)` when
`Nat.gcd k (p - 1) ∣ (p - 1) / 2`, and `0` otherwise. -/
theorem card_zmod_expCongSym_eq_neg_one (p : ℕ) [Fact p.Prime] (hp : Odd p) {k : ℕ}
    (hk : 1 ≤ k) :
    Finset.card (Finset.univ.filter fun a : ZMod p ↦ expCongSym (a.val : ℤ) p k = -1) =
      if Nat.gcd k (p - 1) ∣ (p - 1) / 2 then Nat.gcd k (p - 1) else 0 := by
  let _ : NeZero p := ⟨(@Fact.out (Nat.Prime p) _).ne_zero⟩
  rw [card_zmod_expCongSym_eq_card_units p hk (-1) (by decide),
    card_units_expCongSym_eq_neg_one p hp k]

/-! ### Composite Modulus `n = 15, k = 2` -/

/-- `(a / 15)_2` never takes the value `-1`. -/
theorem expCongSym_fifteen_two_ne_neg_one (a : ℤ) : expCongSym a 15 2 ≠ -1 := by
  have hmod : expCongSym a 15 2 = expCongSym (a % 15) 15 2 :=
    expCongSym_congr (Int.mod_modEq a 15).symm 2
  rw [hmod]
  have hnonneg : 0 ≤ a % 15 := Int.emod_nonneg a (by decide)
  have hlt : a % 15 < 15 := Int.emod_lt_of_pos a (by decide)
  interval_cases a % 15 <;> decide

/-- `(a / 15)_2 = 1` iff `a % 15 ∈ {1, 4, 11, 14}`. -/
theorem expCongSym_fifteen_two_eq_one_iff (a : ℤ) :
    expCongSym a 15 2 = 1 ↔ a % 15 = 1 ∨ a % 15 = 4 ∨ a % 15 = 11 ∨ a % 15 = 14 := by
  have hmod : expCongSym a 15 2 = expCongSym (a % 15) 15 2 :=
    expCongSym_congr (Int.mod_modEq a 15).symm 2
  rw [hmod]
  have hnonneg : 0 ≤ a % 15 := Int.emod_nonneg a (by decide)
  have hlt : a % 15 < 15 := Int.emod_lt_of_pos a (by decide)
  interval_cases a % 15 <;> decide

/-! ### Basic Algebraic Properties -/

/-- Power compatibility `(a ^ t / n)_k = (a / n)_{t * k}`. -/
theorem expCongSym_pow (a : ℤ) (n t k : ℕ) :
    expCongSym (a ^ t) n k = expCongSym a n (t * k) := by
  rw [expCongSym_def, expCongSym_def, Int.cast_pow, ← pow_mul]

/-- Periodicity in the exponent by `orderOf (a : ZMod n)`. -/
theorem expCongSym_add_orderOf (a : ℤ) (n k : ℕ) :
    expCongSym a n (k + orderOf (a : ZMod n)) = expCongSym a n k := by
  have hpow : (a : ZMod n) ^ (k + orderOf (a : ZMod n)) = (a : ZMod n) ^ k := by
    rw [pow_add, pow_orderOf_eq_one, mul_one]
  rw [expCongSym_def, expCongSym_def, hpow]

/-- Invariance under modular inversion on `(ZMod n)ˣ`. -/
theorem unitExpCongSym_inv {n : ℕ} (u : (ZMod n)ˣ) (k : ℕ) :
    unitExpCongSym u⁻¹ k = unitExpCongSym u k := by
  rw [unitExpCongSym_def, unitExpCongSym_def, inv_pow]
  have h1 : (u ^ k)⁻¹ = 1 ↔ u ^ k = 1 := inv_eq_one
  have hneg : (u ^ k)⁻¹ = -1 ↔ u ^ k = -1 := by
    constructor
    · intro h
      calc
        u ^ k = ((u ^ k)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (-1 : (ZMod n)ˣ)⁻¹ := by rw [h]
        _ = -1 := by simp
    · intro h
      rw [h]
      simp
  simp only [h1, hneg]

/-- Power compatibility on units for arbitrary integer exponents `t : ℤ`:
`(u ^ t / n)_k = (u / n)_{|t| * k}`. -/
theorem unitExpCongSym_zpow {n : ℕ} (u : (ZMod n)ˣ) (t : ℤ) (k : ℕ) :
    unitExpCongSym (u ^ t) k = unitExpCongSym u (t.natAbs * k) := by
  cases t with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast,
      unitExpCongSym_def, unitExpCongSym_def, ← pow_mul]
  | negSucc m =>
    rw [zpow_negSucc, unitExpCongSym_inv, Int.natAbs_negSucc,
      unitExpCongSym_def, unitExpCongSym_def, ← pow_mul]

/-- If `a * b ≡ 1 (mod n)`, then `(b / n)_k = (a / n)_k`. -/
theorem expCongSym_of_mul_modEq_one {a b : ℤ} {n : ℕ} (hab : a * b ≡ 1 [ZMOD n]) (k : ℕ) :
    expCongSym b n k = expCongSym a n k := by
  have hzab : (a : ZMod n) * (b : ZMod n) = 1 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (a * b) 1 n).mpr hab
  have hzba : (b : ZMod n) * (a : ZMod n) = 1 := by
    rw [mul_comm]
    exact hzab
  let u : (ZMod n)ˣ := ⟨(a : ZMod n), (b : ZMod n), hzab, hzba⟩
  have h1 : expCongSym a n k = unitExpCongSym u k := expCongSym_eq_unitExpCongSym a u rfl k
  have h2 : expCongSym b n k = unitExpCongSym u⁻¹ k := expCongSym_eq_unitExpCongSym b u⁻¹ rfl k
  rw [h2, h1, unitExpCongSym_inv]

/-- The subgroup `A_{n,k} = {u ∈ (ZMod n)ˣ | u ^ k ∈ {1, -1}}` of `k`-sign units modulo `n`. -/
@[expose]
def kSignSubgroup (n k : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {u | u ^ k = 1 ∨ u ^ k = -1}
  one_mem' := Or.inl (one_pow k)
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, mul_pow]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, inv_pow]
    rcases ha with ha | ha <;> simp [ha]

@[simp]
theorem mem_kSignSubgroup_iff {n k : ℕ} {u : (ZMod n)ˣ} :
    u ∈ kSignSubgroup n k ↔ u ^ k = 1 ∨ u ^ k = -1 := Iff.rfl

/-- The group homomorphism `φ : A_{n,k} →* ℤˣ` sending `u` to `u ^ k ∈ {1, -1}` (for `3 ≤ n`). -/
@[expose]
def kSignHom {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : kSignSubgroup n k →* ℤˣ where
  toFun u :=
    if u.1 ^ k = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have ha := a.2
    have hb := b.2
    have h1 : (1 : (ZMod n)ˣ) ≠ -1 := fun h ↦ zmod_one_ne_neg_one hn (congr_arg Units.val h)
    simp only [Subgroup.coe_mul, mul_pow]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · simp [ha, hb]
    · simp [ha, hb, h1.symm]
    · simp [ha, hb, h1.symm]
    · simp [ha, hb, h1.symm]

@[simp]
theorem kSignHom_apply_val {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (u : kSignSubgroup n k) :
    ((kSignHom hn k u : ℤˣ) : ℤ) = unitExpCongSym u.1 k := by
  have hu := u.2
  have h1 : (1 : (ZMod n)ˣ) ≠ -1 := fun h ↦ zmod_one_ne_neg_one hn (congr_arg Units.val h)
  dsimp [kSignHom]
  rw [unitExpCongSym_def]
  rcases hu with hu | hu
  · simp [hu]
  · simp [hu, h1.symm]

/-- `ker (kSignHom hn k)` consists of `u ∈ A_{n,k}` with `u ^ k = 1`. -/
theorem mem_ker_kSignHom_iff {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (u : kSignSubgroup n k) :
    u ∈ (kSignHom hn k).ker ↔ u.1 ^ k = 1 := by
  have hu := u.2
  have h1 : (1 : (ZMod n)ˣ) ≠ -1 := fun h ↦ zmod_one_ne_neg_one hn (congr_arg Units.val h)
  rw [MonoidHom.mem_ker]
  dsimp [kSignHom]
  rcases hu with hu | hu
  · simp [hu]
  · simp [hu, h1.symm]

/-- The image of `kSignHom hn k : A_{n,k} →* ℤˣ` is either `⊥` (`{1}`) or `⊤` (`{1, -1}`). -/
theorem range_kSignHom_eq_bot_or_top {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (kSignHom hn k).range = ⊥ ∨ (kSignHom hn k).range = ⊤ := by
  by_cases hneg : (-1 : ℤˣ) ∈ (kSignHom hn k).range
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    rcases Int.units_eq_one_or x with rfl | rfl
    · exact (kSignHom hn k).range.one_mem
    · exact hneg
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
    rcases Int.units_eq_one_or x with rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · exact False.elim (hneg hx)

/-- `unitExpCongSym` is multiplicative on `kSignSubgroup n k`. -/
theorem unitExpCongSym_mul_of_mem_kSignSubgroup {n : ℕ} (k : ℕ)
    {u v : (ZMod n)ˣ} (hu : u ∈ kSignSubgroup n k) (hv : v ∈ kSignSubgroup n k) :
    unitExpCongSym (u * v) k = unitExpCongSym u k * unitExpCongSym v k := by
  rcases hu with hu1 | huneg
  · simp [unitExpCongSym_def, mul_pow, hu1]
  · by_cases h1 : (1 : (ZMod n)ˣ) = -1
    · have hu1 : u ^ k = 1 := huneg.trans h1.symm
      have hv1 : v ^ k = 1 := by
        rcases hv with hv1 | hvneg
        · exact hv1
        · exact hvneg.trans h1.symm
      simp [unitExpCongSym_def, mul_pow, hu1, hv1]
    · have hu_sym : unitExpCongSym u k = -1 := by
        simp [unitExpCongSym_def, huneg, Ne.symm h1]
      rw [hu_sym, neg_one_mul]
      rcases hv with hv1 | hvneg
      · have hv_sym : unitExpCongSym v k = 1 := (unitExpCongSym_eq_one_iff v k).mpr hv1
        have hpow : (u * v) ^ k = -1 := by rw [mul_pow, huneg, hv1, mul_one]
        have huv_sym : unitExpCongSym (u * v) k = -1 := by
          simp [unitExpCongSym_def, hpow, Ne.symm h1]
        rw [hv_sym, huv_sym]
      · have hv_sym : unitExpCongSym v k = -1 := by
          simp [unitExpCongSym_def, hvneg, Ne.symm h1]
        have huv_sym : unitExpCongSym (u * v) k = 1 := by
          rw [unitExpCongSym_eq_one_iff, mul_pow, huneg, hvneg, neg_mul_neg, one_mul]
        rw [hv_sym, neg_neg, huv_sym]

/-- For pairwise coprime moduli `m i` (`i ∈ s`), `a ^ k ≡ 1 (mod ∏ i ∈ s, m i)` iff
`a ^ k ≡ 1 (mod m i)` for all `i ∈ s`. -/
theorem pow_modEq_one_iff_prod_coprime {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j)) (a : ℤ) (k : ℕ) :
    a ^ k ≡ 1 [ZMOD (∏ i ∈ s, m i)] ↔ ∀ i ∈ s, a ^ k ≡ 1 [ZMOD m i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert x s' hx ih =>
    have hcop_x : Nat.Coprime (m x) (∏ i ∈ s', m i) :=
      Nat.Coprime.prod_right fun i hi ↦ hcop (Finset.mem_insert_self x s')
        (Finset.mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi hx).symm
    have hcop_s' : (s' : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert x s'))
    rw [Finset.prod_insert hx, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop_x),
      ih hcop_s']
    simp

/-- For pairwise coprime moduli `m i` (`i ∈ s`), `a ^ k ≡ -1 (mod ∏ i ∈ s, m i)` iff
`a ^ k ≡ -1 (mod m i)` for all `i ∈ s`. -/
theorem pow_modEq_neg_one_iff_prod_coprime {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j)) (a : ℤ) (k : ℕ) :
    a ^ k ≡ -1 [ZMOD (∏ i ∈ s, m i)] ↔ ∀ i ∈ s, a ^ k ≡ -1 [ZMOD m i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert x s' hx ih =>
    have hcop_x : Nat.Coprime (m x) (∏ i ∈ s', m i) :=
      Nat.Coprime.prod_right fun i hi ↦ hcop (Finset.mem_insert_self x s')
        (Finset.mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi hx).symm
    have hcop_s' : (s' : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert x s'))
    rw [Finset.prod_insert hx, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop_x),
      ih hcop_s']
    simp

/-- Chinese Remainder Theorem decomposition: for pairwise coprime moduli `m i ≥ 3` (`i ∈ s`),
`(a / ∏ i ∈ s, m i)_k` equals `1` iff every factor symbol is `1`, `-1` iff every factor symbol
is `-1`, and `0` otherwise. -/
theorem expCongSym_prod_coprime {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (hm3 : ∀ i ∈ s, 3 ≤ m i) (a : ℤ) (k : ℕ) :
    expCongSym a (∏ i ∈ s, m i) k =
      if ∀ i ∈ s, expCongSym a (m i) k = 1 then 1
      else if ∀ i ∈ s, expCongSym a (m i) k = -1 then -1
      else 0 := by
  rw [expCongSym_def]
  have h1 : (a : ZMod (∏ i ∈ s, m i)) ^ k = 1 ↔ ∀ i ∈ s, expCongSym a (m i) k = 1 := by
    rw [← Int.cast_pow, ← Int.cast_one, ZMod.intCast_eq_intCast_iff, Nat.cast_prod,
      pow_modEq_one_iff_prod_coprime s m hcop]
    refine forall₂_congr fun i _ ↦ ?_
    rw [expCongSym_eq_one_iff_modEq]
  have hneg : (a : ZMod (∏ i ∈ s, m i)) ^ k = -1 ↔ ∀ i ∈ s, expCongSym a (m i) k = -1 := by
    rw [← Int.cast_pow, ← Int.cast_one, ← Int.cast_neg, ZMod.intCast_eq_intCast_iff, Nat.cast_prod,
      pow_modEq_neg_one_iff_prod_coprime s m hcop]
    refine forall₂_congr fun i hi ↦ ?_
    rw [expCongSym_eq_neg_one_iff_modEq a (hm3 i hi) k]
  simp only [h1, hneg]

end Papers.arxiv_2510_00017
