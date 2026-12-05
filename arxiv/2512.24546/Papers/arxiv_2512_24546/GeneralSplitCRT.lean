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

public import Mathlib.Data.ZMod.Units
public import Papers.arxiv_2512_24546.IsomorphismCriterion

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic and Generalized CRT Helpers for General Split Metacyclic Groups

This module provides modular arithmetic, $2$-adic unit power, semidirect-product powering, and
generalized Chinese Remainder Theorem helpers used in `GeneralSplitLocalEq.lean` and
`GeneralSplitIsomorphism.lean` to prove the repaired Fact 2.3 (`fac:split-meta-iso`) of Yuto
Nogata (`arXiv:2512.24546`) for arbitrary parameters $\alpha, \beta \ge 1$ under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2512_24546.splitMetacyclic_pow_nat_gsi`: explicit formula for powers
  `(⟨ofAdd x₀, ofAdd y₀⟩ : SplitMetacyclicGroup α β u hu) ^ t`.
* `Papers.arxiv_2512_24546.zmod_eq_of_mul_eq_of_sub_one_dvd_gsi`: unit-like cancellation
  modulo $\alpha$ from `u * x₀ = v * x₀` when `(d : ZMod α) ∣ u - 1, v - 1` and
  `Nat.Coprime x₀.val (α / d)`.
* `Papers.arxiv_2512_24546.two_pow_unit_pow_two_pow_sub_two`: $u^{2^{e-2}} = 1$ in
  $(\mathbb{Z}/2^e\mathbb{Z})^\times$ for $e \ge 3$.
* `Papers.arxiv_2512_24546.exists_modEq_finset_of_pairwise_gcd`: generalized Chinese Remainder
  Theorem over finite sets of moduli with pairwise gcd compatibility.
* `Papers.arxiv_2512_24546.units_eq_of_unitsMap_primeFactors_eq`: reconstructing unit equality in
  `(ZMod α)ˣ` from primary components at `p ∈ α.primeFactors`.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Arithmetic and CRT infrastructure supporting Section 2, Fact 2.3
    (`\label{fac:split-meta-iso}`, lines 389–400).

## Formalization Notes

None in this helper module; see `README.md#formalization-notes` for Fact 2.3.
-/

public section

namespace Papers.arxiv_2512_24546

/-! ### 1. Ring, Group-Power, and Modular Cancellation Helpers -/

/-- If `x ^ 2 = 0` in a commutative ring, then `(1 + x) ^ j = 1 + j * x`. -/
theorem one_add_pow_of_sq_eq_zero_gsi {R : Type*} [CommRing R] {x : R}
    (hx : x ^ 2 = 0) (j : ℕ) : (1 + x) ^ j = 1 + (j : R) * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    calc (1 + (j : R) * x) * (1 + x)
        = 1 + ((j : R) + 1) * x + (j : R) * x ^ 2 := by ring
      _ = 1 + ((j : R) + 1) * x := by rw [hx, mul_zero, add_zero]

/-- Rewrites an integer power `g ^ z` as a positive natural power `g ^ (z.natMod α + α)` when
`g ^ α = 1` and `NeZero α`. -/
theorem zpow_eq_pow_natMod_add_gsi {G : Type*} [Group G] {g : G} {α : ℕ} [NeZero α]
    (hg : g ^ α = 1) (z : ℤ) : g ^ z = g ^ (z.natMod α + α) := by
  rw [pow_add, hg, mul_one]
  conv_lhs =>
    rw [← Int.emod_add_mul_ediv z α, zpow_add, zpow_mul, zpow_natCast, hg, one_zpow, mul_one]
  have hnn : 0 ≤ z % (α : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr (NeZero.ne α))
  rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
  rfl

/-- Explicit natural power formula in `SplitMetacyclicGroup α β u hu`. -/
theorem splitMetacyclic_pow_nat_gsi {α β : ℕ} {u : (ZMod α)ˣ} (hu : u ^ β = 1)
    (x₀ : ZMod α) (y₀ : ZMod β) (t : ℕ) :
    let w : ZMod α := ((u ^ (ZMod.cast y₀ : ℤ) : (ZMod α)ˣ) : ZMod α)
    (⟨Multiplicative.ofAdd x₀, Multiplicative.ofAdd y₀⟩ :
        SplitMetacyclicGroup α β u hu) ^ t =
      ⟨Multiplicative.ofAdd ((∑ j ∈ Finset.range t, w ^ j) * x₀),
        Multiplicative.ofAdd ((t : ZMod β) * y₀)⟩ := by
  intro w
  induction t with
  | zero =>
    rw [pow_zero]
    apply SemidirectProduct.ext <;> simp
  | succ t ih =>
    rw [pow_succ, ih]
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd ((∑ j ∈ Finset.range t, w ^ j) * x₀) *
          SplitMetacyclicGroup.action α β u hu (Multiplicative.ofAdd ((t : ZMod β) * y₀))
            (Multiplicative.ofAdd x₀) =
        Multiplicative.ofAdd ((∑ j ∈ Finset.range (t + 1), w ^ j) * x₀)
      have hact :
          ((u ^ (ZMod.cast ((t : ZMod β) * y₀) : ℤ) : (ZMod α)ˣ) : ZMod α) = w ^ t := by
        obtain ⟨k₀, rfl⟩ := ZMod.intCast_surjective y₀
        have hmul : ((t : ZMod β) * (k₀ : ZMod β)) = (((t : ℤ) * k₀ : ℤ) : ZMod β) := by
          push_cast; rfl
        have hpow : u ^ (ZMod.cast (((t : ℤ) * k₀ : ℤ) : ZMod β) : ℤ) = u ^ ((t : ℤ) * k₀) := by
          have hdvd : (β : ℤ) ∣
              (ZMod.cast (((t : ℤ) * k₀ : ℤ) : ZMod β) : ℤ) - (t : ℤ) * k₀ := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [sub_self]
          obtain ⟨q, hq⟩ := hdvd
          have heq : (ZMod.cast (((t : ℤ) * k₀ : ℤ) : ZMod β) : ℤ) =
              (t : ℤ) * k₀ + (β : ℤ) * q := by linarith
          rw [heq, zpow_add, zpow_mul u (β : ℤ) q, zpow_natCast, hu, one_zpow, mul_one]
        have hk₀ : u ^ (ZMod.cast (k₀ : ZMod β) : ℤ) = u ^ k₀ := by
          have hdvd : (β : ℤ) ∣ (ZMod.cast (k₀ : ZMod β) : ℤ) - k₀ := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [sub_self]
          obtain ⟨q, hq⟩ := hdvd
          have heq : (ZMod.cast (k₀ : ZMod β) : ℤ) = k₀ + (β : ℤ) * q := by linarith
          rw [heq, zpow_add, zpow_mul u (β : ℤ) q, zpow_natCast, hu, one_zpow, mul_one]
        rw [hmul, hpow]
        dsimp only [w]
        rw [hk₀, mul_comm (t : ℤ) k₀, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [SplitMetacyclicGroup.action_ofAdd, hact, ← ofAdd_add, Finset.sum_range_succ, add_mul]
    · apply Multiplicative.toAdd.injective
      simp only [SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd, Nat.cast_add, Nat.cast_one]
      ring

/-- Cancellation of `x₀` in `u * x₀ = v * x₀` over `ZMod α` when `d ∣ u - 1, v - 1` and
`Nat.Coprime x₀.val (α / d)`. -/
theorem zmod_eq_of_mul_eq_of_sub_one_dvd_gsi {α d : ℕ} [NeZero α] (hd_α : d ∣ α)
    {x₀ u v : ZMod α} (hcop : Nat.Coprime x₀.val (α / d))
    (hmul : u * x₀ = v * x₀) (hdu : (d : ZMod α) ∣ u - 1) (hdv : (d : ZMod α) ∣ v - 1) :
    u = v := by
  have hα_pos : 0 < α := NeZero.pos α
  have hzero : (u - v) * x₀ = 0 := by linear_combination hmul
  have hdvd_mul : α ∣ (u - v).val * x₀.val := by
    have h1 : (((u - v).val * x₀.val : ℕ) : ZMod α) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hzero
    exact (ZMod.natCast_eq_zero_iff _ α).mp h1
  have hdvd_d : (d : ZMod α) ∣ u - v := by
    have heq : u - v = (u - 1) - (v - 1) := by ring
    rw [heq]
    exact dvd_sub hdu hdv
  obtain ⟨c, hc⟩ := hdvd_d
  have hdvd_d_val : d ∣ (u - v).val := by
    have h1 : (((d * c.val : ℕ) : ZMod α)) = u - v := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hc.symm
    by_cases hle : (u - v).val ≤ d * c.val
    · have hcast : (((d * c.val - (u - v).val : ℕ) : ZMod α)) = 0 := by
        rw [Nat.cast_sub hle, h1, ZMod.natCast_zmod_val, sub_self]
      have hα_dvd : α ∣ d * c.val - (u - v).val := (ZMod.natCast_eq_zero_iff _ α).mp hcast
      exact (Nat.dvd_sub_iff_right hle (dvd_mul_right d c.val)).mp (dvd_trans hd_α hα_dvd)
    · have hlt : d * c.val ≤ (u - v).val := by omega
      have hcast : ((((u - v).val - d * c.val : ℕ) : ZMod α)) = 0 := by
        rw [Nat.cast_sub hlt, h1, ZMod.natCast_zmod_val, sub_self]
      have hα_dvd : α ∣ (u - v).val - d * c.val := (ZMod.natCast_eq_zero_iff _ α).mp hcast
      have hd_sub : d ∣ (u - v).val - d * c.val := dvd_trans hd_α hα_dvd
      have hadd := dvd_add hd_sub (dvd_mul_right d c.val)
      rwa [Nat.sub_add_cancel hlt] at hadd
  have hdvd_α : α ∣ (u - v).val := by
    rcases eq_or_ne (u - v).val 0 with h0 | hne0
    · rw [h0]; exact dvd_zero α
    rw [← Nat.factorization_prime_le_iff_dvd (Nat.ne_of_gt hα_pos) hne0]
    intro p hp
    by_cases hp_αd : p ∣ α / d
    · have hpx : Nat.Coprime (p ^ α.factorization p) x₀.val :=
        (hp.coprime_iff_not_dvd.mpr fun hpx ↦
          hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpx hp_αd)).pow_left _
      have hp_α : p ^ α.factorization p ∣ α := Nat.ordProj_dvd α p
      have hp_uv : p ^ α.factorization p ∣ (u - v).val :=
        hpx.dvd_of_dvd_mul_right (dvd_trans hp_α hdvd_mul)
      exact (hp.pow_dvd_iff_le_factorization hne0).mp hp_uv
    · have hp_d : p ^ α.factorization p ∣ d := by
        have hp_α : p ^ α.factorization p ∣ d * (α / d) := by
          rw [Nat.mul_div_cancel' hd_α]; exact Nat.ordProj_dvd α p
        have hcop_p : Nat.Coprime (p ^ α.factorization p) (α / d) :=
          (hp.coprime_iff_not_dvd.mpr hp_αd).pow_left _
        exact hcop_p.dvd_of_dvd_mul_right hp_α
      exact (hp.pow_dvd_iff_le_factorization hne0).mp (dvd_trans hp_d hdvd_d_val)
  have hzero_uv : u - v = 0 := by
    rw [← ZMod.natCast_zmod_val (u - v)]
    exact (ZMod.natCast_eq_zero_iff _ α).mpr hdvd_α
  exact sub_eq_zero.mp hzero_uv

/-- Cancellation of a left factor `Q` inside `(Q * k).gcd P` when `Nat.Coprime P Q`. -/
theorem gcd_mul_left_cancel_of_coprime {P Q : ℕ} (hcop : Nat.Coprime P Q) (k : ℕ) :
    Nat.gcd (Q * k) P = Nat.gcd k P := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hcop_g : Nat.Coprime (Nat.gcd (Q * k) P) Q :=
      hcop.coprime_dvd_left (Nat.gcd_dvd_right (Q * k) P)
    exact hcop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_left (Q * k) P)
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left k P) Q) (Nat.gcd_dvd_right k P)

/-! ### 2. $2$-Adic Power Lifting Helpers -/

/-- In `ZMod (2 ^ m)`, `2 ^ (r + 2) ∣ (1 + 2 * qb) ^ (2 ^ r) - 1` for `r ≥ 1`. -/
theorem zmod_two_pow_one_add_two_mul_pow_two_pow_gsi {m r : ℕ} (hr : 1 ≤ r) (qb : ℕ) :
    ((2 ^ (r + 2) : ℕ) : ZMod (2 ^ m)) ∣
      ((1 + 2 * (qb : ZMod (2 ^ m))) ^ (2 ^ r) - 1) := by
  induction r, hr using Nat.le_induction with
  | base =>
    have heven : 2 ∣ qb * (qb + 1) := by
      rcases Nat.even_or_odd qb with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (2 * k + 1), by rw [hk]; ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by rw [hk]; ring⟩
    obtain ⟨tq, htq⟩ := heven
    refine ⟨(tq : ZMod (2 ^ m)), ?_⟩
    have hcast : ((2 ^ (1 + 2) * tq : ℕ) : ZMod (2 ^ m)) =
        (4 : ZMod (2 ^ m)) * ((qb : ZMod (2 ^ m)) * ((qb : ZMod (2 ^ m)) + 1)) := by
      have hnat : 2 ^ (1 + 2) * tq = 4 * (qb * (qb + 1)) := by rw [htq]; ring
      rw [hnat]; push_cast; ring
    rw [← Nat.cast_mul, hcast]
    norm_num
    ring
  | succ r hr ih =>
    obtain ⟨k, hk⟩ := ih
    have hsplit : 2 ^ (2 * r + 4) = 2 ^ (r + 1 + 2) * 2 ^ (r + 1) := by
      rw [← pow_add]; congr 1; omega
    refine ⟨k + ((2 ^ (r + 1) : ℕ) : ZMod (2 ^ m)) * k ^ 2, ?_⟩
    have hpow_r : (1 + 2 * (qb : ZMod (2 ^ m))) ^ (2 ^ r) =
        1 + ((2 ^ (r + 2) : ℕ) : ZMod (2 ^ m)) * k := by linear_combination hk
    have h1 : ((2 ^ (r + 1 + 2) : ℕ) : ZMod (2 ^ m)) * k =
        2 * (((2 ^ (r + 2) : ℕ) : ZMod (2 ^ m)) * k) := by
      have hp : 2 ^ (r + 1 + 2) = 2 * 2 ^ (r + 2) := by
        rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ']
      rw [hp, Nat.cast_mul]; push_cast; ring
    have h2 : ((2 ^ (r + 1 + 2) : ℕ) : ZMod (2 ^ m)) *
        (((2 ^ (r + 1) : ℕ) : ZMod (2 ^ m)) * k ^ 2) =
        (((2 ^ (r + 2) : ℕ) : ZMod (2 ^ m)) * k) ^ 2 := by
      rw [← mul_assoc, ← Nat.cast_mul, ← hsplit,
        show 2 * r + 4 = (r + 2) * 2 by omega, pow_mul, Nat.cast_pow]
      ring
    conv_lhs => rw [pow_succ, pow_mul, hpow_r]
    rw [mul_add, h1, h2]
    ring

/-- Binomial expansion remainder bound for `(1 + qb * 2 ^ c) ^ (2 ^ r)` in `ZMod (2 ^ m)`. -/
theorem zmod_two_pow_one_add_mul_pow_two_pow_gsi {m c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r)
    (qb : ℕ) : ∃ y : ZMod (2 ^ m),
      ((1 + (qb : ZMod (2 ^ m)) * (2 ^ c : ZMod (2 ^ m))) ^ (2 ^ r)) =
        1 + (2 ^ r : ZMod (2 ^ m)) * ((qb : ZMod (2 ^ m)) * (2 ^ c : ZMod (2 ^ m))) + y ∧
        ((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) ∣ y := by
  set x : ZMod (2 ^ m) := (qb : ZMod (2 ^ m)) * (2 ^ c : ZMod (2 ^ m))
  have hx_div : ((2 ^ c : ℕ) : ZMod (2 ^ m)) ∣ x := ⟨(qb : ZMod (2 ^ m)), by
    dsimp only [x]; push_cast; ring⟩
  obtain ⟨kx, hkx⟩ := hx_div
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨x ^ 2, ?_, ?_⟩
    · rw [pow_one, pow_two]; ring
    · rw [hkx]
      refine ⟨kx ^ 2, ?_⟩
      have hpow : 2 ^ (2 * c + 1 - 1) = (2 ^ c) ^ 2 := by
        rw [show 2 * c + 1 - 1 = c * 2 by omega, pow_mul]
      rw [hpow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← pow_mul]; ring
  | succ r hr ih =>
    obtain ⟨y, hy_eq, ⟨ky, rfl⟩⟩ := ih
    refine ⟨(2 ^ (2 * r) : ZMod (2 ^ m)) * x ^ 2 +
        2 * (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) +
        (2 ^ (r + 1) : ZMod (2 ^ m)) * x *
          (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) +
        (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) ^ 2, ?_, ?_⟩
    · rw [pow_succ _ r, pow_mul, hy_eq]
      have h2r : (2 : ZMod (2 ^ m)) * (2 ^ r : ZMod (2 ^ m)) =
          (2 ^ (r + 1) : ZMod (2 ^ m)) := by rw [pow_succ']
      calc (1 + (2 ^ r : ZMod (2 ^ m)) * x +
              ((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) ^ 2
          = 1 + ((2 : ZMod (2 ^ m)) * (2 ^ r : ZMod (2 ^ m))) * x +
              ((2 ^ r : ZMod (2 ^ m)) ^ 2 * x ^ 2 +
                2 * (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) +
                ((2 : ZMod (2 ^ m)) * (2 ^ r : ZMod (2 ^ m))) * x *
                  (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) +
                (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) ^ 2) := by ring
        _ = _ := by rw [h2r, ← pow_mul, mul_comm r 2]
    · have hd1 : ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) ∣
          (2 ^ (2 * r) : ZMod (2 ^ m)) * x ^ 2 := by
        rw [hkx]
        have hsplit : 2 ^ (2 * c + 2 * r) = 2 ^ (2 * c + (r + 1) - 1) * 2 ^ r := by
          rw [← pow_add]; congr 1; omega
        refine ⟨((2 ^ r : ℕ) : ZMod (2 ^ m)) * kx ^ 2, ?_⟩
        have hcast : ((2 ^ (2 * c + 2 * r) : ℕ) : ZMod (2 ^ m)) =
            ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) *
              ((2 ^ r : ℕ) : ZMod (2 ^ m)) := by rw [← Nat.cast_mul, hsplit]
        calc (2 ^ (2 * r) : ZMod (2 ^ m)) * (((2 ^ c : ℕ) : ZMod (2 ^ m)) * kx) ^ 2
            = ((2 ^ (2 * c + 2 * r) : ℕ) : ZMod (2 ^ m)) * kx ^ 2 := by
                push_cast; rw [pow_add]; ring
          _ = ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) *
                (((2 ^ r : ℕ) : ZMod (2 ^ m)) * kx ^ 2) := by rw [hcast]; ring
      have hd2 : ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) ∣
          2 * (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) := by
        refine ⟨ky, ?_⟩
        have hpow : 2 ^ (2 * c + (r + 1) - 1) = 2 * 2 ^ (2 * c + r - 1) := by
          rw [show 2 * c + (r + 1) - 1 = (2 * c + r - 1) + 1 by omega, pow_succ']
        rw [hpow, Nat.cast_mul]; push_cast; ring
      have hd3 : ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) ∣
          (2 ^ (r + 1) : ZMod (2 ^ m)) * x *
            (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) := by
        obtain ⟨k3, hk3⟩ := hd2
        refine ⟨(2 ^ r : ZMod (2 ^ m)) * x * k3, ?_⟩
        have hpow : (2 ^ (r + 1) : ZMod (2 ^ m)) =
            (2 ^ r : ZMod (2 ^ m)) * (2 : ZMod (2 ^ m)) := by rw [pow_succ]
        calc (2 ^ (r + 1) : ZMod (2 ^ m)) * x *
                (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky)
            = (2 ^ r : ZMod (2 ^ m)) * x *
                (2 * (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky)) := by rw [hpow]; ring
          _ = ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) *
                ((2 ^ r : ZMod (2 ^ m)) * x * k3) := by rw [hk3]; ring
      have hd4 : ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) ∣
          (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) ^ 2 := by
        have hsplit : 2 ^ (2 * (2 * c + r - 1)) =
            2 ^ (2 * c + (r + 1) - 1) * 2 ^ (2 * c + r - 2) := by
          rw [← pow_add]; congr 1; omega
        refine ⟨((2 ^ (2 * c + r - 2) : ℕ) : ZMod (2 ^ m)) * ky ^ 2, ?_⟩
        have hcast : ((2 ^ (2 * (2 * c + r - 1)) : ℕ) : ZMod (2 ^ m)) =
            ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) *
              ((2 ^ (2 * c + r - 2) : ℕ) : ZMod (2 ^ m)) := by rw [← Nat.cast_mul, hsplit]
        calc (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) ^ 2
            = ((2 ^ (2 * (2 * c + r - 1)) : ℕ) : ZMod (2 ^ m)) * ky ^ 2 := by
                rw [mul_pow, ← Nat.cast_pow, ← pow_mul, mul_comm (2 * c + r - 1) 2]
          _ = ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) *
                (((2 ^ (2 * c + r - 2) : ℕ) : ZMod (2 ^ m)) * ky ^ 2) := by rw [hcast]; ring
      exact dvd_add (dvd_add (dvd_add hd1 hd2) hd3) hd4

/-- Every unit `u : (ZMod (2 ^ e))ˣ` satisfies `u ^ (2 ^ (e - 2)) = 1` when `e ≥ 3`. -/
theorem two_pow_unit_pow_two_pow_sub_two {e : ℕ} (he : 3 ≤ e) (u : (ZMod (2 ^ e))ˣ) :
    u ^ (2 ^ (e - 2)) = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  have hu_odd : (u : ZMod (2 ^ e)).val % 2 = 1 := by
    have hcop : Nat.Coprime (u : ZMod (2 ^ e)).val (2 ^ e) := ZMod.val_coe_unit_coprime u
    have hnot2 : ¬ 2 ∣ (u : ZMod (2 ^ e)).val := fun h2 ↦
      (by decide : ¬ 2 ∣ 1) (hcop ▸ Nat.dvd_gcd h2 (dvd_pow_self 2 (by omega)))
    omega
  let t : ℕ := (u : ZMod (2 ^ e)).val / 2
  have hval_eq : (u : ZMod (2 ^ e)).val = 2 * t + 1 := by omega
  have h8 : 8 ∣ (2 * t + 1) ^ 2 - 1 := by
    have hmul : 2 ∣ t * (t + 1) := by
      rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (2 * k + 1), by rw [hk]; ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by rw [hk]; ring⟩
    obtain ⟨q, hq⟩ := hmul
    refine ⟨q, ?_⟩
    have h1 : (2 * t + 1) ^ 2 = 1 + 4 * (t * (t + 1)) := by ring
    omega
  have hsq : ∀ {r y : ℕ}, 1 ≤ r → 1 ≤ y → 2 ^ r ∣ y - 1 → 2 ^ (r + 1) ∣ y ^ 2 - 1 := by
    intro r y hr hy1 hy
    obtain ⟨c, hc⟩ := hy
    have hy_eq : y = 1 + 2 ^ r * c := by omega
    refine ⟨c + 2 ^ (r - 1) * c ^ 2, ?_⟩
    have h1le : 1 ≤ (1 + 2 ^ r * c) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    rw [hy_eq]
    zify [h1le]
    have hpow2 : (2 : ℤ) ^ (2 * r) = (2 : ℤ) ^ (r + 1) * (2 : ℤ) ^ (r - 1) := by
      rw [← pow_add]; congr 1; omega
    calc ((1 + (2 ^ r * c : ℕ) : ℕ) : ℤ) ^ 2 - 1
        = 2 * (2 : ℤ) ^ r * (c : ℤ) + (2 : ℤ) ^ (2 * r) * (c : ℤ) ^ 2 := by
            push_cast; rw [mul_comm 2 r, pow_mul]; ring
      _ = (2 : ℤ) ^ (r + 1) * ((c : ℤ) + (2 : ℤ) ^ (r - 1) * (c : ℤ) ^ 2) := by
            rw [pow_succ', hpow2]; ring
      _ = ((2 ^ (r + 1) * (c + 2 ^ (r - 1) * c ^ 2) : ℕ) : ℤ) := by push_cast; ring
  have hpow : ∀ k : ℕ, 2 ^ (3 + k) ∣ ((2 * t + 1) ^ 2) ^ (2 ^ k) - 1 := by
    intro k
    induction k with
    | zero => simpa using h8
    | succ k ih =>
      have h1le : 1 ≤ ((2 * t + 1) ^ 2) ^ (2 ^ k) :=
        Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
      rw [show (2 ^ (k + 1) : ℕ) = 2 ^ k * 2 from pow_succ 2 k, pow_mul, ← add_assoc]
      exact hsq (by omega) h1le ih
  have hdvd : 2 ^ e ∣ (u : ZMod (2 ^ e)).val ^ (2 ^ (e - 2)) - 1 := by
    have h1 := hpow (e - 3)
    rw [show 3 + (e - 3) = e by omega, ← pow_mul, ← pow_succ',
      show e - 3 + 1 = e - 2 by omega, ← hval_eq] at h1
    exact h1
  have h1le : 1 ≤ (u : ZMod (2 ^ e)).val ^ (2 ^ (e - 2)) := by
    refine Nat.one_le_pow _ _ ?_
    omega
  have hmod : (u : ZMod (2 ^ e)).val ^ (2 ^ (e - 2)) ≡ 1 [MOD 2 ^ e] :=
    ((Nat.modEq_iff_dvd' h1le).mpr hdvd).symm
  have hcast := (ZMod.natCast_eq_natCast_iff _ 1 (2 ^ e)).mpr hmod
  simpa [ZMod.natCast_zmod_val] using hcast

/-! ### 3. Generalized Finite-Set Chinese Remainder Theorem -/

private lemma finset_lcm_pos {s : Finset ℕ} {m : ℕ → ℕ} (hm : ∀ q ∈ s, 0 < m q) :
    0 < s.lcm m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t _ iht =>
    rw [Finset.lcm_insert]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero
      (Nat.ne_of_gt (hm b (Finset.mem_insert_self b t)))
      (Nat.ne_of_gt (iht fun q hq ↦ hm q (Finset.mem_insert_of_mem hq))))

/-- If a prime power `p ^ k` divides `s.lcm m`, then it divides `m q` for some `q ∈ s`. -/
theorem nat_prime_pow_dvd_finset_lcm {s : Finset ℕ} (m : ℕ → ℕ)
    (hm : ∀ q ∈ s, 0 < m q) {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hdvd : p ^ k ∣ s.lcm m) : ∃ q ∈ s, p ^ k ∣ m q := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    exact False.elim (hp.not_dvd_one (dvd_trans (dvd_pow_self p hk.ne') hdvd))
  | insert a s ha ih =>
    have hm_s : ∀ q ∈ s, 0 < m q := fun q hq ↦ hm q (Finset.mem_insert_of_mem hq)
    have hL_pos : 0 < s.lcm m := finset_lcm_pos hm_s
    have hma_pos : 0 < m a := hm a (Finset.mem_insert_self a s)
    rw [Finset.lcm_insert] at hdvd
    have hle : k ≤ ((m a).lcm (s.lcm m)).factorization p :=
      (hp.pow_dvd_iff_le_factorization
        (Nat.lcm_ne_zero hma_pos.ne' hL_pos.ne')).mp hdvd
    rw [Nat.factorization_lcm hma_pos.ne' hL_pos.ne', Finsupp.sup_apply] at hle
    rcases le_max_iff.mp hle with hle_a | hle_s
    · exact ⟨a, Finset.mem_insert_self a s,
        (hp.pow_dvd_iff_le_factorization hma_pos.ne').mpr hle_a⟩
    · obtain ⟨q, hq, hqdvd⟩ := ih hm_s ((hp.pow_dvd_iff_le_factorization hL_pos.ne').mpr hle_s)
      exact ⟨q, Finset.mem_insert_of_mem hq, hqdvd⟩

/-- Generalized Chinese Remainder Theorem over a finite set `S` of positive moduli `m q`. -/
theorem exists_modEq_finset_of_pairwise_gcd {S : Finset ℕ} (v m : ℕ → ℕ)
    (hm : ∀ q ∈ S, 0 < m q)
    (hcompat : ∀ p ∈ S, ∀ q ∈ S, v p ≡ v q [MOD Nat.gcd (m p) (m q)]) :
    ∃ V : ℕ, ∀ q ∈ S, V ≡ v q [MOD m q] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    have hms : ∀ q ∈ s, 0 < m q := fun q hq ↦ hm q (Finset.mem_insert_of_mem hq)
    have hcompats : ∀ p ∈ s, ∀ q ∈ s, v p ≡ v q [MOD Nat.gcd (m p) (m q)] := fun p hp q hq ↦
      hcompat p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq)
    obtain ⟨V₀, hV₀⟩ := ih hms hcompats
    let L : ℕ := s.lcm m
    have hL_pos : 0 < L := finset_lcm_pos hms
    have hma_pos : 0 < m a := hm a (Finset.mem_insert_self a s)
    let G : ℕ := Nat.gcd L (m a)
    have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left (m a) hL_pos
    have hcompat_L : V₀ ≡ v a [MOD G] := by
      let d : ℕ := Int.natAbs ((V₀ : ℤ) - (v a : ℤ))
      have hd_iff : ∀ M : ℕ, V₀ ≡ v a [MOD M] ↔ M ∣ d := fun M ↦ by
        rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, ← Int.ofNat_dvd_left]
        exact dvd_sub_comm
      rw [hd_iff G]
      rcases eq_or_ne d 0 with hd0 | hd0
      · rw [hd0]; exact dvd_zero G
      rw [← Nat.factorization_prime_le_iff_dvd hG_pos.ne' hd0]
      intro r hr
      by_cases hr0 : G.factorization r = 0
      · rw [hr0]; exact Nat.zero_le _
      have hr_pow_G : r ^ G.factorization r ∣ G := Nat.ordProj_dvd G r
      have hr_pow_L : r ^ G.factorization r ∣ L := dvd_trans hr_pow_G (Nat.gcd_dvd_left L (m a))
      have hr_pow_a : r ^ G.factorization r ∣ m a := dvd_trans hr_pow_G (Nat.gcd_dvd_right L (m a))
      obtain ⟨q, hq_mem, hr_pow_q⟩ :=
        nat_prime_pow_dvd_finset_lcm m hms hr (Nat.pos_of_ne_zero hr0) hr_pow_L
      have h_mod_q : V₀ ≡ v q [MOD r ^ G.factorization r] := (hV₀ q hq_mem).of_dvd hr_pow_q
      have h_mod_qa : v q ≡ v a [MOD r ^ G.factorization r] :=
        (hcompat q (Finset.mem_insert_of_mem hq_mem) a (Finset.mem_insert_self a s)).of_dvd
          (Nat.dvd_gcd hr_pow_q hr_pow_a)
      have hr_dvd_d : r ^ G.factorization r ∣ d := (hd_iff _).mp (h_mod_q.trans h_mod_qa)
      exact (hr.pow_dvd_iff_le_factorization hd0).mp hr_dvd_d
    obtain ⟨V, hVL, hVa⟩ := Nat.chineseRemainder' hcompat_L
    refine ⟨V, fun q hq ↦ ?_⟩
    rw [Finset.mem_insert] at hq
    rcases hq with rfl | hqs
    · exact hVa
    · exact (hVL.of_dvd (Finset.dvd_lcm hqs)).trans (hV₀ q hqs)

/-- Unit equality in `(ZMod α)ˣ` reduces to primary components at `p ∈ α.primeFactors`. -/
theorem units_eq_of_unitsMap_primeFactors_eq {α : ℕ} (hα : 1 ≤ α) {u₁ u₂ : (ZMod α)ˣ}
    (h : ∀ p ∈ α.primeFactors,
      ZMod.unitsMap (Nat.ordProj_dvd α p) u₁ = ZMod.unitsMap (Nat.ordProj_dvd α p) u₂) :
    u₁ = u₂ := by
  have : NeZero α := ⟨by omega⟩
  apply Units.ext
  let d : ℕ := Int.natAbs (((u₁ : ZMod α).val : ℤ) - ((u₂ : ZMod α).val : ℤ))
  have hd_dvd : α ∣ d := by
    rcases eq_or_ne d 0 with hd0 | hd0
    · rw [hd0]; exact dvd_zero α
    rw [← Nat.factorization_prime_le_iff_dvd (by omega : α ≠ 0) hd0]
    intro p hp
    by_cases hp_dvd : p ∣ α
    · have hp_mem : p ∈ α.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩
      have hmap := congrArg Units.val (h p hp_mem)
      rw [ZMod.unitsMap_val, ZMod.unitsMap_val] at hmap
      have hp_mod : (u₁ : ZMod α).val ≡ (u₂ : ZMod α).val [MOD p ^ α.factorization p] := by
        refine (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_
        have hval₁ : ZMod.castHom (Nat.ordProj_dvd α p) (ZMod (p ^ α.factorization p))
            (u₁ : ZMod α) = ((u₁ : ZMod α).val : ZMod (p ^ α.factorization p)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (u₁ : ZMod α), map_natCast]
        have hval₂ : ZMod.castHom (Nat.ordProj_dvd α p) (ZMod (p ^ α.factorization p))
            (u₂ : ZMod α) = ((u₂ : ZMod α).val : ZMod (p ^ α.factorization p)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (u₂ : ZMod α), map_natCast]
        change
            ZMod.castHom (Nat.ordProj_dvd α p) (ZMod (p ^ α.factorization p)) (u₁ : ZMod α) =
          ZMod.castHom (Nat.ordProj_dvd α p) (ZMod (p ^ α.factorization p)) (u₂ : ZMod α)
            at hmap
        rwa [hval₁, hval₂] at hmap
      have hp_int : ((u₁ : ZMod α).val : ℤ) ≡ ((u₂ : ZMod α).val : ℤ)
          [ZMOD ((p ^ α.factorization p : ℕ) : ℤ)] := Int.natCast_modEq_iff.mpr hp_mod
      have hp_dvd_d : p ^ α.factorization p ∣ d :=
        Int.ofNat_dvd_left.mp (Int.modEq_iff_dvd.mp hp_int.symm)
      exact (hp.pow_dvd_iff_le_factorization hd0).mp hp_dvd_d
    · rw [Nat.factorization_eq_zero_of_not_dvd hp_dvd]
      exact Nat.zero_le _
  have hd_int : (α : ℤ) ∣ ((u₁ : ZMod α).val : ℤ) - ((u₂ : ZMod α).val : ℤ) :=
    Int.ofNat_dvd_left.mpr hd_dvd
  have hmod_α : (u₁ : ZMod α).val ≡ (u₂ : ZMod α).val [MOD α] :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hd_int))
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ α).mpr hmod_α
  simpa [ZMod.natCast_zmod_val] using hcast

end Papers.arxiv_2512_24546
