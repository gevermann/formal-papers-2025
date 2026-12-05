module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Int
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quasi-Burnside and Quasi-Honda Groups: Core Definitions

This module formalizes the core definitions and Section 1 results of Daan Heus, *"Powers of
commutators in infinite groups"* (`arXiv:2505.06130v1`), including the Honda, quasi-Honda, and
quasi-Burnside properties, their parametrized forms, infinite-order specializations, and the
torsion equivalence between quasi-Honda and Honda groups.

## Main declarations

* `Papers.«arxiv-2505.06130».exists_pos_modEq_not_dvd`: prime-avoiding modular lifts for coprime
  integers.
* `Papers.«arxiv-2505.06130».IsHonda`, `Papers.«arxiv-2505.06130».IsQuasiHonda`,
  `Papers.«arxiv-2505.06130».IsQuasiBurnside`: Honda, quasi-Honda, and quasi-Burnside properties,
  congruence transfers, and explicit `r = ±1` identities.
* `Papers.«arxiv-2505.06130».pow_zmod_val_eq_of_pow_eq_one`,
  `Papers.«arxiv-2505.06130».IsParamsQuasiBurnside`,
  `Papers.«arxiv-2505.06130».IsParamsQuasiHonda`: parametrized quasi-Burnside and quasi-Honda
  properties and isomorphism transfers.
* `Papers.«arxiv-2505.06130».exists_commutatorElement_eq_of_orderOf_eq_zero`,
  `Papers.«arxiv-2505.06130».exists_mul_eq_isConj_of_orderOf_eq_zero`,
  `Papers.«arxiv-2505.06130».isQuasiBurnside_iff_forall_isParamsQuasiBurnside`,
  `Papers.«arxiv-2505.06130».isQuasiHonda_iff_forall_isParamsQuasiHonda`,
  `Papers.«arxiv-2505.06130».isHonda_of_isQuasiHonda_of_isOfFinOrder`: infinite-order
  specializations, equivalence with parametrized definitions, and torsion quasi-Honda implies
  Honda.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06130v1`):
* Section 1 (`main.tex:63-94`): `IsHonda`, `IsQuasiHonda`, `IsQuasiBurnside`,
  `commutatorElement_inv_mul_eq_inv`, `mul_conj_inv_eq_inv`, `pow_zmod_val_eq_of_pow_eq_one`,
  `IsParamsQuasiBurnside`, `IsParamsQuasiHonda`,
  `isQuasiBurnside_iff_forall_isParamsQuasiBurnside`,
  `isQuasiHonda_iff_forall_isParamsQuasiHonda`.
* `\label{Proposition: x or z infinite order quasi-Honda}`:
  `exists_commutatorElement_eq_of_orderOf_eq_zero`.
* `\label{Proposition: x or y or z infinite order quasi-Brunside}`:
  `exists_mul_eq_isConj_of_orderOf_eq_zero`.
* `\label{Lemma: 5}`, `\label{Proposition: torsion}`: `exists_pos_modEq_not_dvd`,
  `isHonda_of_isQuasiHonda_of_isOfFinOrder`.
-/

public section

namespace Papers.arxiv_2505_06130

universe u v

open scoped commutatorElement

private lemma prime_not_dvd_finset_prod {p : ℕ} (hp : p.Prime) {T : Finset ℕ}
    (hT : ∀ b ∈ T, b.Prime) (hpT : p ∉ T) : ¬ (p : ℤ) ∣ ∏ b ∈ T, (b : ℤ) := by
  classical
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  induction T using Finset.induction_on with
  | empty => simpa using hpZ.not_dvd_one
  | @insert b T hbT ih =>
    rw [Finset.prod_insert hbT]
    intro hdvd
    rcases hpZ.dvd_or_dvd hdvd with hpb | hpprod
    · have hb_prime := hT b (Finset.mem_insert_self b T)
      have heq := (Nat.prime_dvd_prime_iff_eq hp hb_prime).mp (Int.natCast_dvd_natCast.mp hpb)
      exact hpT (heq ▸ Finset.mem_insert_self b T)
    · exact ih (fun c hc ↦ hT c (Finset.mem_insert_of_mem hc))
        (fun h ↦ hpT (Finset.mem_insert_of_mem h)) hpprod

/-- Given coprime integers `r` and `n` with `n ≠ 0` and a finite set `S` of primes, there exists
a positive integer `r'` congruent to `r` modulo `n` that is not divisible by any prime in `S`. -/
theorem exists_pos_modEq_not_dvd (r n : ℤ) (hcop : IsCoprime r n) (hn : n ≠ 0)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ r' : ℤ, 0 < r' ∧ r' ≡ r [ZMOD n] ∧ ∀ p ∈ S, ¬ (p : ℤ) ∣ r' := by
  classical
  let T : Finset ℕ := S.filter fun p ↦ ¬ (p : ℤ) ∣ r
  let q : ℤ := ∏ p ∈ T, (p : ℤ)
  let Q : ℤ := ∏ p ∈ S, (p : ℤ)
  have hq_pos : 0 < q :=
    Finset.prod_pos fun p hp ↦ Int.natCast_pos.mpr (hS p (Finset.mem_filter.mp hp).1).pos
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp ↦ Int.natCast_pos.mpr (hS p hp).pos
  let s : ℤ := if 0 < n then 1 else -1
  have hs_abs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hns : n * s = (n.natAbs : ℤ) := by
    dsimp [s]; split_ifs with h
    · rw [mul_one, Int.natAbs_of_nonneg h.le]
    · rw [mul_neg, mul_one, Int.ofNat_natAbs_of_nonpos (le_of_not_gt h)]
  let k : ℤ := s * (1 + (r.natAbs : ℤ) * Q)
  refine ⟨r + n * q * k, ?_, Int.modEq_iff_dvd.mpr ⟨-(q * k), by ring⟩, ?_⟩
  · have h1 : (r.natAbs : ℤ) + 1 ≤ 1 + (r.natAbs : ℤ) * Q := by
      have : (r.natAbs : ℤ) ≤ (r.natAbs : ℤ) * Q :=
        le_mul_of_one_le_right (Int.natCast_nonneg _) hQ_pos
      linarith
    have h2 : (1 : ℤ) ≤ (n.natAbs : ℤ) * q :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Int.natAbs_pos.mpr hn) hq_pos
    have hmul : n * q * k = (n.natAbs : ℤ) * q * (1 + (r.natAbs : ℤ) * Q) := by
      dsimp [k]; rw [show n * q * (s * (1 + (r.natAbs : ℤ) * Q)) =
        (n * s) * q * (1 + (r.natAbs : ℤ) * Q) by ring, hns]
    have hk_pos : (r.natAbs : ℤ) + 1 ≤ n * q * k := by
      rw [hmul]
      calc (r.natAbs : ℤ) + 1 ≤ 1 * (1 + (r.natAbs : ℤ) * Q) := by linarith
        _ ≤ (n.natAbs : ℤ) * q * (1 + (r.natAbs : ℤ) * Q) := by gcongr
    linarith [neg_le_abs r, Int.abs_eq_natAbs r]
  · intro p hp hdiv
    have hp_prime : p.Prime := hS p hp
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    by_cases hpr : (p : ℤ) ∣ r
    · have hp_not_n : ¬ (p : ℤ) ∣ n :=
        fun hpn ↦ hpZ.not_dvd_one (hcop.isUnit_of_dvd' hpr hpn).dvd
      have hp_not_q : ¬ (p : ℤ) ∣ q := prime_not_dvd_finset_prod hp_prime
        (fun b hb ↦ hS b (Finset.mem_filter.mp hb).1) (by simp [T, hpr])
      have hp_not_k : ¬ (p : ℤ) ∣ k := by
        intro hpk
        have hpQ : (p : ℤ) ∣ Q := Finset.dvd_prod_of_mem _ hp
        have hps : (p : ℤ) ∣ s := by
          rw [show s = k - s * (r.natAbs : ℤ) * Q by dsimp [k]; ring]
          exact dvd_sub hpk (Int.dvd_mul_of_dvd_right hpQ)
        rcases hs_abs with hs1 | hs1 <;> rw [hs1] at hps
        · exact hpZ.not_dvd_one hps
        · exact hpZ.not_dvd_one (Int.dvd_neg.mp hps)
      rcases hpZ.dvd_or_dvd ((Int.dvd_add_right hpr).mp hdiv) with hnq | hk'
      · rcases hpZ.dvd_or_dvd hnq with hn' | hq'
        · exact hp_not_n hn'
        · exact hp_not_q hq'
      · exact hp_not_k hk'
    · have hpq : (p : ℤ) ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpr⟩)
      exact hpr ((Int.dvd_add_left
        (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hpq))).mp hdiv)

/-! ### Honda, Quasi-Honda, and Quasi-Burnside Groups -/

/-- A group `G` is **Honda** if every generator `z ^ r` of a cyclic subgroup generated by a
commutator `z = ⁅x, u⁆` is itself a commutator `⁅v, w⁆`. -/
@[expose] def IsHonda (G : Type u) [Group G] : Prop :=
  ∀ (r : ℤ) (x u z : G), ⁅x, u⁆ = z → Subgroup.zpowers z = Subgroup.zpowers (z ^ r) →
    ∃ v w : G, ⁅v, w⁆ = z ^ r

/-- Unfolding lemma for `IsHonda`. -/
theorem isHonda_def (G : Type u) [Group G] : IsHonda G ↔
    ∀ (r : ℤ) (x u z : G), ⁅x, u⁆ = z → Subgroup.zpowers z = Subgroup.zpowers (z ^ r) →
      ∃ v w : G, ⁅v, w⁆ = z ^ r := Iff.rfl

/-- A group `G` is **quasi-Honda** if whenever `⁅x, u⁆ = z`, `⟨x⟩ = ⟨x ^ r⟩`, and
`⟨z⟩ = ⟨z ^ r⟩`, there exists `w ∈ G` such that `⁅x ^ r, w⁆` is conjugate to `z ^ r`. -/
@[expose] def IsQuasiHonda (G : Type u) [Group G] : Prop :=
  ∀ (r : ℤ) (x u z : G), ⁅x, u⁆ = z → Subgroup.zpowers x = Subgroup.zpowers (x ^ r) →
    Subgroup.zpowers z = Subgroup.zpowers (z ^ r) → ∃ w : G, IsConj ⁅x ^ r, w⁆ (z ^ r)

/-- Unfolding lemma for `IsQuasiHonda`. -/
theorem isQuasiHonda_def (G : Type u) [Group G] : IsQuasiHonda G ↔
    ∀ (r : ℤ) (x u z : G), ⁅x, u⁆ = z → Subgroup.zpowers x = Subgroup.zpowers (x ^ r) →
      Subgroup.zpowers z = Subgroup.zpowers (z ^ r) → ∃ w : G, IsConj ⁅x ^ r, w⁆ (z ^ r) :=
  Iff.rfl

/-- A group `G` is **quasi-Burnside** if whenever `x * y = z`, `⟨x⟩ = ⟨x ^ r⟩`, `⟨y⟩ = ⟨y ^ r⟩`,
and `⟨z⟩ = ⟨z ^ r⟩`, there exist `x', y', z' ∈ G` with `x' * y' = z'` conjugate respectively to
`x ^ r`, `y ^ r`, and `z ^ r`. -/
@[expose] def IsQuasiBurnside (G : Type u) [Group G] : Prop :=
  ∀ (r : ℤ) (x y z : G), x * y = z → Subgroup.zpowers x = Subgroup.zpowers (x ^ r) →
    Subgroup.zpowers y = Subgroup.zpowers (y ^ r) →
    Subgroup.zpowers z = Subgroup.zpowers (z ^ r) →
    ∃ x' y' z' : G, x' * y' = z' ∧ IsConj x' (x ^ r) ∧ IsConj y' (y ^ r) ∧ IsConj z' (z ^ r)

/-- Unfolding lemma for `IsQuasiBurnside`. -/
theorem isQuasiBurnside_def (G : Type u) [Group G] : IsQuasiBurnside G ↔
    ∀ (r : ℤ) (x y z : G), x * y = z → Subgroup.zpowers x = Subgroup.zpowers (x ^ r) →
      Subgroup.zpowers y = Subgroup.zpowers (y ^ r) →
      Subgroup.zpowers z = Subgroup.zpowers (z ^ r) →
      ∃ x' y' z' : G, x' * y' = z' ∧ IsConj x' (x ^ r) ∧ IsConj y' (y ^ r) ∧ IsConj z' (z ^ r) :=
  Iff.rfl

private lemma map_zpowers_zpow_eq {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) {x : H} {r : ℤ} (hx : Subgroup.zpowers x = Subgroup.zpowers (x ^ r)) :
    Subgroup.zpowers (e.symm x) = Subgroup.zpowers (e.symm x ^ r) := by
  have hm := congrArg (Subgroup.map e.symm.toMonoidHom) hx
  simpa only [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, map_zpow] using hm

private lemma isHonda_of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (hG : IsHonda G) : IsHonda H := by
  intro r x u z hxz hz
  obtain ⟨v, w, hvw⟩ := hG r (e.symm x) (e.symm u) (e.symm z)
    (by rw [← map_commutatorElement, hxz]) (map_zpowers_zpow_eq e hz)
  exact ⟨e v, e w, by
    have h := congrArg e hvw
    simpa only [map_commutatorElement, map_zpow, MulEquiv.apply_symm_apply] using h⟩

/-- Transfer of `IsHonda` along a group isomorphism. -/
theorem isHonda_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    IsHonda G ↔ IsHonda H :=
  ⟨isHonda_of_mulEquiv e, isHonda_of_mulEquiv e.symm⟩

private lemma isQuasiHonda_of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (hG : IsQuasiHonda G) : IsQuasiHonda H := by
  intro r x u z hxz hx hz
  obtain ⟨w, hw⟩ := hG r (e.symm x) (e.symm u) (e.symm z)
    (by rw [← map_commutatorElement, hxz]) (map_zpowers_zpow_eq e hx) (map_zpowers_zpow_eq e hz)
  exact ⟨e w, by
    have h := e.toMonoidHom.map_isConj hw
    simpa only [MulEquiv.coe_toMonoidHom, map_commutatorElement, map_zpow,
      MulEquiv.apply_symm_apply] using h⟩

/-- Transfer of `IsQuasiHonda` along a group isomorphism. -/
theorem isQuasiHonda_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    IsQuasiHonda G ↔ IsQuasiHonda H :=
  ⟨isQuasiHonda_of_mulEquiv e, isQuasiHonda_of_mulEquiv e.symm⟩

private lemma isQuasiBurnside_of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (hG : IsQuasiBurnside G) : IsQuasiBurnside H := by
  intro r x y z hxyz hx hy hz
  obtain ⟨x', y', z', hmul, hcx, hcy, hcz⟩ := hG r (e.symm x) (e.symm y) (e.symm z)
    (by rw [← map_mul, hxyz]) (map_zpowers_zpow_eq e hx) (map_zpowers_zpow_eq e hy)
    (map_zpowers_zpow_eq e hz)
  refine ⟨e x', e y', e z', by rw [← map_mul, hmul], ?_, ?_, ?_⟩
  · simpa [map_zpow] using e.toMonoidHom.map_isConj hcx
  · simpa [map_zpow] using e.toMonoidHom.map_isConj hcy
  · simpa [map_zpow] using e.toMonoidHom.map_isConj hcz

/-- Transfer of `IsQuasiBurnside` along a group isomorphism. -/
theorem isQuasiBurnside_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    IsQuasiBurnside G ↔ IsQuasiBurnside H :=
  ⟨isQuasiBurnside_of_mulEquiv e, isQuasiBurnside_of_mulEquiv e.symm⟩

/-- Explicit commutator identity for `r = -1`: `⁅x⁻¹, x * u⁆ = ⁅x, u⁆⁻¹`. -/
theorem commutatorElement_inv_mul_eq_inv {G : Type u} [Group G] (x u : G) :
    ⁅x⁻¹, x * u⁆ = ⁅x, u⁆⁻¹ := by
  simp [commutatorElement_def, mul_assoc]

/-- Explicit product identity for `r = -1`: `x⁻¹ * (x * y⁻¹ * x⁻¹) = (x * y)⁻¹`. -/
theorem mul_conj_inv_eq_inv {G : Type u} [Group G] (x y : G) :
    x⁻¹ * (x * y⁻¹ * x⁻¹) = (x * y)⁻¹ := by
  simp [mul_assoc]

/-- Explicit witness for `r = 1` or `r = -1` in the quasi-Honda equation: `w = u` when `r = 1`
and `w = x * u` when `r = -1`. -/
theorem exists_commutatorElement_eq_zpow_of_abs_eq_one {G : Type u} [Group G] {r : ℤ}
    (hr : r = 1 ∨ r = -1) {x u z : G} (hxz : ⁅x, u⁆ = z) :
    ∃ w : G, ⁅x ^ r, w⁆ = z ^ r := by
  rcases hr with rfl | rfl
  · exact ⟨u, by simpa using hxz⟩
  · exact ⟨x * u, by rw [zpow_neg_one, zpow_neg_one, commutatorElement_inv_mul_eq_inv, hxz]⟩

/-- Explicit witness for `r = 1` or `r = -1` in the quasi-Burnside equation: `(x, y, z)` when
`r = 1` and `(x⁻¹, x * y⁻¹ * x⁻¹, z⁻¹)` when `r = -1`. -/
theorem exists_mul_eq_isConj_zpow_of_abs_eq_one {G : Type u} [Group G] {r : ℤ}
    (hr : r = 1 ∨ r = -1) {x y z : G} (hxyz : x * y = z) :
    ∃ x' y' z' : G, x' * y' = z' ∧ IsConj x' (x ^ r) ∧ IsConj y' (y ^ r) ∧ IsConj z' (z ^ r) := by
  rcases hr with rfl | rfl
  · simpa only [zpow_one] using ⟨x, y, z, hxyz, IsConj.refl x, IsConj.refl y, IsConj.refl z⟩
  · refine ⟨x⁻¹, x * y⁻¹ * x⁻¹, z⁻¹, by rw [mul_conj_inv_eq_inv, hxyz], ?_, ?_, ?_⟩
    · rw [zpow_neg_one]
    · rw [zpow_neg_one, isConj_iff]; exact ⟨x⁻¹, by simp [mul_assoc]⟩
    · rw [zpow_neg_one]

/-! ### Parametrized Quasi-Burnside and Quasi-Honda Properties -/

/-- If `x ^ k = 1` with `k ∣ N`, then `x ^ a = x ^ b` whenever `(a : ZMod N) = (b : ZMod N)`. -/
theorem zpow_eq_zpow_of_zmod_eq {G : Type u} [Group G] {k N : ℕ} {x : G}
    (hk : k ∣ N) (hx : x ^ k = 1) {a b : ℤ} (hab : (a : ZMod N) = (b : ZMod N)) :
    x ^ a = x ^ b := by
  by_cases hN : N = 0
  · subst hN; exact congrArg (x ^ ·) hab
  · have : NeZero N := ⟨hN⟩
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hab
    obtain ⟨t, ht⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hk) hab
    have hbeq : b = a + (k : ℤ) * t := by linarith
    rw [hbeq, zpow_add, zpow_mul, zpow_natCast, hx, one_zpow, mul_one]

/-- If `x ^ k = 1` with `k ∣ N` and `N ≠ 0`, then raising `x` to `(r : ZMod N).val` agrees with
raising `x` to any integer `z` congruent to `r` in `ZMod N`. -/
theorem pow_zmod_val_eq_of_pow_eq_one {G : Type u} [Group G] {k N : ℕ} {x : G}
    (hk : k ∣ N) (hN : N ≠ 0) (hx : x ^ k = 1) {r : ZMod N} {z : ℤ}
    (hz : (z : ZMod N) = r) : x ^ r.val = x ^ z := by
  have : NeZero N := ⟨hN⟩
  rw [← zpow_natCast]
  exact zpow_eq_zpow_of_zmod_eq hk hx (by rw [Int.cast_natCast, ZMod.natCast_zmod_val, hz])

/-- If `x ^ k = 1` with `k ∣ N` and `N ≠ 0`, and `z` is congruent modulo `k` to the image of
`r : (ZMod N)ˣ` under `ZMod.unitsMap hk`, then `x ^ (r : ZMod N).val = x ^ z`. -/
theorem pow_zmod_val_eq_of_unitsMap_eq {G : Type u} [Group G] {k N : ℕ} {x : G}
    (hk : k ∣ N) (hN : N ≠ 0) (hx : x ^ k = 1) {r : (ZMod N)ˣ} {z : ℤ}
    (hz : (z : ZMod k) = (ZMod.unitsMap hk r : (ZMod k)ˣ)) :
    x ^ (r : ZMod N).val = x ^ z := by
  have : NeZero N := ⟨hN⟩
  have hval : (((r : ZMod N).val : ℤ) : ZMod k) = (z : ZMod k) := by
    rw [Int.cast_natCast, hz, ZMod.unitsMap_val]
    conv_rhs => rw [← ZMod.natCast_zmod_val (r : ZMod N), ZMod.cast_natCast hk]
  rw [← zpow_natCast]
  exact zpow_eq_zpow_of_zmod_eq dvd_rfl hx hval

/-- When `N = 0`, every unit `r : (ZMod N)ˣ` satisfies `(r : ZMod N).val = 1`. -/
theorem unit_val_of_eq_zero {N : ℕ} (h : N = 0) (r : (ZMod N)ˣ) : (r : ZMod N).val = 1 := by
  subst h; rcases Int.units_eq_one_or r with rfl | rfl <;> rfl

/-- A group `G` is `(k, l, m, r)`-quasi-Burnside for `r ∈ (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ` if
for all `x, y, z ∈ G` with `x * y = z` and `x ^ k = y ^ l = z ^ m = 1`, there exist
`x', y', z' ∈ G` with `x' * y' = z'` conjugate to `x ^ r.val`, `y ^ r.val`, `z ^ r.val`. -/
@[expose] def IsParamsQuasiBurnside (G : Type u) [Group G] (k l m : ℕ)
    (r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ) : Prop :=
  ∀ x y z : G, x * y = z → x ^ k = 1 → y ^ l = 1 → z ^ m = 1 →
    ∃ x' y' z' : G, x' * y' = z' ∧
      IsConj x' (x ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val) ∧
      IsConj y' (y ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val) ∧
      IsConj z' (z ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val)

/-- Unfolding lemma for `IsParamsQuasiBurnside`. -/
theorem isParamsQuasiBurnside_def (G : Type u) [Group G] (k l m : ℕ)
    (r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ) : IsParamsQuasiBurnside G k l m r ↔
      ∀ x y z : G, x * y = z → x ^ k = 1 → y ^ l = 1 → z ^ m = 1 →
        ∃ x' y' z' : G, x' * y' = z' ∧
          IsConj x' (x ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val) ∧
          IsConj y' (y ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val) ∧
          IsConj z' (z ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val) := Iff.rfl

/-- A group `G` is `(k, m, r)`-quasi-Honda for `r ∈ (ZMod (Nat.lcm k m))ˣ` if for all
`x, u, z ∈ G` with `⁅x, u⁆ = z`, `x ^ k = 1`, and `z ^ m = 1`, there exists `w ∈ G` such that
`⁅x ^ r.val, w⁆` is conjugate to `z ^ r.val`. -/
@[expose] def IsParamsQuasiHonda (G : Type u) [Group G] (k m : ℕ)
    (r : (ZMod (Nat.lcm k m))ˣ) : Prop :=
  ∀ x u z : G, ⁅x, u⁆ = z → x ^ k = 1 → z ^ m = 1 →
    ∃ w : G, IsConj ⁅x ^ (r : ZMod (Nat.lcm k m)).val, w⁆ (z ^ (r : ZMod (Nat.lcm k m)).val)

/-- Unfolding lemma for `IsParamsQuasiHonda`. -/
theorem isParamsQuasiHonda_def (G : Type u) [Group G] (k m : ℕ) (r : (ZMod (Nat.lcm k m))ˣ) :
    IsParamsQuasiHonda G k m r ↔ ∀ x u z : G, ⁅x, u⁆ = z → x ^ k = 1 → z ^ m = 1 →
      ∃ w : G, IsConj ⁅x ^ (r : ZMod (Nat.lcm k m)).val, w⁆ (z ^ (r : ZMod (Nat.lcm k m)).val) :=
  Iff.rfl

private lemma isParamsQuasiBurnside_of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) {k l m : ℕ} {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ}
    (hG : IsParamsQuasiBurnside G k l m r) : IsParamsQuasiBurnside H k l m r := by
  intro x y z hxyz hxk hyl hzm
  obtain ⟨x', y', z', hmul, hcx, hcy, hcz⟩ := hG (e.symm x) (e.symm y) (e.symm z)
    (by rw [← map_mul, hxyz]) (by rw [← map_pow, hxk, map_one])
    (by rw [← map_pow, hyl, map_one]) (by rw [← map_pow, hzm, map_one])
  refine ⟨e x', e y', e z', by rw [← map_mul, hmul], ?_, ?_, ?_⟩
  · simpa [map_pow] using e.toMonoidHom.map_isConj hcx
  · simpa [map_pow] using e.toMonoidHom.map_isConj hcy
  · simpa [map_pow] using e.toMonoidHom.map_isConj hcz

/-- Transfer of `IsParamsQuasiBurnside` along a group isomorphism. -/
theorem isParamsQuasiBurnside_congr {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) {k l m : ℕ} {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ} :
    IsParamsQuasiBurnside G k l m r ↔ IsParamsQuasiBurnside H k l m r :=
  ⟨isParamsQuasiBurnside_of_mulEquiv e, isParamsQuasiBurnside_of_mulEquiv e.symm⟩

private lemma isParamsQuasiHonda_of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) {k m : ℕ} {r : (ZMod (Nat.lcm k m))ˣ}
    (hG : IsParamsQuasiHonda G k m r) : IsParamsQuasiHonda H k m r := by
  intro x u z hxz hxk hzm
  obtain ⟨w, hw⟩ := hG (e.symm x) (e.symm u) (e.symm z)
    (by rw [← map_commutatorElement, hxz]) (by rw [← map_pow, hxk, map_one])
    (by rw [← map_pow, hzm, map_one])
  exact ⟨e w, by simpa [map_commutatorElement, map_pow] using e.toMonoidHom.map_isConj hw⟩

/-- Transfer of `IsParamsQuasiHonda` along a group isomorphism. -/
theorem isParamsQuasiHonda_congr {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) {k m : ℕ} {r : (ZMod (Nat.lcm k m))ˣ} :
    IsParamsQuasiHonda G k m r ↔ IsParamsQuasiHonda H k m r :=
  ⟨isParamsQuasiHonda_of_mulEquiv e, isParamsQuasiHonda_of_mulEquiv e.symm⟩

private lemma int_isCoprime_nat_iff {r : ℤ} {n : ℕ} :
    IsCoprime r (n : ℤ) ↔ Nat.Coprime r.natAbs n := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one]

private lemma isCoprime_orderOf_of_zpowers_eq {G : Type u} [Group G] {x : G} {r : ℤ}
    (hx : Subgroup.zpowers x = Subgroup.zpowers (x ^ r)) : IsCoprime r (orderOf x : ℤ) :=
  int_isCoprime_nat_iff.mpr
    (Nat.coprime_iff_gcd_eq_one.mpr (mem_zpowers_zpow_iff.mp (hx ▸ Subgroup.mem_zpowers x)))

private lemma isCoprime_lcm_right {a b c : ℕ} (hb : Nat.Coprime a b) (hc : Nat.Coprime a c) :
    Nat.Coprime a (b.lcm c) :=
  (hb.mul_right hc).coprime_dvd_right (Nat.lcm_dvd_mul b c)

private lemma zpowers_eq_zpowers_zpow_of_coprime {G : Type u} [Group G] {x : G} {k n : ℕ}
    {r : ℤ} (hcop : IsCoprime r n) (hk : k ∣ n) (hxk : x ^ k = 1) :
    Subgroup.zpowers x = Subgroup.zpowers (x ^ r) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (Subgroup.zpow_mem_zpowers x r))
  rw [Subgroup.zpowers_le, mem_zpowers_zpow_iff, ← Int.isCoprime_iff_gcd_eq_one]
  exact int_isCoprime_nat_iff.mpr ((int_isCoprime_nat_iff.mp hcop).coprime_dvd_right
    (dvd_trans (orderOf_dvd_of_pow_eq_one hxk) hk))

private lemma isCoprime_of_modEq {r r' n : ℤ} (hmod : r' ≡ r [ZMOD n]) (hcop : IsCoprime r n) :
    IsCoprime r' n := by
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
  have hr : r = r' + n * t := by linarith
  exact ⟨a, b + a * t, by rw [hr] at hab; linarith⟩

private lemma zpow_eq_zpow_of_modEq_of_orderOf_dvd {G : Type u} [Group G] {x : G} {r r' n : ℤ}
    (hmod : r' ≡ r [ZMOD n]) (hord : (orderOf x : ℤ) ∣ n) : x ^ r' = x ^ r :=
  zpow_eq_zpow_iff_modEq.mpr (hmod.of_dvd hord)

/-! ### Infinite-Order Elements and Torsion Groups -/

private lemma abs_eq_one_of_zpowers_eq_of_orderOf_eq_zero {G : Type u} [Group G] {x : G} {r : ℤ}
    (hx : orderOf x = 0) (hz : Subgroup.zpowers x = Subgroup.zpowers (x ^ r)) :
    r = 1 ∨ r = -1 := by
  have hnotfin : ¬ IsOfFinOrder x := orderOf_eq_zero_iff.mp hx
  rcases (Subgroup.zpowers_eq_zpowers_iff hnotfin).mp hz with h1 | h1
  · exact Or.inl ((injective_zpow_iff_not_isOfFinOrder.mpr hnotfin (by simpa using h1)).symm)
  · exact Or.inr ((injective_zpow_iff_not_isOfFinOrder.mpr hnotfin (by simpa using h1)).symm)

/-- If at least one of `x` or `z` has infinite order, `⁅x, u⁆ = z`, `⟨x⟩ = ⟨x ^ r⟩`, and
`⟨z⟩ = ⟨z ^ r⟩`, then there exists `w ∈ G` such that `⁅x ^ r, w⁆ = z ^ r`. -/
theorem exists_commutatorElement_eq_of_orderOf_eq_zero {G : Type u} [Group G] {r : ℤ}
    {x u z : G} (hord : orderOf x = 0 ∨ orderOf z = 0) (hxz : ⁅x, u⁆ = z)
    (hx : Subgroup.zpowers x = Subgroup.zpowers (x ^ r))
    (hz : Subgroup.zpowers z = Subgroup.zpowers (z ^ r)) :
    ∃ w : G, ⁅x ^ r, w⁆ = z ^ r := by
  have hr : r = 1 ∨ r = -1 := by
    rcases hord with h | h
    · exact abs_eq_one_of_zpowers_eq_of_orderOf_eq_zero h hx
    · exact abs_eq_one_of_zpowers_eq_of_orderOf_eq_zero h hz
  exact exists_commutatorElement_eq_zpow_of_abs_eq_one hr hxz

/-- If at least one of `x`, `y`, or `z` has infinite order, `x * y = z`, `⟨x⟩ = ⟨x ^ r⟩`,
`⟨y⟩ = ⟨y ^ r⟩`, and `⟨z⟩ = ⟨z ^ r⟩`, then there exist `x', y', z' ∈ G` with `x' * y' = z'`
conjugate respectively to `x ^ r`, `y ^ r`, and `z ^ r`. -/
theorem exists_mul_eq_isConj_of_orderOf_eq_zero {G : Type u} [Group G] {r : ℤ}
    {x y z : G} (hord : orderOf x = 0 ∨ orderOf y = 0 ∨ orderOf z = 0) (hxyz : x * y = z)
    (hx : Subgroup.zpowers x = Subgroup.zpowers (x ^ r))
    (hy : Subgroup.zpowers y = Subgroup.zpowers (y ^ r))
    (hz : Subgroup.zpowers z = Subgroup.zpowers (z ^ r)) :
    ∃ x' y' z' : G, x' * y' = z' ∧ IsConj x' (x ^ r) ∧ IsConj y' (y ^ r) ∧ IsConj z' (z ^ r) := by
  have hr : r = 1 ∨ r = -1 := by
    rcases hord with h | h | h
    · exact abs_eq_one_of_zpowers_eq_of_orderOf_eq_zero h hx
    · exact abs_eq_one_of_zpowers_eq_of_orderOf_eq_zero h hy
    · exact abs_eq_one_of_zpowers_eq_of_orderOf_eq_zero h hz
  exact exists_mul_eq_isConj_zpow_of_abs_eq_one hr hxyz

private lemma exists_two_le_of_orderOf_ne_zero {G : Type u} [Group G] {x : G} {r r' : ℤ}
    {n : ℕ} (hmod : r' ≡ r [ZMOD n]) (hcop : IsCoprime r' (n : ℤ)) (h2 : ¬ (2 : ℤ) ∣ r')
    (hox : orderOf x ≠ 0) (hxdiv : orderOf x ∣ n) :
    ∃ k : ℕ, 2 ≤ k ∧ x ^ k = 1 ∧ IsCoprime r' (k : ℤ) ∧
      ∀ {N : ℕ}, k ∣ N → N ≠ 0 → ∀ u : (ZMod N)ˣ, (r' : ZMod N) = (u : ZMod N) →
        x ^ (u : ZMod N).val = x ^ r := by
  refine ⟨if orderOf x = 1 then 2 else orderOf x, ?_, ?_, ?_, ?_⟩
  · split_ifs with h1 <;> omega
  · split_ifs with h1
    · rw [orderOf_eq_one_iff.mp h1, one_pow]
    · exact pow_orderOf_eq_one x
  · split_ifs with h1
    · rw [int_isCoprime_nat_iff, Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ h2 (Int.natCast_dvd.mpr hd)
    · exact int_isCoprime_nat_iff.mpr ((int_isCoprime_nat_iff.mp hcop).coprime_dvd_right hxdiv)
  · intro N hkN hN u hu
    have hxk : x ^ (if orderOf x = 1 then 2 else orderOf x) = 1 := by
      split_ifs with h1
      · rw [orderOf_eq_one_iff.mp h1, one_pow]
      · exact pow_orderOf_eq_one x
    rw [pow_zmod_val_eq_of_pow_eq_one hkN hN hxk hu]
    exact zpow_eq_zpow_of_modEq_of_orderOf_dvd hmod (Int.natCast_dvd_natCast.mpr hxdiv)

/-- A group is quasi-Burnside if and only if it is `(k, l, m, r)`-quasi-Burnside for all
integers `k, l, m ≥ 2` and all `r ∈ (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ`. -/
theorem isQuasiBurnside_iff_forall_isParamsQuasiBurnside {G : Type u} [Group G] :
    IsQuasiBurnside G ↔
      ∀ k l m, 2 ≤ k → 2 ≤ l → 2 ≤ m →
        ∀ r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ, IsParamsQuasiBurnside G k l m r := by
  constructor
  · intro hG k l m hk hl hm r x y z hxyz hxk hyl hzm
    let N := Nat.lcm (Nat.lcm k l) m
    have hcop : IsCoprime ((r : ZMod N).val : ℤ) N :=
      int_isCoprime_nat_iff.mpr (by simpa using ZMod.val_coe_unit_coprime r)
    simpa only [zpow_natCast] using hG ((r : ZMod N).val : ℤ) x y z hxyz
      (zpowers_eq_zpowers_zpow_of_coprime hcop
        (dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left _ m)) hxk)
      (zpowers_eq_zpowers_zpow_of_coprime hcop
        (dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left _ m)) hyl)
      (zpowers_eq_zpowers_zpow_of_coprime hcop (Nat.dvd_lcm_right _ m) hzm)
  · intro h r x y z hxyz hx hy hz
    by_cases hord : orderOf x = 0 ∨ orderOf y = 0 ∨ orderOf z = 0
    · exact exists_mul_eq_isConj_of_orderOf_eq_zero hord hxyz hx hy hz
    push Not at hord
    rcases hord with ⟨hox, hoy, hoz⟩
    let n : ℕ := orderOf x * orderOf y * orderOf z
    have hcopn : IsCoprime r (n : ℤ) := by
      simpa only [n, Nat.cast_mul] using ((isCoprime_orderOf_of_zpowers_eq hx).mul_right
        (isCoprime_orderOf_of_zpowers_eq hy)).mul_right (isCoprime_orderOf_of_zpowers_eq hz)
    obtain ⟨r', _, hmod, hnot2⟩ := exists_pos_modEq_not_dvd r n hcopn
      (by exact_mod_cast mul_ne_zero (mul_ne_zero hox hoy) hoz) {2} (by simp [Nat.prime_two])
    have hcopr'n : IsCoprime r' (n : ℤ) := isCoprime_of_modEq hmod hcopn
    have h2 : ¬ (2 : ℤ) ∣ r' := hnot2 2 (by simp)
    obtain ⟨k, hk, hxk, hcop_k, hpowx⟩ := exists_two_le_of_orderOf_ne_zero hmod hcopr'n h2 hox
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨l, hl, hyl, hcop_l, hpowy⟩ := exists_two_le_of_orderOf_ne_zero hmod hcopr'n h2 hoy
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    obtain ⟨m, hm, hzm, hcop_m, hpowz⟩ := exists_two_le_of_orderOf_ne_zero hmod hcopr'n h2 hoz
      (dvd_mul_left _ _)
    let N := Nat.lcm (Nat.lcm k l) m
    have hN_ne : N ≠ 0 := (Nat.lcm_pos (Nat.lcm_pos (by omega) (by omega)) (by omega)).ne'
    let u : (ZMod N)ˣ := ZMod.unitOfIsCoprime r' (int_isCoprime_nat_iff.mpr (isCoprime_lcm_right
      (isCoprime_lcm_right (int_isCoprime_nat_iff.mp hcop_k) (int_isCoprime_nat_iff.mp hcop_l))
      (int_isCoprime_nat_iff.mp hcop_m)))
    obtain ⟨x', y', z', hmul, hcx, hcy, hcz⟩ := h k l m hk hl hm u x y z hxyz hxk hyl hzm
    exact ⟨x', y', z', hmul,
      hpowx (dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left _ m)) hN_ne u rfl ▸ hcx,
      hpowy (dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left _ m)) hN_ne u rfl ▸ hcy,
      hpowz (Nat.dvd_lcm_right _ m) hN_ne u rfl ▸ hcz⟩

/-- A group is quasi-Honda if and only if it is `(k, m, r)`-quasi-Honda for all integers
`k, m ≥ 2` and all `r ∈ (ZMod (Nat.lcm k m))ˣ`. -/
theorem isQuasiHonda_iff_forall_isParamsQuasiHonda {G : Type u} [Group G] :
    IsQuasiHonda G ↔
      ∀ k m, 2 ≤ k → 2 ≤ m → ∀ r : (ZMod (Nat.lcm k m))ˣ, IsParamsQuasiHonda G k m r := by
  constructor
  · intro hG k m hk hm r x u z hxz hxk hzm
    let N := Nat.lcm k m
    have hcop : IsCoprime ((r : ZMod N).val : ℤ) N :=
      int_isCoprime_nat_iff.mpr (by simpa using ZMod.val_coe_unit_coprime r)
    simpa only [zpow_natCast] using hG ((r : ZMod N).val : ℤ) x u z hxz
      (zpowers_eq_zpowers_zpow_of_coprime hcop (Nat.dvd_lcm_left k m) hxk)
      (zpowers_eq_zpowers_zpow_of_coprime hcop (Nat.dvd_lcm_right k m) hzm)
  · intro h r x u z hxz hx hz
    by_cases hord : orderOf x = 0 ∨ orderOf z = 0
    · obtain ⟨w, hw⟩ := exists_commutatorElement_eq_of_orderOf_eq_zero hord hxz hx hz
      exact ⟨w, hw ▸ IsConj.refl _⟩
    push Not at hord
    rcases hord with ⟨hox, hoz⟩
    let n : ℕ := orderOf x * orderOf z
    have hcopn : IsCoprime r (n : ℤ) := by
      simpa only [n, Nat.cast_mul] using
        (isCoprime_orderOf_of_zpowers_eq hx).mul_right (isCoprime_orderOf_of_zpowers_eq hz)
    obtain ⟨r', _, hmod, hnot2⟩ := exists_pos_modEq_not_dvd r n hcopn
      (by exact_mod_cast mul_ne_zero hox hoz) {2} (by simp [Nat.prime_two])
    have hcopr'n : IsCoprime r' (n : ℤ) := isCoprime_of_modEq hmod hcopn
    have h2 : ¬ (2 : ℤ) ∣ r' := hnot2 2 (by simp)
    obtain ⟨k, hk, hxk, hcop_k, hpowx⟩ :=
      exists_two_le_of_orderOf_ne_zero hmod hcopr'n h2 hox (dvd_mul_right _ _)
    obtain ⟨m, hm, hzm, hcop_m, hpowz⟩ :=
      exists_two_le_of_orderOf_ne_zero hmod hcopr'n h2 hoz (dvd_mul_left _ _)
    let N := Nat.lcm k m
    have hN_ne : N ≠ 0 := (Nat.lcm_pos (by omega) (by omega)).ne'
    let u₀ : (ZMod N)ˣ := ZMod.unitOfIsCoprime r' (int_isCoprime_nat_iff.mpr
      (isCoprime_lcm_right (int_isCoprime_nat_iff.mp hcop_k) (int_isCoprime_nat_iff.mp hcop_m)))
    obtain ⟨w, hw⟩ := h k m hk hm u₀ x u z hxz hxk hzm
    exact ⟨w, hpowx (Nat.dvd_lcm_left k m) hN_ne u₀ rfl ▸
      hpowz (Nat.dvd_lcm_right k m) hN_ne u₀ rfl ▸ hw⟩

/-- Every quasi-Honda torsion group is Honda. -/
theorem isHonda_of_isQuasiHonda_of_isOfFinOrder {G : Type u} [Group G]
    (hG : IsQuasiHonda G) (htor : ∀ g : G, IsOfFinOrder g) : IsHonda G := by
  intro r x u z hxz hz
  have hox : orderOf x ≠ 0 := (htor x).orderOf_pos.ne'
  have hoz : orderOf z ≠ 0 := (htor z).orderOf_pos.ne'
  let S : Finset ℕ := (orderOf x * orderOf z).primeFactors
  obtain ⟨r', hr'_pos, hmod, hnotS⟩ := exists_pos_modEq_not_dvd r (orderOf z)
    (isCoprime_orderOf_of_zpowers_eq hz) (by exact_mod_cast hoz) S
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
  have hzr' : z ^ r' = z ^ r := zpow_eq_zpow_of_modEq_of_orderOf_dvd hmod dvd_rfl
  have hz' : Subgroup.zpowers z = Subgroup.zpowers (z ^ r') := by rwa [hzr']
  have hcop_x : IsCoprime r' (orderOf x : ℤ) := by
    rw [int_isCoprime_nat_iff, Nat.coprime_comm]
    refine Nat.coprime_of_dvd fun p hp hpx hpr' ↦ hnotS p
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hpx _, mul_ne_zero hox hoz⟩) ?_
    have : (p : ℤ) ∣ (r'.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hpr'
    rwa [Int.natAbs_of_nonneg hr'_pos.le] at this
  obtain ⟨w, hw⟩ := hG r' x u z hxz
    (zpowers_eq_zpowers_zpow_of_coprime hcop_x dvd_rfl (pow_orderOf_eq_one x)) hz'
  rw [hzr'] at hw
  obtain ⟨c, hc⟩ := isConj_iff.mp hw
  exact ⟨c * x ^ r' * c⁻¹, c * w * c⁻¹, by rw [← conjugate_commutatorElement, hc]⟩

end Papers.arxiv_2505_06130
