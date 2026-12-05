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
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.ZMod.Units
public import Papers.arxiv_2505_06130.Defs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Ring

/-!
# Multiplier Subgroups, Conjugacy Class Triples, and the Involution `r^*`

This module formalizes the Section 1–2 structural results of Daan Heus, *"Powers of commutators in
infinite groups"* (`arXiv:2505.06130v1`): implications from quasi-Burnside to quasi-Honda, the
multiplier subgroups `quasiHondaMultipliers` and `quasiBurnsideMultipliers`, the conjugacy-class
triple characterization `burnsideMultipliers`, the Chinese remainder criterion on
`(ZMod (Nat.lcm k m))ˣ`, and the involution `r^*`.

## Main declarations

* `Papers.«arxiv-2505.06130».IsParamsQuasiBurnside.isParamsQuasiHonda`,
  `Papers.«arxiv-2505.06130».isParamsQuasiHonda_of_isParamsQuasiBurnside`,
  `Papers.«arxiv-2505.06130».IsQuasiBurnside.isQuasiHonda`: implications from quasi-Burnside to
  quasi-Honda.
* `Papers.«arxiv-2505.06130».quasiHondaMultipliers`,
  `Papers.«arxiv-2505.06130».quasiBurnsideMultipliers`: multiplier subgroups containing `-1`.
* `Papers.«arxiv-2505.06130».torsionSubset`, `Papers.«arxiv-2505.06130».torsionSubsetNonOne`,
  `Papers.«arxiv-2505.06130».burnsideClassTriples`, `Papers.«arxiv-2505.06130».conjClassPowUnit`,
  `Papers.«arxiv-2505.06130».burnsideMultipliers`,
  `Papers.«arxiv-2505.06130».isParamsQuasiBurnside_iff_forall_mul_eq_one`,
  `Papers.«arxiv-2505.06130».isParamsQuasiBurnside_iff_mem_burnsideMultipliers`,
  `Papers.«arxiv-2505.06130».burnsideMultipliers_eq_quasiBurnsideMultipliers`: conjugacy-class
  triple formulation.
* `Papers.«arxiv-2505.06130».bijective_unitsMap_pair_iff`, `Papers.«arxiv-2505.06130».rStar`,
  `Papers.«arxiv-2505.06130».isParamsQuasiHonda_one`,
  `Papers.«arxiv-2505.06130».isParamsQuasiHonda_neg_one`,
  `Papers.«arxiv-2505.06130».isParamsQuasiHonda_rStar`: Chinese remainder criterion, involution
  `r^*`, and `(k, m, (±1)^*)`-quasi-Honda.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06130v1`):
* `\label{Proposition: klmr quasi-Burnside implies kmr quasi-Burnside}`,
  `\label{Proposition: quasi-Burnside implies quasi-Honda}`:
  `IsParamsQuasiBurnside.isParamsQuasiHonda`, `isParamsQuasiHonda_of_isParamsQuasiBurnside`,
  `IsQuasiBurnside.isQuasiHonda`.
* `\label{Proposition: r st G is klmr qB qH is subgroup}`: `quasiHondaMultipliers`,
  `quasiBurnsideMultipliers`, `neg_one_mem_quasiHondaMultipliers`,
  `neg_one_mem_quasiBurnsideMultipliers`.
* `\label{Lemma: multiplier general}`: `torsionSubset`, `torsionSubsetNonOne`,
  `burnsideClassTriples`, `conjClassPowUnit`, `burnsideMultipliers`,
  `isParamsQuasiBurnside_iff_forall_mul_eq_one`,
  `isParamsQuasiBurnside_iff_mem_burnsideMultipliers`,
  `burnsideMultipliers_eq_quasiBurnsideMultipliers`.
* `\label{Lemma: Chinese remainder theorem}`: `bijective_unitsMap_pair_iff`, `rStar`,
  `unitsMap_dvd_lcm_left_rStar`, `unitsMap_dvd_lcm_right_rStar`, `rStar_mul_one`,
  `rStar_one_mul`, `rStar_rStar`, `rStar_neg`.
* `\label{Proposition: r^*}`: `isParamsQuasiBurnside_one`, `isParamsQuasiBurnside_neg_one`,
  `isParamsQuasiHonda_one`, `isParamsQuasiHonda_neg_one`, `isParamsQuasiHonda_rStar`.
-/

public section

namespace Papers.arxiv_2505_06130

universe u

open scoped commutatorElement

/-! ### Implications from Quasi-Burnside to Quasi-Honda and Multiplier Subgroups -/

private lemma exists_conj_commutator_of_mul_eq_isConj {G : Type u} [Group G] {a c : G}
    (h : ∃ x' y' z' : G, x' * y' = z' ∧ IsConj x' a ∧ IsConj y' a⁻¹ ∧ IsConj z' c) :
    ∃ w : G, IsConj ⁅a, w⁆ c := by
  obtain ⟨x', y', z', hmul, hcx, hcy, hcz⟩ := h
  obtain ⟨g, hg⟩ := isConj_iff.mp hcx.symm
  obtain ⟨k, hk⟩ := isConj_iff.mp hcy.symm
  refine ⟨g⁻¹ * k, ?_⟩
  have hconj : ⁅a, g⁻¹ * k⁆ = g⁻¹ * z' * g := by
    calc ⁅a, g⁻¹ * k⁆ = g⁻¹ * (g * a * g⁻¹ * (k * a⁻¹ * k⁻¹)) * g := by
          simp [commutatorElement_def, mul_assoc]
      _ = g⁻¹ * (x' * y') * g := by rw [hg, hk]
      _ = g⁻¹ * z' * g := by rw [hmul]
  rw [hconj]
  exact (isConj_iff.mpr ⟨g, by simp [mul_assoc]⟩).trans hcz

private lemma unitsMap_val_eq_of_eq {N₁ N₂ : ℕ} (h : N₁ = N₂) (r : (ZMod N₁)ˣ) :
    (ZMod.unitsMap (dvd_of_eq h.symm) r : ZMod N₂).val = (r : ZMod N₁).val := by
  subst h; simp

/-- If `G` is `(k, k, m, r)`-quasi-Burnside, then `G` is `(k, m, r')`-quasi-Honda where `r'` is the
canonical image of `r` under `Nat.lcm (Nat.lcm k k) m = Nat.lcm k m`. -/
theorem IsParamsQuasiBurnside.isParamsQuasiHonda {G : Type u} [Group G] {k m : ℕ}
    {r : (ZMod (Nat.lcm (Nat.lcm k k) m))ˣ} (h : IsParamsQuasiBurnside G k k m r) :
    IsParamsQuasiHonda G k m (ZMod.unitsMap (by rw [Nat.lcm_self]) r) := by
  intro x u z hxz hxk hzm
  rw [unitsMap_val_eq_of_eq (by rw [Nat.lcm_self] : Nat.lcm (Nat.lcm k k) m = Nat.lcm k m) r]
  have hy_eq : x * (u * x⁻¹ * u⁻¹) = z := by rw [← hxz, commutatorElement_def]; simp [mul_assoc]
  have hyk : (u * x⁻¹ * u⁻¹) ^ k = 1 := by
    rw [conj_pow, inv_pow, hxk, inv_one, mul_one, mul_inv_cancel]
  obtain ⟨x', y', z', hmul, hcx, hcy, hcz⟩ := h x (u * x⁻¹ * u⁻¹) z hy_eq hxk hyk hzm
  have hy_conj : IsConj ((u * x⁻¹ * u⁻¹) ^ (r : ZMod (Nat.lcm (Nat.lcm k k) m)).val)
      (x ^ (r : ZMod (Nat.lcm (Nat.lcm k k) m)).val)⁻¹ := by
    rw [conj_pow, inv_pow]; exact isConj_iff.mpr ⟨u⁻¹, by simp [mul_assoc]⟩
  exact exists_conj_commutator_of_mul_eq_isConj ⟨x', y', z', hmul, hcx, hcy.trans hy_conj, hcz⟩

/-- If `G` is `(k, k, m, r)`-quasi-Burnside (transported to `ZMod (Nat.lcm (Nat.lcm k k) m)`),
then `G` is `(k, m, r)`-quasi-Honda. -/
theorem isParamsQuasiHonda_of_isParamsQuasiBurnside {G : Type u} [Group G] {k m : ℕ}
    {r : (ZMod (Nat.lcm k m))ˣ}
    (h : IsParamsQuasiBurnside G k k m (ZMod.unitsMap (by rw [Nat.lcm_self]) r)) :
    IsParamsQuasiHonda G k m r := by
  have h1 := h.isParamsQuasiHonda
  have hcomp : ZMod.unitsMap (by rw [Nat.lcm_self] : Nat.lcm k m ∣ Nat.lcm (Nat.lcm k k) m)
      (ZMod.unitsMap (by rw [Nat.lcm_self] : Nat.lcm (Nat.lcm k k) m ∣ Nat.lcm k m) r) = r := by
    rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, ZMod.unitsMap_self, MonoidHom.id_apply]
  rwa [hcomp] at h1

/-- Every quasi-Burnside group is quasi-Honda. -/
theorem IsQuasiBurnside.isQuasiHonda {G : Type u} [Group G] (hG : IsQuasiBurnside G) :
    IsQuasiHonda G := by
  intro r x u z hxz hx hz
  have hy_eq : x * (u * x⁻¹ * u⁻¹) = z := by rw [← hxz, commutatorElement_def]; simp [mul_assoc]
  have hy_zpow : Subgroup.zpowers (u * x⁻¹ * u⁻¹) = Subgroup.zpowers ((u * x⁻¹ * u⁻¹) ^ r) := by
    have hxinv : Subgroup.zpowers x⁻¹ = Subgroup.zpowers (x⁻¹ ^ r) := by
      simpa only [Subgroup.zpowers_inv, inv_zpow] using hx
    have hm := congrArg (Subgroup.map (MulAut.conj u).toMonoidHom) hxinv
    rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom] at hm
    simpa only [MulAut.conj_apply, map_zpow, conj_zpow, inv_zpow] using hm
  obtain ⟨x', y', z', hmul, hcx, hcy, hcz⟩ := hG r x (u * x⁻¹ * u⁻¹) z hy_eq hx hy_zpow hz
  have hy_conj : IsConj ((u * x⁻¹ * u⁻¹) ^ r) (x ^ r)⁻¹ := by
    rw [conj_zpow, inv_zpow]; exact isConj_iff.mpr ⟨u⁻¹, by simp [mul_assoc]⟩
  exact exists_conj_commutator_of_mul_eq_isConj ⟨x', y', z', hmul, hcx, hcy.trans hy_conj, hcz⟩

private lemma zpow_unit_one_eq {G : Type u} [Group G] {k N : ℕ} {x : G}
    (hk : k ∣ N) (hN : N ≠ 0) (hx : x ^ k = 1) : x ^ ((1 : (ZMod N)ˣ) : ZMod N).val = x := by
  rw [pow_zmod_val_eq_of_pow_eq_one hk hN hx (z := 1) (by simp), zpow_one]

private lemma zpow_unit_neg_one_eq {G : Type u} [Group G] {k N : ℕ} {x : G}
    (hk : k ∣ N) (hN : N ≠ 0) (hx : x ^ k = 1) :
    x ^ ((-1 : (ZMod N)ˣ) : ZMod N).val = x⁻¹ := by
  rw [pow_zmod_val_eq_of_pow_eq_one hk hN hx (z := -1) (by simp), zpow_neg_one]

/-- Every group is `(k, l, m, 1)`-quasi-Burnside. -/
theorem isParamsQuasiBurnside_one (G : Type u) [Group G] (k l m : ℕ) :
    IsParamsQuasiBurnside G k l m 1 := by
  intro x y z hxyz hxk hyl hzm
  let N := Nat.lcm (Nat.lcm k l) m
  by_cases hN : N = 0
  · rw [unit_val_of_eq_zero hN 1, pow_one, pow_one, pow_one]
    exact ⟨x, y, z, hxyz, IsConj.refl _, IsConj.refl _, IsConj.refl _⟩
  · rw [zpow_unit_one_eq (dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left _ m)) hN hxk,
      zpow_unit_one_eq (dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left _ m)) hN hyl,
      zpow_unit_one_eq (Nat.dvd_lcm_right _ m) hN hzm]
    exact ⟨x, y, z, hxyz, IsConj.refl _, IsConj.refl _, IsConj.refl _⟩

/-- Every group is `(k, l, m, -1)`-quasi-Burnside. -/
theorem isParamsQuasiBurnside_neg_one (G : Type u) [Group G] (k l m : ℕ) :
    IsParamsQuasiBurnside G k l m (-1) := by
  intro x y z hxyz hxk hyl hzm
  let N := Nat.lcm (Nat.lcm k l) m
  by_cases hN : N = 0
  · rw [unit_val_of_eq_zero hN (-1), pow_one, pow_one, pow_one]
    exact ⟨x, y, z, hxyz, IsConj.refl _, IsConj.refl _, IsConj.refl _⟩
  · rw [zpow_unit_neg_one_eq (dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left _ m)) hN hxk,
      zpow_unit_neg_one_eq (dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left _ m)) hN hyl,
      zpow_unit_neg_one_eq (Nat.dvd_lcm_right _ m) hN hzm]
    simpa only [zpow_neg_one] using
      exists_mul_eq_isConj_zpow_of_abs_eq_one (r := -1) (Or.inr rfl) hxyz

/-- Every group is `(k, m, 1)`-quasi-Honda. -/
theorem isParamsQuasiHonda_one (G : Type u) [Group G] (k m : ℕ) : IsParamsQuasiHonda G k m 1 := by
  intro x u z hxz hxk hzm
  let N := Nat.lcm k m
  by_cases hN : N = 0
  · exact ⟨u, by rw [unit_val_of_eq_zero hN 1, pow_one, pow_one, hxz]⟩
  · rw [zpow_unit_one_eq (Nat.dvd_lcm_left k m) hN hxk,
      zpow_unit_one_eq (Nat.dvd_lcm_right k m) hN hzm]
    exact ⟨u, by rw [hxz]⟩

/-- Every group is `(k, m, -1)`-quasi-Honda. -/
theorem isParamsQuasiHonda_neg_one (G : Type u) [Group G] (k m : ℕ) :
    IsParamsQuasiHonda G k m (-1) := by
  intro x u z hxz hxk hzm
  let N := Nat.lcm k m
  by_cases hN : N = 0
  · exact ⟨u, by rw [unit_val_of_eq_zero hN (-1), pow_one, pow_one, hxz]⟩
  · rw [zpow_unit_neg_one_eq (Nat.dvd_lcm_left k m) hN hxk,
      zpow_unit_neg_one_eq (Nat.dvd_lcm_right k m) hN hzm]
    exact ⟨x * u, by rw [commutatorElement_inv_mul_eq_inv, hxz]⟩

private lemma pow_eq_one_of_isConj_pow {G : Type u} [Group G] {x x' : G} {k n : ℕ}
    (hx : x ^ k = 1) (hcx : IsConj x' (x ^ n)) : x' ^ k = 1 := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hcx.symm
  rw [conj_pow, ← pow_mul, mul_comm, pow_mul, hx, one_pow, mul_one, mul_inv_cancel]

private lemma pow_zmod_mul_val_eq {G : Type u} [Group G] {k N : ℕ} {x : G}
    (hk : k ∣ N) (hN : N ≠ 0) (hx : x ^ k = 1) (r s : (ZMod N)ˣ) :
    x ^ ((r * s : (ZMod N)ˣ) : ZMod N).val = (x ^ (r : ZMod N).val) ^ (s : ZMod N).val := by
  have : NeZero N := ⟨hN⟩
  rw [← pow_mul, ← zpow_natCast, ← zpow_natCast]
  exact zpow_eq_zpow_of_zmod_eq hk hx (by push_cast; simp)

private lemma isParamsQuasiHonda_mul {G : Type u} [Group G] {k m : ℕ}
    {r s : (ZMod (Nat.lcm k m))ˣ}
    (hr : IsParamsQuasiHonda G k m r) (hs : IsParamsQuasiHonda G k m s) :
    IsParamsQuasiHonda G k m (r * s) := by
  let N := Nat.lcm k m
  by_cases hN : N = 0
  · intro x u z hxz _ _; exact ⟨u, by rw [unit_val_of_eq_zero hN (r * s), pow_one, pow_one, hxz]⟩
  · intro x u z hxz hxk hzm
    obtain ⟨w₁, hw₁⟩ := hr x u z hxz hxk hzm
    obtain ⟨c, hc⟩ := isConj_iff.mp hw₁.symm
    let x₁ := x ^ (r : ZMod N).val
    let z₁ := c * z ^ (r : ZMod N).val * c⁻¹
    have hx₁k : x₁ ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hxk, one_pow]
    have hz₁m : z₁ ^ m = 1 := pow_eq_one_of_isConj_pow (n := (r : ZMod N).val) hzm
      (isConj_iff.mpr ⟨c⁻¹, by simp [z₁, mul_assoc]⟩)
    obtain ⟨w₂, hw₂⟩ := hs x₁ w₁ z₁ hc.symm hx₁k hz₁m
    have hpowx := pow_zmod_mul_val_eq (Nat.dvd_lcm_left k m) hN hxk r s
    have hpowz := pow_zmod_mul_val_eq (Nat.dvd_lcm_right k m) hN hzm r s
    have hcz : IsConj (z₁ ^ (s : ZMod N).val) (z ^ ((r * s : (ZMod N)ˣ) : ZMod N).val) := by
      rw [hpowz]; dsimp [z₁]; rw [conj_pow]; exact isConj_iff.mpr ⟨c⁻¹, by simp [mul_assoc]⟩
    exact ⟨w₂, hpowx ▸ hw₂.trans hcz⟩

private lemma isParamsQuasiBurnside_mul {G : Type u} [Group G] {k l m : ℕ}
    {r s : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ}
    (hr : IsParamsQuasiBurnside G k l m r) (hs : IsParamsQuasiBurnside G k l m s) :
    IsParamsQuasiBurnside G k l m (r * s) := by
  let N := Nat.lcm (Nat.lcm k l) m
  by_cases hN : N = 0
  · intro x y z hxyz _ _ _
    rw [unit_val_of_eq_zero hN (r * s), pow_one, pow_one, pow_one]
    exact ⟨x, y, z, hxyz, IsConj.refl _, IsConj.refl _, IsConj.refl _⟩
  · intro x y z hxyz hxk hyl hzm
    obtain ⟨x₁, y₁, z₁, hmul₁, hcx₁, hcy₁, hcz₁⟩ := hr x y z hxyz hxk hyl hzm
    obtain ⟨x₂, y₂, z₂, hmul₂, hcx₂, hcy₂, hcz₂⟩ := hs x₁ y₁ z₁ hmul₁
      (pow_eq_one_of_isConj_pow hxk hcx₁) (pow_eq_one_of_isConj_pow hyl hcy₁)
      (pow_eq_one_of_isConj_pow hzm hcz₁)
    refine ⟨x₂, y₂, z₂, hmul₂, ?_, ?_, ?_⟩
    · rw [pow_zmod_mul_val_eq (dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left _ m)) hN hxk r s]
      exact hcx₂.trans (hcx₁.pow _)
    · rw [pow_zmod_mul_val_eq (dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left _ m)) hN hyl r s]
      exact hcy₂.trans (hcy₁.pow _)
    · rw [pow_zmod_mul_val_eq (Nat.dvd_lcm_right _ m) hN hzm r s]
      exact hcz₂.trans (hcz₁.pow _)

private lemma subgroup_inv_mem_of_finite {A : Type*} [Group A] [Finite A]
    (P : A → Prop) (h1 : P 1) (hmul : ∀ {a b}, P a → P b → P (a * b))
    {a : A} (ha : P a) : P a⁻¹ := by
  have hpow : ∀ n : ℕ, P (a ^ n) := fun n ↦ by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul ih ha
  have hpos : 0 < orderOf a := (isOfFinOrder_of_finite a).orderOf_pos
  have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  exact hinv ▸ hpow (orderOf a - 1)

/-- The subgroup of units `r ∈ (ZMod (Nat.lcm k m))ˣ` for which `G` is
`(k, m, r)`-quasi-Honda. -/
def quasiHondaMultipliers (G : Type u) [Group G] (k m : ℕ) :
    Subgroup (ZMod (Nat.lcm k m))ˣ where
  carrier := {r | IsParamsQuasiHonda G k m r}
  one_mem' := isParamsQuasiHonda_one G k m
  mul_mem' := isParamsQuasiHonda_mul
  inv_mem' := subgroup_inv_mem_of_finite (IsParamsQuasiHonda G k m)
    (isParamsQuasiHonda_one G k m) isParamsQuasiHonda_mul

@[simp] theorem mem_quasiHondaMultipliers_iff {G : Type u} [Group G] {k m : ℕ}
    {r : (ZMod (Nat.lcm k m))ˣ} :
    r ∈ quasiHondaMultipliers G k m ↔ IsParamsQuasiHonda G k m r := Iff.rfl

/-- `-1` always lies in `quasiHondaMultipliers G k m`. -/
theorem neg_one_mem_quasiHondaMultipliers (G : Type u) [Group G] (k m : ℕ) :
    (-1 : (ZMod (Nat.lcm k m))ˣ) ∈ quasiHondaMultipliers G k m :=
  isParamsQuasiHonda_neg_one G k m

/-- The subgroup of units `r ∈ (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ` for which `G` is
`(k, l, m, r)`-quasi-Burnside. -/
def quasiBurnsideMultipliers (G : Type u) [Group G] (k l m : ℕ) :
    Subgroup (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ where
  carrier := {r | IsParamsQuasiBurnside G k l m r}
  one_mem' := isParamsQuasiBurnside_one G k l m
  mul_mem' := isParamsQuasiBurnside_mul
  inv_mem' := subgroup_inv_mem_of_finite (IsParamsQuasiBurnside G k l m)
    (isParamsQuasiBurnside_one G k l m) isParamsQuasiBurnside_mul

@[simp] theorem mem_quasiBurnsideMultipliers_iff {G : Type u} [Group G] {k l m : ℕ}
    {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ} :
    r ∈ quasiBurnsideMultipliers G k l m ↔ IsParamsQuasiBurnside G k l m r := Iff.rfl

/-- `-1` always lies in `quasiBurnsideMultipliers G k l m`. -/
theorem neg_one_mem_quasiBurnsideMultipliers (G : Type u) [Group G] (k l m : ℕ) :
    (-1 : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ) ∈ quasiBurnsideMultipliers G k l m :=
  isParamsQuasiBurnside_neg_one G k l m

/-! ### Torsion Subsets and Conjugacy Class Triples -/

/-- The subset `G[n] = {g ∈ G | g ^ n = 1}` of elements whose `n`-th power is `1`. -/
@[expose] def torsionSubset (G : Type u) [Group G] (n : ℕ) : Set G := {g : G | g ^ n = 1}
/-- Unfolding lemma for `torsionSubset`. -/
theorem torsionSubset_def (G : Type u) [Group G] (n : ℕ) :
    torsionSubset G n = {g : G | g ^ n = 1} := rfl
@[simp] theorem mem_torsionSubset_iff {G : Type u} [Group G] {n : ℕ} {g : G} :
    g ∈ torsionSubset G n ↔ g ^ n = 1 := Iff.rfl

/-- The subset `G[n]⁰ = G[n] \ {1}` of non-identity elements whose `n`-th power is `1`. -/
@[expose] def torsionSubsetNonOne (G : Type u) [Group G] (n : ℕ) : Set G :=
  torsionSubset G n \ {1}
/-- Unfolding lemma for `torsionSubsetNonOne`. -/
theorem torsionSubsetNonOne_def (G : Type u) [Group G] (n : ℕ) :
    torsionSubsetNonOne G n = torsionSubset G n \ {1} := rfl
@[simp] theorem mem_torsionSubsetNonOne_iff {G : Type u} [Group G] {n : ℕ} {g : G} :
    g ∈ torsionSubsetNonOne G n ↔ g ^ n = 1 ∧ g ≠ 1 := Iff.rfl

/-- The set `B_G` of triples `(C, D, E)` of non-trivial conjugacy classes in `G` with
`C ⊆ G[k]⁰`, `D ⊆ G[l]⁰`, `E ⊆ G[m]⁰`, and `1 ∈ C * D * E`. -/
@[expose] def burnsideClassTriples (G : Type u) [Group G] (k l m : ℕ) :
    Set (ConjClasses G × ConjClasses G × ConjClasses G) :=
  {t | (∃ c ∈ t.1.carrier, ∃ d ∈ t.2.1.carrier, ∃ e ∈ t.2.2.carrier, c * d * e = 1) ∧
    t.1.carrier ⊆ torsionSubsetNonOne G k ∧ t.2.1.carrier ⊆ torsionSubsetNonOne G l ∧
    t.2.2.carrier ⊆ torsionSubsetNonOne G m}
/-- Unfolding lemma for `burnsideClassTriples`. -/
theorem burnsideClassTriples_def (G : Type u) [Group G] (k l m : ℕ) :
    burnsideClassTriples G k l m =
      {t | (∃ c ∈ t.1.carrier, ∃ d ∈ t.2.1.carrier, ∃ e ∈ t.2.2.carrier, c * d * e = 1) ∧
        t.1.carrier ⊆ torsionSubsetNonOne G k ∧ t.2.1.carrier ⊆ torsionSubsetNonOne G l ∧
        t.2.2.carrier ⊆ torsionSubsetNonOne G m} := rfl
@[simp] theorem mem_burnsideClassTriples_iff {G : Type u} [Group G] {k l m : ℕ}
    {C D E : ConjClasses G} :
    (C, D, E) ∈ burnsideClassTriples G k l m ↔
      (∃ c ∈ C.carrier, ∃ d ∈ D.carrier, ∃ e ∈ E.carrier, c * d * e = 1) ∧
        C.carrier ⊆ torsionSubsetNonOne G k ∧ D.carrier ⊆ torsionSubsetNonOne G l ∧
        E.carrier ⊆ torsionSubsetNonOne G m := Iff.rfl

/-- Raising a conjugacy class `C : ConjClasses G` to the power `(r : ZMod N).val` for a unit
`r : (ZMod N)ˣ`. -/
@[expose] def conjClassPowUnit {G : Type u} [Group G] {N : ℕ} (C : ConjClasses G)
    (r : (ZMod N)ˣ) : ConjClasses G :=
  Quotient.lift (fun c : G ↦ ConjClasses.mk (c ^ (r : ZMod N).val))
    (fun _ _ (h : IsConj _ _) ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (h.pow _)) C
/-- Unfolding lemma for `conjClassPowUnit`. -/
theorem conjClassPowUnit_def {G : Type u} [Group G] {N : ℕ} (C : ConjClasses G)
    (r : (ZMod N)ˣ) : conjClassPowUnit C r =
      Quotient.lift (fun c : G ↦ ConjClasses.mk (c ^ (r : ZMod N).val))
        (fun _ _ (h : IsConj _ _) ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (h.pow _)) C := rfl
@[simp] theorem conjClassPowUnit_mk {G : Type u} [Group G] {N : ℕ} (c : G) (r : (ZMod N)ˣ) :
    conjClassPowUnit (ConjClasses.mk c) r = ConjClasses.mk (c ^ (r : ZMod N).val) := rfl

/-- Raising a conjugacy class in `G[k]⁰` to a unit `r : (ZMod N)ˣ` with `k ∣ N` stays in
`G[k]⁰`. -/
theorem conjClassPowUnit_carrier_subset_torsionSubsetNonOne {G : Type u} [Group G] {k N : ℕ}
    (hk : k ∣ N) {C : ConjClasses G} (hC : C.carrier ⊆ torsionSubsetNonOne G k)
    (r : (ZMod N)ˣ) : (conjClassPowUnit C r).carrier ⊆ torsionSubsetNonOne G k := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C
  have hc : c ∈ torsionSubsetNonOne G k := hC ConjClasses.mem_carrier_mk
  intro x hx
  rw [conjClassPowUnit_mk, ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
    ConjClasses.mk_eq_mk_iff_isConj] at hx
  obtain ⟨g, rfl⟩ := isConj_iff.mp hx
  rw [mem_torsionSubsetNonOne_iff]
  refine ⟨by rw [conj_pow, ← pow_mul, mul_comm, pow_mul, hc.1, one_pow, mul_one, mul_inv_cancel],
    fun heq ↦ ?_⟩
  have hpow : c ^ (r : ZMod N).val = 1 := by
    simpa [mul_assoc] using congrArg (fun a ↦ g⁻¹ * a * g) heq
  by_cases hN : N = 0
  · rw [unit_val_of_eq_zero hN r, pow_one] at hpow; exact hc.2 hpow
  · have : NeZero N := ⟨hN⟩
    have hcast : ((((r : ZMod N).val * ((r⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℕ) : ℤ) : ZMod N) =
        ((1 : ℤ) : ZMod N) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; simp
    have h1 : c ^ ((r : ZMod N).val * ((r⁻¹ : (ZMod N)ˣ) : ZMod N).val) = c := by
      rw [← zpow_natCast]; exact (zpow_eq_zpow_of_zmod_eq hk hc.1 hcast).trans (zpow_one c)
    rw [pow_mul, hpow, one_pow] at h1; exact hc.2 h1.symm

/-- The set `M_G` of units `r ∈ (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ` preserving
`burnsideClassTriples G k l m`. -/
@[expose] def burnsideMultipliers (G : Type u) [Group G] (k l m : ℕ) :
    Set (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ :=
  {r | ∀ C D E : ConjClasses G, (C, D, E) ∈ burnsideClassTriples G k l m →
    (conjClassPowUnit C r, conjClassPowUnit D r, conjClassPowUnit E r) ∈
      burnsideClassTriples G k l m}
/-- Unfolding lemma for `burnsideMultipliers`. -/
theorem burnsideMultipliers_def (G : Type u) [Group G] (k l m : ℕ) : burnsideMultipliers G k l m =
    {r | ∀ C D E : ConjClasses G, (C, D, E) ∈ burnsideClassTriples G k l m →
      (conjClassPowUnit C r, conjClassPowUnit D r, conjClassPowUnit E r) ∈
        burnsideClassTriples G k l m} := rfl
@[simp] theorem mem_burnsideMultipliers_iff {G : Type u} [Group G] {k l m : ℕ}
    {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ} : r ∈ burnsideMultipliers G k l m ↔
      ∀ C D E : ConjClasses G, (C, D, E) ∈ burnsideClassTriples G k l m →
        (conjClassPowUnit C r, conjClassPowUnit D r, conjClassPowUnit E r) ∈
          burnsideClassTriples G k l m := Iff.rfl

/-- Equivalent symmetric formulation of `(k, l, m, r)`-quasi-Burnside in terms of triples
`c * d * e = 1`. -/
theorem isParamsQuasiBurnside_iff_forall_mul_eq_one {G : Type u} [Group G] {k l m : ℕ}
    {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ} :
    IsParamsQuasiBurnside G k l m r ↔
      ∀ c d e : G, c * d * e = 1 → c ^ k = 1 → d ^ l = 1 → e ^ m = 1 →
        ∃ c' d' e' : G, c' * d' * e' = 1 ∧
          IsConj c' (c ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val) ∧
          IsConj d' (d ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val) ∧
          IsConj e' (e ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val) := by
  have inv_conj : ∀ {a b : G} {n : ℕ}, IsConj a ((b⁻¹) ^ n) → IsConj a⁻¹ (b ^ n) := by
    intro a b n h; rw [inv_pow] at h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨g, by simpa [mul_assoc] using congrArg Inv.inv hg⟩
  constructor
  · intro h c d e hcde hck hdl hem
    obtain ⟨c', d', z', hmul, hcc, hcd', hcz⟩ :=
      h c d e⁻¹ (eq_inv_of_mul_eq_one_left hcde) hck hdl (by rw [inv_pow, hem, inv_one])
    exact ⟨c', d', (z')⁻¹, by rw [← hmul, mul_inv_cancel], hcc, hcd', inv_conj hcz⟩
  · intro h x y z hxyz hxk hyl hzm
    obtain ⟨c', d', e', hmul, hcx, hcy, hce⟩ :=
      h x y z⁻¹ (by rw [hxyz, mul_inv_cancel]) hxk hyl (by rw [inv_pow, hzm, inv_one])
    exact ⟨c', d', (e')⁻¹, eq_inv_of_mul_eq_one_left hmul, hcx, hcy, inv_conj hce⟩

/-- A group `G` is `(k, l, m, r)`-quasi-Burnside if and only if `r ∈ burnsideMultipliers
G k l m`. -/
theorem isParamsQuasiBurnside_iff_mem_burnsideMultipliers {G : Type u} [Group G] {k l m : ℕ}
    {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ} :
    IsParamsQuasiBurnside G k l m r ↔ r ∈ burnsideMultipliers G k l m := by
  rw [isParamsQuasiBurnside_iff_forall_mul_eq_one, mem_burnsideMultipliers_iff]
  let N := Nat.lcm (Nat.lcm k l) m
  constructor
  · intro h C D E ⟨⟨c, hcC, d, hdD, e, heE, hcde⟩, hCk, hDl, hEm⟩
    obtain ⟨c', d', e', hcde', hcc', hdd', hee'⟩ :=
      h c d e hcde (hCk hcC).1 (hDl hdD).1 (hEm heE).1
    have hCeq : C = ConjClasses.mk c := (ConjClasses.mem_carrier_iff_mk_eq.mp hcC).symm
    have hDeq : D = ConjClasses.mk d := (ConjClasses.mem_carrier_iff_mk_eq.mp hdD).symm
    have hEeq : E = ConjClasses.mk e := (ConjClasses.mem_carrier_iff_mk_eq.mp heE).symm
    refine ⟨⟨c', ?_, d', ?_, e', ?_, hcde'⟩,
      conjClassPowUnit_carrier_subset_torsionSubsetNonOne
        (dvd_trans (Nat.dvd_lcm_left k l) (Nat.dvd_lcm_left _ m)) hCk r,
      conjClassPowUnit_carrier_subset_torsionSubsetNonOne
        (dvd_trans (Nat.dvd_lcm_right k l) (Nat.dvd_lcm_left _ m)) hDl r,
      conjClassPowUnit_carrier_subset_torsionSubsetNonOne (Nat.dvd_lcm_right _ m) hEm r⟩
    · rw [hCeq, conjClassPowUnit_mk, ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
        ConjClasses.mk_eq_mk_iff_isConj]; exact hcc'.symm
    · rw [hDeq, conjClassPowUnit_mk, ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
        ConjClasses.mk_eq_mk_iff_isConj]; exact hdd'.symm
    · rw [hEeq, conjClassPowUnit_mk, ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
        ConjClasses.mk_eq_mk_iff_isConj]; exact hee'.symm
  · intro h c d e hcde hck hdl hem
    by_cases hc1 : c = 1
    · subst hc1; rw [one_mul] at hcde
      exact ⟨1, d ^ (r : ZMod N).val, (d ^ (r : ZMod N).val)⁻¹, by simp, by simp,
        IsConj.refl _, by rw [eq_inv_of_mul_eq_one_right hcde, inv_pow]⟩
    · by_cases hd1 : d = 1
      · subst hd1; rw [mul_one] at hcde
        exact ⟨c ^ (r : ZMod N).val, 1, (c ^ (r : ZMod N).val)⁻¹, by simp, IsConj.refl _,
          by simp, by rw [eq_inv_of_mul_eq_one_right hcde, inv_pow]⟩
      · by_cases he1 : e = 1
        · subst he1; rw [mul_one] at hcde
          exact ⟨c ^ (r : ZMod N).val, (c ^ (r : ZMod N).val)⁻¹, 1, by simp, IsConj.refl _,
            by rw [eq_inv_of_mul_eq_one_right hcde, inv_pow], by simp⟩
        · have hsub : ∀ {g : G} {n : ℕ}, g ^ n = 1 → g ≠ 1 →
              (ConjClasses.mk g).carrier ⊆ torsionSubsetNonOne G n := by
            intro g n hgn hg1 x hx
            rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj] at hx
            obtain ⟨u, rfl⟩ := isConj_iff.mp hx
            rw [mem_torsionSubsetNonOne_iff]
            exact ⟨by rw [conj_pow, hgn, mul_one, mul_inv_cancel], fun hu ↦ hg1 <| by
              simpa [mul_assoc] using congrArg (fun a ↦ u⁻¹ * a * u) hu⟩
          obtain ⟨⟨c', hc', d', hd', e', he', hcde'⟩, _, _, _⟩ :=
            h (ConjClasses.mk c) (ConjClasses.mk d) (ConjClasses.mk e)
              ⟨⟨c, ConjClasses.mem_carrier_mk, d, ConjClasses.mem_carrier_mk,
                e, ConjClasses.mem_carrier_mk, hcde⟩,
                hsub hck hc1, hsub hdl hd1, hsub hem he1⟩
          dsimp only at hc' hd' he'
          rw [conjClassPowUnit_mk, ConjClasses.mem_carrier_iff_mk_eq, eq_comm,
            ConjClasses.mk_eq_mk_iff_isConj] at hc' hd' he'
          exact ⟨c', d', e', hcde', hc'.symm, hd'.symm, he'.symm⟩

/-- The set `burnsideMultipliers G k l m` equals the underlying set of the subgroup
`quasiBurnsideMultipliers G k l m`. -/
theorem burnsideMultipliers_eq_quasiBurnsideMultipliers (G : Type u) [Group G] (k l m : ℕ) :
    burnsideMultipliers G k l m = (quasiBurnsideMultipliers G k l m : Set _) := by
  ext r
  rw [SetLike.mem_coe, mem_quasiBurnsideMultipliers_iff,
    isParamsQuasiBurnside_iff_mem_burnsideMultipliers]

/-! ### Chinese Remainder Criterion and `r^*` -/

private lemma totient_gcd_mul_totient_lcm {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (Nat.gcd k m).totient * (Nat.lcm k m).totient = k.totient * m.totient := by
  have hk_ne : k ≠ 0 := by omega
  have hm_ne : m ≠ 0 := by omega
  let d := Nat.gcd k m; let L := Nat.lcm k m
  have hd_ne : d ≠ 0 := Nat.gcd_ne_zero_left hk_ne
  have hL_ne : L ≠ 0 := Nat.lcm_ne_zero hk_ne hm_ne
  have hpf_d : d.primeFactors = k.primeFactors ∩ m.primeFactors := by
    ext p; simp only [Nat.mem_primeFactors, d, Finset.mem_inter, ne_eq, hd_ne, not_false_eq_true,
      and_true, hk_ne, hm_ne, Nat.dvd_gcd_iff]; tauto
  have hpf_L : L.primeFactors = k.primeFactors ∪ m.primeFactors := by
    ext p; simp only [Nat.mem_primeFactors, L, Finset.mem_union, ne_eq, hL_ne, not_false_eq_true,
      and_true, hk_ne, hm_ne]
    exact ⟨fun ⟨hp, hpL⟩ ↦ (hp.dvd_mul.mp (hpL.trans (Nat.lcm_dvd_mul k m))).imp
      (⟨hp, ·⟩) (⟨hp, ·⟩), fun h ↦ h.elim (fun ⟨hp, hpk⟩ ↦ ⟨hp, hpk.trans (Nat.dvd_lcm_left k m)⟩)
        (fun ⟨hp, hpm⟩ ↦ ⟨hp, hpm.trans (Nat.dvd_lcm_right k m)⟩)⟩
  have hQ : ((d.totient * L.totient : ℕ) : ℚ) = ((k.totient * m.totient : ℕ) : ℚ) := by
    push_cast
    rw [Nat.totient_eq_mul_prod_factors d, Nat.totient_eq_mul_prod_factors L,
      Nat.totient_eq_mul_prod_factors k, Nat.totient_eq_mul_prod_factors m, hpf_d, hpf_L]
    have hprod : (∏ p ∈ k.primeFactors ∪ m.primeFactors, (1 - (p : ℚ)⁻¹)) *
          (∏ p ∈ k.primeFactors ∩ m.primeFactors, (1 - (p : ℚ)⁻¹)) =
        (∏ p ∈ k.primeFactors, (1 - (p : ℚ)⁻¹)) * (∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹)) :=
      Finset.prod_union_inter
    have hdl : (d : ℚ) * (L : ℚ) = (k : ℚ) * (m : ℚ) := by exact_mod_cast Nat.gcd_mul_lcm k m
    calc (d : ℚ) * (∏ p ∈ k.primeFactors ∩ m.primeFactors, (1 - (p : ℚ)⁻¹)) *
          ((L : ℚ) * (∏ p ∈ k.primeFactors ∪ m.primeFactors, (1 - (p : ℚ)⁻¹)))
        = ((d : ℚ) * (L : ℚ)) * ((∏ p ∈ k.primeFactors ∪ m.primeFactors, (1 - (p : ℚ)⁻¹)) *
            (∏ p ∈ k.primeFactors ∩ m.primeFactors, (1 - (p : ℚ)⁻¹))) := by ring
      _ = (k : ℚ) * (∏ p ∈ k.primeFactors, (1 - (p : ℚ)⁻¹)) *
            ((m : ℚ) * (∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹))) := by rw [hdl, hprod]; ring
  exact_mod_cast hQ

private lemma natCast_val_eq_coe_unitsMap {d N : ℕ} [NeZero N] (hd : d ∣ N) (a : (ZMod N)ˣ) :
    ((a : ZMod N).val : ZMod d) = ((ZMod.unitsMap hd a : (ZMod d)ˣ) : ZMod d) := by
  rw [ZMod.unitsMap_val]
  conv_rhs => rw [← ZMod.natCast_zmod_val (a : ZMod N), ZMod.cast_natCast hd]

/-- The natural projection `(ZMod (Nat.lcm k m))ˣ → (ZMod k)ˣ × (ZMod m)ˣ` is bijective if and
only if `Nat.gcd k m ≤ 2` (assuming `1 ≤ k` and `1 ≤ m`). -/
theorem bijective_unitsMap_pair_iff {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Function.Bijective (fun a : (ZMod (Nat.lcm k m))ˣ ↦
      (ZMod.unitsMap (Nat.dvd_lcm_left k m) a, ZMod.unitsMap (Nat.dvd_lcm_right k m) a)) ↔
      Nat.gcd k m ≤ 2 := by
  have hk_ne : k ≠ 0 := by omega
  have hm_ne : m ≠ 0 := by omega
  have hL_ne : Nat.lcm k m ≠ 0 := Nat.lcm_ne_zero hk_ne hm_ne
  have : NeZero k := ⟨hk_ne⟩
  have : NeZero m := ⟨hm_ne⟩
  have : NeZero (Nat.lcm k m) := ⟨hL_ne⟩
  have hinj : Function.Injective (fun a : (ZMod (Nat.lcm k m))ˣ ↦
      (ZMod.unitsMap (Nat.dvd_lcm_left k m) a, ZMod.unitsMap (Nat.dvd_lcm_right k m) a)) := by
    intro a b hab
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab
    dsimp only at h1 h2
    have hcast1 : ((a : ZMod (Nat.lcm k m)).val : ZMod k) =
        ((b : ZMod (Nat.lcm k m)).val : ZMod k) := by
      rw [natCast_val_eq_coe_unitsMap (Nat.dvd_lcm_left k m) a,
        natCast_val_eq_coe_unitsMap (Nat.dvd_lcm_left k m) b, h1]
    have hcast2 : ((a : ZMod (Nat.lcm k m)).val : ZMod m) =
        ((b : ZMod (Nat.lcm k m)).val : ZMod m) := by
      rw [natCast_val_eq_coe_unitsMap (Nat.dvd_lcm_right k m) a,
        natCast_val_eq_coe_unitsMap (Nat.dvd_lcm_right k m) b, h2]
    rw [ZMod.natCast_eq_natCast_iff] at hcast1 hcast2
    have hlcm := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨hcast1, hcast2⟩
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hlcm
    exact Units.ext hlcm
  rw [Fintype.bijective_iff_injective_and_card, and_iff_right hinj, Fintype.card_prod,
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    ← totient_gcd_mul_totient_lcm hk hm]
  have hpos : 0 < (Nat.lcm k m).totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hL_ne)
  have heq : (Nat.lcm k m).totient = (Nat.gcd k m).totient * (Nat.lcm k m).totient ↔
      (Nat.gcd k m).totient = 1 := by
    nth_rw 1 [← one_mul (Nat.lcm k m).totient]; rw [Nat.mul_left_inj hpos.ne', eq_comm]
  rw [heq, Nat.totient_eq_one_iff]
  have hgcd_pos : 0 < Nat.gcd k m := Nat.gcd_pos_of_pos_left m hk
  omega

/-- When `1 ≤ k`, `1 ≤ m`, and `Nat.gcd k m ≤ 2`, `rStar hk hm hgcd r` (written `r^*`) is
the unique unit in `(ZMod (Nat.lcm k m))ˣ` congruent to `r` modulo `k` and to `-r` modulo `m`. -/
@[expose] noncomputable def rStar {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hgcd : Nat.gcd k m ≤ 2)
    (r : (ZMod (Nat.lcm k m))ˣ) : (ZMod (Nat.lcm k m))ˣ :=
  (Equiv.ofBijective _ ((bijective_unitsMap_pair_iff hk hm).mpr hgcd)).symm
    (ZMod.unitsMap (Nat.dvd_lcm_left k m) r, -ZMod.unitsMap (Nat.dvd_lcm_right k m) r)
/-- Unfolding lemma for `rStar`. -/
theorem rStar_def {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hgcd : Nat.gcd k m ≤ 2)
    (r : (ZMod (Nat.lcm k m))ˣ) : rStar hk hm hgcd r =
      (Equiv.ofBijective _ ((bijective_unitsMap_pair_iff hk hm).mpr hgcd)).symm
        (ZMod.unitsMap (Nat.dvd_lcm_left k m) r, -ZMod.unitsMap (Nat.dvd_lcm_right k m) r) := rfl
@[simp] theorem unitsMap_dvd_lcm_left_rStar {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hgcd : Nat.gcd k m ≤ 2) (r : (ZMod (Nat.lcm k m))ˣ) :
    ZMod.unitsMap (Nat.dvd_lcm_left k m) (rStar hk hm hgcd r) =
      ZMod.unitsMap (Nat.dvd_lcm_left k m) r :=
  congrArg Prod.fst
    ((Equiv.ofBijective _ ((bijective_unitsMap_pair_iff hk hm).mpr hgcd)).apply_symm_apply
      (ZMod.unitsMap (Nat.dvd_lcm_left k m) r, -ZMod.unitsMap (Nat.dvd_lcm_right k m) r))
@[simp] theorem unitsMap_dvd_lcm_right_rStar {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hgcd : Nat.gcd k m ≤ 2) (r : (ZMod (Nat.lcm k m))ˣ) :
    ZMod.unitsMap (Nat.dvd_lcm_right k m) (rStar hk hm hgcd r) =
      -ZMod.unitsMap (Nat.dvd_lcm_right k m) r :=
  congrArg Prod.snd
    ((Equiv.ofBijective _ ((bijective_unitsMap_pair_iff hk hm).mpr hgcd)).apply_symm_apply
      (ZMod.unitsMap (Nat.dvd_lcm_left k m) r, -ZMod.unitsMap (Nat.dvd_lcm_right k m) r))

/-- Uniqueness characterization of `rStar`. -/
theorem rStar_eq_iff {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hgcd : Nat.gcd k m ≤ 2)
    {r s : (ZMod (Nat.lcm k m))ˣ} : rStar hk hm hgcd r = s ↔
      ZMod.unitsMap (Nat.dvd_lcm_left k m) s = ZMod.unitsMap (Nat.dvd_lcm_left k m) r ∧
        ZMod.unitsMap (Nat.dvd_lcm_right k m) s = -ZMod.unitsMap (Nat.dvd_lcm_right k m) r := by
  let e := Equiv.ofBijective _ ((bijective_unitsMap_pair_iff hk hm).mpr hgcd)
  constructor
  · rintro rfl
    exact ⟨unitsMap_dvd_lcm_left_rStar hk hm hgcd r, unitsMap_dvd_lcm_right_rStar hk hm hgcd r⟩
  · rintro ⟨h1, h2⟩; apply e.injective; dsimp [e]; rw [Prod.ext_iff]
    exact ⟨(unitsMap_dvd_lcm_left_rStar hk hm hgcd r).trans h1.symm,
      (unitsMap_dvd_lcm_right_rStar hk hm hgcd r).trans h2.symm⟩

private lemma unitsMap_neg {a b : ℕ} (h : a ∣ b) (u : (ZMod b)ˣ) :
    ZMod.unitsMap h (-u) = -ZMod.unitsMap h u := by
  ext; rw [ZMod.unitsMap_val, Units.val_neg, Units.val_neg, ZMod.unitsMap_val]
  change ZMod.castHom h (ZMod a) (-u : ZMod b) = -(ZMod.castHom h (ZMod a) (u : ZMod b))
  exact map_neg _ _

/-- Factorization `r^* = 1^* * r`. -/
theorem rStar_mul_one {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hgcd : Nat.gcd k m ≤ 2)
    (r : (ZMod (Nat.lcm k m))ˣ) : rStar hk hm hgcd r = rStar hk hm hgcd 1 * r := by
  rw [rStar_eq_iff]; simp
@[simp] theorem rStar_one_mul {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hgcd : Nat.gcd k m ≤ 2)
    (r : (ZMod (Nat.lcm k m))ˣ) : rStar hk hm hgcd 1 * r = rStar hk hm hgcd r :=
  (rStar_mul_one hk hm hgcd r).symm
@[simp] theorem rStar_rStar {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hgcd : Nat.gcd k m ≤ 2)
    (r : (ZMod (Nat.lcm k m))ˣ) : rStar hk hm hgcd (rStar hk hm hgcd r) = r := by
  rw [rStar_eq_iff]; simp
@[simp] theorem rStar_neg {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hgcd : Nat.gcd k m ≤ 2)
    (r : (ZMod (Nat.lcm k m))ˣ) : rStar hk hm hgcd (-r) = -rStar hk hm hgcd r := by
  rw [rStar_eq_iff]; simp [unitsMap_neg]

/-- If `Nat.gcd k m ≤ 2` (`1 ≤ k`, `1 ≤ m`) and `r ∈ {1, -1}`, then every group is
`(k, m, r^*)`-quasi-Honda. -/
theorem isParamsQuasiHonda_rStar (G : Type u) [Group G] {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hgcd : Nat.gcd k m ≤ 2)
    {r : (ZMod (Nat.lcm k m))ˣ} (hr : r = 1 ∨ r = -1) :
    IsParamsQuasiHonda G k m (rStar hk hm hgcd r) := by
  have h1 : IsParamsQuasiHonda G k m (rStar hk hm hgcd 1) := by
    intro x u z hxz hxk hzm
    let N := Nat.lcm k m
    have hN : N ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
    let s := rStar hk hm hgcd 1
    have hx_eq : x ^ (s : ZMod N).val = x :=
      (pow_zmod_val_eq_of_unitsMap_eq (Nat.dvd_lcm_left k m) hN hxk (z := 1)
        (by simp [s])).trans (zpow_one x)
    have hz_eq : z ^ (s : ZMod N).val = z⁻¹ :=
      (pow_zmod_val_eq_of_unitsMap_eq (Nat.dvd_lcm_right k m) hN hzm (z := -1)
        (by simp [s])).trans (zpow_neg_one z)
    refine ⟨u⁻¹, ?_⟩
    rw [hx_eq, hz_eq, commutatorElement_inv_right, ← commutatorElement_inv, hxz]
    exact isConj_iff.mpr ⟨u, by simp [mul_assoc]⟩
  rcases hr with rfl | rfl
  · exact h1
  · rw [rStar_neg, neg_eq_neg_one_mul]
    exact isParamsQuasiHonda_mul (isParamsQuasiHonda_neg_one G k m) h1

end Papers.arxiv_2505_06130
