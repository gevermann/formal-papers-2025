module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, Yang Zhao, "On Bass' conjecture of the small Davenport constant", arXiv:2502.13409,
https://arxiv.org/abs/2502.13409 (DOI: https://doi.org/10.1016/j.jnt.2025.06.009).
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.GroupTheory.PresentedGroup

import PaperLib.GroupTheory.SpecificGroups.MetacyclicFaithfulness

/-!
# The Split Metacyclic Group $G_{m,n}$ and Conjugation Lemmas

This module formalizes the split metacyclic group
$$G_{m,n} = \langle x, y \mid x^m = y^n = 1,\; x^{-1} y x = y^s \rangle$$
with $s^m \equiv 1 \pmod n$ on top of `SplitMetacyclicGroup`, establishes its canonical
isomorphism with `PresentedGroup`, identifies the exceptional group $G_{2,3} \cong D_3$, proves
the arithmetic and conjugation lemmas under the prime-divisor order hypothesis
$\mathrm{ord}_q(s) = m$ for all primes $q \mid n$, and verifies concrete intended-domain
witnesses.

## Main declarations

* `BassMetacyclicGroup.unitMod`, `BassMetacyclicGroup.pow_eq_one_of_orderOf_eq`,
  `BassMetacyclicGroup`, `BassMetacyclicGroup.x`,
  `BassMetacyclicGroup.y`, `BassMetacyclicGroup.normalSubgroup`,
  `BassMetacyclicGroup.actingSubgroup`, `BassMetacyclicGroup.quotientHom`,
  `BassMetacyclicGroup.quotientEquiv`: group carrier, canonical generators, normal cyclic
  subgroup $N = \langle y \rangle$, acting subgroup $K = \langle x \rangle$, and cyclic quotient
  $G_{m,n} / N \cong C_m$.
* `BassMetacyclicGroup.inv_x_mul_y_mul_x`, `BassMetacyclicGroup.conj_x_pow_mem_normalSubgroup`,
  `BassMetacyclicGroup.mul_x_pow_eq`, `BassMetacyclicGroup.exists_x_pow_mul_y_pow`,
  `BassMetacyclicGroup.prod_coset_list`: defining conjugation law, normal forms, and coset list
  product formulas.
* `BassMetacyclicGroup.relators`, `BassMetacyclicGroup.presentedFinite`,
  `BassMetacyclicGroup.presentedEquiv`: presentation bridge identifying
  `PresentedGroup (relators m n s)` with `BassMetacyclicGroup m n s hs`.
* `BassMetacyclicGroup.modEq_one_of_ord_prime`, `BassMetacyclicGroup.gcd_pow_sub_one_eq_one`,
  `BassMetacyclicGroup.isUnit_zpow_sub_one`,
  `BassMetacyclicGroup.pow_eq_one_of_notMem_normalSubgroup`,
  `BassMetacyclicGroup.zpow_eq_one_of_notMem_normalSubgroup`,
  `BassMetacyclicGroup.pow_m_eq_one_of_notMem_normalSubgroup`: divisibility, coprimality, and
  off-subgroup power vanishing under the prime-divisor order condition.
* `BassMetacyclicGroup.mem_of_zpow_pow_mem`, `BassMetacyclicGroup.mem_of_same_coset_zpow_pow`,
  `BassMetacyclicGroup.injOn_zpow_pow_of_ne_one`,
  `BassMetacyclicGroup.zpow_pow_ne_one_of_ne_one`: orbit separation and subgroup membership
  criteria in $N$.
* `BassMetacyclicGroup.G23`, `BassMetacyclicGroup.g23MulEquivDihedralThree`,
  `BassMetacyclicGroup.nonempty_mulEquiv_G23_iff`: canonical $G_{2,3} \cong D_3$ and isomorphism
  characterization $G_{m,n}^\star \cong G_{2,3} \iff m = 2 \land n = 3$.
* `BassMetacyclicGroup.witness23_orderOf_n`, `BassMetacyclicGroup.witness37_orderOf_n`,
  `BassMetacyclicGroup.witness29_orderOf_n`, `BassMetacyclicGroup.witness3_133_orderOf_n`:
  concrete non-degenerate witnesses covering prime, prime-power, and composite $n$.

## Source correspondence

* Guoqing Wang, Yang Zhao, *On Bass' conjecture of the small Davenport constant*,
  `arXiv:2502.13409`:
  * `\label{equation G=Gm,n}`, `\label{equation ordqs=m for each q}`,
    `\label{equation x-ayxa=ysa}`, `\label{equation s m power=1 mod n}`:
    `BassMetacyclicGroup`, `BassMetacyclicGroup.presentedEquiv`,
    `BassMetacyclicGroup.inv_x_mul_y_mul_x`,
    `BassMetacyclicGroup.conj_x_pow_mem_normalSubgroup`,
    `BassMetacyclicGroup.conj_x_zpow_mem_normalSubgroup`.
  * `\label{mequiv1}`: `BassMetacyclicGroup.dvd_prime_sub_one_of_ord_prime`,
    `BassMetacyclicGroup.modEq_one_of_ord_prime`,
    `BassMetacyclicGroup.gcd_pow_sub_one_eq_one`,
    `BassMetacyclicGroup.isUnit_zpow_sub_one`,
    `BassMetacyclicGroup.pow_eq_one_of_notMem_normalSubgroup`,
    `BassMetacyclicGroup.zpow_eq_one_of_notMem_normalSubgroup`,
    `BassMetacyclicGroup.pow_m_eq_one_of_notMem_normalSubgroup`.
  * `\label{basic}`: `BassMetacyclicGroup.mem_of_zpow_pow_mem`,
    `BassMetacyclicGroup.mem_of_same_coset_zpow_pow`,
    `BassMetacyclicGroup.injOn_zpow_pow_of_ne_one`,
    `BassMetacyclicGroup.zpow_pow_ne_one_of_ne_one`.
-/

public section

namespace Papers.arxiv_2502_13409

namespace BassMetacyclicGroup

/-! ### 1. Modular Scaling Unit -/

/-- Explicit unit $s \bmod n \in (\mathbb{Z}/n\mathbb{Z})^\times$ constructed from $m \neq 0$ and
$s^m \equiv 1 \pmod n$, with explicit inverse $s^{m-1} \bmod n$. -/
@[expose] def unitMod (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) : (ZMod n)ˣ where
  val := (s : ZMod n)
  inv := (s : ZMod n) ^ (m - 1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos m), hs]
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos m), hs]

/-- Underlying residue of `BassMetacyclicGroup.unitMod m n s hs` in `ZMod n`. -/
@[simp, grind =]
theorem val_unitMod (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    ((unitMod m n s hs : (ZMod n)ˣ) : ZMod n) = (s : ZMod n) := rfl

/-- Underlying residue of `(BassMetacyclicGroup.unitMod m n s hs)⁻¹` in `ZMod n`. -/
@[simp, grind =]
theorem val_inv_unitMod (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    (((unitMod m n s hs)⁻¹ : (ZMod n)ˣ) : ZMod n) = (s : ZMod n) ^ (m - 1) := rfl

/-- The `m`-th power of `unitMod m n s hs` equals `1` in `(ZMod n)ˣ`. -/
theorem unitMod_pow_eq_one (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    (unitMod m n s hs) ^ m = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, val_unitMod, hs, Units.val_one])

/-- The `m`-th power of `(unitMod m n s hs)⁻¹` equals `1` in `(ZMod n)ˣ`. -/
theorem inv_unitMod_pow_eq_one (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    (unitMod m n s hs)⁻¹ ^ m = 1 := by
  rw [inv_pow, unitMod_pow_eq_one, inv_one]

/-- If `(s : ZMod n)` has multiplicative order `m`, then `(s : ZMod n) ^ m = 1`. -/
theorem pow_eq_one_of_orderOf_eq {m n : ℕ} {s : ℤ} (hord : orderOf (s : ZMod n) = m) :
    (s : ZMod n) ^ m = 1 := by
  rw [← hord, pow_orderOf_eq_one]

/-- The multiplicative order of `unitMod m n s hs` equals `orderOf (s : ZMod n)`. -/
theorem orderOf_unitMod (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    orderOf (unitMod m n s hs) = orderOf (s : ZMod n) :=
  (orderOf_injective (Units.coeHom (ZMod n)) Units.val_injective (unitMod m n s hs)).symm

end BassMetacyclicGroup

/-- **Split metacyclic group $G_{m,n}$** of Bass' conjecture: the semidirect product
$(\mathbb{Z}/n\mathbb{Z}) \rtimes (\mathbb{Z}/m\mathbb{Z})$ with conjugation relation
$x^{-1} y x = y^s$, realized via `SplitMetacyclicGroup n m (unitMod m n s hs)⁻¹`. -/
abbrev BassMetacyclicGroup (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) : Type :=
  SplitMetacyclicGroup n m (BassMetacyclicGroup.unitMod m n s hs)⁻¹
    (BassMetacyclicGroup.inv_unitMod_pow_eq_one m n s hs)

namespace BassMetacyclicGroup

/-! ### 2. Generators, Subgroups, Quotient, and Conjugation Calculus -/

section Basic

/-- Natural-number cardinality of `BassMetacyclicGroup m n s hs`: $|G_{m,n}| = m n$. -/
theorem nat_card (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    Nat.card (BassMetacyclicGroup m n s hs) = m * n := by
  rw [SplitMetacyclicGroup.nat_card, mul_comm]

/-- Canonical acting generator $x$ of `BassMetacyclicGroup m n s hs` of order $m$. -/
@[expose] def x (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    BassMetacyclicGroup m n s hs :=
  SplitMetacyclicGroup.s n m (unitMod m n s hs)⁻¹ (inv_unitMod_pow_eq_one m n s hs)

/-- Unfolding equation for the acting generator `BassMetacyclicGroup.x`. -/
theorem x_def (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    x m n s hs =
      SplitMetacyclicGroup.s n m (unitMod m n s hs)⁻¹ (inv_unitMod_pow_eq_one m n s hs) := rfl

@[simp, grind =]
theorem left_x (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    (x m n s hs).left = 1 := rfl

@[simp, grind =]
theorem right_x (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    (x m n s hs).right = Multiplicative.ofAdd (1 : ZMod m) := rfl

/-- The multiplicative order of `x m n s hs` is `m`. -/
@[simp, grind =]
theorem orderOf_x (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    orderOf (x m n s hs) = m :=
  SplitMetacyclicGroup.orderOf_s n m _ _

/-- The generator `x m n s hs` satisfies `x ^ m = 1`. -/
theorem x_pow_m (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    x m n s hs ^ m = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_x]

/-- Canonical normal-subgroup generator $y$ of `BassMetacyclicGroup m n s hs` of order $n$. -/
@[expose] def y (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    BassMetacyclicGroup m n s hs :=
  SplitMetacyclicGroup.a n m (unitMod m n s hs)⁻¹ (inv_unitMod_pow_eq_one m n s hs)

/-- Unfolding equation for the base generator `BassMetacyclicGroup.y`. -/
theorem y_def (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    y m n s hs =
      SplitMetacyclicGroup.a n m (unitMod m n s hs)⁻¹ (inv_unitMod_pow_eq_one m n s hs) := rfl

@[simp, grind =]
theorem left_y (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    (y m n s hs).left = Multiplicative.ofAdd (1 : ZMod n) := rfl

@[simp, grind =]
theorem right_y (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    (y m n s hs).right = 1 := rfl

/-- The multiplicative order of `y m n s hs` is `n`. -/
@[simp, grind =]
theorem orderOf_y (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    orderOf (y m n s hs) = n :=
  SplitMetacyclicGroup.orderOf_a n m _ _

/-- The generator `y m n s hs` satisfies `y ^ n = 1`. -/
theorem y_pow_n (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    y m n s hs ^ n = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_y]

/-- Normal cyclic subgroup $N = \langle y \rangle \trianglelefteq G_{m,n}$ of order $n$. -/
@[expose] def normalSubgroup (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    Subgroup (BassMetacyclicGroup m n s hs) :=
  SplitMetacyclicGroup.baseSubgroup n m (unitMod m n s hs)⁻¹ (inv_unitMod_pow_eq_one m n s hs)

/-- Unfolding equation for `BassMetacyclicGroup.normalSubgroup`. -/
theorem normalSubgroup_def (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    normalSubgroup m n s hs =
      SplitMetacyclicGroup.baseSubgroup n m (unitMod m n s hs)⁻¹
        (inv_unitMod_pow_eq_one m n s hs) := rfl

@[simp, grind =]
theorem mem_normalSubgroup_iff {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (g : BassMetacyclicGroup m n s hs) :
    g ∈ normalSubgroup m n s hs ↔ g.right = 1 := Iff.rfl

/-- `normalSubgroup m n s hs` equals the cyclic subgroup generated by `y m n s hs`. -/
theorem normalSubgroup_eq_zpowers_y (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    normalSubgroup m n s hs = Subgroup.zpowers (y m n s hs) :=
  (SplitMetacyclicGroup.zpowers_a_eq_baseSubgroup n m _ _).symm

/-- `normalSubgroup m n s hs` is normal in `BassMetacyclicGroup m n s hs`. -/
instance normal_normalSubgroup (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    (normalSubgroup m n s hs).Normal :=
  SplitMetacyclicGroup.normal_baseSubgroup n m _ _

/-- `normalSubgroup m n s hs` is cyclic. -/
instance isCyclic_normalSubgroup (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    IsCyclic (normalSubgroup m n s hs) :=
  SplitMetacyclicGroup.isCyclic_baseSubgroup n m _ _

/-- Explicit isomorphism identifying `normalSubgroup m n s hs` with `Multiplicative (ZMod n)`. -/
@[expose] def normalSubgroupMulEquiv (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    normalSubgroup m n s hs ≃* Multiplicative (ZMod n) :=
  SplitMetacyclicGroup.baseSubgroupMulEquiv n m _ _

@[simp, grind =]
theorem normalSubgroupMulEquiv_apply {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (u : normalSubgroup m n s hs) :
    normalSubgroupMulEquiv m n s hs u = u.1.left := rfl

@[simp, grind =]
theorem normalSubgroupMulEquiv_symm_apply {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (i : Multiplicative (ZMod n)) :
    ((normalSubgroupMulEquiv m n s hs).symm i : BassMetacyclicGroup m n s hs) =
      SemidirectProduct.inl i := rfl

/-- Natural-number cardinality of `normalSubgroup m n s hs` is `n`. -/
theorem natCard_normalSubgroup (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    Nat.card (normalSubgroup m n s hs) = n := by
  rw [Nat.card_congr (normalSubgroupMulEquiv m n s hs).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The generator `y m n s hs` lies in `normalSubgroup m n s hs`. -/
theorem y_mem_normalSubgroup (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    y m n s hs ∈ normalSubgroup m n s hs := rfl

/-- Any two elements of `normalSubgroup m n s hs` commute. -/
theorem mem_normalSubgroup_comm {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    {u v : BassMetacyclicGroup m n s hs}
    (hu : u ∈ normalSubgroup m n s hs) (hv : v ∈ normalSubgroup m n s hs) :
    u * v = v * u := by
  have h : (⟨u, hu⟩ : normalSubgroup m n s hs) * ⟨v, hv⟩ = ⟨v, hv⟩ * ⟨u, hu⟩ := by
    apply (normalSubgroupMulEquiv m n s hs).injective
    rw [map_mul, map_mul, mul_comm]
  exact congrArg Subtype.val h

/-- Every element of `normalSubgroup m n s hs` has `n`-th power equal to `1`. -/
theorem pow_n_eq_one_of_mem_normalSubgroup {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    {u : BassMetacyclicGroup m n s hs} (hu : u ∈ normalSubgroup m n s hs) : u ^ n = 1 := by
  rw [normalSubgroup_eq_zpowers_y, Subgroup.mem_zpowers_iff] at hu
  obtain ⟨k, rfl⟩ := hu
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, y_pow_n, one_zpow]

/-- Acting cyclic subgroup $K = \langle x \rangle \le G_{m,n}$ of order $m$. -/
@[expose] def actingSubgroup (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    Subgroup (BassMetacyclicGroup m n s hs) :=
  Subgroup.zpowers (x m n s hs)

/-- Unfolding equation for `BassMetacyclicGroup.actingSubgroup`. -/
theorem actingSubgroup_def (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    actingSubgroup m n s hs = Subgroup.zpowers (x m n s hs) := rfl

/-- `actingSubgroup m n s hs` is cyclic. -/
instance isCyclic_actingSubgroup (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    IsCyclic (actingSubgroup m n s hs) := by
  rw [actingSubgroup_def]; infer_instance

/-- Natural-number cardinality of `actingSubgroup m n s hs` is `m`. -/
theorem natCard_actingSubgroup (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    Nat.card (actingSubgroup m n s hs) = m := by
  rw [actingSubgroup_def, Nat.card_zpowers, orderOf_x]

/-- The generator `x m n s hs` lies in `actingSubgroup m n s hs`. -/
theorem x_mem_actingSubgroup (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    x m n s hs ∈ actingSubgroup m n s hs :=
  Subgroup.mem_zpowers (x m n s hs)

/-- Canonical quotient homomorphism $\varphi : G_{m,n} \to G_{m,n} / N$. -/
@[expose] def quotientHom (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    BassMetacyclicGroup m n s hs →*
      BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs :=
  QuotientGroup.mk' (normalSubgroup m n s hs)

/-- Unfolding equation for `BassMetacyclicGroup.quotientHom`. -/
theorem quotientHom_def (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    quotientHom m n s hs = QuotientGroup.mk' (normalSubgroup m n s hs) := rfl

theorem quotientHom_apply {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (g : BassMetacyclicGroup m n s hs) :
    quotientHom m n s hs g = QuotientGroup.mk g := rfl

/-- `quotientHom m n s hs` is surjective. -/
theorem quotientHom_surjective (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    Function.Surjective (quotientHom m n s hs) :=
  QuotientGroup.mk'_surjective (normalSubgroup m n s hs)

theorem quotientHom_eq_one_iff {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (g : BassMetacyclicGroup m n s hs) :
    quotientHom m n s hs g = 1 ↔ g ∈ normalSubgroup m n s hs :=
  QuotientGroup.eq_one_iff g

/-- Explicit isomorphism identifying $G_{m,n} / N$ with `Multiplicative (ZMod m)`. -/
@[expose] def quotientEquiv (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs ≃* Multiplicative (ZMod m) :=
  SplitMetacyclicGroup.quotientBaseMulEquiv n m _ _

@[simp, grind =]
theorem quotientEquiv_mk {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (g : BassMetacyclicGroup m n s hs) :
    quotientEquiv m n s hs (QuotientGroup.mk g) = g.right := rfl

@[simp, grind =]
theorem quotientEquiv_quotientHom {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (g : BassMetacyclicGroup m n s hs) :
    quotientEquiv m n s hs (quotientHom m n s hs g) = g.right := rfl

@[simp, grind =]
theorem quotientEquiv_symm_apply {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (j : Multiplicative (ZMod m)) :
    (quotientEquiv m n s hs).symm j = QuotientGroup.mk (SemidirectProduct.inr j) := rfl

/-- The quotient $G_{m,n} / N$ is cyclic. -/
instance isCyclic_quotient (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    IsCyclic (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) :=
  isCyclic_of_surjective _ (quotientEquiv m n s hs).symm.surjective

/-- The quotient $G_{m,n} / N$ is commutative. -/
instance isMulCommutative_quotient (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    IsMulCommutative (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) :=
  ⟨⟨fun a b ↦ (quotientEquiv m n s hs).injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Natural-number cardinality of $G_{m,n} / N$ is `m`. -/
theorem natCard_quotient (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    Nat.card (BassMetacyclicGroup m n s hs ⧸ normalSubgroup m n s hs) = m := by
  rw [Nat.card_congr (quotientEquiv m n s hs).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The image of `x` under `quotientHom` generates the quotient $G_{m,n} / N$. -/
theorem zpowers_quotientHom_x (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    Subgroup.zpowers (quotientHom m n s hs (x m n s hs)) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(ZMod.cast (Multiplicative.toAdd (quotientEquiv m n s hs q)) : ℤ), ?_⟩
  apply (quotientEquiv m n s hs).injective
  rw [map_zpow, quotientEquiv_quotientHom, right_x]
  apply Multiplicative.toAdd.injective
  simp [zsmul_eq_mul]

/-- The image of `x` under `quotientHom` has multiplicative order `m`. -/
@[simp, grind =]
theorem orderOf_quotientHom_x (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    orderOf (quotientHom m n s hs (x m n s hs)) = m := by
  rw [← orderOf_injective (quotientEquiv m n s hs).toMonoidHom
      (quotientEquiv m n s hs).injective, MulEquiv.coe_toMonoidHom, quotientEquiv_quotientHom,
    right_x]
  change addOrderOf (1 : ZMod m) = m
  exact ZMod.addOrderOf_one m

@[simp, grind =]
theorem quotientHom_y_eq_one (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    quotientHom m n s hs (y m n s hs) = 1 :=
  (quotientHom_eq_one_iff (y m n s hs)).mpr (y_mem_normalSubgroup m n s hs)

/-- Expresses `x ^ k` (`k : ℤ`) as a right semidirect-product embedding. -/
theorem x_zpow_eq_inr {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1} (k : ℤ) :
    x m n s hs ^ k =
      SemidirectProduct.inr
        (φ := SplitMetacyclicGroup.action n m (unitMod m n s hs)⁻¹
          (inv_unitMod_pow_eq_one m n s hs))
        (Multiplicative.ofAdd (k : ZMod m)) := by
  rw [x_def, SplitMetacyclicGroup.s_def, ← map_zpow]
  congr 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul]

/-- Expresses `y ^ k` (`k : ℤ`) as a left semidirect-product embedding. -/
theorem y_zpow_eq_inl {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1} (k : ℤ) :
    y m n s hs ^ k =
      SemidirectProduct.inl
        (φ := SplitMetacyclicGroup.action n m (unitMod m n s hs)⁻¹
          (inv_unitMod_pow_eq_one m n s hs))
        (Multiplicative.ofAdd (k : ZMod n)) := by
  rw [y_def, SplitMetacyclicGroup.a_def, ← map_zpow]
  congr 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul]

/-- Expresses `x ^ k` (`k : ℕ`) as a right semidirect-product embedding. -/
theorem x_pow_eq_inr {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1} (k : ℕ) :
    x m n s hs ^ k =
      SemidirectProduct.inr
        (φ := SplitMetacyclicGroup.action n m (unitMod m n s hs)⁻¹
          (inv_unitMod_pow_eq_one m n s hs))
        (Multiplicative.ofAdd (k : ZMod m)) := by
  simpa using x_zpow_eq_inr (m := m) (n := n) (s := s) (hs := hs) (k : ℤ)

/-- Expresses `y ^ k` (`k : ℕ`) as a left semidirect-product embedding. -/
theorem y_pow_eq_inl {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1} (k : ℕ) :
    y m n s hs ^ k =
      SemidirectProduct.inl
        (φ := SplitMetacyclicGroup.action n m (unitMod m n s hs)⁻¹
          (inv_unitMod_pow_eq_one m n s hs))
        (Multiplicative.ofAdd (k : ZMod n)) := by
  simpa using y_zpow_eq_inl (m := m) (n := n) (s := s) (hs := hs) (k : ℤ)

/-- Defining conjugation relation in `BassMetacyclicGroup m n s hs`:
$x^{-1} y x = y^s$. -/
theorem inv_x_mul_y_mul_x (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    (x m n s hs)⁻¹ * y m n s hs * x m n s hs = y m n s hs ^ s := by
  have hxinv : (x m n s hs)⁻¹ =
      SemidirectProduct.inr
        (φ := SplitMetacyclicGroup.action n m (unitMod m n s hs)⁻¹
          (inv_unitMod_pow_eq_one m n s hs))
        (Multiplicative.ofAdd ((-1 : ℤ) : ZMod m)) := by
    simpa using x_zpow_eq_inr (m := m) (n := n) (s := s) (hs := hs) (-1)
  have hx : x m n s hs =
      (SemidirectProduct.inr
        (φ := SplitMetacyclicGroup.action n m (unitMod m n s hs)⁻¹
          (inv_unitMod_pow_eq_one m n s hs))
        (Multiplicative.ofAdd ((-1 : ℤ) : ZMod m)))⁻¹ := by
    rw [← hxinv, inv_inv]
  rw [hxinv, hx, y_zpow_eq_inl, y_def, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inr.map_inv,
    ← SemidirectProduct.inl_aut, SplitMetacyclicGroup.action_ofAdd_intCast, inv_zpow, zpow_neg,
    zpow_one, inv_inv, val_unitMod, mul_one]

section Conjugation

variable {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}

/-- General integer conjugation in `BassMetacyclicGroup m n s hs`: for any `u ∈ normalSubgroup`
and any `a : ℤ`, $(x^a)^{-1} u x^a = u^{\overline{u}^a}$ where $\overline{u} = s \bmod n$. -/
theorem conj_x_zpow_eq {u : BassMetacyclicGroup m n s hs}
    (hu : u ∈ normalSubgroup m n s hs) (a : ℤ) :
    (x m n s hs ^ a)⁻¹ * u * x m n s hs ^ a =
      u ^ (ZMod.cast (((unitMod m n s hs ^ a : (ZMod n)ˣ) : ZMod n)) : ℤ) := by
  have hu_inl : u = SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd u.left)) :=
    SemidirectProduct.ext (by simp) hu
  have hxa : (x m n s hs ^ a)⁻¹ =
      SemidirectProduct.inr
        (φ := SplitMetacyclicGroup.action n m (unitMod m n s hs)⁻¹
          (inv_unitMod_pow_eq_one m n s hs))
        (Multiplicative.ofAdd ((-a : ℤ) : ZMod m)) := by
    rw [← zpow_neg, x_zpow_eq_inr]
  have hxa' : x m n s hs ^ a =
      (SemidirectProduct.inr
        (φ := SplitMetacyclicGroup.action n m (unitMod m n s hs)⁻¹
          (inv_unitMod_pow_eq_one m n s hs))
        (Multiplicative.ofAdd ((-a : ℤ) : ZMod m)))⁻¹ := by
    rw [← hxa, inv_inv]
  conv_lhs => rw [hxa, hu_inl, hxa']
  rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut,
    SplitMetacyclicGroup.action_ofAdd_intCast, inv_zpow, zpow_neg, inv_inv]
  conv_rhs => rw [hu_inl]
  rw [← map_zpow]
  congr 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul]

/-- Conjugation by nonnegative powers of `x` on `normalSubgroup`: for `u ∈ normalSubgroup` and
`a : ℕ`, $(x^a)^{-1} u x^a = u^{s^a}$. -/
theorem conj_x_pow_mem_normalSubgroup {u : BassMetacyclicGroup m n s hs}
    (hu : u ∈ normalSubgroup m n s hs) (a : ℕ) :
    (x m n s hs ^ a)⁻¹ * u * x m n s hs ^ a = u ^ (s ^ a) := by
  have h := conj_x_zpow_eq hu (a : ℤ)
  rw [zpow_natCast, zpow_natCast] at h
  rw [h]
  have hu_inl : u = SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd u.left)) :=
    SemidirectProduct.ext (by simp) hu
  conv_lhs => rw [hu_inl]
  conv_rhs => rw [hu_inl]
  rw [← SemidirectProduct.inl.map_zpow, ← SemidirectProduct.inl.map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [Units.val_pow_eq_pow_val, zsmul_eq_mul]

/-- Integer-exponent form of `conj_x_pow_mem_normalSubgroup`: for `u ∈ normalSubgroup` and
`a : ℕ`, $x^{-a} u x^a = u^{s^a}$. -/
theorem conj_x_zpow_mem_normalSubgroup {u : BassMetacyclicGroup m n s hs}
    (hu : u ∈ normalSubgroup m n s hs) (a : ℕ) :
    x m n s hs ^ (-(a : ℤ)) * u * x m n s hs ^ (a : ℤ) = u ^ (s ^ a) := by
  rw [zpow_neg, zpow_natCast, conj_x_pow_mem_normalSubgroup hu a]

/-- Moving an element `u ∈ normalSubgroup` past `x ^ a`: $u x^a = x^a u^{s^a}$. -/
theorem mul_x_pow_eq {u : BassMetacyclicGroup m n s hs}
    (hu : u ∈ normalSubgroup m n s hs) (a : ℕ) :
    u * x m n s hs ^ a = x m n s hs ^ a * u ^ (s ^ a) := by
  rw [← conj_x_pow_mem_normalSubgroup hu a]; group

/-- Every element of `BassMetacyclicGroup m n s hs` factors as `x ^ r * h` with `r < m` and
`h ∈ normalSubgroup m n s hs`. -/
theorem exists_x_pow_mul_mem_normalSubgroup (g : BassMetacyclicGroup m n s hs) :
    ∃ r < m, ∃ h ∈ normalSubgroup m n s hs, g = x m n s hs ^ r * h := by
  let r : ℕ := (Multiplicative.toAdd g.right).val
  have hr : r < m := (Multiplicative.toAdd g.right).val_lt
  have hxr : (x m n s hs ^ r).right = g.right := by
    rw [x_pow_eq_inr, SemidirectProduct.right_inr]
    apply Multiplicative.toAdd.injective; simp [r]
  refine ⟨r, hr, (x m n s hs ^ r)⁻¹ * g, ?_, by group⟩
  rw [mem_normalSubgroup_iff, SemidirectProduct.mul_right, SemidirectProduct.inv_right, hxr,
    inv_mul_cancel]

/-- Every element of `BassMetacyclicGroup m n s hs` (when `n ≠ 0`) factors as `x ^ r * y ^ c` with
`r < m` and `c < n`. -/
theorem exists_x_pow_mul_y_pow [NeZero n] (g : BassMetacyclicGroup m n s hs) :
    ∃ r < m, ∃ c < n, g = x m n s hs ^ r * y m n s hs ^ c := by
  obtain ⟨r, hr, h, hh, rfl⟩ := exists_x_pow_mul_mem_normalSubgroup g
  let c : ℕ := (Multiplicative.toAdd h.left).val
  have hc : c < n := (Multiplicative.toAdd h.left).val_lt
  have hyc : y m n s hs ^ c = h := by
    rw [y_pow_eq_inl]
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [c])) hh.symm
  exact ⟨r, hr, c, hc, by rw [hyc]⟩

/-- Every element outside `normalSubgroup m n s hs` factors as `(x ^ a)⁻¹ * h` with
`1 ≤ a < m` and `h ∈ normalSubgroup m n s hs`. -/
theorem exists_inv_x_pow_mul_mem_normalSubgroup_of_notMem {g : BassMetacyclicGroup m n s hs}
    (hg : g ∉ normalSubgroup m n s hs) :
    ∃ a, 1 ≤ a ∧ a < m ∧ ∃ h ∈ normalSubgroup m n s hs, g = (x m n s hs ^ a)⁻¹ * h := by
  obtain ⟨r, hr, h, hh, rfl⟩ := exists_x_pow_mul_mem_normalSubgroup g
  have hr_ne : r ≠ 0 := by
    intro h0; subst h0; rw [pow_zero, one_mul] at hg; exact hg hh
  refine ⟨m - r, by omega, by omega, h, hh, ?_⟩
  have hx : x m n s hs ^ r = (x m n s hs ^ (m - r))⁻¹ := by
    symm; apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hr), x_pow_m]
  rw [hx]

/-- Pushing powers `x ^ a` to the left in a list product of elements from the coset `x ^ a N`. -/
theorem prod_coset_list (a : ℕ) (L : List (BassMetacyclicGroup m n s hs))
    (hL : ∀ h ∈ L, h ∈ normalSubgroup m n s hs) :
    (L.map fun h ↦ x m n s hs ^ a * h).prod =
      x m n s hs ^ (L.length * a) *
        (L.zipIdx.map fun p ↦ p.1 ^ (s ^ ((L.length - 1 - p.2) * a))).prod := by
  induction L with
  | nil => simp
  | cons h L' ih =>
    have hh : h ∈ normalSubgroup m n s hs := hL h (by simp)
    have hL' : ∀ u ∈ L', u ∈ normalSubgroup m n s hs := fun u hu ↦ hL u (by simp [hu])
    rw [List.map_cons, List.prod_cons, ih hL']
    have hpush : (x m n s hs ^ a * h) * x m n s hs ^ (L'.length * a) =
        x m n s hs ^ ((L'.length + 1) * a) * h ^ (s ^ (L'.length * a)) := by
      rw [mul_assoc, mul_x_pow_eq hh (L'.length * a), ← mul_assoc, ← pow_add,
        add_mul, one_mul, add_comm]
    rw [← mul_assoc, hpush, mul_assoc, List.zipIdx_cons, List.map_cons, List.prod_cons,
      List.length_cons]
    congr 1
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    rw [List.zipIdx_succ, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    have heq : L'.length - (p.2 + 1) = L'.length - 1 - p.2 := by omega
    rw [heq]

/-- Canonical isomorphism between `BassMetacyclicGroup m n s₁ hs₁` and
`BassMetacyclicGroup m n s₂ hs₂` whenever $s_1 \equiv s_2 \pmod n$. -/
@[expose] def mulEquivOfZModEq {s₁ s₂ : ℤ} (hs₁ : (s₁ : ZMod n) ^ m = 1)
    (hs₂ : (s₂ : ZMod n) ^ m = 1) (heq : (s₁ : ZMod n) = (s₂ : ZMod n)) :
    BassMetacyclicGroup m n s₁ hs₁ ≃* BassMetacyclicGroup m n s₂ hs₂ where
  toFun g := ⟨g.left, g.right⟩
  invFun g := ⟨g.left, g.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g₁ g₂ := by
    have hu : unitMod m n s₁ hs₁ = unitMod m n s₂ hs₂ := Units.ext heq
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl
    simp [SemidirectProduct.mul_left, SplitMetacyclicGroup.action_apply_toAdd, hu]

@[simp, grind =]
theorem mulEquivOfZModEq_x {s₁ s₂ : ℤ} (hs₁ : (s₁ : ZMod n) ^ m = 1)
    (hs₂ : (s₂ : ZMod n) ^ m = 1) (heq : (s₁ : ZMod n) = (s₂ : ZMod n)) :
    mulEquivOfZModEq hs₁ hs₂ heq (x m n s₁ hs₁) = x m n s₂ hs₂ := rfl

@[simp, grind =]
theorem mulEquivOfZModEq_y {s₁ s₂ : ℤ} (hs₁ : (s₁ : ZMod n) ^ m = 1)
    (hs₂ : (s₂ : ZMod n) ^ m = 1) (heq : (s₁ : ZMod n) = (s₂ : ZMod n)) :
    mulEquivOfZModEq hs₁ hs₂ heq (y m n s₁ hs₁) = y m n s₂ hs₂ := rfl

end Conjugation

end Basic

/-! ### 3. Presentation Bridge (`PresentedGroup`) -/

section Presentation

/-- Defining relator set
$\{x^m,\; y^n,\; x^{-1} y x y^{-s}\}$ in `FreeGroup Bool`, with `false` representing $x$ and
`true` representing $y$. -/
@[expose] def relators (m n : ℕ) (s : ℤ) : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ m, FreeGroup.of true ^ n,
    (FreeGroup.of false)⁻¹ * FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true ^ s)⁻¹}

/-- Unfolding equation for `BassMetacyclicGroup.relators`. -/
theorem relators_def (m n : ℕ) (s : ℤ) :
    relators m n s =
      {FreeGroup.of false ^ m, FreeGroup.of true ^ n,
        (FreeGroup.of false)⁻¹ * FreeGroup.of true * FreeGroup.of false *
          (FreeGroup.of true ^ s)⁻¹} := rfl

private lemma pres_x_pow_m (m n : ℕ) (s : ℤ) :
    (PresentedGroup.of (rels := relators m n s) false) ^ m = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relators m n s)
    (show FreeGroup.of false ^ m ∈ relators m n s by simp [relators])
  simpa [PresentedGroup.of] using h

private lemma pres_y_pow_n (m n : ℕ) (s : ℤ) :
    (PresentedGroup.of (rels := relators m n s) true) ^ n = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relators m n s)
    (show FreeGroup.of true ^ n ∈ relators m n s by simp [relators])
  simpa [PresentedGroup.of] using h

private lemma pres_conj_y (m n : ℕ) (s : ℤ) :
    (PresentedGroup.of (rels := relators m n s) false)⁻¹ * PresentedGroup.of true *
      PresentedGroup.of false = PresentedGroup.of true ^ s := by
  have h := PresentedGroup.one_of_mem (rels := relators m n s)
    (show (FreeGroup.of false)⁻¹ * FreeGroup.of true * FreeGroup.of false *
        (FreeGroup.of true ^ s)⁻¹ ∈ relators m n s by simp [relators])
  simp only [map_mul, map_inv, map_zpow] at h
  exact eq_of_mul_inv_eq_one h

private lemma pres_y_zpow_mul_x_pow (m n : ℕ) (s : ℤ) (j : ℤ) (k : ℕ) :
    PresentedGroup.of (rels := relators m n s) true ^ j *
        PresentedGroup.of false ^ k =
      PresentedGroup.of false ^ k * PresentedGroup.of true ^ (j * s ^ k) := by
  have hstep : ∀ z : ℤ,
      PresentedGroup.of (rels := relators m n s) true ^ z * PresentedGroup.of false =
        PresentedGroup.of false * PresentedGroup.of true ^ (z * s) := by
    intro z
    have hconj : (PresentedGroup.of (rels := relators m n s) false)⁻¹ *
        PresentedGroup.of true * ((PresentedGroup.of false)⁻¹)⁻¹ =
        PresentedGroup.of true ^ s := by
      simpa using pres_conj_y m n s
    have hconj_z : (PresentedGroup.of (rels := relators m n s) false)⁻¹ *
        PresentedGroup.of true ^ z * PresentedGroup.of false =
        PresentedGroup.of true ^ (z * s) := by
      have hz := congrArg (fun g : PresentedGroup (relators m n s) ↦ g ^ z) hconj
      rw [conj_zpow, inv_inv, ← zpow_mul, mul_comm s z] at hz
      exact hz
    calc PresentedGroup.of (rels := relators m n s) true ^ z * PresentedGroup.of false
        = PresentedGroup.of false *
            ((PresentedGroup.of false)⁻¹ * PresentedGroup.of true ^ z *
              PresentedGroup.of false) := by group
      _ = PresentedGroup.of false * PresentedGroup.of true ^ (z * s) := by rw [hconj_z]
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, hstep j, mul_assoc, ih (j * s), ← mul_assoc, ← pow_succ',
      mul_assoc, ← pow_succ']

private lemma pow_mod_of_pow_eq_one {G : Type*} [Group G] {g : G} {d : ℕ} (hd : g ^ d = 1)
    (k : ℕ) : g ^ k = g ^ (k % d) := by
  conv_lhs => rw [← Nat.div_add_mod k d]
  rw [pow_add, pow_mul, hd, one_pow, one_mul]

private lemma zpow_mod_of_pow_eq_one {G : Type*} [Group G] {g : G} {d : ℕ} [NeZero d]
    (hd : g ^ d = 1) (z : ℤ) : g ^ z = g ^ (z % (d : ℤ)).toNat := by
  have hd_pos : (0 : ℤ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hmod_nonneg : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (ne_of_gt hd_pos)
  conv_lhs => rw [← Int.mul_ediv_add_emod z (d : ℤ)]
  rw [zpow_add, zpow_mul, zpow_natCast, hd, one_zpow, one_mul,
    ← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]

/-- Every element of `PresentedGroup (relators m n s)` admits a normal form `x̄ ^ i * ȳ ^ j`
with `i : Fin m` and `j : Fin n`. -/
theorem presented_exists_normal_form (m n : ℕ) (s : ℤ) [NeZero m] [NeZero n]
    (p : PresentedGroup (relators m n s)) :
    ∃ (i : Fin m) (j : Fin n),
      p = PresentedGroup.of false ^ (i : ℕ) * PresentedGroup.of true ^ (j : ℕ) := by
  let gx : PresentedGroup (relators m n s) := PresentedGroup.of false
  let gy : PresentedGroup (relators m n s) := PresentedGroup.of true
  let H : Subgroup (PresentedGroup (relators m n s)) :=
    { carrier := {g | ∃ (i : Fin m) (j : Fin n), g = gx ^ (i : ℕ) * gy ^ (j : ℕ)}
      one_mem' := ⟨⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos n⟩, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i₁, j₁, rfl⟩ ⟨i₂, j₂, rfl⟩
        have hmul : (gx ^ (i₁ : ℕ) * gy ^ (j₁ : ℕ)) * (gx ^ (i₂ : ℕ) * gy ^ (j₂ : ℕ)) =
            gx ^ ((i₁ : ℕ) + (i₂ : ℕ)) * gy ^ ((j₁ : ℤ) * s ^ (i₂ : ℕ) + (j₂ : ℤ)) := by
          calc (gx ^ (i₁ : ℕ) * gy ^ (j₁ : ℕ)) * (gx ^ (i₂ : ℕ) * gy ^ (j₂ : ℕ))
              = gx ^ (i₁ : ℕ) * (gy ^ (j₁ : ℤ) * gx ^ (i₂ : ℕ)) * gy ^ (j₂ : ℤ) := by
                simp only [zpow_natCast]; group
            _ = gx ^ (i₁ : ℕ) * (gx ^ (i₂ : ℕ) * gy ^ ((j₁ : ℤ) * s ^ (i₂ : ℕ))) *
                  gy ^ (j₂ : ℤ) := by
                rw [pres_y_zpow_mul_x_pow]
            _ = gx ^ ((i₁ : ℕ) + (i₂ : ℕ)) * gy ^ ((j₁ : ℤ) * s ^ (i₂ : ℕ) + (j₂ : ℤ)) := by
                rw [pow_add, zpow_add]; group
        let z : ℤ := (j₁ : ℤ) * s ^ (i₂ : ℕ) + (j₂ : ℤ)
        have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
        have hz_lt : (z % (n : ℤ)).toNat < n := by
          have := Int.emod_lt_of_pos z hn_pos; omega
        refine ⟨⟨((i₁ : ℕ) + (i₂ : ℕ)) % m, Nat.mod_lt _ (NeZero.pos m)⟩,
          ⟨(z % (n : ℤ)).toNat, hz_lt⟩, ?_⟩
        rw [hmul, pow_mod_of_pow_eq_one (pres_x_pow_m m n s),
          zpow_mod_of_pow_eq_one (pres_y_pow_n m n s)]
      inv_mem' := by
        rintro _ ⟨i, j, rfl⟩
        have hinv_x : (gx ^ (i : ℕ))⁻¹ = gx ^ ((m - (i : ℕ)) % m) := by
          rw [← pow_mod_of_pow_eq_one (pres_x_pow_m m n s)]
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.isLt), pres_x_pow_m]
        let k : ℕ := (m - (i : ℕ)) % m
        let z : ℤ := -(j : ℤ) * s ^ k
        have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
        have hz_lt : (z % (n : ℤ)).toNat < n := by
          have := Int.emod_lt_of_pos z hn_pos; omega
        refine ⟨⟨k, Nat.mod_lt _ (NeZero.pos m)⟩, ⟨(z % (n : ℤ)).toNat, hz_lt⟩, ?_⟩
        calc (gx ^ (i : ℕ) * gy ^ (j : ℕ))⁻¹
            = gy ^ (-(j : ℤ)) * (gx ^ (i : ℕ))⁻¹ := by rw [mul_inv_rev, zpow_neg, zpow_natCast]
          _ = gy ^ (-(j : ℤ)) * gx ^ k := by rw [hinv_x]
          _ = gx ^ k * gy ^ z := pres_y_zpow_mul_x_pow m n s (-(j : ℤ)) k
          _ = gx ^ k * gy ^ (z % (n : ℤ)).toNat := by
              rw [zpow_mod_of_pow_eq_one (pres_y_pow_n m n s)] }
  have hgen : ∀ b : Bool, PresentedGroup.of (rels := relators m n s) b ∈ H := by
    intro b
    cases b with
    | false =>
      refine ⟨⟨1 % m, Nat.mod_lt _ (NeZero.pos m)⟩, ⟨0, NeZero.pos n⟩, ?_⟩
      change gx = gx ^ (1 % m) * gy ^ 0
      rw [pow_zero, mul_one, ← pow_mod_of_pow_eq_one (pres_x_pow_m m n s), pow_one]
    | true =>
      refine ⟨⟨0, NeZero.pos m⟩, ⟨1 % n, Nat.mod_lt _ (NeZero.pos n)⟩, ?_⟩
      change gy = gx ^ 0 * gy ^ (1 % n)
      rw [pow_zero, one_mul, ← pow_mod_of_pow_eq_one (pres_y_pow_n m n s), pow_one]
  exact PresentedGroup.generated_by (relators m n s) H hgen p

/-- For any positive integers `m, n` and any integer `s`, the presented group
`PresentedGroup (relators m n s)` is finite. -/
theorem presentedFinite (m n : ℕ) (s : ℤ) [NeZero m] [NeZero n] :
    Finite (PresentedGroup (relators m n s)) := by
  refine Finite.of_surjective
    (f := fun p : Fin m × Fin n ↦
      PresentedGroup.of (rels := relators m n s) false ^ (p.1 : ℕ) *
        PresentedGroup.of true ^ (p.2 : ℕ)) ?_
  intro g
  obtain ⟨i, j, rfl⟩ := presented_exists_normal_form m n s g
  exact ⟨(i, j), rfl⟩

/-- Canonical homomorphism from `PresentedGroup (relators m n s)` to
`BassMetacyclicGroup m n s hs`. -/
@[expose] def presentedToBass (m n : ℕ) (s : ℤ) [NeZero m] (hs : (s : ZMod n) ^ m = 1) :
    PresentedGroup (relators m n s) →* BassMetacyclicGroup m n s hs :=
  PresentedGroup.toGroup (f := fun b ↦ cond b (y m n s hs) (x m n s hs)) <| by
    intro r hr
    simp only [relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simp [x_pow_m]
    · simp [y_pow_n]
    · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, Bool.cond_false,
        Bool.cond_true]
      rw [inv_x_mul_y_mul_x, mul_inv_cancel]

/-- Canonical isomorphism between `PresentedGroup (relators m n s)` and
`BassMetacyclicGroup m n s hs`. -/
@[expose] def presentedEquiv (m n : ℕ) (s : ℤ) [NeZero m] [NeZero n]
    (hs : (s : ZMod n) ^ m = 1) :
    PresentedGroup (relators m n s) ≃* BassMetacyclicGroup m n s hs where
  toFun := presentedToBass m n s hs
  invFun g :=
    let r : ℕ := (Multiplicative.toAdd g.right).val
    let c : ℕ := (Multiplicative.toAdd ((x m n s hs ^ r)⁻¹ * g).left).val
    PresentedGroup.of false ^ r * PresentedGroup.of true ^ c
  map_mul' := (presentedToBass m n s hs).map_mul
  left_inv p := by
    obtain ⟨i, j, rfl⟩ := presented_exists_normal_form m n s p
    have himg : presentedToBass m n s hs
        (PresentedGroup.of false ^ (i : ℕ) * PresentedGroup.of true ^ (j : ℕ)) =
        x m n s hs ^ (i : ℕ) * y m n s hs ^ (j : ℕ) := by
      simp [presentedToBass]
    rw [himg]
    have hright : (x m n s hs ^ (i : ℕ) * y m n s hs ^ (j : ℕ)).right =
        Multiplicative.ofAdd ((i : ℕ) : ZMod m) := by
      rw [SemidirectProduct.mul_right, x_pow_eq_inr, y_pow_eq_inl, SemidirectProduct.right_inr,
        SemidirectProduct.right_inl, mul_one]
    have hr : (Multiplicative.toAdd
        (x m n s hs ^ (i : ℕ) * y m n s hs ^ (j : ℕ)).right).val = (i : ℕ) := by
      rw [hright, toAdd_ofAdd, ZMod.val_natCast_of_lt i.isLt]
    dsimp only
    rw [hr, inv_mul_cancel_left, y_pow_eq_inl, SemidirectProduct.left_inl, toAdd_ofAdd,
      ZMod.val_natCast_of_lt j.isLt]
  right_inv g := by
    dsimp only
    let r : ℕ := (Multiplicative.toAdd g.right).val
    let c : ℕ := (Multiplicative.toAdd ((x m n s hs ^ r)⁻¹ * g).left).val
    have hto : presentedToBass m n s hs
        (PresentedGroup.of false ^ r * PresentedGroup.of true ^ c) =
        x m n s hs ^ r * y m n s hs ^ c := by
      simp [presentedToBass]
    rw [hto]
    have hxr : (x m n s hs ^ r).right = g.right := by
      rw [x_pow_eq_inr, SemidirectProduct.right_inr]
      apply Multiplicative.toAdd.injective; simp [r]
    have hrem : ((x m n s hs ^ r)⁻¹ * g).right = 1 := by
      rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hxr, inv_mul_cancel]
    have hyc : y m n s hs ^ c = (x m n s hs ^ r)⁻¹ * g := by
      rw [y_pow_eq_inl]
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [c])) hrem.symm
    rw [hyc, mul_inv_cancel_left]

@[simp, grind =]
theorem presentedEquiv_of_false (m n : ℕ) (s : ℤ) [NeZero m] [NeZero n]
    (hs : (s : ZMod n) ^ m = 1) :
    presentedEquiv m n s hs (PresentedGroup.of false) = x m n s hs := by
  change presentedToBass m n s hs (PresentedGroup.of false) = x m n s hs
  simp [presentedToBass]

@[simp, grind =]
theorem presentedEquiv_of_true (m n : ℕ) (s : ℤ) [NeZero m] [NeZero n]
    (hs : (s : ZMod n) ^ m = 1) :
    presentedEquiv m n s hs (PresentedGroup.of true) = y m n s hs := by
  change presentedToBass m n s hs (PresentedGroup.of true) = y m n s hs
  simp [presentedToBass]

@[simp, grind =]
theorem presentedEquiv_symm_x (m n : ℕ) (s : ℤ) [NeZero m] [NeZero n]
    (hs : (s : ZMod n) ^ m = 1) :
    (presentedEquiv m n s hs).symm (x m n s hs) = PresentedGroup.of false := by
  rw [MulEquiv.symm_apply_eq, presentedEquiv_of_false]

@[simp, grind =]
theorem presentedEquiv_symm_y (m n : ℕ) (s : ℤ) [NeZero m] [NeZero n]
    (hs : (s : ZMod n) ^ m = 1) :
    (presentedEquiv m n s hs).symm (y m n s hs) = PresentedGroup.of true := by
  rw [MulEquiv.symm_apply_eq, presentedEquiv_of_true]

end Presentation

/-! ### 4. Prime-Divisor Order Consequences and Conjugation Orbit Lemmas -/

section PrimeOrderLemmas

/-- Under the prime-divisor order hypothesis `∀ q, q.Prime → q ∣ n → orderOf (s : ZMod q) = m`,
`m ∣ q - 1` for every prime divisor `q` of `n`. -/
theorem dvd_prime_sub_one_of_ord_prime {m n : ℕ} {s : ℤ} [NeZero m]
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) : m ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hord : orderOf (s : ZMod q) = m := hord_q q hq hqn
  have hs_ne : (s : ZMod q) ≠ 0 := by
    intro h0
    have ho0 : orderOf (0 : ZMod q) = 0 := orderOf_zero (ZMod q)
    rw [h0, ho0] at hord
    exact NeZero.ne m hord.symm
  have hflt : (s : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hs_ne
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hflt

/-- Under the prime-divisor order hypothesis, `m < q` for every prime divisor `q` of `n`. -/
theorem lt_prime_of_ord_prime {m n : ℕ} {s : ℤ} [NeZero m]
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) : m < q := by
  have hdvd : m ∣ q - 1 := dvd_prime_sub_one_of_ord_prime hord_q hq hqn
  have hpos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hle : m ≤ q - 1 := Nat.le_of_dvd hpos hdvd
  omega

/-- Under the prime-divisor order hypothesis for `n ≠ 0`, $n \equiv 1 \pmod m$. -/
theorem modEq_one_of_ord_prime {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m) :
    n ≡ 1 [MOD m] := by
  have haux : ∀ k : ℕ, k ≠ 0 →
      (∀ q : ℕ, q.Prime → q ∣ k → m ∣ q - 1) → k ≡ 1 [MOD m] := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hdiv
      by_cases hk1 : k = 1
      · subst hk1; rfl
      · let q := k.minFac
        have hq : q.Prime := Nat.minFac_prime hk1
        have hqk : q ∣ k := Nat.minFac_dvd k
        obtain ⟨r, hr⟩ := hqk
        have hr_ne : r ≠ 0 := by
          intro h0; subst h0; exact hk (by simpa using hr)
        have hr_lt : r < k := by
          have := hq.one_lt; have : 0 < r := Nat.pos_of_ne_zero hr_ne; nlinarith
        have hr_mod : r ≡ 1 [MOD m] := ih r hr_lt hr_ne fun p hp hpr ↦
          hdiv p hp (dvd_trans hpr ⟨q, by rw [hr, mul_comm]⟩)
        have hq_mod : q ≡ 1 [MOD m] :=
          ((Nat.modEq_iff_dvd' hq.pos).mpr (hdiv q hq ⟨r, hr⟩)).symm
        rw [hr]
        simpa using hq_mod.mul hr_mod
  exact haux n (NeZero.ne n) (fun q hq hqn ↦ dvd_prime_sub_one_of_ord_prime hord_q hq hqn)

/-- When `1 < n`, `(s : ZMod n) ^ m = 1` together with the prime-divisor order hypothesis forces
`orderOf (s : ZMod n) = m`. -/
theorem orderOf_zmod_eq_of_ord_prime {m n : ℕ} {s : ℤ} (hn : 1 < n)
    (hs : (s : ZMod n) ^ m = 1)
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m) :
    orderOf (s : ZMod n) = m := by
  have hdvd₁ : orderOf (s : ZMod n) ∣ m := orderOf_dvd_of_pow_eq_one hs
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hpow : (s : ZMod q) ^ orderOf (s : ZMod n) = 1 := by
    have h1 := congrArg (ZMod.castHom hqn (ZMod q)) (pow_orderOf_eq_one (s : ZMod n))
    rw [map_pow, map_intCast, map_one] at h1
    exact h1
  have hdvd₂ : m ∣ orderOf (s : ZMod n) := by
    rw [← hord_q q hq hqn]
    exact orderOf_dvd_of_pow_eq_one hpow
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

/-- Under the prime-divisor order hypothesis, $\gcd(s^a - 1, n) = 1$ for every `a : ℕ` not
divisible by `m`. -/
theorem gcd_pow_sub_one_eq_one {m n : ℕ} {s : ℤ}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    (a : ℕ) (ha : ¬ m ∣ a) :
    Int.gcd (s ^ a - 1) n = 1 := by
  by_contra hne
  let d : ℕ := Int.gcd (s ^ a - 1) n
  have hd_dvd_n : d ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (s ^ a - 1) (n : ℤ))
  let q : ℕ := d.minFac
  have hq : q.Prime := Nat.minFac_prime hne
  have hqd : q ∣ d := Nat.minFac_dvd d
  have hqn : q ∣ n := dvd_trans hqd hd_dvd_n
  have hqs : (q : ℤ) ∣ s ^ a - 1 :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hqd) (Int.gcd_dvd_left (s ^ a - 1) (n : ℤ))
  have hzero : ((s ^ a - 1 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (s ^ a - 1) q).mpr hqs
  have hpow : (s : ZMod q) ^ a = 1 := by
    push_cast at hzero
    exact sub_eq_zero.mp hzero
  have hdvd : m ∣ a := by
    rw [← hord_q q hq hqn]
    exact orderOf_dvd_of_pow_eq_one hpow
  exact ha hdvd

/-- Under the prime-divisor order hypothesis, `(unitMod m n s hs) ^ a - 1` is a unit in `ZMod n`
for every integer `a` not divisible by `m`. -/
theorem isUnit_zpow_sub_one {m n : ℕ} {s : ℤ} [NeZero m]
    (hs : (s : ZMod n) ^ m = 1)
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    (a : ℤ) (ha : ¬ (m : ℤ) ∣ a) :
    IsUnit ((((unitMod m n s hs) ^ a : (ZMod n)ˣ) : ZMod n) - 1) := by
  have hm_pos : (0 : ℤ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let r : ℕ := (a % (m : ℤ)).toNat
  have hr_nonneg : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a (ne_of_gt hm_pos)
  have hr_cast : (r : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < m := by
    have := Int.emod_lt_of_pos a hm_pos; omega
  have hr_ne0 : r ≠ 0 := by
    intro h0; apply ha
    have hmod0 : a % (m : ℤ) = 0 := by rw [← hr_cast, h0]; rfl
    exact Int.dvd_of_emod_eq_zero hmod0
  have hr_ndvd : ¬ m ∣ r := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr_ne0) hr_lt
  have hupow : (unitMod m n s hs) ^ a = (unitMod m n s hs) ^ r := by
    rw [← zpow_natCast, hr_cast]
    conv_lhs => rw [← Int.mul_ediv_add_emod a (m : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, unitMod_pow_eq_one, one_zpow, one_mul]
  rw [hupow, Units.val_pow_eq_pow_val, val_unitMod]
  have hgcd : Int.gcd (s ^ r - 1) n = 1 := gcd_pow_sub_one_eq_one hord_q r hr_ndvd
  have hbez := Int.gcd_eq_gcd_ab (s ^ r - 1) (n : ℤ)
  rw [hgcd, Nat.cast_one] at hbez
  have hmul : ((s : ZMod n) ^ r - 1) * (Int.gcdA (s ^ r - 1) (n : ℤ) : ZMod n) = 1 := by
    have hcast := congrArg (fun z : ℤ ↦ (z : ZMod n)) hbez.symm
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_one,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast
  exact ⟨⟨(s : ZMod n) ^ r - 1, (Int.gcdA (s ^ r - 1) (n : ℤ) : ZMod n), hmul,
    by rw [mul_comm]; exact hmul⟩, rfl⟩

private lemma eq_one_of_zpow_eq_one_of_gcd_eq_one {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} {u : BassMetacyclicGroup m n s hs}
    (hu : u ∈ normalSubgroup m n s hs) {t : ℤ} (ht : u ^ t = 1) (hgcd : Int.gcd t n = 1) :
    u = 1 := by
  have hbez := Int.gcd_eq_gcd_ab t (n : ℤ)
  rw [hgcd, Nat.cast_one] at hbez
  have hun : u ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]; exact pow_n_eq_one_of_mem_normalSubgroup hu
  calc u = u ^ (1 : ℤ) := (zpow_one u).symm
    _ = u ^ (t * Int.gcdA t (n : ℤ) + (n : ℤ) * Int.gcdB t (n : ℤ)) := by rw [← hbez]
    _ = (u ^ t) ^ Int.gcdA t (n : ℤ) * (u ^ (n : ℤ)) ^ Int.gcdB t (n : ℤ) := by
        rw [zpow_add, zpow_mul, zpow_mul]
    _ = 1 := by rw [ht, hun, one_zpow, one_zpow, mul_one]

/-- If `g ∉ normalSubgroup m n s hs` and `g ^ k ∈ normalSubgroup m n s hs` for some `k : ℤ`,
then `g ^ k = 1`. -/
theorem zpow_eq_one_of_notMem_normalSubgroup {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {g : BassMetacyclicGroup m n s hs} (hg : g ∉ normalSubgroup m n s hs)
    (k : ℤ) (hk : g ^ k ∈ normalSubgroup m n s hs) :
    g ^ k = 1 := by
  obtain ⟨r, hr, h, hh, rfl⟩ := exists_x_pow_mul_mem_normalSubgroup g
  have hr_ne0 : r ≠ 0 := by
    intro h0; subst h0; rw [pow_zero, one_mul] at hg; exact hg hh
  have hr_ndvd : ¬ m ∣ r := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr_ne0) hr
  let u : BassMetacyclicGroup m n s hs := (x m n s hs ^ r * h) ^ k
  have hu_mem : u ∈ normalSubgroup m n s hs := hk
  have hcomm : (x m n s hs ^ r * h)⁻¹ * u * (x m n s hs ^ r * h) = u := by
    have hc : Commute (x m n s hs ^ r * h) u := Commute.zpow_right (Commute.refl _) k
    rw [mul_assoc, ← hc.eq, inv_mul_cancel_left]
  have hconj : (x m n s hs ^ r * h)⁻¹ * u * (x m n s hs ^ r * h) = u ^ (s ^ r) := by
    calc (x m n s hs ^ r * h)⁻¹ * u * (x m n s hs ^ r * h)
        = h⁻¹ * ((x m n s hs ^ r)⁻¹ * u * x m n s hs ^ r) * h := by group
      _ = h⁻¹ * u ^ (s ^ r) * h := by rw [conj_x_pow_mem_normalSubgroup hu_mem r]
      _ = h⁻¹ * (h * u ^ (s ^ r)) := by
          rw [mul_assoc, mem_normalSubgroup_comm (Subgroup.zpow_mem _ hu_mem _) hh]
      _ = u ^ (s ^ r) := inv_mul_cancel_left h _
  have hpow : u ^ (s ^ r - 1) = 1 := by
    rw [zpow_sub, zpow_one, ← hconj, hcomm, mul_inv_cancel]
  exact eq_one_of_zpow_eq_one_of_gcd_eq_one hu_mem hpow (gcd_pow_sub_one_eq_one hord_q r hr_ndvd)

/-- If `g ∉ normalSubgroup m n s hs` and `g ^ k ∈ normalSubgroup m n s hs` for some `k : ℕ`,
then `g ^ k = 1`. -/
theorem pow_eq_one_of_notMem_normalSubgroup {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {g : BassMetacyclicGroup m n s hs} (hg : g ∉ normalSubgroup m n s hs)
    (k : ℕ) (hk : g ^ k ∈ normalSubgroup m n s hs) :
    g ^ k = 1 := by
  simpa using zpow_eq_one_of_notMem_normalSubgroup hord_q hg (k : ℤ) (by simpa using hk)

/-- Every element outside `normalSubgroup m n s hs` satisfies `g ^ m = 1`. -/
theorem pow_m_eq_one_of_notMem_normalSubgroup {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {g : BassMetacyclicGroup m n s hs} (hg : g ∉ normalSubgroup m n s hs) :
    g ^ m = 1 := by
  apply pow_eq_one_of_notMem_normalSubgroup hord_q hg m
  rw [← quotientHom_eq_one_iff, map_pow]
  have hord : orderOf (quotientHom m n s hs g) ∣ m := by
    have h := orderOf_dvd_natCard (quotientHom m n s hs g)
    rwa [natCard_quotient] at h
  exact orderOf_dvd_iff_pow_eq_one.mp hord

/-- For any subgroup `M`, any `u ∈ normalSubgroup m n s hs`, and any `i : ℕ`,
if `u ^ (s ^ i) ∈ M`, then `u ∈ M`. -/
theorem mem_of_zpow_pow_mem_nat {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    {M : Subgroup (BassMetacyclicGroup m n s hs)} {u : BassMetacyclicGroup m n s hs}
    (hu : u ∈ normalSubgroup m n s hs) {i : ℕ} (hmem : u ^ (s ^ i) ∈ M) :
    u ∈ M := by
  let r : ℕ := m - i % m
  have hir_dvd : m ∣ i + r := by
    have hlt : i % m < m := Nat.mod_lt i (NeZero.pos m)
    refine ⟨i / m + 1, ?_⟩
    have hdm : m * (i / m) + i % m = i := Nat.div_add_mod i m
    dsimp only [r]
    rw [mul_add, mul_one]
    omega
  obtain ⟨q, hq⟩ := hir_dvd
  have hmod : ((s ^ (i + r) - 1 : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [hq, pow_mul, hs, one_pow, sub_self]
  have hdvd : (n : ℤ) ∣ s ^ (i + r) - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (s ^ (i + r) - 1) n).mp hmod
  obtain ⟨t, ht⟩ := hdvd
  have hu_eq : (u ^ (s ^ i)) ^ (s ^ r) = u := by
    rw [← zpow_mul, ← pow_add]
    have hsr : s ^ (i + r) = 1 + (n : ℤ) * t := by linarith
    rw [hsr, zpow_add, zpow_one, zpow_mul, zpow_natCast,
      pow_n_eq_one_of_mem_normalSubgroup hu, one_zpow, mul_one]
  rw [← hu_eq]
  exact Subgroup.zpow_mem M hmem (s ^ r)

/-- For any subgroup `M` and `u ∈ normalSubgroup m n s hs`, if `u ^ (s ^ i) ∈ M` for some
`i < m`, then `u ∈ M`. -/
theorem mem_of_zpow_pow_mem {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    {M : Subgroup (BassMetacyclicGroup m n s hs)} {u : BassMetacyclicGroup m n s hs}
    (hu : u ∈ normalSubgroup m n s hs) (h : ∃ i < m, u ^ (s ^ i) ∈ M) :
    u ∈ M := by
  obtain ⟨_, _, hmem⟩ := h
  exact mem_of_zpow_pow_mem_nat hu hmem

/-- For any subgroup `M` and `u ∈ normalSubgroup m n s hs`, if `u ^ (s ^ i)` and `u ^ (s ^ j)`
lie in the same left coset of `M` for distinct `i, j < m`, then `u ∈ M`. -/
theorem mem_of_same_coset_zpow_pow {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {M : Subgroup (BassMetacyclicGroup m n s hs)} {u : BassMetacyclicGroup m n s hs}
    (hu : u ∈ normalSubgroup m n s hs) {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j)
    (hmem : (u ^ (s ^ i))⁻¹ * u ^ (s ^ j) ∈ M) :
    u ∈ M := by
  have hlt_case : ∀ a b : ℕ, a < b → b < m → (u ^ (s ^ a))⁻¹ * u ^ (s ^ b) ∈ M → u ∈ M := by
    intro a b hab hbm hcos
    have hpow : (u ^ (s ^ (b - a) - 1)) ^ (s ^ a) ∈ M := by
      rw [← zpow_mul]
      have hexp : (s ^ (b - a) - 1) * s ^ a = s ^ b - s ^ a := by
        rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hab)]
      rw [hexp, zpow_sub]
      have hcomm : u ^ (s ^ b) * (u ^ (s ^ a))⁻¹ = (u ^ (s ^ a))⁻¹ * u ^ (s ^ b) :=
        mem_normalSubgroup_comm (Subgroup.zpow_mem _ hu _)
          (Subgroup.inv_mem _ (Subgroup.zpow_mem _ hu _))
      rwa [hcomm]
    have hsub_mem : u ^ (s ^ (b - a) - 1) ∈ M :=
      mem_of_zpow_pow_mem_nat (Subgroup.zpow_mem _ hu _) hpow
    have hndvd : ¬ m ∣ (b - a) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hgcd : Int.gcd (s ^ (b - a) - 1) n = 1 := gcd_pow_sub_one_eq_one hord_q (b - a) hndvd
    have hbez := Int.gcd_eq_gcd_ab (s ^ (b - a) - 1) (n : ℤ)
    rw [hgcd, Nat.cast_one] at hbez
    have hun : u ^ (n : ℤ) = 1 := by
      rw [zpow_natCast]; exact pow_n_eq_one_of_mem_normalSubgroup hu
    have hu_eq : u = (u ^ (s ^ (b - a) - 1)) ^ Int.gcdA (s ^ (b - a) - 1) (n : ℤ) := by
      calc u = u ^ (1 : ℤ) := (zpow_one u).symm
        _ = u ^ ((s ^ (b - a) - 1) * Int.gcdA (s ^ (b - a) - 1) (n : ℤ) +
              (n : ℤ) * Int.gcdB (s ^ (b - a) - 1) (n : ℤ)) := by rw [← hbez]
        _ = (u ^ (s ^ (b - a) - 1)) ^ Int.gcdA (s ^ (b - a) - 1) (n : ℤ) *
              (u ^ (n : ℤ)) ^ Int.gcdB (s ^ (b - a) - 1) (n : ℤ) := by
            rw [zpow_add, zpow_mul, zpow_mul]
        _ = (u ^ (s ^ (b - a) - 1)) ^ Int.gcdA (s ^ (b - a) - 1) (n : ℤ) := by
            rw [hun, one_zpow, mul_one]
    rw [hu_eq]
    exact Subgroup.zpow_mem M hsub_mem _
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_case i j hlt hj hmem
  · have hinv : (u ^ (s ^ j))⁻¹ * u ^ (s ^ i) ∈ M := by
      have := Subgroup.inv_mem M hmem
      simpa [mul_inv_rev] using this
    exact hlt_case j i hgt hi hinv

/-- For a nonidentity element `u ∈ normalSubgroup m n s hs`, the elements
$u^{s^0}, u^{s^1}, \ldots, u^{s^{m-1}}$ are pairwise distinct. -/
theorem injOn_zpow_pow_of_ne_one {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1}
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m)
    {u : BassMetacyclicGroup m n s hs} (hu : u ∈ normalSubgroup m n s hs) (hu_ne : u ≠ 1) :
    Set.InjOn (fun i : ℕ ↦ u ^ (s ^ i)) (Set.Iio m) := by
  intro i hi j hj heq
  dsimp only at heq
  by_contra hij
  have hmem : (u ^ (s ^ i))⁻¹ * u ^ (s ^ j) ∈ (⊥ : Subgroup (BassMetacyclicGroup m n s hs)) := by
    rw [Subgroup.mem_bot, heq, inv_mul_cancel]
  have hu_bot := mem_of_same_coset_zpow_pow hord_q hu hi hj hij hmem
  exact hu_ne (Subgroup.mem_bot.mp hu_bot)

/-- For a nonidentity element `u ∈ normalSubgroup m n s hs`, every element $u^{s^i}$ (`i < m`)
is nonidentity. -/
theorem zpow_pow_ne_one_of_ne_one {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    {u : BassMetacyclicGroup m n s hs} (hu : u ∈ normalSubgroup m n s hs) (hu_ne : u ≠ 1) :
    ∀ i < m, u ^ (s ^ i) ≠ 1 := by
  intro i hi h1
  have hu_bot : u ∈ (⊥ : Subgroup (BassMetacyclicGroup m n s hs)) :=
    mem_of_zpow_pow_mem hu ⟨i, hi, Subgroup.mem_bot.mpr h1⟩
  exact hu_ne (Subgroup.mem_bot.mp hu_bot)

/-- For every `k : ℕ`, raising to the power `s ^ k` is injective on `normalSubgroup m n s hs`. -/
theorem zpow_pow_injOn_normalSubgroup {m n : ℕ} {s : ℤ} [NeZero m] {hs : (s : ZMod n) ^ m = 1}
    (k : ℕ) :
    Set.InjOn (fun u : BassMetacyclicGroup m n s hs ↦ u ^ (s ^ k))
      (normalSubgroup m n s hs : Set (BassMetacyclicGroup m n s hs)) := by
  intro u hu v hv heq
  dsimp only at heq
  have hcomm : Commute u v⁻¹ := mem_normalSubgroup_comm hu (Subgroup.inv_mem _ hv)
  have hpow : (u * v⁻¹) ^ (s ^ k) = 1 := by
    rw [hcomm.mul_zpow, inv_zpow, heq, mul_inv_cancel]
  have hmem : u * v⁻¹ ∈ (⊥ : Subgroup (BassMetacyclicGroup m n s hs)) :=
    mem_of_zpow_pow_mem_nat (Subgroup.mul_mem _ hu (Subgroup.inv_mem _ hv))
      (Subgroup.mem_bot.mpr hpow)
  exact eq_of_mul_inv_eq_one (Subgroup.mem_bot.mp hmem)

end PrimeOrderLemmas

/-! ### 5. Canonical $G_{2,3} \cong D_3$ and Isomorphism Criterion -/

section G23

/-- Canonical exceptional metacyclic group $G_{2,3} = \langle x, y \mid x^2 = y^3 = 1,\;
x^{-1} y x = y^{-1} \rangle \cong D_3$. -/
abbrev G23 : Type := BassMetacyclicGroup 2 3 (-1) (by decide)

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma zmod3_eq_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a
  · left; rfl
  · right; left; rfl
  · right; right; rfl

/-- Explicit isomorphism identifying `BassMetacyclicGroup.G23` with `DihedralGroup 3`. -/
@[expose] def g23MulEquivDihedralThree : G23 ≃* DihedralGroup 3 where
  toFun g :=
    if Multiplicative.toAdd g.right = 0 then
      DihedralGroup.r (Multiplicative.toAdd g.left)
    else
      DihedralGroup.sr (-(Multiplicative.toAdd g.left))
  invFun
    | DihedralGroup.r i => ⟨Multiplicative.ofAdd i, 1⟩
    | DihedralGroup.sr i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd (1 : ZMod 2)⟩
  left_inv g := by
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g.right) with h0 | h1
    · simp only [h0, ↓reduceIte]
      exact SemidirectProduct.ext (by simp) (Multiplicative.toAdd.injective (by simp [h0]))
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h1, h10, ↓reduceIte, neg_neg]
      exact SemidirectProduct.ext (by simp) (Multiplicative.toAdd.injective (by simp [h1]))
  right_inv d := by
    cases d with
    | r i => simp
    | sr i =>
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h10]
  map_mul' g₁ g₂ := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hneg :
        (((unitMod 2 3 (-1) (by decide))⁻¹ ^ (ZMod.cast (1 : ZMod 2) : ℤ) : (ZMod 3)ˣ) :
          ZMod 3) = -1 := by
      decide
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g₁.right) with h₁ | h₁ <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g₂.right) with h₂ | h₂
    · simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SplitMetacyclicGroup.action_apply_toAdd, h₁, h₂]
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SplitMetacyclicGroup.action_apply_toAdd, toAdd_mul, h₁, h₂, zero_add, h10, ↓reduceIte,
        ZMod.cast_zero, zpow_zero, Units.val_one, one_mul, DihedralGroup.r_mul_sr]
      congr 1; ring
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SplitMetacyclicGroup.action_apply_toAdd, toAdd_mul, h₁, h₂, add_zero, h10, ↓reduceIte,
        hneg, DihedralGroup.sr_mul_r]
      congr 1; ring
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SplitMetacyclicGroup.action_apply_toAdd, toAdd_mul, h₁, h₂, h11, h10, ↓reduceIte,
        hneg, DihedralGroup.sr_mul_sr]
      congr 1; ring

@[simp, grind =]
theorem g23MulEquivDihedralThree_x :
    g23MulEquivDihedralThree (x 2 3 (-1) (by decide)) = DihedralGroup.sr 0 := by
  decide

@[simp, grind =]
theorem g23MulEquivDihedralThree_y :
    g23MulEquivDihedralThree (y 2 3 (-1) (by decide)) = DihedralGroup.r 1 := by
  decide

@[simp, grind =]
theorem g23MulEquivDihedralThree_symm_r (i : ZMod 3) :
    g23MulEquivDihedralThree.symm (DihedralGroup.r i) = ⟨Multiplicative.ofAdd i, 1⟩ := rfl

@[simp, grind =]
theorem g23MulEquivDihedralThree_symm_sr (i : ZMod 3) :
    g23MulEquivDihedralThree.symm (DihedralGroup.sr i) =
      ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd (1 : ZMod 2)⟩ := rfl

/-- Isomorphism characterization for $G_{2,3}$: under `orderOf (s : ZMod n) = m` and
`∀ q, q.Prime → q ∣ n → orderOf (s : ZMod q) = m`, `BassMetacyclicGroup m n s hs` is isomorphic
to `G23` if and only if `m = 2 ∧ n = 3`. -/
theorem nonempty_mulEquiv_G23_iff {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    (hs : (s : ZMod n) ^ m = 1) (hord_n : orderOf (s : ZMod n) = m)
    (hord_q : ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = m) :
    Nonempty (BassMetacyclicGroup m n s hs ≃* G23) ↔ m = 2 ∧ n = 3 := by
  constructor
  · rintro ⟨e⟩
    have hcard : m * n = 6 := by
      have hc := Nat.card_congr e.toEquiv
      rw [nat_card, nat_card] at hc
      exact hc
    have hnoncomm : ¬ IsMulCommutative (BassMetacyclicGroup m n s hs) := by
      intro hcomm
      have hcommD : IsMulCommutative (DihedralGroup 3) :=
        ⟨⟨fun a b ↦ by
          let φ := e.trans g23MulEquivDihedralThree
          calc a * b = φ (φ.symm a) * φ (φ.symm b) := by
                rw [φ.apply_symm_apply, φ.apply_symm_apply]
            _ = φ (φ.symm a * φ.symm b) := (map_mul φ _ _).symm
            _ = φ (φ.symm b * φ.symm a) := by rw [hcomm.is_comm.comm]
            _ = φ (φ.symm b) * φ (φ.symm a) := map_mul φ _ _
            _ = b * a := by rw [φ.apply_symm_apply, φ.apply_symm_apply]⟩⟩
      exact DihedralGroup.not_commutative (by decide) (by decide) hcommD
    have hm_ne1 : m ≠ 1 := by
      intro hm1; apply hnoncomm
      rw [SplitMetacyclicGroup.isMulCommutative_iff, inv_eq_one]
      exact Units.ext (by simpa [hm1] using hs)
    have hn_ne1 : n ≠ 1 := by
      intro hn1; apply hnoncomm
      rw [SplitMetacyclicGroup.isMulCommutative_iff]
      have : Subsingleton (ZMod n) := by subst hn1; infer_instance
      exact Units.ext (Subsingleton.elim _ _)
    have hmod : n ≡ 1 [MOD m] := modEq_one_of_ord_prime hord_q
    have hm_ge2 : 2 ≤ m := by have := NeZero.pos m; omega
    have hn_ge2 : 2 ≤ n := by have := NeZero.pos n; omega
    have hm_le3 : m ≤ 3 := by nlinarith
    have hcases : (m = 2 ∧ n = 3) ∨ (m = 3 ∧ n = 2) := by
      interval_cases m <;> [left; right] <;> exact ⟨rfl, by omega⟩
    rcases hcases with h23 | ⟨rfl, rfl⟩
    · exact h23
    · exact absurd hmod (by decide)
  · rintro ⟨rfl, rfl⟩
    have hs_eq : (s : ZMod 3) = ((-1 : ℤ) : ZMod 3) := by
      rcases zmod3_eq_cases (s : ZMod 3) with h0 | h1 | h2
      · rw [h0] at hord_n
        have : orderOf (0 : ZMod 3) = 0 := orderOf_zero (ZMod 3)
        omega
      · rw [h1] at hord_n
        have : orderOf (1 : ZMod 3) = 1 := orderOf_one
        omega
      · rw [h2]; decide
    exact ⟨mulEquivOfZModEq hs (by decide) hs_eq⟩

end G23

/-! ### 6. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Intended-domain witness $(m, n, s) = (2, 3, -1)$: $\mathrm{ord}_3(-1) = 2$. -/
theorem witness23_orderOf_n : orderOf ((-1 : ℤ) : ZMod 3) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- Intended-domain witness $(m, n, s) = (2, 3, -1)$: prime-divisor order condition. -/
theorem witness23_orderOf_prime :
    ∀ q : ℕ, q.Prime → q ∣ 3 → orderOf ((-1 : ℤ) : ZMod q) = 2 := by
  intro q hq hq3
  have hEq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
  subst hEq; exact witness23_orderOf_n

/-- Intended-domain witness $(m, n, s) = (3, 7, 2)$ (non-dihedral prime $n$):
$\mathrm{ord}_7(2) = 3$. -/
theorem witness37_orderOf_n : orderOf ((2 : ℤ) : ZMod 7) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- Intended-domain witness $(m, n, s) = (3, 7, 2)$: prime-divisor order condition. -/
theorem witness37_orderOf_prime :
    ∀ q : ℕ, q.Prime → q ∣ 7 → orderOf ((2 : ℤ) : ZMod q) = 3 := by
  intro q hq hq7
  have hEq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq7
  subst hEq; exact witness37_orderOf_n

/-- Intended-domain witness $(m, n, s) = (2, 9, -1)$ (prime-power $n = 3^2$):
$\mathrm{ord}_9(-1) = 2$. -/
theorem witness29_orderOf_n : orderOf ((-1 : ℤ) : ZMod 9) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- Intended-domain witness $(m, n, s) = (2, 9, -1)$: prime-divisor order condition. -/
theorem witness29_orderOf_prime :
    ∀ q : ℕ, q.Prime → q ∣ 9 → orderOf ((-1 : ℤ) : ZMod q) = 2 := by
  intro q hq hq9
  have hq3 : q ∣ 3 := hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 from hq9)
  have hEq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
  subst hEq; exact witness23_orderOf_n

/-- Intended-domain witness $(m, n, s) = (3, 133, 11)$ (non-dihedral composite $n = 7 \cdot 19$):
$\mathrm{ord}_{133}(11) = 3$. -/
theorem witness3_133_orderOf_n : orderOf ((11 : ℤ) : ZMod 133) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- Intended-domain witness $(m, n, s) = (3, 133, 11)$: prime-divisor order condition over the
prime divisors $7$ and $19$ of $133$. -/
theorem witness3_133_orderOf_prime :
    ∀ q : ℕ, q.Prime → q ∣ 133 → orderOf ((11 : ℤ) : ZMod q) = 3 := by
  intro q hq hq133
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases hq.dvd_mul.mp (show q ∣ 7 * 19 from hq133) with hq7 | hq19
  · have hEq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq7
    subst hEq; exact orderOf_eq_prime (by decide) (by decide)
  · have hEq : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq19
    subst hEq; exact orderOf_eq_prime (by decide) (by decide)

/-- Concrete non-isomorphism check: $G_{3,133}^\star$ with $s = 11$ is not isomorphic to
$G_{2,3}$. -/
theorem witness3_133_not_mulEquiv_G23 :
    ¬ Nonempty
      (BassMetacyclicGroup 3 133 11 (pow_eq_one_of_orderOf_eq witness3_133_orderOf_n) ≃* G23) := by
  rw [nonempty_mulEquiv_G23_iff _ witness3_133_orderOf_n witness3_133_orderOf_prime]
  decide

end Witnesses

end BassMetacyclicGroup

end Papers.arxiv_2502_13409

end
