module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Exponent
public import Papers.arxiv_2505_06130.Defs
public import Papers.arxiv_2505_06130.MultiplierSubgroups
public import Papers.arxiv_2505_06130.UniversalPresentations

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.TriangleGroup.Signatures
import TauCeti.RepresentationTheory.CharacterTable.Galois
import TauCeti.RepresentationTheory.CharacterTable.ProductOne

/-!
# Burnside's Theorem VII (1911), Finite Groups, and Spherical/Euclidean Parameters

This module formalizes the finite-group and spherical/Euclidean parameter results from Section 2 of
Daan Heus, *"Powers of commutators in infinite groups"* (`arXiv:2505.06130v1`), under standard
Lean axioms:

* Burnside's Theorem VII (1911): in a finite group `G`, raising three conjugacy classes `C, D, E`
  to a power `s` coprime to `Monoid.exponent G` preserves the number of product representations
  `x * y = z` (`x ∈ C`, `y ∈ D`) for any `z ∈ E` and `z' ∈ E ^ s`.
* Finite groups are quasi-Burnside, quasi-Honda, and Honda.
* Implication `(3) ⇒ (1)` of the main quasi-Burnside classification: whenever
  `1 / k + 1 / l + 1 / m ≥ 1` or `r ∈ {±1}`, every group is `(k, l, m, r)`-quasi-Burnside.

## Main declarations

* `Papers.«arxiv-2505.06130».conjClassPow`, `Papers.«arxiv-2505.06130».conjClassZPow`: raising a
  conjugacy class to a natural-number or integer power.
* `Papers.«arxiv-2505.06130».burnside_theorem_vii_nat`,
  `Papers.«arxiv-2505.06130».burnside_theorem_vii`: Burnside's Theorem VII (1911) on structure
  constants under powers coprime to the group exponent.
* `Papers.«arxiv-2505.06130».isQuasiBurnside_of_finite`,
  `Papers.«arxiv-2505.06130».isQuasiHonda_of_finite`,
  `Papers.«arxiv-2505.06130».isHonda_of_finite`,
  `Papers.«arxiv-2505.06130».isQuasiBurnside_and_isQuasiHonda_and_isHonda_of_finite`: every finite
  group is quasi-Burnside, quasi-Honda, and Honda.
* `Papers.«arxiv-2505.06130».forall_isParamsQuasiBurnside_of_inv_sum_ge_one_or_abs_eq_one`:
  implication `(3) ⇒ (1)` of the quasi-Burnside classification.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06130v1`):
* `\label{Proposition: Finite groups qb, qh, h}`: `conjClassPow`, `conjClassZPow`,
  `burnside_theorem_vii_nat`, `burnside_theorem_vii`, `isQuasiBurnside_of_finite`,
  `isQuasiHonda_of_finite`, `isHonda_of_finite`,
  `isQuasiBurnside_and_isQuasiHonda_and_isHonda_of_finite`.
* `\label{introduction theorem qB}` (`(3) ⇒ (1)`):
  `forall_isParamsQuasiBurnside_of_inv_sum_ge_one_or_abs_eq_one`.
-/

public section

namespace Papers.arxiv_2505_06130

universe u

/-! ### Conjugacy Class Powers -/

/-- Raising a conjugacy class `C : ConjClasses G` to a natural-number power `n`. -/
@[expose] def conjClassPow {G : Type u} [Monoid G] (C : ConjClasses G) (n : ℕ) : ConjClasses G :=
  Quotient.lift (fun c : G ↦ ConjClasses.mk (c ^ n))
    (fun _ _ (h : IsConj _ _) ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (h.pow n)) C

/-- Unfolding lemma for `conjClassPow`. -/
theorem conjClassPow_def {G : Type u} [Monoid G] (C : ConjClasses G) (n : ℕ) :
    conjClassPow C n =
      Quotient.lift (fun c : G ↦ ConjClasses.mk (c ^ n))
        (fun _ _ (h : IsConj _ _) ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (h.pow n)) C := rfl

@[simp] theorem conjClassPow_mk {G : Type u} [Monoid G] (c : G) (n : ℕ) :
    conjClassPow (ConjClasses.mk c) n = ConjClasses.mk (c ^ n) := rfl

@[simp] theorem conjClassPow_zero {G : Type u} [Monoid G] (C : ConjClasses G) :
    conjClassPow C 0 = ConjClasses.mk 1 := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C; simp

@[simp] theorem conjClassPow_one {G : Type u} [Monoid G] (C : ConjClasses G) :
    conjClassPow C 1 = C := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C; simp

/-- Iterated natural-number powers of a conjugacy class multiply exponents. -/
theorem conjClassPow_mul {G : Type u} [Monoid G] (C : ConjClasses G) (m n : ℕ) :
    conjClassPow (conjClassPow C m) n = conjClassPow C (m * n) := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C; simp [pow_mul]

/-- Inversion of a conjugacy class `C : ConjClasses G`, mapping `[c]` to `[c⁻¹]`. -/
@[expose] def conjClassInv {G : Type u} [Group G] (C : ConjClasses G) : ConjClasses G :=
  Quotient.lift (fun c : G ↦ ConjClasses.mk c⁻¹)
    (fun _ _ (h : IsConj _ _) ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (by
      obtain ⟨g, rfl⟩ := isConj_iff.mp h
      exact isConj_iff.mpr ⟨g, by simp [mul_assoc]⟩)) C

/-- Unfolding lemma for `conjClassInv`. -/
theorem conjClassInv_def {G : Type u} [Group G] (C : ConjClasses G) :
    conjClassInv C =
      Quotient.lift (fun c : G ↦ ConjClasses.mk c⁻¹)
        (fun _ _ (h : IsConj _ _) ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (by
          obtain ⟨g, rfl⟩ := isConj_iff.mp h
          exact isConj_iff.mpr ⟨g, by simp [mul_assoc]⟩)) C := rfl

@[simp] theorem conjClassInv_mk {G : Type u} [Group G] (c : G) :
    conjClassInv (ConjClasses.mk c) = ConjClasses.mk c⁻¹ := rfl

/-- Inversion commutes with natural-number powers of conjugacy classes. -/
theorem conjClassPow_inv {G : Type u} [Group G] (C : ConjClasses G) (n : ℕ) :
    conjClassInv (conjClassPow C n) = conjClassPow (conjClassInv C) n := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C
  simp [inv_pow]

/-- Raising a conjugacy class `C : ConjClasses G` to an integer power `s`. -/
@[expose] def conjClassZPow {G : Type u} [Group G] (C : ConjClasses G) (s : ℤ) : ConjClasses G :=
  Quotient.lift (fun c : G ↦ ConjClasses.mk (c ^ s))
    (fun _ _ (h : IsConj _ _) ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (by
      obtain ⟨g, rfl⟩ := isConj_iff.mp h
      rw [conj_zpow]
      exact isConj_iff.mpr ⟨g, rfl⟩)) C

/-- Unfolding lemma for `conjClassZPow`. -/
theorem conjClassZPow_def {G : Type u} [Group G] (C : ConjClasses G) (s : ℤ) :
    conjClassZPow C s =
      Quotient.lift (fun c : G ↦ ConjClasses.mk (c ^ s))
        (fun _ _ (h : IsConj _ _) ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (by
          obtain ⟨g, rfl⟩ := isConj_iff.mp h
          rw [conj_zpow]
          exact isConj_iff.mpr ⟨g, rfl⟩)) C := rfl

@[simp] theorem conjClassZPow_mk {G : Type u} [Group G] (c : G) (s : ℤ) :
    conjClassZPow (ConjClasses.mk c) s = ConjClasses.mk (c ^ s) := rfl

@[simp] theorem conjClassZPow_natCast {G : Type u} [Group G] (C : ConjClasses G) (n : ℕ) :
    conjClassZPow C (n : ℤ) = conjClassPow C n := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C; simp

@[simp] theorem conjClassZPow_one {G : Type u} [Group G] (C : ConjClasses G) :
    conjClassZPow C 1 = C := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C; simp

@[simp] theorem conjClassZPow_neg_one {G : Type u} [Group G] (C : ConjClasses G) :
    conjClassZPow C (-1) = conjClassInv C := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C; simp

/-- Iterated integer powers of a conjugacy class multiply exponents. -/
theorem conjClassZPow_mul {G : Type u} [Group G] (C : ConjClasses G) (r s : ℤ) :
    conjClassZPow (conjClassZPow C r) s = conjClassZPow C (r * s) := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C; simp [zpow_mul]

/-- Inversion commutes with integer powers of conjugacy classes. -/
theorem conjClassZPow_inv {G : Type u} [Group G] (C : ConjClasses G) (s : ℤ) :
    conjClassInv (conjClassZPow C s) = conjClassZPow (conjClassInv C) s := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C
  simp

/-- Compatibility of `conjClassPow` with `conjClassPowUnit`. -/
theorem conjClassPow_eq_conjClassPowUnit {G : Type u} [Group G] {N : ℕ} (C : ConjClasses G)
    (r : (ZMod N)ˣ) : conjClassPow C (r : ZMod N).val = conjClassPowUnit C r := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C; rfl

/-- If every element of `G` satisfies `g ^ n = 1` and `(j : ℤ) ≡ s [ZMOD n]`, then
`conjClassZPow C s = conjClassPow C j`. -/
theorem conjClassZPow_eq_conjClassPow_of_modEq {G : Type u} [Group G] {n : ℕ}
    (hn : ∀ g : G, g ^ n = 1) (C : ConjClasses G) {s : ℤ} {j : ℕ}
    (hmod : (j : ℤ) ≡ s [ZMOD n]) : conjClassZPow C s = conjClassPow C j := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C
  simp only [conjClassZPow_mk, conjClassPow_mk]
  congr 1
  rw [← zpow_natCast]
  by_cases hn0 : n = 0
  · subst hn0; exact congrArg (c ^ ·) (Int.modEq_zero_iff.mp hmod).symm
  · have : NeZero n := ⟨hn0⟩
    exact (zpow_eq_zpow_of_zmod_eq dvd_rfl (hn c)
      ((ZMod.intCast_eq_intCast_iff _ _ n).mpr hmod)).symm

/-! ### Burnside's Theorem VII (1911) -/

private def mulFiberEquivStructureConstant {G : Type u} [Group G] (C D : ConjClasses G) (z : G) :
    {p : G × G // p.1 ∈ C.carrier ∧ p.2 ∈ D.carrier ∧ p.1 * p.2 = z} ≃
      {p : C.carrier × D.carrier // (p.1.1 : G) * p.2.1 = z} where
  toFun p := ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩), p.2.2.2⟩
  invFun q := ⟨(q.1.1.1, q.1.2.1), q.1.1.2, q.1.2.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma natCard_mulFiber_eq_structureConstant {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] (C D E : ConjClasses G) {z : G} (hz : z ∈ E.carrier) :
    Nat.card {p : G × G // p.1 ∈ C.carrier ∧ p.2 ∈ D.carrier ∧ p.1 * p.2 = z} =
      TauCeti.structureConstant C D E := by
  have hmk : ConjClasses.mk z = E := ConjClasses.mem_carrier_iff_mk_eq.mp hz
  rw [← hmk, Nat.card_congr (mulFiberEquivStructureConstant C D z), Nat.card_eq_fintype_card,
    TauCeti.structureConstant_mk]
  exact Fintype.card_of_subtype _ (by simp)

private lemma card_conjClassPow_carrier {G : Type u} [Group G] [Finite G] (C : ConjClasses G)
    {j : ℕ} (hj : Nat.Coprime j (Monoid.exponent G)) :
    Nat.card (conjClassPow C j).carrier = Nat.card C.carrier := by
  let n := Monoid.exponent G
  have hn_pos : 0 < n := (Monoid.ExponentExists.of_finite (G := G)).exponent_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime j hj
  let j' : ℕ := ((u⁻¹ : (ZMod n)ˣ) : ZMod n).val
  have hjj' : ((j * j' : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    push_cast
    have hu : (j : ZMod n) = (u : ZMod n) := rfl
    have hu' : (j' : ZMod n) = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) :=
      ZMod.natCast_zmod_val ((u⁻¹ : (ZMod n)ˣ) : ZMod n)
    rw [hu, hu', ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hpow_jj' : ∀ g : G, g ^ (j * j') = g := fun g ↦ by
    rw [← zpow_natCast]
    exact (zpow_eq_zpow_of_zmod_eq dvd_rfl (Monoid.pow_exponent_eq_one g)
      (by exact_mod_cast hjj')).trans (zpow_one g)
  refine (Nat.card_congr ?_).symm
  exact
    { toFun := fun x ↦ ⟨x.1 ^ j, by
        rw [ConjClasses.mem_carrier_iff_mk_eq, ← conjClassPow_mk,
          ConjClasses.mem_carrier_iff_mk_eq.mp x.2]⟩
      invFun := fun y ↦ ⟨y.1 ^ j', by
        obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C
        rw [ConjClasses.mem_carrier_iff_mk_eq]
        have hy := congrArg (fun K ↦ conjClassPow K j')
          (ConjClasses.mem_carrier_iff_mk_eq.mp y.2)
        rw [conjClassPow_mk, conjClassPow_mul] at hy
        exact hy.trans (by simp [hpow_jj' c])⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp only; rw [← pow_mul, hpow_jj'])
      right_inv := fun y ↦ Subtype.ext (by dsimp only; rw [← pow_mul, Nat.mul_comm, hpow_jj']) }

private lemma tauCeti_conjClassPow_inv {G : Type u} [Group G] (C : ConjClasses G) (n : ℕ) :
    (conjClassPow C n)⁻¹ = conjClassPow C⁻¹ n := by
  obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective C
  simp [ConjClasses.inv_mk, inv_pow]

private lemma structureConstant_conjClassPow_eq {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (C D E : ConjClasses G) {j : ℕ} (hj : Nat.Coprime j (Monoid.exponent G)) :
    TauCeti.structureConstant (conjClassPow C j) (conjClassPow D j) (conjClassPow E j) =
      TauCeti.structureConstant C D E := by
  let K := AlgebraicClosure ℚ
  let _ : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let n := Monoid.exponent G
  have hn_pos : 0 < n := (Monoid.ExponentExists.of_finite (G := G)).exponent_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨σ, hσ⟩ := hζ.exists_algEquiv_apply_eq_pow_of_coprime hj.symm
    (Polynomial.cyclotomic.irreducible_rat hn_pos)
  have hchar (X : ConjClasses G) (i : Fin (Nat.card (ConjClasses G))) :
      σ (TauCeti.characterTable K G i X) = TauCeti.characterTable K G i (conjClassPow X j) := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective X
    rw [conjClassPow_mk, TauCeti.characterTable_apply, TauCeti.characterTable_apply,
      ← TauCeti.character_irreducibleRepresentation K i]
    exact Representation.map_character_eq_character_pow_of_isPrimitiveRoot
      (TauCeti.irreducibleRepresentation K i) hζ
      (Monoid.pow_exponent_eq_one g) σ.toAlgHom.toRingHom hσ
  have hlhs := TauCeti.structureConstant_eq_sum_characterTable (k := K) C D E
  have hrhs := TauCeti.structureConstant_eq_sum_characterTable (k := K)
    (conjClassPow C j) (conjClassPow D j) (conjClassPow E j)
  have hσ_eq := congrArg σ hlhs
  simp only [map_natCast, map_div₀, map_mul, map_sum, hchar] at hσ_eq
  rw [tauCeti_conjClassPow_inv E j, card_conjClassPow_carrier C hj,
    card_conjClassPow_carrier D hj] at hrhs
  exact Nat.cast_injective (hrhs.trans hσ_eq.symm)

/-- **Burnside's Theorem VII (1911), natural-number exponent**: in a finite group `G`, if `j` is
coprime to `Monoid.exponent G` and `C, D, E` are conjugacy classes of `G`, then for all `z ∈ E`
and `z' ∈ C_j(E)`, the number of factorizations `x * y = z` with `(x, y) ∈ C × D` equals the
number of factorizations `x' * y' = z'` with `(x', y') ∈ C^j × D^j`. -/
theorem burnside_theorem_vii_nat {G : Type u} [Group G] [Finite G] {j : ℕ}
    (hj : Nat.Coprime j (Monoid.exponent G)) (C D E : ConjClasses G) {z z' : G}
    (hz : z ∈ E.carrier) (hz' : z' ∈ (conjClassPow E j).carrier) :
    Nat.card {p : G × G // p.1 ∈ C.carrier ∧ p.2 ∈ D.carrier ∧ p.1 * p.2 = z} =
      Nat.card {p : G × G //
        p.1 ∈ (conjClassPow C j).carrier ∧ p.2 ∈ (conjClassPow D j).carrier ∧ p.1 * p.2 = z'} := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [natCard_mulFiber_eq_structureConstant C D E hz,
    natCard_mulFiber_eq_structureConstant (conjClassPow C j) (conjClassPow D j)
      (conjClassPow E j) hz',
    structureConstant_conjClassPow_eq C D E hj]

/-- **Burnside's Theorem VII (1911)**: in a finite group `G`, if `s : ℤ` is coprime to
`Monoid.exponent G` and `C, D, E` are conjugacy classes of `G`, then for all `z ∈ E` and
`z' ∈ E ^ s`, the number of factorizations `x * y = z` with `(x, y) ∈ C × D` equals the number of
factorizations `x' * y' = z'` with `(x', y') ∈ C ^ s × D ^ s`. -/
theorem burnside_theorem_vii {G : Type u} [Group G] [Finite G] {s : ℤ}
    (hs : Nat.Coprime s.natAbs (Monoid.exponent G)) (C D E : ConjClasses G) {z z' : G}
    (hz : z ∈ E.carrier) (hz' : z' ∈ (conjClassZPow E s).carrier) :
    Nat.card {p : G × G // p.1 ∈ C.carrier ∧ p.2 ∈ D.carrier ∧ p.1 * p.2 = z} =
      Nat.card {p : G × G //
        p.1 ∈ (conjClassZPow C s).carrier ∧ p.2 ∈ (conjClassZPow D s).carrier ∧
          p.1 * p.2 = z'} := by
  let n := Monoid.exponent G
  have hn_pos : 0 < n := (Monoid.ExponentExists.of_finite (G := G)).exponent_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  let j : ℕ := (s : ZMod n).val
  have hmod : (j : ℤ) ≡ s [ZMOD n] :=
    (ZMod.intCast_eq_intCast_iff _ _ n).mp (by simp [j])
  have hj : Nat.Coprime j n := by
    have hcop_s : IsCoprime s (n : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast,
        Nat.coprime_iff_gcd_eq_one.mp hs]
    obtain ⟨a, b, hab⟩ := hcop_s
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    have hs_eq : s = (j : ℤ) + (n : ℤ) * t := by linarith
    have hcop_j : IsCoprime (j : ℤ) (n : ℤ) := ⟨a, b + a * t, by rw [hs_eq] at hab; linarith⟩
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast,
      Int.natAbs_natCast] at hcop_j
    exact Nat.coprime_iff_gcd_eq_one.mpr hcop_j
  have hC := conjClassZPow_eq_conjClassPow_of_modEq Monoid.pow_exponent_eq_one C hmod
  have hD := conjClassZPow_eq_conjClassPow_of_modEq Monoid.pow_exponent_eq_one D hmod
  have hE := conjClassZPow_eq_conjClassPow_of_modEq Monoid.pow_exponent_eq_one E hmod
  rw [hE] at hz'
  rw [hC, hD]
  exact burnside_theorem_vii_nat hj C D E hz hz'

/-! ### Finite Groups are Quasi-Burnside, Quasi-Honda, and Honda -/

private lemma isCoprime_orderOf_of_zpowers_eq_zpowers_zpow {G : Type u} [Group G] {x : G} {r : ℤ}
    (hx : Subgroup.zpowers x = Subgroup.zpowers (x ^ r)) : IsCoprime r (orderOf x : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  exact mem_zpowers_zpow_iff.mp (hx ▸ Subgroup.mem_zpowers x)

/-- Every finite group is quasi-Burnside. -/
theorem isQuasiBurnside_of_finite (G : Type u) [Group G] [Finite G] : IsQuasiBurnside G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  intro r x y z hxyz hx hy hz
  have hox : orderOf x ≠ 0 := (isOfFinOrder_of_finite x).orderOf_pos.ne'
  have hoy : orderOf y ≠ 0 := (isOfFinOrder_of_finite y).orderOf_pos.ne'
  have hoz : orderOf z ≠ 0 := (isOfFinOrder_of_finite z).orderOf_pos.ne'
  let n : ℕ := orderOf x * orderOf y * orderOf z
  have hn_ne : n ≠ 0 := mul_ne_zero (mul_ne_zero hox hoy) hoz
  have hcopn : IsCoprime r (n : ℤ) := by
    simpa only [n, Nat.cast_mul] using
      ((isCoprime_orderOf_of_zpowers_eq_zpowers_zpow hx).mul_right
        (isCoprime_orderOf_of_zpowers_eq_zpowers_zpow hy)).mul_right
        (isCoprime_orderOf_of_zpowers_eq_zpowers_zpow hz)
  let e := Monoid.exponent G
  have he_ne : e ≠ 0 := (Monoid.ExponentExists.of_finite (G := G)).exponent_pos.ne'
  obtain ⟨r', hr'_pos, hmod, hnotS⟩ := exists_pos_modEq_not_dvd r (n : ℤ) hcopn
    (by exact_mod_cast hn_ne) e.primeFactors (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
  have hcop_e : Nat.Coprime r'.natAbs e := by
    rw [Nat.coprime_comm]
    refine Nat.coprime_of_dvd fun p hp hpe hpr' ↦
      hnotS p (Nat.mem_primeFactors.mpr ⟨hp, hpe, he_ne⟩) ?_
    have hdvd : (p : ℤ) ∣ (r'.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hpr'
    rwa [Int.natAbs_of_nonneg hr'_pos.le] at hdvd
  have hxr' : x ^ r' = x ^ r := zpow_eq_zpow_iff_modEq.mpr
    (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
  have hyr' : y ^ r' = y ^ r := zpow_eq_zpow_iff_modEq.mpr
    (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)))
  have hzr' : z ^ r' = z ^ r := zpow_eq_zpow_iff_modEq.mpr
    (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)))
  let C := ConjClasses.mk x
  let D := ConjClasses.mk y
  let E := ConjClasses.mk z
  have hpos : 0 < Nat.card {p : G × G // p.1 ∈ C.carrier ∧ p.2 ∈ D.carrier ∧ p.1 * p.2 = z} := by
    have : Nonempty {p : G × G // p.1 ∈ C.carrier ∧ p.2 ∈ D.carrier ∧ p.1 * p.2 = z} :=
      ⟨⟨(x, y), ConjClasses.mem_carrier_mk, ConjClasses.mem_carrier_mk, hxyz⟩⟩
    exact Nat.card_pos
  rw [burnside_theorem_vii hcop_e C D E ConjClasses.mem_carrier_mk
    (show z ^ r' ∈ (conjClassZPow E r').carrier from ConjClasses.mem_carrier_mk)] at hpos
  obtain ⟨⟨⟨x', y'⟩, hx', hy', hmul⟩⟩ := Nat.card_pos_iff.mp hpos
  have hcx : IsConj x' (x ^ r) := by
    rw [← hxr']
    exact ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hx').trans (conjClassZPow_mk x r'))
  have hcy : IsConj y' (y ^ r) := by
    rw [← hyr']
    exact ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hy').trans (conjClassZPow_mk y r'))
  exact ⟨x', y', z ^ r, hmul.trans hzr', hcx, hcy, IsConj.refl _⟩

/-- Every finite group is quasi-Honda. -/
theorem isQuasiHonda_of_finite (G : Type u) [Group G] [Finite G] : IsQuasiHonda G :=
  (isQuasiBurnside_of_finite G).isQuasiHonda

/-- Every finite group is Honda (Honda 1953). -/
theorem isHonda_of_finite (G : Type u) [Group G] [Finite G] : IsHonda G :=
  isHonda_of_isQuasiHonda_of_isOfFinOrder (isQuasiHonda_of_finite G) isOfFinOrder_of_finite

/-- Every finite group is simultaneously quasi-Burnside, quasi-Honda, and Honda. -/
theorem isQuasiBurnside_and_isQuasiHonda_and_isHonda_of_finite (G : Type u) [Group G] [Finite G] :
    IsQuasiBurnside G ∧ IsQuasiHonda G ∧ IsHonda G :=
  ⟨isQuasiBurnside_of_finite G, isQuasiHonda_of_finite G, isHonda_of_finite G⟩

/-! ### Implication `(3) ⇒ (1)` of the Quasi-Burnside Classification -/

private lemma triangleGroup_inv_y_mul_z_mul_y_pow (a b c : ℕ) :
    ((TauCeti.TriangleGroup.y a b c)⁻¹ * TauCeti.TriangleGroup.z a b c *
      TauCeti.TriangleGroup.y a b c) ^ c = 1 := by
  have hinv : (TauCeti.TriangleGroup.y a b c)⁻¹ * TauCeti.TriangleGroup.z a b c *
      TauCeti.TriangleGroup.y a b c =
    (TauCeti.TriangleGroup.y a b c)⁻¹ * TauCeti.TriangleGroup.z a b c *
      ((TauCeti.TriangleGroup.y a b c)⁻¹)⁻¹ := by simp
  rw [hinv, conj_pow, TauCeti.TriangleGroup.z_pow, mul_one, mul_inv_cancel]

private def triangleGroupSwapAB (a b c : ℕ) :
    TauCeti.TriangleGroup a b c ≃* TauCeti.TriangleGroup b a c :=
  MonoidHom.toMulEquiv
    (TauCeti.TriangleGroup.lift (TauCeti.TriangleGroup.y b a c) (TauCeti.TriangleGroup.x b a c)
      ((TauCeti.TriangleGroup.y b a c)⁻¹ * TauCeti.TriangleGroup.z b a c *
        TauCeti.TriangleGroup.y b a c)
      (TauCeti.TriangleGroup.y_pow b a c) (TauCeti.TriangleGroup.x_pow b a c)
      (triangleGroup_inv_y_mul_z_mul_y_pow b a c)
      (by rw [TauCeti.TriangleGroup.z_eq]; group))
    (TauCeti.TriangleGroup.lift (TauCeti.TriangleGroup.y a b c) (TauCeti.TriangleGroup.x a b c)
      ((TauCeti.TriangleGroup.y a b c)⁻¹ * TauCeti.TriangleGroup.z a b c *
        TauCeti.TriangleGroup.y a b c)
      (TauCeti.TriangleGroup.y_pow a b c) (TauCeti.TriangleGroup.x_pow a b c)
      (triangleGroup_inv_y_mul_z_mul_y_pow a b c)
      (by rw [TauCeti.TriangleGroup.z_eq]; group))
    (by ext <;> simp) (by ext <;> simp)

private lemma exists_sorted_triangleGroup_equiv {k l m : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : 2 ≤ m) :
    ∃ a b c : ℕ, 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
      (1 : ℚ) / a + (1 : ℚ) / b + (1 : ℚ) / c = (1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m ∧
      Nat.lcm (Nat.lcm a b) c = Nat.lcm (Nat.lcm k l) m ∧
      Nonempty (UniversalBurnsideGroup k l m ≃* TauCeti.TriangleGroup a b c) := by
  have h12 : ∃ p q : ℕ, 2 ≤ p ∧ p ≤ q ∧ (1 : ℚ) / p + (1 : ℚ) / q = (1 : ℚ) / l + (1 : ℚ) / k ∧
      Nat.lcm p q = Nat.lcm l k ∧
      Nonempty (TauCeti.TriangleGroup l k m ≃* TauCeti.TriangleGroup p q m) := by
    by_cases hlk : l ≤ k
    · exact ⟨l, k, hl, hlk, rfl, rfl, ⟨MulEquiv.refl _⟩⟩
    · exact ⟨k, l, hk, Nat.le_of_not_ge hlk, add_comm _ _, Nat.lcm_comm k l,
        ⟨triangleGroupSwapAB l k m⟩⟩
  obtain ⟨p, q, hp, hpq, hsum1, hlcm1, ⟨e1⟩⟩ := h12
  have hlcm_kl : Nat.lcm (Nat.lcm p q) m = Nat.lcm (Nat.lcm k l) m := by
    rw [hlcm1, Nat.lcm_comm l k]
  have hsum_kl : (1 : ℚ) / p + (1 : ℚ) / q + (1 : ℚ) / m =
      (1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m := by linarith
  by_cases hqm : q ≤ m
  · exact ⟨p, q, m, hp, hpq, hqm, hsum_kl, hlcm_kl,
      ⟨UniversalBurnsideGroup.equivTriangleGroup.trans e1⟩⟩
  · have hmq : m ≤ q := Nat.le_of_not_ge hqm
    have e2 : TauCeti.TriangleGroup p q m ≃* TauCeti.TriangleGroup p m q :=
      TauCeti.TriangleGroup.rotate.trans
        ((triangleGroupSwapAB q m p).trans TauCeti.TriangleGroup.rotate.symm)
    by_cases hpm : p ≤ m
    · refine ⟨p, m, q, hp, hpm, hmq, ?_, ?_,
        ⟨(UniversalBurnsideGroup.equivTriangleGroup.trans e1).trans e2⟩⟩
      · linarith
      · rw [← hlcm_kl, Nat.lcm_assoc, Nat.lcm_comm m q, ← Nat.lcm_assoc]
    · have hmp : m ≤ p := Nat.le_of_not_ge hpm
      refine ⟨m, p, q, hm, hmp, hpq, ?_, ?_,
        ⟨(UniversalBurnsideGroup.equivTriangleGroup.trans e1).trans
          (e2.trans (triangleGroupSwapAB p m q))⟩⟩
      · linarith
      · rw [← hlcm_kl, Nat.lcm_assoc, Nat.lcm_comm m]

private lemma zmod3_units_eq_one_or_neg_one (r : (ZMod 3)ˣ) : r = 1 ∨ r = -1 := by revert r; decide
private lemma zmod4_units_eq_one_or_neg_one (r : (ZMod 4)ˣ) : r = 1 ∨ r = -1 := by revert r; decide
private lemma zmod6_units_eq_one_or_neg_one (r : (ZMod 6)ˣ) : r = 1 ∨ r = -1 := by revert r; decide

private lemma units_eq_one_or_neg_one_of_eq {N M : ℕ} (h : N = M)
    (hM : ∀ u : (ZMod M)ˣ, u = 1 ∨ u = -1) (r : (ZMod N)ˣ) : r = 1 ∨ r = -1 := by
  subst h; exact hM r

/-- **Implication `(3) ⇒ (1)` of the quasi-Burnside classification**: for `k, l, m ≥ 2` and
`r ∈ (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ`, if `1 / k + 1 / l + 1 / m ≥ 1` or `r ∈ {±1}`, then
every group `G` is `(k, l, m, r)`-quasi-Burnside. -/
theorem forall_isParamsQuasiBurnside_of_inv_sum_ge_one_or_abs_eq_one {k l m : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : 2 ≤ m) {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ}
    (h : (1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m ≥ 1 ∨ r = 1 ∨ r = -1) :
    ∀ (G : Type u) [Group G], IsParamsQuasiBurnside G k l m r := by
  have hunit : ∀ r₀ : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ, r₀ = 1 ∨ r₀ = -1 →
      ∀ (G : Type u) [Group G], IsParamsQuasiBurnside G k l m r₀ := by
    rintro r₀ (rfl | rfl) G _
    · exact isParamsQuasiBurnside_one G k l m
    · exact isParamsQuasiBurnside_neg_one G k l m
  rcases h with hsum | hr
  · obtain ⟨a, b, c, ha, hab, hbc, hsum_abc, hlcm_abc, ⟨equiv⟩⟩ :=
      exists_sorted_triangleGroup_equiv hk hl hm
    have horb_nonneg : 0 ≤ TauCeti.orbifoldEulerChar a b c := by
      rw [TauCeti.orbifoldEulerChar_def]
      have hsum' : (1 : ℚ) ≤ (1 : ℚ) / a + (1 : ℚ) / b + (1 : ℚ) / c :=
        hsum_abc ▸ hsum
      have : (1 : ℚ) ≤ (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ := by
        simpa only [one_div] using hsum'
      linarith
    rcases eq_or_lt_of_le horb_nonneg with horb0 | horb_pos
    · have heucl : TauCeti.IsEuclideanSignature a b c :=
        (TauCeti.isEuclideanSignature_iff (by omega) hab hbc).mpr horb0.symm
      rcases (TauCeti.isEuclideanSignature_rows_iff a b c).mp heucl with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hunit r (units_eq_one_or_neg_one_of_eq hlcm_abc.symm zmod3_units_eq_one_or_neg_one r)
      · exact hunit r (units_eq_one_or_neg_one_of_eq hlcm_abc.symm zmod4_units_eq_one_or_neg_one r)
      · exact hunit r (units_eq_one_or_neg_one_of_eq hlcm_abc.symm zmod6_units_eq_one_or_neg_one r)
    · have hsph : TauCeti.IsSphericalParameterSignature a b c :=
        (TauCeti.isSphericalParameterSignature_iff (by omega) hab hbc).mpr horb_pos
      have hfin_tri : Finite (TauCeti.TriangleGroup a b c) :=
        (TauCeti.TriangleGroup.finite_iff_isSphericalParameterSignature (by omega) hab hbc).mpr hsph
      have hfin_B : Finite (UniversalBurnsideGroup k l m) :=
        Finite.of_equiv _ equiv.symm.toEquiv
      have hB : IsParamsQuasiBurnside (UniversalBurnsideGroup k l m) k l m r :=
        isQuasiBurnside_iff_forall_isParamsQuasiBurnside.mp
          (isQuasiBurnside_of_finite (UniversalBurnsideGroup k l m)) k l m hk hl hm r
      obtain ⟨x', y', z', hmul, hcx, hcy, hcz⟩ := hB (UniversalBurnsideGroup.a k l m)
        ((UniversalBurnsideGroup.a k l m)⁻¹ * UniversalBurnsideGroup.c k l m)
        (UniversalBurnsideGroup.c k l m) (by simp) (UniversalBurnsideGroup.a_pow k l m)
        (UniversalBurnsideGroup.inv_a_mul_c_pow k l m) (UniversalBurnsideGroup.c_pow k l m)
      obtain ⟨f, hf⟩ := isConj_iff.mp hcx.symm
      obtain ⟨g, hg⟩ := isConj_iff.mp hcy.symm
      obtain ⟨h₀, hh₀⟩ := isConj_iff.mp hcz.symm
      refine forall_isParamsQuasiBurnside_iff.mpr ⟨f⁻¹ * g, f⁻¹ * h₀, ?_⟩
      have hconj := congrArg (fun w ↦ f⁻¹ * w * f) hmul
      rw [← hf, ← hg, ← hh₀] at hconj
      simpa [mul_assoc] using hconj
  · exact hunit r hr

end Papers.arxiv_2505_06130
