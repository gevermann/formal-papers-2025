module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Campanini, Laura Cossu, Salvatore
   Tringali, "The Category of Atomic Monoids: Universal Constructions and Arithmetic
   Properties", arXiv:2502.06610 (v1), https://arxiv.org/abs/2502.06610v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06610.Defs
public import Mathlib.Algebra.Category.MonCat.Adjunctions
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

import Mathlib.Order.Lattice.Nat

/-!
# Power-Monoid Witness and Basic Structural Properties of `AtoMon`

This module formalizes the concrete power-monoid witness from Section 2.2 (Fan–Tringali,
Proposition 3.5) and the structural results of Section 3 of
Campanini, Cossu, and Tringali's *The Category of Atomic Monoids: Universal Constructions and
Arithmetic Properties* (`arXiv:2502.06610v1`):

1. **Power-monoid witness**: `nonemptyFinsetIntSubmonoid` (the nonempty finite subsets of `ℤ` under
   setwise addition) and `PowerFinsetInt := Multiplicative nonemptyFinsetIntSubmonoid`, proved
   atomic and unit-cancellative yet not cancellative (`{0, 1} + {0, 2} = {0, 1} + {0, 1, 2}`).
2. **Non-fullness of `AtoMon.incl`**: inclusion morphisms from proper numerical monoids (and
   specifically `natClosureTwoThree` = `ℕ \ {1}`) into `Multiplicative ℕ` fail to preserve atoms.
3. **Monomorphisms**: a morphism in `AtoMon` is a monomorphism if and only if its restriction to
   atoms and units is injective.
4. **Initial and terminal objects**: `PUnit` is initial, the three-element monoid
   `TermAtoMon = {1, a, 0}` (`a * a = 0`) is terminal, and `AtoMon` has no zero object.
5. **Subobjects vs. submonoids**: there are no `AtoMon` morphisms from `natClosureTwoThree`
   (`ℕ \ {1}`) to `Multiplicative ℕ`.
6. **Free-atom adjunction**: `AtoMon.freeFunctor ⊣ AtoMon.atomFunctor`, with `atomFunctor` a
   subfunctor of `AtoMon.incl ⋙ forget MonCat`, `freeFunctor ⋙ incl ≅ MonCat.free`, and
   explicit unit/counit descriptions.

## Main declarations

- `PowerFinsetInt`, `PowerFinsetInt.instIsAtomicMulMonoid`,
  `PowerFinsetInt.instIsUnitCancellativeMonoid`, `PowerFinsetInt.not_isCancelMul`.
- `natClosureTwoThree`, `mem_closure_two_three_iff_ne_one`,
  `AtoMon.subtype_inclusion_not_atom_preserving_of_proper_numerical`, `AtoMon.incl_not_full`.
- `AtoMon.mono_iff`, `AtoMon.initialObj`, `AtoMon.initialObjIsInitial`, `TermAtoMon`,
  `AtoMon.terminalObj`, `AtoMon.terminalObjIsTerminal`, `AtoMon.not_hasZeroObject`.
- `AtoMon.no_hom_natClosureTwoThree_to_nat`, `AtoMon.atomFunctor`,
  `AtoMon.atomSubfunctorNatTrans`, `AtoMon.freeFunctor`, `AtoMon.freeFunctorCompInclIso`,
  `AtoMon.freeAdjunction`, `AtoMon.atomicFactorizationMap_eq_lift_id_comp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.06610v1`):
- Section 2.2 (`main.tex` line 94): `nonemptyFinsetIntSubmonoid`, `PowerFinsetInt`,
  `PowerFinsetInt.instIsAtomicMulMonoid`, `PowerFinsetInt.instIsUnitCancellativeMonoid`,
  `PowerFinsetInt.not_isCancelMul`.
- `\label{rem: AtoMon basics}` (iii): `natClosureTwoThree`, `natClosureTwoThree_atoms`,
  `AtoMon.subtype_inclusion_not_atom_preserving_of_proper_numerical`, `AtoMon.incl_not_full`.
- `\label{rem: AtoMon basics}` (iv): `AtoMon.mono_iff`.
- `\label{prop: initial and terminal}`: `AtoMon.initialObj`, `AtoMon.initialObjIsInitial`,
  `TermAtoMon`, `AtoMon.terminalObj`, `AtoMon.terminalObjIsTerminal`, `AtoMon.not_exists_isZero`,
  `AtoMon.not_hasZeroObject`.
- `\label{rem: subobjects and submonoids}`: `mem_closure_two_three_iff_ne_one`,
  `AtoMon.no_hom_natClosureTwoThree_to_nat`.
- `\label{prop: adjunction}`: `AtoMon.atomFunctor`, `AtoMon.atomSubfunctorNatTrans`,
  `AtoMon.freeFunctor`, `AtoMon.freeFunctorCompInclIso`, `AtoMon.freeAdjunction`,
  `AtoMon.freeAdjunction_unit_app_coe`, `AtoMon.incl_map_freeAdjunction_counit_app_hom`,
  `AtoMon.atomicFactorizationMap_eq_lift_id_comp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_06610

universe u

open CategoryTheory CategoryTheory.Limits Monoid

/-! ### Section 2.2 Power-Monoid Witness -/

section PowerFinsetInt

open scoped Pointwise

/-- The additive submonoid of `Finset ℤ` consisting of all nonempty finite subsets of `ℤ` under
setwise addition. -/
def nonemptyFinsetIntSubmonoid : AddSubmonoid (Finset ℤ) where
  carrier := {s : Finset ℤ | s.Nonempty}
  zero_mem' := Finset.zero_nonempty
  add_mem' hs ht := hs.add ht

/-- Membership characterization for `nonemptyFinsetIntSubmonoid`. -/
@[simp, grind =]
lemma mem_nonemptyFinsetIntSubmonoid_iff {s : Finset ℤ} :
    s ∈ nonemptyFinsetIntSubmonoid ↔ s.Nonempty :=
  Iff.rfl

/-- The multiplicative power monoid of nonempty finite subsets of `ℤ` under setwise addition. -/
abbrev PowerFinsetInt : Type :=
  Multiplicative nonemptyFinsetIntSubmonoid

namespace PowerFinsetInt

private lemma add_max' {s t : Finset ℤ} (hs : s.Nonempty) (ht : t.Nonempty) :
    (s + t).max' (hs.add ht) = s.max' hs + t.max' ht := by
  refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_)
    (Finset.le_max' (s + t) _ (Finset.add_mem_add (Finset.max'_mem s hs) (Finset.max'_mem t ht)))
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
  exact add_le_add (Finset.le_max' s a ha) (Finset.le_max' t b hb)

private lemma add_min' {s t : Finset ℤ} (hs : s.Nonempty) (ht : t.Nonempty) :
    (s + t).min' (hs.add ht) = s.min' hs + t.min' ht := by
  refine le_antisymm
    (Finset.min'_le (s + t) _ (Finset.add_mem_add (Finset.min'_mem s hs) (Finset.min'_mem t ht)))
    (Finset.le_min' _ _ _ fun z hz ↦ ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
  exact add_le_add (Finset.min'_le s a ha) (Finset.min'_le t b hb)

private def diam (x : PowerFinsetInt) : ℕ :=
  (x.toAdd.1.max' x.toAdd.2 - x.toAdd.1.min' x.toAdd.2).toNat

private lemma diam_mul (x y : PowerFinsetInt) : diam (x * y) = diam x + diam y := by
  unfold diam
  have hx : x.toAdd.1.min' x.toAdd.2 ≤ x.toAdd.1.max' x.toAdd.2 :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hy : y.toAdd.1.min' y.toAdd.2 ≤ y.toAdd.1.max' y.toAdd.2 :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  change ((x.toAdd.1 + y.toAdd.1).max' (x.toAdd.2.add y.toAdd.2) -
      (x.toAdd.1 + y.toAdd.1).min' (x.toAdd.2.add y.toAdd.2)).toNat =
    (x.toAdd.1.max' x.toAdd.2 - x.toAdd.1.min' x.toAdd.2).toNat +
      (y.toAdd.1.max' y.toAdd.2 - y.toAdd.1.min' y.toAdd.2).toNat
  rw [add_max' x.toAdd.2 y.toAdd.2, add_min' x.toAdd.2 y.toAdd.2]
  have hsub : x.toAdd.1.max' x.toAdd.2 + y.toAdd.1.max' y.toAdd.2 -
      (x.toAdd.1.min' x.toAdd.2 + y.toAdd.1.min' y.toAdd.2) =
      (x.toAdd.1.max' x.toAdd.2 - x.toAdd.1.min' x.toAdd.2) +
        (y.toAdd.1.max' y.toAdd.2 - y.toAdd.1.min' y.toAdd.2) := by omega
  rw [hsub, Int.toNat_add (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- Characterization of units in `PowerFinsetInt`: a nonempty finite subset of `ℤ` is a unit if
and only if it is a singleton. -/
theorem isUnit_iff (x : PowerFinsetInt) : IsUnit x ↔ ∃ a : ℤ, x.toAdd.1 = {a} := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : (u : PowerFinsetInt) * ((u⁻¹ : PowerFinsetIntˣ) : PowerFinsetInt) = 1 :=
      Units.mul_inv u
    have hsum :
        (u : PowerFinsetInt).toAdd.1 + ((u⁻¹ : PowerFinsetIntˣ) : PowerFinsetInt).toAdd.1 =
          {0} :=
      congrArg (fun z : PowerFinsetInt ↦ z.toAdd.1) hmul
    obtain ⟨b, hb⟩ := ((u⁻¹ : PowerFinsetIntˣ) : PowerFinsetInt).toAdd.2
    refine ⟨-b, Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨u.1.toAdd.2, fun a ha ↦ ?_⟩⟩
    have hmem : a + b ∈ ({0} : Finset ℤ) := hsum ▸ Finset.add_mem_add ha hb
    rw [Finset.mem_singleton] at hmem
    omega
  · rintro ⟨a, ha⟩
    refine isUnit_iff_exists.mpr ⟨Multiplicative.ofAdd ⟨{-a}, Finset.singleton_nonempty _⟩, ?_, ?_⟩
    · apply Multiplicative.ext; apply Subtype.ext
      change x.toAdd.1 + {-a} = {0}
      rw [ha, Finset.singleton_add_singleton, add_neg_cancel, Finset.singleton_zero]
    · apply Multiplicative.ext; apply Subtype.ext
      change {-a} + x.toAdd.1 = {0}
      rw [ha, Finset.singleton_add_singleton, neg_add_cancel, Finset.singleton_zero]

private lemma diam_eq_zero_iff (x : PowerFinsetInt) : diam x = 0 ↔ IsUnit x := by
  rw [isUnit_iff]; unfold diam
  have hle : x.toAdd.1.min' x.toAdd.2 ≤ x.toAdd.1.max' x.toAdd.2 :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  constructor
  · intro h0
    have heq : x.toAdd.1.min' x.toAdd.2 = x.toAdd.1.max' x.toAdd.2 := by omega
    refine ⟨x.toAdd.1.min' x.toAdd.2,
      Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨x.toAdd.2, fun a ha ↦ ?_⟩⟩
    have h1 : x.toAdd.1.min' x.toAdd.2 ≤ a := Finset.min'_le _ _ ha
    have h2 : a ≤ x.toAdd.1.max' x.toAdd.2 := Finset.le_max' _ _ ha
    omega
  · rintro ⟨a, ha⟩
    have hsub : x.toAdd.1.max' x.toAdd.2 - x.toAdd.1.min' x.toAdd.2 = 0 := by
      have hmin_mem : x.toAdd.1.min' x.toAdd.2 ∈ ({a} : Finset ℤ) := ha ▸ Finset.min'_mem _ _
      have hmax_mem : x.toAdd.1.max' x.toAdd.2 ∈ ({a} : Finset ℤ) := ha ▸ Finset.max'_mem _ _
      rw [Finset.mem_singleton] at hmin_mem hmax_mem
      omega
    simp [hsub]

private lemma exists_list_of_not_isUnit :
    ∀ n : ℕ, ∀ x : PowerFinsetInt, diam x ≤ n → ¬IsUnit x →
      ∃ l : List PowerFinsetInt, l ≠ [] ∧ (∀ a ∈ l, Irreducible a) ∧ l.prod = x
  | n, x, hle, hx => by
    classical
    by_cases hirr : Irreducible x
    · exact ⟨[x], List.cons_ne_nil _ _, by simpa using hirr, by simp⟩
    · have hnot : ¬(∀ a b : PowerFinsetInt, x = a * b → IsUnit a ∨ IsUnit b) :=
        fun h ↦ hirr ⟨hx, h⟩
      push Not at hnot
      obtain ⟨a, b, hab, ha, hb⟩ := hnot
      have hda_pos : 0 < diam a := Nat.pos_of_ne_zero (mt (diam_eq_zero_iff a).mp ha)
      have hdb_pos : 0 < diam b := Nat.pos_of_ne_zero (mt (diam_eq_zero_iff b).mp hb)
      have hsum : diam x = diam a + diam b := by rw [hab, diam_mul]
      cases n with
      | zero => omega
      | succ m =>
        obtain ⟨la, hla_ne, hla_irr, hla_prod⟩ := exists_list_of_not_isUnit m a (by omega) ha
        obtain ⟨lb, hlb_ne, hlb_irr, hlb_prod⟩ := exists_list_of_not_isUnit m b (by omega) hb
        refine ⟨la ++ lb, List.append_ne_nil_of_left_ne_nil hla_ne lb, ?_, ?_⟩
        · intro z hz
          exact (List.mem_append.mp hz).elim (hla_irr z) (hlb_irr z)
        · rw [List.prod_append, hla_prod, hlb_prod, hab]

/-- `PowerFinsetInt` is an atomic multiplicative monoid. -/
instance instIsAtomicMulMonoid :
    IsAtomicMulMonoid (Multiplicative nonemptyFinsetIntSubmonoid) :=
  (isAtomicMulMonoid_iff_exists_list _).mpr fun x hx ↦
    exists_list_of_not_isUnit (diam x) x le_rfl hx

private lemma isUnit_of_mul_eq_self (x y : PowerFinsetInt) (hxy : x * y = x) : IsUnit y := by
  have hsum : x.toAdd.1 + y.toAdd.1 = x.toAdd.1 :=
    congrArg (fun z : PowerFinsetInt ↦ z.toAdd.1) hxy
  have hmax : (x.toAdd.1 + y.toAdd.1).max' (x.toAdd.2.add y.toAdd.2) =
      x.toAdd.1.max' x.toAdd.2 := by
    congr 1
  have hmin : (x.toAdd.1 + y.toAdd.1).min' (x.toAdd.2.add y.toAdd.2) =
      x.toAdd.1.min' x.toAdd.2 := by
    congr 1
  rw [add_max' x.toAdd.2 y.toAdd.2] at hmax
  rw [add_min' x.toAdd.2 y.toAdd.2] at hmin
  have hy_max : y.toAdd.1.max' y.toAdd.2 = 0 := by omega
  have hy_min : y.toAdd.1.min' y.toAdd.2 = 0 := by omega
  have hy0 : y.toAdd.1 = {0} := by
    refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨y.toAdd.2, fun b hb ↦ ?_⟩
    have h1 : y.toAdd.1.min' y.toAdd.2 ≤ b := Finset.min'_le _ _ hb
    have h2 : b ≤ y.toAdd.1.max' y.toAdd.2 := Finset.le_max' _ _ hb
    omega
  exact (isUnit_iff y).mpr ⟨0, hy0⟩

/-- `PowerFinsetInt` is unit-cancellative (in fact, `x * y = x` forces `y = 1`). -/
instance instIsUnitCancellativeMonoid :
    IsUnitCancellativeMonoid (Multiplicative nonemptyFinsetIntSubmonoid) where
  isUnit_of_mul_eq_left x y hxy := isUnit_of_mul_eq_self x y hxy
  isUnit_of_mul_eq_right x y hyx := isUnit_of_mul_eq_self x y (mul_comm y x ▸ hyx)

/-- `PowerFinsetInt` is not cancellative: `{0, 1} + {0, 2} = {0, 1} + {0, 1, 2}` while
`{0, 2} ≠ {0, 1, 2}`. -/
theorem not_isCancelMul : ¬IsCancelMul (Multiplicative nonemptyFinsetIntSubmonoid) := by
  intro hc
  let a : PowerFinsetInt := Multiplicative.ofAdd ⟨{0, 1}, by simp⟩
  let b : PowerFinsetInt := Multiplicative.ofAdd ⟨{0, 2}, by simp⟩
  let c : PowerFinsetInt := Multiplicative.ofAdd ⟨{0, 1, 2}, by simp⟩
  have heq : a * b = a * c := Multiplicative.ext (Subtype.ext (by decide))
  have hbc : b = c := mul_left_cancel heq
  have hmem : (1 : ℤ) ∈ ({0, 2} : Finset ℤ) := by
    have hset : ({0, 2} : Finset ℤ) = ({0, 1, 2} : Finset ℤ) :=
      congrArg (fun z : PowerFinsetInt ↦ z.toAdd.1) hbc
    rw [hset]
    simp
  simp at hmem

end PowerFinsetInt

end PowerFinsetInt

/-! ### Non-Fullness of `AtoMon.incl` and Numerical Submonoids -/

section NatWitnesses

private def multNatEquivFreeMonoid : Multiplicative ℕ ≃* FreeMonoid PUnit where
  toFun n := FreeMonoid.ofList (List.replicate n.toAdd ())
  invFun w := Multiplicative.ofAdd w.toList.length
  left_inv n := by simp
  right_inv w := FreeMonoid.ext (List.eq_replicate_iff.mpr ⟨rfl, fun _ _ ↦ rfl⟩).symm
  map_mul' a b := by
    apply FreeMonoid.ext
    simp only [FreeMonoid.toList_mul, toAdd_mul, List.replicate_add]

/-- `Multiplicative ℕ` is an atomic multiplicative monoid. -/
scoped instance instIsAtomicMulMonoidMultNat :
    IsAtomicMulMonoid (Multiplicative ℕ) :=
  (MulEquiv.isAtomicMulMonoid_iff multNatEquivFreeMonoid).mpr inferInstance

/-- Characterization of irreducible elements in `Multiplicative ℕ`. -/
theorem irreducible_multNat_iff (x : Multiplicative ℕ) :
    Irreducible x ↔ x = Multiplicative.ofAdd 1 := by
  rw [← MulEquiv.irreducible_iff multNatEquivFreeMonoid, FreeMonoid.irreducible_iff]
  have h1 : multNatEquivFreeMonoid (Multiplicative.ofAdd 1) = FreeMonoid.of PUnit.unit :=
    FreeMonoid.ext (by simp [multNatEquivFreeMonoid])
  constructor
  · rintro ⟨⟨⟩, h⟩
    exact multNatEquivFreeMonoid.injective (h.trans h1.symm)
  · rintro rfl
    exact ⟨(), h1⟩

/-- The numerical monoid `⟨2, 3⟩ ⊆ ℕ` written multiplicatively. -/
abbrev natClosureTwoThree : Type :=
  Multiplicative (AddSubmonoid.closure ({2, 3} : Set ℕ))

private lemma natClosureTwoThree_eq_zero_or_two_le {n : ℕ}
    (hn : n ∈ AddSubmonoid.closure ({2, 3} : Set ℕ)) : n = 0 ∨ 2 ≤ n := by
  induction hn using AddSubmonoid.closure_induction with
  | mem x hx => rcases hx with rfl | rfl <;> omega
  | zero => exact Or.inl rfl
  | add u v _ _ ihu ihv =>
    rcases ihu with rfl | hu2 <;> rcases ihv with rfl | hv2 <;> omega

/-- An integer `n : ℕ` lies in `⟨2, 3⟩` if and only if `n ≠ 1`. -/
theorem mem_closure_two_three_iff_ne_one {n : ℕ} :
    n ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) ↔ n ≠ 1 := by
  constructor
  · intro hn h1
    rcases natClosureTwoThree_eq_zero_or_two_le hn with h0 | h2 <;> omega
  · induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn1
      match n with
      | 0 => exact AddSubmonoid.zero_mem _
      | 1 => exact absurd rfl hn1
      | 2 => exact AddSubmonoid.subset_closure (by simp)
      | 3 => exact AddSubmonoid.subset_closure (by simp)
      | k + 4 =>
        have hk2 : k + 2 ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) :=
          ih (k + 2) (by omega) (by omega)
        have h2 : 2 ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) :=
          AddSubmonoid.subset_closure (by simp)
        simpa [Nat.add_assoc] using AddSubmonoid.add_mem _ hk2 h2

private lemma natClosureTwoThree_isUnit_iff (x : natClosureTwoThree) :
    IsUnit x ↔ (x.toAdd : ℕ) = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    have hmul : (u : natClosureTwoThree) * ((u⁻¹ : natClosureTwoThreeˣ) : natClosureTwoThree) = 1 :=
      Units.mul_inv u
    have hsum : ((u : natClosureTwoThree).toAdd : ℕ) +
        (((u⁻¹ : natClosureTwoThreeˣ) : natClosureTwoThree).toAdd : ℕ) = 0 :=
      congrArg (fun z : natClosureTwoThree ↦ (z.toAdd : ℕ)) hmul
    rw [← hu]
    omega
  · intro hx0
    exact (Multiplicative.ext (Subtype.ext hx0) : x = 1) ▸ isUnit_one

private lemma natClosureTwoThree_two_or_three_irreducible {x : natClosureTwoThree}
    (hx : (x.toAdd : ℕ) = 2 ∨ (x.toAdd : ℕ) = 3) : Irreducible x := by
  refine ⟨fun hu ↦ by have := (natClosureTwoThree_isUnit_iff x).mp hu; omega, fun u v huv ↦ ?_⟩
  have hsum : (x.toAdd : ℕ) = (u.toAdd : ℕ) + (v.toAdd : ℕ) :=
      congrArg (fun z : natClosureTwoThree ↦ (z.toAdd : ℕ)) huv
  rcases natClosureTwoThree_eq_zero_or_two_le u.toAdd.2 with hu0 | hu2 <;>
    rcases natClosureTwoThree_eq_zero_or_two_le v.toAdd.2 with hv0 | hv2
  · exact Or.inl ((natClosureTwoThree_isUnit_iff u).mpr hu0)
  · exact Or.inl ((natClosureTwoThree_isUnit_iff u).mpr hu0)
  · exact Or.inr ((natClosureTwoThree_isUnit_iff v).mpr hv0)
  · omega

/-- Characterization of irreducible elements of `natClosureTwoThree`. -/
theorem irreducible_natClosureTwoThree_iff (x : natClosureTwoThree) :
    Irreducible x ↔ (x.toAdd : ℕ) = 2 ∨ (x.toAdd : ℕ) = 3 := by
  refine ⟨fun hx ↦ ?_, natClosureTwoThree_two_or_three_irreducible⟩
  have hmem : ∀ (n : ℕ) (hn : n ∈ AddSubmonoid.closure ({2, 3} : Set ℕ)),
      Irreducible (Multiplicative.ofAdd (⟨n, hn⟩ : AddSubmonoid.closure ({2, 3} : Set ℕ))) →
        n = 2 ∨ n = 3 := by
    intro n hn
    induction hn using AddSubmonoid.closure_induction with
    | mem s hs => intro _; rcases hs with rfl | rfl <;> simp
    | zero => intro h0; exact absurd h0 not_irreducible_one
    | add u v hu hv ihu ihv =>
      intro huv
      have hmul : (Multiplicative.ofAdd ⟨u + v, AddSubmonoid.add_mem _ hu hv⟩ :
          natClosureTwoThree) = Multiplicative.ofAdd ⟨u, hu⟩ * Multiplicative.ofAdd ⟨v, hv⟩ := rfl
      rcases huv.isUnit_or_isUnit hmul with hu1 | hv1
      · have hu0 : u = 0 := (natClosureTwoThree_isUnit_iff _).mp hu1
        subst hu0; simpa using ihv (by simpa using huv)
      · have hv0 : v = 0 := (natClosureTwoThree_isUnit_iff _).mp hv1
        subst hv0; simpa using ihu (by simpa using huv)
  exact hmem x.toAdd.1 x.toAdd.2 hx

/-- The atoms of `natClosureTwoThree` are precisely `2` and `3`. -/
theorem natClosureTwoThree_atoms :
    Monoid.atomSet natClosureTwoThree =
      {Multiplicative.ofAdd (⟨2, AddSubmonoid.subset_closure (by simp)⟩ :
          AddSubmonoid.closure ({2, 3} : Set ℕ)),
        Multiplicative.ofAdd (⟨3, AddSubmonoid.subset_closure (by simp)⟩ :
          AddSubmonoid.closure ({2, 3} : Set ℕ))} := by
  ext x
  rw [Monoid.mem_atomSet_iff, irreducible_natClosureTwoThree_iff]
  simp [Multiplicative.ext_iff, Subtype.ext_iff]

/-- `natClosureTwoThree` is an atomic multiplicative monoid. -/
scoped instance instIsAtomicMulMonoidNatClosureTwoThree :
    IsAtomicMulMonoid natClosureTwoThree := by
  rw [isAtomicMulMonoid_iff_exists_list]
  intro x hx
  have hmem : ∀ (n : ℕ) (hn : n ∈ AddSubmonoid.closure ({2, 3} : Set ℕ)),
      n ≠ 0 → ∃ l : List natClosureTwoThree, l ≠ [] ∧ (∀ a ∈ l, Irreducible a) ∧
        l.prod = Multiplicative.ofAdd ⟨n, hn⟩ := by
    intro n hn
    induction hn using AddSubmonoid.closure_induction with
    | mem s hs =>
      intro _
      refine ⟨[Multiplicative.ofAdd (⟨s, AddSubmonoid.subset_closure hs⟩ :
          AddSubmonoid.closure ({2, 3} : Set ℕ))], List.cons_ne_nil _ _, fun a ha ↦ ?_, by simp⟩
      rw [List.mem_singleton.mp ha, irreducible_natClosureTwoThree_iff]
      rcases hs with rfl | rfl <;> simp
    | zero => intro h0; exact absurd rfl h0
    | add u v hu hv ihu ihv =>
      intro huv0
      by_cases hu0 : u = 0
      · subst hu0; simpa using ihv (by omega)
      · by_cases hv0 : v = 0
        · subst hv0; simpa using ihu hu0
        · obtain ⟨lu, hlu_ne, hlu_irr, hlu_prod⟩ := ihu hu0
          obtain ⟨lv, hlv_ne, hlv_irr, hlv_prod⟩ := ihv hv0
          refine ⟨lu ++ lv, List.append_ne_nil_of_left_ne_nil hlu_ne lv,
            fun a ha ↦ (List.mem_append.mp ha).elim (hlu_irr a) (hlv_irr a), ?_⟩
          rw [List.prod_append, hlu_prod, hlv_prod]; rfl
  exact hmem x.toAdd.1 x.toAdd.2 (fun h0 ↦ hx ((natClosureTwoThree_isUnit_iff x).mpr h0))

private lemma isUnit_addSubmonoid_nat_iff (H : AddSubmonoid ℕ) (x : Multiplicative H) :
    IsUnit x ↔ (x.toAdd : ℕ) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : (u : Multiplicative H) * ((u⁻¹ : (Multiplicative H)ˣ) : Multiplicative H) = 1 :=
      Units.mul_inv u
    have hsum : ((u : Multiplicative H).toAdd : ℕ) +
        (((u⁻¹ : (Multiplicative H)ˣ) : Multiplicative H).toAdd : ℕ) = 0 :=
      congrArg (fun z : Multiplicative H ↦ (z.toAdd : ℕ)) hmul
    omega
  · intro hx0
    exact (Multiplicative.ext (Subtype.ext hx0) : x = 1) ▸ isUnit_one

namespace AtoMon

/-- Every proper numerical monoid `H ⊂neq ℕ` (with finite complement in `ℕ`) has an atom whose
image under the inclusion `H ↪ ℕ` fails to be an atom of `Multiplicative ℕ`. -/
theorem subtype_inclusion_not_atom_preserving_of_proper_numerical
    (H : AddSubmonoid ℕ) (hfin : (H : Set ℕ)ᶜ.Finite) (hne : H ≠ ⊤) :
    ∃ a : Multiplicative H, Irreducible a ∧
      ¬Irreducible (H.subtype.toMultiplicative a) := by
  classical
  have h1 : (1 : ℕ) ∉ H := by
    intro h1
    apply hne
    rw [eq_top_iff]
    intro n _
    simpa only [smul_eq_mul, mul_one] using H.nsmul_mem h1 n
  have hnonempty : {n : ℕ | n ∈ H ∧ 0 < n}.Nonempty := by
    let M : ℕ := hfin.toFinset.sup id
    have hM : M + 1 ∈ H := by
      by_contra hnot
      have hmem : M + 1 ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnot
      have hle : M + 1 ≤ M := Finset.le_sup (f := id) hmem
      omega
    exact ⟨M + 1, hM, Nat.succ_pos M⟩
  let m : ℕ := Nat.find hnonempty
  obtain ⟨hmH, hm_pos⟩ := Nat.find_spec hnonempty
  have hm_ne_one : m ≠ 1 := fun h ↦ h1 (h ▸ hmH)
  let a : Multiplicative H := Multiplicative.ofAdd ⟨m, hmH⟩
  refine ⟨a, ⟨fun hu ↦ by
    have h0 : m = 0 := (isUnit_addSubmonoid_nat_iff H a).mp hu
    omega, ?_⟩, ?_⟩
  · intro u v huv
    have hsum : m = (u.toAdd : ℕ) + (v.toAdd : ℕ) :=
      congrArg (fun z : Multiplicative H ↦ (z.toAdd : ℕ)) huv
    by_cases hu0 : (u.toAdd : ℕ) = 0
    · exact Or.inl ((isUnit_addSubmonoid_nat_iff H u).mpr hu0)
    · by_cases hv0 : (v.toAdd : ℕ) = 0
      · exact Or.inr ((isUnit_addSubmonoid_nat_iff H v).mpr hv0)
      · have hle : m ≤ (u.toAdd : ℕ) :=
          Nat.find_min' hnonempty ⟨u.toAdd.2, Nat.pos_of_ne_zero hu0⟩
        omega
  · rw [irreducible_multNat_iff]
    intro heq
    have hval : m = 1 := congrArg Multiplicative.toAdd heq
    exact hm_ne_one hval

open scoped Papers.arxiv_2502_06610 in
/-- The inclusion functor `AtoMon.incl` is not full: the inclusion `⟨2, 3⟩ ↪ ℕ` (lifted to any
universe `u`) is a morphism in `MonCat` between atomic monoids that fails to preserve atoms. -/
theorem incl_not_full : ¬AtoMon.incl.{u}.Full := by
  intro hfull
  have : IsAtomicMulMonoid (ULift.{u} natClosureTwoThree) :=
    (MulEquiv.isAtomicMulMonoid_iff MulEquiv.ulift).mpr inferInstance
  have : IsAtomicMulMonoid (ULift.{u} (Multiplicative ℕ)) :=
    (MulEquiv.isAtomicMulMonoid_iff MulEquiv.ulift).mpr inferInstance
  let H : AtoMon.{u} := AtoMon.of (ULift.{u} natClosureTwoThree)
  let K : AtoMon.{u} := AtoMon.of (ULift.{u} (Multiplicative ℕ))
  let φ : incl.obj H ⟶ incl.obj K :=
    MonCat.ofHom ((MulEquiv.ulift.symm.toMonoidHom).comp
      (((AddSubmonoid.closure ({2, 3} : Set ℕ)).subtype.toMultiplicative).comp
        MulEquiv.ulift.toMonoidHom))
  obtain ⟨f, hf⟩ := hfull.map_surjective φ
  let two₀ : natClosureTwoThree := Multiplicative.ofAdd ⟨2, AddSubmonoid.subset_closure (by simp)⟩
  let two : H := ULift.up two₀
  have htwo_irr : Irreducible two :=
    (MulEquiv.irreducible_iff (MulEquiv.ulift (α := natClosureTwoThree))).mp
      ((irreducible_natClosureTwoThree_iff two₀).mpr (Or.inl rfl))
  have hf_irr : Irreducible (f two).down :=
    (MulEquiv.irreducible_iff (MulEquiv.ulift (α := Multiplicative ℕ))).mpr
      (f.map_irreducible htwo_irr)
  have hf1 : (f two).down = Multiplicative.ofAdd (1 : ℕ) :=
    (irreducible_multNat_iff (f two).down).mp hf_irr
  have hf2 : (f two).down = Multiplicative.ofAdd (2 : ℕ) := by
    have hval := congrArg (fun m : incl.obj H ⟶ incl.obj K ↦ (m two).down) hf
    change (f two).down = Multiplicative.ofAdd (2 : ℕ) at hval
    exact hval
  have h12 : (1 : ℕ) = 2 := congrArg Multiplicative.toAdd (hf1.symm.trans hf2)
  omega

end AtoMon

end NatWitnesses

/-! ### Monomorphisms in `AtoMon` -/

namespace AtoMon

private lemma group_not_irreducible {G : Type*} [Group G] (a : G) : ¬Irreducible a :=
  fun ha ↦ ha.not_isUnit (Group.isUnit a)

/-- A morphism `φ : H ⟶ K` in `AtoMon` is a monomorphism if and only if its restriction to the
atoms and units of `H` is injective. -/
theorem mono_iff {H K : AtoMon.{u}} (φ : H ⟶ K) :
    CategoryTheory.Mono φ ↔
      Function.Injective (fun x : {x : H // Irreducible x ∨ IsUnit x} ↦ φ x.1) := by
  constructor
  · intro hmono ⟨x, hx⟩ ⟨y, hy⟩ hxy
    dsimp only at hxy
    have heq : x = y := by
      rcases hx with hx_irr | hx_unit <;> rcases hy with hy_irr | hy_unit
      · let F : AtoMon.{u} := AtoMon.of (FreeMonoid (ULift.{u} PUnit.{1}))
        let f : F ⟶ H := ofHom (FreeMonoid.lift fun _ ↦ x) fun {w} hw ↦ by
          obtain ⟨a, rfl⟩ := FreeMonoid.irreducible_iff.mp hw
          simpa using hx_irr
        let g : F ⟶ H := ofHom (FreeMonoid.lift fun _ ↦ y) fun {w} hw ↦ by
          obtain ⟨a, rfl⟩ := FreeMonoid.irreducible_iff.mp hw
          simpa using hy_irr
        have hcomp : f ≫ φ = g ≫ φ :=
          hom_ext (FreeMonoid.hom_eq fun _ ↦ by simpa [f, g] using hxy)
        have hfg : f = g := (cancel_mono φ).mp hcomp
        have hval := ConcreteCategory.congr_hom hfg (FreeMonoid.of (ULift.up PUnit.unit))
        change x = y at hval
        exact hval
      · exact absurd (hxy ▸ IsUnit.map φ.hom hy_unit) (φ.map_irreducible hx_irr).not_isUnit
      · exact absurd (hxy.symm ▸ IsUnit.map φ.hom hx_unit) (φ.map_irreducible hy_irr).not_isUnit
      · obtain ⟨ux, rfl⟩ := hx_unit; obtain ⟨uy, rfl⟩ := hy_unit
        let G : AtoMon.{u} := AtoMon.of (Multiplicative (ULift.{u} ℤ))
        let mkUnitHom : Hˣ → (G ⟶ H) := fun u ↦
          ofHom
            { toFun := fun z ↦ ((u ^ z.toAdd.down : Hˣ) : H)
              map_one' := by simp
              map_mul' := fun a b ↦ by
                have hadd : (Multiplicative.toAdd (a * b)).down =
                    (Multiplicative.toAdd a).down + (Multiplicative.toAdd b).down := rfl
                rw [hadd, zpow_add, Units.val_mul] }
            fun {a} ha ↦ absurd ha (group_not_irreducible a)
        let f : G ⟶ H := mkUnitHom ux; let g : G ⟶ H := mkUnitHom uy
        have hu_eq : Units.map φ.hom ux = Units.map φ.hom uy := Units.ext hxy
        have hcomp : f ≫ φ = g ≫ φ := by
          ext z
          change φ ((ux ^ z.toAdd.down : Hˣ) : H) = φ ((uy ^ z.toAdd.down : Hˣ) : H)
          have h1 : φ ((ux ^ z.toAdd.down : Hˣ) : H) =
              ((Units.map φ.hom ux ^ z.toAdd.down : Kˣ) : K) := by
            rw [← hom_apply, ← Units.coe_map, map_zpow]
          have h2 : φ ((uy ^ z.toAdd.down : Hˣ) : H) =
              ((Units.map φ.hom uy ^ z.toAdd.down : Kˣ) : K) := by
            rw [← hom_apply, ← Units.coe_map, map_zpow]
          rw [h1, h2, hu_eq]
        have hval := ConcreteCategory.congr_hom ((cancel_mono φ).mp hcomp)
          (Multiplicative.ofAdd (ULift.up 1))
        change ((ux ^ (1 : ℤ) : Hˣ) : H) = ((uy ^ (1 : ℤ) : Hˣ) : H) at hval
        simpa using hval
    exact Subtype.ext heq
  · intro hinj
    refine ⟨fun {Z} f g hcomp ↦ ext fun z ↦ ?_⟩
    by_cases hz : IsUnit z
    · exact congrArg Subtype.val
        (hinj (a₁ := ⟨f z, Or.inr (IsUnit.map f.hom hz)⟩)
          (a₂ := ⟨g z, Or.inr (IsUnit.map g.hom hz)⟩) (ConcreteCategory.congr_hom hcomp z))
    · obtain ⟨l, _, hl_irr, rfl⟩ :=
        (isAtomicMulMonoid_iff_exists_list Z).mp inferInstance z hz
      have hl_eq : l.map f = l.map g := List.map_congr_left fun a ha ↦ congrArg Subtype.val
        (hinj (a₁ := ⟨f a, Or.inl (f.map_irreducible (hl_irr a ha))⟩)
          (a₂ := ⟨g a, Or.inl (g.map_irreducible (hl_irr a ha))⟩)
          (ConcreteCategory.congr_hom hcomp a))
      rw [Hom.map_list_prod, Hom.map_list_prod, hl_eq]

end AtoMon

/-! ### Initial, Terminal, and Absence of Zero Objects -/

/-- The three-element commutative atomic monoid `{1, a, 0}` with `a * a = 0` and absorbing `0`,
which serves as the terminal object in `AtoMon`. -/
inductive TermAtoMon : Type
  | one
  | atom
  | zero
  deriving DecidableEq

namespace TermAtoMon

/-- Multiplication on `TermAtoMon`. -/
def mul : TermAtoMon → TermAtoMon → TermAtoMon
  | .one, x => x
  | x, .one => x
  | .zero, _ => .zero
  | _, .zero => .zero
  | .atom, .atom => .zero

/-- Commutative monoid instance on `TermAtoMon`. -/
instance : CommMonoid TermAtoMon where
  one := .one
  mul := mul
  mul_assoc := by rintro ⟨_ | _ | _⟩ ⟨_ | _ | _⟩ ⟨_ | _ | _⟩ <;> rfl
  one_mul := by rintro ⟨_ | _ | _⟩ <;> rfl
  mul_one := by rintro ⟨_ | _ | _⟩ <;> rfl
  mul_comm := by rintro ⟨_ | _ | _⟩ ⟨_ | _ | _⟩ <;> rfl

/-- `TermAtoMon.one` is the multiplicative identity `1`. -/
lemma one_eq : TermAtoMon.one = 1 := rfl

/-- `TermAtoMon.atom` squares to `TermAtoMon.zero`. -/
@[simp] lemma atom_mul_atom : TermAtoMon.atom * TermAtoMon.atom = TermAtoMon.zero := rfl

/-- `TermAtoMon.zero` is left absorbing. -/
@[simp] lemma zero_mul (x : TermAtoMon) : TermAtoMon.zero * x = TermAtoMon.zero := by
  cases x <;> rfl

/-- `TermAtoMon.zero` is right absorbing. -/
@[simp] lemma mul_zero (x : TermAtoMon) : x * TermAtoMon.zero = TermAtoMon.zero := by
  cases x <;> rfl

/-- Characterization of units in `TermAtoMon`: only `1` (`TermAtoMon.one`) is a unit. -/
@[simp]
theorem isUnit_iff (x : TermAtoMon) : IsUnit x ↔ x = .one := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : (u : TermAtoMon) * (u⁻¹ : TermAtoMonˣ) = .one := Units.mul_inv u
    cases hx : (u : TermAtoMon) <;> cases hy : ((u⁻¹ : TermAtoMonˣ) : TermAtoMon) <;>
      rw [hx, hy] at hmul <;> cases hmul
  · rintro rfl; exact isUnit_one

/-- Characterization of irreducibles in `TermAtoMon`: `TermAtoMon.atom` is the unique atom. -/
@[simp]
theorem irreducible_iff (x : TermAtoMon) : Irreducible x ↔ x = .atom := by
  constructor
  · intro hx
    cases x with
    | one => exact absurd isUnit_one hx.not_isUnit
    | atom => rfl
    | zero => rcases hx.isUnit_or_isUnit atom_mul_atom.symm with h | h <;> simp at h
  · rintro rfl
    refine ⟨by simp, fun u v huv ↦ ?_⟩
    cases u <;> cases v <;> simp_all [HMul.hMul, Mul.mul, mul]

/-- `TermAtoMon` is an atomic commutative monoid. -/
instance instIsAtomicMulMonoid : IsAtomicMulMonoid TermAtoMon := by
  rw [isAtomicMulMonoid_iff_exists_list]
  rintro (_ | _ | _) hx
  · exact absurd isUnit_one hx
  · exact ⟨[.atom], List.cons_ne_nil _ _, by simp, by simp⟩
  · exact ⟨[.atom, .atom], List.cons_ne_nil _ _, by simp, by simp⟩

end TermAtoMon

namespace AtoMon

/-- The trivial monoid `PUnit` as an object of `AtoMon`. -/
def initialObj : AtoMon.{u} := AtoMon.of PUnit

/-- `initialObj` is an initial object in `AtoMon`. -/
def initialObjIsInitial : IsInitial (initialObj.{u}) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ ofHom { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ (mul_one 1).symm }
      fun {a} ha ↦ absurd ha.not_isUnit (not_not.mpr (Group.isUnit a)))
    fun Y m ↦ by apply ext; intro x; cases x; exact m.map_one

/-- `AtoMon` has an initial object (`AtoMon.initialObj`). -/
instance instHasInitial : HasInitial AtoMon.{u} := initialObjIsInitial.hasInitial

/-- The universe-lifted three-element monoid `ULift TermAtoMon` is atomic. -/
instance instIsAtomicMulMonoidULiftTermAtoMon : IsAtomicMulMonoid (ULift.{u} TermAtoMon) :=
  (MulEquiv.isAtomicMulMonoid_iff MulEquiv.ulift).mpr inferInstance

/-- The terminal object `ULift TermAtoMon` in `AtoMon`. -/
def terminalObj : AtoMon.{u} := AtoMon.of (ULift.{u} TermAtoMon)

/-- The canonical indicator function `M → TermAtoMon` sending units to `one`, irreducibles to
`atom`, and non-unit non-irreducibles to `zero`. -/
noncomputable def toTermAtoMonFun (M : Type*) [Monoid M] (x : M) : TermAtoMon := by
  classical
  exact if IsUnit x then .one else if Irreducible x then .atom else .zero

/-- The canonical monoid homomorphism `M →* TermAtoMon` for any Dedekind-finite monoid `M`. -/
noncomputable def toTermAtoMonHom (M : Type*) [Monoid M] [IsDedekindFiniteMonoid M] :
    M →* TermAtoMon where
  toFun := toTermAtoMonFun M
  map_one' := by classical simp [toTermAtoMonFun, isUnit_one, TermAtoMon.one_eq]
  map_mul' x y := by
    classical
    by_cases hx : IsUnit x <;> by_cases hy : IsUnit y
    · simp [toTermAtoMonFun, hx, hy, hx.mul hy, TermAtoMon.one_eq]
    · obtain ⟨ux, rfl⟩ := hx
      have hxy : ¬IsUnit ((ux : M) * y) := by rwa [Units.isUnit_units_mul]
      have hirr : Irreducible ((ux : M) * y) ↔ Irreducible y := irreducible_units_mul ux
      by_cases hyi : Irreducible y
      · simp [toTermAtoMonFun, Units.isUnit, hy, hxy, hirr.mpr hyi, hyi, TermAtoMon.one_eq]
      · simp [toTermAtoMonFun, Units.isUnit, hy, hxy, hirr.not.mpr hyi, hyi, TermAtoMon.one_eq]
    · obtain ⟨uy, rfl⟩ := hy
      have hxy : ¬IsUnit (x * (uy : M)) := by rwa [Units.isUnit_mul_units]
      have hirr : Irreducible (x * (uy : M)) ↔ Irreducible x := irreducible_mul_units uy
      by_cases hxi : Irreducible x
      · simp [toTermAtoMonFun, hx, Units.isUnit, hxy, hirr.mpr hxi, hxi, TermAtoMon.one_eq]
      · simp [toTermAtoMonFun, hx, Units.isUnit, hxy, hirr.not.mpr hxi, hxi, TermAtoMon.one_eq]
    · have hxy : ¬IsUnit (x * y) := fun h ↦ hx (IsUnit.mul_iff.mp h).1
      have hxyi : ¬Irreducible (x * y) := fun h ↦ (h.isUnit_or_isUnit rfl).elim hx hy
      by_cases hxi : Irreducible x <;> by_cases hyi : Irreducible y <;>
        simp [toTermAtoMonFun, hx, hy, hxy, hxyi, hxi, hyi]

/-- `toTermAtoMonHom M x = TermAtoMon.one` if and only if `x` is a unit. -/
@[simp]
theorem toTermAtoMonHom_eq_one_iff (M : Type*) [Monoid M] [IsDedekindFiniteMonoid M] (x : M) :
    toTermAtoMonHom M x = .one ↔ IsUnit x := by
  classical
  change toTermAtoMonFun M x = .one ↔ IsUnit x
  unfold toTermAtoMonFun
  split_ifs <;> simp_all

/-- The unique `AtoMon` morphism from `H` to `AtoMon.terminalObj`. -/
noncomputable def terminalFrom (H : AtoMon.{u}) : H ⟶ terminalObj.{u} :=
  ofHom ((MulEquiv.ulift.symm.toMonoidHom).comp (toTermAtoMonHom H)) fun {a} ha ↦ by
    classical
    have hval : toTermAtoMonHom H a = .atom := by
      simp [toTermAtoMonHom, toTermAtoMonFun, ha.not_isUnit, ha]
    change Irreducible (MulEquiv.ulift.symm (toTermAtoMonHom H a))
    rw [hval, MulEquiv.irreducible_iff]; simp

/-- `terminalObj` is a terminal object in `AtoMon`. -/
noncomputable def terminalObjIsTerminal : IsTerminal (terminalObj.{u}) :=
  IsTerminal.ofUniqueHom terminalFrom fun H m ↦ by
    classical
    apply ext; intro x; apply ULift.ext
    have hRHS : (terminalFrom H x).down = toTermAtoMonFun H x := rfl
    rw [hRHS]
    by_cases hx : IsUnit x
    · have hmd : IsUnit (m x).down :=
        (MulEquiv.isUnit_map (MulEquiv.ulift (α := TermAtoMon))).mpr (IsUnit.map m.hom hx)
      rw [TermAtoMon.isUnit_iff] at hmd
      simp [toTermAtoMonFun, hx, hmd]
    · by_cases hxi : Irreducible x
      · have hmd : Irreducible (m x).down :=
          (MulEquiv.irreducible_iff (MulEquiv.ulift (α := TermAtoMon))).mpr (m.map_irreducible hxi)
        rw [TermAtoMon.irreducible_iff] at hmd
        simp [toTermAtoMonFun, hx, hxi, hmd]
      · obtain ⟨hnu, hni⟩ := m.not_isUnit_not_irreducible_map hx hxi
        have hnmd : ¬IsUnit (m x).down := fun h ↦
          hnu ((MulEquiv.isUnit_map (MulEquiv.ulift (α := TermAtoMon))).mp h)
        have hnid : ¬Irreducible (m x).down := fun h ↦
          hni ((MulEquiv.irreducible_iff (MulEquiv.ulift (α := TermAtoMon))).mp h)
        cases hcase : (m x).down with
        | one => exact absurd (hcase ▸ isUnit_one) hnmd
        | atom => exact absurd ((TermAtoMon.irreducible_iff _).mpr hcase) hnid
        | zero => simp [toTermAtoMonFun, hx, hxi]

/-- `AtoMon` has a terminal object (`AtoMon.terminalObj`). -/
instance instHasTerminal : HasTerminal AtoMon.{u} := terminalObjIsTerminal.hasTerminal

/-- `AtoMon` admits no zero object. -/
theorem not_exists_isZero : ¬∃ X : AtoMon.{u}, IsZero X := by
  rintro ⟨X, hX⟩
  let e : initialObj.{u} ≅ terminalObj.{u} :=
    (hX.isoIsInitial initialObjIsInitial).symm.trans (hX.isoIsTerminal terminalObjIsTerminal)
  have h1 : (ULift.up TermAtoMon.one : terminalObj.{u}) = ULift.up TermAtoMon.atom := by
    have hinv : e.inv (ULift.up TermAtoMon.one) = e.inv (ULift.up TermAtoMon.atom) := rfl
    have h := congrArg (fun z ↦ e.hom z) hinv
    change (e.inv ≫ e.hom) (ULift.up TermAtoMon.one) =
      (e.inv ≫ e.hom) (ULift.up TermAtoMon.atom) at h
    rw [Iso.inv_hom_id] at h; exact h
  have h2 : TermAtoMon.one = TermAtoMon.atom := congrArg ULift.down h1
  cases h2

/-- `AtoMon` does not have a zero object. -/
theorem not_hasZeroObject : ¬Nonempty (HasZeroObject AtoMon.{u}) :=
  fun ⟨h⟩ ↦ not_exists_isZero h.zero

/-! ### Subobjects vs. Submonoids (`⟨2, 3⟩` into `ℕ`) -/

open scoped Papers.arxiv_2502_06610 in
/-- There is no morphism in `AtoMon` from `⟨2, 3⟩` (`ℕ \ {1}`) to `Multiplicative ℕ` (so a
submonoid in `MonCat` between atomic monoids need not be a subobject in `AtoMon`). -/
theorem no_hom_natClosureTwoThree_to_nat :
    IsEmpty (AtoMon.of natClosureTwoThree ⟶ AtoMon.of (Multiplicative ℕ)) := by
  refine ⟨fun φ ↦ ?_⟩
  let two : natClosureTwoThree := Multiplicative.ofAdd ⟨2, AddSubmonoid.subset_closure (by simp)⟩
  let three : natClosureTwoThree := Multiplicative.ofAdd ⟨3, AddSubmonoid.subset_closure (by simp)⟩
  have hφ2 : φ two = Multiplicative.ofAdd (1 : ℕ) := (irreducible_multNat_iff _).mp
    (φ.map_irreducible ((irreducible_natClosureTwoThree_iff two).mpr (Or.inl rfl)))
  have hφ3 : φ three = Multiplicative.ofAdd (1 : ℕ) := (irreducible_multNat_iff _).mp
    (φ.map_irreducible ((irreducible_natClosureTwoThree_iff three).mpr (Or.inr rfl)))
  have hpow : two ^ 3 = three ^ 2 := Multiplicative.ext (Subtype.ext rfl)
  have hmap : φ (two ^ 3) = φ (three ^ 2) := congrArg (fun z ↦ φ z) hpow
  rw [Hom.map_pow, Hom.map_pow, hφ2, hφ3] at hmap
  have hadd := congrArg Multiplicative.toAdd hmap
  change (3 : ℕ) = 2 at hadd
  omega

/-! ### The Free-Atom Adjunction -/

/-- The atom functor `AtoMon ⥤ Type u` sending each atomic monoid `H` to
`{a : H // Irreducible a}`. -/
def atomFunctor : AtoMon.{u} ⥤ Type u where
  obj H := {a : H // Irreducible a}
  map f := ↾fun a ↦ ⟨f a.1, f.map_irreducible a.2⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Natural inclusion exhibiting `atomFunctor` as a subfunctor of `incl ⋙ forget MonCat`. -/
def atomSubfunctorNatTrans : atomFunctor.{u} ⟶ incl.{u} ⋙ forget MonCat.{u} where
  app _ := ↾fun a ↦ a.1
  naturality _ _ _ := rfl

/-- Each component of `atomSubfunctorNatTrans` is injective (hence a monomorphism in `Type u`). -/
theorem atomSubfunctorNatTrans_app_injective (H : AtoMon.{u}) :
    Function.Injective (atomSubfunctorNatTrans.app H) :=
  fun _ _ h ↦ Subtype.ext h

/-- The free functor `Type u ⥤ AtoMon` sending a type `X` to `FreeMonoid X`. -/
def freeFunctor : Type u ⥤ AtoMon.{u} where
  obj X := AtoMon.of (FreeMonoid X)
  map f := ofHom (FreeMonoid.map f) fun {w} hw ↦ by
    obtain ⟨a, rfl⟩ := FreeMonoid.irreducible_iff.mp hw
    exact FreeMonoid.irreducible_iff.mpr ⟨f a, rfl⟩
  map_id _ := hom_ext (FreeMonoid.hom_eq fun _ ↦ rfl)
  map_comp _ _ := hom_ext (FreeMonoid.hom_eq fun _ ↦ rfl)

/-- Composing `AtoMon.freeFunctor` with `AtoMon.incl` recovers `MonCat.free`. -/
def freeFunctorCompInclIso : freeFunctor.{u} ⋙ incl ≅ MonCat.free.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- The hom-set bijection witnessing `AtoMon.freeFunctor ⊣ AtoMon.atomFunctor`. -/
def freeHomEquiv (X : Type u) (H : AtoMon.{u}) :
    (freeFunctor.obj X ⟶ H) ≃ (X ⟶ atomFunctor.obj H) where
  toFun g := ↾fun x ↦ ⟨g (FreeMonoid.of x),
    g.map_irreducible (FreeMonoid.irreducible_iff.mpr ⟨x, rfl⟩)⟩
  invFun f := ofHom (FreeMonoid.lift fun x ↦ (f x).1) fun {w} hw ↦ by
    obtain ⟨x, rfl⟩ := FreeMonoid.irreducible_iff.mp hw
    simpa using (f x).2
  left_inv g := hom_ext (FreeMonoid.hom_eq fun _ ↦ rfl)
  right_inv f := by ext x; rfl

/-- `AtoMon.freeFunctor` is left adjoint to `AtoMon.atomFunctor`. -/
def freeAdjunction : freeFunctor.{u} ⊣ atomFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv
      homEquiv_naturality_left_symm := fun _ _ ↦ hom_ext (FreeMonoid.hom_eq fun _ ↦ rfl)
      homEquiv_naturality_right := fun _ _ ↦ by ext x; rfl }

/-- On each `X : Type u`, the unit `freeAdjunction.unit.app X` embeds `x : X` as
`FreeMonoid.of x`. -/
lemma freeAdjunction_unit_app_coe (X : Type u) (x : X) :
    ((freeAdjunction.unit.app X x).1 : FreeMonoid X) = FreeMonoid.of x := rfl

/-- On each `H : AtoMon`, the underlying `MonoidHom` of `freeAdjunction.counit.app H` is the
ordered atomic factorization evaluation map `Monoid.atomicFactorizationMap H`. -/
@[simp]
lemma freeAdjunction_counit_app_hom (H : AtoMon.{u}) :
    (freeAdjunction.counit.app H).hom = Monoid.atomicFactorizationMap H := by
  apply FreeMonoid.hom_eq
  intro a
  let a' : {x : H // Irreducible x} := ⟨a.1, a.2⟩
  have h1 : (freeAdjunction.counit.app H).hom (FreeMonoid.of a) = (a' : H) := rfl
  have h2 : Monoid.atomicFactorizationMap H (FreeMonoid.of a') = (a' : H) :=
    Monoid.atomicFactorizationMap_of a'
  exact h1.trans h2.symm

/-- `Monoid.atomicFactorizationMap H` is the restriction of the canonical evaluation morphism
`FreeMonoid.lift id : FreeMonoid H →* H` along `FreeMonoid.map Subtype.val`. -/
theorem atomicFactorizationMap_eq_lift_id_comp (H : Type u) [Monoid H] :
    Monoid.atomicFactorizationMap H =
      (FreeMonoid.lift (id : H → H)).comp (FreeMonoid.map Subtype.val) := by
  apply FreeMonoid.hom_eq
  intro a
  simp

/-- Under `AtoMon.incl`, the counit `freeAdjunction.counit.app H` has underlying `MonoidHom`
equal to `Monoid.atomicFactorizationMap H`. -/
lemma incl_map_freeAdjunction_counit_app_hom (H : AtoMon.{u}) :
    (incl.map (freeAdjunction.counit.app H)).hom = Monoid.atomicFactorizationMap H := by
  rw [incl_map_hom, freeAdjunction_counit_app_hom]

end AtoMon

end Papers.arxiv_2502_06610
