module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad Maassarani, "One generator
   algebras", arXiv:2512.20187 (v1), https://arxiv.org/abs/2512.20187. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/-!
# Classification of Products of Two-Idempotent Rings and Algebras

This module formalizes Section 1 of Mohamad Maassarani's *One generator algebras over perfect
fields* (`arXiv:2512.20187v1`) under standard Lean axioms, classifying finite products of powers
of pairwise non-isomorphic rings and `K`-algebras whose only idempotents are `0` and `1`.

## Main declarations

* `IsTwoIdempotentRing`: predicate asserting `Nontrivial R` and that every idempotent of `R` is
  `0` or `1`, together with invariance under `RingEquiv` and `AlgEquiv`, the domain criterion
  `isTwoIdempotentRing_of_isDomain`, and `addEquiv_map_one_of_isTwoIdempotentRing`.
* `unitBasis`: the canonical central idempotent `Pi.single i (Pi.single j 1)` in
  `∀ k, Fin (n k) → R k`, with evaluation, centrality, and orthogonality lemmas.
* `isIdempotentElem_pi_iff`, `idempotentPiEquiv`, `card_idempotents_pi`: idempotent
  decomposition and cardinality `2 ^ (∑ i, n i)` for finite products of two-idempotent rings.
* `EOne`, `EOne.ring`, `EOne.algebra`: left-unit subspace `E₁(a) = {x | a * x = x}`, unital ring
  and `K`-algebra structures for central idempotents, and explicit equivalences
  `EOneUnitBasisRingEquiv`, `EOneUnitBasisAlgEquiv`, `EOneSumUnitBasisRingEquiv`,
  `EOneSumUnitBasisAlgEquiv`, `EOneSumUnitBasisFinRingEquiv`, `EOneSumUnitBasisFinAlgEquiv`.
* `exists_addEquiv_mul_EOne_unitBasis_iff`, `exists_linearEquiv_mul_EOne_unitBasis_iff`:
  characterization of idempotents `a` whose `E₁(a)` is additively/linearly and multiplicatively
  isomorphic to `E₁(unitBasis R n i j)`.
* `pi_fin_ringEquiv_eq_length_and_exponents`, `pi_fin_algEquiv_eq_length_and_exponents`,
  `pi_ringEquiv_exists_equiv`, `pi_algEquiv_exists_equiv`: isomorphism classification for
  products of powers of pairwise non-isomorphic two-idempotent rings and `K`-algebras.

## Source correspondence

* Section 1 of `one_generator_algebras.tex`:
  * Proposition: `isIdempotentElem_pi_iff`,
    `isIdempotentElem_pi_iff_existsUnique`.
  * Corollary: `card_idempotents_pi`, `fintypeCard_idempotents_pi`.
  * Definition & Remark on `E₁(a)` (line 113): `EOne`, `EOne.ring`, `EOne.algebra`,
    `EOne.ringOfPi`, `EOne.algebraOfPi`.
  * Proposition: `EOne_unitBasis_eq_range`, `EOneUnitBasisRingEquiv`,
    `EOneUnitBasisAlgEquiv`, `EOneSumUnitBasisRingEquiv`, `EOneSumUnitBasisAlgEquiv`,
    `EOneSumUnitBasisFinRingEquiv`, `EOneSumUnitBasisFinAlgEquiv`.
  * Proposition: `exists_addEquiv_mul_EOne_unitBasis_iff`,
    `exists_linearEquiv_mul_EOne_unitBasis_iff`.
  * Proposition: `pi_fin_ringEquiv_eq_length_and_exponents`,
    `pi_fin_algEquiv_eq_length_and_exponents`, `pi_ringEquiv_exists_equiv`,
    `pi_algEquiv_exists_equiv`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_20187

@[expose] public section

section TwoIdempotent

/-- A ring `R` is *two-idempotent* if it is nontrivial and its only idempotents are `0` and `1`. -/
def IsTwoIdempotentRing (R : Type*) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1

/-- Definitional unfolding of `IsTwoIdempotentRing`. -/
theorem isTwoIdempotentRing_def (R : Type*) [Ring R] :
    IsTwoIdempotentRing R ↔ Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := Iff.rfl

/-- Characterization of `IsTwoIdempotentRing`. -/
@[simp] theorem isTwoIdempotentRing_iff (R : Type*) [Ring R] :
    IsTwoIdempotentRing R ↔ Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := Iff.rfl

/-- A two-idempotent ring is nontrivial. -/
theorem IsTwoIdempotentRing.nontrivial {R : Type*} [Ring R] (hR : IsTwoIdempotentRing R) :
    Nontrivial R := hR.1

/-- Every idempotent in a two-idempotent ring equals `0` or `1`. -/
theorem IsTwoIdempotentRing.eq_zero_or_eq_one {R : Type*} [Ring R]
    (hR : IsTwoIdempotentRing R) {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := hR.2 e he

/-- Any ring isomorphic to a two-idempotent ring is two-idempotent. -/
theorem RingEquiv.isTwoIdempotentRing {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (hR : IsTwoIdempotentRing R) : IsTwoIdempotentRing S := by
  let _ := hR.1
  refine ⟨e.symm.toEquiv.nontrivial, fun f hf ↦ ?_⟩
  have he : IsIdempotentElem (e.symm f) := by
    simpa [IsIdempotentElem] using congrArg e.symm hf.eq
  rcases hR.2 (e.symm f) he with h0 | h1
  · left; simpa using congrArg e h0
  · right; simpa using congrArg e h1

/-- Two isomorphic rings are simultaneously two-idempotent or not. -/
theorem RingEquiv.isTwoIdempotentRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    IsTwoIdempotentRing R ↔ IsTwoIdempotentRing S :=
  ⟨RingEquiv.isTwoIdempotentRing e, RingEquiv.isTwoIdempotentRing e.symm⟩

/-- Any algebra isomorphic to a two-idempotent algebra is two-idempotent. -/
theorem AlgEquiv.isTwoIdempotentRing {K R S : Type*} [CommSemiring K] [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) (hR : IsTwoIdempotentRing R) :
    IsTwoIdempotentRing S :=
  RingEquiv.isTwoIdempotentRing e.toRingEquiv hR

/-- Two isomorphic algebras are simultaneously two-idempotent or not. -/
theorem AlgEquiv.isTwoIdempotentRing_iff {K R S : Type*} [CommSemiring K] [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) :
    IsTwoIdempotentRing R ↔ IsTwoIdempotentRing S :=
  RingEquiv.isTwoIdempotentRing_iff e.toRingEquiv

/-- Every domain is a two-idempotent ring. -/
theorem isTwoIdempotentRing_of_isDomain (R : Type*) [Ring R] [IsDomain R] :
    IsTwoIdempotentRing R := by
  refine ⟨inferInstance, fun e he ↦ ?_⟩
  have hmul : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rcases mul_eq_zero.mp hmul with rfl | hsub
  · left; rfl
  · right; exact sub_eq_zero.mp hsub

/-- A two-idempotent ring has exactly two idempotents. -/
theorem card_idempotents_of_isTwoIdempotentRing {R : Type*} [Ring R]
    (hR : IsTwoIdempotentRing R) :
    Nat.card {e : R // IsIdempotentElem e} = 2 := by
  classical
  let _ := hR.1
  let f : Bool ≃ {e : R // IsIdempotentElem e} :=
    { toFun := fun b ↦ if b then ⟨1, IsIdempotentElem.one⟩ else ⟨0, IsIdempotentElem.zero⟩
      invFun := fun e ↦ decide (e.1 = 1)
      left_inv := fun b ↦ by cases b <;> simp [zero_ne_one]
      right_inv := fun e ↦ by
        rcases hR.2 e.1 e.2 with h0 | h1
        · ext; simp [h0, zero_ne_one]
        · ext; simp [h1] }
  rw [Nat.card_congr f.symm, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- An additive and multiplicative bijection from a nontrivial ring to a two-idempotent ring
automatically maps `1` to `1`. -/
theorem addEquiv_map_one_of_isTwoIdempotentRing {R S : Type*} [Ring R] [Ring S]
    [Nontrivial R] (hS : IsTwoIdempotentRing S) (e : R ≃+ S)
    (hmul : ∀ x y : R, e (x * y) = e x * e y) : e 1 = 1 := by
  have hidem : IsIdempotentElem (e 1) := by rw [IsIdempotentElem, ← hmul, one_mul]
  rcases hS.2 (e 1) hidem with h0 | h1
  · exfalso
    exact one_ne_zero (e.injective (h0.trans e.map_zero.symm))
  · exact h1

/-- Upgrade an additive and multiplicative bijection between rings to a ring isomorphism. -/
def ringEquivOfAddEquivMul {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+ S) (hmul : ∀ x y : R, e (x * y) = e x * e y) : R ≃+* S :=
  { e with map_mul' := hmul }

@[simp] theorem ringEquivOfAddEquivMul_apply {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+ S) (hmul : ∀ x y : R, e (x * y) = e x * e y) (x : R) :
    ringEquivOfAddEquivMul e hmul x = e x := rfl

/-- Upgrade a `K`-linear and multiplicative bijection from a nontrivial `K`-algebra to a
two-idempotent `K`-algebra to a `K`-algebra isomorphism. -/
def algEquivOfLinearEquivMul {K R S : Type*} [CommSemiring K] [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] [Nontrivial R] (hS : IsTwoIdempotentRing S)
    (e : R ≃ₗ[K] S) (hmul : ∀ x y : R, e (x * y) = e x * e y) : R ≃ₐ[K] S :=
  { e with
    map_mul' := hmul
    commutes' := fun k ↦ by
      have h1 : e 1 = 1 := addEquiv_map_one_of_isTwoIdempotentRing hS e.toAddEquiv hmul
      change e (algebraMap K R k) = algebraMap K S k
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, ← Algebra.algebraMap_eq_smul_one] }

@[simp] theorem algEquivOfLinearEquivMul_apply {K R S : Type*} [CommSemiring K] [Ring R] [Ring S]
    [Algebra K R] [Algebra K S] [Nontrivial R] (hS : IsTwoIdempotentRing S)
    (e : R ≃ₗ[K] S) (hmul : ∀ x y : R, e (x * y) = e x * e y) (x : R) :
    algEquivOfLinearEquivMul hS e hmul x = e x := rfl

end TwoIdempotent

section UnitBasis

variable {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, Ring (R i)]

/-- The unit basis element `1_{i, j}` in the product ring `∀ k, Fin (n k) → R k`, having `1`
in coordinate `(i, j)` and `0` elsewhere. -/
def unitBasis (n : ι → ℕ) (i : ι) (j : Fin (n i)) : ∀ k, Fin (n k) → R k :=
  Pi.single i (Pi.single j 1)

/-- Definitional unfolding of `unitBasis`. -/
theorem unitBasis_def (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    unitBasis R n i j = Pi.single i (Pi.single j 1) := rfl

@[simp] theorem unitBasis_apply_same (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    unitBasis R n i j i = Pi.single j 1 := by simp [unitBasis]
@[simp] theorem unitBasis_apply_of_ne (n : ι → ℕ) {i k : ι} (hk : k ≠ i) (j : Fin (n i)) :
    unitBasis R n i j k = 0 := by simp [unitBasis, hk]
@[simp] theorem unitBasis_apply_self (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    unitBasis R n i j i j = 1 := by simp [unitBasis_apply_same]
@[simp] theorem unitBasis_apply_apply_of_ne (n : ι → ℕ) (i : ι) {j l : Fin (n i)} (hl : l ≠ j) :
    unitBasis R n i j i l = 0 := by simp [unitBasis_apply_same, Pi.single_eq_of_ne hl]

@[simp] theorem isIdempotentElem_unitBasis (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    IsIdempotentElem (unitBasis R n i j) := by
  ext k l
  by_cases hk : k = i
  · subst hk; by_cases hl : l = j <;> simp [hl]
  · simp [hk]

@[simp] theorem unitBasis_mul_self (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    unitBasis R n i j * unitBasis R n i j = unitBasis R n i j :=
  (isIdempotentElem_unitBasis R n i j).eq

/-- Every `unitBasis` element commutes with every element of `∀ k, Fin (n k) → R k`. -/
theorem commute_unitBasis (n : ι → ℕ) (i : ι) (j : Fin (n i))
    (x : ∀ k, Fin (n k) → R k) :
    Commute (unitBasis R n i j) x := by
  ext k l
  by_cases hk : k = i
  · subst hk; by_cases hl : l = j <;> simp [hl]
  · simp [hk]

/-- Multiplication with a `unitBasis` element commutes. -/
theorem unitBasis_mul_comm (n : ι → ℕ) (i : ι) (j : Fin (n i))
    (x : ∀ k, Fin (n k) → R k) :
    unitBasis R n i j * x = x * unitBasis R n i j :=
  (commute_unitBasis R n i j x).eq

@[simp] theorem unitBasis_mul_unitBasis_of_ne_fst (n : ι → ℕ) {i₁ i₂ : ι} (hi : i₁ ≠ i₂)
    (j₁ : Fin (n i₁)) (j₂ : Fin (n i₂)) :
    unitBasis R n i₁ j₁ * unitBasis R n i₂ j₂ = 0 := by
  ext k l; by_cases hk : k = i₁ <;> simp [hk, hi]

@[simp] theorem unitBasis_mul_unitBasis_of_ne_snd (n : ι → ℕ) (i : ι) {j₁ j₂ : Fin (n i)}
    (hj : j₁ ≠ j₂) :
    unitBasis R n i j₁ * unitBasis R n i j₂ = 0 := by
  ext k l
  by_cases hk : k = i
  · subst hk; by_cases hl : l = j₁ <;> simp [hl, hj.symm]
  · simp [hk]

/-- Product of two `unitBasis` elements: equal to `unitBasis R n i₁ j₁` when the indices agree and
`0` otherwise. -/
theorem unitBasis_mul_unitBasis (n : ι → ℕ) (i₁ i₂ : ι)
    (j₁ : Fin (n i₁)) (j₂ : Fin (n i₂)) :
    unitBasis R n i₁ j₁ * unitBasis R n i₂ j₂ =
      if (⟨i₁, j₁⟩ : Σ i, Fin (n i)) = ⟨i₂, j₂⟩ then unitBasis R n i₁ j₁ else 0 := by
  split_ifs with h
  · cases h; simp
  · by_cases hi : i₁ = i₂
    · subst hi; simp [show j₁ ≠ j₂ from fun hjj ↦ h (by cases hjj; rfl)]
    · simp [hi]

/-- Each `unitBasis` element in a nontrivial factor `R i` is nonzero. -/
theorem unitBasis_ne_zero (n : ι → ℕ) (i : ι) (j : Fin (n i)) [Nontrivial (R i)] :
    unitBasis R n i j ≠ 0 := fun h0 ↦
  one_ne_zero (by simpa using congrArg (fun f : ∀ k, Fin (n k) → R k ↦ f i j) h0 : (1 : R i) = 0)

/-- The map `(i, j) ↦ unitBasis R n i j` is injective when every factor `R i` is nontrivial. -/
theorem unitBasis_injective (n : ι → ℕ) (hR : ∀ i, Nontrivial (R i)) :
    Function.Injective (fun p : Σ i, Fin (n i) ↦ unitBasis R n p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h1 : unitBasis R n i₁ j₁ i₁ j₁ = unitBasis R n i₂ j₂ i₁ j₁ :=
    congrArg (fun f ↦ f i₁ j₁) h
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hj : j₁ = j₂
    · subst hj; rfl
    · let _ := hR i₁; simp [hj] at h1
  · let _ := hR i₁; simp [hi] at h1

section Sums

variable [Fintype ι]

@[simp] theorem sum_unitBasis_apply (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i)))
    (k : ι) (l : Fin (n k)) :
    (∑ i, ∑ j ∈ X i, unitBasis R n i j) k l = if l ∈ X k then 1 else 0 := by
  rw [Finset.sum_apply, Finset.sum_apply]
  have houter : ∀ i ∈ Finset.univ,
      (∑ j ∈ X i, unitBasis R n i j) k l =
        if i = k then (if l ∈ X k then (1 : R k) else 0) else 0 := by
    intro i _
    by_cases hi : i = k
    · subst hi
      rw [Finset.sum_apply, Finset.sum_apply]
      have hinner : ∀ j ∈ X i, unitBasis R n i j i l = if j = l then (1 : R i) else 0 := by
        intro j _; by_cases hj : j = l
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      rw [Finset.sum_congr rfl hinner]; simp
    · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]]
      simp [hi]
  rw [Finset.sum_congr rfl houter]; simp

/-- Any finite sum of `unitBasis` elements commutes with every element of the product ring. -/
theorem sum_unitBasis_mul_comm (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i)))
    (x : ∀ k, Fin (n k) → R k) :
    (∑ i, ∑ j ∈ X i, unitBasis R n i j) * x = x * (∑ i, ∑ j ∈ X i, unitBasis R n i j) := by
  ext k l; simp only [Pi.mul_apply, sum_unitBasis_apply]; split_ifs <;> simp

@[simp] theorem isIdempotentElem_sum_unitBasis (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i))) :
    IsIdempotentElem (∑ i, ∑ j ∈ X i, unitBasis R n i j) := by
  ext k l; simp only [Pi.mul_apply, sum_unitBasis_apply]; split_ifs <;> simp

/-- Distinct subset families yield distinct sums of `unitBasis` elements when all factors are
nontrivial. -/
theorem sum_unitBasis_inj (n : ι → ℕ) (hR : ∀ i, Nontrivial (R i)) :
    Function.Injective (fun X : ∀ i, Finset (Fin (n i)) ↦
      ∑ i, ∑ j ∈ X i, unitBasis R n i j) := by
  intro X Y hXY; funext k; ext l
  have hkl := congrArg (fun f : ∀ i, Fin (n i) → R i ↦ f k l) hXY
  simp only [sum_unitBasis_apply] at hkl
  let _ := hR k
  by_cases hx : l ∈ X k <;> by_cases hy : l ∈ Y k <;> simp [hx, hy] at hkl ⊢

end Sums

end UnitBasis

section Decomposition

/-- Idempotent decomposition in a finite product of two-idempotent rings: an element is
idempotent if and only if it is a sum of unit basis idempotents over subsets `X i`. -/
theorem isIdempotentElem_pi_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    {n : ι → ℕ} (a : ∀ i, Fin (n i) → R i) :
    IsIdempotentElem a ↔
      ∃ X : ∀ i, Finset (Fin (n i)), a = ∑ i, ∑ j ∈ X i, unitBasis R n i j := by
  classical
  constructor
  · intro ha
    refine ⟨fun i ↦ Finset.univ.filter (fun j ↦ a i j = 1), ?_⟩
    ext k l
    simp only [sum_unitBasis_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    have hkl : IsIdempotentElem (a k l) := congrArg (fun f : ∀ i, Fin (n i) → R i ↦ f k l) ha.eq
    rcases (hR k).2 (a k l) hkl with h0 | h1
    · let _ := (hR k).1; simp [h0, zero_ne_one]
    · simp [h1]
  · rintro ⟨X, rfl⟩; exact isIdempotentElem_sum_unitBasis R n X

/-- Uniqueness version of the idempotent decomposition in a finite product of two-idempotent
rings. -/
theorem isIdempotentElem_pi_iff_existsUnique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    {n : ι → ℕ} (a : ∀ i, Fin (n i) → R i) :
    IsIdempotentElem a ↔
      ∃! X : ∀ i, Finset (Fin (n i)), a = ∑ i, ∑ j ∈ X i, unitBasis R n i j := by
  rw [isIdempotentElem_pi_iff R hR a]
  exact ⟨fun ⟨X, hX⟩ ↦ ⟨X, hX, fun Y hY ↦
      (sum_unitBasis_inj R n (fun i ↦ (hR i).1) (hY.symm.trans hX))⟩,
    fun ⟨X, hX, _⟩ ↦ ⟨X, hX⟩⟩

/-- Every idempotent of a product of two-idempotent rings is central. -/
theorem isIdempotentElem_pi_comm {ι : Type*}
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    {n : ι → ℕ} {a : ∀ i, Fin (n i) → R i} (ha : IsIdempotentElem a)
    (x : ∀ i, Fin (n i) → R i) :
    a * x = x * a := by
  ext k l
  have hkl : IsIdempotentElem (a k l) := congrArg (fun f : ∀ i, Fin (n i) → R i ↦ f k l) ha.eq
  rcases (hR k).2 (a k l) hkl with h0 | h1 <;> simp [*]

/-- Equivalence between families of subsets `∀ i, Finset (Fin (n i))` and idempotents of
`∀ i, Fin (n i) → R i`. -/
noncomputable def idempotentPiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i)) (n : ι → ℕ) :
    (∀ i, Finset (Fin (n i))) ≃ {a : ∀ i, Fin (n i) → R i // IsIdempotentElem a} where
  toFun X := ⟨∑ i, ∑ j ∈ X i, unitBasis R n i j, isIdempotentElem_sum_unitBasis R n X⟩
  invFun a i := by classical exact Finset.univ.filter (fun j ↦ a.1 i j = 1)
  left_inv X := by classical funext k; ext l; let _ := (hR k).1; simp
  right_inv a := by
    classical ext k l
    have hkl : IsIdempotentElem (a.1 k l) :=
      congrArg (fun f : ∀ i, Fin (n i) → R i ↦ f k l) a.2.eq
    rcases (hR k).2 (a.1 k l) hkl with h0 | h1
    · let _ := (hR k).1; simp [h0]
    · simp [h1]

/-- Number of idempotents in `∀ i, Fin (n i) → R i` when each `R i` is two-idempotent. -/
theorem card_idempotents_pi {ι : Type*} [Fintype ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i)) (n : ι → ℕ) :
    Nat.card {a : ∀ i, Fin (n i) → R i // IsIdempotentElem a} = 2 ^ (∑ i, n i) := by
  classical
  rw [Nat.card_congr (idempotentPiEquiv R hR n).symm, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp [Fintype.card_finset, Finset.prod_pow_eq_pow_sum]

/-- `Fintype.card` version of `card_idempotents_pi`. -/
theorem fintypeCard_idempotents_pi {ι : Type*} [Fintype ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i)) (n : ι → ℕ)
    [Fintype {a : ∀ i, Fin (n i) → R i // IsIdempotentElem a}] :
    Fintype.card {a : ∀ i, Fin (n i) → R i // IsIdempotentElem a} = 2 ^ (∑ i, n i) := by
  rw [Fintype.card_eq_nat_card, card_idempotents_pi R hR n]

end Decomposition

section EOne

/-- The left-fixed subset `E₁(a) = {x ∈ A | a * x = x}` of an element `a` in a multiplicative
structure. -/
def EOne {A : Type*} [Mul A] (a : A) : Set A :=
  {x | a * x = x}

/-- Definitional unfolding of `EOne`. -/
theorem EOne_def {A : Type*} [Mul A] (a : A) :
    EOne a = {x | a * x = x} := rfl

@[simp, grind =] theorem mem_EOne_iff {A : Type*} [Mul A] {a x : A} :
    x ∈ EOne a ↔ a * x = x := Iff.rfl

section AlgebraicInstances

variable {A : Type*}

/-- Zero element `0` of `↥(EOne a)`. -/
@[instance_reducible]
def EOne.instZero [MulZeroClass A] (a : A) : Zero ↥(EOne a) :=
  ⟨⟨0, by rw [mem_EOne_iff, mul_zero]⟩⟩
attribute [instance] EOne.instZero

/-- Addition on `↥(EOne a)` inherited from `A`. -/
@[instance_reducible]
def EOne.instAdd [NonUnitalNonAssocSemiring A] (a : A) : Add ↥(EOne a) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, by
    have hx : a * x.1 = x.1 := x.2
    have hy : a * y.1 = y.1 := y.2
    rw [mem_EOne_iff, mul_add, hx, hy]⟩⟩
attribute [instance] EOne.instAdd

/-- Negation on `↥(EOne a)` inherited from `A`. -/
@[instance_reducible]
def EOne.instNeg [NonUnitalNonAssocRing A] (a : A) : Neg ↥(EOne a) :=
  ⟨fun x ↦ ⟨-x.1, by have hx : a * x.1 = x.1 := x.2; rw [mem_EOne_iff, mul_neg, hx]⟩⟩
attribute [instance] EOne.instNeg

/-- Subtraction on `↥(EOne a)` inherited from `A`. -/
@[instance_reducible]
def EOne.instSub [NonUnitalNonAssocRing A] (a : A) : Sub ↥(EOne a) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, by
    have hx : a * x.1 = x.1 := x.2
    have hy : a * y.1 = y.1 := y.2
    rw [mem_EOne_iff, mul_sub, hx, hy]⟩⟩
attribute [instance] EOne.instSub

/-- Natural-number scalar multiplication on `↥(EOne a)`. -/
@[instance_reducible]
def EOne.instNSMul [NonUnitalNonAssocSemiring A] (a : A) : SMul ℕ ↥(EOne a) :=
  ⟨fun n x ↦ ⟨n • x.1, by
    have hx : a * x.1 = x.1 := x.2
    induction n with
    | zero => simp [mem_EOne_iff]
    | succ n ih => rw [succ_nsmul, mem_EOne_iff, mul_add, mem_EOne_iff.mp ih, hx]⟩⟩
attribute [instance] EOne.instNSMul

/-- Integer scalar multiplication on `↥(EOne a)`. -/
@[instance_reducible]
def EOne.instZSMul [NonUnitalNonAssocRing A] (a : A) : SMul ℤ ↥(EOne a) :=
  ⟨fun z x ↦ ⟨z • x.1, by
    cases z with
    | ofNat n =>
      have hpos : a * (n • x.1) = n • x.1 := ((EOne.instNSMul a).smul n x).2
      rw [mem_EOne_iff, Int.ofNat_eq_natCast, natCast_zsmul]; exact hpos
    | negSucc n =>
      have hpos : a * ((n + 1) • x.1) = (n + 1) • x.1 := ((EOne.instNSMul a).smul (n + 1) x).2
      rw [mem_EOne_iff, negSucc_zsmul, mul_neg]; exact congrArg (-·) hpos⟩⟩
attribute [instance] EOne.instZSMul

/-- Additive commutative group structure on `↥(EOne a)`. -/
@[instance_reducible]
def EOne.instAddCommGroup [Ring A] (a : A) : AddCommGroup ↥(EOne a) where
  add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (zero_add x.1)
  add_zero x := Subtype.ext (add_zero x.1)
  nsmul := (· • ·)
  nsmul_zero x := Subtype.ext (zero_nsmul x.1)
  nsmul_succ n x := Subtype.ext (succ_nsmul x.1 n)
  zsmul := (· • ·)
  zsmul_zero' x := Subtype.ext (zero_zsmul x.1)
  zsmul_succ' n x := Subtype.ext (by
    change ((n.succ : ℤ) • x.1) = (n : ℤ) • x.1 + x.1
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := Subtype.ext (by
    change Int.negSucc n • x.1 = -((n.succ : ℤ) • x.1)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.1)
  sub_eq_add_neg x y := Subtype.ext (sub_eq_add_neg x.1 y.1)
  add_comm x y := Subtype.ext (add_comm x.1 y.1)
attribute [instance] EOne.instAddCommGroup

@[simp] theorem EOne.coe_zero [Ring A] (a : A) : ((0 : ↥(EOne a)) : A) = 0 := rfl
@[simp] theorem EOne.coe_add [Ring A] (a : A) (x y : ↥(EOne a)) :
    ((x + y : ↥(EOne a)) : A) = x.1 + y.1 := rfl
@[simp] theorem EOne.coe_neg [Ring A] (a : A) (x : ↥(EOne a)) :
    ((-x : ↥(EOne a)) : A) = -x.1 := rfl
@[simp] theorem EOne.coe_sub [Ring A] (a : A) (x y : ↥(EOne a)) :
    ((x - y : ↥(EOne a)) : A) = x.1 - y.1 := rfl
@[simp] theorem EOne.coe_nsmul [Ring A] (a : A) (n : ℕ) (x : ↥(EOne a)) :
    ((n • x : ↥(EOne a)) : A) = n • x.1 := rfl
@[simp] theorem EOne.coe_zsmul [Ring A] (a : A) (z : ℤ) (x : ↥(EOne a)) :
    ((z • x : ↥(EOne a)) : A) = z • x.1 := rfl

/-- Multiplication on `↥(EOne a)` inherited from `A`. -/
@[instance_reducible]
def EOne.instMul [Semigroup A] (a : A) : Mul ↥(EOne a) :=
  ⟨fun x y ↦ ⟨x.1 * y.1, by have hx : a * x.1 = x.1 := x.2; rw [mem_EOne_iff, ← mul_assoc, hx]⟩⟩
attribute [instance] EOne.instMul

@[simp] theorem EOne.coe_mul [Semigroup A] (a : A) (x y : ↥(EOne a)) :
    ((x * y : ↥(EOne a)) : A) = x.1 * y.1 := rfl

/-- Scalar action of `K` on `↥(EOne a)` inherited from `A`. -/
@[instance_reducible]
def EOne.instSMul {K : Type*} [CommSemiring K] [Ring A] [Algebra K A] (a : A) :
    SMul K ↥(EOne a) :=
  ⟨fun k x ↦ ⟨k • x.1, by have hx : a * x.1 = x.1 := x.2; rw [mem_EOne_iff, mul_smul_comm, hx]⟩⟩
attribute [instance] EOne.instSMul

/-- `K`-module structure on `↥(EOne a)` inherited from `A`. -/
@[instance_reducible]
def EOne.instModule {K : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (a : A) : Module K ↥(EOne a) where
  smul := (· • ·)
  one_smul x := Subtype.ext (one_smul K x.1)
  mul_smul k₁ k₂ x := Subtype.ext (mul_smul k₁ k₂ x.1)
  smul_zero k := Subtype.ext (smul_zero k)
  smul_add k x y := Subtype.ext (smul_add k x.1 y.1)
  add_smul k₁ k₂ x := Subtype.ext (add_smul k₁ k₂ x.1)
  zero_smul x := Subtype.ext (zero_smul K x.1)
attribute [instance 50] EOne.instModule

@[simp] theorem EOne.coe_smul {K : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (a : A) (k : K) (x : ↥(EOne a)) : ((k • x : ↥(EOne a)) : A) = k • x.1 := rfl

/-- For a central idempotent `a` in a ring `A`, `↥(EOne a)` is a unital ring with multiplicative
identity `⟨a, ha⟩`. -/
@[instance_reducible]
def EOne.ring [Ring A] {a : A} (ha : IsIdempotentElem a) (hc : ∀ x : A, a * x = x * a) :
    Ring ↥(EOne a) where
  toAddCommGroup := EOne.instAddCommGroup a
  toMul := EOne.instMul a
  one := ⟨a, ha⟩
  natCast n := ⟨n • a, ((EOne.instNSMul a).smul n ⟨a, ha⟩).2⟩
  intCast z := ⟨z • a, ((EOne.instZSMul a).smul z ⟨a, ha⟩).2⟩
  npow := @npowRec ↥(EOne a) ⟨⟨a, ha⟩⟩ (EOne.instMul a)
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext x.2
  mul_one x := Subtype.ext (by change x.1 * a = x.1; rw [← hc x.1, x.2])
  left_distrib x y z := Subtype.ext (mul_add x.1 y.1 z.1)
  right_distrib x y z := Subtype.ext (add_mul x.1 y.1 z.1)
  zero_mul x := Subtype.ext (zero_mul x.1)
  mul_zero x := Subtype.ext (mul_zero x.1)
  natCast_zero := Subtype.ext (zero_nsmul a)
  natCast_succ n := Subtype.ext (succ_nsmul a n)
  intCast_ofNat n := Subtype.ext (natCast_zsmul a n)
  intCast_negSucc n := Subtype.ext (by
    change Int.negSucc n • a = -((n + 1 : ℕ) • a)
    rw [negSucc_zsmul])

/-- For a central idempotent `a` in a `K`-algebra `A`, `↥(EOne a)` is a `K`-algebra. -/
@[instance_reducible]
def EOne.algebra {K : Type*} [CommSemiring K] [Ring A] [Algebra K A] {a : A}
    (ha : IsIdempotentElem a) (hc : ∀ x : A, a * x = x * a) :
    let _ : Ring ↥(EOne a) := EOne.ring ha hc
    Algebra K ↥(EOne a) :=
  let _ : Ring ↥(EOne a) := EOne.ring ha hc
  { toSMul := (EOne.instModule a).toSMul
    algebraMap :=
      { toFun := fun k ↦ ⟨k • a, ((EOne.instSMul a).smul k ⟨a, ha⟩).2⟩
        map_one' := Subtype.ext (one_smul K a)
        map_mul' := fun k₁ k₂ ↦ Subtype.ext (by
          change (k₁ * k₂) • a = (k₁ • a) * (k₂ • a)
          rw [smul_mul_smul_comm, ha.eq])
        map_zero' := Subtype.ext (zero_smul K a)
        map_add' := fun k₁ k₂ ↦ Subtype.ext (add_smul k₁ k₂ a) }
    commutes' := fun k x ↦ Subtype.ext (by
      change (k • a) * x.1 = x.1 * (k • a)
      rw [smul_mul_assoc, mul_smul_comm, hc x.1])
    smul_def' := fun k x ↦ Subtype.ext (by
      change k • x.1 = (k • a) * x.1
      rw [smul_mul_assoc, x.2]) }

/-- Any idempotent `a` of a finite product of two-idempotent rings gives `↥(EOne a)` a unital
ring structure with identity `⟨a, ha⟩`. -/
@[instance_reducible]
def EOne.ringOfPi {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i)) {n : ι → ℕ}
    {a : ∀ i, Fin (n i) → R i} (ha : IsIdempotentElem a) :
    Ring ↥(EOne a) :=
  EOne.ring ha (isIdempotentElem_pi_comm R hR ha)

/-- Any idempotent `a` of a finite product of two-idempotent `K`-algebras gives `↥(EOne a)` a
`K`-algebra structure. -/
@[instance_reducible]
def EOne.algebraOfPi {K ι : Type*} [CommSemiring K]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i)) {n : ι → ℕ}
    {a : ∀ i, Fin (n i) → R i} (ha : IsIdempotentElem a) :
    let _ : Ring ↥(EOne a) := EOne.ringOfPi R hR ha
    Algebra K ↥(EOne a) :=
  EOne.algebra ha (isIdempotentElem_pi_comm R hR ha)

end AlgebraicInstances

section BasisInstances

variable {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, Ring (R i)]

/-- Unital ring structure on `↥(EOne (unitBasis R n i j))`. -/
instance EOne.instRingUnitBasis (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    Ring ↥(EOne (unitBasis R n i j)) :=
  EOne.ring (isIdempotentElem_unitBasis R n i j) (unitBasis_mul_comm R n i j)

@[simp] theorem EOne.coe_one_unitBasis (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    ((1 : ↥(EOne (unitBasis R n i j))) : ∀ k, Fin (n k) → R k) = unitBasis R n i j := rfl

/-- `K`-algebra structure on `↥(EOne (unitBasis R n i j))`. -/
instance EOne.instAlgebraUnitBasis {K : Type*} [CommSemiring K] [∀ i, Algebra K (R i)]
    (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    Algebra K ↥(EOne (unitBasis R n i j)) :=
  EOne.algebra (isIdempotentElem_unitBasis R n i j) (unitBasis_mul_comm R n i j)

@[simp] theorem EOne.coe_algebraMap_unitBasis {K : Type*} [CommSemiring K] [∀ i, Algebra K (R i)]
    (n : ι → ℕ) (i : ι) (j : Fin (n i)) (k : K) :
    ((algebraMap K ↥(EOne (unitBasis R n i j)) k : ↥(EOne (unitBasis R n i j))) :
      ∀ r, Fin (n r) → R r) = k • unitBasis R n i j := rfl

/-- Unital ring structure on `↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j))`. -/
instance EOne.instRingSumUnitBasis [Fintype ι] (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i))) :
    Ring ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) :=
  EOne.ring (isIdempotentElem_sum_unitBasis R n X) (sum_unitBasis_mul_comm R n X)

@[simp] theorem EOne.coe_one_sum_unitBasis [Fintype ι] (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i))) :
    ((1 : ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j))) : ∀ k, Fin (n k) → R k) =
      ∑ i, ∑ j ∈ X i, unitBasis R n i j := rfl

/-- `K`-algebra structure on `↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j))`. -/
instance EOne.instAlgebraSumUnitBasis {K : Type*} [CommSemiring K] [Fintype ι]
    [∀ i, Algebra K (R i)] (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i))) :
    Algebra K ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) :=
  EOne.algebra (isIdempotentElem_sum_unitBasis R n X) (sum_unitBasis_mul_comm R n X)

@[simp] theorem EOne.coe_algebraMap_sum_unitBasis {K : Type*} [CommSemiring K] [Fintype ι]
    [∀ i, Algebra K (R i)] (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i))) (k : K) :
    ((algebraMap K ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) k :
      ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j))) : ∀ r, Fin (n r) → R r) =
      k • (∑ i, ∑ j ∈ X i, unitBasis R n i j) := rfl

end BasisInstances

section PropE1

variable {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, Ring (R i)]

/-- `E₁(1_{i,j})` equals the range of the canonical embedding of `R i` into the `(i, j)`-th
coordinate of `∀ k, Fin (n k) → R k`. -/
theorem EOne_unitBasis_eq_range (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    EOne (unitBasis R n i j) =
      Set.range (fun r : R i ↦ Pi.single i (Pi.single j r)) := by
  ext x; simp only [mem_EOne_iff, Set.mem_range]
  constructor
  · intro hx
    refine ⟨x i j, ?_⟩
    ext k l
    by_cases hk : k = i
    · subst hk
      by_cases hl : l = j
      · subst hl; simp
      · have h0 := congrArg (fun f : ∀ r, Fin (n r) → R r ↦ f k l) hx
        simp [hl] at h0; simp [hl, h0]
    · have h0 := congrArg (fun f : ∀ r, Fin (n r) → R r ↦ f k l) hx
      simp [hk] at h0; simp [hk, h0]
  · rintro ⟨r, rfl⟩; ext k l
    by_cases hk : k = i
    · subst hk; by_cases hl : l = j <;> simp [hl]
    · simp [hk]

/-- Canonical ring isomorphism `↥(EOne (unitBasis R n i j)) ≃+* R i`. -/
def EOneUnitBasisRingEquiv (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    ↥(EOne (unitBasis R n i j)) ≃+* R i where
  toFun x := x.1 i j
  invFun r := ⟨Pi.single i (Pi.single j r), by rw [EOne_unitBasis_eq_range]; exact ⟨r, rfl⟩⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨r, hr⟩ := (EOne_unitBasis_eq_range R n i j ▸ x.2 :
      x.1 ∈ Set.range (fun r : R i ↦ Pi.single i (Pi.single j r)))
    dsimp only at hr
    have h1 : x.1 i j = r := by rw [← hr]; simp
    change Pi.single i (Pi.single j (x.1 i j)) = x.1
    rw [h1, hr]
  right_inv r := by simp
  map_mul' x y := rfl
  map_add' x y := rfl

@[simp] theorem EOneUnitBasisRingEquiv_apply (n : ι → ℕ) (i : ι) (j : Fin (n i))
    (x : ↥(EOne (unitBasis R n i j))) :
    EOneUnitBasisRingEquiv R n i j x = x.1 i j := rfl

@[simp] theorem EOneUnitBasisRingEquiv_symm_apply (n : ι → ℕ) (i : ι) (j : Fin (n i)) (r : R i) :
    (EOneUnitBasisRingEquiv R n i j).symm r =
      ⟨Pi.single i (Pi.single j r), (EOne_unitBasis_eq_range R n i j).symm ▸ ⟨r, rfl⟩⟩ := rfl

/-- Canonical `K`-algebra isomorphism `↥(EOne (unitBasis R n i j)) ≃ₐ[K] R i`. -/
def EOneUnitBasisAlgEquiv (K : Type*) [CommSemiring K] [∀ i, Algebra K (R i)]
    (n : ι → ℕ) (i : ι) (j : Fin (n i)) :
    ↥(EOne (unitBasis R n i j)) ≃ₐ[K] R i :=
  { EOneUnitBasisRingEquiv R n i j with
    commutes' := fun k ↦ by
      change (k • unitBasis R n i j) i j = algebraMap K (R i) k
      simp [Algebra.smul_def] }

@[simp] theorem EOneUnitBasisAlgEquiv_apply (K : Type*) [CommSemiring K] [∀ i, Algebra K (R i)]
    (n : ι → ℕ) (i : ι) (j : Fin (n i)) (x : ↥(EOne (unitBasis R n i j))) :
    EOneUnitBasisAlgEquiv R K n i j x = x.1 i j := rfl

@[simp] theorem EOneUnitBasisAlgEquiv_symm_apply (K : Type*) [CommSemiring K] [∀ i, Algebra K (R i)]
    (n : ι → ℕ) (i : ι) (j : Fin (n i)) (r : R i) :
    (EOneUnitBasisAlgEquiv R K n i j).symm r =
      ⟨Pi.single i (Pi.single j r), (EOne_unitBasis_eq_range R n i j).symm ▸ ⟨r, rfl⟩⟩ := rfl

section SumE1

variable [Fintype ι]

/-- Membership characterization of `E₁(∑ i, ∑ j ∈ X i, unitBasis R n i j)`. -/
theorem EOne_sum_unitBasis_eq (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i))) :
    EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j) =
      {x | ∀ i j, j ∉ X i → x i j = 0} := by
  ext x; simp only [mem_EOne_iff, Set.mem_ofPred_eq]
  constructor
  · intro hx i j hj
    have hij := congrArg (fun f : ∀ k, Fin (n k) → R k ↦ f i j) hx
    rw [Pi.mul_apply, Pi.mul_apply, sum_unitBasis_apply] at hij
    simp only [hj, ↓reduceIte, zero_mul] at hij
    exact hij.symm
  · intro hx; ext k l; simp only [Pi.mul_apply, sum_unitBasis_apply]
    split_ifs with hl
    · simp
    · rw [hx k l hl, zero_mul]

/-- Canonical ring isomorphism
`↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) ≃+* (∀ i, X i → R i)`. -/
def EOneSumUnitBasisRingEquiv (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i))) :
    ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) ≃+* (∀ i, X i → R i) where
  toFun x i j := x.1 i j.1
  invFun y := ⟨fun i j ↦ if h : j ∈ X i then y i ⟨j, h⟩ else 0, by
    rw [EOne_sum_unitBasis_eq]; intro i j hj; simp [hj]⟩
  left_inv x := Subtype.ext <| by
    have hx : ∀ i j, j ∉ X i → x.1 i j = 0 := by simpa [EOne_sum_unitBasis_eq] using x.2
    ext i j; dsimp only; split_ifs with h
    · rfl
    · exact (hx i j h).symm
  right_inv y := by funext i j; simp [j.2]
  map_mul' x y := rfl
  map_add' x y := rfl

@[simp] theorem EOneSumUnitBasisRingEquiv_apply (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i)))
    (x : ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j))) (i : ι) (j : X i) :
    EOneSumUnitBasisRingEquiv R n X x i j = x.1 i j.1 := rfl

@[simp] theorem EOneSumUnitBasisRingEquiv_symm_apply (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i)))
    (y : ∀ i, X i → R i) (i : ι) (j : Fin (n i)) :
    ((EOneSumUnitBasisRingEquiv R n X).symm y).1 i j =
      if h : j ∈ X i then y i ⟨j, h⟩ else 0 := rfl

/-- Canonical `K`-algebra isomorphism
`↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) ≃ₐ[K] (∀ i, X i → R i)`. -/
def EOneSumUnitBasisAlgEquiv (K : Type*) [CommSemiring K] [∀ i, Algebra K (R i)]
    (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i))) :
    ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) ≃ₐ[K] (∀ i, X i → R i) :=
  { EOneSumUnitBasisRingEquiv R n X with
    commutes' := fun k ↦ by
      funext i j
      change (k • ∑ r, ∑ l ∈ X r, unitBasis R n r l) i j.1 = algebraMap K (R i) k
      rw [Pi.smul_apply, Pi.smul_apply, sum_unitBasis_apply]
      simp [j.2, Algebra.smul_def] }

@[simp] theorem EOneSumUnitBasisAlgEquiv_apply (K : Type*) [CommSemiring K] [∀ i, Algebra K (R i)]
    (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i)))
    (x : ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j))) (i : ι) (j : X i) :
    EOneSumUnitBasisAlgEquiv R K n X x i j = x.1 i j.1 := rfl

/-- Canonical ring isomorphism
`↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) ≃+* (∀ i, Fin (X i).card → R i)`. -/
noncomputable def EOneSumUnitBasisFinRingEquiv (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i))) :
    ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) ≃+* (∀ i, Fin (X i).card → R i) :=
  (EOneSumUnitBasisRingEquiv R n X).trans
    (RingEquiv.piCongrRight fun i ↦
      RingEquiv.piCongrLeft (fun _ ↦ R i) (X i).equivFin)

/-- Canonical `K`-algebra isomorphism
`↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) ≃ₐ[K] (∀ i, Fin (X i).card → R i)`. -/
noncomputable def EOneSumUnitBasisFinAlgEquiv (K : Type*) [CommSemiring K]
    [∀ i, Algebra K (R i)] (n : ι → ℕ) (X : ∀ i, Finset (Fin (n i))) :
    ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) ≃ₐ[K] (∀ i, Fin (X i).card → R i) :=
  (EOneSumUnitBasisAlgEquiv R K n X).trans
    (AlgEquiv.piCongrRight fun i ↦
      AlgEquiv.piCongrLeft K (fun _ ↦ R i) (X i).equivFin)

end SumE1

end PropE1

end EOne

section PropIdem

private theorem sum_card_eq_one_of_pow_two_eq {ι : Type*} [Fintype ι]
    (c : ι → ℕ) (h : (2 : ℕ) ^ (∑ i, c i) = 2) :
    ∑ i, c i = 1 := by
  have h1 : (2 : ℕ) ^ (∑ i, c i) = 2 ^ 1 := by simpa using h
  exact Nat.pow_right_injective (by norm_num) h1

private theorem eq_unitBasis_of_sum_card_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] {n : ι → ℕ} (X : ∀ i, Finset (Fin (n i)))
    (hsum : ∑ i, (X i).card = 1) :
    ∃ (r : ι) (k : Fin (n r)),
      (∑ i, ∑ j ∈ X i, unitBasis R n i j) = unitBasis R n r k := by
  have hne0 : ∑ i, (X i).card ≠ 0 := by omega
  obtain ⟨r, -, hr0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  have hsplit : (X r).card + ∑ s ∈ Finset.univ.erase r, (X s).card = 1 :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ (X i).card) (Finset.mem_univ r)).trans hsum
  have hr1 : (X r).card = 1 := by omega
  have hrest0 : ∑ s ∈ Finset.univ.erase r, (X s).card = 0 := by omega
  have hrother : ∀ s, s ≠ r → (X s).card = 0 := fun s hs ↦
    Finset.sum_eq_zero_iff.mp hrest0 s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hr1
  refine ⟨r, k, ?_⟩
  rw [Finset.sum_eq_single r (fun s _ hs ↦ ?_) (by simp)]
  · simp [hk]
  · rw [Finset.card_eq_zero.mp (hrother s hs)]
    simp

private theorem card_idempotents_eq_of_addEquiv_mul {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+ B) (hmul : ∀ x y : A, e (x * y) = e x * e y) :
    Nat.card {x : A // IsIdempotentElem x} = Nat.card {y : B // IsIdempotentElem y} := by
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, by rw [IsIdempotentElem, ← hmul, x.2.eq]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        apply e.injective
        rw [hmul, e.apply_symm_apply, y.2.eq]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

/-- An idempotent `a` of `∀ i, Fin (n i) → R i` has `E₁(a)` additively and multiplicatively
isomorphic to `E₁(1_{i,j})` if and only if `a = 1_{i,k}` for some `k`. -/
theorem exists_addEquiv_mul_EOne_unitBasis_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    {n : ι → ℕ} {a : ∀ i, Fin (n i) → R i} (ha : IsIdempotentElem a)
    (i : ι) (j : Fin (n i)) :
    (∃ e : ↥(EOne a) ≃+ ↥(EOne (unitBasis R n i j)),
      ∀ x y, e (x * y) = e x * e y) ↔
      ∃ k : Fin (n i), a = unitBasis R n i k := by
  let _ := Fintype.ofFinite ι
  constructor
  · rintro ⟨e, hmul⟩
    obtain ⟨X, rfl⟩ := (isIdempotentElem_pi_iff R hR a).mp ha
    let f₁ := EOneSumUnitBasisFinRingEquiv R n X
    let f₂ := EOneUnitBasisRingEquiv R n i j
    let g : (∀ r, Fin (X r).card → R r) ≃+ R i :=
      f₁.symm.toAddEquiv.trans (e.trans f₂.toAddEquiv)
    have hgmul : ∀ x y : (∀ r, Fin (X r).card → R r), g (x * y) = g x * g y := fun x y ↦ by
      change f₂ (e (f₁.symm (x * y))) = f₂ (e (f₁.symm x)) * f₂ (e (f₁.symm y))
      rw [map_mul, hmul, map_mul]
    have hcard := card_idempotents_eq_of_addEquiv_mul g hgmul
    rw [card_idempotents_pi R hR (fun r ↦ (X r).card),
      card_idempotents_of_isTwoIdempotentRing (hR i)] at hcard
    have hsum : ∑ r, (X r).card = 1 := sum_card_eq_one_of_pow_two_eq _ hcard
    obtain ⟨r, k, hrk⟩ := eq_unitBasis_of_sum_card_eq_one R X hsum
    let isoEq : ↥(EOne (unitBasis R n r k)) ≃+ ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) :=
      { toFun := fun x ↦ ⟨x.1, by rw [mem_EOne_iff, hrk]; exact x.2⟩
        invFun := fun y ↦ ⟨y.1, by rw [mem_EOne_iff, ← hrk]; exact y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    let φ : R r ≃+ R i :=
      (EOneUnitBasisRingEquiv R n r k).symm.toAddEquiv.trans
        (isoEq.trans (e.trans (EOneUnitBasisRingEquiv R n i j).toAddEquiv))
    have hφmul : ∀ x y : R r, φ (x * y) = φ x * φ y := fun x y ↦ by
      change (EOneUnitBasisRingEquiv R n i j)
        (e (isoEq ((EOneUnitBasisRingEquiv R n r k).symm (x * y)))) =
        (EOneUnitBasisRingEquiv R n i j)
          (e (isoEq ((EOneUnitBasisRingEquiv R n r k).symm x))) *
        (EOneUnitBasisRingEquiv R n i j)
          (e (isoEq ((EOneUnitBasisRingEquiv R n r k).symm y)))
      rw [map_mul, show isoEq (_ * _) = isoEq _ * isoEq _ from rfl, hmul, map_mul]
    let eqv : R r ≃+* R i := ringEquivOfAddEquivMul φ hφmul
    by_cases hri : r = i
    · subst hri; exact ⟨k, hrk⟩
    · exact False.elim ((hpair hri).false eqv)
  · rintro ⟨k, rfl⟩
    let eqv : ↥(EOne (unitBasis R n i k)) ≃+* ↥(EOne (unitBasis R n i j)) :=
      (EOneUnitBasisRingEquiv R n i k).trans (EOneUnitBasisRingEquiv R n i j).symm
    exact ⟨eqv.toAddEquiv, fun x y ↦ map_mul eqv x y⟩

/-- `K`-algebra version of `exists_addEquiv_mul_EOne_unitBasis_iff`: an idempotent `a` has
`E₁(a)` `K`-linearly and multiplicatively isomorphic to `E₁(1_{i,j})` if and only if
`a = 1_{i,k}` for some `k`. -/
theorem exists_linearEquiv_mul_EOne_unitBasis_iff {K ι : Type*} [CommSemiring K]
    [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    {n : ι → ℕ} {a : ∀ i, Fin (n i) → R i} (ha : IsIdempotentElem a)
    (i : ι) (j : Fin (n i)) :
    (∃ e : ↥(EOne a) ≃ₗ[K] ↥(EOne (unitBasis R n i j)),
      ∀ x y, e (x * y) = e x * e y) ↔
      ∃ k : Fin (n i), a = unitBasis R n i k := by
  let _ := Fintype.ofFinite ι
  constructor
  · rintro ⟨e, hmul⟩
    obtain ⟨X, rfl⟩ := (isIdempotentElem_pi_iff R hR a).mp ha
    let f₁ := EOneSumUnitBasisFinAlgEquiv R K n X
    let f₂ := EOneUnitBasisAlgEquiv R K n i j
    let g : (∀ r, Fin (X r).card → R r) ≃+ R i :=
      f₁.symm.toAddEquiv.trans (e.toAddEquiv.trans f₂.toAddEquiv)
    have hgmul : ∀ x y : (∀ r, Fin (X r).card → R r), g (x * y) = g x * g y := fun x y ↦ by
      change f₂ (e (f₁.symm (x * y))) = f₂ (e (f₁.symm x)) * f₂ (e (f₁.symm y))
      rw [map_mul, hmul, map_mul]
    have hcard := card_idempotents_eq_of_addEquiv_mul g hgmul
    rw [card_idempotents_pi R hR (fun r ↦ (X r).card),
      card_idempotents_of_isTwoIdempotentRing (hR i)] at hcard
    have hsum : ∑ r, (X r).card = 1 := sum_card_eq_one_of_pow_two_eq _ hcard
    obtain ⟨r, k, hrk⟩ := eq_unitBasis_of_sum_card_eq_one R X hsum
    let isoEq : ↥(EOne (unitBasis R n r k)) ≃ₗ[K] ↥(EOne (∑ i, ∑ j ∈ X i, unitBasis R n i j)) :=
      { toFun := fun x ↦ ⟨x.1, by rw [mem_EOne_iff, hrk]; exact x.2⟩
        invFun := fun y ↦ ⟨y.1, by rw [mem_EOne_iff, ← hrk]; exact y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let φ : R r ≃ₗ[K] R i :=
      (EOneUnitBasisAlgEquiv R K n r k).symm.toLinearEquiv.trans
        (isoEq.trans (e.trans (EOneUnitBasisAlgEquiv R K n i j).toLinearEquiv))
    have hφmul : ∀ x y : R r, φ (x * y) = φ x * φ y := fun x y ↦ by
      change (EOneUnitBasisAlgEquiv R K n i j)
        (e (isoEq ((EOneUnitBasisAlgEquiv R K n r k).symm (x * y)))) =
        (EOneUnitBasisAlgEquiv R K n i j)
          (e (isoEq ((EOneUnitBasisAlgEquiv R K n r k).symm x))) *
        (EOneUnitBasisAlgEquiv R K n i j)
          (e (isoEq ((EOneUnitBasisAlgEquiv R K n r k).symm y)))
      rw [map_mul, show isoEq (_ * _) = isoEq _ * isoEq _ from rfl, hmul, map_mul]
    let _ := (hR r).1
    let eqv : R r ≃ₐ[K] R i := algEquivOfLinearEquivMul (hR i) φ hφmul
    by_cases hri : r = i
    · subst hri; exact ⟨k, hrk⟩
    · exact False.elim ((hpair hri).false eqv)
  · rintro ⟨k, rfl⟩
    let eqv : ↥(EOne (unitBasis R n i k)) ≃ₐ[K] ↥(EOne (unitBasis R n i j)) :=
      (EOneUnitBasisAlgEquiv R K n i k).trans (EOneUnitBasisAlgEquiv R K n i j).symm
    exact ⟨eqv.toLinearEquiv, fun x y ↦ map_mul eqv x y⟩

end PropIdem

section PropIso

private def EOneCongrOfRingEquiv {A B : Type*} [Ring A] [Ring B]
    (f : A ≃+* B) {a : A} {b : B} (hab : f a = b) :
    ↥(EOne a) ≃+ ↥(EOne b) where
  toFun x := ⟨f x.1, by rw [mem_EOne_iff, ← hab, ← map_mul, x.2]⟩
  invFun y := ⟨f.symm y.1, by
    rw [mem_EOne_iff]
    apply f.injective
    rw [map_mul, f.apply_symm_apply, hab]
    exact y.2⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add f x.1 y.1)

private theorem EOneCongrOfRingEquiv_mul {A B : Type*} [Ring A] [Ring B]
    (f : A ≃+* B) {a : A} {b : B} (hab : f a = b) (x y : ↥(EOne a)) :
    EOneCongrOfRingEquiv f hab (x * y) =
      EOneCongrOfRingEquiv f hab x * EOneCongrOfRingEquiv f hab y :=
  Subtype.ext (map_mul f x.1 y.1)

private def EOneCongrOfAlgEquiv {K A B : Type*} [CommSemiring K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (f : A ≃ₐ[K] B) {a : A} {b : B} (hab : f a = b) :
    ↥(EOne a) ≃ₗ[K] ↥(EOne b) :=
  { EOneCongrOfRingEquiv f.toRingEquiv hab with
    map_smul' := fun k x ↦ Subtype.ext (map_smul f k x.1) }

private theorem ringEquiv_maps_unitBasis {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Finite κ] [DecidableEq κ]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (S : κ → Type*) [∀ j, Ring (S j)] (hS : ∀ j, IsTwoIdempotentRing (S j))
    {n : ι → ℕ} {n' : κ → ℕ}
    (f : (∀ i, Fin (n i) → R i) ≃+* (∀ j, Fin (n' j) → S j))
    (i : ι) (l : Fin (n i)) :
    ∃ (j : κ) (t : Fin (n' j)),
      f (unitBasis R n i l) = unitBasis S n' j t ∧ Nonempty (R i ≃+* S j) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have hfid : IsIdempotentElem (f (unitBasis R n i l)) :=
    (isIdempotentElem_unitBasis R n i l).map f.toRingHom
  obtain ⟨Y, hY⟩ := (isIdempotentElem_pi_iff S hS _).mp hfid
  let e : R i ≃+ (∀ j, Fin (Y j).card → S j) :=
    (EOneUnitBasisRingEquiv R n i l).symm.toAddEquiv.trans
      ((EOneCongrOfRingEquiv f hY).trans (EOneSumUnitBasisFinRingEquiv S n' Y).toAddEquiv)
  have hemul : ∀ x y : R i, e (x * y) = e x * e y := fun x y ↦ by
    change (EOneSumUnitBasisFinRingEquiv S n' Y)
      (EOneCongrOfRingEquiv f hY ((EOneUnitBasisRingEquiv R n i l).symm (x * y))) =
      (EOneSumUnitBasisFinRingEquiv S n' Y)
        (EOneCongrOfRingEquiv f hY ((EOneUnitBasisRingEquiv R n i l).symm x)) *
      (EOneSumUnitBasisFinRingEquiv S n' Y)
        (EOneCongrOfRingEquiv f hY ((EOneUnitBasisRingEquiv R n i l).symm y))
    rw [map_mul, EOneCongrOfRingEquiv_mul, map_mul]
  have hcard := card_idempotents_eq_of_addEquiv_mul e hemul
  rw [card_idempotents_of_isTwoIdempotentRing (hR i),
    card_idempotents_pi S hS (fun j ↦ (Y j).card)] at hcard
  obtain ⟨j, t, hjt⟩ :=
    eq_unitBasis_of_sum_card_eq_one S Y (sum_card_eq_one_of_pow_two_eq _ hcard.symm)
  have hfb : f (unitBasis R n i l) = unitBasis S n' j t := hY.trans hjt
  let φ : R i ≃+ S j :=
    (EOneUnitBasisRingEquiv R n i l).symm.toAddEquiv.trans
      ((EOneCongrOfRingEquiv f hfb).trans (EOneUnitBasisRingEquiv S n' j t).toAddEquiv)
  have hφmul : ∀ x y : R i, φ (x * y) = φ x * φ y := fun x y ↦ by
    change (EOneUnitBasisRingEquiv S n' j t)
      (EOneCongrOfRingEquiv f hfb ((EOneUnitBasisRingEquiv R n i l).symm (x * y))) =
      (EOneUnitBasisRingEquiv S n' j t)
        (EOneCongrOfRingEquiv f hfb ((EOneUnitBasisRingEquiv R n i l).symm x)) *
      (EOneUnitBasisRingEquiv S n' j t)
        (EOneCongrOfRingEquiv f hfb ((EOneUnitBasisRingEquiv R n i l).symm y))
    rw [map_mul, EOneCongrOfRingEquiv_mul, map_mul]
  exact ⟨j, t, hfb, ⟨ringEquivOfAddEquivMul φ hφmul⟩⟩

private theorem algEquiv_maps_unitBasis {K ι κ : Type*} [CommSemiring K]
    [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (S : κ → Type*) [∀ j, Ring (S j)] [∀ j, Algebra K (S j)]
    (hS : ∀ j, IsTwoIdempotentRing (S j))
    {n : ι → ℕ} {n' : κ → ℕ}
    (f : (∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ j, Fin (n' j) → S j))
    (i : ι) (l : Fin (n i)) :
    ∃ (j : κ) (t : Fin (n' j)),
      f (unitBasis R n i l) = unitBasis S n' j t ∧ Nonempty (R i ≃ₐ[K] S j) := by
  obtain ⟨j, t, hfb, _⟩ := ringEquiv_maps_unitBasis R hR S hS f.toRingEquiv i l
  let φ : R i ≃ₗ[K] S j :=
    (EOneUnitBasisAlgEquiv R K n i l).symm.toLinearEquiv.trans
      ((EOneCongrOfAlgEquiv f hfb).trans (EOneUnitBasisAlgEquiv S K n' j t).toLinearEquiv)
  have hφmul : ∀ x y : R i, φ (x * y) = φ x * φ y := fun x y ↦ by
    change (EOneUnitBasisAlgEquiv S K n' j t)
      (EOneCongrOfRingEquiv f.toRingEquiv hfb ((EOneUnitBasisAlgEquiv R K n i l).symm (x * y))) =
      (EOneUnitBasisAlgEquiv S K n' j t)
        (EOneCongrOfRingEquiv f.toRingEquiv hfb ((EOneUnitBasisAlgEquiv R K n i l).symm x)) *
      (EOneUnitBasisAlgEquiv S K n' j t)
        (EOneCongrOfRingEquiv f.toRingEquiv hfb ((EOneUnitBasisAlgEquiv R K n i l).symm y))
    rw [map_mul, EOneCongrOfRingEquiv_mul, map_mul]
  let _ := (hR i).1
  exact ⟨j, t, hfb, ⟨algEquivOfLinearEquivMul (hS j) φ hφmul⟩⟩

private noncomputable def sigmaEquivOfMaps {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, Nontrivial (R i))
    (S : κ → Type*) [∀ j, Ring (S j)] (hS : ∀ j, Nontrivial (S j))
    {n : ι → ℕ} {n' : κ → ℕ}
    (f : (∀ i, Fin (n i) → R i) ≃+ (∀ j, Fin (n' j) → S j))
    (hf : ∀ p : Σ i, Fin (n i), ∃ q : Σ j, Fin (n' j),
      f (unitBasis R n p.1 p.2) = unitBasis S n' q.1 q.2)
    (hg : ∀ q : Σ j, Fin (n' j), ∃ p : Σ i, Fin (n i),
      f.symm (unitBasis S n' q.1 q.2) = unitBasis R n p.1 p.2) :
    {τ : (Σ i, Fin (n i)) ≃ (Σ j, Fin (n' j)) //
      ∀ p, f (unitBasis R n p.1 p.2) = unitBasis S n' (τ p).1 (τ p).2} := by
  classical
  choose toQ hfb using hf
  choose toP hgb using hg
  refine ⟨{
    toFun := toQ
    invFun := toP
    left_inv := fun p ↦ unitBasis_injective R n hR <| f.injective <| by
      change f (unitBasis R n (toP (toQ p)).1 (toP (toQ p)).2) = f (unitBasis R n p.1 p.2)
      rw [← hgb (toQ p), ← hfb p, f.apply_symm_apply]
    right_inv := fun q ↦ unitBasis_injective S n' hS <| f.symm.injective <| by
      change f.symm (unitBasis S n' (toQ (toP q)).1 (toQ (toP q)).2) =
        f.symm (unitBasis S n' q.1 q.2)
      rw [← hfb (toP q), ← hgb q, f.symm_apply_apply] }, hfb⟩

private theorem card_fin_eq_of_sigmaEquiv {ι κ : Type*} {n : ι → ℕ} {n' : κ → ℕ}
    (τ : (Σ i, Fin (n i)) ≃ (Σ j, Fin (n' j))) (i : ι) (j : κ)
    (h1 : ∀ l : Fin (n i), (τ ⟨i, l⟩).1 = j)
    (h2 : ∀ t : Fin (n' j), (τ.symm ⟨j, t⟩).1 = i) :
    n' j = n i := by
  let eL : Fin (n i) ≃ {p : Σ a, Fin (n a) // p.1 = i} :=
    { toFun := fun l ↦ ⟨⟨i, l⟩, rfl⟩
      invFun := fun p ↦ p.2 ▸ p.1.2
      left_inv := fun l ↦ rfl
      right_inv := fun ⟨⟨a, l⟩, ha⟩ ↦ by subst ha; rfl }
  let eR : Fin (n' j) ≃ {q : Σ b, Fin (n' b) // q.1 = j} :=
    { toFun := fun t ↦ ⟨⟨j, t⟩, rfl⟩
      invFun := fun q ↦ q.2 ▸ q.1.2
      left_inv := fun t ↦ rfl
      right_inv := fun ⟨⟨b, t⟩, hb⟩ ↦ by subst hb; rfl }
  let eM : {p : Σ a, Fin (n a) // p.1 = i} ≃ {q : Σ b, Fin (n' b) // q.1 = j} :=
    Equiv.subtypeEquiv τ fun ⟨a, l⟩ ↦
      ⟨fun ha ↦ by subst ha; exact h1 l, fun hb ↦ by
        have h := h2 (hb ▸ (τ ⟨a, l⟩).2)
        have hq : (⟨j, hb ▸ (τ ⟨a, l⟩).2⟩ : Σ b, Fin (n' b)) = τ ⟨a, l⟩ := by
          ext
          · exact hb.symm
          · simp
        rw [hq, τ.symm_apply_apply] at h
        exact h⟩
  simpa using Fintype.card_congr (eR.trans (eM.symm.trans eL.symm))

private theorem sigmaEquiv_exists_equiv {ι κ : Type*}
    {n : ι → ℕ} (hn : ∀ i, 0 < n i) {n' : κ → ℕ} (hn' : ∀ j, 0 < n' j)
    (τ : (Σ i, Fin (n i)) ≃ (Σ j, Fin (n' j)))
    (hfst : ∀ i (l₁ l₂ : Fin (n i)), (τ ⟨i, l₁⟩).1 = (τ ⟨i, l₂⟩).1)
    (hsymmfst : ∀ j (t₁ t₂ : Fin (n' j)), (τ.symm ⟨j, t₁⟩).1 = (τ.symm ⟨j, t₂⟩).1) :
    ∃ σ : κ ≃ ι,
      (∀ j, σ j = (τ.symm ⟨j, ⟨0, hn' j⟩⟩).1) ∧
      (∀ j, n' j = n (σ j)) := by
  let σ : κ ≃ ι :=
    { toFun := fun j ↦ (τ.symm ⟨j, ⟨0, hn' j⟩⟩).1
      invFun := fun i ↦ (τ ⟨i, ⟨0, hn i⟩⟩).1
      left_inv := fun j ↦ by
        have hp := congrArg Sigma.fst (τ.apply_symm_apply ⟨j, ⟨0, hn' j⟩⟩)
        have heq := hfst (τ.symm ⟨j, ⟨0, hn' j⟩⟩).1 ⟨0, hn _⟩ (τ.symm ⟨j, ⟨0, hn' j⟩⟩).2
        exact heq.trans hp
      right_inv := fun i ↦ by
        have hq := congrArg Sigma.fst (τ.symm_apply_apply ⟨i, ⟨0, hn i⟩⟩)
        have heq := hsymmfst (τ ⟨i, ⟨0, hn i⟩⟩).1 ⟨0, hn' _⟩ (τ ⟨i, ⟨0, hn i⟩⟩).2
        exact heq.trans hq }
  refine ⟨σ, fun _ ↦ rfl, fun j ↦ card_fin_eq_of_sigmaEquiv τ (σ j) j (fun l ↦ ?_) (fun t ↦ ?_)⟩
  · rw [hfst (σ j) l ⟨0, hn (σ j)⟩]
    exact σ.left_inv j
  · exact hsymmfst j t ⟨0, hn' j⟩

private theorem fin_tuple_eq_of_sigmaEquiv {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (n : Fin m → ℕ) (n' : Fin m' → ℕ)
    (hn : 1 ≤ n ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
    (hn' : 1 ≤ n' ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩)
    (τ : (Σ i : Fin m, Fin (n i)) ≃ (Σ j : Fin m', Fin (n' j)))
    (hfst : ∀ p : Σ i : Fin m, Fin (n i), (τ p).1.1 = p.1.1)
    (hsymmfst : ∀ q : Σ j : Fin m', Fin (n' j), (τ.symm q).1.1 = q.1.1) :
    ∃ h : m = m', ∀ i : Fin m, n i = n' (Fin.cast h i) := by
  have hmm' : m ≤ m' := by
    have hlt := (τ ⟨⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, ⟨0, hn⟩⟩).1.2
    have heq := hfst ⟨⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, ⟨0, hn⟩⟩
    dsimp at heq
    rw [heq] at hlt
    omega
  have hm'm : m' ≤ m := by
    have hlt := (τ.symm ⟨⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩, ⟨0, hn'⟩⟩).1.2
    have heq := hsymmfst ⟨⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩, ⟨0, hn'⟩⟩
    dsimp at heq
    rw [heq] at hlt
    omega
  have hm_eq : m = m' := Nat.le_antisymm hmm' hm'm
  refine ⟨hm_eq, fun i ↦ (card_fin_eq_of_sigmaEquiv τ i (Fin.cast hm_eq i)
    (fun l ↦ Fin.ext (hfst ⟨i, l⟩))
    (fun t ↦ Fin.ext (hsymmfst ⟨Fin.cast hm_eq i, t⟩))).symm⟩

private theorem pi_exists_equiv_of_maps {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, Nontrivial (R i))
    (S : κ → Type*) [∀ j, Ring (S j)] (hS : ∀ j, Nontrivial (S j))
    {n : ι → ℕ} (hn : ∀ i, 0 < n i) {n' : κ → ℕ} (hn' : ∀ j, 0 < n' j)
    (f : (∀ i, Fin (n i) → R i) ≃+ (∀ j, Fin (n' j) → S j))
    (P : ι → κ → Prop)
    (hmaps : ∀ p : Σ i, Fin (n i), ∃ q : Σ j, Fin (n' j),
      f (unitBasis R n p.1 p.2) = unitBasis S n' q.1 q.2 ∧ P p.1 q.1)
    (hmaps' : ∀ q : Σ j, Fin (n' j), ∃ p : Σ i, Fin (n i),
      f.symm (unitBasis S n' q.1 q.2) = unitBasis R n p.1 p.2)
    (hRinj : ∀ i₁ i₂ j, P i₁ j → P i₂ j → i₁ = i₂)
    (hSinj : ∀ i j₁ j₂, P i j₁ → P i j₂ → j₁ = j₂) :
    ∃ σ : κ ≃ ι, (∀ j, P (σ j) j) ∧ (∀ j, n' j = n (σ j)) := by
  classical
  choose toQ hfb hP using hmaps
  obtain ⟨τ, hτ⟩ := sigmaEquivOfMaps R hR S hS f
    (fun p ↦ ⟨toQ p, hfb p⟩)
    (fun q ↦ let ⟨p, h⟩ := hmaps' q; ⟨p, h⟩)
  have hP' : ∀ p : Σ i, Fin (n i), P p.1 (τ p).1 := by
    intro p
    have heq : unitBasis S n' (τ p).1 (τ p).2 = unitBasis S n' (toQ p).1 (toQ p).2 :=
      (hτ p).symm.trans (hfb p)
    have hq : (τ p).1 = (toQ p).1 := by
      simpa using congrArg Sigma.fst (unitBasis_injective S n' hS heq)
    rw [hq]
    exact hP p
  have hfst : ∀ i (l₁ l₂ : Fin (n i)), (τ ⟨i, l₁⟩).1 = (τ ⟨i, l₂⟩).1 :=
    fun i l₁ l₂ ↦ hSinj i _ _ (hP' ⟨i, l₁⟩) (hP' ⟨i, l₂⟩)
  have hsymmfst : ∀ j (t₁ t₂ : Fin (n' j)), (τ.symm ⟨j, t₁⟩).1 = (τ.symm ⟨j, t₂⟩).1 := by
    intro j t₁ t₂
    have h1 := hP' (τ.symm ⟨j, t₁⟩)
    have h2 := hP' (τ.symm ⟨j, t₂⟩)
    rw [τ.apply_symm_apply] at h1 h2
    exact hRinj _ _ j h1 h2
  obtain ⟨σ, hσdef, hσn⟩ := sigmaEquiv_exists_equiv hn hn' τ hfst hsymmfst
  refine ⟨σ, fun j ↦ ?_, hσn⟩
  have h := hP' (τ.symm ⟨j, ⟨0, hn' j⟩⟩)
  rw [τ.apply_symm_apply, ← hσdef j] at h
  exact h

private theorem pi_fin_eq_of_maps {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (R : ℕ → Type*) [∀ k, Ring (R k)] (hR : ∀ k, Nontrivial (R k))
    (n : Fin m → ℕ) (n' : Fin m' → ℕ)
    (hn : 1 ≤ n ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
    (hn' : 1 ≤ n' ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩)
    (f : (∀ i : Fin m, Fin (n i) → R i.1) ≃+ (∀ j : Fin m', Fin (n' j) → R j.1))
    (hmaps : ∀ p : Σ i : Fin m, Fin (n i), ∃ q : Σ j : Fin m', Fin (n' j),
      f (unitBasis (fun i : Fin m ↦ R i.1) n p.1 p.2) =
        unitBasis (fun j : Fin m' ↦ R j.1) n' q.1 q.2 ∧ q.1.1 = p.1.1)
    (hmaps' : ∀ q : Σ j : Fin m', Fin (n' j), ∃ p : Σ i : Fin m, Fin (n i),
      f.symm (unitBasis (fun j : Fin m' ↦ R j.1) n' q.1 q.2) =
        unitBasis (fun i : Fin m ↦ R i.1) n p.1 p.2) :
    ∃ h : m = m', ∀ i : Fin m, n i = n' (Fin.cast h i) := by
  choose toQ hfb hval using hmaps
  obtain ⟨τ, hτ⟩ := sigmaEquivOfMaps (fun i : Fin m ↦ R i.1) (fun i ↦ hR i.1)
    (fun j : Fin m' ↦ R j.1) (fun j ↦ hR j.1) f
    (fun p ↦ ⟨toQ p, hfb p⟩)
    (fun q ↦ let ⟨p, h⟩ := hmaps' q; ⟨p, h⟩)
  have hfst_val : ∀ p : Σ i : Fin m, Fin (n i), (τ p).1.1 = p.1.1 := by
    intro p
    have heq : unitBasis (fun j : Fin m' ↦ R j.1) n' (τ p).1 (τ p).2 =
        unitBasis (fun j : Fin m' ↦ R j.1) n' (toQ p).1 (toQ p).2 :=
      (hτ p).symm.trans (hfb p)
    have hq : (τ p).1 = (toQ p).1 := by
      simpa using congrArg Sigma.fst
        (unitBasis_injective (fun j : Fin m' ↦ R j.1) n' (fun j ↦ hR j.1) heq)
    rw [hq]
    exact hval p
  have hsymmfst_val : ∀ q : Σ j : Fin m', Fin (n' j), (τ.symm q).1.1 = q.1.1 := by
    intro q
    have h := hfst_val (τ.symm q)
    rw [τ.apply_symm_apply] at h
    exact h.symm
  exact fin_tuple_eq_of_sigmaEquiv hm hm' n n' hn hn' τ hfst_val hsymmfst_val

/-- General finite-indexed ring product classification: an isomorphism between
`∀ i, Fin (n i) → R i` and `∀ j, Fin (n' j) → S j` (with `n i, n' j > 0` and pairwise
non-isomorphic two-idempotent factors) induces an equivalence `σ : κ ≃ ι` matching isomorphic
factors and exponents. -/
theorem pi_ringEquiv_exists_equiv {ι κ : Type*} [Finite ι] [Finite κ]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hRpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    (S : κ → Type*) [∀ j, Ring (S j)] (hS : ∀ j, IsTwoIdempotentRing (S j))
    (hSpair : Pairwise fun j₁ j₂ ↦ IsEmpty (S j₁ ≃+* S j₂))
    {n : ι → ℕ} (hn : ∀ i, 0 < n i) {n' : κ → ℕ} (hn' : ∀ j, 0 < n' j)
    (f : (∀ i, Fin (n i) → R i) ≃+* (∀ j, Fin (n' j) → S j)) :
    ∃ σ : κ ≃ ι, (∀ j, Nonempty (S j ≃+* R (σ j))) ∧ (∀ j, n' j = n (σ j)) := by
  classical
  obtain ⟨σ, hP, hn_eq⟩ := pi_exists_equiv_of_maps R (fun i ↦ (hR i).1) S (fun j ↦ (hS j).1)
    hn hn' f.toAddEquiv (fun i j ↦ Nonempty (R i ≃+* S j))
    (fun p ↦ let ⟨j, t, h, hiso⟩ := ringEquiv_maps_unitBasis R hR S hS f p.1 p.2; ⟨⟨j, t⟩, h, hiso⟩)
    (fun q ↦ let ⟨i, l, h, _⟩ := ringEquiv_maps_unitBasis S hS R hR f.symm q.1 q.2; ⟨⟨i, l⟩, h⟩)
    (fun i₁ i₂ j ⟨e₁⟩ ⟨e₂⟩ ↦ by_contra fun hne ↦ (hRpair hne).false (e₁.trans e₂.symm))
    (fun i j₁ j₂ ⟨e₁⟩ ⟨e₂⟩ ↦ by_contra fun hne ↦ (hSpair hne).false (e₁.symm.trans e₂))
  exact ⟨σ, fun j ↦ (hP j).elim fun e ↦ ⟨e.symm⟩, hn_eq⟩

/-- General finite-indexed `K`-algebra product classification. -/
theorem pi_algEquiv_exists_equiv {K ι κ : Type*} [CommSemiring K] [Finite ι] [Finite κ]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hRpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    (S : κ → Type*) [∀ j, Ring (S j)] [∀ j, Algebra K (S j)]
    (hS : ∀ j, IsTwoIdempotentRing (S j))
    (hSpair : Pairwise fun j₁ j₂ ↦ IsEmpty (S j₁ ≃ₐ[K] S j₂))
    {n : ι → ℕ} (hn : ∀ i, 0 < n i) {n' : κ → ℕ} (hn' : ∀ j, 0 < n' j)
    (f : (∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ j, Fin (n' j) → S j)) :
    ∃ σ : κ ≃ ι, (∀ j, Nonempty (S j ≃ₐ[K] R (σ j))) ∧ (∀ j, n' j = n (σ j)) := by
  classical
  obtain ⟨σ, hP, hn_eq⟩ := pi_exists_equiv_of_maps R (fun i ↦ (hR i).1) S (fun j ↦ (hS j).1)
    hn hn' f.toAddEquiv (fun i j ↦ Nonempty (R i ≃ₐ[K] S j))
    (fun p ↦ let ⟨j, t, h, hiso⟩ := algEquiv_maps_unitBasis R hR S hS f p.1 p.2; ⟨⟨j, t⟩, h, hiso⟩)
    (fun q ↦ let ⟨i, l, h, _⟩ := algEquiv_maps_unitBasis S hS R hR f.symm q.1 q.2; ⟨⟨i, l⟩, h⟩)
    (fun i₁ i₂ j ⟨e₁⟩ ⟨e₂⟩ ↦ by_contra fun hne ↦ (hRpair hne).false (e₁.trans e₂.symm))
    (fun i j₁ j₂ ⟨e₁⟩ ⟨e₂⟩ ↦ by_contra fun hne ↦ (hSpair hne).false (e₁.symm.trans e₂))
  exact ⟨σ, fun j ↦ (hP j).elim fun e ↦ ⟨e.symm⟩, hn_eq⟩

/-- Tuple form of ring product classification: if `∏_{i < m} R_i^{n_i} ≃+* ∏_{i < m'} R_i^{n'_i}`
with `m, m' ≥ 1`, `n_{m-1} ≥ 1`, `n'_{m'-1} ≥ 1`, and pairwise non-isomorphic two-idempotent
rings `R_i`, then `m = m'` and `n_i = n'_i` for all `i`. -/
theorem pi_fin_ringEquiv_eq_length_and_exponents (R : ℕ → Type*) [∀ k, Ring (R k)]
    (hR : ∀ k, IsTwoIdempotentRing (R k))
    (hpair : Pairwise fun k₁ k₂ ↦ IsEmpty (R k₁ ≃+* R k₂))
    {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (n : Fin m → ℕ) (n' : Fin m' → ℕ)
    (hn : 1 ≤ n ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
    (hn' : 1 ≤ n' ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩)
    (f : (∀ i : Fin m, Fin (n i) → R i.1) ≃+* (∀ j : Fin m', Fin (n' j) → R j.1)) :
    ∃ h : m = m', ∀ i : Fin m, n i = n' (Fin.cast h i) :=
  pi_fin_eq_of_maps hm hm' R (fun k ↦ (hR k).1) n n' hn hn' f.toAddEquiv
    (fun p ↦ by
      obtain ⟨j, t, h, ⟨e⟩⟩ := ringEquiv_maps_unitBasis (fun i : Fin m ↦ R i.1) (fun i ↦ hR i.1)
        (fun j : Fin m' ↦ R j.1) (fun j ↦ hR j.1) f p.1 p.2
      exact ⟨⟨j, t⟩, h, by_contra fun hne ↦ (hpair (Ne.symm hne)).false e⟩)
    (fun q ↦ by
      obtain ⟨i, l, h, _⟩ := ringEquiv_maps_unitBasis (fun j : Fin m' ↦ R j.1) (fun j ↦ hR j.1)
        (fun i : Fin m ↦ R i.1) (fun i ↦ hR i.1) f.symm q.1 q.2
      exact ⟨⟨i, l⟩, h⟩)

/-- Tuple form of `K`-algebra product classification. -/
theorem pi_fin_algEquiv_eq_length_and_exponents {K : Type*} [CommSemiring K]
    (R : ℕ → Type*) [∀ k, Ring (R k)] [∀ k, Algebra K (R k)]
    (hR : ∀ k, IsTwoIdempotentRing (R k))
    (hpair : Pairwise fun k₁ k₂ ↦ IsEmpty (R k₁ ≃ₐ[K] R k₂))
    {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (n : Fin m → ℕ) (n' : Fin m' → ℕ)
    (hn : 1 ≤ n ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
    (hn' : 1 ≤ n' ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩)
    (f : (∀ i : Fin m, Fin (n i) → R i.1) ≃ₐ[K] (∀ j : Fin m', Fin (n' j) → R j.1)) :
    ∃ h : m = m', ∀ i : Fin m, n i = n' (Fin.cast h i) :=
  pi_fin_eq_of_maps hm hm' R (fun k ↦ (hR k).1) n n' hn hn' f.toAddEquiv
    (fun p ↦ by
      obtain ⟨j, t, h, ⟨e⟩⟩ := algEquiv_maps_unitBasis (fun i : Fin m ↦ R i.1) (fun i ↦ hR i.1)
        (fun j : Fin m' ↦ R j.1) (fun j ↦ hR j.1) f p.1 p.2
      exact ⟨⟨j, t⟩, h, by_contra fun hne ↦ (hpair (Ne.symm hne)).false e⟩)
    (fun q ↦ by
      obtain ⟨i, l, h, _⟩ := algEquiv_maps_unitBasis (fun j : Fin m' ↦ R j.1) (fun j ↦ hR j.1)
        (fun i : Fin m ↦ R i.1) (fun i ↦ hR i.1) f.symm q.1 q.2
      exact ⟨⟨i, l⟩, h⟩)

end PropIso

section SanityChecks

/-- The dual numbers `DualNumber R` form a two-idempotent ring whenever `R` is two-idempotent. -/
theorem isTwoIdempotentRing_dualNumber (R : Type*) [Ring R] (hR : IsTwoIdempotentRing R) :
    IsTwoIdempotentRing (DualNumber R) := by
  let _ := hR.1
  refine ⟨⟨⟨(1 : DualNumber R), 0, fun h ↦ by
    have h1 := congrArg TrivSqZeroExt.fst h
    simp at h1⟩⟩, fun e he ↦ ?_⟩
  have hfst : IsIdempotentElem e.fst := by
    simpa [IsIdempotentElem] using congrArg TrivSqZeroExt.fst he.eq
  have hsnd : e.fst * e.snd + e.snd * e.fst = e.snd := by
    simpa [IsIdempotentElem, DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd he.eq
  rcases hR.2 e.fst hfst with h0 | h1
  · left
    ext
    · exact h0
    · simp only [h0, zero_mul, mul_zero, zero_add] at hsnd
      exact hsnd.symm
  · right
    ext
    · exact h1
    · simp only [h1, one_mul, mul_one] at hsnd
      calc
        e.snd = (e.snd + e.snd) - e.snd := (add_sub_cancel_right e.snd e.snd).symm
        _ = e.snd - e.snd := by rw [hsnd]
        _ = 0 := sub_self e.snd

/-- Non-isomorphism witness: `ℚ` and `DualNumber ℚ` are not isomorphic as rings (hence not as
`ℚ`-algebras). -/
theorem isEmpty_rat_ringEquiv_dualNumber_rat : IsEmpty (ℚ ≃+* DualNumber ℚ) := by
  refine ⟨fun e ↦ ?_⟩
  let x : ℚ := e.symm DualNumber.eps
  have hx2 : x * x = 0 := by
    apply e.injective
    simp [x, map_mul]
  have hx0 : x = 0 := by
    rcases mul_eq_zero.mp hx2 with h | h <;> exact h
  have heps : (DualNumber.eps : DualNumber ℚ) = 0 := by
    calc
      (DualNumber.eps : DualNumber ℚ) = e x := (e.apply_symm_apply DualNumber.eps).symm
      _ = 0 := by rw [hx0, map_zero]
  have h10 : (1 : ℚ) = 0 := by
    simpa using congrArg TrivSqZeroExt.snd heps
  exact one_ne_zero h10

/-- Two-element family `![ℚ, DualNumber ℚ]` used in the non-vacuity sanity check. -/
def sanityAlg : Fin 2 → Type
  | ⟨0, _⟩ => ℚ
  | ⟨1, _⟩ => DualNumber ℚ

/-- Ring structure on each member of `sanityAlg`. -/
instance instRingSanityAlg : ∀ i : Fin 2, Ring (sanityAlg i)
  | ⟨0, _⟩ => inferInstanceAs (Ring ℚ)
  | ⟨1, _⟩ => inferInstanceAs (Ring (DualNumber ℚ))

/-- `ℚ`-algebra structure on each member of `sanityAlg`. -/
instance instAlgebraSanityAlg : ∀ i : Fin 2, Algebra ℚ (sanityAlg i)
  | ⟨0, _⟩ => inferInstanceAs (Algebra ℚ ℚ)
  | ⟨1, _⟩ => inferInstanceAs (Algebra ℚ (DualNumber ℚ))

private theorem sanityAlg_isTwoIdempotent : ∀ i : Fin 2, IsTwoIdempotentRing (sanityAlg i)
  | ⟨0, _⟩ => isTwoIdempotentRing_of_isDomain ℚ
  | ⟨1, _⟩ => isTwoIdempotentRing_dualNumber ℚ (isTwoIdempotentRing_of_isDomain ℚ)

private theorem sanityAlg_pairwise :
    Pairwise fun i₁ i₂ : Fin 2 ↦ IsEmpty (sanityAlg i₁ ≃ₐ[ℚ] sanityAlg i₂) := by
  intro i₁ i₂ hne
  fin_cases i₁ <;> fin_cases i₂
  · exact False.elim (hne rfl)
  · exact ⟨fun e ↦ isEmpty_rat_ringEquiv_dualNumber_rat.false e.toRingEquiv⟩
  · exact ⟨fun e ↦ isEmpty_rat_ringEquiv_dualNumber_rat.false e.symm.toRingEquiv⟩
  · exact False.elim (hne rfl)

/-- Non-vacuity witness on `ℚ × (DualNumber ℚ)^2`: the algebra has `8` idempotents. -/
theorem sanity_rat_dualNumber_idempotents_card :
    Nat.card {a : ∀ i : Fin 2, Fin ((![1, 2] : Fin 2 → ℕ) i) → sanityAlg i //
      IsIdempotentElem a} = 8 := by
  rw [card_idempotents_pi sanityAlg sanityAlg_isTwoIdempotent ![1, 2]]
  simp

/-- Non-vacuity witness for the `ℚ`-algebra product classification on `ℚ × (DualNumber ℚ)^2`. -/
theorem sanity_rat_dualNumber_algEquiv_rigid
    (f : (∀ i : Fin 2, Fin ((![1, 2] : Fin 2 → ℕ) i) → sanityAlg i) ≃ₐ[ℚ]
      (∀ j : Fin 2, Fin ((![1, 2] : Fin 2 → ℕ) j) → sanityAlg j)) :
    ∃ σ : Fin 2 ≃ Fin 2,
      (∀ j, Nonempty (sanityAlg j ≃ₐ[ℚ] sanityAlg (σ j))) ∧
      (∀ j, (![1, 2] : Fin 2 → ℕ) j = (![1, 2] : Fin 2 → ℕ) (σ j)) :=
  pi_algEquiv_exists_equiv sanityAlg sanityAlg_isTwoIdempotent sanityAlg_pairwise
    sanityAlg sanityAlg_isTwoIdempotent sanityAlg_pairwise
    (fun i ↦ by fin_cases i <;> decide)
    (fun j ↦ by fin_cases j <;> decide)
    f

end SanityChecks

end

end Papers.arxiv_2512_20187
