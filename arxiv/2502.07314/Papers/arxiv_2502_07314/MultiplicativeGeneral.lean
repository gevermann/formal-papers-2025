module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranshu Gaba, Arnab Sur, "Recognizing
   Numbers", arXiv:2502.07314, https://arxiv.org/abs/2502.07314. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_07314/README.md.
-/

public import Papers.arxiv_2502_07314.AdditiveMonoids
public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Recognizing Numbers: General Multiplicative Results (Section 4.0–4.4)

Formalization of the general multiplicative results in Section 4 (`sec:multiplicative-monoids`,
`main.tex:247-325`) of Pranshu Gaba and Arnab Sur, *"Recognizing Numbers"* (`arXiv:2502.07314`).

## Main definitions

- `nonzeroSubmonoid`, `posSubmonoid`: multiplicative submonoids of nonzero and positive elements
  in ordered rings / domains.
- `MonoidM3`: the three-element commutative monoid `⟨{0_M, 1_M, p} | p^2 = 0_M⟩` from Remark
  `rem:rec-infinite-generated-free-monoid-uncountable` (`main.tex:322`).

## Main results

- `recSet_withZero`, `isRecognizable_withZero_iff` (Proposition `prop:monoids-with-zero-rec`,
  `main.tex:253-260`): recognizable subsets of `M₀ = WithZero M`.
- `isRecognizable_pi_iff`, `isRecognizable_prod_iff` (Theorem `thm:mezei`, Mezei's theorem,
  `main.tex:268-273`): recognizable subsets of finite direct products of monoids.
- `nonzeroMulEquivPosProdSign`, `isRecognizable_iff_pos_neg` (Remark
  `rem:Rec-multiplicative-monoids-with-negatives`, `main.tex:275-278`): reduction of `ℤ \ {0}`,
  `ℚ \ {0}`, `ℝ \ {0}` to positive parts times `ℤˣ ≃* ℤ₂`.
- `recSet_real_mul`, `recSet_complex_mul` (Remark
  `rem:rec-reals-and-complex-under-multipication`, `main.tex:280-287`): exact descriptions of
  `Rec(ℝ, ×, 1)` (8 sets) and `Rec(ℂ, ×, 1)` (4 sets).
- `exists_quotient_factorization_freeMonoid` (Lemma `lem:infinitely-generated-rec-morphism`,
  `main.tex:292-305`) and `exists_finite_index_setoid_freeMonoid` (Proposition
  `prop:pi-tilde-rec`, `main.tex:307-318`), plus commutative (`α →₀ ℕ`) and free abelian
  (`α →₀ ℤ`) versions used in Sections 4.1 and 4.2.
- `uncountable_recSet_freeMonoid` (Remark
  `rem:rec-infinite-generated-free-monoid-uncountable`, `main.tex:321-324`): uncountability
  of `Rec(A*)` for any infinite alphabet `A`.
-/

public section

namespace Papers.arxiv_2502_07314

/-! ### Proposition `prop:monoids-with-zero-rec`: Adjoining a Zero (`main.tex:253-260`) -/

/-- Proposition `prop:monoids-with-zero-rec` (characterization form, `main.tex:253-260`):
a subset `X` of `WithZero M` is recognizable iff its restriction to `M` is recognizable. -/
theorem isRecognizable_withZero_iff {M : Type*} [Monoid M] (X : Set (WithZero M)) :
    IsRecognizable X ↔ IsRecognizable ((WithZero.coe : M → WithZero M) ⁻¹' X) := by
  classical
  constructor
  · intro hX
    exact isRecognizable_preimage (WithZero.coeMonoidHom : M →* WithZero M) hX
  · intro hR
    rcases isRecognizable_iff_exists_monoid.mp hR with ⟨N, _, _, ψ, T, hT⟩
    have _instFinW : Finite (WithZero N) := inferInstanceAs (Finite (Option N))
    let φ : WithZero M →* WithZero N := (WithZero.map' ψ).toMonoidHom
    let T' : Set (WithZero N) :=
      if (0 : WithZero M) ∈ X then (WithZero.coe : N → WithZero N) '' T ∪ {0}
      else (WithZero.coe : N → WithZero N) '' T
    have hrec := isRecognizable_of_finite_monoid φ T'
    convert hrec using 1
    ext x
    cases x with
    | zero =>
      by_cases h0 : (0 : WithZero M) ∈ X <;> simp [φ, T', h0]
    | coe m =>
      have hm : ψ m ∈ T ↔ (m : WithZero M) ∈ X := by
        have := Set.ext_iff.mp hT m
        simpa [Set.mem_preimage] using this
      by_cases h0 : (0 : WithZero M) ∈ X <;> simp [φ, T', h0, hm]

/-- Proposition `prop:monoids-with-zero-rec` (set-equality form, `main.tex:254`):
`Rec(M₀) = Rec(M) ∪ {R ∪ {0_M} | R ∈ Rec(M)}`, where `M` embeds into `M₀ = WithZero M` via
`WithZero.coe`. -/
theorem recSet_withZero (M : Type*) [Monoid M] :
    recSet (WithZero M) =
      ((fun R : Set M ↦ (WithZero.coe : M → WithZero M) '' R) '' recSet M) ∪
      ((fun R : Set M ↦ (WithZero.coe : M → WithZero M) '' R ∪ {0}) '' recSet M) := by
  ext X
  simp only [mem_recSet_iff, Set.mem_union, Set.mem_image]
  constructor
  · intro hX
    have hR : IsRecognizable ((WithZero.coe : M → WithZero M) ⁻¹' X) :=
      (isRecognizable_withZero_iff X).mp hX
    by_cases h0 : (0 : WithZero M) ∈ X
    · right
      refine ⟨(WithZero.coe : M → WithZero M) ⁻¹' X, hR, ?_⟩
      ext x
      cases x with
      | zero => simp [h0]
      | coe m => simp
    · left
      refine ⟨(WithZero.coe : M → WithZero M) ⁻¹' X, hR, ?_⟩
      ext x
      cases x with
      | zero => simp [h0]
      | coe m => simp
  · rintro (⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩)
    · rw [isRecognizable_withZero_iff]
      simpa [Set.preimage_image_eq _ WithZero.coe_injective] using hR
    · rw [isRecognizable_withZero_iff]
      have heq : (WithZero.coe : M → WithZero M) ⁻¹'
          ((WithZero.coe : M → WithZero M) '' R ∪ {0}) = R := by
        ext m
        simp
      rw [heq]
      exact hR

/-- The multiplicative submonoid of nonzero elements in a nontrivial monoid with zero and no
zero divisors (`ℤ`, `ℚ`, `ℝ`, `ℂ`). -/
def nonzeroSubmonoid (R : Type*) [MonoidWithZero R] [NoZeroDivisors R] [Nontrivial R] :
    Submonoid R where
  carrier := {x : R | x ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' hx hy := mul_ne_zero hx hy

@[simp]
theorem mem_nonzeroSubmonoid {R : Type*} [MonoidWithZero R] [NoZeroDivisors R] [Nontrivial R]
    {x : R} : x ∈ nonzeroSubmonoid R ↔ x ≠ 0 :=
  Iff.rfl

/-- Any nontrivial monoid with zero and no zero divisors is isomorphic to
`WithZero (nonzeroSubmonoid R)`. -/
noncomputable def mulEquivWithZeroNonzero (R : Type*) [MonoidWithZero R] [NoZeroDivisors R]
    [Nontrivial R] : R ≃* WithZero (nonzeroSubmonoid R) := by
  classical
  exact
    { toFun := fun x ↦ if hx : x = 0 then 0 else WithZero.coe ⟨x, hx⟩
      invFun := fun y ↦ match y with
        | 0 => 0
        | WithZero.coe x => x.val
      left_inv := fun x ↦ by
        by_cases hx : x = 0 <;> simp [hx]
      right_inv := fun y ↦ by
        cases y with
        | zero => simp
        | coe x =>
          have hx : (x : R) ≠ 0 := mem_nonzeroSubmonoid.mp x.prop
          simp [hx]
      map_mul' := fun x y ↦ by
        by_cases hx : x = 0
        · subst hx; simp
        · by_cases hy : y = 0
          · subst hy; simp
          · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
            simp only [hx, hy, hxy, dite_false]
            rfl }

/-- Evaluating `mulEquivWithZeroNonzero R` on a nonzero element `x` yields `WithZero.coe x`. -/
theorem mulEquivWithZeroNonzero_coe {R : Type*} [MonoidWithZero R] [NoZeroDivisors R]
    [Nontrivial R] (x : nonzeroSubmonoid R) :
    mulEquivWithZeroNonzero R (x : R) = WithZero.coe x := by
  have hx : (x : R) ≠ 0 := mem_nonzeroSubmonoid.mp x.prop
  simp [mulEquivWithZeroNonzero, hx]

/-- Recognizability in a nontrivial monoid with zero and no zero divisors reduces to
recognizability in its submonoid of nonzero elements (`main.tex:261-265`). -/
theorem isRecognizable_iff_nonzero {R : Type*} [MonoidWithZero R] [NoZeroDivisors R]
    [Nontrivial R] (X : Set R) :
    IsRecognizable X ↔
      IsRecognizable ({x : nonzeroSubmonoid R | (x : R) ∈ X}) := by
  rw [← isRecognizable_mulEquiv_image_iff (mulEquivWithZeroNonzero R),
    isRecognizable_withZero_iff]
  have heq : (WithZero.coe : nonzeroSubmonoid R → WithZero (nonzeroSubmonoid R)) ⁻¹'
      (mulEquivWithZeroNonzero R '' X) = {x : nonzeroSubmonoid R | (x : R) ∈ X} := by
    ext x
    constructor
    · rintro ⟨r, hr, hrx⟩
      have hr' : r = (x : R) := by
        apply (mulEquivWithZeroNonzero R).injective
        rw [hrx, mulEquivWithZeroNonzero_coe]
      simpa [hr'] using hr
    · intro hx
      exact ⟨(x : R), hx, mulEquivWithZeroNonzero_coe x⟩
  rw [heq]

/-! ### Theorem `thm:mezei`: Mezei's Theorem (`main.tex:268-273`) -/

private def piSingleHom {n : ℕ} (M : Fin n → Type*) [∀ i, Monoid (M i)] (i : Fin n) :
    M i →* ∀ j, M j where
  toFun x := Function.update 1 i x
  map_one' := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_mul' x y := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

private lemma list_prod_piSingleHom_apply {n : ℕ} {M : Fin n → Type*} [∀ i, Monoid (M i)]
    (x : ∀ i, M i) : ∀ (l : List (Fin n)), l.Nodup → ∀ j : Fin n,
    (l.map (fun i ↦ piSingleHom M i (x i))).prod j = if j ∈ l then x j else 1 := by
  intro l
  induction l with
  | nil =>
    intro _ j
    simp
  | cons a tl ih =>
    intro hnd j
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnd.2 j]
    by_cases hja : j = a
    · subst hja
      simp [piSingleHom, hnd.1]
    · simp [piSingleHom, hja]

private lemma pi_eq_list_prod_piSingleHom {n : ℕ} {M : Fin n → Type*} [∀ i, Monoid (M i)]
    (x : ∀ i, M i) :
    x = ((List.finRange n).map (fun i ↦ piSingleHom M i (x i))).prod := by
  ext j
  rw [list_prod_piSingleHom_apply x (List.finRange n) (List.nodup_finRange n) j]
  simp

/-- Theorem `thm:mezei` (Mezei's theorem, `main.tex:268-273`):
a subset of a finite direct product `M₁ × ⋯ × Mₙ` of monoids is recognizable if and only if
it is a finite union of recognizable rectangles `R₁ × ⋯ × Rₙ`. -/
theorem isRecognizable_pi_iff {n : ℕ} {M : Fin n → Type*} [∀ i, Monoid (M i)]
    (X : Set (∀ i, M i)) :
    IsRecognizable X ↔
      ∃ s : Finset (∀ i, Set (M i)),
        (∀ R ∈ s, ∀ i, IsRecognizable (R i)) ∧ X = ⋃ R ∈ s, Set.pi Set.univ R := by
  classical
  constructor
  · intro hX
    rcases isRecognizable_iff_exists_monoid.mp hX with ⟨N, _, _, φ, T, rfl⟩
    have _instFintype : Fintype N := Fintype.ofFinite N
    let φi : ∀ i : Fin n, M i →* N := fun i ↦ φ.comp (piSingleHom M i)
    let prodN : (Fin n → N) → N := fun t ↦ ((List.finRange n).map t).prod
    have hφ : ∀ x : ∀ i, M i, φ x = prodN (fun i ↦ φi i (x i)) := by
      intro x
      conv_lhs => rw [pi_eq_list_prod_piSingleHom x]
      rw [map_list_prod]
      simp only [prodN, φi, MonoidHom.comp_apply, List.map_map]
      rfl
    let good : Finset (Fin n → N) := Finset.univ.filter (fun t ↦ prodN t ∈ T)
    let rect : (Fin n → N) → (∀ i, Set (M i)) := fun t i ↦ φi i ⁻¹' {t i}
    refine ⟨good.image rect, ?_, ?_⟩
    · intro R hR i
      rcases Finset.mem_image.mp hR with ⟨t, _, rfl⟩
      exact isRecognizable_of_finite_monoid (φi i) {t i}
    · ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hx
        let t : Fin n → N := fun i ↦ φi i (x i)
        refine ⟨rect t, Finset.mem_image.mpr ⟨t, ?_, rfl⟩, fun i ↦ rfl⟩
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [← hφ x]
      · rintro ⟨R, hR, hxR⟩
        rcases Finset.mem_image.mp hR with ⟨t, ht, rfl⟩
        have hEq : (fun i ↦ φi i (x i)) = t := funext fun i ↦ hxR i
        rw [hφ x, hEq]
        exact (Finset.mem_filter.mp ht).2
  · rintro ⟨s, hs, rfl⟩
    refine isRecognizable_biUnion_finset s fun R hR ↦ ?_
    have hpi : Set.pi Set.univ R =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)), (Pi.evalMonoidHom M i) ⁻¹' (R i) := by
      ext x
      simp
    rw [hpi]
    exact isRecognizable_biInter_finset Finset.univ fun i _ ↦
      isRecognizable_preimage (Pi.evalMonoidHom M i) (hs R hR i)

/-- Binary-product form of Mezei's theorem (`thm:mezei`). -/
theorem isRecognizable_prod_iff {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (X : Set (M₁ × M₂)) :
    IsRecognizable X ↔
      ∃ s : Finset (Set M₁ × Set M₂),
        (∀ p ∈ s, IsRecognizable p.1 ∧ IsRecognizable p.2) ∧ X = ⋃ p ∈ s, p.1 ×ˢ p.2 := by
  classical
  constructor
  · intro hX
    rcases isRecognizable_iff_exists_monoid.mp hX with ⟨N, _, _, φ, T, rfl⟩
    have _instFintype : Fintype N := Fintype.ofFinite N
    let φ₁ : M₁ →* N := φ.comp (MonoidHom.inl M₁ M₂)
    let φ₂ : M₂ →* N := φ.comp (MonoidHom.inr M₁ M₂)
    have hφ : ∀ x : M₁ × M₂, φ x = φ₁ x.1 * φ₂ x.2 := by
      rintro ⟨x₁, x₂⟩
      have hdecomp : (x₁, x₂) = (x₁, 1) * (1, x₂) := by simp
      conv_lhs => rw [hdecomp]
      exact map_mul φ (x₁, 1) (1, x₂)
    let good : Finset (N × N) := Finset.univ.filter (fun p ↦ p.1 * p.2 ∈ T)
    let rect : N × N → Set M₁ × Set M₂ := fun p ↦ (φ₁ ⁻¹' {p.1}, φ₂ ⁻¹' {p.2})
    refine ⟨good.image rect, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
      exact ⟨isRecognizable_of_finite_monoid φ₁ {q.1},
        isRecognizable_of_finite_monoid φ₂ {q.2}⟩
    · ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod]
      constructor
      · intro hx
        let q : N × N := (φ₁ x.1, φ₂ x.2)
        refine ⟨rect q, Finset.mem_image.mpr ⟨q, ?_, rfl⟩, rfl, rfl⟩
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [← hφ x]
      · rintro ⟨p, hp, hx₁, hx₂⟩
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        have h1 : φ₁ x.1 = q.1 := hx₁
        have h2 : φ₂ x.2 = q.2 := hx₂
        rw [hφ x, h1, h2]
        exact (Finset.mem_filter.mp hq).2
  · rintro ⟨s, hs, rfl⟩
    refine isRecognizable_biUnion_finset s fun p hp ↦ ?_
    have hprod : p.1 ×ˢ p.2 =
        (MonoidHom.fst M₁ M₂ ⁻¹' p.1) ∩ (MonoidHom.snd M₁ M₂ ⁻¹' p.2) := rfl
    rw [hprod]
    exact (isRecognizable_preimage (MonoidHom.fst M₁ M₂) (hs p hp).1).inter
      (isRecognizable_preimage (MonoidHom.snd M₁ M₂) (hs p hp).2)

/-! ### Remark `rem:Rec-multiplicative-monoids-with-negatives` (`main.tex:275-278`) -/

/-- The multiplicative submonoid of strictly positive elements in a strictly ordered ring. -/
def posSubmonoid (R : Type*) [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] :
    Submonoid R where
  carrier := {x : R | 0 < x}
  one_mem' := zero_lt_one
  mul_mem' hx hy := mul_pos hx hy

@[simp]
theorem mem_posSubmonoid {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {x : R} : x ∈ posSubmonoid R ↔ 0 < x :=
  Iff.rfl

/-- Isomorphism `ℤˣ ≃* Multiplicative (ZMod 2)` identifying the sign group `{±1}` with `ℤ₂`. -/
def intUnitsMulEquivZMod2 : ℤˣ ≃* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then Multiplicative.ofAdd (0 : ZMod 2) else Multiplicative.ofAdd (1 : ZMod 2)
  invFun z := if Multiplicative.toAdd z = 0 then 1 else -1
  left_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv z := by
    have h : ∀ a : ZMod 2,
        (if (if a = 0 then (1 : ℤˣ) else -1) = 1
          then Multiplicative.ofAdd (0 : ZMod 2)
          else Multiplicative.ofAdd (1 : ZMod 2)) = Multiplicative.ofAdd a := by
      intro a
      fin_cases a <;> decide
    exact h (Multiplicative.toAdd z)
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide

/-- `Rec(ℤˣ) = 𝒫(ℤˣ)` (`main.tex:276`: `Rec(ℤ₂) = 2^{0, 1}`). -/
theorem recSet_intUnits : recSet ℤˣ = Set.univ := by
  ext S
  simp [isRecognizable_of_finite]

/-- Remark `rem:Rec-multiplicative-monoids-with-negatives` (`main.tex:276`):
for any linearly ordered commutative ring (`ℤ`, `ℚ`, `ℝ`), the multiplicative monoid of nonzero
elements is isomorphic to `(R_{>0}, ×, 1) × ℤˣ`. -/
noncomputable def nonzeroMulEquivPosProdSign (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] : nonzeroSubmonoid R ≃* posSubmonoid R × ℤˣ := by
  classical
  exact
    { toFun := fun x ↦
        (⟨|x.val|, mem_posSubmonoid.mpr (abs_pos.mpr (mem_nonzeroSubmonoid.mp x.prop))⟩,
          if 0 < x.val then 1 else -1)
      invFun := fun p ↦
        ⟨(p.2 : R) * p.1.val, by
          have hp : 0 < (p.1 : R) := mem_posSubmonoid.mp p.1.prop
          rcases Int.units_eq_one_or p.2 with h | h
          · simp [h, hp.ne']
          · simp [h, hp.ne']⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hnz : (x : R) ≠ 0 := mem_nonzeroSubmonoid.mp x.prop
        by_cases hx : 0 < x.val
        · simp [hx, abs_of_pos hx]
        · have hneg : x.val < 0 := lt_of_le_of_ne (le_of_not_gt hx) hnz
          simp [hx, abs_of_neg hneg]
      right_inv := fun ⟨p, u⟩ ↦ by
        have hp : 0 < (p : R) := mem_posSubmonoid.mp p.prop
        apply Prod.ext
        · apply Subtype.ext
          rcases Int.units_eq_one_or u with rfl | rfl
          · simp [abs_of_pos hp]
          · simp [abs_of_pos hp]
        · rcases Int.units_eq_one_or u with rfl | rfl
          · simp [hp]
          · have hneg : ¬ (0 : R) < -p.val := not_lt.mpr (neg_nonpos.mpr hp.le)
            simp [hneg]
      map_mul' := fun x y ↦ by
        have hxn : (x : R) ≠ 0 := mem_nonzeroSubmonoid.mp x.prop
        have hyn : (y : R) ≠ 0 := mem_nonzeroSubmonoid.mp y.prop
        apply Prod.ext
        · apply Subtype.ext
          exact abs_mul x.val y.val
        · by_cases hx : 0 < x.val <;> by_cases hy : 0 < y.val
          · simp [hx, hy, mul_pos hx hy]
          · have hy' : y.val < 0 := lt_of_le_of_ne (le_of_not_gt hy) hyn
            have hxy : ¬ 0 < x.val * y.val :=
              not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hx.le hy'.le)
            simp [hx, hy, hxy]
          · have hx' : x.val < 0 := lt_of_le_of_ne (le_of_not_gt hx) hxn
            have hxy : ¬ 0 < x.val * y.val :=
              not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hx'.le hy.le)
            simp [hx, hy, hxy]
          · have hx' : x.val < 0 := lt_of_le_of_ne (le_of_not_gt hx) hxn
            have hy' : y.val < 0 := lt_of_le_of_ne (le_of_not_gt hy) hyn
            simp [hx, hy, mul_pos_of_neg_of_neg hx' hy'] }

/-- Evaluating `(nonzeroMulEquivPosProdSign R).symm` on `(p, u)`. -/
theorem nonzeroMulEquivPosProdSign_symm_val {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (p : posSubmonoid R) (u : ℤˣ) :
    ((nonzeroMulEquivPosProdSign R).symm (p, u) : R) = (u : R) * (p : R) := by
  simp [nonzeroMulEquivPosProdSign]

/-- Consequence of Mezei's theorem for `M × ℤˣ`: a subset is recognizable iff both its
`+1`-slice and its `-1`-slice are recognizable in `M`. -/
theorem isRecognizable_prod_intUnits_iff {M : Type*} [Monoid M] (X : Set (M × ℤˣ)) :
    IsRecognizable X ↔
      IsRecognizable {m : M | (m, (1 : ℤˣ)) ∈ X} ∧
      IsRecognizable {m : M | (m, (-1 : ℤˣ)) ∈ X} := by
  classical
  constructor
  · intro hX
    rw [isRecognizable_prod_iff] at hX
    rcases hX with ⟨s, hs, rfl⟩
    constructor
    · let s₁ := s.filter (fun p ↦ (1 : ℤˣ) ∈ p.2)
      have heq : {m : M | (m, (1 : ℤˣ)) ∈ ⋃ p ∈ s, p.1 ×ˢ p.2} = ⋃ p ∈ s₁, p.1 := by
        ext m
        simp only [s₁, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Finset.mem_filter]
        constructor
        · rintro ⟨p, hp, hm, h1⟩
          exact ⟨p, ⟨hp, h1⟩, hm⟩
        · rintro ⟨p, ⟨hp, h1⟩, hm⟩
          exact ⟨p, hp, hm, h1⟩
      rw [heq]
      exact isRecognizable_biUnion_finset s₁ fun p hp ↦ (hs p (Finset.mem_filter.mp hp).1).1
    · let s₂ := s.filter (fun p ↦ (-1 : ℤˣ) ∈ p.2)
      have heq : {m : M | (m, (-1 : ℤˣ)) ∈ ⋃ p ∈ s, p.1 ×ˢ p.2} = ⋃ p ∈ s₂, p.1 := by
        ext m
        simp only [s₂, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Finset.mem_filter]
        constructor
        · rintro ⟨p, hp, hm, h1⟩
          exact ⟨p, ⟨hp, h1⟩, hm⟩
        · rintro ⟨p, ⟨hp, h1⟩, hm⟩
          exact ⟨p, hp, hm, h1⟩
      rw [heq]
      exact isRecognizable_biUnion_finset s₂ fun p hp ↦ (hs p (Finset.mem_filter.mp hp).1).1
  · rintro ⟨h₁, h₂⟩
    rw [isRecognizable_prod_iff]
    let p₁ : Set M × Set ℤˣ := ({m : M | (m, (1 : ℤˣ)) ∈ X}, {1})
    let p₂ : Set M × Set ℤˣ := ({m : M | (m, (-1 : ℤˣ)) ∈ X}, {-1})
    refine ⟨{p₁, p₂}, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨h₁, isRecognizable_of_finite _⟩
      · exact ⟨h₂, isRecognizable_of_finite _⟩
    · ext ⟨m, u⟩
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [p₁, p₂]

/-- Remark `rem:Rec-multiplicative-monoids-with-negatives` (`main.tex:275-278`):
for `R ∈ {ℤ, ℚ, ℝ}`, a subset `X ⊆ R` is multiplicatively recognizable iff both its positive
part `{p > 0 | p ∈ X}` and its negative part `{p > 0 | -p ∈ X}` are recognizable in
`(R_{>0}, ×, 1)`. -/
theorem isRecognizable_iff_pos_neg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (X : Set R) :
    IsRecognizable X ↔
      IsRecognizable ({p : posSubmonoid R | (p : R) ∈ X}) ∧
      IsRecognizable ({p : posSubmonoid R | -(p : R) ∈ X}) := by
  rw [isRecognizable_iff_nonzero,
    ← isRecognizable_mulEquiv_image_iff (nonzeroMulEquivPosProdSign R),
    isRecognizable_prod_intUnits_iff]
  have h1 : {p : posSubmonoid R | (p, (1 : ℤˣ)) ∈
      nonzeroMulEquivPosProdSign R '' {x : nonzeroSubmonoid R | (x : R) ∈ X}} =
      {p : posSubmonoid R | (p : R) ∈ X} := by
    ext p
    have hp_pos : 0 < (p : R) := mem_posSubmonoid.mp p.prop
    constructor
    · rintro ⟨x, hx, hxp⟩
      have hsymm : x = (nonzeroMulEquivPosProdSign R).symm (p, 1) :=
        (nonzeroMulEquivPosProdSign R).injective (by simpa using hxp)
      have hrx : (x : R) = (p : R) := by
        rw [hsymm, nonzeroMulEquivPosProdSign_symm_val]
        simp
      simpa [hrx] using hx
    · intro hp
      refine ⟨(nonzeroMulEquivPosProdSign R).symm (p, 1), ?_, by simp⟩
      change ((nonzeroMulEquivPosProdSign R).symm (p, 1) : R) ∈ X
      rw [nonzeroMulEquivPosProdSign_symm_val]
      simpa using hp
  have h2 : {p : posSubmonoid R | (p, (-1 : ℤˣ)) ∈
      nonzeroMulEquivPosProdSign R '' {x : nonzeroSubmonoid R | (x : R) ∈ X}} =
      {p : posSubmonoid R | -(p : R) ∈ X} := by
    ext p
    constructor
    · rintro ⟨x, hx, hxp⟩
      have hsymm : x = (nonzeroMulEquivPosProdSign R).symm (p, -1) :=
        (nonzeroMulEquivPosProdSign R).injective (by simpa using hxp)
      have hrx : (x : R) = -(p : R) := by
        rw [hsymm, nonzeroMulEquivPosProdSign_symm_val]
        simp
      simpa [hrx] using hx
    · intro hp
      refine ⟨(nonzeroMulEquivPosProdSign R).symm (p, -1), ?_, by simp⟩
      change ((nonzeroMulEquivPosProdSign R).symm (p, -1) : R) ∈ X
      rw [nonzeroMulEquivPosProdSign_symm_val]
      simpa using hp
  rw [h1, h2]

/-! ### Remark `rem:rec-reals-and-complex-under-multipication` (`main.tex:280-287`) -/

/-- Group structure on `(ℝ_{>0}, ×, 1)`. -/
noncomputable local instance instGroupPosReal : Group (posSubmonoid ℝ) :=
  { (inferInstance : Monoid (posSubmonoid ℝ)) with
    inv := fun x ↦ ⟨x.val⁻¹, mem_posSubmonoid.mpr (inv_pos.mpr (mem_posSubmonoid.mp x.prop))⟩
    inv_mul_cancel := fun x ↦ Subtype.ext (inv_mul_cancel₀ (mem_posSubmonoid.mp x.prop).ne') }

/-- Group structure on `(ℂ \ {0}, ×, 1)`. -/
noncomputable local instance instGroupNonzeroComplex : Group (nonzeroSubmonoid ℂ) :=
  { (inferInstance : Monoid (nonzeroSubmonoid ℂ)) with
    inv := fun z ↦
      ⟨z.val⁻¹, mem_nonzeroSubmonoid.mpr (inv_ne_zero (mem_nonzeroSubmonoid.mp z.prop))⟩
    inv_mul_cancel := fun z ↦ Subtype.ext (inv_mul_cancel₀ (mem_nonzeroSubmonoid.mp z.prop)) }

/-- `(ℝ_{>0}, ×, 1)` is an arbitrarily divisible monoid (`main.tex:281`). -/
theorem isArbitrarilyDivisible_posReal : IsArbitrarilyDivisible (posSubmonoid ℝ) := by
  rw [isArbitrarilyDivisible_iff]
  intro x k hk
  have hx : 0 < (x : ℝ) := mem_posSubmonoid.mp x.prop
  refine ⟨⟨x.val ^ ((k : ℝ)⁻¹), mem_posSubmonoid.mpr (Real.rpow_pos_of_pos hx _)⟩, ?_⟩
  apply Subtype.ext
  change (x.val ^ ((k : ℝ)⁻¹)) ^ k = x.val
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [inv_mul_cancel₀ hk0, Real.rpow_one]

/-- `(ℂ \ {0}, ×, 1)` is an arbitrarily divisible monoid (`main.tex:281`). -/
theorem isArbitrarilyDivisible_nonzeroComplex : IsArbitrarilyDivisible (nonzeroSubmonoid ℂ) := by
  rw [isArbitrarilyDivisible_iff]
  intro z k hk
  have hz : (z : ℂ) ≠ 0 := mem_nonzeroSubmonoid.mp z.prop
  refine ⟨⟨Complex.exp (Complex.log z.val / (k : ℂ)),
    mem_nonzeroSubmonoid.mpr (Complex.exp_ne_zero _)⟩, ?_⟩
  apply Subtype.ext
  change (Complex.exp (Complex.log z.val / (k : ℂ))) ^ k = z.val
  rw [← Complex.exp_nat_mul]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [mul_div_cancel₀ _ hk0, Complex.exp_log hz]

/-- `Rec(ℝ_{>0}, ×, 1) = {∅, ℝ_{>0}}` (`main.tex:281`). -/
theorem recSet_posReal : recSet (posSubmonoid ℝ) = {∅, Set.univ} :=
  @recSet_of_isArbitrarilyDivisible_group (posSubmonoid ℝ) instGroupPosReal
    isArbitrarilyDivisible_posReal

/-- `Rec(ℂ \ {0}, ×, 1) = {∅, ℂ \ {0}}` (`main.tex:281`). -/
theorem recSet_nonzeroComplex : recSet (nonzeroSubmonoid ℂ) = {∅, Set.univ} :=
  @recSet_of_isArbitrarilyDivisible_group (nonzeroSubmonoid ℂ) instGroupNonzeroComplex
    isArbitrarilyDivisible_nonzeroComplex

/-- Remark `rem:rec-reals-and-complex-under-multipication` (`main.tex:283`):
`Rec(ℝ, ×, 1) = {∅, {0}, ℝ_{<0}, ℝ_{≤0}, ℝ_{>0}, ℝ_{≥0}, ℝ \ {0}, ℝ}`. -/
theorem recSet_real_mul :
    recSet ℝ =
      {∅, {0}, {x : ℝ | x < 0}, {x : ℝ | x ≤ 0},
        {x : ℝ | 0 < x}, {x : ℝ | 0 ≤ x}, {x : ℝ | x ≠ 0}, Set.univ} := by
  ext X
  simp only [mem_recSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [isRecognizable_iff_pos_neg]
  have hpos : ∀ S : Set (posSubmonoid ℝ), IsRecognizable S ↔ S = ∅ ∨ S = Set.univ := by
    intro S
    have := Set.ext_iff.mp recSet_posReal S
    simpa [mem_recSet_iff] using this
  rw [hpos, hpos]
  constructor
  · rintro ⟨hp, hn⟩
    have mem_pos_empty : ∀ {x : ℝ}, 0 < x →
        ({p : posSubmonoid ℝ | (p : ℝ) ∈ X} = ∅) → x ∉ X := by
      intro x hx hE
      have h' : (⟨x, mem_posSubmonoid.mpr hx⟩ : posSubmonoid ℝ) ∉
          ({p : posSubmonoid ℝ | (p : ℝ) ∈ X}) := by rw [hE]; exact Set.notMem_empty _
      simpa only [Set.mem_ofPred_eq] using h'
    have mem_pos_univ : ∀ {x : ℝ}, 0 < x →
        ({p : posSubmonoid ℝ | (p : ℝ) ∈ X} = Set.univ) → x ∈ X := by
      intro x hx hU
      have h' : (⟨x, mem_posSubmonoid.mpr hx⟩ : posSubmonoid ℝ) ∈
          ({p : posSubmonoid ℝ | (p : ℝ) ∈ X}) := by rw [hU]; trivial
      simpa only [Set.mem_ofPred_eq] using h'
    have mem_neg_empty : ∀ {x : ℝ}, x < 0 →
        ({p : posSubmonoid ℝ | -(p : ℝ) ∈ X} = ∅) → x ∉ X := by
      intro x hx hE
      have h' : (⟨-x, mem_posSubmonoid.mpr (neg_pos.mpr hx)⟩ : posSubmonoid ℝ) ∉
          ({p : posSubmonoid ℝ | -(p : ℝ) ∈ X}) := by rw [hE]; exact Set.notMem_empty _
      simpa only [Set.mem_ofPred_eq, neg_neg] using h'
    have mem_neg_univ : ∀ {x : ℝ}, x < 0 →
        ({p : posSubmonoid ℝ | -(p : ℝ) ∈ X} = Set.univ) → x ∈ X := by
      intro x hx hU
      have h' : (⟨-x, mem_posSubmonoid.mpr (neg_pos.mpr hx)⟩ : posSubmonoid ℝ) ∈
          ({p : posSubmonoid ℝ | -(p : ℝ) ∈ X}) := by rw [hU]; trivial
      simpa only [Set.mem_ofPred_eq, neg_neg] using h'
    by_cases h0 : (0 : ℝ) ∈ X
    · rcases hp with hp | hp <;> rcases hn with hn | hn
      · right; left
        ext x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [mem_neg_empty hx hn, hx.ne]
        · simp [h0]
        · simp [mem_pos_empty hx hp, hx.ne']
      · right; right; right; left
        ext x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [mem_neg_univ hx hn, hx.le]
        · simp [h0]
        · simp [mem_pos_empty hx hp, not_le.mpr hx]
      · right; right; right; right; right; left
        ext x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [mem_neg_empty hx hn, not_le.mpr hx]
        · simp [h0]
        · simp [mem_pos_univ hx hp, hx.le]
      · right; right; right; right; right; right; right
        ext x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [mem_neg_univ hx hn]
        · simp [h0]
        · simp [mem_pos_univ hx hp]
    · rcases hp with hp | hp <;> rcases hn with hn | hn
      · left
        ext x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [mem_neg_empty hx hn]
        · simp [h0]
        · simp [mem_pos_empty hx hp]
      · right; right; left
        ext x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [mem_neg_univ hx hn, hx]
        · simp [h0]
        · simp [mem_pos_empty hx hp, not_lt.mpr hx.le]
      · right; right; right; right; left
        ext x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [mem_neg_empty hx hn, not_lt.mpr hx.le]
        · simp [h0]
        · simp [mem_pos_univ hx hp, hx]
      · right; right; right; right; right; right; left
        ext x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [mem_neg_univ hx hn, hx.ne]
        · simp [h0]
        · simp [mem_pos_univ hx hp, hx.ne']
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · refine ⟨Or.inl ?_, Or.inl ?_⟩
      · ext p; simp [(mem_posSubmonoid.mp p.prop).ne']
      · ext p; simp [neg_eq_zero, (mem_posSubmonoid.mp p.prop).ne']
    · refine ⟨Or.inl ?_, Or.inr ?_⟩
      · ext p; simp [not_lt.mpr (mem_posSubmonoid.mp p.prop).le]
      · ext p; simp [mem_posSubmonoid.mp p.prop]
    · refine ⟨Or.inl ?_, Or.inr ?_⟩
      · ext p; simp [not_le.mpr (mem_posSubmonoid.mp p.prop)]
      · ext p; simp [(mem_posSubmonoid.mp p.prop).le]
    · refine ⟨Or.inr ?_, Or.inl ?_⟩
      · ext p; simp [mem_posSubmonoid.mp p.prop]
      · ext p; simp [(mem_posSubmonoid.mp p.prop).le]
    · refine ⟨Or.inr ?_, Or.inl ?_⟩
      · ext p; simp [(mem_posSubmonoid.mp p.prop).le]
      · ext p; simp [mem_posSubmonoid.mp p.prop]
    · refine ⟨Or.inr ?_, Or.inr ?_⟩
      · ext p; simp [(mem_posSubmonoid.mp p.prop).ne']
      · ext p; simp [(mem_posSubmonoid.mp p.prop).ne']
    · exact ⟨Or.inr rfl, Or.inr rfl⟩

/-- Remark `rem:rec-reals-and-complex-under-multipication` (`main.tex:284`):
`Rec(ℂ, ×, 1) = {∅, {0}, ℂ \ {0}, ℂ}`. -/
theorem recSet_complex_mul :
    recSet ℂ = {∅, {0}, {z : ℂ | z ≠ 0}, Set.univ} := by
  ext X
  simp only [mem_recSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [isRecognizable_iff_nonzero]
  have hnz : ∀ S : Set (nonzeroSubmonoid ℂ), IsRecognizable S ↔ S = ∅ ∨ S = Set.univ := by
    intro S
    have := Set.ext_iff.mp recSet_nonzeroComplex S
    simpa [mem_recSet_iff] using this
  rw [hnz]
  constructor
  · intro h
    by_cases h0 : (0 : ℂ) ∈ X
    · rcases h with h | h
      · right; left
        ext z
        by_cases hz : z = 0
        · subst hz; simp [h0]
        · have hz' : (⟨z, mem_nonzeroSubmonoid.mpr hz⟩ : nonzeroSubmonoid ℂ) ∉
              ({w : nonzeroSubmonoid ℂ | (w : ℂ) ∈ X}) := by rw [h]; exact Set.notMem_empty _
          simp only [Set.mem_ofPred_eq] at hz'
          simp [hz', hz]
      · right; right; right
        ext z
        by_cases hz : z = 0
        · subst hz; simp [h0]
        · have hz' : (⟨z, mem_nonzeroSubmonoid.mpr hz⟩ : nonzeroSubmonoid ℂ) ∈
              ({w : nonzeroSubmonoid ℂ | (w : ℂ) ∈ X}) := by rw [h]; trivial
          simp only [Set.mem_ofPred_eq] at hz'
          simp [hz']
    · rcases h with h | h
      · left
        ext z
        by_cases hz : z = 0
        · subst hz; simp [h0]
        · have hz' : (⟨z, mem_nonzeroSubmonoid.mpr hz⟩ : nonzeroSubmonoid ℂ) ∉
              ({w : nonzeroSubmonoid ℂ | (w : ℂ) ∈ X}) := by rw [h]; exact Set.notMem_empty _
          simp only [Set.mem_ofPred_eq] at hz'
          simp [hz']
      · right; right; left
        ext z
        by_cases hz : z = 0
        · subst hz; simp [h0]
        · have hz' : (⟨z, mem_nonzeroSubmonoid.mpr hz⟩ : nonzeroSubmonoid ℂ) ∈
              ({w : nonzeroSubmonoid ℂ | (w : ℂ) ∈ X}) := by rw [h]; trivial
          simp only [Set.mem_ofPred_eq] at hz'
          simp [hz', hz]
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · left; ext z; simp [mem_nonzeroSubmonoid.mp z.prop]
    · right; ext z; simp [mem_nonzeroSubmonoid.mp z.prop]
    · exact Or.inr rfl

/-! ### Lemma `lem:infinitely-generated-rec-morphism` and Proposition `prop:pi-tilde-rec` -/

/-- Lemma `lem:infinitely-generated-rec-morphism` (`main.tex:292-305`):
any morphism `φ : A* → M` into a finite monoid `M` factors through the projection
`π_~ : A* → (A / ~)*` of a finite-index equivalence relation `~` on `A`.
(Stated for any alphabet `A`, generalizing infinite alphabets.) -/
theorem exists_quotient_factorization_freeMonoid {A M : Type*} [Monoid M] [Finite M]
    (φ : FreeMonoid A →* M) :
    ∃ (s : Setoid A), Finite (Quotient s) ∧
      ∃ (ψ : FreeMonoid (Quotient s) →* M),
        φ = ψ.comp (FreeMonoid.map (Quotient.mk' (s := s))) := by
  let s : Setoid A := Setoid.ker (fun a : A ↦ φ (FreeMonoid.of a))
  have hfin : Finite (Quotient s) :=
    Finite.of_equiv _ (Setoid.quotientKerEquivRange (fun a : A ↦ φ (FreeMonoid.of a))).symm
  let f : Quotient s → M := Quotient.lift (fun a : A ↦ φ (FreeMonoid.of a)) (fun _ _ h ↦ h)
  let ψ : FreeMonoid (Quotient s) →* M := FreeMonoid.lift f
  refine ⟨s, hfin, ψ, ?_⟩
  apply FreeMonoid.hom_eq
  intro a
  simp only [MonoidHom.comp_apply, FreeMonoid.map_of, ψ, FreeMonoid.lift_eval_of, f]
  rfl

/-- Proposition `prop:pi-tilde-rec` (`main.tex:307-319`):
if `X ∈ Rec(A*)`, there exists a finite-index equivalence relation `~` on `A` such that
`X = π_~⁻¹(π_~(X))` and `π_~(X) ∈ Rec((A / ~)*)`. -/
theorem exists_finite_index_setoid_freeMonoid {A : Type*} {X : Set (FreeMonoid A)}
    (hX : IsRecognizable X) :
    ∃ (s : Setoid A), Finite (Quotient s) ∧
      X = (FreeMonoid.map (Quotient.mk' (s := s))) ⁻¹'
        ((FreeMonoid.map (Quotient.mk' (s := s))) '' X) ∧
      IsRecognizable ((FreeMonoid.map (Quotient.mk' (s := s))) '' X) := by
  rcases isRecognizable_iff_exists_monoid.mp hX with ⟨M, _, _, φ, T, rfl⟩
  obtain ⟨s, hfin, ψ, hφ⟩ := exists_quotient_factorization_freeMonoid φ
  let π : FreeMonoid A →* FreeMonoid (Quotient s) := FreeMonoid.map (Quotient.mk' (s := s))
  have hsurj : Function.Surjective π := by
    intro w
    have hl : ∀ l : List (Quotient s), ∃ u : FreeMonoid A, π u = FreeMonoid.ofList l := by
      intro l
      induction l with
      | nil => exact ⟨1, map_one π⟩
      | cons hd tl ih =>
        obtain ⟨a, rfl⟩ := Quotient.exists_rep hd
        obtain ⟨u, hu⟩ := ih
        refine ⟨FreeMonoid.of a * u, ?_⟩
        rw [map_mul, hu]
        rfl
    exact hl (FreeMonoid.toList w)
  have hsat : φ ⁻¹' T = π ⁻¹' (π '' (φ ⁻¹' T)) := by
    ext w
    constructor
    · intro hw
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w', hw', hww'⟩
      have h1 : φ w = ψ (π w) := by rw [hφ]; rfl
      have h2 : φ w' = ψ (π w') := by rw [hφ]; rfl
      have h3 : φ w = φ w' := by rw [h1, h2, hww']
      simpa [Set.mem_preimage, h3] using hw'
  have himg : π '' (φ ⁻¹' T) = ψ ⁻¹' T := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      have : ψ (π w) = φ w := by rw [hφ]; rfl
      simpa [Set.mem_preimage, this] using hw
    · intro hv
      obtain ⟨w, rfl⟩ := hsurj v
      refine ⟨w, ?_, rfl⟩
      have : φ w = ψ (π w) := by rw [hφ]; rfl
      simpa [Set.mem_preimage, this] using hv
  refine ⟨s, hfin, hsat, ?_⟩
  rw [himg]
  exact isRecognizable_of_finite_monoid ψ T

/-- Commutative counterpart of Lemma `lem:infinitely-generated-rec-morphism` for the free
commutative monoid `A →₀ ℕ` (`main.tex:344-350`). -/
theorem exists_quotient_factorization_finsupp_nat {A M : Type*} [AddMonoid M] [Finite M]
    (φ : (A →₀ ℕ) →+ M) :
    ∃ (s : Setoid A), Finite (Quotient s) ∧
      ∃ (ψ : (Quotient s →₀ ℕ) →+ M),
        φ = ψ.comp (Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))) := by
  let R := AddMonoidHom.mrange φ
  let instComm : AddCommMonoid R :=
    { (inferInstance : AddMonoid R) with
      add_comm := fun ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ ↦ by
        apply Subtype.ext
        change φ x + φ y = φ y + φ x
        rw [← map_add, ← map_add, add_comm] }
  let φ' : (A →₀ ℕ) →+ R := φ.mrangeRestrict
  let s : Setoid A := Setoid.ker (fun a : A ↦ φ' (Finsupp.single a 1))
  have hfin : Finite (Quotient s) :=
    Finite.of_equiv _ (Setoid.quotientKerEquivRange (fun a : A ↦ φ' (Finsupp.single a 1))).symm
  let gen : Quotient s → ℕ →+ R := fun q ↦
    { toFun := fun n ↦ n • Quotient.lift (fun a : A ↦ φ' (Finsupp.single a 1)) (fun _ _ h ↦ h) q
      map_zero' := zero_nsmul _
      map_add' := fun m n ↦ add_nsmul _ m n }
  let ψ' : (Quotient s →₀ ℕ) →+ R := @Finsupp.liftAddHom (Quotient s) ℕ R _ instComm gen
  let ψ : (Quotient s →₀ ℕ) →+ M := R.subtype.comp ψ'
  refine ⟨s, hfin, ψ, ?_⟩
  apply Finsupp.addHom_ext
  intro a n
  change φ (Finsupp.single a n) =
    (R.subtype (ψ' (Finsupp.mapDomain (Quotient.mk' (s := s)) (Finsupp.single a n))))
  rw [Finsupp.mapDomain_single]
  have hψ' : ψ' (Finsupp.single (Quotient.mk' (s := s) a) n) =
      n • φ' (Finsupp.single a 1) := by
    change (@Finsupp.liftAddHom (Quotient s) ℕ R _ instComm gen)
      (Finsupp.single (Quotient.mk' (s := s) a) n) = _
    rw [Finsupp.liftAddHom_apply_single]
    rfl
  rw [hψ', map_nsmul]
  change φ (Finsupp.single a n) = n • φ (Finsupp.single a 1)
  rw [← map_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Commutative counterpart of Proposition `prop:pi-tilde-rec` for `A →₀ ℕ`
(`main.tex:344-350, 365`). -/
theorem exists_finite_index_setoid_finsupp_nat {A : Type*} {X : Set (A →₀ ℕ)}
    (hX : IsAddRecognizable X) :
    ∃ (s : Setoid A), Finite (Quotient s) ∧
      X = (Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))) ⁻¹'
        ((Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))) '' X) := by
  rcases isAddRecognizable_iff_exists_addMonoid.mp hX with ⟨M, _, _, φ, T, rfl⟩
  obtain ⟨s, hfin, ψ, hφ⟩ := exists_quotient_factorization_finsupp_nat φ
  let π : (A →₀ ℕ) →+ (Quotient s →₀ ℕ) :=
    Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))
  refine ⟨s, hfin, ?_⟩
  ext σ
  constructor
  · intro hσ
    exact ⟨σ, hσ, rfl⟩
  · rintro ⟨τ, hτ, hστ⟩
    have h1 : φ σ = ψ (π σ) := by rw [hφ]; rfl
    have h2 : φ τ = ψ (π τ) := by rw [hφ]; rfl
    have h3 : φ σ = φ τ := by rw [h1, h2, hστ]
    simpa [Set.mem_preimage, h3] using hτ

/-- Helper constructing an additive homomorphism `ℤ →+ R` from an invertible element in a
commutative additive monoid `R`. -/
private def intHomOfAddInv {R : Type*} [AddCommMonoid R] (v v' : R) (hvv' : v + v' = 0) :
    ℤ →+ R where
  toFun k := match k with
    | Int.ofNat n => n • v
    | Int.negSucc n => (n + 1) • v'
  map_zero' := zero_nsmul v
  map_add' := by
    have hcancel : ∀ a b : ℕ, a • v + b • v' =
        if b ≤ a then (a - b) • v else (b - a) • v' := by
      intro a
      induction a with
      | zero =>
        intro b
        cases b with
        | zero => simp
        | succ b => simp
      | succ a ih =>
        intro b
        cases b with
        | zero => simp
        | succ b =>
          have hstep : (a + 1) • v + (b + 1) • v' = a • v + b • v' := by
            calc
              (a + 1) • v + (b + 1) • v' = (a • v + v) + (b • v' + v') := by
                rw [add_nsmul, add_nsmul, one_nsmul, one_nsmul]
              _ = (a • v + b • v') + (v + v') := by abel
              _ = a • v + b • v' := by rw [hvv', add_zero]
          rw [hstep, ih b]
          by_cases h : b ≤ a
          · have h' : b + 1 ≤ a + 1 := by omega
            have hsub : a + 1 - (b + 1) = a - b := by omega
            simp [h, h', hsub]
          · have h' : ¬ b + 1 ≤ a + 1 := by omega
            have hsub : b + 1 - (a + 1) = b - a := by omega
            simp [h, h', hsub]
    intro x y
    cases x with
    | ofNat a =>
      cases y with
      | ofNat b =>
        change (a + b) • v = a • v + b • v
        exact add_nsmul v a b
      | negSucc b =>
        rw [hcancel a (b + 1)]
        by_cases h : b + 1 ≤ a
        · have heq : (Int.ofNat a + Int.negSucc b) = Int.ofNat (a - (b + 1)) := by
            change (a : ℤ) + (-((b : ℤ) + 1)) = ((a - (b + 1) : ℕ) : ℤ)
            omega
          rw [heq]
          simp only [h, ite_true]
        · have heq : (Int.ofNat a + Int.negSucc b) = Int.negSucc (b - a) := by
            change (a : ℤ) + (-((b : ℤ) + 1)) = -(((b - a : ℕ) : ℤ) + 1)
            omega
          have hsub : b - a + 1 = b + 1 - a := by omega
          rw [heq]
          simp only [h, ite_false]
          change (b - a + 1) • v' = (b + 1 - a) • v'
          rw [hsub]
    | negSucc a =>
      cases y with
      | ofNat b =>
        rw [add_comm ((a + 1) • v') (b • v), hcancel b (a + 1)]
        by_cases h : a + 1 ≤ b
        · have heq : (Int.negSucc a + Int.ofNat b) = Int.ofNat (b - (a + 1)) := by
            change (-((a : ℤ) + 1)) + (b : ℤ) = ((b - (a + 1) : ℕ) : ℤ)
            omega
          rw [heq]
          simp only [h, ite_true]
        · have heq : (Int.negSucc a + Int.ofNat b) = Int.negSucc (a - b) := by
            change (-((a : ℤ) + 1)) + (b : ℤ) = -(((a - b : ℕ) : ℤ) + 1)
            omega
          have hsub : a - b + 1 = a + 1 - b := by omega
          rw [heq]
          simp only [h, ite_false]
          change (a - b + 1) • v' = (a + 1 - b) • v'
          rw [hsub]
      | negSucc b =>
        have heq : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
          change (-((a : ℤ) + 1)) + (-((b : ℤ) + 1)) = -(((a + b + 1 : ℕ) : ℤ) + 1)
          omega
        rw [heq]
        change (a + b + 1 + 1) • v' = (a + 1) • v' + (b + 1) • v'
        have hsum : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
        rw [hsum, add_nsmul]

/-- Free-abelian-group counterpart of Lemma `lem:infinitely-generated-rec-morphism` for
`A →₀ ℤ` (`main.tex:386-392`). -/
theorem exists_quotient_factorization_finsupp_int {A M : Type*} [AddMonoid M] [Finite M]
    (φ : (A →₀ ℤ) →+ M) :
    ∃ (s : Setoid A), Finite (Quotient s) ∧
      ∃ (ψ : (Quotient s →₀ ℤ) →+ M),
        φ = ψ.comp (Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))) := by
  let R := AddMonoidHom.mrange φ
  let instComm : AddCommMonoid R :=
    { (inferInstance : AddMonoid R) with
      add_comm := fun ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ ↦ by
        apply Subtype.ext
        change φ x + φ y = φ y + φ x
        rw [← map_add, ← map_add, add_comm] }
  let φ' : (A →₀ ℤ) →+ R := φ.mrangeRestrict
  have hneg_eq : ∀ a b : A, φ' (Finsupp.single a 1) = φ' (Finsupp.single b 1) →
      φ' (Finsupp.single a (-1)) = φ' (Finsupp.single b (-1)) := by
    intro a b hab
    have ha : φ' (Finsupp.single a 1) + φ' (Finsupp.single a (-1)) = 0 := by
      rw [← map_add, ← Finsupp.single_add]; simp
    have hb : φ' (Finsupp.single b 1) + φ' (Finsupp.single b (-1)) = 0 := by
      rw [← map_add, ← Finsupp.single_add]; simp
    calc
      φ' (Finsupp.single a (-1)) = φ' (Finsupp.single a (-1)) + 0 := (add_zero _).symm
      _ = φ' (Finsupp.single a (-1)) +
          (φ' (Finsupp.single b 1) + φ' (Finsupp.single b (-1))) := by rw [hb]
      _ = (φ' (Finsupp.single a (-1)) + φ' (Finsupp.single a 1)) +
          φ' (Finsupp.single b (-1)) := by rw [← hab, add_assoc]
      _ = (φ' (Finsupp.single a 1) + φ' (Finsupp.single a (-1))) +
          φ' (Finsupp.single b (-1)) := by
        rw [@add_comm R instComm.toAddCommMagma
          (φ' (Finsupp.single a (-1))) (φ' (Finsupp.single a 1))]
      _ = 0 + φ' (Finsupp.single b (-1)) := by rw [ha]
      _ = φ' (Finsupp.single b (-1)) := zero_add _
  let s : Setoid A := Setoid.ker (fun a : A ↦ φ' (Finsupp.single a 1))
  have hfin : Finite (Quotient s) :=
    Finite.of_equiv _ (Setoid.quotientKerEquivRange (fun a : A ↦ φ' (Finsupp.single a 1))).symm
  let vPos : Quotient s → R :=
    Quotient.lift (fun a : A ↦ φ' (Finsupp.single a 1)) (fun _ _ h ↦ h)
  let vNeg : Quotient s → R :=
    Quotient.lift (fun a : A ↦ φ' (Finsupp.single a (-1))) hneg_eq
  have hv_inv : ∀ q : Quotient s, vPos q + vNeg q = 0 := fun q ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    change φ' (Finsupp.single a 1) + φ' (Finsupp.single a (-1)) = 0
    rw [← map_add, ← Finsupp.single_add]
    simp
  let gen : Quotient s → ℤ →+ R := fun q ↦
    @intHomOfAddInv R instComm (vPos q) (vNeg q) (hv_inv q)
  let ψ' : (Quotient s →₀ ℤ) →+ R := @Finsupp.liftAddHom (Quotient s) ℤ R _ instComm gen
  let ψ : (Quotient s →₀ ℤ) →+ M := R.subtype.comp ψ'
  refine ⟨s, hfin, ψ, ?_⟩
  apply Finsupp.addHom_ext
  intro a k
  change φ (Finsupp.single a k) =
    R.subtype (ψ' (Finsupp.mapDomain (Quotient.mk' (s := s)) (Finsupp.single a k)))
  rw [Finsupp.mapDomain_single]
  have hψ' : ψ' (Finsupp.single (Quotient.mk' (s := s) a) k) =
      gen (Quotient.mk' (s := s) a) k := by
    change (@Finsupp.liftAddHom (Quotient s) ℤ R _ instComm gen)
      (Finsupp.single (Quotient.mk' (s := s) a) k) = _
    rw [Finsupp.liftAddHom_apply_single]
  rw [hψ']
  have heq : φ' (Finsupp.single a k) = gen (Quotient.mk' (s := s) a) k := by
    cases k with
    | ofNat n =>
      change φ' (Finsupp.single a (n : ℤ)) = n • φ' (Finsupp.single a 1)
      rw [← map_nsmul, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    | negSucc n =>
      change φ' (Finsupp.single a (Int.negSucc n)) = (n + 1) • φ' (Finsupp.single a (-1))
      rw [← map_nsmul, Finsupp.smul_single, nsmul_eq_mul]
      congr 2
      change -((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) * (-1)
      omega
  rw [← heq]
  rfl

/-- Free-abelian-group counterpart of Proposition `prop:pi-tilde-rec` for `A →₀ ℤ`
(`main.tex:386-392, 404`). -/
theorem exists_finite_index_setoid_finsupp_int {A : Type*} {X : Set (A →₀ ℤ)}
    (hX : IsAddRecognizable X) :
    ∃ (s : Setoid A), Finite (Quotient s) ∧
      X = (Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))) ⁻¹'
        ((Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))) '' X) := by
  rcases isAddRecognizable_iff_exists_addMonoid.mp hX with ⟨M, _, _, φ, T, rfl⟩
  obtain ⟨s, hfin, ψ, hφ⟩ := exists_quotient_factorization_finsupp_int φ
  let π : (A →₀ ℤ) →+ (Quotient s →₀ ℤ) :=
    Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))
  refine ⟨s, hfin, ?_⟩
  ext σ
  constructor
  · intro hσ
    exact ⟨σ, hσ, rfl⟩
  · rintro ⟨τ, hτ, hστ⟩
    have h1 : φ σ = ψ (π σ) := by rw [hφ]; rfl
    have h2 : φ τ = ψ (π τ) := by rw [hφ]; rfl
    have h3 : φ σ = φ τ := by rw [h1, h2, hστ]
    simpa [Set.mem_preimage, h3] using hτ

/-! ### Remark `rem:rec-infinite-generated-free-monoid-uncountable` (`main.tex:321-324`) -/

/-- The three-element commutative monoid `M₃ = ⟨{0_M, 1_M, p} | p^2 = 0_M⟩` from Remark
`rem:rec-infinite-generated-free-monoid-uncountable` (`main.tex:322`). -/
inductive MonoidM3 : Type
  | one
  | gen
  | zero
  deriving DecidableEq

instance instFiniteMonoidM3 : Finite MonoidM3 :=
  Finite.of_equiv (Fin 3)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => MonoidM3.one
        | ⟨1, _⟩ => MonoidM3.gen
        | ⟨2, _⟩ => MonoidM3.zero
      invFun := fun x ↦ match x with
        | MonoidM3.one => ⟨0, by decide⟩
        | MonoidM3.gen => ⟨1, by decide⟩
        | MonoidM3.zero => ⟨2, by decide⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance instOneMonoidM3 : One MonoidM3 := ⟨MonoidM3.one⟩

instance instMulMonoidM3 : Mul MonoidM3 :=
  ⟨fun x y ↦ match x, y with
    | MonoidM3.one, y => y
    | x, MonoidM3.one => x
    | _, _ => MonoidM3.zero⟩

instance instCommMonoidMonoidM3 : CommMonoid MonoidM3 where
  one_mul x := rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl

/-- In `MonoidM3`, `p * p = 0_M`. -/
@[simp]
theorem monoidM3_gen_mul_gen : MonoidM3.gen * MonoidM3.gen = MonoidM3.zero :=
  rfl

/-- `MonoidM3.zero` is a zero of `MonoidM3`. -/
theorem isMonoidZero_monoidM3_zero : IsMonoidZero MonoidM3.zero := by
  rw [isMonoidZero_iff]
  intro m
  cases m <;> exact ⟨rfl, rfl⟩

/-- Remark `rem:rec-infinite-generated-free-monoid-uncountable` (`main.tex:322`):
for any subset `S ⊆ A`, the set of single-letter words `{of a | a ∈ S}` is recognized by
`MonoidM3`. -/
theorem isRecognizedBy_monoidM3_of_image {A : Type*} (S : Set A) :
    IsRecognizedBy MonoidM3 (FreeMonoid.of '' S) := by
  classical
  rw [isRecognizedBy_iff]
  let f : A → MonoidM3 := fun a ↦ if a ∈ S then MonoidM3.gen else MonoidM3.zero
  let φ : FreeMonoid A →* MonoidM3 := FreeMonoid.lift f
  refine ⟨φ, {MonoidM3.gen}, ?_⟩
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
  cases hlist : FreeMonoid.toList w with
  | nil =>
    have hw : w = 1 := by
      have := congrArg FreeMonoid.ofList hlist
      simpa using this
    subst hw
    simp only [map_one]
    constructor
    · intro h
      change MonoidM3.one = MonoidM3.gen at h
      cases h
    · rintro ⟨a, _, ha⟩
      have hlen := congrArg (fun u : FreeMonoid A ↦ (FreeMonoid.toList u).length) ha
      simp at hlen
  | cons a tl =>
    cases tl with
    | nil =>
      have hw : w = FreeMonoid.of a := by
        have := congrArg FreeMonoid.ofList hlist
        simpa using this
      subst hw
      have hφa : φ (FreeMonoid.of a) = f a := FreeMonoid.lift_eval_of f a
      rw [hφa]
      by_cases ha : a ∈ S
      · simp only [f, ha, ite_true, true_iff]
        exact ⟨a, ha, rfl⟩
      · simp only [f, ha, ite_false]
        constructor
        · intro h; cases h
        · rintro ⟨x, hx, hxa⟩
          exact absurd (FreeMonoid.of_injective hxa ▸ hx) ha
    | cons b rest =>
      have hw : w = FreeMonoid.of a * (FreeMonoid.of b * FreeMonoid.ofList rest) := by
        have := congrArg FreeMonoid.ofList hlist
        simpa using this
      have hzero : φ w = MonoidM3.zero := by
        rw [hw, map_mul, map_mul]
        change f a * (f b * φ (FreeMonoid.ofList rest)) = MonoidM3.zero
        have hfa : f a = MonoidM3.gen ∨ f a = MonoidM3.zero := by
          by_cases ha : a ∈ S <;> simp [f, ha]
        have hfb : f b = MonoidM3.gen ∨ f b = MonoidM3.zero := by
          by_cases hb : b ∈ S <;> simp [f, hb]
        rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;>
          cases φ (FreeMonoid.ofList rest) <;> simp [h1, h2] <;> rfl
      rw [hzero]
      constructor
      · intro h; cases h
      · rintro ⟨c, _, hc⟩
        have hlen := congrArg (fun u : FreeMonoid A ↦ (FreeMonoid.toList u).length) hc
        rw [hlist] at hlen
        simp at hlen

/-- Remark `rem:rec-infinite-generated-free-monoid-uncountable` (`main.tex:321-324`):
for any infinite alphabet `A`, the collection `Rec(A*)` is uncountable. -/
theorem uncountable_recSet_freeMonoid {A : Type*} [Infinite A] :
    ¬ (recSet (FreeMonoid A)).Countable := by
  intro hcount
  let emb : Set A → recSet (FreeMonoid A) := fun S ↦
    ⟨FreeMonoid.of '' S, by
      rw [mem_recSet_iff]
      rcases isRecognizedBy_iff.mp (isRecognizedBy_monoidM3_of_image S) with ⟨φ, T, hT⟩
      exact hT ▸ isRecognizable_of_finite_monoid φ T⟩
  have hinj : Function.Injective emb := by
    intro S₁ S₂ h
    have hset : FreeMonoid.of '' S₁ = FreeMonoid.of '' S₂ := congrArg Subtype.val h
    exact (Set.image_injective.mpr FreeMonoid.of_injective) hset
  have _instCount : Countable (recSet (FreeMonoid A)) := hcount.to_subtype
  have hSetCount : Countable (Set A) := Function.Injective.countable hinj
  have hNatEmb : ℕ ↪ A := Infinite.natEmbedding A
  have hSetNatInj : Function.Injective (fun T : Set ℕ ↦ hNatEmb '' T) :=
    Set.image_injective.mpr hNatEmb.injective
  have hSetNatCount : Countable (Set ℕ) := Function.Injective.countable hSetNatInj
  obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
  let g : ℕ → Set ℕ := Function.invFun f
  let D : Set ℕ := {n : ℕ | n ∉ g n}
  have hD : g (f D) = D := Function.leftInverse_invFun hf D
  have hcontra : f D ∈ D ↔ f D ∉ D := by
    change f D ∉ g (f D) ↔ f D ∉ D
    rw [hD]
  exact iff_not_self hcontra

end Papers.arxiv_2502_07314
