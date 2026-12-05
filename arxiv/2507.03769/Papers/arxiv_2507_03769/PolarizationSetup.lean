module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RepresentationTheory.Character
public import Papers.arxiv_2507_03769.CoadjointOrbits
public import Papers.arxiv_2507_03769.OrderedPartitions
public import Papers.arxiv_2507_03769.TwoDiagonalGroup

import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.AddCharacter.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Orbit-Method Polarization Setup: Additive Characters, Master Equation, and Basic Stabilizers

For a finite field `Fq` and a nontrivial complex additive character `e : AddChar Fq ℂ`, this module
establishes:
1. Finite-field additive character orthogonality and parameterizations `Fq ≃ AddChar Fq ℂ` and
   `Fqˣ ≃ {ψ : AddChar Fq ℂ // ψ ≠ 1}` (hence `|Fq| - 1` nontrivial characters).
2. The abstract Master Equation `s t * g = h' * s t'` on right cosets `RightCosets H`, unique
   coset factorization, induced polarization representations `masterEquationRep H ρ s hs`, and
   equivalence under change of section `s`.
3. Coadjoint stabilizers `coadjointStabilizer F` and `coadjointStabilizerLieSubalgebra F` for basic
   functionals in both even and odd `n`, their inclusion into the commutative normal polarization
   subgroup `basicPolarizationSubgroup n K` (and abelian Lie subalgebra
   `basicPolarizationLieSubalgebra n K`), and the polarization dimension identities in both group
   cardinality and Lie-algebra `finrank`.

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- `addChar_apply_isUnit`, `addChar_apply_ne_zero`, `addChar_apply_pow_ringChar`,
  `sum_addChar_mul`, `addCharMulShiftEquiv`, `nontrivialAddCharEquiv`,
  `unitsEquivNontrivialAddChar`, `canonicalAddChar`, `exists_nontrivial_addChar`,
  `natCard_nontrivialAddChar`
- `RightCosets`, `rightCoset_factorization_existsUnique`, `rightCosetProdEquiv`,
  `masterNextCoset`, `masterCocycle`, `masterEquation_existsUnique`, `masterEquationRep`,
  `masterEquationRepSectionEquiv`, `masterEquationRep_nonempty_equiv`
- `coadjointStabilizer`, `mem_coadjointStabilizer_basicEven_iff`, `oddStabilizerAlpha`,
  `oddStabilizerAlpha_injective`, `mem_coadjointStabilizer_dualElem_iff_of_odd`,
  `coadjointStabilizerLieSubalgebra`
- `basicPolarizationSubgroup`, `basicPolarizationLieSubalgebra`,
  `coadjointStabilizer_le_basicPolarizationSubgroup`, `natCard_basicPolarizationSubgroup_sq_eq`,
  `two_mul_finrank_basicPolarizationLieSubalgebra_eq`

## Source correspondence

- `twodiagonal5new.tex` (`arXiv:2507.03769v1`):
  - Section 4 introduction, lines 649–658 & line 975.
  - Section 4.1, lines 659–670: Master Equation & polarization representation.
  - Sections 4.2.1 & 4.2.2, lines 673–1120: basic coadjoint stabilizers and polarization.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2507_03769

/-! ### 1. Finite-Field Additive Characters Into `ℂ` -/

section FiniteFieldAddChar
variable {Fq : Type*} [Field Fq]

/-- Every value `e x` of a complex additive character `e : AddChar Fq ℂ` is a unit in `ℂ`. -/
theorem addChar_apply_isUnit (e : AddChar Fq ℂ) (x : Fq) : IsUnit (e x) := e.val_isUnit x
/-- Every value `e x` of a complex additive character `e : AddChar Fq ℂ` is nonzero. -/
theorem addChar_apply_ne_zero (e : AddChar Fq ℂ) (x : Fq) : e x ≠ 0 := (e.val_isUnit x).ne_zero
/-- Every value `e x` of `e : AddChar Fq ℂ` satisfies `(e x) ^ ringChar Fq = 1`. -/
theorem addChar_apply_pow_ringChar (e : AddChar Fq ℂ) (x : Fq) : (e x) ^ ringChar Fq = 1 := by
  rw [← e.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]
/-- Converting `e : AddChar Fq ℂ` into a multiplicative homomorphism `Multiplicative Fq →* ℂˣ`. -/
noncomputable def addCharUnitsHom (e : AddChar Fq ℂ) : Multiplicative Fq →* ℂˣ where
  toFun x := Units.mk0 (e (Multiplicative.toAdd x)) (addChar_apply_ne_zero e _)
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext <| by
    change e (Multiplicative.toAdd x + Multiplicative.toAdd y) = _
    simp [AddChar.map_add_eq_mul]
@[simp, grind =] theorem coe_addCharUnitsHom_apply (e : AddChar Fq ℂ) (x : Multiplicative Fq) :
    (addCharUnitsHom e x : ℂ) = e (Multiplicative.toAdd x) := by rfl
/-- For a nontrivial `e : AddChar Fq ℂ`, `e.mulShift α` is nontrivial iff `α ≠ 0`. -/
@[simp, grind =] theorem mulShift_ne_one_iff {e : AddChar Fq ℂ} (he : e ≠ 1) (α : Fq) :
    e.mulShift α ≠ 1 ↔ α ≠ 0 :=
  ⟨fun h h0 ↦ h (by simp [h0]), fun hα ↦ AddChar.IsPrimitive.of_ne_one he hα⟩

/-- Character-sum orthogonality over a finite field: for `e ≠ 1` and `γ : Fq`,
`∑ t : Fq, e (t * γ)` equals `|Fq|` when `γ = 0` and `0` otherwise. -/
theorem sum_addChar_mul [Fintype Fq] [DecidableEq Fq] {e : AddChar Fq ℂ} (he : e ≠ 1) (γ : Fq) :
    (∑ t : Fq, e (t * γ)) = if γ = 0 then (Fintype.card Fq : ℂ) else 0 := by
  split_ifs with hγ
  · simp [hγ]
  · have hsum := AddChar.sum_eq_zero_of_ne_one (AddChar.IsPrimitive.of_ne_one he hγ)
    simpa [AddChar.mulShift_apply, mul_comm] using hsum
/-- Left-multiplied variant of `sum_addChar_mul`. -/
theorem sum_addChar_mul_left [Fintype Fq] [DecidableEq Fq] {e : AddChar Fq ℂ} (he : e ≠ 1)
    (γ : Fq) : (∑ t : Fq, e (γ * t)) = if γ = 0 then (Fintype.card Fq : ℂ) else 0 := by
  simp_rw [mul_comm γ _]; exact sum_addChar_mul he γ

private theorem mulShift_bijective [Finite Fq] {e : AddChar Fq ℂ} (he : e ≠ 1) :
    Function.Bijective e.mulShift := by
  classical
  let _ := Fintype.ofFinite Fq
  refine ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one he), fun ψ ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hzero : ∀ α : Fq, (∑ x : Fq, ψ x * e (α * (-x))) = 0 := fun α ↦ by
    have hne : ψ * (e.mulShift α)⁻¹ ≠ 1 := fun heq ↦ hnot α (mul_inv_eq_one.mp heq).symm
    exact AddChar.sum_eq_zero_of_ne_one hne
  have htot : (∑ α : Fq, ∑ x : Fq, ψ x * e (α * (-x))) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ hzero α
  rw [Finset.sum_comm] at htot
  have hswap : (∑ x : Fq, ∑ α : Fq, ψ x * e (α * (-x))) = (Fintype.card Fq : ℂ) := by
    simp_rw [← Finset.mul_sum, sum_addChar_mul he]
    rw [Finset.sum_eq_single (0 : Fq)]
    · simp
    · intro x _ hx; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (neg_eq_zero.mp h0) hx, mul_zero]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero (htot.symm.trans hswap).symm

/-- Bijection `Fq ≃ AddChar Fq ℂ` given by `α ↦ e.mulShift α` (`ξ ↦ e (α * ξ)`). -/
noncomputable def addCharMulShiftEquiv [Finite Fq] {e : AddChar Fq ℂ} (he : e ≠ 1) :
    Fq ≃ AddChar Fq ℂ :=
  Equiv.ofBijective e.mulShift (mulShift_bijective he)
@[simp, grind =] theorem addCharMulShiftEquiv_apply [Finite Fq] {e : AddChar Fq ℂ} (he : e ≠ 1)
    (α : Fq) : addCharMulShiftEquiv he α = e.mulShift α := by rfl
theorem addCharMulShiftEquiv_apply_apply [Finite Fq] {e : AddChar Fq ℂ}
    (he : e ≠ 1) (α ξ : Fq) : addCharMulShiftEquiv he α ξ = e (α * ξ) := by rfl
/-- Bijection `{α : Fq // α ≠ 0} ≃ {ψ : AddChar Fq ℂ // ψ ≠ 1}` induced by `e.mulShift`. -/
noncomputable def nontrivialAddCharEquiv [Finite Fq] {e : AddChar Fq ℂ} (he : e ≠ 1) :
    {α : Fq // α ≠ 0} ≃ {ψ : AddChar Fq ℂ // ψ ≠ 1} where
  toFun α := ⟨addCharMulShiftEquiv he α.1, (mulShift_ne_one_iff he α.1).mpr α.2⟩
  invFun ψ := ⟨(addCharMulShiftEquiv he).symm ψ.1, fun h0 ↦ ψ.2 <| by
    have h1 := (addCharMulShiftEquiv he).apply_symm_apply ψ.1
    rw [h0, addCharMulShiftEquiv_apply, AddChar.mulShift_zero] at h1; exact h1.symm⟩
  left_inv α := Subtype.ext ((addCharMulShiftEquiv he).symm_apply_apply α.1)
  right_inv ψ := Subtype.ext ((addCharMulShiftEquiv he).apply_symm_apply ψ.1)
@[simp, grind =] theorem coe_nontrivialAddCharEquiv_apply [Finite Fq] {e : AddChar Fq ℂ}
    (he : e ≠ 1) (α : {α : Fq // α ≠ 0}) :
    (nontrivialAddCharEquiv he α : AddChar Fq ℂ) = e.mulShift α.1 := by rfl
/-- Bijection `Fqˣ ≃ {ψ : AddChar Fq ℂ // ψ ≠ 1}` labeling nontrivial additive characters by
`Fqˣ`. -/
noncomputable def unitsEquivNontrivialAddChar [Finite Fq] {e : AddChar Fq ℂ} (he : e ≠ 1) :
    Fqˣ ≃ {ψ : AddChar Fq ℂ // ψ ≠ 1} :=
  { toFun := fun u ↦ nontrivialAddCharEquiv he ⟨u.1, u.ne_zero⟩
    invFun := fun ψ ↦
      let a := (nontrivialAddCharEquiv he).symm ψ
      Units.mk0 a.1 a.2
    left_inv := fun u ↦ Units.ext <|
      congrArg Subtype.val ((nontrivialAddCharEquiv he).symm_apply_apply ⟨u.1, u.ne_zero⟩)
    right_inv := fun ψ ↦ (nontrivialAddCharEquiv he).apply_symm_apply ψ }
@[simp, grind =] theorem coe_unitsEquivNontrivialAddChar_apply [Finite Fq] {e : AddChar Fq ℂ}
    (he : e ≠ 1) (u : Fqˣ) :
    (unitsEquivNontrivialAddChar he u : AddChar Fq ℂ) = e.mulShift (u : Fq) := by rfl

end FiniteFieldAddChar

/-- Standard nontrivial additive character on any finite field `Fq` into `ℂ`, defined via the field
trace to `ZMod (ringChar Fq)` composed with `exp (2πi / ringChar Fq)`. -/
noncomputable def canonicalAddChar (Fq : Type*) [Field Fq] [Finite Fq] : AddChar Fq ℂ :=
  let p := ringChar Fq
  have hp : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  AddChar.traceChar Fq (Complex.isPrimitiveRoot_exp p hp.1.ne_zero)
/-- `canonicalAddChar Fq` is nontrivial. -/
theorem canonicalAddChar_ne_one (Fq : Type*) [Field Fq] [Finite Fq] : canonicalAddChar Fq ≠ 1 := by
  let p := ringChar Fq
  have hp : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  exact AddChar.traceChar_ne_one (Complex.isPrimitiveRoot_exp p hp.1.ne_zero)
/-- Every finite field `Fq` admits a nontrivial complex additive character `e : AddChar Fq ℂ`. -/
theorem exists_nontrivial_addChar (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ e : AddChar Fq ℂ, e ≠ 1 :=
  ⟨canonicalAddChar Fq, canonicalAddChar_ne_one Fq⟩
/-- Cardinality of `AddChar Fq ℂ` equals `Fintype.card Fq`. -/
theorem natCard_addChar (Fq : Type*) [Field Fq] [Fintype Fq] :
    Nat.card (AddChar Fq ℂ) = Fintype.card Fq := by
  rw [← Nat.card_congr (addCharMulShiftEquiv (canonicalAddChar_ne_one Fq)),
    Nat.card_eq_fintype_card]
/-- There are `Fintype.card Fq - 1` nontrivial additive characters `AddChar Fq ℂ`. -/
theorem natCard_nontrivialAddChar (Fq : Type*) [Field Fq] [Fintype Fq] :
    Nat.card {ψ : AddChar Fq ℂ // ψ ≠ 1} = Fintype.card Fq - 1 := by
  classical
  rw [← Nat.card_congr (unitsEquivNontrivialAddChar (canonicalAddChar_ne_one Fq)),
    Nat.card_eq_fintype_card, Fintype.card_units]

/-! ### 2. Master Equation and Polarization Representation on Right Cosets -/

/-- The right homogeneous coset space `H \ G = Quotient (QuotientGroup.rightRel H)`. -/
abbrev RightCosets {G : Type*} [Group G] (H : Subgroup G) : Type _ :=
  Quotient (QuotientGroup.rightRel H)

section MasterEquation
variable {G : Type*} [Group G] (H : Subgroup G)

/-- Equality in `RightCosets H`: `Quotient.mk'' x = Quotient.mk'' y` iff `y * x⁻¹ ∈ H`. -/
theorem mkRightCoset_eq_iff {x y : G} :
    (Quotient.mk'' x : RightCosets H) = Quotient.mk'' y ↔ y * x⁻¹ ∈ H :=
  Quotient.eq''.trans QuotientGroup.rightRel_apply
/-- Left-multiplying by `h ∈ H` preserves `Quotient.mk'' g : RightCosets H`. -/
@[simp] theorem mkRightCoset_mul_left_mem {h : G} (hh : h ∈ H) (g : G) :
    (Quotient.mk'' (h * g) : RightCosets H) = Quotient.mk'' g :=
  (mkRightCoset_eq_iff H).mpr (by simpa [mul_assoc] using H.inv_mem hh)
/-- Given a right-coset section `s : RightCosets H → G`, `g * (s (Quotient.mk'' g))⁻¹ ∈ H`. -/
theorem mul_section_inv_mem {s : RightCosets H → G} (hs : ∀ t, Quotient.mk'' (s t) = t) (g : G) :
    g * (s (Quotient.mk'' g))⁻¹ ∈ H :=
  (mkRightCoset_eq_iff H).mp (hs (Quotient.mk'' g))
/-- Characterization of the coset factorization `(h : G) * s t = g`. -/
theorem rightCoset_factorization_iff {s : RightCosets H → G} (hs : ∀ t, Quotient.mk'' (s t) = t)
    {h : H} {t : RightCosets H} {g : G} :
    (h : G) * s t = g ↔
      t = Quotient.mk'' g ∧ h = ⟨g * (s (Quotient.mk'' g))⁻¹, mul_section_inv_mem H hs g⟩ := by
  refine ⟨fun heq ↦ ?_, fun ⟨ht, hh⟩ ↦ ?_⟩
  · have ht : t = Quotient.mk'' g := by rw [← heq, mkRightCoset_mul_left_mem H h.2, hs t]
    subst ht; exact ⟨rfl, Subtype.ext (eq_mul_inv_of_mul_eq heq)⟩
  · subst ht hh; exact inv_mul_cancel_right g _
/-- Unique factorization of every `g : G` as `(h : G) * s t` with `h : H` and `t : RightCosets H`.
-/
theorem rightCoset_factorization_existsUnique {s : RightCosets H → G}
    (hs : ∀ t, Quotient.mk'' (s t) = t) (g : G) :
    ∃! p : H × RightCosets H, (p.1 : G) * s p.2 = g := by
  refine ⟨(⟨g * (s (Quotient.mk'' g))⁻¹, mul_section_inv_mem H hs g⟩, Quotient.mk'' g),
    inv_mul_cancel_right g _, fun ⟨h, t⟩ hp ↦ ?_⟩
  rcases (rightCoset_factorization_iff H hs).mp hp with ⟨ht, hh⟩; exact Prod.ext hh ht
/-- Direct-product bijection `G ≃ H × RightCosets H` determined by a section `s`. -/
def rightCosetProdEquiv (s : RightCosets H → G) (hs : ∀ t, Quotient.mk'' (s t) = t) :
    G ≃ H × RightCosets H where
  toFun g := (⟨g * (s (Quotient.mk'' g))⁻¹, mul_section_inv_mem H hs g⟩, Quotient.mk'' g)
  invFun p := (p.1 : G) * s p.2
  left_inv g := inv_mul_cancel_right g _
  right_inv := fun ⟨h, t⟩ ↦ by
    have hq : (Quotient.mk'' ((h : G) * s t) : RightCosets H) = t := by
      rw [mkRightCoset_mul_left_mem H h.2, hs t]
    refine Prod.ext (Subtype.ext ?_) hq
    change (h : G) * s t * (s (Quotient.mk'' ((h : G) * s t)))⁻¹ = h
    rw [hq, mul_inv_cancel_right]
@[simp, grind =] theorem rightCosetProdEquiv_symm_apply (s : RightCosets H → G)
    (hs : ∀ t, Quotient.mk'' (s t) = t) (p : H × RightCosets H) :
    (rightCosetProdEquiv H s hs).symm p = (p.1 : G) * s p.2 := by rfl

/-- Updated coset `t' = Quotient.mk'' (s t * g)` in the Master Equation `s t * g = h' * s t'`. -/
def masterNextCoset (s : RightCosets H → G) (t : RightCosets H) (g : G) : RightCosets H :=
  Quotient.mk'' (s t * g)
/-- Cocycle element `h' = s t * g * (s t')⁻¹ ∈ H` in the Master Equation `s t * g = h' * s t'`. -/
def masterCocycle (s : RightCosets H → G) (hs : ∀ t, Quotient.mk'' (s t) = t)
    (t : RightCosets H) (g : G) : H :=
  ⟨s t * g * (s (masterNextCoset H s t g))⁻¹, mul_section_inv_mem H hs (s t * g)⟩
/-- Defining identity of the Master Equation: `s t * g = masterCocycle * s (masterNextCoset)`. -/
theorem masterEquation_spec {s : RightCosets H → G} (hs : ∀ t, Quotient.mk'' (s t) = t)
    (t : RightCosets H) (g : G) :
    s t * g = (masterCocycle H s hs t g : G) * s (masterNextCoset H s t g) :=
  (inv_mul_cancel_right (s t * g) _).symm
/-- Exact characterization of solutions `(h', t')` to the Master Equation `s t * g = h' * s t'`. -/
theorem masterEquation_iff {s : RightCosets H → G} (hs : ∀ t, Quotient.mk'' (s t) = t)
    {t t' : RightCosets H} {g : G} {h' : H} :
    s t * g = (h' : G) * s t' ↔
      t' = masterNextCoset H s t g ∧ h' = masterCocycle H s hs t g := by
  rw [eq_comm]; exact rightCoset_factorization_iff H hs
/-- Existence and uniqueness of the solution `(h', t')` to the Master Equation
`s t * g = (h' : G) * s t'`. -/
theorem masterEquation_existsUnique {s : RightCosets H → G} (hs : ∀ t, Quotient.mk'' (s t) = t)
    (t : RightCosets H) (g : G) :
    ∃! p : H × RightCosets H, s t * g = (p.1 : G) * s p.2 := by
  simpa only [eq_comm] using rightCoset_factorization_existsUnique H hs (s t * g)

@[simp] theorem masterNextCoset_one {s : RightCosets H → G} (hs : ∀ t, Quotient.mk'' (s t) = t)
    (t : RightCosets H) : masterNextCoset H s t 1 = t := by simp [masterNextCoset, hs t]
@[simp] theorem masterCocycle_one {s : RightCosets H → G} (hs : ∀ t, Quotient.mk'' (s t) = t)
    (t : RightCosets H) : masterCocycle H s hs t 1 = 1 := by
  apply Subtype.ext; change s t * 1 * (s (masterNextCoset H s t 1))⁻¹ = 1
  rw [masterNextCoset_one H hs, mul_one, mul_inv_cancel]
theorem masterNextCoset_mul {s : RightCosets H → G} (hs : ∀ t, Quotient.mk'' (s t) = t)
    (t : RightCosets H) (g₁ g₂ : G) :
    masterNextCoset H s t (g₁ * g₂) = masterNextCoset H s (masterNextCoset H s t g₁) g₂ := by
  have h1 := masterEquation_spec H hs t g₁
  have h2 := masterEquation_spec H hs (masterNextCoset H s t g₁) g₂
  have hprod : s t * (g₁ * g₂) =
      ((masterCocycle H s hs t g₁ * masterCocycle H s hs (masterNextCoset H s t g₁) g₂ : H) : G) *
        s (masterNextCoset H s (masterNextCoset H s t g₁) g₂) := by
    rw [← mul_assoc, h1, mul_assoc, h2, Subgroup.coe_mul, mul_assoc]
  exact ((masterEquation_iff H hs).mp hprod).1.symm
theorem masterCocycle_mul {s : RightCosets H → G} (hs : ∀ t, Quotient.mk'' (s t) = t)
    (t : RightCosets H) (g₁ g₂ : G) :
    masterCocycle H s hs t (g₁ * g₂) =
      masterCocycle H s hs t g₁ * masterCocycle H s hs (masterNextCoset H s t g₁) g₂ := by
  have h1 := masterEquation_spec H hs t g₁
  have h2 := masterEquation_spec H hs (masterNextCoset H s t g₁) g₂
  have hprod : s t * (g₁ * g₂) =
      ((masterCocycle H s hs t g₁ * masterCocycle H s hs (masterNextCoset H s t g₁) g₂ : H) : G) *
        s (masterNextCoset H s (masterNextCoset H s t g₁) g₂) := by
    rw [← mul_assoc, h1, mul_assoc, h2, Subgroup.coe_mul, mul_assoc]
  exact ((masterEquation_iff H hs).mp hprod).2.symm

/-- Polarization representation on `RightCosets H → ℂ` attached to `H : Subgroup G`,
`ρ : H →* ℂˣ`, and right-coset section `s : RightCosets H → G`. -/
noncomputable def masterEquationRep (ρ : H →* ℂˣ) (s : RightCosets H → G)
    (hs : ∀ t, Quotient.mk'' (s t) = t) : Representation ℂ G (RightCosets H → ℂ) where
  toFun g :=
    { toFun := fun f t ↦ (ρ (masterCocycle H s hs t g) : ℂ) * f (masterNextCoset H s t g)
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [hs]
  map_mul' g₁ g₂ := LinearMap.ext fun f ↦ funext fun t ↦ by
    change (ρ (masterCocycle H s hs t (g₁ * g₂)) : ℂ) * f (masterNextCoset H s t (g₁ * g₂)) =
      (ρ (masterCocycle H s hs t g₁) : ℂ) *
        ((ρ (masterCocycle H s hs (masterNextCoset H s t g₁) g₂) : ℂ) *
          f (masterNextCoset H s (masterNextCoset H s t g₁) g₂))
    rw [masterCocycle_mul H hs, masterNextCoset_mul H hs, map_mul, Units.val_mul, mul_assoc]
@[simp, grind =] theorem masterEquationRep_apply (ρ : H →* ℂˣ) (s : RightCosets H → G)
    (hs : ∀ t, Quotient.mk'' (s t) = t) (g : G) (f : RightCosets H → ℂ) (t : RightCosets H) :
    masterEquationRep H ρ s hs g f t =
      (ρ (masterCocycle H s hs t g) : ℂ) * f (masterNextCoset H s t g) := by rfl
/-- Evaluating `masterEquationRep` using any explicit solution `s t * g = (h' : G) * s t'`. -/
theorem masterEquationRep_apply_of_eq (ρ : H →* ℂˣ) {s : RightCosets H → G}
    (hs : ∀ t, Quotient.mk'' (s t) = t) {g : G} {t t' : RightCosets H} {h' : H}
    (heq : s t * g = (h' : G) * s t') (f : RightCosets H → ℂ) :
    masterEquationRep H ρ s hs g f t = (ρ h' : ℂ) * f t' := by
  rcases (masterEquation_iff H hs).mp heq with ⟨rfl, rfl⟩; rfl

/-- Explicit intertwining equivalence between `masterEquationRep H ρ s₁ hs₁` and
`masterEquationRep H ρ s₂ hs₂` for any two right-coset sections `s₁, s₂`. -/
noncomputable def masterEquationRepSectionEquiv (ρ : H →* ℂˣ)
    (s₁ : RightCosets H → G) (hs₁ : ∀ t, Quotient.mk'' (s₁ t) = t)
    (s₂ : RightCosets H → G) (hs₂ : ∀ t, Quotient.mk'' (s₂ t) = t) :
    (masterEquationRep H ρ s₁ hs₁).Equiv (masterEquationRep H ρ s₂ hs₂) := by
  have hu_mem : ∀ t : RightCosets H, s₂ t * (s₁ t)⁻¹ ∈ H := fun t ↦
    (mkRightCoset_eq_iff H).mp ((hs₁ t).trans (hs₂ t).symm)
  let u : RightCosets H → H := fun t ↦ ⟨s₂ t * (s₁ t)⁻¹, hu_mem t⟩
  refine Representation.Equiv.mk
    { toFun := fun f t ↦ (ρ (u t) : ℂ) * f t
      invFun := fun f t ↦ ((ρ (u t))⁻¹ : ℂˣ) * f t
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm]
      left_inv := fun f ↦ funext fun t ↦ by simp
      right_inv := fun f ↦ funext fun t ↦ by simp }
    fun g ↦ LinearMap.ext fun f ↦ funext fun t ↦ ?_
  let t' := masterNextCoset H s₁ t g
  let h₁ := masterCocycle H s₁ hs₁ t g
  change (ρ (u t) : ℂ) * ((ρ h₁ : ℂ) * f t') =
    masterEquationRep H ρ s₂ hs₂ g (fun q ↦ (ρ (u q) : ℂ) * f q) t
  have hs₂_eq : s₂ t = (u t : G) * s₁ t := (inv_mul_cancel_right (s₂ t) (s₁ t)).symm
  have hs₁_eq' : s₁ t' = ((u t')⁻¹ : H) * s₂ t' := by
    change s₁ t' = (s₂ t' * (s₁ t')⁻¹)⁻¹ * s₂ t'; simp [mul_assoc]
  have hmaster₂ : s₂ t * g = ((u t * h₁ * (u t')⁻¹ : H) : G) * s₂ t' := by
    rw [hs₂_eq, mul_assoc, masterEquation_spec H hs₁ t g]
    change (u t : G) * ((h₁ : G) * s₁ t') = _
    rw [hs₁_eq', Subgroup.coe_mul, Subgroup.coe_mul]; simp [mul_assoc]
  rw [masterEquationRep_apply_of_eq H ρ hs₂ hmaster₂]
  simp only [map_mul, map_inv, Units.val_mul]
  have hcancel : (((ρ (u t'))⁻¹ : ℂˣ) : ℂ) * (ρ (u t') : ℂ) = 1 := Units.inv_mul (ρ (u t'))
  calc (ρ (u t) : ℂ) * ((ρ h₁ : ℂ) * f t')
      = (ρ (u t) : ℂ) * (ρ h₁ : ℂ) * 1 * f t' := by ring
    _ = (ρ (u t) : ℂ) * (ρ h₁ : ℂ) * ((((ρ (u t'))⁻¹ : ℂˣ) : ℂ) * (ρ (u t') : ℂ)) * f t' := by
          rw [hcancel]
    _ = (ρ (u t) : ℂ) * (ρ h₁ : ℂ) * ((ρ (u t'))⁻¹ : ℂˣ) * ((ρ (u t') : ℂ) * f t') := by ring
/-- Changing the right-coset section `s₁, s₂` yields equivalent representations. -/
theorem masterEquationRep_nonempty_equiv (ρ : H →* ℂˣ)
    (s₁ : RightCosets H → G) (hs₁ : ∀ t, Quotient.mk'' (s₁ t) = t)
    (s₂ : RightCosets H → G) (hs₂ : ∀ t, Quotient.mk'' (s₂ t) = t) :
    Nonempty ((masterEquationRep H ρ s₁ hs₁).Equiv (masterEquationRep H ρ s₂ hs₂)) :=
  ⟨masterEquationRepSectionEquiv H ρ s₁ hs₁ s₂ hs₂⟩

end MasterEquation

/-! ### 3. Coadjoint Stabilizers for Basic Orbits (Even and Odd `n`) -/

/-- The coadjoint stabilizer subgroup `{g ∈ TD_n(K) | coadjointRep n K g F = F}` of `F`. -/
def coadjointStabilizer {n : ℕ} {K : Type*} [CommRing K] (F : TwoDiagonalDual n K) :
    Subgroup (TwoDiagonalGroup n K) where
  carrier := {g | coadjointRep n K g F = F}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change coadjointRep n K (g₁ * g₂) F = F
    rw [map_mul]
    change coadjointRep n K g₁ (coadjointRep n K g₂ F) = F
    rw [h₂, h₁]
  inv_mem' {g} hg := by
    change coadjointRep n K g⁻¹ F = F
    have h := congrArg (coadjointRep n K g⁻¹) hg
    have hcomp : coadjointRep n K g⁻¹ (coadjointRep n K g F) = F := by
      have hm : ((coadjointRep n K g⁻¹ * coadjointRep n K g) :
          TwoDiagonalDual n K →ₗ[K] TwoDiagonalDual n K) F =
          coadjointRep n K (g⁻¹ * g) F :=
        DFunLike.congr_fun ((coadjointRep n K).map_mul g⁻¹ g).symm F
      simp only [inv_mul_cancel, map_one, mul_apply_eq_comp, one_apply_eq_self] at hm
      exact hm
    exact h.symm.trans hcomp
/-- Unfolding identity for `coadjointStabilizer`. -/
theorem coadjointStabilizer_def {n : ℕ} {K : Type*} [CommRing K] (F : TwoDiagonalDual n K) :
    (coadjointStabilizer F : Set (TwoDiagonalGroup n K)) = {g | coadjointRep n K g F = F} := by rfl
@[simp, grind =] theorem mem_coadjointStabilizer_iff {n : ℕ} {K : Type*} [CommRing K]
    {F : TwoDiagonalDual n K} {g : TwoDiagonalGroup n K} :
    g ∈ coadjointStabilizer F ↔ coadjointRep n K g F = F := Iff.rfl
/-- Over any commutative ring `K`, `g ∈ coadjointStabilizer F` iff
`coadjointXShift (alphaCoord g) (yCoord F) = 0`. -/
theorem mem_coadjointStabilizer_iff_coadjointXShift {n : ℕ} {K : Type*} [CommRing K]
    (F : TwoDiagonalDual n K) (g : TwoDiagonalGroup n K) :
    g ∈ coadjointStabilizer F ↔ coadjointXShift (alphaCoord g) (yCoord F) = 0 := by
  rw [mem_coadjointStabilizer_iff]
  conv_lhs => rw [← elem_alphaCoord_betaCoord g, ← dualElem_xCoord_yCoord F,
    coadjointRep_elem_dualElem]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · have hx := congrFun (congrArg xCoord h) i
    simp only [xCoord_dualElem] at hx
    exact sub_eq_self.mp hx
  · rw [show (fun i ↦ xCoord F i - coadjointXShift (alphaCoord g) (yCoord F) i) = xCoord F by
      ext i; rw [congrFun h i, Pi.zero_apply, sub_zero], dualElem_xCoord_yCoord]
instance instDecidableMemCoadjointStabilizer {n : ℕ} {K : Type*} [CommRing K] [DecidableEq K]
    (F : TwoDiagonalDual n K) : DecidablePred (· ∈ coadjointStabilizer F) := fun g ↦
  decidable_of_iff (coadjointXShift (alphaCoord g) (yCoord F) = 0)
    (mem_coadjointStabilizer_iff_coadjointXShift F g).symm
/-- `coadjointStabilizer (dualElem x y)` depends only on `y`, not on `x`. -/
theorem coadjointStabilizer_dualElem_eq_zero_x {n : ℕ} {K : Type*} [CommRing K]
    (x : Fin n → K) (y : Fin (n - 1) → K) :
    coadjointStabilizer (dualElem x y) = coadjointStabilizer (dualElem 0 y) := by
  ext g
  rw [mem_coadjointStabilizer_iff_coadjointXShift, mem_coadjointStabilizer_iff_coadjointXShift]
  simp

/-- The Lie coadjoint stabilizer `{A ∈ 𝔤_n | ∀ B, F ⁅A, B⁆ = 0}` as a `LieSubalgebra`. -/
def coadjointStabilizerLieSubalgebra {n : ℕ} {K : Type*} [CommRing K] (F : TwoDiagonalDual n K) :
    LieSubalgebra K (TwoDiagonalLieAlgebra n K) where
  carrier := {A | ∀ B : TwoDiagonalLieAlgebra n K, F ⁅A, B⁆ = 0}
  zero_mem' _ := by simp
  add_mem' {A₁ A₂} h₁ h₂ B := by rw [add_lie, map_add, h₁ B, h₂ B, add_zero]
  smul_mem' c {A} hA B := by rw [smul_lie, map_smul, hA B, smul_zero]
  lie_mem' {A₁ A₂} _ _ B := by
    rw [← lieElem_aCoord_bCoord A₁, ← lieElem_aCoord_bCoord A₂, ← lieElem_aCoord_bCoord B,
      lie_lieElem, lie_lieElem]
    simp [show (fun _ : Fin (n - 1) ↦ (0 : K)) = 0 from rfl]
@[simp, grind =] theorem mem_coadjointStabilizerLieSubalgebra_iff {n : ℕ} {K : Type*} [CommRing K]
    {F : TwoDiagonalDual n K} {A : TwoDiagonalLieAlgebra n K} :
    A ∈ coadjointStabilizerLieSubalgebra F ↔ ∀ B, F ⁅A, B⁆ = 0 := Iff.rfl
theorem mem_coadjointStabilizerLieSubalgebra_iff_coadjointXShift {n : ℕ} {K : Type*} [CommRing K]
    (F : TwoDiagonalDual n K) (A : TwoDiagonalLieAlgebra n K) :
    A ∈ coadjointStabilizerLieSubalgebra F ↔ coadjointXShift (aCoord A) (yCoord F) = 0 := by
  have hpair : ∀ B : TwoDiagonalLieAlgebra n K,
      F ⁅A, B⁆ = coadjointXShift (aCoord A) (yCoord F) ⬝ᵥ aCoord B := fun B ↦ by
    have hcoad := coadjointRep_inv_elem_dualElem (aCoord A) 0 0 (yCoord F)
    have heval := DFunLike.congr_fun hcoad (lieElem (aCoord B) 0)
    rw [coadjointRep_apply, inv_inv, adjointRep_elem_lieElem, dualElem_apply_lieElem,
      dualElem_apply_lieElem] at heval
    simp only [Pi.zero_apply, zero_mul, zero_add, mul_zero, Finset.sum_const_zero,
      add_zero] at heval
    conv_lhs => rw [← dualElem_xCoord_yCoord F, ← lieElem_aCoord_bCoord A,
      ← lieElem_aCoord_bCoord B, lie_lieElem, dualElem_apply_lieElem]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact heval
  rw [mem_coadjointStabilizerLieSubalgebra_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h B ↦ by rw [hpair B, h, zero_dotProduct]⟩
  have hi := h (lieElem (Pi.single i 1) 0)
  rw [hpair, aCoord_lieElem, dotProduct, Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Alternating product coordinate `α` of elements of `coadjointStabilizer` for odd `n`:
`0` at odd 0-based indices `2r + 1`, and `κ * (∏_{t < r} y_{2t}) * (∏_{r ≤ t} y_{2t+1})` at even
0-based indices `2r`. -/
def oddStabilizerAlpha {n : ℕ} {K : Type*} [CommRing K] (y : Fin (n - 1) → K) (κ : K)
    (i : Fin n) : K :=
  if Even i.1 then
    κ * (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ t.1 < i.1 / 2),
        y ⟨2 * t.1, by omega⟩) *
      (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ i.1 / 2 ≤ t.1),
        y ⟨2 * t.1 + 1, by omega⟩)
  else 0
/-- Unfolding identity for `oddStabilizerAlpha`. -/
theorem oddStabilizerAlpha_def {n : ℕ} {K : Type*} [CommRing K] (y : Fin (n - 1) → K) (κ : K)
    (i : Fin n) : oddStabilizerAlpha y κ i = if Even i.1 then
      κ * (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ t.1 < i.1 / 2),
          y ⟨2 * t.1, by omega⟩) *
        (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ i.1 / 2 ≤ t.1),
          y ⟨2 * t.1 + 1, by omega⟩) else 0 := by rfl
@[simp] theorem oddStabilizerAlpha_zero_kappa {n : ℕ} {K : Type*} [CommRing K]
    (y : Fin (n - 1) → K) : oddStabilizerAlpha y 0 = 0 := by ext i; simp [oddStabilizerAlpha]
/-- `oddStabilizerAlpha y κ` vanishes at all odd 0-based indices `i`. -/
theorem oddStabilizerAlpha_of_odd_index {n : ℕ} {K : Type*} [CommRing K] (y : Fin (n - 1) → K)
    (κ : K) {i : Fin n} (hi : Odd i.1) : oddStabilizerAlpha y κ i = 0 := by
  simp [oddStabilizerAlpha, Nat.not_even_iff_odd.mpr hi]
/-- Explicit value of `oddStabilizerAlpha y κ` at an even 0-based index `⟨2 * r, h⟩`. -/
theorem oddStabilizerAlpha_even_index {n : ℕ} {K : Type*} [CommRing K] (y : Fin (n - 1) → K)
    (κ : K) {r : ℕ} (hr : 2 * r < n) : oddStabilizerAlpha y κ ⟨2 * r, hr⟩ =
      κ * (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ t.1 < r),
          y ⟨2 * t.1, by omega⟩) *
        (∏ t ∈ Finset.univ.filter (fun t : Fin ((n - 1) / 2) ↦ r ≤ t.1),
          y ⟨2 * t.1 + 1, by omega⟩) := by
  simp [oddStabilizerAlpha, even_two_mul r, show 2 * r / 2 = r by omega]
/-- At index `0` (`0 < n`), `oddStabilizerAlpha y κ ⟨0, h⟩ = κ * ∏_t y_{2t+1}`. -/
theorem oddStabilizerAlpha_zero {n : ℕ} {K : Type*} [CommRing K] (h : 0 < n)
    (y : Fin (n - 1) → K) (κ : K) :
    oddStabilizerAlpha y κ ⟨0, h⟩ = κ * ∏ t : Fin ((n - 1) / 2), y ⟨2 * t.1 + 1, by omega⟩ := by
  simpa using oddStabilizerAlpha_even_index y κ (r := 0) (by omega)
/-- Adjacent ratio relation `α_{2r} * y_{2r} = α_{2r+2} * y_{2r+1}` for `oddStabilizerAlpha`
when `Odd n`. -/
theorem oddStabilizerAlpha_adj_eq {n : ℕ} {K : Type*} [CommRing K] (hn : Odd n)
    (y : Fin (n - 1) → K) (κ : K) (r : Fin ((n - 1) / 2)) :
    oddStabilizerAlpha y κ ⟨2 * r.1, by rcases hn with ⟨d, rfl⟩; omega⟩ *
        y ⟨2 * r.1, by omega⟩ =
      oddStabilizerAlpha y κ ⟨2 * (r.1 + 1), by rcases hn with ⟨d, rfl⟩; omega⟩ *
        y ⟨2 * r.1 + 1, by omega⟩ := by
  rcases hn with ⟨d, rfl⟩
  rw [oddStabilizerAlpha_even_index, oddStabilizerAlpha_even_index]
  have hsetL : Finset.univ.filter (fun t : Fin ((2 * d + 1 - 1) / 2) ↦ t.1 < r.1 + 1) =
      insert r (Finset.univ.filter (fun t : Fin ((2 * d + 1 - 1) / 2) ↦ t.1 < r.1)) := by
    ext t; simp [Fin.ext_iff]; omega
  have hsetR : Finset.univ.filter (fun t : Fin ((2 * d + 1 - 1) / 2) ↦ r.1 ≤ t.1) =
      insert r (Finset.univ.filter (fun t : Fin ((2 * d + 1 - 1) / 2) ↦ r.1 + 1 ≤ t.1)) := by
    ext t; simp [Fin.ext_iff]; omega
  rw [hsetL, Finset.prod_insert (by simp), hsetR, Finset.prod_insert (by simp)]; ring
/-- When `Odd n`, `coadjointXShift (oddStabilizerAlpha y κ) y = 0` over any commutative ring `K`. -/
@[simp] theorem coadjointXShift_oddStabilizerAlpha {n : ℕ} {K : Type*} [CommRing K] (hn : Odd n)
    (y : Fin (n - 1) → K) (κ : K) : coadjointXShift (oddStabilizerAlpha y κ) y = 0 := by
  ext i; rw [Pi.zero_apply, coadjointXShift_def]
  rcases Nat.even_or_odd i.1 with ⟨s, hs⟩ | hodd
  · have h1 : (if h1 : 0 < i.1 then oddStabilizerAlpha y κ ⟨i.1 - 1, by omega⟩ *
        y ⟨i.1 - 1, by omega⟩ else 0) = 0 := by
      split_ifs with h1
      · rw [oddStabilizerAlpha_of_odd_index y κ ⟨s - 1, by dsimp; omega⟩, zero_mul]
      · rfl
    have h2 : (if h2 : i.1 + 1 < n then oddStabilizerAlpha y κ ⟨i.1 + 1, by omega⟩ *
        y ⟨i.1, by omega⟩ else 0) = 0 := by
      split_ifs with h2
      · rw [oddStabilizerAlpha_of_odd_index y κ ⟨s, by dsimp; omega⟩, zero_mul]
      · rfl
    rw [h1, h2, sub_zero]
  · rcases hn with ⟨d, rfl⟩; rcases hodd with ⟨r, hr⟩
    have hrd : r < (2 * d + 1 - 1) / 2 := by have := i.2; omega
    simp only [show 0 < i.1 by omega, show i.1 + 1 < 2 * d + 1 by omega, ↓reduceDIte]
    have hadj := oddStabilizerAlpha_adj_eq ⟨d, rfl⟩ y κ ⟨r, hrd⟩
    rw [show (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 1)) = ⟨2 * r, by omega⟩
          from Fin.ext (by dsimp; omega),
        show (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 1 - 1)) = ⟨2 * r, by omega⟩
          from Fin.ext (by dsimp; omega),
        show (⟨i.1 + 1, by omega⟩ : Fin (2 * d + 1)) = ⟨2 * (r + 1), by omega⟩
          from Fin.ext (by dsimp; omega),
        show (⟨i.1, by omega⟩ : Fin (2 * d + 1 - 1)) = ⟨2 * r + 1, by omega⟩
          from Fin.ext (by dsimp; omega)]
    exact sub_eq_zero.mpr hadj

section StabilizerField
variable {n : ℕ} {K : Type*} [Field K]

theorem alpha_odd_vanish_of_xShift_zero {y : Fin (n - 1) → K} (hy : ∀ j, y j ≠ 0)
    {α : Fin n → K} (hα : coadjointXShift α y = 0) :
    ∀ k : ℕ, (hk : 2 * k + 1 < n) → α ⟨2 * k + 1, hk⟩ = 0
  | 0, _ => by
    have h0 := congrFun hα ⟨0, by omega⟩
    simp only [coadjointXShift_def, Nat.lt_irrefl, show 0 + 1 < n by omega, ↓reduceDIte,
      zero_sub, neg_eq_zero, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hy ⟨0, by omega⟩)
  | k + 1, _ => by
    have ih := alpha_odd_vanish_of_xShift_zero hy hα k (by omega)
    have h2k := congrFun hα ⟨2 * (k + 1), by omega⟩
    simp only [coadjointXShift_def, show 0 < 2 * (k + 1) by omega,
      show 2 * (k + 1) + 1 < n by omega, ↓reduceDIte, Pi.zero_apply] at h2k
    rw [show (⟨2 * (k + 1) - 1, by omega⟩ : Fin n) = ⟨2 * k + 1, by omega⟩
        from Fin.ext (by dsimp; omega), ih, zero_mul, zero_sub, neg_eq_zero] at h2k
    exact (mul_eq_zero.mp h2k).resolve_right (hy ⟨2 * (k + 1), by omega⟩)

/-- For even `n` and nonzero `y` over a field `K`, `g ∈ coadjointStabilizer (dualElem x y)` iff
`alphaCoord g = 0`. -/
theorem mem_coadjointStabilizer_dualElem_iff_of_even (hn : Even n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (x : Fin n → K) (g : TwoDiagonalGroup n K) :
    g ∈ coadjointStabilizer (dualElem x y) ↔ alphaCoord g = 0 := by
  rw [mem_coadjointStabilizer_iff_coadjointXShift, yCoord_dualElem]
  refine ⟨fun h ↦ (coadjointXShift_bijective_of_even hn hy).1 ?_, fun h ↦ by
    rw [h, ← coadjointXShiftLinearMap_apply, map_zero]⟩
  exact h.trans (by simp [← coadjointXShiftLinearMap_apply])
/-- Even-`n` basic stabilizer characterization: `g ∈ coadjointStabilizer (dualElem 0 y)` iff
`alphaCoord g = 0`. -/
theorem mem_coadjointStabilizer_basicEven_iff (hn : Even n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (g : TwoDiagonalGroup n K) :
    g ∈ coadjointStabilizer (dualElem 0 y) ↔ alphaCoord g = 0 :=
  mem_coadjointStabilizer_dualElem_iff_of_even hn hy 0 g
/-- For even `n`, `coadjointStabilizer (dualElem 0 y)` is independent of the nonzero tuple `y`. -/
theorem coadjointStabilizer_basicEven_indep (hn : Even n) {y₁ y₂ : Fin (n - 1) → K}
    (hy₁ : ∀ j, y₁ j ≠ 0) (hy₂ : ∀ j, y₂ j ≠ 0) :
    coadjointStabilizer (dualElem 0 y₁) = coadjointStabilizer (dualElem 0 y₂) := by
  ext g
  rw [mem_coadjointStabilizer_basicEven_iff hn hy₁, mem_coadjointStabilizer_basicEven_iff hn hy₂]
/-- Over a finite field `Fq`, when `Even n` and `∀ j, y j ≠ 0`,
`Nat.card (coadjointStabilizer (dualElem x y)) = Fintype.card Fq ^ (n - 1)`. -/
theorem natCard_coadjointStabilizer_of_even {Fq : Type*} [Field Fq] [Fintype Fq] (hn : Even n)
    {y : Fin (n - 1) → Fq} (hy : ∀ j : Fin (n - 1), y j ≠ 0) (x : Fin n → Fq) :
    Nat.card (coadjointStabilizer (dualElem x y)) = Fintype.card Fq ^ (n - 1) := by
  let e : (Fin (n - 1) → Fq) ≃ coadjointStabilizer (dualElem x y) :=
    { toFun := fun β ↦ ⟨elem 0 β,
        (mem_coadjointStabilizer_dualElem_iff_of_even hn hy x _).mpr (alphaCoord_elem 0 β)⟩
      invFun := fun g ↦ betaCoord g.1
      left_inv := fun β ↦ betaCoord_elem 0 β
      right_inv := fun g ↦ Subtype.ext <| by
        have hα := (mem_coadjointStabilizer_dualElem_iff_of_even hn hy x g.1).mp g.2
        conv_rhs => rw [← elem_alphaCoord_betaCoord g.1, hα] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- For `1 ≤ n` and `∀ j, y j ≠ 0` over a field `K`, `κ ↦ oddStabilizerAlpha y κ` is injective. -/
theorem oddStabilizerAlpha_injective (hn : 1 ≤ n) {y : Fin (n - 1) → K} (hy : ∀ j, y j ≠ 0) :
    Function.Injective (oddStabilizerAlpha y) := by
  intro κ₁ κ₂ h
  have h0 := congrFun h ⟨0, by omega⟩
  rw [oddStabilizerAlpha_zero (by omega), oddStabilizerAlpha_zero (by omega)] at h0
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _) h0

/-- For odd `n` and nonzero `y`, `coadjointXShift α y = 0` holds iff `α` vanishes on odd 0-based
indices and satisfies the adjacent ratio equations `α_{2r} * y_{2r} = α_{2r+2} * y_{2r+1}`. -/
theorem coadjointXShift_eq_zero_iff_adj_of_odd (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (α : Fin n → K) :
    coadjointXShift α y = 0 ↔
      (∀ i : Fin n, Odd i.1 → α i = 0) ∧
        ∀ r : Fin ((n - 1) / 2),
          α ⟨2 * r.1, by rcases hn with ⟨d, rfl⟩; omega⟩ * y ⟨2 * r.1, by omega⟩ =
            α ⟨2 * r.1 + 2, by rcases hn with ⟨d, rfl⟩; omega⟩ * y ⟨2 * r.1 + 1, by omega⟩ := by
  refine ⟨fun hα ↦ ⟨fun i hi ↦ ?_, fun r ↦ ?_⟩, fun ⟨hodd, hadj⟩ ↦ funext fun i ↦ ?_⟩
  · rcases hi with ⟨k, hk⟩
    rw [show i = ⟨2 * k + 1, by omega⟩ from Fin.ext hk]
    exact alpha_odd_vanish_of_xShift_zero hy hα k (by omega)
  · have hr := congrFun hα ⟨2 * r.1 + 1, by rcases hn with ⟨d, rfl⟩; omega⟩
    simp only [coadjointXShift_def, show 0 < 2 * r.1 + 1 by omega,
      show 2 * r.1 + 1 + 1 < n by rcases hn with ⟨d, rfl⟩; omega, ↓reduceDIte,
      Pi.zero_apply] at hr
    exact sub_eq_zero.mp hr
  · rw [Pi.zero_apply, coadjointXShift_def]
    rcases Nat.even_or_odd i.1 with ⟨s, hs⟩ | ho
    · have h1 : (if h1 : 0 < i.1 then α ⟨i.1 - 1, by omega⟩ * y ⟨i.1 - 1, by omega⟩ else 0) =
          0 := by
        split_ifs with h1
        · rw [hodd ⟨i.1 - 1, by omega⟩ ⟨s - 1, by dsimp; omega⟩, zero_mul]
        · rfl
      have h2 : (if h2 : i.1 + 1 < n then α ⟨i.1 + 1, by omega⟩ * y ⟨i.1, by omega⟩ else 0) =
          0 := by
        split_ifs with h2
        · rw [hodd ⟨i.1 + 1, by omega⟩ ⟨s, by dsimp; omega⟩, zero_mul]
        · rfl
      rw [h1, h2, sub_zero]
    · rcases hn with ⟨d, rfl⟩; rcases ho with ⟨r, hr⟩
      have hrd : r < (2 * d + 1 - 1) / 2 := by have := i.2; omega
      simp only [show 0 < i.1 by omega, show i.1 + 1 < 2 * d + 1 by omega, ↓reduceDIte]
      have heq := hadj ⟨r, hrd⟩
      rw [show (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 1)) = ⟨2 * r, by omega⟩
            from Fin.ext (by dsimp; omega),
          show (⟨i.1 - 1, by omega⟩ : Fin (2 * d + 1 - 1)) = ⟨2 * r, by omega⟩
            from Fin.ext (by dsimp; omega),
          show (⟨i.1 + 1, by omega⟩ : Fin (2 * d + 1)) = ⟨2 * r + 2, by omega⟩
            from Fin.ext (by dsimp; omega),
          show (⟨i.1, by omega⟩ : Fin (2 * d + 1 - 1)) = ⟨2 * r + 1, by omega⟩
            from Fin.ext (by dsimp; omega)]
      exact sub_eq_zero.mpr heq

private theorem alpha_even_zero_ind {y : Fin (n - 1) → K} (hy : ∀ j, y j ≠ 0) {α : Fin n → K}
    (hα : coadjointXShift α y = 0) (h0 : (hp : 0 < n) → α ⟨0, hp⟩ = 0) :
    ∀ s : ℕ, (hs : 2 * s < n) → α ⟨2 * s, hs⟩ = 0
  | 0, hs => h0 hs
  | s + 1, _ => by
    have ih := alpha_even_zero_ind hy hα h0 s (by omega)
    have hmid := congrFun hα ⟨2 * s + 1, by omega⟩
    simp only [coadjointXShift_def, show 0 < 2 * s + 1 by omega,
      show 2 * s + 1 + 1 < n by omega, ↓reduceDIte, Pi.zero_apply] at hmid
    have hidx : (⟨2 * s + 1 - 1, by omega⟩ : Fin n) = ⟨2 * s, by omega⟩ := rfl
    rw [hidx, ih, zero_mul, zero_sub, neg_eq_zero] at hmid
    exact (mul_eq_zero.mp hmid).resolve_right (hy ⟨2 * s + 1, by omega⟩)

private noncomputable def extractKappa (hn : Odd n) (y : Fin (n - 1) → K) (α : Fin n → K) : K :=
  α ⟨0, hn.pos⟩ / ∏ t : Fin ((n - 1) / 2), y ⟨2 * t.1 + 1, by omega⟩

private theorem oddStabilizerAlpha_extractKappa (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j, y j ≠ 0) {α : Fin n → K} (hα : coadjointXShift α y = 0) :
    oddStabilizerAlpha y (extractKappa hn y α) = α := by
  symm; apply eq_of_sub_eq_zero
  have hP : (∏ t : Fin ((n - 1) / 2), y ⟨2 * t.1 + 1, by omega⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _
  have hsub : coadjointXShift (α - oddStabilizerAlpha y (extractKappa hn y α)) y = 0 := by
    rw [← coadjointXShiftLinearMap_apply, map_sub, coadjointXShiftLinearMap_apply,
      coadjointXShiftLinearMap_apply, hα, coadjointXShift_oddStabilizerAlpha hn, sub_zero]
  ext i; rcases Nat.even_or_odd i.1 with ⟨s, hs⟩ | ⟨k, hk⟩
  · have hs' : 2 * s < n := by have := i.2; omega
    rw [show i = ⟨2 * s, hs'⟩ from Fin.ext (by dsimp; omega)]
    exact alpha_even_zero_ind hy hsub (fun _ ↦ by
      change α ⟨0, hn.pos⟩ - oddStabilizerAlpha y (extractKappa hn y α) ⟨0, hn.pos⟩ = 0
      rw [oddStabilizerAlpha_zero hn.pos, extractKappa]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hP).symm) s hs'
  · rw [show i = ⟨2 * k + 1, by omega⟩ from Fin.ext hk]
    exact alpha_odd_vanish_of_xShift_zero hy hsub k (by omega)

private theorem extractKappa_oddStabilizerAlpha (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j, y j ≠ 0) (κ : K) : extractKappa hn y (oddStabilizerAlpha y κ) = κ := by
  rw [extractKappa, oddStabilizerAlpha_zero hn.pos]
  exact mul_div_cancel_right₀ κ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _)

/-- Equivalence between the adjacent ratio system and `∃ κ : K, α = oddStabilizerAlpha y κ`
for odd `n` and nonzero `y`. -/
theorem oddStabilizerAlpha_adj_iff (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (α : Fin n → K) :
    ((∀ i : Fin n, Odd i.1 → α i = 0) ∧
      ∀ r : Fin ((n - 1) / 2),
        α ⟨2 * r.1, by rcases hn with ⟨d, rfl⟩; omega⟩ * y ⟨2 * r.1, by omega⟩ =
          α ⟨2 * r.1 + 2, by rcases hn with ⟨d, rfl⟩; omega⟩ * y ⟨2 * r.1 + 1, by omega⟩) ↔
      ∃ κ : K, α = oddStabilizerAlpha y κ := by
  rw [← coadjointXShift_eq_zero_iff_adj_of_odd hn hy]
  exact ⟨fun hα ↦ ⟨extractKappa hn y α, (oddStabilizerAlpha_extractKappa hn hy hα).symm⟩,
    fun ⟨κ, hκ⟩ ↦ hκ ▸ coadjointXShift_oddStabilizerAlpha hn y κ⟩
/-- Odd-`n` basic stabilizer characterization: for `Odd n`, `∀ j, y j ≠ 0`, and any `x`,
`g ∈ coadjointStabilizer (dualElem x y)` iff `∃ κ : K, alphaCoord g = oddStabilizerAlpha y κ`. -/
theorem mem_coadjointStabilizer_dualElem_iff_of_odd (hn : Odd n) {y : Fin (n - 1) → K}
    (hy : ∀ j : Fin (n - 1), y j ≠ 0) (x : Fin n → K) (g : TwoDiagonalGroup n K) :
    g ∈ coadjointStabilizer (dualElem x y) ↔ ∃ κ : K, alphaCoord g = oddStabilizerAlpha y κ := by
  rw [mem_coadjointStabilizer_iff_coadjointXShift, yCoord_dualElem,
    coadjointXShift_eq_zero_iff_adj_of_odd hn hy, oddStabilizerAlpha_adj_iff hn hy]
/-- Over a finite field `Fq`, when `Odd n` and `∀ j, y j ≠ 0`,
`Nat.card (coadjointStabilizer (dualElem x y)) = Fintype.card Fq ^ n`. -/
theorem natCard_coadjointStabilizer_of_odd {Fq : Type*} [Field Fq] [Fintype Fq] (hn : Odd n)
    {y : Fin (n - 1) → Fq} (hy : ∀ j : Fin (n - 1), y j ≠ 0) (x : Fin n → Fq) :
    Nat.card (coadjointStabilizer (dualElem x y)) = Fintype.card Fq ^ n := by
  let e : (Fq × (Fin (n - 1) → Fq)) ≃ coadjointStabilizer (dualElem x y) :=
    { toFun := fun p ↦ ⟨elem (oddStabilizerAlpha y p.1) p.2,
        (mem_coadjointStabilizer_dualElem_iff_of_odd hn hy x _).mpr ⟨p.1, by simp⟩⟩
      invFun := fun g ↦ (extractKappa hn y (alphaCoord g.1), betaCoord g.1)
      left_inv := fun p ↦ Prod.ext
        (by dsimp only; rw [alphaCoord_elem, extractKappa_oddStabilizerAlpha hn hy])
        (betaCoord_elem _ _)
      right_inv := fun g ↦ Subtype.ext <| by
        have h0 : coadjointXShift (alphaCoord g.1) y = 0 := by
          simpa using (mem_coadjointStabilizer_iff_coadjointXShift (dualElem x y) g.1).mp g.2
        dsimp only
        rw [oddStabilizerAlpha_extractKappa hn hy h0, elem_alphaCoord_betaCoord] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ← pow_succ', show n - 1 + 1 = n by have := hn.pos; omega]

/-- Lie coadjoint stabilizer dimension for even `n` and nonzero `yCoord F`: `finrank = n - 1`. -/
theorem finrank_coadjointStabilizerLieSubalgebra_of_even (hn : Even n) {F : TwoDiagonalDual n K}
    (hy : ∀ j : Fin (n - 1), yCoord F j ≠ 0) :
    Module.finrank K (coadjointStabilizerLieSubalgebra F) = n - 1 := by
  let e : (Fin (n - 1) → K) ≃ₗ[K] coadjointStabilizerLieSubalgebra F :=
    { toFun := fun b ↦ ⟨lieElem 0 b, by
        rw [mem_coadjointStabilizerLieSubalgebra_iff_coadjointXShift, aCoord_lieElem,
          ← coadjointXShiftLinearMap_apply, map_zero]⟩
      invFun := fun A ↦ bCoord A.1
      map_add' := fun b₁ b₂ ↦ Subtype.ext (by simpa using lieElem_add 0 0 b₁ b₂)
      map_smul' := fun c b ↦ Subtype.ext (by simpa using lieElem_smul c 0 b)
      left_inv := fun b ↦ bCoord_lieElem 0 b
      right_inv := fun A ↦ Subtype.ext <| by
        have h0 := (mem_coadjointStabilizerLieSubalgebra_iff_coadjointXShift F A.1).mp A.2
        have ha : aCoord A.1 = 0 := (coadjointXShift_bijective_of_even hn hy).1
          (h0.trans (by simp [← coadjointXShiftLinearMap_apply]))
        conv_rhs => rw [← lieElem_aCoord_bCoord A.1, ha] }
  rw [e.symm.finrank_eq, Module.finrank_pi, Fintype.card_fin]
/-- Lie coadjoint stabilizer dimension for odd `n` and nonzero `yCoord F`: `finrank = n`. -/
theorem finrank_coadjointStabilizerLieSubalgebra_of_odd (hn : Odd n) {F : TwoDiagonalDual n K}
    (hy : ∀ j : Fin (n - 1), yCoord F j ≠ 0) :
    Module.finrank K (coadjointStabilizerLieSubalgebra F) = n := by
  have hadd : ∀ κ₁ κ₂ : K, oddStabilizerAlpha (yCoord F) (κ₁ + κ₂) =
      oddStabilizerAlpha (yCoord F) κ₁ + oddStabilizerAlpha (yCoord F) κ₂ := fun κ₁ κ₂ ↦ by
    ext i; simp only [oddStabilizerAlpha_def, Pi.add_apply]; split_ifs <;> ring
  have hsmul : ∀ c κ : K, oddStabilizerAlpha (yCoord F) (c * κ) =
      c • oddStabilizerAlpha (yCoord F) κ := fun c κ ↦ by
    ext i; simp only [oddStabilizerAlpha_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  let e : (K × (Fin (n - 1) → K)) ≃ₗ[K] coadjointStabilizerLieSubalgebra F :=
    { toFun := fun p ↦ ⟨lieElem (oddStabilizerAlpha (yCoord F) p.1) p.2, by
        rw [mem_coadjointStabilizerLieSubalgebra_iff_coadjointXShift, aCoord_lieElem,
          coadjointXShift_oddStabilizerAlpha hn]⟩
      invFun := fun A ↦ (extractKappa hn (yCoord F) (aCoord A.1), bCoord A.1)
      map_add' := fun p₁ p₂ ↦ Subtype.ext <| by
        change lieElem (oddStabilizerAlpha (yCoord F) (p₁.1 + p₂.1)) (p₁.2 + p₂.2) = _
        rw [hadd, lieElem_add]; rfl
      map_smul' := fun c p ↦ Subtype.ext <| by
        change lieElem (oddStabilizerAlpha (yCoord F) (c * p.1)) (c • p.2) = _
        rw [hsmul, lieElem_smul]; rfl
      left_inv := fun p ↦ Prod.ext
        (by dsimp only; rw [aCoord_lieElem, extractKappa_oddStabilizerAlpha hn hy])
        (bCoord_lieElem _ _)
      right_inv := fun A ↦ Subtype.ext <| by
        have h0 := (mem_coadjointStabilizerLieSubalgebra_iff_coadjointXShift F A.1).mp A.2
        dsimp only
        rw [oddStabilizerAlpha_extractKappa hn hy h0, lieElem_aCoord_bCoord] }
  rw [e.symm.finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin]
  have := hn.pos; omega

end StabilizerField

/-! ### 4. Unified Polarization Subgroup and Lie Subalgebra -/

/-- Unified polarization subgroup `H ⊂ TD_n(K)` for basic coadjoint orbits (`n` even or odd),
consisting of elements whose `α`-coordinates vanish at all odd 0-based indices `2r + 1`. -/
def basicPolarizationSubgroup (n : ℕ) (K : Type*) [Ring K] : Subgroup (TwoDiagonalGroup n K) where
  carrier := {g | ∀ i : Fin n, Odd i.1 → alphaCoord g i = 0}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ i hi := by simp [h₁ i hi, h₂ i hi]
  inv_mem' {g} hg i hi := by simp [hg i hi]
/-- Unfolding identity for `basicPolarizationSubgroup`. -/
theorem basicPolarizationSubgroup_def (n : ℕ) (K : Type*) [Ring K] :
    (basicPolarizationSubgroup n K : Set (TwoDiagonalGroup n K)) =
      {g | ∀ i : Fin n, Odd i.1 → alphaCoord g i = 0} := by rfl
@[simp, grind =] theorem mem_basicPolarizationSubgroup_iff {n : ℕ} {K : Type*} [Ring K]
    {g : TwoDiagonalGroup n K} :
    g ∈ basicPolarizationSubgroup n K ↔ ∀ i : Fin n, Odd i.1 → alphaCoord g i = 0 := Iff.rfl

private theorem alpha_mul_succ_eq_zero_of_mem_polarization {n : ℕ} {K : Type*} [Ring K]
    {g h : TwoDiagonalGroup n K} (hg : g ∈ basicPolarizationSubgroup n K)
    (hh : h ∈ basicPolarizationSubgroup n K) (j : Fin (n - 1)) :
    alphaCoord g ⟨j.1, by omega⟩ * alphaCoord h ⟨j.1 + 1, by omega⟩ = 0 := by
  rcases Nat.even_or_odd j.1 with ⟨s, hs⟩ | hodd
  · rw [hh ⟨j.1 + 1, by omega⟩ ⟨s, by dsimp; omega⟩, mul_zero]
  · rw [hg ⟨j.1, by omega⟩ hodd, zero_mul]
/-- On `basicPolarizationSubgroup n K`, `betaCoord` is additive under group multiplication. -/
theorem betaCoord_mul_of_mem_basicPolarizationSubgroup {n : ℕ} {K : Type*} [Ring K]
    {g h : TwoDiagonalGroup n K} (hg : g ∈ basicPolarizationSubgroup n K)
    (hh : h ∈ basicPolarizationSubgroup n K) (j : Fin (n - 1)) :
    betaCoord (g * h) j = betaCoord g j + betaCoord h j := by
  rw [betaCoord_mul, alpha_mul_succ_eq_zero_of_mem_polarization hg hh, add_zero]
/-- `basicPolarizationSubgroup n K` is a commutative group over any ring `K`. -/
instance instIsMulCommutativeBasicPolarizationSubgroup (n : ℕ) (K : Type*) [Ring K] :
    IsMulCommutative (basicPolarizationSubgroup n K) :=
  ⟨⟨fun ⟨g, hg⟩ ⟨h, hh⟩ ↦ Subtype.ext <| TwoDiagonalGroup.ext
    (by simp [add_comm])
    (funext fun j ↦ by
      change betaCoord (g * h) j = betaCoord (h * g) j
      rw [betaCoord_mul_of_mem_basicPolarizationSubgroup hg hh,
        betaCoord_mul_of_mem_basicPolarizationSubgroup hh hg, add_comm])⟩⟩
/-- `basicPolarizationSubgroup n K` is normal in `TwoDiagonalGroup n K` over any ring `K`. -/
instance instNormalBasicPolarizationSubgroup (n : ℕ) (K : Type*) [Ring K] :
    (basicPolarizationSubgroup n K).Normal :=
  ⟨fun h hh g ↦ by
    rw [mem_basicPolarizationSubgroup_iff] at hh ⊢; intro i hi; simp [hh i hi]⟩

/-- Lie subalgebra `𝔥 ⊂ 𝔤_n` corresponding to `basicPolarizationSubgroup`. -/
def basicPolarizationLieSubalgebra (n : ℕ) (K : Type*) [CommRing K] :
    LieSubalgebra K (TwoDiagonalLieAlgebra n K) where
  carrier := {A | ∀ i : Fin n, Odd i.1 → aCoord A i = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB i hi := by simp [hA i hi, hB i hi]
  smul_mem' c {A} hA i hi := by simp [hA i hi]
  lie_mem' {A B} _ _ i _ := by
    rw [← lieElem_aCoord_bCoord A, ← lieElem_aCoord_bCoord B, lie_lieElem, aCoord_lieElem,
      Pi.zero_apply]
/-- Unfolding identity for `basicPolarizationLieSubalgebra`. -/
theorem basicPolarizationLieSubalgebra_def (n : ℕ) (K : Type*) [CommRing K] :
    (basicPolarizationLieSubalgebra n K : Set (TwoDiagonalLieAlgebra n K)) =
      {A | ∀ i : Fin n, Odd i.1 → aCoord A i = 0} := by rfl
@[simp, grind =] theorem mem_basicPolarizationLieSubalgebra_iff {n : ℕ} {K : Type*} [CommRing K]
    {A : TwoDiagonalLieAlgebra n K} :
    A ∈ basicPolarizationLieSubalgebra n K ↔ ∀ i : Fin n, Odd i.1 → aCoord A i = 0 := Iff.rfl
/-- Any two elements of `basicPolarizationLieSubalgebra n K` commute (`⁅A, B⁆ = 0`). -/
theorem lie_eq_zero_of_mem_basicPolarizationLieSubalgebra {n : ℕ} {K : Type*} [CommRing K]
    {A B : TwoDiagonalLieAlgebra n K} (hA : A ∈ basicPolarizationLieSubalgebra n K)
    (hB : B ∈ basicPolarizationLieSubalgebra n K) : ⁅A, B⁆ = 0 := by
  rw [← lieElem_aCoord_bCoord A, ← lieElem_aCoord_bCoord B, lie_lieElem]
  refine TwoDiagonalLieAlgebra.ext (by simp) (funext fun j ↦ ?_)
  rw [bCoord_lieElem, map_zero, Pi.zero_apply]
  rcases Nat.even_or_odd j.1 with ⟨s, hs⟩ | hodd
  · have ho : Odd (⟨j.1 + 1, by omega⟩ : Fin n).1 := ⟨s, by dsimp; omega⟩
    rw [hB ⟨j.1 + 1, by omega⟩ ho, hA ⟨j.1 + 1, by omega⟩ ho]; ring
  · rw [hA ⟨j.1, by omega⟩ hodd, hB ⟨j.1, by omega⟩ hodd]; ring
/-- `basicPolarizationLieSubalgebra n K` is an abelian Lie algebra. -/
instance instIsLieAbelianBasicPolarizationLieSubalgebra (n : ℕ) (K : Type*) [CommRing K] :
    IsLieAbelian (basicPolarizationLieSubalgebra n K) :=
  ⟨fun ⟨_, hA⟩ ⟨_, hB⟩ ↦ Subtype.ext (lie_eq_zero_of_mem_basicPolarizationLieSubalgebra hA hB)⟩
/-- Every functional `F` vanishes on brackets from `basicPolarizationLieSubalgebra n K`. -/
@[simp] theorem dual_apply_lie_of_mem_basicPolarizationLieSubalgebra {n : ℕ} {K : Type*}
    [CommRing K] (F : TwoDiagonalDual n K) {A B : TwoDiagonalLieAlgebra n K}
    (hA : A ∈ basicPolarizationLieSubalgebra n K) (hB : B ∈ basicPolarizationLieSubalgebra n K) :
    F ⁅A, B⁆ = 0 := by
  rw [lie_eq_zero_of_mem_basicPolarizationLieSubalgebra hA hB, map_zero]

private def evenIndexExtend {n : ℕ} {K : Type*} [Zero K] (u : Fin ((n + 1) / 2) → K)
    (i : Fin n) : K :=
  if Even i.1 then u ⟨i.1 / 2, by omega⟩ else 0
private noncomputable def basicPolarizationCoordEquiv (n : ℕ) (K : Type*) [Ring K] :
    ((Fin ((n + 1) / 2) → K) × (Fin (n - 1) → K)) ≃ basicPolarizationSubgroup n K where
  toFun p := ⟨elem (evenIndexExtend p.1) p.2, fun i hi ↦ by
    simp [evenIndexExtend, Nat.not_even_iff_odd.mpr hi]⟩
  invFun h := (fun s ↦ alphaCoord h.1 ⟨2 * s.1, by omega⟩, betaCoord h.1)
  left_inv p := Prod.ext
    (funext fun s ↦ by
      simp [evenIndexExtend, even_two_mul s.1, show 2 * s.1 / 2 = s.1 by omega])
    (betaCoord_elem _ _)
  right_inv h := Subtype.ext <| TwoDiagonalGroup.ext
    (funext fun i ↦ by
      rw [alphaCoord_elem]
      rcases Nat.even_or_odd i.1 with hev | hodd
      · simp only [evenIndexExtend, hev, ↓reduceIte]
        exact congrArg (alphaCoord h.1) (Fin.ext (by dsimp; rw [Nat.even_iff] at hev; omega))
      · simp [evenIndexExtend, Nat.not_even_iff_odd.mpr hodd, h.2 i hodd])
    (betaCoord_elem _ _)
/-- Over a finite ring `K`,
`Nat.card (basicPolarizationSubgroup n K) = |K| ^ ((n + 1) / 2 + (n - 1))`. -/
theorem natCard_basicPolarizationSubgroup {n : ℕ} (K : Type*) [Ring K] [Fintype K] :
    Nat.card (basicPolarizationSubgroup n K) =
      Fintype.card K ^ ((n + 1) / 2 + (n - 1)) := by
  rw [← Nat.card_congr (basicPolarizationCoordEquiv n K), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← pow_add]
/-- Over a nontrivial commutative ring `K`,
`Module.finrank K (basicPolarizationLieSubalgebra n K) = (n + 1) / 2 + (n - 1)`. -/
theorem finrank_basicPolarizationLieSubalgebra (n : ℕ) (K : Type*) [CommRing K] [Nontrivial K] :
    Module.finrank K (basicPolarizationLieSubalgebra n K) = (n + 1) / 2 + (n - 1) := by
  let e : ((Fin ((n + 1) / 2) → K) × (Fin (n - 1) → K)) ≃ₗ[K]
      basicPolarizationLieSubalgebra n K :=
    { toFun := fun p ↦ ⟨lieElem (evenIndexExtend p.1) p.2, fun i hi ↦ by
        simp [evenIndexExtend, Nat.not_even_iff_odd.mpr hi]⟩
      invFun := fun A ↦ (fun s ↦ aCoord A.1 ⟨2 * s.1, by omega⟩, bCoord A.1)
      map_add' := fun p₁ p₂ ↦ Subtype.ext <| by
        have hext : evenIndexExtend (p₁.1 + p₂.1) =
            evenIndexExtend p₁.1 + evenIndexExtend p₂.1 := by
          ext i; simp only [evenIndexExtend, Pi.add_apply]; split_ifs <;> simp
        change lieElem (evenIndexExtend (p₁.1 + p₂.1)) (p₁.2 + p₂.2) = _
        rw [hext, lieElem_add]; rfl
      map_smul' := fun c p ↦ Subtype.ext <| by
        have hext : evenIndexExtend (c • p.1) = c • evenIndexExtend p.1 := by
          ext i; simp only [evenIndexExtend, Pi.smul_apply]; split_ifs <;> simp
        change lieElem (evenIndexExtend (c • p.1)) (c • p.2) = _
        rw [hext, lieElem_smul]; rfl
      left_inv := fun p ↦ Prod.ext
        (funext fun s ↦ by
          simp [evenIndexExtend, even_two_mul s.1, show 2 * s.1 / 2 = s.1 by omega])
        (bCoord_lieElem _ _)
      right_inv := fun A ↦ Subtype.ext <| TwoDiagonalLieAlgebra.ext
        (funext fun i ↦ by
          rw [aCoord_lieElem]
          rcases Nat.even_or_odd i.1 with hev | hodd
          · simp only [evenIndexExtend, hev, ↓reduceIte]
            exact congrArg (aCoord A.1) (Fin.ext (by dsimp; rw [Nat.even_iff] at hev; omega))
          · simp [evenIndexExtend, Nat.not_even_iff_odd.mpr hodd, A.2 i hodd])
        (bCoord_lieElem _ _) }
  rw [e.symm.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin]

section PolarizationProperties
variable {n : ℕ} {K : Type*} [Field K]

/-- For every basic functional `F` (`∀ j, yCoord F j ≠ 0`),
`coadjointStabilizer F ≤ basicPolarizationSubgroup n K`. -/
theorem coadjointStabilizer_le_basicPolarizationSubgroup {F : TwoDiagonalDual n K}
    (hy : ∀ j : Fin (n - 1), yCoord F j ≠ 0) :
    coadjointStabilizer F ≤ basicPolarizationSubgroup n K := by
  intro g hg i ⟨k, hk⟩
  have hshift := (mem_coadjointStabilizer_iff_coadjointXShift F g).mp hg
  rw [show i = ⟨2 * k + 1, by omega⟩ from Fin.ext hk]
  exact alpha_odd_vanish_of_xShift_zero hy hshift k (by omega)
/-- Lie-algebra polarization dimension identity (`1 ≤ n`, `∀ j, yCoord F j ≠ 0`):
`2 * finrank 𝔥 = finrank 𝔤_n + finrank (Stab_𝔤 F)`. -/
theorem two_mul_finrank_basicPolarizationLieSubalgebra_eq (hn : 1 ≤ n) {F : TwoDiagonalDual n K}
    (hy : ∀ j : Fin (n - 1), yCoord F j ≠ 0) :
    2 * Module.finrank K (basicPolarizationLieSubalgebra n K) =
      Module.finrank K (TwoDiagonalLieAlgebra n K) +
        Module.finrank K (coadjointStabilizerLieSubalgebra F) := by
  rw [finrank_basicPolarizationLieSubalgebra, finrank_twoDiagonalLieAlgebra K hn]
  rcases Nat.even_or_odd n with ⟨d, rfl⟩ | hodd
  · rw [finrank_coadjointStabilizerLieSubalgebra_of_even ⟨d, rfl⟩ hy]; omega
  · rw [finrank_coadjointStabilizerLieSubalgebra_of_odd hodd hy]
    rcases hodd with ⟨d, rfl⟩; omega
/-- Group-cardinality polarization dimension law over a finite field `Fq` (`1 ≤ n`, basic `F`):
`|H|^2 = |TD_n(Fq)| * |Stab F|`. -/
theorem natCard_basicPolarizationSubgroup_sq_eq {Fq : Type*} [Field Fq] [Finite Fq] (hn : 1 ≤ n)
    {F : TwoDiagonalDual n Fq} (hy : ∀ j : Fin (n - 1), yCoord F j ≠ 0) :
    Nat.card (basicPolarizationSubgroup n Fq) ^ 2 =
      Nat.card (TwoDiagonalGroup n Fq) * Nat.card (coadjointStabilizer F) := by
  let _ := Fintype.ofFinite Fq
  rw [natCard_basicPolarizationSubgroup, Nat.card_eq_fintype_card, card_twoDiagonalGroup Fq hn,
    ← pow_mul, ← dualElem_xCoord_yCoord F]
  rcases Nat.even_or_odd n with hev | hodd
  · rw [natCard_coadjointStabilizer_of_even hev hy, ← pow_add]
    congr 1; rcases hev with ⟨d, rfl⟩; omega
  · rw [natCard_coadjointStabilizer_of_odd hodd hy, ← pow_add]
    congr 1; rcases hodd with ⟨d, rfl⟩; omega

end PolarizationProperties

end Papers.arxiv_2507_03769
