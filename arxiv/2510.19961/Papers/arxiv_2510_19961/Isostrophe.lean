module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kinyon, J. D. Phillips, "Loops with
   squares in two nuclei", arXiv:2510.19961, https://arxiv.org/abs/2510.19961. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19961.Basics
public import Mathlib.Data.ZMod.Defs

/-!
# Principal Isostrophes

Formalization of Section 3 (*Principal isostrophes*) of *Loops with squares in two nuclei*
(Kinyon–Phillips, arXiv:2510.19961), built on `Papers.«arxiv-2510.19961».Basics` and
`PaperLib.Algebra.Loop`.

## Main declarations

- `LeftIsostrophe`, `LeftIsostrophe.instLoop`, `hasLeftInverseProperty_iff_leftIsostrophe_mul_eq`,
  `leftIsostrophe_mulEquiv`: principal left isostrophe wrapper, its `Loop` structure with
  multiplication `x^ℓ \ y`, characterization of the left inverse property, and involution
  isomorphism.
- `RightIsostrophe`, `RightIsostrophe.instLoop`,
  `hasRightInverseProperty_iff_rightIsostrophe_mul_eq`, `rightIsostrophe_involutive`,
  `rightIsostrophe_mulEquiv`: principal right isostrophe wrapper, its `Loop` structure with
  multiplication `x / y^r`, division and inverse evaluation formulas, translation permutation
  identities, characterization of the right inverse property, and canonical involution isomorphism.
- `isSubloop_rightIsostrophe_iff`, `isNormalSubloop_rightIsostrophe_iff`: invariance of subloops
  and normal subloops under passage to the principal right isostrophe.
- `permConjRightIso`, `isAutotopism_rightIsostrophe_iff`, `autotopismRightIsostropheEquiv`:
  autotopism correspondence and group isomorphism between `Autotopism (RightIsostrophe Q)` and
  `Autotopism Q`.
- `toRightIso_mem_leftNucleus_iff`, `toRightIso_mem_rightNucleus_iff`,
  `toRightIso_mem_midNucleus_iff`, `leftNucleus_rightIsostrophe`, `rightNucleus_rightIsostrophe`,
  `midNucleus_rightIsostrophe`: preservation of the left nucleus and exchange of the middle and
  right nuclei under the principal right isostrophe.
- `zmod3_iso_atp_proof_typo`: concrete witness on `Multiplicative (ZMod 3)` showing the omitted
  inverse exponent on `R_{a^r}` in the source proof of the nucleus correspondence.

## Source correspondence

- `two_nuclei.tex`, Section 3 (`\label{Sec:isostrophes}`):
  - Lines 335–350: `LeftIsostrophe`, `RightIsostrophe`, division and inverse formulas, and the
    LIP/RIP characterizations `hasLeftInverseProperty_iff_leftIsostrophe_mul_eq` and
    `hasRightInverseProperty_iff_rightIsostrophe_mul_eq`.
  - `\label{Lem:rder2}` (lines 352–359): `rightIsostrophe_involutive` and
    `rightIsostrophe_mulEquiv` (together with `leftIsostrophe_mulEquiv`).
  - `\label{Lem:same}` (lines 365–368): `isSubloop_rightIsostrophe_iff` and
    `isNormalSubloop_rightIsostrophe_iff`.
  - `\label{Lem:iso_atp}` (lines 372–382): `isAutotopism_rightIsostrophe_iff` and
    `autotopismRightIsostropheEquiv`.
  - `\label{Thm:iso_nucs}` (lines 384–402): `leftNucleus_rightIsostrophe`,
    `rightNucleus_rightIsostrophe`, and `midNucleus_rightIsostrophe`.
-/

@[expose] public section

namespace Papers.arxiv_2510_19961

/-! ### Principal Left Isostrophe -/

/-- Wrapper type carrying the principal left isostrophe loop `(Q, *)` with multiplication
`x * y = x^ℓ \ y` in `Q`. -/
@[ext]
structure LeftIsostrophe (Q : Type*) where
  /-- Unwrap an element of `LeftIsostrophe Q` into `Q`. -/
  ofLeftIso : Q

namespace LeftIsostrophe

/-- Wrap an element of `Q` into `LeftIsostrophe Q`. -/
def toLeftIso {Q : Type*} (x : Q) : LeftIsostrophe Q := ⟨x⟩

/-- Canonical bijection between `Q` and `LeftIsostrophe Q`. -/
def equiv (Q : Type*) : Q ≃ LeftIsostrophe Q where
  toFun := toLeftIso
  invFun := ofLeftIso
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem ofLeftIso_toLeftIso {Q : Type*} (x : Q) : (toLeftIso x).ofLeftIso = x := rfl
@[simp, grind =]
theorem toLeftIso_ofLeftIso {Q : Type*} (x : LeftIsostrophe Q) : toLeftIso x.ofLeftIso = x := rfl
theorem toLeftIso_injective {Q : Type*} : Function.Injective (toLeftIso (Q := Q)) :=
  (equiv Q).injective
theorem ofLeftIso_injective {Q : Type*} : Function.Injective (ofLeftIso (Q := Q)) :=
  (equiv Q).symm.injective
@[simp]
theorem toLeftIso_inj {Q : Type*} {x y : Q} : toLeftIso x = toLeftIso y ↔ x = y :=
  toLeftIso_injective.eq_iff
@[simp]
theorem ofLeftIso_inj {Q : Type*} {x y : LeftIsostrophe Q} : x.ofLeftIso = y.ofLeftIso ↔ x = y :=
  ofLeftIso_injective.eq_iff

/-- Conjugation isomorphism between permutation groups of `Q` and `LeftIsostrophe Q`. -/
def permConjLeftIso {Q : Type*} : Equiv.Perm Q ≃* Equiv.Perm (LeftIsostrophe Q) :=
  (equiv Q).permCongrHom

@[simp, grind =]
theorem permConjLeftIso_apply {Q : Type*} (σ : Equiv.Perm Q) (x : Q) :
    permConjLeftIso σ (toLeftIso x) = toLeftIso (σ x) := rfl

@[simp, grind =]
theorem permConjLeftIso_symm_apply {Q : Type*} (σ : Equiv.Perm (LeftIsostrophe Q)) (x : Q) :
    permConjLeftIso.symm σ x = (σ (toLeftIso x)).ofLeftIso := rfl

@[simp, grind =]
theorem ofLeftIso_permConjLeftIso {Q : Type*} (σ : Equiv.Perm Q) (x : LeftIsostrophe Q) :
    (permConjLeftIso σ x).ofLeftIso = σ x.ofLeftIso := rfl

section LoopInst
variable {Q : Type*} [Loop Q]

/-- Principal left isostrophe loop structure on `LeftIsostrophe Q`, with multiplication
`x * y = x^ℓ \ y`. -/
instance instLoop : Loop (LeftIsostrophe Q) where
  one := toLeftIso 1
  mul x y := toLeftIso (Quasigroup.ldiv (Loop.leftInv x.ofLeftIso) y.ofLeftIso)
  ldiv x y := toLeftIso (Loop.leftInv x.ofLeftIso * y.ofLeftIso)
  rdiv x y := toLeftIso (Loop.rightInv (Quasigroup.rdiv y.ofLeftIso x.ofLeftIso))
  one_mul x := LeftIsostrophe.ext <| by
    change Quasigroup.ldiv (Loop.leftInv (1 : Q)) x.ofLeftIso = x.ofLeftIso
    rw [Loop.leftInv_one, Loop.one_ldiv]
  mul_one x := LeftIsostrophe.ext <| by
    change Quasigroup.ldiv (Loop.leftInv x.ofLeftIso) 1 = x.ofLeftIso
    exact Quasigroup.ldiv_eq_iff.mpr (Loop.leftInv_mul x.ofLeftIso)
  mul_ldiv_cancel x y := LeftIsostrophe.ext <| by
    change Quasigroup.ldiv (Loop.leftInv x.ofLeftIso) (Loop.leftInv x.ofLeftIso * y.ofLeftIso) =
      y.ofLeftIso
    exact Quasigroup.ldiv_mul_cancel _ _
  ldiv_mul_cancel x y := LeftIsostrophe.ext <| by
    change Loop.leftInv x.ofLeftIso * Quasigroup.ldiv (Loop.leftInv x.ofLeftIso) y.ofLeftIso =
      y.ofLeftIso
    exact Quasigroup.mul_ldiv_cancel _ _
  rdiv_mul_cancel x y := LeftIsostrophe.ext <| by
    change Quasigroup.ldiv (Loop.leftInv (Loop.rightInv (Quasigroup.rdiv y.ofLeftIso x.ofLeftIso)))
      y.ofLeftIso = x.ofLeftIso
    rw [Loop.leftInv_rightInv]
    exact Quasigroup.ldiv_eq_iff.mpr (Quasigroup.rdiv_mul_cancel _ _)
  mul_rdiv_cancel x y := LeftIsostrophe.ext <| by
    change Loop.rightInv
      (Quasigroup.rdiv y.ofLeftIso (Quasigroup.ldiv (Loop.leftInv x.ofLeftIso) y.ofLeftIso)) =
      x.ofLeftIso
    rw [Quasigroup.rdiv_eq_iff.mpr (Quasigroup.mul_ldiv_cancel _ _), Loop.rightInv_leftInv]

@[simp, grind =] theorem ofLeftIso_one : (1 : LeftIsostrophe Q).ofLeftIso = 1 := rfl
@[simp, grind =] theorem ofLeftIso_mul (x y : LeftIsostrophe Q) :
    (x * y).ofLeftIso = Quasigroup.ldiv (Loop.leftInv x.ofLeftIso) y.ofLeftIso := rfl
@[simp, grind =] theorem ofLeftIso_ldiv (x y : LeftIsostrophe Q) :
    (Quasigroup.ldiv x y).ofLeftIso = Loop.leftInv x.ofLeftIso * y.ofLeftIso := rfl
@[simp, grind =] theorem ofLeftIso_rdiv (x y : LeftIsostrophe Q) :
    (Quasigroup.rdiv x y).ofLeftIso = Loop.rightInv (Quasigroup.rdiv y.ofLeftIso x.ofLeftIso) := rfl
@[simp, grind =] theorem toLeftIso_one : toLeftIso (1 : Q) = 1 := rfl
@[simp, grind =] theorem toLeftIso_mul (x y : Q) :
    toLeftIso x * toLeftIso y = toLeftIso (Quasigroup.ldiv (Loop.leftInv x) y) := rfl
@[simp, grind =] theorem toLeftIso_ldiv (x y : Q) :
    Quasigroup.ldiv (toLeftIso x) (toLeftIso y) = toLeftIso (Loop.leftInv x * y) := rfl
@[simp, grind =] theorem toLeftIso_rdiv (x y : Q) :
    Quasigroup.rdiv (toLeftIso x) (toLeftIso y) =
      toLeftIso (Loop.rightInv (Quasigroup.rdiv y x)) := rfl

@[simp, grind =] theorem ofLeftIso_leftInv (x : LeftIsostrophe Q) :
    (Loop.leftInv x).ofLeftIso = Loop.rightInv x.ofLeftIso := by
  change (Quasigroup.rdiv 1 x).ofLeftIso = Loop.rightInv x.ofLeftIso
  rw [ofLeftIso_rdiv, ofLeftIso_one, Loop.rdiv_one]

@[simp, grind =] theorem ofLeftIso_rightInv (x : LeftIsostrophe Q) :
    (Loop.rightInv x).ofLeftIso = Loop.leftInv x.ofLeftIso := by
  change (Quasigroup.ldiv x 1).ofLeftIso = Loop.leftInv x.ofLeftIso
  rw [ofLeftIso_ldiv, ofLeftIso_one, mul_one]

@[simp, grind =] theorem toLeftIso_leftInv (x : Q) :
    Loop.leftInv (toLeftIso x) = toLeftIso (Loop.rightInv x) :=
  LeftIsostrophe.ext (ofLeftIso_leftInv (toLeftIso x))

@[simp, grind =] theorem toLeftIso_rightInv (x : Q) :
    Loop.rightInv (toLeftIso x) = toLeftIso (Loop.leftInv x) :=
  LeftIsostrophe.ext (ofLeftIso_rightInv (toLeftIso x))

@[simp]
theorem leftMulPerm_toLeftIso (a : Q) :
    Quasigroup.leftMulPerm (toLeftIso a) =
      permConjLeftIso (Quasigroup.leftMulPerm (Loop.leftInv a))⁻¹ := by
  refine Equiv.ext fun x ↦ LeftIsostrophe.ext ?_
  simp only [Quasigroup.leftMulPerm_apply, ofLeftIso_mul, ofLeftIso_toLeftIso, Equiv.Perm.inv_def,
    ofLeftIso_permConjLeftIso, Quasigroup.leftMulPerm_symm_apply]

theorem leftMulPerm_toLeftIso_apply (a x : Q) :
    Quasigroup.leftMulPerm (toLeftIso a) (toLeftIso x) =
      toLeftIso (Quasigroup.ldiv (Loop.leftInv a) x) := rfl

theorem rightMulPerm_toLeftIso_apply (a x : Q) :
    Quasigroup.rightMulPerm (toLeftIso a) (toLeftIso x) =
      toLeftIso (Quasigroup.ldiv (Loop.leftInv x) a) := rfl

@[simp]
theorem leftInvPerm_leftIsostrophe :
    leftInvPerm (LeftIsostrophe Q) = permConjLeftIso (rightInvPerm Q) := by
  refine Equiv.ext fun x ↦ LeftIsostrophe.ext ?_
  simp only [leftInvPerm_apply, ofLeftIso_leftInv, ofLeftIso_permConjLeftIso, rightInvPerm_apply]

@[simp]
theorem rightInvPerm_leftIsostrophe :
    rightInvPerm (LeftIsostrophe Q) = permConjLeftIso (leftInvPerm Q) := by
  refine Equiv.ext fun x ↦ LeftIsostrophe.ext ?_
  simp only [rightInvPerm_apply, ofLeftIso_rightInv, ofLeftIso_permConjLeftIso, leftInvPerm_apply]

end LoopInst
end LeftIsostrophe

export LeftIsostrophe (toLeftIso)

/-- A loop `Q` has the left inverse property if and only if multiplication in its principal left
isostrophe agrees with multiplication in `Q`. -/
theorem hasLeftInverseProperty_iff_leftIsostrophe_mul_eq {Q : Type*} [Loop Q] :
    Loop.HasLeftInverseProperty Q ↔
      ∀ x y : Q, (toLeftIso x * toLeftIso y).ofLeftIso = x * y := by
  simp only [Loop.hasLeftInverseProperty_iff, LeftIsostrophe.toLeftIso_mul,
    LeftIsostrophe.ofLeftIso_toLeftIso, Quasigroup.ldiv_eq_iff]

/-- The principal left isostrophe of `LeftIsostrophe Q` is multiplicatively isomorphic to `Q` via
the double unwrapping map. -/
def leftIsostrophe_mulEquiv (Q : Type*) [Loop Q] : LeftIsostrophe (LeftIsostrophe Q) ≃* Q where
  toFun x := x.ofLeftIso.ofLeftIso
  invFun x := toLeftIso (toLeftIso x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    simp only [LeftIsostrophe.ofLeftIso_mul, LeftIsostrophe.ofLeftIso_leftInv,
      LeftIsostrophe.ofLeftIso_ldiv, Loop.leftInv_rightInv]

@[simp, grind =]
theorem leftIsostrophe_mulEquiv_apply {Q : Type*} [Loop Q] (x : LeftIsostrophe (LeftIsostrophe Q)) :
    leftIsostrophe_mulEquiv Q x = x.ofLeftIso.ofLeftIso := rfl

@[simp, grind =]
theorem leftIsostrophe_mulEquiv_symm_apply {Q : Type*} [Loop Q] (x : Q) :
    (leftIsostrophe_mulEquiv Q).symm x = toLeftIso (toLeftIso x) := rfl

/-! ### Principal Right Isostrophe -/

/-- Wrapper type carrying the principal right isostrophe loop `(Q, ∘)` with multiplication
`x ∘ y = x / y^r` in `Q`. -/
@[ext]
structure RightIsostrophe (Q : Type*) where
  /-- Unwrap an element of `RightIsostrophe Q` into `Q`. -/
  ofRightIso : Q

namespace RightIsostrophe

/-- Wrap an element of `Q` into `RightIsostrophe Q`. -/
def toRightIso {Q : Type*} (x : Q) : RightIsostrophe Q := ⟨x⟩

/-- Canonical bijection between `Q` and `RightIsostrophe Q`. -/
def equiv (Q : Type*) : Q ≃ RightIsostrophe Q where
  toFun := toRightIso
  invFun := ofRightIso
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem ofRightIso_toRightIso {Q : Type*} (x : Q) : (toRightIso x).ofRightIso = x := rfl
@[simp, grind =]
theorem toRightIso_ofRightIso {Q : Type*} (x : RightIsostrophe Q) :
    toRightIso x.ofRightIso = x := rfl
theorem toRightIso_injective {Q : Type*} : Function.Injective (toRightIso (Q := Q)) :=
  (equiv Q).injective
theorem ofRightIso_injective {Q : Type*} : Function.Injective (ofRightIso (Q := Q)) :=
  (equiv Q).symm.injective
@[simp]
theorem toRightIso_inj {Q : Type*} {x y : Q} : toRightIso x = toRightIso y ↔ x = y :=
  toRightIso_injective.eq_iff
@[simp]
theorem ofRightIso_inj {Q : Type*} {x y : RightIsostrophe Q} :
    x.ofRightIso = y.ofRightIso ↔ x = y :=
  ofRightIso_injective.eq_iff

section LoopInst
variable {Q : Type*} [Loop Q]

/-- Principal right isostrophe loop structure on `RightIsostrophe Q`, with multiplication
`x * y = x / y^r`. -/
instance instLoop : Loop (RightIsostrophe Q) where
  one := toRightIso 1
  mul x y := toRightIso (Quasigroup.rdiv x.ofRightIso (Loop.rightInv y.ofRightIso))
  ldiv x y := toRightIso (Loop.leftInv (Quasigroup.ldiv y.ofRightIso x.ofRightIso))
  rdiv x y := toRightIso (x.ofRightIso * Loop.rightInv y.ofRightIso)
  one_mul x := RightIsostrophe.ext <| by
    change Quasigroup.rdiv 1 (Loop.rightInv x.ofRightIso) = x.ofRightIso
    exact Quasigroup.rdiv_eq_iff.mpr (Loop.mul_rightInv x.ofRightIso)
  mul_one x := RightIsostrophe.ext <| by
    change Quasigroup.rdiv x.ofRightIso (Loop.rightInv (1 : Q)) = x.ofRightIso
    rw [Loop.rightInv_one, Loop.rdiv_one]
  mul_ldiv_cancel x y := RightIsostrophe.ext <| by
    change Quasigroup.rdiv x.ofRightIso
      (Loop.rightInv (Loop.leftInv (Quasigroup.ldiv y.ofRightIso x.ofRightIso))) = y.ofRightIso
    rw [Loop.rightInv_leftInv]
    exact Quasigroup.rdiv_eq_iff.mpr (Quasigroup.mul_ldiv_cancel _ _)
  ldiv_mul_cancel x y := RightIsostrophe.ext <| by
    change Loop.leftInv
      (Quasigroup.ldiv (Quasigroup.rdiv x.ofRightIso (Loop.rightInv y.ofRightIso)) x.ofRightIso) =
      y.ofRightIso
    rw [Quasigroup.ldiv_eq_iff.mpr (Quasigroup.rdiv_mul_cancel _ _), Loop.leftInv_rightInv]
  rdiv_mul_cancel x y := RightIsostrophe.ext <| by
    change Quasigroup.rdiv (x.ofRightIso * Loop.rightInv y.ofRightIso)
      (Loop.rightInv y.ofRightIso) = x.ofRightIso
    exact Quasigroup.mul_rdiv_cancel _ _
  mul_rdiv_cancel x y := RightIsostrophe.ext <| by
    change Quasigroup.rdiv x.ofRightIso (Loop.rightInv y.ofRightIso) * Loop.rightInv y.ofRightIso =
      x.ofRightIso
    exact Quasigroup.rdiv_mul_cancel _ _

@[simp, grind =] theorem ofRightIso_one : (1 : RightIsostrophe Q).ofRightIso = 1 := rfl
@[simp, grind =] theorem ofRightIso_mul (x y : RightIsostrophe Q) :
    (x * y).ofRightIso = Quasigroup.rdiv x.ofRightIso (Loop.rightInv y.ofRightIso) := rfl
@[simp, grind =] theorem ofRightIso_ldiv (x y : RightIsostrophe Q) :
    (Quasigroup.ldiv x y).ofRightIso =
      Loop.leftInv (Quasigroup.ldiv y.ofRightIso x.ofRightIso) := rfl
@[simp, grind =] theorem ofRightIso_rdiv (x y : RightIsostrophe Q) :
    (Quasigroup.rdiv x y).ofRightIso = x.ofRightIso * Loop.rightInv y.ofRightIso := rfl
@[simp, grind =] theorem toRightIso_one : toRightIso (1 : Q) = 1 := rfl
@[simp, grind =] theorem toRightIso_mul (x y : Q) :
    toRightIso x * toRightIso y = toRightIso (Quasigroup.rdiv x (Loop.rightInv y)) := rfl
@[simp, grind =] theorem toRightIso_ldiv (x y : Q) :
    Quasigroup.ldiv (toRightIso x) (toRightIso y) =
      toRightIso (Loop.leftInv (Quasigroup.ldiv y x)) := rfl
@[simp, grind =] theorem toRightIso_rdiv (x y : Q) :
    Quasigroup.rdiv (toRightIso x) (toRightIso y) = toRightIso (x * Loop.rightInv y) := rfl

@[simp, grind =] theorem ofRightIso_leftInv (x : RightIsostrophe Q) :
    (Loop.leftInv x).ofRightIso = Loop.rightInv x.ofRightIso := by
  change (Quasigroup.rdiv 1 x).ofRightIso = Loop.rightInv x.ofRightIso
  rw [ofRightIso_rdiv, ofRightIso_one, one_mul]

@[simp, grind =] theorem ofRightIso_rightInv (x : RightIsostrophe Q) :
    (Loop.rightInv x).ofRightIso = Loop.leftInv x.ofRightIso := by
  change (Quasigroup.ldiv x 1).ofRightIso = Loop.leftInv x.ofRightIso
  rw [ofRightIso_ldiv, ofRightIso_one, Loop.one_ldiv]

@[simp, grind =] theorem toRightIso_leftInv (x : Q) :
    Loop.leftInv (toRightIso x) = toRightIso (Loop.rightInv x) :=
  RightIsostrophe.ext (ofRightIso_leftInv (toRightIso x))

@[simp, grind =] theorem toRightIso_rightInv (x : Q) :
    Loop.rightInv (toRightIso x) = toRightIso (Loop.leftInv x) :=
  RightIsostrophe.ext (ofRightIso_rightInv (toRightIso x))

theorem leftMulPerm_toRightIso_apply (a x : Q) :
    Quasigroup.leftMulPerm (toRightIso a) (toRightIso x) =
      toRightIso (Quasigroup.rdiv a (Loop.rightInv x)) := rfl

theorem leftMulPerm_toRightIso_symm_apply (a x : Q) :
    (Quasigroup.leftMulPerm (toRightIso a)).symm (toRightIso x) =
      toRightIso (Loop.leftInv (Quasigroup.ldiv x a)) := rfl

theorem rightMulPerm_toRightIso_apply (a x : Q) :
    Quasigroup.rightMulPerm (toRightIso a) (toRightIso x) =
      toRightIso (Quasigroup.rdiv x (Loop.rightInv a)) := rfl

theorem rightMulPerm_toRightIso_symm_apply (a x : Q) :
    (Quasigroup.rightMulPerm (toRightIso a)).symm (toRightIso x) =
      toRightIso (x * Loop.rightInv a) := rfl

theorem ofRightIso_leftMulPerm (a x : RightIsostrophe Q) :
    (Quasigroup.leftMulPerm a x).ofRightIso =
      Quasigroup.rdiv a.ofRightIso (Loop.rightInv x.ofRightIso) := rfl

theorem ofRightIso_rightMulPerm (a x : RightIsostrophe Q) :
    (Quasigroup.rightMulPerm a x).ofRightIso =
      Quasigroup.rdiv x.ofRightIso (Loop.rightInv a.ofRightIso) := rfl

end LoopInst
end RightIsostrophe

export RightIsostrophe (toRightIso)

/-- Conjugation group isomorphism `Equiv.Perm Q ≃* Equiv.Perm (RightIsostrophe Q)` induced by
`RightIsostrophe.equiv Q`. -/
def permConjRightIso {Q : Type*} : Equiv.Perm Q ≃* Equiv.Perm (RightIsostrophe Q) :=
  (RightIsostrophe.equiv Q).permCongrHom

@[simp, grind =]
theorem permConjRightIso_apply {Q : Type*} (σ : Equiv.Perm Q) (x : Q) :
    permConjRightIso σ (toRightIso x) = toRightIso (σ x) := rfl

@[simp, grind =]
theorem permConjRightIso_symm_apply {Q : Type*} (σ : Equiv.Perm (RightIsostrophe Q)) (x : Q) :
    permConjRightIso.symm σ x = (σ (toRightIso x)).ofRightIso := rfl

@[simp, grind =]
theorem ofRightIso_permConjRightIso {Q : Type*} (σ : Equiv.Perm Q) (x : RightIsostrophe Q) :
    (permConjRightIso σ x).ofRightIso = σ x.ofRightIso := rfl

namespace RightIsostrophe
variable {Q : Type*} [Loop Q]

@[simp]
theorem rightMulPerm_toRightIso (a : Q) :
    Quasigroup.rightMulPerm (toRightIso a) =
      permConjRightIso (Quasigroup.rightMulPerm (Loop.rightInv a))⁻¹ := by
  refine Equiv.ext fun x ↦ RightIsostrophe.ext ?_
  simp only [Quasigroup.rightMulPerm_apply, ofRightIso_mul, ofRightIso_toRightIso,
    Equiv.Perm.inv_def, ofRightIso_permConjRightIso, Quasigroup.rightMulPerm_symm_apply]

@[simp]
theorem leftInvPerm_rightIsostrophe :
    leftInvPerm (RightIsostrophe Q) = permConjRightIso (rightInvPerm Q) := by
  refine Equiv.ext fun x ↦ RightIsostrophe.ext ?_
  simp only [leftInvPerm_apply, ofRightIso_leftInv, ofRightIso_permConjRightIso,
    rightInvPerm_apply]

@[simp]
theorem rightInvPerm_rightIsostrophe :
    rightInvPerm (RightIsostrophe Q) = permConjRightIso (leftInvPerm Q) := by
  refine Equiv.ext fun x ↦ RightIsostrophe.ext ?_
  simp only [rightInvPerm_apply, ofRightIso_rightInv, ofRightIso_permConjRightIso,
    leftInvPerm_apply]

end RightIsostrophe

/-- A loop `Q` has the right inverse property if and only if multiplication in its principal right
isostrophe agrees with multiplication in `Q`. -/
theorem hasRightInverseProperty_iff_rightIsostrophe_mul_eq {Q : Type*} [Loop Q] :
    Loop.HasRightInverseProperty Q ↔
      ∀ x y : Q, (toRightIso x * toRightIso y).ofRightIso = x * y := by
  simp only [Loop.hasRightInverseProperty_iff, RightIsostrophe.toRightIso_mul,
    RightIsostrophe.ofRightIso_toRightIso, Quasigroup.rdiv_eq_iff]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-! ### Involution of the Principal Right Isostrophe -/

/-- Double passage to the principal right isostrophe recovers the original multiplication on `Q`. -/
theorem rightIsostrophe_involutive {Q : Type*} [Loop Q] (x y : Q) :
    (toRightIso (toRightIso x) * toRightIso (toRightIso y)).ofRightIso.ofRightIso = x * y := by
  simp only [RightIsostrophe.toRightIso_mul, RightIsostrophe.toRightIso_rightInv,
    RightIsostrophe.toRightIso_rdiv, Loop.rightInv_leftInv, RightIsostrophe.ofRightIso_toRightIso]

/-- Canonical multiplicative isomorphism from `RightIsostrophe (RightIsostrophe Q)` onto `Q`
identifying the principal right isostrophe of `RightIsostrophe Q` with `Q`. -/
def rightIsostrophe_mulEquiv (Q : Type*) [Loop Q] : RightIsostrophe (RightIsostrophe Q) ≃* Q where
  toFun x := x.ofRightIso.ofRightIso
  invFun x := toRightIso (toRightIso x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := by
    rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩
    exact rightIsostrophe_involutive x y

@[simp, grind =]
theorem rightIsostrophe_mulEquiv_apply {Q : Type*} [Loop Q]
    (x : RightIsostrophe (RightIsostrophe Q)) :
    rightIsostrophe_mulEquiv Q x = x.ofRightIso.ofRightIso := rfl

@[simp, grind =]
theorem rightIsostrophe_mulEquiv_symm_apply {Q : Type*} [Loop Q] (x : Q) :
    (rightIsostrophe_mulEquiv Q).symm x = toRightIso (toRightIso x) := rfl

/-! ### Subloops and Normal Subloops of the Principal Right Isostrophe -/

private theorem mem_toRightIso_image_iff {Q : Type*} {S : Set Q} {x : RightIsostrophe Q} :
    x ∈ toRightIso '' S ↔ x.ofRightIso ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨x.ofRightIso, hx, rfl⟩

private theorem isSubloop_rightIsostrophe_of_isSubloop {Q : Type*} [Loop Q] {S : Set Q}
    (hS : Loop.IsSubloop S) : Loop.IsSubloop (toRightIso '' S) := by
  refine ⟨⟨1, hS.one_mem, RightIsostrophe.toRightIso_one⟩, ?_, ?_, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ hx hy
    rw [mem_toRightIso_image_iff] at hx hy ⊢
    exact hS.rdiv_mem hx (hS.ldiv_mem hy hS.one_mem)
  · rintro ⟨x⟩ ⟨y⟩ hx hy
    rw [mem_toRightIso_image_iff] at hx hy ⊢
    exact hS.rdiv_mem hS.one_mem (hS.ldiv_mem hy hx)
  · rintro ⟨x⟩ ⟨y⟩ hx hy
    rw [mem_toRightIso_image_iff] at hx hy ⊢
    exact hS.mul_mem hx (hS.ldiv_mem hy hS.one_mem)

/-- A subset `S ⊆ Q` is a subloop of `Q` if and only if its image under `toRightIso` is a subloop
of `RightIsostrophe Q`. -/
theorem isSubloop_rightIsostrophe_iff {Q : Type*} [Loop Q] {S : Set Q} :
    Loop.IsSubloop (toRightIso '' S) ↔ Loop.IsSubloop S := by
  refine ⟨fun hS' ↦ ?_, isSubloop_rightIsostrophe_of_isSubloop⟩
  have hS'' := isSubloop_rightIsostrophe_of_isSubloop hS'
  let e := rightIsostrophe_mulEquiv Q
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [rightIsostrophe_mulEquiv_apply, RightIsostrophe.ofRightIso_one,
      mem_toRightIso_image_iff] using hS''.one_mem
  · intro x y hx hy
    have hx' : e.symm x ∈ toRightIso '' (toRightIso '' S) := ⟨toRightIso x, ⟨x, hx, rfl⟩, rfl⟩
    have hy' : e.symm y ∈ toRightIso '' (toRightIso '' S) := ⟨toRightIso y, ⟨y, hy, rfl⟩, rfl⟩
    have hm := mem_toRightIso_image_iff.mp (mem_toRightIso_image_iff.mp (hS''.mul_mem hx' hy'))
    have hmap : e (e.symm x * e.symm y) = x * y := by
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
    simpa only [← hmap, e, rightIsostrophe_mulEquiv_apply] using hm
  · intro x y hx hy
    have hx' : e.symm x ∈ toRightIso '' (toRightIso '' S) := ⟨toRightIso x, ⟨x, hx, rfl⟩, rfl⟩
    have hy' : e.symm y ∈ toRightIso '' (toRightIso '' S) := ⟨toRightIso y, ⟨y, hy, rfl⟩, rfl⟩
    have hmem := hS''.ldiv_mem hx' hy'
    have hmap : e (Quasigroup.ldiv (e.symm x) (e.symm y)) = Quasigroup.ldiv x y := by
      have hl := Loop.map_ldiv e.toMonoidHom (e.symm x) (e.symm y)
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using hl
    have hm := mem_toRightIso_image_iff.mp (mem_toRightIso_image_iff.mp hmem)
    simpa only [← hmap, e, rightIsostrophe_mulEquiv_apply] using hm
  · intro x y hx hy
    have hx' : e.symm x ∈ toRightIso '' (toRightIso '' S) := ⟨toRightIso x, ⟨x, hx, rfl⟩, rfl⟩
    have hy' : e.symm y ∈ toRightIso '' (toRightIso '' S) := ⟨toRightIso y, ⟨y, hy, rfl⟩, rfl⟩
    have hmem := hS''.rdiv_mem hx' hy'
    have hmap : e (Quasigroup.rdiv (e.symm x) (e.symm y)) = Quasigroup.rdiv x y := by
      have hr := Loop.map_rdiv e.toMonoidHom (e.symm x) (e.symm y)
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using hr
    have hm := mem_toRightIso_image_iff.mp (mem_toRightIso_image_iff.mp hmem)
    simpa only [← hmap, e, rightIsostrophe_mulEquiv_apply] using hm

private theorem isNormalSubloop_rightIsostrophe_of_isNormalSubloop {Q : Type*} [Loop Q]
    {N : Set Q} (hN : Loop.IsNormalSubloop N) : Loop.IsNormalSubloop (toRightIso '' N) := by
  let qHom : RightIsostrophe Q →* RightIsostrophe (Loop.Quotient N hN) :=
    { toFun := fun x ↦ toRightIso (Loop.Quotient.mk' hN x.ofRightIso)
      map_one' := rfl
      map_mul' := fun x y ↦ by
        simp only [RightIsostrophe.ofRightIso_mul, Loop.map_rdiv, Loop.map_rightInv,
          RightIsostrophe.toRightIso_mul] }
  have hq (x : RightIsostrophe Q) : qHom x = toRightIso (Loop.Quotient.mk' hN x.ofRightIso) := rfl
  have hker : {x : RightIsostrophe Q | qHom x = 1} = toRightIso '' N := by
    ext x
    simp only [Set.mem_ofPred_eq, hq, ← RightIsostrophe.toRightIso_one,
      RightIsostrophe.toRightIso_inj, Loop.Quotient.mk'_eq_one_iff, mem_toRightIso_image_iff]
  exact hker ▸ Loop.isNormalSubloop_ker qHom

/-- A subset `N ⊆ Q` is a normal subloop of `Q` if and only if its image under `toRightIso` is a
normal subloop of `RightIsostrophe Q`. -/
theorem isNormalSubloop_rightIsostrophe_iff {Q : Type*} [Loop Q] {N : Set Q} :
    Loop.IsNormalSubloop (toRightIso '' N) ↔ Loop.IsNormalSubloop N := by
  refine ⟨fun hN' ↦ ?_, isNormalSubloop_rightIsostrophe_of_isNormalSubloop⟩
  have hN'' := isNormalSubloop_rightIsostrophe_of_isNormalSubloop hN'
  let qHom : Q →* Loop.Quotient (toRightIso '' (toRightIso '' N)) hN'' :=
    (Loop.Quotient.mk' hN'').comp (rightIsostrophe_mulEquiv Q).symm.toMonoidHom
  have hker : {x : Q | qHom x = 1} = N := by
    ext x
    simp only [Set.mem_ofPred_eq, qHom, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, Loop.Quotient.mk'_eq_one_iff, rightIsostrophe_mulEquiv_symm_apply,
      mem_toRightIso_image_iff, RightIsostrophe.ofRightIso_toRightIso]
  exact hker ▸ Loop.isNormalSubloop_ker qHom

/-! ### Autotopism Correspondence for the Principal Right Isostrophe -/

/-- A triple `(conj α, conj β, conj γ)` of permutations is an autotopism of `RightIsostrophe Q`
if and only if `(γ, ρ * β * λ, α)` is an autotopism of `Q`. -/
theorem isAutotopism_rightIsostrophe_iff {Q : Type*} [Loop Q] {α β γ : Equiv.Perm Q} :
    IsAutotopism (permConjRightIso α) (permConjRightIso β) (permConjRightIso γ) ↔
      IsAutotopism γ (rightInvPerm Q * β * leftInvPerm Q) α := by
  constructor
  · intro h x y
    have h' := congrArg RightIsostrophe.ofRightIso
      (h (toRightIso (x * y)) (toRightIso (Loop.leftInv y)))
    simp only [permConjRightIso_apply, RightIsostrophe.toRightIso_mul,
      RightIsostrophe.ofRightIso_toRightIso, Loop.rightInv_leftInv,
      Quasigroup.mul_rdiv_cancel] at h'
    have heq := Quasigroup.rdiv_eq_iff.mp h'
    simpa only [Equiv.Perm.mul_apply, rightInvPerm_apply, leftInvPerm_apply] using heq
  · intro h x y
    apply RightIsostrophe.ext
    have h' := h (Quasigroup.rdiv x.ofRightIso (Loop.rightInv y.ofRightIso))
      (Loop.rightInv y.ofRightIso)
    simp only [Equiv.Perm.mul_apply, rightInvPerm_apply, leftInvPerm_apply,
      Loop.leftInv_rightInv, Quasigroup.rdiv_mul_cancel] at h'
    simp only [RightIsostrophe.ofRightIso_mul, ofRightIso_permConjRightIso]
    exact Quasigroup.rdiv_eq_iff.mpr h'

/-- Dual form of the autotopism correspondence: `(α, β, γ)` is an autotopism of `Q` if and only
if `(conj γ, conj (λ * β * ρ), conj α)` is an autotopism of `RightIsostrophe Q`. -/
theorem isAutotopism_iff_rightIsostrophe {Q : Type*} [Loop Q] {α β γ : Equiv.Perm Q} :
    IsAutotopism α β γ ↔
      IsAutotopism (permConjRightIso γ)
        (permConjRightIso (leftInvPerm Q * β * rightInvPerm Q)) (permConjRightIso α) := by
  rw [isAutotopism_rightIsostrophe_iff]
  have hinv : rightInvPerm Q * (leftInvPerm Q * β * rightInvPerm Q) * leftInvPerm Q = β := by
    have h1 : rightInvPerm Q * leftInvPerm Q = 1 := by
      rw [← leftInvPerm_inv, inv_mul_cancel]
    calc rightInvPerm Q * (leftInvPerm Q * β * rightInvPerm Q) * leftInvPerm Q
        = (rightInvPerm Q * leftInvPerm Q) * β * (rightInvPerm Q * leftInvPerm Q) := by
          simp only [mul_assoc]
      _ = β := by rw [h1, one_mul, mul_one]
  rw [hinv]

/-- Canonical group isomorphism `Autotopism (RightIsostrophe Q) ≃* Autotopism Q` sending
`(α, β, γ)` to `(γ', ρ * β' * λ, α')` after unwrapping conjugation. -/
def autotopismRightIsostropheEquiv (Q : Type*) [Loop Q] :
    Autotopism (RightIsostrophe Q) ≃* Autotopism Q where
  toFun t :=
    ⟨permConjRightIso.symm t.trd,
     rightInvPerm Q * permConjRightIso.symm t.snd * leftInvPerm Q,
     permConjRightIso.symm t.fst,
     by
       have ht := t.isAutotopism
       rw [← permConjRightIso.apply_symm_apply t.fst,
           ← permConjRightIso.apply_symm_apply t.snd,
           ← permConjRightIso.apply_symm_apply t.trd] at ht
       exact isAutotopism_rightIsostrophe_iff.mp ht⟩
  invFun t :=
    ⟨permConjRightIso t.trd,
     permConjRightIso (leftInvPerm Q * t.snd * rightInvPerm Q),
     permConjRightIso t.fst,
     isAutotopism_iff_rightIsostrophe.mp t.isAutotopism⟩
  left_inv t := by
    have hlr : leftInvPerm Q * rightInvPerm Q = 1 := by
      rw [← rightInvPerm_inv, inv_mul_cancel]
    have hmid : leftInvPerm Q * (rightInvPerm Q * permConjRightIso.symm t.snd * leftInvPerm Q) *
        rightInvPerm Q = permConjRightIso.symm t.snd := by
      calc leftInvPerm Q * (rightInvPerm Q * permConjRightIso.symm t.snd * leftInvPerm Q) *
            rightInvPerm Q
          = (leftInvPerm Q * rightInvPerm Q) * permConjRightIso.symm t.snd *
              (leftInvPerm Q * rightInvPerm Q) := by simp only [mul_assoc]
        _ = permConjRightIso.symm t.snd := by rw [hlr, one_mul, mul_one]
    refine Autotopism.ext (permConjRightIso.apply_symm_apply t.fst) ?_
      (permConjRightIso.apply_symm_apply t.trd)
    simp only [hmid, permConjRightIso.apply_symm_apply]
  right_inv t := by
    have hrl : rightInvPerm Q * leftInvPerm Q = 1 := by
      rw [← leftInvPerm_inv, inv_mul_cancel]
    refine Autotopism.ext (permConjRightIso.symm_apply_apply t.fst) ?_
      (permConjRightIso.symm_apply_apply t.trd)
    simp only [MulEquiv.symm_apply_apply]
    calc rightInvPerm Q * (leftInvPerm Q * t.snd * rightInvPerm Q) * leftInvPerm Q
        = (rightInvPerm Q * leftInvPerm Q) * t.snd * (rightInvPerm Q * leftInvPerm Q) := by
          simp only [mul_assoc]
      _ = t.snd := by rw [hrl, one_mul, mul_one]
  map_mul' s t := by
    have hlr : leftInvPerm Q * rightInvPerm Q = 1 := by
      rw [← rightInvPerm_inv, inv_mul_cancel]
    refine Autotopism.ext (map_mul permConjRightIso.symm s.trd t.trd) ?_
      (map_mul permConjRightIso.symm s.fst t.fst)
    simp only [Autotopism.snd_mul, map_mul]
    calc rightInvPerm Q * (permConjRightIso.symm s.snd * permConjRightIso.symm t.snd) *
          leftInvPerm Q
        = (rightInvPerm Q * permConjRightIso.symm s.snd) * (leftInvPerm Q * rightInvPerm Q) *
            (permConjRightIso.symm t.snd * leftInvPerm Q) := by
          rw [hlr, mul_one]
          simp only [mul_assoc]
      _ = (rightInvPerm Q * permConjRightIso.symm s.snd * leftInvPerm Q) *
            (rightInvPerm Q * permConjRightIso.symm t.snd * leftInvPerm Q) := by
          simp only [mul_assoc]

@[simp]
theorem autotopismRightIsostropheEquiv_fst {Q : Type*} [Loop Q]
    (t : Autotopism (RightIsostrophe Q)) :
    (autotopismRightIsostropheEquiv Q t).fst = permConjRightIso.symm t.trd := rfl

@[simp]
theorem autotopismRightIsostropheEquiv_snd {Q : Type*} [Loop Q]
    (t : Autotopism (RightIsostrophe Q)) :
    (autotopismRightIsostropheEquiv Q t).snd =
      rightInvPerm Q * permConjRightIso.symm t.snd * leftInvPerm Q := rfl

@[simp]
theorem autotopismRightIsostropheEquiv_trd {Q : Type*} [Loop Q]
    (t : Autotopism (RightIsostrophe Q)) :
    (autotopismRightIsostropheEquiv Q t).trd = permConjRightIso.symm t.fst := rfl

@[simp]
theorem autotopismRightIsostropheEquiv_symm_fst {Q : Type*} [Loop Q] (t : Autotopism Q) :
    ((autotopismRightIsostropheEquiv Q).symm t).fst = permConjRightIso t.trd := rfl

@[simp]
theorem autotopismRightIsostropheEquiv_symm_snd {Q : Type*} [Loop Q] (t : Autotopism Q) :
    ((autotopismRightIsostropheEquiv Q).symm t).snd =
      permConjRightIso (leftInvPerm Q * t.snd * rightInvPerm Q) := rfl

@[simp]
theorem autotopismRightIsostropheEquiv_symm_trd {Q : Type*} [Loop Q] (t : Autotopism Q) :
    ((autotopismRightIsostropheEquiv Q).symm t).trd = permConjRightIso t.fst := rfl

/-! ### Nuclei of the Principal Right Isostrophe -/

private theorem mem_midNucleus_iff_isAutotopism_rdiv {Q : Type*} [Loop Q] {a : Q} :
    a ∈ Loop.midNucleus Q ↔
      IsAutotopism (Quasigroup.rightMulPerm (Loop.rightInv a))⁻¹
        (Quasigroup.leftMulPerm a)⁻¹ 1 := by
  constructor
  · intro ha
    have hinv_eq : Loop.leftInv a = Loop.rightInv a := by
      have h1 := ha (Loop.leftInv a) (Loop.rightInv a)
      rw [Loop.leftInv_mul, Loop.mul_rightInv, one_mul, mul_one] at h1
      exact h1.symm
    have hrinv_mem : Loop.rightInv a ∈ Loop.midNucleus Q :=
      Loop.isSubloop_midNucleus.ldiv_mem ha Loop.one_mem_midNucleus
    have hrr : Loop.rightInv (Loop.rightInv a) = a := by
      rw [← hinv_eq, Loop.rightInv_leftInv]
    simpa only [hrr] using mem_midNucleus_iff_isAutotopism.mp hrinv_mem
  · intro h
    obtain ⟨_, hβ, hb⟩ := autotopism_id_trd h
    set b := (Quasigroup.leftMulPerm a)⁻¹ 1
    have ha_eq : a = Loop.rightInv b := by
      have hL : Quasigroup.leftMulPerm a = Quasigroup.leftMulPerm (Loop.rightInv b) :=
        inv_inj.mp hβ
      simpa only [Quasigroup.leftMulPerm_apply, mul_one] using DFunLike.congr_fun hL 1
    exact ha_eq ▸ Loop.isSubloop_midNucleus.ldiv_mem hb Loop.one_mem_midNucleus

/-- Membership of `toRightIso a` in the left nucleus of `RightIsostrophe Q` is equivalent to
membership of `a` in the left nucleus of `Q`. -/
theorem toRightIso_mem_leftNucleus_iff {Q : Type*} [Loop Q] {a : Q} :
    toRightIso a ∈ Loop.leftNucleus (RightIsostrophe Q) ↔ a ∈ Loop.leftNucleus Q := by
  constructor
  · intro ha
    have h := (mem_leftNucleus_iff_isAutotopism (Q := RightIsostrophe Q)).mp ha
    have hL : Quasigroup.leftMulPerm (toRightIso a) =
        permConjRightIso (Quasigroup.leftMulPerm a) := by
      refine Equiv.ext fun u ↦ RightIsostrophe.ext ?_
      have h1 := congrArg RightIsostrophe.ofRightIso
        (ha (toRightIso u.ofRightIso) (toRightIso (Loop.leftInv u.ofRightIso)))
      simp only [RightIsostrophe.toRightIso_mul, Loop.rightInv_leftInv, Loop.rdiv_self,
        RightIsostrophe.toRightIso_one, mul_one, RightIsostrophe.ofRightIso_toRightIso] at h1
      have h2 := (Quasigroup.rdiv_eq_iff.mp h1).symm
      simpa only [Quasigroup.leftMulPerm_apply, RightIsostrophe.ofRightIso_mul,
        RightIsostrophe.ofRightIso_toRightIso, ofRightIso_permConjRightIso] using h2
    rw [hL] at h
    have h' : IsAutotopism (permConjRightIso (Quasigroup.leftMulPerm a)) (permConjRightIso 1)
        (permConjRightIso (Quasigroup.leftMulPerm a)) := by
      simpa only [map_one] using h
    have hQ := isAutotopism_rightIsostrophe_iff.mp h'
    have hid : rightInvPerm Q * 1 * leftInvPerm Q = 1 := by
      rw [mul_one, ← leftInvPerm_inv, inv_mul_cancel]
    rw [hid] at hQ
    exact mem_leftNucleus_iff_isAutotopism.mpr hQ
  · intro ha
    have h := mem_leftNucleus_iff_isAutotopism.mp ha
    have h' := isAutotopism_iff_rightIsostrophe.mp h
    have hid : leftInvPerm Q * 1 * rightInvPerm Q = 1 := by
      rw [mul_one, ← rightInvPerm_inv, inv_mul_cancel]
    rw [hid, map_one] at h'
    have ha' := (autotopism_id_snd h').2.2
    simpa only [← RightIsostrophe.toRightIso_one, permConjRightIso_apply,
      Quasigroup.leftMulPerm_apply, mul_one] using ha'

/-- Membership of `toRightIso a` in the right nucleus of `RightIsostrophe Q` is equivalent to
membership of `a` in the middle nucleus of `Q`. -/
theorem toRightIso_mem_rightNucleus_iff {Q : Type*} [Loop Q] {a : Q} :
    toRightIso a ∈ Loop.rightNucleus (RightIsostrophe Q) ↔ a ∈ Loop.midNucleus Q := by
  constructor
  · intro ha
    have h := mem_rightNucleus_iff_isAutotopism.mp ha
    rw [RightIsostrophe.rightMulPerm_toRightIso] at h
    have h' : IsAutotopism (permConjRightIso 1)
        (permConjRightIso (Quasigroup.rightMulPerm (Loop.rightInv a))⁻¹)
        (permConjRightIso (Quasigroup.rightMulPerm (Loop.rightInv a))⁻¹) := by
      simpa only [map_one] using h
    have hQ := isAutotopism_rightIsostrophe_iff.mp h'
    obtain ⟨_, _, hmem⟩ := autotopism_id_trd hQ
    set c := (rightInvPerm Q * (Quasigroup.rightMulPerm (Loop.rightInv a))⁻¹ * leftInvPerm Q) 1
    have hc : Loop.rightInv a = c := by
      have hα := (autotopism_id_trd hQ).1
      have hR : Quasigroup.rightMulPerm (Loop.rightInv a) = Quasigroup.rightMulPerm c :=
        inv_inj.mp hα
      simpa only [Quasigroup.rightMulPerm_apply, one_mul] using DFunLike.congr_fun hR 1
    have hrinv_mem : Loop.rightInv a ∈ Loop.midNucleus Q := hc ▸ hmem
    have ha_eq : a = Loop.leftInv (Loop.rightInv a) := (Loop.leftInv_rightInv a).symm
    exact ha_eq ▸ Loop.isSubloop_midNucleus.rdiv_mem Loop.one_mem_midNucleus hrinv_mem
  · intro ha
    have h := mem_midNucleus_iff_isAutotopism_rdiv.mp ha
    have h' := isAutotopism_iff_rightIsostrophe.mp h
    rw [map_one, ← RightIsostrophe.rightMulPerm_toRightIso] at h'
    have ha' := (autotopism_id_fst h').2.2
    simpa only [Quasigroup.rightMulPerm_apply, one_mul] using ha'

/-- Membership of `toRightIso a` in the middle nucleus of `RightIsostrophe Q` is equivalent to
membership of `a` in the right nucleus of `Q`. -/
theorem toRightIso_mem_midNucleus_iff {Q : Type*} [Loop Q] {a : Q} :
    toRightIso a ∈ Loop.midNucleus (RightIsostrophe Q) ↔ a ∈ Loop.rightNucleus Q := by
  have h1 : toRightIso (toRightIso a) ∈ Loop.rightNucleus (RightIsostrophe (RightIsostrophe Q)) ↔
      toRightIso a ∈ Loop.midNucleus (RightIsostrophe Q) :=
    toRightIso_mem_rightNucleus_iff
  rw [← h1]
  let e := rightIsostrophe_mulEquiv Q
  simp only [Loop.mem_rightNucleus_iff]
  constructor
  · intro h x y
    have hxy := congrArg e (h (e.symm x) (e.symm y))
    simpa only [map_mul, e.apply_symm_apply, e, rightIsostrophe_mulEquiv_apply,
      RightIsostrophe.ofRightIso_toRightIso] using hxy
  · intro h ⟨⟨x⟩⟩ ⟨⟨y⟩⟩
    apply e.injective
    simp only [map_mul, e, rightIsostrophe_mulEquiv_apply, RightIsostrophe.ofRightIso_toRightIso]
    exact h x y

/-- The left nucleus of `RightIsostrophe Q` is the image of `Loop.leftNucleus Q` under
`toRightIso`. -/
theorem leftNucleus_rightIsostrophe (Q : Type*) [Loop Q] :
    Loop.leftNucleus (RightIsostrophe Q) = toRightIso '' Loop.leftNucleus Q := by
  ext ⟨a⟩
  simp only [mem_toRightIso_image_iff]
  exact toRightIso_mem_leftNucleus_iff

/-- The right nucleus of `RightIsostrophe Q` is the image of `Loop.midNucleus Q` under
`toRightIso`. -/
theorem rightNucleus_rightIsostrophe (Q : Type*) [Loop Q] :
    Loop.rightNucleus (RightIsostrophe Q) = toRightIso '' Loop.midNucleus Q := by
  ext ⟨a⟩
  simp only [mem_toRightIso_image_iff]
  exact toRightIso_mem_rightNucleus_iff

/-- The middle nucleus of `RightIsostrophe Q` is the image of `Loop.rightNucleus Q` under
`toRightIso`. -/
theorem midNucleus_rightIsostrophe (Q : Type*) [Loop Q] :
    Loop.midNucleus (RightIsostrophe Q) = toRightIso '' Loop.rightNucleus Q := by
  ext ⟨a⟩
  simp only [mem_toRightIso_image_iff]
  exact toRightIso_mem_midNucleus_iff

/-! ### Source Proof Typo Witness on `Multiplicative (ZMod 3)` -/

/-- Counterexample on `Multiplicative (ZMod 3)` showing that in the proof of the nucleus
correspondence for the principal right isostrophe, the triple with `R_{a^r}` instead of
`R_{a^r}⁻¹` fails to be an autotopism of `RightIsostrophe Q` for `a = Multiplicative.ofAdd 1`,
whereas the corrected triple with `R_{a^r}⁻¹` is an autotopism. -/
theorem zmod3_iso_atp_proof_typo :
    let Q := Multiplicative (ZMod 3)
    let a : Q := Multiplicative.ofAdd (1 : ZMod 3)
    a ∈ Loop.midNucleus Q ∧
      ¬ IsAutotopism (1 : Equiv.Perm (RightIsostrophe Q))
          (permConjRightIso
            (leftInvPerm Q * (Quasigroup.leftMulPerm a)⁻¹ * rightInvPerm Q))
          (permConjRightIso (Quasigroup.rightMulPerm (Loop.rightInv a))) ∧
      IsAutotopism (1 : Equiv.Perm (RightIsostrophe Q))
          (permConjRightIso
            (leftInvPerm Q * (Quasigroup.leftMulPerm a)⁻¹ * rightInvPerm Q))
          (permConjRightIso (Quasigroup.rightMulPerm (Loop.rightInv a))⁻¹) := by
  intro Q a
  have ha_mid : a ∈ Loop.midNucleus Q := fun x y ↦ mul_assoc x a y
  refine ⟨ha_mid, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun z : RightIsostrophe Q ↦ z.ofRightIso.toAdd)
      (h (toRightIso 1) (toRightIso 1))
    simp only [Equiv.Perm.one_apply, permConjRightIso_apply, Equiv.Perm.mul_apply,
      rightInvPerm_apply, leftInvPerm_apply, Equiv.Perm.inv_def, Quasigroup.leftMulPerm_symm_apply,
      Quasigroup.rightMulPerm_apply, RightIsostrophe.toRightIso_mul,
      RightIsostrophe.ofRightIso_toRightIso, Loop.group_rdiv, Loop.group_rightInv,
      Loop.group_ldiv, Loop.group_leftInv, mul_one, one_mul, inv_one, inv_inv] at h1
    change (1 : ZMod 3) = (-1 : ZMod 3) at h1
    revert h1
    decide
  · have h := isAutotopism_iff_rightIsostrophe.mp
      (mem_midNucleus_iff_isAutotopism_rdiv.mp ha_mid)
    simpa only [map_one, mul_assoc] using h

end Papers.arxiv_2510_19961
