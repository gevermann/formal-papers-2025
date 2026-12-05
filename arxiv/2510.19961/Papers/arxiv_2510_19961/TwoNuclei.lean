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

public import Papers.arxiv_2510_19961.Isostrophe
public import Papers.arxiv_2510_19961.CentralSquares
public import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Fintype.Fin

/-!
# Loops with Squares in Two Nuclei

Formalization of Section 4 (*Loops with squares in two nuclei*) of *Loops with squares in two
nuclei* (Kinyon–Phillips, arXiv:2510.19961), proved entirely under standard Lean axioms on top of
`Papers.«arxiv-2510.19961».Isostrophe`, `Papers.«arxiv-2510.19961».CentralSquares`,
`Papers.«arxiv-2510.19961».Basics`, and `PaperLib.Algebra.Loop`.

## Main declarations

- Nuclear inverse API: `leftInv_eq_rightInv_of_mem_leftNucleus`,
  `leftInv_eq_rightInv_of_mem_midNucleus`, `leftInv_eq_rightInv_of_mem_rightNucleus`,
  `leftMulPerm_inv_of_mem_leftNucleus`, `leftMulPerm_inv_of_mem_midNucleus`,
  `rightMulPerm_inv_of_mem_rightNucleus`, `rightMulPerm_inv_of_mem_midNucleus`.
- Square identities and right-isostrophe variety transfer:
  `sq_mul_leftInv_of_mem_leftNucleus`, `leftMulPerm_sq_mul_leftInv_of_mem_leftNucleus`,
  `hasLeftNuclearSquares_rightIsostrophe_iff`,
  `hasLeftAndRightNuclearSquares_rightIsostrophe_iff`,
  `hasLeftAndMidNuclearSquares_rightIsostrophe_iff`.
- Six-element separating loop: `Ex4_Loop6`, `Ex4_Loop6.instLoop`,
  `Ex4_Loop6.rightIsostrophe_mul_eq`, `Ex4_Loop6.midNucleus_eq`,
  `Ex4_Loop6.rightNucleus_rightIsostrophe_eq`, `Ex4_Loop6.hasMidNuclearSquares`,
  `Ex4_Loop6.not_hasRightNuclearSquares_rightIsostrophe`.
- Left-and-middle nuclear squares conjugation calculus:
  `leftMulPerm_leftInv_mul_sq`, `leftMulPerm_leftInv_mul`,
  `leftMulPerm_mul_rightInv_inv_and_mem`, `mul_mul_mem_leftMidNucleus`,
  `leftMulPerm_conj_eq_and_mem`, `leftMulPerm_inv_conj_eq_and_mem`.
- Normality theorems and corollaries:
  `leftSection_leftMidNucleus_normal_in_mulGroup`, `isNormalSubloop_leftMidNucleus`,
  `rightSection_rightMidNucleus_normal_in_mulGroup`, `isNormalSubloop_rightMidNucleus`,
  `isNormalSubloop_leftRightNucleus`, `simple_of_squaresInTwoNuclei`,
  `isNormalSubloop_nucleus_of_hasNuclearSquares`.

## Source correspondence

- `two_nuclei.tex`, Section 4 (`\label{Sec:two_nuc}`):
  - `\label{Lem:sq_ids}`, `\eqref{Eqn:x2xlx}` (lines 410–419):
    `sq_mul_leftInv_of_mem_leftNucleus`, `leftMulPerm_sq_mul_leftInv_of_mem_leftNucleus`.
  - `\label{Thm:lm=lr}` (lines 421–436): `hasLeftNuclearSquares_rightIsostrophe_iff`,
    `hasLeftAndRightNuclearSquares_rightIsostrophe_iff`,
    `hasLeftAndMidNuclearSquares_rightIsostrophe_iff`.
  - Example (lines 440–465): `Ex4_Loop6` and its multiplication, nucleus, and nuclear-squares
    verification theorems.
  - `\label{Thm:LMNuc_normal}` (lines 469–472, 577–582):
    `leftSection_leftMidNucleus_normal_in_mulGroup`, `isNormalSubloop_leftMidNucleus`, together
    with the opposite-loop dual `rightSection_rightMidNucleus_normal_in_mulGroup` and
    `isNormalSubloop_rightMidNucleus`.
  - `\label{Lem:sq_ids2}` (lines 476–500): `leftMulPerm_leftInv_mul_sq`,
    `leftMulPerm_leftInv_mul`, `leftMulPerm_mul_rightInv_inv_and_mem`.
  - `\label{Lem:xax}` (lines 502–521): `mul_mul_mem_leftMidNucleus`,
    `mul_mul_mem_leftMidNucleus'`.
  - `\label{Lem:Lconj}` (lines 523–573): `leftMulPerm_conj_eq_and_mem`,
    `leftMulPerm_inv_conj_eq_and_mem`.
  - `\label{Thm:LRNuc_normal}` (lines 586–594): `isNormalSubloop_leftRightNucleus`.
  - `\label{Cor:LMNS_simple}` (lines 596–602): `simple_of_squaresInTwoNuclei`.
  - `\label{Cor:nuc_sq}` (lines 604–610): `isNormalSubloop_nucleus_of_hasNuclearSquares`.
-/

public section

namespace Papers.arxiv_2510_19961

/-! ### Nuclear Inverse API -/

section NuclearInverseAPI
variable {Q : Type*} [Loop Q]

private theorem leftMulPerm_one : Quasigroup.leftMulPerm (1 : Q) = 1 := by
  ext y
  simp only [Quasigroup.leftMulPerm_apply, one_mul, Equiv.Perm.one_apply]

private theorem rightMulPerm_one : Quasigroup.rightMulPerm (1 : Q) = 1 := by
  ext y
  simp only [Quasigroup.rightMulPerm_apply, mul_one, Equiv.Perm.one_apply]

/-- Every element of `Loop.leftNucleus Q` has equal left and right inverses. -/
theorem leftInv_eq_rightInv_of_mem_leftNucleus {a : Q} (ha : a ∈ Loop.leftNucleus Q) :
    Loop.leftInv a = Loop.rightInv a := by
  refine Loop.leftInv_eq_iff.mpr (Quasigroup.mul_left_cancel (x := a) ?_)
  rw [← ha (Loop.rightInv a) a, Loop.mul_rightInv, one_mul, mul_one]

/-- Every element of `Loop.midNucleus Q` has equal left and right inverses. -/
theorem leftInv_eq_rightInv_of_mem_midNucleus {a : Q} (ha : a ∈ Loop.midNucleus Q) :
    Loop.leftInv a = Loop.rightInv a := by
  have h := ha (Loop.leftInv a) (Loop.rightInv a)
  rw [Loop.leftInv_mul, Loop.mul_rightInv, one_mul, mul_one] at h
  exact h.symm

/-- Every element of `Loop.rightNucleus Q` has equal left and right inverses. -/
theorem leftInv_eq_rightInv_of_mem_rightNucleus {a : Q} (ha : a ∈ Loop.rightNucleus Q) :
    Loop.leftInv a = Loop.rightInv a := by
  refine (Loop.rightInv_eq_iff.mpr (Quasigroup.mul_right_cancel (x := a) ?_)).symm
  rw [ha a (Loop.leftInv a), Loop.leftInv_mul, mul_one, one_mul]

/-- The left inverse of an element of `Loop.leftNucleus Q` lies in `Loop.leftNucleus Q`. -/
private lemma leftInv_mem_leftNucleus {a : Q} (ha : a ∈ Loop.leftNucleus Q) :
    Loop.leftInv a ∈ Loop.leftNucleus Q :=
  Loop.isSubloop_leftNucleus.rdiv_mem Loop.one_mem_leftNucleus ha

/-- The right inverse of an element of `Loop.leftNucleus Q` lies in `Loop.leftNucleus Q`. -/
private lemma rightInv_mem_leftNucleus {a : Q} (ha : a ∈ Loop.leftNucleus Q) :
    Loop.rightInv a ∈ Loop.leftNucleus Q :=
  Loop.isSubloop_leftNucleus.ldiv_mem ha Loop.one_mem_leftNucleus

/-- The left inverse of an element of `Loop.midNucleus Q` lies in `Loop.midNucleus Q`. -/
private lemma leftInv_mem_midNucleus {a : Q} (ha : a ∈ Loop.midNucleus Q) :
    Loop.leftInv a ∈ Loop.midNucleus Q :=
  Loop.isSubloop_midNucleus.rdiv_mem Loop.one_mem_midNucleus ha

/-- The right inverse of an element of `Loop.midNucleus Q` lies in `Loop.midNucleus Q`. -/
private lemma rightInv_mem_midNucleus {a : Q} (ha : a ∈ Loop.midNucleus Q) :
    Loop.rightInv a ∈ Loop.midNucleus Q :=
  Loop.isSubloop_midNucleus.ldiv_mem ha Loop.one_mem_midNucleus

/-- The left inverse of an element of `Loop.rightNucleus Q` lies in `Loop.rightNucleus Q`. -/
private lemma leftInv_mem_rightNucleus {a : Q} (ha : a ∈ Loop.rightNucleus Q) :
    Loop.leftInv a ∈ Loop.rightNucleus Q :=
  Loop.isSubloop_rightNucleus.rdiv_mem Loop.one_mem_rightNucleus ha

/-- The right inverse of an element of `Loop.rightNucleus Q` lies in `Loop.rightNucleus Q`. -/
private lemma rightInv_mem_rightNucleus {a : Q} (ha : a ∈ Loop.rightNucleus Q) :
    Loop.rightInv a ∈ Loop.rightNucleus Q :=
  Loop.isSubloop_rightNucleus.ldiv_mem ha Loop.one_mem_rightNucleus

/-- The left inverse of an element of `leftMidNucleus Q` lies in `leftMidNucleus Q`. -/
theorem leftInv_mem_leftMidNucleus {a : Q} (ha : a ∈ leftMidNucleus Q) :
    Loop.leftInv a ∈ leftMidNucleus Q :=
  ⟨leftInv_mem_leftNucleus ha.1, leftInv_mem_midNucleus ha.2⟩

/-- The right inverse of an element of `leftMidNucleus Q` lies in `leftMidNucleus Q`. -/
theorem rightInv_mem_leftMidNucleus {a : Q} (ha : a ∈ leftMidNucleus Q) :
    Loop.rightInv a ∈ leftMidNucleus Q :=
  ⟨rightInv_mem_leftNucleus ha.1, rightInv_mem_midNucleus ha.2⟩

/-- For `a ∈ Loop.leftNucleus Q`, `(leftMulPerm a)⁻¹ = leftMulPerm (rightInv a)`. -/
theorem leftMulPerm_inv_of_mem_leftNucleus {a : Q} (ha : a ∈ Loop.leftNucleus Q) :
    (Quasigroup.leftMulPerm a)⁻¹ = Quasigroup.leftMulPerm (Loop.rightInv a) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [mem_leftNucleus_iff_leftMulPerm.mp ha (Loop.rightInv a), Loop.mul_rightInv,
      leftMulPerm_one]

/-- For `a ∈ Loop.midNucleus Q`, `(leftMulPerm a)⁻¹ = leftMulPerm (rightInv a)`. -/
theorem leftMulPerm_inv_of_mem_midNucleus {a : Q} (ha : a ∈ Loop.midNucleus Q) :
    (Quasigroup.leftMulPerm a)⁻¹ = Quasigroup.leftMulPerm (Loop.rightInv a) := by
  rw [← leftInv_eq_rightInv_of_mem_midNucleus ha]
  exact inv_eq_of_mul_eq_one_left <| by
    rw [mem_midNucleus_iff_leftMulPerm.mp ha (Loop.leftInv a), Loop.leftInv_mul, leftMulPerm_one]

/-- For `a ∈ Loop.rightNucleus Q`, `(rightMulPerm a)⁻¹ = rightMulPerm (rightInv a)`. -/
theorem rightMulPerm_inv_of_mem_rightNucleus {a : Q} (ha : a ∈ Loop.rightNucleus Q) :
    (Quasigroup.rightMulPerm a)⁻¹ = Quasigroup.rightMulPerm (Loop.rightInv a) := by
  rw [← leftInv_eq_rightInv_of_mem_rightNucleus ha]
  exact inv_eq_of_mul_eq_one_right <| by
    rw [mem_rightNucleus_iff_rightMulPerm.mp ha (Loop.leftInv a), Loop.leftInv_mul,
      rightMulPerm_one]

/-- For `a ∈ Loop.midNucleus Q`, `(rightMulPerm a)⁻¹ = rightMulPerm (rightInv a)`. -/
theorem rightMulPerm_inv_of_mem_midNucleus {a : Q} (ha : a ∈ Loop.midNucleus Q) :
    (Quasigroup.rightMulPerm a)⁻¹ = Quasigroup.rightMulPerm (Loop.rightInv a) :=
  inv_eq_of_mul_eq_one_left <| by
    rw [mem_midNucleus_iff_rightMulPerm.mp ha (Loop.rightInv a), Loop.mul_rightInv,
      rightMulPerm_one]

end NuclearInverseAPI

/-! ### Left Nuclear Squares and Principal Right Isostrophe -/

section RightIsostropheSquares
variable {Q : Type*} [Loop Q]

/-- If `a * a ∈ Loop.leftNucleus Q`, then `(a * a) * Loop.leftInv a = a`. -/
theorem sq_mul_leftInv_of_mem_leftNucleus {a : Q} (ha : a * a ∈ Loop.leftNucleus Q) :
    (a * a) * Loop.leftInv a = a := by
  apply Quasigroup.mul_right_cancel (x := a)
  rw [ha (Loop.leftInv a) a, Loop.leftInv_mul, mul_one]

/-- If `a * a ∈ Loop.leftNucleus Q`, then `L_{a * a} * L_{a^ℓ} = L_a`. -/
theorem leftMulPerm_sq_mul_leftInv_of_mem_leftNucleus {a : Q} (ha : a * a ∈ Loop.leftNucleus Q) :
    Quasigroup.leftMulPerm (a * a) * Quasigroup.leftMulPerm (Loop.leftInv a) =
      Quasigroup.leftMulPerm a := by
  rw [mem_leftNucleus_iff_leftMulPerm.mp ha (Loop.leftInv a),
    sq_mul_leftInv_of_mem_leftNucleus ha]

/-- In a loop with left nuclear squares, the square of `toRightIso x` in `RightIsostrophe Q`
unwraps to `((x^r)^2)^r`. -/
theorem rightIsostrophe_sq_eq_of_hasLeftNuclearSquares (hl : HasLeftNuclearSquares Q) (x : Q) :
    (toRightIso x * toRightIso x).ofRightIso =
      Loop.rightInv (Loop.rightInv x * Loop.rightInv x) := by
  set z := Loop.rightInv x
  have hz2 : z * z ∈ Loop.leftNucleus Q := hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl z
  have hcancel : (z * z) * (Loop.rightInv (z * z) * z) = (z * z) * Loop.leftInv z := by
    rw [← hz2 (Loop.rightInv (z * z)) z, Loop.mul_rightInv, one_mul,
      sq_mul_leftInv_of_mem_leftNucleus hz2]
  have hmul : Loop.rightInv (z * z) * z = x := by
    have h1 := Quasigroup.mul_left_cancel hcancel
    simpa only [z, Loop.leftInv_rightInv] using h1
  simpa only [RightIsostrophe.toRightIso_mul, RightIsostrophe.ofRightIso_toRightIso] using
    (Quasigroup.rdiv_eq_iff.mpr hmul)

private theorem hasLeftNuclearSquares_of_mulEquiv {Q₁ Q₂ : Type*} [Loop Q₁] [Loop Q₂]
    (e : Q₁ ≃* Q₂) (h : HasLeftNuclearSquares Q₁) : HasLeftNuclearSquares Q₂ := by
  intro x y z
  obtain ⟨x₀, rfl⟩ := e.surjective x
  obtain ⟨y₀, rfl⟩ := e.surjective y
  obtain ⟨z₀, rfl⟩ := e.surjective z
  simp only [← map_mul, h x₀ y₀ z₀]

private theorem hasMidNuclearSquares_of_mulEquiv {Q₁ Q₂ : Type*} [Loop Q₁] [Loop Q₂]
    (e : Q₁ ≃* Q₂) (h : HasMidNuclearSquares Q₁) : HasMidNuclearSquares Q₂ := by
  intro x y z
  obtain ⟨x₀, rfl⟩ := e.surjective x
  obtain ⟨y₀, rfl⟩ := e.surjective y
  obtain ⟨z₀, rfl⟩ := e.surjective z
  simp only [← map_mul, h x₀ y₀ z₀]

private theorem hasRightNuclearSquares_of_mulEquiv {Q₁ Q₂ : Type*} [Loop Q₁] [Loop Q₂]
    (e : Q₁ ≃* Q₂) (h : HasRightNuclearSquares Q₁) : HasRightNuclearSquares Q₂ := by
  intro x y z
  obtain ⟨x₀, rfl⟩ := e.surjective x
  obtain ⟨y₀, rfl⟩ := e.surjective y
  obtain ⟨z₀, rfl⟩ := e.surjective z
  simp only [← map_mul, h x₀ y₀ z₀]

private theorem hasLeftNuclearSquares_rightIsostrophe_of (hl : HasLeftNuclearSquares Q) :
    HasLeftNuclearSquares (RightIsostrophe Q) := by
  rw [hasLeftNuclearSquares_iff_mem_leftNucleus]
  rintro ⟨x⟩
  have hsq : toRightIso x * toRightIso x =
      toRightIso (Loop.rightInv (Loop.rightInv x * Loop.rightInv x)) :=
    RightIsostrophe.ext (rightIsostrophe_sq_eq_of_hasLeftNuclearSquares hl x)
  rw [show (⟨x⟩ : RightIsostrophe Q) = toRightIso x from rfl, hsq,
    toRightIso_mem_leftNucleus_iff]
  exact rightInv_mem_leftNucleus (hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl _)

/-- A loop has left nuclear squares if and only if its principal right isostrophe has left
nuclear squares. -/
theorem hasLeftNuclearSquares_rightIsostrophe_iff :
    HasLeftNuclearSquares (RightIsostrophe Q) ↔ HasLeftNuclearSquares Q :=
  ⟨fun h ↦ hasLeftNuclearSquares_of_mulEquiv (rightIsostrophe_mulEquiv Q)
    (hasLeftNuclearSquares_rightIsostrophe_of h),
   hasLeftNuclearSquares_rightIsostrophe_of⟩

/-- A principal right isostrophe has left and right nuclear squares if and only if the original
loop has left and middle nuclear squares. -/
theorem hasLeftAndRightNuclearSquares_rightIsostrophe_iff :
    (HasLeftNuclearSquares (RightIsostrophe Q) ∧ HasRightNuclearSquares (RightIsostrophe Q)) ↔
      (HasLeftNuclearSquares Q ∧ HasMidNuclearSquares Q) := by
  constructor
  · rintro ⟨hl', hr'⟩
    have hl : HasLeftNuclearSquares Q := hasLeftNuclearSquares_rightIsostrophe_iff.mp hl'
    refine ⟨hl, hasMidNuclearSquares_iff_mem_midNucleus.mpr fun y ↦ ?_⟩
    set x := Loop.leftInv y
    have hsq : toRightIso x * toRightIso x = toRightIso (Loop.rightInv (y * y)) := by
      have h1 := rightIsostrophe_sq_eq_of_hasLeftNuclearSquares hl x
      simp only [x, Loop.rightInv_leftInv] at h1
      exact RightIsostrophe.ext h1
    have hmem : toRightIso (Loop.rightInv (y * y)) ∈ Loop.rightNucleus (RightIsostrophe Q) :=
      hsq ▸ hasRightNuclearSquares_iff_mem_rightNucleus.mp hr' (toRightIso x)
    have hrinv : Loop.rightInv (y * y) ∈ Loop.midNucleus Q :=
      toRightIso_mem_rightNucleus_iff.mp hmem
    simpa only [Loop.leftInv_rightInv] using leftInv_mem_midNucleus hrinv
  · rintro ⟨hl, hm⟩
    refine ⟨hasLeftNuclearSquares_rightIsostrophe_iff.mpr hl,
      hasRightNuclearSquares_iff_mem_rightNucleus.mpr ?_⟩
    rintro ⟨x⟩
    have hsq : toRightIso x * toRightIso x =
        toRightIso (Loop.rightInv (Loop.rightInv x * Loop.rightInv x)) :=
      RightIsostrophe.ext (rightIsostrophe_sq_eq_of_hasLeftNuclearSquares hl x)
    rw [show (⟨x⟩ : RightIsostrophe Q) = toRightIso x from rfl, hsq,
      toRightIso_mem_rightNucleus_iff]
    exact rightInv_mem_midNucleus (hasMidNuclearSquares_iff_mem_midNucleus.mp hm _)

/-- A principal right isostrophe has left and middle nuclear squares if and only if the original
loop has left and right nuclear squares. -/
theorem hasLeftAndMidNuclearSquares_rightIsostrophe_iff :
    (HasLeftNuclearSquares (RightIsostrophe Q) ∧ HasMidNuclearSquares (RightIsostrophe Q)) ↔
      (HasLeftNuclearSquares Q ∧ HasRightNuclearSquares Q) := by
  rw [← hasLeftAndRightNuclearSquares_rightIsostrophe_iff]
  let e := rightIsostrophe_mulEquiv Q
  exact ⟨fun ⟨hl, hr⟩ ↦ ⟨hasLeftNuclearSquares_of_mulEquiv e hl,
      hasRightNuclearSquares_of_mulEquiv e hr⟩,
    fun ⟨hl, hr⟩ ↦ ⟨hasLeftNuclearSquares_of_mulEquiv e.symm hl,
      hasRightNuclearSquares_of_mulEquiv e.symm hr⟩⟩

end RightIsostropheSquares

/-! ### Separating Six-Element Loop Example -/

/-- Six-element loop with middle nuclear squares whose principal right isostrophe lacks right
nuclear squares. -/
@[ext]
structure Ex4_Loop6 where
  /-- Underlying index in `Fin 6` (0-based indexing). -/
  val : Fin 6
  deriving DecidableEq

namespace Ex4_Loop6

/-- Multiplication table on `Fin 6` for `Ex4_Loop6`. -/
def mulVal (x y : Fin 6) : Fin 6 :=
  match x.val, y.val with
  | 0, _ => y | _, 0 => x
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4
  | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 3 | 2, 5 => 1
  | 3, 1 => 5 | 3, 2 => 4 | 3, 3 => 1 | 3, 4 => 0 | 3, 5 => 2
  | 4, 1 => 2 | 4, 2 => 5 | 4, 3 => 0 | 4, 4 => 1 | 4, 5 => 3
  | 5, 1 => 3 | 5, 2 => 1 | 5, 3 => 4 | 5, 4 => 2 | 5, 5 => 0
  | _, _ => 0

/-- Explicit multiplication table on `Fin 6` for the principal right isostrophe of `Ex4_Loop6`. -/
def rightIsoMulVal (x y : Fin 6) : Fin 6 :=
  match x.val, y.val with
  | 0, _ => y | _, 0 => x
  | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 4 | 1, 4 => 3 | 1, 5 => 2
  | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 1 | 2, 5 => 3
  | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 2 | 3, 4 => 0 | 3, 5 => 4
  | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 0 | 4, 4 => 5 | 4, 5 => 1
  | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0
  | _, _ => 0

private theorem zero_mulVal : ∀ x : Fin 6, mulVal 0 x = x := by decide
private theorem mulVal_zero : ∀ x : Fin 6, mulVal x 0 = x := by decide
private theorem mulVal_ldivVal : ∀ x y : Fin 6, mulVal x (finTableLdiv mulVal x y) = y := by decide
private theorem ldivVal_mulVal : ∀ x y : Fin 6, finTableLdiv mulVal x (mulVal x y) = y := by decide
private theorem rdivVal_mulVal : ∀ x y : Fin 6, mulVal (finTableRdiv mulVal x y) y = x := by decide
private theorem mulVal_rdivVal : ∀ x y : Fin 6, finTableRdiv mulVal (mulVal x y) y = x := by decide

/-- Loop structure on `Ex4_Loop6`. -/
instance instLoop : Loop Ex4_Loop6 where
  one := ⟨0⟩
  mul x y := ⟨mulVal x.val y.val⟩
  ldiv x y := ⟨finTableLdiv mulVal x.val y.val⟩
  rdiv x y := ⟨finTableRdiv mulVal x.val y.val⟩
  one_mul x := Ex4_Loop6.ext (by exact zero_mulVal x.val)
  mul_one x := Ex4_Loop6.ext (by exact mulVal_zero x.val)
  mul_ldiv_cancel x y := Ex4_Loop6.ext (by exact mulVal_ldivVal x.val y.val)
  ldiv_mul_cancel x y := Ex4_Loop6.ext (by exact ldivVal_mulVal x.val y.val)
  rdiv_mul_cancel x y := Ex4_Loop6.ext (by exact rdivVal_mulVal x.val y.val)
  mul_rdiv_cancel x y := Ex4_Loop6.ext (by exact mulVal_rdivVal x.val y.val)

instance instNontrivial : Nontrivial Ex4_Loop6 := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

private theorem rightIsoMulVal_eq :
    ∀ x y : Fin 6, finTableRdiv mulVal x (finTableLdiv mulVal y 0) = rightIsoMulVal x y := by
  decide

/-- Multiplication in `RightIsostrophe Ex4_Loop6` agrees entrywise with `rightIsoMulVal`. -/
theorem rightIsostrophe_mul_eq (x y : Ex4_Loop6) :
    (toRightIso x * toRightIso y).ofRightIso = ⟨rightIsoMulVal x.val y.val⟩ :=
  Ex4_Loop6.ext (rightIsoMulVal_eq x.val y.val)

private theorem midNucleus_val_iff :
    ∀ a : Fin 6,
      (∀ x z : Fin 6, mulVal (mulVal x a) z = mulVal x (mulVal a z)) ↔ a = 0 ∨ a = 1 := by
  decide

/-- The middle nucleus of `Ex4_Loop6` is `{⟨0⟩, ⟨1⟩}`. -/
theorem midNucleus_eq : Loop.midNucleus Ex4_Loop6 = {⟨0⟩, ⟨1⟩} := by
  ext ⟨a⟩
  simp only [Loop.mem_midNucleus_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Ex4_Loop6.ext_iff]
  constructor
  · intro h
    exact (midNucleus_val_iff a).mp fun x z ↦ h ⟨x⟩ ⟨z⟩
  · intro ha ⟨x⟩ ⟨z⟩
    exact (midNucleus_val_iff a).mpr ha x z

/-- The right nucleus of `RightIsostrophe Ex4_Loop6` is `{toRightIso ⟨0⟩, toRightIso ⟨1⟩}`. -/
theorem rightNucleus_rightIsostrophe_eq :
    Loop.rightNucleus (RightIsostrophe Ex4_Loop6) =
      {RightIsostrophe.toRightIso ⟨0⟩, RightIsostrophe.toRightIso ⟨1⟩} := by
  rw [rightNucleus_rightIsostrophe, midNucleus_eq, Set.image_pair]

private theorem sq_val_mem : ∀ x : Fin 6, mulVal x x = 0 ∨ mulVal x x = 1 := by decide

/-- `Ex4_Loop6` has middle nuclear squares. -/
theorem hasMidNuclearSquares : HasMidNuclearSquares Ex4_Loop6 := by
  rw [hasMidNuclearSquares_iff_mem_midNucleus, midNucleus_eq]
  rintro ⟨x⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Ex4_Loop6.ext_iff]
  exact sq_val_mem x

/-- `RightIsostrophe Ex4_Loop6` does not have right nuclear squares. -/
theorem not_hasRightNuclearSquares_rightIsostrophe :
    ¬ HasRightNuclearSquares (RightIsostrophe Ex4_Loop6) := by
  intro hr
  have hmem : toRightIso (⟨3⟩ : Ex4_Loop6) * toRightIso ⟨3⟩ ∈
      Loop.rightNucleus (RightIsostrophe Ex4_Loop6) :=
    hasRightNuclearSquares_iff_mem_rightNucleus.mp hr (toRightIso ⟨3⟩)
  rw [rightNucleus_rightIsostrophe_eq] at hmem
  have hsq : toRightIso (⟨3⟩ : Ex4_Loop6) * toRightIso ⟨3⟩ = toRightIso ⟨2⟩ := by
    apply RightIsostrophe.ext
    rw [rightIsostrophe_mul_eq]
    rfl
  rw [hsq] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, RightIsostrophe.toRightIso_inj,
    Ex4_Loop6.ext_iff] at hmem
  revert hmem
  decide

/-- `Ex4_Loop6` does not have left nuclear squares. -/
theorem not_hasLeftNuclearSquares : ¬ HasLeftNuclearSquares Ex4_Loop6 := fun hl ↦
  not_hasRightNuclearSquares_rightIsostrophe
    (hasLeftAndRightNuclearSquares_rightIsostrophe_iff.mpr ⟨hl, hasMidNuclearSquares⟩).2

end Ex4_Loop6

/-! ### Identities and Conjugation for Left and Middle Nuclear Squares -/

section LeftMidConjugation
variable {Q : Type*} [Loop Q]

/-- In a loop with left and middle nuclear squares, `x^ℓ * (x * x) = x^{ℓℓ}`. -/
theorem leftInv_mul_sq_eq (hl : HasLeftNuclearSquares Q) (hm : HasMidNuclearSquares Q) (x : Q) :
    Loop.leftInv x * (x * x) = Loop.leftInv (Loop.leftInv x) := by
  have hx2l : x * x ∈ Loop.leftNucleus Q := hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl x
  have hx2m : x * x ∈ Loop.midNucleus Q := hasMidNuclearSquares_iff_mem_midNucleus.mp hm x
  refine (Loop.leftInv_eq_iff.mpr ?_).symm
  rw [hx2m (Loop.leftInv x) (Loop.leftInv x), sq_mul_leftInv_of_mem_leftNucleus hx2l,
    Loop.leftInv_mul]

/-- In a loop with left and middle nuclear squares, `L_{x^ℓ} * L_{x^2} = L_{x^{ℓℓ}}`. -/
theorem leftMulPerm_leftInv_mul_sq (hl : HasLeftNuclearSquares Q) (hm : HasMidNuclearSquares Q)
    (x : Q) :
    Quasigroup.leftMulPerm (Loop.leftInv x) * Quasigroup.leftMulPerm (x * x) =
      Quasigroup.leftMulPerm (Loop.leftInv (Loop.leftInv x)) := by
  have hx2m : x * x ∈ Loop.midNucleus Q := hasMidNuclearSquares_iff_mem_midNucleus.mp hm x
  rw [mem_midNucleus_iff_leftMulPerm.mp hx2m (Loop.leftInv x), leftInv_mul_sq_eq hl hm x]

/-- In a loop with left and middle nuclear squares, `L_{x^ℓ} * L_x = L_x * L_{x^r}`. -/
theorem leftMulPerm_leftInv_mul (hl : HasLeftNuclearSquares Q) (hm : HasMidNuclearSquares Q)
    (x : Q) :
    Quasigroup.leftMulPerm (Loop.leftInv x) * Quasigroup.leftMulPerm x =
      Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm (Loop.rightInv x) := by
  have hstep : ∀ y : Q,
      Quasigroup.leftMulPerm (Loop.leftInv y) * Quasigroup.leftMulPerm y =
        Quasigroup.leftMulPerm (Loop.leftInv (Loop.leftInv y)) *
          Quasigroup.leftMulPerm (Loop.leftInv y) := fun y ↦ by
    have hy2l : y * y ∈ Loop.leftNucleus Q := hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl y
    rw [← leftMulPerm_sq_mul_leftInv_of_mem_leftNucleus hy2l, ← mul_assoc,
      leftMulPerm_leftInv_mul_sq hl hm y]
  have hxr := hstep (Loop.rightInv x)
  simp only [Loop.leftInv_rightInv] at hxr
  exact hxr.symm

/-- In a loop with left and middle nuclear squares, `x * x^{rr} ∈ leftMidNucleus Q`. -/
theorem mul_rightInv_rightInv_mem_leftMidNucleus (hl : HasLeftNuclearSquares Q)
    (hm : HasMidNuclearSquares Q) (x : Q) :
    x * Loop.rightInv (Loop.rightInv x) ∈ leftMidNucleus Q := by
  set y := Loop.rightInv x
  have hy2l : y * y ∈ Loop.leftNucleus Q := hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl y
  have hy2m : y * y ∈ Loop.midNucleus Q := hasMidNuclearSquares_iff_mem_midNucleus.mp hm y
  have hprod : (y * y) * (x * Loop.rightInv y) = 1 := by
    rw [← hy2l x (Loop.rightInv y)]
    have hsq : (y * y) * x = y := by
      simpa only [y, Loop.leftInv_rightInv] using sq_mul_leftInv_of_mem_leftNucleus hy2l
    rw [hsq, Loop.mul_rightInv]
  have heq : x * Loop.rightInv y = Loop.rightInv (y * y) := (Loop.rightInv_eq_iff.mpr hprod).symm
  rw [heq]
  exact rightInv_mem_leftMidNucleus ⟨hy2l, hy2m⟩

/-- In a loop with left and middle nuclear squares, `L_x * L_{x^r}⁻¹ = L_{x * x^{rr}}`. -/
theorem leftMulPerm_mul_rightInv_inv (hl : HasLeftNuclearSquares Q) (hm : HasMidNuclearSquares Q)
    (x : Q) :
    Quasigroup.leftMulPerm x * (Quasigroup.leftMulPerm (Loop.rightInv x))⁻¹ =
      Quasigroup.leftMulPerm (x * Loop.rightInv (Loop.rightInv x)) := by
  set u := x * Loop.rightInv (Loop.rightInv x)
  have hu : u ∈ leftMidNucleus Q := mul_rightInv_rightInv_mem_leftMidNucleus hl hm x
  have hmul : u * Loop.rightInv x = x := by
    apply Quasigroup.mul_right_cancel (x := Loop.rightInv (Loop.rightInv x))
    rw [hu.1 (Loop.rightInv x) (Loop.rightInv (Loop.rightInv x)), Loop.mul_rightInv, mul_one]
  have hL : Quasigroup.leftMulPerm u * Quasigroup.leftMulPerm (Loop.rightInv x) =
      Quasigroup.leftMulPerm x := by
    rw [mem_leftNucleus_iff_leftMulPerm.mp hu.1 (Loop.rightInv x), hmul]
  exact (eq_mul_inv_of_mul_eq hL).symm

/-- Combined statement of the translation-inverse identity and nuclearity of `x * x^{rr}` in a
loop with left and middle nuclear squares. -/
theorem leftMulPerm_mul_rightInv_inv_and_mem (hl : HasLeftNuclearSquares Q)
    (hm : HasMidNuclearSquares Q) (x : Q) :
    Quasigroup.leftMulPerm x * (Quasigroup.leftMulPerm (Loop.rightInv x))⁻¹ =
        Quasigroup.leftMulPerm (x * Loop.rightInv (Loop.rightInv x)) ∧
      x * Loop.rightInv (Loop.rightInv x) ∈ leftMidNucleus Q :=
  ⟨leftMulPerm_mul_rightInv_inv hl hm x, mul_rightInv_rightInv_mem_leftMidNucleus hl hm x⟩

/-- In a loop with left and middle nuclear squares, `leftMidNucleus Q` is closed under
`(x * a) * x`. -/
theorem mul_mul_mem_leftMidNucleus (hl : HasLeftNuclearSquares Q) (hm : HasMidNuclearSquares Q)
    {a : Q} (ha : a ∈ leftMidNucleus Q) (x : Q) :
    (x * a) * x ∈ leftMidNucleus Q := by
  have hsq : (a * x) * (a * x) = a * ((x * a) * x) := by
    rw [ha.1 x (a * x), ← ha.2 x x]
  have hax2l : (a * x) * (a * x) ∈ Loop.leftNucleus Q :=
    hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl (a * x)
  have hax2m : (a * x) * (a * x) ∈ Loop.midNucleus Q :=
    hasMidNuclearSquares_iff_mem_midNucleus.mp hm (a * x)
  refine ⟨mem_leftNucleus_iff_leftMulPerm.mpr fun y ↦ ?_,
    mem_midNucleus_iff_leftMulPerm.mpr fun y ↦ ?_⟩
  · apply mul_left_cancel (a := Quasigroup.leftMulPerm a)
    calc Quasigroup.leftMulPerm a *
            (Quasigroup.leftMulPerm ((x * a) * x) * Quasigroup.leftMulPerm y)
        = (Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm ((x * a) * x)) *
            Quasigroup.leftMulPerm y := (mul_assoc _ _ _).symm
      _ = Quasigroup.leftMulPerm (a * ((x * a) * x)) * Quasigroup.leftMulPerm y := by
            rw [mem_leftNucleus_iff_leftMulPerm.mp ha.1 ((x * a) * x)]
      _ = Quasigroup.leftMulPerm ((a * x) * (a * x)) * Quasigroup.leftMulPerm y := by rw [hsq]
      _ = Quasigroup.leftMulPerm (((a * x) * (a * x)) * y) :=
            mem_leftNucleus_iff_leftMulPerm.mp hax2l y
      _ = Quasigroup.leftMulPerm ((a * ((x * a) * x)) * y) := by rw [hsq]
      _ = Quasigroup.leftMulPerm (a * (((x * a) * x) * y)) := by rw [ha.1 ((x * a) * x) y]
      _ = Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm (((x * a) * x) * y) :=
            (mem_leftNucleus_iff_leftMulPerm.mp ha.1 (((x * a) * x) * y)).symm
  · calc Quasigroup.leftMulPerm y * Quasigroup.leftMulPerm ((x * a) * x)
        = Quasigroup.leftMulPerm (Quasigroup.rdiv y a * a) *
            Quasigroup.leftMulPerm ((x * a) * x) := by rw [Quasigroup.rdiv_mul_cancel]
      _ = (Quasigroup.leftMulPerm (Quasigroup.rdiv y a) * Quasigroup.leftMulPerm a) *
            Quasigroup.leftMulPerm ((x * a) * x) := by
            rw [mem_midNucleus_iff_leftMulPerm.mp ha.2 (Quasigroup.rdiv y a)]
      _ = Quasigroup.leftMulPerm (Quasigroup.rdiv y a) *
            (Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm ((x * a) * x)) := mul_assoc _ _ _
      _ = Quasigroup.leftMulPerm (Quasigroup.rdiv y a) *
            Quasigroup.leftMulPerm (a * ((x * a) * x)) := by
            rw [mem_leftNucleus_iff_leftMulPerm.mp ha.1 ((x * a) * x)]
      _ = Quasigroup.leftMulPerm (Quasigroup.rdiv y a) *
            Quasigroup.leftMulPerm ((a * x) * (a * x)) := by rw [hsq]
      _ = Quasigroup.leftMulPerm (Quasigroup.rdiv y a * ((a * x) * (a * x))) :=
            mem_midNucleus_iff_leftMulPerm.mp hax2m (Quasigroup.rdiv y a)
      _ = Quasigroup.leftMulPerm (Quasigroup.rdiv y a * (a * ((x * a) * x))) := by rw [hsq]
      _ = Quasigroup.leftMulPerm ((Quasigroup.rdiv y a * a) * ((x * a) * x)) := by
            rw [ha.2 (Quasigroup.rdiv y a) ((x * a) * x)]
      _ = Quasigroup.leftMulPerm (y * ((x * a) * x)) := by rw [Quasigroup.rdiv_mul_cancel]

/-- Right-associated form of `mul_mul_mem_leftMidNucleus`: `x * (a * x) ∈ leftMidNucleus Q`. -/
theorem mul_mul_mem_leftMidNucleus' (hl : HasLeftNuclearSquares Q) (hm : HasMidNuclearSquares Q)
    {a : Q} (ha : a ∈ leftMidNucleus Q) (x : Q) :
    x * (a * x) ∈ leftMidNucleus Q := by
  rw [← ha.2 x x]
  exact mul_mul_mem_leftMidNucleus hl hm ha x

/-- In a loop with left and middle nuclear squares, conjugating `L_a` (`a ∈ leftMidNucleus Q`) by
`L_x` yields `L_{(x * a) * x^r}` with `(x * a) * x^r ∈ leftMidNucleus Q`. -/
theorem leftMulPerm_conj_eq_and_mem (hl : HasLeftNuclearSquares Q) (hm : HasMidNuclearSquares Q)
    {a : Q} (ha : a ∈ leftMidNucleus Q) (x : Q) :
    Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm a * (Quasigroup.leftMulPerm x)⁻¹ =
        Quasigroup.leftMulPerm ((x * a) * Loop.rightInv x) ∧
      (x * a) * Loop.rightInv x ∈ leftMidNucleus Q := by
  have ha_inv : Loop.rightInv a ∈ leftMidNucleus Q := rightInv_mem_leftMidNucleus ha
  have ha_inv_eq : Loop.leftInv a = Loop.rightInv a := leftInv_eq_rightInv_of_mem_leftNucleus ha.1
  have hlinv : Loop.leftInv (a * Loop.rightInv x) = x * Loop.rightInv a := by
    refine Loop.leftInv_eq_iff.mpr ?_
    calc (x * Loop.rightInv a) * (a * Loop.rightInv x)
        = x * (Loop.rightInv a * (a * Loop.rightInv x)) := ha_inv.2 x (a * Loop.rightInv x)
      _ = x * ((Loop.rightInv a * a) * Loop.rightInv x) := by rw [← ha_inv.1 a (Loop.rightInv x)]
      _ = x * (1 * Loop.rightInv x) := by rw [← ha_inv_eq, Loop.leftInv_mul]
      _ = 1 := by rw [one_mul, Loop.mul_rightInv]
  have hsq_eq : (a * Loop.rightInv x) * (a * Loop.rightInv x) =
      a * ((Loop.rightInv x * a) * Loop.rightInv x) := by
    rw [ha.1 (Loop.rightInv x) (a * Loop.rightInv x), ← ha.2 (Loop.rightInv x) (Loop.rightInv x)]
  have hstep1 :
      Quasigroup.leftMulPerm ((Loop.rightInv x * a) * Loop.rightInv x) *
        Quasigroup.leftMulPerm (x * Loop.rightInv a) =
      Quasigroup.leftMulPerm (Loop.rightInv x) := by
    apply mul_left_cancel (a := Quasigroup.leftMulPerm a)
    calc Quasigroup.leftMulPerm a *
            (Quasigroup.leftMulPerm ((Loop.rightInv x * a) * Loop.rightInv x) *
              Quasigroup.leftMulPerm (x * Loop.rightInv a))
        = (Quasigroup.leftMulPerm a *
            Quasigroup.leftMulPerm ((Loop.rightInv x * a) * Loop.rightInv x)) *
            Quasigroup.leftMulPerm (x * Loop.rightInv a) := (mul_assoc _ _ _).symm
      _ = Quasigroup.leftMulPerm (a * ((Loop.rightInv x * a) * Loop.rightInv x)) *
            Quasigroup.leftMulPerm (x * Loop.rightInv a) := by
            rw [mem_leftNucleus_iff_leftMulPerm.mp ha.1]
      _ = Quasigroup.leftMulPerm ((a * Loop.rightInv x) * (a * Loop.rightInv x)) *
            Quasigroup.leftMulPerm (Loop.leftInv (a * Loop.rightInv x)) := by
            rw [hsq_eq, hlinv]
      _ = Quasigroup.leftMulPerm (a * Loop.rightInv x) :=
            leftMulPerm_sq_mul_leftInv_of_mem_leftNucleus
              (hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl _)
      _ = Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm (Loop.rightInv x) :=
            (mem_leftNucleus_iff_leftMulPerm.mp ha.1 _).symm
  have hxr_mul : Quasigroup.leftMulPerm (Loop.rightInv x) *
      (Quasigroup.leftMulPerm (x * Loop.rightInv a))⁻¹ =
      Quasigroup.leftMulPerm ((Loop.rightInv x * a) * Loop.rightInv x) :=
    (eq_mul_inv_of_mul_eq hstep1).symm
  have hxr2l : Loop.rightInv x * Loop.rightInv x ∈ Loop.leftNucleus Q :=
    hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl (Loop.rightInv x)
  have hxr2m : Loop.rightInv x * Loop.rightInv x ∈ Loop.midNucleus Q :=
    hasMidNuclearSquares_iff_mem_midNucleus.mp hm (Loop.rightInv x)
  have hxr2_inv : Loop.rightInv (Loop.rightInv x * Loop.rightInv x) ∈ leftMidNucleus Q :=
    rightInv_mem_leftMidNucleus ⟨hxr2l, hxr2m⟩
  have hL_x_xr : Quasigroup.leftMulPerm x * (Quasigroup.leftMulPerm (Loop.rightInv x))⁻¹ =
      Quasigroup.leftMulPerm (Loop.rightInv (Loop.rightInv x * Loop.rightInv x)) := by
    have h1 : Quasigroup.leftMulPerm (Loop.rightInv x * Loop.rightInv x) *
        Quasigroup.leftMulPerm x = Quasigroup.leftMulPerm (Loop.rightInv x) := by
      simpa only [Loop.leftInv_rightInv] using
        leftMulPerm_sq_mul_leftInv_of_mem_leftNucleus hxr2l
    have h2 : Quasigroup.leftMulPerm x =
        (Quasigroup.leftMulPerm (Loop.rightInv x * Loop.rightInv x))⁻¹ *
          Quasigroup.leftMulPerm (Loop.rightInv x) := eq_inv_mul_of_mul_eq h1
    rw [leftMulPerm_inv_of_mem_leftNucleus hxr2l] at h2
    exact (eq_mul_inv_of_mul_eq h2.symm).symm
  set u := Loop.rightInv (Loop.rightInv x * Loop.rightInv x) *
    ((Loop.rightInv x * a) * Loop.rightInv x)
  have hu_mem : u ∈ leftMidNucleus Q :=
    isSubloop_leftMidNucleus.mul_mem hxr2_inv
      (mul_mul_mem_leftMidNucleus hl hm ha (Loop.rightInv x))
  have hconj : Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm a *
      (Quasigroup.leftMulPerm x)⁻¹ = Quasigroup.leftMulPerm u := by
    have hinv_a : (Quasigroup.leftMulPerm (Loop.rightInv a))⁻¹ = Quasigroup.leftMulPerm a := by
      rw [← leftMulPerm_inv_of_mem_leftNucleus ha.1, inv_inv]
    calc Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm a * (Quasigroup.leftMulPerm x)⁻¹
        = Quasigroup.leftMulPerm x *
            ((Quasigroup.leftMulPerm (Loop.rightInv a))⁻¹ * (Quasigroup.leftMulPerm x)⁻¹) := by
            rw [mul_assoc, hinv_a]
      _ = Quasigroup.leftMulPerm x *
            (Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm (Loop.rightInv a))⁻¹ := by
            rw [mul_inv_rev]
      _ = Quasigroup.leftMulPerm x * (Quasigroup.leftMulPerm (x * Loop.rightInv a))⁻¹ := by
            rw [mem_midNucleus_iff_leftMulPerm.mp ha_inv.2 x]
      _ = (Quasigroup.leftMulPerm x * (Quasigroup.leftMulPerm (Loop.rightInv x))⁻¹) *
            (Quasigroup.leftMulPerm (Loop.rightInv x) *
              (Quasigroup.leftMulPerm (x * Loop.rightInv a))⁻¹) := by
            simp only [mul_assoc, inv_mul_cancel_left]
      _ = Quasigroup.leftMulPerm (Loop.rightInv (Loop.rightInv x * Loop.rightInv x)) *
            Quasigroup.leftMulPerm ((Loop.rightInv x * a) * Loop.rightInv x) := by
            rw [hL_x_xr, hxr_mul]
      _ = Quasigroup.leftMulPerm u :=
            mem_leftNucleus_iff_leftMulPerm.mp hxr2_inv.1 _
  have hu_eq : (x * a) * Loop.rightInv x = u := by
    have h1 := DFunLike.congr_fun hconj 1
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Quasigroup.leftMulPerm_symm_apply,
      Quasigroup.leftMulPerm_apply, mul_one, ← Loop.rightInv_def] at h1
    rw [ha.2 x (Loop.rightInv x)]
    exact h1
  exact ⟨hu_eq ▸ hconj, hu_eq ▸ hu_mem⟩

/-- In a loop with left and middle nuclear squares, conjugating `L_a` (`a ∈ leftMidNucleus Q`) by
`L_x⁻¹` yields `L_{x \ (a * x)}` with `x \ (a * x) ∈ leftMidNucleus Q`. -/
theorem leftMulPerm_inv_conj_eq_and_mem (hl : HasLeftNuclearSquares Q)
    (hm : HasMidNuclearSquares Q) {a : Q} (ha : a ∈ leftMidNucleus Q) (x : Q) :
    (Quasigroup.leftMulPerm x)⁻¹ * Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm x =
        Quasigroup.leftMulPerm (Quasigroup.ldiv x (a * x)) ∧
      Quasigroup.ldiv x (a * x) ∈ leftMidNucleus Q := by
  have ha_inv : Loop.rightInv a ∈ leftMidNucleus Q := rightInv_mem_leftMidNucleus ha
  have ha_inv_eq : Loop.leftInv a = Loop.rightInv a := leftInv_eq_rightInv_of_mem_leftNucleus ha.1
  have hldiv : Quasigroup.ldiv x a = Loop.rightInv (Loop.rightInv a * x) := by
    refine (Loop.rightInv_eq_iff.mpr ?_).symm
    rw [ha_inv.1 x (Quasigroup.ldiv x a), Quasigroup.mul_ldiv_cancel, ← ha_inv_eq,
      Loop.leftInv_mul]
  set y := Loop.rightInv (Loop.rightInv a * x)
  have hy2l : y * y ∈ Loop.leftNucleus Q := hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl y
  have hy2m : y * y ∈ Loop.midNucleus Q := hasMidNuclearSquares_iff_mem_midNucleus.mp hm y
  set v := (y * y) * Loop.rightInv a
  have hv_mem : v ∈ leftMidNucleus Q := isSubloop_leftMidNucleus.mul_mem ⟨hy2l, hy2m⟩ ha_inv
  have hLy : Quasigroup.leftMulPerm (Quasigroup.ldiv x a) = Quasigroup.leftMulPerm (v * x) := by
    calc Quasigroup.leftMulPerm (Quasigroup.ldiv x a)
        = Quasigroup.leftMulPerm y := by rw [hldiv]
      _ = Quasigroup.leftMulPerm (y * y) * Quasigroup.leftMulPerm (Loop.leftInv y) :=
            (leftMulPerm_sq_mul_leftInv_of_mem_leftNucleus hy2l).symm
      _ = Quasigroup.leftMulPerm (y * y) * Quasigroup.leftMulPerm (Loop.rightInv a * x) := by
            simp only [y, Loop.leftInv_rightInv]
      _ = Quasigroup.leftMulPerm (y * y) *
            (Quasigroup.leftMulPerm (Loop.rightInv a) * Quasigroup.leftMulPerm x) := by
            rw [mem_leftNucleus_iff_leftMulPerm.mp ha_inv.1 x]
      _ = (Quasigroup.leftMulPerm (y * y) * Quasigroup.leftMulPerm (Loop.rightInv a)) *
            Quasigroup.leftMulPerm x := (mul_assoc _ _ _).symm
      _ = Quasigroup.leftMulPerm v * Quasigroup.leftMulPerm x := by
            rw [mem_leftNucleus_iff_leftMulPerm.mp hy2l (Loop.rightInv a)]
      _ = Quasigroup.leftMulPerm (v * x) := mem_leftNucleus_iff_leftMulPerm.mp hv_mem.1 x
  have hldiv_eq : Quasigroup.ldiv x a = v * x := by
    simpa only [Quasigroup.leftMulPerm_apply, mul_one] using DFunLike.congr_fun hLy 1
  have hxv : x * v = a * Loop.leftInv x := by
    apply Quasigroup.mul_right_cancel (x := x)
    rw [hv_mem.2 x x, ← hldiv_eq, Quasigroup.mul_ldiv_cancel, ha.1 (Loop.leftInv x) x,
      Loop.leftInv_mul, mul_one]
  have hLxvx : Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm v * Quasigroup.leftMulPerm x =
      Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm x *
        Quasigroup.leftMulPerm (Loop.rightInv x) := by
    calc Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm v * Quasigroup.leftMulPerm x
        = Quasigroup.leftMulPerm (x * v) * Quasigroup.leftMulPerm x := by
            rw [mem_midNucleus_iff_leftMulPerm.mp hv_mem.2 x]
      _ = Quasigroup.leftMulPerm (a * Loop.leftInv x) * Quasigroup.leftMulPerm x := by rw [hxv]
      _ = Quasigroup.leftMulPerm a *
            (Quasigroup.leftMulPerm (Loop.leftInv x) * Quasigroup.leftMulPerm x) := by
            rw [← mem_leftNucleus_iff_leftMulPerm.mp ha.1 (Loop.leftInv x), mul_assoc]
      _ = Quasigroup.leftMulPerm a *
            (Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm (Loop.rightInv x)) := by
            rw [leftMulPerm_leftInv_mul hl hm x]
      _ = Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm x *
            Quasigroup.leftMulPerm (Loop.rightInv x) := (mul_assoc _ _ _).symm
  set w := v * (x * Loop.rightInv (Loop.rightInv x))
  have hw_mem : w ∈ leftMidNucleus Q :=
    isSubloop_leftMidNucleus.mul_mem hv_mem (mul_rightInv_rightInv_mem_leftMidNucleus hl hm x)
  have hconj : (Quasigroup.leftMulPerm x)⁻¹ * Quasigroup.leftMulPerm a *
      Quasigroup.leftMulPerm x = Quasigroup.leftMulPerm w := by
    have h1 : Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm x =
        Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm v * Quasigroup.leftMulPerm x *
          (Quasigroup.leftMulPerm (Loop.rightInv x))⁻¹ := eq_mul_inv_of_mul_eq hLxvx.symm
    calc (Quasigroup.leftMulPerm x)⁻¹ * Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm x
        = (Quasigroup.leftMulPerm x)⁻¹ *
            (Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm x) := mul_assoc _ _ _
      _ = (Quasigroup.leftMulPerm x)⁻¹ *
            (Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm v * Quasigroup.leftMulPerm x *
              (Quasigroup.leftMulPerm (Loop.rightInv x))⁻¹) := by rw [h1]
      _ = Quasigroup.leftMulPerm v *
            (Quasigroup.leftMulPerm x * (Quasigroup.leftMulPerm (Loop.rightInv x))⁻¹) := by
            simp only [mul_assoc, inv_mul_cancel_left]
      _ = Quasigroup.leftMulPerm v *
            Quasigroup.leftMulPerm (x * Loop.rightInv (Loop.rightInv x)) := by
            rw [leftMulPerm_mul_rightInv_inv hl hm x]
      _ = Quasigroup.leftMulPerm w := mem_leftNucleus_iff_leftMulPerm.mp hv_mem.1 _
  have hw_eq : Quasigroup.ldiv x (a * x) = w := by
    have h1 := DFunLike.congr_fun hconj 1
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Quasigroup.leftMulPerm_apply,
      Quasigroup.leftMulPerm_symm_apply, mul_one] using h1
  exact ⟨hw_eq ▸ hconj, hw_eq ▸ hw_mem⟩

end LeftMidConjugation

/-! ### Normality of Pairwise Nucleus Intersections -/

section NormalityTheorems
variable {Q : Type*} [Loop Q]

/-- The relative left multiplication group of any subset `S ⊆ Q` is contained in `Loop.mulGroup Q`.
-/
theorem relLeftMulGroup_le_mulGroup (S : Set Q) : relLeftMulGroup Q S ≤ Loop.mulGroup Q := by
  refine le_trans (Subgroup.closure_mono ?_) leftMulGroup_le_mulGroup
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- The relative right multiplication group of any subset `S ⊆ Q` is contained in
`Loop.mulGroup Q`. -/
theorem relRightMulGroup_le_mulGroup (S : Set Q) : relRightMulGroup Q S ≤ Loop.mulGroup Q := by
  refine le_trans (Subgroup.closure_mono ?_) rightMulGroup_le_mulGroup
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- In a loop with left and middle nuclear squares, `leftSection Q (leftMidNucleus Q)` is closed
under conjugation by elements of `Loop.mulGroup Q`. -/
theorem leftSection_leftMidNucleus_conj_mem (hl : HasLeftNuclearSquares Q)
    (hm : HasMidNuclearSquares Q) :
    ∀ φ ∈ Loop.mulGroup Q, ∀ ψ ∈ leftSection Q (leftMidNucleus Q),
      φ * ψ * φ⁻¹ ∈ leftSection Q (leftMidNucleus Q) := by
  have hboth : ∀ φ ∈ Loop.mulGroup Q, ∀ ψ ∈ leftSection Q (leftMidNucleus Q),
      φ * ψ * φ⁻¹ ∈ leftSection Q (leftMidNucleus Q) ∧
        φ⁻¹ * ψ * φ ∈ leftSection Q (leftMidNucleus Q) := by
    intro φ hφ
    rw [Loop.mulGroup_def] at hφ
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) _ ⟨a, ha, rfl⟩
      · have h1 := leftMulPerm_conj_eq_and_mem hl hm ha x
        have h2 := leftMulPerm_inv_conj_eq_and_mem hl hm ha x
        exact ⟨⟨(x * a) * Loop.rightInv x, h1.2, h1.1.symm⟩,
          ⟨Quasigroup.ldiv x (a * x), h2.2, h2.1.symm⟩⟩
      · have hcomm : Quasigroup.leftMulPerm a * Quasigroup.rightMulPerm x =
            Quasigroup.rightMulPerm x * Quasigroup.leftMulPerm a :=
          mem_leftNucleus_iff_comm_rightMulPerm.mp ha.1 x
        refine ⟨⟨a, ha, ?_⟩, ⟨a, ha, ?_⟩⟩
        · rw [← hcomm, mul_inv_cancel_right]
        · rw [mul_assoc, hcomm, inv_mul_cancel_left]
    · intro ψ hψ
      simpa only [one_mul, inv_one, mul_one] using ⟨hψ, hψ⟩
    · intro φ₁ φ₂ _ _ ih₁ ih₂ ψ hψ
      constructor
      · have h2 := (ih₂ ψ hψ).1
        have h1 := (ih₁ _ h2).1
        simpa only [mul_inv_rev, mul_assoc] using h1
      · have h1 := (ih₁ ψ hψ).2
        have h2 := (ih₂ _ h1).2
        simpa only [mul_inv_rev, mul_assoc] using h2
    · intro φ _ ih ψ hψ
      simpa only [inv_inv] using (ih ψ hψ).symm
  exact fun φ hφ ψ hψ ↦ (hboth φ hφ ψ hψ).1

/-- In a loop with left and middle nuclear squares, `relLeftMulGroup Q (leftMidNucleus Q)` (whose
carrier equals `leftSection Q (leftMidNucleus Q)`) is a normal subgroup of `Loop.mulGroup Q`. -/
theorem leftSection_leftMidNucleus_normal_in_mulGroup (hl : HasLeftNuclearSquares Q)
    (hm : HasMidNuclearSquares Q) :
    ((relLeftMulGroup Q (leftMidNucleus Q)).subgroupOf (Loop.mulGroup Q)).Normal := by
  have heq : (relLeftMulGroup Q (leftMidNucleus Q) : Set (Equiv.Perm Q)) =
      leftSection Q (leftMidNucleus Q) :=
    relLeftMulGroup_eq_leftSection isSubloop_leftMidNucleus (Or.inl Set.inter_subset_left)
  refine ⟨fun n hn g ↦ ?_⟩
  change (g : Equiv.Perm Q) * (n : Equiv.Perm Q) * (g : Equiv.Perm Q)⁻¹ ∈
    (relLeftMulGroup Q (leftMidNucleus Q) : Set (Equiv.Perm Q))
  rw [heq]
  exact leftSection_leftMidNucleus_conj_mem hl hm g.1 g.2 n.1 (heq ▸ hn)

/-- In a loop with left and middle nuclear squares, `leftMidNucleus Q` is a normal subloop. -/
theorem isNormalSubloop_leftMidNucleus (hl : HasLeftNuclearSquares Q)
    (hm : HasMidNuclearSquares Q) :
    Loop.IsNormalSubloop (leftMidNucleus Q) := by
  have heq : (relLeftMulGroup Q (leftMidNucleus Q) : Set (Equiv.Perm Q)) =
      leftSection Q (leftMidNucleus Q) :=
    relLeftMulGroup_eq_leftSection isSubloop_leftMidNucleus (Or.inl Set.inter_subset_left)
  have hnorm : ∀ φ ∈ Loop.mulGroup Q, ∀ ψ ∈ relLeftMulGroup Q (leftMidNucleus Q),
      φ * ψ * φ⁻¹ ∈ relLeftMulGroup Q (leftMidNucleus Q) := by
    intro φ hφ ψ hψ
    change φ * ψ * φ⁻¹ ∈ (relLeftMulGroup Q (leftMidNucleus Q) : Set (Equiv.Perm Q))
    rw [heq]
    exact leftSection_leftMidNucleus_conj_mem hl hm φ hφ ψ (heq ▸ hψ)
  have horb : {x : Q | ∃ ψ ∈ relLeftMulGroup Q (leftMidNucleus Q), ψ 1 = x} =
      leftMidNucleus Q := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      have hsec : ψ ∈ leftSection Q (leftMidNucleus Q) := heq ▸ hψ
      rcases hsec with ⟨a, ha, rfl⟩
      simpa only [Quasigroup.leftMulPerm_apply, mul_one] using ha
    · intro hx
      refine ⟨Quasigroup.leftMulPerm x, ?_, by simp only [Quasigroup.leftMulPerm_apply, mul_one]⟩
      change Quasigroup.leftMulPerm x ∈ (relLeftMulGroup Q (leftMidNucleus Q) : Set (Equiv.Perm Q))
      rw [heq]
      exact ⟨x, hx, rfl⟩
  exact horb ▸ isNormalSubloop_orbit_one hnorm

/-! #### Dual for Middle and Right Nuclear Squares via `MulOpposite` -/

private def permConjOp (Q : Type*) : Equiv.Perm Q ≃* Equiv.Perm (MulOpposite Q) :=
  (⟨MulOpposite.op, MulOpposite.unop, MulOpposite.unop_op, MulOpposite.op_unop⟩ :
    Q ≃ MulOpposite Q).permCongrHom

private theorem leftMulPerm_op (a : Q) :
    Quasigroup.leftMulPerm (MulOpposite.op a) = permConjOp Q (Quasigroup.rightMulPerm a) :=
  Equiv.ext fun _ ↦ rfl

private theorem rightMulPerm_op (a : Q) :
    Quasigroup.rightMulPerm (MulOpposite.op a) = permConjOp Q (Quasigroup.leftMulPerm a) :=
  Equiv.ext fun _ ↦ rfl

private theorem permConjOp_mem_mulGroup {φ : Equiv.Perm Q} (hφ : φ ∈ Loop.mulGroup Q) :
    permConjOp Q φ ∈ Loop.mulGroup (MulOpposite Q) := by
  rw [Loop.mulGroup_def] at hφ
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [← rightMulPerm_op a]
      exact Loop.rightMulPerm_mem_mulGroup (MulOpposite.op a)
    · rw [← leftMulPerm_op a]
      exact Loop.leftMulPerm_mem_mulGroup (MulOpposite.op a)
  · simp only [map_one, one_mem]
  · intro _ _ _ _ ih₁ ih₂
    simp only [map_mul]
    exact mul_mem ih₁ ih₂
  · intro _ _ ih
    simp only [map_inv]
    exact inv_mem ih

private theorem leftMidNucleus_mulOpposite :
    leftMidNucleus (MulOpposite Q) = MulOpposite.unop ⁻¹' rightMidNucleus Q := by
  ext x
  simp only [mem_leftMidNucleus_iff, mem_rightMidNucleus_iff, Set.mem_preimage]
  simpa only [MulOpposite.op_unop] using
    and_congr (op_mem_leftNucleus_iff (a := x.unop)) (op_mem_midNucleus_iff (a := x.unop))

/-- In a loop with middle and right nuclear squares, `rightSection Q (rightMidNucleus Q)` is closed
under conjugation by elements of `Loop.mulGroup Q`. -/
theorem rightSection_rightMidNucleus_conj_mem (hm : HasMidNuclearSquares Q)
    (hr : HasRightNuclearSquares Q) :
    ∀ φ ∈ Loop.mulGroup Q, ∀ ψ ∈ rightSection Q (rightMidNucleus Q),
      φ * ψ * φ⁻¹ ∈ rightSection Q (rightMidNucleus Q) := by
  intro φ hφ ψ hψ
  rcases hψ with ⟨a, ha, rfl⟩
  have hopp := leftSection_leftMidNucleus_conj_mem
    (hasLeftNuclearSquares_mulOpposite_iff.mpr hr) (hasMidNuclearSquares_mulOpposite_iff.mpr hm)
    (permConjOp Q φ) (permConjOp_mem_mulGroup hφ)
    (Quasigroup.leftMulPerm (MulOpposite.op a))
    ⟨MulOpposite.op a, by rw [leftMidNucleus_mulOpposite]; exact ha, rfl⟩
  rcases hopp with ⟨b, hb, hbeq⟩
  rw [leftMidNucleus_mulOpposite] at hb
  refine ⟨b.unop, hb, (permConjOp Q).injective ?_⟩
  rw [← leftMulPerm_op, MulOpposite.op_unop]
  simpa only [← leftMulPerm_op, map_mul, map_inv] using hbeq

/-- In a loop with middle and right nuclear squares, `relRightMulGroup Q (rightMidNucleus Q)`
(whose carrier equals `rightSection Q (rightMidNucleus Q)`) is a normal subgroup of
`Loop.mulGroup Q`. -/
theorem rightSection_rightMidNucleus_normal_in_mulGroup (hm : HasMidNuclearSquares Q)
    (hr : HasRightNuclearSquares Q) :
    ((relRightMulGroup Q (rightMidNucleus Q)).subgroupOf (Loop.mulGroup Q)).Normal := by
  have heq : (relRightMulGroup Q (rightMidNucleus Q) : Set (Equiv.Perm Q)) =
      rightSection Q (rightMidNucleus Q) :=
    relRightMulGroup_eq_rightSection isSubloop_rightMidNucleus (Or.inr Set.inter_subset_left)
  refine ⟨fun n hn g ↦ ?_⟩
  change (g : Equiv.Perm Q) * (n : Equiv.Perm Q) * (g : Equiv.Perm Q)⁻¹ ∈
    (relRightMulGroup Q (rightMidNucleus Q) : Set (Equiv.Perm Q))
  rw [heq]
  exact rightSection_rightMidNucleus_conj_mem hm hr g.1 g.2 n.1 (heq ▸ hn)

/-- In a loop with middle and right nuclear squares, `rightMidNucleus Q` is a normal subloop. -/
theorem isNormalSubloop_rightMidNucleus (hm : HasMidNuclearSquares Q)
    (hr : HasRightNuclearSquares Q) :
    Loop.IsNormalSubloop (rightMidNucleus Q) := by
  rw [← isNormalSubloop_preimage_unop_iff, ← leftMidNucleus_mulOpposite]
  exact isNormalSubloop_leftMidNucleus (hasLeftNuclearSquares_mulOpposite_iff.mpr hr)
    (hasMidNuclearSquares_mulOpposite_iff.mpr hm)

/-! #### Left and Right Nuclear Squares via Principal Right Isostrophe -/

/-- In a loop with left and right nuclear squares, `leftRightNucleus Q` is a normal subloop. -/
theorem isNormalSubloop_leftRightNucleus (hl : HasLeftNuclearSquares Q)
    (hr : HasRightNuclearSquares Q) :
    Loop.IsNormalSubloop (leftRightNucleus Q) := by
  have ⟨hl', hm'⟩ := hasLeftAndMidNuclearSquares_rightIsostrophe_iff.mpr ⟨hl, hr⟩
  have hnorm' : Loop.IsNormalSubloop (leftMidNucleus (RightIsostrophe Q)) :=
    isNormalSubloop_leftMidNucleus hl' hm'
  have hset : leftMidNucleus (RightIsostrophe Q) = toRightIso '' leftRightNucleus Q := by
    ext ⟨a⟩
    simp only [mem_leftMidNucleus_iff, mem_leftRightNucleus_iff, Set.mem_image]
    constructor
    · intro ⟨hL, hM⟩
      exact ⟨a, ⟨toRightIso_mem_leftNucleus_iff.mp hL, toRightIso_mem_midNucleus_iff.mp hM⟩, rfl⟩
    · rintro ⟨b, ⟨hL, hR⟩, hba⟩
      cases hba
      exact ⟨toRightIso_mem_leftNucleus_iff.mpr hL, toRightIso_mem_midNucleus_iff.mpr hR⟩
  rw [hset] at hnorm'
  exact isNormalSubloop_rightIsostrophe_iff.mp hnorm'

end NormalityTheorems

/-! ### Corollaries for Simple Loops and Nuclear Squares -/

section Corollaries
variable {Q : Type*} [Loop Q]

private theorem assoc_or_nonassoc_exp_two {N : Set Q} (hsimp : IsSimpleLoop Q)
    (hN : Loop.IsNormalSubloop N)
    (huniv : N = Set.univ → ∀ x y z : Q, (x * y) * z = x * (y * z))
    (hsq : ∀ x : Q, x * x ∈ N) :
    (∀ x y z : Q, (x * y) * z = x * (y * z)) ∨
      (¬ (∀ x y z : Q, (x * y) * z = x * (y * z)) ∧ ∀ x : Q, x * x = 1) := by
  rcases hsimp N hN with h1 | hu
  · by_cases hassoc : ∀ x y z : Q, (x * y) * z = x * (y * z)
    · exact Or.inl hassoc
    · refine Or.inr ⟨hassoc, fun x ↦ ?_⟩
      have hx : x * x ∈ ({1} : Set Q) := h1 ▸ hsq x
      exact Set.mem_singleton_iff.mp hx
  · exact Or.inl (huniv hu)

/-- A simple loop with all squares in two nuclei is either a group (associative) or a
nonassociative loop of exponent two. -/
theorem simple_of_squaresInTwoNuclei (hsimp : IsSimpleLoop Q) (h2 : HasSquaresInTwoNuclei Q) :
    (∀ x y z : Q, (x * y) * z = x * (y * z)) ∨
      (¬ (∀ x y z : Q, (x * y) * z = x * (y * z)) ∧ ∀ x : Q, x * x = 1) := by
  rcases h2 with ⟨hl, hm⟩ | ⟨hm, hr⟩ | ⟨hl, hr⟩
  · exact assoc_or_nonassoc_exp_two hsimp (isNormalSubloop_leftMidNucleus hl hm)
      (fun hu x y z ↦ ((Set.eq_univ_iff_forall.mp hu x).1 y z))
      (fun x ↦ ⟨hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl x,
        hasMidNuclearSquares_iff_mem_midNucleus.mp hm x⟩)
  · exact assoc_or_nonassoc_exp_two hsimp (isNormalSubloop_rightMidNucleus hm hr)
      (fun hu x y z ↦ ((Set.eq_univ_iff_forall.mp hu z).1 x y))
      (fun x ↦ ⟨hasRightNuclearSquares_iff_mem_rightNucleus.mp hr x,
        hasMidNuclearSquares_iff_mem_midNucleus.mp hm x⟩)
  · exact assoc_or_nonassoc_exp_two hsimp (isNormalSubloop_leftRightNucleus hl hr)
      (fun hu x y z ↦ ((Set.eq_univ_iff_forall.mp hu x).1 y z))
      (fun x ↦ ⟨hasLeftNuclearSquares_iff_mem_leftNucleus.mp hl x,
        hasRightNuclearSquares_iff_mem_rightNucleus.mp hr x⟩)

/-- In a loop with nuclear squares, the full nucleus `Loop.nucleus Q` is a normal subloop. -/
theorem isNormalSubloop_nucleus_of_hasNuclearSquares (h : HasNuclearSquares Q) :
    Loop.IsNormalSubloop (Loop.nucleus Q) := by
  rcases hasNuclearSquares_iff.mp h with ⟨hl, hm, hr⟩
  have h1 := Loop.isNormalSubloop_iff.mp (isNormalSubloop_leftMidNucleus hl hm)
  have h2 := Loop.isNormalSubloop_iff.mp (isNormalSubloop_leftRightNucleus hl hr)
  have heq : Loop.nucleus Q = leftMidNucleus Q ∩ leftRightNucleus Q := by
    ext a
    simp only [Loop.mem_nucleus_iff, Set.mem_inter_iff, mem_leftMidNucleus_iff,
      mem_leftRightNucleus_iff]
    tauto
  rw [heq, Loop.isNormalSubloop_iff]
  exact ⟨h1.1.inter h2.1, fun φ hφ n hn ↦ ⟨h1.2 φ hφ n hn.1, h2.2 φ hφ n hn.2⟩⟩

end Corollaries

end Papers.arxiv_2510_19961
