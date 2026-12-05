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

public import Papers.arxiv_2510_19961.TwoNuclei
public import Papers.arxiv_2510_19961.Decomposition
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Left C Loops

Formalization of Section 7 (*Left C loops*) of *Loops with squares in two nuclei*
(Kinyon–Phillips, arXiv:2510.19961), proved entirely under standard Lean axioms on top of
`Papers.«arxiv-2510.19961».TwoNuclei`, `Papers.«arxiv-2510.19961».Decomposition`,
`Papers.«arxiv-2510.19961».CentralSquares`, `Papers.«arxiv-2510.19961».Basics`, and
`PaperLib.Algebra.Loop`.

## Main declarations

- Five-way characterizations of left C loops:
  `isLeftCLoop_iff_hasLeftNuclearSquares_and_isLeftAlternative`,
  `isLeftCLoop_iff_hasMidNuclearSquares_and_isLeftAlternative`,
  `isLeftCLoop_iff_hasLeftNuclearSquares_and_hasLeftInverseProperty`,
  `isLeftCLoop_iff_hasMidNuclearSquares_and_hasLeftInverseProperty`,
  `IsLeftCLoop.leftNucleus_eq_midNucleus`.
- Normality of the left nucleus in a left C loop:
  `leftSection_leftNucleus_normal_in_mulGroup_of_isLeftCLoop`,
  `isNormalSubloop_leftNucleus_of_isLeftCLoop`.
- Exponent-two, left Steiner, right Steiner, and Steiner loops:
  `HasExponentTwo`, `IsLeftSteinerLoop`, `IsRightSteinerLoop`, `IsSteinerLoop`,
  `isLeftSteinerLoop_iff_mul_mul_eq`, `isLeftSteinerLoop_iff_isLeftAlternative_and_expTwo`,
  `isLeftSteinerLoop_iff_hasLeftInverseProperty_and_expTwo`, `hasExponentTwo_mulOpposite_iff`,
  `isLeftSteinerLoop_mulOpposite_iff`, `isRightSteinerLoop_iff_mul_mul_eq`,
  `isRightSteinerLoop_iff_isRightAlternative_and_expTwo`,
  `isRightSteinerLoop_iff_hasRightInverseProperty_and_expTwo`,
  `isSteinerLoop_iff_isCLoop_and_expTwo`,
  `isSteinerLoop_iff_isLeftSteinerLoop_and_isRightSteinerLoop`,
  `quotientNucleus_isSteinerLoop_of_isCLoop`, `quotientLeftNucleus_isLeftSteinerLoop`,
  `simple_leftCLoop_assoc_or_leftSteiner`.
- AIP left C loops, dihedral sharpness witness, decomposition, and single-identity axiomatization:
  `IsLeftCLoop.hasAIP_iff_isSqEndo`, `IsLeftCLoop.hasCentralizingSqEndo_of_hasAIP`,
  `IsLeftCLoop.hasCentralizingSqEndo_of_isSqEndo`, `dihedral4_isCLoop`, `dihedral4_isLeftCLoop`,
  `dihedral4_leftCLoop_centralSquares_not_hasAIP`,
  `dihedral4_leftCLoop_centralSquares_not_isSqEndo`, `decompMulEquiv_of_isLeftCLoop_hasAIP`,
  `IsAIPLeftCIdentity`, `isAIPLeftCIdentity_iff_leftMulPerm`,
  `isLeftCLoop_and_hasAIP_iff_isAIPLeftCIdentity`.
- Concrete non-vacuity witnesses: `SteinerLoop10` (the 10-element simple Steiner loop of the affine
  plane of order `3`) and `SteinerLoop10 × Multiplicative (ZMod 3)`, a genuinely non-associative,
  non-unipotent, torsion AIP left C loop with non-associative `E`-factor and nontrivial `O`-factor.

## Source correspondence

- `two_nuclei.tex`, Section 7 (`\label{Sec:leftC}`):
  - Five-way equivalence of left C loops (lines 878–889):
    `isLeftCLoop_iff_hasLeftNuclearSquares_and_isLeftAlternative`,
    `isLeftCLoop_iff_hasMidNuclearSquares_and_isLeftAlternative`,
    `isLeftCLoop_iff_hasLeftNuclearSquares_and_hasLeftInverseProperty`,
    `isLeftCLoop_iff_hasMidNuclearSquares_and_hasLeftInverseProperty`,
    `IsLeftCLoop.leftNucleus_eq_midNucleus`.
  - `\label{Thm:lnuc_normal}` (lines 894–896):
    `leftSection_leftNucleus_normal_in_mulGroup_of_isLeftCLoop`,
    `isNormalSubloop_leftNucleus_of_isLeftCLoop`.
  - Steiner, left Steiner, and right Steiner loops (lines 898–913): `HasExponentTwo`,
    `IsLeftSteinerLoop`, `IsRightSteinerLoop`, `IsSteinerLoop`, their characterizations, and
    `quotientNucleus_isSteinerLoop_of_isCLoop`.
  - `\label{Prp:leftSteiner}` (lines 904–910): `quotientLeftNucleus_isLeftSteinerLoop`.
  - Simple left C loop corollary (lines 914–920): `simple_leftCLoop_assoc_or_leftSteiner`.
  - AIP left C loop decomposition (lines 922–926): `IsLeftCLoop.hasAIP_iff_isSqEndo`,
    `decompMulEquiv_of_isLeftCLoop_hasAIP`.
  - Single-identity characterization (lines 930–933): `IsAIPLeftCIdentity`,
    `isAIPLeftCIdentity_iff_leftMulPerm`, `isLeftCLoop_and_hasAIP_iff_isAIPLeftCIdentity`.

## Formalization notes

- In `two_nuclei.tex` (`arXiv:2510.19961`, Section 7, line 922),
  the prose remarks that the variety of left C loops with central squares can also be described as
  AIP left C loops or as left C loops with endomorphic squaring. In fact, AIP and endomorphic
  squaring are equivalent for left C loops and strictly stronger than central squares:
  `dihedral4_leftCLoop_centralSquares_not_hasAIP` and
  `dihedral4_leftCLoop_centralSquares_not_isSqEndo` show that `DihedralGroup 4` is a left C loop
  (indeed a C loop and a group) with central squares that has neither AIP nor endomorphic squaring.
-/

public section

namespace Papers.arxiv_2510_19961

/-! ### Characterizations of Left C Loops and Normality of the Left Nucleus -/

section LeftCCharacterizations
variable {Q : Type*} [Loop Q]

/-- A loop is a left C loop if and only if it has left nuclear squares and is left alternative. -/
theorem isLeftCLoop_iff_hasLeftNuclearSquares_and_isLeftAlternative :
    IsLeftCLoop Q ↔ HasLeftNuclearSquares Q ∧ Loop.IsLeftAlternative Q :=
  ⟨fun h ↦ ⟨h.hasLeftNuclearSquares, h.isLeftAlternative⟩,
   fun ⟨hlns, hla⟩ ↦ isLeftCLoop_iff_lc2.mpr fun x y z ↦ by
     rw [Loop.isLeftAlternative_iff.mp hla x y, hlns x y z]⟩

/-- A loop is a left C loop if and only if it has middle nuclear squares and is left alternative.
-/
theorem isLeftCLoop_iff_hasMidNuclearSquares_and_isLeftAlternative :
    IsLeftCLoop Q ↔ HasMidNuclearSquares Q ∧ Loop.IsLeftAlternative Q :=
  ⟨fun h ↦ ⟨h.hasMidNuclearSquares, h.isLeftAlternative⟩,
   fun ⟨hmns, hla⟩ x y z ↦ by rw [Loop.isLeftAlternative_iff.mp hla y z, hmns x y z]⟩

/-- A loop is a left C loop if and only if it has left nuclear squares and the left inverse
property. -/
theorem isLeftCLoop_iff_hasLeftNuclearSquares_and_hasLeftInverseProperty :
    IsLeftCLoop Q ↔ HasLeftNuclearSquares Q ∧ Loop.HasLeftInverseProperty Q := by
  constructor
  · exact fun h ↦ ⟨h.hasLeftNuclearSquares, h.hasLeftInverseProperty⟩
  · rintro ⟨hlns, hlip⟩
    have hla : Loop.IsLeftAlternative Q := isLeftAlternative_iff_leftMulPerm_sq.mpr fun x ↦ by
      have h1 := leftMulPerm_sq_mul_leftInv_of_mem_leftNucleus
        (hasLeftNuclearSquares_iff_mem_leftNucleus.mp hlns x)
      have h2 := hasLeftInverseProperty_iff_leftMulPerm_inv.mp hlip x
      rw [← h2] at h1
      rw [sq, ← eq_mul_of_mul_inv_eq h1]
    exact isLeftCLoop_iff_hasLeftNuclearSquares_and_isLeftAlternative.mpr ⟨hlns, hla⟩

/-- A loop is a left C loop if and only if it has middle nuclear squares and the left inverse
property. -/
theorem isLeftCLoop_iff_hasMidNuclearSquares_and_hasLeftInverseProperty :
    IsLeftCLoop Q ↔ HasMidNuclearSquares Q ∧ Loop.HasLeftInverseProperty Q := by
  constructor
  · exact fun h ↦ ⟨h.hasMidNuclearSquares, h.hasLeftInverseProperty⟩
  · rintro ⟨hmns, hlip⟩
    have hlns : HasLeftNuclearSquares Q := by
      rw [hasLeftNuclearSquares_iff_mem_leftNucleus, leftNucleus_eq_midNucleus_of_hasLIP hlip]
      exact hasMidNuclearSquares_iff_mem_midNucleus.mp hmns
    exact isLeftCLoop_iff_hasLeftNuclearSquares_and_hasLeftInverseProperty.mpr ⟨hlns, hlip⟩

/-- In every left C loop, the left and middle nuclei coincide. -/
theorem IsLeftCLoop.leftNucleus_eq_midNucleus (h : IsLeftCLoop Q) :
    Loop.leftNucleus Q = Loop.midNucleus Q :=
  leftNucleus_eq_midNucleus_of_hasLIP h.hasLeftInverseProperty

/-- In every left C loop, `leftMidNucleus Q = Loop.leftNucleus Q`. -/
theorem IsLeftCLoop.leftMidNucleus_eq_leftNucleus (h : IsLeftCLoop Q) :
    leftMidNucleus Q = Loop.leftNucleus Q := by
  ext x
  simp only [mem_leftMidNucleus_iff, ← h.leftNucleus_eq_midNucleus, and_self]

/-- Every left C loop has squares in two nuclei (`N_λ` and `N_μ`). -/
theorem IsLeftCLoop.hasSquaresInTwoNuclei (h : IsLeftCLoop Q) : HasSquaresInTwoNuclei Q :=
  Or.inl ⟨h.hasLeftNuclearSquares, h.hasMidNuclearSquares⟩

/-- In a left C loop `Q`, `relLeftMulGroup Q (Loop.leftNucleus Q)` (whose carrier equals the left
section of `Loop.leftNucleus Q`) is a normal subgroup of `Loop.mulGroup Q`. -/
theorem leftSection_leftNucleus_normal_in_mulGroup_of_isLeftCLoop (h : IsLeftCLoop Q) :
    ((relLeftMulGroup Q (Loop.leftNucleus Q)).subgroupOf (Loop.mulGroup Q)).Normal := by
  rw [← h.leftMidNucleus_eq_leftNucleus]
  exact leftSection_leftMidNucleus_normal_in_mulGroup h.hasLeftNuclearSquares h.hasMidNuclearSquares

/-- In a left C loop `Q`, the left nucleus `Loop.leftNucleus Q` is a normal subloop of `Q`. -/
theorem isNormalSubloop_leftNucleus_of_isLeftCLoop (h : IsLeftCLoop Q) :
    Loop.IsNormalSubloop (Loop.leftNucleus Q) := by
  rw [← h.leftMidNucleus_eq_leftNucleus]
  exact isNormalSubloop_leftMidNucleus h.hasLeftNuclearSquares h.hasMidNuclearSquares

end LeftCCharacterizations

/-! ### Exponent-Two, Left Steiner, Right Steiner, and Steiner Loops -/

section SteinerDefs
variable (Q : Type*) [Loop Q]

/-- Exponent-two (unipotent) loop property: `x * x = 1` for all `x : Q`. -/
def HasExponentTwo : Prop := ∀ x : Q, x * x = 1

/-- Left Steiner loop: a unipotent (exponent-two) left C loop. -/
def IsLeftSteinerLoop : Prop := IsLeftCLoop Q ∧ HasExponentTwo Q

/-- Right Steiner loop: a unipotent (exponent-two) right C loop. -/
def IsRightSteinerLoop : Prop := IsRightCLoop Q ∧ HasExponentTwo Q

/-- Steiner loop: a commutative loop satisfying `x * (x * y) = y` for all `x, y : Q`. -/
def IsSteinerLoop : Prop := Loop.IsCommutative Q ∧ ∀ x y : Q, x * (x * y) = y

end SteinerDefs

section SteinerAPI
variable {Q : Type*} [Loop Q]

theorem hasExponentTwo_iff : HasExponentTwo Q ↔ ∀ x : Q, x * x = 1 := Iff.rfl

theorem isLeftSteinerLoop_iff : IsLeftSteinerLoop Q ↔ IsLeftCLoop Q ∧ HasExponentTwo Q := Iff.rfl

theorem isRightSteinerLoop_iff :
    IsRightSteinerLoop Q ↔ IsRightCLoop Q ∧ HasExponentTwo Q := Iff.rfl

theorem isSteinerLoop_iff :
    IsSteinerLoop Q ↔ Loop.IsCommutative Q ∧ ∀ x y : Q, x * (x * y) = y := Iff.rfl

/-- In a loop of exponent two, every element is its own left and right inverse. -/
theorem HasExponentTwo.rightInv_eq_self (h : HasExponentTwo Q) (x : Q) :
    Loop.rightInv x = x :=
  Loop.rightInv_eq_iff.mpr (h x)

/-- Every loop of exponent two satisfies the automorphic inverse property (AIP). -/
theorem HasExponentTwo.hasAIP (h : HasExponentTwo Q) : HasAIP Q := fun x y ↦ by
  simp only [h.rightInv_eq_self]

/-- A loop is a left Steiner loop if and only if it satisfies `x * (x * y) = y` for all `x, y`. -/
theorem isLeftSteinerLoop_iff_mul_mul_eq :
    IsLeftSteinerLoop Q ↔ ∀ x y : Q, x * (x * y) = y := by
  constructor
  · rintro ⟨hlc, hexp⟩ x y
    rw [Loop.isLeftAlternative_iff.mp hlc.isLeftAlternative x y, hexp x, one_mul]
  · intro h
    have hexp : HasExponentTwo Q := fun x ↦ by simpa only [mul_one] using h x 1
    exact ⟨fun x y z ↦ by rw [h y z, hexp y, mul_one], hexp⟩

/-- A loop is a left Steiner loop if and only if it is left alternative and has exponent two. -/
theorem isLeftSteinerLoop_iff_isLeftAlternative_and_expTwo :
    IsLeftSteinerLoop Q ↔ Loop.IsLeftAlternative Q ∧ HasExponentTwo Q := by
  constructor
  · exact fun ⟨hlc, hexp⟩ ↦ ⟨hlc.isLeftAlternative, hexp⟩
  · rintro ⟨hla, hexp⟩
    exact isLeftSteinerLoop_iff_mul_mul_eq.mpr fun x y ↦ by
      rw [Loop.isLeftAlternative_iff.mp hla x y, hexp x, one_mul]

/-- A loop is a left Steiner loop if and only if it has the left inverse property and exponent two.
-/
theorem isLeftSteinerLoop_iff_hasLeftInverseProperty_and_expTwo :
    IsLeftSteinerLoop Q ↔ Loop.HasLeftInverseProperty Q ∧ HasExponentTwo Q := by
  constructor
  · exact fun ⟨hlc, hexp⟩ ↦ ⟨hlc.hasLeftInverseProperty, hexp⟩
  · rintro ⟨hlip, hexp⟩
    refine isLeftSteinerLoop_iff_mul_mul_eq.mpr fun x y ↦ ?_
    have hinv : Loop.leftInv x = x := Loop.leftInv_eq_iff.mpr (hexp x)
    simpa only [hinv] using hlip x y

theorem hasExponentTwo_mulOpposite_iff :
    HasExponentTwo (MulOpposite Q) ↔ HasExponentTwo Q := by
  simp only [HasExponentTwo]
  constructor
  · intro h x
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_one] using
      congrArg MulOpposite.unop (h (MulOpposite.op x))
  · intro h x
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_one] using h x.unop

theorem isLeftSteinerLoop_mulOpposite_iff :
    IsLeftSteinerLoop (MulOpposite Q) ↔ IsRightSteinerLoop Q :=
  and_congr isLeftCLoop_mulOpposite_iff hasExponentTwo_mulOpposite_iff

/-- A loop is a right Steiner loop if and only if it satisfies `(y * x) * x = y` for all `x, y`.
-/
theorem isRightSteinerLoop_iff_mul_mul_eq :
    IsRightSteinerLoop Q ↔ ∀ x y : Q, (y * x) * x = y := by
  rw [← isLeftSteinerLoop_mulOpposite_iff, isLeftSteinerLoop_iff_mul_mul_eq]
  constructor
  · intro h x y
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      congrArg MulOpposite.unop (h (MulOpposite.op x) (MulOpposite.op y))
  · intro h x y
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul] using h x.unop y.unop

/-- A loop is a right Steiner loop if and only if it is right alternative and has exponent two. -/
theorem isRightSteinerLoop_iff_isRightAlternative_and_expTwo :
    IsRightSteinerLoop Q ↔ Loop.IsRightAlternative Q ∧ HasExponentTwo Q := by
  rw [← isLeftSteinerLoop_mulOpposite_iff, isLeftSteinerLoop_iff_isLeftAlternative_and_expTwo,
    Loop.isLeftAlternative_mulOpposite_iff, hasExponentTwo_mulOpposite_iff]

/-- A loop is a right Steiner loop if and only if it has the right inverse property and exponent
two. -/
theorem isRightSteinerLoop_iff_hasRightInverseProperty_and_expTwo :
    IsRightSteinerLoop Q ↔ Loop.HasRightInverseProperty Q ∧ HasExponentTwo Q := by
  rw [← isLeftSteinerLoop_mulOpposite_iff, isLeftSteinerLoop_iff_hasLeftInverseProperty_and_expTwo,
    Loop.hasLeftInverseProperty_mulOpposite_iff, hasExponentTwo_mulOpposite_iff]

/-- A loop is a Steiner loop if and only if it is both a left Steiner loop and a right Steiner
loop. -/
theorem isSteinerLoop_iff_isLeftSteinerLoop_and_isRightSteinerLoop :
    IsSteinerLoop Q ↔ IsLeftSteinerLoop Q ∧ IsRightSteinerLoop Q := by
  constructor
  · rintro ⟨hcomm, hid⟩
    refine ⟨isLeftSteinerLoop_iff_mul_mul_eq.mpr hid,
      isRightSteinerLoop_iff_mul_mul_eq.mpr fun x y ↦ ?_⟩
    rw [hcomm (y * x) x, hcomm y x, hid x y]
  · rintro ⟨hl, hr⟩
    have hlid := isLeftSteinerLoop_iff_mul_mul_eq.mp hl
    have hrid := isRightSteinerLoop_iff_mul_mul_eq.mp hr
    refine ⟨fun x y ↦ ?_, hlid⟩
    calc x * y = ((x * y) * x) * x := (hrid x (x * y)).symm
      _ = ((x * y) * ((x * y) * y)) * x := by rw [hrid y x]
      _ = y * x := by rw [hlid (x * y) y]

/-- A loop is a Steiner loop if and only if it is a C loop of exponent two. -/
theorem isSteinerLoop_iff_isCLoop_and_expTwo :
    IsSteinerLoop Q ↔ IsCLoop Q ∧ HasExponentTwo Q := by
  rw [isSteinerLoop_iff_isLeftSteinerLoop_and_isRightSteinerLoop,
    isLeftSteinerLoop_iff, isRightSteinerLoop_iff, isCLoop_iff_isLeftCLoop_and_isRightCLoop]
  tauto

/-- The quotient of a C loop by its nucleus is a Steiner loop. -/
theorem quotientNucleus_isSteinerLoop_of_isCLoop (h : IsCLoop Q) :
    IsSteinerLoop
      (Loop.Quotient (Loop.nucleus Q)
        (isNormalSubloop_nucleus_of_hasNuclearSquares h.hasNuclearSquares)) := by
  let hN := isNormalSubloop_nucleus_of_hasNuclearSquares h.hasNuclearSquares
  rw [isSteinerLoop_iff_isCLoop_and_expTwo]
  refine ⟨fun a b c ↦ ?_, fun a ↦ ?_⟩
  · refine Loop.Quotient.ind hN (p := fun a ↦ ((a * b) * b) * c = a * (b * (b * c)))
      (fun x ↦ ?_) a
    refine Loop.Quotient.ind hN
      (p := fun b ↦ ((Loop.Quotient.mk' hN x * b) * b) * c =
        Loop.Quotient.mk' hN x * (b * (b * c)))
      (fun y ↦ ?_) b
    refine Loop.Quotient.ind hN
      (p := fun c ↦ ((Loop.Quotient.mk' hN x * Loop.Quotient.mk' hN y) * Loop.Quotient.mk' hN y) *
        c = Loop.Quotient.mk' hN x * (Loop.Quotient.mk' hN y * (Loop.Quotient.mk' hN y * c)))
      (fun z ↦ ?_) c
    simp only [← map_mul, h x y z]
  · refine Loop.Quotient.ind hN (p := fun a ↦ a * a = 1) (fun x ↦ ?_) a
    rw [← map_mul, Loop.Quotient.mk'_eq_one_iff hN]
    exact h.hasNuclearSquares x

/-- The quotient of a left C loop by its left nucleus is a left Steiner loop. -/
theorem quotientLeftNucleus_isLeftSteinerLoop (h : IsLeftCLoop Q) :
    IsLeftSteinerLoop
      (Loop.Quotient (Loop.leftNucleus Q) (isNormalSubloop_leftNucleus_of_isLeftCLoop h)) := by
  let hN := isNormalSubloop_leftNucleus_of_isLeftCLoop h
  refine ⟨fun a b c ↦ ?_, fun a ↦ ?_⟩
  · refine Loop.Quotient.ind hN (p := fun a ↦ a * (b * (b * c)) = (a * (b * b)) * c)
      (fun x ↦ ?_) a
    refine Loop.Quotient.ind hN
      (p := fun b ↦ Loop.Quotient.mk' hN x * (b * (b * c)) =
        (Loop.Quotient.mk' hN x * (b * b)) * c)
      (fun y ↦ ?_) b
    refine Loop.Quotient.ind hN
      (p := fun c ↦ Loop.Quotient.mk' hN x * (Loop.Quotient.mk' hN y *
        (Loop.Quotient.mk' hN y * c)) =
        (Loop.Quotient.mk' hN x * (Loop.Quotient.mk' hN y * Loop.Quotient.mk' hN y)) * c)
      (fun z ↦ ?_) c
    simp only [← map_mul, h x y z]
  · refine Loop.Quotient.ind hN (p := fun a ↦ a * a = 1) (fun x ↦ ?_) a
    rw [← map_mul, Loop.Quotient.mk'_eq_one_iff hN]
    exact hasLeftNuclearSquares_iff_mem_leftNucleus.mp h.hasLeftNuclearSquares x

/-- Every simple left C loop is either a group (associative) or a left Steiner loop. -/
theorem simple_leftCLoop_assoc_or_leftSteiner (hsimp : IsSimpleLoop Q) (hlc : IsLeftCLoop Q) :
    (∀ x y z : Q, (x * y) * z = x * (y * z)) ∨ IsLeftSteinerLoop Q := by
  rcases hsimp (Loop.leftNucleus Q) (isNormalSubloop_leftNucleus_of_isLeftCLoop hlc) with h1 | hu
  · refine Or.inr ⟨hlc, fun x ↦ ?_⟩
    have hx : x * x ∈ ({1} : Set Q) :=
      h1 ▸ hasLeftNuclearSquares_iff_mem_leftNucleus.mp hlc.hasLeftNuclearSquares x
    exact Set.mem_singleton_iff.mp hx
  · exact Or.inl fun x y z ↦ (Set.eq_univ_iff_forall.mp hu x) y z

end SteinerAPI

/-! ### AIP Left C Loops, Dihedral Sharpness Witness, and Torsion Decomposition -/

section AIPLeftC
variable {Q : Type*} [Loop Q]

/-- In a left C loop, the automorphic inverse property (AIP) is equivalent to endomorphic squaring.
-/
theorem IsLeftCLoop.hasAIP_iff_isSqEndo (h : IsLeftCLoop Q) : HasAIP Q ↔ IsSqEndo Q :=
  hasAIP_iff_isSqEndo_of_squaresInTwoNuclei h.hasSquaresInTwoNuclei

/-- Every AIP left C loop has centralizing endomorphic squaring. -/
theorem IsLeftCLoop.hasCentralizingSqEndo_of_hasAIP (h : IsLeftCLoop Q) (haip : HasAIP Q) :
    HasCentralizingSqEndo Q :=
  hasCentralizingSqEndo_iff_squaresInTwoNuclei_and_hasAIP.mpr ⟨h.hasSquaresInTwoNuclei, haip⟩

/-- Every left C loop with endomorphic squaring has centralizing endomorphic squaring. -/
theorem IsLeftCLoop.hasCentralizingSqEndo_of_isSqEndo (h : IsLeftCLoop Q) (hs : IsSqEndo Q) :
    HasCentralizingSqEndo Q :=
  hasCentralizingSqEndo_iff_squaresInTwoNuclei_and_isSqEndo.mpr ⟨h.hasSquaresInTwoNuclei, hs⟩

/-- `DihedralGroup 4` is a C loop (being a group). -/
theorem dihedral4_isCLoop : IsCLoop (DihedralGroup 4) :=
  fun _ _ _ ↦ by simp only [mul_assoc]

/-- `DihedralGroup 4` is a left C loop. -/
theorem dihedral4_isLeftCLoop : IsLeftCLoop (DihedralGroup 4) :=
  (isCLoop_iff_isLeftCLoop_and_isRightCLoop.mp dihedral4_isCLoop).1

/-- `DihedralGroup 4` is a left C loop with central squares that does not satisfy AIP, refuting
the prose remark in Section 7 that left C loops with central squares coincide with AIP left C
loops. -/
theorem dihedral4_leftCLoop_centralSquares_not_hasAIP :
    IsLeftCLoop (DihedralGroup 4) ∧ HasCentralSquares (DihedralGroup 4) ∧
      ¬ HasAIP (DihedralGroup 4) :=
  ⟨dihedral4_isLeftCLoop, dihedral4_hasCentralSquares, dihedral4_not_hasAIP⟩

/-- `DihedralGroup 4` is a left C loop with central squares that does not have endomorphic
squaring, refuting the prose remark in Section 7 that left C loops with central squares coincide
with left C loops having endomorphic squaring. -/
theorem dihedral4_leftCLoop_centralSquares_not_isSqEndo :
    IsLeftCLoop (DihedralGroup 4) ∧ HasCentralSquares (DihedralGroup 4) ∧
      ¬ IsSqEndo (DihedralGroup 4) :=
  ⟨dihedral4_isLeftCLoop, dihedral4_hasCentralSquares, dihedral4_not_isSqEndo⟩

/-- Decomposition theorem specialized to torsion AIP left C loops: `Q ≃* E × O`. -/
noncomputable def decompMulEquiv_of_isLeftCLoop_hasAIP (hlc : IsLeftCLoop Q) (haip : HasAIP Q)
    (htors : IsTorsionLoop Q) :
    Q ≃* (twoElementSubloop (hlc.hasCentralizingSqEndo_of_hasAIP haip) ×
      oddOrderSubloop (hlc.hasCentralizingSqEndo_of_hasAIP haip).1) :=
  decompMulEquiv (hlc.hasCentralizingSqEndo_of_hasAIP haip) htors

end AIPLeftC

/-! ### Single-Identity Axiomatization of AIP Left C Loops -/

section SingleIdentity
variable (Q : Type*) [Loop Q]

/-- The single identity `x * ((y * (y * x)) * z) = (y * x) * ((y * x) * z)` characterizing the
variety of AIP left C loops. -/
def IsAIPLeftCIdentity : Prop :=
  ∀ x y z : Q, x * ((y * (y * x)) * z) = (y * x) * ((y * x) * z)

end SingleIdentity

section SingleIdentityAPI
variable {Q : Type*} [Loop Q]

theorem isAIPLeftCIdentity_iff :
    IsAIPLeftCIdentity Q ↔ ∀ x y z : Q, x * ((y * (y * x)) * z) = (y * x) * ((y * x) * z) :=
  Iff.rfl

/-- Operator form of `IsAIPLeftCIdentity`: `L_x * L_{y * (y * x)} = L_{y * x}^2`. -/
theorem isAIPLeftCIdentity_iff_leftMulPerm :
    IsAIPLeftCIdentity Q ↔
      ∀ x y : Q,
        Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm (y * (y * x)) =
          Quasigroup.leftMulPerm (y * x) ^ 2 := by
  constructor
  · intro h x y; ext z
    simp only [sq, Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply, h x y z]
  · intro h x y z
    simpa only [sq, Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply] using
      DFunLike.congr_fun (h x y) z

/-- A loop is an AIP left C loop if and only if it satisfies the single identity
`x * ((y * (y * x)) * z) = (y * x) * ((y * x) * z)`. -/
theorem isLeftCLoop_and_hasAIP_iff_isAIPLeftCIdentity :
    (IsLeftCLoop Q ∧ HasAIP Q) ↔ IsAIPLeftCIdentity Q := by
  constructor
  · rintro ⟨hlc, haip⟩ x y z
    have hcse := hlc.hasCentralizingSqEndo_of_hasAIP haip
    have hla := Loop.isLeftAlternative_iff.mp hlc.isLeftAlternative
    have hsq_l := hlc.hasLeftNuclearSquares
    have hsq_m := hlc.hasMidNuclearSquares
    have hsq_comm := hcse.1.2
    have hsq_endo := hcse.2
    calc x * ((y * (y * x)) * z)
        = x * (((y * y) * x) * z) := by rw [hla y x]
      _ = x * ((x * (y * y)) * z) := by rw [hsq_comm y x]
      _ = x * (x * ((y * y) * z)) := by rw [hsq_m x y z]
      _ = (x * x) * ((y * y) * z) := hla x ((y * y) * z)
      _ = ((x * x) * (y * y)) * z := hsq_l x (y * y) z
      _ = ((y * y) * (x * x)) * z := by rw [hsq_comm x (y * y)]
      _ = ((y * x) * (y * x)) * z := by rw [← hsq_endo y x]
      _ = (y * x) * ((y * x) * z) := (hla (y * x) z).symm
  · intro hid
    have hla' : ∀ y z : Q, y * (y * z) = (y * y) * z := fun y z ↦ by
      simpa only [one_mul, mul_one] using (hid 1 y z).symm
    have hla : Loop.IsLeftAlternative Q := Loop.isLeftAlternative_iff.mpr hla'
    have hrlip : ∀ y z : Q, Loop.rightInv y * (y * z) = z := fun y z ↦ by
      have h := hid (Loop.rightInv y) y z
      simp only [Loop.mul_rightInv, mul_one, one_mul] at h
      exact h
    have h2 : Loop.HasTwoSidedInverses Q := fun y ↦
      Loop.leftInv_eq_iff.mpr (by simpa only [mul_one] using hrlip y 1)
    have hlip : Loop.HasLeftInverseProperty Q := fun y z ↦ by
      rw [h2 y]; exact hrlip y z
    have hL_inv : ∀ a : Q, (Quasigroup.leftMulPerm a)⁻¹ = Quasigroup.leftMulPerm (Loop.leftInv a) :=
      hasLeftInverseProperty_iff_leftMulPerm_inv.mp hlip
    have hOp : ∀ x y : Q,
        Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm (y * (y * x)) =
          Quasigroup.leftMulPerm ((y * x) * (y * x)) := fun x y ↦ by
      rw [isAIPLeftCIdentity_iff_leftMulPerm.mp hid x y,
        isLeftAlternative_iff_leftMulPerm_sq.mp hla (y * x)]
    have hA : ∀ y u : Q,
        Quasigroup.leftMulPerm (Loop.leftInv y * u) * Quasigroup.leftMulPerm (y * u) =
          Quasigroup.leftMulPerm (u * u) := fun y u ↦ by
      have hyx : y * (Loop.leftInv y * u) = u := by
        simpa only [h2.leftInv_leftInv] using hlip (Loop.leftInv y) u
      simpa only [hyx] using hOp (Loop.leftInv y * u) y
    have hB : ∀ y u : Q,
        Quasigroup.leftMulPerm (y * u) * Quasigroup.leftMulPerm (Loop.leftInv y * u) =
          Quasigroup.leftMulPerm (u * u) := fun y u ↦ by
      simpa only [h2.leftInv_leftInv] using hA (Loop.leftInv y) u
    have hpair : ∀ u w : Q,
        Quasigroup.leftMulPerm (u * u) * Quasigroup.leftMulPerm w =
            Quasigroup.leftMulPerm ((u * u) * w) ∧
          (u * u) * w = w * (u * u) := fun u w ↦ by
      let y : Q := Quasigroup.rdiv (Loop.leftInv w) u
      have hyu : y * u = Loop.leftInv w := Quasigroup.rdiv_mul_cancel (Loop.leftInv w) u
      have hL_yu_inv : (Quasigroup.leftMulPerm (y * u))⁻¹ = Quasigroup.leftMulPerm w := by
        rw [hyu, hL_inv, h2.leftInv_leftInv]
      have hR : Quasigroup.leftMulPerm (Loop.leftInv y * u) =
          Quasigroup.leftMulPerm (u * u) * Quasigroup.leftMulPerm w := by
        rw [← hL_yu_inv]
        exact eq_mul_inv_of_mul_eq (hA y u)
      have hL : Quasigroup.leftMulPerm (Loop.leftInv y * u) =
          Quasigroup.leftMulPerm w * Quasigroup.leftMulPerm (u * u) := by
        rw [← hL_yu_inv]
        exact eq_inv_mul_of_mul_eq (hB y u)
      have hvalR : Loop.leftInv y * u = (u * u) * w := by
        simpa only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply, mul_one] using
          DFunLike.congr_fun hR 1
      have hvalL : Loop.leftInv y * u = w * (u * u) := by
        simpa only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply, mul_one] using
          DFunLike.congr_fun hL 1
      exact ⟨by rw [← hR, hvalR], hvalR.symm.trans hvalL⟩
    have hlns : HasLeftNuclearSquares Q :=
      hasLeftNuclearSquares_iff_mem_leftNucleus.mpr fun u ↦
        mem_leftNucleus_iff_leftMulPerm.mpr fun w ↦ (hpair u w).1
    have hcomm : HasCommutingSquares Q := fun u w ↦ (hpair u w).2
    have hlc : IsLeftCLoop Q :=
      isLeftCLoop_iff_hasLeftNuclearSquares_and_isLeftAlternative.mpr ⟨hlns, hla⟩
    have hsq : IsSqEndo Q := fun y x ↦
      calc (y * x) * (y * x)
          = x * (y * (y * x)) := by simpa only [mul_one] using (hid x y 1).symm
        _ = x * ((y * y) * x) := by rw [hla' y x]
        _ = x * (x * (y * y)) := by rw [hcomm y x]
        _ = (x * x) * (y * y) := hla' x (y * y)
        _ = (y * y) * (x * x) := hcomm x (y * y)
    exact ⟨hlc, hlc.hasAIP_iff_isSqEndo.mpr hsq⟩

end SingleIdentityAPI

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- The 10-element Steiner loop associated to the affine plane `STS(9)` on `ZMod 3 × ZMod 3`,
with `none` as identity `1`, `some a * some a = none`, and `some a * some b = some (-(a + b))`
for distinct `a ≠ b`. -/
@[ext]
structure SteinerLoop10 where
  /-- Underlying point in `Option (ZMod 3 × ZMod 3)`, with `none` as the identity. -/
  val : Option (ZMod 3 × ZMod 3)
  deriving DecidableEq

namespace SteinerLoop10

/-- Binary operation underlying `SteinerLoop10`. -/
def mulVal : Option (ZMod 3 × ZMod 3) → Option (ZMod 3 × ZMod 3) → Option (ZMod 3 × ZMod 3)
  | none, y => y
  | x, none => x
  | some a, some b => if a = b then none else some (-(a + b))

private theorem zmod3_neg_add_ne {a b : ZMod 3 × ZMod 3} (hab : a ≠ b) : a ≠ -(a + b) := by
  intro heq
  apply hab
  have h1 : a.1 = -(a.1 + b.1) := congrArg Prod.fst heq
  have h2 : a.2 = -(a.2 + b.2) := congrArg Prod.snd heq
  have ha1 : a.1 = b.1 := by
    have : a.1 = b.1 ↔ a.1 = -(a.1 + b.1) := by revert a b; decide
    exact this.mpr h1
  have ha2 : a.2 = b.2 := by
    have : a.2 = b.2 ↔ a.2 = -(a.2 + b.2) := by revert a b; decide
    exact this.mpr h2
  exact Prod.ext ha1 ha2

private theorem mulVal_comm (x y : Option (ZMod 3 × ZMod 3)) : mulVal x y = mulVal y x := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      dsimp only [mulVal]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte, add_comm]

private theorem mulVal_mulVal_cancel (x y : Option (ZMod 3 × ZMod 3)) :
    mulVal x (mulVal x y) = y := by
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none => simp only [mulVal, ↓reduceIte]
    | some b =>
      dsimp only [mulVal]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
      · simp only [hab, ↓reduceIte]
        have hne : a ≠ -(a + b) := zmod3_neg_add_ne hab
        change (if a = -(a + b) then none else some (-(a + -(a + b)))) = some b
        simp only [hne, ↓reduceIte]
        congr 1
        simp only [neg_add_rev, add_neg_cancel_comm_assoc, neg_neg]

/-- Canonical `Loop` structure on `SteinerLoop10` (with `ldiv = rdiv = mul`). -/
instance instLoop : Loop SteinerLoop10 where
  one := ⟨none⟩
  mul x y := ⟨mulVal x.val y.val⟩
  ldiv x y := ⟨mulVal x.val y.val⟩
  rdiv x y := ⟨mulVal x.val y.val⟩
  one_mul x := by
    apply SteinerLoop10.ext
    change mulVal none x.val = x.val
    rfl
  mul_one x := by
    apply SteinerLoop10.ext
    change mulVal x.val none = x.val
    cases x.val <;> rfl
  mul_ldiv_cancel x y := by
    apply SteinerLoop10.ext
    exact mulVal_mulVal_cancel x.val y.val
  ldiv_mul_cancel x y := by
    apply SteinerLoop10.ext
    exact mulVal_mulVal_cancel x.val y.val
  rdiv_mul_cancel x y := by
    apply SteinerLoop10.ext
    change mulVal (mulVal x.val y.val) y.val = x.val
    rw [mulVal_comm, mulVal_comm x.val y.val, mulVal_mulVal_cancel]
  mul_rdiv_cancel x y := by
    apply SteinerLoop10.ext
    change mulVal (mulVal x.val y.val) y.val = x.val
    rw [mulVal_comm, mulVal_comm x.val y.val, mulVal_mulVal_cancel]

@[simp]
theorem one_val : (1 : SteinerLoop10).val = none := by
  change (⟨none⟩ : SteinerLoop10).val = none; rfl

@[simp]
theorem mul_val (x y : SteinerLoop10) : (x * y).val = mulVal x.val y.val := by
  change (⟨mulVal x.val y.val⟩ : SteinerLoop10).val = mulVal x.val y.val; rfl

instance instFinite : Finite SteinerLoop10 :=
  Finite.of_equiv (Option (ZMod 3 × ZMod 3))
    { toFun := SteinerLoop10.mk
      invFun := SteinerLoop10.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `SteinerLoop10` is a Steiner loop. -/
theorem isSteinerLoop : IsSteinerLoop SteinerLoop10 := by
  refine ⟨fun x y ↦ SteinerLoop10.ext ?_, fun x y ↦ SteinerLoop10.ext ?_⟩
  · rw [mul_val, mul_val]; exact mulVal_comm x.val y.val
  · rw [mul_val, mul_val]; exact mulVal_mulVal_cancel x.val y.val

/-- `SteinerLoop10` is a left C loop. -/
theorem isLeftCLoop : IsLeftCLoop SteinerLoop10 :=
  ((isSteinerLoop_iff_isLeftSteinerLoop_and_isRightSteinerLoop.mp isSteinerLoop).1).1

/-- `SteinerLoop10` has exponent two. -/
theorem hasExponentTwo : HasExponentTwo SteinerLoop10 :=
  ((isSteinerLoop_iff_isLeftSteinerLoop_and_isRightSteinerLoop.mp isSteinerLoop).1).2

/-- `SteinerLoop10` satisfies the automorphic inverse property (AIP). -/
theorem hasAIP : HasAIP SteinerLoop10 := hasExponentTwo.hasAIP

/-- `SteinerLoop10` is non-associative, witnessed by `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
theorem not_mul_assoc : ¬ ∀ x y z : SteinerLoop10, (x * y) * z = x * (y * z) := by
  intro h
  have h0 := congrArg SteinerLoop10.val (h ⟨some (0, 0)⟩ ⟨some (1, 0)⟩ ⟨some (0, 1)⟩)
  simp only [mul_val, mulVal] at h0
  revert h0
  decide

instance instNontrivial : Nontrivial SteinerLoop10 := ⟨⟨1, ⟨some (0, 0)⟩, by decide⟩⟩

/-- `SteinerLoop10` is a right C loop. -/
theorem isRightCLoop : IsRightCLoop SteinerLoop10 :=
  ((isSteinerLoop_iff_isLeftSteinerLoop_and_isRightSteinerLoop.mp isSteinerLoop).2).1

/-- `SteinerLoop10` is a C loop. -/
theorem isCLoop : IsCLoop SteinerLoop10 :=
  isCLoop_iff_isLeftCLoop_and_isRightCLoop.mpr ⟨isLeftCLoop, isRightCLoop⟩

/-- `SteinerLoop10` has nuclear squares. -/
theorem hasNuclearSquares : HasNuclearSquares SteinerLoop10 :=
  isCLoop.hasNuclearSquares

/-- `SteinerLoop10` has squares in two nuclei. -/
theorem hasSquaresInTwoNuclei : HasSquaresInTwoNuclei SteinerLoop10 :=
  hasNuclearSquares.hasSquaresInTwoNuclei

/-- `SteinerLoop10` is a left Steiner loop. -/
theorem isLeftSteinerLoop : IsLeftSteinerLoop SteinerLoop10 :=
  ⟨isLeftCLoop, hasExponentTwo⟩

/-- `SteinerLoop10` is a right Steiner loop. -/
theorem isRightSteinerLoop : IsRightSteinerLoop SteinerLoop10 :=
  ⟨isRightCLoop, hasExponentTwo⟩

/-- `SteinerLoop10` has centralizing endomorphic squaring. -/
theorem hasCentralizingSqEndo : HasCentralizingSqEndo SteinerLoop10 :=
  isLeftCLoop.hasCentralizingSqEndo_of_hasAIP hasAIP

/-- `SteinerLoop10` satisfies the single identity characterizing AIP left C loops. -/
theorem isAIPLeftCIdentity : IsAIPLeftCIdentity SteinerLoop10 :=
  isLeftCLoop_and_hasAIP_iff_isAIPLeftCIdentity.mp ⟨isLeftCLoop, hasAIP⟩

private theorem leftInnerPerm_stepX_val (a : ZMod 3 × ZMod 3) :
    mulVal (mulVal (some (a + (2, 0))) (some (a + (0, 1))))
      (mulVal (some (a + (2, 0))) (mulVal (some (a + (0, 1))) (some a))) =
    some (a + (1, 0)) := by
  revert a; decide

private theorem leftInnerPerm_stepY_val (a : ZMod 3 × ZMod 3) :
    mulVal (mulVal (some (a + (0, 2))) (some (a + (1, 0))))
      (mulVal (some (a + (0, 2))) (mulVal (some (a + (1, 0))) (some a))) =
    some (a + (0, 1)) := by
  revert a; decide

private theorem stepX_mem_of_mem {N : Set SteinerLoop10} (hN : Loop.IsNormalSubloop N)
    {a : ZMod 3 × ZMod 3} (ha : (⟨some a⟩ : SteinerLoop10) ∈ N) :
    (⟨some (a + (1, 0))⟩ : SteinerLoop10) ∈ N := by
  have hmem := hN.leftInnerPerm_mem ⟨some (a + (2, 0))⟩ ⟨some (a + (0, 1))⟩ ha
  have heq : Loop.leftInnerPerm (⟨some (a + (2, 0))⟩ : SteinerLoop10) ⟨some (a + (0, 1))⟩
      ⟨some a⟩ = ⟨some (a + (1, 0))⟩ := by
    apply SteinerLoop10.ext
    rw [Loop.leftInnerPerm_apply]
    exact leftInnerPerm_stepX_val a
  exact heq ▸ hmem

private theorem stepY_mem_of_mem {N : Set SteinerLoop10} (hN : Loop.IsNormalSubloop N)
    {a : ZMod 3 × ZMod 3} (ha : (⟨some a⟩ : SteinerLoop10) ∈ N) :
    (⟨some (a + (0, 1))⟩ : SteinerLoop10) ∈ N := by
  have hmem := hN.leftInnerPerm_mem ⟨some (a + (0, 2))⟩ ⟨some (a + (1, 0))⟩ ha
  have heq : Loop.leftInnerPerm (⟨some (a + (0, 2))⟩ : SteinerLoop10) ⟨some (a + (1, 0))⟩
      ⟨some a⟩ = ⟨some (a + (0, 1))⟩ := by
    apply SteinerLoop10.ext
    rw [Loop.leftInnerPerm_apply]
    exact leftInnerPerm_stepY_val a
  exact heq ▸ hmem

/-- `SteinerLoop10` is a simple loop. -/
theorem isSimpleLoop : IsSimpleLoop SteinerLoop10 := by
  intro N hN
  by_cases h1 : N = {1}
  · exact Or.inl h1
  · right
    have hex : ∃ x ∈ N, x ≠ (1 : SteinerLoop10) := by
      by_contra hno
      push Not at hno
      exact h1 (Set.Subset.antisymm hno (Set.singleton_subset_iff.mpr hN.1.one_mem))
    rcases hex with ⟨⟨_ | a⟩, haN, hne⟩
    · exact False.elim (hne rfl)
    · have hx0 : (⟨some (a + (0, 0))⟩ : SteinerLoop10) ∈ N := by
        simpa only [Prod.mk_zero_zero, add_zero] using haN
      have hx1 : (⟨some (a + (1, 0))⟩ : SteinerLoop10) ∈ N := stepX_mem_of_mem hN haN
      have hx2 : (⟨some (a + (2, 0))⟩ : SteinerLoop10) ∈ N := by
        rw [show a + (2, 0) = (a + (1, 0)) + (1, 0) from by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]; ring]
        exact stepX_mem_of_mem hN hx1
      have hrow : ∀ i : ZMod 3, (⟨some (a + (i, 0))⟩ : SteinerLoop10) ∈ N := by
        intro i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
        rcases hi with rfl | rfl | rfl
        · exact hx0
        · exact hx1
        · exact hx2
      have hall : ∀ i j : ZMod 3, (⟨some (a + (i, j))⟩ : SteinerLoop10) ∈ N := by
        intro i j
        have hy0 : (⟨some (a + (i, 0))⟩ : SteinerLoop10) ∈ N := hrow i
        have hy1 : (⟨some (a + (i, 1))⟩ : SteinerLoop10) ∈ N := by
          rw [show a + (i, 1) = (a + (i, 0)) + (0, 1) from by
            ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]]
          exact stepY_mem_of_mem hN hy0
        have hy2 : (⟨some (a + (i, 2))⟩ : SteinerLoop10) ∈ N := by
          rw [show a + (i, 2) = (a + (i, 1)) + (0, 1) from by
            ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero]; ring]
          exact stepY_mem_of_mem hN hy1
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
        rcases hj with rfl | rfl | rfl
        · exact hy0
        · exact hy1
        · exact hy2
      ext ⟨_ | b⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ hN.1.one_mem⟩
      · refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        have hba : b = a + (b.1 - a.1, b.2 - a.2) := by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel]
        rw [hba]
        exact hall (b.1 - a.1) (b.2 - a.2)

end SteinerLoop10

section ProductWitness

private theorem prod_isLeftCLoop {Q₁ Q₂ : Type*} [Loop Q₁] [Loop Q₂]
    (h₁ : IsLeftCLoop Q₁) (h₂ : IsLeftCLoop Q₂) : IsLeftCLoop (Q₁ × Q₂) :=
  fun x y z ↦ Prod.ext (h₁ x.1 y.1 z.1) (h₂ x.2 y.2 z.2)

private theorem prod_rightInv {Q₁ Q₂ : Type*} [Loop Q₁] [Loop Q₂] (p : Q₁ × Q₂) :
    Loop.rightInv p = (Loop.rightInv p.1, Loop.rightInv p.2) :=
  Prod.ext (Prod.fst_ldiv p 1) (Prod.snd_ldiv p 1)

private theorem prod_hasAIP {Q₁ Q₂ : Type*} [Loop Q₁] [Loop Q₂]
    (h₁ : HasAIP Q₁) (h₂ : HasAIP Q₂) : HasAIP (Q₁ × Q₂) := fun x y ↦ by
  simp only [prod_rightInv, Prod.fst_mul, Prod.snd_mul]
  exact Prod.ext (h₁ x.1 y.1) (h₂ x.2 y.2)

/-- `SteinerLoop10 × Multiplicative (ZMod 3)` is a left C loop. -/
theorem steiner10_prod_zmod3_isLeftCLoop :
    IsLeftCLoop (SteinerLoop10 × Multiplicative (ZMod 3)) :=
  prod_isLeftCLoop SteinerLoop10.isLeftCLoop (fun _ _ _ ↦ by simp only [mul_assoc])

/-- `SteinerLoop10 × Multiplicative (ZMod 3)` satisfies the automorphic inverse property (AIP). -/
theorem steiner10_prod_zmod3_hasAIP :
    HasAIP (SteinerLoop10 × Multiplicative (ZMod 3)) :=
  prod_hasAIP SteinerLoop10.hasAIP
    (fun x y ↦ by simp only [Loop.group_rightInv, mul_inv_rev, mul_comm])

/-- `SteinerLoop10 × Multiplicative (ZMod 3)` is a torsion loop (being finite). -/
theorem steiner10_prod_zmod3_isTorsion :
    IsTorsionLoop (SteinerLoop10 × Multiplicative (ZMod 3)) := by
  have : Finite (Multiplicative (ZMod 3)) := Finite.of_equiv (ZMod 3) Multiplicative.ofAdd
  exact isTorsionLoop_of_finite

/-- `SteinerLoop10 × Multiplicative (ZMod 3)` is non-associative. -/
theorem steiner10_prod_zmod3_not_mul_assoc :
    ¬ ∀ x y z : SteinerLoop10 × Multiplicative (ZMod 3), (x * y) * z = x * (y * z) := by
  intro h
  apply SteinerLoop10.not_mul_assoc
  intro x y z
  exact congrArg Prod.fst (h (x, 1) (y, 1) (z, 1))

/-- `SteinerLoop10 × Multiplicative (ZMod 3)` does not have exponent two. -/
theorem steiner10_prod_zmod3_not_hasExponentTwo :
    ¬ HasExponentTwo (SteinerLoop10 × Multiplicative (ZMod 3)) := by
  intro h
  have h1 := congrArg (fun p : SteinerLoop10 × Multiplicative (ZMod 3) ↦ Multiplicative.toAdd p.2)
    (h (1, Multiplicative.ofAdd (1 : ZMod 3)))
  change (1 : ZMod 3) + 1 = 0 at h1
  revert h1
  decide

/-- The odd-order factor `O` of `SteinerLoop10 × Multiplicative (ZMod 3)` is nontrivial,
witnessed by `(1, Multiplicative.ofAdd 1)` of order `3`. -/
theorem steiner10_prod_zmod3_oddOrder_nontrivial :
    Nontrivial
      (oddOrderSubloop
        (steiner10_prod_zmod3_isLeftCLoop.hasCentralizingSqEndo_of_hasAIP
          steiner10_prod_zmod3_hasAIP).1) := by
  let hcs := (steiner10_prod_zmod3_isLeftCLoop.hasCentralizingSqEndo_of_hasAIP
    steiner10_prod_zmod3_hasAIP).1
  let a : SteinerLoop10 × Multiplicative (ZMod 3) := (1, Multiplicative.ofAdd (1 : ZMod 3))
  have ha_mem : a ∈ oddOrderSubloop hcs := by
    refine (mem_oddOrderSubloop_iff hcs).mpr ⟨3, ⟨1, rfl⟩, ?_⟩
    simp only [loopPow_succ, loopPow_zero, mul_one]
    apply Prod.ext
    · simp only [a, Prod.fst_mul, one_mul, Prod.fst_one]
    · change Multiplicative.ofAdd ((1 : ZMod 3) + (1 + 1)) = Multiplicative.ofAdd 0
      congr 1
  refine ⟨⟨1, ⟨a, ha_mem⟩, ?_⟩⟩
  intro heq
  have h2 := congrArg
    (fun p : oddOrderSubloop hcs ↦
      Multiplicative.toAdd (p : SteinerLoop10 × Multiplicative (ZMod 3)).2)
    heq
  change (0 : ZMod 3) = 1 at h2
  revert h2
  decide

/-- The 2-element factor `E` of `SteinerLoop10 × Multiplicative (ZMod 3)` is non-associative. -/
theorem steiner10_prod_zmod3_twoElement_not_mul_assoc :
    ¬ ∀ x y z : twoElementSubloop
        (steiner10_prod_zmod3_isLeftCLoop.hasCentralizingSqEndo_of_hasAIP
          steiner10_prod_zmod3_hasAIP),
      (x * y) * z = x * (y * z) := by
  let hcse := steiner10_prod_zmod3_isLeftCLoop.hasCentralizingSqEndo_of_hasAIP
    steiner10_prod_zmod3_hasAIP
  have hmem : ∀ x : SteinerLoop10, (x, (1 : Multiplicative (ZMod 3))) ∈ twoElementSubloop hcse :=
    fun x ↦ (mem_twoElementSubloop_iff hcse).mpr ⟨1, by
      simp only [pow_one, loopPow_two]
      exact Prod.ext (SteinerLoop10.hasExponentTwo x) (mul_one 1)⟩
  intro h
  apply SteinerLoop10.not_mul_assoc
  intro x y z
  have hxyz := congrArg
    (fun p : twoElementSubloop hcse ↦ (p : SteinerLoop10 × Multiplicative (ZMod 3)).1)
    (h ⟨(x, 1), hmem x⟩ ⟨(y, 1), hmem y⟩ ⟨(z, 1), hmem z⟩)
  exact hxyz

/-- Concrete nontrivial, non-associative witness jointly satisfying `IsSimpleLoop`,
`HasSquaresInTwoNuclei`, `HasNuclearSquares`, `IsLeftCLoop`, `IsRightCLoop`, `IsCLoop`,
`IsSteinerLoop`, `IsLeftSteinerLoop`, `IsRightSteinerLoop`, `HasCentralizingSqEndo`, and
`IsAIPLeftCIdentity`. -/
theorem steiner10_joint_witness :
    Nontrivial SteinerLoop10 ∧ IsSimpleLoop SteinerLoop10 ∧
      HasSquaresInTwoNuclei SteinerLoop10 ∧ HasNuclearSquares SteinerLoop10 ∧
      IsLeftCLoop SteinerLoop10 ∧ IsRightCLoop SteinerLoop10 ∧ IsCLoop SteinerLoop10 ∧
      IsSteinerLoop SteinerLoop10 ∧ IsLeftSteinerLoop SteinerLoop10 ∧
      IsRightSteinerLoop SteinerLoop10 ∧ HasCentralizingSqEndo SteinerLoop10 ∧
      IsAIPLeftCIdentity SteinerLoop10 ∧
      ¬ ∀ x y z : SteinerLoop10, (x * y) * z = x * (y * z) :=
  ⟨SteinerLoop10.instNontrivial, SteinerLoop10.isSimpleLoop,
    SteinerLoop10.hasSquaresInTwoNuclei, SteinerLoop10.hasNuclearSquares,
    SteinerLoop10.isLeftCLoop, SteinerLoop10.isRightCLoop, SteinerLoop10.isCLoop,
    SteinerLoop10.isSteinerLoop, SteinerLoop10.isLeftSteinerLoop,
    SteinerLoop10.isRightSteinerLoop, SteinerLoop10.hasCentralizingSqEndo,
    SteinerLoop10.isAIPLeftCIdentity, SteinerLoop10.not_mul_assoc⟩

end ProductWitness

end Papers.arxiv_2510_19961
