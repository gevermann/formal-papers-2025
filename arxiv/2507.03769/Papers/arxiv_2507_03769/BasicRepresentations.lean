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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RepresentationTheory.Character
public import Papers.arxiv_2507_03769.CoadjointOrbits
public import Papers.arxiv_2507_03769.PolarizationSetup
public import Papers.arxiv_2507_03769.TwoDiagonalGroup

import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Trace

/-!
# Basic Orbit-Method Representations, Characters, and Irreducibility

Using the finite-field additive character theory, Master Equation representation builder, and
unified polarization `basicPolarizationSubgroup n Fq` from `PolarizationSetup`, this module
constructs all basic representations `basicOrbitRep e Ω` of `TwoDiagonalGroup n Fq`, proves their
independence of orbit representative, computes their explicit closed-form characters in both even
and odd `n`, proves character injectivity across basic orbits, and proves irreducibility via
minimal-support `δ`-function elimination under standard Lean axioms.

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- `BasicCosetSpace`, `basicCosetAlpha`, `basicCosetSection`, `basicRightCosetEquiv`,
  `basicMasterNextCoset`, `basicMasterAlpha`, `basicMasterBeta`, `basicCosetSection_mul_elem`
- `basicPolarizationPairing`, `basicPolarizationChar`, `basicCanonicalDual`, `basicFunctionalRep`,
  `basicOrbitRep`, `basicFunctionalRepEquivMaster`, `basicOrbitRepEquivMaster`,
  `basicOrbitRep_finrank_eq_pow_orbitHalfDim`, `basicOrbitRep_nonempty_equiv_of_mem_orbitCarrier`
- `basicOrbitRep_elem_apply_of_even`, `basicOrbitRep_elem_apply_of_odd`
- `basicOrbitRep_character_of_even`, `basicOrbitRep_character_oddStabilizerAlpha`,
  `basicOrbitRep_character_of_odd`, `basicOrbitRep_character_of_odd_adj`,
  `basicOrbitRep_character_elem_zero`, `basicOrbitRep_character_injective`
- `isIrreducible_basicFunctionalRep`, `isIrreducible_basicOrbitRep`

## Source correspondence

- `twodiagonal5new.tex` (`arXiv:2507.03769v1`):
  - Section 4.2.1, lines 673–1002, equation (5): `basicCosetSection`,
    `basicCosetSection_mul_elem`, `basicOrbitRep`, `basicOrbitRep_elem_apply_of_even`,
    `basicOrbitRep_character_of_even`.
  - Section 4.2.2, lines 1003–1120, equations (6)–(7): `basicOrbitRep_elem_apply_of_odd`,
    `basicOrbitRep_character_oddStabilizerAlpha`, `basicOrbitRep_character_of_odd`,
    `basicOrbitRep_character_of_odd_adj`.
  - Section 4.3, line 1125 & Section 4.3.1, lines 1127–1134:
    `basicOrbitRep_character_injective`, `isIrreducible_basicFunctionalRep`,
    `isIrreducible_basicOrbitRep`.

## Formalization Notes

None in the material formalized in this module. (Minor display-subscript typos in prose on line 967
`β'_{n-2} = β_{n-2} + t_{n-2} α_{n-2}`, line 1106 `t_{n-2}`, line 1111 `y_{n-2}`, and line 1131
`if n is even` for `if n is odd` are immediately used with the intended indices in the surrounding
equations and proofs.)
-/

public section

namespace Papers.arxiv_2507_03769

/-! ### 1. Coset Transversal and Master Equation Coordinates -/

/-- Coordinate model `Fin (n / 2) → K` for `RightCosets (basicPolarizationSubgroup n K)`. -/
abbrev BasicCosetSpace (n : ℕ) (K : Type*) : Type _ := Fin (n / 2) → K

section CosetAndMasterCoordinates
variable {n : ℕ} {K : Type*} [Ring K]

/-- Extends `t : BasicCosetSpace n K` to `Fin n → K` at odd 0-based indices `2r + 1`. -/
def basicCosetAlpha (t : BasicCosetSpace n K) (i : Fin n) : K :=
  if h : Odd i.1 then t ⟨i.1 / 2, by rw [Nat.odd_iff] at h; omega⟩ else 0
@[simp] theorem basicCosetAlpha_zero : basicCosetAlpha (0 : BasicCosetSpace n K) = 0 := by
  ext i; simp [basicCosetAlpha]
theorem basicCosetAlpha_of_even {t : BasicCosetSpace n K} {i : Fin n} (hi : Even i.1) :
    basicCosetAlpha t i = 0 := by simp [basicCosetAlpha, Nat.not_odd_iff_even.mpr hi]
@[simp, grind =] theorem basicCosetAlpha_odd_index (t : BasicCosetSpace n K) (r : Fin (n / 2)) :
    basicCosetAlpha t ⟨2 * r.1 + 1, by omega⟩ = t r := by
  have ho : Odd (2 * r.1 + 1) := ⟨r.1, rfl⟩
  simp only [basicCosetAlpha, ho, ↓reduceDIte]; exact congrArg t (Fin.ext (by dsimp; omega))
theorem basicCosetAlpha_add (t₁ t₂ : BasicCosetSpace n K) :
    basicCosetAlpha (t₁ + t₂) = basicCosetAlpha t₁ + basicCosetAlpha t₂ := by
  ext i; simp only [basicCosetAlpha, Pi.add_apply]; split_ifs <;> simp

/-- Canonical section `s(t) = elem (basicCosetAlpha t) 0` into `TwoDiagonalGroup n K`. -/
noncomputable def basicCosetSection (t : BasicCosetSpace n K) : TwoDiagonalGroup n K :=
  elem (basicCosetAlpha t) 0
/-- Unfolding identity for `basicCosetSection`. -/
theorem basicCosetSection_def (t : BasicCosetSpace n K) :
    basicCosetSection t = elem (basicCosetAlpha t) 0 := by rfl
@[simp] theorem alphaCoord_basicCosetSection (t : BasicCosetSpace n K) :
    alphaCoord (basicCosetSection t) = basicCosetAlpha t := alphaCoord_elem _ _
@[simp] theorem betaCoord_basicCosetSection (t : BasicCosetSpace n K) :
    betaCoord (basicCosetSection t) = 0 := betaCoord_elem _ _
@[simp] theorem basicCosetSection_zero : basicCosetSection (0 : BasicCosetSpace n K) = 1 := by
  simp [basicCosetSection]
/-- `basicCosetSection` is a group homomorphism from `(BasicCosetSpace n K, +)` into `TD_n(K)`. -/
theorem basicCosetSection_add (t₁ t₂ : BasicCosetSpace n K) :
    basicCosetSection (t₁ + t₂) = basicCosetSection t₁ * basicCosetSection t₂ := by
  rw [basicCosetSection_def, basicCosetSection_def, basicCosetSection_def, elem_mul_elem,
    basicCosetAlpha_add]
  refine TwoDiagonalGroup.ext ((alphaCoord_elem _ _).trans (alphaCoord_elem _ _).symm)
    (funext fun j ↦ ?_)
  simp only [betaCoord_elem, Pi.zero_apply, add_zero, zero_add]
  rcases Nat.even_or_odd j.1 with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hev : Even (⟨j.1, by omega⟩ : Fin n).1 := ⟨s, by dsimp; omega⟩
    rw [basicCosetAlpha_of_even hev, zero_mul]
  · have hev : Even (⟨j.1 + 1, by omega⟩ : Fin n).1 := ⟨s + 1, by dsimp; omega⟩
    rw [basicCosetAlpha_of_even hev, mul_zero]
@[simp] theorem basicCosetSection_neg (t : BasicCosetSpace n K) :
    basicCosetSection (-t) = (basicCosetSection t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← basicCosetSection_add, neg_add_cancel, basicCosetSection_zero]

/-- Coordinate projection `TD_n(K) → BasicCosetSpace n K` extracting odd 0-based `α`-coordinates. -/
def basicCosetProj (g : TwoDiagonalGroup n K) : BasicCosetSpace n K :=
  fun r ↦ alphaCoord g ⟨2 * r.1 + 1, by omega⟩
@[simp, grind =] theorem basicCosetProj_apply (g : TwoDiagonalGroup n K) (r : Fin (n / 2)) :
    basicCosetProj g r = alphaCoord g ⟨2 * r.1 + 1, by omega⟩ := by rfl
@[simp] theorem basicCosetProj_basicCosetSection (t : BasicCosetSpace n K) :
    basicCosetProj (basicCosetSection t) = t := by ext r; simp [basicCosetProj]
variable (n K) in
/-- Explicit bijection `RightCosets (basicPolarizationSubgroup n K) ≃ BasicCosetSpace n K`. -/
noncomputable def basicRightCosetEquiv :
    RightCosets (basicPolarizationSubgroup n K) ≃ BasicCosetSpace n K where
  toFun := Quotient.lift basicCosetProj fun x y hxy ↦ funext fun r ↦ by
    have hmem : y * x⁻¹ ∈ basicPolarizationSubgroup n K := QuotientGroup.rightRel_apply.mp hxy
    have h0 := (mem_basicPolarizationSubgroup_iff.mp hmem) ⟨2 * r.1 + 1, by omega⟩ ⟨r.1, rfl⟩
    simp only [alphaCoord_mul, alphaCoord_inv, Pi.add_apply, Pi.neg_apply] at h0
    exact (add_neg_eq_zero.mp h0).symm
  invFun t := Quotient.mk'' (basicCosetSection t)
  left_inv q := by
    induction q using Quotient.inductionOn' with | _ g =>
    apply (mkRightCoset_eq_iff (basicPolarizationSubgroup n K)).mpr
    rw [mem_basicPolarizationSubgroup_iff]
    intro i ⟨r, hr⟩
    have hr' : r < n / 2 := by have := i.2; omega
    have hi : i = ⟨2 * r + 1, by omega⟩ := Fin.ext hr
    simp only [alphaCoord_mul, alphaCoord_inv, alphaCoord_basicCosetSection, Pi.add_apply,
      Pi.neg_apply, hi]
    change alphaCoord g ⟨2 * r + 1, by omega⟩ +
      -basicCosetAlpha (basicCosetProj g) ⟨2 * r + 1, by omega⟩ = 0
    rw [basicCosetAlpha_odd_index (basicCosetProj g) ⟨r, hr'⟩]; simp
  right_inv t := basicCosetProj_basicCosetSection t
@[simp, grind =] theorem basicRightCosetEquiv_mk (g : TwoDiagonalGroup n K) :
    basicRightCosetEquiv n K (Quotient.mk'' g) = basicCosetProj g := by rfl
@[simp, grind =] theorem basicRightCosetEquiv_symm_apply (t : BasicCosetSpace n K) :
    (basicRightCosetEquiv n K).symm t = Quotient.mk'' (basicCosetSection t) := by rfl
theorem mkRightCoset_basicCosetSection_comp (q : RightCosets (basicPolarizationSubgroup n K)) :
    Quotient.mk'' (basicCosetSection (basicRightCosetEquiv n K q)) = q :=
  (basicRightCosetEquiv n K).symm_apply_apply q

/-- Updated coset coordinate `t'_r = t_r + α_{2r+1}` in the basic Master Equation. -/
def basicMasterNextCoset (t : BasicCosetSpace n K) (α : Fin n → K) : BasicCosetSpace n K :=
  fun r ↦ t r + α ⟨2 * r.1 + 1, by omega⟩
@[simp, grind =] theorem basicMasterNextCoset_apply (t : BasicCosetSpace n K) (α : Fin n → K)
    (r : Fin (n / 2)) : basicMasterNextCoset t α r = t r + α ⟨2 * r.1 + 1, by omega⟩ := by rfl
/-- Updated `α'`-coordinate of `h' ∈ H` in the basic Master Equation. -/
def basicMasterAlpha (α : Fin n → K) (i : Fin n) : K :=
  if Odd i.1 then 0 else α i
theorem basicMasterAlpha_even (α : Fin n → K) {i : Fin n} (hi : Even i.1) :
    basicMasterAlpha α i = α i := by simp [basicMasterAlpha, Nat.not_odd_iff_even.mpr hi]
theorem basicMasterAlpha_odd (α : Fin n → K) {i : Fin n} (hi : Odd i.1) :
    basicMasterAlpha α i = 0 := by simp [basicMasterAlpha, hi]
/-- Updated `β'`-coordinate of `h' ∈ H` in the basic Master Equation:
`β'_{2r} = β_{2r} - α_{2r} * (t_r + α_{2r+1})` and `β'_{2r+1} = β_{2r+1} + t_r * α_{2r+2}`. -/
def basicMasterBeta (t : BasicCosetSpace n K) (α : Fin n → K) (β : Fin (n - 1) → K)
    (j : Fin (n - 1)) : K :=
  if Odd j.1 then β j + t ⟨j.1 / 2, by omega⟩ * α ⟨j.1 + 1, by omega⟩
  else β j - α ⟨j.1, by omega⟩ * (t ⟨j.1 / 2, by omega⟩ + α ⟨j.1 + 1, by omega⟩)
/-- Explicit formula for `basicMasterBeta` at odd 0-based indices `2r + 1`. -/
theorem basicMasterBeta_odd_index (t : BasicCosetSpace n K) (α : Fin n → K) (β : Fin (n - 1) → K)
    {r : ℕ} (hr : 2 * r + 1 < n - 1) :
    basicMasterBeta t α β ⟨2 * r + 1, hr⟩ =
      β ⟨2 * r + 1, hr⟩ + t ⟨r, by omega⟩ * α ⟨2 * r + 2, by omega⟩ := by
  have ho : Odd (2 * r + 1) := ⟨r, rfl⟩
  simp only [basicMasterBeta, ho, ↓reduceIte]
  rw [show (⟨(2 * r + 1) / 2, by omega⟩ : Fin (n / 2)) = ⟨r, by omega⟩ from
    Fin.ext (by dsimp; omega)]
/-- Explicit formula for `basicMasterBeta` at even 0-based indices `2r`. -/
theorem basicMasterBeta_even_index (t : BasicCosetSpace n K)
    (α : Fin n → K) (β : Fin (n - 1) → K) {r : ℕ} (hr : 2 * r < n - 1) :
    basicMasterBeta t α β ⟨2 * r, hr⟩ =
      β ⟨2 * r, hr⟩ - α ⟨2 * r, by omega⟩ * basicMasterNextCoset t α ⟨r, by omega⟩ := by
  have hno : ¬ Odd (2 * r) := Nat.not_odd_iff_even.mpr (even_two_mul r)
  simp only [basicMasterBeta, hno, ↓reduceIte, basicMasterNextCoset_apply]
  rw [show (⟨2 * r / 2, by omega⟩ : Fin (n / 2)) = ⟨r, by omega⟩ from
    Fin.ext (by dsimp; omega)]
/-- `elem (basicMasterAlpha α) (basicMasterBeta t α β)` belongs to `basicPolarizationSubgroup`. -/
theorem elem_basicMaster_mem_polarization (t : BasicCosetSpace n K) (α : Fin n → K)
    (β : Fin (n - 1) → K) :
    elem (basicMasterAlpha α) (basicMasterBeta t α β) ∈ basicPolarizationSubgroup n K :=
  mem_basicPolarizationSubgroup_iff.mpr fun i hi ↦ by
    rw [alphaCoord_elem, basicMasterAlpha_odd α hi]
/-- Explicit coordinate Master Equation identity:
`basicCosetSection t * elem α β = elem α' β' * basicCosetSection t'`. -/
theorem basicCosetSection_mul_elem (t : BasicCosetSpace n K) (α : Fin n → K)
    (β : Fin (n - 1) → K) :
    basicCosetSection t * elem α β =
      elem (basicMasterAlpha α) (basicMasterBeta t α β) *
        basicCosetSection (basicMasterNextCoset t α) := by
  rw [basicCosetSection_def, basicCosetSection_def, elem_mul_elem, elem_mul_elem]
  refine TwoDiagonalGroup.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp only [alphaCoord_elem, Pi.add_apply]
    rcases Nat.even_or_odd i.1 with hev | ⟨r, hr⟩
    · rw [basicCosetAlpha_of_even hev, basicMasterAlpha_even α hev, basicCosetAlpha_of_even hev,
        zero_add, add_zero]
    · have hr' : r < n / 2 := by have := i.2; omega
      rw [show i = ⟨2 * r + 1, by omega⟩ from Fin.ext hr,
        basicCosetAlpha_odd_index t ⟨r, hr'⟩, basicMasterAlpha_odd α ⟨r, rfl⟩,
        basicCosetAlpha_odd_index (basicMasterNextCoset t α) ⟨r, hr'⟩, zero_add]; rfl
  · simp only [betaCoord_elem, Pi.zero_apply, zero_add, add_zero]
    rcases Nat.even_or_odd j.1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hrn : 2 * r < n - 1 := by have := j.2; omega
      have hr' : r < n / 2 := by omega
      have hno : ¬ Odd (2 * r) := Nat.not_odd_iff_even.mpr (even_two_mul r)
      have hj0 : (⟨j.1, by omega⟩ : Fin n) = ⟨2 * r, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj1 : (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨2 * r + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hj0, hj1, basicCosetAlpha_of_even (even_two_mul r), zero_mul, add_zero,
        basicMasterAlpha_even α (even_two_mul r),
        basicCosetAlpha_odd_index (basicMasterNextCoset t α) ⟨r, hr'⟩]
      have hmb : basicMasterBeta t α β j =
          β j - α ⟨2 * r, by omega⟩ * basicMasterNextCoset t α ⟨r, hr'⟩ := by
        simp only [basicMasterBeta, show ¬ Odd j.1 from Nat.not_odd_iff_even.mpr ⟨r, by omega⟩,
          ↓reduceIte, basicMasterNextCoset_apply]
        rw [show (⟨j.1 / 2, by omega⟩ : Fin (n / 2)) = ⟨r, hr'⟩ from Fin.ext (by dsimp; omega),
          show (⟨j.1, by omega⟩ : Fin n) = ⟨2 * r, by omega⟩ from Fin.ext (by dsimp; omega),
          show (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨2 * r + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      rw [hmb]; abel
    · have hrn : 2 * r + 1 < n - 1 := by have := j.2; omega
      have hr' : r < n / 2 := by omega
      have hj0 : (⟨j.1, by omega⟩ : Fin n) = ⟨2 * r + 1, by omega⟩ := Fin.ext hr
      have hj1 : (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨2 * r + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hj0, hj1, basicCosetAlpha_odd_index t ⟨r, hr'⟩,
        basicMasterAlpha_odd α ⟨r, rfl⟩, zero_mul, add_zero]
      have hmb : basicMasterBeta t α β j = β j + t ⟨r, hr'⟩ * α ⟨2 * r + 2, by omega⟩ := by
        simp only [basicMasterBeta, show Odd j.1 from ⟨r, hr⟩, ↓reduceIte]
        rw [show (⟨j.1 / 2, by omega⟩ : Fin (n / 2)) = ⟨r, hr'⟩ from Fin.ext (by dsimp; omega),
          show (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨2 * r + 2, by omega⟩ from Fin.ext (by dsimp; omega)]
      rw [hmb]
/-- Bundled cocycle element in `basicPolarizationSubgroup n K` for `(t, g)`. -/
noncomputable def basicMasterCocycle (t : BasicCosetSpace n K) (g : TwoDiagonalGroup n K) :
    basicPolarizationSubgroup n K :=
  ⟨elem (basicMasterAlpha (alphaCoord g)) (basicMasterBeta t (alphaCoord g) (betaCoord g)),
    elem_basicMaster_mem_polarization t (alphaCoord g) (betaCoord g)⟩
theorem basicCosetSection_mul (t : BasicCosetSpace n K) (g : TwoDiagonalGroup n K) :
    basicCosetSection t * g =
      (basicMasterCocycle t g : TwoDiagonalGroup n K) *
        basicCosetSection (basicMasterNextCoset t (alphaCoord g)) := by
  conv_lhs => rw [← elem_alphaCoord_betaCoord g]
  exact basicCosetSection_mul_elem t (alphaCoord g) (betaCoord g)

end CosetAndMasterCoordinates

/-! ### 2. Polarization Characters, `basicOrbitRep`, Dimension, and Orbit Independence -/

section BasicPolarizationCharAndRep
variable {n : ℕ}

/-- Additive trace pairing `(h : basicPolarizationSubgroup n K) ↦ F (lieElem α(h) β(h))`. -/
def basicPolarizationPairing {K : Type*} [CommRing K] (F : TwoDiagonalDual n K)
    (h : basicPolarizationSubgroup n K) : K :=
  F (lieElem (alphaCoord h.1) (betaCoord h.1))
@[simp] theorem basicPolarizationPairing_one {K : Type*} [CommRing K] (F : TwoDiagonalDual n K) :
    basicPolarizationPairing F 1 = 0 := by simp [basicPolarizationPairing]
theorem basicPolarizationPairing_mul {K : Type*} [CommRing K] (F : TwoDiagonalDual n K)
    (h₁ h₂ : basicPolarizationSubgroup n K) :
    basicPolarizationPairing F (h₁ * h₂) =
      basicPolarizationPairing F h₁ + basicPolarizationPairing F h₂ := by
  have hb : betaCoord (h₁.1 * h₂.1) = betaCoord h₁.1 + betaCoord h₂.1 :=
    funext (betaCoord_mul_of_mem_basicPolarizationSubgroup h₁.2 h₂.2)
  simp only [basicPolarizationPairing, Subgroup.coe_mul, alphaCoord_mul, hb, lieElem_add, map_add]
/-- On `dualElem x y` and `elem α β ∈ H`, `basicPolarizationPairing` equals the matrix trace
`\mathrm{tr}(lowerTwoDiagMatrix x y · twoDiagUnitriangularMatrix α β)`. -/
theorem basicPolarizationPairing_dualElem {K : Type*} [CommRing K] (x α : Fin n → K)
    (y β : Fin (n - 1) → K) (h : elem α β ∈ basicPolarizationSubgroup n K) :
    basicPolarizationPairing (dualElem x y) ⟨elem α β, h⟩ =
      (∑ i : Fin n, x i * α i) + ∑ j : Fin (n - 1), y j * β j := by
  simp [basicPolarizationPairing]
/-- Multiplicative linear character `ρ_F : basicPolarizationSubgroup n Fq →* ℂˣ` defined by
`h ↦ e(\mathrm{tr}(F h))`. -/
noncomputable def basicPolarizationChar {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (F : TwoDiagonalDual n Fq) : basicPolarizationSubgroup n Fq →* ℂˣ where
  toFun h := Units.mk0 (e (basicPolarizationPairing F h)) (addChar_apply_ne_zero e _)
  map_one' := Units.ext (by simp)
  map_mul' h₁ h₂ := Units.ext (by simp [basicPolarizationPairing_mul, AddChar.map_add_eq_mul])
@[simp, grind =] theorem coe_basicPolarizationChar_apply {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (F : TwoDiagonalDual n Fq) (h : basicPolarizationSubgroup n Fq) :
    (basicPolarizationChar e F h : ℂ) = e (basicPolarizationPairing F h) := by rfl

/-- Canonical representative `F ∈ Ω` of `Ω : CoadjointOrbit n K` used to build `basicOrbitRep`. -/
noncomputable def basicCanonicalDual {K : Type*} [Field K] (Ω : CoadjointOrbit n K) :
    TwoDiagonalDual n K :=
  if h : Odd n then basicOddRepElem (orbitYCoord Ω) (orbitOddBasicInvariant h Ω)
  else dualElem 0 (orbitYCoord Ω)
/-- Unfolding identity for `basicCanonicalDual`. -/
theorem basicCanonicalDual_def {K : Type*} [Field K] (Ω : CoadjointOrbit n K) :
    basicCanonicalDual Ω = if h : Odd n then
      basicOddRepElem (orbitYCoord Ω) (orbitOddBasicInvariant h Ω)
    else dualElem 0 (orbitYCoord Ω) := by rfl
theorem basicCanonicalDual_of_even {K : Type*} [Field K] (hn : Even n) (Ω : CoadjointOrbit n K) :
    basicCanonicalDual Ω = dualElem 0 (orbitYCoord Ω) := by
  simp [basicCanonicalDual, Nat.not_odd_iff_even.mpr hn]
theorem basicCanonicalDual_of_odd {K : Type*} [Field K] (hn : Odd n) (Ω : CoadjointOrbit n K) :
    basicCanonicalDual Ω = basicOddRepElem (orbitYCoord Ω) (orbitOddBasicInvariant hn Ω) := by
  simp [basicCanonicalDual, hn]
@[simp, grind =] theorem yCoord_basicCanonicalDual {K : Type*} [Field K] (Ω : CoadjointOrbit n K) :
    yCoord (basicCanonicalDual Ω) = orbitYCoord Ω := by
  unfold basicCanonicalDual; split_ifs <;> simp
/-- Whenever `Ω` is a basic coadjoint orbit, `mkCoadjointOrbit (basicCanonicalDual Ω) = Ω`. -/
theorem mkCoadjointOrbit_basicCanonicalDual {K : Type*} [Field K] {Ω : CoadjointOrbit n K}
    (hΩ : IsBasicCoadjointOrbit Ω) : mkCoadjointOrbit (basicCanonicalDual Ω) = Ω := by
  have hy : ∀ j : Fin (n - 1), orbitYCoord Ω j ≠ 0 := (isBasicCoadjointOrbit_iff Ω).mp hΩ
  rcases Nat.even_or_odd n with hev | hodd
  · rw [basicCanonicalDual_of_even hev, ← basicEvenOrbit_def]
    exact ((eq_basicEvenOrbit_iff hev hy Ω).mpr rfl).symm
  · rw [basicCanonicalDual_of_odd hodd]
    rcases mkCoadjointOrbit_surjective n K Ω with ⟨F, rfl⟩
    rw [orbitYCoord_mkCoadjointOrbit] at hy ⊢
    rw [orbitOddBasicInvariant_mkCoadjointOrbit, ← dualElem_xCoord_yCoord (basicOddRepElem _ _),
      yCoord_basicOddRepElem]
    conv_rhs => rw [← dualElem_xCoord_yCoord F]
    rw [mkCoadjointOrbit_dualElem_eq_iff_of_odd hodd hy, oddBasicInvariant_basicOddRepElem hodd hy]
/-- Whenever `Ω` is a basic coadjoint orbit, `basicCanonicalDual Ω ∈ orbitCarrier Ω`. -/
theorem basicCanonicalDual_mem_orbitCarrier {K : Type*} [Field K] {Ω : CoadjointOrbit n K}
    (hΩ : IsBasicCoadjointOrbit Ω) : basicCanonicalDual Ω ∈ orbitCarrier Ω :=
  mem_orbitCarrier_iff.mpr (mkCoadjointOrbit_basicCanonicalDual hΩ)

/-- Orbit-method representation on `BasicCosetSpace n Fq → ℂ` attached to
`F : TwoDiagonalDual n Fq`. -/
noncomputable def basicFunctionalRep {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (F : TwoDiagonalDual n Fq) :
    Representation ℂ (TwoDiagonalGroup n Fq) (BasicCosetSpace n Fq → ℂ) where
  toFun g :=
    { toFun := fun f t ↦
        (basicPolarizationChar e F (basicMasterCocycle t g) : ℂ) *
          f (basicMasterNextCoset t (alphaCoord g))
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  map_one' := LinearMap.ext fun f ↦ funext fun t ↦ by
    have h1 : basicMasterCocycle t (1 : TwoDiagonalGroup n Fq) = 1 := Subtype.ext <| by
      refine TwoDiagonalGroup.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
      · simp [basicMasterCocycle, basicMasterAlpha]
      · simp [basicMasterCocycle, basicMasterBeta]
    have ht : basicMasterNextCoset t (alphaCoord (1 : TwoDiagonalGroup n Fq)) = t := by
      ext r; simp [basicMasterNextCoset]
    change (basicPolarizationChar e F (basicMasterCocycle t 1) : ℂ) *
      f (basicMasterNextCoset t (alphaCoord 1)) = f t
    rw [h1, ht, map_one, Units.val_one, one_mul]
  map_mul' g₁ g₂ := LinearMap.ext fun f ↦ funext fun t ↦ by
    let t₁ := basicMasterNextCoset t (alphaCoord g₁)
    let t₂ := basicMasterNextCoset t₁ (alphaCoord g₂)
    have hnext : basicMasterNextCoset t (alphaCoord (g₁ * g₂)) = t₂ := by
      ext r; simp [t₂, t₁, basicMasterNextCoset, add_assoc]
    have hprod : basicCosetSection t * (g₁ * g₂) =
        ((basicMasterCocycle t g₁ * basicMasterCocycle t₁ g₂ :
            basicPolarizationSubgroup n Fq) : TwoDiagonalGroup n Fq) *
          basicCosetSection t₂ := by
      rw [← mul_assoc, basicCosetSection_mul t g₁, mul_assoc, basicCosetSection_mul t₁ g₂,
        Subgroup.coe_mul, mul_assoc]
    have hstd := basicCosetSection_mul t (g₁ * g₂)
    rw [hnext] at hstd
    have hcoc : basicMasterCocycle t (g₁ * g₂) =
        basicMasterCocycle t g₁ * basicMasterCocycle t₁ g₂ :=
      Subtype.ext (mul_right_cancel (hstd.symm.trans hprod))
    change (basicPolarizationChar e F (basicMasterCocycle t (g₁ * g₂)) : ℂ) *
        f (basicMasterNextCoset t (alphaCoord (g₁ * g₂))) =
      (basicPolarizationChar e F (basicMasterCocycle t g₁) : ℂ) *
        ((basicPolarizationChar e F (basicMasterCocycle t₁ g₂) : ℂ) * f t₂)
    rw [hcoc, hnext, map_mul, Units.val_mul, mul_assoc]
@[simp, grind =] theorem basicFunctionalRep_apply {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (F : TwoDiagonalDual n Fq) (g : TwoDiagonalGroup n Fq) (f : BasicCosetSpace n Fq → ℂ)
    (t : BasicCosetSpace n Fq) :
    basicFunctionalRep e F g f t =
      e (basicPolarizationPairing F (basicMasterCocycle t g)) *
        f (basicMasterNextCoset t (alphaCoord g)) := by rfl

/-- Basic orbit representation `π_Ω` of `TwoDiagonalGroup n Fq` on `BasicCosetSpace n Fq → ℂ`. -/
noncomputable def basicOrbitRep {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) :
    Representation ℂ (TwoDiagonalGroup n Fq) (BasicCosetSpace n Fq → ℂ) :=
  basicFunctionalRep e (basicCanonicalDual Ω)
/-- Unfolding identity for `basicOrbitRep`. -/
theorem basicOrbitRep_def {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ) (Ω : CoadjointOrbit n Fq) :
    basicOrbitRep e Ω = basicFunctionalRep e (basicCanonicalDual Ω) := by rfl
@[simp, grind =] theorem basicOrbitRep_apply {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) (g : TwoDiagonalGroup n Fq) (f : BasicCosetSpace n Fq → ℂ)
    (t : BasicCosetSpace n Fq) :
    basicOrbitRep e Ω g f t =
      e (basicPolarizationPairing (basicCanonicalDual Ω) (basicMasterCocycle t g)) *
        f (basicMasterNextCoset t (alphaCoord g)) := by rfl
/-- Explicit pointwise formula for `basicOrbitRep e Ω (elem α β)` when `Even n`. -/
theorem basicOrbitRep_elem_apply_of_even {Fq : Type*} [Field Fq] (hn : Even n) (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) (α : Fin n → Fq) (β : Fin (n - 1) → Fq)
    (f : BasicCosetSpace n Fq → ℂ) (t : BasicCosetSpace n Fq) :
    basicOrbitRep e Ω (elem α β) f t =
      e (∑ j : Fin (n - 1), orbitYCoord Ω j * basicMasterBeta t α β j) *
        f (basicMasterNextCoset t α) := by
  rw [basicOrbitRep_apply, basicCanonicalDual_of_even hn]
  have hcoc : basicMasterCocycle t (elem α β) =
      ⟨elem (basicMasterAlpha α) (basicMasterBeta t α β),
        elem_basicMaster_mem_polarization t α β⟩ := by ext1; simp [basicMasterCocycle]
  rw [hcoc, basicPolarizationPairing_dualElem]; simp
/-- Explicit pointwise formula for `basicOrbitRep e Ω (elem α β)` when `Odd n`. -/
theorem basicOrbitRep_elem_apply_of_odd {Fq : Type*} [Field Fq] (hn : Odd n) (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) (α : Fin n → Fq) (β : Fin (n - 1) → Fq)
    (f : BasicCosetSpace n Fq → ℂ) (t : BasicCosetSpace n Fq) :
    basicOrbitRep e Ω (elem α β) f t =
      e (xCoord (basicCanonicalDual Ω) ⟨0, hn.pos⟩ * α ⟨0, hn.pos⟩ +
          ∑ j : Fin (n - 1), orbitYCoord Ω j * basicMasterBeta t α β j) *
        f (basicMasterNextCoset t α) := by
  rw [basicOrbitRep_apply]
  have hcoc : basicMasterCocycle t (elem α β) =
      ⟨elem (basicMasterAlpha α) (basicMasterBeta t α β),
        elem_basicMaster_mem_polarization t α β⟩ := by ext1; simp [basicMasterCocycle]
  rw [hcoc, ← dualElem_xCoord_yCoord (basicCanonicalDual Ω), basicPolarizationPairing_dualElem,
    yCoord_basicCanonicalDual]
  congr 2
  · congr 1
    rw [Finset.sum_eq_single ⟨0, hn.pos⟩]
    · simp only [xCoord_dualElem]
      rw [basicMasterAlpha_even α ⟨0, rfl⟩]
    · intro i _ hi
      simp only [basicCanonicalDual_of_odd hn,
        xCoord_basicOddRepElem_ne_zero (fun he ↦ hi (Fin.ext he)), zero_mul]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · simp

/-- Canonical equivalence between `basicFunctionalRep e F` and `masterEquationRep`. -/
noncomputable def basicFunctionalRepEquivMaster {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (F : TwoDiagonalDual n Fq) :
    (basicFunctionalRep e F).Equiv
      (masterEquationRep (basicPolarizationSubgroup n Fq) (basicPolarizationChar e F)
        (basicCosetSection ∘ basicRightCosetEquiv n Fq)
        mkRightCoset_basicCosetSection_comp) := by
  let eqv := basicRightCosetEquiv n Fq
  refine Representation.Equiv.mk
    { toFun := fun f q ↦ f (eqv q)
      invFun := fun φ t ↦ φ (eqv.symm t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun t ↦ congrArg f (eqv.apply_symm_apply t)
      right_inv := fun φ ↦ funext fun q ↦ congrArg φ (eqv.symm_apply_apply q) }
    fun g ↦ LinearMap.ext fun f ↦ funext fun q ↦ ?_
  let t := eqv q
  let t' := basicMasterNextCoset t (alphaCoord g)
  have hmaster : (basicCosetSection ∘ eqv) q * g =
      (basicMasterCocycle t g : TwoDiagonalGroup n Fq) *
        (basicCosetSection ∘ eqv) (eqv.symm t') := by
    dsimp only [Function.comp_apply, t]; rw [eqv.apply_symm_apply]; exact basicCosetSection_mul t g
  have hrhs := masterEquationRep_apply_of_eq (basicPolarizationSubgroup n Fq)
    (basicPolarizationChar e F) mkRightCoset_basicCosetSection_comp hmaster (fun q' ↦ f (eqv q'))
  change e (basicPolarizationPairing F (basicMasterCocycle t g)) * f t' =
    (masterEquationRep (basicPolarizationSubgroup n Fq) (basicPolarizationChar e F)
      (basicCosetSection ∘ eqv) mkRightCoset_basicCosetSection_comp g (fun q' ↦ f (eqv q'))) q
  exact (hrhs.trans (by rw [eqv.apply_symm_apply, coe_basicPolarizationChar_apply])).symm
/-- Canonical equivalence between `basicOrbitRep e Ω` and `masterEquationRep`. -/
noncomputable def basicOrbitRepEquivMaster {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (Ω : CoadjointOrbit n Fq) :
    (basicOrbitRep e Ω).Equiv
      (masterEquationRep (basicPolarizationSubgroup n Fq)
        (basicPolarizationChar e (basicCanonicalDual Ω))
        (basicCosetSection ∘ basicRightCosetEquiv n Fq)
        mkRightCoset_basicCosetSection_comp) :=
  basicFunctionalRepEquivMaster e (basicCanonicalDual Ω)

/-- Complex vector-space dimension of `BasicCosetSpace n Fq → ℂ` is `|Fq| ^ (n / 2)`. -/
theorem finrank_basicCosetSpace (n : ℕ) (Fq : Type*) [Fintype Fq] :
    Module.finrank ℂ (BasicCosetSpace n Fq → ℂ) = Fintype.card Fq ^ (n / 2) := by
  rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin]
/-- For every basic coadjoint orbit `Ω`, the dimension of `basicOrbitRep e Ω` equals
`|Fq| ^ orbitHalfDim (orbitComposition Ω)`. -/
theorem basicOrbitRep_finrank_eq_pow_orbitHalfDim {Fq : Type*} [Field Fq] [Fintype Fq]
    {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω) :
    Module.finrank ℂ (BasicCosetSpace n Fq → ℂ) =
      Fintype.card Fq ^ orbitHalfDim (orbitComposition Ω) := by
  rw [finrank_basicCosetSpace]; congr 1
  have hdim := coadjointOrbitDim_eq_two_mul_orbitHalfDim Ω
  rcases Nat.even_or_odd n with hev | hodd
  · rw [coadjointOrbitDim_of_isBasic_of_even hev hΩ] at hdim; omega
  · rw [coadjointOrbitDim_of_isBasic_of_odd hodd hΩ] at hdim
    rcases hodd with ⟨d, rfl⟩; omega

private theorem conj_inv_mem_polarization {Fq : Type*} [Field Fq] (g₀ : TwoDiagonalGroup n Fq)
    (h : basicPolarizationSubgroup n Fq) :
    g₀⁻¹ * h.1 * g₀ ∈ basicPolarizationSubgroup n Fq := by
  have hn := (instNormalBasicPolarizationSubgroup n Fq).conj_mem h.1 h.2 g₀⁻¹
  simpa [mul_assoc] using hn
private theorem basicPolarizationPairing_coadjointRep_conj {Fq : Type*} [Field Fq]
    (g₀ : TwoDiagonalGroup n Fq) (F : TwoDiagonalDual n Fq)
    (h : basicPolarizationSubgroup n Fq) :
    basicPolarizationPairing (coadjointRep n Fq g₀ F) h =
      basicPolarizationPairing F ⟨g₀⁻¹ * h.1 * g₀, conj_inv_mem_polarization g₀ h⟩ := by
  let hval := h.1
  have h1 : basicPolarizationPairing (coadjointRep n Fq g₀ F) h =
      F (adjointRep n Fq g₀⁻¹ (lieElem (alphaCoord hval) (betaCoord hval))) := by
    simp [basicPolarizationPairing, coadjointRep_apply]; rfl
  have h2 : basicPolarizationPairing F ⟨g₀⁻¹ * h.1 * g₀, conj_inv_mem_polarization g₀ h⟩ =
      F (lieElem (alphaCoord (g₀⁻¹ * hval * g₀)) (betaCoord (g₀⁻¹ * hval * g₀))) := rfl
  rw [h1, h2]; congr 1
  have hconj : g₀⁻¹ * hval * g₀ =
      (elem (alphaCoord g₀) (betaCoord g₀))⁻¹ * elem (alphaCoord hval) (betaCoord hval) *
        elem (alphaCoord g₀) (betaCoord g₀) := by
    rw [elem_alphaCoord_betaCoord g₀, elem_alphaCoord_betaCoord hval]
  rw [hconj, elem_conj_elem, ← elem_alphaCoord_betaCoord g₀, elem_inv, adjointRep_elem_lieElem]
  refine TwoDiagonalLieAlgebra.ext (by simp) (funext fun j ↦ ?_)
  simp only [bCoord_lieElem, betaCoord_elem, alphaCoord_elem, Pi.neg_apply, neg_mul]; ring
/-- Acting on `F` by `h₀ ∈ basicPolarizationSubgroup n Fq` leaves `basicFunctionalRep` unchanged. -/
theorem basicFunctionalRep_coadjointRep_of_mem_polarization {Fq : Type*} [Field Fq]
    (e : AddChar Fq ℂ) (F : TwoDiagonalDual n Fq) {h₀ : TwoDiagonalGroup n Fq}
    (hh₀ : h₀ ∈ basicPolarizationSubgroup n Fq) :
    basicFunctionalRep e (coadjointRep n Fq h₀ F) = basicFunctionalRep e F := by
  ext g f t
  simp only [basicFunctionalRep_apply, basicPolarizationPairing_coadjointRep_conj]
  congr 3; apply Subtype.ext
  let h₀' : basicPolarizationSubgroup n Fq := ⟨h₀, hh₀⟩
  let hc := basicMasterCocycle t g
  have hcomm : h₀'⁻¹ * hc * h₀' = hc := by
    have hm : h₀'⁻¹ * hc = hc * h₀'⁻¹ := IsMulCommutative.is_comm.comm h₀'⁻¹ hc
    calc (h₀'⁻¹ * hc) * h₀' = (hc * h₀'⁻¹) * h₀' := by rw [hm]
      _ = hc := inv_mul_cancel_right hc h₀'
  exact congrArg Subtype.val hcomm
private noncomputable def basicFunctionalRepSectionShiftEquiv {Fq : Type*} [Field Fq]
    (e : AddChar Fq ℂ) (F : TwoDiagonalDual n Fq) (τ : BasicCosetSpace n Fq) :
    (basicFunctionalRep e F).Equiv
      (basicFunctionalRep e (coadjointRep n Fq (basicCosetSection τ) F)) := by
  refine Representation.Equiv.mk
    { toFun := fun f t ↦ f (t - τ)
      invFun := fun f t ↦ f (t + τ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun t ↦ congrArg f (add_sub_cancel_right t τ)
      right_inv := fun f ↦ funext fun t ↦ congrArg f (sub_add_cancel t τ) }
    fun g ↦ LinearMap.ext fun f ↦ funext fun t ↦ ?_
  let u := t - τ
  have hu : u + τ = t := sub_add_cancel t τ
  change e (basicPolarizationPairing F (basicMasterCocycle u g)) *
      f (basicMasterNextCoset u (alphaCoord g)) =
    e (basicPolarizationPairing (coadjointRep n Fq (basicCosetSection τ) F)
        (basicMasterCocycle t g)) *
      f (basicMasterNextCoset t (alphaCoord g) - τ)
  have hnext : basicMasterNextCoset t (alphaCoord g) - τ =
      basicMasterNextCoset u (alphaCoord g) := by ext r; dsimp [basicMasterNextCoset, u]; ring
  rw [hnext, basicPolarizationPairing_coadjointRep_conj]
  congr 2; congr 1; apply Subtype.ext
  change (basicMasterCocycle u g : TwoDiagonalGroup n Fq) =
    (basicCosetSection τ)⁻¹ * (basicMasterCocycle t g : TwoDiagonalGroup n Fq) * basicCosetSection τ
  have hm_u := basicCosetSection_mul u g
  have hm_t := basicCosetSection_mul t g
  have hsec_t : basicCosetSection t = basicCosetSection τ * basicCosetSection u := by
    rw [← hu, add_comm, basicCosetSection_add]
  have hsec_t' : basicCosetSection (basicMasterNextCoset t (alphaCoord g)) =
      basicCosetSection τ * basicCosetSection (basicMasterNextCoset u (alphaCoord g)) := by
    have heq : basicMasterNextCoset t (alphaCoord g) =
        τ + basicMasterNextCoset u (alphaCoord g) := by
      ext r; dsimp [basicMasterNextCoset, u]; ring
    rw [heq, basicCosetSection_add]
  have hconj : basicCosetSection τ * (basicCosetSection u * g) =
      (basicMasterCocycle t g : TwoDiagonalGroup n Fq) *
        (basicCosetSection τ * basicCosetSection (basicMasterNextCoset u (alphaCoord g))) := by
    rw [← mul_assoc, ← hsec_t, hm_t, hsec_t']
  rw [hm_u] at hconj
  have hcancel : basicCosetSection τ * (basicMasterCocycle u g : TwoDiagonalGroup n Fq) =
      (basicMasterCocycle t g : TwoDiagonalGroup n Fq) * basicCosetSection τ :=
    mul_right_cancel (by simpa only [mul_assoc] using hconj)
  symm
  calc (basicCosetSection τ)⁻¹ * (basicMasterCocycle t g : TwoDiagonalGroup n Fq) *
        basicCosetSection τ
      = (basicCosetSection τ)⁻¹ *
          ((basicMasterCocycle t g : TwoDiagonalGroup n Fq) * basicCosetSection τ) := by
            rw [mul_assoc]
    _ = (basicCosetSection τ)⁻¹ *
          (basicCosetSection τ * (basicMasterCocycle u g : TwoDiagonalGroup n Fq)) := by
            rw [← hcancel]
    _ = (basicMasterCocycle u g : TwoDiagonalGroup n Fq) := inv_mul_cancel_left _ _
/-- Any two functionals `F₁, F₂` in the same coadjoint orbit induce equivalent representations
`basicFunctionalRep e F₁` and `basicFunctionalRep e F₂`. -/
theorem basicFunctionalRep_nonempty_equiv_of_mkCoadjointOrbit_eq {Fq : Type*} [Field Fq]
    (e : AddChar Fq ℂ) {F₁ F₂ : TwoDiagonalDual n Fq}
    (h : mkCoadjointOrbit F₁ = mkCoadjointOrbit F₂) :
    Nonempty ((basicFunctionalRep e F₁).Equiv (basicFunctionalRep e F₂)) := by
  rcases mkCoadjointOrbit_eq_iff.mp h with ⟨g, rfl⟩
  let q := (Quotient.mk'' g⁻¹ : RightCosets (basicPolarizationSubgroup n Fq))
  let τ := -basicRightCosetEquiv n Fq q
  have hmem : g⁻¹ * (basicCosetSection (-τ))⁻¹ ∈ basicPolarizationSubgroup n Fq := by
    have hs := mul_section_inv_mem (basicPolarizationSubgroup n Fq)
      mkRightCoset_basicCosetSection_comp g⁻¹
    simpa [q, τ] using hs
  let h₀ : TwoDiagonalGroup n Fq := (g⁻¹ * (basicCosetSection (-τ))⁻¹)⁻¹
  have hh₀ : h₀ ∈ basicPolarizationSubgroup n Fq :=
    (basicPolarizationSubgroup n Fq).inv_mem hmem
  have hg_eq : g = basicCosetSection τ * h₀ := by
    have hinv : h₀ = basicCosetSection (-τ) * g := by
      dsimp only [h₀]
      rw [_root_.mul_inv_rev, inv_inv, inv_inv]
    rw [hinv, basicCosetSection_neg τ, mul_inv_cancel_left]
  have hstep : coadjointRep n Fq g F₁ =
      coadjointRep n Fq (basicCosetSection τ) (coadjointRep n Fq h₀ F₁) := by
    rw [hg_eq, map_mul]; rfl
  rw [hstep]
  have heq := basicFunctionalRep_coadjointRep_of_mem_polarization e F₁ hh₀
  have hshift := basicFunctionalRepSectionShiftEquiv e (coadjointRep n Fq h₀ F₁) τ
  rw [heq] at hshift
  exact ⟨hshift⟩
/-- Independence of orbit representative: for any basic coadjoint orbit `Ω` and any representative
`F ∈ orbitCarrier Ω`, `basicOrbitRep e Ω` is equivalent to `basicFunctionalRep e F`. -/
theorem basicOrbitRep_nonempty_equiv_of_mem_orbitCarrier {Fq : Type*} [Field Fq]
    (e : AddChar Fq ℂ) {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω)
    {F : TwoDiagonalDual n Fq} (hF : F ∈ orbitCarrier Ω) :
    Nonempty ((basicOrbitRep e Ω).Equiv (basicFunctionalRep e F)) :=
  basicFunctionalRep_nonempty_equiv_of_mkCoadjointOrbit_eq e
    ((mkCoadjointOrbit_basicCanonicalDual hΩ).trans (mem_orbitCarrier_iff.mp hF).symm)

end BasicPolarizationCharAndRep

/-! ### 3. Explicit Character Formulas and Injectivity on Basic Orbits -/

section CharacterFormulas

private theorem trace_weightedShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) (σ : ι → ι) :
    LinearMap.trace ℂ (ι → ℂ)
      { toFun := fun f t ↦ w t * f (σ t)
        map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] } =
      ∑ t : ι, if σ t = t then w t else 0 := by
  let L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun f t ↦ w t * f (σ t)
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  change LinearMap.trace ℂ (ι → ℂ) L = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι) L, Matrix.trace]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change w t * (Pi.single t (1 : ℂ) : ι → ℂ) (σ t) = if σ t = t then w t else 0
  rw [Pi.single_apply]
  split_ifs with h
  · rw [mul_one]
  · rw [mul_zero]

/-- Key identity expanding `∑_j y_j * β'_j` when `α` vanishes on odd 0-based indices:
`(∑_j y_j * β'_j) = (∑_j y_j * β_j) - ∑_r t_r * coadjointXShift α y ⟨2r + 1, _⟩`. -/
private theorem sum_y_mul_basicMasterBeta_of_odd_zero {n : ℕ} {K : Type*} [CommRing K]
    (t : BasicCosetSpace n K) {α : Fin n → K} (hα : ∀ i : Fin n, Odd i.1 → α i = 0)
    (β y : Fin (n - 1) → K) :
    (∑ j : Fin (n - 1), y j * basicMasterBeta t α β j) =
      (∑ j : Fin (n - 1), y j * β j) -
        ∑ r : Fin (n / 2), t r * coadjointXShift α y ⟨2 * r.1 + 1, by omega⟩ := by
  have hdiff : ∀ j : Fin (n - 1),
      y j * basicMasterBeta t α β j - y j * β j =
        if Odd j.1 then y j * (t ⟨j.1 / 2, by omega⟩ * α ⟨j.1 + 1, by omega⟩)
        else -(y j * (t ⟨j.1 / 2, by omega⟩ * α ⟨j.1, by omega⟩)) := fun j ↦ by
    rcases Nat.even_or_odd j.1 with ⟨s, hs⟩ | hodd
    · have hno : ¬ Odd j.1 := Nat.not_odd_iff_even.mpr ⟨s, by omega⟩
      have ho1 : Odd (⟨j.1 + 1, by omega⟩ : Fin n).1 := ⟨s, by dsimp; omega⟩
      simp only [basicMasterBeta, hno, ↓reduceIte, hα ⟨j.1 + 1, by omega⟩ ho1, add_zero]; ring
    · simp only [basicMasterBeta, hodd, ↓reduceIte]; ring
  suffices hgoal : (∑ j : Fin (n - 1), (y j * basicMasterBeta t α β j - y j * β j)) =
      -(∑ r : Fin (n / 2), t r * coadjointXShift α y ⟨2 * r.1 + 1, by omega⟩) by
    rw [Finset.sum_sub_distrib] at hgoal; linear_combination hgoal
  simp_rw [hdiff]
  have hsplit : (∑ j : Fin (n - 1),
      if Odd j.1 then y j * (t ⟨j.1 / 2, by omega⟩ * α ⟨j.1 + 1, by omega⟩)
      else -(y j * (t ⟨j.1 / 2, by omega⟩ * α ⟨j.1, by omega⟩))) =
      (∑ r : Fin (n / 2),
        if h : 2 * r.1 + 1 < n - 1 then
          y ⟨2 * r.1 + 1, h⟩ * (t r * α ⟨2 * r.1 + 2, by omega⟩) else 0) -
      (∑ r : Fin (n / 2), y ⟨2 * r.1, by have := r.2; omega⟩ *
        (t r * α ⟨2 * r.1, by have := r.2; omega⟩)) := by
    classical
    rw [Finset.sum_ite]
    have hodd_sum' : (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ Odd j.1),
        y j * (t ⟨j.1 / 2, by omega⟩ * α ⟨j.1 + 1, by omega⟩)) =
        ∑ r : Fin (n / 2),
          if h : 2 * r.1 + 1 < n - 1 then
            y ⟨2 * r.1 + 1, h⟩ * (t r * α ⟨2 * r.1 + 2, by omega⟩) else 0 := by
      let f : Fin (n / 2) → K := fun r ↦
        if h : 2 * r.1 + 1 < n - 1 then
          y ⟨2 * r.1 + 1, h⟩ * (t r * α ⟨2 * r.1 + 2, by omega⟩) else 0
      change _ = ∑ r : Fin (n / 2), f r
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : Fin (n / 2) ↦ 2 * r.1 + 1 < n - 1) f]
      have h0 : (∑ r ∈ Finset.univ.filter (fun r : Fin (n / 2) ↦ ¬ (2 * r.1 + 1 < n - 1)),
          f r) = 0 := Finset.sum_eq_zero fun r hr ↦ by
        simp [f, (Finset.mem_filter.mp hr).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1 / 2, by omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        have ho := Nat.odd_iff.mp (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.2; omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have ho₁ := Nat.odd_iff.mp (Finset.mem_filter.mp hj₁).2
        have ho₂ := Nat.odd_iff.mp (Finset.mem_filter.mp hj₂).2
        have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
      · intro r hr
        have hlt : 2 * r.1 + 1 < n - 1 := (Finset.mem_filter.mp hr).2
        exact ⟨⟨2 * r.1 + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.1, rfl⟩⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro j hj
        have ho := Nat.odd_iff.mp (Finset.mem_filter.mp hj).2
        have hlt : 2 * (j.1 / 2) + 1 < n - 1 := by have := j.2; omega
        simp only [f, hlt, ↓reduceDIte]
        congr 1
        · exact congrArg y (Fin.ext (by dsimp; omega))
        · exact congrArg₂ (· * ·) rfl (congrArg α (Fin.ext (by dsimp; omega)))
    have heven_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ ¬ Odd j.1),
        -(y j * (t ⟨j.1 / 2, by omega⟩ * α ⟨j.1, by omega⟩))) =
        -(∑ r : Fin (n / 2), y ⟨2 * r.1, by have := r.2; omega⟩ *
          (t r * α ⟨2 * r.1, by have := r.2; omega⟩)) := by
      rw [Finset.sum_neg_distrib]; congr 1
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1 / 2, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ heq
        have he₁ := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hj₁).2)
        have he₂ := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hj₂).2)
        have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
      · intro r _
        exact ⟨⟨2 * r.1, by have := r.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.not_odd_iff_even.mpr (even_two_mul r.1)⟩, Fin.ext (by dsimp; omega)⟩
      · intro j hj
        have he := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hj).2)
        exact congrArg₂ (· * ·) (congrArg y (Fin.ext (by dsimp; omega)))
          (congrArg₂ (· * ·) rfl (congrArg α (Fin.ext (by dsimp; omega))))
    rw [hodd_sum', heven_sum, sub_eq_add_neg]
  rw [hsplit, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coadjointXShift_def]
  simp only [show 0 < 2 * r.1 + 1 by omega, ↓reduceDIte,
    show (⟨2 * r.1 + 1 - 1, by omega⟩ : Fin n) = ⟨2 * r.1, by have := r.2; omega⟩ from rfl,
    show (⟨2 * r.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨2 * r.1, by have := r.2; omega⟩ from rfl]
  by_cases h2 : 2 * r.1 + 1 < n - 1
  · simp only [h2, show (2 * r.1 + 1) + 1 < n by omega, ↓reduceDIte]; ring
  · simp only [h2, show ¬ ((2 * r.1 + 1) + 1 < n) by omega, ↓reduceDIte]; ring

private theorem map_sum_prod_fin {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ) {m : ℕ}
    (u : Fin m → Fq) : e (∑ j : Fin m, u j) = ∏ j : Fin m, e (u j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_succ, AddChar.map_add_eq_mul, ih, Fin.prod_univ_succ]

variable {n : ℕ} {Fq : Type*} [Field Fq]

/-- Unified character formula for `basicFunctionalRep e F` on any basic functional `F`
(`∀ j, yCoord F j ≠ 0`) when `e ≠ 1`: supported on `coadjointStabilizer F`, where it equals
`|Fq| ^ (n / 2) * ρ_F(g)`. -/
theorem basicFunctionalRep_character_elem [Fintype Fq] [DecidableEq Fq] {e : AddChar Fq ℂ}
    (he : e ≠ 1) {F : TwoDiagonalDual n Fq} (hy : ∀ j : Fin (n - 1), yCoord F j ≠ 0)
    (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (basicFunctionalRep e F).character (elem α β) =
      if elem α β ∈ coadjointStabilizer F then
        (Fintype.card Fq : ℂ) ^ (n / 2) *
          e ((∑ i : Fin n, xCoord F i * α i) + ∑ j : Fin (n - 1), yCoord F j * β j)
      else 0 := by
  rw [Representation.character]
  change LinearMap.trace ℂ (BasicCosetSpace n Fq → ℂ)
    { toFun := fun f t ↦ e (basicPolarizationPairing F (basicMasterCocycle t (elem α β))) *
        f (basicMasterNextCoset t (alphaCoord (elem α β)))
      map_add' := _
      map_smul' := _ } = _
  rw [trace_weightedShift]
  simp only [alphaCoord_elem]
  by_cases hodd : ∀ i : Fin n, Odd i.1 → α i = 0
  · have hfix : ∀ t : BasicCosetSpace n Fq, basicMasterNextCoset t α = t := fun t ↦ by
      ext r; simp [basicMasterNextCoset, hodd ⟨2 * r.1 + 1, by omega⟩ ⟨r.1, rfl⟩]
    simp only [hfix, ↓reduceIte]
    have hα' : basicMasterAlpha α = α := funext fun i ↦ by
      rcases Nat.even_or_odd i.1 with hev | ho
      · exact basicMasterAlpha_even α hev
      · rw [basicMasterAlpha_odd α ho, hodd i ho]
    have hterm : ∀ t : BasicCosetSpace n Fq,
        e (basicPolarizationPairing F (basicMasterCocycle t (elem α β))) =
          e ((∑ i : Fin n, xCoord F i * α i) + ∑ j : Fin (n - 1), yCoord F j * β j) *
            ∏ r : Fin (n / 2), e (t r * (-coadjointXShift α (yCoord F) ⟨2 * r.1 + 1, by omega⟩)) :=
      fun t ↦ by
        have hmem : elem α (basicMasterBeta t α β) ∈ basicPolarizationSubgroup n Fq := by
          simpa [alphaCoord_elem] using hodd
        have hcoc : basicMasterCocycle t (elem α β) =
            ⟨elem α (basicMasterBeta t α β), hmem⟩ := by
          ext1; simp [basicMasterCocycle, hα']
        conv_lhs => rw [← dualElem_xCoord_yCoord F, hcoc, basicPolarizationPairing_dualElem]
        rw [sum_y_mul_basicMasterBeta_of_odd_zero t hodd, ← add_sub_assoc, sub_eq_add_neg,
          AddChar.map_add_eq_mul]
        congr 1
        rw [← Finset.sum_neg_distrib, map_sum_prod_fin]
        exact Finset.prod_congr rfl fun r _ ↦ by rw [mul_neg]
    simp_rw [hterm, ← Finset.mul_sum]
    have hprod_sum : (∑ t : BasicCosetSpace n Fq,
        ∏ r : Fin (n / 2), e (t r * (-coadjointXShift α (yCoord F) ⟨2 * r.1 + 1, by omega⟩))) =
        ∏ r : Fin (n / 2),
          ∑ u : Fq, e (u * (-coadjointXShift α (yCoord F) ⟨2 * r.1 + 1, by omega⟩)) := by
      simpa using Finset.sum_prod_piFinset (Finset.univ : Finset Fq)
        (fun (r : Fin (n / 2)) (u : Fq) ↦
          e (u * (-coadjointXShift α (yCoord F) ⟨2 * r.1 + 1, by omega⟩)))
    rw [hprod_sum]
    simp_rw [sum_addChar_mul he, neg_eq_zero]
    have hstab_iff : elem α β ∈ coadjointStabilizer F ↔
        ∀ r : Fin (n / 2), coadjointXShift α (yCoord F) ⟨2 * r.1 + 1, by omega⟩ = 0 := by
      rw [mem_coadjointStabilizer_iff_coadjointXShift, alphaCoord_elem]
      refine ⟨fun h r ↦ congrFun h _, fun hr ↦ funext fun i ↦ ?_⟩
      rcases Nat.even_or_odd i.1 with ⟨s, hs⟩ | ⟨r, hi⟩
      · rw [Pi.zero_apply, coadjointXShift_def]
        have h1 : (if h1 : 0 < i.1 then α ⟨i.1 - 1, by omega⟩ * yCoord F ⟨i.1 - 1, by omega⟩
            else 0) = 0 := by
          split_ifs with h1
          · rw [hodd ⟨i.1 - 1, by omega⟩ ⟨s - 1, by dsimp; omega⟩, zero_mul]
          · rfl
        have h2 : (if h2 : i.1 + 1 < n then α ⟨i.1 + 1, by omega⟩ * yCoord F ⟨i.1, by omega⟩
            else 0) = 0 := by
          split_ifs with h2
          · rw [hodd ⟨i.1 + 1, by omega⟩ ⟨s, by dsimp; omega⟩, zero_mul]
          · rfl
        rw [h1, h2, sub_zero]
      · rw [show i = ⟨2 * r + 1, by omega⟩ from Fin.ext hi, Pi.zero_apply]
        exact hr ⟨r, by have := i.2; omega⟩
    split_ifs with hstab
    · have hall := hstab_iff.mp hstab
      have hconst : (∏ r : Fin (n / 2),
          if coadjointXShift α (yCoord F) ⟨2 * r.1 + 1, by omega⟩ = 0 then
            (Fintype.card Fq : ℂ) else 0) = (Fintype.card Fq : ℂ) ^ (n / 2) := by
        calc (∏ r : Fin (n / 2),
              if coadjointXShift α (yCoord F) ⟨2 * r.1 + 1, by omega⟩ = 0 then
                (Fintype.card Fq : ℂ) else 0)
            = ∏ _r : Fin (n / 2), (Fintype.card Fq : ℂ) :=
                Finset.prod_congr rfl fun r _ ↦ by simp [hall r]
          _ = (Fintype.card Fq : ℂ) ^ (n / 2) := by simp
      rw [hconst, mul_comm]
    · have hex : ∃ r : Fin (n / 2), coadjointXShift α (yCoord F) ⟨2 * r.1 + 1, by omega⟩ ≠ 0 := by
        by_contra hall; push Not at hall; exact hstab (hstab_iff.mpr hall)
      rcases hex with ⟨r₀, hr₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀]), mul_zero]
  · have hnot_stab : elem α β ∉ coadjointStabilizer F := fun hs ↦
      hodd (by simpa using coadjointStabilizer_le_basicPolarizationSubgroup hy hs)
    simp only [hnot_stab, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hne : basicMasterNextCoset t α ≠ t := fun heq ↦ hodd fun i ⟨r, hr⟩ ↦ by
      have hr' : r < n / 2 := by have := i.2; omega
      have htr := congrFun heq ⟨r, hr'⟩
      dsimp [basicMasterNextCoset] at htr
      rw [show i = ⟨2 * r + 1, by omega⟩ from Fin.ext hr]
      exact add_eq_left.mp htr
    simp [hne]

/-- Character formula for `basicOrbitRep e Ω` when `Even n`:
`|Fq| ^ (n / 2) * ∏_j e (y_j * β_j)` if `α = 0`, and `0` otherwise. -/
theorem basicOrbitRep_character_of_even [Fintype Fq] [DecidableEq Fq] (hn : Even n)
    {e : AddChar Fq ℂ} (he : e ≠ 1) {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω)
    (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (basicOrbitRep e Ω).character (elem α β) =
      if α = 0 then
        (Fintype.card Fq : ℂ) ^ (n / 2) * ∏ j : Fin (n - 1), e (orbitYCoord Ω j * β j)
      else 0 := by
  have hy : ∀ j : Fin (n - 1), orbitYCoord Ω j ≠ 0 := (isBasicCoadjointOrbit_iff Ω).mp hΩ
  rw [basicOrbitRep_def, basicCanonicalDual_of_even hn,
    basicFunctionalRep_character_elem he (by simpa using hy)]
  have hiff : elem α β ∈ coadjointStabilizer (dualElem 0 (orbitYCoord Ω)) ↔ α = 0 := by
    rw [mem_coadjointStabilizer_basicEven_iff hn hy, alphaCoord_elem]
  split_ifs with hstab hα hα
  · simp [map_sum_prod_fin]
  · exact absurd (hiff.mp hstab) hα
  · exact absurd (hiff.mpr hα) hstab
  · rfl

/-- Character of `basicOrbitRep e Ω` when `Odd n` evaluated on `elem (oddStabilizerAlpha y κ) β`:
`|Fq| ^ ((n - 1) / 2) * e (κ * I) * ∏_j e (y_j * β_j)`. -/
theorem basicOrbitRep_character_oddStabilizerAlpha [Fintype Fq] (hn : Odd n)
    {e : AddChar Fq ℂ} (he : e ≠ 1) {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω)
    (κ : Fq) (β : Fin (n - 1) → Fq) :
    (basicOrbitRep e Ω).character (elem (oddStabilizerAlpha (orbitYCoord Ω) κ) β) =
      (Fintype.card Fq : ℂ) ^ ((n - 1) / 2) *
        e (κ * orbitOddBasicInvariant hn Ω) *
        ∏ j : Fin (n - 1), e (orbitYCoord Ω j * β j) := by
  classical
  have hy : ∀ j : Fin (n - 1), orbitYCoord Ω j ≠ 0 := (isBasicCoadjointOrbit_iff Ω).mp hΩ
  rw [basicOrbitRep_def, basicCanonicalDual_of_odd hn,
    basicFunctionalRep_character_elem he (by simpa using hy)]
  let F := basicOddRepElem (orbitYCoord Ω) (orbitOddBasicInvariant hn Ω)
  have hstab : elem (oddStabilizerAlpha (orbitYCoord Ω) κ) β ∈ coadjointStabilizer F := by
    dsimp only [F]
    rw [← dualElem_xCoord_yCoord (basicOddRepElem _ _), yCoord_basicOddRepElem,
      mem_coadjointStabilizer_dualElem_iff_of_odd hn hy]
    exact ⟨κ, alphaCoord_elem _ _⟩
  simp only [hstab, ↓reduceIte, F, yCoord_basicOddRepElem]
  have hdiv : n / 2 = (n - 1) / 2 := by rcases hn with ⟨d, rfl⟩; omega
  have hxsum : (∑ i : Fin n,
      xCoord (basicOddRepElem (orbitYCoord Ω) (orbitOddBasicInvariant hn Ω)) i *
        oddStabilizerAlpha (orbitYCoord Ω) κ i) =
      κ * orbitOddBasicInvariant hn Ω := by
    rw [Finset.sum_eq_single ⟨0, hn.pos⟩]
    · rw [xCoord_basicOddRepElem_zero hn.pos, oddStabilizerAlpha_zero hn.pos]
      have hprod_nz : (∏ t : Fin ((n - 1) / 2), orbitYCoord Ω ⟨2 * t.1 + 1, by omega⟩) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _
      calc (orbitOddBasicInvariant hn Ω /
              ∏ t : Fin ((n - 1) / 2), orbitYCoord Ω ⟨2 * t.1 + 1, by omega⟩) *
            (κ * ∏ t : Fin ((n - 1) / 2), orbitYCoord Ω ⟨2 * t.1 + 1, by omega⟩)
          = κ * ((orbitOddBasicInvariant hn Ω /
              ∏ t : Fin ((n - 1) / 2), orbitYCoord Ω ⟨2 * t.1 + 1, by omega⟩) *
              ∏ t : Fin ((n - 1) / 2), orbitYCoord Ω ⟨2 * t.1 + 1, by omega⟩) := by ring
        _ = κ * orbitOddBasicInvariant hn Ω := by rw [div_mul_cancel₀ _ hprod_nz]
    · intro i _ hi
      rw [xCoord_basicOddRepElem_ne_zero (fun he ↦ hi (Fin.ext he)), zero_mul]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [hdiv, hxsum, AddChar.map_add_eq_mul, map_sum_prod_fin, mul_assoc]

/-- When `Odd n` and `α` is not of the form `oddStabilizerAlpha (orbitYCoord Ω) κ`,
`(basicOrbitRep e Ω).character (elem α β) = 0`. -/
theorem basicOrbitRep_character_of_not_oddStabilizerAlpha [Finite Fq] (hn : Odd n)
    {e : AddChar Fq ℂ} (he : e ≠ 1) {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω)
    {α : Fin n → Fq} (hα : ∀ κ : Fq, α ≠ oddStabilizerAlpha (orbitYCoord Ω) κ)
    (β : Fin (n - 1) → Fq) :
    (basicOrbitRep e Ω).character (elem α β) = 0 := by
  classical
  let _ := Fintype.ofFinite Fq
  have hy : ∀ j : Fin (n - 1), orbitYCoord Ω j ≠ 0 := (isBasicCoadjointOrbit_iff Ω).mp hΩ
  rw [basicOrbitRep_def, basicCanonicalDual_of_odd hn,
    basicFunctionalRep_character_elem he (by simpa using hy)]
  have hnot : elem α β ∉
      coadjointStabilizer (basicOddRepElem (orbitYCoord Ω) (orbitOddBasicInvariant hn Ω)) := by
    rw [← dualElem_xCoord_yCoord (basicOddRepElem _ _), yCoord_basicOddRepElem,
      mem_coadjointStabilizer_dualElem_iff_of_odd hn hy, alphaCoord_elem]
    rintro ⟨κ, hκ⟩; exact hα κ hκ
  simp [hnot]

/-- Complete closed-form character formula for `basicOrbitRep e Ω` when `Odd n`. -/
theorem basicOrbitRep_character_of_odd [Fintype Fq] [DecidableEq Fq] (hn : Odd n)
    {e : AddChar Fq ℂ} (he : e ≠ 1) {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω)
    (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (basicOrbitRep e Ω).character (elem α β) =
      if h : ∃ κ : Fq, α = oddStabilizerAlpha (orbitYCoord Ω) κ then
        (Fintype.card Fq : ℂ) ^ ((n - 1) / 2) *
          e (h.choose * orbitOddBasicInvariant hn Ω) *
          ∏ j : Fin (n - 1), e (orbitYCoord Ω j * β j)
      else 0 := by
  split_ifs with h
  · conv_lhs => rw [h.choose_spec]
    exact basicOrbitRep_character_oddStabilizerAlpha hn he hΩ h.choose β
  · exact basicOrbitRep_character_of_not_oddStabilizerAlpha hn he hΩ (fun κ hκ ↦ h ⟨κ, hκ⟩) β

/-- Adjacent-equation formulation of the odd-`n` character formula. -/
theorem basicOrbitRep_character_of_odd_adj [Fintype Fq] [DecidableEq Fq] (hn : Odd n)
    {e : AddChar Fq ℂ} (he : e ≠ 1) {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω)
    (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (basicOrbitRep e Ω).character (elem α β) =
      if (∀ i : Fin n, Odd i.1 → α i = 0) ∧
          ∀ r : Fin ((n - 1) / 2),
            α ⟨2 * r.1, by rcases hn with ⟨d, rfl⟩; omega⟩ * orbitYCoord Ω ⟨2 * r.1, by omega⟩ =
              α ⟨2 * r.1 + 2, by rcases hn with ⟨d, rfl⟩; omega⟩ *
                orbitYCoord Ω ⟨2 * r.1 + 1, by omega⟩ then
        (Fintype.card Fq : ℂ) ^ ((n - 1) / 2) *
          e ((α ⟨0, hn.pos⟩ /
              ∏ t : Fin ((n - 1) / 2), orbitYCoord Ω ⟨2 * t.1 + 1, by omega⟩) *
              orbitOddBasicInvariant hn Ω) *
          ∏ j : Fin (n - 1), e (orbitYCoord Ω j * β j)
      else 0 := by
  have hy : ∀ j : Fin (n - 1), orbitYCoord Ω j ≠ 0 := (isBasicCoadjointOrbit_iff Ω).mp hΩ
  have hiff := oddStabilizerAlpha_adj_iff hn hy α
  split_ifs with hadj
  · rcases hiff.mp hadj with ⟨κ, rfl⟩
    rw [basicOrbitRep_character_oddStabilizerAlpha hn he hΩ κ β, oddStabilizerAlpha_zero hn.pos,
      mul_div_cancel_right₀ κ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy _)]
  · exact basicOrbitRep_character_of_not_oddStabilizerAlpha hn he hΩ
      (fun κ hκ ↦ hadj (hiff.mpr ⟨κ, hκ⟩)) β

/-- On central elements `elem 0 β`, `(basicOrbitRep e Ω).character` has the uniform formula
`|Fq| ^ (n / 2) * ∏_j e (y_j * β_j)` for both even and odd `n`. -/
theorem basicOrbitRep_character_elem_zero [Fintype Fq] {e : AddChar Fq ℂ} (he : e ≠ 1)
    {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω) (β : Fin (n - 1) → Fq) :
    (basicOrbitRep e Ω).character (elem 0 β) =
      (Fintype.card Fq : ℂ) ^ (n / 2) * ∏ j : Fin (n - 1), e (orbitYCoord Ω j * β j) := by
  classical
  rcases Nat.even_or_odd n with hev | hodd
  · simp [basicOrbitRep_character_of_even hev he hΩ 0 β]
  · have h0 := basicOrbitRep_character_oddStabilizerAlpha hodd he hΩ 0 β
    rw [oddStabilizerAlpha_zero_kappa, zero_mul, AddChar.map_zero_eq_one, mul_one,
      show (n - 1) / 2 = n / 2 by rcases hodd with ⟨d, rfl⟩; omega] at h0
    exact h0

/-- Distinct basic coadjoint orbits have distinct characters: if
`(basicOrbitRep e Ω₁).character = (basicOrbitRep e Ω₂).character` (`e ≠ 1`), then `Ω₁ = Ω₂`. -/
theorem basicOrbitRep_character_injective [Finite Fq] {e : AddChar Fq ℂ} (he : e ≠ 1)
    {Ω₁ Ω₂ : CoadjointOrbit n Fq} (hΩ₁ : IsBasicCoadjointOrbit Ω₁)
    (hΩ₂ : IsBasicCoadjointOrbit Ω₂)
    (hchar : (basicOrbitRep e Ω₁).character = (basicOrbitRep e Ω₂).character) :
    Ω₁ = Ω₂ := by
  classical
  let _ := Fintype.ofFinite Fq
  have hy₁ : ∀ j : Fin (n - 1), orbitYCoord Ω₁ j ≠ 0 := (isBasicCoadjointOrbit_iff Ω₁).mp hΩ₁
  have hy₂ : ∀ j : Fin (n - 1), orbitYCoord Ω₂ j ≠ 0 := (isBasicCoadjointOrbit_iff Ω₂).mp hΩ₂
  have hpow_nz : ((Fintype.card Fq : ℂ) ^ (n / 2)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hinj := AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one he)
  have hy : orbitYCoord Ω₁ = orbitYCoord Ω₂ := by
    ext j₀; apply hinj; ext ξ
    have hc := congrFun hchar (elem 0 (Pi.single j₀ ξ))
    rw [basicOrbitRep_character_elem_zero he hΩ₁,
      basicOrbitRep_character_elem_zero he hΩ₂] at hc
    have hprod_single : ∀ y : Fin (n - 1) → Fq,
        (∏ j : Fin (n - 1), e (y j * (Pi.single j₀ ξ : Fin (n - 1) → Fq) j)) =
          e (y j₀ * ξ) := fun y ↦ by
      rw [Finset.prod_eq_single j₀]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hprod_single, hprod_single] at hc
    exact mul_left_cancel₀ hpow_nz hc
  rcases Nat.even_or_odd n with hev | hodd
  · rw [(eq_basicEvenOrbit_iff hev hy₁ Ω₁).mpr rfl,
      (eq_basicEvenOrbit_iff hev hy₂ Ω₂).mpr rfl, hy]
  · have hinv : orbitOddBasicInvariant hodd Ω₁ = orbitOddBasicInvariant hodd Ω₂ := by
      apply hinj; ext κ
      have hc := congrFun hchar (elem (oddStabilizerAlpha (orbitYCoord Ω₁) κ) 0)
      rw [basicOrbitRep_character_oddStabilizerAlpha hodd he hΩ₁ κ 0] at hc
      have hc₂ := basicOrbitRep_character_oddStabilizerAlpha hodd he hΩ₂ κ 0
      rw [← hy] at hc₂; rw [hc₂] at hc
      simp only [Pi.zero_apply, mul_zero, AddChar.map_zero_eq_one, Finset.prod_const_one,
        mul_one] at hc
      have hpow_odd_nz : ((Fintype.card Fq : ℂ) ^ ((n - 1) / 2)) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      simpa [AddChar.mulShift_apply, mul_comm] using mul_left_cancel₀ hpow_odd_nz hc
    have h1 := mkCoadjointOrbit_basicCanonicalDual hΩ₁
    have h2 := mkCoadjointOrbit_basicCanonicalDual hΩ₂
    rw [basicCanonicalDual_of_odd hodd, ← basicOddOrbit_def] at h1 h2
    rw [← h1, ← h2, hy, hinv]

end CharacterFormulas

/-! ### 4. Irreducibility of All Basic Representations via Minimal-Support `δ`-Functions -/

section Irreducibility
variable {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]

/-- Every `basicFunctionalRep e F` attached to a basic functional `F` (`∀ j, yCoord F j ≠ 0`) and
a nontrivial additive character `e ≠ 1` is irreducible. -/
theorem isIrreducible_basicFunctionalRep {e : AddChar Fq ℂ} (he : e ≠ 1)
    {F : TwoDiagonalDual n Fq} (hy : ∀ j : Fin (n - 1), yCoord F j ≠ 0) :
    (basicFunctionalRep e F).IsIrreducible := by
  classical
  let _ := Fintype.ofFinite Fq
  let π := basicFunctionalRep e F
  have hbot_ne_top : (⊥ : Subrepresentation π) ≠ ⊤ := fun h ↦ by
    have h1 : (fun _ : BasicCosetSpace n Fq ↦ (1 : ℂ)) ∈ (⊤ : Subrepresentation π) := trivial
    rw [← h] at h1
    have h0 : (fun _ : BasicCosetSpace n Fq ↦ (1 : ℂ)) = 0 := h1
    exact one_ne_zero (congrFun h0 0)
  have _ : Nontrivial (Subrepresentation π) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine IsSimpleOrder.mk fun W ↦ ?_
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · refine Or.inr ?_
    have hex_nz : ∃ f ∈ W, f ≠ 0 := by
      by_contra hall; push Not at hall; apply hW; ext f
      exact ⟨fun hf ↦ hall f hf, fun hf ↦ hf.symm ▸ W.toSubmodule.zero_mem⟩
    let supp (f : BasicCosetSpace n Fq → ℂ) : Finset (BasicCosetSpace n Fq) :=
      Finset.univ.filter (fun t ↦ f t ≠ 0)
    have hshrink : ∀ m : ℕ, ∀ f ∈ W, f ≠ 0 → (supp f).card = m →
        ∃ t₀ : BasicCosetSpace n Fq, Pi.single t₀ (1 : ℂ) ∈ W := by
      intro m; induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro f hfW hfnz hcard
        have hm_pos : 0 < m := by
          rcases Function.ne_iff.mp hfnz with ⟨t, ht⟩
          rw [← hcard]
          exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm_pos) with hm_gt | hm_one
        · obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp (hcard ▸ hm_gt)
          have hf₂ : f t₂ ≠ 0 := (Finset.mem_filter.mp ht₂).2
          have hex_idx : ∃ r : ℕ, ∃ hr : r < n / 2, t₁ ⟨r, hr⟩ ≠ t₂ ⟨r, hr⟩ := by
            rcases Function.ne_iff.mp hne with ⟨⟨r, hr⟩, htr⟩; exact ⟨r, hr, htr⟩
          let r := Nat.find hex_idx
          obtain ⟨hr, htr_ne⟩ := Nat.find_spec hex_idx
          have hr_min : ∀ s < r, ∀ (hs : s < n / 2), t₁ ⟨s, hs⟩ = t₂ ⟨s, hs⟩ := fun s hsr hs ↦ by
            by_contra hns; exact Nat.find_min hex_idx hsr ⟨hs, hns⟩
          obtain ⟨z₀, hz₀⟩ := AddChar.ne_one_iff.mp he
          let d := t₁ ⟨r, hr⟩ - t₂ ⟨r, hr⟩
          have hd : d ≠ 0 := sub_ne_zero.mpr htr_ne
          have hyr : yCoord F ⟨2 * r, by omega⟩ ≠ 0 := hy ⟨2 * r, by omega⟩
          let ξ : Fq := z₀ / (-d * yCoord F ⟨2 * r, by omega⟩)
          let idx₀ : Fin n := ⟨2 * r, by omega⟩
          let α : Fin n → Fq := Pi.single idx₀ ξ
          have hα_ne : ∀ i : Fin n, i.1 ≠ 2 * r → α i = 0 := fun i hi ↦
            Pi.single_eq_of_ne (M := fun _ ↦ Fq) (fun heq ↦ hi (congrArg Fin.val heq)) ξ
          have hα_odd : ∀ i : Fin n, Odd i.1 → α i = 0 := fun i hi ↦
            hα_ne i (fun heq ↦ Nat.not_odd_iff_even.mpr ⟨r, by omega⟩ hi)
          let g := elem α 0
          have hα' : basicMasterAlpha α = α := funext fun i ↦ by
            rcases Nat.even_or_odd i.1 with hev | ho
            · exact basicMasterAlpha_even α hev
            · rw [basicMasterAlpha_odd α ho, hα_odd i ho]
          let arg (t : BasicCosetSpace n Fq) : Fq :=
            (∑ i : Fin n, xCoord F i * α i) -
              ∑ s : Fin (n / 2), t s * coadjointXShift α (yCoord F) ⟨2 * s.1 + 1, by omega⟩
          have hact : ∀ t : BasicCosetSpace n Fq, (π g f) t = e (arg t) * f t := fun t ↦ by
            have hnext : basicMasterNextCoset t (alphaCoord g) = t := by
              ext s; simp [g, basicMasterNextCoset, hα_odd ⟨2 * s.1 + 1, by omega⟩ ⟨s.1, rfl⟩]
            have hmem : elem α (basicMasterBeta t α 0) ∈ basicPolarizationSubgroup n Fq := by
              simpa [alphaCoord_elem] using hα_odd
            have hcoc : basicMasterCocycle t g = ⟨elem α (basicMasterBeta t α 0), hmem⟩ := by
              ext1; simp [g, basicMasterCocycle, hα']
            change e (basicPolarizationPairing F (basicMasterCocycle t g)) *
              f (basicMasterNextCoset t (alphaCoord g)) = _
            rw [hnext, hcoc, ← dualElem_xCoord_yCoord F, basicPolarizationPairing_dualElem,
              sum_y_mul_basicMasterBeta_of_odd_zero t hα_odd 0 (yCoord F)]
            simp [arg, sub_eq_add_neg]
          have hshift_gt : ∀ s : Fin (n / 2), r < s.1 →
              coadjointXShift α (yCoord F) ⟨2 * s.1 + 1, by omega⟩ = 0 := fun s hgt ↦ by
            rw [coadjointXShift_def]
            have h1 : α ⟨2 * s.1 + 1 - 1, by omega⟩ = 0 := hα_ne _ (by dsimp; omega)
            have h2 : (if h2 : (2 * s.1 + 1) + 1 < n then
                α ⟨2 * s.1 + 1 + 1, by omega⟩ * yCoord F ⟨2 * s.1 + 1, by omega⟩ else 0) = 0 := by
              split_ifs with h2
              · rw [hα_ne _ (by dsimp; omega), zero_mul]
              · rfl
            simp only [show 0 < 2 * s.1 + 1 by omega, ↓reduceDIte, h1, zero_mul, h2, sub_zero]
          have hshift_eq : coadjointXShift α (yCoord F) ⟨2 * r + 1, by omega⟩ =
              ξ * yCoord F ⟨2 * r, by omega⟩ := by
            rw [coadjointXShift_def]
            simp only [show 0 < 2 * r + 1 by omega, ↓reduceDIte,
              show (⟨2 * r + 1 - 1, by omega⟩ : Fin n) = idx₀ from rfl,
              show (⟨2 * r + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨2 * r, by omega⟩ from rfl]
            have hαr : α idx₀ = ξ := Pi.single_eq_same (M := fun _ ↦ Fq) idx₀ ξ
            have h2 : (if h2 : (2 * r + 1) + 1 < n then
                α ⟨2 * r + 1 + 1, by omega⟩ * yCoord F ⟨2 * r + 1, by omega⟩ else 0) = 0 := by
              split_ifs with h2
              · rw [hα_ne _ (by dsimp; omega), zero_mul]
              · rfl
            rw [hαr, h2, sub_zero]
          have harg_diff : arg t₁ - arg t₂ = z₀ := by
            dsimp only [arg]
            have hsum_diff : (∑ s : Fin (n / 2),
                (t₁ s - t₂ s) * coadjointXShift α (yCoord F) ⟨2 * s.1 + 1, by omega⟩) =
                d * (ξ * yCoord F ⟨2 * r, by omega⟩) := by
              rw [Finset.sum_eq_single ⟨r, hr⟩]
              · rw [hshift_eq]
              · intro s _ hsr
                rcases lt_trichotomy s.1 r with hlt | heq | hgt
                · rw [hr_min s.1 hlt s.2, sub_self, zero_mul]
                · exact absurd (Fin.ext heq) hsr
                · rw [hshift_gt s hgt, mul_zero]
              · exact fun hm ↦ absurd (Finset.mem_univ _) hm
            let S₁ := ∑ s : Fin (n / 2), t₁ s * coadjointXShift α (yCoord F) ⟨2 * s.1 + 1, by omega⟩
            let S₂ := ∑ s : Fin (n / 2), t₂ s * coadjointXShift α (yCoord F) ⟨2 * s.1 + 1, by omega⟩
            have hlin : S₁ - S₂ = ∑ s : Fin (n / 2),
                (t₁ s - t₂ s) * coadjointXShift α (yCoord F) ⟨2 * s.1 + 1, by omega⟩ := by
              dsimp only [S₁, S₂]; rw [← Finset.sum_sub_distrib]; simp_rw [sub_mul]
            have hsub : ((∑ i : Fin n, xCoord F i * α i) - S₁) -
                ((∑ i : Fin n, xCoord F i * α i) - S₂) = -(S₁ - S₂) := by ring
            rw [hsub, hlin, hsum_diff]
            have hnz_den : -d * yCoord F ⟨2 * r, by omega⟩ ≠ 0 :=
              mul_ne_zero (neg_ne_zero.mpr hd) hyr
            calc -(d * (ξ * yCoord F ⟨2 * r, by omega⟩))
                = ξ * (-d * yCoord F ⟨2 * r, by omega⟩) := by ring
              _ = z₀ := div_mul_cancel₀ z₀ hnz_den
          have hc_ne : e (arg t₁) ≠ e (arg t₂) := fun heq ↦ hz₀ <| by
            rw [← harg_diff, AddChar.map_sub_eq_div, heq,
              div_self (addChar_apply_ne_zero e (arg t₂))]
          let f' : BasicCosetSpace n Fq → ℂ := e (arg t₁) • f - π g f
          have hf'W : f' ∈ W := W.toSubmodule.sub_mem
            (W.toSubmodule.smul_mem (e (arg t₁)) hfW) (W.apply_mem_toSubmodule g hfW)
          have hf'_eval : ∀ t : BasicCosetSpace n Fq, f' t = (e (arg t₁) - e (arg t)) * f t :=
            fun t ↦ by change e (arg t₁) * f t - (π g f) t = _; rw [hact t]; ring
          have hf'_nz : f' ≠ 0 := fun h0 ↦
            mul_ne_zero (sub_ne_zero.mpr hc_ne) hf₂ (by simpa [hf'_eval t₂] using congrFun h0 t₂)
          have hsub_supp : supp f' ⊆ supp f := fun t ht ↦ by
            have hft' : f' t ≠ 0 := (Finset.mem_filter.mp ht).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hf0 ↦
              hft' (by simp [hf'_eval t, hf0])⟩
          have hsupp_ssub : supp f' ⊂ supp f :=
            (Finset.ssubset_iff_of_subset hsub_supp).mpr
              ⟨t₁, ht₁, fun ht₁' ↦ (Finset.mem_filter.mp ht₁').2 (by simp [hf'_eval t₁])⟩
          exact ih (supp f').card (hcard ▸ Finset.card_lt_card hsupp_ssub) f' hf'W hf'_nz rfl
        · obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp (hcard.trans hm_one.symm)
          have hmem₀ : t₀ ∈ supp f := by rw [ht₀]; exact Finset.mem_singleton_self t₀
          have hft₀ : f t₀ ≠ 0 := (Finset.mem_filter.mp hmem₀).2
          have hfeq : (f t₀)⁻¹ • f = Pi.single t₀ (1 : ℂ) := by
            ext t; by_cases ht : t = t₀
            · subst ht; simp [inv_mul_cancel₀ hft₀]
            · have hnot : t ∉ supp f := by rw [ht₀]; simp [ht]
              have hf0 : f t = 0 := by
                by_contra hnz; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
              simp [hf0, Pi.single_eq_of_ne ht]
          exact ⟨t₀, hfeq ▸ W.toSubmodule.smul_mem (f t₀)⁻¹ hfW⟩
    rcases hex_nz with ⟨f₀, hf₀W, hf₀nz⟩
    obtain ⟨t₀, ht₀W⟩ := hshrink (supp f₀).card f₀ hf₀W hf₀nz rfl
    have hall_delta : ∀ t₁ : BasicCosetSpace n Fq, Pi.single t₁ (1 : ℂ) ∈ W := fun t₁ ↦ by
      let g := basicCosetSection (t₀ - t₁)
      let c := e (basicPolarizationPairing F (basicMasterCocycle t₁ g))
      have hc_nz : c ≠ 0 := addChar_apply_ne_zero e _
      have hshift_delta : π g (Pi.single t₀ (1 : ℂ)) = c • Pi.single t₁ (1 : ℂ) := by
        ext t
        change e (basicPolarizationPairing F (basicMasterCocycle t g)) *
            (Pi.single t₀ (1 : ℂ) : BasicCosetSpace n Fq → ℂ)
              (basicMasterNextCoset t (alphaCoord g)) =
          c * (Pi.single t₁ (1 : ℂ) : BasicCosetSpace n Fq → ℂ) t
        have hnext : basicMasterNextCoset t (alphaCoord g) = t + (t₀ - t₁) := by
          ext s; simp [g, basicMasterNextCoset]
        rw [hnext]
        by_cases ht : t = t₁
        · subst ht; simp [c]
        · have hne : t + (t₀ - t₁) ≠ t₀ := fun heq ↦ ht <| by
            ext s; have hs := congrFun heq s; dsimp at hs; linear_combination hs
          simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne ht]
      have hmem : π g (Pi.single t₀ (1 : ℂ)) ∈ W := W.apply_mem_toSubmodule g ht₀W
      rw [hshift_delta] at hmem
      have heq : c⁻¹ • (c • Pi.single t₁ (1 : ℂ)) =
          (Pi.single t₁ (1 : ℂ) : BasicCosetSpace n Fq → ℂ) :=
        inv_smul_smul₀ hc_nz (Pi.single t₁ (1 : ℂ) : BasicCosetSpace n Fq → ℂ)
      exact heq ▸ W.toSubmodule.smul_mem c⁻¹ hmem
    ext f; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hdecomp : f = ∑ t : BasicCosetSpace n Fq, f t • Pi.single t (1 : ℂ) := by
      ext t; rw [Finset.sum_apply, Finset.sum_eq_single t]
      · simp
      · intro s _ hst; simp [Pi.single_eq_of_ne (Ne.symm hst)]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hdecomp]
    exact W.toSubmodule.sum_mem fun t _ ↦ W.toSubmodule.smul_mem (f t) (hall_delta t)

/-- Every basic representation `basicOrbitRep e Ω` (`e ≠ 1`, `IsBasicCoadjointOrbit Ω`) of
`TwoDiagonalGroup n Fq` is irreducible. -/
theorem isIrreducible_basicOrbitRep {e : AddChar Fq ℂ} (he : e ≠ 1)
    {Ω : CoadjointOrbit n Fq} (hΩ : IsBasicCoadjointOrbit Ω) :
    (basicOrbitRep e Ω).IsIrreducible := by
  have hy : ∀ j : Fin (n - 1), yCoord (basicCanonicalDual Ω) j ≠ 0 := by
    rw [yCoord_basicCanonicalDual]; exact (isBasicCoadjointOrbit_iff Ω).mp hΩ
  exact isIrreducible_basicFunctionalRep he hy

end Irreducibility

end Papers.arxiv_2507_03769
