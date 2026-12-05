module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Bonzio, Gavin St. John, "On the
   structure and theory of McCarthy algebras", arXiv:2503.10816 (v3),
   https://arxiv.org/abs/2503.10816v3, DOI: https://doi.org/10.1007/s00233-026-10641-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10816.Subclassical
public import Papers.arxiv_2503_10816.Identities

/-!
# Three-Element Identity Witnesses and Equational Axiomatizations of MK-Algebras

This module formalizes the concrete three-element satisfaction and failure results for `M3`,
`M3Op`, `WK`, and `SK` from Section 4 together with Section 5.1 (results 5.1–5.3) of
`arXiv:2503.10816v3` (*On the structure and theory of McCarthy algebras*): Konikowska's postulates,
McCarthy–Konikowska algebras (`MKAlgebra`) and their variety (`mkVariety`, `mkCloseds`), and the
family of reduced equational bases relative to i-ubands. Subsumption of `MC`/`BA`, Boolean
specialization, fixed points, and uniqueness of `M3` continue in `MKBoolean.lean`.

## Main declarations

- **Three-element identity and failure witnesses**:
  `instIsLeftDistributiveIUbandM3`, `not_isRightDistributiveIUband_m3`,
  `instIsLeftDistributiveIUbandWK`, `instIsRightDistributiveIUbandWK`,
  `instIsLeftDistributiveIUbandSK`, `instIsRightDistributiveIUbandSK`,
  `instIsRightDistributiveIUbandM3Op`, `not_forall_one_add_eq_m3`,
  `instIsRightOrthodistributiveM3`, `instIsLeftOrthodistributiveM3`, `isOrthodistributive_m3`,
  `instIsLocallyComplementedM3`, `instIsLocallyComplementedWK`,
  `not_isLocallyComplemented_sk`, `SK.botAt_addLE_topAt`, `instHasLeftDecompositionM3`,
  `instHasLocalUnitCommM3`, `instIsLeftBoundedIUbandM3`, `instHasLeftAbsorptionM3`,
  `not_hasSkewLatticeRightAbsorption_m3`, `not_isSkewLatticeIUband_m3`,
  `not_hasRightAbsorption_m3`, `instHasLeftAbsorptionSK`, `instHasSkewLatticeRightAbsorptionSK`,
  `instIsSkewLatticeIUbandSK`, `instHasRightAbsorptionSK`, `instIsLeftBoundedIUbandSK`,
  `instIsRightBoundedIUbandSK`, `not_hasLeftAbsorption_wk`,
  `not_hasSkewLatticeRightAbsorption_wk`, `not_isSkewLatticeIUband_wk`,
  `not_hasRightAbsorption_wk`, `not_hasLeftAbsorption_m3Op`,
  `instHasSkewLatticeRightAbsorptionM3Op`, `not_isSkewLatticeIUband_m3Op`,
  `not_hasRightAbsorption_m3Op`.
- **Konikowska's postulates and `MKAlgebra`**:
  `KonikowskaPostulate`, `konikowskaEquation`, `konikowskaFinEquations`,
  `deMorganDualFinEquation`, `konikowskaEquation_dual_of_ne_a2`, `MKAlgebra`,
  `Variety.ofEquations`, `Variety.toHSPCloseds`, `mkVariety`, `mkCloseds`,
  `mkCloseds_le_iUbandCloseds`, `bundled_mem_mkCloseds_iff`, `mkAlgebra_ofStructure`.
- **Reduced equational bases and derived identities**:
  `WeakDistAxiom`, `WeakAbsAxiom`, `WeakCommAxiom`, `mkBasisFinEquations`, `MKAlgebra.ofBasis`,
  `satisfies_mkBasisFinEquations_iff_mkAlgebra`, `ofEquations_iUband_union_mkBasis_eq_mkVariety`,
  `toHSPCloseds_iUband_union_mkBasis_eq_mkCloseds`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{t:leftsemiring}` (ll. 676–689, 730): `instIsLeftDistributiveIUbandM3`,
  `not_isRightDistributiveIUband_m3`, `instIsLeftDistributiveIUbandWK`,
  `instIsRightDistributiveIUbandWK`, `instIsLeftDistributiveIUbandSK`,
  `instIsRightDistributiveIUbandSK`, `instIsRightDistributiveIUbandM3Op`,
  `not_forall_one_add_eq_m3`.
- `\label{t:M3orthodistribitivity}` (ll. 697–712): `instIsRightOrthodistributiveM3`,
  `instIsLeftOrthodistributiveM3`, `isOrthodistributive_m3`.
- `\label{t:M3locallycomp}` (ll. 770–775): `instIsLocallyComplementedM3`,
  `instIsLocallyComplementedWK`, `not_isLocallyComplemented_sk`, `SK.botAt_addLE_topAt`.
- `\label{t:M3localdecomp}` (ll. 818–820): `instHasLeftDecompositionM3`.
- `\label{t:M3localunitcom}` (ll. 870–881): `instHasLocalUnitCommM3`.
- `\label{eq:abs}` (ll. 920–930): `instHasLeftAbsorptionSK`,
  `instHasSkewLatticeRightAbsorptionSK`, `instIsSkewLatticeIUbandSK`,
  `not_hasSkewLatticeRightAbsorption_m3`, `not_isSkewLatticeIUband_m3`,
  `not_hasLeftAbsorption_wk`, `not_hasSkewLatticeRightAbsorption_wk`,
  `not_isSkewLatticeIUband_wk`, `not_hasLeftAbsorption_m3Op`,
  `instHasSkewLatticeRightAbsorptionM3Op`, `not_isSkewLatticeIUband_m3Op`.
- `\label{t:M3leftbdd}` (ll. 932–957): `instIsLeftBoundedIUbandM3`, `instHasLeftAbsorptionM3`,
  `instIsLeftBoundedIUbandSK`, `instIsRightBoundedIUbandSK`.
- Theorem 2 `\label{t:BAeq}` (l. 1459): `not_hasRightAbsorption_m3`,
  `instHasRightAbsorptionSK`, `not_hasRightAbsorption_wk`, `not_hasRightAbsorption_m3Op`.
- `\label{f:KonAx}` & Definition 5.1 (ll. 1287–1363): `KonikowskaPostulate`,
  `konikowskaEquation`, `konikowskaFinEquations`, `MKAlgebra`, `mkVariety`, `mkCloseds`.
- `\label{t:equivAxioms}` (ll. 1368–1427): `WeakDistAxiom`, `WeakAbsAxiom`, `WeakCommAxiom`,
  `mkBasisFinEquations`, `MKAlgebra.ofBasis`, `satisfies_mkBasisFinEquations_iff_mkAlgebra`,
  `ofEquations_iUband_union_mkBasis_eq_mkVariety`.

## Source notes

- Line 730 writes `1 + x ≈ x` alongside `0 · x ≈ 0` for `M_3`; the dual left-boundedness law is
  `1 + x ≈ 1`, whereas `1 + 0 = 1 ≠ 0` in `M_3` (`not_forall_one_add_eq_m3`).
- In `\label{f:KonAx}` (l. 1350), `(A16')` is printed as `(x + y)z ≈ xy + x^c y z`; the actual De
  Morgan dual of `(A16)` (matching ll. 857, 1357, 1375, 1419) is right-paradistributivity
  `(x + y)z ≈ xz + x^c y z`, whereas `(x + y)z = xy + x^c y z` fails in `M_3` at `(1, 0, 1)`
  (`not_forall_misprinted_a16Dual_m3`).
-/

public section

namespace Papers.arxiv_2503_10816

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Three-Element Identity and Failure Witnesses -/

section ThreeElementIdentities
/-- The three-element McCarthy algebra `M3` is left-distributive. -/
instance instIsLeftDistributiveIUbandM3 : IsLeftDistributiveIUband M3 :=
  ⟨by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl⟩
/-- `M3` fails right-distributivity (`(1 + eps) * 0 ≠ 0 + eps`). -/
theorem not_isRightDistributiveIUband_m3 : ¬ IsRightDistributiveIUband M3 :=
  fun h ↦ absurd (@IsRightDistributiveIUband.add_mul M3 _ h 1 .eps 0) (by decide)
/-- The three-element weak Kleene algebra `WK` is left-distributive. -/
instance instIsLeftDistributiveIUbandWK : IsLeftDistributiveIUband WK :=
  ⟨by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl⟩
/-- The three-element weak Kleene algebra `WK` is right-distributive. -/
instance instIsRightDistributiveIUbandWK : IsRightDistributiveIUband WK :=
  ⟨by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl⟩
/-- The three-element strong Kleene algebra `SK` is left-distributive. -/
instance instIsLeftDistributiveIUbandSK : IsLeftDistributiveIUband SK :=
  ⟨by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl⟩
/-- The three-element strong Kleene algebra `SK` is right-distributive. -/
instance instIsRightDistributiveIUbandSK : IsRightDistributiveIUband SK :=
  ⟨by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl⟩
/-- The mirror McCarthy algebra `M3Op` is right-distributive. -/
instance instIsRightDistributiveIUbandM3Op : IsRightDistributiveIUband M3Op :=
  ⟨by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl⟩
/-- `M3` does not satisfy `1 + x = x` (`1 + 0 = 1 ≠ 0`; instead `1 + x = 1`). -/
theorem not_forall_one_add_eq_m3 : ¬ ∀ x : M3, 1 + x = x := fun h ↦ absurd (h 0) (by decide)
/-- `M3` is right-orthodistributive. -/
instance instIsRightOrthodistributiveM3 : IsRightOrthodistributive M3 := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
/-- `M3` is left-orthodistributive. -/
instance instIsLeftOrthodistributiveM3 : IsLeftOrthodistributive M3 := inferInstance
/-- `M3` is two-sidedly orthodistributive. -/
theorem isOrthodistributive_m3 : IsOrthodistributive M3 := ⟨inferInstance, inferInstance⟩
/-- `M3` is locally complemented (`oneAt x = topAt x`). -/
instance instIsLocallyComplementedM3 : IsLocallyComplemented M3 :=
  ⟨fun x ↦ by rw [oneAt_def, topAt_def]; cases x <;> rfl⟩
/-- `WK` is locally complemented (`oneAt x = topAt x`). -/
instance instIsLocallyComplementedWK : IsLocallyComplemented WK :=
  ⟨fun x ↦ by rw [oneAt_def, topAt_def]; cases x <;> rfl⟩
/-- `SK` is not locally complemented (`oneAt eps = 1 ≠ eps = topAt eps`). -/
theorem not_isLocallyComplemented_sk : ¬ IsLocallyComplemented SK :=
  fun h ↦ absurd (by simpa only [oneAt_def, topAt_def] using
    @IsLocallyComplemented.oneAt_eq_topAt SK _ h .eps) (by decide)
/-- Kleene order inequality `AddLE (botAt x) (topAt y)` in `SK`. -/
theorem SK.botAt_addLE_topAt (x y : SK) : AddLE (botAt x) (topAt y) := by
  rw [addLE_iff, botAt_def, topAt_def]; cases x <;> cases y <;> rfl
/-- `M3` satisfies left-decomposition (`oneAt x * y = x * y + xᶜ * y`). -/
instance instHasLeftDecompositionM3 : HasLeftDecomposition M3 :=
  isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mp
    ⟨inferInstance, inferInstance⟩
/-- `M3` satisfies local-unit commutativity (`oneAt x * oneAt y = oneAt y * oneAt x`). -/
instance instHasLocalUnitCommM3 : HasLocalUnitComm M3 :=
  ⟨fun x y ↦ by rw [oneAt_def, oneAt_def]; cases x <;> cases y <;> rfl⟩
/-- `M3` is left-bounded (`0 * x = 0`). -/
instance instIsLeftBoundedIUbandM3 : IsLeftBoundedIUband M3 := ⟨M3.zero_mul⟩
/-- `M3` satisfies left-absorption (`x * (x + y) = x`). -/
instance instHasLeftAbsorptionM3 : HasLeftAbsorption M3 :=
  hasLeftAbsorption_iff_isLeftBoundedIUband.mpr inferInstance
/-- `M3` fails Theorem 2 right-absorption `(x + y) * x = x` (`\label{t:BAeq}`, l. 1459),
witnessed by `(0 + eps) * 0 = eps ≠ 0`. -/
theorem not_hasRightAbsorption_m3 : ¬ HasRightAbsorption M3 :=
  fun h ↦ absurd (@HasRightAbsorption.add_mul_self M3 _ h 0 .eps) (by decide)
/-- `M3` fails skew-lattice right-absorption `(x + y) * y = y` (`\label{eq:abs}`, l. 924),
witnessed by `(M3.eps + 1) * 1 = M3.eps ≠ 1` (`McCarthy_algebras.tex:929`). -/
theorem not_hasSkewLatticeRightAbsorption_m3 : ¬ HasSkewLatticeRightAbsorption M3 :=
  fun h ↦ absurd (@HasSkewLatticeRightAbsorption.add_mul_self M3 _ h .eps 1) (by decide)
/-- `M3` is not a skew-lattice i-uband (`\label{eq:abs}`, ll. 920–929). -/
theorem not_isSkewLatticeIUband_m3 : ¬ IsSkewLatticeIUband M3 :=
  fun h ↦ not_hasSkewLatticeRightAbsorption_m3 h.toHasSkewLatticeRightAbsorption
/-- `SK` satisfies left-absorption (`x * (x + y) = x`). -/
instance instHasLeftAbsorptionSK : HasLeftAbsorption SK := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
/-- `SK` satisfies Theorem 2 right-absorption `(x + y) * x = x` (`\label{t:BAeq}`, l. 1459). -/
instance instHasRightAbsorptionSK : HasRightAbsorption SK := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
/-- `SK` satisfies skew-lattice right-absorption `(x + y) * y = y` (`\label{eq:abs}`, l. 924). -/
instance instHasSkewLatticeRightAbsorptionSK : HasSkewLatticeRightAbsorption SK :=
  ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
/-- `SK` is a skew-lattice i-uband (`\label{eq:abs}`, ll. 920–928). -/
instance instIsSkewLatticeIUbandSK : IsSkewLatticeIUband SK where
/-- `SK` is left-bounded (`0 * x = 0`). -/
instance instIsLeftBoundedIUbandSK : IsLeftBoundedIUband SK := ⟨SK.zero_mul⟩
/-- `SK` is right-bounded (`x * 0 = 0`). -/
instance instIsRightBoundedIUbandSK : IsRightBoundedIUband SK := ⟨SK.mul_zero⟩
/-- `WK` fails left-absorption (`0 * (0 + eps) = eps ≠ 0`). -/
theorem not_hasLeftAbsorption_wk : ¬ HasLeftAbsorption WK :=
  fun h ↦ absurd (@HasLeftAbsorption.mul_add_self WK _ h 0 .eps) (by decide)
/-- `WK` fails Theorem 2 right-absorption `(x + y) * x = x` (`\label{t:BAeq}`, l. 1459),
witnessed by `(0 + eps) * 0 = eps ≠ 0`. -/
theorem not_hasRightAbsorption_wk : ¬ HasRightAbsorption WK :=
  fun h ↦ absurd (@HasRightAbsorption.add_mul_self WK _ h 0 .eps) (by decide)
/-- `WK` fails skew-lattice right-absorption `(x + y) * y = y` (`\label{eq:abs}`, ll. 924, 930),
witnessed by `(WK.eps + 1) * 1 = WK.eps ≠ 1`. -/
theorem not_hasSkewLatticeRightAbsorption_wk : ¬ HasSkewLatticeRightAbsorption WK :=
  fun h ↦ absurd (@HasSkewLatticeRightAbsorption.add_mul_self WK _ h .eps 1) (by decide)
/-- `WK` is not a skew-lattice i-uband (`\label{eq:abs}`, ll. 920–930). -/
theorem not_isSkewLatticeIUband_wk : ¬ IsSkewLatticeIUband WK :=
  fun h ↦ not_hasSkewLatticeRightAbsorption_wk h.toHasSkewLatticeRightAbsorption
/-- `M3Op` fails left-absorption (`0 * (0 + M3Op.eps) = M3Op.eps ≠ 0`). -/
theorem not_hasLeftAbsorption_m3Op : ¬ HasLeftAbsorption M3Op :=
  fun h ↦ absurd (@HasLeftAbsorption.mul_add_self M3Op _ h 0 .eps) (by decide)
/-- `M3Op` satisfies skew-lattice right-absorption `(x + y) * y = y` (`\label{eq:abs}`, l. 924),
since `(x + y) * y = y` holds in `M3Op` by left-absorption of `M3`. -/
instance instHasSkewLatticeRightAbsorptionM3Op : HasSkewLatticeRightAbsorption M3Op :=
  ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
/-- `M3Op` is not a skew-lattice i-uband (`\label{eq:abs}`, ll. 920–928). -/
theorem not_isSkewLatticeIUband_m3Op : ¬ IsSkewLatticeIUband M3Op :=
  fun h ↦ not_hasLeftAbsorption_m3Op h.toHasLeftAbsorption
/-- `M3Op` fails Theorem 2 right-absorption `(x + y) * x = x` (`\label{t:BAeq}`, l. 1459),
witnessed by `(1 + M3Op.eps) * 1 = M3Op.eps ≠ 1`. -/
theorem not_hasRightAbsorption_m3Op : ¬ HasRightAbsorption M3Op :=
  fun h ↦ absurd (@HasRightAbsorption.add_mul_self M3Op _ h 1 .eps) (by decide)
end ThreeElementIdentities

/-! ### Konikowska's Postulates and McCarthy–Konikowska Algebras -/

/-- Enumeration of all finitary equational postulates in Konikowska's list (`(A1)`–`(A16')`),
splitting chained three-term identities `(A4)`, `(A4')`, `(A9)`, and `(A9')` into atomic binary
equations. -/
inductive KonikowskaPostulate : Type
  /-- `(A1)`: `(xᶜ)ᶜ ≈ x`. -/ | a1 | /-- `(A2)`: `1ᶜ ≈ 0`. -/ a2
  /-- `(A3)`: `botAt y + (x + y) ≈ botAt x + (y + x)`. -/ | a3
  /-- `(A3')`: `topAt y * (x * y) ≈ topAt x * (y * x)`. -/ | a3Dual
  /-- `(A4)` first: `x + y ≈ x + xᶜ * y`. -/ | a4a
  /-- `(A4')` first: `x * y ≈ x * (xᶜ + y)`. -/ | a4aDual
  /-- `(A4)` second: `x + xᶜ * y ≈ xᶜ * y + x`. -/ | a4b
  /-- `(A4')` second: `x * (xᶜ + y) ≈ (xᶜ + y) * x`. -/ | a4bDual
  /-- `(A5)`: `(x + y) + x ≈ x + y`. -/ | a5 | /-- `(A5')`: `(x * y) * x ≈ x * y`. -/ a5Dual
  /-- `(A6)`: `x ≈ x + x * y`. -/ | a6 | /-- `(A6')`: `x ≈ x * (x + y)`. -/ a6Dual
  /-- `(A7)`: `x + x ≈ x`. -/ | a7 | /-- `(A7')`: `x * x ≈ x`. -/ a7Dual
  /-- `(A8)`: `1 + x ≈ 1`. -/ | a8 | /-- `(A8')`: `0 * x ≈ 0`. -/ a8Dual
  /-- `(A9)` left: `0 + x ≈ x`. -/ | a9a | /-- `(A9')` left: `1 * x ≈ x`. -/ a9aDual
  /-- `(A9)` right: `x + 0 ≈ x`. -/ | a9b | /-- `(A9')` right: `x * 1 ≈ x`. -/ a9bDual
  /-- `(A10)`: `topAt x ≈ xᶜ + x`. -/ | a10 | /-- `(A10')`: `botAt x ≈ xᶜ * x`. -/ a10Dual
  /-- `(A11)`: `topAt x + 1 ≈ topAt x`. -/ | a11 | /-- `(A11')`: `botAt x * 0 ≈ botAt x`. -/ a11Dual
  /-- `(A12)`: `x ≈ topAt x * x`. -/ | a12 | /-- `(A12')`: `x ≈ botAt x + x`. -/ a12Dual
  /-- `(A13)`: `(x + y)ᶜ ≈ xᶜ * yᶜ`. -/ | a13 | /-- `(A13')`: `(x * y)ᶜ ≈ xᶜ + yᶜ`. -/ a13Dual
  /-- `(A14)`: `x + (y + z) ≈ (x + y) + z`. -/ | a14
  /-- `(A14')`: `x * (y * z) ≈ (x * y) * z`. -/ | a14Dual
  /-- `(A15)`: `x + y * z ≈ (x + y) * (x + z)`. -/ | a15
  /-- `(A15')`: `x * (y + z) ≈ x * y + x * z`. -/ | a15Dual
  /-- `(A16)`: `x * y + z ≈ (x + z) * (xᶜ + y + z)`. -/ | a16
  /-- `(A16')`: `(x + y) * z ≈ x * z + xᶜ * y * z`. -/ | a16Dual
  deriving DecidableEq

/-- De Morgan duality involution on `KonikowskaPostulate`, pairing `(A#) ↔ (A#')` for `# ≥ 3`
while fixing `(A1)` and `(A2)`. -/
def KonikowskaPostulate.dual : KonikowskaPostulate → KonikowskaPostulate
  | .a1 => .a1 | .a2 => .a2 | .a3 => .a3Dual | .a3Dual => .a3
  | .a4a => .a4aDual | .a4aDual => .a4a | .a4b => .a4bDual | .a4bDual => .a4b
  | .a5 => .a5Dual | .a5Dual => .a5 | .a6 => .a6Dual | .a6Dual => .a6
  | .a7 => .a7Dual | .a7Dual => .a7 | .a8 => .a8Dual | .a8Dual => .a8
  | .a9a => .a9aDual | .a9aDual => .a9a | .a9b => .a9bDual | .a9bDual => .a9b
  | .a10 => .a10Dual | .a10Dual => .a10 | .a11 => .a11Dual | .a11Dual => .a11
  | .a12 => .a12Dual | .a12Dual => .a12 | .a13 => .a13Dual | .a13Dual => .a13
  | .a14 => .a14Dual | .a14Dual => .a14 | .a15 => .a15Dual | .a15Dual => .a15
  | .a16 => .a16Dual | .a16Dual => .a16

/-- `KonikowskaPostulate.dual` is an involution. -/
@[simp] theorem KonikowskaPostulate.dual_dual (p : KonikowskaPostulate) : p.dual.dual = p := by
  cases p <;> rfl

/-- Finitary `iUbandLang` equation associated to each `KonikowskaPostulate`. -/
def konikowskaEquation : KonikowskaPostulate → iUbandLang.FinEquation
  | .a1 => ⟨1, complTerm (complTerm (.var 0)), .var 0⟩ | .a2 => ⟨0, complTerm oneTerm, zeroTerm⟩
  | .a3 => ⟨2, addTerm (botAtTerm (.var 1)) (addTerm (.var 0) (.var 1)),
      addTerm (botAtTerm (.var 0)) (addTerm (.var 1) (.var 0))⟩
  | .a3Dual => ⟨2, mulTerm (topAtTerm (.var 1)) (mulTerm (.var 0) (.var 1)),
      mulTerm (topAtTerm (.var 0)) (mulTerm (.var 1) (.var 0))⟩
  | .a4a => ⟨2, addTerm (.var 0) (.var 1), addTerm (.var 0) (mulTerm (complTerm (.var 0)) (.var 1))⟩
  | .a4aDual =>
    ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 0) (addTerm (complTerm (.var 0)) (.var 1))⟩
  | .a4b => ⟨2, addTerm (.var 0) (mulTerm (complTerm (.var 0)) (.var 1)),
      addTerm (mulTerm (complTerm (.var 0)) (.var 1)) (.var 0)⟩
  | .a4bDual => ⟨2, mulTerm (.var 0) (addTerm (complTerm (.var 0)) (.var 1)),
      mulTerm (addTerm (complTerm (.var 0)) (.var 1)) (.var 0)⟩
  | .a5 => ⟨2, addTerm (addTerm (.var 0) (.var 1)) (.var 0), addTerm (.var 0) (.var 1)⟩
  | .a5Dual => ⟨2, mulTerm (mulTerm (.var 0) (.var 1)) (.var 0), mulTerm (.var 0) (.var 1)⟩
  | .a6 => ⟨2, .var 0, addTerm (.var 0) (mulTerm (.var 0) (.var 1))⟩
  | .a6Dual => ⟨2, .var 0, mulTerm (.var 0) (addTerm (.var 0) (.var 1))⟩
  | .a7 => ⟨1, addTerm (.var 0) (.var 0), .var 0⟩
  | .a7Dual => ⟨1, mulTerm (.var 0) (.var 0), .var 0⟩
  | .a8 => ⟨1, addTerm oneTerm (.var 0), oneTerm⟩
  | .a8Dual => ⟨1, mulTerm zeroTerm (.var 0), zeroTerm⟩
  | .a9a => ⟨1, addTerm zeroTerm (.var 0), .var 0⟩
  | .a9aDual => ⟨1, mulTerm oneTerm (.var 0), .var 0⟩
  | .a9b => ⟨1, addTerm (.var 0) zeroTerm, .var 0⟩
  | .a9bDual => ⟨1, mulTerm (.var 0) oneTerm, .var 0⟩
  | .a10 => ⟨1, topAtTerm (.var 0), addTerm (complTerm (.var 0)) (.var 0)⟩
  | .a10Dual => ⟨1, botAtTerm (.var 0), mulTerm (complTerm (.var 0)) (.var 0)⟩
  | .a11 => ⟨1, addTerm (topAtTerm (.var 0)) oneTerm, topAtTerm (.var 0)⟩
  | .a11Dual => ⟨1, mulTerm (botAtTerm (.var 0)) zeroTerm, botAtTerm (.var 0)⟩
  | .a12 => ⟨1, .var 0, mulTerm (topAtTerm (.var 0)) (.var 0)⟩
  | .a12Dual => ⟨1, .var 0, addTerm (botAtTerm (.var 0)) (.var 0)⟩
  | .a13 => ⟨2, complTerm (addTerm (.var 0) (.var 1)),
      mulTerm (complTerm (.var 0)) (complTerm (.var 1))⟩
  | .a13Dual => ⟨2, complTerm (mulTerm (.var 0) (.var 1)),
      addTerm (complTerm (.var 0)) (complTerm (.var 1))⟩
  | .a14 => ⟨3, addTerm (.var 0) (addTerm (.var 1) (.var 2)),
      addTerm (addTerm (.var 0) (.var 1)) (.var 2)⟩
  | .a14Dual => ⟨3, mulTerm (.var 0) (mulTerm (.var 1) (.var 2)),
      mulTerm (mulTerm (.var 0) (.var 1)) (.var 2)⟩
  | .a15 => ⟨3, addTerm (.var 0) (mulTerm (.var 1) (.var 2)),
      mulTerm (addTerm (.var 0) (.var 1)) (addTerm (.var 0) (.var 2))⟩
  | .a15Dual => ⟨3, mulTerm (.var 0) (addTerm (.var 1) (.var 2)),
      addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 0) (.var 2))⟩
  | .a16 => ⟨3, addTerm (mulTerm (.var 0) (.var 1)) (.var 2),
      mulTerm (addTerm (.var 0) (.var 2))
        (addTerm (addTerm (complTerm (.var 0)) (.var 1)) (.var 2))⟩
  | .a16Dual => ⟨3, mulTerm (addTerm (.var 0) (.var 1)) (.var 2),
      addTerm (mulTerm (.var 0) (.var 2))
        (mulTerm (mulTerm (complTerm (.var 0)) (.var 1)) (.var 2))⟩

/-- Equation-level unfolding of `konikowskaEquation`. -/
theorem konikowskaEquation_def (p : KonikowskaPostulate) :
    konikowskaEquation p = match p with
      | .a1 => ⟨1, complTerm (complTerm (.var 0)), .var 0⟩
      | .a2 => ⟨0, complTerm oneTerm, zeroTerm⟩
      | .a3 => ⟨2, addTerm (botAtTerm (.var 1)) (addTerm (.var 0) (.var 1)),
          addTerm (botAtTerm (.var 0)) (addTerm (.var 1) (.var 0))⟩
      | .a3Dual => ⟨2, mulTerm (topAtTerm (.var 1)) (mulTerm (.var 0) (.var 1)),
          mulTerm (topAtTerm (.var 0)) (mulTerm (.var 1) (.var 0))⟩
      | .a4a =>
        ⟨2, addTerm (.var 0) (.var 1), addTerm (.var 0) (mulTerm (complTerm (.var 0)) (.var 1))⟩
      | .a4aDual =>
        ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 0) (addTerm (complTerm (.var 0)) (.var 1))⟩
      | .a4b => ⟨2, addTerm (.var 0) (mulTerm (complTerm (.var 0)) (.var 1)),
          addTerm (mulTerm (complTerm (.var 0)) (.var 1)) (.var 0)⟩
      | .a4bDual => ⟨2, mulTerm (.var 0) (addTerm (complTerm (.var 0)) (.var 1)),
          mulTerm (addTerm (complTerm (.var 0)) (.var 1)) (.var 0)⟩
      | .a5 => ⟨2, addTerm (addTerm (.var 0) (.var 1)) (.var 0), addTerm (.var 0) (.var 1)⟩
      | .a5Dual => ⟨2, mulTerm (mulTerm (.var 0) (.var 1)) (.var 0), mulTerm (.var 0) (.var 1)⟩
      | .a6 => ⟨2, .var 0, addTerm (.var 0) (mulTerm (.var 0) (.var 1))⟩
      | .a6Dual => ⟨2, .var 0, mulTerm (.var 0) (addTerm (.var 0) (.var 1))⟩
      | .a7 => ⟨1, addTerm (.var 0) (.var 0), .var 0⟩
      | .a7Dual => ⟨1, mulTerm (.var 0) (.var 0), .var 0⟩
      | .a8 => ⟨1, addTerm oneTerm (.var 0), oneTerm⟩
      | .a8Dual => ⟨1, mulTerm zeroTerm (.var 0), zeroTerm⟩
      | .a9a => ⟨1, addTerm zeroTerm (.var 0), .var 0⟩
      | .a9aDual => ⟨1, mulTerm oneTerm (.var 0), .var 0⟩
      | .a9b => ⟨1, addTerm (.var 0) zeroTerm, .var 0⟩
      | .a9bDual => ⟨1, mulTerm (.var 0) oneTerm, .var 0⟩
      | .a10 => ⟨1, topAtTerm (.var 0), addTerm (complTerm (.var 0)) (.var 0)⟩
      | .a10Dual => ⟨1, botAtTerm (.var 0), mulTerm (complTerm (.var 0)) (.var 0)⟩
      | .a11 => ⟨1, addTerm (topAtTerm (.var 0)) oneTerm, topAtTerm (.var 0)⟩
      | .a11Dual => ⟨1, mulTerm (botAtTerm (.var 0)) zeroTerm, botAtTerm (.var 0)⟩
      | .a12 => ⟨1, .var 0, mulTerm (topAtTerm (.var 0)) (.var 0)⟩
      | .a12Dual => ⟨1, .var 0, addTerm (botAtTerm (.var 0)) (.var 0)⟩
      | .a13 => ⟨2, complTerm (addTerm (.var 0) (.var 1)),
          mulTerm (complTerm (.var 0)) (complTerm (.var 1))⟩
      | .a13Dual => ⟨2, complTerm (mulTerm (.var 0) (.var 1)),
          addTerm (complTerm (.var 0)) (complTerm (.var 1))⟩
      | .a14 => ⟨3, addTerm (.var 0) (addTerm (.var 1) (.var 2)),
          addTerm (addTerm (.var 0) (.var 1)) (.var 2)⟩
      | .a14Dual => ⟨3, mulTerm (.var 0) (mulTerm (.var 1) (.var 2)),
          mulTerm (mulTerm (.var 0) (.var 1)) (.var 2)⟩
      | .a15 => ⟨3, addTerm (.var 0) (mulTerm (.var 1) (.var 2)),
          mulTerm (addTerm (.var 0) (.var 1)) (addTerm (.var 0) (.var 2))⟩
      | .a15Dual => ⟨3, mulTerm (.var 0) (addTerm (.var 1) (.var 2)),
          addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 0) (.var 2))⟩
      | .a16 => ⟨3, addTerm (mulTerm (.var 0) (.var 1)) (.var 2),
          mulTerm (addTerm (.var 0) (.var 2))
            (addTerm (addTerm (complTerm (.var 0)) (.var 1)) (.var 2))⟩
      | .a16Dual => ⟨3, mulTerm (addTerm (.var 0) (.var 1)) (.var 2),
          addTerm (mulTerm (.var 0) (.var 2))
            (mulTerm (mulTerm (complTerm (.var 0)) (.var 1)) (.var 2))⟩ := by rfl

/-- Counterexample in `M3` (`x = 1, y = 0, z = 1`) to the misprinted formula
`(x + y) * z = x * y + xᶜ * y * z` in place of `(A16')`. -/
theorem not_forall_misprinted_a16Dual_m3 :
    ¬ ∀ x y z : M3, (x + y) * z = x * y + xᶜ * y * z := fun h ↦ absurd (h 1 0 1) (by decide)

/-- The set of all finitary `iUbandLang` equations in Konikowska's postulate list. -/
def konikowskaFinEquations : Set iUbandLang.FinEquation := Set.range konikowskaEquation
theorem konikowskaFinEquations_def :
    konikowskaFinEquations = Set.range konikowskaEquation := by rfl
@[simp, grind =] theorem mem_konikowskaFinEquations_iff {eq : iUbandLang.FinEquation} :
    eq ∈ konikowskaFinEquations ↔ ∃ p : KonikowskaPostulate, konikowskaEquation p = eq := by rfl

/-- Syntactic De Morgan dual of a finitary `iUbandLang` equation. -/
def deMorganDualFinEquation (eq : iUbandLang.FinEquation) : iUbandLang.FinEquation :=
  ⟨eq.1, deMorganDualTerm eq.2.1, deMorganDualTerm eq.2.2⟩
theorem deMorganDualFinEquation_def (eq : iUbandLang.FinEquation) :
    deMorganDualFinEquation eq = ⟨eq.1, deMorganDualTerm eq.2.1, deMorganDualTerm eq.2.2⟩ := by rfl

/-- Syntactic De Morgan duality pairing `(A#) ↔ (A#')` for every postulate `p ≠ .a2`. -/
@[simp] theorem konikowskaEquation_dual_of_ne_a2 {p : KonikowskaPostulate} (hp : p ≠ .a2) :
    konikowskaEquation p.dual = deMorganDualFinEquation (konikowskaEquation p) := by
  cases p <;> try exact absurd rfl hp
  all_goals
    simp only [KonikowskaPostulate.dual, konikowskaEquation, deMorganDualFinEquation,
      deMorganDualTerm_var, deMorganDualTerm_zeroTerm, deMorganDualTerm_oneTerm,
      deMorganDualTerm_complTerm, deMorganDualTerm_addTerm, deMorganDualTerm_mulTerm,
      deMorganDualTerm_topAtTerm, deMorganDualTerm_botAtTerm]

/-- Over any `IMonoid A`, satisfaction of `konikowskaEquation p.dual` is equivalent to
satisfaction of `konikowskaEquation p`. -/
theorem satisfies_konikowska_dual_iff {A : Type*} [IMonoid A] [iUbandLang.Structure A]
    [CompatibleIMonoidStructure A] (p : KonikowskaPostulate) :
    iUbandLang.SatisfiesEquation A (konikowskaEquation p.dual).2.1
        (konikowskaEquation p.dual).2.2 ↔
      iUbandLang.SatisfiesEquation A (konikowskaEquation p).2.1 (konikowskaEquation p).2.2 := by
  have hstr : @instStructureIMonoid A _ = ‹iUbandLang.Structure A› :=
    iUbandLang_structure_eq_of_compatible _ _
  subst hstr
  by_cases hp : p = .a2
  · subst hp; rfl
  · rw [konikowskaEquation_dual_of_ne_a2 hp, deMorganDualFinEquation_def]
    exact (satisfiesEquation_deMorganDualTerm_iff _ _).symm

/-- A *McCarthy–Konikowska algebra* (*MK-algebra*) is an `IUband` satisfying all of Konikowska's
postulates over `iUbandLang`. -/
class MKAlgebra (A : Type*) [IUband A] : Prop where
  /-- Every `KonikowskaPostulate` holds equationally in `A`. -/
  satisfies_konikowska (p : KonikowskaPostulate) :
    iUbandLang.SatisfiesEquation A (konikowskaEquation p).2.1 (konikowskaEquation p).2.2

/-- Characterization of `MKAlgebra A` via satisfaction of `konikowskaFinEquations` under any
`CompatibleIMonoidStructure A`. -/
theorem satisfies_konikowskaFinEquations_iff_mkAlgebra {A : Type*} [IUband A]
    [str : iUbandLang.Structure A] [CompatibleIMonoidStructure A] :
    (∀ eq ∈ konikowskaFinEquations, iUbandLang.SatisfiesEquation A eq.2.1 eq.2.2) ↔
      MKAlgebra A := by
  have hstr : @instStructureIMonoid A _ = str := iUbandLang_structure_eq_of_compatible _ _
  subst hstr
  exact ⟨fun h ↦ ⟨fun p ↦ h _ ⟨p, rfl⟩⟩,
    fun h _ ⟨p, hp⟩ ↦ hp ▸ @MKAlgebra.satisfies_konikowska A _ h p⟩

/-! ### Deductively Closed Equational Varieties (`Variety.ofEquations`, `mkVariety`, `mkCloseds`) -/

/-- Deductively closed `iUbandLang.Variety` generated by a set of finitary equations `E`. -/
def Variety.ofEquations (E : Set iUbandLang.FinEquation) : iUbandLang.Variety :=
  ⟨{e : iUbandLang.FinEquation | iUbandLang.Derives E e.2.1 e.2.2}⟩
theorem Variety.ofEquations_def (E : Set iUbandLang.FinEquation) :
    Variety.ofEquations E =
      ⟨{e : iUbandLang.FinEquation | iUbandLang.Derives E e.2.1 e.2.2}⟩ := by rfl
@[simp, grind =] theorem Variety.mem_ofEquations_iff {E : Set iUbandLang.FinEquation}
    {e : iUbandLang.FinEquation} :
    e ∈ (Variety.ofEquations E).equations ↔ iUbandLang.Derives E e.2.1 e.2.2 := by rfl
@[grind =] theorem Variety.ofEquations_models_iff (E : Set iUbandLang.FinEquation)
    (M : Type w) [iUbandLang.Structure M] :
    (Variety.ofEquations E).Models M ↔ ∀ e ∈ E, iUbandLang.SatisfiesEquation M e.2.1 e.2.2 :=
  ⟨fun h e he ↦ h e (Derives.of_mem_self he), fun hM _ hd ↦ hd.sound hM⟩
@[simp] theorem Variety.modelsFinEquations_ofEquations (E : Set iUbandLang.FinEquation) :
    iUbandLang.modelsFinEquations.{0, 0, w} (Variety.ofEquations E).equations =
      iUbandLang.modelsFinEquations.{0, 0, w} E := by
  ext B; exact Variety.ofEquations_models_iff E B

/-- Two equation sets generate the same `Variety.ofEquations` iff they have the same `w`-small
models. -/
theorem Variety.ofEquations_eq_iff_modelsFinEquations_eq {E₁ E₂ : Set iUbandLang.FinEquation} :
    Variety.ofEquations E₁ = Variety.ofEquations E₂ ↔
      iUbandLang.modelsFinEquations.{0, 0, w} E₁ =
        iUbandLang.modelsFinEquations.{0, 0, w} E₂ := by
  rw [FirstOrder.Language.Variety.ext_iff, Set.ext_iff]
  simp only [Variety.mem_ofEquations_iff, derives_fin_iff_forall_modelsFinEquations_zero.{w}]
  exact ⟨fun h ↦ Set.Subset.antisymm
      (fun A hA e he ↦ (h e).mpr (fun B hB ↦ mem_modelsFinEquations_iff.mp hB e he) A hA)
      (fun A hA e he ↦ (h e).mp (fun B hB ↦ mem_modelsFinEquations_iff.mp hB e he) A hA),
    fun hEq e ↦ by rw [hEq]⟩

/-- Realize an `iUbandLang.Variety` as a closed element of `iUbandLang.hspClosureOperator`. -/
def Variety.toHSPCloseds (V : iUbandLang.Variety) :
    (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds :=
  ⟨iUbandLang.modelsFinEquations.{0, 0, w} V.equations,
   iUbandLang.classHSP_modelsFinEquations V.equations⟩
theorem Variety.toHSPCloseds_def (V : iUbandLang.Variety) :
    (Variety.toHSPCloseds.{w} V : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations.{0, 0, w} V.equations := by rfl
@[simp, grind =] theorem Variety.mem_toHSPCloseds_iff {V : iUbandLang.Variety}
    {B : Bundled.{w} iUbandLang.Structure} :
    B ∈ (Variety.toHSPCloseds.{w} V : Set (Bundled.{w} iUbandLang.Structure)) ↔ V.Models B := by
  rfl

/-- The equational variety `MK` of McCarthy–Konikowska algebras over `iUbandLang`. -/
def mkVariety : iUbandLang.Variety :=
  Variety.ofEquations (iUbandFinEquations ∪ konikowskaFinEquations)
theorem mkVariety_def :
    mkVariety = Variety.ofEquations (iUbandFinEquations ∪ konikowskaFinEquations) := by rfl

/-- The variety `MK` as a closed element of `iUbandLang.hspClosureOperator.{0, 0, w}`. -/
def mkCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds :=
  Variety.toHSPCloseds.{w} mkVariety
theorem mkCloseds_def : mkCloseds.{w} = Variety.toHSPCloseds.{w} mkVariety := by rfl

/-- Underlying model class of `mkCloseds`. -/
theorem coe_mkCloseds :
    (mkCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations.{0, 0, w} (iUbandFinEquations ∪ konikowskaFinEquations) := by
  rw [mkCloseds_def, Variety.toHSPCloseds_def, mkVariety_def,
    Variety.modelsFinEquations_ofEquations]

/-- `mkCloseds` is a subvariety of `iUbandCloseds`. -/
theorem mkCloseds_le_iUbandCloseds : mkCloseds.{w} ≤ iUbandCloseds.{w} := by
  change (mkCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) ⊆
    (iUbandCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure))
  rw [coe_mkCloseds, iUbandCloseds_def, iUbandVariety_def]
  exact modelsFinEquations_anti Set.subset_union_left

/-- On any `[IUband M]` with a compatible `iUbandLang.Structure`, `Bundled.of M ∈ mkCloseds` iff
`MKAlgebra M`. -/
@[simp, grind =] theorem bundled_mem_mkCloseds_iff (M : Type w) [IUband M]
    [iUbandLang.Structure M] [CompatibleIMonoidStructure M] :
    Bundled.of (c := iUbandLang.Structure) M ∈
        (mkCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) ↔
      MKAlgebra M := by
  rw [coe_mkCloseds, mem_modelsFinEquations_iff]
  refine ⟨fun h ↦ satisfies_konikowskaFinEquations_iff_mkAlgebra.mp
      (fun eq heq ↦ h eq (Or.inr heq)),
    fun h eq heq ↦ heq.elim
      (fun hi ↦ mem_modelsFinEquations_iff.mp (bundled_mem_iUbandVariety M) eq hi)
      (fun hk ↦ satisfies_konikowskaFinEquations_iff_mkAlgebra.mpr h eq hk)⟩

/-- Reconstruct `MKAlgebra M` (over `IUband.ofStructure`) from membership of `M` in `mkCloseds`. -/
theorem mkAlgebra_ofStructure (M : Type w) [str : iUbandLang.Structure M]
    (h : Bundled.mk M str ∈ (mkCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure))) :
    @MKAlgebra M (@IUband.ofStructure M str (mkCloseds_le_iUbandCloseds h)) := by
  let inst : IUband M := @IUband.ofStructure M str (mkCloseds_le_iUbandCloseds h)
  have hcomp : @CompatibleIMonoidStructure M inst.toIMonoid str :=
    (@IUband.instStructure_ofStructure M str (mkCloseds_le_iUbandCloseds h)) ▸
      @instCompatibleIMonoidStructure M inst.toIMonoid
  exact (@bundled_mem_mkCloseds_iff M inst str hcomp).mp h

/-- Bundled membership characterization for `mkCloseds`. -/
theorem mem_mkCloseds_iff {B : Bundled.{w} iUbandLang.Structure} :
    B ∈ (mkCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) ↔
      ∃ inst : IUband B, @MKAlgebra B inst ∧ @instStructureIMonoid B inst.toIMonoid = B.str := by
  rcases B with ⟨M, str⟩
  change Bundled.mk M str ∈ (mkCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) ↔
    ∃ inst : IUband M, @MKAlgebra M inst ∧ @instStructureIMonoid M inst.toIMonoid = str
  refine ⟨fun h ↦ ⟨@IUband.ofStructure M str (mkCloseds_le_iUbandCloseds h),
    mkAlgebra_ofStructure M h,
    @IUband.instStructure_ofStructure M str (mkCloseds_le_iUbandCloseds h)⟩, ?_⟩
  rintro ⟨inst, hmk, hstr⟩; subst hstr
  exact (@bundled_mem_mkCloseds_iff M inst (@instStructureIMonoid M inst.toIMonoid)
    (@instCompatibleIMonoidStructure M inst.toIMonoid)).mpr hmk

/-- Konikowska's postulates alone already entail `iUbandFinEquations`, so
`Variety.ofEquations konikowskaFinEquations = mkVariety`. -/
theorem ofEquations_konikowska_eq_mkVariety :
    Variety.ofEquations konikowskaFinEquations = mkVariety := by
  rw [mkVariety_def, Variety.ofEquations_eq_iff_modelsFinEquations_eq.{0}]
  refine Set.Subset.antisymm ?_ (modelsFinEquations_anti Set.subset_union_right)
  rintro ⟨M, str⟩ hM
  let _ : iUbandLang.Structure M := str
  have hk : ∀ p : KonikowskaPostulate,
      iUbandLang.SatisfiesEquation M (konikowskaEquation p).2.1 (konikowskaEquation p).2.2 :=
    fun p ↦ mem_modelsFinEquations_iff.mp hM _ ⟨p, rfl⟩
  have hiu : Bundled.mk M str ∈ iUbandVariety.{0} := by
    rw [iUbandVariety_def, mem_modelsFinEquations_iff, iUbandFinEquations_def]
    rintro eq (rfl | ⟨ax, rfl⟩)
    · exact hk .a7Dual
    · cases ax
      · exact (hk .a14Dual).symm
      · exact hk .a9aDual
      · exact hk .a9bDual
      · exact hk .a1
      · exact (hk .a2).symm
      · refine satisfiesEquation_iff.mpr fun v : Fin 2 → M ↦ ?_
        have h13 := satisfiesEquation_iff.mp (hk .a13) v
        have h1 := satisfiesEquation_iff.mp (hk .a1) ![(addTerm (.var 0) (.var 1)).realize v]
        change (addTerm (.var 0) (.var 1)).realize v =
          (complTerm (mulTerm (complTerm (.var 0)) (complTerm (.var 1)))).realize v
        calc (addTerm (.var 0) (.var 1)).realize v
            = (complTerm (complTerm (.var 0))).realize
                ![(addTerm (.var 0) (.var 1)).realize v] := h1.symm
          _ = (complTerm (complTerm (addTerm (.var 0) (.var 1)))).realize v := by
                simp only [complTerm_def, Term.realize_func]
                exact congrArg (Structure.funMap iUbandComplFunc) (funext fun i ↦ by
                  fin_cases i; exact congrArg _ (funext fun j ↦ by fin_cases j; rfl))
          _ = (complTerm (mulTerm (complTerm (.var 0)) (complTerm (.var 1)))).realize v := by
                simp only [complTerm_def, Term.realize_func]
                exact congrArg (Structure.funMap iUbandComplFunc)
                  (funext fun i ↦ by fin_cases i; exact h13)
  rw [mem_modelsFinEquations_iff]
  rintro eq (hi | hke)
  · exact mem_modelsFinEquations_iff.mp hiu eq hi
  · exact mem_modelsFinEquations_iff.mp hM eq hke

/-! ### Reduced Equational Bases and Derived Identities -/

/-- Choice of weak distributivity postulate(s) for `mkBasisFinEquations`. -/
inductive WeakDistAxiom : Type
  /-- Left-distributivity together with left-decomposition. -/ | leftDistDecomp
  /-- Left-divisibility together with right-orthodistributivity. -/ | leftDivisOrthodist
  /-- Right-paradistributivity `(x + y) * z ≈ x * z + xᶜ * y * z`. -/ | rightParadist
  deriving DecidableEq

/-- Choice of weak absorption postulate for `mkBasisFinEquations`. -/
inductive WeakAbsAxiom : Type
  /-- Left-boundedness `0 * x ≈ 0`. -/ | leftBounded
  /-- Left-absorption `x * (x + y) ≈ x`. -/ | leftAbs
  deriving DecidableEq

/-- Choice of weak commutativity postulate for `mkBasisFinEquations`. -/
inductive WeakCommAxiom : Type
  /-- Local-unit commutativity `oneAt x * oneAt y ≈ oneAt y * oneAt x`. -/ | localUnitComm
  /-- Local commutativity `oneAt y * (x * y) ≈ oneAt x * (y * x)`. -/ | localComm
  /-- Local-unit commutativity with any subset of the four `oneAtTerm` occurrences replaced by
  `topAtTerm`. -/
  | localUnitCommReplace (b₁ b₂ b₃ b₄ : Bool)
  /-- Local commutativity `1_x * (y * x) ≈ 1_y * (x * y)` with either or both `oneAtTerm`
  occurrences replaced by `topAtTerm`. -/
  | localCommReplace (b₁ b₂ : Bool)
  /-- Weak-Kleene commutativity `x * y + y * x ≈ y * x + x * y`. -/ | wkComm
  deriving DecidableEq

/-- Select `topAtTerm t` when `b = true` and `oneAtTerm t` when `b = false`. -/
def oneOrTopAtTerm {α : Type*} (b : Bool) (t : iUbandLang.Term α) : iUbandLang.Term α :=
  if b then topAtTerm t else oneAtTerm t
theorem oneOrTopAtTerm_def {α : Type*} (b : Bool) (t : iUbandLang.Term α) :
    oneOrTopAtTerm b t = if b then topAtTerm t else oneAtTerm t := by rfl
@[simp] theorem realize_oneOrTopAtTerm {α : Type*} {M : Type*} [IMonoid M]
    [iUbandLang.Structure M] [CompatibleIMonoidStructure M] (b : Bool) (t : iUbandLang.Term α)
    (v : α → M) :
    (oneOrTopAtTerm b t).realize v = if b then topAt (t.realize v) else oneAt (t.realize v) := by
  cases b <;> simp [oneOrTopAtTerm_def]

/-- Finitary equations corresponding to a `WeakDistAxiom` choice. -/
def WeakDistAxiom.finEquations : WeakDistAxiom → Set iUbandLang.FinEquation
  | .leftDistDecomp => {leftDistFinEquation, leftDecompFinEquation}
  | .leftDivisOrthodist => {leftDivisFinEquation, rightOrthodistFinEquation}
  | .rightParadist => {rightParadistFinEquation}

/-- Finitary equations corresponding to a `WeakAbsAxiom` choice. -/
def WeakAbsAxiom.finEquations : WeakAbsAxiom → Set iUbandLang.FinEquation
  | .leftBounded => {leftBoundedFinEquation}
  | .leftAbs => {leftAbsFinEquation}

/-- Finitary equation corresponding to a `WeakCommAxiom` choice. -/
def WeakCommAxiom.finEquation : WeakCommAxiom → iUbandLang.FinEquation
  | .localUnitComm => localUnitCommFinEquation
  | .localComm => localCommFinEquation
  | .localUnitCommReplace b₁ b₂ b₃ b₄ =>
    ⟨2, mulTerm (oneOrTopAtTerm b₁ (.var 0)) (oneOrTopAtTerm b₂ (.var 1)),
      mulTerm (oneOrTopAtTerm b₃ (.var 1)) (oneOrTopAtTerm b₄ (.var 0))⟩
  | .localCommReplace b₁ b₂ =>
    ⟨2, mulTerm (oneOrTopAtTerm b₁ (.var 0)) (mulTerm (.var 1) (.var 0)),
      mulTerm (oneOrTopAtTerm b₂ (.var 1)) (mulTerm (.var 0) (.var 1))⟩
  | .wkComm => wkCommFinEquation

/-- Reduced relative equational basis for `MKAlgebra` over `IUband` associated to `(wd, wa, wc)`. -/
def mkBasisFinEquations (wd : WeakDistAxiom) (wa : WeakAbsAxiom) (wc : WeakCommAxiom) :
    Set iUbandLang.FinEquation :=
  wd.finEquations ∪ wa.finEquations ∪ {wc.finEquation}
theorem mkBasisFinEquations_def (wd : WeakDistAxiom) (wa : WeakAbsAxiom) (wc : WeakCommAxiom) :
    mkBasisFinEquations wd wa wc = wd.finEquations ∪ wa.finEquations ∪ {wc.finEquation} := by rfl

/-- Construct `MKAlgebra A` from left-distributivity, left-decomposition, left-boundedness, and
local-unit commutativity. -/
theorem MKAlgebra.ofBasis {A : Type*} [IUband A] [IsLeftDistributiveIUband A]
    [HasLeftDecomposition A] [IsLeftBoundedIUband A] [HasLocalUnitComm A] : MKAlgebra A := by
  have hcomp : IsLocallyComplemented A :=
    (isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr
      inferInstance).2
  have hdiv : IsLeftDivisible A := isLocallyComplemented_iff_isLeftDivisible.mp hcomp
  have habs : HasLeftAbsorption A := hasLeftAbsorption_iff_isLeftBoundedIUband.mpr inferInstance
  have hlcomm : HasLocalComm A := hasLocalUnitComm_iff_hasLocalComm_of_leftDist.mp inferInstance
  have hpara : IsLeftParacommutative A := inferInstance
  have hpdist : IsRightParadistributive A := inferInstance
  have hucoh : HasUnitCoherence A := inferInstance
  have hreg : IsLeftRegularSemigroup A := inferInstance
  have hlunits : HasLocalUnits A := inferInstance
  let eqSat (p : KonikowskaPostulate) :=
    iUbandLang.SatisfiesEquation A (konikowskaEquation p).2.1 (konikowskaEquation p).2.2
  have checkDual (p : KonikowskaPostulate) (h : eqSat p.dual) : eqSat p :=
    (satisfies_konikowska_dual_iff p).mp h
  let mk {n : ℕ} (s t : iUbandLang.Term (Fin n)) (p : KonikowskaPostulate)
      (hp : konikowskaEquation p = ⟨n, s, t⟩)
      (h : ∀ v : Fin n → A, s.realize v = t.realize v) : eqSat p := by
    change iUbandLang.SatisfiesEquation A (konikowskaEquation p).2.1 (konikowskaEquation p).2.2
    rw [hp]
    exact satisfiesEquation_iff.mpr h
  have ha3d : eqSat .a3Dual := mk _ _ .a3Dual (konikowskaEquation_def _) fun v ↦ by
    simp [← IsLocallyComplemented.oneAt_eq_topAt, HasLocalComm.oneAt_mul_mul_comm]
  have ha4ad : eqSat .a4aDual := mk _ _ .a4aDual (konikowskaEquation_def _) fun v ↦ by
    simp [← IsLeftDivisible.mul_eq_mul_compl_add]
  have ha4bd : eqSat .a4bDual := mk _ _ .a4bDual (konikowskaEquation_def _) fun v ↦ by
    simp [← IsLeftDivisible.mul_eq_mul_compl_add, ← IsLeftParacommutative.mul_eq_compl_add_mul]
  have ha5d : eqSat .a5Dual := mk _ _ .a5Dual (konikowskaEquation_def _) fun v ↦ by
    simp [IsLeftRegularSemigroup.mul_mul_self]
  have ha6d : eqSat .a6Dual := mk _ _ .a6Dual (konikowskaEquation_def _) fun v ↦ by
    simp [HasLeftAbsorption.mul_add_self]
  have ha7d : eqSat .a7Dual := mk _ _ .a7Dual (konikowskaEquation_def _) fun v ↦ by
    simp [IsBand.mul_self]
  have ha8d : eqSat .a8Dual := mk _ _ .a8Dual (konikowskaEquation_def _) fun v ↦ by
    simp [IsLeftBoundedIUband.zero_mul]
  have ha9ad : eqSat .a9aDual := mk _ _ .a9aDual (konikowskaEquation_def _) fun v ↦ by simp
  have ha9bd : eqSat .a9bDual := mk _ _ .a9bDual (konikowskaEquation_def _) fun v ↦ by simp
  have ha10 : eqSat .a10 := mk _ _ .a10 (konikowskaEquation_def _) fun v ↦ by
    simp only [realize_topAtTerm, realize_addTerm, realize_complTerm, Term.realize_var]
    calc topAt (v 0) = oneAt (v 0) := (IsLocallyComplemented.oneAt_eq_topAt _).symm
      _ = oneAt (v 0)ᶜ := hasUnitCoherence_iff_oneAt_compl.mp hucoh (v 0)
      _ = topAt (v 0)ᶜ := IsLocallyComplemented.oneAt_eq_topAt _
      _ = (v 0)ᶜ + v 0 := by simp [topAt_def]
  have ha11 : eqSat .a11 := mk _ _ .a11 (konikowskaEquation_def _) fun v ↦ by
    simp [← IsLocallyComplemented.oneAt_eq_topAt, ← oneAt_def, oneAt_oneAt]
  have ha12 : eqSat .a12 := mk _ _ .a12 (konikowskaEquation_def _) fun v ↦ by
    simp [← IsLocallyComplemented.oneAt_eq_topAt, HasLocalUnits.oneAt_mul]
  have ha13 : eqSat .a13 := mk _ _ .a13 (konikowskaEquation_def _) fun v ↦ by
    simp [IMonoid.compl_add]
  have ha14d : eqSat .a14Dual := mk _ _ .a14Dual (konikowskaEquation_def _) fun v ↦ by
    simp [mul_assoc]
  have ha15d : eqSat .a15Dual := mk _ _ .a15Dual (konikowskaEquation_def _) fun v ↦ by
    simp [IsLeftDistributiveIUband.mul_add]
  have ha16d : eqSat .a16Dual := mk _ _ .a16Dual (konikowskaEquation_def _) fun v ↦ by
    simp [IsRightParadistributive.add_mul_eq_mul_add_compl_mul]
  refine ⟨fun p ↦ ?_⟩
  cases p <;> first
    | exact mk _ _ .a1 (konikowskaEquation_def _) fun v ↦ by simp
    | exact mk _ _ .a2 (konikowskaEquation_def _) fun v ↦ by simp
    | exact ha3d | exact checkDual .a3 ha3d
    | exact ha4ad | exact checkDual .a4a ha4ad
    | exact ha4bd | exact checkDual .a4b ha4bd
    | exact ha5d | exact checkDual .a5 ha5d
    | exact ha6d | exact checkDual .a6 ha6d
    | exact ha7d | exact checkDual .a7 ha7d
    | exact ha8d | exact checkDual .a8 ha8d
    | exact ha9ad | exact checkDual .a9a ha9ad
    | exact ha9bd | exact checkDual .a9b ha9bd
    | exact ha10 | exact checkDual .a10Dual ha10
    | exact ha11 | exact checkDual .a11Dual ha11
    | exact ha12 | exact checkDual .a12Dual ha12
    | exact ha13 | exact checkDual .a13Dual ha13
    | exact ha14d | exact checkDual .a14 ha14d
    | exact ha15d | exact checkDual .a15 ha15d
    | exact ha16d | exact checkDual .a16 ha16d

private lemma coreBasis_of_satisfies_mkBasis {A : Type*} [IUband A]
    [iUbandLang.Structure A] [CompatibleIMonoidStructure A]
    {wd : WeakDistAxiom} {wa : WeakAbsAxiom} {wc : WeakCommAxiom}
    (h : ∀ eq ∈ mkBasisFinEquations wd wa wc, iUbandLang.SatisfiesEquation A eq.2.1 eq.2.2) :
    IsLeftDistributiveIUband A ∧ HasLeftDecomposition A ∧
      IsLeftBoundedIUband A ∧ HasLocalUnitComm A := by
  have hwd : ∀ eq ∈ wd.finEquations, iUbandLang.SatisfiesEquation A eq.2.1 eq.2.2 :=
    fun eq heq ↦ h eq (Or.inl (Or.inl heq))
  have hwa : ∀ eq ∈ wa.finEquations, iUbandLang.SatisfiesEquation A eq.2.1 eq.2.2 :=
    fun eq heq ↦ h eq (Or.inl (Or.inr heq))
  have hwc : iUbandLang.SatisfiesEquation A wc.finEquation.2.1 wc.finEquation.2.2 :=
    h wc.finEquation (Or.inr rfl)
  have hDivOrtho : IsLeftDivisible A ∧ IsRightOrthodistributive A := by
    cases wd with
    | leftDistDecomp =>
      have hld : IsLeftDistributiveIUband A :=
        satisfiesEquation_leftDist_iff.mp (hwd _ (Or.inl rfl))
      have hdec : HasLeftDecomposition A :=
        satisfiesEquation_leftDecomp_iff.mp (hwd _ (Or.inr rfl))
      obtain ⟨hortho, hcomp⟩ :=
        isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr hdec
      exact ⟨(@isLocallyComplemented_iff_isLeftDivisible A _ hld).mp hcomp, hortho⟩
    | leftDivisOrthodist =>
      exact ⟨satisfiesEquation_leftDivis_iff.mp (hwd _ (Or.inl rfl)),
        satisfiesEquation_rightOrthodist_iff.mp (hwd _ (Or.inr rfl))⟩
    | rightParadist =>
      have hp : IsRightParadistributive A := satisfiesEquation_rightParadist_iff.mp (hwd _ rfl)
      exact ⟨inferInstance, inferInstance⟩
  obtain ⟨hdiv, hortho⟩ := hDivOrtho
  have hcomp : IsLocallyComplemented A := inferInstance
  have hdec : HasLeftDecomposition A :=
    isRightOrthodistributive_iff_hasLeftDecomposition_of_isLeftDivisible.mp hortho
  have hbdd : IsLeftBoundedIUband A := by
    cases wa with
    | leftBounded => exact satisfiesEquation_leftBounded_iff.mp (hwa _ rfl)
    | leftAbs =>
      have habs : HasLeftAbsorption A := satisfiesEquation_leftAbs_iff.mp (hwa _ rfl)
      exact inferInstance
  have honeOrTop : ∀ (b : Bool) (z : A), (if b then topAt z else oneAt z) = oneAt z :=
    fun b z ↦ by cases b <;> simp [IsLocallyComplemented.oneAt_eq_topAt]
  have hlu : HasLocalUnitComm A := by
    cases wc with
    | localUnitComm => exact satisfiesEquation_localUnitComm_iff.mp hwc
    | localComm =>
      have hlc : HasLocalComm A := satisfiesEquation_localComm_iff.mp hwc
      exact inferInstance
    | localUnitCommReplace b₁ b₂ b₃ b₄ =>
      dsimp only [WeakCommAxiom.finEquation] at hwc
      refine ⟨fun x y ↦ ?_⟩
      simpa only [realize_mulTerm, realize_oneOrTopAtTerm, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, honeOrTop] using
        satisfiesEquation_iff.mp hwc ![x, y]
    | localCommReplace b₁ b₂ =>
      dsimp only [WeakCommAxiom.finEquation] at hwc
      have hlc : HasLocalComm A := ⟨fun x y ↦ by
        simpa only [realize_mulTerm, realize_oneOrTopAtTerm, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, honeOrTop] using
          (satisfiesEquation_iff.mp hwc ![x, y]).symm⟩
      exact inferInstance
    | wkComm =>
      have hwk : HasWkComm A := satisfiesEquation_wkComm_iff.mp hwc
      exact hasLocalUnitComm_of_hasWkComm_of_divis
  exact ⟨isLeftDistributiveIUband_of_localUnitComm_of_divis, hdec, hbdd, hlu⟩

private lemma coreBasis_of_mkAlgebra (A : Type*) [IUband A] [MKAlgebra A] :
    IsLeftDistributiveIUband A ∧ HasLeftDecomposition A ∧
      IsLeftBoundedIUband A ∧ HasLocalUnitComm A := by
  refine coreBasis_of_satisfies_mkBasis
    (wd := .rightParadist) (wa := .leftAbs) (wc := .localCommReplace true true) ?_
  rintro eq ((rfl | rfl) | rfl)
  · exact MKAlgebra.satisfies_konikowska .a16Dual
  · exact (MKAlgebra.satisfies_konikowska .a6Dual).symm
  · exact (MKAlgebra.satisfies_konikowska .a3Dual).symm

section MKAlgebraInstances
variable {A B : Type*} [IUband A] [MKAlgebra A] [IUband B] [MKAlgebra B]
/-- Every `MKAlgebra` is a left-distributive i-uband. -/
instance instIsLeftDistributiveIUbandOfMKAlgebra : IsLeftDistributiveIUband A :=
  (coreBasis_of_mkAlgebra A).1
/-- Every `MKAlgebra` satisfies left-decomposition. -/
instance instHasLeftDecompositionOfMKAlgebra : HasLeftDecomposition A :=
  (coreBasis_of_mkAlgebra A).2.1
/-- Every `MKAlgebra` is left-bounded. -/
instance instIsLeftBoundedIUbandOfMKAlgebra : IsLeftBoundedIUband A :=
  (coreBasis_of_mkAlgebra A).2.2.1
/-- Every `MKAlgebra` satisfies local-unit commutativity. -/
instance instHasLocalUnitCommOfMKAlgebra : HasLocalUnitComm A := (coreBasis_of_mkAlgebra A).2.2.2
/-- Every `MKAlgebra` is a left-regular semigroup. -/
instance instIsLeftRegularSemigroupOfMKAlgebra : IsLeftRegularSemigroup A := inferInstance
/-- Every `MKAlgebra` is locally complemented. -/
instance instIsLocallyComplementedOfMKAlgebra : IsLocallyComplemented A :=
  (isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mpr inferInstance).2
/-- Every `MKAlgebra` satisfies the local-unit laws. -/
instance instHasLocalUnitsOfMKAlgebra : HasLocalUnits A := inferInstance
/-- Every `MKAlgebra` satisfies unit-coherence. -/
instance instHasUnitCoherenceOfMKAlgebra : HasUnitCoherence A := inferInstance
/-- Every `MKAlgebra` satisfies left-coherence. -/
instance instHasLeftCoherenceOfMKAlgebra : HasLeftCoherence A := inferInstance
/-- Every `MKAlgebra` satisfies left-orthocoherence. -/
instance instHasLeftOrthocoherenceOfMKAlgebra : HasLeftOrthocoherence A := inferInstance
/-- Every `MKAlgebra` is left-orthocommutative. -/
instance instIsLeftOrthocommutativeOfMKAlgebra : IsLeftOrthocommutative A := inferInstance
/-- Every `MKAlgebra` is left-paracommutative. -/
instance instIsLeftParacommutativeOfMKAlgebra : IsLeftParacommutative A := inferInstance
/-- Every `MKAlgebra` satisfies dramatic conjugation. -/
instance instHasDramaticConjugationOfMKAlgebra : HasDramaticConjugation A := inferInstance
/-- Every `MKAlgebra` is right-paradistributive. -/
instance instIsRightParadistributiveOfMKAlgebra : IsRightParadistributive A := inferInstance
/-- Every `MKAlgebra` is left-divisible. -/
instance instIsLeftDivisibleOfMKAlgebra : IsLeftDivisible A := inferInstance
/-- Every `MKAlgebra` satisfies left-absorption. -/
instance instHasLeftAbsorptionOfMKAlgebra : HasLeftAbsorption A :=
  hasLeftAbsorption_iff_isLeftBoundedIUband.mpr inferInstance
/-- Every `MKAlgebra` satisfies local commutativity. -/
instance instHasLocalCommOfMKAlgebra : HasLocalComm A :=
  hasLocalUnitComm_iff_hasLocalComm_of_leftDist.mp inferInstance
/-- Every `MKAlgebra` satisfies weak-Kleene commutativity. -/
instance instHasWkCommOfMKAlgebra : HasWkComm A :=
  hasLocalUnitComm_iff_hasWkComm_of_leftDist.mp inferInstance
/-- Terminal `MKAlgebra` structure on `PUnit`. -/
instance instMKAlgebraPUnit : MKAlgebra PUnit.{w + 1} :=
  ⟨fun _ ↦ by
    rw [instStructureIMonoid_punit_eq]
    exact satisfiesEquation_iff.mpr fun _ ↦ Subsingleton.elim _ _⟩
/-- Binary products of `MKAlgebra`s are `MKAlgebra`s. -/
instance instMKAlgebraProd : MKAlgebra (A × B) :=
  ⟨fun p ↦ by
    rw [instStructureIMonoid_prod_eq]
    exact (MKAlgebra.satisfies_konikowska (A := A) p).prod
      (MKAlgebra.satisfies_konikowska (A := B) p)⟩
/-- Indexed direct products of `MKAlgebra`s are `MKAlgebra`s. -/
instance instMKAlgebraPi {ι : Type*} {F : ι → Type*} [∀ i, IUband (F i)]
    [∀ i, MKAlgebra (F i)] : MKAlgebra (∀ i, F i) :=
  ⟨fun p ↦ by
    rw [instStructureIMonoid_pi_eq]
    exact SatisfiesEquation.pi fun i ↦ MKAlgebra.satisfies_konikowska (A := F i) p⟩
/-- Universe lifts of `MKAlgebra`s are `MKAlgebra`s. -/
instance instMKAlgebraULift : MKAlgebra (ULift.{w} A) :=
  ⟨fun p ↦ by
    rw [instStructureIMonoid_ulift_eq]
    exact (Language.Equiv.ulift iUbandLang A).satisfiesEquation_iff.mpr
      (MKAlgebra.satisfies_konikowska (A := A) p)⟩
/-- De Morgan duals of `MKAlgebra`s are `MKAlgebra`s. -/
instance instMKAlgebraDeMorganDual : MKAlgebra (DeMorganDual A) := MKAlgebra.ofBasis

/-- Surjective `iUbandLang`-homomorphic images preserve `MKAlgebra`. -/
theorem MKAlgebra.of_surjective {M N : Type*} [IUband M] [MKAlgebra M] [IUband N]
    [strM : iUbandLang.Structure M] [CompatibleIMonoidStructure M]
    [strN : iUbandLang.Structure N] [CompatibleIMonoidStructure N]
    (f : M →[iUbandLang] N) (hf : Function.Surjective f) : MKAlgebra N := by
  have hM : @instStructureIMonoid M _ = strM := iUbandLang_structure_eq_of_compatible _ _
  have hN : @instStructureIMonoid N _ = strN := iUbandLang_structure_eq_of_compatible _ _
  subst hM; subst hN
  exact ⟨fun p ↦ SatisfiesEquation.of_surjective f hf (MKAlgebra.satisfies_konikowska p)⟩

/-- Injective `iUbandLang`-homomorphisms pull back `MKAlgebra`. -/
theorem MKAlgebra.of_injective {M N : Type*} [IUband M] [MKAlgebra M] [IUband N]
    [strM : iUbandLang.Structure M] [CompatibleIMonoidStructure M]
    [strN : iUbandLang.Structure N] [CompatibleIMonoidStructure N]
    (f : N →[iUbandLang] M) (hf : Function.Injective f) : MKAlgebra N := by
  have hM : @instStructureIMonoid M _ = strM := iUbandLang_structure_eq_of_compatible _ _
  have hN : @instStructureIMonoid N _ = strN := iUbandLang_structure_eq_of_compatible _ _
  subst hM; subst hN
  exact ⟨fun p ↦ SatisfiesEquation.of_injective f hf (MKAlgebra.satisfies_konikowska p)⟩

/-- `iUbandLang`-embeddings pull back `MKAlgebra`. -/
theorem MKAlgebra.of_embedding {M N : Type*} [IUband M] [MKAlgebra M] [IUband N]
    [strM : iUbandLang.Structure M] [CompatibleIMonoidStructure M]
    [strN : iUbandLang.Structure N] [CompatibleIMonoidStructure N]
    (e : N ↪[iUbandLang] M) : MKAlgebra N :=
  MKAlgebra.of_injective e.toHom e.injective

/-- `iUbandLang`-isomorphisms transfer `MKAlgebra`. -/
theorem MKAlgebra.of_equiv {M N : Type*} [IUband M] [MKAlgebra M] [IUband N]
    [strM : iUbandLang.Structure M] [CompatibleIMonoidStructure M]
    [strN : iUbandLang.Structure N] [CompatibleIMonoidStructure N]
    (e : M ≃[iUbandLang] N) : MKAlgebra N :=
  MKAlgebra.of_surjective e.toHom e.surjective
end MKAlgebraInstances

/-- For every choice of `(wd, wa, wc)`, an `IUband A` satisfies `mkBasisFinEquations wd wa wc`
if and only if `A` is an `MKAlgebra`. -/
theorem satisfies_mkBasisFinEquations_iff_mkAlgebra {A : Type*} [IUband A]
    [iUbandLang.Structure A] [CompatibleIMonoidStructure A]
    (wd : WeakDistAxiom) (wa : WeakAbsAxiom) (wc : WeakCommAxiom) :
    (∀ eq ∈ mkBasisFinEquations wd wa wc, iUbandLang.SatisfiesEquation A eq.2.1 eq.2.2) ↔
      MKAlgebra A := by
  refine ⟨fun h ↦ ?_, fun hmk eq heq ↦ ?_⟩
  · obtain ⟨_, _, _, _⟩ := coreBasis_of_satisfies_mkBasis h
    exact MKAlgebra.ofBasis
  · rw [mkBasisFinEquations_def] at heq
    rcases heq with (hwd | hwa) | hwc
    · cases wd with
      | leftDistDecomp =>
        rcases hwd with rfl | rfl
        · exact satisfiesEquation_leftDist_iff.mpr inferInstance
        · exact satisfiesEquation_leftDecomp_iff.mpr inferInstance
      | leftDivisOrthodist =>
        rcases hwd with rfl | rfl
        · exact satisfiesEquation_leftDivis_iff.mpr inferInstance
        · exact satisfiesEquation_rightOrthodist_iff.mpr inferInstance
      | rightParadist =>
        rcases hwd with rfl; exact satisfiesEquation_rightParadist_iff.mpr inferInstance
    · cases wa with
      | leftBounded =>
        rcases hwa with rfl; exact satisfiesEquation_leftBounded_iff.mpr inferInstance
      | leftAbs =>
        rcases hwa with rfl; exact satisfiesEquation_leftAbs_iff.mpr inferInstance
    · rcases hwc with rfl
      cases wc with
      | localUnitComm => exact satisfiesEquation_localUnitComm_iff.mpr inferInstance
      | localComm => exact satisfiesEquation_localComm_iff.mpr inferInstance
      | localUnitCommReplace b₁ b₂ b₃ b₄ =>
        have h1t : ∀ (b : Bool) (z : A), (if b then topAt z else oneAt z) = oneAt z :=
          fun b z ↦ by cases b <;> simp [IsLocallyComplemented.oneAt_eq_topAt]
        dsimp only [WeakCommAxiom.finEquation]
        exact satisfiesEquation_iff.mpr fun v ↦ by
          simp only [realize_mulTerm, realize_oneOrTopAtTerm, Term.realize_var, h1t,
            HasLocalUnitComm.oneAt_mul_comm]
      | localCommReplace b₁ b₂ =>
        have h1t : ∀ (b : Bool) (z : A), (if b then topAt z else oneAt z) = oneAt z :=
          fun b z ↦ by cases b <;> simp [IsLocallyComplemented.oneAt_eq_topAt]
        dsimp only [WeakCommAxiom.finEquation]
        exact satisfiesEquation_iff.mpr fun v ↦ by
          simp only [realize_mulTerm, realize_oneOrTopAtTerm, Term.realize_var, h1t]
          exact HasLocalComm.oneAt_mul_mul_comm (v 1) (v 0)
      | wkComm => exact satisfiesEquation_wkComm_iff.mpr inferInstance

/-- Every reduced equational basis `iUbandFinEquations ∪ mkBasisFinEquations wd wa wc` cuts out
the exact model class `mkCloseds`. -/
theorem modelsFinEquations_iUband_union_mkBasis_eq (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) :
    iUbandLang.modelsFinEquations.{0, 0, w}
        (iUbandFinEquations ∪ mkBasisFinEquations wd wa wc) =
      (mkCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) := by
  ext ⟨M, str⟩
  rw [coe_mkCloseds, mem_modelsFinEquations_iff, mem_modelsFinEquations_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hiu : Bundled.mk M str ∈ iUbandVariety.{w} :=
      mem_modelsFinEquations_iff.mpr fun eq heq ↦ h eq (Or.inl heq)
    let inst : IUband M := @IUband.ofStructure M str hiu
    have hcomp : @CompatibleIMonoidStructure M inst.toIMonoid str :=
      (@IUband.instStructure_ofStructure M str hiu) ▸
        @instCompatibleIMonoidStructure M inst.toIMonoid
    have hmk : @MKAlgebra M inst :=
      (@satisfies_mkBasisFinEquations_iff_mkAlgebra M inst str hcomp wd wa wc).mp
        fun eq heq ↦ h eq (Or.inr heq)
    exact fun eq heq ↦ heq.elim (fun hi ↦ h eq (Or.inl hi))
      (fun hk ↦ (@satisfies_konikowskaFinEquations_iff_mkAlgebra M inst str hcomp).mpr hmk eq hk)
  · have hiu : Bundled.mk M str ∈ iUbandVariety.{w} :=
      mem_modelsFinEquations_iff.mpr fun eq heq ↦ h eq (Or.inl heq)
    let inst : IUband M := @IUband.ofStructure M str hiu
    have hcomp : @CompatibleIMonoidStructure M inst.toIMonoid str :=
      (@IUband.instStructure_ofStructure M str hiu) ▸
        @instCompatibleIMonoidStructure M inst.toIMonoid
    have hmk : @MKAlgebra M inst :=
      (@satisfies_konikowskaFinEquations_iff_mkAlgebra M inst str hcomp).mp
        fun eq heq ↦ h eq (Or.inr heq)
    exact fun eq heq ↦ heq.elim (fun hi ↦ h eq (Or.inl hi))
      (fun hb ↦ (@satisfies_mkBasisFinEquations_iff_mkAlgebra M inst str hcomp wd wa wc).mpr
        hmk eq hb)

/-- Every reduced equational basis `iUbandFinEquations ∪ mkBasisFinEquations wd wa wc` generates
`mkVariety`. -/
theorem ofEquations_iUband_union_mkBasis_eq_mkVariety (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) :
    Variety.ofEquations (iUbandFinEquations ∪ mkBasisFinEquations wd wa wc) = mkVariety := by
  rw [mkVariety_def, Variety.ofEquations_eq_iff_modelsFinEquations_eq.{0},
    modelsFinEquations_iUband_union_mkBasis_eq.{0}, coe_mkCloseds]

/-- Every reduced equational basis `iUbandFinEquations ∪ mkBasisFinEquations wd wa wc` induces
`mkCloseds` in `iUbandLang.hspClosureOperator.{0, 0, w}`. -/
theorem toHSPCloseds_iUband_union_mkBasis_eq_mkCloseds (wd : WeakDistAxiom) (wa : WeakAbsAxiom)
    (wc : WeakCommAxiom) :
    Variety.toHSPCloseds.{w}
        (Variety.ofEquations (iUbandFinEquations ∪ mkBasisFinEquations wd wa wc)) =
      mkCloseds.{w} := by
  rw [ofEquations_iUband_union_mkBasis_eq_mkVariety, mkCloseds_def]

end Papers.arxiv_2503_10816
