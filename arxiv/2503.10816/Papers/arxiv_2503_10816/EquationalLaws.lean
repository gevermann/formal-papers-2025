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

public import Papers.arxiv_2503_10816.Signatures

/-!
# Equational Identity Classes, De Morgan Duals, and First-Order Encodings

This module formalizes the equational identity classes on `IMonoid` and `IUband`, their De Morgan
dual characterizations and `DeMorganDual` preservation instances, their `iUbandLang.FinEquation`
syntactic encodings with satisfaction bridges from Section 4 and Theorem 2 of `arXiv:2503.10816v3`
(*On the structure and theory of McCarthy algebras*), and a 4-element separation between
Theorem 2 right-absorption and skew-lattice right-absorption.

## Main declarations

- `IsLeftDistributiveIUband`, `IsRightDistributiveIUband`, `IsRightOrthodistributive`,
  `IsLeftOrthodistributive`, `IsOrthodistributive`, `HasLocalUnits`, `IsLocallyComplemented`,
  `IsLeftDivisible`, `HasLeftDecomposition`, `IsRightParadistributive`, `HasLocalUnitComm`,
  `HasLocalComm`, `IsLeftBoundedIUband`, `IsRightBoundedIUband`, `HasLeftAbsorption`,
  `HasRightAbsorption`, `HasSkewLatticeRightAbsorption`, `IsSkewLatticeIUband`,
  `HasUnitCoherence`, `HasDramaticConjugation`, `HasLeftCoherence`, `HasWkComm`,
  `IsLeftParacommutative`, `HasLeftOrthocoherence`, `IsLeftOrthocommutative`.
- Dual characterizations (`*_iff_dual`), `DeMorganDual` instances, `FinEquation` encodings
  (`leftDistFinEquation`, ..., `skewLatticeRightAbsFinEquation`, ..., `leftOrthocommFinEquation`),
  and `satisfiesEquation_*_iff` bridges.
- Separation witnesses:
  `exists_iUband_hasLeftAbsorption_hasRightAbsorption_not_hasSkewLatticeRightAbsorption`,
  `exists_iUband_hasLeftAbsorption_hasRightAbsorption_not_isSkewLatticeIUband`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{eq:leftdist}` (ll. 681–685), `\label{eq:orthodist}` & Rem. 4.6 (ll. 699–737),
  `\label{eq:localunits}` (l. 750), `\label{eq:localcomp}` (l. 767), `\label{eq:divis}`
  (l. 781), `\label{eq:localdecomp}` (l. 807), `\label{eq:paradist}` (l. 859),
  `\label{eq:comlocalunits}` (l. 873), `\label{eq:A3}` (l. 890),
  `\label{eq:abs}`–`\label{eq:leftabs}` (ll. 920–956, incl. `HasSkewLatticeRightAbsorption` at
  l. 924 and `IsSkewLatticeIUband` at ll. 920–926), `\label{eq:unitcoh}`–`\label{eq:coherence}`
  (ll. 966–977), `\label{eq:Guz}` (l. 1025), `\label{eq:paracomm}`–`\label{eq:orthocom}`
  (ll. 1064–1071), `\label{t:BAeq}` (l. 1459, `HasRightAbsorption`).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2503_10816

open FirstOrder FirstOrder.Language

/-! ### Section 1: Equational Identity Classes -/
section IdentityClasses
/-- Left-distributivity `x * (y + z) = x * y + x * z` in an `IMonoid`. -/
class IsLeftDistributiveIUband (M : Type*) [IMonoid M] : Prop where
  /-- Left distributivity `x * (y + z) = x * y + x * z`. -/
  mul_add (x y z : M) : x * (y + z) = x * y + x * z
/-- Right-distributivity `(x + y) * z = x * z + y * z` in an `IMonoid`. -/
class IsRightDistributiveIUband (M : Type*) [IMonoid M] : Prop where
  /-- Right distributivity `(x + y) * z = x * z + y * z`. -/
  add_mul (x y z : M) : (x + y) * z = x * z + y * z
/-- Right-orthodistributivity `(x + xᶜ) * y = x * y + xᶜ * y` in an `IMonoid`. -/
class IsRightOrthodistributive (M : Type*) [IMonoid M] : Prop where
  /-- Right-orthodistributivity `(x + xᶜ) * y = x * y + xᶜ * y`. -/
  add_compl_mul (x y : M) : (x + xᶜ) * y = x * y + xᶜ * y
/-- Left-orthodistributivity `x * (y + yᶜ) = x * y + x * yᶜ` in an `IMonoid`. -/
class IsLeftOrthodistributive (M : Type*) [IMonoid M] : Prop where
  /-- Left-orthodistributivity `x * (y + yᶜ) = x * y + x * yᶜ`. -/
  mul_add_compl (x y : M) : x * (y + yᶜ) = x * y + x * yᶜ
/-- Two-sided orthodistributivity in an `IMonoid`. -/
abbrev IsOrthodistributive (M : Type*) [IMonoid M] : Prop :=
  IsLeftOrthodistributive M ∧ IsRightOrthodistributive M
/-- Local-unit laws `oneAt x * x = x` and `x * oneAt x = x` in an `IMonoid`. -/
class HasLocalUnits (M : Type*) [IMonoid M] : Prop where
  /-- Left local-unit absorption `oneAt x * x = x`. -/
  oneAt_mul (x : M) : oneAt x * x = x
  /-- Right local-unit absorption `x * oneAt x = x`. -/
  mul_oneAt (x : M) : x * oneAt x = x
/-- Local complementation `oneAt x = topAt x` in an `IMonoid`. -/
class IsLocallyComplemented (M : Type*) [IMonoid M] : Prop where
  /-- Local complementation `oneAt x = topAt x`. -/
  oneAt_eq_topAt (x : M) : oneAt x = topAt x
/-- Left-divisibility `x * y = x * (xᶜ + y)` in an `IMonoid`. -/
class IsLeftDivisible (M : Type*) [IMonoid M] : Prop where
  /-- Left-divisibility `x * y = x * (xᶜ + y)`. -/
  mul_eq_mul_compl_add (x y : M) : x * y = x * (xᶜ + y)
/-- Left-decomposition `oneAt x * y = x * y + xᶜ * y` in an `IMonoid`. -/
class HasLeftDecomposition (M : Type*) [IMonoid M] : Prop where
  /-- Left-decomposition `oneAt x * y = x * y + xᶜ * y`. -/
  oneAt_mul_eq (x y : M) : oneAt x * y = x * y + xᶜ * y
/-- Right-paradistributivity `(x + y) * z = x * z + xᶜ * y * z` in an `IMonoid`. -/
class IsRightParadistributive (M : Type*) [IMonoid M] : Prop where
  /-- Right-paradistributivity `(x + y) * z = x * z + xᶜ * y * z`. -/
  add_mul_eq_mul_add_compl_mul (x y z : M) : (x + y) * z = x * z + xᶜ * y * z
/-- Local-unit commutativity `oneAt x * oneAt y = oneAt y * oneAt x` in an `IMonoid`. -/
class HasLocalUnitComm (M : Type*) [IMonoid M] : Prop where
  /-- Local-unit commutativity `oneAt x * oneAt y = oneAt y * oneAt x`. -/
  oneAt_mul_comm (x y : M) : oneAt x * oneAt y = oneAt y * oneAt x
/-- Local commutativity `oneAt y * (x * y) = oneAt x * (y * x)` in an `IMonoid`. -/
class HasLocalComm (M : Type*) [IMonoid M] : Prop where
  /-- Local commutativity `oneAt y * (x * y) = oneAt x * (y * x)`. -/
  oneAt_mul_mul_comm (x y : M) : oneAt y * (x * y) = oneAt x * (y * x)
/-- Left-boundedness `0 * x = 0` in an `IMonoid`. -/
class IsLeftBoundedIUband (M : Type*) [IMonoid M] : Prop where
  /-- Left zero annihilation `0 * x = 0`. -/
  zero_mul (x : M) : (0 : M) * x = 0
/-- Right-boundedness `x * 0 = 0` in an `IMonoid`. -/
class IsRightBoundedIUband (M : Type*) [IMonoid M] : Prop where
  /-- Right zero annihilation `x * 0 = 0`. -/
  mul_zero (x : M) : x * (0 : M) = 0
/-- Left-absorption `x * (x + y) = x` in an `IMonoid`. -/
class HasLeftAbsorption (M : Type*) [IMonoid M] : Prop where
  /-- Left-absorption `x * (x + y) = x`. -/
  mul_add_self (x y : M) : x * (x + y) = x
/-- Theorem 2 right-absorption `(x + y) * x = x` (`\label{t:BAeq}`, l. 1459) in an `IMonoid`,
distinct from skew-lattice right-absorption (`HasSkewLatticeRightAbsorption`). -/
class HasRightAbsorption (M : Type*) [IMonoid M] : Prop where
  /-- Theorem 2 right-absorption `(x + y) * x = x`. -/
  add_mul_self (x y : M) : (x + y) * x = x
/-- Skew-lattice right-absorption `(x + y) * y = y` (`\label{eq:abs}`, l. 924) in an `IMonoid`,
distinct from Theorem 2 right-absorption (`HasRightAbsorption`). -/
class HasSkewLatticeRightAbsorption (M : Type*) [IMonoid M] : Prop where
  /-- Skew-lattice right-absorption `(x + y) * y = y`. -/
  add_mul_self (x y : M) : (x + y) * y = y
/-- A skew-lattice `IUband` satisfies left-absorption and skew-lattice right-absorption
(`\label{eq:abs}`, ll. 920–926). -/
class IsSkewLatticeIUband (M : Type*) [IUband M] : Prop extends
    HasLeftAbsorption M, HasSkewLatticeRightAbsorption M
/-- Unit-coherence `oneAt x = (zeroAt x)ᶜ` and `(zeroAt x)ᶜ = oneAt xᶜ` in an `IMonoid`. -/
class HasUnitCoherence (M : Type*) [IMonoid M] : Prop where
  /-- First unit-coherence law `oneAt x = (zeroAt x)ᶜ`. -/
  oneAt_eq_compl_zeroAt (x : M) : oneAt x = (zeroAt x)ᶜ
  /-- Second unit-coherence law `(zeroAt x)ᶜ = oneAt xᶜ`. -/
  compl_zeroAt_eq_oneAt_compl (x : M) : (zeroAt x)ᶜ = oneAt xᶜ
/-- Dramatic conjugation `x * y * xᶜ = zeroAt (x * y)` in an `IMonoid`. -/
class HasDramaticConjugation (M : Type*) [IMonoid M] : Prop where
  /-- Dramatic conjugation `x * y * xᶜ = zeroAt (x * y)`. -/
  mul_mul_compl (x y : M) : x * y * xᶜ = zeroAt (x * y)
/-- Left-coherence `zeroAt x + y = oneAt x * y` in an `IMonoid`. -/
class HasLeftCoherence (M : Type*) [IMonoid M] : Prop where
  /-- Left-coherence `zeroAt x + y = oneAt x * y`. -/
  zeroAt_add_eq_oneAt_mul (x y : M) : zeroAt x + y = oneAt x * y
/-- Weak-Kleene commutativity `x * y + y * x = y * x + x * y` in an `IMonoid`. -/
class HasWkComm (M : Type*) [IMonoid M] : Prop where
  /-- Weak-Kleene commutativity `x * y + y * x = y * x + x * y`. -/
  mul_add_comm (x y : M) : x * y + y * x = y * x + x * y
/-- Left-paracommutativity `x * y = (xᶜ + y) * x` in an `IMonoid`. -/
class IsLeftParacommutative (M : Type*) [IMonoid M] : Prop where
  /-- Left-paracommutativity `x * y = (xᶜ + y) * x`. -/
  mul_eq_compl_add_mul (x y : M) : x * y = (xᶜ + y) * x
/-- Left-orthocoherence `x * y + xᶜ * z = (xᶜ + y) * (x + z)` in an `IMonoid`. -/
class HasLeftOrthocoherence (M : Type*) [IMonoid M] : Prop where
  /-- Left-orthocoherence `x * y + xᶜ * z = (xᶜ + y) * (x + z)`. -/
  mul_add_compl_mul (x y z : M) : x * y + xᶜ * z = (xᶜ + y) * (x + z)
/-- Left-orthocommutativity `x * y + xᶜ * z = xᶜ * z + x * y` in an `IMonoid`. -/
class IsLeftOrthocommutative (M : Type*) [IMonoid M] : Prop where
  /-- Left-orthocommutativity `x * y + xᶜ * z = xᶜ * z + x * y`. -/
  mul_add_compl_mul_comm (x y z : M) : x * y + xᶜ * z = xᶜ * z + x * y
end IdentityClasses

/-! ### Section 2: Projection Lemmas, De Morgan Duals, and `DeMorganDual` Preservation -/

section IdentityDualsAndProjections
variable {M : Type*} [IMonoid M]
/-- Left-distributivity `x * (y + z) = x * y + x * z`. -/
theorem mul_add_of_leftDistributive [IsLeftDistributiveIUband M] (x y z : M) :
    x * (y + z) = x * y + x * z := IsLeftDistributiveIUband.mul_add x y z
/-- Dual left-distributivity `x + y * z = (x + y) * (x + z)`. -/
theorem add_mul_of_leftDistributive [IsLeftDistributiveIUband M] (x y z : M) :
    x + y * z = (x + y) * (x + z) := IMonoid.compl_injective <| by
  rw [IMonoid.compl_add, IMonoid.compl_mul, IMonoid.compl_mul, IMonoid.compl_add,
    IMonoid.compl_add, IsLeftDistributiveIUband.mul_add]
/-- Characterization of `IsLeftDistributiveIUband` via the dual identity. -/
theorem isLeftDistributiveIUband_iff_dual :
    IsLeftDistributiveIUband M ↔ ∀ x y z : M, x + y * z = (x + y) * (x + z) :=
  ⟨fun _ ↦ add_mul_of_leftDistributive, fun h ↦ ⟨fun x y z ↦ IMonoid.compl_injective <| by
    simpa only [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_compl] using h xᶜ yᶜ zᶜ⟩⟩
/-- Every `BooleanIUband B` is a left-distributive i-uband. -/
instance instIsLeftDistributiveIUbandBooleanIUband {B : Type*} [BooleanAlgebra B] :
    IsLeftDistributiveIUband (BooleanIUband B) :=
  ⟨fun x y z ↦ BooleanIUband.ext (inf_sup_left x.ofBool y.ofBool z.ofBool)⟩
/-- `DeMorganDual` preserves `IsLeftDistributiveIUband`. -/
instance instIsLeftDistributiveIUbandDeMorganDual [IsLeftDistributiveIUband M] :
    IsLeftDistributiveIUband (DeMorganDual M) :=
  ⟨fun x y z ↦ add_mul_of_leftDistributive (DeMorganDual.ofDual x)
    (DeMorganDual.ofDual y) (DeMorganDual.ofDual z)⟩
/-- Right-distributivity `(x + y) * z = x * z + y * z`. -/
theorem add_mul_of_rightDistributive [IsRightDistributiveIUband M] (x y z : M) :
    (x + y) * z = x * z + y * z := IsRightDistributiveIUband.add_mul x y z
/-- Dual right-distributivity `x * y + z = (x + z) * (y + z)`. -/
theorem mul_add_of_rightDistributive [IsRightDistributiveIUband M] (x y z : M) :
    x * y + z = (x + z) * (y + z) := IMonoid.compl_injective <| by
  rw [IMonoid.compl_add, IMonoid.compl_mul, IMonoid.compl_mul, IMonoid.compl_add,
    IMonoid.compl_add, IsRightDistributiveIUband.add_mul]
/-- Characterization of `IsRightDistributiveIUband` via the dual identity. -/
theorem isRightDistributiveIUband_iff_dual :
    IsRightDistributiveIUband M ↔ ∀ x y z : M, x * y + z = (x + z) * (y + z) :=
  ⟨fun _ ↦ mul_add_of_rightDistributive, fun h ↦ ⟨fun x y z ↦ IMonoid.compl_injective <| by
    simpa only [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_compl] using h xᶜ yᶜ zᶜ⟩⟩
/-- Every `BooleanIUband B` is a right-distributive i-uband. -/
instance instIsRightDistributiveIUbandBooleanIUband {B : Type*} [BooleanAlgebra B] :
    IsRightDistributiveIUband (BooleanIUband B) :=
  ⟨fun x y z ↦ BooleanIUband.ext (inf_sup_right x.ofBool y.ofBool z.ofBool)⟩
/-- `DeMorganDual` preserves `IsRightDistributiveIUband`. -/
instance instIsRightDistributiveIUbandDeMorganDual [IsRightDistributiveIUband M] :
    IsRightDistributiveIUband (DeMorganDual M) :=
  ⟨fun x y z ↦ mul_add_of_rightDistributive (DeMorganDual.ofDual x)
    (DeMorganDual.ofDual y) (DeMorganDual.ofDual z)⟩

/-- Right-orthodistributivity `(x + xᶜ) * y = x * y + xᶜ * y`. -/
theorem add_compl_mul_of_rightOrthodistributive [IsRightOrthodistributive M] (x y : M) :
    (x + xᶜ) * y = x * y + xᶜ * y := IsRightOrthodistributive.add_compl_mul x y
/-- Dual right-orthodistributivity `x * xᶜ + y = (x + y) * (xᶜ + y)`. -/
theorem mul_compl_add_of_rightOrthodistributive [IsRightOrthodistributive M] (x y : M) :
    x * xᶜ + y = (x + y) * (xᶜ + y) := IMonoid.compl_injective <| by
  rw [IMonoid.compl_add, IMonoid.compl_mul, IMonoid.compl_mul, IMonoid.compl_add,
    IMonoid.compl_add, IsRightOrthodistributive.add_compl_mul]
/-- Right-orthodistributivity expressed via `topAt`. -/
theorem isRightOrthodistributive_iff_topAt :
    IsRightOrthodistributive M ↔ ∀ x y : M, topAt x * y = x * y + xᶜ * y := by
  simp only [topAt_def]; exact ⟨fun h ↦ h.add_compl_mul, fun h ↦ ⟨h⟩⟩
/-- Characterization of `IsRightOrthodistributive` via the dual identity. -/
theorem isRightOrthodistributive_iff_dual :
    IsRightOrthodistributive M ↔ ∀ x y : M, x * xᶜ + y = (x + y) * (xᶜ + y) :=
  ⟨fun _ ↦ mul_compl_add_of_rightOrthodistributive, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_compl] using h xᶜ yᶜ⟩⟩
/-- Every right-distributive `IMonoid` is right-orthodistributive. -/
instance instIsRightOrthodistributiveOfIsRightDistributive [IsRightDistributiveIUband M] :
    IsRightOrthodistributive M := ⟨fun x y ↦ IsRightDistributiveIUband.add_mul x xᶜ y⟩
/-- `DeMorganDual` preserves `IsRightOrthodistributive`. -/
instance instIsRightOrthodistributiveDeMorganDual [IsRightOrthodistributive M] :
    IsRightOrthodistributive (DeMorganDual M) :=
  ⟨fun x y ↦ mul_compl_add_of_rightOrthodistributive (DeMorganDual.ofDual x)
    (DeMorganDual.ofDual y)⟩

/-- Left-orthodistributivity `x * (y + yᶜ) = x * y + x * yᶜ`. -/
theorem mul_add_compl_of_leftOrthodistributive [IsLeftOrthodistributive M] (x y : M) :
    x * (y + yᶜ) = x * y + x * yᶜ := IsLeftOrthodistributive.mul_add_compl x y
/-- Dual left-orthodistributivity `x + y * yᶜ = (x + y) * (x + yᶜ)`. -/
theorem add_mul_compl_of_leftOrthodistributive [IsLeftOrthodistributive M] (x y : M) :
    x + y * yᶜ = (x + y) * (x + yᶜ) := IMonoid.compl_injective <| by
  rw [IMonoid.compl_add, IMonoid.compl_mul, IMonoid.compl_mul, IMonoid.compl_add,
    IMonoid.compl_add, IsLeftOrthodistributive.mul_add_compl]
/-- Left-orthodistributivity expressed via `topAt`. -/
theorem isLeftOrthodistributive_iff_topAt :
    IsLeftOrthodistributive M ↔ ∀ x y : M, x * topAt y = x * y + x * yᶜ := by
  simp only [topAt_def]; exact ⟨fun h ↦ h.mul_add_compl, fun h ↦ ⟨h⟩⟩
/-- Characterization of `IsLeftOrthodistributive` via the dual identity. -/
theorem isLeftOrthodistributive_iff_dual :
    IsLeftOrthodistributive M ↔ ∀ x y : M, x + y * yᶜ = (x + y) * (x + yᶜ) :=
  ⟨fun _ ↦ add_mul_compl_of_leftOrthodistributive, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_compl] using h xᶜ yᶜ⟩⟩
/-- Every left-distributive `IMonoid` is left-orthodistributive. -/
instance instIsLeftOrthodistributiveOfIsLeftDistributive [IsLeftDistributiveIUband M] :
    IsLeftOrthodistributive M := ⟨fun x y ↦ IsLeftDistributiveIUband.mul_add x y yᶜ⟩
/-- `DeMorganDual` preserves `IsLeftOrthodistributive`. -/
instance instIsLeftOrthodistributiveDeMorganDual [IsLeftOrthodistributive M] :
    IsLeftOrthodistributive (DeMorganDual M) :=
  ⟨fun x y ↦ add_mul_compl_of_leftOrthodistributive (DeMorganDual.ofDual x)
    (DeMorganDual.ofDual y)⟩
/-- Dual local-unit identity `zeroAt x + x = x`. -/
theorem zeroAt_add_of_hasLocalUnits [HasLocalUnits M] (x : M) : zeroAt x + x = x :=
  IMonoid.compl_injective <| by
    simpa only [IMonoid.compl_add, compl_zeroAt, IMonoid.compl_compl] using
      HasLocalUnits.oneAt_mul xᶜ
/-- Dual local-unit identity `x + zeroAt x = x`. -/
theorem add_zeroAt_of_hasLocalUnits [HasLocalUnits M] (x : M) : x + zeroAt x = x :=
  IMonoid.compl_injective <| by
    simpa only [IMonoid.compl_add, compl_zeroAt, IMonoid.compl_compl] using
      HasLocalUnits.mul_oneAt xᶜ
/-- Characterization of `HasLocalUnits` via the dual identities. -/
theorem hasLocalUnits_iff_dual :
    HasLocalUnits M ↔ (∀ x : M, zeroAt x + x = x) ∧ (∀ x : M, x + zeroAt x = x) :=
  ⟨fun _ ↦ ⟨zeroAt_add_of_hasLocalUnits, add_zeroAt_of_hasLocalUnits⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨fun x ↦ IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, compl_oneAt, IMonoid.compl_compl] using h₁ xᶜ,
     fun x ↦ IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, compl_oneAt, IMonoid.compl_compl] using h₂ xᶜ⟩⟩
/-- `DeMorganDual` preserves `HasLocalUnits`. -/
instance instHasLocalUnitsDeMorganDual [HasLocalUnits M] : HasLocalUnits (DeMorganDual M) where
  oneAt_mul x := zeroAt_add_of_hasLocalUnits (DeMorganDual.ofDual x)
  mul_oneAt x := add_zeroAt_of_hasLocalUnits (DeMorganDual.ofDual x)
/-- Dual local-complementation identity `zeroAt x = botAt x`. -/
theorem zeroAt_eq_botAt_of_isLocallyComplemented [IsLocallyComplemented M] (x : M) :
    zeroAt x = botAt x := IMonoid.compl_injective <| by
  simpa only [compl_zeroAt, compl_botAt] using IsLocallyComplemented.oneAt_eq_topAt xᶜ
/-- Characterization of `IsLocallyComplemented` via the dual identity `zeroAt x = botAt x`. -/
theorem isLocallyComplemented_iff_dual :
    IsLocallyComplemented M ↔ ∀ x : M, zeroAt x = botAt x :=
  ⟨fun _ ↦ zeroAt_eq_botAt_of_isLocallyComplemented, fun h ↦ ⟨fun x ↦
    IMonoid.compl_injective <| by simpa only [compl_oneAt, compl_topAt] using h xᶜ⟩⟩
/-- `DeMorganDual` preserves `IsLocallyComplemented`. -/
instance instIsLocallyComplementedDeMorganDual [IsLocallyComplemented M] :
    IsLocallyComplemented (DeMorganDual M) :=
  ⟨fun x ↦ zeroAt_eq_botAt_of_isLocallyComplemented (DeMorganDual.ofDual x)⟩
/-- Dual left-divisibility identity `x + y = x + xᶜ * y`. -/
theorem add_eq_add_compl_mul_of_isLeftDivisible [IsLeftDivisible M] (x y : M) :
    x + y = x + xᶜ * y := IMonoid.compl_injective <| by
  simpa only [IMonoid.compl_add, IMonoid.compl_mul] using IsLeftDivisible.mul_eq_mul_compl_add xᶜ yᶜ
/-- Characterization of `IsLeftDivisible` via the dual identity `x + y = x + xᶜ * y`. -/
theorem isLeftDivisible_iff_dual : IsLeftDivisible M ↔ ∀ x y : M, x + y = x + xᶜ * y :=
  ⟨fun _ ↦ add_eq_add_compl_mul_of_isLeftDivisible, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_compl] using h xᶜ yᶜ⟩⟩
/-- `DeMorganDual` preserves `IsLeftDivisible`. -/
instance instIsLeftDivisibleDeMorganDual [IsLeftDivisible M] :
    IsLeftDivisible (DeMorganDual M) :=
  ⟨fun x y ↦ add_eq_add_compl_mul_of_isLeftDivisible (DeMorganDual.ofDual x)
    (DeMorganDual.ofDual y)⟩
/-- Dual left-decomposition identity `zeroAt x + y = (x + y) * (xᶜ + y)`. -/
theorem zeroAt_add_eq_of_hasLeftDecomposition [HasLeftDecomposition M] (x y : M) :
    zeroAt x + y = (x + y) * (xᶜ + y) := IMonoid.compl_injective <| by
  simpa only [IMonoid.compl_add, compl_zeroAt, IMonoid.compl_mul] using
    HasLeftDecomposition.oneAt_mul_eq xᶜ yᶜ
/-- Characterization of `HasLeftDecomposition` via the dual identity. -/
theorem hasLeftDecomposition_iff_dual :
    HasLeftDecomposition M ↔ ∀ x y : M, zeroAt x + y = (x + y) * (xᶜ + y) :=
  ⟨fun _ ↦ zeroAt_add_eq_of_hasLeftDecomposition, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, compl_oneAt, IMonoid.compl_add, IMonoid.compl_compl] using
        h xᶜ yᶜ⟩⟩
/-- `DeMorganDual` preserves `HasLeftDecomposition`. -/
instance instHasLeftDecompositionDeMorganDual [HasLeftDecomposition M] :
    HasLeftDecomposition (DeMorganDual M) :=
  ⟨fun x y ↦ zeroAt_add_eq_of_hasLeftDecomposition (DeMorganDual.ofDual x) (DeMorganDual.ofDual y)⟩
/-- Dual right-paradistributivity identity `x * y + z = (x + z) * (xᶜ + y + z)`. -/
theorem mul_add_eq_add_mul_compl_add_of_isRightParadistributive [IsRightParadistributive M]
    (x y z : M) : x * y + z = (x + z) * (xᶜ + y + z) := IMonoid.compl_injective <| by
  simpa only [IMonoid.compl_add, IMonoid.compl_mul, IMonoid.add_assoc, mul_assoc] using
    IsRightParadistributive.add_mul_eq_mul_add_compl_mul xᶜ yᶜ zᶜ
/-- Characterization of `IsRightParadistributive` via the dual identity. -/
theorem isRightParadistributive_iff_dual :
    IsRightParadistributive M ↔ ∀ x y z : M, x * y + z = (x + z) * (xᶜ + y + z) :=
  ⟨fun _ ↦ mul_add_eq_add_mul_compl_add_of_isRightParadistributive, fun h ↦ ⟨fun x y z ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_compl, IMonoid.add_assoc,
        mul_assoc] using h xᶜ yᶜ zᶜ⟩⟩
/-- `DeMorganDual` preserves `IsRightParadistributive`. -/
instance instIsRightParadistributiveDeMorganDual [IsRightParadistributive M] :
    IsRightParadistributive (DeMorganDual M) :=
  ⟨fun x y z ↦ mul_add_eq_add_mul_compl_add_of_isRightParadistributive
    (DeMorganDual.ofDual x) (DeMorganDual.ofDual y) (DeMorganDual.ofDual z)⟩
/-- Dual local-unit commutativity `zeroAt x + zeroAt y = zeroAt y + zeroAt x`. -/
theorem zeroAt_add_comm_of_hasLocalUnitComm [HasLocalUnitComm M] (x y : M) :
    zeroAt x + zeroAt y = zeroAt y + zeroAt x := IMonoid.compl_injective <| by
  simpa only [IMonoid.compl_add, compl_zeroAt] using HasLocalUnitComm.oneAt_mul_comm xᶜ yᶜ
/-- Characterization of `HasLocalUnitComm` via the dual identity. -/
theorem hasLocalUnitComm_iff_dual :
    HasLocalUnitComm M ↔ ∀ x y : M, zeroAt x + zeroAt y = zeroAt y + zeroAt x :=
  ⟨fun _ ↦ zeroAt_add_comm_of_hasLocalUnitComm, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by simpa only [IMonoid.compl_mul, compl_oneAt] using h xᶜ yᶜ⟩⟩
/-- `DeMorganDual` preserves `HasLocalUnitComm`. -/
instance instHasLocalUnitCommDeMorganDual [HasLocalUnitComm M] :
    HasLocalUnitComm (DeMorganDual M) :=
  ⟨fun x y ↦ zeroAt_add_comm_of_hasLocalUnitComm (DeMorganDual.ofDual x) (DeMorganDual.ofDual y)⟩
/-- Dual local commutativity `zeroAt x + y + x = zeroAt y + x + y`. -/
theorem zeroAt_add_add_comm_of_hasLocalComm [HasLocalComm M] (x y : M) :
    zeroAt x + y + x = zeroAt y + x + y := IMonoid.compl_injective <| by
  simpa only [IMonoid.add_assoc, IMonoid.compl_add, compl_zeroAt] using
    (HasLocalComm.oneAt_mul_mul_comm xᶜ yᶜ).symm
/-- Characterization of `HasLocalComm` via the dual identity. -/
theorem hasLocalComm_iff_dual :
    HasLocalComm M ↔ ∀ x y : M, zeroAt x + y + x = zeroAt y + x + y :=
  ⟨fun _ ↦ zeroAt_add_add_comm_of_hasLocalComm, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, compl_oneAt, IMonoid.add_assoc] using (h xᶜ yᶜ).symm⟩⟩
/-- `DeMorganDual` preserves `HasLocalComm`. -/
instance instHasLocalCommDeMorganDual [HasLocalComm M] : HasLocalComm (DeMorganDual M) :=
  ⟨fun x y ↦ by
    change DeMorganDual.ofDual y * 0 + (DeMorganDual.ofDual x + DeMorganDual.ofDual y) =
      DeMorganDual.ofDual x * 0 + (DeMorganDual.ofDual y + DeMorganDual.ofDual x)
    simpa only [zeroAt_def, IMonoid.add_assoc] using
      (zeroAt_add_add_comm_of_hasLocalComm
        (DeMorganDual.ofDual x) (DeMorganDual.ofDual y)).symm⟩
/-- Dual left-boundedness `(1 : M) + x = 1`. -/
theorem one_add_of_isLeftBoundedIUband [IsLeftBoundedIUband M] (x : M) : (1 : M) + x = 1 :=
  IMonoid.compl_injective <| by
    simpa only [IMonoid.compl_add, IMonoid.compl_one] using IsLeftBoundedIUband.zero_mul xᶜ
/-- Characterization of `IsLeftBoundedIUband` via `(1 : M) + x = 1`. -/
theorem isLeftBoundedIUband_iff_dual : IsLeftBoundedIUband M ↔ ∀ x : M, (1 : M) + x = 1 :=
  ⟨fun _ ↦ one_add_of_isLeftBoundedIUband, fun h ↦ ⟨fun x ↦
    IMonoid.compl_injective <| by simpa only [IMonoid.compl_mul, IMonoid.compl_zero] using h xᶜ⟩⟩
/-- `DeMorganDual` preserves `IsLeftBoundedIUband`. -/
instance instIsLeftBoundedIUbandDeMorganDual [IsLeftBoundedIUband M] :
    IsLeftBoundedIUband (DeMorganDual M) :=
  ⟨fun x ↦ one_add_of_isLeftBoundedIUband (DeMorganDual.ofDual x)⟩
/-- Dual right-boundedness `x + (1 : M) = 1`. -/
theorem add_one_of_isRightBoundedIUband [IsRightBoundedIUband M] (x : M) : x + (1 : M) = 1 :=
  IMonoid.compl_injective <| by
    simpa only [IMonoid.compl_add, IMonoid.compl_one] using IsRightBoundedIUband.mul_zero xᶜ
/-- Characterization of `IsRightBoundedIUband` via `x + (1 : M) = 1`. -/
theorem isRightBoundedIUband_iff_dual : IsRightBoundedIUband M ↔ ∀ x : M, x + (1 : M) = 1 :=
  ⟨fun _ ↦ add_one_of_isRightBoundedIUband, fun h ↦ ⟨fun x ↦
    IMonoid.compl_injective <| by simpa only [IMonoid.compl_mul, IMonoid.compl_zero] using h xᶜ⟩⟩
/-- `DeMorganDual` preserves `IsRightBoundedIUband`. -/
instance instIsRightBoundedIUbandDeMorganDual [IsRightBoundedIUband M] :
    IsRightBoundedIUband (DeMorganDual M) :=
  ⟨fun x ↦ add_one_of_isRightBoundedIUband (DeMorganDual.ofDual x)⟩
/-- Dual left-absorption `x + x * y = x`. -/
theorem add_mul_self_of_hasLeftAbsorption [HasLeftAbsorption M] (x y : M) : x + x * y = x :=
  IMonoid.compl_injective <| by
    simpa only [IMonoid.compl_add, IMonoid.compl_mul] using HasLeftAbsorption.mul_add_self xᶜ yᶜ
/-- Characterization of `HasLeftAbsorption` via its dual `x + x * y = x`. -/
theorem hasLeftAbsorption_iff_dual : HasLeftAbsorption M ↔ ∀ x y : M, x + x * y = x :=
  ⟨fun _ ↦ add_mul_self_of_hasLeftAbsorption, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_compl] using h xᶜ yᶜ⟩⟩
/-- `DeMorganDual` preserves `HasLeftAbsorption`. -/
instance instHasLeftAbsorptionDeMorganDual [HasLeftAbsorption M] :
    HasLeftAbsorption (DeMorganDual M) :=
  ⟨fun x y ↦ add_mul_self_of_hasLeftAbsorption (DeMorganDual.ofDual x) (DeMorganDual.ofDual y)⟩

/-- Dual right-absorption `x * y + x = x`. -/
theorem mul_add_self_of_hasRightAbsorption [HasRightAbsorption M] (x y : M) : x * y + x = x :=
  IMonoid.compl_injective <| by
    simpa only [IMonoid.compl_add, IMonoid.compl_mul] using HasRightAbsorption.add_mul_self xᶜ yᶜ
/-- Characterization of `HasRightAbsorption` via its dual `x * y + x = x`. -/
theorem hasRightAbsorption_iff_dual : HasRightAbsorption M ↔ ∀ x y : M, x * y + x = x :=
  ⟨fun _ ↦ mul_add_self_of_hasRightAbsorption, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_compl] using h xᶜ yᶜ⟩⟩
/-- `DeMorganDual` preserves `HasRightAbsorption`. -/
instance instHasRightAbsorptionDeMorganDual [HasRightAbsorption M] :
    HasRightAbsorption (DeMorganDual M) :=
  ⟨fun x y ↦ mul_add_self_of_hasRightAbsorption (DeMorganDual.ofDual x) (DeMorganDual.ofDual y)⟩
/-- Dual skew-lattice right-absorption `x * y + y = y`. -/
theorem mul_add_self_of_hasSkewLatticeRightAbsorption [HasSkewLatticeRightAbsorption M]
    (x y : M) : x * y + y = y :=
  IMonoid.compl_injective <| by
    simpa only [IMonoid.compl_add, IMonoid.compl_mul] using
      HasSkewLatticeRightAbsorption.add_mul_self xᶜ yᶜ
/-- Characterization of `HasSkewLatticeRightAbsorption` via its dual `x * y + y = y`. -/
theorem hasSkewLatticeRightAbsorption_iff_dual :
    HasSkewLatticeRightAbsorption M ↔ ∀ x y : M, x * y + y = y :=
  ⟨fun _ ↦ mul_add_self_of_hasSkewLatticeRightAbsorption, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_compl] using h xᶜ yᶜ⟩⟩
/-- `DeMorganDual` preserves `HasSkewLatticeRightAbsorption`. -/
instance instHasSkewLatticeRightAbsorptionDeMorganDual [HasSkewLatticeRightAbsorption M] :
    HasSkewLatticeRightAbsorption (DeMorganDual M) :=
  ⟨fun x y ↦ mul_add_self_of_hasSkewLatticeRightAbsorption
    (DeMorganDual.ofDual x) (DeMorganDual.ofDual y)⟩
/-- `DeMorganDual` preserves `IsSkewLatticeIUband`. -/
instance instIsSkewLatticeIUbandDeMorganDual {N : Type*} [IUband N] [IsSkewLatticeIUband N] :
    IsSkewLatticeIUband (DeMorganDual N) where

/-- Dual unit-coherence law `zeroAt x = zeroAt xᶜ`. -/
theorem zeroAt_eq_zeroAt_compl_of_hasUnitCoherence [HasUnitCoherence M] (x : M) :
    zeroAt x = zeroAt xᶜ := IMonoid.compl_injective <|
  (HasUnitCoherence.compl_zeroAt_eq_oneAt_compl x).trans
    (HasUnitCoherence.oneAt_eq_compl_zeroAt xᶜ)
/-- Dual unit-coherence law `zeroAt x = (oneAt x)ᶜ`. -/
theorem zeroAt_eq_compl_oneAt_of_hasUnitCoherence [HasUnitCoherence M] (x : M) :
    zeroAt x = (oneAt x)ᶜ := by rw [HasUnitCoherence.oneAt_eq_compl_zeroAt, IMonoid.compl_compl]
/-- Characterization of `HasUnitCoherence` via the dual identities. -/
theorem hasUnitCoherence_iff_dual :
    HasUnitCoherence M ↔
      (∀ x : M, zeroAt x = zeroAt xᶜ) ∧ (∀ x : M, zeroAt x = (oneAt x)ᶜ) := by
  refine ⟨fun _ ↦ ⟨zeroAt_eq_zeroAt_compl_of_hasUnitCoherence,
    zeroAt_eq_compl_oneAt_of_hasUnitCoherence⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [h₂ x, IMonoid.compl_compl]
  · calc (zeroAt x)ᶜ = (zeroAt xᶜ)ᶜ := by rw [← h₁ x]
      _ = oneAt xᶜ := by rw [h₂ xᶜ, IMonoid.compl_compl]
/-- Characterization of `HasUnitCoherence` via `oneAt x = oneAt xᶜ`. -/
theorem hasUnitCoherence_iff_oneAt_compl :
    HasUnitCoherence M ↔ ∀ x : M, oneAt x = oneAt xᶜ :=
  ⟨fun _ x ↦ by
    rw [HasUnitCoherence.oneAt_eq_compl_zeroAt, HasUnitCoherence.compl_zeroAt_eq_oneAt_compl],
    fun h ↦ ⟨fun x ↦ by rw [compl_zeroAt, h x], fun x ↦ by rw [compl_zeroAt]⟩⟩
/-- `DeMorganDual` preserves `HasUnitCoherence`. -/
instance instHasUnitCoherenceDeMorganDual [HasUnitCoherence M] :
    HasUnitCoherence (DeMorganDual M) where
  oneAt_eq_compl_zeroAt x := zeroAt_eq_compl_oneAt_of_hasUnitCoherence (DeMorganDual.ofDual x)
  compl_zeroAt_eq_oneAt_compl x := by
    change (oneAt (DeMorganDual.ofDual x))ᶜ = zeroAt (DeMorganDual.ofDual x)ᶜ
    rw [← zeroAt_eq_compl_oneAt_of_hasUnitCoherence, zeroAt_eq_zeroAt_compl_of_hasUnitCoherence]

/-- Dual dramatic conjugation `x + y + xᶜ = oneAt (x + y)`. -/
theorem add_add_compl_of_hasDramaticConjugation [HasDramaticConjugation M] (x y : M) :
    x + y + xᶜ = oneAt (x + y) := IMonoid.compl_injective <| by
  simpa only [IMonoid.compl_add, compl_oneAt] using HasDramaticConjugation.mul_mul_compl xᶜ yᶜ
/-- Characterization of `HasDramaticConjugation` via the dual identity. -/
theorem hasDramaticConjugation_iff_dual :
    HasDramaticConjugation M ↔ ∀ x y : M, x + y + xᶜ = oneAt (x + y) :=
  ⟨fun _ ↦ add_add_compl_of_hasDramaticConjugation, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, compl_zeroAt, IMonoid.compl_compl] using h xᶜ yᶜ⟩⟩
/-- `DeMorganDual` preserves `HasDramaticConjugation`. -/
instance instHasDramaticConjugationDeMorganDual [HasDramaticConjugation M] :
    HasDramaticConjugation (DeMorganDual M) :=
  ⟨fun x y ↦ add_add_compl_of_hasDramaticConjugation
    (DeMorganDual.ofDual x) (DeMorganDual.ofDual y)⟩
/-- `DeMorganDual` preserves `HasLeftCoherence`. -/
instance instHasLeftCoherenceDeMorganDual [HasLeftCoherence M] :
    HasLeftCoherence (DeMorganDual M) :=
  ⟨fun x y ↦ (HasLeftCoherence.zeroAt_add_eq_oneAt_mul
    (DeMorganDual.ofDual x) (DeMorganDual.ofDual y)).symm⟩

/-- Dual weak-Kleene commutativity `(x + y) * (y + x) = (y + x) * (x + y)`. -/
theorem add_mul_comm_of_hasWkComm [HasWkComm M] (x y : M) :
    (x + y) * (y + x) = (y + x) * (x + y) := IMonoid.compl_injective <| by
  simpa only [IMonoid.compl_mul, IMonoid.compl_add] using HasWkComm.mul_add_comm xᶜ yᶜ
/-- Characterization of `HasWkComm` via the dual identity. -/
theorem hasWkComm_iff_dual : HasWkComm M ↔ ∀ x y : M, (x + y) * (y + x) = (y + x) * (x + y) :=
  ⟨fun _ ↦ add_mul_comm_of_hasWkComm, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_add, IMonoid.compl_mul, IMonoid.compl_compl] using h xᶜ yᶜ⟩⟩
/-- `DeMorganDual` preserves `HasWkComm`. -/
instance instHasWkCommDeMorganDual [HasWkComm M] : HasWkComm (DeMorganDual M) :=
  ⟨fun x y ↦ add_mul_comm_of_hasWkComm (DeMorganDual.ofDual x) (DeMorganDual.ofDual y)⟩

/-- Dual left-paracommutativity `x + y = xᶜ * y + x`. -/
theorem add_eq_compl_mul_add_of_isLeftParacommutative [IsLeftParacommutative M] (x y : M) :
    x + y = xᶜ * y + x := IMonoid.compl_injective <| by
  simpa only [IMonoid.compl_add, IMonoid.compl_mul] using
    IsLeftParacommutative.mul_eq_compl_add_mul xᶜ yᶜ
/-- Characterization of `IsLeftParacommutative` via the dual identity. -/
theorem isLeftParacommutative_iff_dual :
    IsLeftParacommutative M ↔ ∀ x y : M, x + y = xᶜ * y + x :=
  ⟨fun _ ↦ add_eq_compl_mul_add_of_isLeftParacommutative, fun h ↦ ⟨fun x y ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_compl] using h xᶜ yᶜ⟩⟩
/-- `DeMorganDual` preserves `IsLeftParacommutative`. -/
instance instIsLeftParacommutativeDeMorganDual [IsLeftParacommutative M] :
    IsLeftParacommutative (DeMorganDual M) :=
  ⟨fun x y ↦ add_eq_compl_mul_add_of_isLeftParacommutative
    (DeMorganDual.ofDual x) (DeMorganDual.ofDual y)⟩

/-- Dual left-orthocoherence `(x + y) * (xᶜ + z) = xᶜ * y + x * z`. -/
theorem add_mul_compl_add_of_hasLeftOrthocoherence [HasLeftOrthocoherence M] (x y z : M) :
    (x + y) * (xᶜ + z) = xᶜ * y + x * z := IMonoid.compl_injective <| by
  calc ((x + y) * (xᶜ + z))ᶜ = xᶜ * yᶜ + x * zᶜ := by
        rw [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_add, IMonoid.compl_compl]
    _ = (x + yᶜ) * (xᶜ + zᶜ) := by
        simpa only [IMonoid.compl_compl] using HasLeftOrthocoherence.mul_add_compl_mul xᶜ yᶜ zᶜ
    _ = (xᶜ * y + x * z)ᶜ := by
        rw [IMonoid.compl_add, IMonoid.compl_mul, IMonoid.compl_mul, IMonoid.compl_compl]
/-- Characterization of `HasLeftOrthocoherence` via the dual identity. -/
theorem hasLeftOrthocoherence_iff_dual :
    HasLeftOrthocoherence M ↔ ∀ x y z : M, (x + y) * (xᶜ + z) = xᶜ * y + x * z :=
  ⟨fun _ ↦ add_mul_compl_add_of_hasLeftOrthocoherence, fun h ↦ ⟨fun x y z ↦
    IMonoid.compl_injective <| by
      calc (x * y + xᶜ * z)ᶜ = (xᶜ + yᶜ) * (x + zᶜ) := by
            rw [IMonoid.compl_add, IMonoid.compl_mul, IMonoid.compl_mul, IMonoid.compl_compl]
        _ = x * yᶜ + xᶜ * zᶜ := by simpa only [IMonoid.compl_compl] using h xᶜ yᶜ zᶜ
        _ = ((xᶜ + y) * (x + z))ᶜ := by
            rw [IMonoid.compl_mul, IMonoid.compl_add, IMonoid.compl_add, IMonoid.compl_compl]⟩⟩
/-- `DeMorganDual` preserves `HasLeftOrthocoherence`. -/
instance instHasLeftOrthocoherenceDeMorganDual [HasLeftOrthocoherence M] :
    HasLeftOrthocoherence (DeMorganDual M) :=
  ⟨fun x y z ↦ add_mul_compl_add_of_hasLeftOrthocoherence
    (DeMorganDual.ofDual x) (DeMorganDual.ofDual y) (DeMorganDual.ofDual z)⟩

/-- Dual left-orthocommutativity `(x + y) * (xᶜ + z) = (xᶜ + z) * (x + y)`. -/
theorem add_mul_compl_add_comm_of_isLeftOrthocommutative [IsLeftOrthocommutative M]
    (x y z : M) : (x + y) * (xᶜ + z) = (xᶜ + z) * (x + y) := IMonoid.compl_injective <| by
  simpa only [IMonoid.compl_mul, IMonoid.compl_add] using
    IsLeftOrthocommutative.mul_add_compl_mul_comm xᶜ yᶜ zᶜ
/-- Characterization of `IsLeftOrthocommutative` via the dual identity. -/
theorem isLeftOrthocommutative_iff_dual :
    IsLeftOrthocommutative M ↔ ∀ x y z : M, (x + y) * (xᶜ + z) = (xᶜ + z) * (x + y) :=
  ⟨fun _ ↦ add_mul_compl_add_comm_of_isLeftOrthocommutative, fun h ↦ ⟨fun x y z ↦
    IMonoid.compl_injective <| by
      simpa only [IMonoid.compl_add, IMonoid.compl_mul, IMonoid.compl_compl] using h xᶜ yᶜ zᶜ⟩⟩
/-- `DeMorganDual` preserves `IsLeftOrthocommutative`. -/
instance instIsLeftOrthocommutativeDeMorganDual [IsLeftOrthocommutative M] :
    IsLeftOrthocommutative (DeMorganDual M) :=
  ⟨fun x y z ↦ add_mul_compl_add_comm_of_isLeftOrthocommutative
    (DeMorganDual.ofDual x) (DeMorganDual.ofDual y) (DeMorganDual.ofDual z)⟩
end IdentityDualsAndProjections

/-! ### Section 3: `iUbandLang.FinEquation` Encodings and Satisfaction Bridges -/

section FinEquations
private lemma fin3_val_0 {α : Type*} {a b c : α} : ![a, b, c] 0 = a := rfl
private lemma fin3_val_1 {α : Type*} {a b c : α} : ![a, b, c] 1 = b := rfl
private lemma fin3_val_2 {α : Type*} {a b c : α} : ![a, b, c] 2 = c := rfl
/-- Finitary `iUbandLang` equation for `IsLeftDistributiveIUband`. -/
@[expose] def leftDistFinEquation : iUbandLang.FinEquation :=
  ⟨3, mulTerm (.var 0) (addTerm (.var 1) (.var 2)),
    addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 0) (.var 2))⟩
/-- Finitary `iUbandLang` equation for `IsRightDistributiveIUband`. -/
@[expose] def rightDistFinEquation : iUbandLang.FinEquation :=
  ⟨3, mulTerm (addTerm (.var 0) (.var 1)) (.var 2),
    addTerm (mulTerm (.var 0) (.var 2)) (mulTerm (.var 1) (.var 2))⟩
/-- Finitary `iUbandLang` equation for `IsRightOrthodistributive`. -/
@[expose] def rightOrthodistFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (addTerm (.var 0) (complTerm (.var 0))) (.var 1),
    addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (complTerm (.var 0)) (.var 1))⟩
/-- Finitary `iUbandLang` equation for `IsLeftOrthodistributive`. -/
@[expose] def leftOrthodistFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (.var 0) (addTerm (.var 1) (complTerm (.var 1))),
    addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 0) (complTerm (.var 1)))⟩
/-- Finitary `iUbandLang` equation for `oneAt x * x = x` (`HasLocalUnits`, left). -/
@[expose] def localUnitLeftFinEquation : iUbandLang.FinEquation :=
  ⟨1, mulTerm (oneAtTerm (.var 0)) (.var 0), .var 0⟩
/-- Finitary `iUbandLang` equation for `x * oneAt x = x` (`HasLocalUnits`, right). -/
@[expose] def localUnitRightFinEquation : iUbandLang.FinEquation :=
  ⟨1, mulTerm (.var 0) (oneAtTerm (.var 0)), .var 0⟩
/-- Finitary `iUbandLang` equation for `IsLocallyComplemented`. -/
@[expose] def localCompFinEquation : iUbandLang.FinEquation :=
  ⟨1, oneAtTerm (.var 0), topAtTerm (.var 0)⟩
/-- Finitary `iUbandLang` equation for `IsLeftDivisible`. -/
@[expose] def leftDivisFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 0) (addTerm (complTerm (.var 0)) (.var 1))⟩
/-- Finitary `iUbandLang` equation for `HasLeftDecomposition`. -/
@[expose] def leftDecompFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (oneAtTerm (.var 0)) (.var 1),
    addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (complTerm (.var 0)) (.var 1))⟩
/-- Finitary `iUbandLang` equation for `IsRightParadistributive`. -/
@[expose] def rightParadistFinEquation : iUbandLang.FinEquation :=
  ⟨3, mulTerm (addTerm (.var 0) (.var 1)) (.var 2),
    addTerm (mulTerm (.var 0) (.var 2)) (mulTerm (mulTerm (complTerm (.var 0)) (.var 1)) (.var 2))⟩
/-- Finitary `iUbandLang` equation for `HasLocalUnitComm`. -/
@[expose] def localUnitCommFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (oneAtTerm (.var 0)) (oneAtTerm (.var 1)),
    mulTerm (oneAtTerm (.var 1)) (oneAtTerm (.var 0))⟩
/-- Finitary `iUbandLang` equation for `HasLocalComm`. -/
@[expose] def localCommFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (oneAtTerm (.var 1)) (mulTerm (.var 0) (.var 1)),
    mulTerm (oneAtTerm (.var 0)) (mulTerm (.var 1) (.var 0))⟩
/-- Finitary `iUbandLang` equation for `IsLeftBoundedIUband`. -/
@[expose] def leftBoundedFinEquation : iUbandLang.FinEquation :=
  ⟨1, mulTerm zeroTerm (.var 0), zeroTerm⟩
/-- Finitary `iUbandLang` equation for `IsRightBoundedIUband`. -/
@[expose] def rightBoundedFinEquation : iUbandLang.FinEquation :=
  ⟨1, mulTerm (.var 0) zeroTerm, zeroTerm⟩
/-- Finitary `iUbandLang` equation for `HasLeftAbsorption`. -/
@[expose] def leftAbsFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (.var 0) (addTerm (.var 0) (.var 1)), .var 0⟩
/-- Finitary `iUbandLang` equation for `HasRightAbsorption`. -/
@[expose] def rightAbsFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (addTerm (.var 0) (.var 1)) (.var 0), .var 0⟩
/-- Finitary `iUbandLang` equation for `HasSkewLatticeRightAbsorption`. -/
@[expose] def skewLatticeRightAbsFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (addTerm (.var 0) (.var 1)) (.var 1), .var 1⟩
/-- Finitary `iUbandLang` equation for `oneAt x = (zeroAt x)ᶜ` (`HasUnitCoherence`, first). -/
@[expose] def unitCoherenceLeftFinEquation : iUbandLang.FinEquation :=
  ⟨1, oneAtTerm (.var 0), complTerm (zeroAtTerm (.var 0))⟩
/-- Finitary `iUbandLang` equation for `(zeroAt x)ᶜ = oneAt xᶜ` (`HasUnitCoherence`, second). -/
@[expose] def unitCoherenceRightFinEquation : iUbandLang.FinEquation :=
  ⟨1, complTerm (zeroAtTerm (.var 0)), oneAtTerm (complTerm (.var 0))⟩
/-- Finitary `iUbandLang` equation for `HasDramaticConjugation`. -/
@[expose] def dramaticConjFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (mulTerm (.var 0) (.var 1)) (complTerm (.var 0)),
    zeroAtTerm (mulTerm (.var 0) (.var 1))⟩
/-- Finitary `iUbandLang` equation for `HasLeftCoherence`. -/
@[expose] def leftCoherenceFinEquation : iUbandLang.FinEquation :=
  ⟨2, addTerm (zeroAtTerm (.var 0)) (.var 1), mulTerm (oneAtTerm (.var 0)) (.var 1)⟩
/-- Finitary `iUbandLang` equation for `HasWkComm`. -/
@[expose] def wkCommFinEquation : iUbandLang.FinEquation :=
  ⟨2, addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 0)),
    addTerm (mulTerm (.var 1) (.var 0)) (mulTerm (.var 0) (.var 1))⟩
/-- Finitary `iUbandLang` equation for `IsLeftParacommutative`. -/
@[expose] def leftParacommFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (.var 0) (.var 1), mulTerm (addTerm (complTerm (.var 0)) (.var 1)) (.var 0)⟩
/-- Finitary `iUbandLang` equation for `HasLeftOrthocoherence`. -/
@[expose] def leftOrthocoherFinEquation : iUbandLang.FinEquation :=
  ⟨3, addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (complTerm (.var 0)) (.var 2)),
    mulTerm (addTerm (complTerm (.var 0)) (.var 1)) (addTerm (.var 0) (.var 2))⟩
/-- Finitary `iUbandLang` equation for `IsLeftOrthocommutative`. -/
@[expose] def leftOrthocommFinEquation : iUbandLang.FinEquation :=
  ⟨3, addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (complTerm (.var 0)) (.var 2)),
    addTerm (mulTerm (complTerm (.var 0)) (.var 2)) (mulTerm (.var 0) (.var 1))⟩

section SatisfiesBridges
variable {M : Type*} [IMonoid M] [iUbandLang.Structure M] [CompatibleIMonoidStructure M]
theorem satisfiesEquation_leftDist_iff :
    iUbandLang.SatisfiesEquation M leftDistFinEquation.2.1 leftDistFinEquation.2.2 ↔
      IsLeftDistributiveIUband M := by
  rw [leftDistFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_addTerm, Term.realize_var,
      IsLeftDistributiveIUband.mul_add]⟩
  simpa only [realize_mulTerm, realize_addTerm, Term.realize_var,
    fin3_val_0, fin3_val_1, fin3_val_2] using h ![x, y, z]
theorem satisfiesEquation_rightDist_iff :
    iUbandLang.SatisfiesEquation M rightDistFinEquation.2.1 rightDistFinEquation.2.2 ↔
      IsRightDistributiveIUband M := by
  rw [rightDistFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_addTerm, Term.realize_var,
      IsRightDistributiveIUband.add_mul]⟩
  simpa only [realize_mulTerm, realize_addTerm, Term.realize_var,
    fin3_val_0, fin3_val_1, fin3_val_2] using h ![x, y, z]
theorem satisfiesEquation_rightOrthodist_iff :
    iUbandLang.SatisfiesEquation M rightOrthodistFinEquation.2.1 rightOrthodistFinEquation.2.2 ↔
      IsRightOrthodistributive M := by
  rw [rightOrthodistFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_addTerm, realize_complTerm, Term.realize_var,
      IsRightOrthodistributive.add_compl_mul]⟩
  simpa only [realize_mulTerm, realize_addTerm, realize_complTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_leftOrthodist_iff :
    iUbandLang.SatisfiesEquation M leftOrthodistFinEquation.2.1 leftOrthodistFinEquation.2.2 ↔
      IsLeftOrthodistributive M := by
  rw [leftOrthodistFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_addTerm, realize_complTerm, Term.realize_var,
      IsLeftOrthodistributive.mul_add_compl]⟩
  simpa only [realize_mulTerm, realize_addTerm, realize_complTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_localUnits_iff :
    (iUbandLang.SatisfiesEquation M localUnitLeftFinEquation.2.1 localUnitLeftFinEquation.2.2 ∧
      iUbandLang.SatisfiesEquation M
        localUnitRightFinEquation.2.1 localUnitRightFinEquation.2.2) ↔ HasLocalUnits M := by
  rw [localUnitLeftFinEquation, localUnitRightFinEquation, satisfiesEquation_iff,
    satisfiesEquation_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun _ ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · simpa only [realize_mulTerm, realize_oneAtTerm, Term.realize_var, Matrix.cons_val_zero] using
      h₁ ![x]
  · simpa only [realize_mulTerm, realize_oneAtTerm, Term.realize_var, Matrix.cons_val_zero] using
      h₂ ![x]
  · simp only [realize_mulTerm, realize_oneAtTerm, Term.realize_var, HasLocalUnits.oneAt_mul]
  · simp only [realize_mulTerm, realize_oneAtTerm, Term.realize_var, HasLocalUnits.mul_oneAt]
theorem satisfiesEquation_localComp_iff :
    iUbandLang.SatisfiesEquation M localCompFinEquation.2.1 localCompFinEquation.2.2 ↔
      IsLocallyComplemented M := by
  rw [localCompFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_oneAtTerm, realize_topAtTerm, Term.realize_var,
      IsLocallyComplemented.oneAt_eq_topAt]⟩
  simpa only [realize_oneAtTerm, realize_topAtTerm, Term.realize_var, Matrix.cons_val_zero] using
    h ![x]
theorem satisfiesEquation_leftDivis_iff :
    iUbandLang.SatisfiesEquation M leftDivisFinEquation.2.1 leftDivisFinEquation.2.2 ↔
      IsLeftDivisible M := by
  rw [leftDivisFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_addTerm, realize_complTerm, Term.realize_var,
      ← IsLeftDivisible.mul_eq_mul_compl_add]⟩
  simpa only [realize_mulTerm, realize_addTerm, realize_complTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_leftDecomp_iff :
    iUbandLang.SatisfiesEquation M leftDecompFinEquation.2.1 leftDecompFinEquation.2.2 ↔
      HasLeftDecomposition M := by
  rw [leftDecompFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_oneAtTerm, realize_addTerm, realize_complTerm,
      Term.realize_var, HasLeftDecomposition.oneAt_mul_eq]⟩
  simpa only [realize_mulTerm, realize_oneAtTerm, realize_addTerm, realize_complTerm,
    Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_rightParadist_iff :
    iUbandLang.SatisfiesEquation M rightParadistFinEquation.2.1 rightParadistFinEquation.2.2 ↔
      IsRightParadistributive M := by
  rw [rightParadistFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_addTerm, realize_complTerm, Term.realize_var,
      IsRightParadistributive.add_mul_eq_mul_add_compl_mul]⟩
  simpa only [realize_mulTerm, realize_addTerm, realize_complTerm, Term.realize_var,
    fin3_val_0, fin3_val_1, fin3_val_2] using h ![x, y, z]
theorem satisfiesEquation_localUnitComm_iff :
    iUbandLang.SatisfiesEquation M localUnitCommFinEquation.2.1 localUnitCommFinEquation.2.2 ↔
      HasLocalUnitComm M := by
  rw [localUnitCommFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_oneAtTerm, Term.realize_var,
      HasLocalUnitComm.oneAt_mul_comm]⟩
  simpa only [realize_mulTerm, realize_oneAtTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_localComm_iff :
    iUbandLang.SatisfiesEquation M localCommFinEquation.2.1 localCommFinEquation.2.2 ↔
      HasLocalComm M := by
  rw [localCommFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_oneAtTerm, Term.realize_var,
      HasLocalComm.oneAt_mul_mul_comm]⟩
  simpa only [realize_mulTerm, realize_oneAtTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_leftBounded_iff :
    iUbandLang.SatisfiesEquation M leftBoundedFinEquation.2.1 leftBoundedFinEquation.2.2 ↔
      IsLeftBoundedIUband M := by
  rw [leftBoundedFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_zeroTerm, Term.realize_var, IsLeftBoundedIUband.zero_mul]⟩
  simpa only [realize_mulTerm, realize_zeroTerm, Term.realize_var, Matrix.cons_val_zero] using
    h ![x]
theorem satisfiesEquation_rightBounded_iff :
    iUbandLang.SatisfiesEquation M rightBoundedFinEquation.2.1 rightBoundedFinEquation.2.2 ↔
      IsRightBoundedIUband M := by
  rw [rightBoundedFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_zeroTerm, Term.realize_var, IsRightBoundedIUband.mul_zero]⟩
  simpa only [realize_mulTerm, realize_zeroTerm, Term.realize_var, Matrix.cons_val_zero] using
    h ![x]
theorem satisfiesEquation_leftAbs_iff :
    iUbandLang.SatisfiesEquation M leftAbsFinEquation.2.1 leftAbsFinEquation.2.2 ↔
      HasLeftAbsorption M := by
  rw [leftAbsFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_addTerm, Term.realize_var, HasLeftAbsorption.mul_add_self]⟩
  simpa only [realize_mulTerm, realize_addTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_rightAbs_iff :
    iUbandLang.SatisfiesEquation M rightAbsFinEquation.2.1 rightAbsFinEquation.2.2 ↔
      HasRightAbsorption M := by
  rw [rightAbsFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_addTerm, Term.realize_var,
      HasRightAbsorption.add_mul_self]⟩
  simpa only [realize_mulTerm, realize_addTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_skewLatticeRightAbs_iff :
    iUbandLang.SatisfiesEquation M
        skewLatticeRightAbsFinEquation.2.1 skewLatticeRightAbsFinEquation.2.2 ↔
      HasSkewLatticeRightAbsorption M := by
  rw [skewLatticeRightAbsFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_addTerm, Term.realize_var,
      HasSkewLatticeRightAbsorption.add_mul_self]⟩
  simpa only [realize_mulTerm, realize_addTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_unitCoherence_iff :
    (iUbandLang.SatisfiesEquation M
        unitCoherenceLeftFinEquation.2.1 unitCoherenceLeftFinEquation.2.2 ∧
      iUbandLang.SatisfiesEquation M
        unitCoherenceRightFinEquation.2.1 unitCoherenceRightFinEquation.2.2) ↔
      HasUnitCoherence M := by
  rw [unitCoherenceLeftFinEquation, unitCoherenceRightFinEquation, satisfiesEquation_iff,
    satisfiesEquation_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun _ ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · simpa only [realize_oneAtTerm, realize_complTerm, realize_zeroAtTerm, Term.realize_var,
      Matrix.cons_val_zero] using h₁ ![x]
  · simpa only [realize_complTerm, realize_zeroAtTerm, realize_oneAtTerm, Term.realize_var,
      Matrix.cons_val_zero] using h₂ ![x]
  · simp only [realize_oneAtTerm, realize_complTerm, realize_zeroAtTerm, Term.realize_var,
      HasUnitCoherence.oneAt_eq_compl_zeroAt]
  · simp only [realize_complTerm, realize_zeroAtTerm, realize_oneAtTerm, Term.realize_var,
      HasUnitCoherence.compl_zeroAt_eq_oneAt_compl]
theorem satisfiesEquation_dramaticConj_iff :
    iUbandLang.SatisfiesEquation M dramaticConjFinEquation.2.1 dramaticConjFinEquation.2.2 ↔
      HasDramaticConjugation M := by
  rw [dramaticConjFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_complTerm, realize_zeroAtTerm, Term.realize_var,
      HasDramaticConjugation.mul_mul_compl]⟩
  simpa only [realize_mulTerm, realize_complTerm, realize_zeroAtTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_leftCoherence_iff :
    iUbandLang.SatisfiesEquation M leftCoherenceFinEquation.2.1 leftCoherenceFinEquation.2.2 ↔
      HasLeftCoherence M := by
  rw [leftCoherenceFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_addTerm, realize_zeroAtTerm, realize_mulTerm, realize_oneAtTerm,
      Term.realize_var, HasLeftCoherence.zeroAt_add_eq_oneAt_mul]⟩
  simpa only [realize_addTerm, realize_zeroAtTerm, realize_mulTerm, realize_oneAtTerm,
    Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_wkComm_iff :
    iUbandLang.SatisfiesEquation M wkCommFinEquation.2.1 wkCommFinEquation.2.2 ↔ HasWkComm M := by
  rw [wkCommFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_addTerm, realize_mulTerm, Term.realize_var, HasWkComm.mul_add_comm]⟩
  simpa only [realize_addTerm, realize_mulTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_leftParacomm_iff :
    iUbandLang.SatisfiesEquation M leftParacommFinEquation.2.1 leftParacommFinEquation.2.2 ↔
      IsLeftParacommutative M := by
  rw [leftParacommFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, realize_addTerm, realize_complTerm, Term.realize_var,
      ← IsLeftParacommutative.mul_eq_compl_add_mul]⟩
  simpa only [realize_mulTerm, realize_addTerm, realize_complTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h ![x, y]
theorem satisfiesEquation_leftOrthocoher_iff :
    iUbandLang.SatisfiesEquation M leftOrthocoherFinEquation.2.1 leftOrthocoherFinEquation.2.2 ↔
      HasLeftOrthocoherence M := by
  rw [leftOrthocoherFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_addTerm, realize_mulTerm, realize_complTerm, Term.realize_var,
      HasLeftOrthocoherence.mul_add_compl_mul]⟩
  simpa only [realize_addTerm, realize_mulTerm, realize_complTerm, Term.realize_var,
    fin3_val_0, fin3_val_1, fin3_val_2] using h ![x, y, z]
theorem satisfiesEquation_leftOrthocomm_iff :
    iUbandLang.SatisfiesEquation M leftOrthocommFinEquation.2.1 leftOrthocommFinEquation.2.2 ↔
      IsLeftOrthocommutative M := by
  rw [leftOrthocommFinEquation, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_addTerm, realize_mulTerm, realize_complTerm, Term.realize_var,
      IsLeftOrthocommutative.mul_add_compl_mul_comm]⟩
  simpa only [realize_addTerm, realize_mulTerm, realize_complTerm, Term.realize_var,
    fin3_val_0, fin3_val_1, fin3_val_2] using h ![x, y, z]
end SatisfiesBridges
end FinEquations

/-! ### Section 4: Separation of Theorem 2 Right-Absorption and Skew-Lattice Right-Absorption -/

section AbsorptionSeparation

private inductive LeftZeroFour : Type
  | zero | one | a | b
  deriving DecidableEq

private def leftZeroFourMul : LeftZeroFour → LeftZeroFour → LeftZeroFour
  | .one, y => y
  | x, .one => x
  | .zero, _ => .zero
  | _, .zero => .zero
  | .a, _ => .a
  | .b, _ => .b

private def leftZeroFourCompl : LeftZeroFour → LeftZeroFour
  | .zero => .one
  | .one => .zero
  | .a => .a
  | .b => .b

@[instance_reducible] private def leftZeroFourMonoid : Monoid LeftZeroFour where
  mul := leftZeroFourMul
  one := .one
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl

@[instance_reducible] private def leftZeroFourComplInst : Compl LeftZeroFour := ⟨leftZeroFourCompl⟩

@[instance_reducible] private def leftZeroFourIUband : IUband LeftZeroFour :=
  let _ : Monoid LeftZeroFour := leftZeroFourMonoid
  let _ : Compl LeftZeroFour := leftZeroFourComplInst
  IUband.ofMulCompl LeftZeroFour (fun x ↦ by cases x <;> rfl) (fun x ↦ by cases x <;> rfl)

/-- Four-element `IUband` (`{0, 1, a, b}` with `{a, b}` a left-zero band fixed by `ᶜ`)
satisfying `HasLeftAbsorption` and Theorem 2 `HasRightAbsorption` `(x + y) * x = x`, while
failing skew-lattice right-absorption `HasSkewLatticeRightAbsorption` `(x + y) * y = y`. -/
theorem exists_iUband_hasLeftAbsorption_hasRightAbsorption_not_hasSkewLatticeRightAbsorption :
    ∃ (A : Type) (_ : IUband A),
      HasLeftAbsorption A ∧ HasRightAbsorption A ∧ ¬ HasSkewLatticeRightAbsorption A := by
  let _ : IUband LeftZeroFour := leftZeroFourIUband
  refine ⟨LeftZeroFour, leftZeroFourIUband, ⟨fun x y ↦ ?_⟩, ⟨fun x y ↦ ?_⟩, fun h ↦ ?_⟩
  · cases x <;> cases y <;> rfl
  · cases x <;> cases y <;> rfl
  · exact absurd (@HasSkewLatticeRightAbsorption.add_mul_self LeftZeroFour _ h .a .b)
      (by decide)

/-- Four-element `IUband` satisfying `HasLeftAbsorption` and Theorem 2 `HasRightAbsorption`,
while failing `IsSkewLatticeIUband`. -/
theorem exists_iUband_hasLeftAbsorption_hasRightAbsorption_not_isSkewLatticeIUband :
    ∃ (A : Type) (_ : IUband A),
      HasLeftAbsorption A ∧ HasRightAbsorption A ∧ ¬ IsSkewLatticeIUband A := by
  obtain ⟨A, inst, hla, hra, hns⟩ :=
    exists_iUband_hasLeftAbsorption_hasRightAbsorption_not_hasSkewLatticeRightAbsorption
  exact ⟨A, inst, hla, hra,
    fun hsl ↦ hns (@IsSkewLatticeIUband.toHasSkewLatticeRightAbsorption A inst hsl)⟩

end AbsorptionSeparation

end Papers.arxiv_2503_10816
