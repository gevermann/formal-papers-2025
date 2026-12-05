module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Youssef, "Pure Data Spaces",
   arXiv:2508.14271 (v1), https://arxiv.org/abs/2508.14271. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14271.Spaces

/-!
# Endomorphism Semirings and Space Isomorphisms

This module formalizes Section 6.2 (*Spaces are Semirings*) and Section 6.3 (*Isomorphic Spaces
have Isomorphic Semirings*, Figure 1) of Saul Youssef, *Pure Data Spaces* (`arXiv:2508.14271v1`):

- **Endomorphism Semiring (Section 6.2, Definition 4)**: `Endo S` with `1 = S`, `0 = S · null`,
  `f · g`, and `f ⊕ g`, satisfying all axioms of Definition 4 (`DataSemiring`), `1 = 0` iff `S` is
  a constant space, subspaces, constants (bijection with `SpaceCarrier S` and ideal properties),
  homomorphisms, group of units, central endomorphisms, idempotent order `≤ᵢ` and equivalence `~ᵢ`,
  neutral spaces, semilattice spaces, and distributive spaces.
- **Isomorphisms of Spaces (Section 6.3, Figure 1)**: `SpaceIso S T`, `IsMonomorphism`,
  `IsEpimorphism`, and the semiring isomorphism theorem (`spaceIso_endomorphism_semiring_iso`)
  proving `f ↦ h' · f · h` is a bijection `Endo T ≃ Endo S` preserving `·`, `⊕`, `1`, and `0`.

## Main declarations

- `Papers.«arxiv-2508.14271».DataSemiring`, `Papers.«arxiv-2508.14271».IsDataSubsemiring`
- `Papers.«arxiv-2508.14271».Endo`, `Papers.«arxiv-2508.14271».Endo.dataSemiring`
- `Papers.«arxiv-2508.14271».Endo.one_eq_zero_iff_const`
- `Papers.«arxiv-2508.14271».Endo.subspace_properties`,
  `Papers.«arxiv-2508.14271».Endo.constant_properties`,
  `Papers.«arxiv-2508.14271».Endo.constantEquivSpaceCarrier`,
  `Papers.«arxiv-2508.14271».Endo.hom_properties`,
  `Papers.«arxiv-2508.14271».Endo.isHom_iff_both_distrib`,
  `Papers.«arxiv-2508.14271».Endo.isUnitEndo_iff_isUnit`,
  `Papers.«arxiv-2508.14271».Endo.central_properties`,
  `Papers.«arxiv-2508.14271».Endo.IsAutCentral`,
  `Papers.«arxiv-2508.14271».Endo.autCentral_properties`,
  `Papers.«arxiv-2508.14271».central_zero_not_central_zmod2`,
  `Papers.«arxiv-2508.14271».autCentral_subsemiring_nat`,
  `Papers.«arxiv-2508.14271».Endo.idempotent_order_properties`
- `Papers.«arxiv-2508.14271».passEndoEquivDataOp`,
  `Papers.«arxiv-2508.14271».pass_endo_semiring_eq_global`
- `Papers.«arxiv-2508.14271».IsNeutralSpace`,
  `Papers.«arxiv-2508.14271».neutralSpace_properties`,
  `Papers.«arxiv-2508.14271».isNeutralSpace_pass_nat`,
  `Papers.«arxiv-2508.14271».IsSemilatticeSpace`
- `Papers.«arxiv-2508.14271».SpaceIso`,
  `Papers.«arxiv-2508.14271».spaceIso_endomorphism_semiring_iso`

## Source correspondence

- Definition 4 & Section 6.2 (`space.tex`, lines 335–391):
  `DataSemiring`, `Endo`, `Endo.one_eq_zero_iff_const`, `passEndoEquivDataOp`,
  `pass_endo_semiring_eq_global`, `Endo.IsSubspace`, `Endo.IsConstant`,
  `Endo.constantEquivSpaceCarrier`, `Endo.IsHom`, `Endo.isHom_iff_both_distrib`,
  `Endo.isUnitEndo_iff_isUnit`, `Endo.IsCentral`, `Endo.IsAutCentral`,
  `Endo.autCentral_properties`, `central_zero_not_central_zmod2`,
  `autCentral_subsemiring_nat`, `Endo.idempLe`, `Endo.idempEquiv`, `IsNeutralSpace`,
  `isNeutralSpace_pass_nat`, `IsSemilatticeSpace`, `distributiveSpace_add_and_hom_iff`.
- Figure 1 & Section 6.3 (`space.tex`, lines 392–407): `SpaceIso`, `IsMonomorphism`,
  `IsEpimorphism`, `spaceIso_endomorphism_semiring_iso`.

## Formalization notes

- In Section 6.2 (`space.tex`, lines 372–374), because `DataOp D := D → D` admits every bijection
  of `SpaceCarrier S` as a unit endomorphism, `0_S` is literally `IsCentral` (commuting with all
  units) if and only if `S` is a 1-element constant space `const K` (`Endo.central_properties`,
  and concretely refuted on `Multiplicative (ZMod 2)` in `central_zero_not_central_zmod2`).
  Restricting to unit homomorphisms (automorphisms, `Endo.IsAutCentral`) repairs Section 6.2
  Bullet 5 non-degenerately: `0_S` and `1_S` are automorphism-central, automorphism-central
  endomorphisms are closed under composition, and when `S` is algebraic the automorphism-central
  homomorphisms form a subsemiring (`Endo.autCentral_properties`, witnessed on
  `Multiplicative ℕ` in `autCentral_subsemiring_nat`).
-/

@[expose] public section

namespace Papers.arxiv_2508_14271

/-! ### Section 6.2: Spaces are Semirings (Definition 4) -/

/-- Definition 4: A semiring in the sense of Section 6.2 (a right near-semiring with additive and
multiplicative identities `0` and `1`) has associative `⊕` and `·`, two-sided identities `0` and
`1`, and right distributivity `(f ⊕ g) · h = (f · h) ⊕ (g · h)`. -/
class DataSemiring (R : Type*) extends AddMonoid R, Monoid R where
  /-- Right distributivity of multiplication over addition: `(f ⊕ g) · h = (f · h) ⊕ (g · h)`. -/
  add_mul : ∀ f g h : R, (f + g) * h = f * h + g * h

/-- Definition 4: A subsemiring of a `DataSemiring R` is a subset containing `0` and `1` and
closed under addition and multiplication. -/
structure IsDataSubsemiring {R : Type*} [DataSemiring R] (P : Set R) : Prop where
  /-- `0 ∈ P`. -/
  zero_mem : (0 : R) ∈ P
  /-- `1 ∈ P`. -/
  one_mem : (1 : R) ∈ P
  /-- Closure under addition `f ⊕ g`. -/
  add_mem : ∀ {f g}, f ∈ P → g ∈ P → f + g ∈ P
  /-- Closure under multiplication `f · g`. -/
  mul_mem : ∀ {f g}, f ∈ P → g ∈ P → f * g ∈ P

/-- The type of endomorphisms of a space `S`: data operators `f` satisfying `f · S = f` and
`S · f = f`. -/
structure Endo {D : Type*} [Monoid D] (S : DataOp D) where
  /-- The underlying data operator. -/
  op : DataOp D
  /-- Right absorption `op · S = op`. -/
  mul_space : op * S = op
  /-- Left absorption `S · op = op`. -/
  space_mul : S * op = op

namespace Endo

variable {D : Type*} [Monoid D] {S : DataOp D}

@[ext]
lemma ext {f g : Endo S} (h : f.op = g.op) : f = g := by
  cases f; cases g; congr

lemma ext_apply {f g : Endo S} (h : ∀ X : D, f.op X = g.op X) : f = g :=
  ext (DataOp.ext h)

@[simp]
lemma apply_space (f : Endo S) (X : D) : f.op (S X) = f.op X :=
  congrFun f.mul_space X

lemma space_apply (f : Endo S) (X : D) : S (f.op X) = f.op X :=
  congrFun f.space_mul X

/-- Associative composition of endomorphisms of `S`. -/
instance instSemigroup : Semigroup (Endo S) where
  mul f g := ⟨f.op * g.op, by rw [mul_assoc, g.mul_space], by rw [← mul_assoc, f.space_mul]⟩
  mul_assoc _ _ _ := ext rfl

@[simp]
lemma mul_op (f g : Endo S) : (f * g).op = f.op * g.op := rfl

@[simp]
lemma mul_apply (f g : Endo S) (X : D) : (f * g).op X = f.op (g.op X) := rfl

/-- Addition `f ⊕_S g = S · (f + g)` on endomorphisms of a space `S`. -/
def add (hS : IsSpace S) (f g : Endo S) : Endo S where
  op := S * (f.op + g.op)
  mul_space := by
    rw [mul_assoc, DataOp.add_mul_right_distrib, f.mul_space, g.mul_space]
  space_mul := by
    rw [← mul_assoc, hS.mul_self]

@[simp]
lemma add_op (hS : IsSpace S) (f g : Endo S) :
    (add hS f g).op = S * (f.op + g.op) := rfl

@[simp]
lemma add_apply (hS : IsSpace S) (f g : Endo S) (X : D) :
    (add hS f g).op X = S (f.op X * g.op X) := rfl

/-- The identity endomorphism `1_S = S` of a space `S`. -/
def one (hS : IsSpace S) : Endo S where
  op := S
  mul_space := hS.mul_self
  space_mul := hS.mul_self

@[simp]
lemma one_op (hS : IsSpace S) : (one hS).op = S := rfl

@[simp]
lemma one_apply (hS : IsSpace S) (X : D) : (one hS).op X = S X := rfl

@[simp]
lemma one_mul_endo (hS : IsSpace S) (f : Endo S) : one hS * f = f :=
  ext f.space_mul

@[simp]
lemma mul_one_endo (hS : IsSpace S) (f : Endo S) : f * one hS = f :=
  ext f.mul_space

/-- The zero endomorphism `0_S = S · null` of a space `S`. -/
def zero (hS : IsSpace S) : Endo S where
  op := S * DataOp.null
  mul_space := by ext X; simp
  space_mul := by rw [← mul_assoc, hS.mul_self]

@[simp]
lemma zero_op (hS : IsSpace S) : (zero hS).op = S * DataOp.null := rfl

@[simp]
lemma zero_apply (hS : IsSpace S) (X : D) : (zero hS).op X = S 1 := rfl

@[simp]
lemma zero_mul_endo (hS : IsSpace S) (f : Endo S) : zero hS * f = zero hS :=
  ext_apply fun _ => rfl

/-- Associativity of `⊕_S` in `Endo S`. -/
theorem add_assoc_endo (hS : IsSpace S) (f g k : Endo S) :
    add hS (add hS f g) k = add hS f (add hS g k) :=
  ext_apply fun X => by
    simp only [add_apply]
    calc
      S (S (f.op X * g.op X) * k.op X) = S ((f.op X * g.op X) * k.op X) :=
        (hS (f.op X * g.op X) (k.op X)).1.symm
      _ = S (f.op X * (g.op X * k.op X)) := by rw [mul_assoc]
      _ = S (f.op X * S (g.op X * k.op X)) := (hS (f.op X) (g.op X * k.op X)).2

/-- Left additive identity `0_S ⊕_S f = f` in `Endo S`. -/
@[simp]
theorem zero_add_endo (hS : IsSpace S) (f : Endo S) :
    add hS (zero hS) f = f :=
  ext_apply fun X => by
    simp only [add_apply, zero_apply]
    calc
      S (S 1 * f.op X) = S (1 * f.op X) := (hS 1 (f.op X)).1.symm
      _ = S (f.op X) := by rw [one_mul]
      _ = f.op X := f.space_apply X

/-- Right additive identity `f ⊕_S 0_S = f` in `Endo S`. -/
@[simp]
theorem add_zero_endo (hS : IsSpace S) (f : Endo S) :
    add hS f (zero hS) = f :=
  ext_apply fun X => by
    simp only [add_apply, zero_apply]
    calc
      S (f.op X * S 1) = S (f.op X * 1) := (hS (f.op X) 1).2.symm
      _ = S (f.op X) := by rw [mul_one]
      _ = f.op X := f.space_apply X

/-- Right distributivity `(f ⊕_S g) · k = (f · k) ⊕_S (g · k)` in `Endo S`. -/
theorem add_mul_endo (hS : IsSpace S) (f g k : Endo S) :
    add hS f g * k = add hS (f * k) (g * k) :=
  ext rfl

/-- Multiplicative monoid structure on `Endo S` for a space `S`. -/
@[instance_reducible]
def monoid (hS : IsSpace S) : Monoid (Endo S) where
  mul := (· * ·)
  mul_assoc _ _ _ := ext rfl
  one := one hS
  one_mul := one_mul_endo hS
  mul_one := mul_one_endo hS

/-- Section 6.2: The endomorphisms of any space `S` form a semiring (`DataSemiring`). -/
@[instance_reducible]
def dataSemiring (hS : IsSpace S) : DataSemiring (Endo S) where
  add := add hS
  add_assoc := add_assoc_endo hS
  zero := zero hS
  zero_add := zero_add_endo hS
  add_zero := add_zero_endo hS
  nsmul := @nsmulRec (Endo S) ⟨zero hS⟩ ⟨add hS⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  mul := (· * ·)
  mul_assoc _ _ _ := ext rfl
  one := one hS
  one_mul := one_mul_endo hS
  mul_one := mul_one_endo hS
  add_mul := add_mul_endo hS

/-- In the semiring of a space `S`, `1 = 0` if and only if `S` is a constant space `const K`. -/
theorem one_eq_zero_iff_const (hS : IsSpace S) :
    one hS = zero hS ↔ ∃ K : D, S = DataOp.const K := by
  constructor
  · intro h
    refine ⟨S 1, DataOp.ext fun X => ?_⟩
    exact congrFun (congrArg Endo.op h) X
  · rintro ⟨K, rfl⟩
    exact ext_apply fun _ => rfl

/-! ### Semiring Features of a Space `S` (Section 6.2 Bullets 1–8) -/

/-- Bullet 1 (Subspaces): An endomorphism `s` of `S` is a subspace of `S` if `s` is a space. -/
def IsSubspace (s : Endo S) : Prop := IsSpace s.op

/-- Every data contained in a subspace `s` of `S` is contained in `S`, every endomorphism of `s`
is an endomorphism of `S`, `s` partially distributes from the left
`s · (f ⊕_S g) = s · ((s · f) ⊕_S (s · g))`, and `1_S` and `0_S` are always subspaces of `S`. -/
theorem subspace_properties (hS : IsSpace S) {s : Endo S} (hs : IsSubspace s) :
    (∀ X : D, MemSpace s.op X → MemSpace S X) ∧
      (∀ e : Endo s.op, IsEndomorphism S e.op) ∧
      (∀ f g : Endo S, s * add hS f g = s * add hS (s * f) (s * g)) ∧
      IsSubspace (one hS) ∧
      IsSubspace (zero hS) := by
  refine ⟨?_, ?_, ?_, hS, ?_⟩
  · intro X hX
    calc
      S X = S (s.op X) := by rw [hX]
      _ = s.op X := s.space_apply X
      _ = X := hX
  · intro e
    refine ⟨?_, ?_⟩
    · calc
        e.op * S = (e.op * s.op) * S := by rw [e.mul_space]
        _ = e.op * (s.op * S) := by rw [mul_assoc]
        _ = e.op * s.op := by rw [s.mul_space]
        _ = e.op := e.mul_space
    · calc
        S * e.op = S * (s.op * e.op) := by rw [e.space_mul]
        _ = (S * s.op) * e.op := by rw [← mul_assoc]
        _ = s.op * e.op := by rw [s.space_mul]
        _ = e.op := e.space_mul
  · intro f g
    ext X
    simp only [mul_apply, add_apply, apply_space]
    exact hs.eq5 (f.op X) (g.op X)
  · intro X Y
    exact ⟨rfl, rfl⟩

/-- Bullet 2 (Constants): An endomorphism `k` of `S` is a constant if `k · 0_S = k`. -/
def IsConstant (hS : IsSpace S) (k : Endo S) : Prop :=
  k * zero hS = k

/-- Construction of the constant endomorphism associated to an element `K ∈ SpaceCarrier S`. -/
def ofSpaceCarrier (K : SpaceCarrier S) : Endo S where
  op := DataOp.const K.1
  mul_space := rfl
  space_mul := DataOp.ext fun _ => K.2

/-- Every constant of `S` is a subspace of `S`, constants are in bijection with `SpaceCarrier S`,
and the constants form a two-sided (in particular, left) ideal of `Endo S` closed under `·` and
`⊕_S`. -/
theorem constant_properties (hS : IsSpace S) :
    (∀ k : Endo S, IsConstant hS k ↔ ∃ K : SpaceCarrier S, k = ofSpaceCarrier K) ∧
      (∀ k : Endo S, IsConstant hS k → IsSubspace k) ∧
      (∀ k : Endo S, ∀ f : Endo S, IsConstant hS k →
        k * f = k ∧ IsConstant hS (k * f) ∧ IsConstant hS (f * k)) ∧
      (∀ k l : Endo S, IsConstant hS k → IsConstant hS l → IsConstant hS (add hS k l)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    constructor
    · intro hk
      refine ⟨⟨k.op (S 1), k.space_apply (S 1)⟩, ext_apply fun X => ?_⟩
      exact (congrFun (congrArg Endo.op hk) X).symm
    · rintro ⟨K, rfl⟩
      exact ext_apply fun _ => rfl
  · intro k hk X Y
    have h1 : ∀ Z, k.op Z = k.op (S 1) := fun Z =>
      (congrFun (congrArg Endo.op hk) Z).symm
    exact ⟨(h1 (X * Y)).trans (h1 (k.op X * Y)).symm,
           (h1 (X * Y)).trans (h1 (X * k.op Y)).symm⟩
  · intro k f hk
    have hkf : k * f = k := by
      calc
        k * f = (k * zero hS) * f := by rw [hk]
        _ = k * (zero hS * f) := by rw [mul_assoc]
        _ = k * zero hS := by rw [zero_mul_endo]
        _ = k := hk
    refine ⟨hkf, hkf.symm ▸ hk, ?_⟩
    dsimp [IsConstant]
    rw [mul_assoc, hk]
  · intro k l hk hl
    dsimp [IsConstant]
    rw [add_mul_endo, hk, hl]

/-- Bijection between constant endomorphisms of a space `S` and elements of `SpaceCarrier S`. -/
def constantEquivSpaceCarrier (hS : IsSpace S) :
    {k : Endo S // Endo.IsConstant hS k} ≃ SpaceCarrier S where
  toFun k := ⟨k.1.op (S 1), k.1.space_apply (S 1)⟩
  invFun K := ⟨ofSpaceCarrier K, ext_apply fun _ => rfl⟩
  left_inv k := Subtype.ext <| ext_apply fun X => (congrFun (congrArg Endo.op k.2) X)
  right_inv _ := rfl

/-- Bullet 3 (Homomorphisms): An endomorphism `h` of `S` is a homomorphism of `S` if it distributes
over `⊕_S` from the left (`h · (f ⊕_S g) = (h · f) ⊕_S (h · g)`). -/
def IsHom (hS : IsSpace S) (h : Endo S) : Prop :=
  ∀ f g : Endo S, h * add hS f g = add hS (h * f) (h * g)

/-- The homomorphisms of a space `S` are precisely the endomorphisms that distribute over addition
`⊕_S` from both the left and the right. -/
theorem isHom_iff_both_distrib (hS : IsSpace S) (h : Endo S) :
    Endo.IsHom hS h ↔
      (∀ f g : Endo S, h * Endo.add hS f g = Endo.add hS (h * f) (h * g)) ∧
        (∀ f g : Endo S, Endo.add hS f g * h = Endo.add hS (f * h) (g * h)) :=
  ⟨fun hh => ⟨hh, fun f g => add_mul_endo hS f g h⟩, fun hh => hh.1⟩

/-- `0_S` and `1_S` are homomorphisms of `S`, homomorphisms are closed under composition, and if
`S` is algebraic, the homomorphisms form a subsemiring of `Endo S`. -/
theorem hom_properties (hS : IsSpace S) :
    IsHom hS (zero hS) ∧
      IsHom hS (one hS) ∧
      (∀ f g : Endo S, IsHom hS f → IsHom hS g → IsHom hS (f * g)) ∧
      (DataOp.IsAlgebraic S →
        @IsDataSubsemiring (Endo S) (dataSemiring hS) {h | IsHom hS h}) := by
  let : DataSemiring (Endo S) := dataSemiring hS
  have hZero : IsHom hS (zero hS) := fun f g => ext_apply fun X => by
    simp only [mul_apply, zero_apply, add_apply]
    calc
      S 1 = S (1 * 1) := by rw [mul_one]
      _ = S (S 1 * S 1) := hS.eq5 1 1
  have hOne : IsHom hS (one hS) := fun f g => by
    simp only [one_mul_endo]
  have hMul : ∀ f g : Endo S, IsHom hS f → IsHom hS g → IsHom hS (f * g) := by
    intro f g hf hg a b
    calc
      (f * g) * add hS a b = f * (g * add hS a b) := by rw [mul_assoc]
      _ = f * add hS (g * a) (g * b) := by rw [hg a b]
      _ = add hS ((f * g) * a) ((f * g) * b) := by rw [hf, mul_assoc, mul_assoc]
  refine ⟨hZero, hOne, hMul, fun halg =>
    ⟨hZero, hOne, ?_, fun {_ _} hf hg => hMul _ _ hf hg⟩⟩
  intro h₁ h₂ hh₁ hh₂ f g
  have hcomm : ∀ a b : Endo S, add hS a b = add hS b a := fun a b =>
    ext_apply fun X => halg (a.op X) (b.op X)
  change add hS h₁ h₂ * add hS f g =
    add hS (add hS h₁ h₂ * f) (add hS h₁ h₂ * g)
  rw [add_mul_endo, hh₁ f g, hh₂ f g, add_mul_endo, add_mul_endo,
      add_assoc_endo, ← add_assoc_endo hS (h₁ * g), hcomm (h₁ * g) (h₂ * f),
      add_assoc_endo, ← add_assoc_endo]

/-- Bullet 4 (Group of units): An endomorphism `u` of `S` is a unit if it has a two-sided
multiplicative inverse in `Endo S`. -/
def IsUnitEndo (hS : IsSpace S) (u : Endo S) : Prop :=
  ∃ v : Endo S, u * v = one hS ∧ v * u = one hS

/-- Characterization of `Endo.IsUnitEndo` as canonical Mathlib unit membership `IsUnit` in the
monoid `Endo.monoid hS`. -/
theorem isUnitEndo_iff_isUnit (hS : IsSpace S) (u : Endo S) :
    Endo.IsUnitEndo hS u ↔ @IsUnit (Endo S) (Endo.monoid hS) u := by
  let : Monoid (Endo S) := Endo.monoid hS
  constructor
  · rintro ⟨v, huv, hvu⟩
    exact ⟨⟨u, v, huv, hvu⟩, rfl⟩
  · rintro ⟨⟨u', v, huv, hvu⟩, rfl⟩
    exact ⟨v, huv, hvu⟩

/-- Bullet 5 (Central endomorphisms): An endomorphism `f` of `S` is central if it commutes with
every unit of `S`. -/
def IsCentral (hS : IsSpace S) (f : Endo S) : Prop :=
  ∀ u : Endo S, IsUnitEndo hS u → f * u = u * f

/-- `1_S` is always central, central endomorphisms are closed under multiplication, and both
`IsCentral hS (zero hS)` and the subsemiring property of `{f | IsCentral hS f ∧ IsHom hS f}` hold
if and only if `S` is a 1-element constant space `const K` (since on any non-constant space a
transposition unit moves `S 1`). -/
theorem central_properties (hS : IsSpace S) :
    IsCentral hS (one hS) ∧
      (∀ f g : Endo S, IsCentral hS f → IsCentral hS g → IsCentral hS (f * g)) ∧
      (IsCentral hS (zero hS) ↔ ∃ K : D, S = DataOp.const K) ∧
      (@IsDataSubsemiring (Endo S) (dataSemiring hS) {f | IsCentral hS f ∧ IsHom hS f} ↔
        ∃ K : D, S = DataOp.const K) := by
  let : DataSemiring (Endo S) := dataSemiring hS
  have hOne : IsCentral hS (one hS) := fun u _ => by
    rw [one_mul_endo, mul_one_endo]
  have hMul : ∀ f g : Endo S, IsCentral hS f → IsCentral hS g → IsCentral hS (f * g) := by
    intro f g hf hg u hu
    calc
      (f * g) * u = f * (g * u) := by rw [mul_assoc]
      _ = f * (u * g) := by rw [hg u hu]
      _ = (f * u) * g := by rw [← mul_assoc]
      _ = (u * f) * g := by rw [hf u hu]
      _ = u * (f * g) := by rw [mul_assoc]
  have hZeroIff : IsCentral hS (zero hS) ↔ ∃ K : D, S = DataOp.const K := by
    classical
    constructor
    · intro h0
      refine ⟨S 1, DataOp.ext fun X => ?_⟩
      by_contra hSX
      simp only [DataOp.const_apply] at hSX
      let uOp : DataOp D := fun Y =>
        if S Y = S 1 then S X else if S Y = S X then S 1 else S Y
      have huMulS : uOp * S = uOp := DataOp.ext fun Y => by
        change uOp (S Y) = uOp Y
        simp only [uOp, hS.apply_apply]
      have hSMulU : S * uOp = uOp := DataOp.ext fun Y => by
        change S (uOp Y) = uOp Y
        simp only [uOp]
        split_ifs <;> exact hS.apply_apply _
      let u : Endo S := ⟨uOp, huMulS, hSMulU⟩
      have huu : u * u = one hS := ext_apply fun Y => by
        simp only [mul_apply, one_apply, u, uOp]
        by_cases h1 : S Y = S 1
        · simp only [h1, ↓reduceIte, hS.apply_apply, hSX]
        · by_cases h2 : S Y = S X
          · simp only [h2, hSX, ↓reduceIte, hS.apply_apply]
          · simp only [h1, h2, ↓reduceIte, hS.apply_apply]
      have hUnit : IsUnitEndo hS u := ⟨u, huu, huu⟩
      have hEq := congrFun (congrArg Endo.op (h0 u hUnit)) 1
      simp only [zero_mul_endo, zero_apply, mul_apply, u, uOp, hS.apply_apply, ↓reduceIte] at hEq
      exact hSX hEq.symm
    · intro hConst
      rw [← (one_eq_zero_iff_const hS).mpr hConst]
      exact hOne
  have hSubIff :
      @IsDataSubsemiring (Endo S) (dataSemiring hS) {f | IsCentral hS f ∧ IsHom hS f} ↔
        ∃ K : D, S = DataOp.const K := by
    constructor
    · intro hSub
      exact hZeroIff.mp hSub.zero_mem.1
    · intro hConst
      have hSub := (hom_properties hS).2.2.2 (by
        rcases hConst with ⟨K, rfl⟩
        exact fun _ _ => rfl)
      have hAllOne : ∀ f : Endo S, f = one hS := by
        rcases hConst with ⟨K, rfl⟩
        intro f
        exact ext_apply fun X => by
          rw [← f.space_apply X]; rfl
      refine ⟨⟨hZeroIff.mpr hConst, hSub.zero_mem⟩, ⟨hOne, hSub.one_mem⟩, ?_, ?_⟩
      · intro f g _ _
        refine ⟨?_, hSub.add_mem (hAllOne f ▸ hSub.one_mem) (hAllOne g ▸ hSub.one_mem)⟩
        change IsCentral hS (add hS f g)
        rw [hAllOne (add hS f g)]
        exact hOne
      · intro f g hf hg
        exact ⟨hMul f g hf.1 hg.1, hSub.mul_mem hf.2 hg.2⟩
  exact ⟨hOne, hMul, hZeroIff, hSubIff⟩

/-- Automorphism-central endomorphism: an endomorphism `f` of `S` that commutes with every unit
homomorphism (automorphism) of `S`. -/
def IsAutCentral (hS : IsSpace S) (f : Endo S) : Prop :=
  ∀ u : Endo S, IsUnitEndo hS u → IsHom hS u → f * u = u * f

/-- Repaired Section 6.2 Bullet 5 for automorphism-centrality: `0_S` and `1_S` are
automorphism-central, automorphism-central endomorphisms are closed under composition, and when
`S` is algebraic the automorphism-central homomorphisms form a subsemiring of `Endo S`. -/
theorem autCentral_properties (hS : IsSpace S) :
    IsAutCentral hS (zero hS) ∧
      IsAutCentral hS (one hS) ∧
      (∀ f g : Endo S, IsAutCentral hS f → IsAutCentral hS g → IsAutCentral hS (f * g)) ∧
      (DataOp.IsAlgebraic S →
        @IsDataSubsemiring (Endo S) (dataSemiring hS)
          {f | IsAutCentral hS f ∧ IsHom hS f}) := by
  let : DataSemiring (Endo S) := dataSemiring hS
  have hZero : IsAutCentral hS (zero hS) := by
    intro u ⟨v, huv, _⟩ huHom
    have hv : u.op (v.op (S 1)) = S 1 := by
      have := congrFun (congrArg Endo.op huv) (S 1)
      simpa only [mul_apply, one_apply, hS.apply_apply] using this
    let kX : Endo S := ofSpaceCarrier ⟨v.op (S 1), v.space_apply (S 1)⟩
    have hhom := congrFun (congrArg Endo.op (huHom (zero hS) kX)) 1
    simp only [mul_apply, add_apply, zero_apply, kX, ofSpaceCarrier,
      DataOp.const_apply] at hhom
    have h1 : u.op (S (S 1 * v.op (S 1))) = S 1 := by
      rw [← (hS 1 (v.op (S 1))).1, one_mul, v.space_apply, hv]
    rw [h1, hv] at hhom
    have huS1 : u.op (S 1) = S 1 := by
      calc
        u.op (S 1) = S (u.op (S 1) * 1) := by rw [mul_one, u.space_apply]
        _ = S (u.op (S 1) * S 1) := (hS (u.op (S 1)) 1).2
        _ = S 1 := hhom.symm
    ext X
    simp only [zero_mul_endo, zero_apply, mul_apply]
    exact huS1.symm
  have hOne : IsAutCentral hS (one hS) := fun u _ _ => by
    rw [one_mul_endo, mul_one_endo]
  have hMul : ∀ f g : Endo S,
      IsAutCentral hS f → IsAutCentral hS g → IsAutCentral hS (f * g) := by
    intro f g hf hg u hu huHom
    calc
      (f * g) * u = f * (g * u) := by rw [mul_assoc]
      _ = f * (u * g) := by rw [hg u hu huHom]
      _ = (f * u) * g := by rw [← mul_assoc]
      _ = (u * f) * g := by rw [hf u hu huHom]
      _ = u * (f * g) := by rw [mul_assoc]
  refine ⟨hZero, hOne, hMul, fun halg => ?_⟩
  have hSub := (hom_properties hS).2.2.2 halg
  refine ⟨⟨hZero, hSub.zero_mem⟩, ⟨hOne, hSub.one_mem⟩, ?_,
    fun {_ _} hf hg => ⟨hMul _ _ hf.1 hg.1, hSub.mul_mem hf.2 hg.2⟩⟩
  intro f g hf hg
  refine ⟨fun u hu huHom => ?_, hSub.add_mem hf.2 hg.2⟩
  change add hS f g * u = u * add hS f g
  rw [add_mul_endo, hf.1 u hu huHom, hg.1 u hu huHom, ← huHom f g]

/-- Bullet 6 (Idempotents): The idempotent relation `f ≤ᵢ g` defined by `f · g = f`. -/
def idempLe (f g : Endo S) : Prop := f * g = f

/-- Symmetric idempotent relation `f ~ᵢ g` defined by `f ≤ᵢ g ∧ g ≤ᵢ f`. -/
def idempEquiv (f g : Endo S) : Prop := idempLe f g ∧ idempLe g f

/-- An endomorphism `f` is idempotent if and only if `f ~ᵢ f`. -/
lemma idempEquiv_self_iff (f : Endo S) : idempEquiv f f ↔ f * f = f :=
  ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- If `f ~ᵢ g`, both `f` and `g` are idempotent; `~ᵢ` is symmetric and transitive; `1_S` is the
maximum idempotent (`f ≤ᵢ 1_S`); and every constant is minimal (`k ≤ᵢ g` for all `g`) and all
constants are `~ᵢ`-equivalent to each other. -/
theorem idempotent_order_properties (hS : IsSpace S) :
    (∀ f g : Endo S, idempEquiv f g → f * f = f ∧ g * g = g) ∧
      (∀ f g : Endo S, idempEquiv f g → idempEquiv g f) ∧
      (∀ f g h : Endo S, idempEquiv f g → idempEquiv g h → idempEquiv f h) ∧
      (∀ f : Endo S, idempLe f (one hS)) ∧
      (∀ k g : Endo S, IsConstant hS k → idempLe k g) ∧
      (∀ k l : Endo S, IsConstant hS k → IsConstant hS l → idempEquiv k l) := by
  refine ⟨?_, fun _ _ ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩, ?_, fun f => mul_one_endo hS f, ?_, ?_⟩
  · rintro f g ⟨hfg, hgf⟩
    refine ⟨?_, ?_⟩
    · calc
        f * f = (f * g) * f := by rw [hfg]
        _ = f * (g * f) := by rw [mul_assoc]
        _ = f * g := by rw [hgf]
        _ = f := hfg
    · calc
        g * g = (g * f) * g := by rw [hgf]
        _ = g * (f * g) := by rw [mul_assoc]
        _ = g * f := by rw [hfg]
        _ = g := hgf
  · rintro f g h ⟨hfg, hgf⟩ ⟨hgh, hhg⟩
    refine ⟨?_, ?_⟩
    · calc
        f * h = (f * g) * h := by rw [hfg]
        _ = f * (g * h) := by rw [mul_assoc]
        _ = f * g := by rw [hgh]
        _ = f := hfg
    · calc
        h * f = (h * g) * f := by rw [hhg]
        _ = h * (g * f) := by rw [mul_assoc]
        _ = h * g := by rw [hgf]
        _ = h := hhg
  · intro k g hk
    exact (constant_properties hS).2.2.1 k g hk |>.1
  · intro k l hk hl
    exact ⟨(constant_properties hS).2.2.1 k l hk |>.1,
           (constant_properties hS).2.2.1 l k hl |>.1⟩

end Endo

/-- Canonical bijection `Endo pass ≃ DataOp D` identifying endomorphisms of `DataOp.pass` with
all data operators on `D`. -/
def passEndoEquivDataOp {D : Type*} [Monoid D] :
    Endo (DataOp.pass : DataOp D) ≃ DataOp D where
  toFun f := f.op
  invFun A := ⟨A, rfl, rfl⟩
  left_inv _ := Endo.ext rfl
  right_inv _ := rfl

/-- The endomorphism semiring of the space `DataOp.pass` coincides via `passEndoEquivDataOp` with
the global data-operator algebra on `DataOp D`, preserving `1`, `0`, `*`, and `+`. -/
theorem pass_endo_semiring_eq_global {D : Type*} [Monoid D] :
    let hPass : IsSpace (DataOp.pass : DataOp D) := (isSpace_pass_null_const (1 : D)).1
    passEndoEquivDataOp (Endo.one hPass) = (1 : DataOp D) ∧
      passEndoEquivDataOp (Endo.zero hPass) = (0 : DataOp D) ∧
      (∀ f g : Endo (DataOp.pass : DataOp D),
        passEndoEquivDataOp (f * g) = passEndoEquivDataOp f * passEndoEquivDataOp g) ∧
      (∀ f g : Endo (DataOp.pass : DataOp D),
        passEndoEquivDataOp (Endo.add hPass f g) =
          passEndoEquivDataOp f + passEndoEquivDataOp g) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Counterexample on `Multiplicative (ZMod 2)` with `S = DataOp.pass`: the involution
`u(x) = x * ofAdd 1` is a unit of `S` that does not commute with `Endo.zero hS`, so `Endo.zero hS`
is not central and the central homomorphisms do not form a subsemiring of `Endo S`. -/
theorem central_zero_not_central_zmod2 :
    let S : DataOp (Multiplicative (ZMod 2)) := DataOp.pass
    let hS : IsSpace S := (isSpace_pass_null_const (1 : Multiplicative (ZMod 2))).1
    let u : Endo S := ⟨fun x => x * Multiplicative.ofAdd 1, rfl, rfl⟩
    Endo.IsUnitEndo hS u ∧
      Endo.zero hS * u ≠ u * Endo.zero hS ∧
      ¬ Endo.IsCentral hS (Endo.zero hS) ∧
      ¬ @IsDataSubsemiring (Endo S) (Endo.dataSemiring hS)
        {f | Endo.IsCentral hS f ∧ Endo.IsHom hS f} := by
  dsimp
  set S : DataOp (Multiplicative (ZMod 2)) := DataOp.pass
  set hS : IsSpace S := (isSpace_pass_null_const (1 : Multiplicative (ZMod 2))).1
  set u : Endo S := ⟨fun x => x * Multiplicative.ofAdd 1, rfl, rfl⟩
  have huu : u * u = Endo.one hS := Endo.ext_apply fun x => by
    have h2 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
    exact congrArg Multiplicative.ofAdd (h2 (Multiplicative.toAdd x))
  have hUnit : Endo.IsUnitEndo hS u := ⟨u, huu, huu⟩
  have hNe : Endo.zero hS * u ≠ u * Endo.zero hS := fun hEq => by
    have h1 := congrFun (congrArg Endo.op hEq) (Multiplicative.ofAdd 0)
    revert h1
    decide
  have hNotCent : ¬ Endo.IsCentral hS (Endo.zero hS) := fun hC => hNe (hC u hUnit)
  let : DataSemiring (Endo S) := Endo.dataSemiring hS
  exact ⟨hUnit, hNe, hNotCent, fun hSub => hNotCent hSub.zero_mem.1⟩

/-- Non-degenerate witness for `Endo.autCentral_properties`: on the infinite algebraic space
`DataOp.pass : DataOp (Multiplicative ℕ)`, `1_S ≠ 0_S` and the automorphism-central homomorphisms
form a genuine `IsDataSubsemiring` of `Endo S`. -/
theorem autCentral_subsemiring_nat :
    let S : DataOp (Multiplicative ℕ) := DataOp.pass
    let hS : IsSpace S := (isSpace_pass_null_const (1 : Multiplicative ℕ)).1
    Endo.one hS ≠ Endo.zero hS ∧
      @IsDataSubsemiring (Endo S) (Endo.dataSemiring hS)
        {f | Endo.IsAutCentral hS f ∧ Endo.IsHom hS f} := by
  dsimp
  set S : DataOp (Multiplicative ℕ) := DataOp.pass
  set hS : IsSpace S := (isSpace_pass_null_const (1 : Multiplicative ℕ)).1
  have hNe : Endo.one hS ≠ Endo.zero hS := fun hEq => by
    have h1 := congrArg Multiplicative.toAdd
      (congrFun (congrArg Endo.op hEq) (Multiplicative.ofAdd 1))
    simp only [Endo.one_apply, Endo.zero_apply, S, DataOp.pass_apply, toAdd_ofAdd, toAdd_one] at h1
    omega
  have halg : DataOp.IsAlgebraic S := fun X Y => mul_comm X Y
  exact ⟨hNe, (Endo.autCentral_properties hS).2.2.2 halg⟩

/-- Bullet 7 (Neutral spaces): Space `S` is neutral if addition `⊕_S` in `Endo S` has left and
right cancellation. -/
def IsNeutralSpace {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S) : Prop :=
  (∀ f g h : Endo S, Endo.add hS f g = Endo.add hS f h → g = h) ∧
    (∀ f g h : Endo S, Endo.add hS g f = Endo.add hS h f → g = h)

/-- Neutrality of `S` guarantees `h · 0_S = 0_S` for every homomorphism `h` of `S`, and guarantees
that `f ⊕_S f = f` implies `f = 0_S`. -/
theorem neutralSpace_properties {D : Type*} [Monoid D] {S : DataOp D}
    (hS : IsSpace S) (hNeut : IsNeutralSpace hS) :
    (∀ h : Endo S, Endo.IsHom hS h → h * Endo.zero hS = Endo.zero hS) ∧
      (∀ f : Endo S, Endo.add hS f f = f → f = Endo.zero hS) := by
  refine ⟨?_, ?_⟩
  · intro h hh
    apply hNeut.1 (h * Endo.zero hS)
    calc
      Endo.add hS (h * Endo.zero hS) (h * Endo.zero hS) =
          h * Endo.add hS (Endo.zero hS) (Endo.zero hS) := (hh _ _).symm
      _ = h * Endo.zero hS := by rw [Endo.add_zero_endo]
      _ = Endo.add hS (h * Endo.zero hS) (Endo.zero hS) := (Endo.add_zero_endo hS _).symm
  · intro f hf
    apply hNeut.1 f
    calc
      Endo.add hS f f = f := hf
      _ = Endo.add hS f (Endo.zero hS) := (Endo.add_zero_endo hS f).symm

/-- Non-degenerate witness for `IsNeutralSpace`: `DataOp.pass : DataOp (Multiplicative ℕ)` is a
neutral space with `1_S ≠ 0_S`. -/
theorem isNeutralSpace_pass_nat :
    let hS : IsSpace (DataOp.pass : DataOp (Multiplicative ℕ)) :=
      (isSpace_pass_null_const (1 : Multiplicative ℕ)).1
    IsNeutralSpace hS ∧ Endo.one hS ≠ Endo.zero hS := by
  dsimp
  set hS : IsSpace (DataOp.pass : DataOp (Multiplicative ℕ)) :=
    (isSpace_pass_null_const (1 : Multiplicative ℕ)).1
  refine ⟨⟨?_, ?_⟩, (autCentral_subsemiring_nat).1⟩
  · intro f g h hEq
    refine Endo.ext_apply fun X => Multiplicative.toAdd.injective ?_
    have hX := congrArg Multiplicative.toAdd (congrFun (congrArg Endo.op hEq) X)
    simp only [Endo.add_apply, DataOp.pass_apply, toAdd_mul] at hX
    exact Nat.add_left_cancel hX
  · intro f g h hEq
    refine Endo.ext_apply fun X => Multiplicative.toAdd.injective ?_
    have hX := congrArg Multiplicative.toAdd (congrFun (congrArg Endo.op hEq) X)
    simp only [Endo.add_apply, DataOp.pass_apply, toAdd_mul] at hX
    exact Nat.add_right_cancel hX

/-- Bullet 8 (Semilattice spaces): Space `S` is a semilattice space if `S` is algebraic and
`f ⊕_S f = f` for all endomorphisms `f` of `S`. -/
def IsSemilatticeSpace {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S) : Prop :=
  DataOp.IsAlgebraic S ∧ ∀ f : Endo S, Endo.add hS f f = f

/-- When `S` is distributive, `(f ⊕_S g) = f + g` for all endomorphisms `f, g` of `S`, and the
homomorphisms of `S` are precisely the distributive endomorphisms of `S`. -/
theorem distributiveSpace_add_and_hom_iff {D : Type*} [Monoid D] {S : DataOp D}
    (hS : IsSpace S) (hDist : DataOp.IsDistributive S) :
    (∀ f g : Endo S, (Endo.add hS f g).op = f.op + g.op) ∧
      (∀ h : Endo S, Endo.IsHom hS h ↔ DataOp.IsDistributive h.op) := by
  have hAdd : ∀ f g : Endo S, (Endo.add hS f g).op = f.op + g.op := by
    intro f g
    ext X
    simp only [Endo.add_apply, DataOp.add_apply]
    rw [hDist (f.op X) (g.op X), f.space_apply, g.space_apply]
  refine ⟨hAdd, fun h => ?_⟩
  constructor
  · intro hHom X Y
    let f : Endo S := ⟨S * DataOp.const X, by ext Z; simp, by rw [← mul_assoc, hS.mul_self]⟩
    let g : Endo S := ⟨S * DataOp.const Y, by ext Z; simp, by rw [← mul_assoc, hS.mul_self]⟩
    have h1 := congrFun (congrArg Endo.op (hHom f g)) 1
    simp only [Endo.mul_op, hAdd f g, hAdd (h * f) (h * g), DataOp.mul_apply,
      DataOp.add_apply] at h1
    dsimp [f, g] at h1
    calc
      h.op (X * Y) = h.op (S (X * Y)) := (h.apply_space (X * Y)).symm
      _ = h.op (S X * S Y) := by rw [hDist X Y]
      _ = h.op (S X) * h.op (S Y) := h1
      _ = h.op X * h.op Y := by rw [h.apply_space X, h.apply_space Y]
  · intro hDistH f g
    ext X
    simp only [Endo.mul_op, hAdd f g, hAdd (h * f) (h * g), DataOp.mul_apply,
      DataOp.add_apply]
    exact hDistH (f.op X) (g.op X)

/-! ### Section 6.3: Isomorphic Spaces have Isomorphic Semirings (Figure 1) -/

section Isomorphisms

variable {D : Type*} [Monoid D]

/-- Figure 1 (center): A homomorphism `S --h--> T` is a monomorphism if `h · α = h · β` implies
`α = β` for all morphisms `X --α,β--> S`. -/
def IsMonomorphism (S T h : DataOp D) : Prop :=
  IsHomomorphism S T h ∧
    ∀ (X : DataOp D) (α β : DataOp D),
      IsMorphism X S α → IsMorphism X S β → h * α = h * β → α = β

/-- Figure 1 (right): A homomorphism `S --h--> T` is an epimorphism if `α · h = β · h` implies
`α = β` for all morphisms `T --α,β--> X`. -/
def IsEpimorphism (S T h : DataOp D) : Prop :=
  IsHomomorphism S T h ∧
    ∀ (X : DataOp D) (α β : DataOp D),
      IsMorphism T X α → IsMorphism T X β → α * h = β * h → α = β

/-- Figure 1 (left): An isomorphism between spaces `S` and `T` consists of homomorphisms
`S --h--> T` and `T --h'--> S` such that `h' · h = S` and `h · h' = T`. -/
structure SpaceIso (S T : DataOp D) where
  /-- Forward homomorphism `S --h--> T`. -/
  hom : DataOp D
  /-- Inverse homomorphism `T --h'--> S`. -/
  inv : DataOp D
  /-- `hom` is a homomorphism `S → T`. -/
  isHom_hom : IsHomomorphism S T hom
  /-- `inv` is a homomorphism `T → S`. -/
  isHom_inv : IsHomomorphism T S inv
  /-- Left inverse identity `h' · h = S`. -/
  inv_mul_hom : inv * hom = S
  /-- Right inverse identity `h · h' = T`. -/
  hom_mul_inv : hom * inv = T

/-- Given a space isomorphism `e : SpaceIso S T`, the conjugation map `f ↦ h' · f · h` on
endomorphisms of `T`. -/
def SpaceIso.conjEndo {S T : DataOp D} (e : SpaceIso S T) (f : Endo T) : Endo S where
  op := e.inv * f.op * e.hom
  mul_space := by rw [mul_assoc, e.isHom_hom.1.1]
  space_mul := by rw [← mul_assoc, ← mul_assoc, e.isHom_inv.1.2]

/-- Reverse conjugation map `g ↦ h · g · h'` on endomorphisms of `S`. -/
def SpaceIso.unjEndo {S T : DataOp D} (e : SpaceIso S T) (g : Endo S) : Endo T where
  op := e.hom * g.op * e.inv
  mul_space := by rw [mul_assoc, e.isHom_inv.1.1]
  space_mul := by rw [← mul_assoc, ← mul_assoc, e.isHom_hom.1.2]

/-- Section 6.3: Given an isomorphism `e : SpaceIso S T` (Figure 1), `f ↦ h' · f · h` is a
bijection `Endo T ≃ Endo S` preserving multiplication, addition, `1`, and `0`. -/
theorem spaceIso_endomorphism_semiring_iso {S T : DataOp D}
    (hS : IsSpace S) (hT : IsSpace T) (e : SpaceIso S T) :
    (∀ f : Endo T, e.unjEndo (e.conjEndo f) = f) ∧
      (∀ g : Endo S, e.conjEndo (e.unjEndo g) = g) ∧
      (∀ f₁ f₂ : Endo T, e.conjEndo (f₁ * f₂) = e.conjEndo f₁ * e.conjEndo f₂) ∧
      (∀ f₁ f₂ : Endo T,
        e.conjEndo (Endo.add hT f₁ f₂) =
          Endo.add hS (e.conjEndo f₁) (e.conjEndo f₂)) ∧
      e.conjEndo (Endo.one hT) = Endo.one hS ∧
      e.conjEndo (Endo.zero hT) = Endo.zero hS := by
  have hLeft : ∀ f : Endo T, e.unjEndo (e.conjEndo f) = f := fun f => Endo.ext <| by
    dsimp [SpaceIso.unjEndo, SpaceIso.conjEndo]
    calc
      e.hom * (e.inv * f.op * e.hom) * e.inv =
          (e.hom * e.inv) * f.op * (e.hom * e.inv) := by simp [mul_assoc]
      _ = T * f.op * T := by rw [e.hom_mul_inv]
      _ = f.op := by rw [f.space_mul, f.mul_space]
  have hRight : ∀ g : Endo S, e.conjEndo (e.unjEndo g) = g := fun g => Endo.ext <| by
    dsimp [SpaceIso.unjEndo, SpaceIso.conjEndo]
    calc
      e.inv * (e.hom * g.op * e.inv) * e.hom =
          (e.inv * e.hom) * g.op * (e.inv * e.hom) := by simp [mul_assoc]
      _ = S * g.op * S := by rw [e.inv_mul_hom]
      _ = g.op := by rw [g.space_mul, g.mul_space]
  have hMul : ∀ f₁ f₂ : Endo T,
      e.conjEndo (f₁ * f₂) = e.conjEndo f₁ * e.conjEndo f₂ := fun f₁ f₂ => Endo.ext <| by
    dsimp [SpaceIso.conjEndo]
    calc
      e.inv * (f₁.op * f₂.op) * e.hom =
          e.inv * (f₁.op * (T * f₂.op)) * e.hom := by rw [f₂.space_mul]
      _ = e.inv * (f₁.op * ((e.hom * e.inv) * f₂.op)) * e.hom := by rw [e.hom_mul_inv]
      _ = (e.inv * f₁.op * e.hom) * (e.inv * f₂.op * e.hom) := by simp [mul_assoc]
  have hAdd : ∀ f₁ f₂ : Endo T,
      e.conjEndo (Endo.add hT f₁ f₂) =
        Endo.add hS (e.conjEndo f₁) (e.conjEndo f₂) := fun f₁ f₂ => Endo.ext <| by
    dsimp [SpaceIso.conjEndo, Endo.add]
    have h1 := e.isHom_inv.2 f₁.op f₂.op ⟨f₁.mul_space, f₁.space_mul⟩
      ⟨f₂.mul_space, f₂.space_mul⟩
    dsimp [morphAdd] at h1
    rw [h1, mul_assoc, DataOp.add_mul_right_distrib, mul_assoc, mul_assoc]
  have hOne : e.conjEndo (Endo.one hT) = Endo.one hS := Endo.ext <| by
    dsimp [SpaceIso.conjEndo, Endo.one]
    rw [e.isHom_inv.1.1, e.inv_mul_hom]
  have hZero : e.conjEndo (Endo.zero hT) = Endo.zero hS := by
    let f₀ : Endo T := e.unjEndo (Endo.zero hS)
    have hf₀ : e.conjEndo f₀ = Endo.zero hS := hRight (Endo.zero hS)
    calc
      e.conjEndo (Endo.zero hT) =
          Endo.add hS (e.conjEndo (Endo.zero hT)) (Endo.zero hS) :=
        (Endo.add_zero_endo hS _).symm
      _ = Endo.add hS (e.conjEndo (Endo.zero hT)) (e.conjEndo f₀) := by rw [hf₀]
      _ = e.conjEndo (Endo.add hT (Endo.zero hT) f₀) := (hAdd _ _).symm
      _ = e.conjEndo f₀ := by rw [Endo.zero_add_endo]
      _ = Endo.zero hS := hf₀
  exact ⟨hLeft, hRight, hMul, hAdd, hOne, hZero⟩

end Isomorphisms

end Papers.arxiv_2508_14271
