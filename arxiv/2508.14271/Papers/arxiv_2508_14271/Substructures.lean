module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Youssef, "Pure Data Spaces",
   arXiv:2508.14271 (v1), https://arxiv.org/abs/2508.14271. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14271.Semirings
public import PaperLib.GroupTheory.Finite.HallUniversal.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Semialgebras, Substructures, Quotients, Fields, and the Spaces `pass` and `null`

This module formalizes Section 6.4 (*Spaces can be Semialgebras*), Section 6.5 (*Subspaces are
Substructures*), Section 6.6 (*Fields*), Section 7 (*Plan*), Section 8 (*The Space of all data*),
and Section 9 (*Null*) of Saul Youssef, *Pure Data Spaces* (`arXiv:2508.14271v1`):

- **Semialgebras (Section 6.4, Definition 5)**: Endomorphisms map constants to constants,
  homomorphisms distribute over constant addition (`hom_maps_constants_and_distributes`),
  `Semialgebra`, `CentralSemialgebra` (which collapses to `toHom k = 1_S` on every space with at
  least three elements by `centralSemialgebra_eq_one_of_three`, while inhabited on `null` by
  `nullCentralSemialgebra`), and automorphism-central semialgebras `AutCentralSemialgebra`
  (`Endo.IsAutCentral`) instantiated non-trivially on `Multiplicative ℕ`
  (`natAutCentralSemialgebra`) and `Multiplicative ℤ` (`intAutCentralSemialgebra`).
- **Subspaces as Substructures & Quotients (Section 6.5, Equations 8–9)**: Lifting of morphisms
  between subspaces (`subspace_morphism_lifting`), commuting subspaces (`isSubspace_mul_of_comm`),
  descent of homomorphisms and units into subspaces (`subspace_hom_descent`,
  `subspace_unit_descent`), and the quotient factorization `h = m · e` (`quotientSubspace`,
  `quotientSubspace_properties`) satisfying Equation 9 and characterizing `S / h = S` and
  constancy of `S / h`.
- **Field Spaces (Section 6.6, Definition 6 & Theorem 6.1)**: `IsFieldSpace`, forward and
  converse directions of Theorem 6.1 (`isFieldSpace_hom_injective_and_unit`,
  `not_isUnitEndo_of_factors_through_proper_subspace`, `not_isFieldSpace_exists_nonunit_hom`),
  field space instances for `null`, `const K`, and `pass` on every simple group
  (`isFieldSpace_of_isSimpleGroup`), plus an infinite field-space counterexample
  `theorem6_1_forward_infinite_counterexample` on Philip Hall's universal locally finite simple
  group `Group.HallGroup` refuting the unrestricted infinite forward direction of Theorem 6.1.
- **Theoretical Comparisons (Section 7)**: Nonemptiness of every space carrier
  (`spaceCarrier_nonempty`), comparison of `apConstA` and `isA` on `PureData`, and simultaneous
  domain property for morphisms out of commuting spaces (`isMorphism_of_comm_mul`).
- **The Space of All Data `pass` (Section 8)**: Uniqueness of `pass` as the space containing all
  data (`forall_memSpace_iff_eq_pass`), characterization of endomorphisms, subspaces, constants,
  homomorphisms, maximum idempotent, and the concrete semialgebra structure `passSemialgebra`.
- **The Space `null` (Section 9)**: `null` is a distributive algebraic space with a unique
  endomorphism (`instSubsingletonEndoNull`), satisfying `1 = 0`, where the unique endomorphism is
  both a homomorphism and a subspace, and `null` is minimal in the idempotent order.

## Main declarations

- `Papers.«arxiv-2508.14271».Semialgebra`, `Papers.«arxiv-2508.14271».CentralSemialgebra`,
  `Papers.«arxiv-2508.14271».centralSemialgebra_eq_one_of_three`,
  `Papers.«arxiv-2508.14271».nullCentralSemialgebra`,
  `Papers.«arxiv-2508.14271».Endo.IsAutCentral`,
  `Papers.«arxiv-2508.14271».AutCentralSemialgebra`,
  `Papers.«arxiv-2508.14271».natAutCentralSemialgebra`,
  `Papers.«arxiv-2508.14271».intAutCentralSemialgebra`
- `Papers.«arxiv-2508.14271».subspace_morphism_lifting`,
  `Papers.«arxiv-2508.14271».subspace_hom_descent`,
  `Papers.«arxiv-2508.14271».subspace_unit_descent`,
  `Papers.«arxiv-2508.14271».quotientSubspace_properties`,
  `Papers.«arxiv-2508.14271».quotientSubspace_factorization_mono`
- `Papers.«arxiv-2508.14271».IsFieldSpace`,
  `Papers.«arxiv-2508.14271».isFieldSpace_hom_injective_and_unit`,
  `Papers.«arxiv-2508.14271».isFieldSpace_of_isSimpleGroup`,
  `Papers.«arxiv-2508.14271».theorem6_1_forward_infinite_counterexample`,
  `Papers.«arxiv-2508.14271».not_isFieldSpace_exists_nonunit_hom`,
  `Papers.«arxiv-2508.14271».quotientSubspace_eq_one_not_unit_counterexample`
- `Papers.«arxiv-2508.14271».atomsDataOp`, `Papers.«arxiv-2508.14271».apConstA_isA_comparison`,
  `Papers.«arxiv-2508.14271».pass_space_properties`,
  `Papers.«arxiv-2508.14271».pass_isUnitEndo_iff_bijective`,
  `Papers.«arxiv-2508.14271».pureData_perm_invariant_iff_replicate`,
  `Papers.«arxiv-2508.14271».passHomEquivCodaFun`,
  `Papers.«arxiv-2508.14271».null_space_properties`

## Formalization notes

- In Section 6.4 (`space.tex`, lines 408–420), commuting with *all*
  units (arbitrary bijections of `SpaceCarrier S`) forces every `CentralSemialgebra` on a space
  with `≥ 3` elements to be trivial `toHom k = 1_S` (`centralSemialgebra_eq_one_of_three`);
  commuting with *automorphisms* (units that are homomorphisms, `Endo.IsAutCentral`) yields the
  non-trivial `AutCentralSemialgebra` structures `natAutCentralSemialgebra` and
  `intAutCentralSemialgebra`.
- In Section 6.5 (`space.tex`, lines 430–431), if a unit `u` of `S` is literally an endomorphism of
  a subspace `s`, then `s = S` (`subspace_unit_descent`); for proper subspaces `s`, units `u` that
  commute with `s` descend via `s · u · s`.
- In Section 6.5 (`space.tex`, line 442) and Section 6.6, Theorem 6.1 (`space.tex`, lines 454–461):
  (a) `S / h = S` is equivalent to injectivity of `h` on `SpaceCarrier S`
  (`quotientSubspace_properties`), which on infinite spaces does not imply `h` is a unit—even on
  an infinite *field space*! Specifically, `DataOp.pass` on any simple group is a field space
  (`isFieldSpace_of_isSimpleGroup`), and on Philip Hall's universal locally finite simple group
  `Group.HallGroup`, embedding `HallGroup × Multiplicative (ZMod 2) ↪* HallGroup` yields a
  non-constant non-unit homomorphism on a genuine field space
  (`theorem6_1_forward_infinite_counterexample`), whereas finiteness of `SpaceCarrier S` guarantees
  bijectivity (`isFieldSpace_hom_injective_and_unit`);
  (b) in the converse of Theorem 6.1 (`space.tex`, lines 458–460), a proper non-constant subspace
  `s` need not induce a non-constant non-unit homomorphism (see `nnrat_not_field_all_hom_unit`
  in `HypercomplexAndRationals.lean`), while any proper non-constant homomorphic subspace `s` is
  itself a non-constant non-unit homomorphism (`not_isFieldSpace_exists_nonunit_hom`).
-/

@[expose] public section

namespace Papers.arxiv_2508_14271

/-! ### Section 6.4: Spaces can be Semialgebras (Definition 5) -/

/-- For any space `S`, every endomorphism maps constants to constants, and every homomorphism
distributes from the left over the addition of constants. -/
theorem hom_maps_constants_and_distributes {D : Type*} [Monoid D] {S : DataOp D}
    (hS : IsSpace S) (h k l : Endo S) (hk : Endo.IsConstant hS k) :
    Endo.IsConstant hS (h * k) ∧
      (Endo.IsHom hS h → h * Endo.add hS k l = Endo.add hS (h * k) (h * l)) :=
  ⟨((Endo.constant_properties hS).2.2.1 k h hk).2.2, fun hh => hh k l⟩

/-- A space `S` equipped with a chosen mapping from constants of `S` to homomorphisms of `S`. -/
structure Semialgebra {D : Type*} [Monoid D] (S : DataOp D) where
  /-- Proof that `S` is a space. -/
  isSpace : IsSpace S
  /-- The chosen mapping from constant endomorphisms of `S` to endomorphisms of `S`. -/
  toHom : {k : Endo S // Endo.IsConstant isSpace k} → Endo S
  /-- Every endomorphism in the image of `toHom` is a homomorphism of `S`. -/
  isHom_toHom : ∀ k, Endo.IsHom isSpace (toHom k)

/-- A semialgebra on `S` is central if every homomorphism in the image of its
constant-to-homomorphism mapping is a central endomorphism of `S`. -/
structure CentralSemialgebra {D : Type*} [Monoid D] (S : DataOp D) extends Semialgebra S where
  /-- Every homomorphism in the image of `toHom` is central in `Endo S`. -/
  isCentral_toHom : ∀ k, Endo.IsCentral isSpace (toHom k)

/-- In any semialgebra, the action of a constant `k` on constants `l₁, l₂` via `toHom k` preserves
constants and distributes over `Endo.add`. -/
theorem Semialgebra.mul_add_constants {D : Type*} [Monoid D] {S : DataOp D}
    (A : Semialgebra S) (k : {c : Endo S // Endo.IsConstant A.isSpace c})
    (l₁ l₂ : Endo S) (hl₁ : Endo.IsConstant A.isSpace l₁) :
    Endo.IsConstant A.isSpace (A.toHom k * l₁) ∧
      A.toHom k * Endo.add A.isSpace l₁ l₂ =
        Endo.add A.isSpace (A.toHom k * l₁) (A.toHom k * l₂) :=
  ⟨((Endo.constant_properties A.isSpace).2.2.1 l₁ (A.toHom k) hl₁).2.2, A.isHom_toHom k l₁ l₂⟩

/-- On any space `S` whose carrier has at least three elements, every `CentralSemialgebra S`
collapses to the trivial mapping `A.toHom k = Endo.one A.isSpace`, because commuting with all
units (arbitrary bijections of `SpaceCarrier S`) forces an endomorphism to be the identity. -/
theorem centralSemialgebra_eq_one_of_three {D : Type*} [Monoid D] {S : DataOp D}
    (h3 : ∀ x y : SpaceCarrier S, ∃ z : SpaceCarrier S, z ≠ x ∧ z ≠ y)
    (A : CentralSemialgebra S) :
    ∀ k, A.toHom k = Endo.one A.isSpace := by
  classical
  intro k
  let hS := A.isSpace
  let f := A.toHom k
  have hf : Endo.IsCentral hS f := A.isCentral_toHom k
  let toCar : D → SpaceCarrier S := fun X => ⟨S X, hS.apply_apply X⟩
  have hCar : ∀ x : SpaceCarrier S, f.op x.1 = x.1 := by
    intro x
    by_contra hne
    let fx : SpaceCarrier S := ⟨f.op x.1, f.space_apply x.1⟩
    have hfx_ne : fx ≠ x := fun h => hne (congrArg Subtype.val h)
    rcases h3 x fx with ⟨z, hzx, hzfx⟩
    let sw := Equiv.swap fx z
    let u : Endo S :=
      { op := fun X => (sw (toCar X)).1
        mul_space := DataOp.ext fun X =>
          congrArg (fun c => (sw c).1) (Subtype.ext (hS.apply_apply X))
        space_mul := DataOp.ext fun X => (sw (toCar X)).2 }
    have huu : u * u = Endo.one hS := Endo.ext_apply fun X => by
      change (sw ⟨S (sw (toCar X)).1, hS.apply_apply _⟩).1 = S X
      have h1 : (⟨S (sw (toCar X)).1, hS.apply_apply _⟩ : SpaceCarrier S) = sw (toCar X) :=
        Subtype.ext (sw (toCar X)).2
      rw [h1, Equiv.swap_apply_self]
    have huUnit : Endo.IsUnitEndo hS u := ⟨u, huu, huu⟩
    have hcomm := congrFun (congrArg Endo.op (hf u huUnit)) x.1
    simp only [Endo.mul_apply, u] at hcomm
    have htox : toCar x.1 = x := Subtype.ext x.2
    have htofx : toCar (f.op x.1) = fx := Subtype.ext (f.space_apply x.1)
    rw [htox, htofx, Equiv.swap_apply_of_ne_of_ne (Ne.symm hfx_ne) (Ne.symm hzx),
      Equiv.swap_apply_left] at hcomm
    exact hzfx (Subtype.ext hcomm.symm)
  apply Endo.ext_apply
  intro X
  change f.op X = S X
  calc
    f.op X = f.op (S X) := (f.apply_space X).symm
    _ = (toCar X).1 := hCar (toCar X)
    _ = S X := rfl

/-- The trivial space `DataOp.null` carries a canonical `CentralSemialgebra` instance. -/
def nullCentralSemialgebra {D : Type*} [Monoid D] :
    CentralSemialgebra (DataOp.null : DataOp D) where
  isSpace := (isSpace_pass_null_const (1 : D)).2.1
  toHom _ := Endo.one (isSpace_pass_null_const (1 : D)).2.1
  isHom_toHom _ := (Endo.hom_properties _).2.1
  isCentral_toHom _ := (Endo.central_properties _).1

/-- An automorphism-central semialgebra on `S` is a semialgebra whose constant-to-homomorphism
mapping lands in automorphism-central homomorphisms of `S`. -/
structure AutCentralSemialgebra {D : Type*} [Monoid D] (S : DataOp D) extends
    Semialgebra S where
  /-- Every homomorphism in the image of `toHom` commutes with all automorphisms of `S`. -/
  isAutCentral_toHom : ∀ k, Endo.IsAutCentral isSpace (toHom k)

/-- Non-trivial automorphism-central semialgebra on `DataOp.pass : DataOp (Multiplicative ℕ)`,
mapping each constant `n` to scalar multiplication `x ↦ n · x`. -/
def natAutCentralSemialgebra :
    AutCentralSemialgebra (DataOp.pass : DataOp (Multiplicative ℕ)) where
  isSpace := (isSpace_pass_null_const (1 : Multiplicative ℕ)).1
  toHom k :=
    ⟨fun x => Multiplicative.ofAdd (Multiplicative.toAdd (k.1.op 1) * Multiplicative.toAdd x),
      rfl, rfl⟩
  isHom_toHom k f g := Endo.ext_apply fun X => by
    apply Multiplicative.toAdd.injective
    simp only [Endo.mul_apply, Endo.add_apply, DataOp.pass_apply, toAdd_mul, toAdd_ofAdd]
    exact mul_add _ _ _
  isAutCentral_toHom k u _ huHom := Endo.ext_apply fun x => by
    have hDist : DataOp.IsDistributive u.op :=
      ((distributiveSpace_add_and_hom_iff (isSpace_pass_null_const (1 : Multiplicative ℕ)).1
        (fun _ _ => rfl)).2 u).mp huHom
    have hu1 : Multiplicative.toAdd (u.op 1) = 0 := by
      have h1 := congrArg Multiplicative.toAdd (hDist 1 1)
      rw [mul_one, toAdd_mul] at h1
      omega
    have hmul : ∀ n : ℕ,
        Multiplicative.toAdd (u.op (Multiplicative.ofAdd (n * Multiplicative.toAdd x))) =
          n * Multiplicative.toAdd (u.op x) := by
      intro n
      induction n with
      | zero => simpa using hu1
      | succ n ih =>
        rw [Nat.succ_mul, Nat.add_comm, ofAdd_add, hDist, toAdd_mul, ih,
          ofAdd_toAdd, Nat.succ_mul, Nat.add_comm]
    apply Multiplicative.toAdd.injective
    simp only [Endo.mul_apply, toAdd_ofAdd]
    exact (hmul (Multiplicative.toAdd (k.1.op 1))).symm

/-- Non-trivial automorphism-central semialgebra on `DataOp.pass : DataOp (Multiplicative ℤ)`,
mapping each constant `n` to integer scaling `x ↦ n · x` (commuting with all automorphisms of `ℤ`,
including negation `x ↦ -x`). -/
def intAutCentralSemialgebra :
    AutCentralSemialgebra (DataOp.pass : DataOp (Multiplicative ℤ)) where
  isSpace := (isSpace_pass_null_const (1 : Multiplicative ℤ)).1
  toHom k :=
    ⟨fun x => Multiplicative.ofAdd (Multiplicative.toAdd (k.1.op 1) * Multiplicative.toAdd x),
      rfl, rfl⟩
  isHom_toHom k f g := Endo.ext_apply fun X => by
    apply Multiplicative.toAdd.injective
    simp only [Endo.mul_apply, Endo.add_apply, DataOp.pass_apply, toAdd_mul, toAdd_ofAdd]
    exact mul_add _ _ _
  isAutCentral_toHom k u _ huHom := Endo.ext_apply fun x => by
    have hDist : DataOp.IsDistributive u.op :=
      ((distributiveSpace_add_and_hom_iff (isSpace_pass_null_const (1 : Multiplicative ℤ)).1
        (fun _ _ => rfl)).2 u).mp huHom
    let g : ℤ →+ ℤ := AddMonoidHom.mk'
      (fun a => Multiplicative.toAdd (u.op (Multiplicative.ofAdd a)))
      (fun a b => by rw [ofAdd_add, hDist, toAdd_mul])
    apply Multiplicative.toAdd.injective
    simp only [Endo.mul_apply, toAdd_ofAdd]
    have hsmul := map_zsmul g (Multiplicative.toAdd (k.1.op 1)) (Multiplicative.toAdd x)
    simp only [zsmul_eq_mul, g, AddMonoidHom.mk'_apply, ofAdd_toAdd] at hsmul
    exact hsmul.symm

/-! ### Section 6.5: Subspaces are Substructures and Quotient Factorization -/

/-- If `s` is a subspace of `S` and `t` is a subspace of `T`, then for any operator `X`,
`F = t · X · s` equals `T · t · X · s · S`, is simultaneously a morphism from `s` to `t` and from
`S` to `T`, and satisfies `t · F = F · s`. -/
theorem subspace_morphism_lifting {D : Type*} [Monoid D] {S T : DataOp D}
    {s : Endo S} {t : Endo T} (hs : Endo.IsSubspace s) (ht : Endo.IsSubspace t)
    (X : DataOp D) :
    let F := t.op * X * s.op
    F = T * t.op * X * s.op * S ∧
      IsMorphism s.op t.op F ∧ IsMorphism S T F ∧ t.op * F = F * s.op := by
  dsimp
  have hFs : t.op * X * s.op * s.op = t.op * X * s.op := by rw [mul_assoc, hs.mul_self]
  have htF : t.op * (t.op * X * s.op) = t.op * X * s.op := by
    rw [← mul_assoc, ← mul_assoc, ht.mul_self]
  refine ⟨by rw [t.space_mul, mul_assoc (t.op * X), s.mul_space], ⟨hFs, htF⟩,
    ⟨by rw [mul_assoc, s.mul_space], by rw [← mul_assoc, ← mul_assoc, t.space_mul]⟩,
    htF.trans hFs.symm⟩

/-- If `s₁` and `s₂` are commuting subspaces of a space `S` (`s₁ · s₂ = s₂ · s₁`), then their
product `s₁ · s₂` is a subspace of `S`. -/
theorem isSubspace_mul_of_comm {D : Type*} [Monoid D] {S : DataOp D}
    {s₁ s₂ : Endo S} (hs₁ : Endo.IsSubspace s₁) (hs₂ : Endo.IsSubspace s₂)
    (hcomm : s₁ * s₂ = s₂ * s₁) : Endo.IsSubspace (s₁ * s₂) :=
  isSpace_mul_of_comm hs₁ hs₂ (congrArg Endo.op hcomm)

/-- Descent of a homomorphism into a subspace: if `h` is a homomorphism of `S` and `h.op` is an
endomorphism of a subspace `s` of `S`, then `h` is a homomorphism of `s`. -/
theorem subspace_hom_descent {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S)
    {s : Endo S} (hs : Endo.IsSubspace s) {h : Endo S} (hh : Endo.IsHom hS h)
    (hend : IsEndomorphism s.op h.op) : Endo.IsHom hs ⟨h.op, hend.1, hend.2⟩ := by
  intro f g
  let fS : Endo S :=
    ⟨f.op, ((Endo.subspace_properties hS hs).2.1 f).1, ((Endo.subspace_properties hS hs).2.1 f).2⟩
  let gS : Endo S :=
    ⟨g.op, ((Endo.subspace_properties hS hs).2.1 g).1, ((Endo.subspace_properties hS hs).2.1 g).2⟩
  have hfg := congrArg Endo.op (hh fS gS)
  simp only [Endo.mul_op, Endo.add_op] at hfg
  apply Endo.ext
  simp only [Endo.mul_op]
  calc
    h.op * (s.op * (f.op + g.op)) = (h.op * s.op) * (f.op + g.op) := by rw [mul_assoc]
    _ = (s.op * h.op) * (f.op + g.op) := by rw [hend.1, hend.2]
    _ = s.op * ((h.op * S) * (f.op + g.op)) := by rw [h.mul_space, mul_assoc]
    _ = s.op * (h.op * (S * (f.op + g.op))) := by rw [mul_assoc h.op S]
    _ = (s.op * S) * (h.op * f.op + h.op * g.op) := by rw [hfg, ← mul_assoc]
    _ = s.op * (h.op * f.op + h.op * g.op) := by rw [s.mul_space]

/-- Descent of a unit into a subspace: (1) if a unit `u` of `S` is directly an endomorphism of
`s.op`, then `s = 1_S` and `u` is a unit of `s.op`; (2) if a unit `u` with inverse `v` commutes
with `s`, then the projected endomorphism `s · u · s` is a unit of `s.op`. -/
theorem subspace_unit_descent {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S)
    {s : Endo S} (hs : Endo.IsSubspace s) {u : Endo S} :
    (Endo.IsUnitEndo hS u → ∀ hend : IsEndomorphism s.op u.op,
      s = Endo.one hS ∧ Endo.IsUnitEndo hs ⟨u.op, hend.1, hend.2⟩) ∧
    (∀ v : Endo S, u * v = Endo.one hS → v * u = Endo.one hS →
      s * u = u * s → s * v = v * s →
      Endo.IsUnitEndo hs
        ⟨s.op * u.op * s.op, by rw [mul_assoc, hs.mul_self],
          by rw [← mul_assoc, ← mul_assoc, hs.mul_self]⟩) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, huv, hvu⟩ hend
    have hsu : s * u = u := Endo.ext hend.2
    have hs1 : s = Endo.one hS := by
      calc
        s = s * (u * v) := by rw [huv, Endo.mul_one_endo]
        _ = (s * u) * v := by rw [← mul_assoc]
        _ = Endo.one hS := by rw [hsu, huv]
    have hs1_op : s.op = S := congrArg Endo.op hs1
    refine ⟨hs1, ⟨⟨v.op, by rw [hs1_op, v.mul_space], by rw [hs1_op, v.space_mul]⟩,
      Endo.ext ((congrArg Endo.op huv).trans hs1_op.symm),
      Endo.ext ((congrArg Endo.op hvu).trans hs1_op.symm)⟩⟩
  · intro v huv hvu hsu hsv
    have huv' : u.op * v.op = S := congrArg Endo.op huv
    have hvu' : v.op * u.op = S := congrArg Endo.op hvu
    have hsu' : s.op * u.op = u.op * s.op := congrArg Endo.op hsu
    have hsv' : s.op * v.op = v.op * s.op := congrArg Endo.op hsv
    refine ⟨⟨s.op * v.op * s.op, by rw [mul_assoc, hs.mul_self],
        by rw [← mul_assoc, ← mul_assoc, hs.mul_self]⟩, Endo.ext ?_, Endo.ext ?_⟩
    · change (s.op * u.op * s.op) * (s.op * v.op * s.op) = s.op
      calc
        (s.op * u.op * s.op) * (s.op * v.op * s.op) =
            s.op * u.op * (s.op * s.op) * v.op * s.op := by simp [mul_assoc]
        _ = s.op * u.op * (s.op * v.op) * s.op := by rw [hs.mul_self, mul_assoc (s.op * u.op)]
        _ = s.op * (u.op * v.op) * s.op * s.op := by rw [hsv']; simp [mul_assoc]
        _ = s.op := by rw [huv', s.mul_space, hs.mul_self, hs.mul_self]
    · change (s.op * v.op * s.op) * (s.op * u.op * s.op) = s.op
      calc
        (s.op * v.op * s.op) * (s.op * u.op * s.op) =
            s.op * v.op * (s.op * s.op) * u.op * s.op := by simp [mul_assoc]
        _ = s.op * v.op * (s.op * u.op) * s.op := by rw [hs.mul_self, mul_assoc (s.op * v.op)]
        _ = s.op * (v.op * u.op) * s.op * s.op := by rw [hsu']; simp [mul_assoc]
        _ = s.op := by rw [hvu', s.mul_space, hs.mul_self, hs.mul_self]

/-- Canonical representative in `SpaceCarrier S` chosen for each fiber `{y ∈ S | h y = z}`. -/
noncomputable def fiberRep {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S)
    (h : DataOp D) (z : D) : SpaceCarrier S := by
  classical
  exact if hfib : ∃ y : SpaceCarrier S, h y.1 = z then
    Classical.choose hfib
  else
    ⟨S 1, hS.apply_apply 1⟩

private lemma fiberRep_eq {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S)
    (h : DataOp D) (z : D) (hfib : ∃ y : SpaceCarrier S, h y.1 = z) :
    h (fiberRep hS h z).1 = z := by
  classical
  have h1 : fiberRep hS h z = Classical.choose hfib := dite_eq_iff.mpr (Or.inl ⟨hfib, rfl⟩)
  rw [h1]
  exact Classical.choose_spec hfib

private lemma fiberRep_spec {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S)
    (h : DataOp D) (X : D) : h (fiberRep hS h (h (S X))).1 = h (S X) :=
  fiberRep_eq hS h (h (S X)) ⟨⟨S X, hS.apply_apply X⟩, rfl⟩

/-- The quotient idempotent endomorphism `S / h` (`e : Endo S`) associated to an operator `h` on a
space `S`, mapping each `X` to the chosen representative in `SpaceCarrier S` of the `h`-fiber of
`S X`. -/
noncomputable def quotientSubspace {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S)
    (h : DataOp D) : Endo S where
  op X := (fiberRep hS h (h (S X))).1
  mul_space := DataOp.ext fun X =>
    congrArg (fun Y => (fiberRep hS h (h Y)).1) (hS.apply_apply X)
  space_mul := DataOp.ext fun X => (fiberRep hS h (h (S X))).2

/-- Properties of the quotient construction `e := quotientSubspace hS h`:
(1) `e` is an idempotent endomorphism of `S` (`e · e = e`);
(2) for any morphism `S --h--> T`, `h · e = h` and `h` cancels on the left of `e`-prefixed
endomorphisms;
(3) when `h` is a homomorphism `S --h--> T`, `e` satisfies
`e · (f ⊕_S g) = e · ((e · f) ⊕_S (e · g))` and is a subspace of `S`;
(4) `e = 1_S` iff `h` is injective on `SpaceCarrier S`, and `e` is a constant of `S` iff `h` is
constant on `SpaceCarrier S`. -/
theorem quotientSubspace_properties {D : Type*} [Monoid D] {S T : DataOp D}
    (hS : IsSpace S) (h : DataOp D) :
    let e := quotientSubspace hS h
    e * e = e ∧
      (IsMorphism S T h →
        h * e.op = h ∧
          ∀ α β : Endo S, h * (e * α).op = h * (e * β).op → e * α = e * β) ∧
      (IsHomomorphism S T h →
        (∀ f g : Endo S, e * Endo.add hS f g = e * Endo.add hS (e * f) (e * g)) ∧
          Endo.IsSubspace e) ∧
      (e = Endo.one hS ↔ Function.Injective (fun x : SpaceCarrier S => h x.1)) ∧
      (Endo.IsConstant hS e ↔ ∀ x y : SpaceCarrier S, h x.1 = h y.1) := by
  dsimp
  set e := quotientSubspace hS h
  have he_S : ∀ X : D, S (e.op X) = e.op X := e.space_apply
  have he_h : ∀ X : D, h (e.op X) = h (S X) := fun X => fiberRep_spec hS h X
  have he_idemp : e * e = e := Endo.ext_apply fun X => by
    change (fiberRep hS h (h (S (e.op X)))).1 = (fiberRep hS h (h (S X))).1
    rw [he_S X, he_h X]
  refine ⟨he_idemp, ?_, ?_, ?_, ?_⟩
  · intro hM
    have hMS : ∀ X : D, h (S X) = h X := fun X => congrFun hM.1 X
    have hhe : h * e.op = h := DataOp.ext fun X => (he_h X).trans (hMS X)
    refine ⟨hhe, fun α β hαβ => Endo.ext_apply fun X => ?_⟩
    have hX := congrFun hαβ X
    simp only [Endo.mul_op, DataOp.mul_apply] at hX ⊢
    rw [he_h (α.op X), he_h (β.op X)] at hX
    exact congrArg (fun z => (fiberRep hS h z).1) hX
  · intro hHom
    have hEq : ∀ X Y : D, h (S (X * Y)) = T (h X * h Y) :=
      ((isHomomorphism_iff_apply hS).mp hHom).2
    have hHS : ∀ Z : D, h (S Z) = h Z := fun Z => congrFun hHom.1.1 Z
    have hEq9 : ∀ f g : Endo S,
        e * Endo.add hS f g = e * Endo.add hS (e * f) (e * g) := fun f g =>
      Endo.ext_apply fun X => by
        simp only [Endo.mul_apply, Endo.add_apply]
        change (fiberRep hS h (h (S (S (f.op X * g.op X))))).1 =
          (fiberRep hS h (h (S (S (e.op (f.op X) * e.op (g.op X)))))).1
        congr 2
        rw [hS.apply_apply, hS.apply_apply, hEq, hEq, he_h (f.op X), he_h (g.op X),
          hHS (f.op X), hHS (g.op X)]
    refine ⟨hEq9, (isSpace_iff_eq7_of_idempotent hS ⟨e.mul_space, e.space_mul⟩
      (congrArg Endo.op he_idemp)).mpr fun f g hf hg =>
        congrArg Endo.op (hEq9 ⟨f, hf.1, hf.2⟩ ⟨g, hg.1, hg.2⟩)⟩
  · constructor
    · intro he1 x y hxy
      change h x.1 = h y.1 at hxy
      apply Subtype.ext
      have hx : e.op x.1 = x.1 := by rw [he1]; exact x.2
      have hy : e.op y.1 = y.1 := by rw [he1]; exact y.2
      rw [← hx, ← hy]
      change (fiberRep hS h (h (S x.1))).1 = (fiberRep hS h (h (S y.1))).1
      rw [x.2, y.2, hxy]
    · intro hinj
      exact Endo.ext_apply fun X => congrArg Subtype.val
        (hinj (a₁ := ⟨e.op X, e.space_apply X⟩) (a₂ := ⟨S X, hS.apply_apply X⟩) (he_h X))
  · constructor
    · intro hk x y
      have hkx := congrFun (congrArg Endo.op hk) x.1
      have hky := congrFun (congrArg Endo.op hk) y.1
      simp only [Endo.mul_apply, Endo.zero_apply] at hkx hky
      calc
        h x.1 = h (S x.1) := by rw [x.2]
        _ = h (e.op x.1) := (he_h x.1).symm
        _ = h (e.op y.1) := by rw [hkx.symm.trans hky]
        _ = h (S y.1) := he_h y.1
        _ = h y.1 := by rw [y.2]
    · intro hconst
      apply Endo.ext_apply
      intro X
      simp only [Endo.mul_apply, Endo.zero_apply]
      change (fiberRep hS h (h (S (S 1)))).1 = (fiberRep hS h (h (S X))).1
      congr 2
      exact hconst ⟨S (S 1), hS.apply_apply _⟩ ⟨S X, hS.apply_apply X⟩

/-- Quotient factorization `h = m · e` for any homomorphism `S --h--> T`: setting
`e := quotientSubspace hS h`, we have `h = h * e.op`, `h` is a monomorphism from `e.op` to `T`,
and `e` is a subspace of `S`. -/
theorem quotientSubspace_factorization_mono {D : Type*} [Monoid D] {S T : DataOp D}
    (hS : IsSpace S) {h : DataOp D} (hHom : IsHomomorphism S T h) :
    let e := quotientSubspace hS h
    h = h * e.op ∧ IsMonomorphism e.op T h ∧ Endo.IsSubspace e := by
  dsimp
  set e := quotientSubspace hS h
  have hQ := @quotientSubspace_properties D _ S T hS h
  have hhe : h * e.op = h := (hQ.2.1 hHom.1).1
  have heSub : Endo.IsSubspace e := (hQ.2.2.1 hHom).2
  have hHomE : IsHomomorphism e.op T h := by
    rw [isHomomorphism_iff_apply heSub]
    refine ⟨⟨hhe, hHom.1.2⟩, fun X Y => ?_⟩
    have hEq := ((isHomomorphism_iff_apply hS).mp hHom).2 X Y
    calc
      h (e.op (X * Y)) = h (X * Y) := congrFun hhe (X * Y)
      _ = h (S (X * Y)) := (congrFun hHom.1.1 (X * Y)).symm
      _ = T (h X * h Y) := hEq
  refine ⟨hhe.symm, ⟨hHomE, fun X α β hα hβ hEq => DataOp.ext fun Z => ?_⟩, heSub⟩
  have hαe : e.op (α Z) = α Z := congrFun hα.2 Z
  have hβe : e.op (β Z) = β Z := congrFun hβ.2 Z
  have hSα : S (α Z) = α Z := hαe ▸ e.space_apply (α Z)
  have hSβ : S (β Z) = β Z := hβe ▸ e.space_apply (β Z)
  have hEqZ : h (α Z) = h (β Z) := congrFun hEq Z
  calc
    α Z = (fiberRep hS h (h (S (α Z)))).1 := hαe.symm
    _ = (fiberRep hS h (h (α Z))).1 := by rw [hSα]
    _ = (fiberRep hS h (h (β Z))).1 := by rw [hEqZ]
    _ = (fiberRep hS h (h (S (β Z)))).1 := by rw [hSβ]
    _ = β Z := hβe

/-! ### Section 6.6: Fields (Definition 6 and Theorem 6.1) -/

/-- A space `S` is a field space if every proper subspace of `S` (`s ≠ 1_S`) is a constant. -/
def IsFieldSpace {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S) : Prop :=
  ∀ s : Endo S, Endo.IsSubspace s → s ≠ Endo.one hS → Endo.IsConstant hS s

/-- Equivalence between `Endo.IsHom hS h` and `IsHomomorphism S S h.op`. -/
theorem Endo.isHom_iff_isHomomorphism {D : Type*} [Monoid D] {S : DataOp D}
    (hS : IsSpace S) (h : Endo S) :
    Endo.IsHom hS h ↔ IsHomomorphism S S h.op :=
  ⟨fun hh => ⟨⟨h.mul_space, h.space_mul⟩, fun f g hf hg =>
      congrArg Endo.op (hh ⟨f, hf.1, hf.2⟩ ⟨g, hg.1, hg.2⟩)⟩,
   fun hh f g => Endo.ext (hh.2 f.op g.op ⟨f.mul_space, f.space_mul⟩ ⟨g.mul_space, g.space_mul⟩)⟩

/-- An endomorphism `u : Endo S` is a unit of `S` if and only if its restriction to
`SpaceCarrier S` is bijective. -/
theorem Endo.isUnitEndo_iff_bijective_on_carrier {D : Type*} [Monoid D] {S : DataOp D}
    (hS : IsSpace S) (u : Endo S) :
    Endo.IsUnitEndo hS u ↔
      Function.Bijective (fun x : SpaceCarrier S =>
        (⟨u.op x.1, u.space_apply x.1⟩ : SpaceCarrier S)) := by
  set uCar : SpaceCarrier S → SpaceCarrier S := fun x => ⟨u.op x.1, u.space_apply x.1⟩
  let toCar : D → SpaceCarrier S := fun X => ⟨S X, hS.apply_apply X⟩
  have hToCar : ∀ X : D, toCar (S X) = toCar X := fun X => Subtype.ext (hS.apply_apply X)
  constructor
  · rintro ⟨v, huv, hvu⟩
    let vCar : SpaceCarrier S → SpaceCarrier S := fun x => ⟨v.op x.1, v.space_apply x.1⟩
    have hL : Function.LeftInverse vCar uCar := fun x => Subtype.ext <| by
      simpa only [Endo.mul_apply, Endo.one_apply, x.2] using congrFun (congrArg Endo.op hvu) x.1
    have hR : Function.RightInverse vCar uCar := fun x => Subtype.ext <| by
      simpa only [Endo.mul_apply, Endo.one_apply, x.2] using congrFun (congrArg Endo.op huv) x.1
    exact ⟨hL.injective, hR.surjective⟩
  · intro hbij
    let e := Equiv.ofBijective uCar hbij
    let v : Endo S :=
      { op := fun X => (e.symm (toCar X)).1
        mul_space := DataOp.ext fun X => congrArg (fun c => (e.symm c).1) (hToCar X)
        space_mul := DataOp.ext fun X => (e.symm (toCar X)).2 }
    refine ⟨v, Endo.ext_apply fun X => congrArg Subtype.val (e.apply_symm_apply (toCar X)),
      Endo.ext_apply fun X => ?_⟩
    have h1 : toCar (u.op X) = e (toCar X) := Subtype.ext <| by
      change S (u.op X) = u.op (S X)
      rw [u.space_apply, u.apply_space]
    exact congrArg Subtype.val ((congrArg e.symm h1).trans (e.symm_apply_apply (toCar X)))

/-- Forward direction of the field characterization: if `S` is a field space, then every
non-constant homomorphism `h` of `S` has trivial quotient `S / h = 1_S`, is injective on
`SpaceCarrier S`, and when `SpaceCarrier S` is finite, is a unit of `S`. -/
theorem isFieldSpace_hom_injective_and_unit {D : Type*} [Monoid D] {S : DataOp D}
    (hS : IsSpace S) (hField : IsFieldSpace hS) {h : Endo S}
    (hh : Endo.IsHom hS h) (hnc : ¬ Endo.IsConstant hS h) :
    quotientSubspace hS h.op = Endo.one hS ∧
      Function.Injective (fun x : SpaceCarrier S => h.op x.1) ∧
      (Finite (SpaceCarrier S) → Endo.IsUnitEndo hS h) := by
  have hHom : IsHomomorphism S S h.op := (Endo.isHom_iff_isHomomorphism hS h).mp hh
  have hQ := @quotientSubspace_properties D _ S S hS h.op
  have hSub : Endo.IsSubspace (quotientSubspace hS h.op) := (hQ.2.2.1 hHom).2
  have hNotConstQ : ¬ Endo.IsConstant hS (quotientSubspace hS h.op) := fun hConstQ =>
    hnc <| Endo.ext_apply fun X => by
      have h1 := hQ.2.2.2.2.mp hConstQ ⟨S (S 1), hS.apply_apply _⟩ ⟨S X, hS.apply_apply X⟩
      simpa only [Endo.mul_apply, Endo.zero_apply, h.apply_space] using h1
  have hEqOne : quotientSubspace hS h.op = Endo.one hS := by
    by_contra hne
    exact hNotConstQ (hField (quotientSubspace hS h.op) hSub hne)
  have hInj : Function.Injective (fun x : SpaceCarrier S => h.op x.1) := hQ.2.2.2.1.mp hEqOne
  refine ⟨hEqOne, hInj, fun hFin => ?_⟩
  rw [Endo.isUnitEndo_iff_bijective_on_carrier hS h]
  have hInjCar : Function.Injective (fun x : SpaceCarrier S =>
      (⟨h.op x.1, h.space_apply x.1⟩ : SpaceCarrier S)) :=
    fun _ _ hxy => hInj (congrArg Subtype.val hxy)
  exact ⟨hInjCar, @Finite.surjective_of_injective _ hFin _ hInjCar⟩

/-- Any endomorphism `σ` of `S` whose image lies in a proper subspace `s ≠ 1_S` (`s · σ = σ`)
cannot be a unit of `S`. -/
theorem not_isUnitEndo_of_factors_through_proper_subspace {D : Type*} [Monoid D]
    {S : DataOp D} (hS : IsSpace S) {s σ : Endo S} (hs_ne : s ≠ Endo.one hS)
    (hfac : s * σ = σ) : ¬ Endo.IsUnitEndo hS σ := by
  rintro ⟨v, hσv, _⟩
  apply hs_ne
  calc
    s = s * (σ * v) := by rw [hσv, Endo.mul_one_endo]
    _ = (s * σ) * v := by rw [← mul_assoc]
    _ = Endo.one hS := by rw [hfac, hσv]

/-- Repaired converse of the field characterization: if `S` contains a proper non-constant
subspace `s` that is also a homomorphism of `S` (or more generally, an endomorphism `σ` that is a
non-constant homomorphism factoring through a proper subspace `s` via `s · σ = σ`), then `S` is not
a field space and possesses a non-constant homomorphism that is not a unit. -/
theorem not_isFieldSpace_exists_nonunit_hom {D : Type*} [Monoid D] {S : DataOp D}
    (hS : IsSpace S) {s : Endo S} (hsSub : Endo.IsSubspace s) (hsNe : s ≠ Endo.one hS)
    (hsNotConst : ¬ Endo.IsConstant hS s) (hsHom : Endo.IsHom hS s) :
    ¬ IsFieldSpace hS ∧
      ∃ σ : Endo S, Endo.IsHom hS σ ∧ ¬ Endo.IsConstant hS σ ∧ ¬ Endo.IsUnitEndo hS σ := by
  have hfac : s * s = s := Endo.ext hsSub.mul_self
  exact ⟨fun hF => hsNotConst (hF s hsSub hsNe),
    ⟨s, hsHom, hsNotConst, not_isUnitEndo_of_factors_through_proper_subspace hS hsNe hfac⟩⟩

/-- Counterexample on `Multiplicative ℕ` showing that without finiteness of `SpaceCarrier S`,
an injective non-constant homomorphism `h` (here doubling `x ↦ x * x` on `S = DataOp.pass`) can
satisfy `S / h = 1_S` (`quotientSubspace hS h.op = Endo.one hS`) while failing to be surjective
and hence failing to be a unit (`¬ Endo.IsUnitEndo hS h`). -/
theorem quotientSubspace_eq_one_not_unit_counterexample :
    let S : DataOp (Multiplicative ℕ) := DataOp.pass
    let hS : IsSpace S := (isSpace_pass_null_const (1 : Multiplicative ℕ)).1
    let h : Endo S := ⟨fun x => x * x, rfl, rfl⟩
    Endo.IsHom hS h ∧
      ¬ Endo.IsConstant hS h ∧
      quotientSubspace hS h.op = Endo.one hS ∧
      ¬ Endo.IsUnitEndo hS h := by
  dsimp
  set S : DataOp (Multiplicative ℕ) := DataOp.pass
  set hS : IsSpace S := (isSpace_pass_null_const (1 : Multiplicative ℕ)).1
  set h : Endo S := ⟨fun x => x * x, rfl, rfl⟩
  have hHom : Endo.IsHom hS h := fun f g => Endo.ext_apply fun X => by
    change (f.op X * g.op X) * (f.op X * g.op X) =
      (f.op X * f.op X) * (g.op X * g.op X)
    simp only [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul]
    omega
  have hNotConst : ¬ Endo.IsConstant hS h := fun hc => by
    have h1 := congrFun (congrArg Endo.op hc) (Multiplicative.ofAdd 1)
    have h2 : (0 : ℕ) = 1 + 1 := congrArg Multiplicative.toAdd h1
    omega
  have hQ := @quotientSubspace_properties (Multiplicative ℕ) _ S S hS h.op
  have hEqOne : quotientSubspace hS h.op = Endo.one hS := by
    apply hQ.2.2.2.1.mpr
    intro a b hab
    apply Subtype.ext
    have hadd : Multiplicative.toAdd a.1 + Multiplicative.toAdd a.1 =
        Multiplicative.toAdd b.1 + Multiplicative.toAdd b.1 :=
      congrArg Multiplicative.toAdd hab
    exact Multiplicative.toAdd.injective (by omega)
  have hNotUnit : ¬ Endo.IsUnitEndo hS h := by
    rintro ⟨v, hv, _⟩
    have h1 := congrFun (congrArg Endo.op hv) (Multiplicative.ofAdd 1)
    have hadd : Multiplicative.toAdd (v.op (Multiplicative.ofAdd 1)) +
        Multiplicative.toAdd (v.op (Multiplicative.ofAdd 1)) = 1 :=
      congrArg Multiplicative.toAdd h1
    omega
  exact ⟨hHom, hNotConst, hEqOne, hNotUnit⟩

/-- Every constant space `DataOp.const K` is a field space (since every endomorphism of `const K`
is already a constant). -/
theorem isFieldSpace_const {D : Type*} [Monoid D] (K : D) :
    IsFieldSpace (isSpace_pass_null_const K).2.2 := fun s _ _ =>
  Endo.ext_apply fun X => by
    have h1 := congrFun s.space_mul X
    have h2 := congrFun s.space_mul (DataOp.const K 1)
    simp only [Endo.mul_apply, Endo.zero_apply, DataOp.mul_apply, DataOp.const_apply] at h1 h2 ⊢
    exact h2.symm.trans h1

/-- The space `DataOp.null` is a field space. -/
theorem isFieldSpace_null {D : Type*} [Monoid D] :
    IsFieldSpace (isSpace_pass_null_const (1 : D)).2.1 :=
  isFieldSpace_const (1 : D)

/-- On any simple group `G`, the space `DataOp.pass : DataOp G` is a field space: for every
subspace `s` of `pass`, `N := {x : G | s.op x = s.op 1}` is a normal subgroup of `G`, so either
`N = ⊤` (making `s` constant) or `N = ⊥` (forcing `x⁻¹ * s.op x = 1` and hence `s = 1_pass`). -/
theorem isFieldSpace_of_isSimpleGroup {G : Type*} [Group G] [IsSimpleGroup G] :
    IsFieldSpace (isSpace_pass_null_const (1 : G)).1 := by
  intro s hs hne
  let N : Subgroup G :=
    { carrier := {x : G | s.op x = s.op 1}
      one_mem' := rfl
      mul_mem' := fun {x y} hx hy => by
        calc
          s.op (x * y) = s.op (s.op x * s.op y) := hs.eq5 x y
          _ = s.op (s.op 1 * s.op 1) := by rw [hx, hy]
          _ = s.op (1 * 1) := (hs.eq5 1 1).symm
          _ = s.op 1 := by rw [mul_one]
      inv_mem' := fun {x} hx => by
        calc
          s.op x⁻¹ = s.op (1 * x⁻¹) := by rw [one_mul]
          _ = s.op (s.op 1 * x⁻¹) := (hs 1 x⁻¹).1
          _ = s.op (s.op x * x⁻¹) := by rw [hx]
          _ = s.op (x * x⁻¹) := (hs x x⁻¹).1.symm
          _ = s.op 1 := by rw [mul_inv_cancel] }
  have : N.Normal :=
    { conj_mem := fun x hx g => by
        have hxg : s.op (x * g⁻¹) = s.op g⁻¹ := by
          calc
            s.op (x * g⁻¹) = s.op (s.op x * g⁻¹) := (hs x g⁻¹).1
            _ = s.op (s.op 1 * g⁻¹) := by rw [hx]
            _ = s.op (1 * g⁻¹) := (hs 1 g⁻¹).1.symm
            _ = s.op g⁻¹ := by rw [one_mul]
        change s.op (g * x * g⁻¹) = s.op 1
        calc
          s.op (g * x * g⁻¹) = s.op (g * (x * g⁻¹)) := by rw [mul_assoc]
          _ = s.op (g * s.op (x * g⁻¹)) := (hs g (x * g⁻¹)).2
          _ = s.op (g * s.op g⁻¹) := by rw [hxg]
          _ = s.op (g * g⁻¹) := (hs g g⁻¹).2.symm
          _ = s.op 1 := by rw [mul_inv_cancel] }
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with hbot | htop
  · exfalso
    apply hne
    apply Endo.ext_apply
    intro x
    have hmem : x⁻¹ * s.op x ∈ N := by
      change s.op (x⁻¹ * s.op x) = s.op 1
      calc
        s.op (x⁻¹ * s.op x) = s.op (x⁻¹ * x) := (hs x⁻¹ x).2.symm
        _ = s.op 1 := by rw [inv_mul_cancel]
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (eq_of_inv_mul_eq_one hmem).symm
  · apply Endo.ext_apply
    intro x
    have hmem : x ∈ N := htop ▸ Subgroup.mem_top x
    exact hmem.symm

section
open PaperLib
open scoped PaperLib.Group.IsLocallyFinite

/-- Infinite counterexample to the unrestricted forward direction of Theorem 6.1: on Philip Hall's
universal locally finite simple group `G := Group.HallGroup`, `S := DataOp.pass` is a genuine field
space (`IsFieldSpace hS`), yet embedding `ι : (HallGroup × Multiplicative (ZMod 2)) ↪* HallGroup`
and restricting to the first factor `φ(x) = ι (x, 1)` yields a non-constant homomorphism of `S`
that is not surjective and therefore not a unit of `S`. -/
theorem theorem6_1_forward_infinite_counterexample :
    let S : DataOp Group.HallGroup := DataOp.pass
    let hS : IsSpace S := (isSpace_pass_null_const (1 : Group.HallGroup)).1
    IsFieldSpace hS ∧
      ∃ φ : Endo S,
        Endo.IsHom hS φ ∧ ¬ Endo.IsConstant hS φ ∧ ¬ Endo.IsUnitEndo hS φ := by
  dsimp
  set S : DataOp Group.HallGroup := DataOp.pass
  set hS : IsSpace S := (isSpace_pass_null_const (1 : Group.HallGroup)).1
  have hField : IsFieldSpace hS := isFieldSpace_of_isSimpleGroup
  have hLF_Z2 : TauCeti.Group.IsLocallyFinite (Multiplicative (ZMod 2)) :=
    PaperLib.Group.IsLocallyFinite.of_injective
      (f := MonoidHom.pi fun (_ : Unit) => MonoidHom.id (Multiplicative (ZMod 2)))
      (fun a b hab => congrFun hab ())
  obtain ⟨ι⟩ := Group.HallGroup.nonempty_mulEmbedding
    (L := Group.HallGroup × Multiplicative (ZMod 2))
  let φ : Endo S := ⟨fun x => ι (x, 1), rfl, rfl⟩
  have hHom : Endo.IsHom hS φ := fun f g => Endo.ext_apply fun X => by
    change ι (f.op X * g.op X, 1) = ι (f.op X, 1) * ι (g.op X, 1)
    rw [← map_mul]
    simp
  have hNotConst : ¬ Endo.IsConstant hS φ := by
    intro hConst
    obtain ⟨g, hg⟩ := exists_ne (1 : Group.HallGroup)
    have h1 := congrFun (congrArg Endo.op hConst) g
    change ι (1, 1) = ι (g, 1) at h1
    exact hg (congrArg Prod.fst (ι.injective h1)).symm
  have hNotUnit : ¬ Endo.IsUnitEndo hS φ := by
    rintro ⟨v, hv, _⟩
    have h1 := congrFun (congrArg Endo.op hv) (ι (1, Multiplicative.ofAdd (1 : ZMod 2)))
    change ι (v.op (ι (1, Multiplicative.ofAdd (1 : ZMod 2))), 1) =
      ι (1, Multiplicative.ofAdd (1 : ZMod 2)) at h1
    have h2 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
      congrArg Prod.snd (ι.injective h1)
    revert h2
    decide
  exact ⟨hField, φ, hHom, hNotConst, hNotUnit⟩

end

/-! ### Section 7: Theoretical Properties of Spaces and Morphisms -/

/-- Every space `S` contains its neutral data `S 1`, so `SpaceCarrier S` is always nonempty. -/
theorem spaceCarrier_nonempty {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S) :
    Nonempty (SpaceCarrier S) :=
  ⟨⟨neutralData S, hS.apply_apply 1⟩⟩

/-- If `S` and `T` are commuting spaces (`S · T = T · S`), then any morphism `F` from `S · T` to
`U` is simultaneously a morphism from `S` to `U` and from `T` to `U`. -/
theorem isMorphism_of_comm_mul {D : Type*} [Monoid D] {S T U F : DataOp D}
    (hS : IsSpace S) (hT : IsSpace T) (hcomm : S * T = T * S)
    (hF : IsMorphism (S * T) U F) : IsMorphism S U F ∧ IsMorphism T U F := by
  have hFT : F * T = F := by
    calc
      F * T = (F * (S * T)) * T := by rw [hF.1]
      _ = F * (S * (T * T)) := by simp [mul_assoc]
      _ = F := by rw [hT.mul_self, hF.1]
  have hFS : F * S = F := by
    calc
      F * S = (F * (S * T)) * S := by rw [hF.1]
      _ = F * (T * (S * S)) := by rw [hcomm]; simp [mul_assoc]
      _ = F := by rw [hS.mul_self, ← hcomm, hF.1]
  exact ⟨⟨hFS, hF.2⟩, ⟨hFT, hF.2⟩⟩

/-- Concatenation monoid structure on `PureData` (`List Coda`) with multiplication `++` and
identity `[]`. -/
scoped instance instMonoidPureData : Monoid PureData where
  mul := List.append
  mul_assoc := List.append_assoc
  one := []
  one_mul := List.nil_append
  mul_one := List.append_nil

@[simp]
lemma pureData_mul_def (X Y : PureData) : X * Y = X ++ Y := rfl

@[simp]
lemma pureData_one_def : (1 : PureData) = [] := rfl

/-- The `atoms` data operator on `PureData`, replacing every coda in a sequence by `colonCoda`. -/
def atomsDataOp : DataOp PureData := atomsOp

@[simp]
lemma atomsDataOp_apply (X : PureData) :
    atomsDataOp X = List.replicate X.length colonCoda := rfl

/-- `atomsDataOp` is a distributive and algebraic space on `PureData`. -/
theorem isSpace_atomsDataOp :
    IsSpace atomsDataOp ∧ DataOp.IsDistributive atomsDataOp ∧ DataOp.IsAlgebraic atomsDataOp := by
  have hIdemp : DataOp.IsIdempotent atomsDataOp := DataOp.ext fun X => by
    simp [atomsDataOp_apply]
  have hDist : DataOp.IsDistributive atomsDataOp := fun X Y => by
    simp only [atomsDataOp_apply, pureData_mul_def, List.length_append]
    exact List.replicate_add _ _ _
  have hAlg : DataOp.IsAlgebraic atomsDataOp := fun X Y => by
    simp [atomsDataOp_apply, Nat.add_comm]
  exact ⟨isSpace_of_idempotent_of_distributive hIdemp hDist, hDist, hAlg⟩

/-- The operator `ap {a}` (`ap (const a)`) on `PureData` replacing every coda in `X` by `a`. -/
def apConstA (a : Coda) : DataOp PureData := List.map (fun _ => a)

/-- The operator `is a` on `PureData` keeping only the codas in `X` equal to `a`. -/
def isA (a : Coda) : DataOp PureData := List.filter (fun c => decide (c = a))

/-- Comparison of `apConstA a` and `isA a` on `PureData`:
(1) both are distributive spaces;
(2) they are idempotent-equivalent (`apConstA a * isA a = isA a` and
`isA a * apConstA a = apConstA a`);
(3) they have the exact same space contents `{X | ∃ n, X = List.replicate n a}`;
(4) they are isomorphic as spaces (`Nonempty (SpaceIso (apConstA a) (isA a))`);
(5) yet for `a ≠ colonCoda`, `apConstA a [colonCoda] = [a]` whereas `isA a [colonCoda] = []`, so
`apConstA a ≠ isA a`. -/
theorem apConstA_isA_comparison (a : Coda) :
    IsSpace (apConstA a) ∧ IsSpace (isA a) ∧
      apConstA a * isA a = isA a ∧ isA a * apConstA a = apConstA a ∧
      (∀ X : PureData,
        (MemSpace (apConstA a) X ↔ MemSpace (isA a) X) ∧
          (MemSpace (apConstA a) X ↔ ∃ n : ℕ, X = List.replicate n a)) ∧
      Nonempty (SpaceIso (apConstA a) (isA a)) ∧
      (a ≠ colonCoda →
        apConstA a [colonCoda] = [a] ∧ isA a [colonCoda] = [] ∧ apConstA a ≠ isA a) := by
  have hMapRep : ∀ X : PureData, List.map (fun _ => a) X = List.replicate X.length a := fun X => by
    induction X with
    | nil => rfl
    | cons _ _ ih => exact congrArg (a :: ·) ih
  have hApIdemp : DataOp.IsIdempotent (apConstA a) := DataOp.ext fun X => by
    change List.map (fun _ => a) (List.map (fun _ => a) X) = List.map (fun _ => a) X
    rw [List.map_map]; rfl
  have hApDist : DataOp.IsDistributive (apConstA a) :=
    fun X Y => by simp [apConstA, List.map_append]
  have hIsIdemp : DataOp.IsIdempotent (isA a) := DataOp.ext fun X => by
    change List.filter (fun c => decide (c = a)) (List.filter (fun c => decide (c = a)) X) =
      List.filter (fun c => decide (c = a)) X
    rw [List.filter_filter]; congr 1; ext c; simp
  have hIsDist : DataOp.IsDistributive (isA a) := fun X Y => by simp [isA, List.filter_append]
  have hApSpace : IsSpace (apConstA a) := isSpace_of_idempotent_of_distributive hApIdemp hApDist
  have hIsSpace : IsSpace (isA a) := isSpace_of_idempotent_of_distributive hIsIdemp hIsDist
  have hApIs : apConstA a * isA a = isA a := DataOp.ext fun X => by
    change List.map (fun _ => a) (List.filter (fun c => decide (c = a)) X) =
      List.filter (fun c => decide (c = a)) X
    induction X with
    | nil => rfl
    | cons c cs ih =>
      rw [List.filter_cons]
      by_cases hca : c = a
      · subst hca; simp only [decide_true, ↓reduceIte, List.map_cons, ih]
      · simp only [decide_eq_false hca, Bool.false_eq_true, ↓reduceIte, ih]
  have hIsAp : isA a * apConstA a = apConstA a := DataOp.ext fun X => by
    change List.filter (fun c => decide (c = a)) (List.map (fun _ => a) X) =
      List.map (fun _ => a) X
    induction X with
    | nil => rfl
    | cons _ cs ih =>
      rw [List.map_cons, List.filter_cons]
      simp only [decide_true, ↓reduceIte, ih]
  have hMem : ∀ X : PureData,
      (MemSpace (apConstA a) X ↔ MemSpace (isA a) X) ∧
        (MemSpace (apConstA a) X ↔ ∃ n : ℕ, X = List.replicate n a) := fun X => by
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ⟨X.length, h.symm.trans (hMapRep X)⟩, ?_⟩⟩
    · exact (congrArg (isA a) h).symm.trans ((congrFun hIsAp X).trans h)
    · exact (congrArg (apConstA a) h).symm.trans ((congrFun hApIs X).trans h)
    · rintro ⟨n, rfl⟩
      change List.map (fun _ => a) (List.replicate n a) = List.replicate n a
      rw [hMapRep (List.replicate n a), List.length_replicate]
  have hIso : Nonempty (SpaceIso (apConstA a) (isA a)) := ⟨{
    hom := apConstA a
    inv := isA a
    isHom_hom := (isHomomorphism_iff_apply hApSpace).mpr ⟨⟨hApIdemp, hIsAp⟩, fun X Y => by
      calc
        apConstA a (apConstA a (X * Y)) = isA a (apConstA a (X * Y)) :=
          (congrFun hApIdemp (X * Y)).trans (congrFun hIsAp (X * Y)).symm
        _ = isA a (apConstA a X * apConstA a Y) := by rw [hApDist X Y]⟩
    isHom_inv := (isHomomorphism_iff_apply hIsSpace).mpr ⟨⟨hIsIdemp, hApIs⟩, fun X Y => by
      calc
        isA a (isA a (X * Y)) = apConstA a (isA a (X * Y)) :=
          (congrFun hIsIdemp (X * Y)).trans (congrFun hApIs (X * Y)).symm
        _ = apConstA a (isA a X * isA a Y) := by rw [hIsDist X Y]⟩
    inv_mul_hom := hIsAp
    hom_mul_inv := hApIs }⟩
  refine ⟨hApSpace, hIsSpace, hApIs, hIsAp, hMem, hIso, fun hne => ⟨rfl, ?_, ?_⟩⟩
  · simp [isA, Ne.symm hne]
  · intro heq
    have h1 := congrFun heq [colonCoda]
    simp [apConstA, isA, Ne.symm hne] at h1

/-- `atomsDataOp` coincides with `apConstA colonCoda`. -/
theorem atomsDataOp_eq_apConstA : atomsDataOp = apConstA colonCoda :=
  DataOp.ext fun X => by
    change List.replicate X.length colonCoda = List.map (fun _ => colonCoda) X
    induction X with
    | nil => rfl
    | cons _ _ ih => exact congrArg (colonCoda :: ·) ih

/-- For any two atoms `a b : Coda`, the organic natural number spaces `isA a` and `isA b` are
isomorphic (`SpaceIso (isA a) (isA b)`), and hence `atomsDataOp`, `apConstA a`, and `isA b` are
all mutually isomorphic spaces. -/
theorem isA_spaceIso_isA (a b : Coda) : Nonempty (SpaceIso (isA a) (isA b)) := by
  have hIsA : IsSpace (isA a) := (apConstA_isA_comparison a).2.1
  have hIsB : IsSpace (isA b) := (apConstA_isA_comparison b).2.1
  have hRepA : ∀ X : PureData, List.map (fun _ => a) X = List.replicate X.length a := fun X => by
    induction X with | nil => rfl | cons _ _ ih => exact congrArg (a :: ·) ih
  have hRepB : ∀ X : PureData, List.map (fun _ => b) X = List.replicate X.length b := fun X => by
    induction X with | nil => rfl | cons _ _ ih => exact congrArg (b :: ·) ih
  have hMapA : ∀ X : PureData, isA a (List.replicate X.length a) = List.replicate X.length a :=
    fun X => by simp [isA]
  have hMapB : ∀ X : PureData, isA b (List.replicate X.length b) = List.replicate X.length b :=
    fun X => by simp [isA]
  let h : DataOp PureData := apConstA b * isA a
  let h' : DataOp PureData := apConstA a * isA b
  have hh_apply : ∀ X, h X = List.replicate (isA a X).length b := fun X => hRepB (isA a X)
  have hh'_apply : ∀ X, h' X = List.replicate (isA b X).length a := fun X => hRepA (isA b X)
  have hIsALen : ∀ X Y : PureData, (isA a (X ++ Y)).length = (isA a X).length + (isA a Y).length :=
    fun X Y => by simp [isA]
  have hIsBLen : ∀ X Y : PureData, (isA b (X ++ Y)).length = (isA b X).length + (isA b Y).length :=
    fun X Y => by simp [isA]
  have hFilterA : ∀ X : PureData, isA a X = List.replicate (isA a X).length a := fun X =>
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc => by
      simp only [isA, List.mem_filter, decide_eq_true_eq] at hc; exact hc.2⟩
  have hFilterB : ∀ X : PureData, isA b X = List.replicate (isA b X).length b := fun X =>
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc => by
      simp only [isA, List.mem_filter, decide_eq_true_eq] at hc; exact hc.2⟩
  refine ⟨{
    hom := h
    inv := h'
    isHom_hom := (isHomomorphism_iff_apply hIsA).mpr ⟨⟨DataOp.ext fun X => by
      simp only [DataOp.mul_apply, h, hIsA.apply_apply],
      DataOp.ext fun X => by simp only [DataOp.mul_apply, hh_apply, hMapB]⟩, fun X Y => by
      simp only [pureData_mul_def, hh_apply, hIsA.apply_apply, hIsALen]
      simp [isA]⟩
    isHom_inv := (isHomomorphism_iff_apply hIsB).mpr ⟨⟨DataOp.ext fun X => by
      simp only [DataOp.mul_apply, h', hIsB.apply_apply],
      DataOp.ext fun X => by simp only [DataOp.mul_apply, hh'_apply, hMapA]⟩, fun X Y => by
      simp only [pureData_mul_def, hh'_apply, hIsB.apply_apply, hIsBLen]
      simp [isA]⟩
    inv_mul_hom := DataOp.ext fun X => by
      simp only [DataOp.mul_apply, hh'_apply, hh_apply, hMapB, List.length_replicate]
      exact (hFilterA X).symm
    hom_mul_inv := DataOp.ext fun X => by
      simp only [DataOp.mul_apply, hh_apply, hh'_apply, hMapA, List.length_replicate]
      exact (hFilterB X).symm }⟩

/-! ### Section 8: The Space of All Data (`pass`) -/

/-- `DataOp.pass` is the unique space containing all data (`(∀ X, MemSpace S X) ↔ S = pass`). -/
theorem forall_memSpace_iff_eq_pass {D : Type*} (S : DataOp D) :
    (∀ X : D, MemSpace S X) ↔ S = DataOp.pass :=
  ⟨fun h => DataOp.ext h, fun h X => by rw [h]; rfl⟩

/-- Every data operator `A : DataOp D` wrapped as an endomorphism of `DataOp.pass`. -/
def passEndo {D : Type*} [Monoid D] (A : DataOp D) : Endo (DataOp.pass : DataOp D) where
  op := A
  mul_space := rfl
  space_mul := rfl

/-- Structural properties of the space `DataOp.pass`:
(1) `pass` is a distributive space;
(2) every operator `A` is an endomorphism of `pass`, with `(A ⊕_pass B) = A + B`;
(3) the subspaces of `pass` are precisely all spaces `S`;
(4) the constants of `pass` are precisely `DataOp.const K`;
(5) the homomorphisms of `pass` are precisely the distributive operators;
(6) `pass` is the unique maximum idempotent (`1_pass ≤ᵢ e` implies `e = 1_pass`). -/
theorem pass_space_properties {D : Type*} [Monoid D] :
    let hPass : IsSpace (DataOp.pass : DataOp D) := (isSpace_pass_null_const (1 : D)).1
    DataOp.IsDistributive (DataOp.pass : DataOp D) ∧
      (∀ A : DataOp D, IsEndomorphism DataOp.pass A) ∧
      (∀ f g : Endo (DataOp.pass : DataOp D), (Endo.add hPass f g).op = f.op + g.op) ∧
      (∀ S : DataOp D, Endo.IsSubspace (passEndo S) ↔ IsSpace S) ∧
      (∀ A : DataOp D, Endo.IsConstant hPass (passEndo A) ↔ ∃ K : D, A = DataOp.const K) ∧
      (∀ A : DataOp D, Endo.IsHom hPass (passEndo A) ↔ DataOp.IsDistributive A) ∧
      (∀ e : Endo (DataOp.pass : DataOp D),
        Endo.idempLe (Endo.one hPass) e → e = Endo.one hPass) := by
  dsimp
  set hPass : IsSpace (DataOp.pass : DataOp D) := (isSpace_pass_null_const (1 : D)).1
  have hDist : DataOp.IsDistributive (DataOp.pass : DataOp D) := fun _ _ => rfl
  have hDistProps := distributiveSpace_add_and_hom_iff hPass hDist
  refine ⟨hDist, fun _ => ⟨rfl, rfl⟩, hDistProps.1, fun _ => Iff.rfl, ?_,
    fun A => hDistProps.2 (passEndo A), fun e he => (Endo.one_mul_endo hPass e).symm.trans he⟩
  intro A
  exact ⟨fun hA => ⟨A 1, DataOp.ext fun X => (congrFun (congrArg Endo.op hA) X).symm⟩,
    fun ⟨_, hK⟩ => hK ▸ Endo.ext_apply fun _ => rfl⟩

/-- The units of `DataOp.pass` are precisely the bijections (permutations) of the data carrier. -/
theorem pass_isUnitEndo_iff_bijective {D : Type*} [Monoid D] (A : DataOp D) :
    Endo.IsUnitEndo (isSpace_pass_null_const (1 : D)).1 (passEndo A) ↔ Function.Bijective A := by
  constructor
  · rintro ⟨v, hAv, hvA⟩
    exact Function.bijective_iff_has_inverse.mpr
      ⟨v.op, fun x => congrFun (congrArg Endo.op hvA) x,
             fun x => congrFun (congrArg Endo.op hAv) x⟩
  · intro hBij
    rcases Function.bijective_iff_has_inverse.mp hBij with ⟨g, hgA, hAg⟩
    exact ⟨passEndo g, Endo.ext_apply hAg, Endo.ext_apply hgA⟩

/-- On any monoid carrier `D` containing three distinct elements (in particular `PureData`), the
only endomorphism of `DataOp.pass` commuting with all units (all bijections of `D`) is `1_pass`.
Thus the "organic natural numbers" spaces `atomsDataOp`, `apConstA a`, and `isA b` are invariant
under coda-sequence permutations (`List.Perm`), though not central with respect to arbitrary
bijections of `PureData`. -/
theorem pass_isCentral_eq_one {D : Type*} [Monoid D]
    (h3 : ∀ x y : D, ∃ z : D, z ≠ x ∧ z ≠ y)
    {f : Endo (DataOp.pass : DataOp D)}
    (hf : Endo.IsCentral (isSpace_pass_null_const (1 : D)).1 f) :
    f = Endo.one (isSpace_pass_null_const (1 : D)).1 := by
  classical
  apply Endo.ext_apply
  intro x
  by_contra hne
  rcases h3 x (f.op x) with ⟨z, hzx, hzfx⟩
  let u : DataOp D := ⇑(Equiv.swap (f.op x) z)
  have huUnit : Endo.IsUnitEndo (isSpace_pass_null_const (1 : D)).1 (passEndo u) :=
    (pass_isUnitEndo_iff_bijective u).mpr (Equiv.swap (f.op x) z).bijective
  have hcomm := congrFun (congrArg Endo.op (hf (passEndo u) huUnit)) x
  simp only [Endo.mul_apply, passEndo, u] at hcomm
  simp only [Endo.one_apply, DataOp.pass_apply] at hne
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hzx), Equiv.swap_apply_left] at hcomm
  exact hzfx hcomm.symm

/-- Section 8 (Group of units & Central constants of `pass`): A pure data sequence `K : PureData`
is invariant under all list permutations of its codas (`∀ K', K'.Perm K → K' = K`) if and only if
`K` is a sequence of identical codas `List.replicate K.length a` ("organic natural numbers"). -/
theorem pureData_perm_invariant_iff_replicate (K : PureData) :
    (∀ K' : PureData, K'.Perm K → K' = K) ↔
      ∃ a : Coda, K = List.replicate K.length a := by
  constructor
  · intro hPerm
    cases K with
    | nil => exact ⟨colonCoda, rfl⟩
    | cons a xs =>
      refine ⟨a, List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · rfl
      · rcases List.append_of_mem hmem with ⟨u, v, rfl⟩
        have hP : ((x :: u) ++ a :: v).Perm (a :: (u ++ x :: v)) :=
          List.perm_middle.trans (List.perm_middle.symm.cons a)
        have heq := hPerm ((x :: u) ++ a :: v) hP
        exact List.head_eq_of_cons_eq heq
  · rintro ⟨a, hK⟩ K' hP
    refine (List.eq_replicate_iff.mpr ⟨hP.length_eq, fun x hx => ?_⟩).trans hK.symm
    have hxK : x ∈ K := hP.subset hx
    rw [hK] at hxK
    exact List.eq_of_mem_replicate hxK

/-- The operator `ap X` on `PureData` mapping every coda to the fixed sequence `X`. -/
def apConstDataOp (X : PureData) : DataOp PureData := apOp (fun A _ => A) X

@[simp]
lemma apConstDataOp_apply (X A : PureData) :
    apConstDataOp X A = A.flatMap (fun _ => X) := rfl

/-- For any `X : PureData`, `apConstDataOp X` is distributive on `PureData`. -/
theorem isDistributive_apConstDataOp (X : PureData) :
    DataOp.IsDistributive (apConstDataOp X) := fun A B => by
  simp [List.flatMap_append]

/-- Concrete semialgebra structure on `DataOp.pass : DataOp PureData` mapping each constant `k`
of `pass` to the homomorphism `ap (k ())`. -/
def passSemialgebra : Semialgebra (DataOp.pass : DataOp PureData) where
  isSpace := (isSpace_pass_null_const (1 : PureData)).1
  toHom k := passEndo (apConstDataOp (k.1.op 1))
  isHom_toHom k :=
    (pass_space_properties.2.2.2.2.2.1 (apConstDataOp (k.1.op 1))).mpr
      (isDistributive_apConstDataOp (k.1.op 1))

/-- The semialgebra product `X ⋆ Y := (ap X) · Y` on `DataOp PureData`. -/
def passStar (X : PureData) (Y : DataOp PureData) : DataOp PureData := apConstDataOp X * Y

/-- Left distributivity of the `pass` semialgebra operation `X ⋆ (Y + Z) = (X ⋆ Y) + (X ⋆ Z)`. -/
theorem passStar_add_distrib (X : PureData) (Y Z : DataOp PureData) :
    passStar X (Y + Z) = passStar X Y + passStar X Z :=
  DataOp.ext fun W => isDistributive_apConstDataOp X (Y W) (Z W)

/-- Bijection between distributive data operators on `PureData` (the homomorphisms of `pass`) and
coda-level operators `Coda → PureData`, mapping `h ↦ (fun c => h [c])` and
`f ↦ (fun A => A.flatMap f)`. -/
def passHomEquivCodaFun :
    {h : DataOp PureData // DataOp.IsDistributive h} ≃ (Coda → PureData) where
  toFun h c := h.1 [c]
  invFun f := ⟨fun A => A.flatMap f, fun X Y => List.flatMap_append⟩
  left_inv h := Subtype.ext <| DataOp.ext fun A => by
    have hnil : h.1 [] = [] := by
      have hlen := congrArg List.length (h.2 [] [])
      simp only [pureData_mul_def, List.append_nil, List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    induction A with
    | nil => exact hnil.symm
    | cons c cs ih =>
      have ih' : cs.flatMap (fun c => h.1 [c]) = h.1 cs := ih
      calc
        (c :: cs).flatMap (fun c => h.1 [c]) = h.1 [c] ++ cs.flatMap (fun c => h.1 [c]) := rfl
        _ = h.1 [c] ++ h.1 cs := by rw [ih']
        _ = h.1 ([c] ++ cs) := (h.2 [c] cs).symm
        _ = h.1 (c :: cs) := rfl
  right_inv f := funext fun c => List.append_nil (f c)

/-! ### Section 9: The Space `null` -/

/-- `DataOp.null` has a unique endomorphism (`null · X · null = null`). -/
instance instSubsingletonEndoNull {D : Type*} [Monoid D] :
    Subsingleton (Endo (DataOp.null : DataOp D)) where
  allEq f g := Endo.ext_apply fun X => by
    have hf := congrFun f.space_mul X
    have hg := congrFun g.space_mul X
    simp only [DataOp.mul_apply, DataOp.null_apply] at hf hg
    exact hf.symm.trans hg

/-- Properties of the space `DataOp.null`:
(1) `null` is a distributive and algebraic space;
(2) `1 = 0` in `Endo DataOp.null`;
(3) every endomorphism of `null` equals `1_null = 0_null` and is both a homomorphism and a
subspace;
(4) in any space `S`, `0_S = S · null` is minimal in the idempotent order (`0_S ≤ᵢ g` for all
`g : Endo S`). -/
theorem null_space_properties {D : Type*} [Monoid D] :
    let hNull : IsSpace (DataOp.null : DataOp D) := (isSpace_pass_null_const (1 : D)).2.1
    DataOp.IsDistributive (DataOp.null : DataOp D) ∧
      DataOp.IsAlgebraic (DataOp.null : DataOp D) ∧
      Endo.one hNull = Endo.zero hNull ∧
      (∀ f : Endo (DataOp.null : DataOp D),
        f = Endo.one hNull ∧ Endo.IsHom hNull f ∧ Endo.IsSubspace f) ∧
      (∀ {S : DataOp D} (hS : IsSpace S) (g : Endo S),
        Endo.idempLe (Endo.zero hS) g) := by
  dsimp
  set hNull : IsSpace (DataOp.null : DataOp D) := (isSpace_pass_null_const (1 : D)).2.1
  refine ⟨fun _ _ => (mul_one 1).symm, fun _ _ => rfl, Subsingleton.elim _ _, ?_,
    fun hS g => Endo.zero_mul_endo hS g⟩
  intro f
  rw [Subsingleton.elim f (Endo.one hNull)]
  exact ⟨rfl, (Endo.hom_properties hNull).2.1, hNull⟩

end Papers.arxiv_2508_14271
