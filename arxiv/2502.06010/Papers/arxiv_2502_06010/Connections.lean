module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Zurab Janelidze, Graham
   Manuell, "Frobenius reciprocity, modular connections, lattice isomorphism theorem and
   abstract principal ideals", arXiv:2502.06010, https://arxiv.org/abs/2502.06010. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Profunctor.Basic
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.Hom.Basic

import Mathlib.Order.GaloisConnection.Basic

/-!
# Connections, Adjoint Connections, and Galois Connections

This module formalizes Section 2 ("Connections") of Goswami, Janelidze, and Manuell
(`arXiv:2502.06010`).

## Main declarations

- `IsConnection`, `Connection`: monotone-antitone weakening relations `R : SetRel P Q` between
  posets `P` and `Q` satisfying `a ≤ b → (b, c) ∈ R → c ≤ d → (a, d) ∈ R`, with dual
  `Connection.op`, identity `Connection.id`, and composition `Connection.comp`.
- `Connection.toProfunctor`, `connectionOfProfunctor`, `Connection.toProfunctorIso`,
  `connectionEquivOrderHomProp`: identification of connections with subsingleton-valued
  (`2`-valued) profunctors `CategoryTheory.Profunctor Q P` and order homomorphisms
  `Pᵒᵈ →o Q →o Prop`.
- `IsLeftAdjointMap`, `IsRightAdjointMap`, `IsLeftAdjointConnection`,
  `IsRightAdjointConnection`, `IsAdjointConnection`: left and right adjoint maps for a connection
  and their order-duality correspondence under `Connection.op`.
- `IsLeftAdjointMap.unique`, `IsLeftAdjointMap.monotone`, `leftAdjointConnectionEquivOrderHom`:
  uniqueness, monotonicity, and bijective correspondence between left adjoint connections `P → Q`
  and monotone maps `P →o Q`.
- `IsRightAdjointMap.unique`, `IsRightAdjointMap.monotone`, `rightAdjointConnectionEquivOrderHom`:
  dual uniqueness, monotonicity, and bijective correspondence between right adjoint connections
  `P → Q` and monotone maps `Q →o P`.
- `AdjointConnection`, `adjointConnectionEquivGaloisConnection`,
  `isAdjointConnectionEquivGaloisConnection`: bundled adjoint connections, composition, duality,
  and the bijective correspondence with `GaloisConnection`s between `P` and `Q`.

## Source correspondence

- `paper.tex`, Section 2 (`Connections`, lines 72--118):
  - Definition of connection and opposite connection duality (lines 74--76):
    `IsConnection`, `Connection`, `Connection.op`, `isConnection_op_iff`.
  - Remark on weakening relations and `2`-valued profunctors (lines 78--81):
    `Connection.toProfunctor`, `connectionOfProfunctor`, `Connection.toProfunctorIso`,
    `connectionEquivOrderHomProp`.
  - Left/right/adjoint connections and Galois connection correspondence (lines 83--93):
    `IsLeftAdjointMap`, `IsRightAdjointMap`, `IsLeftAdjointConnection`,
    `IsRightAdjointConnection`, `IsAdjointConnection`, `isLeftAdjointMap_op_iff`,
    `isRightAdjointMap_op_iff`, `AdjointConnection`,
    `AdjointConnection.equivGaloisConnection`, `isAdjointConnectionEquivGaloisConnection`.
  - Theorem (`\label{ThmB}`, lines 94--107): `IsLeftAdjointMap.unique`,
    `IsLeftAdjointMap.monotone`, `leftAdjointConnectionEquivOrderHom`.
  - Theorem (`\label{ThmC}`, lines 111--113): `IsRightAdjointMap.unique`,
    `IsRightAdjointMap.monotone`, `rightAdjointConnectionEquivOrderHom`.

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2502_06010

open CategoryTheory OrderDual SetRel

universe u v w z

section ConnectionDefs

section

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- A relation `R : SetRel P Q` between posets `P` and `Q` is a **connection** (weakening
relation) if `a ≤ b`, `(b, c) ∈ R`, and `c ≤ d` imply `(a, d) ∈ R`. -/
def IsConnection (R : SetRel P Q) : Prop :=
  ∀ ⦃a b : P⦄ ⦃c d : Q⦄, a ≤ b → (b, c) ∈ R → c ≤ d → (a, d) ∈ R

/-- Definitional unfolding of `IsConnection`. -/
lemma isConnection_def (R : SetRel P Q) :
    IsConnection R = ∀ ⦃a b : P⦄ ⦃c d : Q⦄, a ≤ b → (b, c) ∈ R → c ≤ d → (a, d) ∈ R := by
  rfl

/-- Characterization of `IsConnection`. -/
@[simp, grind =]
lemma isConnection_iff {R : SetRel P Q} :
    IsConnection R ↔ ∀ ⦃a b : P⦄ ⦃c d : Q⦄, a ≤ b → (b, c) ∈ R → c ≤ d → (a, d) ∈ R := by
  rfl

/-- A relation `R : SetRel P Q` is a connection if and only if its opposite relation on dual
posets `Qᵒᵈ` and `Pᵒᵈ` is a connection. -/
theorem isConnection_op_iff (R : SetRel P Q) :
    IsConnection (Prod.map OrderDual.ofDual OrderDual.ofDual ⁻¹' R.inv) ↔ IsConnection R := by
  constructor
  · intro h a b c d hab hbc hcd
    exact h (OrderDual.toDual_le_toDual.mpr hcd) hbc (OrderDual.toDual_le_toDual.mpr hab)
  · intro h c' d' a' b' hcd hda hab
    exact h (OrderDual.toDual_le_toDual.mp hab) hda (OrderDual.toDual_le_toDual.mp hcd)

end

/-- Bundled connection `R : P → Q` between posets `P` and `Q`, i.e. a relation `rel : SetRel P Q`
closed downwards in `P` and upwards in `Q`. -/
structure Connection (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] where
  /-- The underlying binary relation from `P` to `Q`. -/
  rel : SetRel P Q
  /-- Closure under `≤` on the left and `≥` on the right. -/
  isConnection' : IsConnection rel

namespace Connection

section

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- Extensionality for `Connection P Q` by equality of underlying `SetRel`s. -/
@[ext]
theorem ext {R₁ R₂ : Connection P Q} (h : ∀ a b, (a, b) ∈ R₁.rel ↔ (a, b) ∈ R₂.rel) :
    R₁ = R₂ := by
  rcases R₁ with ⟨r₁, h₁⟩
  rcases R₂ with ⟨r₂, h₂⟩
  congr 1
  ext ⟨a, b⟩
  exact h a b

/-- The underlying relation of a `Connection` satisfies `IsConnection`. -/
lemma isConnection (R : Connection P Q) : IsConnection R.rel := R.isConnection'

/-- Monotonicity/weakening law of a connection: `a ≤ b → (b, c) ∈ R.rel → c ≤ d → (a, d) ∈ R.rel`.
-/
lemma mono (R : Connection P Q) {a b : P} {c d : Q}
    (hab : a ≤ b) (hbc : (b, c) ∈ R.rel) (hcd : c ≤ d) : (a, d) ∈ R.rel :=
  R.isConnection' hab hbc hcd

/-- The opposite connection `Rᵒᵖ : Qᵒᵈ → Pᵒᵈ` of a connection `R : P → Q`. -/
def op (R : Connection P Q) : Connection Qᵒᵈ Pᵒᵈ where
  rel := Prod.map OrderDual.ofDual OrderDual.ofDual ⁻¹' R.rel.inv
  isConnection' := (isConnection_op_iff R.rel).mpr R.isConnection

/-- Membership characterization for `Connection.op`. -/
@[simp, grind =]
lemma mem_op_rel (R : Connection P Q) (c : Qᵒᵈ) (a : Pᵒᵈ) :
    (c, a) ∈ R.op.rel ↔ (OrderDual.ofDual a, OrderDual.ofDual c) ∈ R.rel := by
  rfl

/-- Applying `Connection.op` twice yields the original connection up to `OrderDual` identification.
-/
@[simp]
lemma mem_op_op_rel (R : Connection P Q) (a : P) (b : Q) :
    (OrderDual.toDual a, OrderDual.toDual b) ∈ R.op.op.rel ↔ (a, b) ∈ R.rel := by
  rfl

/-- Equivalence between `Connection P Q` and `Connection Qᵒᵈ Pᵒᵈ` via `Connection.op`. -/
def opEquiv : Connection P Q ≃ Connection Qᵒᵈ Pᵒᵈ where
  toFun := op
  invFun S :=
    { rel := Prod.map OrderDual.toDual OrderDual.toDual ⁻¹' S.rel.inv
      isConnection' := fun _ _ _ _ hab hbc hcd ↦
        S.mono (OrderDual.toDual_le_toDual.mpr hcd) hbc (OrderDual.toDual_le_toDual.mpr hab) }
  left_inv _ := ext fun _ _ ↦ by rfl
  right_inv _ := ext fun _ _ ↦ by rfl

/-- Evaluation of `Connection.opEquiv`. -/
@[simp]
lemma opEquiv_apply (R : Connection P Q) : opEquiv R = R.op := by
  rfl

/-- Evaluation of `(Connection.opEquiv).symm`. -/
@[simp]
lemma mem_opEquiv_symm_rel (S : Connection Qᵒᵈ Pᵒᵈ) (a : P) (b : Q) :
    (a, b) ∈ ((opEquiv (P := P) (Q := Q)).symm S).rel ↔
      (OrderDual.toDual b, OrderDual.toDual a) ∈ S.rel := by
  rfl

end

/-- The identity connection `(a, b) ↦ a ≤ b` on a poset `P`. -/
protected def id (P : Type u) [PartialOrder P] : Connection P P where
  rel := {p : P × P | p.1 ≤ p.2}
  isConnection' := fun _ _ _ _ hab hbc hcd ↦ hab.trans (hbc.trans hcd)

section

variable {P : Type u} {Q : Type v} {T : Type w}
variable [PartialOrder P] [PartialOrder Q] [PartialOrder T]

/-- Membership characterization for `Connection.id`. -/
@[simp, grind =]
lemma mem_id_rel (a b : P) : (a, b) ∈ (Connection.id P).rel ↔ a ≤ b := by
  rfl

/-- Composition `R ○ S : P → T` of connections `R : P → Q` and `S : Q → T`. -/
def comp (R : Connection P Q) (S : Connection Q T) : Connection P T where
  rel := R.rel ○ S.rel
  isConnection' := fun _ _ _ _ hab ⟨y, hby, hyc⟩ hcd ↦
    ⟨y, R.mono hab hby le_rfl, S.mono le_rfl hyc hcd⟩

/-- Membership characterization for `Connection.comp`. -/
@[simp, grind =]
lemma mem_comp_rel (R : Connection P Q) (S : Connection Q T) (a : P) (c : T) :
    (a, c) ∈ (R.comp S).rel ↔ ∃ b : Q, (a, b) ∈ R.rel ∧ (b, c) ∈ S.rel := by
  rfl

/-- Associativity of connection composition. -/
lemma comp_assoc {U : Type z} [PartialOrder U]
    (R : Connection P Q) (S : Connection Q T) (Uconn : Connection T U) :
    (R.comp S).comp Uconn = R.comp (S.comp Uconn) := by
  ext a d
  simp only [mem_comp_rel]
  exact ⟨fun ⟨c, ⟨b, hab, hbc⟩, hcd⟩ ↦ ⟨b, hab, c, hbc, hcd⟩,
    fun ⟨b, hab, c, hbc, hcd⟩ ↦ ⟨c, ⟨b, hab, hbc⟩, hcd⟩⟩

/-- Left identity for connection composition. -/
@[simp]
lemma id_comp (R : Connection P Q) : (Connection.id P).comp R = R := by
  ext a b
  exact ⟨fun ⟨c, hac, hcb⟩ ↦ R.mono hac hcb le_rfl, fun hab ↦ ⟨a, le_rfl, hab⟩⟩

/-- Right identity for connection composition. -/
@[simp]
lemma comp_id (R : Connection P Q) : R.comp (Connection.id Q) = R := by
  ext a b
  exact ⟨fun ⟨c, hac, hcb⟩ ↦ R.mono le_rfl hac hcb, fun hab ↦ ⟨b, hab, le_rfl⟩⟩

end

end Connection

end ConnectionDefs

section ProfunctorCorrespondence

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- Every connection `R : Connection P Q` defines a subsingleton-valued (`2`-valued) profunctor
`CategoryTheory.Profunctor Q P` sending `(q, pᵒᵖ)` to `PLift ((p, q) ∈ R.rel)`. -/
noncomputable def Connection.toProfunctor (R : Connection P Q) : Profunctor.{0} Q P :=
  Profunctor.ofCore
    { obj := fun q p ↦ PLift ((p, q) ∈ R.rel)
      map := fun f g ↦ TypeCat.ofHom fun h ↦ PLift.up (R.mono g.le h.down f.le)
      map_id := fun _ _ ↦ by ext x; exact Subsingleton.elim _ _
      map_comp := fun _ _ _ _ ↦ by ext x; exact Subsingleton.elim _ _ }

/-- Unfolding the object action of `Connection.toProfunctor`. -/
@[simp]
lemma Connection.toProfunctor_obj_obj (R : Connection P Q) (q : Q) (p : Pᵒᵖ) :
    ((R.toProfunctor.obj q).obj p) = PLift ((p.unop, q) ∈ R.rel) := by
  rfl

/-- Nonemptiness of the fiber of `R.toProfunctor` at `(q, pᵒᵖ)` coincides with `(p, q) ∈ R.rel`. -/
lemma Connection.nonempty_toProfunctor_iff (R : Connection P Q) (p : P) (q : Q) :
    Nonempty ((R.toProfunctor.obj q).obj (Opposite.op p)) ↔ (p, q) ∈ R.rel :=
  ⟨fun ⟨h⟩ ↦ h.down, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Each fiber of `R.toProfunctor` is a subsingleton (`2`-valued). -/
lemma Connection.subsingleton_toProfunctor (R : Connection P Q) (q : Q) (p : Pᵒᵖ) :
    Subsingleton ((R.toProfunctor.obj q).obj p) := by
  rw [R.toProfunctor_obj_obj q p]
  exact inferInstanceAs (Subsingleton (PLift ((p.unop, q) ∈ R.rel)))

/-- Conversely, any profunctor `F : Profunctor.{w} Q P` induces a connection on `P × Q` via
nonemptiness of `(F.obj q).obj (.op p)`. -/
def connectionOfProfunctor (F : Profunctor.{w} Q P) : Connection P Q where
  rel := {r : P × Q | Nonempty ((F.obj r.2).obj (Opposite.op r.1))}
  isConnection' := fun a _ c _ hab ⟨hbc⟩ hcd ↦
    ⟨(F.map (homOfLE hcd)).app (Opposite.op a)
      ((F.obj c).map (homOfLE hab).op hbc)⟩

/-- Membership characterization for `connectionOfProfunctor`. -/
@[simp, grind =]
lemma mem_connectionOfProfunctor_rel (F : Profunctor.{w} Q P) (a : P) (b : Q) :
    (a, b) ∈ (connectionOfProfunctor F).rel ↔
      Nonempty ((F.obj b).obj (Opposite.op a)) := by
  rfl

/-- Passing from a connection to its profunctor and back recovers the original connection. -/
@[simp]
lemma connectionOfProfunctor_toProfunctor (R : Connection P Q) :
    connectionOfProfunctor R.toProfunctor = R :=
  Connection.ext fun a b ↦ R.nonempty_toProfunctor_iff a b

/-- Every subsingleton-valued profunctor `F : Profunctor.{0} Q P` is naturally isomorphic to
`(connectionOfProfunctor F).toProfunctor`. -/
noncomputable def Connection.toProfunctorIso (F : Profunctor.{0} Q P)
    (hsub : ∀ q p, Subsingleton ((F.obj q).obj p)) :
    (connectionOfProfunctor F).toProfunctor ≅ F :=
  NatIso.ofComponents
    (fun q ↦ NatIso.ofComponents
      (fun p ↦ Equiv.toIso
        { toFun := fun h ↦ Classical.choice ((connectionOfProfunctor F).toProfunctor_obj_obj q p ▸
            h |>.down)
          invFun := fun x ↦ ((connectionOfProfunctor F).toProfunctor_obj_obj q p).mpr ⟨⟨x⟩⟩
          left_inv := fun _ ↦ ((connectionOfProfunctor F).subsingleton_toProfunctor q p).elim _ _
          right_inv := fun _ ↦ (hsub q p).elim _ _ })
      (fun {p₁ p₂} g ↦ by
        ext x
        exact (hsub q p₂).elim _ _))
    (fun {q₁ q₂} f ↦ by
      ext p x
      exact (hsub q₂ p).elim _ _)

/-- Equivalence between connections `P → Q` and monotone maps `Pᵒᵈ →o Q →o Prop`. -/
def connectionEquivOrderHomProp : Connection P Q ≃ (Pᵒᵈ →o Q →o Prop) where
  toFun R :=
    { toFun := fun a ↦
        { toFun := fun b ↦ (OrderDual.ofDual a, b) ∈ R.rel
          monotone' := fun _ _ hcd h ↦ R.mono le_rfl h hcd }
      monotone' := fun _ _ hab _ h ↦ R.mono (OrderDual.toDual_le_toDual.mp hab) h le_rfl }
  invFun F :=
    { rel := {p : P × Q | F (OrderDual.toDual p.1) p.2}
      isConnection' := fun _ _ _ _ hab hbc hcd ↦
        (F.monotone (OrderDual.toDual_le_toDual.mpr hab) _) ((F _).monotone hcd hbc) }
  left_inv R := Connection.ext fun _ _ ↦ by rfl
  right_inv F := by
    ext a b
    rfl

/-- Evaluation of `connectionEquivOrderHomProp`. -/
@[simp, grind =]
lemma connectionEquivOrderHomProp_apply (R : Connection P Q) (a : Pᵒᵈ) (b : Q) :
    connectionEquivOrderHomProp R a b ↔ (OrderDual.ofDual a, b) ∈ R.rel := by
  rfl

/-- Evaluation of `connectionEquivOrderHomProp.symm`. -/
@[simp, grind =]
lemma mem_connectionEquivOrderHomProp_symm_rel (F : Pᵒᵈ →o Q →o Prop) (a : P) (b : Q) :
    (a, b) ∈ (connectionEquivOrderHomProp.symm F).rel ↔ F (OrderDual.toDual a) b := by
  rfl

end ProfunctorCorrespondence

section AdjointPredicates

variable {P : Type u} {Q : Type v}

/-- A map `f : P → Q` is a **left adjoint** for a relation `R : SetRel P Q` if
`f x ≤ y ↔ (x, y) ∈ R` for all `x : P` and `y : Q`. -/
def IsLeftAdjointMap [LE Q] (R : SetRel P Q) (f : P → Q) : Prop :=
  ∀ (x : P) (y : Q), f x ≤ y ↔ (x, y) ∈ R

/-- Definitional unfolding of `IsLeftAdjointMap`. -/
lemma isLeftAdjointMap_def [LE Q] (R : SetRel P Q) (f : P → Q) :
    IsLeftAdjointMap R f = ∀ (x : P) (y : Q), f x ≤ y ↔ (x, y) ∈ R := by
  rfl

/-- Characterization of `IsLeftAdjointMap`. -/
@[simp, grind =]
lemma isLeftAdjointMap_iff [LE Q] {R : SetRel P Q} {f : P → Q} :
    IsLeftAdjointMap R f ↔ ∀ (x : P) (y : Q), f x ≤ y ↔ (x, y) ∈ R := by
  rfl

/-- A map `g : Q → P` is a **right adjoint** for a relation `R : SetRel P Q` if
`(x, y) ∈ R ↔ x ≤ g y` for all `x : P` and `y : Q`. -/
def IsRightAdjointMap [LE P] (R : SetRel P Q) (g : Q → P) : Prop :=
  ∀ (x : P) (y : Q), (x, y) ∈ R ↔ x ≤ g y

/-- Definitional unfolding of `IsRightAdjointMap`. -/
lemma isRightAdjointMap_def [LE P] (R : SetRel P Q) (g : Q → P) :
    IsRightAdjointMap R g = ∀ (x : P) (y : Q), (x, y) ∈ R ↔ x ≤ g y := by
  rfl

/-- Characterization of `IsRightAdjointMap`. -/
@[simp, grind =]
lemma isRightAdjointMap_iff [LE P] {R : SetRel P Q} {g : Q → P} :
    IsRightAdjointMap R g ↔ ∀ (x : P) (y : Q), (x, y) ∈ R ↔ x ≤ g y := by
  rfl

end AdjointPredicates

section LeftRightAdjoint

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- A connection `R : Connection P Q` is a **left adjoint connection** if it admits a left
adjoint map `P → Q`. -/
def IsLeftAdjointConnection (R : Connection P Q) : Prop :=
  ∃ f : P → Q, IsLeftAdjointMap R.rel f

/-- Characterization of `IsLeftAdjointConnection`. -/
@[simp, grind =]
lemma isLeftAdjointConnection_iff {R : Connection P Q} :
    IsLeftAdjointConnection R ↔ ∃ f : P → Q, IsLeftAdjointMap R.rel f := by
  rfl

/-- A connection `R : Connection P Q` is a **right adjoint connection** if it admits a right
adjoint map `Q → P`. -/
def IsRightAdjointConnection (R : Connection P Q) : Prop :=
  ∃ g : Q → P, IsRightAdjointMap R.rel g

/-- Characterization of `IsRightAdjointConnection`. -/
@[simp, grind =]
lemma isRightAdjointConnection_iff {R : Connection P Q} :
    IsRightAdjointConnection R ↔ ∃ g : Q → P, IsRightAdjointMap R.rel g := by
  rfl

/-- A connection `R : Connection P Q` is an **adjoint connection** if it admits both a left
adjoint and a right adjoint. -/
def IsAdjointConnection (R : Connection P Q) : Prop :=
  IsLeftAdjointConnection R ∧ IsRightAdjointConnection R

/-- Characterization of `IsAdjointConnection`. -/
@[simp, grind =]
lemma isAdjointConnection_iff {R : Connection P Q} :
    IsAdjointConnection R ↔ IsLeftAdjointConnection R ∧ IsRightAdjointConnection R := by
  rfl

/-- A map `g` is a right adjoint for `R` if and only if its dual is a left adjoint for `R.op`. -/
theorem isLeftAdjointMap_op_iff (R : Connection P Q) (g : Q → P) :
    IsLeftAdjointMap R.op.rel (OrderDual.toDual ∘ g ∘ OrderDual.ofDual) ↔
      IsRightAdjointMap R.rel g := by
  constructor
  · intro h x y
    have := h (OrderDual.toDual y) (OrderDual.toDual x)
    rw [Function.comp_apply, Function.comp_apply, OrderDual.ofDual_toDual,
      OrderDual.toDual_le_toDual, Connection.mem_op_rel, OrderDual.ofDual_toDual,
      OrderDual.ofDual_toDual] at this
    exact this.symm
  · intro h y x
    have := h (OrderDual.ofDual x) (OrderDual.ofDual y)
    rw [Function.comp_apply, Function.comp_apply, OrderDual.toDual_le, Connection.mem_op_rel]
    exact this.symm

/-- A map `f` is a left adjoint for `R` if and only if its dual is a right adjoint for `R.op`. -/
theorem isRightAdjointMap_op_iff (R : Connection P Q) (f : P → Q) :
    IsRightAdjointMap R.op.rel (OrderDual.toDual ∘ f ∘ OrderDual.ofDual) ↔
      IsLeftAdjointMap R.rel f := by
  constructor
  · intro h x y
    have := h (OrderDual.toDual y) (OrderDual.toDual x)
    rw [Function.comp_apply, Function.comp_apply, OrderDual.ofDual_toDual,
      OrderDual.toDual_le_toDual, Connection.mem_op_rel, OrderDual.ofDual_toDual,
      OrderDual.ofDual_toDual] at this
    exact this.symm
  · intro h y x
    have := h (OrderDual.ofDual x) (OrderDual.ofDual y)
    rw [Function.comp_apply, Function.comp_apply, OrderDual.le_toDual, Connection.mem_op_rel]
    exact this.symm

/-- `R.op` is a left adjoint connection if and only if `R` is a right adjoint connection. -/
theorem isLeftAdjointConnection_op_iff (R : Connection P Q) :
    IsLeftAdjointConnection R.op ↔ IsRightAdjointConnection R := by
  constructor
  · rintro ⟨g', hg'⟩
    refine ⟨OrderDual.ofDual ∘ g' ∘ OrderDual.toDual, ?_⟩
    exact (isLeftAdjointMap_op_iff R _).mp hg'
  · rintro ⟨g, hg⟩
    exact ⟨OrderDual.toDual ∘ g ∘ OrderDual.ofDual, (isLeftAdjointMap_op_iff R g).mpr hg⟩

/-- `R.op` is a right adjoint connection if and only if `R` is a left adjoint connection. -/
theorem isRightAdjointConnection_op_iff (R : Connection P Q) :
    IsRightAdjointConnection R.op ↔ IsLeftAdjointConnection R := by
  constructor
  · rintro ⟨f', hf'⟩
    refine ⟨OrderDual.ofDual ∘ f' ∘ OrderDual.toDual, ?_⟩
    exact (isRightAdjointMap_op_iff R _).mp hf'
  · rintro ⟨f, hf⟩
    exact ⟨OrderDual.toDual ∘ f ∘ OrderDual.ofDual, (isRightAdjointMap_op_iff R f).mpr hf⟩

/-- `R.op` is an adjoint connection if and only if `R` is an adjoint connection. -/
theorem isAdjointConnection_op_iff (R : Connection P Q) :
    IsAdjointConnection R.op ↔ IsAdjointConnection R := by
  simp only [isAdjointConnection_iff, isLeftAdjointConnection_op_iff,
    isRightAdjointConnection_op_iff, and_comm]

/-- **Theorem B (uniqueness)**: every connection `R : Connection P Q` has at most one left adjoint
map. -/
theorem IsLeftAdjointMap.unique {R : Connection P Q} {f f' : P → Q}
    (hf : IsLeftAdjointMap R.rel f) (hf' : IsLeftAdjointMap R.rel f') : f = f' := by
  ext x
  refine le_antisymm ?_ ?_
  · exact (hf x (f' x)).mpr ((hf' x (f' x)).mp le_rfl)
  · exact (hf' x (f x)).mpr ((hf x (f x)).mp le_rfl)

/-- **Theorem B (monotonicity)**: if `f : P → Q` is a left adjoint map for a connection
`R : Connection P Q`, then `f` is monotone. -/
theorem IsLeftAdjointMap.monotone {R : Connection P Q} {f : P → Q}
    (hf : IsLeftAdjointMap R.rel f) : Monotone f := by
  intro x y hxy
  have hy : (y, f y) ∈ R.rel := (hf y (f y)).mp le_rfl
  exact (hf x (f y)).mpr (R.mono hxy hy le_rfl)

/-- The connection `x R y ↔ f x ≤ y` associated to a monotone map `f : P →o Q`. -/
def Connection.ofOrderHom (f : P →o Q) : Connection P Q where
  rel := {p : P × Q | f p.1 ≤ p.2}
  isConnection' := fun _ _ _ _ hab hbc hcd ↦ (f.monotone hab).trans (hbc.trans hcd)

/-- Membership characterization for `Connection.ofOrderHom`. -/
@[simp, grind =]
lemma Connection.mem_ofOrderHom_rel (f : P →o Q) (x : P) (y : Q) :
    (x, y) ∈ (Connection.ofOrderHom f).rel ↔ f x ≤ y := by
  rfl

/-- `f` is the left adjoint map of `Connection.ofOrderHom f`. -/
theorem isLeftAdjointMap_ofOrderHom (f : P →o Q) :
    IsLeftAdjointMap (Connection.ofOrderHom f).rel f := fun _ _ ↦ by
  rw [Connection.mem_ofOrderHom_rel]

/-- `Connection.ofOrderHom f` is a left adjoint connection. -/
theorem isLeftAdjointConnection_ofOrderHom (f : P →o Q) :
    IsLeftAdjointConnection (Connection.ofOrderHom f) :=
  ⟨f, isLeftAdjointMap_ofOrderHom f⟩

/-- **Theorem B (bijection)**: one-to-one correspondence between left adjoint connections
`R : Connection P Q` and monotone maps `f : P →o Q`. -/
noncomputable def leftAdjointConnectionEquivOrderHom :
    {R : Connection P Q // IsLeftAdjointConnection R} ≃ (P →o Q) where
  toFun R := ⟨R.2.choose, R.2.choose_spec.monotone⟩
  invFun f := ⟨Connection.ofOrderHom f, isLeftAdjointConnection_ofOrderHom f⟩
  left_inv R := Subtype.ext <| Connection.ext fun x y ↦ by
    rw [Connection.mem_ofOrderHom_rel]
    exact R.2.choose_spec x y
  right_inv f := OrderHom.ext _ _ <|
    ((isLeftAdjointConnection_ofOrderHom f).choose_spec).unique (isLeftAdjointMap_ofOrderHom f)

/-- Evaluation of `leftAdjointConnectionEquivOrderHom` is the unique left adjoint map of `R`. -/
theorem leftAdjointConnectionEquivOrderHom_isLeftAdjointMap
    (R : {R : Connection P Q // IsLeftAdjointConnection R}) :
    IsLeftAdjointMap R.1.rel (leftAdjointConnectionEquivOrderHom R) :=
  R.2.choose_spec

/-- Evaluation of `leftAdjointConnectionEquivOrderHom.symm`. -/
@[simp]
lemma leftAdjointConnectionEquivOrderHom_symm_val (f : P →o Q) :
    (leftAdjointConnectionEquivOrderHom.symm f).1 = Connection.ofOrderHom f := by
  rfl

/-- **Theorem C (uniqueness)**: every connection `R : Connection P Q` has at most one right adjoint
map. -/
theorem IsRightAdjointMap.unique {R : Connection P Q} {g g' : Q → P}
    (hg : IsRightAdjointMap R.rel g) (hg' : IsRightAdjointMap R.rel g') : g = g' := by
  ext y
  refine le_antisymm ?_ ?_
  · exact (hg' (g y) y).mp ((hg (g y) y).mpr le_rfl)
  · exact (hg (g' y) y).mp ((hg' (g' y) y).mpr le_rfl)

/-- **Theorem C (monotonicity)**: if `g : Q → P` is a right adjoint map for a connection
`R : Connection P Q`, then `g` is monotone. -/
theorem IsRightAdjointMap.monotone {R : Connection P Q} {g : Q → P}
    (hg : IsRightAdjointMap R.rel g) : Monotone g := by
  intro x y hxy
  have hx : (g x, x) ∈ R.rel := (hg (g x) x).mpr le_rfl
  exact (hg (g x) y).mp (R.mono le_rfl hx hxy)

/-- The connection `x R y ↔ x ≤ g y` associated to a monotone map `g : Q →o P`. -/
def Connection.ofRightOrderHom (g : Q →o P) : Connection P Q where
  rel := {p : P × Q | p.1 ≤ g p.2}
  isConnection' := fun _ _ _ _ hab hbc hcd ↦ hab.trans (hbc.trans (g.monotone hcd))

/-- Membership characterization for `Connection.ofRightOrderHom`. -/
@[simp, grind =]
lemma Connection.mem_ofRightOrderHom_rel (g : Q →o P) (x : P) (y : Q) :
    (x, y) ∈ (Connection.ofRightOrderHom g).rel ↔ x ≤ g y := by
  rfl

/-- `g` is the right adjoint map of `Connection.ofRightOrderHom g`. -/
theorem isRightAdjointMap_ofRightOrderHom (g : Q →o P) :
    IsRightAdjointMap (Connection.ofRightOrderHom g).rel g := fun _ _ ↦ by
  rw [Connection.mem_ofRightOrderHom_rel]

/-- `Connection.ofRightOrderHom g` is a right adjoint connection. -/
theorem isRightAdjointConnection_ofRightOrderHom (g : Q →o P) :
    IsRightAdjointConnection (Connection.ofRightOrderHom g) :=
  ⟨g, isRightAdjointMap_ofRightOrderHom g⟩

/-- **Theorem C (bijection)**: one-to-one correspondence between right adjoint connections
`R : Connection P Q` and monotone maps `g : Q →o P`. -/
noncomputable def rightAdjointConnectionEquivOrderHom :
    {R : Connection P Q // IsRightAdjointConnection R} ≃ (Q →o P) where
  toFun R := ⟨R.2.choose, R.2.choose_spec.monotone⟩
  invFun g := ⟨Connection.ofRightOrderHom g, isRightAdjointConnection_ofRightOrderHom g⟩
  left_inv R := Subtype.ext <| Connection.ext fun x y ↦ by
    rw [Connection.mem_ofRightOrderHom_rel]
    exact (R.2.choose_spec x y).symm
  right_inv g := OrderHom.ext _ _ <|
    ((isRightAdjointConnection_ofRightOrderHom g).choose_spec).unique
      (isRightAdjointMap_ofRightOrderHom g)

/-- Evaluation of `rightAdjointConnectionEquivOrderHom` is the unique right adjoint map of `R`. -/
theorem rightAdjointConnectionEquivOrderHom_isRightAdjointMap
    (R : {R : Connection P Q // IsRightAdjointConnection R}) :
    IsRightAdjointMap R.1.rel (rightAdjointConnectionEquivOrderHom R) :=
  R.2.choose_spec

/-- Evaluation of `rightAdjointConnectionEquivOrderHom.symm`. -/
@[simp]
lemma rightAdjointConnectionEquivOrderHom_symm_val (g : Q →o P) :
    (rightAdjointConnectionEquivOrderHom.symm g).1 = Connection.ofRightOrderHom g := by
  rfl

end LeftRightAdjoint

section AdjointConnectionSection

/-- An **adjoint connection** between posets `P` and `Q`: a connection equipped with its left
adjoint `leftAdj : P → Q` and right adjoint `rightAdj : Q → P`. -/
structure AdjointConnection (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] where
  /-- The underlying connection from `P` to `Q`. -/
  toConnection : Connection P Q
  /-- The left adjoint map `f_R : P → Q`. -/
  leftAdj : P → Q
  /-- The right adjoint map `f^R : Q → P`. -/
  rightAdj : Q → P
  /-- Left adjunction law `f_R x ≤ y ↔ (x, y) ∈ R`. -/
  isLeftAdj : IsLeftAdjointMap toConnection.rel leftAdj
  /-- Right adjunction law `(x, y) ∈ R ↔ x ≤ f^R y`. -/
  isRightAdj : IsRightAdjointMap toConnection.rel rightAdj

namespace AdjointConnection

section

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- Extensionality for `AdjointConnection P Q`: determined uniquely by the underlying relation
`toConnection`. -/
@[ext]
theorem ext {R₁ R₂ : AdjointConnection P Q} (h : R₁.toConnection = R₂.toConnection) :
    R₁ = R₂ := by
  have hl : R₁.leftAdj = R₂.leftAdj := R₁.isLeftAdj.unique (h ▸ R₂.isLeftAdj)
  have hr : R₁.rightAdj = R₂.rightAdj := R₁.isRightAdj.unique (h ▸ R₂.isRightAdj)
  rcases R₁ with ⟨c₁, l₁, r₁, hl₁, hr₁⟩
  rcases R₂ with ⟨c₂, l₂, r₂, hl₂, hr₂⟩
  subst h
  subst hl
  subst hr
  rfl

/-- An adjoint connection induces a `GaloisConnection` `(R.leftAdj, R.rightAdj)`. -/
theorem galoisConnection (R : AdjointConnection P Q) :
    GaloisConnection R.leftAdj R.rightAdj := fun x y ↦
  (R.isLeftAdj x y).trans (R.isRightAdj x y)

/-- Both `leftAdj` and `rightAdj` are monotone. -/
theorem monotone_leftAdj (R : AdjointConnection P Q) : Monotone R.leftAdj :=
  R.galoisConnection.monotone_l

/-- The right adjoint map `rightAdj` of an adjoint connection is monotone. -/
theorem monotone_rightAdj (R : AdjointConnection P Q) : Monotone R.rightAdj :=
  R.galoisConnection.monotone_u

/-- Construct an `AdjointConnection P Q` from any `GaloisConnection f g`. -/
def ofGaloisConnection {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    AdjointConnection P Q where
  toConnection := Connection.ofOrderHom ⟨f, gc.monotone_l⟩
  leftAdj := f
  rightAdj := g
  isLeftAdj := fun _ _ ↦ (Connection.mem_ofOrderHom_rel ⟨f, gc.monotone_l⟩ _ _).symm
  isRightAdj := fun x y ↦ by rw [Connection.mem_ofOrderHom_rel]; exact gc x y

/-- The left adjoint of `ofGaloisConnection gc` is `f`. -/
@[simp, grind =]
lemma ofGaloisConnection_leftAdj {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    (ofGaloisConnection gc).leftAdj = f := by
  rfl

/-- The right adjoint of `ofGaloisConnection gc` is `g`. -/
@[simp, grind =]
lemma ofGaloisConnection_rightAdj {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    (ofGaloisConnection gc).rightAdj = g := by
  rfl

/-- The underlying connection relation of `ofGaloisConnection gc`. -/
@[simp, grind =]
lemma mem_ofGaloisConnection_rel {f : P → Q} {g : Q → P} (gc : GaloisConnection f g)
    (x : P) (y : Q) :
    (x, y) ∈ (ofGaloisConnection gc).toConnection.rel ↔ f x ≤ y := by
  rfl

/-- One-to-one correspondence between `AdjointConnection P Q` and Galois connections between `P`
and `Q`. -/
def equivGaloisConnection :
    AdjointConnection P Q ≃ {p : (P → Q) × (Q → P) // GaloisConnection p.1 p.2} where
  toFun R := ⟨(R.leftAdj, R.rightAdj), R.galoisConnection⟩
  invFun p := ofGaloisConnection p.2
  left_inv R := ext <| Connection.ext fun x y ↦ by
    rw [mem_ofGaloisConnection_rel]
    exact R.isLeftAdj x y
  right_inv _ := Subtype.ext rfl

/-- Evaluation of `AdjointConnection.equivGaloisConnection`. -/
@[simp]
lemma equivGaloisConnection_apply_val (R : AdjointConnection P Q) :
    (equivGaloisConnection R).1 = (R.leftAdj, R.rightAdj) := by
  rfl

/-- Evaluation of `AdjointConnection.equivGaloisConnection.symm`. -/
@[simp]
lemma equivGaloisConnection_symm_apply
    (p : {p : (P → Q) × (Q → P) // GaloisConnection p.1 p.2}) :
    equivGaloisConnection.symm p = ofGaloisConnection p.2 := by
  rfl

/-- The dual adjoint connection `Rᵒᵖ : Qᵒᵈ → Pᵒᵈ`. -/
def op (R : AdjointConnection P Q) : AdjointConnection Qᵒᵈ Pᵒᵈ where
  toConnection := R.toConnection.op
  leftAdj := OrderDual.toDual ∘ R.rightAdj ∘ OrderDual.ofDual
  rightAdj := OrderDual.toDual ∘ R.leftAdj ∘ OrderDual.ofDual
  isLeftAdj := (isLeftAdjointMap_op_iff R.toConnection R.rightAdj).mpr R.isRightAdj
  isRightAdj := (isRightAdjointMap_op_iff R.toConnection R.leftAdj).mpr R.isLeftAdj

/-- Left adjoint of `R.op` is dual to `R.rightAdj`. -/
@[simp]
lemma op_leftAdj (R : AdjointConnection P Q) (y : Qᵒᵈ) :
    R.op.leftAdj y = OrderDual.toDual (R.rightAdj (OrderDual.ofDual y)) := by
  rfl

/-- Right adjoint of `R.op` is dual to `R.leftAdj`. -/
@[simp]
lemma op_rightAdj (R : AdjointConnection P Q) (x : Pᵒᵈ) :
    R.op.rightAdj x = OrderDual.toDual (R.leftAdj (OrderDual.ofDual x)) := by
  rfl

end

/-- The identity adjoint connection on `P`. -/
protected def id (P : Type u) [PartialOrder P] : AdjointConnection P P where
  toConnection := Connection.id P
  leftAdj := id
  rightAdj := id
  isLeftAdj := fun _ _ ↦ (Connection.mem_id_rel _ _).symm
  isRightAdj := fun _ _ ↦ Connection.mem_id_rel _ _

section

variable {P : Type u} {Q : Type v} {T : Type w}
variable [PartialOrder P] [PartialOrder Q] [PartialOrder T]

/-- Composition of adjoint connections `R : P → Q` and `S : Q → T`. -/
def comp (R : AdjointConnection P Q) (S : AdjointConnection Q T) : AdjointConnection P T where
  toConnection := R.toConnection.comp S.toConnection
  leftAdj := S.leftAdj ∘ R.leftAdj
  rightAdj := R.rightAdj ∘ S.rightAdj
  isLeftAdj := fun x z ↦ by
    simp only [Connection.mem_comp_rel, Function.comp_apply]
    constructor
    · intro h
      exact ⟨R.leftAdj x, (R.isLeftAdj x (R.leftAdj x)).mp le_rfl, (S.isLeftAdj _ z).mp h⟩
    · rintro ⟨y, hxy, hyz⟩
      exact (S.monotone_leftAdj ((R.isLeftAdj x y).mpr hxy)).trans ((S.isLeftAdj y z).mpr hyz)
  isRightAdj := fun x z ↦ by
    simp only [Connection.mem_comp_rel, Function.comp_apply]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      exact ((R.isRightAdj x y).mp hxy).trans (R.monotone_rightAdj ((S.isRightAdj y z).mp hyz))
    · intro h
      exact ⟨S.rightAdj z, (R.isRightAdj x _).mpr h, (S.isRightAdj _ z).mpr le_rfl⟩

/-- Left adjoint of a composite connection `R.comp S` is `S.leftAdj ∘ R.leftAdj`. -/
@[simp, grind =]
lemma comp_leftAdj (R : AdjointConnection P Q) (S : AdjointConnection Q T) :
    (R.comp S).leftAdj = S.leftAdj ∘ R.leftAdj := by
  rfl

/-- Right adjoint of a composite connection `R.comp S` is `R.rightAdj ∘ S.rightAdj`. -/
@[simp, grind =]
lemma comp_rightAdj (R : AdjointConnection P Q) (S : AdjointConnection Q T) :
    (R.comp S).rightAdj = R.rightAdj ∘ S.rightAdj := by
  rfl

end

end AdjointConnection

section

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- Equivalence between `{R : Connection P Q // IsAdjointConnection R}` and
`AdjointConnection P Q`. -/
noncomputable def isAdjointConnectionSubtypeEquiv :
    {R : Connection P Q // IsAdjointConnection R} ≃ AdjointConnection P Q where
  toFun R :=
    { toConnection := R.1
      leftAdj := R.2.1.choose
      rightAdj := R.2.2.choose
      isLeftAdj := R.2.1.choose_spec
      isRightAdj := R.2.2.choose_spec }
  invFun R := ⟨R.toConnection, ⟨R.leftAdj, R.isLeftAdj⟩, ⟨R.rightAdj, R.isRightAdj⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := AdjointConnection.ext rfl

/-- Equivalence between connections `R : Connection P Q` satisfying `IsAdjointConnection R` and
`GaloisConnection`s between `P` and `Q`. -/
noncomputable def isAdjointConnectionEquivGaloisConnection :
    {R : Connection P Q // IsAdjointConnection R} ≃
      {p : (P → Q) × (Q → P) // GaloisConnection p.1 p.2} :=
  isAdjointConnectionSubtypeEquiv.trans AdjointConnection.equivGaloisConnection

end

end AdjointConnectionSection

end Papers.arxiv_2502_06010
