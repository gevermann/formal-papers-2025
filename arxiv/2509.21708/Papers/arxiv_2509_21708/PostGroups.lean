module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengming Bai, Li Guo, Yunhe Sheng, You
   Wang, "Braided dynamical groups, the dynamical Yang-Baxter equation and related structures",
   arXiv:2509.21708 (v1), https://arxiv.org/abs/2509.21708v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21708.RotaBaxter
public import Mathlib.CategoryTheory.Equivalence

/-!
# Dynamical Post-Groups and Isomorphism with Braided Dynamical Groups

This module formalizes Section 4 of Bai, Guo, Sheng, and Wang (`arXiv:2509.21708v1`): weak
dynamical post-groups, dynamical post-groups, dynamical pre-groups, their unit identities,
homomorphisms and the category `DPG`, the sub-adjacent dynamical group `G_▷` and its action on the
underlying constant dynamical group, the correspondence with relative Rota-Baxter operators, the
associated solutions of the dynamical Yang-Baxter equation, and the isomorphism of categories
`DPG ≅ BDG` between dynamical post-groups and braided dynamical groups.

## Main declarations

- `WeakDynPostGroup`, `DynPostGroup`, `DynPostGroup.IsPreGroup`: weak dynamical post-groups,
  dynamical post-groups, and dynamical pre-groups (Definition `d-skew-brace`, repaired).
- `WeakDynPostGroup.rhd_one`, `DynPostGroup.rhd_one`, `DynPostGroup.one_rhd`: unit laws for the
  post-group operation (Lemma 4.4).
- `DynPostGroupHom`, `instCategoryDynPostGroup`: homomorphisms of dynamical post-groups and the
  category `DPG` (Definition 4.5).
- `DynPostGroup.subAdjDynGroup`, `DynPostGroup.subAdjAction`, `DynPostGroupHom.toSubAdjHom`,
  `WeakDynPostGroup.subAdjDynSemigroup`, `WeakDynPostGroup.subAdjSemigroupAction`: sub-adjacent
  dynamical group/semigroup constructions and functoriality (Theorem `sub-adj-d-group`,
  Proposition `homo-sub-d-group`, and the following remark).
- `RelRotaBaxterOp.toDynPostGroup`, `RelRotaBaxterOp.subAdj_toDynPostGroup_eq_descendant`,
  `DynPostGroup.idRelRotaBaxterOp`: relationship with relative Rota-Baxter operators
  (Propositions `rRBO-d-post-group` and `Id-rRBO`).
- `DynPostGroup.toBraidedDynGroup`, `DynPostGroup.RG`, `DynPostGroupHom.toBraidedDynGroupHom`,
  `DynPostGroup.isLeftNondegenerateDYBE_RG`, `DynPostGroup.isNondegenerateDYBE_RG_of_isConstant`,
  `RelRotaBaxterOp.RB`, `RelRotaBaxterOp.isLeftNondegenerateDYBE_RB`,
  `RelRotaBaxterOp.isNondegenerateDYBE_RB_of_isConstant`: construction of braided dynamical groups
  and DYBE solutions from dynamical post-groups and relative Rota-Baxter operators
  (Theorem `DPG-BDG` and Corollaries 4.12–4.13).
- `BraidedDynGroup.toDynPostGroup`, `BraidedDynGroupHom.toDynPostGroupHom`, `functorY`,
  `functorP`, `toDynPostGroup_toBraidedDynGroup`, `toBraidedDynGroup_toDynPostGroup`,
  `functorY_comp_functorP`, `functorP_comp_functorY`, `dpgEquivBdg`: the inverse construction from
  braided dynamical groups and the isomorphism of categories `DPG ≅ BDG` (Proposition `BDG-DPG`
  and Theorem 4.15).

## Source correspondence

- `DynGpYBE-final.tex` (`arXiv:2509.21708v1`): Section 4 (lines 1349–1762, `d-skew-brace`,
  `d-post-group1`, `d-post-group2`, `unit-d-post-group1`, `unit-d-post-group2`,
  `homo-d-post-group2`, `sub-adj-d-group`, `sub-adj`, `homo-sub-d-group`, `rRBO-d-post-group`,
  `Id-rRBO`, `DPG-BDG`, `RG`, `rRBO-solution`, `BDG-DPG`, and Theorem 4.15).

## Formalization Notes

- In Definition `d-skew-brace` (lines 1356–1376), the dynamical structure map `φ_G` is not
  explicitly required to satisfy `φ_G(λ, e_G) = λ` (`phi_one`) and
  `φ_G(λ, a ·_λ (a ▷_λ b)) = φ_G(φ_G(λ, a), b)` (`phi_subAdj`). Without these two compatibility
  axioms, Lemma 4.4 (`e_G ▷_λ a = a`) and Theorem `sub-adj-d-group` (that `(G, Λ, φ_G, {∘_λ})` is
  a dynamical group) fail. Both `WeakDynPostGroup` and `DynPostGroup` include `phi_one` and
  `phi_subAdj`. Counterexamples are formalized in `ConstExamples.lean` and documented in
  `README.md#formalization-notes`.
- In Corollaries 4.12 and 4.13, left non-degeneracy holds unconditionally for every dynamical
  post-group / relative Rota-Baxter operator, while full non-degeneracy holds in the constant
  case, reflecting the sharp form of Theorem `braided-solution`.
-/

@[expose] public section

namespace Papers.arxiv_2509_21708

open CategoryTheory

universe u w

/-! ### Weak dynamical post-groups, dynamical post-groups, and dynamical pre-groups -/

/-- A weak dynamical post-group `(G, Λ, φ_G, {·_λ}, {▷_λ})` over `Λ` (Definition `d-skew-brace`,
repaired with `phi_one` and `phi_subAdj` so that `φ_G` is compatible with the unit and the
sub-adjacent product). -/
@[ext]
structure WeakDynPostGroup (Λ : Type w) : Type (max u w + 1) extends DynSet.{u} Λ where
  /-- The constant dynamical group multiplication `·_λ : G × G → G`. -/
  dotMul : Λ → carrier → carrier → carrier
  /-- Associativity of `·_λ` for each `λ ∈ Λ`. -/
  dotMul_assoc : ∀ (l : Λ) (a b c : carrier),
    dotMul l a (dotMul l b c) = dotMul l (dotMul l a b) c
  /-- The shared unit element `e_G` for `{·_λ}`. -/
  one : carrier
  /-- Left unit law for `·_λ`. -/
  one_dotMul : ∀ (l : Λ) (a : carrier), dotMul l one a = a
  /-- Right unit law for `·_λ`. -/
  dotMul_one : ∀ (l : Λ) (a : carrier), dotMul l a one = a
  /-- The family of inverses `a ↦ a^λ` for `{·_λ}`. -/
  dotInv : Λ → carrier → carrier
  /-- Right inverse law for `·_λ`. -/
  dotMul_dotInv : ∀ (l : Λ) (a : carrier), dotMul l a (dotInv l a) = one
  /-- Left inverse law for `·_λ`. -/
  dotInv_dotMul : ∀ (l : Λ) (a : carrier), dotMul l (dotInv l a) a = one
  /-- The post-group binary operation `▷_λ : G × G → G`. -/
  rhd : Λ → carrier → carrier → carrier
  /-- Compatibility of `φ_G` with the unit: `φ_G(λ, e_G) = λ`. -/
  phi_one : ∀ l : Λ, phi l one = l
  /-- Compatibility of `φ_G` with the sub-adjacent product:
  `φ_G(λ, a ·_λ (a ▷_λ b)) = φ_G(φ_G(λ, a), b)`. -/
  phi_subAdj : ∀ (l : Λ) (a b : carrier),
    phi l (dotMul l a (rhd l a b)) = phi (phi l a) b
  /-- First post-group compatibility condition (`d-post-group1`):
  `a ▷_λ (b ·_{φ_G(λ, a)} c) = (a ▷_λ b) ·_λ (a ▷_λ c)`. -/
  rhd_dotMul : ∀ (l : Λ) (a b c : carrier),
    rhd l a (dotMul (phi l a) b c) = dotMul l (rhd l a b) (rhd l a c)
  /-- Second post-group compatibility condition (`d-post-group2`):
  `(a ·_λ (a ▷_λ b)) ▷_λ c = a ▷_λ (b ▷_{φ_G(λ, a)} c)`. -/
  subAdj_rhd : ∀ (l : Λ) (a b c : carrier),
    rhd l (dotMul l a (rhd l a b)) c = rhd l a (rhd (phi l a) b c)

namespace WeakDynPostGroup

variable {Λ : Type w} (G : WeakDynPostGroup.{u} Λ)

attribute [simp] one_dotMul dotMul_one dotMul_dotInv dotInv_dotMul phi_one

/-- The underlying constant dynamical group `(G, Λ, {·_λ})` of a weak dynamical post-group. -/
def toConstDynGroup : ConstDynGroup.{u} Λ where
  carrier := G.carrier
  mul := G.dotMul
  mul_assoc := G.dotMul_assoc
  one := G.one
  one_mul := G.one_dotMul
  mul_one := G.dotMul_one
  inv := G.dotInv
  mul_inv := G.dotMul_dotInv
  inv_mul := G.dotInv_dotMul

@[simp]
lemma toConstDynGroup_mul (l : Λ) (a b : G.carrier) :
    G.toConstDynGroup.mul l a b = G.dotMul l a b := rfl

@[simp]
lemma toConstDynGroup_one : G.toConstDynGroup.one = G.one := rfl

@[simp]
lemma toConstDynGroup_inv (l : Λ) (a : G.carrier) :
    G.toConstDynGroup.inv l a = G.dotInv l a := rfl

/-- First identity of Lemma 4.4 (`unit-d-post-group1`), valid in every weak dynamical post-group:
`a ▷_λ e_G = e_G`. -/
@[simp]
theorem rhd_one (l : Λ) (a : G.carrier) : G.rhd l a G.one = G.one := by
  have h := G.rhd_dotMul l a G.one G.one
  rw [G.one_dotMul] at h
  exact (G.toConstDynGroup.left_cancel ((G.dotMul_one l (G.rhd l a G.one)).trans h)).symm

/-- Compatibility of `▷_λ` with inverses in the underlying constant dynamical group:
`a ▷_λ b^{φ_G(λ, a)} = (a ▷_λ b)^λ`. -/
@[simp]
theorem rhd_dotInv (l : Λ) (a b : G.carrier) :
    G.rhd l a (G.dotInv (G.phi l a) b) = G.dotInv l (G.rhd l a b) := by
  apply G.toConstDynGroup.left_cancel (l := l) (a := G.rhd l a b)
  change G.dotMul l (G.rhd l a b) (G.rhd l a (G.dotInv (G.phi l a) b)) =
    G.dotMul l (G.rhd l a b) (G.dotInv l (G.rhd l a b))
  rw [← G.rhd_dotMul, G.dotMul_dotInv, G.rhd_one, G.dotMul_dotInv]

end WeakDynPostGroup

/-- A dynamical post-group `(G, Λ, φ_G, {·_λ}, {▷_λ})` over `Λ` (Definition `d-skew-brace`,
repaired with `phi_one` and `phi_subAdj` so that Lemma 4.4 and Theorem `sub-adj-d-group` hold): a
weak dynamical post-group in which every left multiplication map `L^{▷_λ}_a(b) = a ▷_λ b` is a
permutation of `G`. -/
@[ext]
structure DynPostGroup (Λ : Type w) : Type (max u w + 1) extends DynSet.{u} Λ where
  /-- The constant dynamical group multiplication `·_λ : G × G → G`. -/
  dotMul : Λ → carrier → carrier → carrier
  /-- Associativity of `·_λ` for each `λ ∈ Λ`. -/
  dotMul_assoc : ∀ (l : Λ) (a b c : carrier),
    dotMul l a (dotMul l b c) = dotMul l (dotMul l a b) c
  /-- The shared unit element `e_G` for `{·_λ}`. -/
  one : carrier
  /-- Left unit law for `·_λ`. -/
  one_dotMul : ∀ (l : Λ) (a : carrier), dotMul l one a = a
  /-- Right unit law for `·_λ`. -/
  dotMul_one : ∀ (l : Λ) (a : carrier), dotMul l a one = a
  /-- The family of inverses `a ↦ a^λ` for `{·_λ}`. -/
  dotInv : Λ → carrier → carrier
  /-- Right inverse law for `·_λ`. -/
  dotMul_dotInv : ∀ (l : Λ) (a : carrier), dotMul l a (dotInv l a) = one
  /-- Left inverse law for `·_λ`. -/
  dotInv_dotMul : ∀ (l : Λ) (a : carrier), dotMul l (dotInv l a) a = one
  /-- The permutation-valued left multiplication `L^{▷_λ}_a ∈ Perm(G)`. -/
  rhdPerm : Λ → carrier → Equiv.Perm carrier
  /-- Compatibility of `φ_G` with the unit: `φ_G(λ, e_G) = λ`. -/
  phi_one : ∀ l : Λ, phi l one = l
  /-- Compatibility of `φ_G` with the sub-adjacent product:
  `φ_G(λ, a ·_λ (a ▷_λ b)) = φ_G(φ_G(λ, a), b)`. -/
  phi_subAdj : ∀ (l : Λ) (a b : carrier),
    phi l (dotMul l a (rhdPerm l a b)) = phi (phi l a) b
  /-- First post-group compatibility condition (`d-post-group1`):
  `a ▷_λ (b ·_{φ_G(λ, a)} c) = (a ▷_λ b) ·_λ (a ▷_λ c)`. -/
  rhd_dotMul : ∀ (l : Λ) (a b c : carrier),
    rhdPerm l a (dotMul (phi l a) b c) = dotMul l (rhdPerm l a b) (rhdPerm l a c)
  /-- Second post-group compatibility condition (`d-post-group2`):
  `(a ·_λ (a ▷_λ b)) ▷_λ c = a ▷_λ (b ▷_{φ_G(λ, a)} c)`. -/
  subAdj_rhd : ∀ (l : Λ) (a b c : carrier),
    rhdPerm l (dotMul l a (rhdPerm l a b)) c = rhdPerm l a (rhdPerm (phi l a) b c)

namespace DynPostGroup

variable {Λ : Type w} (G : DynPostGroup.{u} Λ)

attribute [simp] one_dotMul dotMul_one dotMul_dotInv dotInv_dotMul phi_one

/-- The post-group binary operation `a ▷_λ b = L^{▷_λ}_a(b)`. -/
abbrev rhd (l : Λ) (a b : G.carrier) : G.carrier := G.rhdPerm l a b

/-- Forget invertibility of `L^{▷_λ}_a` to obtain a weak dynamical post-group. -/
def toWeakDynPostGroup : WeakDynPostGroup.{u} Λ where
  toDynSet := G.toDynSet
  dotMul := G.dotMul
  dotMul_assoc := G.dotMul_assoc
  one := G.one
  one_dotMul := G.one_dotMul
  dotMul_one := G.dotMul_one
  dotInv := G.dotInv
  dotMul_dotInv := G.dotMul_dotInv
  dotInv_dotMul := G.dotInv_dotMul
  rhd := G.rhd
  phi_one := G.phi_one
  phi_subAdj := G.phi_subAdj
  rhd_dotMul := G.rhd_dotMul
  subAdj_rhd := G.subAdj_rhd

/-- The underlying constant dynamical group `(G, Λ, {·_λ})` of a dynamical post-group. -/
def toConstDynGroup : ConstDynGroup.{u} Λ where
  carrier := G.carrier
  mul := G.dotMul
  mul_assoc := G.dotMul_assoc
  one := G.one
  one_mul := G.one_dotMul
  mul_one := G.dotMul_one
  inv := G.dotInv
  mul_inv := G.dotMul_dotInv
  inv_mul := G.dotInv_dotMul

@[simp]
lemma toConstDynGroup_mul (l : Λ) (a b : G.carrier) :
    G.toConstDynGroup.mul l a b = G.dotMul l a b := rfl

@[simp]
lemma toConstDynGroup_one : G.toConstDynGroup.one = G.one := rfl

@[simp]
lemma toConstDynGroup_inv (l : Λ) (a : G.carrier) :
    G.toConstDynGroup.inv l a = G.dotInv l a := rfl

/-- Extensionality for `DynPostGroup` from equality of carriers and operations (requiring only
equality of the forward action `rhd`, since `Equiv.Perm` is determined by its underlying map). -/
theorem ext_fields {G₁ G₂ : DynPostGroup.{u} Λ}
    (hc : G₁.carrier = G₂.carrier)
    (hphi : HEq G₁.phi G₂.phi)
    (hdotMul : HEq G₁.dotMul G₂.dotMul)
    (hone : HEq G₁.one G₂.one)
    (hdotInv : HEq G₁.dotInv G₂.dotInv)
    (hrhd : HEq G₁.rhd G₂.rhd) : G₁ = G₂ := by
  rcases G₁ with ⟨⟨c₁, p₁⟩, dm₁, _, o₁, _, _, di₁, _, _, rp₁, _, _, _, _⟩
  rcases G₂ with ⟨⟨c₂, p₂⟩, dm₂, _, o₂, _, _, di₂, _, _, rp₂, _, _, _, _⟩
  dsimp only at hc hphi hdotMul hone hdotInv hrhd
  subst hc
  have hphi' : p₁ = p₂ := eq_of_heq hphi
  have hdotMul' : dm₁ = dm₂ := eq_of_heq hdotMul
  have hone' : o₁ = o₂ := eq_of_heq hone
  have hdotInv' : di₁ = di₂ := eq_of_heq hdotInv
  have hrhd' : (fun l a b ↦ rp₁ l a b) = (fun l a b ↦ rp₂ l a b) := eq_of_heq hrhd
  have hrhdPerm : rp₁ = rp₂ :=
    funext fun l ↦ funext fun a ↦ Equiv.ext fun b ↦ congrFun (congrFun (congrFun hrhd' l) a) b
  subst hphi'
  subst hdotMul'
  subst hone'
  subst hdotInv'
  subst hrhdPerm
  rfl

/-- A dynamical post-group is a dynamical pre-group if the fiber groups `(G, ·_λ)` are abelian for
all `λ ∈ Λ` (Definition `d-skew-brace`). -/
def IsPreGroup : Prop := G.toConstDynGroup.IsAbelian

lemma isPreGroup_def : G.IsPreGroup = G.toConstDynGroup.IsAbelian := rfl

@[simp]
lemma isPreGroup_iff :
    G.IsPreGroup ↔ ∀ (l : Λ) (a b : G.carrier), G.dotMul l a b = G.dotMul l b a := Iff.rfl

/-- Lemma 4.4 (`unit-d-post-group1`): `a ▷_λ e_G = e_G` for all `λ ∈ Λ` and `a ∈ G`. -/
@[simp]
theorem rhd_one (l : Λ) (a : G.carrier) : G.rhd l a G.one = G.one :=
  G.toWeakDynPostGroup.rhd_one l a

/-- Lemma 4.4 (`unit-d-post-group2`): `e_G ▷_λ a = a` for all `λ ∈ Λ` and `a ∈ G`. -/
@[simp]
theorem one_rhd (l : Λ) (a : G.carrier) : G.rhd l G.one a = a := by
  have h := G.subAdj_rhd l G.one G.one a
  change G.rhd l (G.dotMul l G.one (G.rhd l G.one G.one)) a =
    G.rhd l G.one (G.rhd (G.phi l G.one) G.one a) at h
  rw [G.rhd_one, G.one_dotMul, G.phi_one] at h
  exact ((G.rhdPerm l G.one).injective h).symm

/-- Compatibility of `▷_λ` with inverses in the underlying constant dynamical group:
`a ▷_λ b^{φ_G(λ, a)} = (a ▷_λ b)^λ`. -/
@[simp]
theorem rhd_dotInv (l : Λ) (a b : G.carrier) :
    G.rhd l a (G.dotInv (G.phi l a) b) = G.dotInv l (G.rhd l a b) :=
  G.toWeakDynPostGroup.rhd_dotInv l a b

end DynPostGroup

/-! ### Homomorphisms of dynamical post-groups and the category `DPG` (Definition 4.5) -/

/-- A homomorphism of dynamical post-groups from `G` to `H` is a morphism of dynamical sets
preserving both `·_λ` and `▷_λ` (Definition 4.5, equation `homo-d-post-group2`). -/
@[ext]
structure DynPostGroupHom {Λ : Type w} (G H : DynPostGroup.{u} Λ) : Type (max u w)
    extends DynSetHom G.toDynSet H.toDynSet where
  /-- Compatibility with `·_λ`: `Ψ_λ(a ·_λ b) = Ψ_λ(a) ·'_λ Ψ_λ(b)`. -/
  map_dotMul : ∀ (l : Λ) (a b : G.carrier),
    toFun l (G.dotMul l a b) = H.dotMul l (toFun l a) (toFun l b)
  /-- Compatibility with `▷_λ`: `Ψ_λ(a ▷_λ b) = Ψ_λ(a) ▷'_λ Ψ_{φ_G(λ, a)}(b)`. -/
  map_rhd : ∀ (l : Λ) (a b : G.carrier),
    toFun l (G.rhd l a b) = H.rhd l (toFun l a) (toFun (G.phi l a) b)

namespace DynPostGroupHom

variable {Λ : Type w} {G H K : DynPostGroup.{u} Λ}

/-- Every homomorphism of dynamical post-groups preserves the unit element. -/
@[simp]
theorem map_one (f : DynPostGroupHom G H) (l : Λ) : f.toFun l G.one = H.one := by
  have h := f.map_dotMul l G.one G.one
  rw [G.one_dotMul] at h
  exact (H.toConstDynGroup.left_cancel ((H.dotMul_one l (f.toFun l G.one)).trans h)).symm

/-- Every homomorphism of dynamical post-groups preserves inverses for `{·_λ}`. -/
@[simp]
theorem map_dotInv (f : DynPostGroupHom G H) (l : Λ) (a : G.carrier) :
    f.toFun l (G.dotInv l a) = H.dotInv l (f.toFun l a) := by
  apply H.toConstDynGroup.left_cancel (l := l) (a := f.toFun l a)
  change H.dotMul l (f.toFun l a) (f.toFun l (G.dotInv l a)) =
    H.dotMul l (f.toFun l a) (H.dotInv l (f.toFun l a))
  rw [← f.map_dotMul, G.dotMul_dotInv, f.map_one, H.dotMul_dotInv]

/-- The identity homomorphism of a dynamical post-group. -/
def id (G : DynPostGroup.{u} Λ) : DynPostGroupHom G G where
  toDynSetHom := DynSetHom.id G.toDynSet
  map_dotMul _ _ _ := rfl
  map_rhd _ _ _ := rfl

@[simp]
lemma id_toFun (G : DynPostGroup.{u} Λ) (l : Λ) (a : G.carrier) :
    (id G).toFun l a = a := rfl

/-- Composition of homomorphisms of dynamical post-groups. -/
def comp (g : DynPostGroupHom H K) (f : DynPostGroupHom G H) : DynPostGroupHom G K where
  toDynSetHom := DynSetHom.comp g.toDynSetHom f.toDynSetHom
  map_dotMul l a b := by
    simp only [DynSetHom.comp_toFun, f.map_dotMul, g.map_dotMul]
  map_rhd l a b := by
    simp only [DynSetHom.comp_toFun, f.map_rhd, g.map_rhd, f.map_phi]

@[simp]
lemma comp_toFun (g : DynPostGroupHom H K) (f : DynPostGroupHom G H) (l : Λ) (a : G.carrier) :
    (comp g f).toFun l a = g.toFun l (f.toFun l a) := rfl

end DynPostGroupHom

/-- The category `DPG` of dynamical post-groups over `Λ` (Definition 4.5). -/
instance instCategoryDynPostGroup (Λ : Type w) : Category.{max u w} (DynPostGroup.{u} Λ) where
  Hom G H := DynPostGroupHom G H
  id G := DynPostGroupHom.id G
  comp f g := DynPostGroupHom.comp g f
  id_comp _ := DynPostGroupHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)
  comp_id _ := DynPostGroupHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)
  assoc _ _ _ := DynPostGroupHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)

@[simp]
lemma dynPostGroup_id_toFun {Λ : Type w} (G : DynPostGroup.{u} Λ) (l : Λ) (a : G.carrier) :
    (𝟙 G : DynPostGroupHom G G).toFun l a = a := rfl

@[simp]
lemma dynPostGroup_comp_toFun {Λ : Type w} {G H K : DynPostGroup.{u} Λ}
    (f : G ⟶ H) (g : H ⟶ K) (l : Λ) (a : G.carrier) :
    (f ≫ g).toFun l a = g.toFun l (f.toFun l a) := rfl

@[ext]
theorem dynPostGroup_hom_ext {Λ : Type w} {G H : DynPostGroup.{u} Λ} {f g : G ⟶ H}
    (h : ∀ (l : Λ) (x : G.carrier),
      (f : DynPostGroupHom G H).toFun l x = (g : DynPostGroupHom G H).toFun l x) :
    f = g :=
  DynPostGroupHom.ext (funext fun l ↦ funext (h l))

/-! ### Sub-adjacent dynamical group and action (Theorem `sub-adj-d-group`, Proposition 4.7) -/

namespace DynPostGroup

variable {Λ : Type w} (G : DynPostGroup.{u} Λ)

/-- Theorem `sub-adj-d-group`: the sub-adjacent dynamical group `G_▷` of a dynamical post-group,
with product `a ∘_λ b = a ·_λ (a ▷_λ b)` (eq. `sub-adj`) and inverse
`ā^λ = (L^{▷_λ}_a)⁻¹(a^λ)`. -/
def subAdjDynGroup : DynGroup.{u} Λ where
  carrier := G.carrier
  phi := G.phi
  mul l a b := G.dotMul l a (G.rhdPerm l a b)
  phi_mul := G.phi_subAdj
  mul_assoc l a b c := by
    rw [G.rhd_dotMul, G.dotMul_assoc, ← G.subAdj_rhd]
  one := G.one
  one_mul l a := by
    change G.dotMul l G.one (G.rhd l G.one a) = a
    rw [G.one_rhd, G.one_dotMul]
  mul_one l a := by
    change G.dotMul l a (G.rhd l a G.one) = a
    rw [G.rhd_one, G.dotMul_one]
  phi_one := G.phi_one
  inv l a := (G.rhdPerm l a).symm (G.dotInv l a)
  mul_inv l a := by
    rw [Equiv.apply_symm_apply, G.dotMul_dotInv]
  inv_mul l a := by
    set a' := (G.rhdPerm l a).symm (G.dotInv l a)
    have ha' : G.rhdPerm l a a' = G.dotInv l a :=
      Equiv.apply_symm_apply (G.rhdPerm l a) (G.dotInv l a)
    apply (G.rhdPerm l a).injective
    rw [G.rhd_dotMul, ← G.subAdj_rhd, ha', G.dotMul_dotInv]
    change G.dotMul l (G.dotInv l a) (G.rhd l G.one a) = G.rhd l a G.one
    rw [G.one_rhd, G.dotInv_dotMul, G.rhd_one]

@[simp]
lemma subAdjDynGroup_phi (l : Λ) (a : G.carrier) : G.subAdjDynGroup.phi l a = G.phi l a := rfl

@[simp]
lemma subAdjDynGroup_mul (l : Λ) (a b : G.carrier) :
    G.subAdjDynGroup.mul l a b = G.dotMul l a (G.rhd l a b) := rfl

@[simp]
lemma subAdjDynGroup_one : G.subAdjDynGroup.one = G.one := rfl

@[simp]
lemma subAdjDynGroup_inv (l : Λ) (a : G.carrier) :
    G.subAdjDynGroup.inv l a = (G.rhdPerm l a).symm (G.dotInv l a) := rfl

/-- Second part of Theorem `sub-adj-d-group`: the left multiplication `L^{▷_λ} : G → Perm(G)` is an
action of the sub-adjacent dynamical group `G_▷` on the constant dynamical group `(G, Λ, {·_λ})`.
-/
def subAdjAction : DynGroupAction G.subAdjDynGroup G.toConstDynGroup where
  act := G.rhdPerm
  act_mul := G.rhd_dotMul
  mul_act := G.subAdj_rhd

@[simp]
lemma subAdjAction_act (l : Λ) (a : G.carrier) : G.subAdjAction.act l a = G.rhdPerm l a := rfl

/-- The inverse permutation `(L^{▷_λ}_a)⁻¹` equals `L^{▷_{φ_G(λ, a)}}_{ā^λ}`. -/
theorem rhdPerm_symm_eq (l : Λ) (a b : G.carrier) :
    (G.rhdPerm l a).symm b = G.rhd (G.phi l a) (G.subAdjDynGroup.inv l a) b :=
  G.subAdjAction.act_symm_eq l a b

end DynPostGroup

/-- Proposition `homo-sub-d-group`: every homomorphism of dynamical post-groups is a homomorphism
of their sub-adjacent dynamical groups. -/
def DynPostGroupHom.toSubAdjHom {Λ : Type w} {G H : DynPostGroup.{u} Λ}
    (f : DynPostGroupHom G H) : DynGroupHom G.subAdjDynGroup H.subAdjDynGroup where
  toDynSetHom := f.toDynSetHom
  map_mul := fun l (a b : G.carrier) ↦ by
    change f.toFun l (G.dotMul l a (G.rhd l a b)) =
      H.dotMul l (f.toFun l a) (H.rhd l (f.toFun l a) (f.toFun (G.phi l a) b))
    rw [f.map_dotMul, f.map_rhd]

@[simp]
lemma DynPostGroupHom.toSubAdjHom_toFun {Λ : Type w} {G H : DynPostGroup.{u} Λ}
    (f : DynPostGroupHom G H) (l : Λ) (a : G.carrier) :
    f.toSubAdjHom.toFun l a = f.toFun l a := rfl

namespace WeakDynPostGroup

variable {Λ : Type w} (G : WeakDynPostGroup.{u} Λ)

/-- Remark after Proposition `homo-sub-d-group`: the sub-adjacent dynamical semigroup of a weak
dynamical post-group, with product `a ∘_λ b = a ·_λ (a ▷_λ b)`. -/
def subAdjDynSemigroup : DynSemigroup.{u} Λ where
  carrier := G.carrier
  phi := G.phi
  mul l a b := G.dotMul l a (G.rhd l a b)
  phi_mul := G.phi_subAdj
  mul_assoc l a b c := by
    rw [G.rhd_dotMul, G.dotMul_assoc, ← G.subAdj_rhd]

@[simp]
lemma subAdjDynSemigroup_phi (l : Λ) (a : G.carrier) :
    G.subAdjDynSemigroup.phi l a = G.phi l a := rfl

@[simp]
lemma subAdjDynSemigroup_mul (l : Λ) (a b : G.carrier) :
    G.subAdjDynSemigroup.mul l a b = G.dotMul l a (G.rhd l a b) := rfl

/-- Remark after Proposition `homo-sub-d-group`: the left multiplication `L^{▷_λ}` is an action of
the sub-adjacent dynamical semigroup on the underlying constant dynamical group. -/
def subAdjSemigroupAction : DynSemigroupAction G.subAdjDynSemigroup G.toConstDynGroup where
  act := G.rhd
  act_mul := G.rhd_dotMul
  mul_act := G.subAdj_rhd

@[simp]
lemma subAdjSemigroupAction_act (l : Λ) (a b : G.carrier) :
    G.subAdjSemigroupAction.act l a b = G.rhd l a b := rfl

end WeakDynPostGroup

/-! ### Relationship with relative Rota-Baxter operators (Propositions 4.9 and 4.10) -/

namespace RelRotaBaxterOp

variable {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H}

/-- Proposition `rRBO-d-post-group`: a relative Rota-Baxter operator `B : H → G` with respect to
an action `Φ` induces a dynamical post-group structure on `H` with `φ_B(λ, x) = φ_G(λ, B(x))` and
`x ▷^B_λ y = Φ_λ(B(x))(y)`. -/
def toDynPostGroup [Nonempty Λ] (R : RelRotaBaxterOp Φ) : DynPostGroup.{u} Λ where
  carrier := H.carrier
  phi l x := G.phi l (R.toFun x)
  dotMul := H.mul
  dotMul_assoc := H.mul_assoc
  one := H.one
  one_dotMul := H.one_mul
  dotMul_one := H.mul_one
  dotInv := H.inv
  dotMul_dotInv := H.mul_inv
  dotInv_dotMul := H.inv_mul
  rhdPerm l x := Φ.act l (R.toFun x)
  phi_one l := by
    rw [R.map_one, G.phi_one]
  phi_subAdj l x y := by
    rw [← R.isRBO l x y, G.phi_mul]
  rhd_dotMul l x y z := Φ.act_mul l (R.toFun x) y z
  subAdj_rhd l x y z := by
    rw [← R.isRBO l x y, Φ.mul_act]

@[simp]
lemma toDynPostGroup_phi [Nonempty Λ] (R : RelRotaBaxterOp Φ) (l : Λ) (x : H.carrier) :
    R.toDynPostGroup.phi l x = G.phi l (R.toFun x) := rfl

@[simp]
lemma toDynPostGroup_dotMul [Nonempty Λ] (R : RelRotaBaxterOp Φ) (l : Λ) (x y : H.carrier) :
    R.toDynPostGroup.dotMul l x y = H.mul l x y := rfl

@[simp]
lemma toDynPostGroup_one [Nonempty Λ] (R : RelRotaBaxterOp Φ) :
    R.toDynPostGroup.one = H.one := rfl

@[simp]
lemma toDynPostGroup_dotInv [Nonempty Λ] (R : RelRotaBaxterOp Φ) (l : Λ) (x : H.carrier) :
    R.toDynPostGroup.dotInv l x = H.inv l x := rfl

@[simp]
lemma toDynPostGroup_rhdPerm [Nonempty Λ] (R : RelRotaBaxterOp Φ) (l : Λ) (x : H.carrier) :
    R.toDynPostGroup.rhdPerm l x = Φ.act l (R.toFun x) := rfl

/-- Second part of Proposition `rRBO-d-post-group`: the sub-adjacent dynamical group of the
dynamical post-group induced by a relative Rota-Baxter operator `R` coincides with its descendant
dynamical group `descendantDynGroup R`. -/
theorem subAdj_toDynPostGroup_eq_descendant [Nonempty Λ] (R : RelRotaBaxterOp Φ) :
    R.toDynPostGroup.subAdjDynGroup = descendantDynGroup R := by
  refine DynGroup.ext rfl HEq.rfl HEq.rfl HEq.rfl ?_
  refine heq_of_eq (funext fun l ↦ funext fun x ↦ ?_)
  exact Φ.act_symm_eq l (R.toFun x) (H.inv l x)

end RelRotaBaxterOp

/-- Proposition `Id-rRBO`: the identity map `id : G → G` is a relative Rota-Baxter operator on the
sub-adjacent dynamical group `G_▷` with respect to the action `L^{▷_λ}`. -/
def DynPostGroup.idRelRotaBaxterOp {Λ : Type w} (G : DynPostGroup.{u} Λ) :
    RelRotaBaxterOp G.subAdjAction where
  toFun := id
  isRBO _ _ _ := rfl

@[simp]
lemma DynPostGroup.idRelRotaBaxterOp_toFun {Λ : Type w} (G : DynPostGroup.{u} Λ) (a : G.carrier) :
    G.idRelRotaBaxterOp.toFun a = a := rfl

/-! ### From dynamical post-groups to braided dynamical groups and DYBE solutions -/

namespace DynPostGroup

variable {Λ : Type w} (G : DynPostGroup.{u} Λ)

/-- The right action
`a ↼^{φ_G(λ, a)} b = (a ▷_λ b)⁻^λ ∘_{φ_G(λ, a ▷_λ b)} (a ∘_λ b)`
associated to a dynamical post-group in Theorem `DPG-BDG`. -/
def braidedActR (l : Λ) (a b : G.carrier) : G.carrier :=
  G.subAdjDynGroup.mul (G.phi l (G.rhd l a b))
    (G.subAdjDynGroup.inv l (G.rhd l a b))
    (G.subAdjDynGroup.mul l a b)

@[simp]
lemma braidedActR_apply (l : Λ) (a b : G.carrier) :
    G.braidedActR l a b =
      G.subAdjDynGroup.mul (G.phi l (G.rhd l a b))
        (G.subAdjDynGroup.inv l (G.rhd l a b))
        (G.subAdjDynGroup.mul l a b) := rfl

/-- The double structure map of `(G_▷, G_▷)` equals `pullbackPhi` for `id : G → G`. -/
theorem doublePhi_subAdj_eq_pullbackPhi :
    doublePhi G.subAdjDynGroup G.subAdjDynGroup =
      pullbackPhi G.subAdjDynGroup G.toConstDynGroup id := by
  funext l p
  exact (G.subAdjDynGroup.phi_mul l p.1 p.2).symm

/-- The double multiplication of `(G_▷, G_▷, G.rhd, G.braidedActR)` equals `pullbackMul` for
`id : G → G`. -/
theorem doubleMul_subAdj_eq_pullbackMul :
    doubleMul G.subAdjDynGroup G.subAdjDynGroup G.rhd G.braidedActR =
      pullbackMul G.subAdjAction id := by
  have hpt : ∀ (l : Λ) (x y a b : G.subAdjDynGroup.carrier),
      doubleMul G.subAdjDynGroup G.subAdjDynGroup G.rhd G.braidedActR l (x, a) (y, b) =
        pullbackMul G.subAdjAction id l (x, a) (y, b) := by
    intro l x y a b
    set l₁ := G.subAdjDynGroup.phi l x
    set y' : G.subAdjDynGroup.carrier := G.rhd l₁ a y
    set z : G.subAdjDynGroup.carrier :=
      G.dotMul l x (G.rhd l (G.subAdjDynGroup.mul l x a) y)
    have hz : G.subAdjDynGroup.mul l x y' = z := by
      exact congrArg (G.dotMul l x) (G.subAdj_rhd l x a y).symm
    change
      (G.subAdjDynGroup.mul l x y',
        G.subAdjDynGroup.mul (G.subAdjDynGroup.phi l (G.subAdjDynGroup.mul l x y'))
          (G.subAdjDynGroup.mul (G.subAdjDynGroup.phi l₁ y') (G.subAdjDynGroup.inv l₁ y')
            (G.subAdjDynGroup.mul l₁ a y)) b) =
      (z, G.subAdjDynGroup.mul (G.subAdjDynGroup.phi l z) (G.subAdjDynGroup.inv l z)
        (G.subAdjDynGroup.mul l (G.subAdjDynGroup.mul l x a)
          (G.subAdjDynGroup.mul (G.subAdjDynGroup.phi l (G.subAdjDynGroup.mul l x a)) y b)))
    apply Prod.ext
    · exact hz
    · apply G.subAdjDynGroup.left_cancel (l := l) (a := z)
      dsimp only
      rw [hz, G.subAdjDynGroup.mul_inv_cancel_left, G.subAdjDynGroup.mul_assoc, ← hz,
        ← G.subAdjDynGroup.mul_assoc l x y', G.subAdjDynGroup.mul_inv_cancel_left,
        G.subAdjDynGroup.mul_assoc, G.subAdjDynGroup.mul_assoc]
  funext l p q
  exact hpt l p.1 q.1 p.2 q.2

/-- `(G_▷, G_▷, G.rhd, G.braidedActR)` is a matched pair of dynamical groups (constructed via the
pullback dynamical group of `id : G → G`, without assuming `Nonempty Λ`). -/
theorem isMatchedPair_subAdj :
    IsMatchedPairDynGroup G.subAdjDynGroup G.subAdjDynGroup G.rhd G.braidedActR := by
  apply (isMatchedPairDynGroup_iff_double_isDynGroupOps G.subAdjDynGroup G.subAdjDynGroup
    G.rhd G.braidedActR).mpr
  have h : IsDynGroupOps (pullbackPhi G.subAdjDynGroup G.toConstDynGroup id)
      (pullbackMul G.subAdjAction id) (G.one, G.one) :=
    (pullbackDynGroup G.subAdjAction id rfl).isDynGroupOps
  rw [G.doublePhi_subAdj_eq_pullbackPhi, G.doubleMul_subAdj_eq_pullbackMul]
  exact h

/-- Theorem `DPG-BDG`: the braided dynamical group `(G_▷, R_G)` associated to a dynamical
post-group `G`. -/
def toBraidedDynGroup : BraidedDynGroup.{u} Λ where
  toDynGroup := G.subAdjDynGroup
  actL := G.rhd
  actR := G.braidedActR
  isMatchedPair := G.isMatchedPair_subAdj
  braided_compat l a b := G.subAdjDynGroup.mul_inv_cancel_left l (G.rhd l a b)
    (G.subAdjDynGroup.mul l a b)

@[simp]
lemma toBraidedDynGroup_toDynGroup : G.toBraidedDynGroup.toDynGroup = G.subAdjDynGroup := rfl

@[simp]
lemma toBraidedDynGroup_actL (l : Λ) (a b : G.carrier) :
    G.toBraidedDynGroup.actL l a b = G.rhd l a b := rfl

@[simp]
lemma toBraidedDynGroup_actR (l : Λ) (a b : G.carrier) :
    G.toBraidedDynGroup.actR l a b = G.braidedActR l a b := rfl

/-- The braiding map `R_G(λ, a, b) = (a ▷_λ b, (a ▷_λ b)⁻^λ ∘_{φ_G(λ, a ▷_λ b)} (a ∘_λ b))`
of a dynamical post-group (Theorem `DPG-BDG`, eq. `RG`). -/
def RG : Λ → G.carrier × G.carrier → G.carrier × G.carrier :=
  G.toBraidedDynGroup.sigma

@[simp]
lemma RG_apply (l : Λ) (a b : G.carrier) :
    G.RG l (a, b) =
      (G.rhd l a b,
        G.subAdjDynGroup.mul (G.phi l (G.rhd l a b))
          (G.subAdjDynGroup.inv l (G.rhd l a b))
          (G.subAdjDynGroup.mul l a b)) := rfl

/-- Corollary 4.12 (sharp form): for every dynamical post-group `G`, `R_G` is a left
non-degenerate isomorphism solution of the dynamical Yang-Baxter equation on `(G, Λ, φ_G)`. -/
theorem isLeftNondegenerateDYBE_RG : IsLeftNondegenerateDYBE G.toDynSet G.RG :=
  G.toBraidedDynGroup.isLeftNondegenerateDYBE

/-- Corollary 4.12 (constant case): when `(G, Λ, φ_G)` is constant, `R_G` is a fully
non-degenerate isomorphism solution of the dynamical Yang-Baxter equation. -/
theorem isNondegenerateDYBE_RG_of_isConstant (hconst : G.toDynSet.IsConstant) :
    IsNondegenerateDYBE G.toDynSet G.RG :=
  G.toBraidedDynGroup.isNondegenerateDYBE_of_isConstant hconst

end DynPostGroup

/-- Second part of Theorem `DPG-BDG`: every homomorphism of dynamical post-groups induces a
homomorphism between their associated braided dynamical groups. -/
def DynPostGroupHom.toBraidedDynGroupHom {Λ : Type w} {G H : DynPostGroup.{u} Λ}
    (f : DynPostGroupHom G H) :
    BraidedDynGroupHom G.toBraidedDynGroup H.toBraidedDynGroup where
  toDynGroupHom := f.toSubAdjHom
  map_actL := f.map_rhd
  map_actR := fun l (a b : G.carrier) ↦ by
    let g := f.toSubAdjHom
    set c : G.subAdjDynGroup.carrier := G.rhd l a b
    set d : G.subAdjDynGroup.carrier := G.subAdjDynGroup.mul l a b
    have h1 := g.map_mul (G.subAdjDynGroup.phi l c) (G.subAdjDynGroup.inv l c) d
    have h2 : g.toFun (G.subAdjDynGroup.phi l c) (G.subAdjDynGroup.inv l c) =
        H.subAdjDynGroup.inv l (g.toFun l c) := g.map_inv l c
    have h3 : G.subAdjDynGroup.phi (G.subAdjDynGroup.phi l c) (G.subAdjDynGroup.inv l c) = l :=
      G.subAdjDynGroup.phi_inv l c
    have h4 : g.toFun l d =
        H.subAdjDynGroup.mul l (f.toFun l a) (f.toFun (G.phi l a) b) := g.map_mul l a b
    refine h1.trans ?_
    rw [h2, h3, h4]
    change H.subAdjDynGroup.mul (G.phi l (G.rhd l a b))
        (H.subAdjDynGroup.inv l (f.toFun l (G.rhd l a b)))
        (H.subAdjDynGroup.mul l (f.toFun l a) (f.toFun (G.phi l a) b)) =
      H.subAdjDynGroup.mul (H.phi l (H.rhd l (f.toFun l a) (f.toFun (G.phi l a) b)))
        (H.subAdjDynGroup.inv l (H.rhd l (f.toFun l a) (f.toFun (G.phi l a) b)))
        (H.subAdjDynGroup.mul l (f.toFun l a) (f.toFun (G.phi l a) b))
    rw [← f.map_phi, f.map_rhd]

@[simp]
lemma DynPostGroupHom.toBraidedDynGroupHom_toFun {Λ : Type w} {G H : DynPostGroup.{u} Λ}
    (f : DynPostGroupHom G H) (l : Λ) (a : G.carrier) :
    f.toBraidedDynGroupHom.toFun l a = f.toFun l a := rfl

namespace RelRotaBaxterOp

variable {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H}

/-- Corollary 4.13 (`rRBO-solution`): the dynamical Yang-Baxter map `R_B` on `H` associated to a
relative Rota-Baxter operator `B : H → G`. -/
def RB [Nonempty Λ] (R : RelRotaBaxterOp Φ) :
    Λ → H.carrier × H.carrier → H.carrier × H.carrier :=
  R.toDynPostGroup.RG

/-- Explicit formula for `R_B` in terms of the descendant dynamical group `descendantDynGroup R`
(eq. `rRBO-solution`). -/
@[simp]
theorem RB_apply [Nonempty Λ] (R : RelRotaBaxterOp Φ) (l : Λ) (x y : H.carrier) :
    R.RB l (x, y) =
      (Φ.act l (R.toFun x) y,
        (descendantDynGroup R).mul ((descendantDynGroup R).phi l (Φ.act l (R.toFun x) y))
          ((descendantDynGroup R).inv l (Φ.act l (R.toFun x) y))
          ((descendantDynGroup R).mul l x y)) := by
  change (Φ.act l (R.toFun x) y,
      H.mul (G.phi l (R.toFun (Φ.act l (R.toFun x) y)))
        ((Φ.act l (R.toFun (Φ.act l (R.toFun x) y))).symm (H.inv l (Φ.act l (R.toFun x) y)))
        (Φ.act (G.phi l (R.toFun (Φ.act l (R.toFun x) y)))
          (R.toFun ((Φ.act l (R.toFun (Φ.act l (R.toFun x) y))).symm
            (H.inv l (Φ.act l (R.toFun x) y))))
          (H.mul l x (Φ.act l (R.toFun x) y)))) =
    (Φ.act l (R.toFun x) y,
      H.mul (G.phi l (R.toFun (Φ.act l (R.toFun x) y)))
        (Φ.act (G.phi l (R.toFun (Φ.act l (R.toFun x) y)))
          (G.inv l (R.toFun (Φ.act l (R.toFun x) y))) (H.inv l (Φ.act l (R.toFun x) y)))
        (Φ.act (G.phi l (R.toFun (Φ.act l (R.toFun x) y)))
          (R.toFun (Φ.act (G.phi l (R.toFun (Φ.act l (R.toFun x) y)))
            (G.inv l (R.toFun (Φ.act l (R.toFun x) y))) (H.inv l (Φ.act l (R.toFun x) y))))
          (H.mul l x (Φ.act l (R.toFun x) y))))
  rw [Φ.act_symm_eq]

/-- Corollary 4.13 (`rRBO-solution`, sharp form): `R_B` is a left non-degenerate isomorphism
solution of the dynamical Yang-Baxter equation on the descendant dynamical group `H_B`. -/
theorem isLeftNondegenerateDYBE_RB [Nonempty Λ] (R : RelRotaBaxterOp Φ) :
    IsLeftNondegenerateDYBE (descendantDynGroup R).toDynSet R.RB :=
  R.toDynPostGroup.isLeftNondegenerateDYBE_RG

/-- Corollary 4.13 (`rRBO-solution`, constant case): when `G` is a constant dynamical group, `R_B`
is a fully non-degenerate isomorphism solution of the dynamical Yang-Baxter equation on `H_B`. -/
theorem isNondegenerateDYBE_RB_of_isConstant [Nonempty Λ] (R : RelRotaBaxterOp Φ)
    (hconst : G.IsConstant) :
    IsNondegenerateDYBE (descendantDynGroup R).toDynSet R.RB :=
  R.toDynPostGroup.isNondegenerateDYBE_RG_of_isConstant (fun l x ↦ hconst l (R.toFun x))

end RelRotaBaxterOp

/-! ### From braided dynamical groups to dynamical post-groups (Proposition `BDG-DPG`) -/

namespace BraidedDynGroup

variable {Λ : Type w} (B : BraidedDynGroup.{u} Λ)

/-- The constant dynamical group multiplication `a ·_λ b = a ∘_λ (ā^λ ⇀^{φ_G(λ, a)} b)` induced by
a braided dynamical group (Proposition `BDG-DPG`). -/
def postDotMul (l : Λ) (a b : B.carrier) : B.carrier :=
  B.mul l a (B.actL (B.phi l a) (B.inv l a) b)

/-- The inverse map `a^λ = a ⇀^λ ā^λ` for `postDotMul` in Proposition `BDG-DPG`. -/
def postDotInv (l : Λ) (a : B.carrier) : B.carrier :=
  B.actL l a (B.inv l a)

/-- The permutation `L^{▷_λ}_a = (a ⇀^λ -)` with inverse `(ā^λ ⇀^{φ_G(λ, a)} -)` induced by a
braided dynamical group (Proposition `BDG-DPG`). -/
def postRhdPerm (l : Λ) (a : B.carrier) : Equiv.Perm B.carrier where
  toFun := B.actL l a
  invFun := B.actL (B.phi l a) (B.inv l a)
  left_inv := B.isMatchedPair.actL_inv_actL l a
  right_inv := B.isMatchedPair.actL_actL_inv l a

@[simp]
lemma postRhdPerm_apply (l : Λ) (a b : B.carrier) :
    B.postRhdPerm l a b = B.actL l a b := rfl

@[simp]
lemma postRhdPerm_symm_apply (l : Λ) (a b : B.carrier) :
    (B.postRhdPerm l a).symm b = B.actL (B.phi l a) (B.inv l a) b := rfl

/-- Key identity relating `actR` and dynamical inverses in a braided dynamical group:
`(a ↼^{φ(λ, a)} b) ∘_{φ(λ, a ⇀^λ b)} b̄^{φ(λ, a)} = (a ⇀^λ b)⁻^λ ∘_{φ(λ, a ⇀^λ b)} a`. -/
theorem actR_mul_inv (l : Λ) (a b : B.carrier) :
    B.mul (B.phi l (B.actL l a b)) (B.actR l a b) (B.inv (B.phi l a) b) =
      B.mul (B.phi l (B.actL l a b)) (B.inv l (B.actL l a b)) a := by
  apply B.left_cancel (l := l) (a := B.actL l a b)
  rw [B.mul_assoc, B.braided_compat, ← B.mul_assoc, B.mul_inv, B.mul_one, B.mul_inv_cancel_left]

/-- First post-group compatibility condition (`d-post-group1`) for a braided dynamical group:
`a ⇀^λ (b ·_{φ(λ, a)} c) = (a ⇀^λ b) ·_λ (a ⇀^λ c)`. -/
theorem actL_postDotMul (l : Λ) (a b c : B.carrier) :
    B.actL l a (B.postDotMul (B.phi l a) b c) =
      B.postDotMul l (B.actL l a b) (B.actL l a c) := by
  unfold postDotMul
  rw [B.isMatchedPair.actL_mul, ← B.isMatchedPair.map_phi l a b, ← B.isMatchedPair.mul_actL,
    B.actR_mul_inv, B.isMatchedPair.mul_actL, B.phi_inv]

/-- Associativity of `postDotMul` for each fixed `λ ∈ Λ`. -/
theorem postDotMul_assoc (l : Λ) (a b c : B.carrier) :
    B.postDotMul l a (B.postDotMul l b c) = B.postDotMul l (B.postDotMul l a b) c := by
  have hact := B.actL_postDotMul (B.phi l a) (B.inv l a) b c
  rw [B.phi_inv] at hact
  set b' := B.actL (B.phi l a) (B.inv l a) b
  have hphi : B.phi l (B.mul l a b') = B.phi (B.phi l a) b' := B.phi_mul l a b'
  have hinv_rev :
      B.mul (B.phi (B.phi l a) b') (B.inv (B.phi l a) b') (B.inv l a) =
        B.inv l (B.mul l a b') := by
    have h := B.inv_mul_rev l a b'
    rw [hphi] at h
    exact h.symm
  calc
    B.postDotMul l a (B.postDotMul l b c)
      = B.mul l a (B.actL (B.phi l a) (B.inv l a) (B.postDotMul l b c)) := rfl
    _ = B.mul l a (B.postDotMul (B.phi l a) b' (B.actL (B.phi l a) (B.inv l a) c)) := by
        rw [hact]
    _ = B.mul l a (B.mul (B.phi l a) b'
          (B.actL (B.phi (B.phi l a) b') (B.inv (B.phi l a) b')
            (B.actL (B.phi l a) (B.inv l a) c))) := rfl
    _ = B.mul l (B.mul l a b')
          (B.actL (B.phi (B.phi l a) b') (B.inv (B.phi l a) b')
            (B.actL (B.phi (B.phi (B.phi l a) b') (B.inv (B.phi l a) b')) (B.inv l a) c)) := by
        rw [B.mul_assoc, B.phi_inv]
    _ = B.mul l (B.mul l a b')
          (B.actL (B.phi (B.phi l a) b')
            (B.mul (B.phi (B.phi l a) b') (B.inv (B.phi l a) b') (B.inv l a)) c) := by
        rw [← B.isMatchedPair.mul_actL]
    _ = B.mul l (B.mul l a b')
          (B.actL (B.phi l (B.mul l a b')) (B.inv l (B.mul l a b')) c) := by
        rw [hinv_rev, ← hphi]
    _ = B.postDotMul l (B.postDotMul l a b) c := rfl

/-- Left unit law for `postDotMul`. -/
theorem one_postDotMul (l : Λ) (a : B.carrier) : B.postDotMul l B.one a = a := by
  simp [postDotMul, B.isMatchedPair.one_actL]

/-- Right unit law for `postDotMul`. -/
theorem postDotMul_one (l : Λ) (a : B.carrier) : B.postDotMul l a B.one = a := by
  simp [postDotMul, B.isMatchedPair.actL_one]

/-- Right inverse law for `postDotMul`. -/
theorem postDotMul_postDotInv (l : Λ) (a : B.carrier) :
    B.postDotMul l a (B.postDotInv l a) = B.one := by
  rw [postDotMul, postDotInv, B.isMatchedPair.actL_inv_actL, B.mul_inv]

/-- Left inverse law for `postDotMul`. -/
theorem postDotInv_postDotMul (l : Λ) (a : B.carrier) :
    B.postDotMul l (B.postDotInv l a) a = B.one := by
  set b := B.postDotInv l a
  set c := B.postDotInv l b
  calc
    B.postDotMul l b a = B.postDotMul l (B.postDotMul l b a) B.one :=
      (B.postDotMul_one l _).symm
    _ = B.postDotMul l (B.postDotMul l b a) (B.postDotMul l b c) := by
      rw [B.postDotMul_postDotInv l b]
    _ = B.postDotMul l b (B.postDotMul l (B.postDotMul l a b) c) := by
      rw [← B.postDotMul_assoc, B.postDotMul_assoc l a b c]
    _ = B.postDotMul l b c := by
      rw [B.postDotMul_postDotInv l a, B.one_postDotMul]
    _ = B.one := B.postDotMul_postDotInv l b

/-- Recovering the original dynamical product `∘_λ` from `postDotMul` and `actL`:
`a ·_λ (a ⇀^λ b) = a ∘_λ b`. -/
theorem postDotMul_actL (l : Λ) (a b : B.carrier) :
    B.postDotMul l a (B.actL l a b) = B.mul l a b := by
  rw [postDotMul, B.isMatchedPair.actL_inv_actL]

/-- Proposition `BDG-DPG`: the dynamical post-group associated to a braided dynamical group `B`. -/
def toDynPostGroup : DynPostGroup.{u} Λ where
  toDynSet := B.toDynSet
  dotMul := B.postDotMul
  dotMul_assoc := B.postDotMul_assoc
  one := B.one
  one_dotMul := B.one_postDotMul
  dotMul_one := B.postDotMul_one
  dotInv := B.postDotInv
  dotMul_dotInv := B.postDotMul_postDotInv
  dotInv_dotMul := B.postDotInv_postDotMul
  rhdPerm := B.postRhdPerm
  phi_one := B.phi_one
  phi_subAdj l a b := by
    change B.phi l (B.postDotMul l a (B.actL l a b)) = B.phi (B.phi l a) b
    rw [B.postDotMul_actL, B.phi_mul]
  rhd_dotMul := B.actL_postDotMul
  subAdj_rhd l a b c := by
    change B.actL l (B.postDotMul l a (B.actL l a b)) c = B.actL l a (B.actL (B.phi l a) b c)
    rw [B.postDotMul_actL, B.isMatchedPair.mul_actL]

@[simp]
lemma toDynPostGroup_phi (l : Λ) (a : B.carrier) : B.toDynPostGroup.phi l a = B.phi l a := rfl

@[simp]
lemma toDynPostGroup_dotMul (l : Λ) (a b : B.carrier) :
    B.toDynPostGroup.dotMul l a b = B.postDotMul l a b := rfl

@[simp]
lemma toDynPostGroup_one : B.toDynPostGroup.one = B.one := rfl

@[simp]
lemma toDynPostGroup_dotInv (l : Λ) (a : B.carrier) :
    B.toDynPostGroup.dotInv l a = B.postDotInv l a := rfl

@[simp]
lemma toDynPostGroup_rhdPerm (l : Λ) (a : B.carrier) :
    B.toDynPostGroup.rhdPerm l a = B.postRhdPerm l a := rfl

end BraidedDynGroup

/-- Second part of Proposition `BDG-DPG`: every homomorphism of braided dynamical groups induces a
homomorphism between the associated dynamical post-groups. -/
def BraidedDynGroupHom.toDynPostGroupHom {Λ : Type w} {B C : BraidedDynGroup.{u} Λ}
    (f : BraidedDynGroupHom B C) :
    DynPostGroupHom B.toDynPostGroup C.toDynPostGroup where
  toDynSetHom := f.toDynSetHom
  map_dotMul := fun l (a b : B.carrier) ↦ by
    change f.toFun l (B.mul l a (B.actL (B.phi l a) (B.inv l a) b)) =
      C.mul l (f.toFun l a) (C.actL (C.phi l (f.toFun l a)) (C.inv l (f.toFun l a)) (f.toFun l b))
    rw [f.map_mul, f.map_actL, B.phi_inv, f.map_inv, f.map_phi]
  map_rhd := f.map_actL

@[simp]
lemma BraidedDynGroupHom.toDynPostGroupHom_toFun {Λ : Type w} {B C : BraidedDynGroup.{u} Λ}
    (f : BraidedDynGroupHom B C) (l : Λ) (a : B.carrier) :
    f.toDynPostGroupHom.toFun l a = f.toFun l a := rfl

/-! ### Isomorphism of categories `DPG ≅ BDG` (Theorem 4.15) -/

/-- Theorem 4.15: the functor `Y : DPG ⥤ BDG` sending a dynamical post-group to its associated
braided dynamical group (Theorem `DPG-BDG`). -/
def functorY (Λ : Type w) : DynPostGroup.{u} Λ ⥤ BraidedDynGroup.{u} Λ where
  obj G := G.toBraidedDynGroup
  map f := f.toBraidedDynGroupHom
  map_id _ := by ext l x; rfl
  map_comp _ _ := by ext l x; rfl

/-- Theorem 4.15: the functor `P : BDG ⥤ DPG` sending a braided dynamical group to its associated
dynamical post-group (Proposition `BDG-DPG`). -/
def functorP (Λ : Type w) : BraidedDynGroup.{u} Λ ⥤ DynPostGroup.{u} Λ where
  obj B := B.toDynPostGroup
  map f := f.toDynPostGroupHom
  map_id _ := by ext l x; rfl
  map_comp _ _ := by ext l x; rfl

/-- Strict object round-trip `P(Y(G)) = G` for every dynamical post-group `G`. -/
theorem toDynPostGroup_toBraidedDynGroup {Λ : Type w} (G : DynPostGroup.{u} Λ) :
    G.toBraidedDynGroup.toDynPostGroup = G := by
  refine DynPostGroup.ext_fields rfl HEq.rfl ?_ HEq.rfl ?_ HEq.rfl
  · refine heq_of_eq (funext fun l ↦ funext fun (a : G.carrier) ↦ funext fun (b : G.carrier) ↦ ?_)
    change G.dotMul l a (G.rhdPerm l a (G.rhdPerm (G.phi l a)
        ((G.rhdPerm l a).symm (G.dotInv l a)) b)) = G.dotMul l a b
    rw [← G.subAdj_rhd, Equiv.apply_symm_apply, G.dotMul_dotInv]
    change G.dotMul l a (G.rhd l G.one b) = G.dotMul l a b
    rw [G.one_rhd]
  · refine heq_of_eq (funext fun l ↦ funext fun (a : G.carrier) ↦ ?_)
    change G.rhdPerm l a ((G.rhdPerm l a).symm (G.dotInv l a)) = G.dotInv l a
    exact Equiv.apply_symm_apply (G.rhdPerm l a) (G.dotInv l a)

/-- Strict object round-trip `Y(P(B)) = B` for every braided dynamical group `B`. -/
theorem toBraidedDynGroup_toDynPostGroup {Λ : Type w} (B : BraidedDynGroup.{u} Λ) :
    B.toDynPostGroup.toBraidedDynGroup = B := by
  have hmul : B.toDynPostGroup.subAdjDynGroup.mul = B.mul := by
    funext l (a : B.carrier) (b : B.carrier)
    exact B.postDotMul_actL l a b
  have hinv : B.toDynPostGroup.subAdjDynGroup.inv = B.inv := by
    funext l (a : B.carrier)
    change B.actL (B.phi l a) (B.inv l a) (B.actL l a (B.inv l a)) = B.inv l a
    exact B.isMatchedPair.actL_inv_actL l a (B.inv l a)
  have hactR : B.toDynPostGroup.braidedActR = B.actR := by
    funext l (a : B.carrier) (b : B.carrier)
    change B.toDynPostGroup.subAdjDynGroup.mul (B.phi l (B.actL l a b))
        (B.toDynPostGroup.subAdjDynGroup.inv l (B.actL l a b))
        (B.toDynPostGroup.subAdjDynGroup.mul l a b) = B.actR l a b
    rw [hmul, hinv, ← B.actR_eq]
  exact BraidedDynGroup.ext rfl HEq.rfl (heq_of_eq hmul) HEq.rfl (heq_of_eq hinv)
    HEq.rfl (heq_of_eq hactR)

/-- Helper transferring equality of `DynPostGroupHom` maps along object equalities via `eqToHom`. -/
theorem dynPostGroupHom_comp_eqToHom {Λ : Type w} {G₁ G₂ H₁ H₂ : DynPostGroup.{u} Λ}
    (hG : G₁ = G₂) (hH : H₁ = H₂) (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂)
    (hf : HEq (f₁ : DynPostGroupHom G₁ H₁).toFun (f₂ : DynPostGroupHom G₂ H₂).toFun) :
    f₁ ≫ eqToHom hH = eqToHom hG ≫ f₂ := by
  subst hG
  subst hH
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact DynPostGroupHom.ext (eq_of_heq hf)

/-- Helper transferring equality of `DynPostGroupHom` maps into the `Functor.ext` form. -/
theorem dynPostGroupHom_eq_eqToHom_comp {Λ : Type w} {G₁ G₂ H₁ H₂ : DynPostGroup.{u} Λ}
    (hG : G₁ = G₂) (hH : H₁ = H₂) (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂)
    (hf : HEq (f₁ : DynPostGroupHom G₁ H₁).toFun (f₂ : DynPostGroupHom G₂ H₂).toFun) :
    f₁ = eqToHom hG ≫ f₂ ≫ eqToHom hH.symm := by
  subst hG
  subst hH
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact DynPostGroupHom.ext (eq_of_heq hf)

/-- Helper transferring equality of `BraidedDynGroupHom` maps along object equalities via
`eqToHom`. -/
theorem braidedDynGroupHom_comp_eqToHom {Λ : Type w} {B₁ B₂ C₁ C₂ : BraidedDynGroup.{u} Λ}
    (hB : B₁ = B₂) (hC : C₁ = C₂) (f₁ : B₁ ⟶ C₁) (f₂ : B₂ ⟶ C₂)
    (hf : HEq (f₁ : BraidedDynGroupHom B₁ C₁).toFun (f₂ : BraidedDynGroupHom B₂ C₂).toFun) :
    f₁ ≫ eqToHom hC = eqToHom hB ≫ f₂ := by
  subst hB
  subst hC
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact BraidedDynGroupHom.ext (eq_of_heq hf)

/-- Helper transferring equality of `BraidedDynGroupHom` maps into the `Functor.ext` form. -/
theorem braidedDynGroupHom_eq_eqToHom_comp {Λ : Type w} {B₁ B₂ C₁ C₂ : BraidedDynGroup.{u} Λ}
    (hB : B₁ = B₂) (hC : C₁ = C₂) (f₁ : B₁ ⟶ C₁) (f₂ : B₂ ⟶ C₂)
    (hf : HEq (f₁ : BraidedDynGroupHom B₁ C₁).toFun (f₂ : BraidedDynGroupHom B₂ C₂).toFun) :
    f₁ = eqToHom hB ≫ f₂ ≫ eqToHom hC.symm := by
  subst hB
  subst hC
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact BraidedDynGroupHom.ext (eq_of_heq hf)

/-- Theorem 4.15: `P ∘ Y = Id_DPG` strictly on objects and morphisms. -/
theorem functorY_comp_functorP (Λ : Type w) :
    functorY.{u} Λ ⋙ functorP.{u} Λ = 𝟭 (DynPostGroup.{u} Λ) :=
  CategoryTheory.Functor.ext (fun G ↦ toDynPostGroup_toBraidedDynGroup G)
    (fun G H f ↦ dynPostGroupHom_eq_eqToHom_comp
      (toDynPostGroup_toBraidedDynGroup G)
      (toDynPostGroup_toBraidedDynGroup H)
      ((functorY.{u} Λ ⋙ functorP.{u} Λ).map f) f HEq.rfl)

/-- Theorem 4.15: `Y ∘ P = Id_BDG` strictly on objects and morphisms. -/
theorem functorP_comp_functorY (Λ : Type w) :
    functorP.{u} Λ ⋙ functorY.{u} Λ = 𝟭 (BraidedDynGroup.{u} Λ) :=
  CategoryTheory.Functor.ext (fun B ↦ toBraidedDynGroup_toDynPostGroup B)
    (fun B C f ↦ braidedDynGroupHom_eq_eqToHom_comp
      (toBraidedDynGroup_toDynPostGroup B)
      (toBraidedDynGroup_toDynPostGroup C)
      ((functorP.{u} Λ ⋙ functorY.{u} Λ).map f) f HEq.rfl)

/-- Theorem 4.15: categorical equivalence `DPG ≌ BDG` packaged from the mutually inverse functors
`functorY` and `functorP`. -/
def dpgEquivBdg (Λ : Type w) : DynPostGroup.{u} Λ ≌ BraidedDynGroup.{u} Λ :=
  CategoryTheory.Equivalence.mk (functorY.{u} Λ) (functorP.{u} Λ)
    (NatIso.ofComponents
      (fun G ↦ eqToIso (toDynPostGroup_toBraidedDynGroup G).symm)
      (fun {G H} f ↦ by
        exact dynPostGroupHom_comp_eqToHom
          (toDynPostGroup_toBraidedDynGroup G).symm
          (toDynPostGroup_toBraidedDynGroup H).symm
          f ((functorY.{u} Λ ⋙ functorP.{u} Λ).map f) HEq.rfl))
    (NatIso.ofComponents
      (fun B ↦ eqToIso (toBraidedDynGroup_toDynPostGroup B))
      (fun {B C} f ↦ by
        exact braidedDynGroupHom_comp_eqToHom
          (toBraidedDynGroup_toDynPostGroup B)
          (toBraidedDynGroup_toDynPostGroup C)
          ((functorP.{u} Λ ⋙ functorY.{u} Λ).map f) f HEq.rfl))

end Papers.arxiv_2509_21708
