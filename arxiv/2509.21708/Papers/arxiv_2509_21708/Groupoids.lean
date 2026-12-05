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


public import Papers.arxiv_2509_21708.MatchedPairs
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Quivers, Groupoids, and Matched Pairs of Groupoids

This module formalizes the first half of Section 2.3 of Bai, Guo, Sheng, and Wang
(`arXiv:2509.21708v1`): the category `QuivOver Λ` of quivers over `Λ`, the fully faithful monoidal
embedding functor `functorQ : DynSet Λ ⥤ QuivOver Λ`, the passage from dynamical groups to
groupoids (and from constant and trivial dynamical groups to bundles of groups and group bundles),
and matched pairs of groupoids together with the vacant double groupoid characterization.

## Main declarations

- `QuivOver`, `QuivOverHom`, `instCategoryQuivOver`, `QuivOver.instMonoidalCategory`, `functorQ`,
  `functorQ_fullyFaithful`, `functorQTensorEquiv`, `functorQTensorIso`: the monoidal category of
  quivers over `Λ` and the fully faithful embedding `Q : DSet_Λ ⥤ Quiv_Λ`.
- `IsBundleOfGroups`, `IsGroupBundle`, `dynGroupToGroupoid`, `constDynGroup_isBundleOfGroups`,
  `constDynGroup_vertexGroup_mulEquiv`, `trivialDynGroup_isGroupBundle`: Proposition 2.27 and
  Corollary 2.28.
- `IsGroupoidOps`, `IsMatchedPairGroupoid`, `MatchedPairGroupoid`, `vacantDoubleGroupoid`,
  `isMatchedPairGroupoid_iff_vacantDouble`, `MatchedPairGroupoid.sigma_bijective`: matched pairs of
  groupoids and the vacant double groupoid characterization (Definition 2.30, Proposition 2.31).

## Source correspondence

- `DynGpYBE-final.tex` (`arXiv:2509.21708v1`): Section 2.3 (lines 893–1050, including Proposition
  2.27, Corollary 2.28, Definition 2.30 `MG-1`–`MG-6`, and Proposition 2.31 `pro:vacant-groupoid`).

## Formalization Notes

- In Proposition 2.27 (`DynGpYBE-final.tex` line 929), the inverse formula is printed as
  `inv(λ, a) = (λ, ā^λ)` instead of `(φ_G(λ, a), ā^λ)`; `dynGroupToGroupoid` implements the
  repaired inverse arrow `μ ⟶ λ` given by `⟨G.inv l a, _⟩`.
-/

@[expose] public section

namespace Papers.arxiv_2509_21708

open CategoryTheory CategoryTheory.MonoidalCategory

universe u v w

/-! ### Quivers over `Λ` and the embedding functor `Q` -/

/-- A quiver over a fixed vertex type `Λ`, wrapping a `Quiver.{u} Λ` structure without registering
a global `Quiver Λ` instance. -/
@[ext]
structure QuivOver (Λ : Type w) : Type (max u w + 1) where
  /-- The underlying `Quiver` structure on `Λ`. -/
  toQuiver : Quiver.{u} Λ

namespace QuivOver

/-- The type of arrows from `x` to `y` in a quiver `A` over `Λ`. -/
abbrev Hom {Λ : Type w} (A : QuivOver.{u} Λ) (x y : Λ) : Type u :=
  A.toQuiver.Hom x y

end QuivOver

/-- A morphism of quivers over `Λ` (identity on vertices) consists of maps `A.Hom x y → B.Hom x y`
preserving sources and targets. -/
@[ext]
structure QuivOverHom {Λ : Type w} (A B : QuivOver.{u} Λ) : Type (max u w) where
  /-- The action on arrows between each pair of vertices. -/
  toFun : ∀ {x y : Λ}, A.Hom x y → B.Hom x y

namespace QuivOverHom

variable {Λ : Type w} {A B C : QuivOver.{u} Λ}

/-- The identity morphism on a quiver over `Λ`. -/
def id (A : QuivOver.{u} Λ) : QuivOverHom A A where
  toFun f := f

@[simp]
lemma id_toFun (A : QuivOver.{u} Λ) {x y : Λ} (f : A.Hom x y) :
    (id A).toFun f = f := rfl

/-- Composition of morphisms of quivers over `Λ`. -/
def comp (g : QuivOverHom B C) (f : QuivOverHom A B) : QuivOverHom A C where
  toFun a := g.toFun (f.toFun a)

@[simp]
lemma comp_toFun (g : QuivOverHom B C) (f : QuivOverHom A B) {x y : Λ} (a : A.Hom x y) :
    (comp g f).toFun a = g.toFun (f.toFun a) := rfl

end QuivOverHom

/-- The category `Quiv_Λ` of quivers over `Λ`. -/
instance instCategoryQuivOver (Λ : Type w) : Category.{max u w} (QuivOver.{u} Λ) where
  Hom A B := QuivOverHom A B
  id A := QuivOverHom.id A
  comp f g := QuivOverHom.comp g f
  id_comp _ := by ext x y a; rfl
  comp_id _ := by ext x y a; rfl
  assoc _ _ _ := by ext x y a; rfl

@[simp]
lemma quivOver_id_toFun {Λ : Type w} (A : QuivOver.{u} Λ) {x y : Λ} (a : A.Hom x y) :
    (𝟙 A : QuivOverHom A A).toFun a = a := rfl

@[simp]
lemma quivOver_comp_toFun {Λ : Type w} {A B C : QuivOver.{u} Λ}
    (f : A ⟶ B) (g : B ⟶ C) {x y : Λ} (a : A.Hom x y) :
    (f ≫ g).toFun a = g.toFun (f.toFun a) := rfl

@[ext]
theorem quivOver_hom_ext {Λ : Type w} {A B : QuivOver.{u} Λ} {f g : A ⟶ B}
    (h : ∀ {x y : Λ} (a : A.Hom x y), f.toFun a = g.toFun a) : f = g := by
  exact QuivOverHom.ext (funext fun _ ↦ funext fun _ ↦ funext fun a ↦ h a)

/-- A morphism of quivers over `Λ` is a categorical isomorphism if and only if each hom-set map
`f.toFun : A.Hom x y → B.Hom x y` is bijective. -/
theorem quivOver_isIso_iff_bijective {Λ : Type w} {A B : QuivOver.{u} Λ} (f : A ⟶ B) :
    IsIso f ↔ ∀ x y : Λ, Function.Bijective (f.toFun (x := x) (y := y)) := by
  classical
  constructor
  · intro hf x y
    refine ⟨fun a₁ a₂ h ↦ ?_, fun b ↦ ?_⟩
    · have h₁ := congrArg (fun k : A ⟶ A ↦ k.toFun a₁) (IsIso.hom_inv_id f)
      have h₂ := congrArg (fun k : A ⟶ A ↦ k.toFun a₂) (IsIso.hom_inv_id f)
      simp only [quivOver_comp_toFun, quivOver_id_toFun] at h₁ h₂
      rw [← h₁, ← h₂, h]
    · refine ⟨(inv f).toFun b, ?_⟩
      have hinv := congrArg (fun k : B ⟶ B ↦ k.toFun b) (IsIso.inv_hom_id f)
      simpa only [quivOver_comp_toFun, quivOver_id_toFun] using hinv
  · intro hbij
    choose g hgL hgR using fun x y ↦ Function.bijective_iff_has_inverse.mp (hbij x y)
    refine ⟨⟨⟨fun {x y} b ↦ g x y b⟩, ?_, ?_⟩⟩
    · ext x y a
      exact hgL x y a
    · ext x y b
      exact hgR x y b

namespace QuivOver

/-- The composable-pair tensor product `A ×_Λ B` (`A_β ×_α B`) of two quivers over `Λ`. -/
def tensor {Λ : Type w} (A : QuivOver.{u} Λ) (B : QuivOver.{v} Λ) :
    QuivOver.{max w u v} Λ where
  toQuiver := ⟨fun x z ↦ Σ y : Λ, A.Hom x y × B.Hom y z⟩

/-- Tensor product of morphisms of quivers over `Λ` (same arrow universe). -/
def tensorHom {Λ : Type w} {A₁ B₁ : QuivOver.{u} Λ} {A₂ B₂ : QuivOver.{v} Λ}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) : tensor A₁ A₂ ⟶ tensor B₁ B₂ where
  toFun p := ⟨p.1, f.toFun p.2.1, g.toFun p.2.2⟩

@[simp]
lemma tensorHom_toFun {Λ : Type w} {A₁ B₁ : QuivOver.{u} Λ} {A₂ B₂ : QuivOver.{v} Λ}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) {x y z : Λ} (a : A₁.Hom x y) (b : A₂.Hom y z) :
    (tensorHom f g).toFun ⟨y, a, b⟩ = ⟨y, f.toFun a, g.toFun b⟩ := rfl

/-- The monoidal unit quiver over `Λ`, with a unique identity loop at each vertex. -/
def unit (Λ : Type w) : QuivOver.{u} Λ where
  toQuiver := ⟨fun x y ↦ ULift.{u} (PLift (x = y))⟩

/-- The associator isomorphism `(A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)` in `QuivOver.{u} Λ` when `Λ : Type u`.
-/
def associatorIso {Λ : Type u} (A B C : QuivOver.{u} Λ) :
    tensor (tensor A B) C ≅ tensor A (tensor B C) where
  hom := ⟨fun ⟨w, ⟨y, a, b⟩, c⟩ ↦ ⟨y, a, ⟨w, b, c⟩⟩⟩
  inv := ⟨fun ⟨y, a, ⟨w, b, c⟩⟩ ↦ ⟨w, ⟨y, a, b⟩, c⟩⟩
  hom_inv_id := by ext x z p; rcases p with ⟨w, ⟨y, a, b⟩, c⟩; rfl
  inv_hom_id := by ext x z p; rcases p with ⟨y, a, ⟨w, b, c⟩⟩; rfl

/-- The left unitor isomorphism `unit ⊗ A ≅ A` in `QuivOver.{u} Λ` when `Λ : Type u`. -/
def leftUnitorIso {Λ : Type u} (A : QuivOver.{u} Λ) :
    tensor (unit.{u} Λ) A ≅ A where
  hom := ⟨fun {x z} ⟨y, ⟨⟨h⟩⟩, a⟩ ↦ h ▸ a⟩
  inv := ⟨fun {x z} a ↦ ⟨x, ⟨⟨rfl⟩⟩, a⟩⟩
  hom_inv_id := by ext x z p; rcases p with ⟨y, ⟨⟨rfl⟩⟩, a⟩; rfl
  inv_hom_id := by ext x z a; rfl

/-- The right unitor isomorphism `A ⊗ unit ≅ A` in `QuivOver.{u} Λ` when `Λ : Type u`. -/
def rightUnitorIso {Λ : Type u} (A : QuivOver.{u} Λ) :
    tensor A (unit.{u} Λ) ≅ A where
  hom := ⟨fun {x z} ⟨y, a, ⟨⟨h⟩⟩⟩ ↦ h ▸ a⟩
  inv := ⟨fun {x z} a ↦ ⟨z, a, ⟨⟨rfl⟩⟩⟩⟩
  hom_inv_id := by ext x z p; rcases p with ⟨y, a, ⟨⟨rfl⟩⟩⟩; rfl
  inv_hom_id := by ext x z a; rfl

/-- The monoidal category structure on `QuivOver.{u} Λ` for `Λ : Type u`. -/
instance instMonoidalCategory (Λ : Type u) : MonoidalCategory (QuivOver.{u} Λ) where
  tensorObj := tensor
  whiskerLeft A _ _ g := tensorHom (𝟙 A) g
  whiskerRight f B := tensorHom f (𝟙 B)
  tensorHom f g := tensorHom f g
  tensorUnit := unit.{u} Λ
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso
  tensorHom_def _ _ := by ext x z p; rfl
  id_tensorHom_id _ _ := by ext x z p; rfl
  tensorHom_comp_tensorHom _ _ _ _ := by ext x z p; rfl
  whiskerLeft_id _ _ := by ext x z p; rfl
  id_whiskerRight _ _ := by ext x z p; rfl
  associator_naturality _ _ _ := by ext x z p; rcases p with ⟨w, ⟨y, a, b⟩, c⟩; rfl
  leftUnitor_naturality _ := by ext x z p; rcases p with ⟨y, ⟨⟨rfl⟩⟩, a⟩; rfl
  rightUnitor_naturality _ := by ext x z p; rcases p with ⟨y, a, ⟨⟨rfl⟩⟩⟩; rfl
  pentagon _ _ _ _ := by ext x z p; rcases p with ⟨w₁, ⟨w₂, ⟨w₃, a, b⟩, c⟩, d⟩; rfl
  triangle _ _ := by ext x z p; rcases p with ⟨w, ⟨y, a, ⟨⟨rfl⟩⟩⟩, b⟩; rfl

end QuivOver

/-- The embedding functor `Q : DSet_Λ ⥤ Quiv_Λ` sending a dynamical set `(X, Λ, φ_X)` to the quiver
with arrows `λ ⟶ μ` given by `{ x : X // φ_X(λ, x) = μ }`. -/
def functorQ {Λ : Type w} : DynSet.{u} Λ ⥤ QuivOver.{u} Λ where
  obj X := ⟨⟨fun l μ ↦ { x : X.carrier // X.phi l x = μ }⟩⟩
  map f :=
    { toFun := fun {l _} ⟨x, hx⟩ ↦ ⟨f.toFun l x, by rw [f.map_phi, hx]⟩ }
  map_id _ := by ext l μ a; rfl
  map_comp _ _ := by ext l μ a; rfl

@[simp]
lemma functorQ_map_toFun {Λ : Type w} {X Y : DynSet.{u} Λ} (f : X ⟶ Y) {l μ : Λ}
    (x : X.carrier) (hx : X.phi l x = μ) :
    ((functorQ.map f).toFun ⟨x, hx⟩ : { y : Y.carrier // Y.phi l y = μ }).1 = f.toFun l x := rfl

/-- The embedding functor `Q : DSet_Λ ⥤ Quiv_Λ` is fully faithful ([MS, Theorem 2.7]). -/
def functorQ_fullyFaithful {Λ : Type w} : (functorQ (Λ := Λ)).FullyFaithful where
  preimage {X Y} g :=
    { toFun := fun l x ↦ (g.toFun (x := l) (y := X.phi l x) ⟨x, rfl⟩).1
      map_phi := fun l x ↦ (g.toFun (x := l) (y := X.phi l x) ⟨x, rfl⟩).2 }
  map_preimage {X Y} g := by
    ext l μ a
    rcases a with ⟨x, rfl⟩
    rfl
  preimage_map {X Y} f := by
    ext l x
    rfl

/-- The canonical fiberwise bijection `Q^{(2)}_{X,Y} : (Q(X) ⊗ Q(Y))(λ, ν) ≃ Q(X ⊗ Y)(λ, ν)`
sending `⟨μ, ⟨x, hx⟩, ⟨y, hy⟩⟩` to `⟨(x, y), _⟩` for arbitrary universes `u, w`. -/
def functorQTensorEquiv {Λ : Type w} (X Y : DynSet.{u} Λ) (l ν : Λ) :
    ((functorQ.obj X).tensor (functorQ.obj Y)).Hom l ν ≃
      (functorQ.obj (X.tensor Y)).Hom l ν where
  toFun := fun ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨(x, y), by rw [DynSet.tensor_phi, hx, hy]⟩
  invFun := fun ⟨(x, y), h⟩ ↦ ⟨X.phi l x, ⟨x, rfl⟩, ⟨y, h⟩⟩
  left_inv := by
    rintro ⟨μ, ⟨x, rfl⟩, ⟨y, hy⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨x, y⟩, h⟩
    rfl

@[simp]
lemma functorQTensorEquiv_apply {Λ : Type w} (X Y : DynSet.{u} Λ) {l μ ν : Λ}
    (x : X.carrier) (hx : X.phi l x = μ) (y : Y.carrier) (hy : Y.phi μ y = ν) :
    (functorQTensorEquiv X Y l ν ⟨μ, ⟨x, hx⟩, ⟨y, hy⟩⟩).1 = (x, y) := rfl

@[simp]
lemma functorQTensorEquiv_symm_apply {Λ : Type w} (X Y : DynSet.{u} Λ) {l ν : Λ}
    (x : X.carrier) (y : Y.carrier) (h : (X.tensor Y).phi l (x, y) = ν) :
    (functorQTensorEquiv X Y l ν).symm ⟨(x, y), h⟩ = ⟨X.phi l x, ⟨x, rfl⟩, ⟨y, h⟩⟩ := rfl

/-- The monoidal comparison isomorphism `Q^{(2)}_{X,Y} : Q(X) ⊗ Q(Y) ≅ Q(X ⊗ Y)` in
`QuivOver.{u} Λ` when `Λ : Type u`. -/
def functorQTensorIso {Λ : Type u} (X Y : DynSet.{u} Λ) :
    (functorQ.obj X).tensor (functorQ.obj Y) ≅ functorQ.obj (X.tensor Y) where
  hom := ⟨fun {l ν} p ↦ functorQTensorEquiv X Y l ν p⟩
  inv := ⟨fun {l ν} q ↦ (functorQTensorEquiv X Y l ν).symm q⟩
  hom_inv_id := by
    ext l ν p
    exact (functorQTensorEquiv X Y l ν).left_inv p
  inv_hom_id := by
    ext l ν q
    exact (functorQTensorEquiv X Y l ν).right_inv q

/-- The monoidal unit comparison isomorphism `unit ≅ Q(1)` in `QuivOver.{u} Λ`. -/
def functorQUnitIso (Λ : Type w) :
    QuivOver.unit.{u} Λ ≅ functorQ.obj (DynSet.unit.{u} Λ) where
  hom := ⟨fun {l μ} ⟨⟨h⟩⟩ ↦ ⟨PUnit.unit, h⟩⟩
  inv := ⟨fun {l μ} ⟨_, h⟩ ↦ ⟨⟨h⟩⟩⟩
  hom_inv_id := by
    ext l μ p
    rcases p with ⟨⟨h⟩⟩
    rfl
  inv_hom_id := by
    ext l μ q
    rcases q with ⟨⟨⟩, h⟩
    rfl

/-! ### Groupoids, bundles of groups, Proposition 2.27, and Corollary 2.28 -/

/-- A groupoid `G` over `M` is a bundle of groups if its source and target maps coincide, i.e.,
every morphism is an endomorphism. -/
def IsBundleOfGroups {M : Type w} (G : Groupoid.{v} M) : Prop :=
  ∀ {x y : M}, Nonempty (G.toCategory.Hom x y) → x = y

lemma isBundleOfGroups_def {M : Type w} (G : Groupoid.{v} M) :
    IsBundleOfGroups G = (∀ {x y : M}, Nonempty (G.toCategory.Hom x y) → x = y) := rfl

@[simp]
lemma isBundleOfGroups_iff {M : Type w} (G : Groupoid.{v} M) :
    IsBundleOfGroups G ↔ ∀ {x y : M}, Nonempty (G.toCategory.Hom x y) → x = y := Iff.rfl

/-- A groupoid `G` over `M` is a group bundle if it is a bundle of groups whose vertex groups
`G.Hom x x` are mutually isomorphic for all `x, y : M`. -/
def IsGroupBundle {M : Type w} (G : Groupoid.{v} M) : Prop :=
  IsBundleOfGroups G ∧
    ∀ x y : M,
      Nonempty (@MulEquiv (G.toCategory.Hom x x) (G.toCategory.Hom y y)
        (@Groupoid.vertexGroup M G x).toMul (@Groupoid.vertexGroup M G y).toMul)

lemma isGroupBundle_def {M : Type w} (G : Groupoid.{v} M) :
    IsGroupBundle G =
      (IsBundleOfGroups G ∧
        ∀ x y : M,
          Nonempty (@MulEquiv (G.toCategory.Hom x x) (G.toCategory.Hom y y)
            (@Groupoid.vertexGroup M G x).toMul (@Groupoid.vertexGroup M G y).toMul)) := rfl

@[simp]
lemma isGroupBundle_iff {M : Type w} (G : Groupoid.{v} M) :
    IsGroupBundle G ↔
      IsBundleOfGroups G ∧
        ∀ x y : M,
          Nonempty (@MulEquiv (G.toCategory.Hom x x) (G.toCategory.Hom y y)
            (@Groupoid.vertexGroup M G x).toMul (@Groupoid.vertexGroup M G y).toMul) := Iff.rfl

/-- Proposition 2.27: Every dynamical group `G` over `Λ` induces a groupoid `Q(G)` with object set
`Λ`, morphisms `λ ⟶ μ` given by `{ a : G // φ_G(λ, a) = μ }`, composition
`(λ, a) ⋆ (μ, b) = (λ, a ∘_λ b)`, identity `ι(λ) = (λ, e_G)`, and inverse
`inv(λ, a) = (φ_G(λ, a), ā^λ)` (repairing the source print typo `(λ, ā^λ)` on line 929). -/
@[instance_reducible]
def dynGroupToGroupoid {Λ : Type w} (G : DynGroup.{u} Λ) : Groupoid.{u} Λ where
  Hom l μ := { a : G.carrier // G.phi l a = μ }
  id l := ⟨G.one, G.phi_one l⟩
  comp {l _ _} f g := ⟨G.mul l f.1 g.1, by rw [G.phi_mul, f.2, g.2]⟩
  id_comp f := Subtype.ext (G.one_mul _ f.1)
  comp_id f := Subtype.ext (G.mul_one _ f.1)
  assoc := fun {l _ _ _} f g h ↦ by
    rcases f with ⟨a, rfl⟩
    exact Subtype.ext (G.mul_assoc l a g.1 h.1).symm
  inv := fun {l _} f ↦ by
    rcases f with ⟨a, rfl⟩
    exact ⟨G.inv l a, G.phi_inv l a⟩
  inv_comp := fun {l _} f ↦ by
    rcases f with ⟨a, rfl⟩
    exact Subtype.ext (G.inv_mul l a)
  comp_inv := fun {l _} f ↦ by
    rcases f with ⟨a, rfl⟩
    exact Subtype.ext (G.mul_inv l a)

/-- The underlying quiver of `dynGroupToGroupoid G` coincides definitionally with `Q(G)`. -/
lemma dynGroupToGroupoid_toQuiver {Λ : Type w} (G : DynGroup.{u} Λ) :
    (dynGroupToGroupoid G).toQuiver = (functorQ.obj G.toDynSet).toQuiver := rfl

/-- Corollary 2.28 (first part): The groupoid `Q(H)` of a constant dynamical group `H` is a bundle
of groups. -/
theorem constDynGroup_isBundleOfGroups {Λ : Type w} (H : ConstDynGroup.{u} Λ) :
    IsBundleOfGroups (dynGroupToGroupoid H.toDynGroup) := by
  intro x y ⟨⟨_, h⟩⟩
  exact h

/-- For a constant dynamical group `H`, the vertex group of `Q(H)` at `λ` is canonically isomorphic
to the fiber group `(H, ·_λ)`. -/
def constDynGroup_vertexGroup_mulEquiv {Λ : Type w} (H : ConstDynGroup.{u} Λ) (l : Λ) :
    @MulEquiv ((dynGroupToGroupoid H.toDynGroup).toCategory.Hom l l) H.carrier
      (@Groupoid.vertexGroup Λ (dynGroupToGroupoid H.toDynGroup) l).toMul
      (H.fiberGroup l).toMul :=
  @MulEquiv.mk ((dynGroupToGroupoid H.toDynGroup).toCategory.Hom l l) H.carrier
    (@Groupoid.vertexGroup Λ (dynGroupToGroupoid H.toDynGroup) l).toMul
    (H.fiberGroup l).toMul
    ⟨fun f ↦ f.1, fun a ↦ ⟨a, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (fun _ _ ↦ rfl)

/-- Corollary 2.28 (second part): If `H` is a trivial dynamical group, then `Q(H)` is a group
bundle. -/
theorem trivialDynGroup_isGroupBundle {Λ : Type w} (H : ConstDynGroup.{u} Λ)
    (hH : H.IsTrivial) : IsGroupBundle (dynGroupToGroupoid H.toDynGroup) := by
  refine ⟨constDynGroup_isBundleOfGroups H, fun x y ↦ ?_⟩
  rcases hH x y with ⟨e⟩
  exact ⟨@MulEquiv.trans _ _ _
    (@Groupoid.vertexGroup Λ (dynGroupToGroupoid H.toDynGroup) x).toMul
    (H.fiberGroup y).toMul
    (@Groupoid.vertexGroup Λ (dynGroupToGroupoid H.toDynGroup) y).toMul
    (@MulEquiv.trans _ _ _
      (@Groupoid.vertexGroup Λ (dynGroupToGroupoid H.toDynGroup) x).toMul
      (H.fiberGroup x).toMul (H.fiberGroup y).toMul
      (constDynGroup_vertexGroup_mulEquiv H x) e)
    (@MulEquiv.symm _ _
      (@Groupoid.vertexGroup Λ (dynGroupToGroupoid H.toDynGroup) y).toMul
      (H.fiberGroup y).toMul
      (constDynGroup_vertexGroup_mulEquiv H y))⟩

/-! ### Matched pairs of groupoids and the vacant double groupoid (Def. 2.30, Prop. 2.31) -/

/-- Unbundled predicate characterizing when a family of hom-types `Hom`, identities `id`, and
composition `comp` over `M` forms a groupoid. -/
def IsGroupoidOps {M : Type w} (Hom : M → M → Type v)
    (id : ∀ x : M, Hom x x)
    (comp : ∀ {x y z : M}, Hom x y → Hom y z → Hom x z) : Prop :=
  (∀ {x y : M} (f : Hom x y), comp (id x) f = f) ∧
  (∀ {x y : M} (f : Hom x y), comp f (id y) = f) ∧
  (∀ {w x y z : M} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)) ∧
  (∀ {x y : M} (f : Hom x y), ∃ g : Hom y x, comp f g = id x ∧ comp g f = id y)

/-- In any groupoid, an idempotent endomorphism equals the identity. -/
lemma groupoid_eq_id_of_comp_self {M : Type w} (G : Groupoid.{v} M) {x : M}
    {f : G.toCategory.Hom x x} (h : G.comp f f = f) : f = G.id x := by
  calc
    f = G.comp (G.id x) f := (G.id_comp f).symm
    _ = G.comp (G.comp (G.inv f) f) f := by rw [G.inv_comp]
    _ = G.comp (G.inv f) (G.comp f f) := G.assoc _ _ _
    _ = G.comp (G.inv f) f := by rw [h]
    _ = G.id x := G.inv_comp f

/-- Left cancellation in a groupoid. -/
lemma groupoid_left_cancel {M : Type w} (G : Groupoid.{v} M) {x y z : M}
    {f : G.toCategory.Hom x y} {g₁ g₂ : G.toCategory.Hom y z}
    (h : G.comp f g₁ = G.comp f g₂) : g₁ = g₂ := by
  calc
    g₁ = G.comp (G.id y) g₁ := (G.id_comp g₁).symm
    _ = G.comp (G.comp (G.inv f) f) g₁ := by rw [G.inv_comp]
    _ = G.comp (G.inv f) (G.comp f g₁) := G.assoc _ _ _
    _ = G.comp (G.inv f) (G.comp f g₂) := by rw [h]
    _ = G.comp (G.comp (G.inv f) f) g₂ := (G.assoc _ _ _).symm
    _ = G.comp (G.id y) g₂ := by rw [G.inv_comp]
    _ = g₂ := G.id_comp g₂

/-- Right cancellation in a groupoid. -/
lemma groupoid_right_cancel {M : Type w} (G : Groupoid.{v} M) {x y z : M}
    {f₁ f₂ : G.toCategory.Hom x y} {g : G.toCategory.Hom y z}
    (h : G.comp f₁ g = G.comp f₂ g) : f₁ = f₂ := by
  calc
    f₁ = G.comp f₁ (G.id y) := (G.comp_id f₁).symm
    _ = G.comp f₁ (G.comp g (G.inv g)) := by rw [G.comp_inv]
    _ = G.comp (G.comp f₁ g) (G.inv g) := (G.assoc _ _ _).symm
    _ = G.comp (G.comp f₂ g) (G.inv g) := by rw [h]
    _ = G.comp f₂ (G.comp g (G.inv g)) := G.assoc _ _ _
    _ = G.comp f₂ (G.id y) := by rw [G.comp_inv]
    _ = f₂ := G.comp_id f₂

/-- Uniqueness of left inverses in a groupoid. -/
lemma groupoid_eq_inv_of_comp_eq_id {M : Type w} (G : Groupoid.{v} M) {x y : M}
    {f : G.toCategory.Hom x y} {g : G.toCategory.Hom y x}
    (h : G.comp f g = G.id x) : g = G.inv f :=
  groupoid_left_cancel G (h.trans (G.comp_inv f).symm)

/-- Involution of inversion in a groupoid. -/
lemma groupoid_inv_inv {M : Type w} (G : Groupoid.{v} M) {x y : M}
    (f : G.toCategory.Hom x y) : G.inv (G.inv f) = f :=
  (groupoid_eq_inv_of_comp_eq_id G (G.inv_comp f)).symm

/-- Reversal law for inverses of compositions in a groupoid. -/
lemma groupoid_inv_comp_rev {M : Type w} (G : Groupoid.{v} M) {x y z : M}
    (f : G.toCategory.Hom x y) (g : G.toCategory.Hom y z) :
    G.inv (G.comp f g) = G.comp (G.inv g) (G.inv f) := by
  symm
  apply groupoid_eq_inv_of_comp_eq_id G
  rw [G.assoc, ← G.assoc g, G.comp_inv, G.id_comp, G.comp_inv]

/-- Left action component `γ ⇀ δ` extracted from a quiver map `σ : G ×_M H → H ×_M G`, packaged
as a dependent pair `(t(γ ⇀ δ), γ ⇀ δ) : Σ m, H.Hom x m`. -/
def gpdActL {M : Type w} {G H : Groupoid.{v} M}
    (sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z))
    {x y z : M} (γ : G.toCategory.Hom x y) (δ : H.toCategory.Hom y z) :
    Σ m : M, H.toCategory.Hom x m :=
  ⟨(sigma ⟨y, γ, δ⟩).1, (sigma ⟨y, γ, δ⟩).2.1⟩

lemma gpdActL_apply {M : Type w} {G H : Groupoid.{v} M}
    (sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z))
    {x y z : M} (γ : G.toCategory.Hom x y) (δ : H.toCategory.Hom y z) :
    gpdActL sigma γ δ = ⟨(sigma ⟨y, γ, δ⟩).1, (sigma ⟨y, γ, δ⟩).2.1⟩ := rfl

/-- Right action component `γ ↼ δ` extracted from a quiver map `σ : G ×_M H → H ×_M G`, packaged
as a dependent pair `(α(γ ↼ δ), γ ↼ δ) : Σ m, G.Hom m z`. -/
def gpdActR {M : Type w} {G H : Groupoid.{v} M}
    (sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z))
    {x y z : M} (γ : G.toCategory.Hom x y) (δ : H.toCategory.Hom y z) :
    Σ m : M, G.toCategory.Hom m z :=
  ⟨(sigma ⟨y, γ, δ⟩).1, (sigma ⟨y, γ, δ⟩).2.2⟩

lemma gpdActR_apply {M : Type w} {G H : Groupoid.{v} M}
    (sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z))
    {x y z : M} (γ : G.toCategory.Hom x y) (δ : H.toCategory.Hom y z) :
    gpdActR sigma γ δ = ⟨(sigma ⟨y, γ, δ⟩).1, (sigma ⟨y, γ, δ⟩).2.2⟩ := rfl

/-- Definition 2.30 (Mackenzie): Unbundled predicate stating that `(G, H, σ)` is a matched pair of
groupoids over `M`, satisfying equations `MG-1` through `MG-6` directly on `Σ`-types. -/
structure IsMatchedPairGroupoid {M : Type w} (G H : Groupoid.{v} M)
    (sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z)) : Prop where
  /-- Left unit law (`MG-1`): `ι^G_{s(δ)} ⇀ δ = δ`. -/
  id_actL : ∀ {x z : M} (δ : H.toCategory.Hom x z),
    gpdActL sigma (G.id x) δ = ⟨z, δ⟩
  /-- Left action law (`MG-2`): `γ₁ ⇀ (γ₂ ⇀ δ) = (γ₁ ⋆_G γ₂) ⇀ δ`. -/
  comp_actL : ∀ {x y w z : M} (γ₁ : G.toCategory.Hom x y) (γ₂ : G.toCategory.Hom y w)
      (δ : H.toCategory.Hom w z),
    gpdActL sigma γ₁ (sigma ⟨w, γ₂, δ⟩).2.1 = gpdActL sigma (G.comp γ₁ γ₂) δ
  /-- Right cocycle law (`MG-3`): `(γ₁ ⋆_G γ₂) ↼ δ = (γ₁ ↼ (γ₂ ⇀ δ)) ⋆_G (γ₂ ↼ δ)`. -/
  comp_actR : ∀ {x y w z : M} (γ₁ : G.toCategory.Hom x y) (γ₂ : G.toCategory.Hom y w)
      (δ : H.toCategory.Hom w z),
    gpdActR sigma (G.comp γ₁ γ₂) δ =
      ⟨(sigma ⟨y, γ₁, (sigma ⟨w, γ₂, δ⟩).2.1⟩).1,
        G.comp (sigma ⟨y, γ₁, (sigma ⟨w, γ₂, δ⟩).2.1⟩).2.2 (sigma ⟨w, γ₂, δ⟩).2.2⟩
  /-- Right unit law (`MG-4`): `γ ↼ ι^H_{β(γ)} = γ`. -/
  actR_id : ∀ {x y : M} (γ : G.toCategory.Hom x y),
    gpdActR sigma γ (H.id y) = ⟨x, γ⟩
  /-- Right action law (`MG-5`): `(γ ↼ δ₁) ↼ δ₂ = γ ↼ (δ₁ ⋆_H δ₂)`. -/
  actR_comp : ∀ {x y w z : M} (γ : G.toCategory.Hom x y) (δ₁ : H.toCategory.Hom y w)
      (δ₂ : H.toCategory.Hom w z),
    gpdActR sigma (sigma ⟨y, γ, δ₁⟩).2.2 δ₂ = gpdActR sigma γ (H.comp δ₁ δ₂)
  /-- Left cocycle law (`MG-6`): `γ ⇀ (δ₁ ⋆_H δ₂) = (γ ⇀ δ₁) ⋆_H ((γ ↼ δ₁) ⇀ δ₂)`. -/
  actL_comp : ∀ {x y w z : M} (γ : G.toCategory.Hom x y) (δ₁ : H.toCategory.Hom y w)
      (δ₂ : H.toCategory.Hom w z),
    gpdActL sigma γ (H.comp δ₁ δ₂) =
      ⟨(sigma ⟨w, (sigma ⟨y, γ, δ₁⟩).2.2, δ₂⟩).1,
        H.comp (sigma ⟨y, γ, δ₁⟩).2.1 (sigma ⟨w, (sigma ⟨y, γ, δ₁⟩).2.2, δ₂⟩).2.1⟩

/-- A bundled matched pair `(G, H, σ)` of groupoids over `M`. -/
structure MatchedPairGroupoid {M : Type w} (G H : Groupoid.{v} M) : Type (max w v) where
  /-- The quiver map `σ : G_β ×_s H → H_t ×_α G`. -/
  sigma : ∀ {x z : M},
    (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
      (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z)
  /-- Proof of the six matched-pair axioms (`MG-1`..`MG-6`). -/
  isMatchedPair : IsMatchedPairGroupoid G H sigma

namespace IsMatchedPairGroupoid

variable {M : Type w} {G H : Groupoid.{v} M}
  {sigma : ∀ {x z : M},
    (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
      (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z)}

/-- Combined form of `MG-2` and `MG-3` as a single `Σ`-equality on `sigma`. -/
theorem sigma_comp_left (hM : IsMatchedPairGroupoid G H sigma)
    {x y w z : M} (γ₁ : G.toCategory.Hom x y) (γ₂ : G.toCategory.Hom y w)
    (δ : H.toCategory.Hom w z) :
    sigma ⟨w, G.comp γ₁ γ₂, δ⟩ =
      let p₂ := sigma ⟨w, γ₂, δ⟩
      let p₁ := sigma ⟨y, γ₁, p₂.2.1⟩
      ⟨p₁.1, p₁.2.1, G.comp p₁.2.2 p₂.2.2⟩ := by
  have hL := hM.comp_actL γ₁ γ₂ δ
  have hR := hM.comp_actR γ₁ γ₂ δ
  dsimp only [gpdActL, gpdActR] at hL hR ⊢
  rcases hq : sigma ⟨w, G.comp γ₁ γ₂, δ⟩ with ⟨mq, δq, γq⟩
  rcases hp₂ : sigma ⟨w, γ₂, δ⟩ with ⟨m₂, δ₂, γ₂'⟩
  rw [hq, hp₂] at hL hR
  dsimp only at hL hR ⊢
  rcases hp₁ : sigma ⟨y, γ₁, δ₂⟩ with ⟨m₁, δ₁, γ₁'⟩
  rw [hp₁] at hL hR
  dsimp only at hL hR ⊢
  cases hL
  have hγ : γq = G.comp γ₁' γ₂' := eq_of_heq (Sigma.mk.inj hR).2
  rw [hγ]

/-- Combined form of `MG-5` and `MG-6` as a single `Σ`-equality on `sigma`. -/
theorem sigma_comp_right (hM : IsMatchedPairGroupoid G H sigma)
    {x y w z : M} (γ : G.toCategory.Hom x y) (δ₁ : H.toCategory.Hom y w)
    (δ₂ : H.toCategory.Hom w z) :
    sigma ⟨y, γ, H.comp δ₁ δ₂⟩ =
      let p₁ := sigma ⟨y, γ, δ₁⟩
      let p₂ := sigma ⟨w, p₁.2.2, δ₂⟩
      ⟨p₂.1, H.comp p₁.2.1 p₂.2.1, p₂.2.2⟩ := by
  have hL := hM.actL_comp γ δ₁ δ₂
  have hR := hM.actR_comp γ δ₁ δ₂
  dsimp only [gpdActL, gpdActR] at hL hR ⊢
  rcases hq : sigma ⟨y, γ, H.comp δ₁ δ₂⟩ with ⟨mq, δq, γq⟩
  rcases hp₁ : sigma ⟨y, γ, δ₁⟩ with ⟨m₁, δ₁', γ₁'⟩
  rw [hq, hp₁] at hL hR
  dsimp only at hL hR ⊢
  rcases hp₂ : sigma ⟨w, γ₁', δ₂⟩ with ⟨m₂, δ₂', γ₂'⟩
  rw [hp₂] at hL hR
  dsimp only at hL hR ⊢
  cases hR
  have hδ : δq = H.comp δ₁' δ₂' := eq_of_heq (Sigma.mk.inj hL).2
  rw [hδ]

/-- In any matched pair of groupoids, `σ(ι^G_x, δ) = (δ, ι^G_z)`. -/
theorem sigma_id_left (hM : IsMatchedPairGroupoid G H sigma)
    {x z : M} (δ : H.toCategory.Hom x z) :
    sigma ⟨x, G.id x, δ⟩ = ⟨z, δ, G.id z⟩ := by
  have hL := hM.id_actL δ
  have hR := hM.comp_actR (G.id x) (G.id x) δ
  rw [G.id_comp] at hR
  dsimp only [gpdActL, gpdActR] at hL hR
  rcases hp : sigma ⟨x, G.id x, δ⟩ with ⟨m, δ', γ'⟩
  rw [hp] at hL hR
  dsimp only at hL hR
  cases hL
  rw [hp] at hR
  dsimp only at hR
  have hγ : G.comp γ' γ' = γ' := (eq_of_heq (Sigma.mk.inj hR).2).symm
  rw [groupoid_eq_id_of_comp_self G hγ]

/-- In any matched pair of groupoids, `σ(γ, ι^H_y) = (ι^H_x, γ)`. -/
theorem sigma_id_right (hM : IsMatchedPairGroupoid G H sigma)
    {x y : M} (γ : G.toCategory.Hom x y) :
    sigma ⟨y, γ, H.id y⟩ = ⟨x, H.id x, γ⟩ := by
  have hR := hM.actR_id γ
  have hL := hM.actL_comp γ (H.id y) (H.id y)
  rw [H.id_comp] at hL
  dsimp only [gpdActL, gpdActR] at hL hR
  rcases hp : sigma ⟨y, γ, H.id y⟩ with ⟨m, δ', γ'⟩
  rw [hp] at hL hR
  dsimp only at hL hR
  cases hR
  rw [hp] at hL
  dsimp only at hL
  have hδ : H.comp δ' δ' = δ' := (eq_of_heq (Sigma.mk.inj hL).2).symm
  rw [groupoid_eq_id_of_comp_self H hδ]

/-- In any matched pair of groupoids, `γ ⇀ ι^H_y = ι^H_x`. -/
theorem actL_id (hM : IsMatchedPairGroupoid G H sigma) {x y : M} (γ : G.toCategory.Hom x y) :
    gpdActL sigma γ (H.id y) = ⟨x, H.id x⟩ := by
  dsimp only [gpdActL]; rw [hM.sigma_id_right]

/-- In any matched pair of groupoids, `ι^G_x ↼ δ = ι^G_z`. -/
theorem id_actR (hM : IsMatchedPairGroupoid G H sigma) {x z : M} (δ : H.toCategory.Hom x z) :
    gpdActR sigma (G.id x) δ = ⟨z, G.id z⟩ := by
  dsimp only [gpdActR]; rw [hM.sigma_id_left]

end IsMatchedPairGroupoid

/-- The hom-types `H_t ×_α G` of the vacant double groupoid `H ⋈ G`. -/
abbrev VacantDoubleHom {M : Type w} (G H : Groupoid.{v} M) (x z : M) : Type (max w v) :=
  Σ y : M, H.toCategory.Hom x y × G.toCategory.Hom y z

/-- Identity arrows `ι^⋈(x) = (ι^H(x), ι^G(x))` of the vacant double groupoid. -/
def vacantDoubleId {M : Type w} (G H : Groupoid.{v} M) (x : M) : VacantDoubleHom G H x x :=
  ⟨x, H.id x, G.id x⟩

/-- Composition `(δ₁, γ₁) ⋈ (δ₂, γ₂) = (δ₁ ⋆_H (γ₁ ⇀ δ₂), (γ₁ ↼ δ₂) ⋆_G γ₂)` in the vacant
double groupoid. -/
def vacantDoubleComp {M : Type w} (G H : Groupoid.{v} M)
    (sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z))
    {x y z : M} (f : VacantDoubleHom G H x y) (g : VacantDoubleHom G H y z) :
    VacantDoubleHom G H x z :=
  let p := sigma ⟨y, f.2.2, g.2.1⟩
  ⟨p.1, H.comp f.2.1 p.2.1, G.comp p.2.2 g.2.2⟩

/-- Explicit inverse `inv_⋈(δ, γ) = σ(γ⁻¹, δ⁻¹)` in the vacant double groupoid. -/
def vacantDoubleInv {M : Type w} (G H : Groupoid.{v} M)
    (sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z))
    {x z : M} (f : VacantDoubleHom G H x z) : VacantDoubleHom G H z x :=
  sigma ⟨f.1, G.inv f.2.2, H.inv f.2.1⟩

/-- The inverse formula of Proposition 2.31 (`inv_G(γ ↼ (inv_G γ ⇀ inv_H δ))`) coincides with the
second component of `vacantDoubleInv`, i.e., `inv_G γ ↼ inv_H δ`. -/
theorem vacantDoubleInv_eq_paper_formula {M : Type w} {G H : Groupoid.{v} M}
    {sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z)}
    (hM : IsMatchedPairGroupoid G H sigma) {x y z : M}
    (δ : H.toCategory.Hom x y) (γ : G.toCategory.Hom y z) :
    let p := sigma ⟨y, G.inv γ, H.inv δ⟩
    let q := sigma ⟨z, γ, p.2.1⟩
    (⟨q.1, G.inv q.2.2⟩ : Σ m : M, G.toCategory.Hom p.1 m) = ⟨x, p.2.2⟩ := by
  have h := hM.sigma_comp_left γ (G.inv γ) (H.inv δ)
  rw [G.comp_inv, hM.sigma_id_left] at h
  dsimp only at h ⊢
  rcases hp : sigma ⟨y, G.inv γ, H.inv δ⟩ with ⟨m, δ', γ'⟩
  rw [hp] at h
  dsimp only at h ⊢
  rcases hq : sigma ⟨z, γ, δ'⟩ with ⟨m', δ'', γ''⟩
  rw [hq] at h
  dsimp only at h ⊢
  have hm : x = m' := (Sigma.mk.inj h).1
  subst hm
  have hpair : (H.inv δ, G.id x) = (δ'', G.comp γ'' γ') := eq_of_heq (Sigma.mk.inj h).2
  have hcomp : G.comp γ'' γ' = G.id x := (congrArg Prod.snd hpair).symm
  rw [groupoid_eq_inv_of_comp_eq_id G hcomp]

/-- Left identity law for `vacantDoubleComp`. -/
theorem vacantDouble_id_comp {M : Type w} {G H : Groupoid.{v} M}
    {sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z)}
    (hM : IsMatchedPairGroupoid G H sigma) {x z : M} (f : VacantDoubleHom G H x z) :
    vacantDoubleComp G H sigma (vacantDoubleId G H x) f = f := by
  rcases f with ⟨y, δ, γ⟩
  dsimp only [vacantDoubleComp, vacantDoubleId]
  rw [hM.sigma_id_left, H.id_comp, G.id_comp]

/-- Right identity law for `vacantDoubleComp`. -/
theorem vacantDouble_comp_id {M : Type w} {G H : Groupoid.{v} M}
    {sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z)}
    (hM : IsMatchedPairGroupoid G H sigma) {x z : M} (f : VacantDoubleHom G H x z) :
    vacantDoubleComp G H sigma f (vacantDoubleId G H z) = f := by
  rcases f with ⟨y, δ, γ⟩
  dsimp only [vacantDoubleComp, vacantDoubleId]
  rw [hM.sigma_id_right, H.comp_id, G.comp_id]

/-- Associativity law for `vacantDoubleComp`. -/
theorem vacantDouble_assoc {M : Type w} {G H : Groupoid.{v} M}
    {sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z)}
    (hM : IsMatchedPairGroupoid G H sigma) {w x y z : M}
    (f : VacantDoubleHom G H w x) (g : VacantDoubleHom G H x y) (h : VacantDoubleHom G H y z) :
    vacantDoubleComp G H sigma (vacantDoubleComp G H sigma f g) h =
      vacantDoubleComp G H sigma f (vacantDoubleComp G H sigma g h) := by
  rcases f with ⟨a, δ₁, γ₁⟩; rcases g with ⟨b, δ₂, γ₂⟩; rcases h with ⟨c, δ₃, γ₃⟩
  dsimp only [vacantDoubleComp]
  rcases hp₁ : sigma ⟨x, γ₁, δ₂⟩ with ⟨m₁, δ₂', γ₁'⟩
  rcases hp₂ : sigma ⟨y, γ₂, δ₃⟩ with ⟨m₂, δ₃', γ₂'⟩
  dsimp only
  rw [hM.sigma_comp_left γ₁' γ₂ δ₃, hM.sigma_comp_right γ₁ δ₂ δ₃', hp₁, hp₂]
  dsimp only
  rcases hp₃ : sigma ⟨b, γ₁', δ₃'⟩ with ⟨m₃, δ₃'', γ₁''⟩
  simp only [H.assoc, G.assoc]

/-- Right inverse law for `vacantDoubleComp` and `vacantDoubleInv`. -/
theorem vacantDouble_comp_inv {M : Type w} {G H : Groupoid.{v} M}
    {sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z)}
    (hM : IsMatchedPairGroupoid G H sigma) {x z : M} (f : VacantDoubleHom G H x z) :
    vacantDoubleComp G H sigma f (vacantDoubleInv G H sigma f) = vacantDoubleId G H x := by
  rcases f with ⟨y, δ, γ⟩
  have hfac : (⟨y, δ, γ⟩ : VacantDoubleHom G H x z) =
      vacantDoubleComp G H sigma ⟨y, δ, G.id y⟩ ⟨y, H.id y, γ⟩ := by
    dsimp only [vacantDoubleComp]; rw [hM.sigma_id_left, H.comp_id, G.id_comp]
  have hinv : vacantDoubleInv G H sigma ⟨y, δ, γ⟩ =
      vacantDoubleComp G H sigma ⟨z, H.id z, G.inv γ⟩ ⟨x, H.inv δ, G.id x⟩ := by
    simp only [vacantDoubleInv, vacantDoubleComp, H.id_comp, G.comp_id]
  have hγ : vacantDoubleComp G H sigma ⟨y, H.id y, γ⟩ ⟨z, H.id z, G.inv γ⟩ =
      vacantDoubleId G H y := by
    dsimp only [vacantDoubleComp, vacantDoubleId]; rw [hM.sigma_id_right, H.id_comp, G.comp_inv]
  have hδ : vacantDoubleComp G H sigma ⟨y, δ, G.id y⟩ ⟨x, H.inv δ, G.id x⟩ =
      vacantDoubleId G H x := by
    dsimp only [vacantDoubleComp, vacantDoubleId]; rw [hM.sigma_id_left, H.comp_inv, G.id_comp]
  calc vacantDoubleComp G H sigma ⟨y, δ, γ⟩ (vacantDoubleInv G H sigma ⟨y, δ, γ⟩)
      = vacantDoubleComp G H sigma
          (vacantDoubleComp G H sigma ⟨y, δ, G.id y⟩ ⟨y, H.id y, γ⟩)
          (vacantDoubleComp G H sigma ⟨z, H.id z, G.inv γ⟩ ⟨x, H.inv δ, G.id x⟩) := by
          rw [← hfac, ← hinv]
    _ = vacantDoubleComp G H sigma ⟨y, δ, G.id y⟩
          (vacantDoubleComp G H sigma
            (vacantDoubleComp G H sigma ⟨y, H.id y, γ⟩ ⟨z, H.id z, G.inv γ⟩)
            ⟨x, H.inv δ, G.id x⟩) := by
          rw [vacantDouble_assoc hM, ← vacantDouble_assoc hM ⟨y, H.id y, γ⟩]
    _ = vacantDoubleComp G H sigma ⟨y, δ, G.id y⟩ ⟨x, H.inv δ, G.id x⟩ := by
          rw [hγ, vacantDouble_id_comp hM]
    _ = vacantDoubleId G H x := hδ

/-- Left inverse law for `vacantDoubleComp` and `vacantDoubleInv`. -/
theorem vacantDouble_inv_comp {M : Type w} {G H : Groupoid.{v} M}
    {sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z)}
    (hM : IsMatchedPairGroupoid G H sigma) {x z : M} (f : VacantDoubleHom G H x z) :
    vacantDoubleComp G H sigma (vacantDoubleInv G H sigma f) f = vacantDoubleId G H z := by
  rcases f with ⟨y, δ, γ⟩
  have hfac : (⟨y, δ, γ⟩ : VacantDoubleHom G H x z) =
      vacantDoubleComp G H sigma ⟨y, δ, G.id y⟩ ⟨y, H.id y, γ⟩ := by
    dsimp only [vacantDoubleComp]; rw [hM.sigma_id_left, H.comp_id, G.id_comp]
  have hinv : vacantDoubleInv G H sigma ⟨y, δ, γ⟩ =
      vacantDoubleComp G H sigma ⟨z, H.id z, G.inv γ⟩ ⟨x, H.inv δ, G.id x⟩ := by
    simp only [vacantDoubleInv, vacantDoubleComp, H.id_comp, G.comp_id]
  have hδ : vacantDoubleComp G H sigma ⟨x, H.inv δ, G.id x⟩ ⟨y, δ, G.id y⟩ =
      vacantDoubleId G H y := by
    dsimp only [vacantDoubleComp, vacantDoubleId]; rw [hM.sigma_id_left, H.inv_comp, G.id_comp]
  have hγ : vacantDoubleComp G H sigma ⟨z, H.id z, G.inv γ⟩ ⟨y, H.id y, γ⟩ =
      vacantDoubleId G H z := by
    dsimp only [vacantDoubleComp, vacantDoubleId]; rw [hM.sigma_id_right, H.id_comp, G.inv_comp]
  calc vacantDoubleComp G H sigma (vacantDoubleInv G H sigma ⟨y, δ, γ⟩) ⟨y, δ, γ⟩
      = vacantDoubleComp G H sigma
          (vacantDoubleComp G H sigma ⟨z, H.id z, G.inv γ⟩ ⟨x, H.inv δ, G.id x⟩)
          (vacantDoubleComp G H sigma ⟨y, δ, G.id y⟩ ⟨y, H.id y, γ⟩) := by
          rw [← hfac, ← hinv]
    _ = vacantDoubleComp G H sigma ⟨z, H.id z, G.inv γ⟩
          (vacantDoubleComp G H sigma
            (vacantDoubleComp G H sigma ⟨x, H.inv δ, G.id x⟩ ⟨y, δ, G.id y⟩)
            ⟨y, H.id y, γ⟩) := by
          rw [vacantDouble_assoc hM, ← vacantDouble_assoc hM ⟨x, H.inv δ, G.id x⟩]
    _ = vacantDoubleComp G H sigma ⟨z, H.id z, G.inv γ⟩ ⟨y, H.id y, γ⟩ := by
          rw [hδ, vacantDouble_id_comp hM]
    _ = vacantDoubleId G H z := hγ

/-- The vacant double groupoid `H_t ⋈_α G` associated to a matched pair of groupoids
(Proposition 2.31). -/
@[instance_reducible]
def vacantDoubleGroupoid {M : Type w} {G H : Groupoid.{v} M}
    (P : MatchedPairGroupoid G H) : Groupoid.{max w v} M where
  Hom := VacantDoubleHom G H
  id := vacantDoubleId G H
  comp := vacantDoubleComp G H P.sigma
  id_comp := vacantDouble_id_comp P.isMatchedPair
  comp_id := vacantDouble_comp_id P.isMatchedPair
  assoc := vacantDouble_assoc P.isMatchedPair
  inv := vacantDoubleInv G H P.sigma
  inv_comp := vacantDouble_inv_comp P.isMatchedPair
  comp_inv := vacantDouble_comp_inv P.isMatchedPair

/-- Proposition 2.31 (`pro:vacant-groupoid`): `(G, H, σ)` is a matched pair of groupoids if and
only if `(H_t ×_α G, ⋈, ι^⋈)` satisfies the groupoid axioms. -/
theorem isMatchedPairGroupoid_iff_vacantDouble {M : Type w} (G H : Groupoid.{v} M)
    (sigma : ∀ {x z : M},
      (Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z) →
        (Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z)) :
    IsMatchedPairGroupoid G H sigma ↔
      IsGroupoidOps (VacantDoubleHom G H) (vacantDoubleId G H) (vacantDoubleComp G H sigma) := by
  constructor
  · intro hM
    exact ⟨vacantDouble_id_comp hM, vacantDouble_comp_id hM, vacantDouble_assoc hM,
      fun f ↦ ⟨vacantDoubleInv G H sigma f,
        vacantDouble_comp_inv hM f, vacantDouble_inv_comp hM f⟩⟩
  · rintro ⟨hid_comp, hcomp_id, hassoc, _⟩
    have hsigma_idL : ∀ {x z : M} (δ : H.toCategory.Hom x z),
        sigma ⟨x, G.id x, δ⟩ = ⟨z, δ, G.id z⟩ := fun {x z} δ ↦ by
      have h := hid_comp ⟨z, δ, G.id z⟩
      simpa only [vacantDoubleComp, vacantDoubleId, H.id_comp, G.comp_id] using h
    have hsigma_idR : ∀ {x y : M} (γ : G.toCategory.Hom x y),
        sigma ⟨y, γ, H.id y⟩ = ⟨x, H.id x, γ⟩ := fun {x y} γ ↦ by
      have h := hcomp_id ⟨x, H.id x, γ⟩
      simpa only [vacantDoubleComp, vacantDoubleId, H.id_comp, G.comp_id] using h
    have hsigma_compL : ∀ {x y w z : M} (γ₁ : G.toCategory.Hom x y)
        (γ₂ : G.toCategory.Hom y w) (δ : H.toCategory.Hom w z),
        sigma ⟨w, G.comp γ₁ γ₂, δ⟩ =
          let p₂ := sigma ⟨w, γ₂, δ⟩
          let p₁ := sigma ⟨y, γ₁, p₂.2.1⟩
          ⟨p₁.1, p₁.2.1, G.comp p₁.2.2 p₂.2.2⟩ := fun {x y w z} γ₁ γ₂ δ ↦ by
      have h := hassoc ⟨x, H.id x, γ₁⟩ ⟨y, H.id y, γ₂⟩ ⟨z, δ, G.id z⟩
      have hl : vacantDoubleComp G H sigma ⟨x, H.id x, γ₁⟩ ⟨y, H.id y, γ₂⟩ =
          ⟨x, H.id x, G.comp γ₁ γ₂⟩ := by
        dsimp only [vacantDoubleComp]; rw [hsigma_idR]; simp only [H.id_comp]
      have hr : vacantDoubleComp G H sigma ⟨y, H.id y, γ₂⟩ ⟨z, δ, G.id z⟩ =
          sigma ⟨w, γ₂, δ⟩ := by
        dsimp only [vacantDoubleComp]; simp only [H.id_comp, G.comp_id]
      dsimp only at h
      rw [hl, hr] at h
      simpa only [vacantDoubleComp, H.id_comp, G.comp_id] using h
    have hsigma_compR : ∀ {x y w z : M} (γ : G.toCategory.Hom x y)
        (δ₁ : H.toCategory.Hom y w) (δ₂ : H.toCategory.Hom w z),
        (let p₁ := sigma ⟨y, γ, δ₁⟩
         let p₂ := sigma ⟨w, p₁.2.2, δ₂⟩
         (⟨p₂.1, H.comp p₁.2.1 p₂.2.1, p₂.2.2⟩ : VacantDoubleHom G H x z)) =
          sigma ⟨y, γ, H.comp δ₁ δ₂⟩ := fun {x y w z} γ δ₁ δ₂ ↦ by
      have h := hassoc ⟨x, H.id x, γ⟩ ⟨w, δ₁, G.id w⟩ ⟨z, δ₂, G.id z⟩
      have hl : vacantDoubleComp G H sigma ⟨x, H.id x, γ⟩ ⟨w, δ₁, G.id w⟩ =
          sigma ⟨y, γ, δ₁⟩ := by
        dsimp only [vacantDoubleComp]; simp only [H.id_comp, G.comp_id]
      have hr : vacantDoubleComp G H sigma ⟨w, δ₁, G.id w⟩ ⟨z, δ₂, G.id z⟩ =
          ⟨z, H.comp δ₁ δ₂, G.id z⟩ := by
        dsimp only [vacantDoubleComp]; rw [hsigma_idL]; simp only [G.comp_id]
      dsimp only at h
      rw [hl, hr] at h
      simpa only [vacantDoubleComp, H.id_comp, G.comp_id] using h
    exact
      { id_actL := fun δ ↦ by dsimp only [gpdActL]; rw [hsigma_idL]
        comp_actL := fun γ₁ γ₂ δ ↦ by dsimp only [gpdActL]; rw [hsigma_compL γ₁ γ₂ δ]
        comp_actR := fun γ₁ γ₂ δ ↦ by dsimp only [gpdActR]; rw [hsigma_compL γ₁ γ₂ δ]
        actR_id := fun γ ↦ by dsimp only [gpdActR]; rw [hsigma_idR]
        actR_comp := fun γ δ₁ δ₂ ↦ by dsimp only [gpdActR]; rw [← hsigma_compR γ δ₁ δ₂]
        actL_comp := fun γ δ₁ δ₂ ↦ by dsimp only [gpdActL]; rw [← hsigma_compR γ δ₁ δ₂] }

/-- Explicit inverse of `P.sigma` for any matched pair of groupoids `(G, H, σ)`. -/
def MatchedPairGroupoid.sigmaInv {M : Type w} {G H : Groupoid.{v} M}
    (P : MatchedPairGroupoid G H) {x z : M}
    (q : Σ m : M, H.toCategory.Hom x m × G.toCategory.Hom m z) :
    Σ y : M, G.toCategory.Hom x y × H.toCategory.Hom y z :=
  let r := vacantDoubleInv G H P.sigma q
  ⟨r.1, G.inv r.2.2, H.inv r.2.1⟩

/-- For any matched pair of groupoids `(G, H, σ)`, the quiver map `σ` is bijective on every
hom-set `G_β ×_s H → H_t ×_α G`. -/
theorem MatchedPairGroupoid.sigma_bijective {M : Type w} {G H : Groupoid.{v} M}
    (P : MatchedPairGroupoid G H) (x z : M) :
    Function.Bijective (P.sigma (x := x) (z := z)) := by
  let D := vacantDoubleGroupoid P
  have hD_invH : ∀ {a b : M} (δ : H.toCategory.Hom a b),
      D.inv (⟨b, δ, G.id b⟩ : D.toCategory.Hom a b) = ⟨a, H.inv δ, G.id a⟩ := fun {a b} δ ↦ by
    apply (groupoid_eq_inv_of_comp_eq_id D _).symm
    change vacantDoubleComp G H P.sigma ⟨b, δ, G.id b⟩ ⟨a, H.inv δ, G.id a⟩ = vacantDoubleId G H a
    dsimp only [vacantDoubleComp, vacantDoubleId]
    rw [P.isMatchedPair.sigma_id_left, H.comp_inv, G.id_comp]
  have hD_invG : ∀ {a b : M} (γ : G.toCategory.Hom a b),
      D.inv (⟨a, H.id a, γ⟩ : D.toCategory.Hom a b) = ⟨b, H.id b, G.inv γ⟩ := fun {a b} γ ↦ by
    apply (groupoid_eq_inv_of_comp_eq_id D _).symm
    change vacantDoubleComp G H P.sigma ⟨a, H.id a, γ⟩ ⟨b, H.id b, G.inv γ⟩ = vacantDoubleId G H a
    dsimp only [vacantDoubleComp, vacantDoubleId]
    rw [P.isMatchedPair.sigma_id_right, H.id_comp, G.comp_inv]
  refine Function.bijective_iff_has_inverse.mpr ⟨P.sigmaInv, ?_, ?_⟩
  · rintro ⟨y, γ, δ⟩
    have hmul : D.comp (⟨x, H.id x, γ⟩ : D.toCategory.Hom x y)
        (⟨z, δ, G.id z⟩ : D.toCategory.Hom y z) = P.sigma ⟨y, γ, δ⟩ := by
      change vacantDoubleComp G H P.sigma ⟨x, H.id x, γ⟩ ⟨z, δ, G.id z⟩ = P.sigma ⟨y, γ, δ⟩
      simp only [vacantDoubleComp, H.id_comp, G.comp_id]
    have hinv : D.inv (P.sigma ⟨y, γ, δ⟩) = ⟨y, H.inv δ, G.inv γ⟩ := by
      rw [← hmul, groupoid_inv_comp_rev D, hD_invH, hD_invG]
      change vacantDoubleComp G H P.sigma ⟨y, H.inv δ, G.id y⟩ ⟨y, H.id y, G.inv γ⟩ = _
      dsimp only [vacantDoubleComp]
      rw [P.isMatchedPair.sigma_id_left, H.comp_id, G.id_comp]
    change (let r := D.inv (P.sigma ⟨y, γ, δ⟩);
      (⟨r.1, G.inv r.2.2, H.inv r.2.1⟩ : Σ y, G.toCategory.Hom x y × H.toCategory.Hom y z)) = _
    rw [hinv]; dsimp only; rw [groupoid_inv_inv G, groupoid_inv_inv H]
  · intro q
    rcases hr : D.inv q with ⟨k, a, b⟩
    have hr_fac : (⟨k, a, b⟩ : D.toCategory.Hom z x) =
        D.comp (⟨k, a, G.id k⟩ : D.toCategory.Hom z k)
          (⟨k, H.id k, b⟩ : D.toCategory.Hom k x) := by
      change _ = vacantDoubleComp G H P.sigma ⟨k, a, G.id k⟩ ⟨k, H.id k, b⟩
      dsimp only [vacantDoubleComp]
      rw [P.isMatchedPair.sigma_id_left, H.comp_id, G.id_comp]
    have hinv_r : D.inv (⟨k, a, b⟩ : D.toCategory.Hom z x) = P.sigma ⟨k, G.inv b, H.inv a⟩ := by
      rw [hr_fac, groupoid_inv_comp_rev D, hD_invG, hD_invH]
      change vacantDoubleComp G H P.sigma ⟨x, H.id x, G.inv b⟩ ⟨z, H.inv a, G.id z⟩ = _
      simp only [vacantDoubleComp, H.id_comp, G.comp_id]
    have hinv_inv : D.inv (⟨k, a, b⟩ : D.toCategory.Hom z x) = q := by
      rw [← hr, groupoid_inv_inv D]
    change P.sigma (let r := D.inv q; ⟨r.1, G.inv r.2.2, H.inv r.2.1⟩) = q
    rw [hr]; dsimp only; exact hinv_r.symm.trans hinv_inv

end Papers.arxiv_2509_21708
