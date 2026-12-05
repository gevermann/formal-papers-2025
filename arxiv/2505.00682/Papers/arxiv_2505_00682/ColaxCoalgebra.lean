module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Baković, "Comma 2-comonad I:
   Eilenberg-Moore 2-category of colax coalgebras", arXiv:2505.00682,
   https://arxiv.org/abs/2505.00682v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00682.CatColaxSq

/-!
# The Strict 2-Category of Colax Coalgebras for the Comma 2-Comonad

This module formalizes the Eilenberg-Moore strict 2-category of colax coalgebras for the comma
2-comonad $\mathscr{D}$ on $\mathscr{Cat}^2_c$ from Igor Baković, *"Comma 2-comonad I:
Eilenberg-Moore 2-category of colax coalgebras"* (`arXiv:2505.00682`, Section 2):

1. Colax $\mathscr{D}$-coalgebras (`ColaxCoalgebra`), colax morphisms (`ColaxCoalgebraHom`),
   and transformations (`ColaxCoalgebraTrans`), together with the strict 2-category
   (`Bicategory.Strict`) structure on colax $\mathscr{D}$-coalgebras.
2. Cofree colax $\mathscr{D}$-coalgebras (`cofreeColaxCoalgebra`), the forgetful functor
   `forgetColaxCoalgebra`, strict and pseudo coalgebras and morphisms (`ColaxCoalgebra.IsStrict`,
   `ColaxCoalgebra.IsPseudo`, `ColaxCoalgebraHom.IsStrict`), lax $\mathscr{D}$-coalgebras with
   reversed 2-cells (`LaxCoalgebra`, `cofreeLaxCoalgebra`), and the universal property of the
   cofree colax $\mathscr{D}$-coalgebra (`cofreeColaxCoalgebra_universal`).

## Main declarations

- `Papers.arxiv_2505_00682.ColaxCoalgebra`: colax $\mathscr{D}$-coalgebras.
- `Papers.arxiv_2505_00682.ColaxCoalgebraHom`,
  `Papers.arxiv_2505_00682.ColaxCoalgebraTrans`: 1-cells and 2-cells of colax
  $\mathscr{D}$-coalgebras and their `Bicategory.Strict` instance.
- `Papers.arxiv_2505_00682.cofreeColaxCoalgebra`,
  `Papers.arxiv_2505_00682.forgetColaxCoalgebra`,
  `Papers.arxiv_2505_00682.cofreeColaxCoalgebraFunctor`,
  `Papers.arxiv_2505_00682.cofreeColaxCoalgebra_universal`: cofree coalgebra and universal
  property.

## Source correspondence

- Section 2 (`TACCO2.tex`, lines 417–567):
  - `\label{colaxDcoalgebra}`, `\label{coassociativity}`: `ColaxCoalgebra`
  - `\label{colaxDcoalgebramor}`,
    `\label{colaxlaxmor2}`: `ColaxCoalgebraHom`
  - `\label{colaxDcoalgebratrans}`, `\label{colaxDcoalgebratransdiag}`: `ColaxCoalgebraTrans`

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2505_00682

open CategoryTheory CategoryTheory.Bicategory CatColaxSq

universe u

/-! ### Strict 2-category calculus helpers -/

@[reassoc]
private lemma strict_whisker_assoc {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h k : c ⟶ d} (η : h ⟶ k) :
    (f ≫ g) ◁ η =
      eqToHom (Category.assoc f g h) ≫ (f ◁ (g ◁ η)) ≫ eqToHom (Category.assoc f g k).symm := by
  rw [Bicategory.comp_whiskerLeft]
  simp [Bicategory.Strict.associator_eqToIso]

@[reassoc]
private lemma strict_whisker_assoc_inv {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h k : c ⟶ d} (η : h ⟶ k) :
    f ◁ (g ◁ η) =
      eqToHom (Category.assoc f g h).symm ≫ ((f ≫ g) ◁ η) ≫ eqToHom (Category.assoc f g k) := by
  have h1 := strict_whisker_assoc f g η
  have h2 := eqToHom (Category.assoc f g h).symm ≫= (h1 =≫ eqToHom (Category.assoc f g k))
  simpa [Category.assoc] using h2.symm

@[reassoc]
private lemma strict_whiskerRight_comp {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {a b c d : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) (k : c ⟶ d) :
    η ▷ (h ≫ k) =
      eqToHom (Category.assoc f h k).symm ≫ ((η ▷ h) ▷ k) ≫ eqToHom (Category.assoc g h k) := by
  rw [Bicategory.whiskerRight_comp]
  simp [Bicategory.Strict.associator_eqToIso]

@[reassoc]
private lemma strict_whiskerRight_comp_inv {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {a b c d : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) (k : c ⟶ d) :
    (η ▷ h) ▷ k =
      eqToHom (Category.assoc f h k) ≫ (η ▷ (h ≫ k)) ≫ eqToHom (Category.assoc g h k).symm := by
  have h1 := strict_whiskerRight_comp η h k
  have h2 := eqToHom (Category.assoc f h k) ≫= (h1 =≫ eqToHom (Category.assoc g h k).symm)
  simpa [Category.assoc] using h2.symm

@[reassoc]
private lemma strict_whiskerLeft_whiskerRight {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {a b c d : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) (k : c ⟶ d) :
    (f ◁ η) ▷ k =
      eqToHom (Category.assoc f g k) ≫ (f ◁ (η ▷ k)) ≫ eqToHom (Category.assoc f h k).symm := by
  have ham := Bicategory.associator_naturality_middle f η k
  have ham' := ham =≫ (α_ f h k).inv
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Bicategory.Strict.associator_eqToIso] at ham'
  exact ham'

@[reassoc]
private lemma strict_whiskerLeft_whiskerRight_inv {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {a b c d : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) (k : c ⟶ d) :
    f ◁ (η ▷ k) =
      eqToHom (Category.assoc f g k).symm ≫ ((f ◁ η) ▷ k) ≫ eqToHom (Category.assoc f h k) := by
  have h1 := strict_whiskerLeft_whiskerRight f η k
  have h2 := eqToHom (Category.assoc f g k).symm ≫= (h1 =≫ eqToHom (Category.assoc f h k))
  simpa [Category.assoc] using h2.symm

private lemma strictMap₂_whiskerLeft
    {B C : Type*} [Bicategory B] [Bicategory C]
    (F : StrictPseudofunctor B C) {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    F.map₂ (f ◁ η) =
      eqToHom (F.map_comp f g) ≫ (F.map f ◁ F.map₂ η) ≫ eqToHom (F.map_comp f h).symm := by
  simp [F.map₂_whisker_left, F.mapComp_eq_eqToIso]

private lemma strictMap₂_whiskerRight
    {B C : Type*} [Bicategory B] [Bicategory C]
    (F : StrictPseudofunctor B C) {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    F.map₂ (η ▷ h) =
      eqToHom (F.map_comp f h) ≫ (F.map₂ η ▷ F.map h) ≫ eqToHom (F.map_comp g h).symm := by
  simp [F.map₂_whisker_right, F.mapComp_eq_eqToIso]

private lemma strictMap₂_eqToHom
    {B C : Type*} [Bicategory B] [Bicategory C]
    (F : StrictPseudofunctor B C) {a b : B} {f g : a ⟶ b} (h : f = g) :
    F.map₂ (eqToHom h) = eqToHom congr(F.map $h) := by
  cases h
  simp

private lemma whiskerRight_of_eq
    {B : Type*} [Bicategory B] {a b c : B} {f g : a ⟶ b} (η : f ⟶ g)
    {h h' : b ⟶ c} (hh : h = h') :
    η ▷ h = eqToHom congr(f ≫ $hh) ≫ (η ▷ h') ≫ eqToHom congr(g ≫ $hh.symm) := by
  cases hh
  simp

private lemma d_map_id (G : CatColaxSq.{u}) :
    commaComonadTwoFunctor.map (𝟙 G) = 𝟙 (commaComonadTwoFunctor.obj G) :=
  commaComonadTwoFunctor.map_id G

private lemma d_map_comp {G U W : CatColaxSq.{u}} (f : G ⟶ U) (g : U ⟶ W) :
    commaComonadTwoFunctor.map (f ≫ g) =
      commaComonadTwoFunctor.map f ≫ commaComonadTwoFunctor.map g :=
  commaComonadTwoFunctor.map_comp f g

private lemma d_map₂_id {G U : CatColaxSq.{u}} (f : G ⟶ U) :
    commaComonadTwoFunctor.map₂ (𝟙 f) = 𝟙 (commaComonadTwoFunctor.map f) :=
  Hom₂.ext (NatTrans.ext rfl) (NatTrans.ext rfl)

private lemma d_map₂_comp {G U : CatColaxSq.{u}} {f g h : G ⟶ U} (α : f ⟶ g) (β : g ⟶ h) :
    commaComonadTwoFunctor.map₂ (α ≫ β) =
      commaComonadTwoFunctor.map₂ α ≫ commaComonadTwoFunctor.map₂ β :=
  Hom₂.ext (NatTrans.ext rfl) (NatTrans.ext rfl)

private lemma d_map₂_eqToHom {G U : CatColaxSq.{u}} {f g : G ⟶ U} (h : f = g) :
    commaComonadTwoFunctor.map₂ (eqToHom h) =
      eqToHom congr(commaComonadTwoFunctor.map $h) := by
  cases h
  exact d_map₂_id f

private lemma d_map₂_whiskerLeft {G U W : CatColaxSq.{u}}
    (f : G ⟶ U) {g h : U ⟶ W} (η : g ⟶ h) :
    commaComonadTwoFunctor.map₂ (f ◁ η) =
      eqToHom (d_map_comp f g) ≫
        (commaComonadTwoFunctor.map f ◁ commaComonadTwoFunctor.map₂ η) ≫
        eqToHom (d_map_comp f h).symm :=
  strictMap₂_whiskerLeft commaComonadTwoFunctor f η

private lemma d_map₂_whiskerRight {G U W : CatColaxSq.{u}}
    {f g : G ⟶ U} (η : f ⟶ g) (h : U ⟶ W) :
    commaComonadTwoFunctor.map₂ (η ▷ h) =
      eqToHom (d_map_comp f h) ≫
        (commaComonadTwoFunctor.map₂ η ▷ commaComonadTwoFunctor.map h) ≫
        eqToHom (d_map_comp g h).symm :=
  strictMap₂_whiskerRight commaComonadTwoFunctor η h

/-- Left counit law of the comma 2-comonad written in terms of `comulTrans` and `counitTrans`. -/
lemma comul_counit_left_eq (G : CatColaxSq.{u}) :
    comulTrans.app G ≫ counitTrans.app (commaComonadTwoFunctor.obj G) =
      𝟙 (commaComonadTwoFunctor.obj G) :=
  commaTwoComonad.comul_counit_left G

/-- Right counit law of the comma 2-comonad written in terms of `comulTrans` and `counitTrans`. -/
lemma comul_counit_right_eq (G : CatColaxSq.{u}) :
    comulTrans.app G ≫ commaComonadTwoFunctor.map (counitTrans.app G) =
      𝟙 (commaComonadTwoFunctor.obj G) :=
  commaTwoComonad.comul_counit_right G

/-- Coassociativity law of the comma 2-comonad written in terms of `comulTrans`. -/
lemma comul_coassoc_eq (G : CatColaxSq.{u}) :
    comulTrans.app G ≫ commaComonadTwoFunctor.map (comulTrans.app G) =
      comulTrans.app G ≫ comulTrans.app (commaComonadTwoFunctor.obj G) :=
  commaTwoComonad.comul_coassoc G

/-- Strict 2-naturality of the counit `counitTrans` of the comma 2-comonad. -/
lemma counit_naturality_eq {G U : CatColaxSq.{u}} (f : G ⟶ U) :
    commaComonadTwoFunctor.map f ≫ counitTrans.app U = counitTrans.app G ≫ f :=
  counitTrans.naturality f

/-- Strict 2-naturality of the comultiplication `comulTrans` of the comma 2-comonad. -/
lemma comul_naturality_eq {G U : CatColaxSq.{u}} (f : G ⟶ U) :
    commaComonadTwoFunctor.map f ≫ comulTrans.app U =
      comulTrans.app G ≫ commaComonadTwoFunctor.map (commaComonadTwoFunctor.map f) :=
  comulTrans.naturality f

/-! ### Colax D-coalgebras, morphisms, and transformations -/

/-- A colax $\mathscr{D}$-coalgebra consists of an object $G$ in $\mathscr{Cat}^2_c$, a 1-cell
$\mathbf{F}_G : G \to \mathscr{D}(G)$, and 2-cells $\bm{\zeta} : \delta_G \mathbf{F}_G \Rightarrow
\iota_G$ and $\bm{\theta} : \xi_G \mathbf{F}_G \Rightarrow \mathscr{D}(\mathbf{F}_G)\mathbf{F}_G$
satisfying the left identity, right identity, and coassociativity axioms. -/
structure ColaxCoalgebra : Type (u + 1) where
  /-- Underlying functor $G : \mathscr{A} \to \mathscr{X}$ in $\mathscr{Cat}^2_c$. -/
  obj : CatColaxSq.{u}
  /-- Coaction 1-cell $\mathbf{F}_G : G \to \mathscr{D}(G)$. -/
  coact : obj ⟶ commaComonadTwoFunctor.obj obj
  /-- Counit 2-cell $\bm{\zeta} : \delta_G \mathbf{F}_G \Rightarrow \iota_G$. -/
  counitCell : coact ≫ counitTrans.app obj ⟶ 𝟙 obj
  /-- Comultiplication 2-cell
  $\bm{\theta} : \xi_G \mathbf{F}_G \Rightarrow \mathscr{D}(\mathbf{F}_G)\mathbf{F}_G$. -/
  comulCell : coact ≫ comulTrans.app obj ⟶ coact ≫ commaComonadTwoFunctor.map coact
  /-- Left counit identity $\mathbf{F}_G \bm{\zeta} \cdot \delta_{\mathscr{D}(G)} \bm{\theta} =
  \iota_{\mathbf{F}_G}$. -/
  left_identity :
      (comulCell ▷ counitTrans.app (commaComonadTwoFunctor.obj obj)) ≫
        eqToHom (by rw [Category.assoc, counit_naturality_eq, ← Category.assoc]) ≫
        (counitCell ▷ coact) =
      eqToHom (by
        rw [Category.assoc, comul_counit_left_eq, Category.comp_id, Category.id_comp]) := by
    cat_disch
  /-- Right counit identity $\mathscr{D}(\bm{\zeta}) \mathbf{F}_G \cdot
  \mathscr{D}(\delta_G) \bm{\theta} = \iota_{\mathbf{F}_G}$. -/
  right_identity :
      (comulCell ▷ commaComonadTwoFunctor.map (counitTrans.app obj)) ≫
        eqToHom (by rw [Category.assoc, ← commaComonadTwoFunctor.map_comp]) ≫
        (coact ◁ commaComonadTwoFunctor.map₂ counitCell) =
      eqToHom (by
        rw [Category.assoc, comul_counit_right_eq, commaComonadTwoFunctor.map_id]) := by
    cat_disch
  /-- Coassociativity identity $\mathscr{D}^2(\mathbf{F}_G)\bm{\theta} \cdot
  \xi_{\mathscr{D}(G)}\bm{\theta} = \mathscr{D}(\bm{\theta})\mathbf{F}_G \cdot
  \mathscr{D}(\xi_G)\bm{\theta}$. -/
  coassoc :
      (comulCell ▷ commaComonadTwoFunctor.map (comulTrans.app obj)) ≫
        eqToHom (by rw [Category.assoc, ← commaComonadTwoFunctor.map_comp]) ≫
        (coact ◁ commaComonadTwoFunctor.map₂ comulCell) =
      eqToHom (by rw [Category.assoc, comul_coassoc_eq, ← Category.assoc]) ≫
        (comulCell ▷ comulTrans.app (commaComonadTwoFunctor.obj obj)) ≫
        eqToHom (by rw [Category.assoc, comul_naturality_eq, ← Category.assoc]) ≫
        (comulCell ▷ commaComonadTwoFunctor.map (commaComonadTwoFunctor.map coact)) ≫
        eqToHom (by rw [Category.assoc, ← commaComonadTwoFunctor.map_comp]) := by
    cat_disch

attribute [reassoc] ColaxCoalgebra.left_identity ColaxCoalgebra.right_identity
  ColaxCoalgebra.coassoc

/-- A colax morphism $(\mathbf{K}, \bm{\beta}) : X \to Y$ between colax $\mathscr{D}$-coalgebras
consists of a 1-cell $\mathbf{K} : X.\mathrm{obj} \to Y.\mathrm{obj}$ and a 2-cell
$\bm{\beta} : \mathscr{D}(\mathbf{K})\mathbf{F}_X \Rightarrow \mathbf{F}_Y\mathbf{K}$ compatible
with the counit and comultiplication 2-cells. -/
structure ColaxCoalgebraHom (X Y : ColaxCoalgebra.{u}) : Type u where
  /-- Underlying 1-cell $\mathbf{K} : X.\mathrm{obj} \to Y.\mathrm{obj}$ in $\mathscr{Cat}^2_c$. -/
  hom : X.obj ⟶ Y.obj
  /-- Structure 2-cell
  $\bm{\beta} : \mathscr{D}(\mathbf{K})\mathbf{F}_X \Rightarrow \mathbf{F}_Y\mathbf{K}$. -/
  cell : X.coact ≫ commaComonadTwoFunctor.map hom ⟶ hom ≫ Y.coact
  /-- Compatibility with the counit 2-cells $\bm{\zeta}_X$ and $\bm{\zeta}_Y$. -/
  counit_comm :
      (cell ▷ counitTrans.app Y.obj) ≫
        eqToHom (Category.assoc hom Y.coact (counitTrans.app Y.obj)) ≫
        (hom ◁ Y.counitCell) =
      eqToHom (by rw [Category.assoc, counit_naturality_eq, ← Category.assoc]) ≫
        (X.counitCell ▷ hom) ≫
        eqToHom (by rw [Category.id_comp, Category.comp_id]) := by
    cat_disch
  /-- Compatibility with the comultiplication 2-cells $\bm{\theta}_X$ and $\bm{\theta}_Y$. -/
  comul_comm :
      (cell ▷ comulTrans.app Y.obj) ≫
        eqToHom (Category.assoc hom Y.coact (comulTrans.app Y.obj)) ≫
        (hom ◁ Y.comulCell) =
      eqToHom (by rw [Category.assoc, comul_naturality_eq, ← Category.assoc]) ≫
        (X.comulCell ▷ commaComonadTwoFunctor.map (commaComonadTwoFunctor.map hom)) ≫
        eqToHom (by rw [Category.assoc, ← commaComonadTwoFunctor.map_comp]) ≫
        (X.coact ◁ commaComonadTwoFunctor.map₂ cell) ≫
        eqToHom (by rw [commaComonadTwoFunctor.map_comp, ← Category.assoc]) ≫
        (cell ▷ commaComonadTwoFunctor.map Y.coact) ≫
        eqToHom (Category.assoc hom Y.coact (commaComonadTwoFunctor.map Y.coact)) := by
    cat_disch

attribute [reassoc] ColaxCoalgebraHom.counit_comm ColaxCoalgebraHom.comul_comm

/-- Heterogeneous extensionality for colax morphisms whose underlying 1-cells are equal. -/
lemma ColaxCoalgebraHom.ext_heq {X Y : ColaxCoalgebra.{u}} {F G : ColaxCoalgebraHom X Y}
    (hhom : F.hom = G.hom)
    (hcell : eqToHom (by rw [hhom]) ≫ F.cell = G.cell ≫ eqToHom (by rw [hhom])) :
    F = G := by
  rcases F with ⟨f, cf, hcf, hmf⟩
  rcases G with ⟨g, cg, hcg, hmg⟩
  dsimp at hhom
  subst hhom
  congr 1
  simpa using hcell

/-- A colax $\mathscr{D}$-coalgebra transformation
$\bm{\tau} : (\mathbf{K}, \bm{\beta}) \Rightarrow (\mathbf{L}, \bm{\gamma})$ is a 2-cell
$\bm{\tau} : \mathbf{K} \Rightarrow \mathbf{L}$ in $\mathscr{Cat}^2_c$ commuting with the
coalgebra morphism 2-cells. -/
@[ext]
structure ColaxCoalgebraTrans {X Y : ColaxCoalgebra.{u}}
    (F G : ColaxCoalgebraHom X Y) : Type u where
  /-- Underlying 2-cell $\bm{\tau} : \mathbf{K} \Rightarrow \mathbf{L}$ in $\mathscr{Cat}^2_c$. -/
  cell : F.hom ⟶ G.hom
  /-- Coherence condition $\mathbf{F}_Y\bm{\tau} \cdot \bm{\beta} =
  \bm{\gamma} \cdot \mathscr{D}(\bm{\tau})\mathbf{F}_X$. -/
  w : F.cell ≫ (cell ▷ Y.coact) =
      (X.coact ◁ commaComonadTwoFunctor.map₂ cell) ≫ G.cell := by
    cat_disch

attribute [reassoc (attr := simp)] ColaxCoalgebraTrans.w

/-- Componentwise extensionality for colax $\mathscr{D}$-coalgebra transformations. -/
lemma ColaxCoalgebraTrans.ext_app {X Y : ColaxCoalgebra.{u}} {F G : ColaxCoalgebraHom X Y}
    {α β : ColaxCoalgebraTrans F G}
    (hbottom : ∀ x : X.obj.cod, α.cell.bottom.app x = β.cell.bottom.app x)
    (htop : ∀ a : X.obj.dom, α.cell.top.app a = β.cell.top.app a) : α = β :=
  ColaxCoalgebraTrans.ext (Hom₂.ext_app hbottom htop)

/-! ### Strict 2-category structure on colax D-coalgebras -/

/-- Vertical category structure on colax $\mathscr{D}$-coalgebra morphisms. -/
instance instCategoryColaxCoalgebraHom (X Y : ColaxCoalgebra.{u}) :
    Category (ColaxCoalgebraHom X Y) where
  Hom F G := ColaxCoalgebraTrans F G
  id F :=
    { cell := 𝟙 F.hom
      w := by
        rw [Bicategory.id_whiskerRight, Category.comp_id, d_map₂_id,
          Bicategory.whiskerLeft_id, Category.id_comp] }
  comp {F G H} α β :=
    { cell := α.cell ≫ β.cell
      w := by
        rw [Bicategory.comp_whiskerRight, α.w_assoc, β.w]
        change (X.coact ◁ commaComonadTwoFunctor.map₂ α.cell) ≫
          (X.coact ◁ commaComonadTwoFunctor.map₂ β.cell) ≫ H.cell =
          (X.coact ◁ commaComonadTwoFunctor.map₂ (α.cell ≫ β.cell)) ≫ H.cell
        rw [← Bicategory.whiskerLeft_comp_assoc, ← d_map₂_comp] }
  id_comp α := ColaxCoalgebraTrans.ext (Category.id_comp _)
  comp_id α := ColaxCoalgebraTrans.ext (Category.comp_id _)
  assoc α β γ := ColaxCoalgebraTrans.ext (Category.assoc _ _ _)

@[simp] lemma ColaxCoalgebraTrans.id_cell {X Y : ColaxCoalgebra.{u}} (F : ColaxCoalgebraHom X Y) :
    (𝟙 F : F ⟶ F).cell = 𝟙 F.hom := rfl

@[simp] lemma ColaxCoalgebraTrans.vcomp_cell {X Y : ColaxCoalgebra.{u}}
    {F G H : ColaxCoalgebraHom X Y} (α : F ⟶ G) (β : G ⟶ H) :
    ((α ≫ β : F ⟶ H)).cell = α.cell ≫ β.cell := rfl

lemma ColaxCoalgebraTrans.eqToHom_cell {X Y : ColaxCoalgebra.{u}}
    {F G : ColaxCoalgebraHom X Y} (h : F = G) :
    (@eqToHom (ColaxCoalgebraHom X Y) _ F G h).cell = eqToHom congr(($h).hom) := by
  cases h
  rfl

/-- Identity 1-cell on a colax $\mathscr{D}$-coalgebra. -/
noncomputable def ColaxCoalgebra.idHom (X : ColaxCoalgebra.{u}) : ColaxCoalgebraHom X X where
  hom := 𝟙 X.obj
  cell := eqToHom (by rw [d_map_id, Category.comp_id, Category.id_comp])
  counit_comm := by
    rw [Bicategory.id_whiskerLeft]
    erw [Bicategory.whiskerRight_id]
    simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
  comul_comm := by
    have hid : commaComonadTwoFunctor.map (commaComonadTwoFunctor.map (𝟙 X.obj)) =
        𝟙 (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj X.obj)) := by
      rw [d_map_id, d_map_id]
    rw [d_map₂_eqToHom, whiskerLeft_eqToHom, whiskerRight_of_eq X.comulCell hid,
      Bicategory.id_whiskerLeft]
    erw [Bicategory.whiskerRight_id]
    simp only [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans]

private lemma abstract_compHom_comul_comm
    {B : Type*} [Bicategory B] [Bicategory.Strict B]
    (D : StrictPseudofunctor B B) (comul : StrictTwoNatTrans D (strictComp D D))
    {x y z : B} (cx : x ⟶ D.obj x) (cy : y ⟶ D.obj y) (cz : z ⟶ D.obj z)
    (mx : cx ≫ comul.app x ⟶ cx ≫ D.map cx)
    (my : cy ≫ comul.app y ⟶ cy ≫ D.map cy)
    (mz : cz ≫ comul.app z ⟶ cz ≫ D.map cz)
    (f : x ⟶ y) (g : y ⟶ z)
    (cf : cx ≫ D.map f ⟶ f ≫ cy) (cg : cy ≫ D.map g ⟶ g ≫ cz)
    (hf : (cf ▷ comul.app y) ≫ eqToHom (Category.assoc f cy (comul.app y)) ≫ (f ◁ my) =
      eqToHom (by rw [Category.assoc, comul.naturality, ← Category.assoc]) ≫
        (mx ▷ D.map (D.map f)) ≫ eqToHom (by rw [Category.assoc, ← D.map_comp]) ≫
        (cx ◁ D.map₂ cf) ≫ eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫
        (cf ▷ D.map cy) ≫ eqToHom (Category.assoc f cy (D.map cy)))
    (hg : (cg ▷ comul.app z) ≫ eqToHom (Category.assoc g cz (comul.app z)) ≫ (g ◁ mz) =
      eqToHom (by rw [Category.assoc, comul.naturality, ← Category.assoc]) ≫
        (my ▷ D.map (D.map g)) ≫ eqToHom (by rw [Category.assoc, ← D.map_comp]) ≫
        (cy ◁ D.map₂ cg) ≫ eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫
        (cg ▷ D.map cz) ≫ eqToHom (Category.assoc g cz (D.map cz))) :
    let cell : cx ≫ D.map (f ≫ g) ⟶ (f ≫ g) ≫ cz :=
      eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫
        (cf ▷ D.map g) ≫
        eqToHom (Category.assoc f cy (D.map g)) ≫
        (f ◁ cg) ≫
        eqToHom (Category.assoc f g cz).symm
    (cell ▷ comul.app z) ≫
        eqToHom (Category.assoc (f ≫ g) cz (comul.app z)) ≫
        ((f ≫ g) ◁ mz) =
      eqToHom (by rw [Category.assoc, comul.naturality, ← Category.assoc]) ≫
        (mx ▷ D.map (D.map (f ≫ g))) ≫
        eqToHom (by rw [Category.assoc, ← D.map_comp]) ≫
        (cx ◁ D.map₂ cell) ≫
        eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫
        (cell ▷ D.map cz) ≫
        eqToHom (Category.assoc (f ≫ g) cz (D.map cz)) := by
  intro cell
  dsimp only [cell]
  simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight, Category.assoc]
  rw [strict_whiskerLeft_whiskerRight, strict_whisker_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc]
  have hG := reassoc_of% (congrArg (f ◁ ·) hg)
  simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc] at hG
  rw [hG]
  simp only [eqToHom_trans_assoc]
  rw [strict_whiskerLeft_whiskerRight_inv f my]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [strict_whiskerRight_comp_inv]
  simp only [Category.assoc]
  rw [whiskerRight_of_eq cf (comul.naturality g)]
  simp only [Category.assoc]
  rw [strict_whiskerRight_comp]
  simp only [Category.assoc, eqToHom_trans_assoc]
  have hF := reassoc_of% (congrArg (· ▷ D.map (D.map g)) hf)
  simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight, Category.assoc] at hF
  rw [hF]
  simp only [eqToHom_trans_assoc]
  symm
  simp only [D.map₂_comp, strictMap₂_eqToHom, strictMap₂_whiskerRight, strictMap₂_whiskerLeft,
    Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc]
  have hD₁ : D.map (D.map (f ≫ g)) = D.map (D.map f) ≫ D.map (D.map g) := by
    rw [D.map_comp, D.map_comp]
  rw [whiskerRight_of_eq mx hD₁, strict_whiskerRight_comp,
    strict_whiskerLeft_whiskerRight_inv cx,
    strict_whisker_assoc_inv cx,
    strict_whiskerRight_comp_inv cf,
    strict_whiskerLeft_whiskerRight f cg]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [whiskerRight_of_eq cf (D.map_comp g cz).symm]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [Bicategory.whisker_exchange_assoc]
  rw [whiskerRight_of_eq cf (D.map_comp cy (D.map g)),
    strict_whiskerRight_comp, strict_whisker_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Horizontal composition of colax $\mathscr{D}$-coalgebra morphisms. -/
noncomputable def ColaxCoalgebra.compHom {X Y Z : ColaxCoalgebra.{u}}
    (F : ColaxCoalgebraHom X Y) (G : ColaxCoalgebraHom Y Z) : ColaxCoalgebraHom X Z where
  hom := F.hom ≫ G.hom
  cell :=
    eqToHom (by rw [d_map_comp, ← Category.assoc]) ≫
      (F.cell ▷ commaComonadTwoFunctor.map G.hom) ≫
      eqToHom (Category.assoc F.hom Y.coact (commaComonadTwoFunctor.map G.hom)) ≫
      (F.hom ◁ G.cell) ≫
      eqToHom (Category.assoc F.hom G.hom Z.coact).symm
  counit_comm := by
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight, Category.assoc]
    rw [strict_whiskerLeft_whiskerRight, strict_whisker_assoc]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have hG := reassoc_of% (congrArg (F.hom ◁ ·) G.counit_comm)
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc] at hG
    rw [hG]
    simp only [eqToHom_trans_assoc]
    rw [strict_whiskerLeft_whiskerRight_inv, strict_whiskerRight_comp_inv]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [whiskerRight_of_eq F.cell (counit_naturality_eq G.hom)]
    simp only [Category.assoc]
    rw [strict_whiskerRight_comp]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have hF := reassoc_of% (congrArg (· ▷ G.hom) F.counit_comm)
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight, Category.assoc] at hF
    rw [hF, strict_whiskerRight_comp_inv]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  comul_comm := by
    exact abstract_compHom_comul_comm commaComonadTwoFunctor comulTrans
      X.coact Y.coact Z.coact X.comulCell Y.comulCell Z.comulCell
      F.hom G.hom F.cell G.cell F.comul_comm G.comul_comm

private lemma abstract_idHom_comp_cell {B : Type*} [Bicategory B] [Bicategory.Strict B]
    (D : StrictPseudofunctor B B) {x y : B} (cx : x ⟶ D.obj x) (cy : y ⟶ D.obj y)
    (f : x ⟶ y) (cf : cx ≫ D.map f ⟶ f ≫ cy) :
    eqToHom (by rw [Category.id_comp] : cx ≫ D.map f = cx ≫ D.map (𝟙 x ≫ f)) ≫
      (eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫
        (eqToHom (by rw [D.map_id, Category.comp_id, Category.id_comp]) ▷ D.map f) ≫
        eqToHom (Category.assoc (𝟙 x) cx (D.map f)) ≫
        (𝟙 x ◁ cf) ≫
        eqToHom (Category.assoc (𝟙 x) f cy).symm) =
    cf ≫ eqToHom (by rw [Category.id_comp]) := by
  simp only [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, eqToHom_trans]

private lemma abstract_comp_idHom_cell {B : Type*} [Bicategory B] [Bicategory.Strict B]
    (D : StrictPseudofunctor B B) {x y : B} (cx : x ⟶ D.obj x) (cy : y ⟶ D.obj y)
    (f : x ⟶ y) (cf : cx ≫ D.map f ⟶ f ≫ cy) :
    eqToHom (by rw [Category.comp_id] : cx ≫ D.map f = cx ≫ D.map (f ≫ 𝟙 y)) ≫
      (eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫
        (cf ▷ D.map (𝟙 y)) ≫
        eqToHom (Category.assoc f cy (D.map (𝟙 y))) ≫
        (f ◁ eqToHom (by rw [D.map_id, Category.comp_id, Category.id_comp])) ≫
        eqToHom (Category.assoc f (𝟙 y) cy).symm) =
    cf ≫ eqToHom (by rw [Category.comp_id]) := by
  rw [whiskerRight_of_eq cf (D.map_id y), Bicategory.whiskerRight_id]
  simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, eqToHom_trans]

private lemma abstract_compHom_assoc_cell {B : Type*} [Bicategory B] [Bicategory.Strict B]
    (D : StrictPseudofunctor B B) {w x y z : B}
    (cw : w ⟶ D.obj w) (cx : x ⟶ D.obj x) (cy : y ⟶ D.obj y) (cz : z ⟶ D.obj z)
    (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z)
    (cf : cw ≫ D.map f ⟶ f ≫ cx) (cg : cx ≫ D.map g ⟶ g ≫ cy) (ch : cy ≫ D.map h ⟶ h ≫ cz) :
    let fg : cw ≫ D.map (f ≫ g) ⟶ (f ≫ g) ≫ cy :=
      eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫ (cf ▷ D.map g) ≫
        eqToHom (Category.assoc f cx (D.map g)) ≫ (f ◁ cg) ≫
        eqToHom (Category.assoc f g cy).symm
    let gh : cx ≫ D.map (g ≫ h) ⟶ (g ≫ h) ≫ cz :=
      eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫ (cg ▷ D.map h) ≫
        eqToHom (Category.assoc g cy (D.map h)) ≫ (g ◁ ch) ≫
        eqToHom (Category.assoc g h cz).symm
    eqToHom (by rw [Category.assoc] :
        cw ≫ D.map (f ≫ g ≫ h) = cw ≫ D.map ((f ≫ g) ≫ h)) ≫
      (eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫ (fg ▷ D.map h) ≫
        eqToHom (Category.assoc (f ≫ g) cy (D.map h)) ≫ ((f ≫ g) ◁ ch) ≫
        eqToHom (Category.assoc (f ≫ g) h cz).symm) =
    (eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫ (cf ▷ D.map (g ≫ h)) ≫
      eqToHom (Category.assoc f cx (D.map (g ≫ h))) ≫ (f ◁ gh) ≫
      eqToHom (Category.assoc f (g ≫ h) cz).symm) ≫
      eqToHom (by simp only [Category.assoc] :
        (f ≫ g ≫ h) ≫ cz = ((f ≫ g) ≫ h) ≫ cz) := by
  intro fg gh
  dsimp only [fg, gh]
  simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight, Bicategory.whiskerLeft_comp,
    whiskerLeft_eqToHom, Category.assoc]
  rw [strict_whiskerLeft_whiskerRight, strict_whisker_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [strict_whiskerRight_comp_inv]
  simp only [Category.assoc]
  rw [whiskerRight_of_eq cf (D.map_comp g h).symm]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma abstract_whiskerLeft_w {B : Type*} [Bicategory B] [Bicategory.Strict B]
    (D : StrictPseudofunctor B B) {x y z : B}
    (cx : x ⟶ D.obj x) (cy : y ⟶ D.obj y) (cz : z ⟶ D.obj z)
    (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h)
    (cf : cx ≫ D.map f ⟶ f ≫ cy)
    (cg : cy ≫ D.map g ⟶ g ≫ cz) (ch : cy ≫ D.map h ⟶ h ≫ cz)
    (hη : cg ≫ (η ▷ cz) = (cy ◁ D.map₂ η) ≫ ch) :
    (eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫ (cf ▷ D.map g) ≫
        eqToHom (Category.assoc f cy (D.map g)) ≫ (f ◁ cg) ≫
        eqToHom (Category.assoc f g cz).symm) ≫ ((f ◁ η) ▷ cz) =
      (cx ◁ D.map₂ (f ◁ η)) ≫
        (eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫ (cf ▷ D.map h) ≫
          eqToHom (Category.assoc f cy (D.map h)) ≫ (f ◁ ch) ≫
          eqToHom (Category.assoc f h cz).symm) := by
  rw [strictMap₂_whiskerLeft]
  simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc]
  rw [strict_whiskerLeft_whiskerRight]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Bicategory.whiskerLeft_comp_assoc, hη, Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [strict_whisker_assoc_inv]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Bicategory.whisker_exchange_assoc, strict_whisker_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc]

private lemma abstract_whiskerRight_w {B : Type*} [Bicategory B] [Bicategory.Strict B]
    (D : StrictPseudofunctor B B) {x y z : B}
    (cx : x ⟶ D.obj x) (cy : y ⟶ D.obj y) (cz : z ⟶ D.obj z)
    {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z)
    (cf : cx ≫ D.map f ⟶ f ≫ cy) (cg : cx ≫ D.map g ⟶ g ≫ cy)
    (ch : cy ≫ D.map h ⟶ h ≫ cz)
    (hη : cf ≫ (η ▷ cy) = (cx ◁ D.map₂ η) ≫ cg) :
    (eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫ (cf ▷ D.map h) ≫
        eqToHom (Category.assoc f cy (D.map h)) ≫ (f ◁ ch) ≫
        eqToHom (Category.assoc f h cz).symm) ≫ ((η ▷ h) ▷ cz) =
      (cx ◁ D.map₂ (η ▷ h)) ≫
        (eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫ (cg ▷ D.map h) ≫
          eqToHom (Category.assoc g cy (D.map h)) ≫ (g ◁ ch) ≫
          eqToHom (Category.assoc g h cz).symm) := by
  rw [strictMap₂_whiskerRight]
  simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc]
  rw [strict_whiskerRight_comp_inv]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [Bicategory.whisker_exchange_assoc, strict_whiskerRight_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Bicategory.comp_whiskerRight_assoc, hη, Bicategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [strict_whiskerLeft_whiskerRight]
  simp only [Category.assoc, eqToHom_trans_assoc]

private lemma idHom_comp_cell {X Y : ColaxCoalgebra.{u}} (F : ColaxCoalgebraHom X Y) :
    eqToHom (by simp [ColaxCoalgebra.compHom, ColaxCoalgebra.idHom]) ≫
      (ColaxCoalgebra.compHom (ColaxCoalgebra.idHom X) F).cell =
    F.cell ≫ eqToHom (by simp [ColaxCoalgebra.compHom, ColaxCoalgebra.idHom]) :=
  abstract_idHom_comp_cell commaComonadTwoFunctor X.coact Y.coact F.hom F.cell

private lemma comp_idHom_cell {X Y : ColaxCoalgebra.{u}} (F : ColaxCoalgebraHom X Y) :
    eqToHom (by simp [ColaxCoalgebra.compHom, ColaxCoalgebra.idHom]) ≫
      (ColaxCoalgebra.compHom F (ColaxCoalgebra.idHom Y)).cell =
    F.cell ≫ eqToHom (by simp [ColaxCoalgebra.compHom, ColaxCoalgebra.idHom]) :=
  abstract_comp_idHom_cell commaComonadTwoFunctor X.coact Y.coact F.hom F.cell

private lemma compHom_assoc_cell {W X Y Z : ColaxCoalgebra.{u}}
    (F : ColaxCoalgebraHom W X) (G : ColaxCoalgebraHom X Y) (H : ColaxCoalgebraHom Y Z) :
    eqToHom (by simp [ColaxCoalgebra.compHom, Category.assoc]) ≫
      (ColaxCoalgebra.compHom (ColaxCoalgebra.compHom F G) H).cell =
    (ColaxCoalgebra.compHom F (ColaxCoalgebra.compHom G H)).cell ≫
      eqToHom (by simp [ColaxCoalgebra.compHom, Category.assoc]) :=
  abstract_compHom_assoc_cell commaComonadTwoFunctor W.coact X.coact Y.coact Z.coact
    F.hom G.hom H.hom F.cell G.cell H.cell

private lemma eqToHom_trans_w {X Y : ColaxCoalgebra.{u}} {F G : ColaxCoalgebraHom X Y}
    (h : F.hom = G.hom)
    (hc : eqToHom congr(X.coact ≫ commaComonadTwoFunctor.map $h.symm) ≫ F.cell =
      G.cell ≫ eqToHom congr($h.symm ≫ Y.coact)) :
    F.cell ≫ (eqToHom h ▷ Y.coact) =
      (X.coact ◁ commaComonadTwoFunctor.map₂ (eqToHom h)) ≫ G.cell := by
  rw [eqToHom_whiskerRight, d_map₂_eqToHom, whiskerLeft_eqToHom]
  have h' := eqToHom congr(X.coact ≫ commaComonadTwoFunctor.map $h) ≫=
    (hc =≫ eqToHom congr($h ≫ Y.coact))
  simpa [Category.assoc] using h'

private lemma eqToHom_symm_trans_w {X Y : ColaxCoalgebra.{u}} {F G : ColaxCoalgebraHom X Y}
    (h : F.hom = G.hom)
    (hc : eqToHom congr(X.coact ≫ commaComonadTwoFunctor.map $h.symm) ≫ F.cell =
      G.cell ≫ eqToHom congr($h.symm ≫ Y.coact)) :
    G.cell ≫ (eqToHom h.symm ▷ Y.coact) =
      (X.coact ◁ commaComonadTwoFunctor.map₂ (eqToHom h.symm)) ≫ F.cell := by
  refine eqToHom_trans_w h.symm ?_
  have h' := eqToHom congr(X.coact ≫ commaComonadTwoFunctor.map $h) ≫=
    (hc =≫ eqToHom congr($h ≫ Y.coact))
  simpa [Category.assoc] using h'.symm

/-- Bicategory structure on colax $\mathscr{D}$-coalgebras. -/
noncomputable instance instBicategoryColaxCoalgebra : Bicategory.{u, u} ColaxCoalgebra.{u} where
  Hom X Y := ColaxCoalgebraHom X Y
  id X := ColaxCoalgebra.idHom X
  comp F G := ColaxCoalgebra.compHom F G
  homCategory := instCategoryColaxCoalgebraHom
  whiskerLeft F G H η :=
    { cell := F.hom ◁ η.cell
      w := by
        exact abstract_whiskerLeft_w commaComonadTwoFunctor _ _ _ F.hom η.cell
          F.cell G.cell H.cell η.w }
  whiskerRight {X Y Z F G} η H :=
    { cell := η.cell ▷ H.hom
      w := by
        exact abstract_whiskerRight_w commaComonadTwoFunctor X.coact Y.coact Z.coact
          η.cell H.hom F.cell G.cell H.cell η.w }
  associator F G H :=
    { hom :=
        { cell := eqToHom (Category.assoc F.hom G.hom H.hom)
          w := by
            exact eqToHom_trans_w (Category.assoc F.hom G.hom H.hom) (compHom_assoc_cell F G H) }
      inv :=
        { cell := eqToHom (Category.assoc F.hom G.hom H.hom).symm
          w := by
            exact eqToHom_symm_trans_w (Category.assoc F.hom G.hom H.hom)
              (compHom_assoc_cell F G H) }
      hom_inv_id := by
        apply ColaxCoalgebraTrans.ext
        simp [ColaxCoalgebra.compHom]
      inv_hom_id := by
        apply ColaxCoalgebraTrans.ext
        simp [ColaxCoalgebra.compHom] }
  leftUnitor F :=
    { hom :=
        { cell := eqToHom (Category.id_comp F.hom)
          w := by exact eqToHom_trans_w (Category.id_comp F.hom) (idHom_comp_cell F) }
      inv :=
        { cell := eqToHom (Category.id_comp F.hom).symm
          w := by exact eqToHom_symm_trans_w (Category.id_comp F.hom) (idHom_comp_cell F) }
      hom_inv_id := by
        apply ColaxCoalgebraTrans.ext
        simp [ColaxCoalgebra.compHom, ColaxCoalgebra.idHom]
      inv_hom_id := by
        apply ColaxCoalgebraTrans.ext
        simp [ColaxCoalgebra.compHom, ColaxCoalgebra.idHom] }
  rightUnitor F :=
    { hom :=
        { cell := eqToHom (Category.comp_id F.hom)
          w := by exact eqToHom_trans_w (Category.comp_id F.hom) (comp_idHom_cell F) }
      inv :=
        { cell := eqToHom (Category.comp_id F.hom).symm
          w := by exact eqToHom_symm_trans_w (Category.comp_id F.hom) (comp_idHom_cell F) }
      hom_inv_id := by
        apply ColaxCoalgebraTrans.ext
        simp [ColaxCoalgebra.compHom, ColaxCoalgebra.idHom]
      inv_hom_id := by
        apply ColaxCoalgebraTrans.ext
        simp [ColaxCoalgebra.compHom, ColaxCoalgebra.idHom] }
  whisker_assoc := by
    intro _ _ _ _ F _ _ η H
    apply ColaxCoalgebraTrans.ext
    have h := Bicategory.whisker_assoc F.hom η.cell H.hom
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
    exact h
  whisker_exchange η θ := ColaxCoalgebraTrans.ext (Bicategory.whisker_exchange η.cell θ.cell)
  pentagon F G H K := by
    apply ColaxCoalgebraTrans.ext
    have h := Bicategory.pentagon F.hom G.hom H.hom K.hom
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom] at h
    exact h
  triangle F G := by
    apply ColaxCoalgebraTrans.ext
    have h := Bicategory.triangle F.hom G.hom
    simp only [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom] at h
    exact h
  id_whiskerLeft η := by
    apply ColaxCoalgebraTrans.ext
    have h := Bicategory.id_whiskerLeft η.cell
    simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv] at h
    exact h
  id_whiskerRight F G := ColaxCoalgebraTrans.ext (Bicategory.id_whiskerRight F.hom G.hom)
  comp_whiskerLeft := by
    intro _ _ _ _ F G _ _ η
    apply ColaxCoalgebraTrans.ext
    have h := Bicategory.comp_whiskerLeft F.hom G.hom η.cell
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
    exact h
  comp_whiskerRight η θ H :=
    ColaxCoalgebraTrans.ext (Bicategory.comp_whiskerRight η.cell θ.cell H.hom)
  whiskerLeft_id F G := ColaxCoalgebraTrans.ext (Bicategory.whiskerLeft_id F.hom G.hom)
  whiskerRight_id η := by
    apply ColaxCoalgebraTrans.ext
    have h := Bicategory.whiskerRight_id η.cell
    simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv] at h
    exact h
  whiskerLeft_comp := by
    intro _ _ _ F _ _ _ η θ
    exact ColaxCoalgebraTrans.ext (Bicategory.whiskerLeft_comp F.hom η.cell θ.cell)
  whiskerRight_comp η G H := by
    apply ColaxCoalgebraTrans.ext
    have h := Bicategory.whiskerRight_comp η.cell G.hom H.hom
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
    exact h

@[simp] lemma ColaxCoalgebra.id_hom (X : ColaxCoalgebra.{u}) :
    (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl

@[simp] lemma ColaxCoalgebra.comp_hom {X Y Z : ColaxCoalgebra.{u}}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    (F ≫ G).hom = F.hom ≫ G.hom := rfl

@[simp] lemma ColaxCoalgebraTrans.whiskerLeft_cell {X Y Z : ColaxCoalgebra.{u}}
    (F : X ⟶ Y) {G H : Y ⟶ Z} (η : G ⟶ H) :
    (F ◁ η).cell = F.hom ◁ η.cell := rfl

@[simp] lemma ColaxCoalgebraTrans.whiskerRight_cell {X Y Z : ColaxCoalgebra.{u}}
    {F G : X ⟶ Y} (η : F ⟶ G) (H : Y ⟶ Z) :
    (η ▷ H).cell = η.cell ▷ H.hom := rfl

lemma ColaxCoalgebraTrans.bicat_eqToHom_cell {X Y : ColaxCoalgebra.{u}}
    {F G : X ⟶ Y} (h : F = G) :
    (@eqToHom (X ⟶ Y)
      (@Category.toCategoryStruct _
        (@Bicategory.homCategory ColaxCoalgebra.{u} instBicategoryColaxCoalgebra X Y))
      F G h).cell = eqToHom congr(($h).hom) := by
  cases h
  rfl

/-- Colax $\mathscr{D}$-coalgebras form a strict 2-category (`Bicategory.Strict`). -/
noncomputable instance instStrictBicategoryColaxCoalgebra :
    Bicategory.Strict ColaxCoalgebra.{u} where
  id_comp F := ColaxCoalgebraHom.ext_heq (Category.id_comp F.hom) (by exact idHom_comp_cell F)
  comp_id F := ColaxCoalgebraHom.ext_heq (Category.comp_id F.hom) (by exact comp_idHom_cell F)
  assoc F G H :=
    ColaxCoalgebraHom.ext_heq (Category.assoc F.hom G.hom H.hom)
      (by exact compHom_assoc_cell F G H)
  leftUnitor_eqToIso F := Iso.ext (ColaxCoalgebraTrans.ext (by
    rw [eqToIso.hom, ColaxCoalgebraTrans.bicat_eqToHom_cell]
    rfl))
  rightUnitor_eqToIso F := Iso.ext (ColaxCoalgebraTrans.ext (by
    rw [eqToIso.hom, ColaxCoalgebraTrans.bicat_eqToHom_cell]
    rfl))
  associator_eqToIso F G H := Iso.ext (ColaxCoalgebraTrans.ext (by
    rw [eqToIso.hom, ColaxCoalgebraTrans.bicat_eqToHom_cell]
    rfl))

/-! ### Cofree colax coalgebras, forgetful functor, and strict morphisms -/

/-- Cofree colax $\mathscr{D}$-coalgebra on an object $G$ of $\mathscr{Cat}^2_c$, with carrier
$\mathscr{D}(G)$, coaction $\xi_G$, and identity counit and comultiplication 2-cells. -/
noncomputable def cofreeColaxCoalgebra (G : CatColaxSq.{u}) : ColaxCoalgebra.{u} where
  obj := commaComonadTwoFunctor.obj G
  coact := comulTrans.app G
  counitCell := eqToHom (comul_counit_left_eq G)
  comulCell := eqToHom (comul_coassoc_eq G).symm
  left_identity := by simp only [eqToHom_whiskerRight, eqToHom_trans]
  right_identity := by
    rw [d_map₂_eqToHom]
    simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]
  coassoc := by
    rw [d_map₂_eqToHom]
    simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]

@[simp] lemma cofreeColaxCoalgebra_obj (G : CatColaxSq.{u}) :
    (cofreeColaxCoalgebra G).obj = commaComonadTwoFunctor.obj G := rfl

@[simp] lemma cofreeColaxCoalgebra_coact (G : CatColaxSq.{u}) :
    (cofreeColaxCoalgebra G).coact = comulTrans.app G := rfl

@[simp] lemma cofreeColaxCoalgebra_counitCell (G : CatColaxSq.{u}) :
    (cofreeColaxCoalgebra G).counitCell = eqToHom (comul_counit_left_eq G) := rfl

@[simp] lemma cofreeColaxCoalgebra_comulCell (G : CatColaxSq.{u}) :
    (cofreeColaxCoalgebra G).comulCell = eqToHom (comul_coassoc_eq G).symm := rfl

/-- Forgetful functor from colax $\mathscr{D}$-coalgebras to $\mathscr{Cat}^2_c$. -/
noncomputable def forgetColaxCoalgebra : ColaxCoalgebra.{u} ⥤ CatColaxSq.{u} where
  obj X := X.obj
  map F := F.hom

@[simp] lemma forgetColaxCoalgebra_obj (X : ColaxCoalgebra.{u}) :
    forgetColaxCoalgebra.obj X = X.obj := rfl

@[simp] lemma forgetColaxCoalgebra_map {X Y : ColaxCoalgebra.{u}} (F : X ⟶ Y) :
    forgetColaxCoalgebra.map F = F.hom := rfl

/-- A colax $\mathscr{D}$-coalgebra is strict when its counit and comultiplication 2-cells are
identities (up to `eqToHom`). -/
def ColaxCoalgebra.IsStrict (X : ColaxCoalgebra.{u}) : Prop :=
  ∃ (hc : X.coact ≫ counitTrans.app X.obj = 𝟙 X.obj)
    (hm : X.coact ≫ comulTrans.app X.obj = X.coact ≫ commaComonadTwoFunctor.map X.coact),
    X.counitCell = eqToHom hc ∧ X.comulCell = eqToHom hm

lemma ColaxCoalgebra.isStrict_iff (X : ColaxCoalgebra.{u}) :
    X.IsStrict ↔
      ∃ (hc : X.coact ≫ counitTrans.app X.obj = 𝟙 X.obj)
        (hm : X.coact ≫ comulTrans.app X.obj = X.coact ≫ commaComonadTwoFunctor.map X.coact),
        X.counitCell = eqToHom hc ∧ X.comulCell = eqToHom hm :=
  Iff.rfl

/-- Every cofree colax $\mathscr{D}$-coalgebra is strict. -/
theorem cofreeColaxCoalgebra_isStrict (G : CatColaxSq.{u}) :
    (cofreeColaxCoalgebra G).IsStrict :=
  ⟨comul_counit_left_eq G, (comul_coassoc_eq G).symm, rfl, rfl⟩

/-- A morphism of colax $\mathscr{D}$-coalgebras is strict when its 2-cell component is an
identity (up to `eqToHom`). -/
def ColaxCoalgebraHom.IsStrict {X Y : ColaxCoalgebra.{u}} (F : ColaxCoalgebraHom X Y) : Prop :=
  ∃ h : X.coact ≫ commaComonadTwoFunctor.map F.hom = F.hom ≫ Y.coact, F.cell = eqToHom h

lemma ColaxCoalgebraHom.isStrict_iff {X Y : ColaxCoalgebra.{u}} (F : ColaxCoalgebraHom X Y) :
    F.IsStrict ↔
      ∃ h : X.coact ≫ commaComonadTwoFunctor.map F.hom = F.hom ≫ Y.coact, F.cell = eqToHom h :=
  Iff.rfl

/-- Constructor for strict morphisms between strict colax $\mathscr{D}$-coalgebras. -/
noncomputable def ColaxCoalgebraHom.mkStrict {X Y : ColaxCoalgebra.{u}}
    (hX : X.IsStrict) (hY : Y.IsStrict) (hom : X.obj ⟶ Y.obj)
    (h : X.coact ≫ commaComonadTwoFunctor.map hom = hom ≫ Y.coact) :
    ColaxCoalgebraHom X Y where
  hom := hom
  cell := eqToHom h
  counit_comm := by
    rcases hX with ⟨_, _, hXc, _⟩
    rcases hY with ⟨_, _, hYc, _⟩
    rw [hXc, hYc]
    simp only [whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]
  comul_comm := by
    rcases hX with ⟨_, _, _, hXm⟩
    rcases hY with ⟨_, _, _, hYm⟩
    rw [hXm, hYm, d_map₂_eqToHom]
    simp only [whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

@[simp] lemma ColaxCoalgebraHom.mkStrict_hom {X Y : ColaxCoalgebra.{u}}
    (hX : X.IsStrict) (hY : Y.IsStrict) (hom : X.obj ⟶ Y.obj)
    (h : X.coact ≫ commaComonadTwoFunctor.map hom = hom ≫ Y.coact) :
    (ColaxCoalgebraHom.mkStrict hX hY hom h).hom = hom := rfl

@[simp] lemma ColaxCoalgebraHom.mkStrict_cell {X Y : ColaxCoalgebra.{u}}
    (hX : X.IsStrict) (hY : Y.IsStrict) (hom : X.obj ⟶ Y.obj)
    (h : X.coact ≫ commaComonadTwoFunctor.map hom = hom ≫ Y.coact) :
    (ColaxCoalgebraHom.mkStrict hX hY hom h).cell = eqToHom h := rfl

lemma ColaxCoalgebraHom.mkStrict_isStrict {X Y : ColaxCoalgebra.{u}}
    (hX : X.IsStrict) (hY : Y.IsStrict) (hom : X.obj ⟶ Y.obj)
    (h : X.coact ≫ commaComonadTwoFunctor.map hom = hom ≫ Y.coact) :
    (ColaxCoalgebraHom.mkStrict hX hY hom h).IsStrict :=
  ⟨h, rfl⟩

private lemma eqToHom_strict_comp_cell {B : Type*} [Bicategory B] [Bicategory.Strict B]
    (D : StrictPseudofunctor B B) {x y z : B}
    (cx : x ⟶ D.obj x) (cy : y ⟶ D.obj y) (cz : z ⟶ D.obj z)
    {f₁ : x ⟶ y} {f₂ : y ⟶ z} {f₁₂ : x ⟶ z} (hcomp : f₁₂ = f₁ ≫ f₂)
    (h₁ : cx ≫ D.map f₁ = f₁ ≫ cy) (h₂ : cy ≫ D.map f₂ = f₂ ≫ cz)
    (h₁₂ : cx ≫ D.map f₁₂ = f₁₂ ≫ cz) :
    eqToHom congr(cx ≫ D.map $hcomp.symm) ≫ eqToHom h₁₂ =
      (eqToHom (by rw [D.map_comp, ← Category.assoc]) ≫
        (eqToHom h₁ ▷ D.map f₂) ≫
        eqToHom (Category.assoc f₁ cy (D.map f₂)) ≫
        (f₁ ◁ eqToHom h₂) ≫
        eqToHom (Category.assoc f₁ f₂ cz).symm) ≫
      eqToHom congr($hcomp.symm ≫ cz) := by
  simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]

/-- Cofree colax $\mathscr{D}$-coalgebra functor from $\mathscr{Cat}^2_c$ into colax
$\mathscr{D}$-coalgebras. -/
noncomputable def cofreeColaxCoalgebraFunctor : CatColaxSq.{u} ⥤ ColaxCoalgebra.{u} where
  obj := cofreeColaxCoalgebra
  map {G U} f :=
    ColaxCoalgebraHom.mkStrict
      (cofreeColaxCoalgebra_isStrict G) (cofreeColaxCoalgebra_isStrict U)
      (commaComonadTwoFunctor.map f) (comulTrans.naturality f).symm
  map_id G := by
    refine ColaxCoalgebraHom.ext_heq (d_map_id G) ?_
    exact (eqToHom_trans _ (comul_naturality_eq (𝟙 G)).symm).trans
      (eqToHom_trans (by
        change comulTrans.app G ≫ commaComonadTwoFunctor.map (𝟙 (commaComonadTwoFunctor.obj G)) =
          𝟙 (commaComonadTwoFunctor.obj G) ≫ comulTrans.app G
        rw [d_map_id, Category.comp_id, Category.id_comp]) _).symm
  map_comp {G U W} f g := by
    refine ColaxCoalgebraHom.ext_heq (d_map_comp f g) ?_
    exact eqToHom_strict_comp_cell commaComonadTwoFunctor
      (comulTrans.app G) (comulTrans.app U) (comulTrans.app W) (d_map_comp f g)
      (comul_naturality_eq f).symm (comul_naturality_eq g).symm (comul_naturality_eq (f ≫ g)).symm

@[simp] lemma cofreeColaxCoalgebraFunctor_obj (G : CatColaxSq.{u}) :
    cofreeColaxCoalgebraFunctor.obj G = cofreeColaxCoalgebra G := rfl

@[simp] lemma cofreeColaxCoalgebraFunctor_map_hom {G U : CatColaxSq.{u}} (f : G ⟶ U) :
    (cofreeColaxCoalgebraFunctor.map f).hom = commaComonadTwoFunctor.map f := rfl

/-- Canonical strict morphism from a strict colax $\mathscr{D}$-coalgebra $X$ into the cofree
colax $\mathscr{D}$-coalgebra on $G$ induced by a 1-cell $f : X.\mathrm{obj} \to G$. -/
noncomputable def cofreeColaxCoalgebra_lift {X : ColaxCoalgebra.{u}} (hX : X.IsStrict)
    {G : CatColaxSq.{u}} (f : X.obj ⟶ G) :
    ColaxCoalgebraHom X (cofreeColaxCoalgebra G) :=
  ColaxCoalgebraHom.mkStrict hX (cofreeColaxCoalgebra_isStrict G)
    (X.coact ≫ commaComonadTwoFunctor.map f) (by
      rcases hX with ⟨_, hmX, _, _⟩
      change X.coact ≫ commaComonadTwoFunctor.map (X.coact ≫ commaComonadTwoFunctor.map f) =
        (X.coact ≫ commaComonadTwoFunctor.map f) ≫ comulTrans.app G
      rw [d_map_comp, ← Category.assoc, ← hmX, Category.assoc, ← comul_naturality_eq f,
        ← Category.assoc])

@[simp] lemma cofreeColaxCoalgebra_lift_hom {X : ColaxCoalgebra.{u}} (hX : X.IsStrict)
    {G : CatColaxSq.{u}} (f : X.obj ⟶ G) :
    (cofreeColaxCoalgebra_lift hX f).hom = X.coact ≫ commaComonadTwoFunctor.map f := rfl

lemma cofreeColaxCoalgebra_lift_isStrict {X : ColaxCoalgebra.{u}} (hX : X.IsStrict)
    {G : CatColaxSq.{u}} (f : X.obj ⟶ G) :
    (cofreeColaxCoalgebra_lift hX f).IsStrict :=
  ColaxCoalgebraHom.mkStrict_isStrict hX (cofreeColaxCoalgebra_isStrict G) _ _

lemma cofreeColaxCoalgebra_lift_counit {X : ColaxCoalgebra.{u}} (hX : X.IsStrict)
    {G : CatColaxSq.{u}} (f : X.obj ⟶ G) :
    (cofreeColaxCoalgebra_lift hX f).hom ≫ counitTrans.app G = f := by
  rw [cofreeColaxCoalgebra_lift_hom]
  change (X.coact ≫ commaComonadTwoFunctor.map f) ≫ counitTrans.app G = f
  rcases hX with ⟨hcX, _, _, _⟩
  rw [Category.assoc, counit_naturality_eq, ← Category.assoc, hcX, Category.id_comp]

/-- Universal property of the cofree colax $\mathscr{D}$-coalgebra: any 1-cell
$f : X.\mathrm{obj} \to G$ from a strict coalgebra $X$ lifts uniquely along
$\delta_G : \mathscr{D}(G) \to G$ to a strict morphism $X \to \mathrm{cofree}(G)$. -/
theorem cofreeColaxCoalgebra_universal {X : ColaxCoalgebra.{u}} (hX : X.IsStrict)
    {G : CatColaxSq.{u}} (f : X.obj ⟶ G) :
    ∃! F : ColaxCoalgebraHom X (cofreeColaxCoalgebra G),
      F.IsStrict ∧ F.hom ≫ counitTrans.app G = f := by
  refine ⟨cofreeColaxCoalgebra_lift hX f,
    ⟨cofreeColaxCoalgebra_lift_isStrict hX f, cofreeColaxCoalgebra_lift_counit hX f⟩, ?_⟩
  rintro F ⟨⟨hF, hFcell⟩, hFcounit⟩
  have hhom : F.hom = (cofreeColaxCoalgebra_lift hX f).hom := by
    let g : X.obj ⟶ commaComonadTwoFunctor.obj G := F.hom
    have hF' : X.coact ≫ commaComonadTwoFunctor.map g = g ≫ comulTrans.app G := hF
    have hFc' : g ≫ counitTrans.app G = f := hFcounit
    change g = X.coact ≫ commaComonadTwoFunctor.map f
    rw [← hFc', d_map_comp, ← Category.assoc, hF', Category.assoc, comul_counit_right_eq,
      Category.comp_id]
  refine ColaxCoalgebraHom.ext_heq hhom ?_
  rcases cofreeColaxCoalgebra_lift_isStrict hX f with ⟨_, hlift⟩
  rw [hFcell, hlift]
  simp only [eqToHom_trans]

/-- A colax $\mathscr{D}$-coalgebra is a *pseudo* $\mathscr{D}$-coalgebra when both its counit
2-cell $\bm{\zeta}$ and its comultiplication 2-cell $\bm{\theta}$ are isomorphisms in the
hom-categories of $\mathscr{Cat}^2_c$. -/
def ColaxCoalgebra.IsPseudo (X : ColaxCoalgebra.{u}) : Prop :=
  IsIso X.counitCell ∧ IsIso X.comulCell

@[simp] lemma ColaxCoalgebra.isPseudo_iff (X : ColaxCoalgebra.{u}) :
    X.IsPseudo ↔ IsIso X.counitCell ∧ IsIso X.comulCell :=
  Iff.rfl

/-- Every strict $\mathscr{D}$-coalgebra is a pseudo $\mathscr{D}$-coalgebra. -/
theorem ColaxCoalgebra.IsStrict.isPseudo {X : ColaxCoalgebra.{u}} (hX : X.IsStrict) :
    X.IsPseudo := by
  rcases hX with ⟨_, _, hc, hm⟩
  rw [ColaxCoalgebra.isPseudo_iff, hc, hm]
  exact ⟨inferInstance, inferInstance⟩

/-- Every cofree colax $\mathscr{D}$-coalgebra is a pseudo $\mathscr{D}$-coalgebra. -/
theorem cofreeColaxCoalgebra_isPseudo (G : CatColaxSq.{u}) :
    (cofreeColaxCoalgebra G).IsPseudo :=
  (cofreeColaxCoalgebra_isStrict G).isPseudo

/-- A *lax* $\mathscr{D}$-coalgebra, obtained from `ColaxCoalgebra` by reversing the directions of
the counit 2-cell $\bm{\zeta} : \iota_G \Rightarrow \delta_G \mathbf{F}_G$ and the
comultiplication 2-cell
$\bm{\theta} : \mathscr{D}(\mathbf{F}_G)\mathbf{F}_G \Rightarrow \xi_G \mathbf{F}_G$. -/
structure LaxCoalgebra : Type (u + 1) where
  /-- Underlying functor $G : \mathscr{A} \to \mathscr{X}$ in $\mathscr{Cat}^2_c$. -/
  obj : CatColaxSq.{u}
  /-- Coaction 1-cell $\mathbf{F}_G : G \to \mathscr{D}(G)$. -/
  coact : obj ⟶ commaComonadTwoFunctor.obj obj
  /-- Reversed counit 2-cell $\bm{\zeta} : \iota_G \Rightarrow \delta_G \mathbf{F}_G$. -/
  counitCell : 𝟙 obj ⟶ coact ≫ counitTrans.app obj
  /-- Reversed comultiplication 2-cell
  $\bm{\theta} : \mathscr{D}(\mathbf{F}_G)\mathbf{F}_G \Rightarrow \xi_G \mathbf{F}_G$. -/
  comulCell : coact ≫ commaComonadTwoFunctor.map coact ⟶ coact ≫ comulTrans.app obj
  /-- Left counit identity for a lax $\mathscr{D}$-coalgebra. -/
  left_identity :
      (counitCell ▷ coact) ≫
        eqToHom (by rw [Category.assoc, ← counit_naturality_eq, ← Category.assoc]) ≫
        (comulCell ▷ counitTrans.app (commaComonadTwoFunctor.obj obj)) =
      eqToHom (by
        rw [Category.id_comp, Category.assoc, comul_counit_left_eq, Category.comp_id]) := by
    cat_disch
  /-- Right counit identity for a lax $\mathscr{D}$-coalgebra. -/
  right_identity :
      (coact ◁ commaComonadTwoFunctor.map₂ counitCell) ≫
        eqToHom (by rw [commaComonadTwoFunctor.map_comp, ← Category.assoc]) ≫
        (comulCell ▷ commaComonadTwoFunctor.map (counitTrans.app obj)) =
      eqToHom (by
        rw [commaComonadTwoFunctor.map_id, Category.assoc, comul_counit_right_eq]) := by
    cat_disch
  /-- Coassociativity identity for a lax $\mathscr{D}$-coalgebra. -/
  coassoc :
      (coact ◁ commaComonadTwoFunctor.map₂ comulCell) ≫
        eqToHom (by rw [commaComonadTwoFunctor.map_comp, ← Category.assoc]) ≫
        (comulCell ▷ commaComonadTwoFunctor.map (comulTrans.app obj)) =
      eqToHom (by rw [commaComonadTwoFunctor.map_comp, ← Category.assoc]) ≫
        (comulCell ▷ commaComonadTwoFunctor.map (commaComonadTwoFunctor.map coact)) ≫
        eqToHom (by rw [Category.assoc, ← comul_naturality_eq, ← Category.assoc]) ≫
        (comulCell ▷ comulTrans.app (commaComonadTwoFunctor.obj obj)) ≫
        eqToHom (by rw [Category.assoc, ← comul_coassoc_eq, ← Category.assoc]) := by
    cat_disch

/-- Cofree lax $\mathscr{D}$-coalgebra on an object $G$ of $\mathscr{Cat}^2_c$, witnessing
non-vacuity of `LaxCoalgebra` on arbitrary functors. -/
noncomputable def cofreeLaxCoalgebra (G : CatColaxSq.{u}) : LaxCoalgebra.{u} where
  obj := commaComonadTwoFunctor.obj G
  coact := comulTrans.app G
  counitCell := eqToHom (comul_counit_left_eq G).symm
  comulCell := eqToHom (comul_coassoc_eq G)
  left_identity := by simp only [eqToHom_whiskerRight, eqToHom_trans]
  right_identity := by
    rw [d_map₂_eqToHom]
    simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]
  coassoc := by
    rw [d_map₂_eqToHom]
    simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]

@[simp] lemma cofreeLaxCoalgebra_obj (G : CatColaxSq.{u}) :
    (cofreeLaxCoalgebra G).obj = commaComonadTwoFunctor.obj G := rfl

@[simp] lemma cofreeLaxCoalgebra_coact (G : CatColaxSq.{u}) :
    (cofreeLaxCoalgebra G).coact = comulTrans.app G := rfl

end Papers.arxiv_2505_00682
