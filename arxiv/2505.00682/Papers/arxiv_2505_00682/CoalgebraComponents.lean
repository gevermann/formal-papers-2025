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

public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Papers.arxiv_2505_00682.ColaxCoalgebra

/-!
# Component Equations and Induced Comonads of a Colax D-Coalgebra

This module formalizes the componentwise decomposition of a colax $\mathscr{D}$-coalgebra from
Igor Baković, *"Comma 2-comonad I: Eilenberg-Moore 2-category of colax coalgebras"*
(`arXiv:2505.00682`, Section 2, lines 570–1598):

1. The Eilenberg-Moore (`emAdjunction`) and co-Kleisli (`cokleisliAdjunction`) adjunctions of a
   comonad, with explicit co-Kleisli identity and composition characterizations
   (`cokleisli_id_def`, `cokleisli_comp_def`).
2. Explicit extraction of the component functors $(C, K, H, Q)$, natural transformations
   $(\eta, \chi, \omega, \varepsilon, \zeta^1, \zeta^0)$, and eight $\theta^{ijk}$ 2-cells of a
   colax $\mathscr{D}$-coalgebra.
3. All coherence, counit, compatibility, and coassociativity equations (`eta_eps_eq_omega_chi`,
   `omega_chi_zeta0_eq_zeta1`, `theta1eq1`–`theta1eq4`, `theta0eq1`–`theta0eq4`,
   `thetaAcompeq1`–`thetaAcompeq4`, `leftuniteqX1`–`rightuniteqA2`, `thetaX000`–`thetaX111`,
   `thetaA000`–`thetaA111`).
4. The eight induced categorical structures: comonads `codComonad` and `domComonad`, coalgebras
   `kleisliRightCoalgebra` and `domEndoCoalgebra`, and coalgebra morphisms
   `theta101CoalgebraHom`, `theta001CoalgebraHom`, `theta110CoalgebraHom`, and
   `theta010CoalgebraHom`.

## Main declarations

- `Papers.arxiv_2505_00682.emAdjunction`, `Papers.arxiv_2505_00682.cokleisliAdjunction`:
  Eilenberg-Moore and co-Kleisli adjunctions of a comonad.
- `Papers.arxiv_2505_00682.ColaxCoalgebra.codComonad`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.domComonad`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.kleisliRightCoalgebra`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.domEndoCoalgebra`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.theta101CoalgebraHom`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.theta001CoalgebraHom`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.theta110CoalgebraHom`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.theta010CoalgebraHom`: induced comonad and coalgebra
  decompositions.

## Source correspondence

- Section 2 (`TACCO2.tex`, lines 570–1598):
  - `\label{colaxcoh}`, `\label{zetacomp}`: `ColaxCoalgebra.eta_eps_eq_omega_chi`,
    `ColaxCoalgebra.omega_chi_zeta0_eq_zeta1`
  - `\label{theta1eq1}`–`\label{theta1eq4}`: `ColaxCoalgebra.theta1eq1`–`ColaxCoalgebra.theta1eq4`
  - `\label{theta0eq1}`–`\label{theta0eq4}`: `ColaxCoalgebra.theta0eq1`–`ColaxCoalgebra.theta0eq4`
  - `\label{thetaAcompeq1}`–`\label{thetaAcompeq4}`:
    `ColaxCoalgebra.thetaAcompeq1`–`ColaxCoalgebra.thetaAcompeq4`
  - `\label{leftuniteqX1}`–`\label{leftuniteqA2}`:
    `ColaxCoalgebra.leftuniteqX1`–`ColaxCoalgebra.leftuniteqA2`
  - `\label{rightuniteqX1}`–`\label{rightuniteqA2}`:
    `ColaxCoalgebra.rightuniteqX1`–`ColaxCoalgebra.rightuniteqA2`
  - `\label{thetaX000}`–`\label{thetaX111}`:
    `ColaxCoalgebra.thetaX000`–`ColaxCoalgebra.thetaX111`
  - `\label{thetaA000}`–`\label{thetaA111}`:
    `ColaxCoalgebra.thetaA000`–`ColaxCoalgebra.thetaA111`
  - `\label{EM}`, `\label{Kleislimorphism2}`:
    `emAdjunction`, `cokleisli_comp_def`, `cokleisliAdjunction`,
    `cokleisli_toCokleisli_map`, `cokleisli_fromCokleisli_map`
  - Lines 1539–1597: `ColaxCoalgebra.codComonad`, `ColaxCoalgebra.domComonad`,
    `ColaxCoalgebra.kleisliRightCoalgebra`, `ColaxCoalgebra.domEndoCoalgebra`,
    `ColaxCoalgebra.theta101CoalgebraHom`, `ColaxCoalgebra.theta001CoalgebraHom`,
    `ColaxCoalgebra.theta110CoalgebraHom`, `ColaxCoalgebra.theta010CoalgebraHom`

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2505_00682

open CategoryTheory CategoryTheory.Bicategory CatColaxSq

universe v₁ u₁ u

/-! ### Private component projection helpers -/

private lemma hom2_bottom_map_eq3 {G U : CatColaxSq.{u}} {D : Type u} [Category.{u} D]
    (P : U.cod ⥤ D) {f g h k : G ⟶ U}
    {α : f ⟶ g} {β : h ⟶ k} {h₁ : g = h} {h₂ : f = k}
    (he : α ≫ eqToHom h₁ ≫ β = eqToHom h₂) (X : G.cod) :
    P.map (α.bottom.app X) ≫ eqToHom (congrArg (fun m ↦ P.obj (m.bottom.obj X)) h₁) ≫
        P.map (β.bottom.app X) =
      eqToHom (congrArg (fun m ↦ P.obj (m.bottom.obj X)) h₂) := by
  cases h₁
  cases h₂
  simpa using congrArg (fun η : f ⟶ f ↦ P.map (η.bottom.app X)) he

private lemma hom2_top_map_eq3 {G U : CatColaxSq.{u}} {D : Type u} [Category.{u} D]
    (P : U.dom ⥤ D) {f g h k : G ⟶ U}
    {α : f ⟶ g} {β : h ⟶ k} {h₁ : g = h} {h₂ : f = k}
    (he : α ≫ eqToHom h₁ ≫ β = eqToHom h₂) (A : G.dom) :
    P.map (α.top.app A) ≫ eqToHom (congrArg (fun m ↦ P.obj (m.top.obj A)) h₁) ≫
        P.map (β.top.app A) =
      eqToHom (congrArg (fun m ↦ P.obj (m.top.obj A)) h₂) := by
  cases h₁
  cases h₂
  simpa using congrArg (fun η : f ⟶ f ↦ P.map (η.top.app A)) he

private lemma hom2_bottom_map_eq5 {G U : CatColaxSq.{u}} {D : Type u} [Category.{u} D]
    (P : U.cod ⥤ D) {f g h k p q r s : G ⟶ U}
    {α : f ⟶ g} {β : h ⟶ k} {γ₁ : p ⟶ q} {γ₂ : r ⟶ s}
    {h₁ : g = h} {h₂ : f = p} {h₃ : q = r} {h₄ : s = k}
    (he : α ≫ eqToHom h₁ ≫ β = eqToHom h₂ ≫ γ₁ ≫ eqToHom h₃ ≫ γ₂ ≫ eqToHom h₄) (X : G.cod) :
    P.map (α.bottom.app X) ≫ eqToHom (congrArg (fun m ↦ P.obj (m.bottom.obj X)) h₁) ≫
        P.map (β.bottom.app X) =
      eqToHom (congrArg (fun m ↦ P.obj (m.bottom.obj X)) h₂) ≫ P.map (γ₁.bottom.app X) ≫
        eqToHom (congrArg (fun m ↦ P.obj (m.bottom.obj X)) h₃) ≫ P.map (γ₂.bottom.app X) ≫
        eqToHom (congrArg (fun m ↦ P.obj (m.bottom.obj X)) h₄) := by
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  simpa using congrArg (fun η : f ⟶ k ↦ P.map (η.bottom.app X)) he

private lemma hom2_top_map_eq5 {G U : CatColaxSq.{u}} {D : Type u} [Category.{u} D]
    (P : U.dom ⥤ D) {f g h k p q r s : G ⟶ U}
    {α : f ⟶ g} {β : h ⟶ k} {γ₁ : p ⟶ q} {γ₂ : r ⟶ s}
    {h₁ : g = h} {h₂ : f = p} {h₃ : q = r} {h₄ : s = k}
    (he : α ≫ eqToHom h₁ ≫ β = eqToHom h₂ ≫ γ₁ ≫ eqToHom h₃ ≫ γ₂ ≫ eqToHom h₄) (A : G.dom) :
    P.map (α.top.app A) ≫ eqToHom (congrArg (fun m ↦ P.obj (m.top.obj A)) h₁) ≫
        P.map (β.top.app A) =
      eqToHom (congrArg (fun m ↦ P.obj (m.top.obj A)) h₂) ≫ P.map (γ₁.top.app A) ≫
        eqToHom (congrArg (fun m ↦ P.obj (m.top.obj A)) h₃) ≫ P.map (γ₂.top.app A) ≫
        eqToHom (congrArg (fun m ↦ P.obj (m.top.obj A)) h₄) := by
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  simpa using congrArg (fun η : f ⟶ k ↦ P.map (η.top.app A)) he

private lemma comp_eqToHom_id {D : Type u} [Category.{u} D] {x y : D}
    {f : x ⟶ y} {g : y ⟶ x} {h₁ : y = y} {h₂ : x = x}
    (H : f ≫ eqToHom h₁ ≫ g = eqToHom h₂) : f ≫ g = 𝟙 x := by
  simpa using H

private lemma comp_eqToHom_coassoc {D : Type u} [Category.{u} D] {x y z w : D}
    {a : x ⟶ y} {b : y ⟶ w} {c₁ : x ⟶ z} {c₂ : z ⟶ w}
    {h₁ : y = y} {h₂ : x = x} {h₃ : z = z} {h₄ : w = w}
    (H : a ≫ eqToHom h₁ ≫ b = eqToHom h₂ ≫ c₁ ≫ eqToHom h₃ ≫ c₂ ≫ eqToHom h₄) :
    c₁ ≫ c₂ = a ≫ b := by
  simpa using H.symm

/-! ### Eilenberg-Moore and co-Kleisli adjunctions -/

/-- Eilenberg-Moore adjunction $U^C \dashv F^C$ between the forgetful functor
`Comonad.forget C` and the cofree coalgebra functor `Comonad.cofree C`. -/
def emAdjunction {X : Type u₁} [Category.{v₁} X] (C : Comonad X) :
    Comonad.forget C ⊣ Comonad.cofree C :=
  Comonad.adj C

@[simp] lemma emAdjunction_unit_app_f {X : Type u₁} [Category.{v₁} X] (C : Comonad X)
    (Y : C.Coalgebra) : ((emAdjunction C).unit.app Y).f = Y.a := by
  simp [emAdjunction]

@[simp] lemma emAdjunction_counit_app {X : Type u₁} [Category.{v₁} X] (C : Comonad X) (x : X) :
    (emAdjunction C).counit.app x = C.ε.app x := by
  simp [emAdjunction]

/-- Explicit identity morphism in the co-Kleisli category `Cokleisli C` of a comonad `C`. -/
lemma cokleisli_id_def {X : Type u₁} [Category.{v₁} X] (C : Comonad X) (x : Cokleisli C) :
    (𝟙 x : x ⟶ x).of = C.ε.app x.of := rfl

/-- Explicit composition law in the co-Kleisli category `Cokleisli C` of a comonad `C`. -/
lemma cokleisli_comp_def {X : Type u₁} [Category.{v₁} X] (C : Comonad X)
    {x y z : Cokleisli C} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).of = C.δ.app x.of ≫ C.map f.of ≫ g.of :=
  Category.assoc _ _ _

/-- Co-Kleisli adjunction $U_C \dashv F_C$ between `Cokleisli.Adjunction.fromCokleisli C` and
`Cokleisli.Adjunction.toCokleisli C`. -/
def cokleisliAdjunction {X : Type u₁} [Category.{v₁} X] (C : Comonad X) :
    Cokleisli.Adjunction.fromCokleisli C ⊣ Cokleisli.Adjunction.toCokleisli C :=
  Cokleisli.Adjunction.adj C

/-- Action of the cofree co-Kleisli functor $F_C$ on morphisms: sends $f : X \to Y$ to
$f \circ \varepsilon_X : C(X) \to Y$. -/
lemma cokleisli_toCokleisli_map {X : Type u₁} [Category.{v₁} X] (C : Comonad X)
    {x y : X} (f : x ⟶ y) :
    ((Cokleisli.Adjunction.toCokleisli C).map f).of = C.ε.app x ≫ f := rfl

/-- Action of the forgetful co-Kleisli functor $U_C$ on morphisms: sends a co-Kleisli morphism
$\widetilde{f} : C(X) \to Y$ to $C(\widetilde{f}) \circ \delta_X : C(X) \to C(Y)$. -/
lemma cokleisli_fromCokleisli_map {X : Type u₁} [Category.{v₁} X] (C : Comonad X)
    {x y : Cokleisli C} (f : x ⟶ y) :
    (Cokleisli.Adjunction.fromCokleisli C).map f = C.δ.app x.of ≫ C.map f.of := rfl

@[simp] lemma cokleisliAdjunction_counit_app {X : Type u₁} [Category.{v₁} X] (C : Comonad X)
    (x : X) : (cokleisliAdjunction C).counit.app x = C.ε.app x := by
  simp [cokleisliAdjunction, Cokleisli.Adjunction.adj]

@[simp] lemma cokleisliAdjunction_unit_app {X : Type u₁} [Category.{v₁} X] (C : Comonad X)
    (x : Cokleisli C) : ((cokleisliAdjunction C).unit.app x).of = 𝟙 (C.obj x.of) := by
  simp [cokleisliAdjunction, Cokleisli.Adjunction.adj]

/-! ### Component extraction and equations for colax D-coalgebras -/

namespace ColaxCoalgebra

variable (c : ColaxCoalgebra.{u})

/-- Endofunctor $C : \mathscr{X} \to \mathscr{X}$ on the codomain category. -/
noncomputable def codEndo : c.obj.cod ⥤ c.obj.cod :=
  c.coact.bottom ⋙ Comma.fst (𝟭 c.obj.cod) c.obj.functor

/-- Functor $K : \mathscr{X} \to \mathscr{A}$ extracted from $\mathbf{F}_1 = (C, \eta, K)$. -/
noncomputable def kleisliRight : c.obj.cod ⥤ c.obj.dom :=
  c.coact.bottom ⋙ Comma.snd (𝟭 c.obj.cod) c.obj.functor

/-- Functor $H : \mathscr{A} \to \mathscr{X}$ extracted from $\mathbf{F}_0 = (H, \chi, Q)$. -/
noncomputable def domEndo : c.obj.dom ⥤ c.obj.cod :=
  c.coact.top ⋙ Comma.fst (𝟭 c.obj.cod) c.obj.functor

/-- Endofunctor $Q : \mathscr{A} \to \mathscr{A}$ on the domain category. -/
noncomputable def domComonadEndo : c.obj.dom ⥤ c.obj.dom :=
  c.coact.top ⋙ Comma.snd (𝟭 c.obj.cod) c.obj.functor

lemma codEndo_def : c.codEndo = c.coact.bottom ⋙ Comma.fst (𝟭 c.obj.cod) c.obj.functor := rfl

lemma kleisliRight_def :
    c.kleisliRight = c.coact.bottom ⋙ Comma.snd (𝟭 c.obj.cod) c.obj.functor := rfl

lemma domEndo_def : c.domEndo = c.coact.top ⋙ Comma.fst (𝟭 c.obj.cod) c.obj.functor := rfl

lemma domComonadEndo_def :
    c.domComonadEndo = c.coact.top ⋙ Comma.snd (𝟭 c.obj.cod) c.obj.functor := rfl

lemma codEndo_obj (X : c.obj.cod) :
    c.codEndo.obj X = (c.coact.bottom.obj X : Comma (𝟭 c.obj.cod) c.obj.functor).left := rfl

lemma codEndo_map {X Y : c.obj.cod} (f : X ⟶ Y) :
    c.codEndo.map f = catCommaLeft (c.coact.bottom.map f) := rfl

lemma kleisliRight_obj (X : c.obj.cod) :
    c.kleisliRight.obj X =
      (c.coact.bottom.obj X : Comma (𝟭 c.obj.cod) c.obj.functor).right := rfl

lemma kleisliRight_map {X Y : c.obj.cod} (f : X ⟶ Y) :
    c.kleisliRight.map f = catCommaRight (c.coact.bottom.map f) := rfl

lemma domEndo_obj (A : c.obj.dom) :
    c.domEndo.obj A = (c.coact.top.obj A : Comma (𝟭 c.obj.cod) c.obj.functor).left := rfl

lemma domEndo_map {A B : c.obj.dom} (u : A ⟶ B) :
    c.domEndo.map u = catCommaLeft (c.coact.top.map u) := rfl

lemma domComonadEndo_obj (A : c.obj.dom) :
    c.domComonadEndo.obj A =
      (c.coact.top.obj A : Comma (𝟭 c.obj.cod) c.obj.functor).right := rfl

lemma domComonadEndo_map {A B : c.obj.dom} (u : A ⟶ B) :
    c.domComonadEndo.map u = catCommaRight (c.coact.top.map u) := rfl

/-- Natural transformation $\eta : C \Rightarrow G K$ (also written $\varrho$ in the source)
extracted from $\mathbf{F}_1 = (C, \eta, K)$. -/
noncomputable def codUnit : c.codEndo ⟶ c.kleisliRight ⋙ c.obj.functor where
  app X := (c.coact.bottom.obj X : Comma (𝟭 c.obj.cod) c.obj.functor).hom
  naturality _ _ f := (c.coact.bottom.map f).w

lemma codUnit_app (X : c.obj.cod) :
    c.codUnit.app X = (c.coact.bottom.obj X : Comma (𝟭 c.obj.cod) c.obj.functor).hom := rfl

/-- Natural transformation $\chi : H \Rightarrow G Q$ extracted from
$\mathbf{F}_0 = (H, \chi, Q)$. -/
noncomputable def domUnit : c.domEndo ⟶ c.domComonadEndo ⋙ c.obj.functor where
  app A := (c.coact.top.obj A : Comma (𝟭 c.obj.cod) c.obj.functor).hom
  naturality _ _ u := (c.coact.top.map u).w

lemma domUnit_app (A : c.obj.dom) :
    c.domUnit.app A = (c.coact.top.obj A : Comma (𝟭 c.obj.cod) c.obj.functor).hom := rfl

/-- Natural transformation $\omega : C G \Rightarrow H$ extracted from
$\bm{\varphi} = (\omega, \varepsilon)$. -/
noncomputable def omega : c.obj.functor ⋙ c.codEndo ⟶ c.domEndo where
  app A := catCommaLeft (c.coact.natTrans.app A)
  naturality _ _ u := congrArg catCommaLeft (c.coact.natTrans.naturality u)

lemma omega_app (A : c.obj.dom) : c.omega.app A = catCommaLeft (c.coact.natTrans.app A) := rfl

/-- Natural transformation $\varepsilon : K G \Rightarrow Q$ extracted from
$\bm{\varphi} = (\omega, \varepsilon)$. -/
noncomputable def epsilon : c.obj.functor ⋙ c.kleisliRight ⟶ c.domComonadEndo where
  app A := catCommaRight (c.coact.natTrans.app A)
  naturality _ _ u := congrArg catCommaRight (c.coact.natTrans.naturality u)

lemma epsilon_app (A : c.obj.dom) :
    c.epsilon.app A = catCommaRight (c.coact.natTrans.app A) := rfl

/-- Counit natural transformation $\zeta^1 : C \Rightarrow \mathbf{1}_{\mathscr{X}}$. -/
noncomputable def codCounit : c.codEndo ⟶ 𝟭 c.obj.cod where
  app X := c.counitCell.bottom.app X
  naturality _ _ f := c.counitCell.bottom.naturality f

lemma codCounit_app (X : c.obj.cod) : c.codCounit.app X = c.counitCell.bottom.app X := rfl

/-- Counit natural transformation $\zeta^0 : Q \Rightarrow \mathbf{1}_{\mathscr{A}}$. -/
noncomputable def domCounit : c.domComonadEndo ⟶ 𝟭 c.obj.dom where
  app A := c.counitCell.top.app A
  naturality _ _ u := c.counitCell.top.naturality u

lemma domCounit_app (A : c.obj.dom) : c.domCounit.app A = c.counitCell.top.app A := rfl

/-- Coherence square $\chi_A \circ \omega_A = G(\varepsilon_A) \circ \eta_{G(A)}$. -/
@[reassoc]
lemma eta_eps_eq_omega_chi (A : c.obj.dom) :
    c.codUnit.app (c.obj.functor.obj A) ≫ c.obj.functor.map (c.epsilon.app A) =
      c.omega.app A ≫ c.domUnit.app A :=
  (c.coact.natTrans.app A).w.symm

/-- Counit compatibility $G(\zeta^0_A) \circ \chi_A \circ \omega_A = \zeta^1_{G(A)}$. -/
@[reassoc]
lemma omega_chi_zeta0_eq_zeta1 (A : c.obj.dom) :
    c.omega.app A ≫ c.domUnit.app A ≫ c.obj.functor.map (c.domCounit.app A) =
      c.codCounit.app (c.obj.functor.obj A) := by
  have hw :
      (c.omega.app A ≫ c.domUnit.app A) ≫ c.obj.functor.map (c.domCounit.app A) =
        c.codCounit.app (c.obj.functor.obj A) ≫ 𝟙 _ :=
    c.counitCell.w A
  simpa [Category.assoc] using hw

/-- Counit compatibility in terms of $\eta$ and $\varepsilon$:
$G(\zeta^0_A \circ \varepsilon_A) \circ \eta_{G(A)} = \zeta^1_{G(A)}$. -/
@[reassoc]
lemma eta_eps_zeta0_eq_zeta1 (A : c.obj.dom) :
    c.codUnit.app (c.obj.functor.obj A) ≫
        c.obj.functor.map (c.epsilon.app A ≫ c.domCounit.app A) =
      c.codCounit.app (c.obj.functor.obj A) := by
  rw [Functor.map_comp, c.eta_eps_eq_omega_chi_assoc, c.omega_chi_zeta0_eq_zeta1]

/-! #### The eight $\theta$ natural transformations -/

private lemma hc_nat_00 {E : Type u} [Category.{u} E]
    {F : E ⥤ Cat.of (Comma (𝟭 c.obj.cod) c.obj.functor)}
    (θ : F ⋙ unitApp (commaTwoFunctor.obj c.obj) ⟶ F ⋙ commaMap c.coact)
    {x y : E} (m : x ⟶ y) :
    catCommaLeft (F.map m) ≫ catCommaLeft (catCommaLeft (θ.app y)) =
      catCommaLeft (catCommaLeft (θ.app x)) ≫ c.codEndo.map (catCommaLeft (F.map m)) :=
  congrArg (fun k ↦ CommaMorphism.left (CommaMorphism.left k)) (θ.naturality m)

private lemma hc_nat_10 {E : Type u} [Category.{u} E]
    {F : E ⥤ Cat.of (Comma (𝟭 c.obj.cod) c.obj.functor)}
    (θ : F ⋙ unitApp (commaTwoFunctor.obj c.obj) ⟶ F ⋙ commaMap c.coact)
    {x y : E} (m : x ⟶ y) :
    catCommaRight (F.map m) ≫ catCommaRight (catCommaLeft (θ.app y)) =
      catCommaRight (catCommaLeft (θ.app x)) ≫ c.kleisliRight.map (catCommaLeft (F.map m)) :=
  congrArg (fun k ↦ CommaMorphism.right (CommaMorphism.left k)) (θ.naturality m)

private lemma hc_nat_01 {E : Type u} [Category.{u} E]
    {F : E ⥤ Cat.of (Comma (𝟭 c.obj.cod) c.obj.functor)}
    (θ : F ⋙ unitApp (commaTwoFunctor.obj c.obj) ⟶ F ⋙ commaMap c.coact)
    {x y : E} (m : x ⟶ y) :
    catCommaLeft (F.map m) ≫ catCommaLeft (catCommaRight (θ.app y)) =
      catCommaLeft (catCommaRight (θ.app x)) ≫ c.domEndo.map (catCommaRight (F.map m)) :=
  congrArg (fun k ↦ CommaMorphism.left (CommaMorphism.right k)) (θ.naturality m)

private lemma hc_nat_11 {E : Type u} [Category.{u} E]
    {F : E ⥤ Cat.of (Comma (𝟭 c.obj.cod) c.obj.functor)}
    (θ : F ⋙ unitApp (commaTwoFunctor.obj c.obj) ⟶ F ⋙ commaMap c.coact)
    {x y : E} (m : x ⟶ y) :
    catCommaRight (F.map m) ≫ catCommaRight (catCommaRight (θ.app y)) =
      catCommaRight (catCommaRight (θ.app x)) ≫ c.domComonadEndo.map (catCommaRight (F.map m)) :=
  congrArg (fun k ↦ CommaMorphism.right (CommaMorphism.right k)) (θ.naturality m)

/-- Component $\theta^{100} : C \Rightarrow CC$ of $\bm{\theta}^1$. -/
noncomputable def theta100 : c.codEndo ⟶ c.codEndo ⋙ c.codEndo where
  app X := catCommaLeft (catCommaLeft (c.comulCell.bottom.app X))
  naturality _ _ f := by exact c.hc_nat_00 c.comulCell.bottom f

/-- Component $\theta^{110} : K \Rightarrow KC$ of $\bm{\theta}^1$. -/
noncomputable def theta110 : c.kleisliRight ⟶ c.codEndo ⋙ c.kleisliRight where
  app X := catCommaRight (catCommaLeft (c.comulCell.bottom.app X))
  naturality _ _ f := by exact c.hc_nat_10 c.comulCell.bottom f

/-- Component $\theta^{101} : C \Rightarrow HK$ of $\bm{\theta}^1$. -/
noncomputable def theta101 : c.codEndo ⟶ c.kleisliRight ⋙ c.domEndo where
  app X := catCommaLeft (catCommaRight (c.comulCell.bottom.app X))
  naturality _ _ f := by exact c.hc_nat_01 c.comulCell.bottom f

/-- Component $\theta^{111} : K \Rightarrow QK$ of $\bm{\theta}^1$. -/
noncomputable def theta111 : c.kleisliRight ⟶ c.kleisliRight ⋙ c.domComonadEndo where
  app X := catCommaRight (catCommaRight (c.comulCell.bottom.app X))
  naturality _ _ f := by exact c.hc_nat_11 c.comulCell.bottom f

/-- Component $\theta^{000} : H \Rightarrow CH$ of $\bm{\theta}^0$. -/
noncomputable def theta000 : c.domEndo ⟶ c.domEndo ⋙ c.codEndo where
  app A := catCommaLeft (catCommaLeft (c.comulCell.top.app A))
  naturality _ _ u := by exact c.hc_nat_00 c.comulCell.top u

/-- Component $\theta^{010} : Q \Rightarrow KH$ of $\bm{\theta}^0$. -/
noncomputable def theta010 : c.domComonadEndo ⟶ c.domEndo ⋙ c.kleisliRight where
  app A := catCommaRight (catCommaLeft (c.comulCell.top.app A))
  naturality _ _ u := by exact c.hc_nat_10 c.comulCell.top u

/-- Component $\theta^{001} : H \Rightarrow HQ$ of $\bm{\theta}^0$. -/
noncomputable def theta001 : c.domEndo ⟶ c.domComonadEndo ⋙ c.domEndo where
  app A := catCommaLeft (catCommaRight (c.comulCell.top.app A))
  naturality _ _ u := by exact c.hc_nat_01 c.comulCell.top u

/-- Component $\theta^{011} : Q \Rightarrow QQ$ of $\bm{\theta}^0$. -/
noncomputable def theta011 : c.domComonadEndo ⟶ c.domComonadEndo ⋙ c.domComonadEndo where
  app A := catCommaRight (catCommaRight (c.comulCell.top.app A))
  naturality _ _ u := by exact c.hc_nat_11 c.comulCell.top u

lemma theta100_app (X : c.obj.cod) :
    c.theta100.app X = catCommaLeft (catCommaLeft (c.comulCell.bottom.app X)) := rfl

lemma theta110_app (X : c.obj.cod) :
    c.theta110.app X = catCommaRight (catCommaLeft (c.comulCell.bottom.app X)) := rfl

lemma theta101_app (X : c.obj.cod) :
    c.theta101.app X = catCommaLeft (catCommaRight (c.comulCell.bottom.app X)) := rfl

lemma theta111_app (X : c.obj.cod) :
    c.theta111.app X = catCommaRight (catCommaRight (c.comulCell.bottom.app X)) := rfl

lemma theta000_app (A : c.obj.dom) :
    c.theta000.app A = catCommaLeft (catCommaLeft (c.comulCell.top.app A)) := rfl

lemma theta010_app (A : c.obj.dom) :
    c.theta010.app A = catCommaRight (catCommaLeft (c.comulCell.top.app A)) := rfl

lemma theta001_app (A : c.obj.dom) :
    c.theta001.app A = catCommaLeft (catCommaRight (c.comulCell.top.app A)) := rfl

lemma theta011_app (A : c.obj.dom) :
    c.theta011.app A = catCommaRight (catCommaRight (c.comulCell.top.app A)) := rfl

/-! #### Definitional identities from $\bm{\theta}^1$, $\bm{\theta}^0$, and naturality -/

@[reassoc]
lemma theta1eq1 (X : c.obj.cod) :
    c.theta100.app X ≫ c.codUnit.app (c.codEndo.obj X) =
      c.codUnit.app X ≫ c.obj.functor.map (c.theta110.app X) :=
  (c.comulCell.bottom.app X).left.w

@[reassoc]
lemma theta1eq2 (X : c.obj.cod) :
    c.theta101.app X ≫ c.domUnit.app (c.kleisliRight.obj X) =
      c.codUnit.app X ≫ c.obj.functor.map (c.theta111.app X) :=
  (c.comulCell.bottom.app X).right.w

@[reassoc]
lemma theta1eq3 (X : c.obj.cod) :
    c.theta100.app X ≫ c.codEndo.map (c.codUnit.app X) ≫ c.omega.app (c.kleisliRight.obj X) =
      c.theta101.app X :=
  (congrArg CommaMorphism.left (c.comulCell.bottom.app X).w).trans (Category.id_comp _)

@[reassoc]
lemma theta1eq4 (X : c.obj.cod) :
    c.theta110.app X ≫ c.kleisliRight.map (c.codUnit.app X) ≫ c.epsilon.app (c.kleisliRight.obj X) =
      c.theta111.app X :=
  (congrArg CommaMorphism.right (c.comulCell.bottom.app X).w).trans (Category.id_comp _)

@[reassoc]
lemma theta0eq1 (A : c.obj.dom) :
    c.theta000.app A ≫ c.codUnit.app (c.domEndo.obj A) =
      c.domUnit.app A ≫ c.obj.functor.map (c.theta010.app A) :=
  (c.comulCell.top.app A).left.w

@[reassoc]
lemma theta0eq2 (A : c.obj.dom) :
    c.theta001.app A ≫ c.domUnit.app (c.domComonadEndo.obj A) =
      c.domUnit.app A ≫ c.obj.functor.map (c.theta011.app A) :=
  (c.comulCell.top.app A).right.w

@[reassoc]
lemma theta0eq3 (A : c.obj.dom) :
    c.theta000.app A ≫ c.codEndo.map (c.domUnit.app A) ≫ c.omega.app (c.domComonadEndo.obj A) =
      c.theta001.app A :=
  (congrArg CommaMorphism.left (c.comulCell.top.app A).w).trans (Category.id_comp _)

@[reassoc]
lemma theta0eq4 (A : c.obj.dom) :
    c.theta010.app A ≫ c.kleisliRight.map (c.domUnit.app A) ≫
        c.epsilon.app (c.domComonadEndo.obj A) =
      c.theta011.app A :=
  (congrArg CommaMorphism.right (c.comulCell.top.app A).w).trans (Category.id_comp _)

@[reassoc]
lemma thetaAcompeq1 (A : c.obj.dom) :
    c.theta100.app (c.obj.functor.obj A) ≫ c.codEndo.map (c.omega.app A) =
      c.omega.app A ≫ c.theta000.app A := by
  have h :
      c.theta100.app (c.obj.functor.obj A) ≫ (c.codEndo.map (c.omega.app A) ≫ 𝟙 _) =
        (c.omega.app A ≫ 𝟙 _) ≫ c.theta000.app A :=
    (congrArg (fun k ↦ CommaMorphism.left (CommaMorphism.left k)) (c.comulCell.w A)).symm
  simpa using h

@[reassoc]
lemma thetaAcompeq2 (A : c.obj.dom) :
    c.theta110.app (c.obj.functor.obj A) ≫ c.kleisliRight.map (c.omega.app A) =
      c.epsilon.app A ≫ c.theta010.app A := by
  have h :
      c.theta110.app (c.obj.functor.obj A) ≫ (c.kleisliRight.map (c.omega.app A) ≫ 𝟙 _) =
        (c.epsilon.app A ≫ 𝟙 _) ≫ c.theta010.app A :=
    (congrArg (fun k ↦ CommaMorphism.right (CommaMorphism.left k)) (c.comulCell.w A)).symm
  simpa using h

@[reassoc]
lemma thetaAcompeq3 (A : c.obj.dom) :
    c.theta101.app (c.obj.functor.obj A) ≫ c.domEndo.map (c.epsilon.app A) =
      c.omega.app A ≫ c.theta001.app A := by
  have h :
      c.theta101.app (c.obj.functor.obj A) ≫ (c.domEndo.map (c.epsilon.app A) ≫ 𝟙 _) =
        (c.omega.app A ≫ 𝟙 _) ≫ c.theta001.app A :=
    (congrArg (fun k ↦ CommaMorphism.left (CommaMorphism.right k)) (c.comulCell.w A)).symm
  simpa using h

@[reassoc]
lemma thetaAcompeq4 (A : c.obj.dom) :
    c.theta111.app (c.obj.functor.obj A) ≫ c.domComonadEndo.map (c.epsilon.app A) =
      c.epsilon.app A ≫ c.theta011.app A := by
  have h :
      c.theta111.app (c.obj.functor.obj A) ≫ (c.domComonadEndo.map (c.epsilon.app A) ≫ 𝟙 _) =
        (c.epsilon.app A ≫ 𝟙 _) ≫ c.theta011.app A :=
    (congrArg (fun k ↦ CommaMorphism.right (CommaMorphism.right k)) (c.comulCell.w A)).symm
  simpa using h

/-! #### Left and right unit identities -/

@[reassoc]
lemma leftuniteqX1 (X : c.obj.cod) :
    c.theta100.app X ≫ c.codEndo.map (c.codCounit.app X) = 𝟙 (c.codEndo.obj X) :=
  comp_eqToHom_id (hom2_bottom_map_eq3 (Comma.fst (𝟭 c.obj.cod) c.obj.functor) c.left_identity X)

@[reassoc]
lemma leftuniteqX2 (X : c.obj.cod) :
    c.theta110.app X ≫ c.kleisliRight.map (c.codCounit.app X) = 𝟙 (c.kleisliRight.obj X) :=
  comp_eqToHom_id (hom2_bottom_map_eq3 (Comma.snd (𝟭 c.obj.cod) c.obj.functor) c.left_identity X)

@[reassoc]
lemma leftuniteqA1 (A : c.obj.dom) :
    c.theta001.app A ≫ c.domEndo.map (c.domCounit.app A) = 𝟙 (c.domEndo.obj A) :=
  comp_eqToHom_id (hom2_top_map_eq3 (Comma.fst (𝟭 c.obj.cod) c.obj.functor) c.left_identity A)

@[reassoc]
lemma leftuniteqA2 (A : c.obj.dom) :
    c.theta011.app A ≫ c.domComonadEndo.map (c.domCounit.app A) =
      𝟙 (c.domComonadEndo.obj A) :=
  comp_eqToHom_id (hom2_top_map_eq3 (Comma.snd (𝟭 c.obj.cod) c.obj.functor) c.left_identity A)

@[reassoc]
lemma rightuniteqX1 (X : c.obj.cod) :
    c.theta100.app X ≫ c.codCounit.app (c.codEndo.obj X) = 𝟙 (c.codEndo.obj X) :=
  comp_eqToHom_id (hom2_bottom_map_eq3 (Comma.fst (𝟭 c.obj.cod) c.obj.functor) c.right_identity X)

@[reassoc]
lemma rightuniteqX2 (X : c.obj.cod) :
    c.theta111.app X ≫ c.domCounit.app (c.kleisliRight.obj X) = 𝟙 (c.kleisliRight.obj X) :=
  comp_eqToHom_id (hom2_bottom_map_eq3 (Comma.snd (𝟭 c.obj.cod) c.obj.functor) c.right_identity X)

@[reassoc]
lemma rightuniteqA1 (A : c.obj.dom) :
    c.theta000.app A ≫ c.codCounit.app (c.domEndo.obj A) = 𝟙 (c.domEndo.obj A) :=
  comp_eqToHom_id (hom2_top_map_eq3 (Comma.fst (𝟭 c.obj.cod) c.obj.functor) c.right_identity A)

@[reassoc]
lemma rightuniteqA2 (A : c.obj.dom) :
    c.theta011.app A ≫ c.domCounit.app (c.domComonadEndo.obj A) =
      𝟙 (c.domComonadEndo.obj A) :=
  comp_eqToHom_id (hom2_top_map_eq3 (Comma.snd (𝟭 c.obj.cod) c.obj.functor) c.right_identity A)

/-! #### The sixteen coassociativity identities -/

private noncomputable def projFst1 : (commaComonadTwoFunctor.obj c.obj).cod ⥤ c.obj.cod :=
  Comma.fst (𝟭 c.obj.cod) c.obj.functor

private noncomputable def projSnd1 : (commaComonadTwoFunctor.obj c.obj).cod ⥤ c.obj.dom :=
  Comma.snd (𝟭 c.obj.cod) c.obj.functor

private noncomputable def projFst2 :
    (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj)).cod ⥤
      (commaComonadTwoFunctor.obj c.obj).cod :=
  Comma.fst (𝟭 (commaComonadTwoFunctor.obj c.obj).cod) (commaComonadTwoFunctor.obj c.obj).functor

private noncomputable def projSnd2 :
    (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj)).cod ⥤
      (commaComonadTwoFunctor.obj c.obj).cod :=
  Comma.snd (𝟭 (commaComonadTwoFunctor.obj c.obj).cod) (commaComonadTwoFunctor.obj c.obj).functor

private noncomputable def projFst3 :
    (commaComonadTwoFunctor.obj
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj))).cod ⥤
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj)).cod :=
  Comma.fst (𝟭 (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj)).cod)
    (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj)).functor

private noncomputable def projSnd3 :
    (commaComonadTwoFunctor.obj
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj))).cod ⥤
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj)).cod :=
  Comma.snd (𝟭 (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj)).cod)
    (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj)).functor

private noncomputable def projFst3Dom :
    (commaComonadTwoFunctor.obj
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj))).dom ⥤
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj)).cod :=
  c.projFst3

private noncomputable def projSnd3Dom :
    (commaComonadTwoFunctor.obj
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj))).dom ⥤
      (commaComonadTwoFunctor.obj (commaComonadTwoFunctor.obj c.obj)).cod :=
  c.projSnd3

@[reassoc]
lemma thetaX000 (X : c.obj.cod) :
    c.theta100.app X ≫ c.codEndo.map (c.theta100.app X) =
      c.theta100.app X ≫ c.theta100.app (c.codEndo.obj X) :=
  comp_eqToHom_coassoc (hom2_bottom_map_eq5 (c.projFst3 ⋙ c.projFst2 ⋙ c.projFst1) c.coassoc X)

@[reassoc]
lemma thetaX001 (X : c.obj.cod) :
    c.theta100.app X ≫ c.codEndo.map (c.theta101.app X) =
      c.theta101.app X ≫ c.theta000.app (c.kleisliRight.obj X) :=
  comp_eqToHom_coassoc (hom2_bottom_map_eq5 (c.projSnd3 ⋙ c.projFst2 ⋙ c.projFst1) c.coassoc X)

@[reassoc]
lemma thetaX010 (X : c.obj.cod) :
    c.theta101.app X ≫ c.domEndo.map (c.theta110.app X) =
      c.theta100.app X ≫ c.theta101.app (c.codEndo.obj X) :=
  comp_eqToHom_coassoc (hom2_bottom_map_eq5 (c.projFst3 ⋙ c.projSnd2 ⋙ c.projFst1) c.coassoc X)

@[reassoc]
lemma thetaX011 (X : c.obj.cod) :
    c.theta101.app X ≫ c.domEndo.map (c.theta111.app X) =
      c.theta101.app X ≫ c.theta001.app (c.kleisliRight.obj X) :=
  comp_eqToHom_coassoc (hom2_bottom_map_eq5 (c.projSnd3 ⋙ c.projSnd2 ⋙ c.projFst1) c.coassoc X)

@[reassoc]
lemma thetaX100 (X : c.obj.cod) :
    c.theta111.app X ≫ c.domComonadEndo.map (c.theta110.app X) =
      c.theta110.app X ≫ c.theta111.app (c.codEndo.obj X) :=
  comp_eqToHom_coassoc (hom2_bottom_map_eq5 (c.projFst3 ⋙ c.projSnd2 ⋙ c.projSnd1) c.coassoc X)

@[reassoc]
lemma thetaX101 (X : c.obj.cod) :
    c.theta111.app X ≫ c.domComonadEndo.map (c.theta111.app X) =
      c.theta111.app X ≫ c.theta011.app (c.kleisliRight.obj X) :=
  comp_eqToHom_coassoc (hom2_bottom_map_eq5 (c.projSnd3 ⋙ c.projSnd2 ⋙ c.projSnd1) c.coassoc X)

@[reassoc]
lemma thetaX110 (X : c.obj.cod) :
    c.theta110.app X ≫ c.kleisliRight.map (c.theta100.app X) =
      c.theta110.app X ≫ c.theta110.app (c.codEndo.obj X) :=
  comp_eqToHom_coassoc (hom2_bottom_map_eq5 (c.projFst3 ⋙ c.projFst2 ⋙ c.projSnd1) c.coassoc X)

@[reassoc]
lemma thetaX111 (X : c.obj.cod) :
    c.theta110.app X ≫ c.kleisliRight.map (c.theta101.app X) =
      c.theta111.app X ≫ c.theta010.app (c.kleisliRight.obj X) :=
  comp_eqToHom_coassoc (hom2_bottom_map_eq5 (c.projSnd3 ⋙ c.projFst2 ⋙ c.projSnd1) c.coassoc X)

@[reassoc]
lemma thetaA000 (A : c.obj.dom) :
    c.theta000.app A ≫ c.codEndo.map (c.theta000.app A) =
      c.theta000.app A ≫ c.theta100.app (c.domEndo.obj A) :=
  comp_eqToHom_coassoc
    (hom2_top_map_eq5 (c.projFst3Dom ⋙ c.projFst2 ⋙ c.projFst1) c.coassoc A)

@[reassoc]
lemma thetaA001 (A : c.obj.dom) :
    c.theta000.app A ≫ c.codEndo.map (c.theta001.app A) =
      c.theta001.app A ≫ c.theta000.app (c.domComonadEndo.obj A) :=
  comp_eqToHom_coassoc
    (hom2_top_map_eq5 (c.projSnd3Dom ⋙ c.projFst2 ⋙ c.projFst1) c.coassoc A)

@[reassoc]
lemma thetaA010 (A : c.obj.dom) :
    c.theta001.app A ≫ c.domEndo.map (c.theta010.app A) =
      c.theta000.app A ≫ c.theta101.app (c.domEndo.obj A) :=
  comp_eqToHom_coassoc
    (hom2_top_map_eq5 (c.projFst3Dom ⋙ c.projSnd2 ⋙ c.projFst1) c.coassoc A)

@[reassoc]
lemma thetaA011 (A : c.obj.dom) :
    c.theta001.app A ≫ c.domEndo.map (c.theta011.app A) =
      c.theta001.app A ≫ c.theta001.app (c.domComonadEndo.obj A) :=
  comp_eqToHom_coassoc
    (hom2_top_map_eq5 (c.projSnd3Dom ⋙ c.projSnd2 ⋙ c.projFst1) c.coassoc A)

@[reassoc]
lemma thetaA100 (A : c.obj.dom) :
    c.theta011.app A ≫ c.domComonadEndo.map (c.theta010.app A) =
      c.theta010.app A ≫ c.theta111.app (c.domEndo.obj A) :=
  comp_eqToHom_coassoc
    (hom2_top_map_eq5 (c.projFst3Dom ⋙ c.projSnd2 ⋙ c.projSnd1) c.coassoc A)

@[reassoc]
lemma thetaA101 (A : c.obj.dom) :
    c.theta011.app A ≫ c.domComonadEndo.map (c.theta011.app A) =
      c.theta011.app A ≫ c.theta011.app (c.domComonadEndo.obj A) :=
  comp_eqToHom_coassoc
    (hom2_top_map_eq5 (c.projSnd3Dom ⋙ c.projSnd2 ⋙ c.projSnd1) c.coassoc A)

@[reassoc]
lemma thetaA110 (A : c.obj.dom) :
    c.theta010.app A ≫ c.kleisliRight.map (c.theta000.app A) =
      c.theta010.app A ≫ c.theta110.app (c.domEndo.obj A) :=
  comp_eqToHom_coassoc
    (hom2_top_map_eq5 (c.projFst3Dom ⋙ c.projFst2 ⋙ c.projSnd1) c.coassoc A)

@[reassoc]
lemma thetaA111 (A : c.obj.dom) :
    c.theta010.app A ≫ c.kleisliRight.map (c.theta001.app A) =
      c.theta011.app A ≫ c.theta010.app (c.domComonadEndo.obj A) :=
  comp_eqToHom_coassoc
    (hom2_top_map_eq5 (c.projSnd3Dom ⋙ c.projFst2 ⋙ c.projSnd1) c.coassoc A)

/-! ### The eight induced categorical structures -/

/-- Induced comonad $(C, \theta^{100}, \zeta^1)$ on the codomain category
$c.\mathrm{obj}.\mathrm{cod}$. -/
noncomputable def codComonad : Comonad c.obj.cod where
  toFunctor := c.codEndo
  ε := c.codCounit
  δ := c.theta100
  left_counit := c.rightuniteqX1
  right_counit := c.leftuniteqX1
  coassoc := c.thetaX000

@[simp] lemma codComonad_toFunctor : c.codComonad.toFunctor = c.codEndo := rfl
@[simp] lemma codComonad_ε : c.codComonad.ε = c.codCounit := rfl
@[simp] lemma codComonad_δ : c.codComonad.δ = c.theta100 := rfl

/-- Induced comonad $(Q, \theta^{011}, \zeta^0)$ on the domain category
$c.\mathrm{obj}.\mathrm{dom}$. -/
noncomputable def domComonad : Comonad c.obj.dom where
  toFunctor := c.domComonadEndo
  ε := c.domCounit
  δ := c.theta011
  left_counit := c.rightuniteqA2
  right_counit := c.leftuniteqA2
  coassoc := c.thetaA101

@[simp] lemma domComonad_toFunctor : c.domComonad.toFunctor = c.domComonadEndo := rfl
@[simp] lemma domComonad_ε : c.domComonad.ε = c.domCounit := rfl
@[simp] lemma domComonad_δ : c.domComonad.δ = c.theta011 := rfl

/-- Induced $Q$-coalgebra $(K(X), \theta^{111}_X)$ for each object $X$ of
$c.\mathrm{obj}.\mathrm{cod}$. -/
noncomputable def kleisliRightCoalgebra (X : c.obj.cod) : Comonad.Coalgebra c.domComonad where
  A := c.kleisliRight.obj X
  a := c.theta111.app X
  counit := c.rightuniteqX2 X
  coassoc := (c.thetaX101 X).symm

@[simp] lemma kleisliRightCoalgebra_A (X : c.obj.cod) :
    (c.kleisliRightCoalgebra X).A = c.kleisliRight.obj X := rfl

@[simp] lemma kleisliRightCoalgebra_a (X : c.obj.cod) :
    (c.kleisliRightCoalgebra X).a = c.theta111.app X := rfl

/-- Induced $C$-coalgebra $(H(A), \theta^{000}_A)$ for each object $A$ of
$c.\mathrm{obj}.\mathrm{dom}$. -/
noncomputable def domEndoCoalgebra (A : c.obj.dom) : Comonad.Coalgebra c.codComonad where
  A := c.domEndo.obj A
  a := c.theta000.app A
  counit := c.rightuniteqA1 A
  coassoc := (c.thetaA000 A).symm

@[simp] lemma domEndoCoalgebra_A (A : c.obj.dom) :
    (c.domEndoCoalgebra A).A = c.domEndo.obj A := rfl

@[simp] lemma domEndoCoalgebra_a (A : c.obj.dom) :
    (c.domEndoCoalgebra A).a = c.theta000.app A := rfl

/-- Induced morphism of $C$-coalgebras
$\theta^{101}_X : (C(X), \theta^{100}_X) \to (HK(X), \theta^{000}_{K(X)})$. -/
noncomputable def theta101CoalgebraHom (X : c.obj.cod) :
    c.codComonad.cofree.obj X ⟶ c.domEndoCoalgebra (c.kleisliRight.obj X) where
  f := c.theta101.app X
  h := c.thetaX001 X

@[simp] lemma theta101CoalgebraHom_f (X : c.obj.cod) :
    (c.theta101CoalgebraHom X).f = c.theta101.app X := rfl

/-- Induced morphism of $C$-coalgebras
$\theta^{001}_A : (H(A), \theta^{000}_A) \to (HQ(A), \theta^{000}_{Q(A)})$. -/
noncomputable def theta001CoalgebraHom (A : c.obj.dom) :
    c.domEndoCoalgebra A ⟶ c.domEndoCoalgebra (c.domComonadEndo.obj A) where
  f := c.theta001.app A
  h := c.thetaA001 A

@[simp] lemma theta001CoalgebraHom_f (A : c.obj.dom) :
    (c.theta001CoalgebraHom A).f = c.theta001.app A := rfl

/-- Induced morphism of $Q$-coalgebras
$\theta^{110}_X : (K(X), \theta^{111}_X) \to (KC(X), \theta^{111}_{C(X)})$. -/
noncomputable def theta110CoalgebraHom (X : c.obj.cod) :
    c.kleisliRightCoalgebra X ⟶ c.kleisliRightCoalgebra (c.codEndo.obj X) where
  f := c.theta110.app X
  h := c.thetaX100 X

@[simp] lemma theta110CoalgebraHom_f (X : c.obj.cod) :
    (c.theta110CoalgebraHom X).f = c.theta110.app X := rfl

/-- Induced morphism of $Q$-coalgebras
$\theta^{010}_A : (Q(A), \theta^{011}_A) \to (KH(A), \theta^{111}_{H(A)})$. -/
noncomputable def theta010CoalgebraHom (A : c.obj.dom) :
    c.domComonad.cofree.obj A ⟶ c.kleisliRightCoalgebra (c.domEndo.obj A) where
  f := c.theta010.app A
  h := c.thetaA100 A

@[simp] lemma theta010CoalgebraHom_f (A : c.obj.dom) :
    (c.theta010CoalgebraHom A).f = c.theta010.app A := rfl

end ColaxCoalgebra

/-! ### Non-degenerate examples -/

/-- Non-degenerate benchmark: cofree colax $\mathscr{D}$-coalgebra on the nontrivial functor
`Discrete Bool ⥤ Discrete PUnit` and its extracted comonad and coalgebra structures. -/
example :
    let G : CatColaxSq.{0} :=
      { dom := Cat.of (Discrete Bool)
        cod := Cat.of (Discrete PUnit)
        functor := (Functor.const (Discrete Bool)).obj (Discrete.mk PUnit.unit) }
    let c := cofreeColaxCoalgebra G
    ∀ x : c.obj.cod,
      (c.kleisliRightCoalgebra x).a ≫ c.domComonad.ε.app (c.kleisliRight.obj x) =
        𝟙 (c.kleisliRight.obj x) :=
  fun x ↦ ((cofreeColaxCoalgebra _).kleisliRightCoalgebra x).counit

/-- Non-degenerate non-cofree colax $\mathscr{D}$-coalgebra on the nontrivial automorphism
`Discrete.functor (fun b ↦ ⟨!b⟩)` on `Discrete Bool`, verifying joint consistency and
non-vacuity on a non-identity functor. -/
example : Nonempty ColaxCoalgebra.{0} := by
  let B : Cat.{0, 0} := Cat.of (Discrete Bool)
  have hsub : ∀ {x y : B} (f g : x ⟶ y), f = g := by
    intro x y f g
    cases f with | mk hf => cases g with | mk hg => congr
  let G : B ⥤ B := Discrete.functor (fun b ↦ ⟨!b⟩)
  let obj : CatColaxSq.{0} := { dom := B, cod := B, functor := G }
  let bot : B ⥤ Comma (𝟭 B) G :=
    { obj := fun b ↦
        { left := b
          right := Discrete.mk (!b.as)
          hom := Discrete.eqToHom (by simp [G]) }
      map := fun {x y} f ↦
        { left := f
          right := Discrete.eqToHom (congrArg Bool.not (Discrete.eq_of_hom f))
          w := hsub _ _ }
      map_id := fun _ ↦ CommaMorphism.ext (hsub _ _) (hsub _ _)
      map_comp := fun _ _ ↦ CommaMorphism.ext (hsub _ _) (hsub _ _) }
  let top : B ⥤ Comma (𝟭 B) G :=
    { obj := fun a ↦
        { left := Discrete.mk (!a.as)
          right := a
          hom := 𝟙 (Discrete.mk (!a.as)) }
      map := fun {x y} u ↦
        { left := Discrete.eqToHom (congrArg Bool.not (Discrete.eq_of_hom u))
          right := u
          w := hsub _ _ }
      map_id := fun _ ↦ CommaMorphism.ext (hsub _ _) (hsub _ _)
      map_comp := fun _ _ ↦ CommaMorphism.ext (hsub _ _) (hsub _ _) }
  let nt : G ⋙ bot ⟶ top ⋙ 𝟭 (commaTwoFunctor.obj obj) :=
    { app := fun a ↦
        { left := 𝟙 (Discrete.mk (!a.as))
          right := Discrete.eqToHom (by simp [G, bot, top])
          w := hsub _ _ }
      naturality := fun _ _ _ ↦ CommaMorphism.ext (hsub _ _) (hsub _ _) }
  let coact : obj ⟶ commaComonadTwoFunctor.obj obj :=
    { top := top, bottom := bot, natTrans := nt }
  let counitCell : coact ≫ counitTrans.app obj ⟶ 𝟙 obj :=
    { bottom := 𝟙 (𝟭 B), top := 𝟙 (𝟭 B), w := fun _ ↦ hsub _ _ }
  let comulCell : coact ≫ comulTrans.app obj ⟶ coact ≫ commaComonadTwoFunctor.map coact :=
    { bottom :=
        { app := fun b ↦
            { left := { left := 𝟙 b, right := 𝟙 (Discrete.mk (!b.as)), w := hsub _ _ }
              right :=
                { left := Discrete.eqToHom (by simp [G, coact, bot, top])
                  right := Discrete.eqToHom (by simp [G, coact, bot, top])
                  w := hsub _ _ }
              w := CommaMorphism.ext (hsub _ _) (hsub _ _) }
          naturality := fun _ _ _ ↦
            CommaMorphism.ext
              (CommaMorphism.ext (hsub _ _) (hsub _ _))
              (CommaMorphism.ext (hsub _ _) (hsub _ _)) }
      top :=
        { app := fun a ↦
            { left :=
                { left := 𝟙 (Discrete.mk (!a.as))
                  right := Discrete.eqToHom (by simp [G, coact, bot, top])
                  w := hsub _ _ }
              right := { left := 𝟙 (Discrete.mk (!a.as)), right := 𝟙 a, w := hsub _ _ }
              w := CommaMorphism.ext (hsub _ _) (hsub _ _) }
          naturality := fun _ _ _ ↦
            CommaMorphism.ext
              (CommaMorphism.ext (hsub _ _) (hsub _ _))
              (CommaMorphism.ext (hsub _ _) (hsub _ _)) }
      w := fun _ ↦
        CommaMorphism.ext
          (CommaMorphism.ext (hsub _ _) (hsub _ _))
          (CommaMorphism.ext (hsub _ _) (hsub _ _)) }
  refine ⟨⟨obj, coact, counitCell, comulCell, ?_, ?_, ?_⟩⟩
  · apply Hom₂.ext <;> ext p <;> apply catCommaHom_ext <;> exact hsub _ _
  · apply Hom₂.ext <;> ext p <;> apply catCommaHom_ext <;> exact hsub _ _
  · apply Hom₂.ext <;> ext p <;>
      apply catCommaHom_ext <;> apply catCommaHom_ext <;> apply catCommaHom_ext <;> exact hsub _ _

end Papers.arxiv_2505_00682
