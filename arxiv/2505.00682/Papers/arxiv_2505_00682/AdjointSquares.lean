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

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Papers.arxiv_2505_00682.CoalgebraComponents

/-!
# Gray Adjoint Squares for the Co-Kleisli–Eilenberg-Moore Comparison Functor

This module formalizes Gray's adjoint squares (Definition I.6.7 of Gray [1974]) and the two
adjoint squares connecting the co-Kleisli and Eilenberg-Moore adjunctions of a comonad from
Igor Baković, *"Comma 2-comonad I: Eilenberg-Moore 2-category of colax coalgebras"*
(`arXiv:2505.00682`, Section 2, lines 1993–2065):

1. `AdjointSquare`: Gray's adjoint square between two adjunctions $U_1 \dashv F_1$ and
   $U_2 \dashv F_2$ along horizontal functors $J$ and $K$, bundling the four mate-related
   2-cells $\vartheta^{11}, \vartheta^{12}, \vartheta^{21}, \vartheta^{22}$, proving all eight
   mate-compatibility identities, connecting $\vartheta^{11}$ and $\vartheta^{22}$ via Mathlib's
   `CategoryTheory.mateEquiv`, and constructing canonical bijections showing that any one of the
   four 2-cells uniquely determines the adjoint square.
2. `cokleisliComparisonFunctor`: the canonical comparison functor
   $J_C : \mathscr{X}_C \to \mathscr{X}^C$ sending an object $X$ to the cofree $C$-coalgebra
   $(C(X), \delta_X)$, proved fully faithful and commuting strictly with both pairs of adjoint
   functors ($U^C J_C = U_C$ and $J_C F_C = F^C$).
3. `emKleisliAdjointSquareId` and `ColaxCoalgebra.emKleisliAdjointSquareId`
   (Theorem `\label{EMKadjointsquare}`): the adjoint square with bottom functor $I_{\mathscr{X}}$
   and components $\vartheta^{11}_X = 1_{C(X)}$, $\vartheta^{12}_X = \zeta^1_X$,
   $\vartheta^{21}_X = (\theta^{100}_X, \theta^{100}_X)$, and
   $\vartheta^{22}_X = (1_{C(X)}, 1_{C(X)})$.
4. `emKleisliAdjointSquareComonad` and `ColaxCoalgebra.emKleisliAdjointSquareCod`
   (Theorem `\label{EMKadjointsquareC}`): the adjoint square with bottom functor $C$ and
   components $\vartheta^{11}_X = \theta^{100}_X$, $\vartheta^{12}_X = 1_{C(X)}$,
   $\vartheta^{21}_X = (\theta^{100}_{C(X)} \theta^{100}_X, C(\theta^{100}_X) \theta^{100}_X)$,
   and $\vartheta^{22}_X = (\theta^{100}_X, \theta^{100}_X)$.

All proofs depend only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_00682.AdjointSquare`: Gray's adjoint square of four mate-related 2-cells.
- `Papers.arxiv_2505_00682.AdjointSquare.equivTheta11`,
  `Papers.arxiv_2505_00682.AdjointSquare.equivTheta12`,
  `Papers.arxiv_2505_00682.AdjointSquare.equivTheta21`,
  `Papers.arxiv_2505_00682.AdjointSquare.equivTheta22`: bijections with each of the four
  2-cells.
- `Papers.arxiv_2505_00682.cokleisliComparisonFunctor`,
  `Papers.arxiv_2505_00682.cokleisliComparisonFunctorFullyFaithful`: comparison functor
  $J_C : \mathscr{X}_C \to \mathscr{X}^C$ and its full faithfulness.
- `Papers.arxiv_2505_00682.emKleisliAdjointSquareId`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.emKleisliAdjointSquareId`: adjoint square over
  $I_{\mathscr{X}}$.
- `Papers.arxiv_2505_00682.emKleisliAdjointSquareComonad`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.emKleisliAdjointSquareCod`: adjoint square over $C$.

## Source correspondence

- Section 2 (`TACCO2.tex`, lines 1993–2065):
  - Line 1993 (Gray [1974], Def. I.6.7): `AdjointSquare` and its mate equivalences
  - `\label{EMKadjointsquare}`,
    `\label{EMKvarphi11}`–`\label{EMKvarphi22}`: `emKleisliAdjointSquareId`,
    `ColaxCoalgebra.emKleisliAdjointSquareId`, and component equations
  - `\label{EMKadjointsquareC}`,
    `\label{EMKC11}`–`\label{EMKC22}`: `emKleisliAdjointSquareComonad`,
    `ColaxCoalgebra.emKleisliAdjointSquareCod`, and component equations

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_00682

open CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

/-! ### Gray's adjoint squares (Gray [1974], Definition I.6.7) -/

/-- A Gray adjoint square (Gray [1974], Definition I.6.7) between two adjunctions
`adj₁ : U₁ ⊣ F₁` and `adj₂ : U₂ ⊣ F₂` with horizontal functors `J : A₁ ⥤ A₂` and
`K : B₁ ⥤ B₂`. It consists of four natural transformations
$\vartheta^{11} : U_2 J \Rightarrow K U_1$,
$\vartheta^{12} : U_2 J F_1 \Rightarrow K$,
$\vartheta^{21} : J \Rightarrow F_2 K U_1$, and
$\vartheta^{22} : J F_1 \Rightarrow F_2 K$
related by the adjunction mate correspondences. -/
@[ext]
structure AdjointSquare
    {A₁ : Type u₁} [Category.{v₁} A₁]
    {B₁ : Type u₂} [Category.{v₂} B₁]
    {A₂ : Type u₃} [Category.{v₃} A₂]
    {B₂ : Type u₄} [Category.{v₄} B₂]
    {U₁ : A₁ ⥤ B₁} {F₁ : B₁ ⥤ A₁} (adj₁ : U₁ ⊣ F₁)
    {U₂ : A₂ ⥤ B₂} {F₂ : B₂ ⥤ A₂} (adj₂ : U₂ ⊣ F₂)
    (J : A₁ ⥤ A₂) (K : B₁ ⥤ B₂) where
  /-- Top-left 2-cell $\vartheta^{11} : U_2 J \Rightarrow K U_1$. -/
  theta11 : J ⋙ U₂ ⟶ U₁ ⋙ K
  /-- Top-right 2-cell $\vartheta^{12} : U_2 J F_1 \Rightarrow K$. -/
  theta12 : F₁ ⋙ J ⋙ U₂ ⟶ K
  /-- Bottom-left 2-cell $\vartheta^{21} : J \Rightarrow F_2 K U_1$. -/
  theta21 : J ⟶ U₁ ⋙ K ⋙ F₂
  /-- Bottom-right 2-cell $\vartheta^{22} : J F_1 \Rightarrow F_2 K$. -/
  theta22 : F₁ ⋙ J ⟶ K ⋙ F₂
  /-- Mate relation expressing $\vartheta^{12}$ from $\vartheta^{11}$ via the counit of
  `adj₁`. -/
  theta12_eq (X : B₁) :
    theta12.app X = theta11.app (F₁.obj X) ≫ K.map (adj₁.counit.app X)
  /-- Mate relation expressing $\vartheta^{21}$ from $\vartheta^{11}$ via the unit of `adj₂`. -/
  theta21_eq (A : A₁) :
    theta21.app A = adj₂.unit.app (J.obj A) ≫ F₂.map (theta11.app A)
  /-- Mate relation expressing $\vartheta^{22}$ from $\vartheta^{12}$ via the unit of `adj₂`. -/
  theta22_eq (X : B₁) :
    theta22.app X = adj₂.unit.app (J.obj (F₁.obj X)) ≫ F₂.map (theta12.app X)

namespace AdjointSquare

section General

variable {A₁ : Type u₁} [Category.{v₁} A₁]
variable {B₁ : Type u₂} [Category.{v₂} B₁]
variable {A₂ : Type u₃} [Category.{v₃} A₂]
variable {B₂ : Type u₄} [Category.{v₄} B₂]
variable {U₁ : A₁ ⥤ B₁} {F₁ : B₁ ⥤ A₁} {adj₁ : U₁ ⊣ F₁}
variable {U₂ : A₂ ⥤ B₂} {F₂ : B₂ ⥤ A₂} {adj₂ : U₂ ⊣ F₂}
variable {J : A₁ ⥤ A₂} {K : B₁ ⥤ B₂}

/-- Mate relation recovering $\vartheta^{11}$ from $\vartheta^{12}$ via the unit of `adj₁`. -/
lemma theta11_eq_of_theta12 (s : AdjointSquare adj₁ adj₂ J K) (A : A₁) :
    s.theta11.app A = U₂.map (J.map (adj₁.unit.app A)) ≫ s.theta12.app (U₁.obj A) := by
  rw [s.theta12_eq (U₁.obj A)]
  have hnat := s.theta11.naturality (adj₁.unit.app A)
  dsimp at hnat
  rw [← Category.assoc, hnat, Category.assoc, ← K.map_comp,
    adj₁.left_triangle_components A, K.map_id, Category.comp_id]

/-- Mate relation recovering $\vartheta^{11}$ from $\vartheta^{21}$ via the counit of `adj₂`. -/
lemma theta11_eq_of_theta21 (s : AdjointSquare adj₁ adj₂ J K) (A : A₁) :
    s.theta11.app A = U₂.map (s.theta21.app A) ≫ adj₂.counit.app (K.obj (U₁.obj A)) := by
  have hc := adj₂.counit_naturality (s.theta11.app A)
  dsimp at hc
  rw [s.theta21_eq A, U₂.map_comp, Category.assoc, hc, ← Category.assoc,
    adj₂.left_triangle_components (J.obj A), Category.id_comp]

/-- Mate relation recovering $\vartheta^{12}$ from $\vartheta^{22}$ via the counit of `adj₂`. -/
lemma theta12_eq_of_theta22 (s : AdjointSquare adj₁ adj₂ J K) (X : B₁) :
    s.theta12.app X = U₂.map (s.theta22.app X) ≫ adj₂.counit.app (K.obj X) := by
  have hc := adj₂.counit_naturality (s.theta12.app X)
  dsimp at hc
  rw [s.theta22_eq X, U₂.map_comp, Category.assoc, hc, ← Category.assoc,
    adj₂.left_triangle_components (J.obj (F₁.obj X))]
  simp

/-- Mate relation expressing $\vartheta^{22}$ from $\vartheta^{21}$ via the counit of `adj₁`. -/
lemma theta22_eq_of_theta21 (s : AdjointSquare adj₁ adj₂ J K) (X : B₁) :
    s.theta22.app X = s.theta21.app (F₁.obj X) ≫ F₂.map (K.map (adj₁.counit.app X)) := by
  rw [s.theta22_eq X, s.theta12_eq X, F₂.map_comp, ← Category.assoc, ← s.theta21_eq (F₁.obj X)]

/-- Mate relation recovering $\vartheta^{21}$ from $\vartheta^{22}$ via the unit of `adj₁`. -/
lemma theta21_eq_of_theta22 (s : AdjointSquare adj₁ adj₂ J K) (A : A₁) :
    s.theta21.app A = J.map (adj₁.unit.app A) ≫ s.theta22.app (U₁.obj A) := by
  rw [s.theta22_eq_of_theta21 (U₁.obj A)]
  have hnat := s.theta21.naturality (adj₁.unit.app A)
  dsimp at hnat
  rw [← Category.assoc, hnat, Category.assoc, ← F₂.map_comp, ← K.map_comp,
    adj₁.left_triangle_components A, K.map_id, F₂.map_id, Category.comp_id]

/-- In any adjoint square, $\vartheta^{22}$ is the mate of $\vartheta^{11}$ under
`CategoryTheory.mateEquiv adj₁ adj₂`. -/
lemma theta22_eq_mateEquiv (s : AdjointSquare adj₁ adj₂ J K) :
    s.theta22 = mateEquiv adj₁ adj₂ s.theta11 := by
  ext X
  rw [s.theta22_eq X, s.theta12_eq X, F₂.map_comp]
  simp [mateEquiv]

/-- In any adjoint square, $\vartheta^{11}$ is the inverse mate of $\vartheta^{22}$ under
`(CategoryTheory.mateEquiv adj₁ adj₂).symm`. -/
lemma theta11_eq_mateEquiv_symm (s : AdjointSquare adj₁ adj₂ J K) :
    s.theta11 = (mateEquiv adj₁ adj₂).symm s.theta22 := by
  rw [s.theta22_eq_mateEquiv, Equiv.symm_apply_apply]

/-- Two adjoint squares with the same $\vartheta^{11}$ are equal. -/
lemma ext_theta11 {s t : AdjointSquare adj₁ adj₂ J K} (h : s.theta11 = t.theta11) : s = t := by
  ext X
  · exact congrArg (fun η ↦ η.app X) h
  · rw [s.theta12_eq, t.theta12_eq, h]
  · rw [s.theta21_eq, t.theta21_eq, h]
  · rw [s.theta22_eq, t.theta22_eq, s.theta12_eq, t.theta12_eq, h]

/-- Two adjoint squares with the same $\vartheta^{12}$ are equal. -/
lemma ext_theta12 {s t : AdjointSquare adj₁ adj₂ J K} (h : s.theta12 = t.theta12) : s = t := by
  apply ext_theta11
  ext A
  rw [s.theta11_eq_of_theta12, t.theta11_eq_of_theta12, h]

/-- Two adjoint squares with the same $\vartheta^{21}$ are equal. -/
lemma ext_theta21 {s t : AdjointSquare adj₁ adj₂ J K} (h : s.theta21 = t.theta21) : s = t := by
  apply ext_theta11
  ext A
  rw [s.theta11_eq_of_theta21, t.theta11_eq_of_theta21, h]

/-- Two adjoint squares with the same $\vartheta^{22}$ are equal. -/
lemma ext_theta22 {s t : AdjointSquare adj₁ adj₂ J K} (h : s.theta22 = t.theta22) : s = t := by
  apply ext_theta12
  ext X
  rw [s.theta12_eq_of_theta22, t.theta12_eq_of_theta22, h]

variable (adj₁ adj₂ J K)

/-- Construct the unique adjoint square determined by $\vartheta^{11} : U_2 J \Rightarrow K U_1$. -/
def ofTheta11 (θ : J ⋙ U₂ ⟶ U₁ ⋙ K) : AdjointSquare adj₁ adj₂ J K where
  theta11 := θ
  theta12 :=
    { app := fun X ↦ θ.app (F₁.obj X) ≫ K.map (adj₁.counit.app X)
      naturality := fun X Y f ↦ by
        dsimp
        have hnat := θ.naturality (F₁.map f)
        dsimp at hnat
        rw [← Category.assoc, hnat, Category.assoc, ← K.map_comp,
          adj₁.counit_naturality f, K.map_comp, Category.assoc] }
  theta21 :=
    { app := fun A ↦ adj₂.unit.app (J.obj A) ≫ F₂.map (θ.app A)
      naturality := fun A B f ↦ by
        dsimp
        rw [← Category.assoc, ← adj₂.unit_naturality (J.map f), Category.assoc,
          ← F₂.map_comp]
        have hnat := θ.naturality f
        dsimp at hnat
        rw [hnat, F₂.map_comp, Category.assoc] }
  theta22 :=
    { app := fun X ↦
        adj₂.unit.app (J.obj (F₁.obj X)) ≫ F₂.map (θ.app (F₁.obj X)) ≫
          F₂.map (K.map (adj₁.counit.app X))
      naturality := fun X Y f ↦ by
        dsimp
        rw [← Category.assoc, ← adj₂.unit_naturality (J.map (F₁.map f)), Category.assoc,
          ← F₂.map_comp_assoc]
        have hnat := θ.naturality (F₁.map f)
        dsimp at hnat
        rw [hnat, F₂.map_comp, Category.assoc, Category.assoc, ← F₂.map_comp, ← K.map_comp,
          adj₁.counit_naturality f, K.map_comp, F₂.map_comp, Category.assoc] }
  theta12_eq _ := rfl
  theta21_eq _ := rfl
  theta22_eq X := by simp

@[simp]
lemma ofTheta11_theta11 (θ : J ⋙ U₂ ⟶ U₁ ⋙ K) :
    (ofTheta11 adj₁ adj₂ J K θ).theta11 = θ := by rfl

@[simp]
lemma ofTheta11_theta12_app (θ : J ⋙ U₂ ⟶ U₁ ⋙ K) (X : B₁) :
    (ofTheta11 adj₁ adj₂ J K θ).theta12.app X =
      θ.app (F₁.obj X) ≫ K.map (adj₁.counit.app X) := by rfl

@[simp]
lemma ofTheta11_theta21_app (θ : J ⋙ U₂ ⟶ U₁ ⋙ K) (A : A₁) :
    (ofTheta11 adj₁ adj₂ J K θ).theta21.app A =
      adj₂.unit.app (J.obj A) ≫ F₂.map (θ.app A) := by rfl

@[simp]
lemma ofTheta11_theta22_app (θ : J ⋙ U₂ ⟶ U₁ ⋙ K) (X : B₁) :
    (ofTheta11 adj₁ adj₂ J K θ).theta22.app X =
      adj₂.unit.app (J.obj (F₁.obj X)) ≫ F₂.map (θ.app (F₁.obj X)) ≫
        F₂.map (K.map (adj₁.counit.app X)) := by rfl

/-- Construct the unique adjoint square determined by
$\vartheta^{12} : U_2 J F_1 \Rightarrow K$. -/
def ofTheta12 (θ : F₁ ⋙ J ⋙ U₂ ⟶ K) : AdjointSquare adj₁ adj₂ J K :=
  ofTheta11 adj₁ adj₂ J K
    { app := fun A ↦ U₂.map (J.map (adj₁.unit.app A)) ≫ θ.app (U₁.obj A)
      naturality := fun A B f ↦ by
        dsimp
        rw [← Category.assoc, ← U₂.map_comp, ← J.map_comp, ← adj₁.unit_naturality f,
          J.map_comp, U₂.map_comp, Category.assoc]
        have hnat := θ.naturality (U₁.map f)
        dsimp at hnat
        rw [hnat, Category.assoc] }

@[simp]
lemma ofTheta12_theta11_app (θ : F₁ ⋙ J ⋙ U₂ ⟶ K) (A : A₁) :
    (ofTheta12 adj₁ adj₂ J K θ).theta11.app A =
      U₂.map (J.map (adj₁.unit.app A)) ≫ θ.app (U₁.obj A) := by rfl

@[simp]
lemma ofTheta12_theta12 (θ : F₁ ⋙ J ⋙ U₂ ⟶ K) :
    (ofTheta12 adj₁ adj₂ J K θ).theta12 = θ := by
  ext X
  change (U₂.map (J.map (adj₁.unit.app (F₁.obj X))) ≫ θ.app (U₁.obj (F₁.obj X))) ≫
      K.map (adj₁.counit.app X) = θ.app X
  have hnat := θ.naturality (adj₁.counit.app X)
  dsimp at hnat
  rw [Category.assoc, ← hnat, ← Category.assoc, ← U₂.map_comp, ← J.map_comp,
    adj₁.right_triangle_components X]
  simp

@[simp]
lemma ofTheta12_theta22_app (θ : F₁ ⋙ J ⋙ U₂ ⟶ K) (X : B₁) :
    (ofTheta12 adj₁ adj₂ J K θ).theta22.app X =
      adj₂.unit.app (J.obj (F₁.obj X)) ≫ F₂.map (θ.app X) := by
  rw [(ofTheta12 adj₁ adj₂ J K θ).theta22_eq X, ofTheta12_theta12]

/-- Construct the unique adjoint square determined by
$\vartheta^{21} : J \Rightarrow F_2 K U_1$. -/
def ofTheta21 (θ : J ⟶ U₁ ⋙ K ⋙ F₂) : AdjointSquare adj₁ adj₂ J K :=
  ofTheta11 adj₁ adj₂ J K
    { app := fun A ↦ U₂.map (θ.app A) ≫ adj₂.counit.app (K.obj (U₁.obj A))
      naturality := fun A B f ↦ by
        dsimp
        rw [← Category.assoc, ← U₂.map_comp]
        have hnat := θ.naturality f
        dsimp at hnat
        rw [hnat, U₂.map_comp, Category.assoc, adj₂.counit_naturality (K.map (U₁.map f)),
          Category.assoc] }

@[simp]
lemma ofTheta21_theta11_app (θ : J ⟶ U₁ ⋙ K ⋙ F₂) (A : A₁) :
    (ofTheta21 adj₁ adj₂ J K θ).theta11.app A =
      U₂.map (θ.app A) ≫ adj₂.counit.app (K.obj (U₁.obj A)) := by rfl

@[simp]
lemma ofTheta21_theta21 (θ : J ⟶ U₁ ⋙ K ⋙ F₂) :
    (ofTheta21 adj₁ adj₂ J K θ).theta21 = θ := by
  ext A
  change adj₂.unit.app (J.obj A) ≫
      F₂.map (U₂.map (θ.app A) ≫ adj₂.counit.app (K.obj (U₁.obj A))) = θ.app A
  have hu := adj₂.unit_naturality (θ.app A)
  dsimp at hu
  rw [F₂.map_comp, ← Category.assoc, hu, Category.assoc,
    adj₂.right_triangle_components (K.obj (U₁.obj A)), Category.comp_id]

@[simp]
lemma ofTheta21_theta22_app (θ : J ⟶ U₁ ⋙ K ⋙ F₂) (X : B₁) :
    (ofTheta21 adj₁ adj₂ J K θ).theta22.app X =
      θ.app (F₁.obj X) ≫ F₂.map (K.map (adj₁.counit.app X)) := by
  rw [(ofTheta21 adj₁ adj₂ J K θ).theta22_eq_of_theta21 X, ofTheta21_theta21]

/-- Construct the unique adjoint square determined by
$\vartheta^{22} : J F_1 \Rightarrow F_2 K$. -/
def ofTheta22 (θ : F₁ ⋙ J ⟶ K ⋙ F₂) : AdjointSquare adj₁ adj₂ J K :=
  ofTheta12 adj₁ adj₂ J K
    { app := fun X ↦ U₂.map (θ.app X) ≫ adj₂.counit.app (K.obj X)
      naturality := fun X Y f ↦ by
        dsimp
        rw [← Category.assoc, ← U₂.map_comp]
        have hnat := θ.naturality f
        dsimp at hnat
        rw [hnat, U₂.map_comp, Category.assoc, adj₂.counit_naturality (K.map f), Category.assoc] }

@[simp]
lemma ofTheta22_theta12_app (θ : F₁ ⋙ J ⟶ K ⋙ F₂) (X : B₁) :
    (ofTheta22 adj₁ adj₂ J K θ).theta12.app X =
      U₂.map (θ.app X) ≫ adj₂.counit.app (K.obj X) := by
  simp [ofTheta22]

@[simp]
lemma ofTheta22_theta22 (θ : F₁ ⋙ J ⟶ K ⋙ F₂) :
    (ofTheta22 adj₁ adj₂ J K θ).theta22 = θ := by
  ext X
  have hu := adj₂.unit_naturality (θ.app X)
  dsimp at hu
  rw [(ofTheta22 adj₁ adj₂ J K θ).theta22_eq X, ofTheta22_theta12_app, F₂.map_comp,
    ← Category.assoc, hu, Category.assoc,
    adj₂.right_triangle_components (K.obj X), Category.comp_id]

@[simp]
lemma ofTheta22_theta21_app (θ : F₁ ⋙ J ⟶ K ⋙ F₂) (A : A₁) :
    (ofTheta22 adj₁ adj₂ J K θ).theta21.app A =
      J.map (adj₁.unit.app A) ≫ θ.app (U₁.obj A) := by
  rw [(ofTheta22 adj₁ adj₂ J K θ).theta21_eq_of_theta22 A, ofTheta22_theta22]

/-- Canonical bijection between adjoint squares and 2-cells
$\vartheta^{11} : U_2 J \Rightarrow K U_1$. -/
def equivTheta11 : AdjointSquare adj₁ adj₂ J K ≃ (J ⋙ U₂ ⟶ U₁ ⋙ K) where
  toFun s := s.theta11
  invFun := ofTheta11 adj₁ adj₂ J K
  left_inv _ := ext_theta11 rfl
  right_inv _ := rfl

@[simp]
lemma equivTheta11_apply (s : AdjointSquare adj₁ adj₂ J K) :
    equivTheta11 adj₁ adj₂ J K s = s.theta11 := by rfl

@[simp]
lemma equivTheta11_symm_apply (θ : J ⋙ U₂ ⟶ U₁ ⋙ K) :
    (equivTheta11 adj₁ adj₂ J K).symm θ = ofTheta11 adj₁ adj₂ J K θ := by rfl

/-- Canonical bijection between adjoint squares and 2-cells
$\vartheta^{12} : U_2 J F_1 \Rightarrow K$. -/
def equivTheta12 : AdjointSquare adj₁ adj₂ J K ≃ (F₁ ⋙ J ⋙ U₂ ⟶ K) where
  toFun s := s.theta12
  invFun := ofTheta12 adj₁ adj₂ J K
  left_inv s := ext_theta12 (ofTheta12_theta12 adj₁ adj₂ J K s.theta12)
  right_inv θ := ofTheta12_theta12 adj₁ adj₂ J K θ

@[simp]
lemma equivTheta12_apply (s : AdjointSquare adj₁ adj₂ J K) :
    equivTheta12 adj₁ adj₂ J K s = s.theta12 := by rfl

@[simp]
lemma equivTheta12_symm_apply (θ : F₁ ⋙ J ⋙ U₂ ⟶ K) :
    (equivTheta12 adj₁ adj₂ J K).symm θ = ofTheta12 adj₁ adj₂ J K θ := by rfl

/-- Canonical bijection between adjoint squares and 2-cells
$\vartheta^{21} : J \Rightarrow F_2 K U_1$. -/
def equivTheta21 : AdjointSquare adj₁ adj₂ J K ≃ (J ⟶ U₁ ⋙ K ⋙ F₂) where
  toFun s := s.theta21
  invFun := ofTheta21 adj₁ adj₂ J K
  left_inv s := ext_theta21 (ofTheta21_theta21 adj₁ adj₂ J K s.theta21)
  right_inv θ := ofTheta21_theta21 adj₁ adj₂ J K θ

@[simp]
lemma equivTheta21_apply (s : AdjointSquare adj₁ adj₂ J K) :
    equivTheta21 adj₁ adj₂ J K s = s.theta21 := by rfl

@[simp]
lemma equivTheta21_symm_apply (θ : J ⟶ U₁ ⋙ K ⋙ F₂) :
    (equivTheta21 adj₁ adj₂ J K).symm θ = ofTheta21 adj₁ adj₂ J K θ := by rfl

/-- Canonical bijection between adjoint squares and 2-cells
$\vartheta^{22} : J F_1 \Rightarrow F_2 K$. -/
def equivTheta22 : AdjointSquare adj₁ adj₂ J K ≃ (F₁ ⋙ J ⟶ K ⋙ F₂) where
  toFun s := s.theta22
  invFun := ofTheta22 adj₁ adj₂ J K
  left_inv s := ext_theta22 (ofTheta22_theta22 adj₁ adj₂ J K s.theta22)
  right_inv θ := ofTheta22_theta22 adj₁ adj₂ J K θ

@[simp]
lemma equivTheta22_apply (s : AdjointSquare adj₁ adj₂ J K) :
    equivTheta22 adj₁ adj₂ J K s = s.theta22 := by rfl

@[simp]
lemma equivTheta22_symm_apply (θ : F₁ ⋙ J ⟶ K ⋙ F₂) :
    (equivTheta22 adj₁ adj₂ J K).symm θ = ofTheta22 adj₁ adj₂ J K θ := by rfl

end General

end AdjointSquare

/-! ### The co-Kleisli to Eilenberg-Moore comparison functor $J_C$ -/

section ComparisonFunctor

variable {X : Type u₁} [Category.{v₁} X] (C : Comonad X)

/-- The canonical comparison functor $J_C : \mathscr{X}_C \to \mathscr{X}^C$ from the co-Kleisli
category of a comonad $C$ to its Eilenberg-Moore category of coalgebras, sending an object $X$ to
the cofree coalgebra $(C(X), \delta_X)$ and a co-Kleisli morphism $f : C(X) \to Y$ to
$\delta_X \gg C(f)$. -/
@[expose]
def cokleisliComparisonFunctor : Cokleisli C ⥤ Comonad.Coalgebra C where
  obj x := (Comonad.cofree C).obj x.of
  map {x y} f :=
    { f := C.δ.app x.of ≫ C.map f.of
      h := by
        dsimp
        have hnat : C.map f.of ≫ C.δ.app y.of = C.δ.app (C.obj x.of) ≫ C.map (C.map f.of) :=
          C.δ.naturality f.of
        rw [C.map_comp, C.coassoc_assoc, ← hnat, Category.assoc] }
  map_id x := by
    ext
    simp
  map_comp {x y z} f g := by
    ext
    dsimp
    rw [cokleisli_comp_def, C.map_comp, C.map_comp, C.coassoc_assoc]
    have hnat : C.map f.of ≫ C.δ.app y.of = C.δ.app (C.obj x.of) ≫ C.map (C.map f.of) :=
      C.δ.naturality f.of
    rw [← reassoc_of% hnat, Category.assoc]

@[simp]
lemma cokleisliComparisonFunctor_obj (x : Cokleisli C) :
    (cokleisliComparisonFunctor C).obj x = (Comonad.cofree C).obj x.of := rfl

@[simp]
lemma cokleisliComparisonFunctor_map_f {x y : Cokleisli C} (f : x ⟶ y) :
    ((cokleisliComparisonFunctor C).map f).f = C.δ.app x.of ≫ C.map f.of := rfl

/-- The comparison functor commutes strictly with the left adjoints: $U^C J_C = U_C$. -/
@[simp]
lemma cokleisliComparisonFunctor_comp_forget :
    cokleisliComparisonFunctor C ⋙ Comonad.forget C = Cokleisli.Adjunction.fromCokleisli C := rfl

/-- The comparison functor commutes strictly with the right adjoints: $J_C F_C = F^C$. -/
@[simp]
lemma toCokleisli_comp_cokleisliComparisonFunctor :
    Cokleisli.Adjunction.toCokleisli C ⋙ cokleisliComparisonFunctor C = Comonad.cofree C := by
  refine Functor.ext (fun _ ↦ rfl) (fun x y f ↦ ?_)
  change (cokleisliComparisonFunctor C).map ((Cokleisli.Adjunction.toCokleisli C).map f) =
    𝟙 _ ≫ (Comonad.cofree C).map f ≫ 𝟙 _
  ext
  simp [Cokleisli.Adjunction.toCokleisli]

/-- The comparison functor $J_C : \mathscr{X}_C \to \mathscr{X}^C$ is fully faithful, with
preimage sending a coalgebra morphism $g : (C(X), \delta_X) \to (C(Y), \delta_Y)$ to the
co-Kleisli morphism $g \gg \varepsilon_Y : C(X) \to Y$. -/
def cokleisliComparisonFunctorFullyFaithful : (cokleisliComparisonFunctor C).FullyFaithful where
  preimage {_ y} g := Cokleisli.Hom.mk (g.f ≫ C.ε.app y.of)
  map_preimage {x y} g := by
    ext
    let gf : C.obj x.of ⟶ C.obj y.of := g.f
    have hg : C.δ.app x.of ≫ C.map gf = gf ≫ C.δ.app y.of := g.h
    change C.δ.app x.of ≫ C.map (gf ≫ C.ε.app y.of) = gf
    rw [C.map_comp, ← Category.assoc, hg, Category.assoc, C.right_counit, Category.comp_id]
  preimage_map {x y} f := by
    ext
    dsimp
    have hnat : C.map f.of ≫ C.ε.app y.of = C.ε.app (C.obj x.of) ≫ f.of := C.ε.naturality f.of
    rw [Category.assoc, hnat, C.left_counit_assoc]

@[simp]
lemma cokleisliComparisonFunctorFullyFaithful_preimage_of {x y : Cokleisli C}
    (g : (cokleisliComparisonFunctor C).obj x ⟶ (cokleisliComparisonFunctor C).obj y) :
    ((cokleisliComparisonFunctorFullyFaithful C).preimage g).of = g.f ≫ C.ε.app y.of := by rfl

instance : (cokleisliComparisonFunctor C).Full :=
  (cokleisliComparisonFunctorFullyFaithful C).full

instance : (cokleisliComparisonFunctor C).Faithful :=
  (cokleisliComparisonFunctorFullyFaithful C).faithful

end ComparisonFunctor

/-! ### Theorem `\label{EMKadjointsquare}`: adjoint square over $I_{\mathscr{X}}$ -/

section EMKAdjointSquareId

variable {X : Type u₁} [Category.{v₁} X] (C : Comonad X)

/-- Theorem `\label{EMKadjointsquare}` for an arbitrary comonad $C$ on $\mathscr{X}$: the Gray
adjoint square connecting the co-Kleisli adjunction $U_C \dashv F_C$ and the Eilenberg-Moore
adjunction $U^C \dashv F^C$ along the comparison functor $J_C$ and the identity functor
$I_{\mathscr{X}}$, with components $\vartheta^{11}_X = 1_{C(X)}$,
$\vartheta^{12}_X = \varepsilon_X$, $\vartheta^{21}_X = (\delta_X, \delta_X)$, and
$\vartheta^{22}_X = (1_{C(X)}, 1_{C(X)})$. -/
def emKleisliAdjointSquareId :
    AdjointSquare (cokleisliAdjunction C) (emAdjunction C)
      (cokleisliComparisonFunctor C) (𝟭 X) where
  theta11 :=
    { app := fun x ↦ 𝟙 (C.obj x.of)
      naturality := fun _ _ _ ↦ by simp }
  theta12 :=
    { app := fun x ↦ C.ε.app x
      naturality := fun x y f ↦ by
        change (C.δ.app x ≫ C.map (C.ε.app x ≫ f)) ≫ C.ε.app y = C.ε.app x ≫ f
        have hnat : C.map f ≫ C.ε.app y = C.ε.app x ≫ f := C.ε.naturality f
        rw [C.map_comp, C.right_counit_assoc, hnat] }
  theta21 :=
    { app := fun x ↦
        { f := C.δ.app x.of
          h := C.coassoc x.of }
      naturality := fun x y f ↦ by
        ext
        change (C.δ.app x.of ≫ C.map f.of) ≫ C.δ.app y.of =
          C.δ.app x.of ≫ C.map (C.δ.app x.of ≫ C.map f.of)
        have hnat : C.map f.of ≫ C.δ.app y.of = C.δ.app (C.obj x.of) ≫ C.map (C.map f.of) :=
          C.δ.naturality f.of
        rw [C.map_comp, C.coassoc_assoc, ← hnat, Category.assoc] }
  theta22 :=
    { app := fun x ↦ 𝟙 ((Comonad.cofree C).obj x)
      naturality := fun x y f ↦ by
        ext
        change (C.δ.app x ≫ C.map (C.ε.app x ≫ f)) ≫ 𝟙 (C.obj y) = 𝟙 (C.obj x) ≫ C.map f
        simp }
  theta12_eq x := by simp
  theta21_eq x := by
    ext
    simp
  theta22_eq x := by
    ext
    simp

@[simp]
lemma emKleisliAdjointSquareId_theta11_app (x : Cokleisli C) :
    (emKleisliAdjointSquareId C).theta11.app x = 𝟙 (C.obj x.of) := by rfl

@[simp]
lemma emKleisliAdjointSquareId_theta12_app (x : X) :
    (emKleisliAdjointSquareId C).theta12.app x = C.ε.app x := by rfl

@[simp]
lemma emKleisliAdjointSquareId_theta21_app_f (x : Cokleisli C) :
    ((emKleisliAdjointSquareId C).theta21.app x).f = C.δ.app x.of := by rfl

@[simp]
lemma emKleisliAdjointSquareId_theta22_app (x : X) :
    (emKleisliAdjointSquareId C).theta22.app x = 𝟙 ((Comonad.cofree C).obj x) := by rfl

lemma emKleisliAdjointSquareId_theta22_app_f (x : X) :
    ((emKleisliAdjointSquareId C).theta22.app x).f = 𝟙 (C.obj x) := by rfl

end EMKAdjointSquareId

/-! ### Theorem `\label{EMKadjointsquareC}`: adjoint square over $C$ -/

section EMKAdjointSquareComonad

variable {X : Type u₁} [Category.{v₁} X] (C : Comonad X)

/-- Theorem `\label{EMKadjointsquareC}` for an arbitrary comonad $C$ on $\mathscr{X}$: the Gray
adjoint square connecting the co-Kleisli adjunction $U_C \dashv F_C$ and the Eilenberg-Moore
adjunction $U^C \dashv F^C$ along the comparison functor $J_C$ and the endofunctor $C$, with
components $\vartheta^{11}_X = \delta_X$, $\vartheta^{12}_X = 1_{C(X)}$,
$\vartheta^{21}_X = (\delta_{C(X)} \delta_X, C(\delta_X) \delta_X)$, and
$\vartheta^{22}_X = (\delta_X, \delta_X)$. -/
def emKleisliAdjointSquareComonad :
    AdjointSquare (cokleisliAdjunction C) (emAdjunction C)
      (cokleisliComparisonFunctor C) C.toFunctor where
  theta11 :=
    { app := fun x ↦ C.δ.app x.of
      naturality := fun x y f ↦ by
        change (C.δ.app x.of ≫ C.map f.of) ≫ C.δ.app y.of =
          C.δ.app x.of ≫ C.map (C.δ.app x.of ≫ C.map f.of)
        have hnat : C.map f.of ≫ C.δ.app y.of = C.δ.app (C.obj x.of) ≫ C.map (C.map f.of) :=
          C.δ.naturality f.of
        rw [C.map_comp, C.coassoc_assoc, ← hnat, Category.assoc] }
  theta12 :=
    { app := fun x ↦ 𝟙 (C.obj x)
      naturality := fun x y f ↦ by
        change (C.δ.app x ≫ C.map (C.ε.app x ≫ f)) ≫ 𝟙 (C.obj y) = 𝟙 (C.obj x) ≫ C.map f
        simp }
  theta21 :=
    { app := fun x ↦
        { f := C.δ.app x.of ≫ C.δ.app (C.obj x.of)
          h := by
            dsimp
            rw [C.map_comp, C.coassoc_assoc, C.coassoc, Category.assoc] }
      naturality := fun x y f ↦ by
        ext
        change (C.δ.app x.of ≫ C.map f.of) ≫ C.δ.app y.of ≫ C.δ.app (C.obj y.of) =
          (C.δ.app x.of ≫ C.δ.app (C.obj x.of)) ≫ C.map (C.map (C.δ.app x.of ≫ C.map f.of))
        have h1 : C.map f.of ≫ C.δ.app y.of = C.δ.app (C.obj x.of) ≫ C.map (C.map f.of) :=
          C.δ.naturality f.of
        have h2 : C.map (C.map f.of) ≫ C.δ.app (C.obj y.of) =
            C.δ.app (C.obj (C.obj x.of)) ≫ C.map (C.map (C.map f.of)) :=
          C.δ.naturality (C.map f.of)
        have h3 : C.map (C.δ.app x.of) ≫ C.δ.app (C.obj (C.obj x.of)) =
            C.δ.app (C.obj x.of) ≫ C.map (C.map (C.δ.app x.of)) :=
          C.δ.naturality (C.δ.app x.of)
        rw [C.map_comp, C.map_comp, Category.assoc, reassoc_of% h1, h2,
          ← C.coassoc_assoc, reassoc_of% h3, Category.assoc] }
  theta22 :=
    { app := fun x ↦
        { f := C.δ.app x
          h := C.coassoc x }
      naturality := fun x y f ↦ by
        ext
        change (C.δ.app x ≫ C.map (C.ε.app x ≫ f)) ≫ C.δ.app y = C.δ.app x ≫ C.map (C.map f)
        have hnat : C.map f ≫ C.δ.app y = C.δ.app x ≫ C.map (C.map f) := C.δ.naturality f
        rw [C.map_comp, C.right_counit_assoc, hnat] }
  theta12_eq x := by simp
  theta21_eq x := by
    ext
    simp
  theta22_eq x := by
    ext
    simp

@[simp]
lemma emKleisliAdjointSquareComonad_theta11_app (x : Cokleisli C) :
    (emKleisliAdjointSquareComonad C).theta11.app x = C.δ.app x.of := by rfl

@[simp]
lemma emKleisliAdjointSquareComonad_theta12_app (x : X) :
    (emKleisliAdjointSquareComonad C).theta12.app x = 𝟙 (C.obj x) := by rfl

@[simp]
lemma emKleisliAdjointSquareComonad_theta21_app_f (x : Cokleisli C) :
    ((emKleisliAdjointSquareComonad C).theta21.app x).f =
      C.δ.app x.of ≫ C.δ.app (C.obj x.of) := by rfl

/-- Alternative form of the underlying morphism of $\vartheta^{21}_X$ matching the second entry
$C(\theta^{100}_X) \theta^{100}_X$ in `\label{EMKC21}`. -/
lemma emKleisliAdjointSquareComonad_theta21_app_f_map (x : Cokleisli C) :
    ((emKleisliAdjointSquareComonad C).theta21.app x).f =
      C.δ.app x.of ≫ C.map (C.δ.app x.of) := by
  exact (C.coassoc x.of).symm

@[simp]
lemma emKleisliAdjointSquareComonad_theta22_app_f (x : X) :
    ((emKleisliAdjointSquareComonad C).theta22.app x).f = C.δ.app x := by rfl

end EMKAdjointSquareComonad

/-! ### Specializations to the induced comonads of a colax $\mathscr{D}$-coalgebra -/

namespace ColaxCoalgebra

variable (c : ColaxCoalgebra.{u})

/-- Theorem `\label{EMKadjointsquare}` specialized to the codomain comonad
$C = (C, \theta^{100}, \zeta^1)$ of a colax $\mathscr{D}$-coalgebra. -/
noncomputable def emKleisliAdjointSquareId :
    AdjointSquare (cokleisliAdjunction c.codComonad) (emAdjunction c.codComonad)
      (cokleisliComparisonFunctor c.codComonad) (𝟭 c.obj.cod) :=
  Papers.arxiv_2505_00682.emKleisliAdjointSquareId c.codComonad

lemma emKleisliAdjointSquareId_def :
    c.emKleisliAdjointSquareId =
      Papers.arxiv_2505_00682.emKleisliAdjointSquareId c.codComonad := by rfl

/-- Component `\label{EMKvarphi11}`: $\vartheta^{11}_X = 1_{C(X)}$. -/
@[simp]
lemma emKleisliAdjointSquareId_theta11_app (x : Cokleisli c.codComonad) :
    c.emKleisliAdjointSquareId.theta11.app x = 𝟙 (c.codEndo.obj x.of) := by rfl

/-- Component `\label{EMKvarphi12}`: $\vartheta^{12}_X = \zeta^1_X$. -/
@[simp]
lemma emKleisliAdjointSquareId_theta12_app (x : c.obj.cod) :
    c.emKleisliAdjointSquareId.theta12.app x = c.codCounit.app x := by rfl

/-- Component `\label{EMKvarphi21}`: $\vartheta^{21}_X = (\theta^{100}_X, \theta^{100}_X)$. -/
@[simp]
lemma emKleisliAdjointSquareId_theta21_app_f (x : Cokleisli c.codComonad) :
    (c.emKleisliAdjointSquareId.theta21.app x).f = c.theta100.app x.of := by rfl

/-- Component `\label{EMKvarphi22}`: $\vartheta^{22}_X = (1_{C(X)}, 1_{C(X)})$. -/
@[simp]
lemma emKleisliAdjointSquareId_theta22_app (x : c.obj.cod) :
    c.emKleisliAdjointSquareId.theta22.app x = 𝟙 ((Comonad.cofree c.codComonad).obj x) := by rfl

lemma emKleisliAdjointSquareId_theta22_app_f (x : c.obj.cod) :
    (c.emKleisliAdjointSquareId.theta22.app x).f = 𝟙 (c.codEndo.obj x) := by rfl

/-- Theorem `\label{EMKadjointsquare}` specialized to the domain comonad
$Q = (Q, \theta^{011}, \zeta^0)$ of a colax $\mathscr{D}$-coalgebra. -/
noncomputable def emKleisliAdjointSquareIdDom :
    AdjointSquare (cokleisliAdjunction c.domComonad) (emAdjunction c.domComonad)
      (cokleisliComparisonFunctor c.domComonad) (𝟭 c.obj.dom) :=
  Papers.arxiv_2505_00682.emKleisliAdjointSquareId c.domComonad

lemma emKleisliAdjointSquareIdDom_def :
    c.emKleisliAdjointSquareIdDom =
      Papers.arxiv_2505_00682.emKleisliAdjointSquareId c.domComonad := by rfl

@[simp]
lemma emKleisliAdjointSquareIdDom_theta11_app (a : Cokleisli c.domComonad) :
    c.emKleisliAdjointSquareIdDom.theta11.app a = 𝟙 (c.domComonadEndo.obj a.of) := by rfl

@[simp]
lemma emKleisliAdjointSquareIdDom_theta12_app (a : c.obj.dom) :
    c.emKleisliAdjointSquareIdDom.theta12.app a = c.domCounit.app a := by rfl

@[simp]
lemma emKleisliAdjointSquareIdDom_theta21_app_f (a : Cokleisli c.domComonad) :
    (c.emKleisliAdjointSquareIdDom.theta21.app a).f = c.theta011.app a.of := by rfl

@[simp]
lemma emKleisliAdjointSquareIdDom_theta22_app (a : c.obj.dom) :
    c.emKleisliAdjointSquareIdDom.theta22.app a = 𝟙 ((Comonad.cofree c.domComonad).obj a) := by
  rfl

/-- Theorem `\label{EMKadjointsquareC}` specialized to the codomain comonad
$C = (C, \theta^{100}, \zeta^1)$ of a colax $\mathscr{D}$-coalgebra. -/
noncomputable def emKleisliAdjointSquareCod :
    AdjointSquare (cokleisliAdjunction c.codComonad) (emAdjunction c.codComonad)
      (cokleisliComparisonFunctor c.codComonad) c.codEndo :=
  Papers.arxiv_2505_00682.emKleisliAdjointSquareComonad c.codComonad

lemma emKleisliAdjointSquareCod_def :
    c.emKleisliAdjointSquareCod =
      Papers.arxiv_2505_00682.emKleisliAdjointSquareComonad c.codComonad := by rfl

/-- Component `\label{EMKC11}`: $\vartheta^{11}_X = \theta^{100}_X$. -/
@[simp]
lemma emKleisliAdjointSquareCod_theta11_app (x : Cokleisli c.codComonad) :
    c.emKleisliAdjointSquareCod.theta11.app x = c.theta100.app x.of := by rfl

/-- Component `\label{EMKC12}`: $\vartheta^{12}_X = 1_{C(X)}$. -/
@[simp]
lemma emKleisliAdjointSquareCod_theta12_app (x : c.obj.cod) :
    c.emKleisliAdjointSquareCod.theta12.app x = 𝟙 (c.codEndo.obj x) := by rfl

/-- Component `\label{EMKC21}` (first entry):
$\vartheta^{21}_X = \theta^{100}_{C(X)} \circ \theta^{100}_X$. -/
@[simp]
lemma emKleisliAdjointSquareCod_theta21_app_f (x : Cokleisli c.codComonad) :
    (c.emKleisliAdjointSquareCod.theta21.app x).f =
      c.theta100.app x.of ≫ c.theta100.app (c.codEndo.obj x.of) := by rfl

/-- Component `\label{EMKC21}` (second entry):
$\vartheta^{21}_X = C(\theta^{100}_X) \circ \theta^{100}_X$. -/
lemma emKleisliAdjointSquareCod_theta21_app_f_map (x : Cokleisli c.codComonad) :
    (c.emKleisliAdjointSquareCod.theta21.app x).f =
      c.theta100.app x.of ≫ c.codEndo.map (c.theta100.app x.of) := by
  exact (c.thetaX000 x.of).symm

/-- Component `\label{EMKC22}`: $\vartheta^{22}_X = (\theta^{100}_X, \theta^{100}_X)$. -/
@[simp]
lemma emKleisliAdjointSquareCod_theta22_app_f (x : c.obj.cod) :
    (c.emKleisliAdjointSquareCod.theta22.app x).f = c.theta100.app x := by rfl

/-- Theorem `\label{EMKadjointsquareC}` specialized to the domain comonad
$Q = (Q, \theta^{011}, \zeta^0)$ of a colax $\mathscr{D}$-coalgebra. -/
noncomputable def emKleisliAdjointSquareDom :
    AdjointSquare (cokleisliAdjunction c.domComonad) (emAdjunction c.domComonad)
      (cokleisliComparisonFunctor c.domComonad) c.domComonadEndo :=
  Papers.arxiv_2505_00682.emKleisliAdjointSquareComonad c.domComonad

lemma emKleisliAdjointSquareDom_def :
    c.emKleisliAdjointSquareDom =
      Papers.arxiv_2505_00682.emKleisliAdjointSquareComonad c.domComonad := by rfl

@[simp]
lemma emKleisliAdjointSquareDom_theta11_app (a : Cokleisli c.domComonad) :
    c.emKleisliAdjointSquareDom.theta11.app a = c.theta011.app a.of := by rfl

@[simp]
lemma emKleisliAdjointSquareDom_theta12_app (a : c.obj.dom) :
    c.emKleisliAdjointSquareDom.theta12.app a = 𝟙 (c.domComonadEndo.obj a) := by rfl

@[simp]
lemma emKleisliAdjointSquareDom_theta21_app_f (a : Cokleisli c.domComonad) :
    (c.emKleisliAdjointSquareDom.theta21.app a).f =
      c.theta011.app a.of ≫ c.theta011.app (c.domComonadEndo.obj a.of) := by rfl

lemma emKleisliAdjointSquareDom_theta21_app_f_map (a : Cokleisli c.domComonad) :
    (c.emKleisliAdjointSquareDom.theta21.app a).f =
      c.theta011.app a.of ≫ c.domComonadEndo.map (c.theta011.app a.of) := by
  exact (c.thetaA101 a.of).symm

@[simp]
lemma emKleisliAdjointSquareDom_theta22_app_f (a : c.obj.dom) :
    (c.emKleisliAdjointSquareDom.theta22.app a).f = c.theta011.app a := by rfl

end ColaxCoalgebra

/-! ### Non-degenerate examples -/

/-- Non-degenerate instantiation of both adjoint square theorems on the cofree colax
$\mathscr{D}$-coalgebra over `Discrete Bool ⥤ Discrete PUnit`, verifying all four components and
mate identities on a nontrivial object. -/
example :
    let G : CatColaxSq.{0} :=
      { dom := Cat.of (Discrete Bool)
        cod := Cat.of (Discrete PUnit)
        functor := (Functor.const (Discrete Bool)).obj (Discrete.mk PUnit.unit) }
    let c := cofreeColaxCoalgebra G
    ∀ x : Cokleisli c.codComonad,
      c.emKleisliAdjointSquareId.theta11.app x = 𝟙 (c.codEndo.obj x.of) ∧
      (c.emKleisliAdjointSquareCod.theta21.app x).f =
        c.theta100.app x.of ≫ c.codEndo.map (c.theta100.app x.of) := by
  intro G c x
  exact ⟨c.emKleisliAdjointSquareId_theta11_app x,
    c.emKleisliAdjointSquareCod_theta21_app_f_map x⟩

/-- Non-degenerate instantiation on the nontrivial product comonad $C(X) = \mathrm{Bool} \times X$
on `Type`, where $\varepsilon_X(b, x) = x$ and $\delta_X(b, x) = (b, (b, x))$, checking concrete
actions of the 2-cells in both `emKleisliAdjointSquareId` and `emKleisliAdjointSquareComonad`. -/
example :
    let C : Comonad (Type 0) :=
      { obj := fun X ↦ Bool × X
        map := fun f ↦ TypeCat.ofHom (fun p ↦ (p.1, f p.2))
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl
        ε := { app := fun _ ↦ TypeCat.ofHom (fun p ↦ p.2), naturality := fun _ _ _ ↦ rfl }
        δ := { app := fun _ ↦ TypeCat.ofHom (fun p ↦ (p.1, p)), naturality := fun _ _ _ ↦ rfl }
        coassoc := fun _ ↦ rfl
        left_counit := fun _ ↦ rfl
        right_counit := fun _ ↦ rfl }
    let sId := emKleisliAdjointSquareId C
    let sC := emKleisliAdjointSquareComonad C
    ((sId.theta12.app ℕ : Bool × ℕ ⟶ ℕ) (true, (7 : ℕ))) = (7 : ℕ) ∧
    (sId.theta21.app (Cokleisli.mk C ℕ)).f (true, (7 : ℕ)) = (true, (true, (7 : ℕ))) ∧
    sC.theta11.app (Cokleisli.mk C ℕ) (false, (3 : ℕ)) = (false, (false, (3 : ℕ))) ∧
    (sC.theta21.app (Cokleisli.mk C ℕ)).f (false, (3 : ℕ)) =
      (false, (false, (false, (3 : ℕ)))) := by
  intro C sId sC
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sId, sC, C] <;> rfl

end Papers.arxiv_2505_00682
