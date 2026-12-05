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

public import Papers.arxiv_2505_00682.CoalgebraComponents

/-!
# Comma-Category Cube Diagrams and Co-Kleisli Liftings

This module formalizes Section 2 (lines 1600–1810 of `TACCO2.tex`) of Igor Baković, *"Comma
2-comonad I: Eilenberg-Moore 2-category of colax coalgebras"* (`arXiv:2505.00682`):

1. 3×3 grids of commuting cubes in the comma category $(\mathscr{X}, G)$, their vertical and
   horizontal composites, and their outer cubes (`xprop_cube00`–`xprop_outer_cube` and
   `aprop_cube00`–`aprop_outer_cube`).
2. Co-Kleisli liftings $\widetilde{K} : \mathscr{X}_C \to \mathscr{A}_Q$ and
   $\widetilde{H} : \mathscr{A}_Q \to \mathscr{X}_C$ (`kleisliLiftK`, `kleisliLiftH`), and their
   strict commutation with `Cokleisli.Adjunction.toCokleisli` ($F_C, F_Q$).

## Main declarations

- `Papers.arxiv_2505_00682.ColaxCoalgebra.theta1Left`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.theta1Right`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.theta0Left`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.theta0Right`: comma-category components of
  $\bm{\theta}$.
- `Papers.arxiv_2505_00682.ColaxCoalgebra.xprop_outer_cube`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.aprop_outer_cube`: outer cube commutativity.
- `Papers.arxiv_2505_00682.ColaxCoalgebra.kleisliLiftK`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.kleisliLiftK_toCokleisli`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.kleisliLiftH`,
  `Papers.arxiv_2505_00682.ColaxCoalgebra.kleisliLiftH_toCokleisli`: co-Kleisli liftings.

## Source correspondence

- Section 2 (`TACCO2.tex`, lines 1601–1808):
  - `\label{Xprop}`: `ColaxCoalgebra.xprop_cube00`–`xprop_outer_cube`
  - `\label{Aprop}`: `ColaxCoalgebra.aprop_cube00`–`aprop_outer_cube`
  - `\label{KKleisliliftingprop}`, `\label{KKlifting}`:
    `ColaxCoalgebra.kleisliLiftK`, `ColaxCoalgebra.kleisliLiftK_toCokleisli`
  - `\label{HKleisliliftingprop}`, `\label{Hliftingdef}`:
    `ColaxCoalgebra.kleisliLiftH`, `ColaxCoalgebra.kleisliLiftH_toCokleisli`

## Formalization Notes

See `Papers/arxiv_2505_00682/SplitCoalgebrasAndEMLift.lean` and `README.md#formalization-notes`
for the verified counterexamples showing that `kleisliLiftK` and `kleisliLiftH` commute strictly
with `toCokleisli` ($F_C, F_Q$) rather than `fromCokleisli` ($U_C, U_Q$).

All proofs in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_00682

open CategoryTheory CategoryTheory.Bicategory CatColaxSq

universe u

namespace ColaxCoalgebra

variable (c : ColaxCoalgebra.{u})

/-! ### Comma-category morphisms extracted from the comultiplication 2-cell -/

/-- Left component $(\theta^{100}_X, \theta^{110}_X) : \mathbf{F}_1(X) \to \mathbf{F}_1(C(X))$
in $(\mathscr{X}, G)$. -/
@[expose] noncomputable def theta1Left (X : c.obj.cod) :
    (c.coact.bottom.obj X : Comma (𝟭 c.obj.cod) c.obj.functor) ⟶
      c.coact.bottom.obj (c.codEndo.obj X) :=
  (c.comulCell.bottom.app X).left

/-- Right component $(\theta^{101}_X, \theta^{111}_X) : \mathbf{F}_1(X) \to \mathbf{F}_0(K(X))$
in $(\mathscr{X}, G)$. -/
@[expose] noncomputable def theta1Right (X : c.obj.cod) :
    (c.coact.bottom.obj X : Comma (𝟭 c.obj.cod) c.obj.functor) ⟶
      c.coact.top.obj (c.kleisliRight.obj X) :=
  (c.comulCell.bottom.app X).right

/-- Left component $(\theta^{000}_A, \theta^{010}_A) : \mathbf{F}_0(A) \to \mathbf{F}_1(H(A))$
in $(\mathscr{X}, G)$. -/
@[expose] noncomputable def theta0Left (A : c.obj.dom) :
    (c.coact.top.obj A : Comma (𝟭 c.obj.cod) c.obj.functor) ⟶
      c.coact.bottom.obj (c.domEndo.obj A) :=
  (c.comulCell.top.app A).left

/-- Right component $(\theta^{001}_A, \theta^{011}_A) : \mathbf{F}_0(A) \to \mathbf{F}_0(Q(A))$
in $(\mathscr{X}, G)$. -/
@[expose] noncomputable def theta0Right (A : c.obj.dom) :
    (c.coact.top.obj A : Comma (𝟭 c.obj.cod) c.obj.functor) ⟶
      c.coact.top.obj (c.domComonadEndo.obj A) :=
  (c.comulCell.top.app A).right

@[simp] lemma theta1Left_left (X : c.obj.cod) : (c.theta1Left X).left = c.theta100.app X := rfl
@[simp] lemma theta1Left_right (X : c.obj.cod) : (c.theta1Left X).right = c.theta110.app X := rfl
@[simp] lemma theta1Right_left (X : c.obj.cod) : (c.theta1Right X).left = c.theta101.app X := rfl
@[simp] lemma theta1Right_right (X : c.obj.cod) : (c.theta1Right X).right = c.theta111.app X := rfl
@[simp] lemma theta0Left_left (A : c.obj.dom) : (c.theta0Left A).left = c.theta000.app A := rfl
@[simp] lemma theta0Left_right (A : c.obj.dom) : (c.theta0Left A).right = c.theta010.app A := rfl
@[simp] lemma theta0Right_left (A : c.obj.dom) : (c.theta0Right A).left = c.theta001.app A := rfl
@[simp] lemma theta0Right_right (A : c.obj.dom) : (c.theta0Right A).right = c.theta011.app A := rfl

/-- Factorization of `theta1Right X` across row/column 0 of `Xprop`. -/
lemma theta1Left_comp_factor (X : c.obj.cod) :
    c.theta1Left X ≫ c.coact.bottom.map (c.codUnit.app X) ≫
        c.coact.natTrans.app (c.kleisliRight.obj X) =
      c.theta1Right X :=
  CommaMorphism.ext (c.theta1eq3 X) (c.theta1eq4 X)

/-- Factorization of `theta0Right A` across row/column 0 of `Aprop`. -/
lemma theta0Left_comp_factor (A : c.obj.dom) :
    c.theta0Left A ≫ c.coact.bottom.map (c.domUnit.app A) ≫
        c.coact.natTrans.app (c.domComonadEndo.obj A) =
      c.theta0Right A :=
  CommaMorphism.ext (c.theta0eq3 A) (c.theta0eq4 A)

/-- Naturality of `theta1Left` in $(\mathscr{X}, G)$. -/
lemma theta1Left_naturality {X Y : c.obj.cod} (f : X ⟶ Y) :
    c.coact.bottom.map f ≫ c.theta1Left Y =
      c.theta1Left X ≫ c.coact.bottom.map (c.codEndo.map f) :=
  CommaMorphism.ext (c.theta100.naturality f) (c.theta110.naturality f)

/-- Naturality of `theta1Right` in $(\mathscr{X}, G)$. -/
lemma theta1Right_naturality {X Y : c.obj.cod} (f : X ⟶ Y) :
    c.coact.bottom.map f ≫ c.theta1Right Y =
      c.theta1Right X ≫ c.coact.top.map (c.kleisliRight.map f) :=
  CommaMorphism.ext (c.theta101.naturality f) (c.theta111.naturality f)

/-! ### Proposition `Xprop`: 3×3 grid of commuting cubes in $(\mathscr{X}, G)$ -/

/-- Cube `(0, 0)` of Proposition `Xprop` (`thetaX000`, `thetaX110`). -/
lemma xprop_cube00 (X : c.obj.cod) :
    c.theta1Left X ≫ c.theta1Left (c.codEndo.obj X) =
      c.theta1Left X ≫ c.coact.bottom.map (c.theta100.app X) :=
  CommaMorphism.ext (c.thetaX000 X).symm (c.thetaX110 X).symm

/-- Cube `(0, 1)` of Proposition `Xprop` (naturality of `theta1Left`). -/
lemma xprop_cube01 (X : c.obj.cod) :
    c.coact.bottom.map (c.codUnit.app X) ≫
        c.theta1Left (c.obj.functor.obj (c.kleisliRight.obj X)) =
      c.theta1Left (c.codEndo.obj X) ≫ c.coact.bottom.map (c.codEndo.map (c.codUnit.app X)) :=
  c.theta1Left_naturality (c.codUnit.app X)

/-- Cube `(0, 2)` of Proposition `Xprop` (`thetaAcompeq1`, `thetaAcompeq2`). -/
lemma xprop_cube02 (X : c.obj.cod) :
    c.coact.natTrans.app (c.kleisliRight.obj X) ≫ c.theta0Left (c.kleisliRight.obj X) =
      c.theta1Left (c.obj.functor.obj (c.kleisliRight.obj X)) ≫
        c.coact.bottom.map (c.omega.app (c.kleisliRight.obj X)) :=
  CommaMorphism.ext (c.thetaAcompeq1 (c.kleisliRight.obj X)).symm
    (c.thetaAcompeq2 (c.kleisliRight.obj X)).symm

/-- Cube `(1, 0)` of Proposition `Xprop` (`theta1eq1`). -/
lemma xprop_cube10 (X : c.obj.cod) :
    c.coact.bottom.map (c.theta100.app X) ≫
        c.coact.bottom.map (c.codUnit.app (c.codEndo.obj X)) =
      c.coact.bottom.map (c.codUnit.app X) ≫
        c.coact.bottom.map (c.obj.functor.map (c.theta110.app X)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, c.theta1eq1 X]

/-- Cube `(1, 1)` of Proposition `Xprop` (naturality of `codUnit`). -/
lemma xprop_cube11 (X : c.obj.cod) :
    c.coact.bottom.map (c.codEndo.map (c.codUnit.app X)) ≫
        c.coact.bottom.map (c.codUnit.app (c.obj.functor.obj (c.kleisliRight.obj X))) =
      c.coact.bottom.map (c.codUnit.app (c.codEndo.obj X)) ≫
        c.coact.bottom.map (c.obj.functor.map (c.kleisliRight.map (c.codUnit.app X))) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg c.coact.bottom.map (c.codUnit.naturality (c.codUnit.app X))

/-- Cube `(1, 2)` of Proposition `Xprop` (`eta_eps_eq_omega_chi`). -/
lemma xprop_cube12 (X : c.obj.cod) :
    c.coact.bottom.map (c.omega.app (c.kleisliRight.obj X)) ≫
        c.coact.bottom.map (c.domUnit.app (c.kleisliRight.obj X)) =
      c.coact.bottom.map (c.codUnit.app (c.obj.functor.obj (c.kleisliRight.obj X))) ≫
        c.coact.bottom.map (c.obj.functor.map (c.epsilon.app (c.kleisliRight.obj X))) := by
  rw [← Functor.map_comp, ← Functor.map_comp, c.eta_eps_eq_omega_chi (c.kleisliRight.obj X)]

/-- Cube `(2, 0)` of Proposition `Xprop` (naturality of `c.coact.natTrans`). -/
lemma xprop_cube20 (X : c.obj.cod) :
    c.coact.bottom.map (c.obj.functor.map (c.theta110.app X)) ≫
        c.coact.natTrans.app (c.kleisliRight.obj (c.codEndo.obj X)) =
      c.coact.natTrans.app (c.kleisliRight.obj X) ≫ c.coact.top.map (c.theta110.app X) :=
  c.coact.natTrans.naturality (c.theta110.app X)

/-- Cube `(2, 1)` of Proposition `Xprop` (naturality of `c.coact.natTrans`). -/
lemma xprop_cube21 (X : c.obj.cod) :
    c.coact.bottom.map (c.obj.functor.map (c.kleisliRight.map (c.codUnit.app X))) ≫
        c.coact.natTrans.app (c.kleisliRight.obj (c.obj.functor.obj (c.kleisliRight.obj X))) =
      c.coact.natTrans.app (c.kleisliRight.obj (c.codEndo.obj X)) ≫
        c.coact.top.map (c.kleisliRight.map (c.codUnit.app X)) :=
  c.coact.natTrans.naturality (c.kleisliRight.map (c.codUnit.app X))

/-- Cube `(2, 2)` of Proposition `Xprop` (naturality of `c.coact.natTrans`). -/
lemma xprop_cube22 (X : c.obj.cod) :
    c.coact.bottom.map (c.obj.functor.map (c.epsilon.app (c.kleisliRight.obj X))) ≫
        c.coact.natTrans.app (c.domComonadEndo.obj (c.kleisliRight.obj X)) =
      c.coact.natTrans.app (c.kleisliRight.obj (c.obj.functor.obj (c.kleisliRight.obj X))) ≫
        c.coact.top.map (c.epsilon.app (c.kleisliRight.obj X)) :=
  c.coact.natTrans.naturality (c.epsilon.app (c.kleisliRight.obj X))

/-- Vertical composite of column 0 in Proposition `Xprop` (`thetaX010`, `thetaX100`). -/
lemma xprop_vert_cube0 (X : c.obj.cod) :
    c.theta1Left X ≫ c.theta1Right (c.codEndo.obj X) =
      c.theta1Right X ≫ c.coact.top.map (c.theta110.app X) := by
  rw [← c.theta1Left_comp_factor (c.codEndo.obj X), ← c.theta1Left_comp_factor X,
    ← Category.assoc, c.xprop_cube00 X, Category.assoc, ← Category.assoc (c.coact.bottom.map _),
    c.xprop_cube10 X, Category.assoc, c.xprop_cube20 X, Category.assoc, Category.assoc]

/-- Vertical composite of column 1 in Proposition `Xprop`. -/
lemma xprop_vert_cube1 (X : c.obj.cod) :
    c.coact.bottom.map (c.codUnit.app X) ≫
        c.theta1Right (c.obj.functor.obj (c.kleisliRight.obj X)) =
      c.theta1Right (c.codEndo.obj X) ≫ c.coact.top.map (c.kleisliRight.map (c.codUnit.app X)) :=
  c.theta1Right_naturality (c.codUnit.app X)

/-- Vertical composite of column 2 in Proposition `Xprop` (`thetaAcompeq3`, `thetaAcompeq4`). -/
lemma xprop_vert_cube2 (X : c.obj.cod) :
    c.coact.natTrans.app (c.kleisliRight.obj X) ≫ c.theta0Right (c.kleisliRight.obj X) =
      c.theta1Right (c.obj.functor.obj (c.kleisliRight.obj X)) ≫
        c.coact.top.map (c.epsilon.app (c.kleisliRight.obj X)) := by
  rw [← c.theta0Left_comp_factor (c.kleisliRight.obj X),
    ← c.theta1Left_comp_factor (c.obj.functor.obj (c.kleisliRight.obj X)),
    ← Category.assoc, c.xprop_cube02 X, Category.assoc, ← Category.assoc (c.coact.bottom.map _),
    c.xprop_cube12 X, Category.assoc, c.xprop_cube22 X, Category.assoc, Category.assoc]

/-- Horizontal composite of row 0 in Proposition `Xprop` (`thetaX001`, `thetaX111`). -/
lemma xprop_horiz_cube0 (X : c.obj.cod) :
    c.theta1Right X ≫ c.theta0Left (c.kleisliRight.obj X) =
      c.theta1Left X ≫ c.coact.bottom.map (c.theta101.app X) := by
  rw [← c.theta1Left_comp_factor X, Category.assoc, Category.assoc, c.xprop_cube02 X,
    ← Category.assoc (c.coact.bottom.map _), c.xprop_cube01 X,
    ← Category.assoc (c.theta1Left X), ← Category.assoc (c.theta1Left X), c.xprop_cube00 X,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, c.theta1eq3 X]

/-- Horizontal composite of row 1 in Proposition `Xprop` (`theta1eq2`). -/
lemma xprop_horiz_cube1 (X : c.obj.cod) :
    c.coact.bottom.map (c.theta101.app X) ≫
        c.coact.bottom.map (c.domUnit.app (c.kleisliRight.obj X)) =
      c.coact.bottom.map (c.codUnit.app X) ≫
        c.coact.bottom.map (c.obj.functor.map (c.theta111.app X)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, c.theta1eq2 X]

/-- Horizontal composite of row 2 in Proposition `Xprop`. -/
lemma xprop_horiz_cube2 (X : c.obj.cod) :
    c.coact.bottom.map (c.obj.functor.map (c.theta111.app X)) ≫
        c.coact.natTrans.app (c.domComonadEndo.obj (c.kleisliRight.obj X)) =
      c.coact.natTrans.app (c.kleisliRight.obj X) ≫ c.coact.top.map (c.theta111.app X) :=
  c.coact.natTrans.naturality (c.theta111.app X)

/-- Final outer composite cube of Proposition `Xprop` (`thetaX011`, `thetaX101`). -/
lemma xprop_outer_cube (X : c.obj.cod) :
    c.theta1Right X ≫ c.theta0Right (c.kleisliRight.obj X) =
      c.theta1Right X ≫ c.coact.top.map (c.theta111.app X) := by
  rw [← c.theta1Left_comp_factor X, Category.assoc, Category.assoc, c.xprop_vert_cube2 X,
    ← Category.assoc (c.coact.bottom.map _), c.xprop_vert_cube1 X,
    ← Category.assoc (c.theta1Left X), ← Category.assoc (c.theta1Left X), c.xprop_vert_cube0 X,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
    c.theta1eq4 X, ← Category.assoc (c.theta1Left X), c.theta1Left_comp_factor X]

/-! ### Proposition `Aprop`: 3×3 grid of commuting cubes for $A \in \mathscr{A}$ -/

/-- Cube `(0, 0)` of Proposition `Aprop` (`thetaA000`, `thetaA110`). -/
lemma aprop_cube00 (A : c.obj.dom) :
    c.theta0Left A ≫ c.theta1Left (c.domEndo.obj A) =
      c.theta0Left A ≫ c.coact.bottom.map (c.theta000.app A) :=
  CommaMorphism.ext (c.thetaA000 A).symm (c.thetaA110 A).symm

/-- Cube `(0, 1)` of Proposition `Aprop` (naturality of `theta1Left`). -/
lemma aprop_cube01 (A : c.obj.dom) :
    c.coact.bottom.map (c.domUnit.app A) ≫
        c.theta1Left (c.obj.functor.obj (c.domComonadEndo.obj A)) =
      c.theta1Left (c.domEndo.obj A) ≫ c.coact.bottom.map (c.codEndo.map (c.domUnit.app A)) :=
  c.theta1Left_naturality (c.domUnit.app A)

/-- Cube `(0, 2)` of Proposition `Aprop` (`thetaAcompeq1`, `thetaAcompeq2`). -/
lemma aprop_cube02 (A : c.obj.dom) :
    c.coact.natTrans.app (c.domComonadEndo.obj A) ≫ c.theta0Left (c.domComonadEndo.obj A) =
      c.theta1Left (c.obj.functor.obj (c.domComonadEndo.obj A)) ≫
        c.coact.bottom.map (c.omega.app (c.domComonadEndo.obj A)) :=
  CommaMorphism.ext (c.thetaAcompeq1 (c.domComonadEndo.obj A)).symm
    (c.thetaAcompeq2 (c.domComonadEndo.obj A)).symm

/-- Cube `(1, 0)` of Proposition `Aprop` (`theta0eq1`). -/
lemma aprop_cube10 (A : c.obj.dom) :
    c.coact.bottom.map (c.theta000.app A) ≫
        c.coact.bottom.map (c.codUnit.app (c.domEndo.obj A)) =
      c.coact.bottom.map (c.domUnit.app A) ≫
        c.coact.bottom.map (c.obj.functor.map (c.theta010.app A)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, c.theta0eq1 A]

/-- Cube `(1, 1)` of Proposition `Aprop` (naturality of `codUnit`). -/
lemma aprop_cube11 (A : c.obj.dom) :
    c.coact.bottom.map (c.codEndo.map (c.domUnit.app A)) ≫
        c.coact.bottom.map (c.codUnit.app (c.obj.functor.obj (c.domComonadEndo.obj A))) =
      c.coact.bottom.map (c.codUnit.app (c.domEndo.obj A)) ≫
        c.coact.bottom.map (c.obj.functor.map (c.kleisliRight.map (c.domUnit.app A))) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg c.coact.bottom.map (c.codUnit.naturality (c.domUnit.app A))

/-- Cube `(1, 2)` of Proposition `Aprop` (`eta_eps_eq_omega_chi`). -/
lemma aprop_cube12 (A : c.obj.dom) :
    c.coact.bottom.map (c.omega.app (c.domComonadEndo.obj A)) ≫
        c.coact.bottom.map (c.domUnit.app (c.domComonadEndo.obj A)) =
      c.coact.bottom.map (c.codUnit.app (c.obj.functor.obj (c.domComonadEndo.obj A))) ≫
        c.coact.bottom.map (c.obj.functor.map (c.epsilon.app (c.domComonadEndo.obj A))) := by
  rw [← Functor.map_comp, ← Functor.map_comp, c.eta_eps_eq_omega_chi (c.domComonadEndo.obj A)]

/-- Cube `(2, 0)` of Proposition `Aprop` (naturality of `c.coact.natTrans`). -/
lemma aprop_cube20 (A : c.obj.dom) :
    c.coact.bottom.map (c.obj.functor.map (c.theta010.app A)) ≫
        c.coact.natTrans.app (c.kleisliRight.obj (c.domEndo.obj A)) =
      c.coact.natTrans.app (c.domComonadEndo.obj A) ≫ c.coact.top.map (c.theta010.app A) :=
  c.coact.natTrans.naturality (c.theta010.app A)

/-- Cube `(2, 1)` of Proposition `Aprop` (naturality of `c.coact.natTrans`). -/
lemma aprop_cube21 (A : c.obj.dom) :
    c.coact.bottom.map (c.obj.functor.map (c.kleisliRight.map (c.domUnit.app A))) ≫
        c.coact.natTrans.app
          (c.kleisliRight.obj (c.obj.functor.obj (c.domComonadEndo.obj A))) =
      c.coact.natTrans.app (c.kleisliRight.obj (c.domEndo.obj A)) ≫
        c.coact.top.map (c.kleisliRight.map (c.domUnit.app A)) :=
  c.coact.natTrans.naturality (c.kleisliRight.map (c.domUnit.app A))

/-- Cube `(2, 2)` of Proposition `Aprop` (naturality of `c.coact.natTrans`). -/
lemma aprop_cube22 (A : c.obj.dom) :
    c.coact.bottom.map (c.obj.functor.map (c.epsilon.app (c.domComonadEndo.obj A))) ≫
        c.coact.natTrans.app (c.domComonadEndo.obj (c.domComonadEndo.obj A)) =
      c.coact.natTrans.app (c.kleisliRight.obj (c.obj.functor.obj (c.domComonadEndo.obj A))) ≫
        c.coact.top.map (c.epsilon.app (c.domComonadEndo.obj A)) :=
  c.coact.natTrans.naturality (c.epsilon.app (c.domComonadEndo.obj A))

/-- Vertical composite of column 0 in Proposition `Aprop` (`thetaA010`, `thetaA100`). -/
lemma aprop_vert_cube0 (A : c.obj.dom) :
    c.theta0Left A ≫ c.theta1Right (c.domEndo.obj A) =
      c.theta0Right A ≫ c.coact.top.map (c.theta010.app A) := by
  rw [← c.theta1Left_comp_factor (c.domEndo.obj A), ← c.theta0Left_comp_factor A,
    ← Category.assoc, c.aprop_cube00 A, Category.assoc, ← Category.assoc (c.coact.bottom.map _),
    c.aprop_cube10 A, Category.assoc, c.aprop_cube20 A, Category.assoc, Category.assoc]

/-- Vertical composite of column 1 in Proposition `Aprop`. -/
lemma aprop_vert_cube1 (A : c.obj.dom) :
    c.coact.bottom.map (c.domUnit.app A) ≫
        c.theta1Right (c.obj.functor.obj (c.domComonadEndo.obj A)) =
      c.theta1Right (c.domEndo.obj A) ≫ c.coact.top.map (c.kleisliRight.map (c.domUnit.app A)) :=
  c.theta1Right_naturality (c.domUnit.app A)

/-- Vertical composite of column 2 in Proposition `Aprop` (`thetaAcompeq3`, `thetaAcompeq4`). -/
lemma aprop_vert_cube2 (A : c.obj.dom) :
    c.coact.natTrans.app (c.domComonadEndo.obj A) ≫ c.theta0Right (c.domComonadEndo.obj A) =
      c.theta1Right (c.obj.functor.obj (c.domComonadEndo.obj A)) ≫
        c.coact.top.map (c.epsilon.app (c.domComonadEndo.obj A)) := by
  rw [← c.theta0Left_comp_factor (c.domComonadEndo.obj A),
    ← c.theta1Left_comp_factor (c.obj.functor.obj (c.domComonadEndo.obj A)),
    ← Category.assoc, c.aprop_cube02 A, Category.assoc, ← Category.assoc (c.coact.bottom.map _),
    c.aprop_cube12 A, Category.assoc, c.aprop_cube22 A, Category.assoc, Category.assoc]

/-- Horizontal composite of row 0 in Proposition `Aprop` (`thetaA001`, `thetaA111`). -/
lemma aprop_horiz_cube0 (A : c.obj.dom) :
    c.theta0Right A ≫ c.theta0Left (c.domComonadEndo.obj A) =
      c.theta0Left A ≫ c.coact.bottom.map (c.theta001.app A) := by
  rw [← c.theta0Left_comp_factor A, Category.assoc, Category.assoc, c.aprop_cube02 A,
    ← Category.assoc (c.coact.bottom.map _), c.aprop_cube01 A,
    ← Category.assoc (c.theta0Left A), ← Category.assoc (c.theta0Left A), c.aprop_cube00 A,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, c.theta0eq3 A]

/-- Horizontal composite of row 1 in Proposition `Aprop` (`theta0eq2`). -/
lemma aprop_horiz_cube1 (A : c.obj.dom) :
    c.coact.bottom.map (c.theta001.app A) ≫
        c.coact.bottom.map (c.domUnit.app (c.domComonadEndo.obj A)) =
      c.coact.bottom.map (c.domUnit.app A) ≫
        c.coact.bottom.map (c.obj.functor.map (c.theta011.app A)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, c.theta0eq2 A]

/-- Horizontal composite of row 2 in Proposition `Aprop`. -/
lemma aprop_horiz_cube2 (A : c.obj.dom) :
    c.coact.bottom.map (c.obj.functor.map (c.theta011.app A)) ≫
        c.coact.natTrans.app (c.domComonadEndo.obj (c.domComonadEndo.obj A)) =
      c.coact.natTrans.app (c.domComonadEndo.obj A) ≫ c.coact.top.map (c.theta011.app A) :=
  c.coact.natTrans.naturality (c.theta011.app A)

/-- Final outer composite cube of Proposition `Aprop` (`thetaA011`, `thetaA101`). -/
lemma aprop_outer_cube (A : c.obj.dom) :
    c.theta0Right A ≫ c.theta0Right (c.domComonadEndo.obj A) =
      c.theta0Right A ≫ c.coact.top.map (c.theta011.app A) := by
  rw [← c.theta0Left_comp_factor A, Category.assoc, Category.assoc, c.aprop_vert_cube2 A,
    ← Category.assoc (c.coact.bottom.map _), c.aprop_vert_cube1 A,
    ← Category.assoc (c.theta0Left A), ← Category.assoc (c.theta0Left A), c.aprop_vert_cube0 A,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
    c.theta0eq4 A, ← Category.assoc (c.theta0Left A), c.theta0Left_comp_factor A]

/-! ### Propositions `KKleisliliftingprop` and `HKleisliliftingprop`: co-Kleisli liftings -/

/-- Co-Kleisli lifting $\widetilde{K} : \mathscr{X}_C \to \mathscr{A}_Q$ of $K$
(`Proposition KKleisliliftingprop`). -/
@[expose] noncomputable def kleisliLiftK : Cokleisli c.codComonad ⥤ Cokleisli c.domComonad where
  obj X := Cokleisli.mk c.domComonad (c.kleisliRight.obj X.of)
  map {X Y} f :=
    Cokleisli.Hom.mk
      (c.domComonadEndo.map (c.theta110.app X.of) ≫
        c.domComonadEndo.map (c.kleisliRight.map f.of) ≫
        c.domCounit.app (c.kleisliRight.obj Y.of))
  map_id X := by
    apply Cokleisli.Hom.ext
    change c.domComonadEndo.map (c.theta110.app X.of) ≫
        c.domComonadEndo.map (c.kleisliRight.map (c.codCounit.app X.of)) ≫
        c.domCounit.app (c.kleisliRight.obj X.of) =
      c.domCounit.app (c.kleisliRight.obj X.of)
    rw [← Functor.map_comp_assoc, c.leftuniteqX2 X.of, Functor.map_id, Category.id_comp]
  map_comp {X Y Z} f g := by
    apply Cokleisli.Hom.ext
    rw [cokleisli_comp_def, cokleisli_comp_def]
    let f' : c.codEndo.obj X.of ⟶ Y.of := f.of
    let g' : c.codEndo.obj Y.of ⟶ Z.of := g.of
    change c.domComonadEndo.map (c.theta110.app X.of) ≫
        c.domComonadEndo.map (c.kleisliRight.map (c.theta100.app X.of ≫ c.codEndo.map f' ≫ g')) ≫
        c.domCounit.app (c.kleisliRight.obj Z.of) =
      c.theta011.app (c.kleisliRight.obj X.of) ≫
        c.domComonadEndo.map (c.domComonadEndo.map (c.theta110.app X.of) ≫
          c.domComonadEndo.map (c.kleisliRight.map f') ≫
          c.domCounit.app (c.kleisliRight.obj Y.of)) ≫
        c.domComonadEndo.map (c.theta110.app Y.of) ≫
        c.domComonadEndo.map (c.kleisliRight.map g') ≫
        c.domCounit.app (c.kleisliRight.obj Z.of)
    have hnat1 := c.theta011.naturality (c.theta110.app X.of)
    have hnat2 := c.theta011.naturality (c.kleisliRight.map f')
    have hnat3 := c.theta110.naturality f'
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat1 hnat2 hnat3
    have hreduce :
        c.theta011.app (c.kleisliRight.obj X.of) ≫
            c.domComonadEndo.map (c.domComonadEndo.map (c.theta110.app X.of) ≫
              c.domComonadEndo.map (c.kleisliRight.map f') ≫
              c.domCounit.app (c.kleisliRight.obj Y.of)) =
          c.domComonadEndo.map (c.theta110.app X.of) ≫
            c.domComonadEndo.map (c.kleisliRight.map f') := by
      simp only [Functor.map_comp]
      rw [← Category.assoc (c.theta011.app _), ← hnat1, Category.assoc,
        ← Category.assoc (c.theta011.app _), ← hnat2, Category.assoc,
        c.leftuniteqA2 (c.kleisliRight.obj Y.of), Category.comp_id]
    rw [← Category.assoc (c.theta011.app _), hreduce]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc, c.thetaX110 X.of, Functor.map_comp_assoc,
      ← Functor.map_comp_assoc c.domComonadEndo (c.theta110.app (c.codEndo.obj X.of)), ← hnat3,
      Functor.map_comp_assoc]

@[simp] lemma kleisliLiftK_obj (X : Cokleisli c.codComonad) :
    c.kleisliLiftK.obj X = Cokleisli.mk c.domComonad (c.kleisliRight.obj X.of) := rfl

@[simp] lemma kleisliLiftK_map_of {X Y : Cokleisli c.codComonad} (f : X ⟶ Y) :
    (c.kleisliLiftK.map f).of =
      c.domComonadEndo.map (c.theta110.app X.of) ≫
        c.domComonadEndo.map (c.kleisliRight.map f.of) ≫
        c.domCounit.app (c.kleisliRight.obj Y.of) := rfl

/-- Repaired co-Kleisli lifting square for $K$ (`Proposition KKleisliliftingprop`):
$\widetilde{K} \circ F_C = F_Q \circ K$. -/
theorem kleisliLiftK_toCokleisli :
    Cokleisli.Adjunction.toCokleisli c.codComonad ⋙ c.kleisliLiftK =
      c.kleisliRight ⋙ Cokleisli.Adjunction.toCokleisli c.domComonad := by
  refine Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ ?_)
  apply Cokleisli.Hom.ext
  change c.domComonadEndo.map (c.theta110.app X) ≫
      c.domComonadEndo.map (c.kleisliRight.map (c.codCounit.app X ≫ f)) ≫
      c.domCounit.app (c.kleisliRight.obj Y) =
    (𝟙 _ ≫ (Cokleisli.Adjunction.toCokleisli c.domComonad).map (c.kleisliRight.map f) ≫ 𝟙 _).of
  rw [Category.id_comp, Category.comp_id]
  change c.domComonadEndo.map (c.theta110.app X) ≫
      c.domComonadEndo.map (c.kleisliRight.map (c.codCounit.app X ≫ f)) ≫
      c.domCounit.app (c.kleisliRight.obj Y) =
    c.domCounit.app (c.kleisliRight.obj X) ≫ c.kleisliRight.map f
  have hnat := c.domCounit.naturality (c.kleisliRight.map f)
  dsimp only [Functor.id_obj, Functor.id_map] at hnat
  simp only [Functor.map_comp, ← Category.assoc]
  rw [← Functor.map_comp, c.leftuniteqX2 X, Functor.map_id, Category.id_comp, hnat]

/-- Co-Kleisli lifting $\widetilde{H} : \mathscr{A}_Q \to \mathscr{X}_C$ of $H$
(`Proposition HKleisliliftingprop`). -/
@[expose] noncomputable def kleisliLiftH : Cokleisli c.domComonad ⥤ Cokleisli c.codComonad where
  obj A := Cokleisli.mk c.codComonad (c.domEndo.obj A.of)
  map {A B} a :=
    Cokleisli.Hom.mk
      (c.codEndo.map (c.theta001.app A.of) ≫
        c.codEndo.map (c.domEndo.map a.of) ≫
        c.codCounit.app (c.domEndo.obj B.of))
  map_id A := by
    apply Cokleisli.Hom.ext
    change c.codEndo.map (c.theta001.app A.of) ≫
        c.codEndo.map (c.domEndo.map (c.domCounit.app A.of)) ≫
        c.codCounit.app (c.domEndo.obj A.of) =
      c.codCounit.app (c.domEndo.obj A.of)
    rw [← Functor.map_comp_assoc, c.leftuniteqA1 A.of, Functor.map_id, Category.id_comp]
  map_comp {A B W} a b := by
    apply Cokleisli.Hom.ext
    rw [cokleisli_comp_def, cokleisli_comp_def]
    let a' : c.domComonadEndo.obj A.of ⟶ B.of := a.of
    let b' : c.domComonadEndo.obj B.of ⟶ W.of := b.of
    change c.codEndo.map (c.theta001.app A.of) ≫
        c.codEndo.map (c.domEndo.map (c.theta011.app A.of ≫ c.domComonadEndo.map a' ≫ b')) ≫
        c.codCounit.app (c.domEndo.obj W.of) =
      c.theta100.app (c.domEndo.obj A.of) ≫
        c.codEndo.map (c.codEndo.map (c.theta001.app A.of) ≫
          c.codEndo.map (c.domEndo.map a') ≫
          c.codCounit.app (c.domEndo.obj B.of)) ≫
        c.codEndo.map (c.theta001.app B.of) ≫
        c.codEndo.map (c.domEndo.map b') ≫
        c.codCounit.app (c.domEndo.obj W.of)
    have hnat1 := c.theta100.naturality (c.theta001.app A.of)
    have hnat2 := c.theta100.naturality (c.domEndo.map a')
    have hnat3 := c.theta001.naturality a'
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat1 hnat2 hnat3
    have hreduce :
        c.theta100.app (c.domEndo.obj A.of) ≫
            c.codEndo.map (c.codEndo.map (c.theta001.app A.of) ≫
              c.codEndo.map (c.domEndo.map a') ≫
              c.codCounit.app (c.domEndo.obj B.of)) =
          c.codEndo.map (c.theta001.app A.of) ≫
            c.codEndo.map (c.domEndo.map a') := by
      simp only [Functor.map_comp]
      rw [← Category.assoc (c.theta100.app _), ← hnat1, Category.assoc,
        ← Category.assoc (c.theta100.app _), ← hnat2, Category.assoc,
        c.leftuniteqX1 (c.domEndo.obj B.of), Category.comp_id]
    rw [← Category.assoc (c.theta100.app _), hreduce]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc, c.thetaA011 A.of, Functor.map_comp_assoc,
      ← Functor.map_comp_assoc c.codEndo (c.theta001.app (c.domComonadEndo.obj A.of)), ← hnat3,
      Functor.map_comp_assoc]

@[simp] lemma kleisliLiftH_obj (A : Cokleisli c.domComonad) :
    c.kleisliLiftH.obj A = Cokleisli.mk c.codComonad (c.domEndo.obj A.of) := rfl

@[simp] lemma kleisliLiftH_map_of {A B : Cokleisli c.domComonad} (a : A ⟶ B) :
    (c.kleisliLiftH.map a).of =
      c.codEndo.map (c.theta001.app A.of) ≫
        c.codEndo.map (c.domEndo.map a.of) ≫
        c.codCounit.app (c.domEndo.obj B.of) := rfl

/-- Repaired co-Kleisli lifting square for $H$ (`Proposition HKleisliliftingprop`):
$\widetilde{H} \circ F_Q = F_C \circ H$. -/
theorem kleisliLiftH_toCokleisli :
    Cokleisli.Adjunction.toCokleisli c.domComonad ⋙ c.kleisliLiftH =
      c.domEndo ⋙ Cokleisli.Adjunction.toCokleisli c.codComonad := by
  refine Functor.ext (fun _ ↦ rfl) (fun A B a ↦ ?_)
  apply Cokleisli.Hom.ext
  change c.codEndo.map (c.theta001.app A) ≫
      c.codEndo.map (c.domEndo.map (c.domCounit.app A ≫ a)) ≫
      c.codCounit.app (c.domEndo.obj B) =
    (𝟙 _ ≫ (Cokleisli.Adjunction.toCokleisli c.codComonad).map (c.domEndo.map a) ≫ 𝟙 _).of
  rw [Category.id_comp, Category.comp_id]
  change c.codEndo.map (c.theta001.app A) ≫
      c.codEndo.map (c.domEndo.map (c.domCounit.app A ≫ a)) ≫
      c.codCounit.app (c.domEndo.obj B) =
    c.codCounit.app (c.domEndo.obj A) ≫ c.domEndo.map a
  have hnat := c.codCounit.naturality (c.domEndo.map a)
  dsimp only [Functor.id_obj, Functor.id_map] at hnat
  simp only [Functor.map_comp, ← Category.assoc]
  rw [← Functor.map_comp, c.leftuniteqA1 A, Functor.map_id, Category.id_comp, hnat]


end ColaxCoalgebra

end Papers.arxiv_2505_00682
